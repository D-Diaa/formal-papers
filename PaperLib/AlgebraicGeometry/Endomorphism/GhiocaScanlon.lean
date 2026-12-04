module

public import PaperLib.AlgebraicGeometry.Endomorphism.DynamicalMordellLang
public import PaperLib.AlgebraicGeometry.Morphisms.Projective

import TauCeti.AlgebraicGeometry.IdealSheaf.Over
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion

/-!
# Quasi-Projective Dynamical Mordell–Lang and Ghioca–Scanlon Conjectures

For possibly reducible or non-reduced quasi-projective schemes over a field `K`
(`AlgebraicGeometry.IsQuasiProjective (X ↘ Spec (.of K))`), this module establishes:

1. **Affine-base Hartshorne characterization of `IsQuasiProjective`**
   (`isQuasiProjective_iff_exists_immersion_projectiveSpace`): over any commutative ring `R`,
   `X ↘ Spec (.of R)` satisfies `IsQuasiProjective` if and only if `X ↘ Spec (.of R)` is
   quasi-compact and `X` admits an `R`-immersion into `projectiveSpace R N` for some `N : ℕ`,
   together with quasi-projectivity of affine `n`-space `Spec (.of (MvPolynomial (Fin n) R))` over
   any commutative ring (`instIsQuasiProjectiveSpecMvPolynomial`).
2. **Arbitrary-closed-subscheme characterization of `Scheme.Hom.HasDMLProperty`**
   (`Scheme.Hom.hasDMLProperty_iff_forall_isClosedImmersion`): `f.HasDMLProperty K` holds if and
   only if for every `K`-morphism `α : Spec (.of K) ⟶ X` (`[α.IsOver (Spec (.of K))]`) and every
   (not necessarily reduced or `K`-equipped) closed immersion `ιV : V ⟶ X`, the dynamical
   return-time set `{n : ℕ | ∃ v : Spec (.of K) ⟶ V, v ≫ ιV = α ≫ f.iterateHom n}` is a finite
   union of arithmetic progressions.
3. **Canonical `p`-sets and positive-characteristic return sets** (`pSetRaw`, `IsPSet`,
   `IsFiniteUnionArithProgOrPSet`, `Scheme.Hom.HasCharPDMLProperty`): rational `p`-sets
   `B(p; c₁, …, cₘ; k₁, …, kₘ) ⊆ ℕ` (`cⱼ ∈ ℚ \ {0}`, `kⱼ ∈ ℕ`), finite unions of arithmetic
   progressions and `p`-sets, and the positive-characteristic Dynamical Mordell–Lang property over
   `K`.
4. **Canonical open conjectures (`PaperLib/CONJECTURES.md`)**:
   - `Scheme.QuasiProjectiveDMLConjectureAt` and `Scheme.QuasiProjectiveDMLConjecture`: the
     characteristic-zero Dynamical Mordell–Lang conjecture for possibly reducible quasi-projective
     schemes over `K`, with standard Lean axioms implication
     `Scheme.QuasiProjectiveDMLConjecture.toGhiocaTucker` (`\label{def:ag-endo-gs-conjectures}`).
   - `Scheme.GhiocaScanlonConjectureAt` and `Scheme.GhiocaScanlonConjecture`: the
     positive-characteristic Ghioca–Scanlon conjecture (`[BGT16, Conjecture 13.2.0.1]`), together
     with closed-subset and arbitrary-closed-immersion equivalences and Lech's `𝔽₂(T)` witness
     `isPSet_lechZeroSet` (`\label{prop:ag-endo-gs-equivalences}`).

## Main declarations

* `AlgebraicGeometry.isQuasiProjective_iff_exists_immersion_projectiveSpace`,
  `AlgebraicGeometry.instIsQuasiProjectiveSpecMvPolynomial`,
  `AlgebraicGeometry.IsQuasiProjectiveVarietyOver.instIsQuasiProjective`.
* `AlgebraicGeometry.Scheme.Hom.returnTimeSet`,
  `AlgebraicGeometry.Scheme.Hom.hasDMLProperty_iff_forall_isClosedImmersion`.
* `AlgebraicGeometry.pSetRaw`, `AlgebraicGeometry.IsPSet`,
  `AlgebraicGeometry.IsFiniteUnionArithProgOrPSet`,
  `AlgebraicGeometry.Scheme.Hom.HasCharPDMLProperty`,
  `AlgebraicGeometry.Scheme.Hom.hasCharPDMLProperty_iff_isClosed`,
  `AlgebraicGeometry.Scheme.Hom.hasCharPDMLProperty_iff_forall_isClosedImmersion`.
* `AlgebraicGeometry.Scheme.QuasiProjectiveDMLConjectureAt`,
  `AlgebraicGeometry.Scheme.QuasiProjectiveDMLConjecture`,
  `AlgebraicGeometry.Scheme.QuasiProjectiveDMLConjecture.toGhiocaTucker`,
  `AlgebraicGeometry.Scheme.GhiocaScanlonConjectureAt`,
  `AlgebraicGeometry.Scheme.GhiocaScanlonConjecture`.
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-! ### 1. Quasi-Projective Schemes over Affine Bases and Standard Affine Charts -/

section QuasiProjectiveOverRing

/-- Projective `n`-space `projectiveSpace R n` has a projective structure morphism to `Spec R`. -/
instance instIsProjectiveProjectiveSpaceToSpec (R : Type u) [CommRing R] (n : ℕ) :
    IsProjective (projectiveSpace R n ↘ Spec (.of R)) :=
  Scheme.IsProjectiveOver.isProjective R (projectiveSpace R n)

/-- Projective `n`-space `projectiveSpace R n` has a quasi-projective structure morphism to
`Spec R`. -/
instance instIsQuasiProjectiveProjectiveSpaceToSpec (R : Type u) [CommRing R] (n : ℕ) :
    IsQuasiProjective (projectiveSpace R n ↘ Spec (.of R)) := inferInstance

/-- **Hartshorne criterion for `IsQuasiProjective` over an affine base**: for any commutative ring
`R` and `R`-scheme `X`, `IsQuasiProjective (X ↘ Spec (.of R))` holds if and only if
`QuasiCompact (X ↘ Spec (.of R))` holds and there exist `N : ℕ` and an `R`-immersion
`ι : X ⟶ projectiveSpace R N`. -/
theorem isQuasiProjective_iff_exists_immersion_projectiveSpace (R : Type u) [CommRing R]
    (X : Scheme.{u}) [X.Over (Spec (.of R))] :
    IsQuasiProjective (X ↘ Spec (.of R)) ↔
      QuasiCompact (X ↘ Spec (.of R)) ∧
        ∃ (N : ℕ) (ι : X ⟶ projectiveSpace R N),
          IsImmersion ι ∧ ι.IsOver (Spec (.of R)) := by
  constructor
  · intro hQP
    obtain ⟨Y, j, p, hjOpen, hjQC, -, -, hpProj, hfac⟩ :=
      (isQuasiProjective_iff_exists_isOpenImmersion_isProjective (X ↘ Spec (.of R))).mp hQP
    let oY : Y.Over (Spec (.of R)) := ⟨p⟩
    have hYproj : Y.IsProjectiveOver R :=
      (Scheme.isProjectiveOver_iff_isProjective R Y).mpr hpProj
    obtain ⟨M, hAdd, hMod, hFin, f, hfClosed, hfOver⟩ := hYproj.exists_isClosedImmersion
    obtain ⟨n, g₀, hg₀⟩ := Module.Finite.exists_fin' R M
    let π : (Fin (n + 1) → R) →ₗ[R] (Fin n → R) := LinearMap.funLeft R R Fin.succ
    have hπ : Function.Surjective π := fun w ↦
      ⟨Fin.cases (0 : R) w, funext fun r ↦ by simp [π]⟩
    let g : (Fin (n + 1) → R) →ₗ[R] M := g₀.comp π
    have hg : Function.Surjective g := hg₀.comp hπ
    let φ := SymmetricAlgebra.gradedMap R g
    have hφ_surj : Function.Surjective φ := fun x ↦ by
      obtain ⟨y, rfl⟩ := SymmetricAlgebra.map_surjective R g hg x
      exact ⟨y, SymmetricAlgebra.gradedMap_apply R g y⟩
    have hφ_irrel := HomogeneousIdeal.irrelevant_le_map_of_surjective φ hφ_surj
    let jProj : Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) ⟶
        Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R)) :=
      Proj.map φ hφ_irrel
    have : IsClosedImmersion jProj := Proj.isClosedImmersion_map φ hφ_irrel hφ_surj
    have : jProj.IsOver (Spec (.of R)) := ⟨by
      rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec,
        TauCeti.SymmetricAlgebra.over_eq_projToSpec,
        TauCeti.SymmetricAlgebra.projToSpec_def, TauCeti.SymmetricAlgebra.projToSpec_def,
        ← Proj.toSpecCoeff_def, ← Proj.toSpecCoeff_def]
      refine Proj.map_toSpecCoeff _ φ hφ_irrel fun r ↦ Subtype.ext ?_
      change φ (algebraMap R _ r) = algebraMap R _ r
      rw [SymmetricAlgebra.gradedMap_apply, AlgHom.commutes]⟩
    have hjOver : j.IsOver (Spec (.of R)) := ⟨hfac⟩
    let iY : Y ⟶ projectiveSpace R n :=
      f ≫ jProj ≫ (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun R (Fin (n + 1)))).hom
    exact ⟨hQP.toQuasiCompact, n, j ≫ iY, inferInstance, inferInstance⟩
  · rintro ⟨hQC, N, ι, hImm, hOver⟩
    have hfac : ι ≫ (projectiveSpace R N ↘ Spec (.of R)) = (X ↘ Spec (.of R)) :=
      comp_over ι (Spec (.of R))
    have : QuasiCompact (ι ≫ (projectiveSpace R N ↘ Spec (.of R))) := hfac.symm ▸ hQC
    have : QuasiCompact ι := QuasiCompact.of_comp ι (projectiveSpace R N ↘ Spec (.of R))
    exact hfac ▸ IsQuasiProjective.comp_immersion ι (projectiveSpace R N ↘ Spec (.of R))

/-- Over any commutative ring `R` (in particular any field `K`), affine `n`-space
`Spec (.of (MvPolynomial (Fin n) R))` has a quasi-projective structure morphism over `Spec R`. -/
instance instIsQuasiProjectiveSpecMvPolynomial (R : Type u) [CommRing R] (n : ℕ) :
    IsQuasiProjective (Spec (.of (MvPolynomial (Fin n) R)) ↘ Spec (.of R)) := by
  let j : Spec (.of (MvPolynomial (Fin n) R)) ⟶ projectiveSpace R n :=
    (projectiveSpaceChartIsoSpec R n 0).inv ≫ projectiveSpaceChartι R n 0
  have hjOver : j.IsOver (Spec (.of R)) := inferInstance
  refine (isQuasiProjective_iff_exists_immersion_projectiveSpace R
    (Spec (.of (MvPolynomial (Fin n) R)))).mpr ⟨inferInstance, n, j, inferInstance, hjOver⟩

/-- Every `IsQuasiProjectiveVarietyOver K` has a quasi-projective structure morphism
`IsQuasiProjective (X ↘ Spec (.of K))`. -/
instance IsQuasiProjectiveVarietyOver.instIsQuasiProjective (K : Type u) [Field K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [hX : X.IsQuasiProjectiveVarietyOver K] :
    IsQuasiProjective (X ↘ Spec (.of K)) := by
  obtain ⟨Y, oY, hY, j, hjOpen, hjQC, hjOver⟩ :=
    have : IsIntegral X := hX.toIsIntegral
    (Scheme.isQuasiProjectiveVarietyOver_iff_exists_isOpenImmersion_of_isIntegral K).mp hX
  have : Y.IsProjectiveOver K := hY.toIsProjectiveOver
  have : IsProjective (Y ↘ Spec (.of K)) := Scheme.IsProjectiveOver.isProjective K Y
  exact comp_over j (Spec (.of K)) ▸
    IsQuasiProjective.of_isOpenImmersion_isProjective j (Y ↘ Spec (.of K))

end QuasiProjectiveOverRing

/-! ### 2. Return-Time Sets Along Arbitrary Subschemes and Closed-Immersion Equivalence -/

namespace Scheme.Hom

section ReturnTimeSet

/-- The **return-time set** `{n ∈ ℕ | ∃ v : Spec K ⟶ V, v ≫ ιV = α ≫ f.iterateHom n}` of a
`K`-morphism `α : Spec (.of K) ⟶ X` into a subscheme morphism `ιV : V ⟶ X` under `f : X ⟶ X`. -/
def returnTimeSet (K : Type u) [Field K] {X : Scheme.{u}} (f : X ⟶ X)
    (α : Spec (.of K) ⟶ X) {V : Scheme.{u}} (ιV : V ⟶ X) : Set ℕ :=
  {n : ℕ | ∃ v : Spec (.of K) ⟶ V, v ≫ ιV = α ≫ f.iterateHom n}

theorem returnTimeSet_def (K : Type u) [Field K] {X : Scheme.{u}} (f : X ⟶ X)
    (α : Spec (.of K) ⟶ X) {V : Scheme.{u}} (ιV : V ⟶ X) :
    f.returnTimeSet K α ιV = {n : ℕ | ∃ v : Spec (.of K) ⟶ V, v ≫ ιV = α ≫ f.iterateHom n} := rfl

@[simp, grind =]
theorem mem_returnTimeSet_iff {K : Type u} [Field K] {X : Scheme.{u}} {f : X ⟶ X}
    {α : Spec (.of K) ⟶ X} {V : Scheme.{u}} {ιV : V ⟶ X} {n : ℕ} :
    n ∈ f.returnTimeSet K α ιV ↔ ∃ v : Spec (.of K) ⟶ V, v ≫ ιV = α ≫ f.iterateHom n := Iff.rfl

private lemma specField_idealSheaf_eq_bot_or_top {K : Type u} [Field K]
    (J : (Spec (.of K)).IdealSheafData) : J = ⊥ ∨ J = ⊤ := by
  let eΓ : K ≃+* Γ(Spec (.of K), ⊤) := (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv
  let eAff := (Scheme.IdealSheafData.equivOfIsAffine (X := Spec (.of K))).toOrderIso
  let I₀ : Ideal K := Ideal.comap eΓ.toRingHom (eAff J)
  rcases Ideal.eq_bot_or_top I₀ with hbot | htop
  · left; apply eAff.injective; rw [map_bot]; ext y; simp only [Ideal.mem_bot]
    refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ zero_mem _⟩
    have hmem : eΓ.symm y ∈ I₀ := by change eΓ (eΓ.symm y) ∈ eAff J; simpa using hy
    rw [hbot, Ideal.mem_bot] at hmem; simpa using congrArg eΓ hmem
  · right; apply eAff.injective; rw [map_top, Ideal.eq_top_iff_one]
    have hmem : (1 : K) ∈ I₀ := by rw [htop]; trivial
    change eΓ 1 ∈ eAff J at hmem; simpa using hmem

private lemma specField_idealSheaf_bot_ne_top (K : Type u) [Field K] :
    (⊥ : (Spec (.of K)).IdealSheafData) ≠ ⊤ := by
  intro h
  have h1 := congrArg (fun I : (Spec (.of K)).IdealSheafData ↦ (I.support : Set (Spec (.of K)))) h
  simp only [Scheme.IdealSheafData.support_bot, Scheme.IdealSheafData.support_top,
    Closeds.coe_top, Closeds.coe_bot] at h1
  exact Set.notMem_empty (IsLocalRing.closedPoint K) (h1 ▸ Set.mem_univ _)

/-- A field-valued point `p : Spec (.of K) ⟶ X` factors through a closed immersion `ιV : V ⟶ X`
if and only if `p (IsLocalRing.closedPoint K) ∈ Set.range ιV` (regardless of whether `V` is
reduced). -/
theorem exists_comp_eq_of_isClosedImmersion_iff {K : Type u} [Field K] {V X : Scheme.{u}}
    (ιV : V ⟶ X) [IsClosedImmersion ιV] (p : Spec (.of K) ⟶ X) :
    (∃ v : Spec (.of K) ⟶ V, v ≫ ιV = p) ↔ p (IsLocalRing.closedPoint K) ∈ Set.range ιV := by
  have hlift : (∃ v : Spec (.of K) ⟶ V, v ≫ ιV = p) ↔ ιV.ker ≤ p.ker :=
    ⟨fun ⟨v, hv⟩ ↦ hv ▸ Scheme.Hom.le_ker_comp v ιV,
      fun h ↦ ⟨IsClosedImmersion.lift ιV p h, IsClosedImmersion.lift_fac ιV p h⟩⟩
  rw [hlift, ← Scheme.IdealSheafData.map_bot p, Scheme.IdealSheafData.le_map_iff_comap_le,
    le_bot_iff]
  have hne : ιV.ker.comap p = ⊥ ↔ ιV.ker.comap p ≠ ⊤ := by
    rcases specField_idealSheaf_eq_bot_or_top (ιV.ker.comap p) with h | h
    · simp [h, specField_idealSheaf_bot_ne_top K]
    · simp [h, (specField_idealSheaf_bot_ne_top K).symm]
  have hsupp : (ιV.ker.support : Set X) = Set.range ιV := by
    rw [Scheme.Hom.support_ker, ιV.isClosedEmbedding.isClosed_range.closure_eq]
  rw [hne, ne_eq, ← Scheme.IdealSheafData.support_eq_bot_iff,
    Scheme.IdealSheafData.support_comap]
  constructor
  · intro hne_bot
    by_contra hnot
    apply hne_bot; ext x
    simp only [Closeds.coe_preimage, Set.mem_preimage, SetLike.mem_coe, Closeds.coe_bot,
      Set.mem_empty_iff_false, iff_false]
    change p x ∉ (ιV.ker.support : Set X)
    rwa [hsupp, Subsingleton.elim x (IsLocalRing.closedPoint K)]
  · intro hmem hbot
    have hmem' : (IsLocalRing.closedPoint K : Spec (.of K)) ∈
        ((⊥ : Closeds (Spec (.of K))) : Set (Spec (.of K))) := by
      rw [← hbot]
      change p (IsLocalRing.closedPoint K) ∈ (ιV.ker.support : Set X)
      rwa [hsupp]
    exact hmem'

/-- Along any closed immersion `ιV : V ⟶ X`, `f.returnTimeSet K α ιV` coincides with the
topological return-time set into `Set.range ιV` at `α (IsLocalRing.closedPoint K)`. -/
theorem returnTimeSet_eq_setOf_mem_range (K : Type u) [Field K] {X : Scheme.{u}} (f : X ⟶ X)
    (α : Spec (.of K) ⟶ X) {V : Scheme.{u}} (ιV : V ⟶ X) [IsClosedImmersion ιV] :
    f.returnTimeSet K α ιV =
      {n : ℕ | f.iterateHom n (α (IsLocalRing.closedPoint K)) ∈ Set.range ιV} := by
  let c : Spec (.of K) := IsLocalRing.closedPoint K
  ext n; simp only [mem_returnTimeSet_iff, exists_comp_eq_of_isClosedImmersion_iff,
    Set.mem_ofPred_eq]
  change (α ≫ f.iterateHom n) c ∈ Set.range ιV ↔ f.iterateHom n (α c) ∈ Set.range ιV
  rw [Scheme.Hom.comp_apply]

/-- **Arbitrary-closed-immersion characterization of `HasDMLProperty`**: for a `K`-endomorphism
`f : X ⟶ X` of a `K`-scheme `X`, `f.HasDMLProperty K` holds if and only if for every `K`-point
`α : Spec (.of K) ⟶ X` (`[α.IsOver (Spec (.of K))]`) and every closed immersion `ιV : V ⟶ X`
(allowing non-reduced `V` and requiring no `Over` structure on `V`), `f.returnTimeSet K α ιV` is a
finite union of arithmetic progressions. -/
theorem hasDMLProperty_iff_forall_isClosedImmersion (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] (f : X ⟶ X) [f.IsOver (Spec (.of K))] :
    f.HasDMLProperty K ↔
      ∀ (α : Spec (.of K) ⟶ X) [α.IsOver (Spec (.of K))] (V : Scheme.{u}) (ιV : V ⟶ X)
        [IsClosedImmersion ιV], IsFiniteUnionArithProg (f.returnTimeSet K α ιV) := by
  rw [f.hasDMLProperty_iff_isClosed K]
  constructor
  · intro h α hα V ιV hιV
    let x : (X ↘ Spec (.of K)).RationalPoint K :=
      RationalPoint.mk α <| by rw [comp_over α (Spec (.of K)), specOverSpec_over]
    rw [f.returnTimeSet_eq_setOf_mem_range K α ιV]
    exact h x (Set.range ιV) ιV.isClosedEmbedding.isClosed_range
  · intro h x Z hZ
    let Zc : Closeds X := ⟨Z, hZ⟩
    let I : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal Zc
    have hx_over : x.hom.IsOver (Spec (.of K)) := ⟨by rw [x.comp_eq, specOverSpec_over]⟩
    have hZ_eq : Set.range I.subschemeι = Z := by
      rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
      rfl
    have hret := h x.hom I.subscheme I.subschemeι
    rwa [f.returnTimeSet_eq_setOf_mem_range K x.hom I.subschemeι, hZ_eq] at hret

end ReturnTimeSet

end Scheme.Hom

/-! ### 3. `p`-Sets and the Positive-Characteristic DML Property -/

section PSetsAndCharPDML

/-- The rational set `B(q; c₁, …, cₘ; k₁, …, kₘ) = {∑ j, c j * q ^ (k j * n j) | n : Fin m → ℕ}`.
-/
def pSetRaw (q : ℕ) {m : ℕ} (c : Fin m → ℚ) (k : Fin m → ℕ) : Set ℚ :=
  Set.range fun n : Fin m → ℕ ↦ ∑ j, c j * (q : ℚ) ^ (k j * n j)

theorem pSetRaw_def (q : ℕ) {m : ℕ} (c : Fin m → ℚ) (k : Fin m → ℕ) :
    pSetRaw q c k = Set.range fun n : Fin m → ℕ ↦ ∑ j, c j * (q : ℚ) ^ (k j * n j) := rfl

@[simp, grind =]
theorem mem_pSetRaw_iff (q : ℕ) {m : ℕ} (c : Fin m → ℚ) (k : Fin m → ℕ) (x : ℚ) :
    x ∈ pSetRaw q c k ↔ ∃ n : Fin m → ℕ, ∑ j, c j * (q : ℚ) ^ (k j * n j) = x := Iff.rfl

/-- A subset `S ⊆ ℕ` is a **`p`-set** if `(↑) '' S = B(p; c₁, …, cₘ; k₁, …, kₘ)` in `ℚ` for some
positive integer `m > 0`, nonzero rational coefficients `c : Fin m → ℚ`, and exponents
`k : Fin m → ℕ`. -/
def IsPSet (p : ℕ) (S : Set ℕ) : Prop :=
  ∃ (m : ℕ) (_ : 0 < m) (c : Fin m → ℚ) (k : Fin m → ℕ),
    (∀ j, c j ≠ 0) ∧ pSetRaw p c k = ((↑) : ℕ → ℚ) '' S

theorem isPSet_def (p : ℕ) (S : Set ℕ) :
    IsPSet p S =
      (∃ (m : ℕ) (_ : 0 < m) (c : Fin m → ℚ) (k : Fin m → ℕ),
        (∀ j, c j ≠ 0) ∧ pSetRaw p c k = ((↑) : ℕ → ℚ) '' S) := rfl

@[grind =]
theorem isPSet_iff (p : ℕ) (S : Set ℕ) :
    IsPSet p S ↔
      ∃ (m : ℕ) (_ : 0 < m) (c : Fin m → ℚ) (k : Fin m → ℕ),
        (∀ j, c j ≠ 0) ∧ pSetRaw p c k = ((↑) : ℕ → ℚ) '' S := Iff.rfl

/-- A subset `S ⊆ ℕ` is a **finite union of arithmetic progressions and `p`-sets** if
`S = S_AP ∪ ⋃ T ∈ P, T` where `IsFiniteUnionArithProg S_AP` and every `T ∈ P` is a `p`-set. -/
def IsFiniteUnionArithProgOrPSet (p : ℕ) (S : Set ℕ) : Prop :=
  ∃ (I : Finset (ℕ × ℕ)) (P : Finset (Set ℕ)),
    (∀ T ∈ P, IsPSet p T) ∧ S = (⋃ x ∈ I, LinearRecurrence.arithProg x.1 x.2) ∪ (⋃ T ∈ P, T)

theorem isFiniteUnionArithProgOrPSet_def (p : ℕ) (S : Set ℕ) :
    IsFiniteUnionArithProgOrPSet p S =
      (∃ (I : Finset (ℕ × ℕ)) (P : Finset (Set ℕ)),
        (∀ T ∈ P, IsPSet p T) ∧
          S = (⋃ x ∈ I, LinearRecurrence.arithProg x.1 x.2) ∪ (⋃ T ∈ P, T)) := rfl

@[grind =]
theorem isFiniteUnionArithProgOrPSet_iff (p : ℕ) (S : Set ℕ) :
    IsFiniteUnionArithProgOrPSet p S ↔
      ∃ (I : Finset (ℕ × ℕ)) (P : Finset (Set ℕ)),
        (∀ T ∈ P, IsPSet p T) ∧
          S = (⋃ x ∈ I, LinearRecurrence.arithProg x.1 x.2) ∪ (⋃ T ∈ P, T) := Iff.rfl

/-- Every finite union of arithmetic progressions satisfies `IsFiniteUnionArithProgOrPSet p`. -/
theorem IsFiniteUnionArithProg.toIsFiniteUnionArithProgOrPSet (p : ℕ) {S : Set ℕ}
    (hS : IsFiniteUnionArithProg S) : IsFiniteUnionArithProgOrPSet p S := by
  obtain ⟨I, rfl⟩ := hS
  exact ⟨I, ∅, by simp, by simp⟩

/-- Every `p`-set satisfies `IsFiniteUnionArithProgOrPSet p`. -/
theorem IsPSet.toIsFiniteUnionArithProgOrPSet {p : ℕ} {S : Set ℕ} (hS : IsPSet p S) :
    IsFiniteUnionArithProgOrPSet p S :=
  ⟨∅, {S}, by simpa, by simp⟩

/-- Binary union closure for `IsFiniteUnionArithProgOrPSet p`. -/
theorem IsFiniteUnionArithProgOrPSet.union {p : ℕ} {S₁ S₂ : Set ℕ}
    (h₁ : IsFiniteUnionArithProgOrPSet p S₁) (h₂ : IsFiniteUnionArithProgOrPSet p S₂) :
    IsFiniteUnionArithProgOrPSet p (S₁ ∪ S₂) := by
  classical
  obtain ⟨I₁, P₁, hP₁, rfl⟩ := h₁
  obtain ⟨I₂, P₂, hP₂, rfl⟩ := h₂
  refine ⟨I₁ ∪ I₂, P₁ ∪ P₂, fun T hT ↦ ?_, ?_⟩
  · rcases Finset.mem_union.mp hT with hT | hT
    · exact hP₁ T hT
    · exact hP₂ T hT
  · rw [Finset.set_biUnion_union, Finset.set_biUnion_union]
    exact Set.union_union_union_comm _ _ _ _

namespace Scheme.Hom

/-- A `K`-endomorphism `f : X ⟶ X` of a `K`-scheme `X` satisfies the **`p`-Dynamical Mordell–Lang
(Ghioca–Scanlon) property** (`HasCharPDMLProperty p K`) if for every `x ∈ X(K)` and every reduced
closed `K`-subscheme `ι : V ⟶ X`, the return-time set `{n ∈ ℕ | f^[n](x) ∈ V(K)}` is a finite
union of arithmetic progressions and `p`-sets. -/
def HasCharPDMLProperty (p : ℕ) (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] (f : X ⟶ X) [f.IsOver (Spec (.of K))] : Prop :=
  ∀ (x : (X ↘ Spec (.of K)).RationalPoint K) (V : Scheme.{u}) [V.Over (Spec (.of K))]
    [IsReduced V] (ι : V ⟶ X) [IsClosedImmersion ι] [ι.IsOver (Spec (.of K))],
    IsFiniteUnionArithProgOrPSet p
      {n : ℕ | RationalPoint.map (comp_over (f.iterateHom n) (Spec (.of K))) x ∈
        Set.range (RationalPoint.map (comp_over ι (Spec (.of K))) (L := K))}

theorem hasCharPDMLProperty_def (p : ℕ) (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] (f : X ⟶ X) [f.IsOver (Spec (.of K))] :
    f.HasCharPDMLProperty p K =
      ∀ (x : (X ↘ Spec (.of K)).RationalPoint K) (V : Scheme.{u}) [V.Over (Spec (.of K))]
        [IsReduced V] (ι : V ⟶ X) [IsClosedImmersion ι] [ι.IsOver (Spec (.of K))],
        IsFiniteUnionArithProgOrPSet p
          {n : ℕ | RationalPoint.map (comp_over (f.iterateHom n) (Spec (.of K))) x ∈
            Set.range (RationalPoint.map (comp_over ι (Spec (.of K))) (L := K))} := rfl

@[grind =]
theorem hasCharPDMLProperty_iff (p : ℕ) (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] (f : X ⟶ X) [f.IsOver (Spec (.of K))] :
    f.HasCharPDMLProperty p K ↔
      ∀ (x : (X ↘ Spec (.of K)).RationalPoint K) (V : Scheme.{u}) [V.Over (Spec (.of K))]
        [IsReduced V] (ι : V ⟶ X) [IsClosedImmersion ι] [ι.IsOver (Spec (.of K))],
        IsFiniteUnionArithProgOrPSet p
          {n : ℕ | RationalPoint.map (comp_over (f.iterateHom n) (Spec (.of K))) x ∈
            Set.range (RationalPoint.map (comp_over ι (Spec (.of K))) (L := K))} := Iff.rfl

/-- **Topological closed-subset characterization of `HasCharPDMLProperty`**: `f.HasCharPDMLProperty
p K` holds iff for every `x ∈ X(K)` and every closed `Z : Set X`,
`{n : ℕ | f.iterateHom n (x.hom (IsLocalRing.closedPoint K)) ∈ Z}` is a finite union of arithmetic
progressions and `p`-sets. -/
theorem hasCharPDMLProperty_iff_isClosed (p : ℕ) (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] (f : X ⟶ X) [f.IsOver (Spec (.of K))] :
    f.HasCharPDMLProperty p K ↔
      ∀ (x : (X ↘ Spec (.of K)).RationalPoint K) (Z : Set X), IsClosed Z →
        IsFiniteUnionArithProgOrPSet p
          {n : ℕ | f.iterateHom n (x.hom (IsLocalRing.closedPoint K)) ∈ Z} := by
  let c : Spec (.of K) := IsLocalRing.closedPoint K
  constructor
  · intro hf x Z hZ
    let Zc : Closeds X := ⟨Z, hZ⟩
    let I : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal Zc
    have hset : {n : ℕ | RationalPoint.map (comp_over (f.iterateHom n) (Spec (.of K))) x ∈
        Set.range (RationalPoint.map (comp_over I.subschemeι (Spec (.of K))) (L := K))} =
        {n : ℕ | f.iterateHom n (x.hom c) ∈ Z} := by
      rw [range_rationalPointMap_of_isPreimmersion (comp_over I.subschemeι (Spec (.of K)))]
      ext n; simp only [Set.mem_ofPred_eq, RationalPoint.map_hom,
        Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal,
        Closeds.coe_mk, I, Zc]
      change (x.hom ≫ f.iterateHom n) c ∈ Z ↔ f.iterateHom n (x.hom c) ∈ Z
      rw [Scheme.Hom.comp_apply]
    exact hset ▸ hf x I.subscheme I.subschemeι
  · intro hclosed x V _ _ ι _ _
    have hset : {n : ℕ | RationalPoint.map (comp_over (f.iterateHom n) (Spec (.of K))) x ∈
        Set.range (RationalPoint.map (comp_over ι (Spec (.of K))) (L := K))} =
        {n : ℕ | f.iterateHom n (x.hom c) ∈ Set.range ι} := by
      rw [range_rationalPointMap_of_isPreimmersion (comp_over ι (Spec (.of K)))]
      ext n; simp only [Set.mem_ofPred_eq, RationalPoint.map_hom]
      change (x.hom ≫ f.iterateHom n) c ∈ Set.range ι ↔ f.iterateHom n (x.hom c) ∈ Set.range ι
      rw [Scheme.Hom.comp_apply]
    rw [hset]; exact hclosed x (Set.range ι) ι.isClosedEmbedding.isClosed_range

/-- **Arbitrary-closed-immersion characterization of `HasCharPDMLProperty`**: `f.HasCharPDMLProperty
p K` holds iff for every `K`-point `α : Spec (.of K) ⟶ X` (`[α.IsOver (Spec (.of K))]`) and every
closed immersion `ιV : V ⟶ X`, `f.returnTimeSet K α ιV` is a finite union of arithmetic
progressions and `p`-sets. -/
theorem hasCharPDMLProperty_iff_forall_isClosedImmersion (p : ℕ) (K : Type u) [Field K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] (f : X ⟶ X) [f.IsOver (Spec (.of K))] :
    f.HasCharPDMLProperty p K ↔
      ∀ (α : Spec (.of K) ⟶ X) [α.IsOver (Spec (.of K))] (V : Scheme.{u}) (ιV : V ⟶ X)
        [IsClosedImmersion ιV], IsFiniteUnionArithProgOrPSet p (f.returnTimeSet K α ιV) := by
  rw [f.hasCharPDMLProperty_iff_isClosed p K]
  constructor
  · intro h α hα V ιV hιV
    let x : (X ↘ Spec (.of K)).RationalPoint K :=
      RationalPoint.mk α <| by rw [comp_over α (Spec (.of K)), specOverSpec_over]
    rw [f.returnTimeSet_eq_setOf_mem_range K α ιV]
    exact h x (Set.range ιV) ιV.isClosedEmbedding.isClosed_range
  · intro h x Z hZ
    let Zc : Closeds X := ⟨Z, hZ⟩
    let I : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal Zc
    have hx_over : x.hom.IsOver (Spec (.of K)) := ⟨by rw [x.comp_eq, specOverSpec_over]⟩
    have hZ_eq : Set.range I.subschemeι = Z := by
      rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
      rfl
    have hret := h x.hom I.subscheme I.subschemeι
    rwa [f.returnTimeSet_eq_setOf_mem_range K x.hom I.subschemeι, hZ_eq] at hret

/-- Every `K`-endomorphism satisfying `HasDMLProperty K` satisfies `HasCharPDMLProperty p K`. -/
theorem HasDMLProperty.toHasCharPDMLProperty (p : ℕ) {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {f : X ⟶ X} [f.IsOver (Spec (.of K))] (hf : f.HasDMLProperty K) :
    f.HasCharPDMLProperty p K := by
  rw [hasCharPDMLProperty_iff_isClosed p K]
  rw [hasDMLProperty_iff_isClosed K] at hf
  exact fun x Z hZ ↦ (hf x Z hZ).toIsFiniteUnionArithProgOrPSet p

end Scheme.Hom

end PSetsAndCharPDML

/-! ### 4. Canonical Open Conjectures (`PaperLib/CONJECTURES.md`) -/

namespace Scheme

/-- The **Characteristic-Zero Dynamical Mordell–Lang Conjecture** over a fixed field `K`
(`[CharZero K]`) for arbitrary (possibly reducible or non-reduced) quasi-projective `K`-schemes:
every `K`-endomorphism `f : X ⟶ X` of a quasi-projective `K`-scheme `X`
(`[IsQuasiProjective (X ↘ Spec (.of K))]`) satisfies `f.HasDMLProperty K`. -/
@[nolint unusedArguments]
def QuasiProjectiveDMLConjectureAt (K : Type u) [Field K] [CharZero K] : Prop :=
  ∀ (X : Scheme.{u}) [X.Over (Spec (.of K))] [IsQuasiProjective (X ↘ Spec (.of K))]
    (f : X ⟶ X) [f.IsOver (Spec (.of K))], f.HasDMLProperty K

theorem quasiProjectiveDMLConjectureAt_def (K : Type u) [Field K] [CharZero K] :
    QuasiProjectiveDMLConjectureAt K =
      ∀ (X : Scheme.{u}) [X.Over (Spec (.of K))] [IsQuasiProjective (X ↘ Spec (.of K))]
        (f : X ⟶ X) [f.IsOver (Spec (.of K))], f.HasDMLProperty K := rfl

@[grind =]
theorem quasiProjectiveDMLConjectureAt_iff (K : Type u) [Field K] [CharZero K] :
    QuasiProjectiveDMLConjectureAt K ↔
      ∀ (X : Scheme.{u}) [X.Over (Spec (.of K))] [IsQuasiProjective (X ↘ Spec (.of K))]
        (f : X ⟶ X) [f.IsOver (Spec (.of K))], f.HasDMLProperty K := Iff.rfl

/-- The **Global Characteristic-Zero Dynamical Mordell–Lang Conjecture** across all fields
`K : Type u` of characteristic zero for arbitrary quasi-projective `K`-schemes. -/
def QuasiProjectiveDMLConjecture : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K], QuasiProjectiveDMLConjectureAt K

theorem quasiProjectiveDMLConjecture_def :
    QuasiProjectiveDMLConjecture.{u} =
      ∀ (K : Type u) [Field K] [CharZero K], QuasiProjectiveDMLConjectureAt K := rfl

@[grind =]
theorem quasiProjectiveDMLConjecture_iff :
    QuasiProjectiveDMLConjecture.{u} ↔
      ∀ (K : Type u) [Field K] [CharZero K], QuasiProjectiveDMLConjectureAt K := Iff.rfl

/-- `QuasiProjectiveDMLConjecture` implies the integral-variety `GhiocaTuckerDMLConjecture`. -/
theorem QuasiProjectiveDMLConjecture.toGhiocaTucker (h : QuasiProjectiveDMLConjecture.{u}) :
    GhiocaTuckerDMLConjecture.{u} :=
  fun K _ _ X _ _ f _ ↦ h K X f

/-- The **Ghioca–Scanlon Dynamical Mordell–Lang Conjecture** (`[BGT16, Conjecture 13.2.0.1]`) over
a fixed field `K` of prime characteristic `p`: for every quasi-projective `K`-scheme `X`
(`[IsQuasiProjective (X ↘ Spec (.of K))]`) and every `K`-endomorphism `f : X ⟶ X`,
`f.HasCharPDMLProperty p K` holds. -/
@[nolint unusedArguments]
def GhiocaScanlonConjectureAt (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [CharP K p] : Prop :=
  ∀ (X : Scheme.{u}) [X.Over (Spec (.of K))] [IsQuasiProjective (X ↘ Spec (.of K))]
    (f : X ⟶ X) [f.IsOver (Spec (.of K))], f.HasCharPDMLProperty p K

theorem ghiocaScanlonConjectureAt_def (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [CharP K p] :
    GhiocaScanlonConjectureAt p K =
      ∀ (X : Scheme.{u}) [X.Over (Spec (.of K))] [IsQuasiProjective (X ↘ Spec (.of K))]
        (f : X ⟶ X) [f.IsOver (Spec (.of K))], f.HasCharPDMLProperty p K := rfl

@[grind =]
theorem ghiocaScanlonConjectureAt_iff (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [CharP K p] :
    GhiocaScanlonConjectureAt p K ↔
      ∀ (X : Scheme.{u}) [X.Over (Spec (.of K))] [IsQuasiProjective (X ↘ Spec (.of K))]
        (f : X ⟶ X) [f.IsOver (Spec (.of K))], f.HasCharPDMLProperty p K := Iff.rfl

/-- The **Global Ghioca–Scanlon Conjecture** across all prime characteristics `p` and all fields
`K : Type u` of characteristic `p`. -/
def GhiocaScanlonConjecture : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [CharP K p], GhiocaScanlonConjectureAt p K

theorem ghiocaScanlonConjecture_def :
    GhiocaScanlonConjecture.{u} =
      ∀ (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [CharP K p],
        GhiocaScanlonConjectureAt p K := rfl

@[grind =]
theorem ghiocaScanlonConjecture_iff :
    GhiocaScanlonConjecture.{u} ↔
      ∀ (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [CharP K p],
        GhiocaScanlonConjectureAt p K := Iff.rfl

end Scheme

/-! ### 5. Unconditional `p`-Set Separation Witness for Lech's Characteristic-`2` Return Set -/

section LechPSetWitness

/-- Exact characterization of Lech's characteristic-`2` return set: for every `n : ℕ`,
`(T + 1)^n - T^n - 1 = 0` in `𝔽₂(T)` if and only if `n` is a power of `2` (`∃ k : ℕ, n = 2 ^ k`). -/
theorem lechZeroSet_eq_range_pow_two :
    {n : ℕ | (RatFunc.X + 1 : RatFunc (ZMod 2)) ^ n -
      (RatFunc.X : RatFunc (ZMod 2)) ^ n - 1 = 0} = Set.range fun k : ℕ ↦ 2 ^ k := by
  have hinj := IsFractionRing.injective (Polynomial (ZMod 2)) (RatFunc (ZMod 2))
  have hX : algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) Polynomial.X = RatFunc.X := rfl
  have hmem_iff (n : ℕ) :
      ((RatFunc.X + 1 : RatFunc (ZMod 2)) ^ n - (RatFunc.X : RatFunc (ZMod 2)) ^ n - 1 = 0) ↔
      (Polynomial.X + 1 : Polynomial (ZMod 2)) ^ n = Polynomial.X ^ n + 1 := by
    rw [sub_eq_zero, sub_eq_iff_eq_add']
    exact ⟨fun h ↦ hinj (by simpa only [map_add, map_pow, map_one, hX] using h), fun h ↦ by
      simpa only [map_add, map_pow, map_one, hX] using
        congrArg (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2))) h⟩
  ext n
  simp only [Set.mem_ofPred_eq, hmem_iff, Set.mem_range]
  refine ⟨fun hn ↦ ?_, ?_⟩
  · have hn0 : n ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun f : Polynomial (ZMod 2) ↦ f.coeff 0) (h0 ▸ hn)
      simp at hc
    obtain ⟨k, m, hm_odd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn0
    rcases eq_or_ne m 1 with rfl | hm_ne
    · exact ⟨k, (Nat.mul_one _).symm⟩
    · exfalso
      have hm_gt : 1 < m := Nat.lt_of_le_of_ne hm_odd.pos hm_ne.symm
      have hpow : (Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (2 ^ k * m) =
          (Polynomial.X ^ (2 ^ k) + 1) ^ m := by
        rw [pow_mul, add_pow_char_pow (Polynomial.X : Polynomial (ZMod 2)) 1 2 k, one_pow]
      have hcoeff := congrArg (fun f : Polynomial (ZMod 2) ↦ f.coeff (2 ^ k)) (hpow ▸ hn)
      have hlhs : ((Polynomial.X ^ (2 ^ k) + 1 : Polynomial (ZMod 2)) ^ m).coeff (2 ^ k) =
          (m : ZMod 2) := by
        have hexp := Commute.add_pow (Commute.one_right (Polynomial.X ^ (2 ^ k) :
          Polynomial (ZMod 2))) m
        rw [hexp, Polynomial.finsetSum_coeff]
        rw [Finset.sum_eq_single 1]
        · simp
        · intro b _ hb
          rcases Nat.eq_zero_or_pos b with rfl | hb_pos
          · have hne : 2 ^ k ≠ 0 := ne_of_gt (Nat.pow_pos (by omega))
            rw [pow_zero, one_pow, mul_one, Polynomial.coeff_mul_natCast, Polynomial.coeff_one,
              ite_eq_right hne, zero_mul]
          · have hb2 : 2 ≤ b := by omega
            rw [← pow_mul, one_pow, mul_one, Polynomial.coeff_mul_natCast, Polynomial.coeff_X_pow]
            have hne : 2 ^ k ≠ 2 ^ k * b := by
              have : 2 ^ k < 2 ^ k * b := lt_mul_of_one_lt_right (Nat.pow_pos (by omega)) hb2
              omega
            rw [ite_eq_right hne, zero_mul]
        · intro hmem
          exact absurd (Finset.mem_range.mpr (by omega)) hmem
      have hrhs : (Polynomial.X ^ (2 ^ k * m) + 1 : Polynomial (ZMod 2)).coeff (2 ^ k) = 0 := by
        have hne0 : 2 ^ k ≠ 0 := ne_of_gt (Nat.pow_pos (by omega))
        have hlt : 2 ^ k < 2 ^ k * m := lt_mul_of_one_lt_right (Nat.pow_pos (by omega)) hm_gt
        rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right (ne_of_lt hlt),
          Polynomial.coeff_one, ite_eq_right hne0, add_zero]
      rw [hlhs, hrhs] at hcoeff
      obtain ⟨r, rfl⟩ := hm_odd
      have hcast : ((2 * r + 1 : ℕ) : ZMod 2) = 1 := by push_cast; ring_nf; rfl
      exact one_ne_zero (hcast ▸ hcoeff)
  · rintro ⟨k, rfl⟩
    rw [add_pow_char_pow (Polynomial.X : Polynomial (ZMod 2)) 1 2 k, one_pow]

/-- Lech's characteristic-`2` return set `{n | (T + 1)^n - T^n - 1 = 0}` in `𝔽₂(T)` is a `2`-set
(hence satisfies `IsFiniteUnionArithProgOrPSet 2`), even though it is not a finite union of
arithmetic progressions. -/
theorem isPSet_lechZeroSet :
    IsPSet 2 {n : ℕ | (RatFunc.X + 1 : RatFunc (ZMod 2)) ^ n -
      (RatFunc.X : RatFunc (ZMod 2)) ^ n - 1 = 0} ∧
    IsFiniteUnionArithProgOrPSet 2 {n : ℕ | (RatFunc.X + 1 : RatFunc (ZMod 2)) ^ n -
      (RatFunc.X : RatFunc (ZMod 2)) ^ n - 1 = 0} ∧
    ¬ IsFiniteUnionArithProg {n : ℕ | (RatFunc.X + 1 : RatFunc (ZMod 2)) ^ n -
      (RatFunc.X : RatFunc (ZMod 2)) ^ n - 1 = 0} := by
  have hp : IsPSet 2 (Set.range fun k : ℕ ↦ 2 ^ k) := by
    refine ⟨1, Nat.zero_lt_one, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ one_ne_zero, ?_⟩
    ext x
    simp only [mem_pSetRaw_iff, Fin.sum_univ_one, one_mul, Set.mem_image, Set.mem_range]
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨2 ^ n 0, ⟨n 0, rfl⟩, by simpa using hn⟩,
      fun ⟨_, ⟨k, rfl⟩, hx⟩ ↦ ⟨fun _ ↦ k, by simpa using hx⟩⟩
  rw [← lechZeroSet_eq_range_pow_two] at hp
  exact ⟨hp, hp.toIsFiniteUnionArithProgOrPSet, not_isFiniteUnionArithProg_lechZeroSet⟩

end LechPSetWitness

end AlgebraicGeometry

end
