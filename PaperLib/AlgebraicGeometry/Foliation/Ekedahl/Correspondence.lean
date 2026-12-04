module

public import PaperLib.AlgebraicGeometry.Foliation.Ekedahl.Quotient
public import PaperLib.AlgebraicGeometry.Foliation.RankJacobson
public import PaperLib.AlgebraicGeometry.Morphisms.Separable

import PaperLib.AlgebraicGeometry.AlgebraicCycle.FinitePushforward
import PaperLib.AlgebraicGeometry.Positivity.RealBaseLocus
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Ekedahl's Correspondence for `p`-Closed Foliations

Over a perfect field `k` of prime characteristic `p`, this module proves **Ekedahl's
correspondence** (`\ref{ekedahl}`) relating `p`-closed tangent foliations
`ℱ : (X ↘ Spec (.of k)).TangentSubsheaf` on a normal `k`-variety `X` to height-one purely
inseparable `k`-morphisms `g : X ⟶ Z`:

1. **Function-field correspondence and Ekedahl's degree/inversion theorems**:
   - `range_functionFieldMap_quotientHom_eq`: `Set.range (quotientHom p hX ℱ).functionFieldMap =
     Derivation.invariantSubfield k (genericFiber k ℱ)`.
   - `finrank_quotientScheme`: `[K(X) : K(X / ℱ)] = p ^ ℱ.rank k`.
   - `morphismFoliation_quotientHom`:
     `morphismFoliation (Spec (.of k)) (quotientHom p hX ℱ) = ℱ`.
   - `finrank_eq_prime_pow_rank_morphismFoliation`: converse degree formula
     `[K(X) : K(Z)] = p ^ (morphismFoliation (Spec (.of k)) g).rank k`.
   - `isIso_of_isPurelyInseparableMorphism_of_isSeparableMorphism`: Zariski rigidity for separable
     purely inseparable morphisms into normal integral schemes.
   - `quotientEquivOfIsHeightOne`: canonical `k`-scheme isomorphism
     `quotientScheme p hX (morphismFoliation (Spec (.of k)) g) ≅ Z` under `X`, plus universal
     quotient descent `exists_factorThrough_quotientScheme`.
2. **`[Nontrivial]` Ekedahl witness on `𝔸¹` over `𝔽_p`**:
   - `affineLine_zmod_quotient_witness`: takes `ℱ = ⊤` on `𝔸¹_{𝔽_p}` and exhibits a
     nontrivial normal quotient `Z`, height-one purely inseparable `quotientHom p hX ⊤`,
     `[K(X) : K(Z)] = p`, and full foliation recovery
     `morphismFoliation (Spec (.of (ZMod p))) q = ⊤`.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.TangentSubsheaf.range_functionFieldMap_quotientHom_eq`,
  `AlgebraicGeometry.Scheme.Hom.TangentSubsheaf.finrank_quotientScheme`,
  `AlgebraicGeometry.Scheme.Hom.TangentSubsheaf.morphismFoliation_quotientHom`,
  `AlgebraicGeometry.Scheme.Hom.TangentSubsheaf.finrank_eq_prime_pow_rank_morphismFoliation`,
  `AlgebraicGeometry.Scheme.Hom.TangentSubsheaf.exists_factorThrough_quotientScheme`,
  `AlgebraicGeometry.Scheme.Hom.TangentSubsheaf.quotientEquivOfIsHeightOne`,
  `AlgebraicGeometry.Scheme.Hom.TangentSubsheaf.quotientHom_comp_quotientEquivOfIsHeightOne`,
  `AlgebraicGeometry.Scheme.Hom.TangentSubsheaf.quotientEquivOfIsHeightOne_inv_comp`,
  `AlgebraicGeometry.Scheme.Hom.TangentSubsheaf.isOver_quotientEquivOfIsHeightOne`
* `AlgebraicGeometry.Scheme.Hom.isIso_of_isPurelyInseparableMorphism_of_isSeparableMorphism`
* `AlgebraicGeometry.Scheme.Hom.TangentSubsheaf.affineLine_zmod_quotient_witness`
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
  TauCeti.AlgebraicGeometry
open scoped nonZeroDivisors

universe u

namespace AlgebraicGeometry.Scheme

/-! ### 1. Ekedahl's correspondence (`\ref{ekedahl}`) -/

namespace Hom.TangentSubsheaf

section EkedahlCorrespondence

variable {k : Type u} [Field k]

private lemma annihilated_germToFunctionField_eq_zero {X : Scheme.{u}} [IsIntegral X]
    [X.Over (Spec (.of k))] {p : ℕ} [Fact p.Prime] {hX : (p : Γ(X, ⊤)) = 0}
    {ℱ : (X ↘ Spec (.of k)).TangentSubsheaf} {U : X.Opens} [Nonempty U]
    (x : (annihilatedSubalgebraPresheaf p hX ℱ).sections U)
    {D : _root_.Derivation k X.functionField X.functionField} (hD : D ∈ genericFiber k ℱ) :
    D (X.germToFunctionField U (frobeniusSectionsEquiv p hX U x.1)) = 0 := by
  obtain ⟨W₀, hW₀ne, ν₀, hν₀, rfl⟩ := (mem_genericFiber_iff k).mp hD
  obtain ⟨_, ⟨W₁, hW₁, rfl⟩, hηW₁, hW₁U⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open
      (Opens.mem_inf.mpr ⟨genericPoint_mem_of_nonempty hW₀ne,
        genericPoint_mem_of_nonempty inferInstance⟩)
      (W₀ ⊓ U).isOpen
  have _ : Nonempty W₁ := ⟨⟨genericPoint X, hηW₁⟩⟩
  let ν := Derivation.restrictLE (hW₁U.trans inf_le_left) ν₀
  have hν : ν ∈ ℱ.sections W₁ := ℱ.restrictLE_mem (hW₁U.trans inf_le_left) hν₀
  rw [← Derivation.toFunctionField_restrictLE k (hW₁U.trans inf_le_left) ν₀]
  change ν.toFunctionField k (X.germToFunctionField U (frobeniusSectionsEquiv p hX U x.1)) = 0
  rw [← X.presheaf.germ_res_apply (homOfLE (hW₁U.trans inf_le_right)) (genericPoint X) hηW₁,
    Derivation.toFunctionField_germToFunctionField k ν le_rfl,
    (mem_annihilatedSubalgebraPresheaf_iff.mp x.2) W₁ (hW₁U.trans inf_le_right) ν hν,
    map_zero]

/-- Identifying the image of `(quotientHom p hX ℱ).functionFieldMap` inside `X.functionField`
with `Derivation.invariantSubfield k (genericFiber k ℱ : Set _)`. -/
theorem range_functionFieldMap_quotientHom_eq (p : ℕ) [Fact p.Prime]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
    (hX : (p : Γ(X, ⊤)) = 0) (ℱ : (X ↘ Spec (.of k)).TangentSubsheaf) :
    Set.range (quotientHom p hX ℱ).functionFieldMap =
      (_root_.Derivation.invariantSubfield k
        (genericFiber k ℱ : Set (_root_.Derivation k X.functionField X.functionField)) :
        Set X.functionField) := by
  let Sℱ := annihilatedSubalgebraPresheaf p hX ℱ
  ext f; simp only [Set.mem_range, SetLike.mem_coe, _root_.Derivation.mem_invariantSubfield_iff]
  constructor
  · rintro ⟨z, rfl⟩ D hD
    obtain ⟨_, ⟨U₁, hU₁, rfl⟩, hηU₁, _⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint X)) isOpen_univ
    let U : X.AffineZariskiSite := ⟨U₁, hU₁⟩
    have _ : Nonempty U.toOpens := ⟨⟨genericPoint X, hηU₁⟩⟩
    have _ := isDomain_frobeniusSections p hX U.toOpens
    have _ : IsDomain (Sℱ.sections U.toOpens) := Subalgebra.isDomain _
    let cov := quotientCoverChart p hX ℱ U
    have _ := isOpenImmersion_quotientCoverChart p hX ℱ U
    have _ : IsDominant cov := inferInstance
    let _ : Algebra (Sℱ.sections U.toOpens)
        (Spec (.of (Sℱ.sections U.toOpens))).functionField :=
      (specToFF (Sℱ.sections U.toOpens)).toAlgebra
    have _ := isFractionRing_specToFF (Sℱ.sections U.toOpens)
    obtain ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective (A := Sℱ.sections U.toOpens)
      (cov.functionFieldMap z)
    rw [quotientHom_functionFieldMap_of_cov p hX ℱ U z a b hab.symm, div_eq_mul_inv, D.leibniz,
      annihilated_germToFunctionField_eq_zero a hD, smul_zero, add_zero, Derivation.leibniz_inv,
      annihilated_germToFunctionField_eq_zero b hD, smul_zero, smul_zero]
  · intro hf
    obtain ⟨_, ⟨U₀, hU₀, rfl⟩, hηU₀, _⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint X)) isOpen_univ
    have _ : Nonempty U₀ := ⟨⟨genericPoint X, hηU₀⟩⟩
    have _ := functionField_isFractionRing_of_isAffineOpen X U₀ hU₀
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := Γ(X, U₀)) f
    have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
    have hηDr : genericPoint X ∈ X.basicOpen b := genericPoint_mem_of_nonempty
      ((Opens.ne_bot_iff_nonempty _).mp ((basicOpen_eq_bot_iff b).not.mpr hb0)).to_subtype
    let U : X.Opens := X.basicOpen b
    have _ : Nonempty U := ⟨⟨genericPoint X, hηDr⟩⟩
    have _ : IsLocalization.Away b Γ(X, U) := hU₀.isLocalization_basicOpen b
    let _ : Algebra Γ(X, U₀) Γ(X, U) :=
      (X.presheaf.map (homOfLE (X.basicOpen_le b)).op).hom.toAlgebra
    obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := Γ(X, U)) b
    rw [RingHom.algebraMap_toAlgebra] at hu
    let s : Γ(X, U) := X.presheaf.map (homOfLE (X.basicOpen_le b)).op a * (u⁻¹ : Γ(X, U)ˣ)
    have hs_germ : X.germToFunctionField U s = f := by
      have hb_germ : X.germToFunctionField U (u : Γ(X, U)) = X.germToFunctionField U₀ b := by
        rw [hu]
        exact X.presheaf.germ_res_apply (homOfLE (X.basicOpen_le b)) (genericPoint X) hηDr b
      have ha_germ : X.germToFunctionField U
            (X.presheaf.map (homOfLE (X.basicOpen_le b)).op a) =
          X.germToFunctionField U₀ a :=
        X.presheaf.germ_res_apply (homOfLE (X.basicOpen_le b)) (genericPoint X) hηDr a
      rw [RingHom.algebraMap_toAlgebra] at hab
      rw [← hab, ← ha_germ, ← hb_germ, eq_div_iff fun h0 ↦ hb0
        (X.germToFunctionField_injective U₀ (by rw [← hb_germ, h0, map_zero])), ← map_mul]
      simp [s, mul_assoc]
    have hs_mem : (frobeniusSectionsEquiv p hX U).symm s ∈ Sℱ.sections U := by
      rw [mem_annihilatedSubalgebraPresheaf_iff]
      intro V hVU ν hν; rw [RingEquiv.apply_symm_apply]
      by_cases hVne : Nonempty V
      · have _ : Nonempty V := hVne
        apply X.germToFunctionField_injective V
        rw [map_zero, ← Derivation.toFunctionField_germToFunctionField k ν le_rfl,
          X.presheaf.germ_res_apply (homOfLE hVU) (genericPoint X) _ s, hs_germ]
        exact hf (ν.toFunctionField k) ⟨V, hVne, ν, hν, rfl⟩
      · obtain rfl : V = ⊥ :=
          Opens.ext (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hVne ⟨⟨x, hx⟩⟩)
        exact X.IsSheaf.section_ext fun _ hx ↦ False.elim hx
    let U' : X.AffineZariskiSite := ⟨U, hU₀.basicOpen b⟩
    have _ := isDomain_frobeniusSections p hX U'.toOpens
    have _ : IsDomain (Sℱ.sections U'.toOpens) := Subalgebra.isDomain _
    let cov := quotientCoverChart p hX ℱ U'
    have _ := isOpenImmersion_quotientCoverChart p hX ℱ U'
    have _ : IsDominant cov := inferInstance
    have _ := Scheme.Hom.isIso_functionFieldMap_of_isOpenImmersion cov
    let a' : Sℱ.sections U'.toOpens :=
      ⟨(frobeniusSectionsEquiv p hX U'.toOpens).symm s, hs_mem⟩
    let z := (inv cov.functionFieldMap) (specToFF (Sℱ.sections U'.toOpens) a')
    refine ⟨z, ?_⟩
    have hcov : cov.functionFieldMap z =
        specToFF (Sℱ.sections U'.toOpens) a' / specToFF (Sℱ.sections U'.toOpens) 1 := by
      change ((inv cov.functionFieldMap) ≫ cov.functionFieldMap) _ = _
      rw [IsIso.inv_hom_id, CommRingCat.id_apply, map_one, div_one]
    rw [quotientHom_functionFieldMap_of_cov p hX ℱ U' z a' 1 hcov, OneMemClass.coe_one, map_one,
      map_one, div_one, RingEquiv.apply_symm_apply, hs_germ]

/-- **Ekedahl's degree formula**: for a `p`-closed foliation `ℱ` on a `k`-variety `X`,
`[K(X) : K(X / ℱ)] = p ^ ℱ.rank k`. -/
theorem finrank_quotientScheme (p : ℕ) [Fact p.Prime] [CharP k p]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsVarietyOver k] [IsIntegral X]
    (hX : (p : Γ(X, ⊤)) = 0) {ℱ : (X ↘ Spec (.of k)).TangentSubsheaf}
    (hℱ : ℱ.IsFoliation) (hpℱ : ℱ.IsPClosed p hX) :
    let _ : Algebra (quotientScheme p hX ℱ).functionField X.functionField :=
      (quotientHom p hX ℱ).functionFieldAlgebra
    Module.finrank (quotientScheme p hX ℱ).functionField X.functionField = p ^ ℱ.rank k := by
  dsimp only
  let _ : Algebra (quotientScheme p hX ℱ).functionField X.functionField :=
    (quotientHom p hX ℱ).functionFieldAlgebra
  have _ : CharP X.functionField p :=
    charP_of_injective_algebraMap (algebraMap k X.functionField).injective p
  have _ : ExpChar X.functionField p :=
    (expChar_prime_iff X.functionField Fact.out).mpr inferInstance
  have hjac := _root_.Derivation.jacobson_finrank_eq_of_isInvolutive p (genericFiber k ℱ)
    (isInvolutive_genericFiber k hℱ.isInvolutive) (isPClosed_genericFiber k p hX hpℱ)
  let L := _root_.Derivation.invariantSubfield k
    (genericFiber k ℱ : Set (_root_.Derivation k X.functionField X.functionField))
  have hrange := range_functionFieldMap_quotientHom_eq p hX ℱ
  have hmem : ∀ z : (quotientScheme p hX ℱ).functionField,
      (quotientHom p hX ℱ).functionFieldMap z ∈ L := by
    intro z
    rw [← SetLike.mem_coe, ← hrange]
    exact Set.mem_range_self z
  let φ : (quotientScheme p hX ℱ).functionField →+* L :=
    { toFun := fun z ↦ ⟨(quotientHom p hX ℱ).functionFieldMap z, hmem z⟩
      map_one' := Subtype.ext (map_one _)
      map_zero' := Subtype.ext (map_zero _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  have hsurj : Function.Surjective φ := by
    rintro ⟨y, hy⟩
    have hy' : y ∈ Set.range (quotientHom p hX ℱ).functionFieldMap := by rw [hrange]; exact hy
    obtain ⟨z, hz⟩ := hy'
    exact ⟨z, Subtype.ext hz⟩
  let e : (quotientScheme p hX ℱ).functionField ≃+* L := RingEquiv.ofBijective φ
    ⟨fun _ _ h ↦ (quotientHom p hX ℱ).functionFieldMap.hom.injective (congrArg Subtype.val h),
     hsurj⟩
  rw [Algebra.finrank_eq_of_equiv_equiv e (RingEquiv.refl _) (by ext; rfl), hjac, rank_def]

/-- **Ekedahl's first inversion**: for a `p`-closed foliation `ℱ` on a `k`-variety `X`, the
foliation attached to the quotient morphism `quotientHom p hX ℱ` recovers `ℱ`. -/
theorem morphismFoliation_quotientHom (p : ℕ) [Fact p.Prime] [CharP k p]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsVarietyOver k] [IsIntegral X]
    (hX : (p : Γ(X, ⊤)) = 0) {ℱ : (X ↘ Spec (.of k)).TangentSubsheaf}
    (hℱ : ℱ.IsFoliation) (hpℱ : ℱ.IsPClosed p hX) :
    morphismFoliation (Spec (.of k)) (quotientHom p hX ℱ) = ℱ := by
  have _ : CharP X.functionField p :=
    charP_of_injective_algebraMap (algebraMap k X.functionField).injective p
  have _ : ExpChar X.functionField p :=
    (expChar_prime_iff X.functionField Fact.out).mpr inferInstance
  have hgen : genericFiber k (morphismFoliation (Spec (.of k)) (quotientHom p hX ℱ)) =
      genericFiber k ℱ := by
    rw [genericFiber_morphismFoliation, range_functionFieldMap_quotientHom_eq]
    exact (_root_.Derivation.jacobson_eq_annihilator_of_isInvolutive p (genericFiber k ℱ)
      (isInvolutive_genericFiber k hℱ.isInvolutive) (isPClosed_genericFiber k p hX hpℱ)).symm
  conv_lhs =>
    rw [← ofGenericSubspace_genericFiber k (isQuasicoherent_morphismFoliation k _)
      (isSaturated_morphismFoliation (Spec (.of k)) _), hgen]
  exact ofGenericSubspace_genericFiber k hℱ.isQuasicoherent hℱ.isSaturated

/-- Right cancellation for finiteness along a surjective morphism `φ₁ : W ⟶ V` over `B`. -/
lemma isFinite_right_of_comp {W V T B : Scheme.{u}}
    (φ₁ : W ⟶ V) (φ₂ : V ⟶ T) (φ₃ : W ⟶ T) (ψ : T ⟶ B)
    (hcomp : φ₁ ≫ φ₂ = φ₃) [Surjective φ₁] [IsFinite φ₃]
    [LocallyOfFiniteType (φ₂ ≫ ψ)] [IsSeparated (φ₂ ≫ ψ)] : IsFinite φ₂ := by
  have _ : LocallyOfFiniteType φ₂ := locallyOfFiniteType_of_comp φ₂ ψ
  have _ : IsSeparated φ₂ := IsSeparated.of_comp (f := φ₂) (g := ψ)
  have _ : UniversallyClosed (φ₁ ≫ φ₂) := by rw [hcomp]; infer_instance
  have _ : UniversallyClosed φ₂ := UniversallyClosed.of_comp_surjective φ₁ φ₂
  have _ : IsProper φ₂ := ⟨⟩
  have _ : LocallyQuasiFinite φ₂ :=
    LocallyQuasiFinite.of_finite_preimage_singleton φ₂ fun y ↦ by
      have hpre : φ₂ ⁻¹' {y} = φ₁ '' (φ₃ ⁻¹' {y}) := by
        rw [← Set.image_preimage_eq (φ₂ ⁻¹' {y}) φ₁.surjective,
          ← Set.preimage_comp, ← TopCat.coe_comp, ← Scheme.Hom.comp_base, hcomp]
      rw [hpre]; exact (φ₃.finite_preimage_singleton y).image φ₁
  rw [IsFinite.iff_isProper_and_locallyQuasiFinite]; exact ⟨inferInstance, inferInstance⟩

/-- Surjectivity of a Frobenius factor `h : V ⟶ W` when `g ≫ h = W.frobenius p hW`. -/
lemma surjective_right_of_comp_frobenius {W V : Scheme.{u}} (p : ℕ) [Fact p.Prime]
    (hW : (p : Γ(W, ⊤)) = 0) {g : W ⟶ V} {h : V ⟶ W} (hgh : g ≫ h = W.frobenius p hW) :
    Surjective h :=
  ⟨Function.Surjective.of_comp (f := h.base) (g := g.base) (by
    rw [← TopCat.coe_comp, ← Scheme.Hom.comp_base, hgh, Scheme.frobenius_base]
    exact Function.surjective_id)⟩

/-- **Converse Ekedahl degree formula**: for any height-one purely inseparable `k`-morphism
`g : X ⟶ Z` between `k`-varieties,
`[K(X) : K(Z)] = p ^ (morphismFoliation (Spec (.of k)) g).rank k`. -/
theorem finrank_eq_prime_pow_rank_morphismFoliation (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    {X Z : Scheme.{u}} [Scheme.Over X (Spec (.of k))]
    [Scheme.Over Z (Spec (.of k))] [IsVarietyOver (X := X) k]
    [IsIntegral X] [IsIntegral Z] (hX : (p : Γ(X, ⊤)) = 0)
    (g : X ⟶ Z) [g.IsOver (Spec (.of k))] (hg : g.IsHeightOnePurelyInseparable p hX) :
    let _ : IsDominant g := hg.1.isDominant
    let _ : Algebra Z.functionField X.functionField := g.functionFieldAlgebra
    Module.finrank Z.functionField X.functionField =
      p ^ (morphismFoliation (Spec (.of k)) g).rank k := by
  dsimp only
  have _ : Surjective g := hg.1.2.1
  have _ : IsDominant g := hg.1.isDominant
  have _ : IsFinite g := hg.1.1
  let _ : Algebra Z.functionField X.functionField := g.functionFieldAlgebra
  have _ := g.finiteDimensional_functionField
  obtain ⟨h, hgh⟩ := hg.2
  have _ := surjective_right_of_comp_frobenius p hX hgh
  have _ : IsDominant h := ⟨h.surjective.denseRange⟩
  let L : IntermediateField k X.functionField := (g.functionFieldAlgHom k).fieldRange
  let e : Z.functionField ≃ₐ[k] L :=
    AlgEquiv.ofInjective (g.functionFieldAlgHom k) (Scheme.Hom.functionFieldAlgHom_injective k g)
  have hcomp : (algebraMap L X.functionField).comp e.toRingHom =
      (RingEquiv.refl X.functionField).toRingHom.comp
        (algebraMap Z.functionField X.functionField) := by
    ext z; change (e z : X.functionField) = g.functionFieldMap z
    exact (AlgEquiv.ofInjective_apply (g.functionFieldAlgHom k) _ z).trans
      (Scheme.Hom.functionFieldAlgHom_apply k g z)
  have hfin_eq : Module.finrank Z.functionField X.functionField =
      Module.finrank L X.functionField :=
    Algebra.finrank_eq_of_equiv_equiv e.toRingEquiv (RingEquiv.refl _) hcomp
  have _ : FiniteDimensional L X.functionField :=
    Module.finite_of_finrank_pos (hfin_eq ▸ Module.finrank_pos)
  have _ : CharP X.functionField p :=
    charP_of_injective_algebraMap (algebraMap k X.functionField).injective p
  have _ : ExpChar X.functionField p := (expChar_prime_iff X.functionField hp.out).mpr inferInstance
  have hpow : ∀ z : X.functionField, z ^ p ∈ L := fun z ↦
    ⟨h.functionFieldMap z, by
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Scheme.Hom.functionFieldAlgHom_apply]
      change g.functionFieldMap (h.functionFieldMap z) = z ^ p
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.functionFieldMap_comp,
        Scheme.Hom.functionFieldMap_congr hgh, frobenius_functionFieldMap_apply]⟩
  have hL_eq : (L : Set X.functionField) = Set.range g.functionFieldMap := by
    ext y
    dsimp only [L]
    rw [SetLike.mem_coe, AlgHom.mem_fieldRange, Set.mem_range]
    simp only [Scheme.Hom.functionFieldAlgHom_apply]
  rw [hfin_eq, _root_.Derivation.finrank_eq_prime_pow_annihilatorSubmodule p L hpow,
    rank_def, genericFiber_morphismFoliation, hL_eq]

private noncomputable def factorThroughQuotientData (p : ℕ) [Fact p.Prime]
    [CharP k p] [PerfectRing k p] {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of k))]
    [Scheme.Over Y (Spec (.of k))] [IsIntegral X] (hX : (p : Γ(X, ⊤)) = 0)
    (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [IsAffineHom f] :
    let ℱ := morphismFoliation (Spec (.of k)) f
    {f₂ : quotientScheme p hX ℱ ⟶ Y //
      quotientHom p hX ℱ ≫ f₂ = f ∧ f₂.IsOver (Spec (.of k))} := by
  intro ℱ
  let Z := quotientScheme p hX ℱ; let g := quotientHom p hX ℱ
  let Sℱ := annihilatedSubalgebraPresheaf p hX ℱ
  let Q_V (V : Y.affineOpens) : Z.Opens := quotientFactor p hX ℱ ⁻¹ᵁ (f ⁻¹ᵁ V.1)
  have hcov_Z : (⨆ V : Y.affineOpens, Q_V V) = ⊤ := by
    apply Opens.ext; rw [Opens.coe_iSup]
    have heq : (⋃ V : Y.affineOpens, (Q_V V : Set Z)) =
        (quotientFactor p hX ℱ ≫ f).base ⁻¹' (⋃ V : Y.affineOpens, (V.1 : Set Y)) := by
      ext z; simp [Q_V]
    rw [heq, ← Opens.coe_iSup, iSup_affineOpens_eq_top Y]; rfl
  let 𝒱 := Z.openCoverOfIsOpenCover Q_V hcov_Z
  let liftRing (V : Y.affineOpens) : Γ(Y, V.1) →+* Sℱ.sections (f ⁻¹ᵁ V.1) :=
    { toFun := fun y ↦ ⟨(frobeniusSectionsEquiv p hX (f ⁻¹ᵁ V.1)).symm (f.app V.1 y),
        fun W hWU ν hν ↦ by
          rw [RingEquiv.apply_symm_apply, ← CommRingCat.comp_apply, f.app_eq_appLE,
            Scheme.Hom.appLE_map]
          exact (mem_morphismFoliation_iff (Spec (.of k)) f).mp hν W le_rfl V.1 hWU y⟩
      map_one' := Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_mul' := fun _ _ ↦ Subtype.ext (by simp)
      map_add' := fun _ _ ↦ Subtype.ext (by simp) }
  let toChart (V : Y.affineOpens) :
      (Q_V V : Scheme) ⟶ Spec (.of (Sℱ.sections (f ⁻¹ᵁ V.1))) :=
    have hV : IsAffineOpen V.1 := V.2
    let U : X.AffineZariskiSite := ⟨f ⁻¹ᵁ V.1, hV.preimage f⟩
    have _ := isOpenImmersion_quotientCoverChart p hX ℱ U
    IsOpenImmersion.lift (quotientCoverChart p hX ℱ U) (Q_V V).ι (by
      rw [Opens.range_ι]
      have hpre : (Q_V V : Set Z) = ((quotientCoverChart p hX ℱ U).opensRange : Set Z) :=
        congrArg SetLike.coe (quotientFactor_preimage p hX ℱ U)
      rw [hpre, Scheme.Hom.coe_opensRange])
  let piece (V : Y.affineOpens) : (Q_V V : Scheme) ⟶ Y :=
    have hV : IsAffineOpen V.1 := V.2
    toChart V ≫ Spec.map (CommRingCat.ofHom (liftRing V)) ≫ hV.fromSpec
  let liftG (V : Y.affineOpens) : (f ⁻¹ᵁ V.1 : Scheme) ⟶ (Q_V V : Scheme) :=
    IsOpenImmersion.lift (Q_V V).ι ((f ⁻¹ᵁ V.1).ι ≫ g) (by
      rintro _ ⟨x, rfl⟩
      rw [Opens.range_ι]
      change (f ⁻¹ᵁ V.1).ι x ∈ g ⁻¹ᵁ Q_V V
      rw [quotientHom_preimage_quotientFactor_preimage]; exact x.2)
  have hliftG (V : Y.affineOpens) : liftG V ≫ (Q_V V).ι = (f ⁻¹ᵁ V.1).ι ≫ g :=
    IsOpenImmersion.lift_fac _ _ _
  have hpiece_g (V : Y.affineOpens) : liftG V ≫ piece V = (f ⁻¹ᵁ V.1).ι ≫ f := by
    have hV : IsAffineOpen V.1 := V.2
    let U : X.AffineZariskiSite := ⟨f ⁻¹ᵁ V.1, hV.preimage f⟩
    have _ := isOpenImmersion_quotientCoverChart p hX ℱ U
    have htoChart : toChart V ≫ quotientCoverChart p hX ℱ U = (Q_V V).ι :=
      IsOpenImmersion.lift_fac _ _ _
    rw [← cancel_epi (frobeniusChartIso p hX U).hom]
    have hto : liftG V ≫ toChart V ≫ quotientCoverChart p hX ℱ U = U.toOpens.ι ≫ g := by
      rw [htoChart, hliftG]
    have h1 := quotientHom_chart_comp p hX ℱ U; rw [Sℱ.sectionsPresheafι_app] at h1
    have hg_to : (frobeniusChartIso p hX U).hom ≫ liftG V ≫ toChart V =
        Spec.map (CommRingCat.ofHom (Sℱ.sections U.toOpens).val.toRingHom) := by
      rw [← cancel_mono (quotientCoverChart p hX ℱ U), Category.assoc, Category.assoc, hto,
        ← Category.assoc]
      change ((frobeniusChartIso p hX U).hom ≫ U.toOpens.ι) ≫ quotientHom p hX ℱ =
        Spec.map (CommRingCat.ofHom (Sℱ.sections U.toOpens).val.toRingHom) ≫
          quotientCoverChart p hX ℱ U
      rw [Category.assoc, h1]; rfl
    rw [show (frobeniusChartIso p hX U).hom ≫ liftG V ≫ piece V =
        ((frobeniusChartIso p hX U).hom ≫ liftG V ≫ toChart V) ≫
          Spec.map (CommRingCat.ofHom (liftRing V)) ≫ hV.fromSpec by
        simp only [piece, Category.assoc],
      hg_to, ← Category.assoc (Spec.map _), ← Spec.map_comp]
    have hring : CommRingCat.ofHom (liftRing V) ≫
        CommRingCat.ofHom (Sℱ.sections U.toOpens).val.toRingHom = f.app V.1 ≫
        (frobeniusSectionsEquiv p hX U.toOpens).symm.toCommRingCatIso.hom :=
      ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
    rw [hring, Spec.map_comp_assoc, f.app_eq_appLE,
      IsAffineOpen.SpecMap_appLE_fromSpec f hV U.2 le_rfl]
    have hfrom : (frobeniusChartIso p hX U).hom ≫ U.toOpens.ι =
        Spec.map (frobeniusSectionsEquiv p hX U.toOpens).symm.toCommRingCatIso.hom ≫
          U.2.fromSpec := by
      rw [frobeniusChartIso_hom, Category.assoc, U.2.isoSpec_inv_ι]
    rw [← Category.assoc, ← hfrom, Category.assoc]
  have hcompat' (V₁ V₂ : Y.affineOpens) :
      pullback.fst (Q_V V₁).ι (Q_V V₂).ι ≫ piece V₁ =
        pullback.snd (Q_V V₁).ι (Q_V V₂).ι ≫ piece V₂ := by
    let P := pullback (Q_V V₁).ι (Q_V V₂).ι
    by_cases hP : Nonempty P
    · let j : P ⟶ Z := pullback.fst (Q_V V₁).ι (Q_V V₂).ι ≫ (Q_V V₁).ι
      have _ : IsOpenImmersion j :=
        MorphismProperty.comp_mem @IsOpenImmersion _ _ inferInstance inferInstance
      have _ : IsIntegral P := isIntegral_of_isOpenImmersion j
      have _ : IsReduced P := inferInstance
      let W : X.Opens := g ⁻¹ᵁ j.opensRange
      let gW : (W : Scheme) ⟶ P := IsOpenImmersion.lift j (W.ι ≫ g) (by
        rintro _ ⟨x, rfl⟩; exact x.2)
      have hgW_fac : gW ≫ j = W.ι ≫ g := IsOpenImmersion.lift_fac _ _ _
      have _ : Surjective gW := ⟨fun y ↦ by
        obtain ⟨x, hx⟩ := g.surjective (j y)
        have hxW : x ∈ W := by change g x ∈ j.opensRange; exact ⟨y, hx.symm⟩
        let xW : (W : Scheme) := ⟨x, hxW⟩
        refine ⟨xW, j.isOpenEmbedding.injective ?_⟩
        change (gW ≫ j) xW = j y
        rw [hgW_fac]; exact hx⟩
      have _ : Epi gW := epi_of_surjective_of_isReduced gW
      have hW₁ : W ≤ f ⁻¹ᵁ V₁.1 := by
        intro x ⟨y, hy⟩
        rw [← quotientHom_preimage_quotientFactor_preimage p hX ℱ (f ⁻¹ᵁ V₁.1)]
        change g x ∈ Q_V V₁
        rw [← hy]
        exact (pullback.fst (Q_V V₁).ι (Q_V V₂).ι y).2
      have hW₂ : W ≤ f ⁻¹ᵁ V₂.1 := by
        intro x ⟨y, hy⟩
        rw [← quotientHom_preimage_quotientFactor_preimage p hX ℱ (f ⁻¹ᵁ V₂.1)]
        change g x ∈ Q_V V₂
        rw [← hy, show j y = (Q_V V₂).ι (pullback.snd (Q_V V₁).ι (Q_V V₂).ι y) from
          congrArg (fun φ : P ⟶ Z ↦ φ y)
            (pullback.condition (f := (Q_V V₁).ι) (g := (Q_V V₂).ι))]
        exact (pullback.snd (Q_V V₁).ι (Q_V V₂).ι y).2
      have hg₁ : gW ≫ pullback.fst (Q_V V₁).ι (Q_V V₂).ι =
          X.homOfLE hW₁ ≫ liftG V₁ := by
        rw [← cancel_mono (Q_V V₁).ι, Category.assoc, Category.assoc,
          show pullback.fst (Q_V V₁).ι (Q_V V₂).ι ≫ (Q_V V₁).ι = j from rfl,
          hgW_fac, hliftG V₁, Scheme.homOfLE_ι_assoc]
      have hg₂ : gW ≫ pullback.snd (Q_V V₁).ι (Q_V V₂).ι =
          X.homOfLE hW₂ ≫ liftG V₂ := by
        rw [← cancel_mono (Q_V V₂).ι, Category.assoc, Category.assoc,
          show pullback.snd (Q_V V₁).ι (Q_V V₂).ι ≫ (Q_V V₂).ι = j from
            pullback.condition.symm,
          hgW_fac, hliftG V₂, Scheme.homOfLE_ι_assoc]
      apply (cancel_epi gW).mp
      calc
        gW ≫ pullback.fst (Q_V V₁).ι (Q_V V₂).ι ≫ piece V₁
          = (gW ≫ pullback.fst (Q_V V₁).ι (Q_V V₂).ι) ≫ piece V₁ :=
              (Category.assoc _ _ _).symm
        _ = X.homOfLE hW₁ ≫ (liftG V₁ ≫ piece V₁) := by rw [hg₁, Category.assoc]
        _ = (X.homOfLE hW₁ ≫ (f ⁻¹ᵁ V₁.1).ι) ≫ f := by
              rw [hpiece_g V₁, Category.assoc]
        _ = (X.homOfLE hW₂ ≫ (f ⁻¹ᵁ V₂.1).ι) ≫ f := by
              rw [Scheme.homOfLE_ι, Scheme.homOfLE_ι]
        _ = X.homOfLE hW₂ ≫ (liftG V₂ ≫ piece V₂) := by
              rw [Category.assoc, ← hpiece_g V₂]
        _ = (gW ≫ pullback.snd (Q_V V₁).ι (Q_V V₂).ι) ≫ piece V₂ := by
          rw [← Category.assoc, ← hg₂]
        _ = gW ≫ pullback.snd (Q_V V₁).ι (Q_V V₂).ι ≫ piece V₂ := Category.assoc _ _ _
    · have _ : IsEmpty P := not_nonempty_iff.mp hP
      exact Scheme.Hom.ext (by ext x; exact False.elim (hP ⟨x⟩)) fun _ ↦
        ConcreteCategory.hom_ext _ _ fun _ ↦
          (CommRingCat.subsingleton_of_isTerminal
            (P.sheaf.isTerminalOfEqEmpty (Opens.ext (Set.eq_empty_of_isEmpty _)))).elim _ _
  have hcompat (V₁ V₂ : 𝒱.I₀) :
      pullback.fst (𝒱.f V₁) (𝒱.f V₂) ≫ piece V₁ =
        pullback.snd (𝒱.f V₁) (𝒱.f V₂) ≫ piece V₂ := hcompat' V₁ V₂
  let f₂ : Z ⟶ Y := 𝒱.glueMorphisms piece hcompat
  have hgf₂_piece (V : Y.affineOpens) :
      (f ⁻¹ᵁ V.1).ι ≫ g ≫ f₂ = (f ⁻¹ᵁ V.1).ι ≫ f := by
    rw [← Category.assoc, ← hliftG V, Category.assoc,
      show (Q_V V).ι ≫ f₂ = piece V from 𝒱.ι_glueMorphisms piece hcompat V, hpiece_g V]
  have hgf₂ : g ≫ f₂ = f := by
    have hcov_X : (⨆ V : Y.affineOpens, f ⁻¹ᵁ V.1) = ⊤ := by
      apply Opens.ext; rw [Opens.coe_iSup]
      have heq : (⋃ V : Y.affineOpens, (f ⁻¹ᵁ V.1 : Set X)) =
          f.base ⁻¹' (⋃ V : Y.affineOpens, (V.1 : Set Y)) := by ext; simp
      rw [heq, ← Opens.coe_iSup, iSup_affineOpens_eq_top Y]; rfl
    exact Scheme.Cover.hom_ext (X.openCoverOfIsOpenCover _ hcov_X) _ _ fun V ↦ hgf₂_piece V
  have _ : Epi g := epi_of_surjective_of_isReduced g
  refine ⟨f₂, hgf₂, ⟨by
    rw [← cancel_epi g, ← Category.assoc, hgf₂,
      (Scheme.Hom.isOver_iff (S := Spec (.of k))).mp ‹f.IsOver _›,
      (Scheme.Hom.isOver_iff (S := Spec (.of k))).mp (isOver_quotientHom p hX ℱ)]⟩⟩

/-- **Universal factorization through the quotient scheme**: any affine `k`-morphism `f : X ⟶ Y`
between `k`-varieties factors uniquely as `quotientHom p hX ℱ ≫ f₂ = f` for a `k`-morphism
`f₂ : X / ℱ ⟶ Y` where `ℱ = morphismFoliation (Spec (.of k)) f`. -/
theorem exists_factorThrough_quotientScheme (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
    [IsIntegral X]
    (hX : (p : Γ(X, ⊤)) = 0) (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [IsAffineHom f] :
    let ℱ := morphismFoliation (Spec (.of k)) f
    ∃ f₂ : quotientScheme p hX ℱ ⟶ Y,
      quotientHom p hX ℱ ≫ f₂ = f ∧ f₂.IsOver (Spec (.of k)) :=
  let d := factorThroughQuotientData (k := k) p hX f
  ⟨d.1, d.2⟩

/-- A separable purely inseparable morphism from an integral scheme into a normal integral scheme
is an isomorphism. -/
theorem
    _root_.AlgebraicGeometry.Scheme.Hom.isIso_of_isPurelyInseparableMorphism_of_isSeparableMorphism
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsNormalScheme Y] (f : X ⟶ Y)
    (hf : f.IsPurelyInseparableMorphism)
    (hsep : have _ := hf.isDominant; f.IsSeparableMorphism) : IsIso f := by
  have _ : IsFinite f := hf.1; have _ : Surjective f := hf.2.1
  have _ : IsDominant f := hf.isDominant
  let _ : Algebra Y.functionField X.functionField := f.functionFieldAlgebra
  have _ : IsPurelyInseparable Y.functionField X.functionField := hf.2.2
  have _ : Algebra.IsSeparable Y.functionField X.functionField :=
    (Scheme.Hom.isSeparableMorphism_iff f).mp hsep
  have hsurj : Function.Surjective f.functionFieldMap :=
    IsPurelyInseparable.surjective_algebraMap_of_isSeparable Y.functionField X.functionField
  rw [← MorphismProperty.isomorphisms.iff,
    IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme)
      (fun V : Y.affineOpens ↦ V.1) (iSup_affineOpens_eq_top Y)]
  intro V
  rw [MorphismProperty.isomorphisms.iff, isIso_morphismRestrict_iff_isIso_app f V.2,
    ConcreteCategory.isIso_iff_bijective]
  by_cases hV : Nonempty V.1
  · have hηX : genericPoint X ∈ f ⁻¹ᵁ V.1 := by
      change f (genericPoint X) ∈ V.1; rw [f.genericPoint_eq_of_isDominant]
      exact ((genericPoint_spec Y).mem_open_set_iff V.1.isOpen).mpr
        ⟨hV.some.1, trivial, hV.some.2⟩
    have _ : Nonempty (f ⁻¹ᵁ V.1) := ⟨⟨genericPoint X, hηX⟩⟩
    have _ := IsNormalScheme.isIntegrallyClosed_of_isAffineOpen V.2
    have _ := functionField_isFractionRing_of_isAffineOpen Y V.1 V.2
    have _ := functionField_isFractionRing_of_isAffineOpen X (f ⁻¹ᵁ V.1) (V.2.preimage f)
    let _ : Algebra Γ(Y, V.1) Γ(X, f ⁻¹ᵁ V.1) := (f.app V.1).hom.toAlgebra
    have _ : Module.Finite Γ(Y, V.1) Γ(X, f ⁻¹ᵁ V.1) := f.finite_app V.1 V.2
    have _ := Algebra.IsIntegral.of_finite Γ(Y, V.1) Γ(X, f ⁻¹ᵁ V.1)
    let _ : Algebra Γ(Y, V.1) X.functionField :=
      ((X.germToFunctionField (f ⁻¹ᵁ V.1)).hom.comp (f.app V.1).hom).toAlgebra
    have _ : IsScalarTower Γ(Y, V.1) Y.functionField X.functionField := .of_algebraMap_eq fun a ↦
      (ConcreteCategory.congr_hom (f.germToFunctionField_functionFieldMap V.1) a).symm
    have _ : IsScalarTower Γ(Y, V.1) Γ(X, f ⁻¹ᵁ V.1) X.functionField :=
      .of_algebraMap_eq fun _ ↦ rfl
    exact bijective_algebraMap_of_isIntegrallyClosedIn_of_surjective_fraction
      Γ(Y, V.1) Y.functionField Γ(X, f ⁻¹ᵁ V.1) X.functionField hsurj
  · obtain hbot : V.1 = ⊥ :=
      Opens.ext (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hV ⟨⟨x, hx⟩⟩)
    have _ : Subsingleton Γ(Y, V.1) :=
      CommRingCat.subsingleton_of_isTerminal (Y.sheaf.isTerminalOfEqEmpty hbot)
    have _ : Subsingleton Γ(X, f ⁻¹ᵁ V.1) :=
      CommRingCat.subsingleton_of_isTerminal (X.sheaf.isTerminalOfEqEmpty (by rw [hbot]; rfl))
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

private noncomputable def heightOneQuotientData (p : ℕ) [hp : Fact p.Prime]
    [CharP k p] [PerfectRing k p] {X Z : Scheme.{u}} [Scheme.Over X (Spec (.of k))]
    [Scheme.Over Z (Spec (.of k))] [IsVarietyOver (X := X) k]
    [IsIntegral X] [IsIntegral Z] [IsNormalScheme Z] (hX : (p : Γ(X, ⊤)) = 0)
    (g : X ⟶ Z) [g.IsOver (Spec (.of k))] (hg : g.IsHeightOnePurelyInseparable p hX) :
    {φ : quotientScheme p hX (morphismFoliation (Spec (.of k)) g) ⟶ Z //
      IsIso φ ∧ quotientHom p hX (morphismFoliation (Spec (.of k)) g) ≫ φ = g ∧
        φ.IsOver (Spec (.of k))} := by
  have _ : Surjective g := hg.1.2.1; have _ : IsDominant g := hg.1.isDominant
  have _ : IsFinite g := hg.1.1
  let ℱ := morphismFoliation (Spec (.of k)) g
  let Q := quotientScheme p hX ℱ; let q := quotientHom p hX ℱ
  obtain ⟨φ, hqφ, hφ_over⟩ := factorThroughQuotientData (k := k) p hX g
  have _ : LocallyOfFiniteType (φ ≫ (Z ↘ Spec (.of k))) := by
    rw [(Scheme.Hom.isOver_iff (S := Spec (.of k))).mp hφ_over]; infer_instance
  have _ : IsSeparated (φ ≫ (Z ↘ Spec (.of k))) := by
    rw [(Scheme.Hom.isOver_iff (S := Spec (.of k))).mp hφ_over]; infer_instance
  have hφ_fin : IsFinite φ := isFinite_right_of_comp q φ g (Z ↘ Spec (.of k)) hqφ
  have hφ_surj : Surjective φ := ⟨Function.Surjective.of_comp (f := φ.base) (g := q.base) (by
    rw [← TopCat.coe_comp, ← Scheme.Hom.comp_base, hqφ]; exact g.surjective)⟩
  have _ : IsDominant φ := ⟨hφ_surj.1.denseRange⟩
  let _ : Algebra Z.functionField X.functionField := g.functionFieldAlgebra
  let _ : Algebra Z.functionField Q.functionField := φ.functionFieldAlgebra
  let _ : Algebra Q.functionField X.functionField := q.functionFieldAlgebra
  have _ : IsScalarTower Z.functionField Q.functionField X.functionField :=
    .of_algebraMap_eq fun z ↦ by
      change g.functionFieldMap z = q.functionFieldMap (φ.functionFieldMap z)
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.functionFieldMap_comp,
        Scheme.Hom.functionFieldMap_congr hqφ]
  have hφ_insep : φ.IsPurelyInseparableMorphism := ⟨hφ_fin, hφ_surj, fun {_} ↦ by
    have _ : IsPurelyInseparable Z.functionField X.functionField := hg.1.2.2
    exact IsPurelyInseparable.tower_bot Z.functionField Q.functionField X.functionField⟩
  have hφ_sep : φ.IsSeparableMorphism := by
    have hfinQ : Module.finrank Q.functionField X.functionField = p ^ ℱ.rank k :=
      finrank_quotientScheme p hX (isFoliation_morphismFoliation k g)
        (isPClosed_morphismFoliation (Spec (.of k)) g p hX)
    have hfinZ : Module.finrank Z.functionField X.functionField = p ^ ℱ.rank k :=
      finrank_eq_prime_pow_rank_morphismFoliation p hX g hg
    have _ := g.finiteDimensional_functionField
    have _ := φ.finiteDimensional_functionField
    have _ := q.finiteDimensional_functionField
    have hmul := Module.finrank_mul_finrank Z.functionField Q.functionField X.functionField
    rw [hfinQ, hfinZ] at hmul
    have hfin1 : Module.finrank Z.functionField Q.functionField = 1 :=
      Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos _) (hmul.trans (one_mul _).symm)
    have hlin_inj :
        Function.Injective (Algebra.ofId Z.functionField Q.functionField).toLinearMap :=
      (Algebra.ofId Z.functionField Q.functionField).injective
    have hbij : Function.Bijective (Algebra.ofId Z.functionField Q.functionField) :=
      ⟨(Algebra.ofId Z.functionField Q.functionField).injective,
       (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
         (K := Z.functionField) (V := Z.functionField) (V₂ := Q.functionField)
         (f := (Algebra.ofId Z.functionField Q.functionField).toLinearMap)
         (by rw [Module.finrank_self, hfin1])).mp hlin_inj⟩
    exact AlgEquiv.Algebra.isSeparable (AlgEquiv.ofBijective (Algebra.ofId _ _) hbij)
  exact ⟨φ,
    Scheme.Hom.isIso_of_isPurelyInseparableMorphism_of_isSeparableMorphism φ hφ_insep hφ_sep,
    hqφ, hφ_over⟩

/-- **Ekedahl's second inversion (canonical quotient equivalence)**: any height-one purely
inseparable `k`-morphism `g : X ⟶ Z` into a normal `k`-variety `Z` identifies `Z` canonically
with `quotientScheme p hX (morphismFoliation (Spec (.of k)) g)` under `X` and over
`Spec (.of k)`. -/
noncomputable def quotientEquivOfIsHeightOne (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    {X Z : Scheme.{u}} [Scheme.Over X (Spec (.of k))] [Scheme.Over Z (Spec (.of k))]
    [IsVarietyOver (X := X) k] [IsIntegral X] [IsIntegral Z]
    [IsNormalScheme Z] (hX : (p : Γ(X, ⊤)) = 0) (g : X ⟶ Z) [g.IsOver (Spec (.of k))]
    (hg : g.IsHeightOnePurelyInseparable p hX) :
    quotientScheme p hX (morphismFoliation (Spec (.of k)) g) ≅ Z :=
  let d := heightOneQuotientData (k := k) p hX g hg
  @asIso _ _ _ _ d.1 d.2.1

/-- Compatibility of `quotientEquivOfIsHeightOne` with the quotient morphism from `X`:
`quotientHom p hX (morphismFoliation (Spec (.of k)) g) ≫
  (quotientEquivOfIsHeightOne p hX g hg).hom = g`. -/
@[reassoc (attr := simp)]
theorem quotientHom_comp_quotientEquivOfIsHeightOne (p : ℕ) [Fact p.Prime] [CharP k p]
    [PerfectRing k p] {X Z : Scheme.{u}} [Scheme.Over X (Spec (.of k))]
    [Scheme.Over Z (Spec (.of k))] [IsVarietyOver (X := X) k]
    [IsIntegral X] [IsIntegral Z] [IsNormalScheme Z] (hX : (p : Γ(X, ⊤)) = 0)
    (g : X ⟶ Z) [g.IsOver (Spec (.of k))] (hg : g.IsHeightOnePurelyInseparable p hX) :
    quotientHom p hX (morphismFoliation (Spec (.of k)) g) ≫
        (quotientEquivOfIsHeightOne p hX g hg).hom = g :=
  (heightOneQuotientData (k := k) p hX g hg).2.2.1

/-- Inverse compatibility of `quotientEquivOfIsHeightOne`:
`g ≫ (quotientEquivOfIsHeightOne p hX g hg).inv =
  quotientHom p hX (morphismFoliation (Spec (.of k)) g)`. -/
@[reassoc (attr := simp)]
theorem quotientEquivOfIsHeightOne_inv_comp (p : ℕ) [Fact p.Prime] [CharP k p]
    [PerfectRing k p] {X Z : Scheme.{u}} [Scheme.Over X (Spec (.of k))]
    [Scheme.Over Z (Spec (.of k))] [IsVarietyOver (X := X) k]
    [IsIntegral X] [IsIntegral Z] [IsNormalScheme Z] (hX : (p : Γ(X, ⊤)) = 0)
    (g : X ⟶ Z) [g.IsOver (Spec (.of k))] (hg : g.IsHeightOnePurelyInseparable p hX) :
    g ≫ (quotientEquivOfIsHeightOne p hX g hg).inv =
      quotientHom p hX (morphismFoliation (Spec (.of k)) g) := by
  rw [Iso.comp_inv_eq]; exact (quotientHom_comp_quotientEquivOfIsHeightOne p hX g hg).symm

/-- `quotientEquivOfIsHeightOne` is an isomorphism of `k`-schemes. -/
instance isOver_quotientEquivOfIsHeightOne (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    {X Z : Scheme.{u}} [Scheme.Over X (Spec (.of k))] [Scheme.Over Z (Spec (.of k))]
    [IsVarietyOver (X := X) k] [IsIntegral X] [IsIntegral Z]
    [IsNormalScheme Z] (hX : (p : Γ(X, ⊤)) = 0) (g : X ⟶ Z) [g.IsOver (Spec (.of k))]
    (hg : g.IsHeightOnePurelyInseparable p hX) :
    (quotientEquivOfIsHeightOne (k := k) p hX g hg).hom.IsOver (Spec (.of k)) :=
  (heightOneQuotientData (k := k) p hX g hg).2.2.2

end EkedahlCorrespondence

/-! ### 2. `[Nontrivial]` Ekedahl quotient witness on `𝔸¹` over `𝔽_p` -/

section Witnesses

open scoped Polynomial

private lemma natCast_spec_top_eq_zero {R : Type u} [CommRing R] (p : ℕ) [CharP R p] :
    (p : Γ(Spec (.of R), ⊤)) = 0 := by
  simpa only [map_natCast, map_zero] using
    congrArg (Scheme.ΓSpecIso (.of R)).inv.hom (CharP.cast_eq_zero R p)

/-- Positive `[Nontrivial]` Ekedahl quotient witness on `𝔸¹_{𝔽_p}`: taking `ℱ = ⊤` yields
a nontrivial normal `(ZMod p)`-variety `Z = quotientScheme p hX ⊤`, a height-one purely
inseparable morphism `quotientHom p hX ⊤ : 𝔸¹_{𝔽_p} ⟶ Z` with
`[K(X) : K(Z)] = p = p ^ ⊤.rank (ZMod p)`, and
`morphismFoliation (Spec (.of (ZMod p))) (quotientHom p hX ⊤) = ⊤`. -/
theorem affineLine_zmod_quotient_witness (p : ℕ) [hp : Fact p.Prime] :
    let X : Scheme.{0} := Spec (.of (ZMod p)[X])
    let S : Scheme.{0} := Spec (.of (ZMod p))
    let _ : Scheme.Over X S :=
      ⟨Spec.map (CommRingCat.ofHom (Polynomial.C : ZMod p →+* (ZMod p)[X]))⟩
    ∃ (hX : (p : Γ(X, ⊤)) = 0),
      let Z := quotientScheme p hX (⊤ : (X ↘ S).TangentSubsheaf)
      let q := quotientHom p hX (⊤ : (X ↘ S).TangentSubsheaf)
      Nontrivial Z ∧ IsNormalScheme Z ∧ Z.IsVarietyOver (ZMod p) ∧ q.IsOver S ∧
      q.IsHeightOnePurelyInseparable p hX ∧
      (⊤ : (X ↘ S).TangentSubsheaf).rank (ZMod p) = 1 ∧
      (let _ : Algebra Z.functionField X.functionField := q.functionFieldAlgebra
       Module.finrank Z.functionField X.functionField = p) ∧
      morphismFoliation S q = ⊤ := by
  let X : Scheme.{0} := Spec (.of (ZMod p)[X])
  let S : Scheme.{0} := Spec (.of (ZMod p))
  let _ : Scheme.Over X S :=
    ⟨Spec.map (CommRingCat.ofHom (Polynomial.C : ZMod p →+* (ZMod p)[X]))⟩
  have hX : (p : Γ(X, ⊤)) = 0 := natCast_spec_top_eq_zero p
  have _ : LocallyOfFiniteType (X ↘ S) := by
    change LocallyOfFiniteType
      (Spec.map (CommRingCat.ofHom (Polynomial.C : ZMod p →+* (ZMod p)[X])))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), CommRingCat.hom_ofHom,
      ← Polynomial.algebraMap_eq, RingHom.finiteType_algebraMap]
    infer_instance
  have _ : X.IsAffineVarietyOver (ZMod p) := IsAffineVarietyOver.of_isAffine (ZMod p)
  have _ : X.IsVarietyOver (ZMod p) := inferInstance
  have _ : IsNormalScheme X := TauCeti.AlgebraicGeometry.isNormalScheme_Spec (.of (ZMod p)[X])
  let q := quotientHom p hX (⊤ : (X ↘ S).TangentSubsheaf)
  have _ : Nontrivial X := nontrivial_Spec_polynomial_zmod p
  have hZ_nontriv : Nontrivial (quotientScheme p hX (⊤ : (X ↘ S).TangentSubsheaf)) :=
    (IsUniversalHomeomorphism.isHomeomorph q).homeomorph.injective.nontrivial
  have htop_eq : (⊤ : (X ↘ S).TangentSubsheaf) = morphismFoliation S (X.frobenius p hX) :=
    (morphismFoliation_frobenius S p hX).symm
  have htop_fol : (⊤ : (X ↘ S).TangentSubsheaf).IsFoliation := by
    rw [htop_eq]; exact isFoliation_morphismFoliation (ZMod p) (X.frobenius p hX)
  have htop_pcl : (⊤ : (X ↘ S).TangentSubsheaf).IsPClosed p hX := by
    rw [htop_eq]; exact isPClosed_morphismFoliation S (X.frobenius p hX) p hX
  have hrank : (⊤ : (X ↘ S).TangentSubsheaf).rank (ZMod p) = 1 := by
    rw [rank_def, genericFiber_top, finrank_top]
    have hle : Module.finrank X.functionField
        (_root_.Derivation (ZMod p) X.functionField X.functionField) ≤ 1 := by
      let evX : _root_.Derivation (ZMod p) X.functionField X.functionField →ₗ[X.functionField]
          X.functionField :=
        { toFun := fun D ↦ D (X.germToFunctionField ⊤
            ((Scheme.ΓSpecIso (.of (ZMod p)[X])).inv Polynomial.X))
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hevX_inj : Function.Injective evX := by
        intro D₁ D₂ hD
        have hDX : D₁ (X.germToFunctionField ⊤
            ((Scheme.ΓSpecIso (.of (ZMod p)[X])).inv Polynomial.X)) =
            D₂ (X.germToFunctionField ⊤
              ((Scheme.ΓSpecIso (.of (ZMod p)[X])).inv Polynomial.X)) := hD
        have hsub : ∀ p₀ : (ZMod p)[X], D₁ (X.germToFunctionField ⊤
            ((Scheme.ΓSpecIso (.of (ZMod p)[X])).inv p₀)) =
            D₂ (X.germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of (ZMod p)[X])).inv p₀)) := by
          intro p₀; induction p₀ using Polynomial.induction_on' with
          | add f₁ f₂ hf₁ hf₂ =>
            simp only [map_add, D₁.map_add, D₂.map_add, hf₁, hf₂]
          | monomial n a =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial]
            simp only [map_mul]
            have ha : X.germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of (ZMod p)[X])).inv
                (Polynomial.C a)) = algebraMap (ZMod p) X.functionField a := by
              rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
                Scheme.baseRingToFunctionField_eq_comp_appLE (ZMod p) X ⊤, RingHom.comp_apply,
                CommRingCat.comp_apply]
              change _ = X.germToFunctionField ⊤
                ((Spec.map (CommRingCat.ofHom (Polynomial.C : ZMod p →+* (ZMod p)[X]))).appTop
                  ((Scheme.ΓSpecIso (.of (ZMod p))).inv a))
              exact congrArg (X.germToFunctionField ⊤) (ConcreteCategory.congr_hom
                (Scheme.ΓSpecIso_inv_naturality
                  (CommRingCat.ofHom (Polynomial.C : ZMod p →+* (ZMod p)[X]))) a)
            simp only [ha, D₁.leibniz, D₂.leibniz, D₁.map_algebraMap, D₂.map_algebraMap,
              smul_zero, add_zero]
            congr 1; induction n with
            | zero => simp
            | succ k ih =>
              rw [pow_succ]
              simp only [map_mul]
              rw [D₁.leibniz, D₂.leibniz, ih, hDX]
        ext z
        have _ := functionField_isFractionRing_of_isAffineOpen X ⊤ (isAffineOpen_top X)
        obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := Γ(X, ⊤)) z
        have ha₀ := hsub ((Scheme.ΓSpecIso (.of (ZMod p)[X])).hom a)
        have hb₀ := hsub ((Scheme.ΓSpecIso (.of (ZMod p)[X])).hom b)
        simp only [Iso.hom_inv_id_apply] at ha₀ hb₀
        have ha' : D₁ (algebraMap Γ(X, ⊤) X.functionField a) =
            D₂ (algebraMap Γ(X, ⊤) X.functionField a) := ha₀
        have hb' : D₁ (algebraMap Γ(X, ⊤) X.functionField b) =
            D₂ (algebraMap Γ(X, ⊤) X.functionField b) := hb₀
        rw [div_eq_mul_inv, D₁.leibniz, D₂.leibniz, Derivation.leibniz_inv,
          Derivation.leibniz_inv, ha', hb']
      simpa using LinearMap.finrank_le_finrank_of_injective hevX_inj
    have hne : (⊤ : (X ↘ S).TangentSubsheaf).rank (ZMod p) ≠ 0 := fun h0 ↦
      (affineLine_zmod_morphismFoliation_witness p).2.2.2.1
        ((rank_eq_zero_iff (ZMod p) htop_fol.isQuasicoherent htop_fol.isSaturated).mp h0)
    rw [rank_def, genericFiber_top, finrank_top] at hne; omega
  refine ⟨hX, hZ_nontriv, inferInstance, inferInstance, inferInstance,
    isHeightOnePurelyInseparable_quotientHom p hX ⊤, hrank, ?_,
    morphismFoliation_quotientHom p hX htop_fol htop_pcl⟩
  simpa [hrank] using finrank_quotientScheme p hX htop_fol htop_pcl

end Witnesses

end Hom.TangentSubsheaf

end AlgebraicGeometry.Scheme
