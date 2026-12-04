module

public import Mathlib.FieldTheory.Fixed
public import Mathlib.NumberTheory.ModularForms.Basic
public import PaperLib.NumberTheory.ModularForms.VectorValuedModular.PoincareSeparation
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Comap
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Meromorphic
public import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Sphere
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Order
public import TauCeti.FieldTheory.FunctionField.Basic
public import TauCeti.NumberTheory.ModularForms.LevelOne.FunctionField

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Defs
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Extension
import TauCeti.Analysis.Complex.Fuchsian.Cusp.Extension
import TauCeti.FieldTheory.FunctionField.Place.ConstantField
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.Existence
import TauCeti.NumberTheory.ModularForms.WithCenter

/-!
# Galois Fixed Fields and Full Point Separation on Modular Curves `X(H)`

For any finite-index subgroup `H ≤ SL(2, ℤ)` (congruence or noncongruence), this module equips
`MeromorphicFunction X(H)` with its canonical `RatFunc ℂ`-algebra and algebraic function-field
structure, proves the Galois fixed-field theorem for normal finite-index subgroups `Γ ⊴ SL(2, ℤ)`,
constructs weight-4 cusp Eisenstein series separating distinct cusps of `X(H)`, and combines cusp
separation with `PoincareSeparation` to separate every pair of distinct points of `X(H)`.

## Main declarations

* `ModularForm.ratFuncAlgHom`, `ModularForm.ratFuncAlgebra`,
  `ModularForm.isFunctionField_meromorphicFunction`,
  `ModularForm.isIntegrallyClosedIn_meromorphicFunction`: function-field structure of `M(X(H))`.
* `ModularForm.galoisAut`, `ModularForm.exists_compactifiedQuotientComap_eq_of_invariant`:
  Galois fixed-field theorem for normal finite-index `Γ ⊴ SL(2, ℤ)` and `Γ ≤ H ≤ SL(2, ℤ)`.
* `ModularForm.cuspEisenstein`, `ModularForm.exists_meromorphicFunction_separating_cusps`,
  `ModularForm.exists_meromorphicFunction_ne`: cusp and full point separation on `X(H)`.

## References

* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press, 1971, Chapter 2.
-/

public noncomputable section

open Complex Filter Function Manifold Matrix MatrixGroups ModularForm ModularGroup MulAction
  OnePoint Polynomial Real Set Subgroup Subgroup.CompactifiedQuotient Topology UpperHalfPlane
open TauCeti TauCeti.RiemannSurface TauCeti.RiemannSurface.MeromorphicFunction
  TauCeti.Subgroup.CuspDatum

open scoped Manifold MatrixGroups ModularForm Pointwise

open ModularForm

namespace PaperLib.VectorValuedModular

/-! ### 1. Canonical `RatFunc ℂ`-Algebra and Function-Field Structure -/

/-- The canonical `ℂ`-algebra embedding `ℂ(t) →ₐ[ℂ] M(X(H))` sending `t` to the pullback of `j`. -/
def ratFuncAlgHom (H : Subgroup SL(2, ℤ)) :
    RatFunc ℂ →ₐ[ℂ] MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient :=
  (Subgroup.compactifiedQuotientComap H.map_sl2zToPSL2R_le_range_psl2zToPSL2R).comp
    ModularGroup.jRatFuncEquiv.toAlgHom

theorem ratFuncAlgHom_eq_comap_jMapToSphere (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] :
    (ratFuncAlgHom H).toRingHom =
      ((MeromorphicFunction.comapₐ (jMapToSphere H) (jMapToSphere H).holomorphic
        (jMapToSphere H).nonconstant).comp
          MeromorphicFunction.ratFuncEquiv.toAlgHom).toRingHom := by
  let β := jMapToSphere H
  set φ₁ := ratFuncAlgHom H
  set φ₂ : RatFunc ℂ →ₐ[ℂ] MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient :=
    (MeromorphicFunction.comapₐ β β.holomorphic β.nonconstant).comp
      MeromorphicFunction.ratFuncEquiv.toAlgHom
  have hX : φ₁ RatFunc.X = φ₂ RatFunc.X := by
    apply Subgroup.CompactifiedQuotient.meromorphicFunction_ext
    intro z
    simp [φ₁, φ₂, β, ratFuncAlgHom, jMapToSphere_ofQuotient,
      MeromorphicFunction.coordinate_apply]
  have hpoly_hom :
      φ₁.comp (IsScalarTower.toAlgHom ℂ (Polynomial ℂ) (RatFunc ℂ)) =
        φ₂.comp (IsScalarTower.toAlgHom ℂ (Polynomial ℂ) (RatFunc ℂ)) :=
    Polynomial.algHom_ext (by simpa [RatFunc.algebraMap_X] using hX)
  have hpoly (p : Polynomial ℂ) :
      φ₁ (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) =
        φ₂ (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) :=
    AlgHom.congr_fun hpoly_hom p
  apply RingHom.ext
  intro r
  change φ₁ r = φ₂ r
  rw [← RatFunc.num_div_denom r, map_div₀, map_div₀, hpoly, hpoly]

/-- Canonical `RatFunc ℂ`-algebra structure on `MeromorphicFunction X(H)` via `ratFuncAlgHom H`. -/
instance ratFuncAlgebra (H : Subgroup SL(2, ℤ)) :
    Algebra (RatFunc ℂ) (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) :=
  (ratFuncAlgHom H).toRingHom.toAlgebra

theorem algebraMap_ratFunc_eq (H : Subgroup SL(2, ℤ)) :
    algebraMap (RatFunc ℂ) (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) =
      (ratFuncAlgHom H).toRingHom := rfl

instance isScalarTower_ratFunc (H : Subgroup SL(2, ℤ)) :
    IsScalarTower ℂ (RatFunc ℂ)
      (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) :=
  IsScalarTower.of_algebraMap_eq fun c ↦ ((ratFuncAlgHom H).commutes c).symm

instance finiteDimensional_ratFunc (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] :
    FiniteDimensional (RatFunc ℂ)
      (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) :=
  finiteDimensional_ratFunc_meromorphicFunction H rfl

theorem finrank_ratFunc_eq_index_withCenter (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] :
    Module.finrank (RatFunc ℂ) (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) =
      H.withCenter.index :=
  finrank_ratFunc_meromorphicFunction_eq_index_withCenter H rfl

/-- `MeromorphicFunction X(H)` is an algebraic function field over `ℂ`. -/
theorem isFunctionField_meromorphicFunction (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] :
    TauCeti.IsFunctionField ℂ (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) :=
  (TauCeti.isFunctionField_iff_functionField (k := ℂ)).mpr inferInstance

/-- `ℂ` is algebraically closed inside `MeromorphicFunction X(H)`. -/
theorem isIntegrallyClosedIn_meromorphicFunction (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] :
    IsIntegrallyClosedIn ℂ
      (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) := by
  have hF := isFunctionField_meromorphicFunction H
  have hne := TauCeti.Place.nonempty hF
  exact hne.elim fun P ↦ TauCeti.Place.isIntegrallyClosedIn_of_degree_eq_one P
    (TauCeti.Place.degree_eq_one_of_isAlgClosed_of_isFunctionField P hF)

/-- `MeromorphicFunction X(H)` is a separable extension of `RatFunc ℂ` (characteristic zero). -/
theorem isSeparable_ratFunc_meromorphicFunction (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] :
    Algebra.IsSeparable (RatFunc ℂ)
      (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) :=
  inferInstance

/-! ### 2. Galois Fixed-Field Theorem for Normal Finite-Index Subgroups -/

/-- If `Γ ⊴ SL(2, ℤ)`, then `Γ.map sl2zToPSL2R` is normalized by every element of
`psl2zToPSL2R.range`. -/
theorem mem_normalizer_map_sl2zToPSL2R {Γ : Subgroup SL(2, ℤ)} [Γ.Normal] (g : SL(2, ℤ)) :
    sl2zToPSL2R g ∈ normalizer ((Γ.map sl2zToPSL2R : Subgroup PSL(2, ℝ)) : Set PSL(2, ℝ)) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · rintro ⟨γ, hγ, hxeq⟩
    refine ⟨g * γ * g⁻¹, ‹Γ.Normal›.conj_mem γ hγ g, ?_⟩
    simp only [map_mul, map_inv, hxeq]
  · rintro ⟨γ, hγ, hxeq⟩
    refine ⟨g⁻¹ * γ * g, ‹Γ.Normal›.conj_mem' γ hγ g, ?_⟩
    have hx : x = (sl2zToPSL2R g)⁻¹ * sl2zToPSL2R γ * sl2zToPSL2R g := by
      rw [hxeq]; group
    simp only [map_mul, map_inv, hx]

/-- Right-to-left Galois automorphism of `M(X(Γ))` induced by `g ∈ SL(2, ℤ)` when `Γ ⊴ SL(2, ℤ)`.
Defined via `g⁻¹` so that `g ↦ galoisAut Γ g` is a group homomorphism
`SL(2, ℤ) →* Aut_ℂ(M(X(Γ)))`. -/
def galoisAut (Γ : Subgroup SL(2, ℤ)) [Γ.Normal] :
    SL(2, ℤ) →*
      (MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient ≃ₐ[ℂ]
        MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient) where
  toFun g := (Subgroup.compactifiedQuotientNormalizerComap (Γ.map sl2zToPSL2R)
    ⟨sl2zToPSL2R g⁻¹, mem_normalizer_map_sl2zToPSL2R g⁻¹⟩).unop
  map_one' := by
    simp only [inv_one, map_one]
    exact congrArg MulOpposite.unop (map_one _)
  map_mul' g₁ g₂ := by
    have h1 : (⟨sl2zToPSL2R (g₁ * g₂)⁻¹, mem_normalizer_map_sl2zToPSL2R (g₁ * g₂)⁻¹⟩ :
        normalizer ((Γ.map sl2zToPSL2R : Subgroup PSL(2, ℝ)) : Set PSL(2, ℝ))) =
        ⟨sl2zToPSL2R g₂⁻¹, mem_normalizer_map_sl2zToPSL2R g₂⁻¹⟩ *
        ⟨sl2zToPSL2R g₁⁻¹, mem_normalizer_map_sl2zToPSL2R g₁⁻¹⟩ := by
      ext
      simp only [Subgroup.coe_mul, _root_.mul_inv_rev, map_mul]
    rw [h1, map_mul, MulOpposite.unop_mul]

theorem galoisAut_apply_ofQuotient (Γ : Subgroup SL(2, ℤ)) [Γ.Normal] (g : SL(2, ℤ))
    (f : MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient) (z : ℍ) :
    galoisAut Γ g f (ofQuotient (Quotient.mk _ z)) =
      f (ofQuotient (Quotient.mk _ (g⁻¹ • z))) := by
  have hconj : ConjAct.toConjAct (sl2zToPSL2R g⁻¹) • (Γ.map sl2zToPSL2R) = Γ.map sl2zToPSL2R :=
    conjAct_pointwise_smul_iff.mpr (mem_normalizer_map_sl2zToPSL2R g⁻¹)
  change (Subgroup.compactifiedQuotientNormalizerComap (Γ.map sl2zToPSL2R)
    ⟨sl2zToPSL2R g⁻¹, mem_normalizer_map_sl2zToPSL2R g⁻¹⟩).unop f _ = _
  rw [Subgroup.unop_compactifiedQuotientNormalizerComap _ hconj,
    Subgroup.compactifiedQuotientConjComap_apply]
  congr 1
  rw [Subgroup.compactifiedQuotientConj_ofQuotient]
  congr 1
  rw [Subgroup.quotientConjHomeomorph_mk, UpperHalfPlane.sl2zToPSL2R_smul]

theorem galoisAut_eq_one_of_mem_withCenter {Γ : Subgroup SL(2, ℤ)} [Γ.Normal] {g : SL(2, ℤ)}
    (hg : g ∈ Γ.withCenter) : galoisAut Γ g = 1 := by
  have hmem : sl2zToPSL2R g⁻¹ ∈ Γ.map sl2zToPSL2R := by
    have hg' : g⁻¹ ∈ Γ.withCenter := Γ.withCenter.inv_mem hg
    obtain ⟨γ, hγ, h⟩ := Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mp hg'
    rcases h with h | h
    · exact ⟨γ, hγ, by rw [← h]⟩
    · exact ⟨γ, hγ, by rw [h, sl2zToPSL2R_neg]⟩
  change (Subgroup.compactifiedQuotientNormalizerComap (Γ.map sl2zToPSL2R) _).unop = 1
  rw [Subgroup.compactifiedQuotientNormalizerComap_eq_one hmem]
  rfl

@[simp]
theorem galoisAut_compactifiedQuotientComap {Γ H : Subgroup SL(2, ℤ)} [Γ.Normal]
    (hle : Γ ≤ H) {g : SL(2, ℤ)} (hg : g ∈ H)
    (f : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) :
    galoisAut Γ g (Subgroup.compactifiedQuotientComap (Subgroup.map_mono hle) f) =
      Subgroup.compactifiedQuotientComap (Subgroup.map_mono hle) f :=
  Subgroup.unop_compactifiedQuotientNormalizerComap_compactifiedQuotientComap
    (Subgroup.map_mono hle) (Subgroup.mem_map_of_mem _ (H.inv_mem hg)) f

/-- **Galois fixed-field theorem for modular curves**: for normal finite-index `Γ ⊴ SL(2, ℤ)`
and `Γ ≤ H ≤ SL(2, ℤ)`, a meromorphic function `f` on `X(Γ)` is fixed by `galoisAut Γ h` for
all `h ∈ H` if and only if it is the pullback of a meromorphic function on `X(H)`. -/
theorem exists_compactifiedQuotientComap_eq_of_invariant {Γ H : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [H.FiniteIndex] [Γ.Normal] (hle : Γ ≤ H)
    (f : MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient)
    (hinv : ∀ h ∈ H, galoisAut Γ h f = f) :
    ∃ g : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient,
      Subgroup.compactifiedQuotientComap (Subgroup.map_mono hle) g = f := by
  -- Form the finite quotient group `Q = H.withCenter / (Γ.withCenter.subgroupOf H.withCenter)`.
  have hle_wc : Γ.withCenter ≤ H.withCenter := by
    intro x hx
    obtain ⟨γ, hγ, h⟩ := Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mp hx
    exact Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mpr ⟨γ, hle hγ, h⟩
  let N : Subgroup H.withCenter := Γ.withCenter.subgroupOf H.withCenter
  have : Γ.withCenter.Normal := by
    constructor
    intro n hn g
    obtain ⟨γ, hγ, h⟩ := Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mp hn
    rw [Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg]
    refine ⟨g * γ * g⁻¹, ‹Γ.Normal›.conj_mem γ hγ g, ?_⟩
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (by simp)
  have : N.Normal := inferInstance
  let Q := H.withCenter ⧸ N
  -- `Q` is finite since `Γ` has finite index in `SL(2, ℤ)`.
  have : N.FiniteIndex := inferInstance
  have : Finite Q := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype Q := Fintype.ofFinite Q
  -- Restrict `galoisAut Γ` to `H.withCenter` and descend to `Q`.
  let φH : H.withCenter →*
      (MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient ≃ₐ[ℂ]
        MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient) :=
    (galoisAut Γ).comp H.withCenter.subtype
  let φQ : Q →*
      (MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient ≃ₐ[ℂ]
        MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient) :=
    QuotientGroup.lift N φH (fun x hx ↦ galoisAut_eq_one_of_mem_withCenter hx)
  -- Equip `M(X(Γ))` with the `MulSemiringAction` of `Q`.
  let φRing : Q →*
      (MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient ≃+*
        MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient) :=
    { toFun := fun q ↦ (φQ q).toRingEquiv
      map_one' := by ext x; simp [φQ]
      map_mul' := fun a b ↦ by ext x; simp [φQ] }
  let _ : MulSemiringAction Q (MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient) :=
    MulSemiringAction.compHom _ φRing
  -- Faithfulness of `Q` on `M(X(Γ))`: separate `2 I` from `g⁻¹ • 2 I`.
  have : FaithfulSMul Q (MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient) := by
    refine ⟨fun {q₁ q₂} hq ↦ ?_⟩
    rw [← mul_inv_eq_one]
    have hq1 : ∀ x : MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient,
        (q₁ * q₂⁻¹) • x = x :=
      fun x ↦ by rw [mul_smul, hq, smul_inv_smul]
    obtain ⟨h, hh⟩ := QuotientGroup.mk_surjective (q₁ * q₂⁻¹)
    rw [← hh] at hq1 ⊢
    rw [QuotientGroup.eq_one_iff]
    by_contra hnot
    have hne : (ofQuotient (Quotient.mk _ testPointTwoI) :
          (Γ.map sl2zToPSL2R).CompactifiedQuotient) ≠
        ofQuotient (Quotient.mk _ ((h : SL(2, ℤ))⁻¹ • testPointTwoI)) := by
      intro heq
      have hqeq := Subgroup.CompactifiedQuotient.ofQuotient_injective heq
      obtain ⟨⟨_, γ, hγ, rfl⟩, hsmul⟩ := Quotient.exact hqeq
      have hsmul' : (γ * (h : SL(2, ℤ))⁻¹) • testPointTwoI = testPointTwoI := by
        rw [mul_smul]
        simpa [UpperHalfPlane.sl2zToPSL2R_smul] using hsmul
      have hstab := stabilizer_testPointTwoI (γ * (h : SL(2, ℤ))⁻¹) hsmul'
      apply hnot
      change (h : SL(2, ℤ)) ∈ Γ.withCenter
      rw [Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg]
      refine ⟨γ, hγ, ?_⟩
      rcases hstab with h1 | hneg1
      · left
        have := congrArg (· * (h : SL(2, ℤ))) h1
        simpa [mul_assoc] using this.symm
      · right
        have := congrArg (· * (h : SL(2, ℤ))) hneg1
        have h2 : γ = -(h : SL(2, ℤ)) := by simpa [mul_assoc] using this
        simpa using congrArg Neg.neg h2.symm
    obtain ⟨F, hFne⟩ := exists_meromorphicFunction_separating_orbit Γ (g₁ := 1)
      (g₂ := (h : SL(2, ℤ))⁻¹) (by simpa using hne)
    have hfix := congrArg (fun u ↦ u (ofQuotient (Quotient.mk _ testPointTwoI))) (hq1 F)
    have hact : ((QuotientGroup.mk h : Q) • F) (ofQuotient (Quotient.mk _ testPointTwoI)) =
        F (ofQuotient (Quotient.mk _ ((h : SL(2, ℤ))⁻¹ • testPointTwoI))) :=
      galoisAut_apply_ofQuotient Γ h F testPointTwoI
    rw [hact] at hfix
    exact hFne (by simpa using hfix.symm)
  -- Fixed field `K := FixedPoints.subfield Q M(X(Γ))`.
  let K := FixedPoints.subfield Q (MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient)
  -- `K` contains the range of `compactifiedQuotientComap` from `X(H)`.
  let ι : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient →ₐ[ℂ]
      MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient :=
    Subgroup.compactifiedQuotientComap (Subgroup.map_mono hle)
  have hneg_aut : ∀ g : SL(2, ℤ), galoisAut Γ (-g) = galoisAut Γ g := fun g ↦ by
    have h1 : galoisAut Γ (-1 : SL(2, ℤ)) = 1 :=
      galoisAut_eq_one_of_mem_withCenter
        (Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mpr ⟨1, Γ.one_mem, Or.inr rfl⟩)
    rw [show -g = (-1 : SL(2, ℤ)) * g by simp, map_mul, h1, one_mul]
  have hι_mem : ∀ g, ι g ∈ K := by
    intro g q
    induction q using QuotientGroup.induction_on with
    | H h =>
      change galoisAut Γ (h : SL(2, ℤ)) (ι g) = ι g
      obtain ⟨h₀, hh₀, hh⟩ := Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mp h.2
      rcases hh with hh | hh
      · rw [hh]; exact galoisAut_compactifiedQuotientComap hle hh₀ g
      · rw [hh, hneg_aut]; exact galoisAut_compactifiedQuotientComap hle hh₀ g
  -- Also `f ∈ K` because `galoisAut Γ (-1) = 1` and `hinv` gives invariance under `H`.
  have hf_mem : f ∈ K := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H h =>
      change galoisAut Γ (h : SL(2, ℤ)) f = f
      obtain ⟨h₀, hh₀, hh⟩ := Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mp h.2
      rcases hh with hh | hh
      · rw [hh]; exact hinv h₀ hh₀
      · rw [hh, hneg_aut]; exact hinv h₀ hh₀
  -- Compatibility of `ι` with `algebraMap (RatFunc ℂ)`.
  have hι_rat : ∀ r : RatFunc ℂ,
      ι (algebraMap (RatFunc ℂ)
          (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) r) =
        algebraMap (RatFunc ℂ)
          (MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient) r := by
    intro r
    change Subgroup.compactifiedQuotientComap (Subgroup.map_mono hle)
      (Subgroup.compactifiedQuotientComap H.map_sl2zToPSL2R_le_range_psl2zToPSL2R
        (ModularGroup.jRatFuncEquiv r)) =
      Subgroup.compactifiedQuotientComap Γ.map_sl2zToPSL2R_le_range_psl2zToPSL2R
        (ModularGroup.jRatFuncEquiv r)
    exact (Subgroup.compactifiedQuotientComap_trans (Subgroup.map_mono hle)
      H.map_sl2zToPSL2R_le_range_psl2zToPSL2R (ModularGroup.jRatFuncEquiv r)).symm
  have hrat_mem : ∀ r : RatFunc ℂ,
      algebraMap (RatFunc ℂ) (MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient) r ∈ K :=
    fun r ↦ hι_rat r ▸ hι_mem _
  -- Equip `K` with a `RatFunc ℂ`-algebra structure compatible with `M(X(Γ))`.
  let algK : RatFunc ℂ →+* K :=
    (algebraMap (RatFunc ℂ)
      (MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient)).codRestrict K.toSubring
      hrat_mem
  let _ : Algebra (RatFunc ℂ) K := algK.toAlgebra
  have : IsScalarTower (RatFunc ℂ) K
      (MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  -- Compute `[M(X(Γ)) : K] = Fintype.card Q = N.index`.
  have hdim_K_top : Module.finrank K
      (MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient) = Fintype.card Q :=
    FixedPoints.finrank_eq_card Q _
  have hcard_Q : Fintype.card Q = N.index := by
    rw [← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
  -- Index multiplication: `H.withCenter.index * N.index = Γ.withCenter.index`.
  have hidx_mul : H.withCenter.index * N.index = Γ.withCenter.index := by
    rw [mul_comm]
    exact Subgroup.relIndex_mul_index hle_wc
  -- Tower law: `[K : RatFunc ℂ] * [M(X(Γ)) : K] = [M(X(Γ)) : RatFunc ℂ]`.
  have htower := Module.finrank_mul_finrank (RatFunc ℂ) K
    (MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient)
  rw [finrank_ratFunc_eq_index_withCenter Γ, hdim_K_top, hcard_Q, ← hidx_mul] at htower
  have hN_pos : 0 < N.index := Subgroup.index_pos
  have hdim_K : Module.finrank (RatFunc ℂ) K = H.withCenter.index :=
    Nat.eq_of_mul_eq_mul_right hN_pos htower
  -- Embed `M(X(H))` as a `RatFunc ℂ`-linear map into `K`.
  let jLin : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient →ₗ[RatFunc ℂ] K :=
    { toFun := fun g ↦ ⟨ι g, hι_mem g⟩
      map_add' := fun a b ↦ Subtype.ext (map_add ι a b)
      map_smul' := fun r a ↦ by
        apply Subtype.ext
        change ι (algebraMap (RatFunc ℂ) _ r * a) = algebraMap (RatFunc ℂ) _ r * ι a
        rw [map_mul, hι_rat] }
  have hjLin_inj : Function.Injective jLin := fun a b hab ↦
    Subgroup.compactifiedQuotientComap_injective (Subgroup.map_mono hle)
      (congrArg Subtype.val hab)
  have : FiniteDimensional (RatFunc ℂ) K :=
    FiniteDimensional.of_injective
      (IsScalarTower.toAlgHom (RatFunc ℂ) K
        (MeromorphicFunction (Γ.map sl2zToPSL2R).CompactifiedQuotient)).toLinearMap
      (algebraMap K _).injective
  have hjLin_bij : Function.Bijective jLin :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_ratFunc_eq_index_withCenter H, hdim_K])).mp hjLin_inj |> fun hsurj ↦
        ⟨hjLin_inj, hsurj⟩
  obtain ⟨g, hg⟩ := hjLin_bij.2 ⟨f, hf_mem⟩
  exact ⟨g, congrArg Subtype.val hg⟩

/-! ### 3. Weight-4 Cusp Eisenstein Series and Full Point Separation -/

/-- The row set `{![0, 1] ᵥ* (α₁⁻¹ * γ) | γ ∈ H} ⊆ (Fin 2 → ℤ)` for a cusp `α₁ • ∞`. -/
def cuspRowSet (H : Subgroup SL(2, ℤ)) (α₁ : SL(2, ℤ)) : Set (Fin 2 → ℤ) :=
  {v | ∃ γ ∈ H, ![0, 1] ᵥ* (α₁⁻¹ * γ) = v}

/-- The weight-4 cusp Eisenstein series attached to the cusp `α₁ • ∞` of `H`. -/
def cuspEisenstein (H : Subgroup SL(2, ℤ)) (α₁ : SL(2, ℤ)) (τ : ℍ) : ℂ :=
  ∑' v : cuspRowSet H α₁, EisensteinSeries.eisSummand 4 v.1 τ

private lemma cuspRowSet_ne_zero {H : Subgroup SL(2, ℤ)} {α₁ : SL(2, ℤ)}
    {v : Fin 2 → ℤ} (hv : v ∈ cuspRowSet H α₁) : v ≠ 0 := by
  obtain ⟨γ, _, rfl⟩ := hv
  intro h
  have h1 := congrArg (· ᵥ* (((α₁⁻¹ * γ)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) h
  rw [Matrix.vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.vecMul_one, Matrix.zero_vecMul] at h1
  have := congrFun h1 1
  simp at this

private lemma cuspRowSet_linear_ne_zero {H : Subgroup SL(2, ℤ)} {α₁ : SL(2, ℤ)}
    {v : Fin 2 → ℤ} (hv : v ∈ cuspRowSet H α₁) (τ : ℍ) :
    (v 0 : ℂ) * (τ : ℂ) + (v 1 : ℂ) ≠ 0 := by
  intro h
  have hne := cuspRowSet_ne_zero hv
  by_cases h0 : v 0 = 0
  · simp only [h0, Int.cast_zero, zero_mul, zero_add, Int.cast_eq_zero] at h
    exact hne (funext fun i ↦ by fin_cases i <;> assumption)
  · have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      zero_mul, add_zero, Complex.zero_im] at him
    have : (v 0 : ℝ) = 0 := (mul_eq_zero.mp him).resolve_right τ.im_ne_zero
    exact h0 (by exact_mod_cast this)

private lemma summable_norm_eisSummand_four (S : Set (Fin 2 → ℤ)) (A B : ℝ) (hB : 0 < B) :
    Summable fun v : S ↦
      EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ^ (-(4 : ℝ)) * ‖v.1‖ ^ (-(4 : ℝ)) := by
  have hsum : Summable (fun v : Fin 2 → ℤ ↦ ‖v‖ ^ (-(4 : ℝ))) :=
    EisensteinSeries.summable_one_div_norm_rpow (k := 4) (by norm_num)
  exact (hsum.subtype (· ∈ S)).mul_left _

private lemma norm_eisSummand_four_le {A B : ℝ} (hB : 0 < B) {τ : ℍ}
    (hτ : τ ∈ UpperHalfPlane.verticalStrip A B) (v : Fin 2 → ℤ) :
    ‖EisensteinSeries.eisSummand 4 v τ‖ ≤
      EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ^ (-(4 : ℝ)) * ‖v‖ ^ (-(4 : ℝ)) := by
  rw [EisensteinSeries.eisSummand, norm_zpow, ← Real.rpow_intCast]
  simpa using EisensteinSeries.summand_bound_of_mem_verticalStrip (k := 4) (by norm_num) v hB hτ

theorem cuspEisenstein_slash (H : Subgroup SL(2, ℤ)) (α₁ β : SL(2, ℤ)) (τ : ℍ) :
    (cuspEisenstein H α₁ ∣[(4 : ℤ)] β) τ =
      ∑' v : cuspRowSet H α₁, EisensteinSeries.eisSummand 4 (v.1 ᵥ* β) τ := by
  simp only [SL_slash_apply, cuspEisenstein, ← tsum_mul_right]
  refine tsum_congr fun v ↦ ?_
  rw [EisensteinSeries.eisSummand_SL2_apply 4 v.1 β τ]
  have hden : UpperHalfPlane.denom β τ ≠ 0 := UpperHalfPlane.denom_ne_zero β τ
  rw [mul_right_comm, ← zpow_add₀ hden, add_neg_cancel, zpow_zero, one_mul]

theorem cuspEisenstein_slash_mem (H : Subgroup SL(2, ℤ)) (α₁ : SL(2, ℤ)) {β : SL(2, ℤ)}
    (hβ : β ∈ H) : (cuspEisenstein H α₁ ∣[(4 : ℤ)] β) = cuspEisenstein H α₁ := by
  ext τ
  rw [cuspEisenstein_slash, cuspEisenstein]
  let e : cuspRowSet H α₁ ≃ cuspRowSet H α₁ :=
    { toFun := fun v ↦ ⟨v.1 ᵥ* (β : Matrix (Fin 2) (Fin 2) ℤ), by
        obtain ⟨γ, hγ, hv⟩ := v.2
        refine ⟨γ * β, H.mul_mem hγ hβ, ?_⟩
        rw [← hv, Matrix.vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul, mul_assoc]⟩
      invFun := fun v ↦ ⟨v.1 ᵥ* ((β⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ), by
        obtain ⟨γ, hγ, hv⟩ := v.2
        refine ⟨γ * β⁻¹, H.mul_mem hγ (H.inv_mem hβ), ?_⟩
        rw [← hv, Matrix.vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul, mul_assoc]⟩
      left_inv := fun v ↦ Subtype.ext (by
        dsimp only
        rw [Matrix.vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
          Matrix.SpecialLinearGroup.coe_one, Matrix.vecMul_one])
      right_inv := fun v ↦ Subtype.ext (by
        dsimp only
        rw [Matrix.vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.SpecialLinearGroup.coe_one, Matrix.vecMul_one]) }
  exact Equiv.tsum_eq e (fun v ↦ EisensteinSeries.eisSummand 4 v.1 τ)

theorem mdifferentiable_cuspEisenstein (H : Subgroup SL(2, ℤ)) (α₁ : SL(2, ℤ)) :
    MDiff (cuspEisenstein H α₁) := by
  have hlocOn : TendstoLocallyUniformlyOn
      (fun s : Finset (cuspRowSet H α₁) ↦
        ↑ₕ(fun τ : ℍ ↦ ∑ v ∈ s, EisensteinSeries.eisSummand 4 v.1 τ))
      (↑ₕ(cuspEisenstein H α₁)) Filter.atTop {z : ℂ | 0 < z.im} := by
    rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro z₀ hz₀
    let τ₀ : ℍ := ⟨z₀, hz₀⟩
    let A := |τ₀.re| + 1
    let B := τ₀.im / 2
    have hB : 0 < B := half_pos τ₀.im_pos
    let U : Set ℂ := {z : ℂ | |z.re| < A ∧ B < z.im}
    have hU_open : IsOpen U :=
      (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
        (isOpen_lt continuous_const Complex.continuous_im)
    have hz₀_mem : z₀ ∈ U := ⟨by simp [A, τ₀], half_lt_self τ₀.im_pos⟩
    have hunif : TendstoUniformlyOn
        (fun s : Finset (cuspRowSet H α₁) ↦
          ↑ₕ(fun τ : ℍ ↦ ∑ v ∈ s, EisensteinSeries.eisSummand 4 v.1 τ))
        (↑ₕ(cuspEisenstein H α₁)) Filter.atTop U := by
      have hunif' := tendstoUniformlyOn_tsum (summable_norm_eisSummand_four _ A B hB)
        (f := fun (v : cuspRowSet H α₁) (z : ℂ) ↦
          (↑ₕ(EisensteinSeries.eisSummand 4 v.1)) z)
        (s := U) fun v z hz ↦ by
          have hz_im : 0 < z.im := hB.trans hz.2
          let τ : ℍ := ⟨z, hz_im⟩
          have hτ : τ ∈ UpperHalfPlane.verticalStrip A B := ⟨hz.1.le, hz.2.le⟩
          have heq : (↑ₕ(EisensteinSeries.eisSummand 4 v.1)) (τ : ℂ) =
              EisensteinSeries.eisSummand 4 v.1 τ := comp_ofComplex _ τ
          change ‖(↑ₕ(EisensteinSeries.eisSummand 4 v.1)) (τ : ℂ)‖ ≤ _
          rw [heq]
          exact norm_eisSummand_four_le hB hτ v.1
      have hcongr_l : (fun s : Finset (cuspRowSet H α₁) ↦ fun z : ℂ ↦
            ∑ v ∈ s, (↑ₕ(EisensteinSeries.eisSummand 4 v.1)) z) =
          (fun s : Finset (cuspRowSet H α₁) ↦
            ↑ₕ(fun τ : ℍ ↦ ∑ v ∈ s, EisensteinSeries.eisSummand 4 v.1 τ)) := by
        ext s z
        simp only [Function.comp_apply]
      rw [hcongr_l] at hunif'
      refine hunif'.congr_right fun z hz ↦ ?_
      have hz_im : 0 < z.im := hB.trans hz.2
      let τ : ℍ := ⟨z, hz_im⟩
      change (∑' v : cuspRowSet H α₁, (↑ₕ(EisensteinSeries.eisSummand 4 v.1)) (τ : ℂ)) =
        (↑ₕ(cuspEisenstein H α₁)) (τ : ℂ)
      rw [comp_ofComplex, cuspEisenstein]
      refine tsum_congr fun v ↦ comp_ofComplex _ τ
    exact (tendstoUniformlyOn_iff_tendsto.mp hunif).mono_left
      (Filter.prod_mono le_rfl (Filter.le_principal_iff.mpr
        (nhdsWithin_le_nhds (hU_open.mem_nhds hz₀_mem))))
  have hterm_diff (v : cuspRowSet H α₁) :
      DifferentiableOn ℂ (↑ₕ(EisensteinSeries.eisSummand 4 v.1)) {z : ℂ | 0 < z.im} := by
    let lin : ℂ → ℂ := fun z ↦ (v.1 0 : ℂ) * z + (v.1 1 : ℂ)
    have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ lin z ^ (-4 : ℤ)) {z : ℂ | 0 < z.im} := by
      refine DifferentiableOn.zpow (by fun_prop) (Or.inl fun z hz ↦ ?_)
      lift z to ℍ using hz
      exact cuspRowSet_linear_ne_zero v.2 z
    refine hdiff.congr fun z hz ↦ ?_
    lift z to ℍ using hz
    rw [comp_ofComplex, EisensteinSeries.eisSummand]
  intro τ
  suffices DifferentiableAt ℂ (↑ₕ(cuspEisenstein H α₁)) τ.1 by
    convert MDifferentiableAt.comp τ this.mdifferentiableAt τ.mdifferentiable_coe
    exact funext fun z ↦ (comp_ofComplex (cuspEisenstein H α₁) z).symm
  refine DifferentiableOn.differentiableAt ?_ (isOpen_upperHalfPlaneSet.mem_nhds τ.2)
  exact hlocOn.differentiableOn
    (Eventually.of_forall fun s ↦ by
      have heq : (↑ₕ(fun τ : ℍ ↦ ∑ v ∈ s, EisensteinSeries.eisSummand 4 v.1 τ)) =
          fun z : ℂ ↦ ∑ v ∈ s, (↑ₕ(EisensteinSeries.eisSummand 4 v.1)) z := by
        ext z
        simp only [Function.comp_apply]
      rw [heq]
      exact DifferentiableOn.fun_sum fun v _ ↦ hterm_diff v)
    isOpen_upperHalfPlaneSet

private lemma exists_T_pow_mem_conj (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] (β : SL(2, ℤ)) :
    ∃ N : ℕ, 0 < N ∧ β * ModularGroup.T ^ N * β⁻¹ ∈ H := by
  let H' : Subgroup SL(2, ℤ) := H.comap (MulEquiv.toMonoidHom (MulAut.conj β))
  have : H'.FiniteIndex := by
    have hidx : H'.index = H.index := by
      rw [Subgroup.index_comap_of_surjective _ (MulAut.conj β).surjective]
    exact ⟨hidx ▸ Subgroup.FiniteIndex.index_ne_zero⟩
  obtain ⟨m, n, hlt, hcos⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ (QuotientGroup.mk (ModularGroup.T ^ k) :
      SL(2, ℤ) ⧸ H'))
  wlog hmn : m < n generalizing m n
  · exact this n m hlt.symm hcos.symm (lt_of_le_of_ne (not_lt.mp hmn) hlt.symm)
  refine ⟨n - m, Nat.sub_pos_of_lt hmn, ?_⟩
  have hmem : (ModularGroup.T ^ m)⁻¹ * ModularGroup.T ^ n ∈ H' :=
    QuotientGroup.eq.mp hcos
  have hpow : (ModularGroup.T ^ m)⁻¹ * ModularGroup.T ^ n = ModularGroup.T ^ (n - m) := by
    rw [← zpow_natCast, ← zpow_natCast, ← _root_.zpow_neg, ← _root_.zpow_add, ← zpow_natCast]
    congr 1; omega
  rw [hpow] at hmem
  exact hmem

/-- Limit of `cuspEisenstein H α₁ ∣[4] β` at `i∞`: a nonnegative integer count (nonzero iff
`β • ∞` lies in the `H`-cusp orbit of `α₁ • ∞`). -/
theorem tendsto_cuspEisenstein_slash_atImInfty (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]
    (α₁ β : SL(2, ℤ)) :
    ∃ c : ℕ, (c ≠ 0 ↔ H.cuspOrbitOfSL2Z α₁ = H.cuspOrbitOfSL2Z β) ∧
      Tendsto (cuspEisenstein H α₁ ∣[(4 : ℤ)] β) atImInfty (𝓝 (c : ℂ)) := by
  -- Define the finite set `S` of rows `v ∈ cuspRowSet H α₁` with `(v ᵥ* β) 0 = 0`.
  let S : Set (cuspRowSet H α₁) := {v | (v.1 ᵥ* (β : Matrix (Fin 2) (Fin 2) ℤ)) 0 = 0}
  have hS_sub : S ⊆ {v | v.1 = ![0, 1] ᵥ* ((β⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) ∨
      v.1 = ![0, -1] ᵥ* ((β⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)} := by
    intro v hv
    obtain ⟨γ, _, hγ⟩ := v.2
    set M : SL(2, ℤ) := α₁⁻¹ * γ * β
    have hrow : v.1 ᵥ* (β : Matrix (Fin 2) (Fin 2) ℤ) =
        ![0, 1] ᵥ* (M : Matrix (Fin 2) (Fin 2) ℤ) := by
      rw [← hγ, Matrix.vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul]
    have hM10 : M 1 0 = 0 := by
      have : (v.1 ᵥ* (β : Matrix (Fin 2) (Fin 2) ℤ)) 0 = M 1 0 := by
        rw [hrow, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
        simp
      rw [← this]
      exact hv
    have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
      have := M.prop
      rw [Matrix.det_fin_two] at this
      exact this
    rw [hM10, mul_zero, sub_zero] at hdet
    have hM11 : M 1 1 = 1 ∨ M 1 1 = -1 :=
      (Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet).imp And.right And.right
    have hv_eq : v.1 = (![0, 1] ᵥ* (M : Matrix (Fin 2) (Fin 2) ℤ)) ᵥ*
        ((β⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
      rw [← hrow, Matrix.vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.SpecialLinearGroup.coe_one, Matrix.vecMul_one]
    have hMrow : ![0, 1] ᵥ* (M : Matrix (Fin 2) (Fin 2) ℤ) = ![0, M 1 1] := by
      ext i
      fin_cases i
      · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hM10]
      · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    rcases hM11 with h1 | hneg1
    · left; rw [hv_eq, hMrow, h1]
    · right; rw [hv_eq, hMrow, hneg1]
  have hS_fin : S.Finite := by
    refine ((Set.finite_singleton
        (![0, 1] ᵥ* ((β⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))).union
      (Set.finite_singleton
        (![0, -1] ᵥ* ((β⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)))).preimage
        Subtype.val_injective.injOn |>.subset ?_
    intro v hv
    exact hS_sub hv
  let Sfin : Finset (cuspRowSet H α₁) := hS_fin.toFinset
  refine ⟨Sfin.card, ?_, ?_⟩
  · -- `Sfin.card ≠ 0 ↔ H.cuspOrbitOfSL2Z α₁ = H.cuspOrbitOfSL2Z β`
    rw [Finset.card_ne_zero, ← Finset.coe_nonempty,
      Set.Finite.coe_toFinset, H.cuspOrbitOfSL2Z_eq_iff]
    constructor
    · rintro ⟨⟨v, γ, hγ, rfl⟩, hv⟩
      refine ⟨γ, hγ, ?_⟩
      have : ((![0, 1] ᵥ* (((α₁⁻¹ * γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))) ᵥ*
          (β : Matrix (Fin 2) (Fin 2) ℤ)) 0 = (α₁⁻¹ * γ * β) 1 0 := by
        rw [Matrix.vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul,
          Matrix.vecMul, dotProduct, Fin.sum_univ_two]
        simp
      exact this ▸ hv
    · rintro ⟨γ, hγ, h10⟩
      refine ⟨⟨![0, 1] ᵥ* (((α₁⁻¹ * γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)), γ, hγ, rfl⟩, ?_⟩
      change ((![0, 1] ᵥ* (((α₁⁻¹ * γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))) ᵥ*
        (β : Matrix (Fin 2) (Fin 2) ℤ)) 0 = 0
      rw [Matrix.vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul,
        Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      simpa using h10
  · -- Periodicity `f (τ + N) = f τ` reduces `atImInfty` to `verticalStrip N 1`.
    obtain ⟨N, hNpos, hTN⟩ := exists_T_pow_mem_conj H β
    have hper : ∀ (m : ℤ) (τ : ℍ),
        (cuspEisenstein H α₁ ∣[(4 : ℤ)] β) (((m * (N : ℤ) : ℤ) : ℝ) +ᵥ τ) =
          (cuspEisenstein H α₁ ∣[(4 : ℤ)] β) τ := by
      intro m τ
      have hTpow : ModularGroup.T ^ (m * (N : ℤ)) =
          β⁻¹ * (β * ModularGroup.T ^ N * β⁻¹) ^ m * β := by
        have h1 : (β * ModularGroup.T ^ N * β⁻¹) ^ m =
            β * (ModularGroup.T ^ N) ^ m * β⁻¹ := by
          rw [mul_assoc, ← mul_assoc β (ModularGroup.T ^ N), conj_zpow]
        rw [h1, ← mul_assoc, inv_mul_cancel_left, mul_assoc, inv_mul_cancel, mul_one,
          ← zpow_natCast, ← _root_.zpow_mul, mul_comm (N : ℤ) m]
      have hslash_T : (cuspEisenstein H α₁ ∣[(4 : ℤ)] β) ∣[(4 : ℤ)]
          (ModularGroup.T ^ (m * (N : ℤ))) = cuspEisenstein H α₁ ∣[(4 : ℤ)] β := by
        rw [← SlashAction.slash_mul, hTpow, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul,
          SlashAction.slash_mul, cuspEisenstein_slash_mem H α₁ (H.zpow_mem hTN m)]
      have hact : (ModularGroup.T ^ (m * (N : ℤ))) • τ = ((m * (N : ℤ) : ℤ) : ℝ) +ᵥ τ := by
        simpa using UpperHalfPlane.modular_T_zpow_smul τ (m * (N : ℤ))
      have hden : UpperHalfPlane.denom (SpecialLinearGroup.toGL
          ((SpecialLinearGroup.map (Int.castRingHom ℝ))
            (ModularGroup.T ^ (m * (N : ℤ))))) τ = 1 := by
        change (((((ModularGroup.T ^ (m * (N : ℤ)) : SL(2, ℤ)) :
          Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ℝ) : ℂ) * (τ : ℂ) +
          (((((ModularGroup.T ^ (m * (N : ℤ)) : SL(2, ℤ)) :
            Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ℝ) : ℂ) = 1
        rw [ModularGroup.coe_T_zpow]
        simp
      have := congrFun hslash_T τ
      rw [SL_slash_apply, hact, hden, _root_.one_zpow, mul_one] at this
      exact this
    -- Dominated convergence on `atImInfty ⊓ 𝓟 (verticalStrip N 1)`.
    let F : Filter ℍ := atImInfty ⊓ 𝓟 (UpperHalfPlane.verticalStrip (N : ℝ) 1)
    have hbound_sum : Summable (fun v : cuspRowSet H α₁ ↦
        EisensteinSeries.r ⟨⟨(N : ℝ), 1⟩, zero_lt_one⟩ ^ (-(4 : ℝ)) *
          ‖v.1 ᵥ* (β : Matrix (Fin 2) (Fin 2) ℤ)‖ ^ (-(4 : ℝ))) := by
      have hinj : Function.Injective
          (fun v : cuspRowSet H α₁ ↦ v.1 ᵥ* (β : Matrix (Fin 2) (Fin 2) ℤ)) := fun u w h ↦ by
        apply Subtype.ext
        have := congrArg (· ᵥ* ((β⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) h
        rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul,
          mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.vecMul_one,
          Matrix.vecMul_one] at this
        exact this
      have hsum : Summable (fun w : Fin 2 → ℤ ↦ ‖w‖ ^ (-(4 : ℝ))) :=
        EisensteinSeries.summable_one_div_norm_rpow (k := 4) (by norm_num)
      exact (hsum.comp_injective hinj).mul_left _
    have hpt : ∀ v : cuspRowSet H α₁,
        Tendsto (fun τ : ℍ ↦
            EisensteinSeries.eisSummand 4 (v.1 ᵥ* (β : Matrix (Fin 2) (Fin 2) ℤ)) τ) F
          (𝓝 (if v ∈ Sfin then (1 : ℂ) else 0)) := by
      intro v
      by_cases hv : v ∈ Sfin
      · simp only [hv, ↓reduceIte]
        have hvS : v ∈ S := hS_fin.mem_toFinset.mp hv
        have hv0 : (v.1 ᵥ* (β : Matrix (Fin 2) (Fin 2) ℤ)) 0 = 0 := hvS
        have hval : ∀ τ : ℍ,
            EisensteinSeries.eisSummand 4 (v.1 ᵥ* (β : Matrix (Fin 2) (Fin 2) ℤ)) τ = 1 := by
          intro τ
          have hsub := hS_sub hvS
          have h1 : (v.1 ᵥ* (β : Matrix (Fin 2) (Fin 2) ℤ)) 1 = 1 ∨
              (v.1 ᵥ* (β : Matrix (Fin 2) (Fin 2) ℤ)) 1 = -1 := by
            rcases hsub with h | h <;>
              rw [h, Matrix.vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
                Matrix.SpecialLinearGroup.coe_one, Matrix.vecMul_one] <;> simp
          simp only [EisensteinSeries.eisSummand, hv0, Int.cast_zero, zero_mul, zero_add]
          rcases h1 with h1 | h1 <;> rw [h1] <;> norm_num
        simp_rw [hval]
        exact tendsto_const_nhds
      · simp only [hv, ↓reduceIte]
        have hv0 : (v.1 ᵥ* (β : Matrix (Fin 2) (Fin 2) ℤ)) 0 ≠ 0 :=
          fun h ↦ hv (hS_fin.mem_toFinset.mpr h)
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hle : ∀ τ : ℍ,
            ‖EisensteinSeries.eisSummand 4 (v.1 ᵥ* (β : Matrix (Fin 2) (Fin 2) ℤ)) τ‖ ≤
              (τ.im) ^ (-(4 : ℝ)) := by
          intro τ
          rw [EisensteinSeries.eisSummand, norm_zpow, ← Real.rpow_intCast]
          have him : τ.im ≤
              ‖((v.1 ᵥ* (β : Matrix (Fin 2) (Fin 2) ℤ)) 0 : ℂ) * (τ : ℂ) +
                ((v.1 ᵥ* (β : Matrix (Fin 2) (Fin 2) ℤ)) 1 : ℂ)‖ := by
            have h1 : 1 ≤ |((v.1 ᵥ* (β : Matrix (Fin 2) (Fin 2) ℤ)) 0 : ℝ)| := by
              exact_mod_cast Int.one_le_abs hv0
            calc τ.im = 1 * τ.im := (one_mul _).symm
              _ ≤ |((v.1 ᵥ* (β : Matrix (Fin 2) (Fin 2) ℤ)) 0 : ℝ)| * τ.im :=
                mul_le_mul_of_nonneg_right h1 τ.im_pos.le
              _ = |(((v.1 ᵥ* (β : Matrix (Fin 2) (Fin 2) ℤ)) 0 : ℂ) * (τ : ℂ) +
                  ((v.1 ᵥ* (β : Matrix (Fin 2) (Fin 2) ℤ)) 1 : ℂ)).im| := by
                simp [Complex.add_im, Complex.mul_im, abs_mul, abs_of_pos τ.im_pos]
              _ ≤ ‖((v.1 ᵥ* (β : Matrix (Fin 2) (Fin 2) ℤ)) 0 : ℂ) * (τ : ℂ) +
                  ((v.1 ᵥ* (β : Matrix (Fin 2) (Fin 2) ℤ)) 1 : ℂ)‖ :=
                Complex.abs_im_le_norm _
          simpa using Real.rpow_le_rpow_of_nonpos τ.im_pos him (by norm_num : (-(4 : ℝ)) ≤ 0)
        refine squeeze_zero (fun _ ↦ norm_nonneg _) hle ?_
        have hlim : Tendsto (fun t : ℝ ↦ t ^ (-(4 : ℝ))) atTop (𝓝 0) :=
          tendsto_rpow_neg_atTop (by norm_num)
        have him_tendsto : Tendsto UpperHalfPlane.im atImInfty atTop := Filter.tendsto_comap
        exact (hlim.comp him_tendsto).mono_left inf_le_left
    have hdom : ∀ᶠ τ : ℍ in F, ∀ v : cuspRowSet H α₁,
        ‖EisensteinSeries.eisSummand 4 (v.1 ᵥ* (β : Matrix (Fin 2) (Fin 2) ℤ)) τ‖ ≤
          EisensteinSeries.r ⟨⟨(N : ℝ), 1⟩, zero_lt_one⟩ ^ (-(4 : ℝ)) *
            ‖v.1 ᵥ* (β : Matrix (Fin 2) (Fin 2) ℤ)‖ ^ (-(4 : ℝ)) := by
      filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with τ hτ v
      exact norm_eisSummand_four_le zero_lt_one hτ (v.1 ᵥ* (β : Matrix (Fin 2) (Fin 2) ℤ))
    have htsumF : Tendsto (cuspEisenstein H α₁ ∣[(4 : ℤ)] β) F (𝓝 (Sfin.card : ℂ)) := by
      have h := tendsto_tsum_of_dominated_convergence hbound_sum hpt hdom
      have hsum_eq : (∑' v : cuspRowSet H α₁, if v ∈ Sfin then (1 : ℂ) else 0) =
          (Sfin.card : ℂ) := by
        rw [tsum_eq_sum (s := Sfin) (fun v hv ↦ by simp [hv])]
        simp
      rw [hsum_eq] at h
      exact h.congr fun τ ↦ (cuspEisenstein_slash H α₁ β τ).symm
    -- Upgrade from `F` to `atImInfty` using `N`-periodicity!
    rw [Metric.tendsto_nhds] at htsumF ⊢
    intro ε hε
    have hmemF := htsumF ε hε
    rw [Filter.Eventually, Filter.mem_inf_principal] at hmemF
    obtain ⟨A, -, hA⟩ := (UpperHalfPlane.atImInfty_basis.mem_iff).mp hmemF
    refine (UpperHalfPlane.atImInfty_basis.mem_iff).mpr ⟨max A 1, trivial, fun τ hτ ↦ ?_⟩
    have hNreal : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    let m : ℤ := -⌊τ.re / (N : ℝ)⌋
    let τ' : ℍ := ((m * (N : ℤ) : ℤ) : ℝ) +ᵥ τ
    have hτ'_re : |τ'.re| ≤ (N : ℝ) := by
      have h1 : τ'.re = τ.re - (⌊τ.re / (N : ℝ)⌋ : ℝ) * (N : ℝ) := by
        simp [τ', m]; ring
      rw [h1, abs_le]
      have hfl := Int.floor_le (τ.re / (N : ℝ))
      have hlt := Int.lt_floor_add_one (τ.re / (N : ℝ))
      have hle1 : (⌊τ.re / (N : ℝ)⌋ : ℝ) * (N : ℝ) ≤ τ.re := by
        rwa [← le_div_iff₀ hNreal]
      have hle2 : τ.re ≤ ((⌊τ.re / (N : ℝ)⌋ : ℝ) + 1) * (N : ℝ) := by
        exact le_of_lt ((div_lt_iff₀ hNreal).mp hlt)
      constructor <;> linarith
    have hτ'_im : τ'.im = τ.im := by simp [τ']
    have hτ'_strip : τ' ∈ UpperHalfPlane.verticalStrip (N : ℝ) 1 :=
      ⟨hτ'_re, hτ'_im ▸ (le_max_right A 1).trans hτ⟩
    have hτ'_A : A ≤ τ'.im := hτ'_im ▸ (le_max_left A 1).trans hτ
    have hdist := hA hτ'_A hτ'_strip
    change dist ((cuspEisenstein H α₁ ∣[(4 : ℤ)] β) (((m * (N : ℤ) : ℤ) : ℝ) +ᵥ τ))
      (Sfin.card : ℂ) < ε at hdist
    rwa [hper m τ] at hdist

/-- **Cusp separation**: any two distinct cusps of `X(H)` are separated by a meromorphic function
on `X(H)`. -/
theorem exists_meromorphicFunction_separating_cusps (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]
    {C₁ C₂ : (H.map sl2zToPSL2R).CuspOrbit} (hne : C₁ ≠ C₂) :
    ∃ f : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient,
      f (ofCusp C₁) ≠ f (ofCusp C₂) := by
  obtain ⟨α₁, rfl⟩ := H.cuspOrbitOfSL2Z_surjective C₁
  obtain ⟨α₂, rfl⟩ := H.cuspOrbitOfSL2Z_surjective C₂
  let E4 : ModularForm 𝒮ℒ 4 := ModularForm.E₄
  have hE4_lim : Tendsto (E4 : ℍ → ℂ) atImInfty (𝓝 1) :=
    EisensteinSeries.tendsto_E_atImInfty (k := 4) (by norm_num) (by norm_num)
  let g : ℍ → ℂ := fun z ↦ cuspEisenstein H α₁ z / E4 z
  have hE4_slash : ∀ γ : SL(2, ℤ), ((E4 : ℍ → ℂ) ∣[(4 : ℤ)] γ) = (E4 : ℍ → ℂ) := fun γ ↦
    E4.slash_action_eq' (Matrix.SpecialLinearGroup.mapGL ℝ γ) ⟨γ, rfl⟩
  have hg_inv : ∀ (γ : H.map sl2zToPSL2R) (z : ℍ), g (γ • z) = g z := by
    rintro ⟨_, γ, hγ, rfl⟩ z
    change g (sl2zToPSL2R γ • z) = g z
    rw [UpperHalfPlane.sl2zToPSL2R_smul]
    have hF := congrFun (cuspEisenstein_slash_mem H α₁ hγ) z
    have hE := congrFun (hE4_slash γ) z
    simp only [SL_slash_apply] at hF hE
    have hden : UpperHalfPlane.denom γ z ≠ 0 := UpperHalfPlane.denom_ne_zero γ z
    have hF' : cuspEisenstein H α₁ (γ • z) =
        cuspEisenstein H α₁ z * UpperHalfPlane.denom γ z ^ (4 : ℤ) := by
      rw [← hF, mul_assoc, ← zpow_add₀ hden, neg_add_cancel, zpow_zero, mul_one]
    have hE' : E4 (γ • z) = E4 z * UpperHalfPlane.denom γ z ^ (4 : ℤ) := by
      rw [← hE, mul_assoc, ← zpow_add₀ hden, neg_add_cancel, zpow_zero, mul_one]
    simp only [g, hF', hE']
    rw [mul_div_mul_right _ _ (zpow_ne_zero _ hden)]
  have hg_slash_eq : ∀ (β : SL(2, ℤ)) (z : ℍ),
      g (β • z) = (cuspEisenstein H α₁ ∣[(4 : ℤ)] β) z / E4 z := by
    intro β z
    have hE := congrFun (hE4_slash β) z
    simp only [SL_slash_apply] at hE ⊢
    have hden : UpperHalfPlane.denom β z ≠ 0 := UpperHalfPlane.denom_ne_zero β z
    have hE' : E4 (β • z) = E4 z * UpperHalfPlane.denom β z ^ (4 : ℤ) := by
      rw [← hE, mul_assoc, ← zpow_add₀ hden, neg_add_cancel, zpow_zero, mul_one]
    simp only [g, hE', div_eq_mul_inv, mul_inv]
    rw [← _root_.zpow_neg]
    ring
  -- `g` is meromorphic on `ℍ` as the ratio of two holomorphic functions with nonzero denominator.
  have hg_mero : ∀ z : ℍ, RiemannSurface.MeromorphicAt g z := fun z ↦ by
    change RiemannSurface.MeromorphicAt
      ((fun w ↦ cuspEisenstein H α₁ w) * (fun w ↦ (E4 w : ℂ))⁻¹) z
    exact (meromorphicAt_of_eventually_mdifferentiableAt
      (.of_forall (mdifferentiable_cuspEisenstein H α₁))).mul
      (meromorphicAt_of_eventually_mdifferentiableAt (.of_forall E4.holo')).inv
  -- At every cusp `β • ∞`, `g (β • z)` tends to `c(β) / 1 = c(β)` and is eventually holomorphic.
  have hg_cusp_lim (β : SL(2, ℤ)) :
      ∃ c : ℕ, (c ≠ 0 ↔ H.cuspOrbitOfSL2Z α₁ = H.cuspOrbitOfSL2Z β) ∧
        (∀ᶠ z in atImInfty, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g (β • z)) ∧
        Tendsto (fun z : ℍ ↦ g (β • z)) atImInfty (𝓝 (c : ℂ)) := by
    obtain ⟨c, hc_iff, hc_lim⟩ := tendsto_cuspEisenstein_slash_atImInfty H α₁ β
    refine ⟨c, hc_iff, ?_, ?_⟩
    · filter_upwards [hE4_lim.eventually (isOpen_ne.mem_nhds one_ne_zero)] with z hz
      have hEβ : E4 (β • z) ≠ 0 := by
        have hE := congrFun (hE4_slash β) z
        simp only [SL_slash_apply] at hE
        intro h0
        rw [h0, zero_mul] at hE
        exact hz hE.symm
      exact (mdifferentiable_cuspEisenstein H α₁ (β • z)).div (E4.holo' (β • z)) hEβ
    · simp_rw [hg_slash_eq β]
      convert hc_lim.div hE4_lim one_ne_zero using 1
      rw [div_one]
  have hgrowth : ∀ C : (H.map sl2zToPSL2R).CuspOrbit,
      ∃ (D : (H.map sl2zToPSL2R).CuspDatum) (k : ℤ), D.cuspOrbit = C ∧
        (∀ᶠ z in atImInfty, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g (D.scaling⁻¹ • z)) ∧
        (fun z : ℍ ↦ g (D.scaling⁻¹ • z)) =O[atImInfty]
          fun z ↦ Real.exp (2 * π * k * z.im / D.width) := by
    intro C
    obtain ⟨β, rfl⟩ := H.cuspOrbitOfSL2Z_surjective C
    obtain ⟨D, hDcusp, hDscal⟩ := (H.isCuspPoint_map_sl2zToPSL2R_smul_infty β).exists_cuspDatum
      (σ := (sl2zToPSL2R β)⁻¹) (by rw [inv_smul_smul])
    obtain ⟨c, -, hhol, hlim⟩ := hg_cusp_lim β
    have hscal : ∀ z : ℍ, D.scaling⁻¹ • z = β • z := fun z ↦ by
      rw [hDscal, inv_inv, UpperHalfPlane.sl2zToPSL2R_smul]
    refine ⟨D, 0, Subtype.ext (by simp [hDcusp]), ?_, ?_⟩
    · simpa only [hscal] using hhol
    · simp only [hscal, Int.cast_zero, mul_zero, zero_mul, zero_div, Real.exp_zero]
      rw [Asymptotics.isBigO_iff]
      refine ⟨‖(c : ℂ)‖ + 1, ?_⟩
      filter_upwards [hlim.norm.eventually (gt_mem_nhds (lt_add_one ‖(c : ℂ)‖))] with z hz
      simpa using hz.le
  obtain ⟨F, hFmero, hFpull⟩ := Fuchsian.exists_meromorphicAt_comp_ofQuotient hg_inv hg_mero hgrowth
  let f : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient :=
    MeromorphicFunction.ofMeromorphic hFmero
  have hFpull' : ∀ z : ℍ, F (ofQuotient (Quotient.mk _ z)) = g z := fun z ↦ congrFun hFpull z
  -- Helper: compute `order (ofCusp (H.cuspOrbitOfSL2Z β)) f` from the limit `c` at `β • ∞`.
  have hval_cusp (β : SL(2, ℤ)) :
      ∃ c : ℕ, (c ≠ 0 ↔ H.cuspOrbitOfSL2Z α₁ = H.cuspOrbitOfSL2Z β) ∧
        (c ≠ 0 → f (ofCusp (H.cuspOrbitOfSL2Z β)) ≠ ((0 : ℂ) : OnePoint ℂ)) ∧
        (c = 0 → f (ofCusp (H.cuspOrbitOfSL2Z β)) = ((0 : ℂ) : OnePoint ℂ)) := by
    obtain ⟨D, hDcusp, hDscal⟩ := (H.isCuspPoint_map_sl2zToPSL2R_smul_infty β).exists_cuspDatum
      (σ := (sl2zToPSL2R β)⁻¹) (by rw [inv_smul_smul])
    have hDorb : D.cuspOrbit = H.cuspOrbitOfSL2Z β := Subtype.ext (by simp [hDcusp])
    have hscal : ∀ z : ℍ, D.scaling⁻¹ • z = β • z := fun z ↦ by
      rw [hDscal, inv_inv, UpperHalfPlane.sl2zToPSL2R_smul]
    obtain ⟨c, hc_iff, hhol, hlim⟩ := hg_cusp_lim β
    have hholD : ∀ᶠ z in atImInfty, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g (D.scaling⁻¹ • z) := by
      simpa only [hscal] using hhol
    have hlimD : Tendsto (fun z : ℍ ↦ g (D.scaling⁻¹ • z)) atImInfty (𝓝 (c : ℂ)) := by
      simpa only [hscal] using hlim
    have hbddD : UpperHalfPlane.IsBoundedAtImInfty (fun z : ℍ ↦ g (D.scaling⁻¹ • z)) := by
      rw [UpperHalfPlane.isBoundedAtImInfty_iff]
      have hmem := hlimD.norm.eventually (gt_mem_nhds (lt_add_one ‖(c : ℂ)‖))
      obtain ⟨A, hA⟩ := UpperHalfPlane.atImInfty_basis.mem_iff.mp hmem
      exact ⟨‖(c : ℂ)‖ + 1, A, fun z hz ↦ (hA.2 hz).le⟩
    have hstab_inv : ∀ (γ : stabilizer (H.map sl2zToPSL2R) D.cusp) (z : ℍ), g (γ • z) = g z :=
      fun γ z ↦ hg_inv γ.1 z
    have hana : AnalyticAt ℂ (cuspExtension D g) 0 :=
      analyticAt_cuspExtension_zero D g hstab_inv hholD hbddD
    have hzero : cuspExtension D g 0 = (c : ℂ) := by
      rw [cuspExtension_zero_eq_valueAtInfty D g hstab_inv hholD hbddD]
      exact hlimD.limUnder_eq
    have hord : MeromorphicFunction.order (ofCusp (H.cuspOrbitOfSL2Z β)) f =
        _root_.meromorphicOrderAt (cuspExtension D g) 0 := by
      rw [← hDorb, MeromorphicFunction.order_apply,
        RiemannSurface.meromorphicOrderAt_congr
          (MeromorphicFunction.finitePart_ofMeromorphic_eventuallyEq hFmero _),
        Subgroup.CompactifiedQuotient.meromorphicOrderAt_ofCusp D hFpull']
    refine ⟨c, hc_iff, fun hc_ne ↦ ?_, fun hc0 ↦ ?_⟩
    · have h0 : MeromorphicFunction.order (ofCusp (H.cuspOrbitOfSL2Z β)) f = 0 := by
        rw [hord]
        refine (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero hana.meromorphicAt).mp
          ⟨(c : ℂ), by exact_mod_cast hc_ne, ?_⟩
        simpa [hzero] using hana.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact ((MeromorphicFunction.order_eq_zero_iff).mp h0).1
    · have hpos : 0 < MeromorphicFunction.order (ofCusp (H.cuspOrbitOfSL2Z β)) f := by
        rw [hord]
        refine (tendsto_zero_iff_meromorphicOrderAt_pos hana.meromorphicAt).mp ?_
        simpa [hzero, hc0] using hana.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact (MeromorphicFunction.order_pos_iff).mp hpos
  obtain ⟨c₁, hc₁_iff, hc₁_ne, -⟩ := hval_cusp α₁
  obtain ⟨c₂, hc₂_iff, -, hc₂_zero⟩ := hval_cusp α₂
  have hc₁ : c₁ ≠ 0 := hc₁_iff.mpr rfl
  have hc₂ : c₂ = 0 := by
    by_contra h
    exact hne (hc₂_iff.mp h)
  refine ⟨f, ?_⟩
  rw [hc₂_zero hc₂]
  exact hc₁_ne hc₁

/-- **Full point separation on `X(H)`**: any two distinct points of `X(H)` are separated by a
meromorphic function on `X(H)`. -/
theorem exists_meromorphicFunction_ne (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]
    {x₁ x₂ : (H.map sl2zToPSL2R).CompactifiedQuotient} (hne : x₁ ≠ x₂) :
    ∃ f : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient, f x₁ ≠ f x₂ := by
  by_cases hj : jMapToSphere H x₁ ≠ jMapToSphere H x₂
  · refine ⟨MeromorphicFunction.comap (jMapToSphere H) (jMapToSphere H).holomorphic
      (jMapToSphere H).nonconstant MeromorphicFunction.coordinate, ?_⟩
    simpa [MeromorphicFunction.comap_apply, MeromorphicFunction.coordinate_apply] using hj
  · push Not at hj
    cases x₁ with
    | ofQuotient p₁ =>
      cases x₂ with
      | ofQuotient p₂ =>
        induction p₁ using Quotient.inductionOn with
        | _ τ₁ =>
          induction p₂ using Quotient.inductionOn with
          | _ τ₂ =>
            have hj_eq : TauCeti.ModularForm.j τ₁ = TauCeti.ModularForm.j τ₂ := by
              rw [jMapToSphere_ofQuotient, jMapToSphere_ofQuotient] at hj
              exact OnePoint.coe_injective hj
            obtain ⟨α, hα⟩ := ModularGroup.j_eq_j_iff.mp hj_eq.symm
            exact exists_meromorphicFunction_separating_interior H
              ⟨α⁻¹, by rw [← hα, inv_smul_smul]⟩ hne
      | ofCusp C₂ =>
        exfalso
        induction p₁ using Quotient.inductionOn with
        | _ τ₁ =>
          rw [jMapToSphere_ofQuotient, jMapToSphere_ofCusp] at hj
          exact OnePoint.coe_ne_infty _ hj
    | ofCusp C₁ =>
      cases x₂ with
      | ofQuotient p₂ =>
        exfalso
        induction p₂ using Quotient.inductionOn with
        | _ τ₂ =>
          rw [jMapToSphere_ofCusp, jMapToSphere_ofQuotient] at hj
          exact OnePoint.coe_ne_infty _ hj.symm
      | ofCusp C₂ =>
        exact exists_meromorphicFunction_separating_cusps H
          (fun h ↦ hne (congrArg ofCusp h))


end PaperLib.VectorValuedModular
