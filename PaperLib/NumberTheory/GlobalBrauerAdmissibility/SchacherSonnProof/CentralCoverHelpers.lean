module

public import
  PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.CentralTwoEmbedding
public import
  PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.CyclicLocalCharacters
public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.LocalTameLift
public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.Permanence
public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.QuadraticTwist
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import TauCeti.GroupTheory.Perm.FinFour.Matching
public import TauCeti.NumberTheory.ClassFieldTheory.ClassField

import PaperLib.GroupTheory.SpecificGroups.Quaternion
import PaperLib.GroupTheory.SpecificGroups.TwoGroupCommutativity
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.GroupTheory.IndexNormal
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import TauCeti.NumberTheory.LocalField.InertiaDegree
import TauCeti.NumberTheory.LocalField.Unramified.BaseChange
import TauCeti.NumberTheory.NumberField.ComplexConjugation.Basic
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import TauCeti.NumberTheory.NumberField.LocalGlobal.RamificationGroup
import TauCeti.NumberTheory.NumberField.LocalGlobal.Completion
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
import TauCeti.NumberTheory.NumberField.Quadratic.Model
import TauCeti.NumberTheory.NumberField.RamifiedPrimes

/-!
# Helper Lemmas for Central `C₂`-Covers over `A₄` and `S₄`

This module provides the local, archimedean, and group-theoretic helper lemmas used by
`CentralTwoCovers.lean` to prove `twist_central_two_solution_totallyReal`,
`exists_epsilon_of_central_two_cover_perm_fin_four`, `exists_central_two_cover_over_a4`, and
`exists_central_two_cover_over_s4`.

## Main declarations

- `TauCeti.Algebra.SchacherSonnProof.local_inertia_le_fixingSubgroup_of_isUnramifiedAtPrime`
- `TauCeti.Algebra.SchacherSonnProof.exists_imag_quadratic_character_prime`
- `TauCeti.Algebra.SchacherSonnProof.isTotallyReal_of_imag_twist`
- `TauCeti.Algebra.SchacherSonnProof.sq_eq_of_mulEquiv_q8`
- `TauCeti.Algebra.SchacherSonnProof.perm_fin_four_four_cycle_props`
- `TauCeti.Algebra.SchacherSonnProof.perm_fin_four_involution_props`
- `TauCeti.Algebra.SchacherSonnProof.card_eq_two_mul_map_of_mem_q8`
- `TauCeti.Algebra.SchacherSonnProof.exists_archimedean_local_lift_of_isTotallyReal`
- `TauCeti.Algebra.SchacherSonnProof.exists_local_embedding_tame_bridge`
- `TauCeti.Algebra.SchacherSonnProof.exists_unramified_local_lift`
- `TauCeti.Algebra.SchacherSonnProof.exists_local_lift_of_ramificationIdx_three`
- `TauCeti.Algebra.SchacherSonnProof.exists_under_and_stabilizer_map_eq`
- `TauCeti.Algebra.SchacherSonnProof.eq_classField_of_forall_restrictNormal`
-/

public section

noncomputable section

open IsDedekindDomain IntermediateField NumberField
open scoped NumberField Pointwise ValuativeRel AdicCompletionExtension

namespace TauCeti.Algebra.SchacherSonnProof

open TauCeti TauCeti.ClassFieldTheory

/-! ### Section 1: Local unramified inertia, imaginary quadratic twists, and total reality -/

/-- Any two `F₀`-algebra homomorphisms from a normal extension `F / F₀` into an `F₀`-algebra field
`Ω` have the same `Set.range`. -/
theorem algHom_range_eq_of_normal
    {F₀ : Type*} [Field F₀]
    (F : Type*) [Field F] [_root_.Algebra F₀ F] [Normal F₀ F]
    {Ω : Type*} [Field Ω] [_root_.Algebra F₀ Ω]
    (j₁ j₂ : F →ₐ[F₀] Ω) :
    Set.range j₁ = Set.range j₂ := by
  have hsub : ∀ (a b : F →ₐ[F₀] Ω), Set.range a ⊆ Set.range b := by
    rintro a b _ ⟨x, rfl⟩
    let E := b.fieldRange
    let e := b.equivFieldRange
    have : Normal F₀ E := Normal.of_algEquiv e
    let φ : E →ₐ[F₀] Ω := a.comp e.symm.toAlgHom
    let τ : E →ₐ[F₀] E := φ.restrictNormal E
    have hτ : ∀ y : E, (τ y : Ω) = φ y := fun y ↦ AlgHom.restrictNormal_commutes φ E y
    refine ⟨e.symm (τ (e x)), ?_⟩
    have h1 : b (e.symm (τ (e x))) = (τ (e x) : Ω) := by
      change (e (e.symm (τ (e x))) : Ω) = (τ (e x) : Ω)
      rw [e.apply_symm_apply]
    have h2 : (τ (e x) : Ω) = a x := by
      rw [hτ (e x)]
      simp only [φ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
    exact h1.trans h2
  exact Set.Subset.antisymm (hsub j₁ j₂) (hsub j₂ j₁)

/-- If a rational prime `q` is unramified in a finite Galois subextension
`F ⊆ SeparableClosure ℚ`, then for every local embedding `τ` at `q`, the image of local inertia
lies in `F.fixingSubgroup`. -/
theorem local_inertia_le_fixingSubgroup_of_isUnramifiedAtPrime
    (F : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ F] [IsGalois ℚ F]
    {q : ℕ} (hq : q.Prime) (hunr : IsUnramifiedAtPrime F q)
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ((ratPrimePlace q hq).adicCompletion ℚ))
    (σ : Field.absoluteGaloisGroup ((ratPrimePlace q hq).adicCompletion ℚ))
    (hσ : σ ∈ inertiaSubgroup ((ratPrimePlace q hq).adicCompletion ℚ)) :
    absoluteGaloisGroupMap τ
      (absoluteGaloisGroupRestrictEquiv ((ratPrimePlace q hq).adicCompletion ℚ) σ) ∈
      F.fixingSubgroup := by
  let _ : NumberField F := NumberField.of_module_finite ℚ F
  let vq : HeightOneSpectrum (𝓞 ℚ) := ratPrimePlace q hq
  let K_v := vq.adicCompletion ℚ
  obtain ⟨wF, hwF⟩ := exists_heightOneSpectrum_liesOver (L := F) vq
  let _ := hwF
  have hwF_int : wF.asIdeal.LiesOver (Ideal.span {(q : ℤ)}) :=
    (liesOver_span_iff_liesOver_ratPrimePlace hq wF.asIdeal).mpr hwF
  let _ := hwF_int
  have hram1 : wF.asIdeal.ramificationIdx (𝓞 ℚ) = 1 := by
    rw [Ideal.ramificationIdx_ringOfIntegers_rat_eq_int]
    have hunr' : _root_.Algebra.IsUnramifiedIn (𝓞 F) (Ideal.span {(q : ℤ)}) :=
      (isUnramifiedAtPrime_iff F q).mp hunr
    exact (_root_.Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mp hunr')
      wF.asIdeal hwF_int
  have : Finite (𝓞 ℚ ⧸ vq.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient vq.ne_bot
  have : Finite (𝓞 F ⧸ wF.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient wF.ne_bot
  have hunr_loc : TauCeti.IsUnramified K_v (wF.adicCompletion F) := by
    rw [TauCeti.isUnramified_iff_ramificationIndex_eq_one,
      HeightOneSpectrum.ramificationIndex_adicCompletion vq wF]
    exact hram1
  have := hunr_loc
  have : _root_.Algebra.IsSeparable K_v (wF.adicCompletion F) :=
    (HeightOneSpectrum.isGalois_adicCompletion vq wF).to_isSeparable
  let κ : wF.adicCompletion F →ₐ[K_v] SeparableClosure K_v := IsSepClosed.lift
  let E_loc : IntermediateField K_v (SeparableClosure K_v) := κ.fieldRange
  let e_loc : wF.adicCompletion F ≃ₐ[K_v] E_loc := κ.equivFieldRange
  have : FiniteDimensional K_v E_loc := e_loc.toLinearEquiv.finiteDimensional
  let _ : ValuativeRel E_loc :=
    finiteIntermediateFieldValuativeRel K_v (SeparableClosure K_v) E_loc
  let _ : TopologicalSpace E_loc :=
    finiteIntermediateFieldTopology K_v (SeparableClosure K_v) E_loc
  have : IsNonarchimedeanLocalField E_loc :=
    finiteIntermediateField_isNonarchimedeanLocalField K_v (SeparableClosure K_v) E_loc
  have : ValuativeExtension K_v E_loc :=
    finiteIntermediateField_valuativeExtension K_v (SeparableClosure K_v) E_loc
  have hunr_Eloc : TauCeti.IsUnramified K_v E_loc := TauCeti.IsUnramified.of_algEquiv e_loc
  have hfix_Eloc :
      (inertiaSubgroup K_v).map (absoluteGaloisGroupRestrictEquiv K_v).toMonoidHom ≤
        E_loc.fixingSubgroup :=
    (map_inertiaSubgroup_le_fixingSubgroup_iff E_loc).mpr hunr_Eloc
  have hσ_fix : absoluteGaloisGroupRestrictEquiv K_v σ ∈ E_loc.fixingSubgroup :=
    hfix_Eloc ⟨σ, hσ, rfl⟩
  let j₁ : F →ₐ[ℚ] SeparableClosure K_v := τ.comp F.val
  let j₂ : F →ₐ[ℚ] SeparableClosure K_v :=
    { (κ.toRingHom.comp (algebraMap F (wF.adicCompletion F))) with
      commutes' := fun r ↦ by
        change κ (algebraMap F (wF.adicCompletion F) (algebraMap ℚ F r)) =
          algebraMap ℚ (SeparableClosure K_v) r
        have hsc : algebraMap F (wF.adicCompletion F) (algebraMap ℚ F r) =
            algebraMap K_v (wF.adicCompletion F) (algebraMap ℚ K_v r) := by
          rw [← IsScalarTower.algebraMap_apply ℚ F (wF.adicCompletion F),
            ← IsScalarTower.algebraMap_apply ℚ K_v (wF.adicCompletion F)]
        rw [hsc, κ.commutes]
        rfl }
  have hrange : Set.range j₁ = Set.range j₂ := algHom_range_eq_of_normal F j₁ j₂
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have hj1_mem : τ x ∈ Set.range j₁ := ⟨⟨x, hx⟩, rfl⟩
  rw [hrange] at hj1_mem
  obtain ⟨y, hy⟩ := hj1_mem
  have hy_Eloc : τ x ∈ E_loc := ⟨algebraMap F (wF.adicCompletion F) y, hy⟩
  have hfix_τx : absoluteGaloisGroupRestrictEquiv K_v σ (τ x) = τ x :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ_fix (τ x) hy_Eloc
  apply τ.injective
  exact (absoluteGaloisGroupMap_commutes τ (absoluteGaloisGroupRestrictEquiv K_v σ) x).trans hfix_τx

/-- For a prime `r ≡ 3 (mod 4)`, builds the imaginary quadratic subfield `F ⊆ SeparableClosure ℚ`
modelled on `ℚ(√(-r))` together with its quadratic character `χ : AbsoluteGaloisGroup ℚ →* E`
landing in `α.ker`, which is totally complex and unramified at every prime `q ≠ r`. -/
theorem exists_imag_quadratic_character_prime
    {E Q : Type} [Group E] [Group Q] (α : E →* Q) (hcard : Nat.card α.ker = 2)
    {r : ℕ} (hr : r.Prime) (_ : r % 4 = 3) :
    ∃ (F : IntermediateField ℚ (SeparableClosure ℚ)) (_ : FiniteDimensional ℚ F)
      (_ : IsGalois ℚ F) (χ : AbsoluteGaloisGroup ℚ →* E),
      (∀ g : AbsoluteGaloisGroup ℚ, χ g ∈ α.ker) ∧
      χ.ker = F.fixingSubgroup ∧
      (∀ v : InfinitePlace F, v.IsComplex) ∧
      (∀ q : ℕ, q.Prime → q ≠ r → IsUnramifiedAtPrime F q) := by
  classical
  let d : ℤ := -(r : ℤ)
  have hd_neg : d < 0 := by omega
  have hd_mod4 : d % 4 = 1 := by omega
  have hsf : Squarefree d := by
    rw [← Int.squarefree_natAbs]
    simpa [d] using hr.squarefree
  have hnsq : ¬ IsSquare d := by
    rintro ⟨s, hs⟩
    have hnn : 0 ≤ s * s := mul_self_nonneg s
    omega
  let _ : Fact (¬ IsSquare d) := ⟨hnsq⟩
  let A := QuadraticAlgebra ℚ (d : ℚ) 0
  have hdiscrA : NumberField.discr A = d :=
    QuadraticAlgebra.discr_eq_of_mod_four_eq_one (d := d) hsf hd_mod4
  have hfinA : Module.finrank ℚ A = 2 :=
    NumberField.finrank_rat_eq_two (QuadraticAlgebra.minpoly_integralSqrt_omega (d := d))
      (QuadraticAlgebra.adjoin_integralSqrt_omega (d := d))
  have htcA : IsTotallyComplex A :=
    (QuadraticAlgebra.isTotallyComplex_iff (a := (d : ℚ))).mpr (by exact_mod_cast hd_neg)
  let ι : A →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  let F : IntermediateField ℚ (SeparableClosure ℚ) := ι.fieldRange
  let eAF : A ≃ₐ[ℚ] F := ι.equivFieldRange
  have : FiniteDimensional ℚ F := eAF.toLinearEquiv.finiteDimensional
  have : NumberField F := NumberField.of_module_finite ℚ F
  have hfinF : Module.finrank ℚ F = 2 := by
    rw [← eAF.toLinearEquiv.finrank_eq, hfinA]
  have : IsGalois ℚ F := by
    let σA : A ≃ₐ[ℚ] A := NumberField.quadraticConj
      (QuadraticAlgebra.minpoly_integralSqrt_omega (d := d))
      (QuadraticAlgebra.adjoin_integralSqrt_omega (d := d))
    have hσA_ne : σA ≠ 1 := NumberField.quadraticConj_ne_one _ _
    let σF : F ≃ₐ[ℚ] F := eAF.autCongr σA
    have hσF_ne : σF ≠ 1 := fun h ↦ hσA_ne ((eAF.autCongr).injective (h.trans (map_one _).symm))
    have hle : 2 ≤ Nat.card (F ≃ₐ[ℚ] F) := by
      have hpos : 0 < Nat.card (F ≃ₐ[ℚ] F) := Nat.card_pos
      have hne1 : Nat.card (F ≃ₐ[ℚ] F) ≠ 1 := fun hc1 ↦ by
        have : Subsingleton (F ≃ₐ[ℚ] F) := Finite.card_le_one_iff_subsingleton.mp hc1.le
        exact hσF_ne (Subsingleton.elim _ _)
      omega
    have hge : Nat.card (F ≃ₐ[ℚ] F) ≤ 2 := by
      have hc := AlgEquiv.card_le (F := ℚ) (K := F)
      rw [← Nat.card_eq_fintype_card, hfinF] at hc
      exact hc
    exact IsGalois.of_card_aut_eq_finrank ℚ F (by omega)
  have hcardGal : Nat.card (F ≃ₐ[ℚ] F) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, hfinF]
  obtain ⟨σ₀, hσ₀_ne, hσ₀_sq, hσ₀_all⟩ := exists_unique_ne_one_of_card_eq_two hcardGal
  obtain ⟨z₀, hz₀_ne, hz₀_sq, _⟩ := exists_unique_ne_one_of_card_eq_two hcard
  let φGal : (F ≃ₐ[ℚ] F) →* E :=
    { toFun := fun σ ↦ if σ = 1 then 1 else (z₀ : E)
      map_one' := by simp only [↓reduceIte]
      map_mul' := fun σ τ ↦ by
        rcases hσ₀_all σ with rfl | rfl <;> rcases hσ₀_all τ with rfl | rfl
        · simp only [one_mul, ↓reduceIte]
        · simp only [one_mul, hσ₀_ne, ↓reduceIte]
        · simp only [mul_one, hσ₀_ne, ↓reduceIte]
        · have hz0E : (z₀ : E) * z₀ = 1 := by exact_mod_cast hz₀_sq
          simp only [hσ₀_sq, hσ₀_ne, ↓reduceIte, hz0E] }
  let χ : AbsoluteGaloisGroup ℚ →* E := φGal.comp (AlgEquiv.restrictNormalHom F)
  have hχ_mem_ker : ∀ g : AbsoluteGaloisGroup ℚ, χ g ∈ α.ker := by
    intro g
    change (if g.restrictNormal F = 1 then (1 : E) else (z₀ : E)) ∈ α.ker
    split_ifs
    · exact α.ker.one_mem
    · exact z₀.2
  have hχ_ker : χ.ker = F.fixingSubgroup := by
    ext g
    rw [MonoidHom.mem_ker, IntermediateField.mem_fixingSubgroup_iff]
    change (if g.restrictNormal F = 1 then (1 : E) else (z₀ : E)) = 1 ↔ ∀ x ∈ F, g x = x
    have hz0E_ne : (z₀ : E) ≠ 1 := fun h ↦ hz₀_ne (Subtype.ext h)
    split_ifs with hres
    · simp only [true_iff]
      intro x hx
      have hcomm := AlgEquiv.restrictNormal_commutes g F ⟨x, hx⟩
      rw [hres, AlgEquiv.one_apply] at hcomm
      exact hcomm.symm
    · simp only [hz0E_ne, false_iff]
      intro hall
      apply hres
      apply AlgEquiv.ext
      intro x
      apply Subtype.ext
      rw [AlgEquiv.one_apply]
      exact (AlgEquiv.restrictNormal_commutes g F x).trans (hall x.1 x.2)
  have htcF : ∀ v : InfinitePlace F, v.IsComplex := by
    intro v
    have hcomp : (v.comap eAF.toRingHom).IsComplex := htcA.isComplex _
    rw [← InfinitePlace.not_isReal_iff_isComplex] at hcomp ⊢
    exact fun hv ↦ hcomp (hv.comap eAF.toRingHom)
  have hunr : ∀ q : ℕ, q.Prime → q ≠ r → IsUnramifiedAtPrime F q := by
    intro q hqp hqr
    rw [isUnramifiedAtPrime_iff]
    dsimp only
    have hnot_ram : q ∉ _root_.NumberField.ramifiedPrimes F := by
      rw [← eAF.ramifiedPrimes_eq, _root_.NumberField.mem_ramifiedPrimes_iff_dvd_discr hqp,
        hdiscrA, dvd_neg, Int.natCast_dvd_natCast]
      exact fun hdvd ↦ hqr ((hr.dvd_iff_eq hqp.ne_one).mp hdvd).symm
    rw [_root_.NumberField.mem_ramifiedPrimes_iff, not_and, not_not] at hnot_ram
    exact hnot_ram hqp
  exact ⟨F, inferInstance, inferInstance, χ, hχ_mem_ker, hχ_ker, htcF, hunr⟩

/-- If `K / ℚ` is totally real, `L₁ / ℚ` is a non-totally-real central `C₂`-extension of `K` cut out
by `β₁`, and `F / ℚ` is a totally complex quadratic field cut out by `χ`, then the twisted field
`L₂` cut out by `β₁ * χ` is totally real. -/
theorem isTotallyReal_of_imag_twist
    {E Q : Type} [Group E] [Group Q]
    (α : E →* Q) (hcard : Nat.card α.ker = 2)
    (K L₁ F L₂ : IntermediateField ℚ (SeparableClosure ℚ)) [IsGalois ℚ K]
    [FiniteDimensional ℚ L₁] [IsGalois ℚ L₁]
    [FiniteDimensional ℚ F] [IsGalois ℚ F]
    [FiniteDimensional ℚ L₂] [IsGalois ℚ L₂]
    (hKL₁ : K ≤ L₁) (hL₂_le : L₂ ≤ L₁ ⊔ F)
    (eQ : (K ≃ₐ[ℚ] K) ≃* Q)
    (β₁ χ β₂ : AbsoluteGaloisGroup ℚ →* E)
    (hβ₁_comp : ∀ g : AbsoluteGaloisGroup ℚ, α (β₁ g) = eQ (g.restrictNormal K))
    (hχ_mem : ∀ g : AbsoluteGaloisGroup ℚ, χ g ∈ α.ker)
    (hβ₂_def : ∀ g : AbsoluteGaloisGroup ℚ, β₂ g = β₁ g * χ g)
    (hL₁_fix : L₁.fixingSubgroup = β₁.ker)
    (hF_fix : F.fixingSubgroup = χ.ker)
    (hL₂_fix : L₂.fixingSubgroup = β₂.ker)
    (hK_real : IsTotallyReal K)
    (hL₁_not_real : ¬ IsTotallyReal L₁)
    (hF_complex : ∀ v : InfinitePlace F, v.IsComplex) :
    IsTotallyReal L₂ := by
  obtain ⟨z₀, _, hz₀_sq, hz₀_all⟩ := exists_unique_ne_one_of_card_eq_two hcard
  have hL₁_all_complex : ∀ v : InfinitePlace L₁, v.IsComplex := by
    intro v
    have hex : ∃ v₀ : InfinitePlace L₁, ¬ v₀.IsReal := by
      by_contra h
      push Not at h
      exact hL₁_not_real ((isTotallyReal_iff L₁).mpr h)
    obtain ⟨v₀, hv₀⟩ := hex
    have hcomap : v₀.comap (algebraMap ℚ L₁) = v.comap (algebraMap ℚ L₁) := Subsingleton.elim _ _
    obtain ⟨σ, rfl⟩ := InfinitePlace.exists_smul_eq_of_comap_eq hcomap
    rw [← InfinitePlace.not_isReal_iff_isComplex, InfinitePlace.isReal_smul_iff]
    exact hv₀
  let M : IntermediateField ℚ (SeparableClosure ℚ) := L₁ ⊔ F
  have _ : FiniteDimensional ℚ M := finiteDimensional_sup L₁ F
  have _ : IsGalois ℚ M := isGalois_sup L₁ F
  have _ : NumberField M := NumberField.of_module_finite ℚ M
  have _ : NumberField L₂ := NumberField.of_module_finite ℚ L₂
  have hKM : K ≤ M := hKL₁.trans le_sup_left
  let _ : _root_.Algebra L₂ M := (IntermediateField.inclusion hL₂_le).toAlgebra
  have _ : IsScalarTower ℚ L₂ M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : _root_.Algebra L₁ M := (IntermediateField.inclusion (le_sup_left : L₁ ≤ M)).toAlgebra
  have _ : IsScalarTower ℚ L₁ M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : _root_.Algebra F M := (IntermediateField.inclusion (le_sup_right : F ≤ M)).toAlgebra
  have _ : IsScalarTower ℚ F M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : _root_.Algebra K M := (IntermediateField.inclusion hKM).toAlgebra
  have _ : IsScalarTower ℚ K M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  rw [isTotallyReal_iff]
  intro v
  by_contra hv_not_real
  have hv_comp : v.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hv_not_real
  obtain ⟨w, hw_comap⟩ := InfinitePlace.comap_surjective (K := M) v
  have hw_comp : w.IsComplex := by
    rw [← InfinitePlace.not_isReal_iff_isComplex]
    intro hw_real
    exact hv_not_real (hw_comap ▸ hw_real.comap (algebraMap L₂ M))
  have hw_ram : w.IsRamified ℚ :=
    InfinitePlace.isRamified_iff.mpr
      ⟨hw_comp, Subsingleton.elim (w.comap (algebraMap ℚ M)) Rat.infinitePlace ▸
        Rat.isReal_infinitePlace⟩
  let c : M ≃ₐ[ℚ] M := TauCeti.NumberField.complexConjugationAt ℚ w hw_ram
  obtain ⟨g, hg⟩ := AlgEquiv.restrictNormalHom_surjective (F := ℚ) (E := SeparableClosure ℚ)
    (K₁ := M) c
  have hres_sub : ∀ (X : IntermediateField ℚ (SeparableClosure ℚ)) [IsGalois ℚ X]
      (hXM : X ≤ M) [_root_.Algebra X M] [IsScalarTower ℚ X M],
      (∀ x : X, ((algebraMap X M x : M) : SeparableClosure ℚ) = (x : SeparableClosure ℚ)) →
      g.restrictNormal X = c.restrictNormal X := by
    intro X _ hXM _ _ halg
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    have h1 := AlgEquiv.restrictNormal_commutes g X x
    have h2 : ((c.restrictNormal X x : X) : SeparableClosure ℚ) =
        ((c (algebraMap X M x) : M) : SeparableClosure ℚ) := by
      rw [← halg (c.restrictNormal X x), AlgEquiv.restrictNormal_commutes c X x]
    have h3a : ((c (algebraMap X M x) : M) : SeparableClosure ℚ) =
        ((g.restrictNormal M (algebraMap X M x) : M) : SeparableClosure ℚ) := by
      have hg' : g.restrictNormal M = c := hg
      rw [hg']
    have h3b : ((g.restrictNormal M (algebraMap X M x) : M) : SeparableClosure ℚ) = g x.1 := by
      have hcomm := AlgEquiv.restrictNormal_commutes g M (algebraMap X M x)
      exact hcomm.trans (congrArg g (halg x))
    exact h1.trans (h2.trans (h3a.trans h3b)).symm
  have hgK : g.restrictNormal K = 1 := by
    rw [hres_sub K hKM (fun _ ↦ rfl)]
    exact TauCeti.NumberField.complexConjugationAt_restrictNormal_eq_one_of_isReal ℚ w hw_ram
      ((isTotallyReal_iff K).mp hK_real _)
  have hgL₁_ne : g.restrictNormal L₁ ≠ 1 := by
    rw [hres_sub L₁ le_sup_left (fun _ ↦ rfl),
      TauCeti.NumberField.complexConjugationAt_restrictNormal_of_isComplex ℚ w hw_ram
        (hL₁_all_complex _)]
    exact TauCeti.NumberField.complexConjugationAt_ne_one ℚ _ _
  have hgF_ne : g.restrictNormal F ≠ 1 := by
    rw [hres_sub F le_sup_right (fun _ ↦ rfl),
      TauCeti.NumberField.complexConjugationAt_restrictNormal_of_isComplex ℚ w hw_ram
        (hF_complex _)]
    exact TauCeti.NumberField.complexConjugationAt_ne_one ℚ _ _
  have hgL₂_ne : g.restrictNormal L₂ ≠ 1 := by
    have hw_L₂_comp : (w.comap (algebraMap L₂ M)).IsComplex := by
      change (fun x : InfinitePlace M ↦ x.comap (algebraMap L₂ M)) w |>.IsComplex
      rw [hw_comap]
      exact hv_comp
    rw [hres_sub L₂ hL₂_le (fun _ ↦ rfl),
      TauCeti.NumberField.complexConjugationAt_restrictNormal_of_isComplex ℚ w hw_ram hw_L₂_comp]
    exact TauCeti.NumberField.complexConjugationAt_ne_one ℚ _ _
  have hnot_fix : ∀ (X : IntermediateField ℚ (SeparableClosure ℚ)) [IsGalois ℚ X],
      g.restrictNormal X ≠ 1 → g ∉ X.fixingSubgroup := by
    intro X _ hne hmem
    apply hne
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    rw [AlgEquiv.one_apply]
    exact (AlgEquiv.restrictNormal_commutes g X x).trans
      ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hmem x.1 x.2)
  have hβ₁_ker : β₁ g ∈ α.ker := by
    rw [MonoidHom.mem_ker, hβ₁_comp g, hgK, map_one]
  have hβ₁_ne : β₁ g ≠ 1 := fun h1 ↦ hnot_fix L₁ hgL₁_ne (hL₁_fix ▸ h1)
  have hχ_ne : χ g ≠ 1 := fun h1 ↦ hnot_fix F hgF_ne (hF_fix ▸ h1)
  have hβ₂_ne : β₂ g ≠ 1 := fun h1 ↦ hnot_fix L₂ hgL₂_ne (hL₂_fix ▸ h1)
  have hβ₁_eq : β₁ g = (z₀ : E) := by
    rcases hz₀_all ⟨β₁ g, hβ₁_ker⟩ with h1 | hz
    · exact absurd (congrArg Subtype.val h1) hβ₁_ne
    · exact congrArg Subtype.val hz
  have hχ_eq : χ g = (z₀ : E) := by
    rcases hz₀_all ⟨χ g, hχ_mem g⟩ with h1 | hz
    · exact absurd (congrArg Subtype.val h1) hχ_ne
    · exact congrArg Subtype.val hz
  apply hβ₂_ne
  rw [hβ₂_def, hβ₁_eq, hχ_eq]
  exact_mod_cast hz₀_sq

/-! ### Section 2: `Q₈` and `S₄` element-structure helpers -/

/-- In `QuaternionGroup 2`, every element outside `{1, a 2}` has square `a 2` and order `4`. -/
private theorem q8_sq_eq_a_two {g : QuaternionGroup 2}
    (h1 : g ≠ 1) (h2 : g ≠ QuaternionGroup.a 2) :
    g ^ 2 = QuaternionGroup.a 2 ∧ g ^ 4 = 1 := by
  revert g h1 h2
  decide

/-- In `QuaternionGroup 2`, two non-central elements not in the same coset of `⟨a 2⟩` satisfy
`v * u * v⁻¹ = u ^ 3` and `u ^ 4 = 1`. -/
private theorem q8_anticomm_of_not_coset {u v : QuaternionGroup 2}
    (hu1 : u ≠ 1) (hu2 : u ≠ QuaternionGroup.a 2)
    (hv1 : v ≠ 1) (hv2 : v ≠ QuaternionGroup.a 2)
    (huv1 : v * u⁻¹ ≠ 1) (huv2 : v * u⁻¹ ≠ QuaternionGroup.a 2) :
    v * u * v⁻¹ = u ^ 3 ∧ u ^ 4 = 1 := by
  revert u v hu1 hu2 hv1 hv2 huv1 huv2
  decide

/-- In a subgroup `H ≃* QuaternionGroup 2` containing an order-`2` subgroup `K`, `K` consists of
`1` and the unique element of order `2` in `H`, and every element of `H \ K` squares to that unique
involution. -/
theorem sq_eq_of_mulEquiv_q8 {G : Type*} [Group G]
    {H K : Subgroup G} (hKH : K ≤ H) (hK_card : Nat.card K = 2)
    (eQ8 : H ≃* QuaternionGroup 2) :
    ∃ z₀ : G, z₀ ∈ K ∧ z₀ ≠ 1 ∧ z₀ ^ 2 = 1 ∧ (∀ z ∈ K, z = 1 ∨ z = z₀) ∧
      (∀ u ∈ H, u ∉ K → u ^ 2 = z₀ ∧ u ^ 4 = 1) ∧
      (∀ u ∈ H, ∀ v ∈ H, u ∉ K → v ∉ K → v * u⁻¹ ∉ K → v * u * v⁻¹ = u ^ 3 ∧ u ^ 4 = 1) := by
  obtain ⟨z, hz_ne, hz_sq, hz_all⟩ := exists_unique_ne_one_of_card_eq_two hK_card
  have hz_ne1 : (z : G) ≠ 1 := fun h ↦ hz_ne (Subtype.ext h)
  have hz_sqG : (z : G) ^ 2 = 1 := by
    rw [sq]
    exact_mod_cast hz_sq
  have hzH : (z : G) ∈ H := hKH z.2
  have hez_ord : orderOf (eQ8 ⟨z.1, hzH⟩) = 2 := by
    have hord : orderOf (eQ8.toMonoidHom ⟨z.1, hzH⟩) = orderOf (⟨z.1, hzH⟩ : H) :=
      orderOf_injective eQ8.toMonoidHom eQ8.injective ⟨z.1, hzH⟩
    change orderOf (eQ8.toMonoidHom ⟨z.1, hzH⟩) = 2
    rw [hord]
    have h1 : (⟨z.1, hzH⟩ : H) ^ 2 = 1 := Subtype.ext hz_sqG
    have hne : (⟨z.1, hzH⟩ : H) ≠ 1 := fun h ↦ hz_ne1 (congrArg Subtype.val h)
    exact orderOf_eq_prime h1 hne
  have hez_eq : eQ8 ⟨z.1, hzH⟩ = QuaternionGroup.a 2 :=
    (QuaternionGroup.orderOf_eq_two_iff (by decide : (2 : ℕ) ≠ 0)).mp hez_ord
  have hmemK_iff : ∀ u : H, (u : G) ∈ K ↔ eQ8 u = 1 ∨ eQ8 u = QuaternionGroup.a 2 := by
    intro u
    constructor
    · intro huK
      rcases hz_all ⟨u.1, huK⟩ with h1 | h2
      · left
        have hu1 : u = 1 := Subtype.ext (congrArg (Subtype.val : K → G) h1)
        rw [hu1, map_one]
      · right
        have huz : u = ⟨z.1, hzH⟩ := Subtype.ext (congrArg (Subtype.val : K → G) h2)
        rw [huz, hez_eq]
    · rintro (h1 | h2)
      · have hu1 : u = 1 := eQ8.injective (h1.trans (map_one eQ8).symm)
        rw [hu1]
        exact K.one_mem
      · have huz : u = ⟨z.1, hzH⟩ := eQ8.injective (h2.trans hez_eq.symm)
        rw [huz]
        exact z.2
  refine ⟨z.1, z.2, hz_ne1, hz_sqG, fun x hx ↦ ?_, fun u hu huK ↦ ?_,
    fun u hu v hv huK hvK huvK ↦ ?_⟩
  · rcases hz_all ⟨x, hx⟩ with h1 | h2
    · exact Or.inl (congrArg Subtype.val h1)
    · exact Or.inr (congrArg Subtype.val h2)
  · have hne1 : eQ8 ⟨u, hu⟩ ≠ 1 := fun h ↦ huK ((hmemK_iff ⟨u, hu⟩).mpr (Or.inl h))
    have hne2 : eQ8 ⟨u, hu⟩ ≠ QuaternionGroup.a 2 :=
      fun h ↦ huK ((hmemK_iff ⟨u, hu⟩).mpr (Or.inr h))
    obtain ⟨hsq, h4⟩ := q8_sq_eq_a_two hne1 hne2
    refine ⟨?_, ?_⟩
    · have : (⟨u, hu⟩ : H) ^ 2 = ⟨z.1, hzH⟩ := eQ8.injective (by rw [map_pow, hsq, hez_eq])
      exact congrArg Subtype.val this
    · have : (⟨u, hu⟩ : H) ^ 4 = 1 := eQ8.injective (by rw [map_pow, h4, map_one])
      exact congrArg Subtype.val this
  · have hu1 : eQ8 ⟨u, hu⟩ ≠ 1 := fun h ↦ huK ((hmemK_iff ⟨u, hu⟩).mpr (Or.inl h))
    have hu2 : eQ8 ⟨u, hu⟩ ≠ QuaternionGroup.a 2 :=
      fun h ↦ huK ((hmemK_iff ⟨u, hu⟩).mpr (Or.inr h))
    have hv1 : eQ8 ⟨v, hv⟩ ≠ 1 := fun h ↦ hvK ((hmemK_iff ⟨v, hv⟩).mpr (Or.inl h))
    have hv2 : eQ8 ⟨v, hv⟩ ≠ QuaternionGroup.a 2 :=
      fun h ↦ hvK ((hmemK_iff ⟨v, hv⟩).mpr (Or.inr h))
    have huv1 : eQ8 ⟨v, hv⟩ * (eQ8 ⟨u, hu⟩)⁻¹ ≠ 1 := by
      rw [← map_inv, ← map_mul]
      exact fun h ↦ huvK ((hmemK_iff (⟨v, hv⟩ * ⟨u, hu⟩⁻¹)).mpr (Or.inl h))
    have huv2 : eQ8 ⟨v, hv⟩ * (eQ8 ⟨u, hu⟩)⁻¹ ≠ QuaternionGroup.a 2 := by
      rw [← map_inv, ← map_mul]
      exact fun h ↦ huvK ((hmemK_iff (⟨v, hv⟩ * ⟨u, hu⟩⁻¹)).mpr (Or.inr h))
    obtain ⟨hconj, h4⟩ := q8_anticomm_of_not_coset hu1 hu2 hv1 hv2 huv1 huv2
    refine ⟨?_, ?_⟩
    · have : (⟨v, hv⟩ : H) * ⟨u, hu⟩ * (⟨v, hv⟩ : H)⁻¹ = (⟨u, hu⟩ : H) ^ 3 :=
        eQ8.injective (by rw [map_mul, map_mul, map_inv, map_pow, hconj])
      exact congrArg Subtype.val this
    · have : (⟨u, hu⟩ : H) ^ 4 = 1 := eQ8.injective (by rw [map_pow, h4, map_one])
      exact congrArg Subtype.val this

/-- Explicit kernel-evaluation helper for `TauCeti.symmetricGroupFourMatchingHom`: `σ ∈ ker` iff
conjugation by `σ` fixes the matchings `M₀ = (01)(23)` and `M₁ = (03)(12)`. -/
private lemma mem_ker_matchingHom_iff_commute (σ : Equiv.Perm (Fin 4)) :
    σ ∈ TauCeti.symmetricGroupFourMatchingHom.ker ↔
      σ * (Equiv.swap 0 1 * Equiv.swap 2 3) = (Equiv.swap 0 1 * Equiv.swap 2 3) * σ ∧
      σ * (Equiv.swap 0 3 * Equiv.swap 1 2) = (Equiv.swap 0 3 * Equiv.swap 1 2) * σ := by
  have hm2 : Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 =
      (Equiv.swap 0 1 * Equiv.swap 2 3) * (Equiv.swap 0 3 * Equiv.swap 1 2) := by decide
  rw [MonoidHom.mem_ker, Equiv.ext_iff]
  constructor
  · intro h
    have h0 := TauCeti.symmetricGroupFourMatching_symmetricGroupFourMatchingHom_apply σ 0
    have h1 := TauCeti.symmetricGroupFourMatching_symmetricGroupFourMatchingHom_apply σ 1
    rw [h 0, Equiv.Perm.one_apply, TauCeti.symmetricGroupFourMatching_zero] at h0
    rw [h 1, Equiv.Perm.one_apply, TauCeti.symmetricGroupFourMatching_one] at h1
    exact ⟨by calc σ * (Equiv.swap 0 1 * Equiv.swap 2 3)
            = (σ * (Equiv.swap 0 1 * Equiv.swap 2 3) * σ⁻¹) * σ := by group
          _ = (Equiv.swap 0 1 * Equiv.swap 2 3) * σ := by rw [← h0],
      by calc σ * (Equiv.swap 0 3 * Equiv.swap 1 2)
            = (σ * (Equiv.swap 0 3 * Equiv.swap 1 2) * σ⁻¹) * σ := by group
          _ = (Equiv.swap 0 3 * Equiv.swap 1 2) * σ := by rw [← h1]⟩
  · rintro ⟨hc0, hc1⟩ m
    apply TauCeti.symmetricGroupFourMatching_injective
    rw [TauCeti.symmetricGroupFourMatching_symmetricGroupFourMatchingHom_apply,
      Equiv.Perm.one_apply]
    fin_cases m
    · change σ * TauCeti.symmetricGroupFourMatching 0 * σ⁻¹ = TauCeti.symmetricGroupFourMatching 0
      rw [TauCeti.symmetricGroupFourMatching_zero, hc0]; group
    · change σ * TauCeti.symmetricGroupFourMatching 1 * σ⁻¹ = TauCeti.symmetricGroupFourMatching 1
      rw [TauCeti.symmetricGroupFourMatching_one, hc1]; group
    · change σ * TauCeti.symmetricGroupFourMatching 2 * σ⁻¹ = TauCeti.symmetricGroupFourMatching 2
      rw [TauCeti.symmetricGroupFourMatching_two, hm2]
      calc σ * ((Equiv.swap 0 1 * Equiv.swap 2 3) * (Equiv.swap 0 3 * Equiv.swap 1 2)) * σ⁻¹
          = (σ * (Equiv.swap 0 1 * Equiv.swap 2 3)) * (Equiv.swap 0 3 * Equiv.swap 1 2) * σ⁻¹ := by
              group
        _ = ((Equiv.swap 0 1 * Equiv.swap 2 3) * σ) * (Equiv.swap 0 3 * Equiv.swap 1 2) * σ⁻¹ := by
              rw [hc0]
        _ = (Equiv.swap 0 1 * Equiv.swap 2 3) * (σ * (Equiv.swap 0 3 * Equiv.swap 1 2)) * σ⁻¹ := by
              group
        _ = (Equiv.swap 0 1 * Equiv.swap 2 3) * ((Equiv.swap 0 3 * Equiv.swap 1 2) * σ) * σ⁻¹ := by
              rw [hc1]
        _ = (Equiv.swap 0 1 * Equiv.swap 2 3) * (Equiv.swap 0 3 * Equiv.swap 1 2) := by group

/-- In `S₄`, every `4`-cycle `x` has `Perm.sign x = -1`, `x ^ 2 ∈ V₄ \ {1}`, and centralizer equal
to `{1, x, x ^ 2, x ^ 3}`. -/
theorem perm_fin_four_four_cycle_props (x : Equiv.Perm (Fin 4))
    (h4 : x ^ 4 = 1) (h2 : x ^ 2 ≠ 1) :
    Equiv.Perm.sign x = -1 ∧
      x ^ 2 ∈ TauCeti.symmetricGroupFourMatchingHom.ker ∧
      x ^ 2 ≠ 1 ∧
      (∀ y : Equiv.Perm (Fin 4), y * x = x * y → y = 1 ∨ y = x ∨ y = x ^ 2 ∨ y = x ^ 3) ∧
      (∀ y : Equiv.Perm (Fin 4), y ^ 2 = x ^ 2 → y = x ∨ y = x ^ 3) := by
  have h1 : Equiv.Perm.sign x = -1 ∧
      ((x ^ 2) * (Equiv.swap 0 1 * Equiv.swap 2 3) = (Equiv.swap 0 1 * Equiv.swap 2 3) * (x ^ 2) ∧
       (x ^ 2) * (Equiv.swap 0 3 * Equiv.swap 1 2) = (Equiv.swap 0 3 * Equiv.swap 1 2) * (x ^ 2)) ∧
      (∀ y : Equiv.Perm (Fin 4), y * x = x * y → y = 1 ∨ y = x ∨ y = x ^ 2 ∨ y = x ^ 3) ∧
      (∀ y : Equiv.Perm (Fin 4), y ^ 2 = x ^ 2 → y = x ∨ y = x ^ 3) := by
    revert x h4 h2
    decide
  exact ⟨h1.1, (mem_ker_matchingHom_iff_commute (x ^ 2)).mpr h1.2.1, h2, h1.2.2.1, h1.2.2.2⟩

/-- In `S₄`, every odd involution (`s ^ 2 = 1`, `sign s = -1`) is conjugate to `Equiv.swap 0 1`,
and every even involution (`v ^ 2 = 1`, `sign v = 1`) lies in `V₄`. -/
theorem perm_fin_four_involution_props (s : Equiv.Perm (Fin 4)) (hs : s ^ 2 = 1) :
    (Equiv.Perm.sign s = -1 → ∃ g : Equiv.Perm (Fin 4), s = g * Equiv.swap 0 1 * g⁻¹) ∧
      (Equiv.Perm.sign s = 1 → s ∈ TauCeti.symmetricGroupFourMatchingHom.ker) := by
  have h : (Equiv.Perm.sign s = -1 → ∃ g : Equiv.Perm (Fin 4), s = g * Equiv.swap 0 1 * g⁻¹) ∧
      (Equiv.Perm.sign s = 1 →
        s * (Equiv.swap 0 1 * Equiv.swap 2 3) = (Equiv.swap 0 1 * Equiv.swap 2 3) * s ∧
        s * (Equiv.swap 0 3 * Equiv.swap 1 2) = (Equiv.swap 0 3 * Equiv.swap 1 2) * s) := by
    revert s hs
    decide
  exact ⟨h.1, fun hs1 ↦ (mem_ker_matchingHom_iff_commute s).mpr (h.2 hs1)⟩

/-- If `α : E →* G` is a group homomorphism with `Nat.card α.ker = 2`, `H ≤ E` contains `α.ker`
inside a `Q₈`-subgroup `S ≤ E` (`S ≃* QuaternionGroup 2`) with `H ∩ S` strictly larger than `α.ker`
(i.e. some `x ∈ H ∩ S` with `α x ≠ 1`), then `α.ker ≤ H` and
`Nat.card H = 2 * Nat.card (H.map α)`. -/
theorem card_eq_two_mul_map_of_mem_q8
    {E G : Type*} [Group E] [Group G]
    (α : E →* G) (hcard : Nat.card α.ker = 2)
    {S H : Subgroup E} (hkerS : α.ker ≤ S) (eQ8 : S ≃* QuaternionGroup 2)
    (hx : ∃ x ∈ H, x ∈ S ∧ α x ≠ 1) :
    Nat.card H = 2 * Nat.card (H.map α) := by
  obtain ⟨z₀, _, _, _, hz₀_all, hq8_sq, _⟩ := sq_eq_of_mulEquiv_q8 hkerS hcard eQ8
  obtain ⟨x, hxH, hxS, hαx⟩ := hx
  have hx_not_ker : x ∉ α.ker := fun h ↦ hαx (MonoidHom.mem_ker.mp h)
  have hz₀_in_H : z₀ ∈ H := by
    rw [← (hq8_sq x hxS hx_not_ker).1]
    exact H.pow_mem hxH 2
  have hker_le_H : α.ker ≤ H := fun z hz ↦ by
    rcases hz₀_all z hz with rfl | rfl
    · exact H.one_mem
    · exact hz₀_in_H
  let φ : H →* H.map α := α.subgroupMap H
  have hφ_surj : Function.Surjective φ := α.subgroupMap_surjective H
  have hker_eq : φ.ker = α.ker.subgroupOf H := by
    ext ⟨q, hq⟩
    simp [φ, MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff]
  have hcard_ker : Nat.card φ.ker = 2 := by
    rw [hker_eq, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hker_le_H).toEquiv, hcard]
  have hcard_quot : Nat.card (H ⧸ φ.ker) = Nat.card (H.map α) :=
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker, hcard_quot, hcard_ker, mul_comm]

/-! ### Section 3: Local-global lifting and decomposition bridges -/

/-- **Archimedean local lift over a totally real field**: if `K / ℚ` is totally real and finite
Galois, then for every infinite place `w` of `ℚ` the local absolute Galois group acts trivially on
`K`, so the trivial homomorphism `β_w = 1` lifts `eQ ∘ restrictNormal K` locally. -/
theorem exists_archimedean_local_lift_of_isTotallyReal
    {E Q : Type} [Group E] [Group Q] (α : E →* Q)
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (hK_real : IsTotallyReal K) (eQ : (K ≃ₐ[ℚ] K) ≃* Q)
    (w : InfinitePlace ℚ) :
    ∃ (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (InfinitePlace.Completion w))
      (β_w : AbsoluteGaloisGroup (InfinitePlace.Completion w) →* E),
      IsOpen (β_w.ker : Set (AbsoluteGaloisGroup (InfinitePlace.Completion w))) ∧
      ∀ g, α (β_w g) = eQ ((absoluteGaloisGroupMap τ g).restrictNormal K) := by
  let _ : NumberField K := NumberField.of_module_finite ℚ K
  let τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (InfinitePlace.Completion w) :=
    IsSepClosed.lift
  obtain ⟨vK⟩ : Nonempty (InfinitePlace K) := inferInstance
  have hvK_real : vK.IsReal := (isTotallyReal_iff K).mp hK_real vK
  let fℝ : K →+* ℝ := ComplexEmbedding.IsReal.embedding (InfinitePlace.isReal_iff.mp hvK_real)
  let eW : InfinitePlace.Completion w ≃+* ℝ :=
    InfinitePlace.Completion.ringEquivRealOfIsReal
      (Subsingleton.elim w Rat.infinitePlace ▸ Rat.isReal_infinitePlace)
  let j₂_base : K →ₐ[ℚ] InfinitePlace.Completion w :=
    (eW.symm.toRingHom.comp fℝ).toRatAlgHom
  let j₂ : K →ₐ[ℚ] SeparableClosure (InfinitePlace.Completion w) :=
    ((_root_.Algebra.ofId (InfinitePlace.Completion w)
      (SeparableClosure (InfinitePlace.Completion w))).restrictScalars ℚ).comp j₂_base
  let j₁ : K →ₐ[ℚ] SeparableClosure (InfinitePlace.Completion w) := τ.comp K.val
  have hrange : Set.range j₁ = Set.range j₂ := algHom_range_eq_of_normal K j₁ j₂
  refine ⟨τ, 1, by rw [MonoidHom.ker_one]; exact isOpen_univ, fun g ↦ ?_⟩
  have hres1 : (absoluteGaloisGroupMap τ g).restrictNormal K = 1 := by
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    rw [AlgEquiv.one_apply]
    have hcomm : ((absoluteGaloisGroupMap τ g).restrictNormal K x : SeparableClosure ℚ) =
        absoluteGaloisGroupMap τ g x.1 :=
      AlgEquiv.restrictNormal_commutes (absoluteGaloisGroupMap τ g) K x
    refine hcomm.trans (τ.injective ?_)
    have hmap := absoluteGaloisGroupMap_commutes τ g x.1
    have hmem : τ x.1 ∈ Set.range j₁ := ⟨x, rfl⟩
    rw [hrange] at hmem
    obtain ⟨y, hy⟩ := hmem
    refine hmap.trans ?_
    change g (τ x.1) = τ x.1
    rw [← hy]
    exact g.commutes (j₂_base y)
  rw [hres1, map_one, MonoidHom.one_apply, map_one]

private lemma exists_local_embedding_factor
    {Q : Type} [Group Q]
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (eQ : (K ≃ₐ[ℚ] K) ≃* Q)
    {p : ℕ} (hp : p.Prime)
    (hK_nf : let _ : NumberField K := NumberField.of_module_finite ℚ K
      ∃ w : HeightOneSpectrum (𝓞 K), w.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal) :
    let _ : NumberField K := NumberField.of_module_finite ℚ K
    let v := ratPrimePlace p hp
    let K_v := v.adicCompletion ℚ
    ∃ (w : HeightOneSpectrum (𝓞 K)) (_ : w.asIdeal.LiesOver v.asIdeal)
      (κ_sep : w.adicCompletion K →ₐ[K_v] SeparableClosure K_v)
      (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K_v),
      let π_v : AbsoluteGaloisGroup K_v →* Q :=
        (eQ.toMonoidHom.comp (AlgEquiv.restrictNormalHom K)).comp
          (absoluteGaloisGroupMap τ).toMonoidHom
      IsOpen (π_v.ker : Set (AbsoluteGaloisGroup K_v)) ∧
      (∀ x : K, τ x.1 = κ_sep (algebraMap K (w.adicCompletion K) x)) ∧
      Nat.card π_v.range = Module.finrank K_v (w.adicCompletion K) := by
  let _ : NumberField K := NumberField.of_module_finite ℚ K
  let v := ratPrimePlace p hp
  let K_v := v.adicCompletion ℚ
  obtain ⟨w, hw_over⟩ := hK_nf
  let _ := hw_over
  have : _root_.Algebra.IsSeparable K_v (w.adicCompletion K) :=
    (HeightOneSpectrum.isGalois_adicCompletion v w).to_isSeparable
  have : IsGalois K_v (w.adicCompletion K) := HeightOneSpectrum.isGalois_adicCompletion v w
  let κ_sep : w.adicCompletion K →ₐ[K_v] SeparableClosure K_v := IsSepClosed.lift
  let j_K : K →ₐ[ℚ] SeparableClosure K_v :=
    { (κ_sep.toRingHom.comp (algebraMap K (w.adicCompletion K))) with
      commutes' := fun r ↦ by
        change κ_sep (algebraMap K (w.adicCompletion K) (algebraMap ℚ K r)) =
          algebraMap ℚ (SeparableClosure K_v) r
        have hsc : algebraMap K (w.adicCompletion K) (algebraMap ℚ K r) =
            algebraMap K_v (w.adicCompletion K) (algebraMap ℚ K_v r) := by
          rw [← IsScalarTower.algebraMap_apply ℚ K (w.adicCompletion K),
            ← IsScalarTower.algebraMap_apply ℚ K_v (w.adicCompletion K)]
        rw [hsc, κ_sep.commutes]
        rfl }
  obtain ⟨τ, hτ⟩ := IsSepClosed.surjective_domRestrict_of_isSeparable (K := ℚ) K
    (E := SeparableClosure ℚ) (M := SeparableClosure K_v) j_K
  have hτ_K : ∀ x : K, τ x.1 = κ_sep (algebraMap K (w.adicCompletion K) x) := fun x ↦
    congrArg (fun φ : K →ₐ[ℚ] SeparableClosure K_v ↦ φ x) hτ
  let π_glob : AbsoluteGaloisGroup ℚ →* Q := eQ.toMonoidHom.comp (AlgEquiv.restrictNormalHom K)
  let π_v : AbsoluteGaloisGroup K_v →* Q := π_glob.comp (absoluteGaloisGroupMap τ).toMonoidHom
  have hπ_glob_ker : π_glob.ker = K.fixingSubgroup := by
    ext g
    rw [MonoidHom.mem_ker, IntermediateField.mem_fixingSubgroup_iff]
    change eQ (g.restrictNormal K) = 1 ↔ ∀ x ∈ K, g x = x
    rw [map_eq_one_iff _ eQ.injective]
    refine ⟨fun h x hx ↦ ?_, fun h ↦ ?_⟩
    · have hc := AlgEquiv.restrictNormal_commutes g K ⟨x, hx⟩
      rw [h, AlgEquiv.one_apply] at hc
      exact hc.symm
    · apply AlgEquiv.ext
      intro x
      apply Subtype.ext
      rw [AlgEquiv.one_apply]
      exact (AlgEquiv.restrictNormal_commutes g K x).trans (h x.1 x.2)
  have hπ_open : IsOpen (π_v.ker : Set (AbsoluteGaloisGroup K_v)) := by
    have hpre : (π_v.ker : Set (AbsoluteGaloisGroup K_v)) =
        (absoluteGaloisGroupMap τ) ⁻¹' (K.fixingSubgroup : Set (AbsoluteGaloisGroup ℚ)) := by
      ext g
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_preimage, ← hπ_glob_ker]
      rfl
    rw [hpre]
    exact K.fixingSubgroup_isOpen.preimage (absoluteGaloisGroupMap τ).continuous
  let incQ : MulAction.stabilizer (K ≃ₐ[ℚ] K) w.asIdeal →* Q :=
    eQ.toMonoidHom.comp (MulAction.stabilizer (K ≃ₐ[ℚ] K) w.asIdeal).subtype
  have hincQ_inj : Function.Injective incQ := eQ.injective.comp Subtype.val_injective
  have hrange_eq : π_v.range = incQ.range := by
    ext q
    simp only [MonoidHom.mem_range]
    constructor
    · rintro ⟨g, rfl⟩
      obtain ⟨σ_w, hσ_w⟩ : ∃ σ_w : w.adicCompletion K ≃ₐ[K_v] w.adicCompletion K,
          ∀ y : w.adicCompletion K, g (κ_sep y) = κ_sep (σ_w y) := by
        let _ : _root_.Algebra (w.adicCompletion K) (SeparableClosure K_v) :=
          κ_sep.toRingHom.toAlgebra
        have _ : IsScalarTower K_v (w.adicCompletion K) (SeparableClosure K_v) :=
          IsScalarTower.of_algebraMap_eq fun r ↦ (κ_sep.commutes r).symm
        exact ⟨g.restrictNormal (w.adicCompletion K),
          fun y ↦ (AlgEquiv.restrictNormal_commutes g (w.adicCompletion K) y).symm⟩
      let γ : MulAction.stabilizer (K ≃ₐ[ℚ] K) w.asIdeal :=
        (HeightOneSpectrum.decompositionEquiv v w).symm σ_w
      have hγ_loc : HeightOneSpectrum.decompositionHom v w γ = σ_w := by
        rw [← HeightOneSpectrum.coe_decompositionEquiv]
        exact (HeightOneSpectrum.decompositionEquiv v w).apply_symm_apply σ_w
      refine ⟨γ, ?_⟩
      change eQ γ.1 = eQ ((absoluteGaloisGroupMap τ g).restrictNormal K)
      apply congrArg eQ
      apply AlgEquiv.ext
      intro x
      apply Subtype.ext
      apply τ.injective
      have h1 : ((absoluteGaloisGroupMap τ g).restrictNormal K x : SeparableClosure ℚ) =
          absoluteGaloisGroupMap τ g x.1 :=
        AlgEquiv.restrictNormal_commutes (absoluteGaloisGroupMap τ g) K x
      have hdec := HeightOneSpectrum.decompositionHom_algebraMap (v := v) (w := w) γ x
      rw [hγ_loc] at hdec
      calc τ (γ.1 x : SeparableClosure ℚ)
          = κ_sep (algebraMap K (w.adicCompletion K) (γ.1 x)) := hτ_K (γ.1 x)
        _ = κ_sep (σ_w (algebraMap K (w.adicCompletion K) x)) := congrArg κ_sep hdec.symm
        _ = g (κ_sep (algebraMap K (w.adicCompletion K) x)) := (hσ_w _).symm
        _ = g (τ x.1) := congrArg g (hτ_K x).symm
        _ = τ (absoluteGaloisGroupMap τ g x.1) := (absoluteGaloisGroupMap_commutes τ g x.1).symm
        _ = τ ((absoluteGaloisGroupMap τ g).restrictNormal K x : SeparableClosure ℚ) :=
            congrArg τ h1.symm
    · rintro ⟨γ, rfl⟩
      let σ_w : w.adicCompletion K ≃ₐ[K_v] w.adicCompletion K :=
        HeightOneSpectrum.decompositionHom v w γ
      obtain ⟨g, hg⟩ : ∃ g : AbsoluteGaloisGroup K_v,
          ∀ y : w.adicCompletion K, g (κ_sep y) = κ_sep (σ_w y) := by
        let _ : _root_.Algebra (w.adicCompletion K) (SeparableClosure K_v) :=
          κ_sep.toRingHom.toAlgebra
        have _ : IsScalarTower K_v (w.adicCompletion K) (SeparableClosure K_v) :=
          IsScalarTower.of_algebraMap_eq fun r ↦ (κ_sep.commutes r).symm
        exact ⟨σ_w.liftNormal (SeparableClosure K_v),
          fun y ↦ σ_w.liftNormal_commutes (SeparableClosure K_v) y⟩
      refine ⟨g, ?_⟩
      change eQ ((absoluteGaloisGroupMap τ g).restrictNormal K) = eQ γ.1
      apply congrArg eQ
      apply AlgEquiv.ext
      intro x
      apply Subtype.ext
      apply τ.injective
      have h1 : ((absoluteGaloisGroupMap τ g).restrictNormal K x : SeparableClosure ℚ) =
          absoluteGaloisGroupMap τ g x.1 :=
        AlgEquiv.restrictNormal_commutes (absoluteGaloisGroupMap τ g) K x
      have hdec := HeightOneSpectrum.decompositionHom_algebraMap (v := v) (w := w) γ x
      calc τ ((absoluteGaloisGroupMap τ g).restrictNormal K x : SeparableClosure ℚ)
          = τ (absoluteGaloisGroupMap τ g x.1) := congrArg τ h1
        _ = g (τ x.1) := absoluteGaloisGroupMap_commutes τ g x.1
        _ = g (κ_sep (algebraMap K (w.adicCompletion K) x)) := congrArg g (hτ_K x)
        _ = κ_sep (σ_w (algebraMap K (w.adicCompletion K) x)) := hg _
        _ = κ_sep (algebraMap K (w.adicCompletion K) (γ.1 x)) := congrArg κ_sep hdec
        _ = τ (γ.1 x : SeparableClosure ℚ) := (hτ_K (γ.1 x)).symm
  have hcard_range : Nat.card π_v.range = Module.finrank K_v (w.adicCompletion K) := by
    rw [hrange_eq, MonoidHom.range_eq_map,
      Nat.card_congr (Subgroup.equivMapOfInjective ⊤ incQ hincQ_inj).symm.toEquiv,
      Subgroup.card_top, HeightOneSpectrum.card_stabilizer_eq_finrank_adicCompletion v w]
  exact ⟨w, hw_over, κ_sep, τ, hπ_open, hτ_K, hcard_range⟩

/-- **Chosen local embedding matching the decomposition and tame inertia data at a finite
place.** -/
theorem exists_local_embedding_tame_bridge
    {Q : Type} [Group Q] [Finite Q]
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (eQ : (K ≃ₐ[ℚ] K) ≃* Q)
    {p : ℕ} (hp : p.Prime)
    (hK_nf : let _ : NumberField K := NumberField.of_module_finite ℚ K
      ∃ w : HeightOneSpectrum (𝓞 K), w.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal) :
    let _ : NumberField K := NumberField.of_module_finite ℚ K
    let v := ratPrimePlace p hp
    ∃ (w : HeightOneSpectrum (𝓞 K)) (_ : w.asIdeal.LiesOver v.asIdeal)
      (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ)),
      let π_v : AbsoluteGaloisGroup (v.adicCompletion ℚ) →* Q :=
        (eQ.toMonoidHom.comp (AlgEquiv.restrictNormalHom K)).comp
          (absoluteGaloisGroupMap τ).toMonoidHom
      IsOpen (π_v.ker : Set (AbsoluteGaloisGroup (v.adicCompletion ℚ))) ∧
      Nat.card π_v.range = Module.finrank (v.adicCompletion ℚ) (w.adicCompletion K) ∧
      (¬ p ∣ Module.finrank ℚ K →
        Nat.card 𝓀[v.adicCompletion ℚ] = p ∧
        (∀ u ∈ wildInertiaSubgroup (v.adicCompletion ℚ),
          π_v (absoluteGaloisGroupRestrictEquiv (v.adicCompletion ℚ) u) = 1) ∧
        ∀ {σ₀ : Field.absoluteGaloisGroup (v.adicCompletion ℚ)}
          (_ : IsArithFrobeniusLift (v.adicCompletion ℚ) σ₀)
          (τ₀ : inertiaSubgroup (v.adicCompletion ℚ))
          (_ : (Subgroup.zpowers (inertiaTameCharacter (v.adicCompletion ℚ) τ₀)).topologicalClosure
            = ⊤),
          let f := π_v (absoluteGaloisGroupRestrictEquiv (v.adicCompletion ℚ) σ₀)
          let t := π_v (absoluteGaloisGroupRestrictEquiv (v.adicCompletion ℚ) τ₀.1)
          Subgroup.closure ({t, f} : Set Q) = π_v.range ∧
          orderOf t = w.asIdeal.ramificationIdx ℤ ∧
          f * t * f⁻¹ = t ^ p) := by
  let _ : NumberField K := NumberField.of_module_finite ℚ K
  let v := ratPrimePlace p hp
  let K_v := v.adicCompletion ℚ
  obtain ⟨w, hw_over, κ_sep, τ, hπ_open, hτ_K, hcard_range⟩ :=
    exists_local_embedding_factor K eQ hp hK_nf
  let _ := hw_over
  have : Finite (𝓞 ℚ ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have : Finite (𝓞 K ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  have : IsGalois K_v (w.adicCompletion K) := HeightOneSpectrum.isGalois_adicCompletion v w
  let π_v : AbsoluteGaloisGroup K_v →* Q :=
    (eQ.toMonoidHom.comp (AlgEquiv.restrictNormalHom K)).comp
      (absoluteGaloisGroupMap τ).toMonoidHom
  refine ⟨w, hw_over, τ, hπ_open, hcard_range, fun hnot_dvd ↦ ?_⟩
  obtain ⟨hcard_res, hwild⟩ :=
    natCard_residueField_and_wildInertia_kill_of_not_dvd hp K eQ τ hnot_dvd
  have hwild' : ∀ u ∈ wildInertiaSubgroup K_v,
      π_v (absoluteGaloisGroupRestrictEquiv K_v u) = 1 := fun u hu ↦ hwild u hu
  refine ⟨hcard_res, hwild', fun {σ₀} hσ₀ τ₀ hτ₀ ↦ ?_⟩
  let _ : TopologicalSpace Q := ⊥
  have _ : DiscreteTopology Q := ⟨rfl⟩
  have _ : IsTopologicalGroup Q := {}
  let π_alg : Field.absoluteGaloisGroup K_v →* Q :=
    π_v.comp (absoluteGaloisGroupRestrictEquiv K_v).toMonoidHom
  have hπ_alg_cont : Continuous π_alg :=
    (π_v.continuous_of_isOpen_ker hπ_open).comp (absoluteGaloisGroupRestrictEquiv K_v).continuous
  have hπ_alg_range : π_alg.range = π_v.range := by
    ext q
    simp only [MonoidHom.mem_range, π_alg, MonoidHom.comp_apply]
    exact ⟨fun ⟨g, hg⟩ ↦ ⟨_, hg⟩, fun ⟨g, hg⟩ ↦ by
      obtain ⟨σ, rfl⟩ := (absoluteGaloisGroupRestrictEquiv K_v).surjective g
      exact ⟨σ, hg⟩⟩
  have hwild_map : Subgroup.map π_alg (wildInertiaSubgroup K_v) = ⊥ :=
    (Subgroup.map_eq_bot_iff (wildInertiaSubgroup K_v)).mpr
      (fun u hu ↦ MonoidHom.mem_ker.mpr (hwild' u hu))
  have hclosure : Subgroup.closure ({π_alg τ₀.1, π_alg σ₀} : Set Q) = π_v.range := by
    have htop := hσ₀.topologicalClosure_closure_sup_wildInertiaSubgroup hτ₀
    have hmap := congrArg (Subgroup.map π_alg) htop
    rw [Subgroup.map_top, hπ_alg_range,
      π_alg.map_topologicalClosure hπ_alg_cont _
        (Subgroup.isClosed_topologicalClosure _).isCompact,
      Subgroup.map_sup, MonoidHom.map_closure, Set.image_pair,
      hwild_map, sup_bot_eq, (isClosed_discrete _).subgroup_topologicalClosure_eq,
      Set.pair_comm] at hmap
    exact hmap
  let κ_alg : w.adicCompletion K →ₐ[K_v] AlgebraicClosure K_v :=
    (separableClosure K_v (AlgebraicClosure K_v)).val.comp κ_sep
  let E_alg : IntermediateField K_v (AlgebraicClosure K_v) := κ_alg.fieldRange
  let e_alg : w.adicCompletion K ≃ₐ[K_v] E_alg := κ_alg.equivFieldRange
  have : FiniteDimensional K_v E_alg := e_alg.toLinearEquiv.finiteDimensional
  have : IsGalois K_v E_alg := IsGalois.of_algEquiv e_alg
  let _ : ValuativeRel E_alg := finiteIntermediateFieldValuativeRel K_v (AlgebraicClosure K_v) E_alg
  let _ : TopologicalSpace E_alg :=
    finiteIntermediateFieldTopology K_v (AlgebraicClosure K_v) E_alg
  have : IsNonarchimedeanLocalField E_alg :=
    finiteIntermediateField_isNonarchimedeanLocalField K_v (AlgebraicClosure K_v) E_alg
  have : ValuativeExtension K_v E_alg :=
    finiteIntermediateField_valuativeExtension K_v (AlgebraicClosure K_v) E_alg
  have hram_eq_w : TauCeti.ramificationIndex K_v E_alg = w.asIdeal.ramificationIdx ℤ := by
    have hdeg_eq : Module.finrank K_v (w.adicCompletion K) = Module.finrank K_v E_alg :=
      e_alg.toLinearEquiv.finrank_eq
    have hinert_eq : TauCeti.inertiaDegree K_v (w.adicCompletion K) =
        TauCeti.inertiaDegree K_v E_alg :=
      TauCeti.inertiaDegree_eq_of_algEquiv K_v (w.adicCompletion K) E_alg e_alg
    have hmul : TauCeti.ramificationIndex K_v (w.adicCompletion K) *
        TauCeti.inertiaDegree K_v (w.adicCompletion K) =
        TauCeti.ramificationIndex K_v E_alg * TauCeti.inertiaDegree K_v E_alg := by
      rw [TauCeti.ramificationIndex_mul_inertiaDegree, TauCeti.ramificationIndex_mul_inertiaDegree,
        hdeg_eq]
    rw [hinert_eq] at hmul
    have hram_eq : TauCeti.ramificationIndex K_v E_alg =
        TauCeti.ramificationIndex K_v (w.adicCompletion K) :=
      (Nat.mul_right_cancel (TauCeti.inertiaDegree_pos (K := K_v) (L := E_alg)) hmul).symm
    rw [hram_eq, HeightOneSpectrum.ramificationIndex_adicCompletion v w,
      Ideal.ramificationIdx_ringOfIntegers_rat_eq_int]
  have htame_Ealg : TauCeti.IsTamelyRamified K_v E_alg := by
    rw [TauCeti.isTamelyRamified_iff]
    have hchar : ringChar 𝓀[K_v] = p := by
      have hp_char : (ringChar 𝓀[K_v]).Prime := CharP.prime_ringChar 𝓀[K_v]
      have hdvd : ringChar 𝓀[K_v] ∣ Nat.card 𝓀[K_v] := by
        let _ := Fintype.ofFinite 𝓀[K_v]
        rw [← CharP.cast_eq_zero_iff 𝓀[K_v] (ringChar 𝓀[K_v]), Nat.card_eq_fintype_card,
          Nat.cast_card_eq_zero]
      rw [hcard_res] at hdvd
      exact ((hp.dvd_iff_eq hp_char.ne_one).mp hdvd).symm
    rw [hchar, hram_eq_w]
    intro hp_dvd
    have hdvd_fin : w.asIdeal.ramificationIdx ℤ ∣ Module.finrank ℚ K := by
      rw [← hram_eq_w]
      have h1 : TauCeti.ramificationIndex K_v E_alg ∣ Module.finrank K_v E_alg :=
        ⟨_, (TauCeti.ramificationIndex_mul_inertiaDegree K_v E_alg).symm⟩
      have h2 : Module.finrank K_v E_alg ∣ Module.finrank ℚ K := by
        rw [← e_alg.toLinearEquiv.finrank_eq,
          ← HeightOneSpectrum.card_stabilizer_eq_finrank_adicCompletion v w,
          ← IsGalois.card_aut_eq_finrank ℚ K]
        exact Subgroup.card_subgroup_dvd_card _
      exact h1.trans h2
    exact hnot_dvd (hp_dvd.trans hdvd_fin)
  let incQ : MulAction.stabilizer (K ≃ₐ[ℚ] K) w.asIdeal →* Q :=
    eQ.toMonoidHom.comp (MulAction.stabilizer (K ≃ₐ[ℚ] K) w.asIdeal).subtype
  have hincQ_inj : Function.Injective incQ := eQ.injective.comp Subtype.val_injective
  let eDec_alg : (E_alg ≃ₐ[K_v] E_alg) ≃* MulAction.stabilizer (K ≃ₐ[ℚ] K) w.asIdeal :=
    e_alg.symm.autCongr.trans (HeightOneSpectrum.decompositionEquiv v w).symm
  have hπ_alg_eq : ∀ σ : Field.absoluteGaloisGroup K_v,
      π_alg σ = incQ (eDec_alg (AlgEquiv.restrictNormal σ E_alg)) := by
    intro σ
    let σ_loc : w.adicCompletion K ≃ₐ[K_v] w.adicCompletion K :=
      e_alg.symm.autCongr (AlgEquiv.restrictNormal σ E_alg)
    let γ : MulAction.stabilizer (K ≃ₐ[ℚ] K) w.asIdeal :=
      (HeightOneSpectrum.decompositionEquiv v w).symm σ_loc
    have hγ_loc : HeightOneSpectrum.decompositionHom v w γ = σ_loc := by
      rw [← HeightOneSpectrum.coe_decompositionEquiv]
      exact (HeightOneSpectrum.decompositionEquiv v w).apply_symm_apply σ_loc
    change eQ ((absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv K_v σ)).restrictNormal K)
      = eQ γ.1
    apply congrArg eQ
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    apply τ.injective
    apply (separableClosure K_v (AlgebraicClosure K_v)).val.injective
    let g := absoluteGaloisGroupRestrictEquiv K_v σ
    have h1 : ((absoluteGaloisGroupMap τ g).restrictNormal K x : SeparableClosure ℚ) =
        absoluteGaloisGroupMap τ g x.1 :=
      AlgEquiv.restrictNormal_commutes (absoluteGaloisGroupMap τ g) K x
    have hlhs : ((τ ((absoluteGaloisGroupMap τ g).restrictNormal K x : SeparableClosure ℚ) :
        SeparableClosure K_v) : AlgebraicClosure K_v) =
        DFunLike.coe (F := Gal(AlgebraicClosure K_v/K_v)) σ
          (κ_alg (algebraMap K (w.adicCompletion K) x)) := by
      have hmap : τ ((absoluteGaloisGroupMap τ g).restrictNormal K x : SeparableClosure ℚ) =
          g (κ_sep (algebraMap K (w.adicCompletion K) x)) := by
        calc τ ((absoluteGaloisGroupMap τ g).restrictNormal K x : SeparableClosure ℚ)
            = τ (absoluteGaloisGroupMap τ g x.1) := congrArg τ h1
          _ = g (τ x.1) := absoluteGaloisGroupMap_commutes τ g x.1
          _ = g (κ_sep (algebraMap K (w.adicCompletion K) x)) := congrArg g (hτ_K x)
      rw [hmap]
      exact coe_absoluteGaloisGroupRestrictEquiv_apply K_v σ
        (κ_sep (algebraMap K (w.adicCompletion K) x))
    have hdec := HeightOneSpectrum.decompositionHom_algebraMap (v := v) (w := w) γ x
    rw [hγ_loc] at hdec
    have hcomm := AlgEquiv.restrictNormal_commutes σ E_alg
      (e_alg (algebraMap K (w.adicCompletion K) x))
    have hκ_symm : ∀ y : E_alg, κ_alg (e_alg.symm y) = y.1 := fun y ↦ by
      change (e_alg (e_alg.symm y) : AlgebraicClosure K_v) = y.1
      rw [e_alg.apply_symm_apply]
    have hrhs : ((τ (γ.1 x : SeparableClosure ℚ) : SeparableClosure K_v) :
        AlgebraicClosure K_v) =
        DFunLike.coe (F := Gal(AlgebraicClosure K_v/K_v)) σ
          (κ_alg (algebraMap K (w.adicCompletion K) x)) := by
      calc ((τ (γ.1 x : SeparableClosure ℚ) : SeparableClosure K_v) : AlgebraicClosure K_v)
          = κ_alg (algebraMap K (w.adicCompletion K) (γ.1 x)) :=
              congrArg Subtype.val (hτ_K (γ.1 x))
        _ = κ_alg (σ_loc (algebraMap K (w.adicCompletion K) x)) := congrArg κ_alg hdec.symm
        _ = κ_alg (e_alg.symm (AlgEquiv.restrictNormal σ E_alg
              (e_alg (algebraMap K (w.adicCompletion K) x)))) := rfl
        _ = (AlgEquiv.restrictNormal σ E_alg
              (e_alg (algebraMap K (w.adicCompletion K) x)) : AlgebraicClosure K_v) := hκ_symm _
        _ = DFunLike.coe (F := Gal(AlgebraicClosure K_v/K_v)) σ
              (κ_alg (algebraMap K (w.adicCompletion K) x)) := hcomm
    exact hlhs.trans hrhs.symm
  have hord_t : orderOf (π_alg τ₀.1) = w.asIdeal.ramificationIdx ℤ := by
    have hord_dec : ∀ u : E_alg ≃ₐ[K_v] E_alg, orderOf (eDec_alg u) = orderOf u :=
      orderOf_injective eDec_alg.toMonoidHom eDec_alg.injective
    rw [hπ_alg_eq τ₀.1, orderOf_injective incQ hincQ_inj, hord_dec,
      orderOf_restrictNormal_eq_ramificationIndex E_alg htame_Ealg hτ₀, hram_eq_w]
  have hrel : π_alg σ₀ * π_alg τ₀.1 * (π_alg σ₀)⁻¹ = π_alg τ₀.1 ^ p := by
    have hiff := (exists_local_lift_of_tame_pair (MonoidHom.id Q) π_v hπ_open hwild' hσ₀ τ₀ hτ₀).mp
      ⟨π_v, hπ_open, rfl, hwild'⟩
    obtain ⟨f', t', hf', ht', hft'⟩ := hiff
    rw [MonoidHom.id_apply] at hf' ht'
    change π_v (absoluteGaloisGroupRestrictEquiv K_v σ₀) *
      π_v (absoluteGaloisGroupRestrictEquiv K_v τ₀.1) *
      (π_v (absoluteGaloisGroupRestrictEquiv K_v σ₀))⁻¹ =
      π_v (absoluteGaloisGroupRestrictEquiv K_v τ₀.1) ^ p
    rw [← hf', ← ht', hft', hcard_res]
  exact ⟨hclosure, hord_t, hrel⟩

/-- **Local lifting at an unramified prime**: if `p` is unramified in `K`, then
`eQ ∘ restrictNormal K` lifts locally at `p` along any surjection `α : E →* Q` of finite
groups. -/
theorem exists_unramified_local_lift
    {E Q : Type} [Group E] [Finite E] [Group Q] [Finite Q]
    (α : E →* Q) (hα : Function.Surjective α)
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (eQ : (K ≃ₐ[ℚ] K) ≃* Q)
    {p : ℕ} (hp : p.Prime) (hunr : IsUnramifiedAtPrime K p) :
    ∃ (τ : SeparableClosure ℚ →ₐ[ℚ]
        SeparableClosure ((ratPrimePlace p hp).adicCompletion ℚ))
      (β_v : AbsoluteGaloisGroup ((ratPrimePlace p hp).adicCompletion ℚ) →* E),
      IsOpen (β_v.ker : Set (AbsoluteGaloisGroup ((ratPrimePlace p hp).adicCompletion ℚ))) ∧
      ∀ g, α (β_v g) = eQ ((absoluteGaloisGroupMap τ g).restrictNormal K) := by
  let _ : NumberField K := NumberField.of_module_finite ℚ K
  let v := ratPrimePlace p hp
  obtain ⟨w, hw_over, τ, hπ_open, -, -⟩ :=
    exists_local_embedding_tame_bridge K eQ hp (exists_heightOneSpectrum_liesOver v)
  let π_v : AbsoluteGaloisGroup (v.adicCompletion ℚ) →* Q :=
    (eQ.toMonoidHom.comp (AlgEquiv.restrictNormalHom K)).comp
      (absoluteGaloisGroupMap τ).toMonoidHom
  have hkill : ∀ σ ∈ inertiaSubgroup (v.adicCompletion ℚ),
      π_v (absoluteGaloisGroupRestrictEquiv (v.adicCompletion ℚ) σ) = 1 := by
    intro σ hσ
    have hfix := local_inertia_le_fixingSubgroup_of_isUnramifiedAtPrime K hp hunr τ σ hσ
    have hres1 : (absoluteGaloisGroupMap τ
        (absoluteGaloisGroupRestrictEquiv (v.adicCompletion ℚ) σ)).restrictNormal K = 1 := by
      apply AlgEquiv.ext
      intro x
      apply Subtype.ext
      rw [AlgEquiv.one_apply]
      have hcomm := AlgEquiv.restrictNormal_commutes
        (absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv (v.adicCompletion ℚ) σ)) K x
      exact hcomm.trans ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hfix x.1 x.2)
    change eQ ((absoluteGaloisGroupMap τ
      (absoluteGaloisGroupRestrictEquiv (v.adicCompletion ℚ) σ)).restrictNormal K) = 1
    rw [hres1, map_one]
  have : Finite (𝓞 ℚ ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  obtain ⟨β_v, hβ_open, hβ_comp, -⟩ := exists_local_lift_of_unramified α hα π_v hπ_open hkill
  exact ⟨τ, β_v, hβ_open, fun g ↦ DFunLike.congr_fun hβ_comp g⟩

/-- **Local lifting at a tame prime with ramification index `3`**: if `α : E →* Q` is a surjective
central `C₂`-extension of finite groups, `p` does not divide `[K : ℚ]`, and `w` above `p` has
`w.asIdeal.ramificationIdx ℤ = 3`, then `eQ ∘ restrictNormal K` lifts locally at `p`. -/
theorem exists_local_lift_of_ramificationIdx_three
    {E Q : Type} [Group E] [Finite E] [Group Q] [Finite Q]
    (α : E →* Q) (hα : Function.Surjective α)
    (hcent : α.ker ≤ Subgroup.center E) (hcard : Nat.card α.ker = 2)
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (eQ : (K ≃ₐ[ℚ] K) ≃* Q)
    {p : ℕ} (hp : p.Prime) (hnot_dvd : ¬ p ∣ Module.finrank ℚ K)
    (hram3 : let _ : NumberField K := NumberField.of_module_finite ℚ K
      ∀ (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal],
        w.asIdeal.ramificationIdx ℤ = 3) :
    ∃ (τ : SeparableClosure ℚ →ₐ[ℚ]
        SeparableClosure ((ratPrimePlace p hp).adicCompletion ℚ))
      (β_v : AbsoluteGaloisGroup ((ratPrimePlace p hp).adicCompletion ℚ) →* E),
      IsOpen (β_v.ker : Set (AbsoluteGaloisGroup ((ratPrimePlace p hp).adicCompletion ℚ))) ∧
      ∀ g, α (β_v g) = eQ ((absoluteGaloisGroupMap τ g).restrictNormal K) := by
  let _ : NumberField K := NumberField.of_module_finite ℚ K
  let v := ratPrimePlace p hp
  let K_v := v.adicCompletion ℚ
  have hw_ex : ∃ w : HeightOneSpectrum (𝓞 K), w.asIdeal.LiesOver v.asIdeal :=
    exists_heightOneSpectrum_liesOver v
  obtain ⟨w, hw_over, τ, hπ_open, -, htame_data⟩ :=
    exists_local_embedding_tame_bridge K eQ hp hw_ex
  obtain ⟨hcard_res, hwild, hgen⟩ := htame_data hnot_dvd
  have : Finite (𝓞 ℚ ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  obtain ⟨σ₀, hσ₀⟩ := exists_isArithFrobeniusLift K_v
  obtain ⟨τ₀, hτ₀⟩ := exists_topologicalClosure_zpowers_inertiaTameCharacter_eq_top K_v
  obtain ⟨-, hord_t, hrel⟩ := hgen hσ₀ τ₀ hτ₀
  let π_v : AbsoluteGaloisGroup K_v →* Q :=
    (eQ.toMonoidHom.comp (AlgEquiv.restrictNormalHom K)).comp
      (absoluteGaloisGroupMap τ).toMonoidHom
  set f := π_v (absoluteGaloisGroupRestrictEquiv K_v σ₀)
  set t := π_v (absoluteGaloisGroupRestrictEquiv K_v τ₀.1)
  have ht3 : t ^ 3 = 1 := by
    have : orderOf t = 3 := hord_t.trans (hram3 w)
    exact this ▸ pow_orderOf_eq_one t
  obtain ⟨t₀, ht₀⟩ := hα t
  obtain ⟨f', hf'⟩ := hα f
  obtain ⟨z₀, _, hz₀_sq, hz₀_all⟩ := exists_unique_ne_one_of_card_eq_two hcard
  have hker_sq : ∀ z ∈ α.ker, z ^ 2 = 1 := fun z hz ↦ by
    rcases hz₀_all ⟨z, hz⟩ with h1 | h2
    · have hz1 : z = 1 := congrArg Subtype.val h1
      rw [hz1, one_pow]
    · have hzz : z = z₀.1 := congrArg Subtype.val h2
      rw [hzz, sq]
      exact_mod_cast hz₀_sq
  have ht₀3_ker : t₀ ^ 3 ∈ α.ker := by
    rw [MonoidHom.mem_ker, map_pow, ht₀, ht3]
  let t' : E := t₀ ^ 4
  have ht' : α t' = t := by
    rw [map_pow, ht₀, show (4 : ℕ) = 3 + 1 by norm_num, pow_add, ht3, one_mul, pow_one]
  have ht'3 : t' ^ 3 = 1 := by
    calc t' ^ 3 = ((t₀ ^ 3) ^ 2) ^ 2 := by dsimp only [t']; rw [← pow_mul, ← pow_mul, ← pow_mul]
      _ = 1 := by rw [hker_sq _ ht₀3_ker, one_pow]
  set z : E := (t' ^ p)⁻¹ * (f' * t' * f'⁻¹)
  have hz_ker : z ∈ α.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow, map_mul, map_mul, map_inv, hf', ht', hrel,
      inv_mul_cancel]
  have hz_cent : t' ^ p * z = z * t' ^ p := Subgroup.mem_center_iff.mp (hcent hz_ker) _
  have hz3 : z ^ 3 = 1 := by
    have hprod : f' * t' * f'⁻¹ = t' ^ p * z := by simp [z]
    have hpow : (t' ^ p * z) ^ 3 = (t' ^ p) ^ 3 * z ^ 3 := Commute.mul_pow hz_cent 3
    have hlhs : (f' * t' * f'⁻¹) ^ 3 = 1 := by
      rw [conj_pow, ht'3, mul_one, mul_inv_cancel]
    have htp3 : (t' ^ p) ^ 3 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, ht'3, one_pow]
    rw [hprod, hpow, htp3, one_mul] at hlhs
    exact hlhs
  have hz1 : z = 1 := by
    have h2 : z ^ 2 = 1 := hker_sq z hz_ker
    calc z = z ^ 2 * z := by rw [h2, one_mul]
      _ = z ^ 3 := by rw [← pow_succ]
      _ = 1 := hz3
  have hft'_rel : f' * t' * f'⁻¹ = t' ^ Nat.card 𝓀[K_v] := by
    rw [hcard_res]
    exact (eq_of_inv_mul_eq_one (by simpa [z] using hz1)).symm
  obtain ⟨β_v, hβ_open, hβ_comp, -⟩ :=
    (exists_local_lift_of_tame_pair α π_v hπ_open hwild hσ₀ τ₀ hτ₀).mpr ⟨f', t', hf', ht', hft'_rel⟩
  exact ⟨τ, β_v, hβ_open, fun g ↦ DFunLike.congr_fun hβ_comp g⟩

/-- Abstract Galois-tower decomposition group surjectivity onto the intermediate field's
decomposition group. -/
private theorem map_stabilizer_restrictNormalHom_eq_of_tower
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    [_root_.Algebra K L] [IsScalarTower ℚ K L]
    [IsGalois ℚ K] [IsGalois ℚ L] [IsGalois K L]
    (wL : HeightOneSpectrum (𝓞 L)) :
    let res : (L ≃ₐ[ℚ] L) →* (K ≃ₐ[ℚ] K) := AlgEquiv.restrictNormalHom K
    (MulAction.stabilizer (L ≃ₐ[ℚ] L) wL.asIdeal).map res =
      MulAction.stabilizer (K ≃ₐ[ℚ] K) (wL.under (𝓞 K)).asIdeal := by
  let res : (L ≃ₐ[ℚ] L) →* (K ≃ₐ[ℚ] K) := AlgEquiv.restrictNormalHom K
  have hres_surj : Function.Surjective res := AlgEquiv.restrictNormalHom_surjective L
  have hres_act : ∀ (σ : L ≃ₐ[ℚ] L) (x : 𝓞 K),
      algebraMap (𝓞 K) (𝓞 L) ((res σ) • x) = σ • (algebraMap (𝓞 K) (𝓞 L) x) := by
    intro σ x
    apply NumberField.RingOfIntegers.ext
    change algebraMap K L (res σ x.1) = σ (algebraMap K L x.1)
    exact AlgEquiv.restrictNormal_commutes σ K x.1
  have hunder_smul : ∀ σ : L ≃ₐ[ℚ] L,
      (σ • wL.asIdeal).under (𝓞 K) = (res σ) • (wL.under (𝓞 K)).asIdeal := by
    intro σ
    ext x
    rw [Ideal.mem_under, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
      Ideal.mem_pointwise_smul_iff_inv_smul_mem, HeightOneSpectrum.under_asIdeal,
      Ideal.mem_under, ← map_inv res, hres_act σ⁻¹ x]
  ext τ
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    rw [MulAction.mem_stabilizer_iff] at hσ ⊢
    rw [← hunder_smul σ, hσ]
    rfl
  · intro hτ
    rw [MulAction.mem_stabilizer_iff] at hτ
    obtain ⟨σ₀, hσ₀⟩ := hres_surj τ
    have hσ₀_lo : (σ₀ • wL.asIdeal).LiesOver (wL.under (𝓞 K)).asIdeal := by
      refine ⟨?_⟩
      rw [hunder_smul σ₀, hσ₀, hτ]
    have _ : wL.asIdeal.LiesOver (wL.under (𝓞 K)).asIdeal := ⟨rfl⟩
    have _ : (σ₀ • wL.asIdeal).LiesOver (wL.under (𝓞 K)).asIdeal := hσ₀_lo
    have _ : (σ₀ • wL.asIdeal).IsPrime := by
      let eσ₀ : 𝓞 L ≃+* 𝓞 L := MulSemiringAction.toRingEquiv (L ≃ₐ[ℚ] L) (𝓞 L) σ₀
      have hmap : Ideal.map eσ₀.toRingHom wL.asIdeal = σ₀ • wL.asIdeal := rfl
      rw [← hmap]
      exact Ideal.map_isPrime_of_equiv eσ₀
    have _ : IsGaloisGroup (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) := .of_isFractionRing _ _ _ K L
    obtain ⟨γ, hγ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (wL.under (𝓞 K)).asIdeal
      (σ₀ • wL.asIdeal) wL.asIdeal (L ≃ₐ[K] L)
    let γℚ : L ≃ₐ[ℚ] L := γ.restrictScalars ℚ
    have hγℚ_res : res γℚ = 1 := by
      apply AlgEquiv.ext
      intro x
      apply (algebraMap K L).injective
      have hcomm : algebraMap K L (res γℚ x) = γℚ (algebraMap K L x) :=
        AlgEquiv.restrictNormal_commutes γℚ K x
      rw [hcomm, AlgEquiv.one_apply]
      exact γ.commutes x
    refine ⟨γℚ * σ₀, ?_, ?_⟩
    · rw [MulAction.mem_stabilizer_iff, mul_smul]
      exact hγ
    · rw [map_mul, hγℚ_res, one_mul, hσ₀]

/-- In a Galois tower `ℚ ≤ K ≤ L` above `ratPrimePlace p hp`, the decomposition subgroup of `wL`
mapped into `E` has cardinality equal to `[L_{wL} : ℚ_p]` and projects along `α` onto the
decomposition subgroup of `wL.under (𝓞 K)` mapped into `Q`. -/
theorem exists_under_and_stabilizer_map_eq
    {E Q : Type} [Group E] [Group Q] (α : E →* Q)
    {K L : IntermediateField ℚ (SeparableClosure ℚ)} [IsGalois ℚ K] [IsGalois ℚ L] (hKL : K ≤ L)
    (eK : (K ≃ₐ[ℚ] K) ≃* Q) (eL : (L ≃ₐ[ℚ] L) ≃* E)
    (hcompat : ∀ σ : L ≃ₐ[ℚ] L,
      α (eL σ) = eK ((IntermediateField.inclusion hKL).restrictNormalHom σ))
    {p : ℕ} (hp : p.Prime)
    [NumberField K] [NumberField L]
    (wL : HeightOneSpectrum (𝓞 L)) [hwL : wL.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal] :
    ∃ (wK : HeightOneSpectrum (𝓞 K)) (_ : wK.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal),
      let D_L : Subgroup E := (MulAction.stabilizer (L ≃ₐ[ℚ] L) wL.asIdeal).map eL.toMonoidHom
      let D_K : Subgroup Q := (MulAction.stabilizer (K ≃ₐ[ℚ] K) wK.asIdeal).map eK.toMonoidHom
      Nat.card D_L =
        Module.finrank ((ratPrimePlace p hp).adicCompletion ℚ) (wL.adicCompletion L) ∧
      Nat.card D_K =
        Module.finrank ((ratPrimePlace p hp).adicCompletion ℚ) (wK.adicCompletion K) ∧
      D_L.map α = D_K := by
  let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
  have _ : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower (𝓞 ℚ) (𝓞 K) (𝓞 L) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ by apply NumberField.RingOfIntegers.ext; rfl
  have _ : IsGalois K L := IsGalois.tower_top_of_isGalois ℚ K L
  let wK : HeightOneSpectrum (𝓞 K) := wL.under (𝓞 K)
  have hwK : wK.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal := ⟨by
    change (ratPrimePlace p hp).asIdeal = (wL.asIdeal.under (𝓞 K)).under (𝓞 ℚ)
    rw [Ideal.under_under]
    exact hwL.over⟩
  let _ := hwK
  refine ⟨wK, hwK, ?_, ?_, ?_⟩
  · rw [Nat.card_congr (Subgroup.equivMapOfInjective _ eL.toMonoidHom eL.injective).symm.toEquiv,
      HeightOneSpectrum.card_stabilizer_eq_finrank_adicCompletion (ratPrimePlace p hp) wL]
  · rw [Nat.card_congr (Subgroup.equivMapOfInjective _ eK.toMonoidHom eK.injective).symm.toEquiv,
      HeightOneSpectrum.card_stabilizer_eq_finrank_adicCompletion (ratPrimePlace p hp) wK]
  · rw [Subgroup.map_map]
    have hcomp_eq : α.comp eL.toMonoidHom =
        eK.toMonoidHom.comp (IntermediateField.inclusion hKL).restrictNormalHom :=
      MonoidHom.ext hcompat
    have hres_eq : (IntermediateField.inclusion hKL).restrictNormalHom =
        (AlgEquiv.restrictNormalHom K : (L ≃ₐ[ℚ] L) →* (K ≃ₐ[ℚ] K)) :=
      MonoidHom.ext fun σ ↦ AlgEquiv.ext fun x ↦ (IntermediateField.inclusion hKL).injective <|
        ((IntermediateField.inclusion hKL).restrictNormalHom_commutes σ x).trans
          (AlgEquiv.restrictNormal_commutes σ K x).symm
    rw [hcomp_eq, ← Subgroup.map_map, hres_eq, map_stabilizer_restrictNormalHom_eq_of_tower wL]

/-- Transports `IsTotallyReal` and `IsUnramifiedAtPrime` from `classField ℚ V` to any Galois
subextension `L` with `∀ g, eE (g.restrictNormal L) = β g`. -/
theorem eq_classField_of_forall_restrictNormal
    {E : Type} [Group E] (L : IntermediateField ℚ (SeparableClosure ℚ)) [IsGalois ℚ L]
    (eE : (L ≃ₐ[ℚ] L) ≃* E) (β : AbsoluteGaloisGroup ℚ →* E)
    (hβ_open : IsOpen (β.ker : Set (AbsoluteGaloisGroup ℚ)))
    (heE : ∀ g : AbsoluteGaloisGroup ℚ, eE (g.restrictNormal L) = β g) :
    L = classField ℚ ⟨⟨β.ker, hβ_open⟩, MonoidHom.normal_ker β⟩ := by
  let V : OpenNormalSubgroup (AbsoluteGaloisGroup ℚ) := ⟨⟨β.ker, hβ_open⟩, MonoidHom.normal_ker β⟩
  have hfix : L.fixingSubgroup = V.toSubgroup := by
    ext g
    rw [IntermediateField.mem_fixingSubgroup_iff]
    change (∀ x ∈ L, g x = x) ↔ β g = 1
    rw [← heE g, map_eq_one_iff _ eE.injective]
    refine ⟨fun h ↦ AlgEquiv.ext fun x ↦ Subtype.ext ?_, fun h x hx ↦ ?_⟩
    · rw [AlgEquiv.one_apply]
      exact (AlgEquiv.restrictNormal_commutes g L x).trans (h x.1 x.2)
    · have hc := AlgEquiv.restrictNormal_commutes g L ⟨x, hx⟩
      rw [h, AlgEquiv.one_apply] at hc
      exact hc.symm
  rw [← InfiniteGalois.fixedField_fixingSubgroup L,
    ← InfiniteGalois.fixedField_fixingSubgroup (classField ℚ V), fixingSubgroup_classField V, hfix]

end TauCeti.Algebra.SchacherSonnProof
