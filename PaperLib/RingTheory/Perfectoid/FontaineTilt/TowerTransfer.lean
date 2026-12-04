module

public import PaperLib.RingTheory.Perfectoid.FontaineTilt.AlgClosedTilt
public import PaperLib.RingTheory.Perfectoid.FontaineTilt.TameCompletion
public import Mathlib.Analysis.Normed.Field.Dense

import PaperLib.RingTheory.Valuation.Ramification.Basic
import Mathlib.Analysis.Normed.Field.Approximation
import Mathlib.FieldTheory.Fixed

/-!
# Valuation Properties of Tilted Tame Unions and Bidirectional Defectlessness Transfer

Fix a prime `p` and a characteristic-zero perfectoid field `K` at `p`. Combining the tame completion
`PerfectoidField.TameCompletion p K` and dense tilted tower subfield
`PerfectoidField.TameTiltUnion p K` (`TameCompletion`) with Scholze's tilting equivalence for
algebraic closure (`AlgClosedTilt`), this module establishes:

1. **Value-group divisibility and residue-field algebraic closure for `TameTiltUnion p K`**
   (`PerfectoidField.isDivisibleValueGroup_tameTiltUnion`,
   `PerfectoidField.isAlgClosed_residueField_tameTiltUnion`).
2. **Bidirectional defectlessness transfer in characteristic zero**
   (`PerfectoidField.Tilt.isDefectless_of_isDefectless_of_charZero` and
   `PerfectoidField.Tilt.isDefectless_of_isDefectless_tilt_of_charZero`).
-/

@[expose] public section

noncomputable section

universe u

open Filter Topology Polynomial IsLocalRing TauCeti.Huber TauCeti.Perfectoid
open scoped IntermediateField

namespace PerfectoidField

/-! ### 1. Algebraic Closure Transfer Across Dense and Algebraic Normed Extensions -/

section DenseAlgClosedHelpers

attribute [local instance]
  nontriviallyNormedFieldSpectralAlgClosure
  normedAlgebraSpectralAlgClosure
  isUltrametricDistSpectralAlgClosure
  isAlgClosedSpectralAlgClosure
  isAlgebraicSpectralAlgClosure
  isUltrametricDistIntermediateField

private theorem irreducible_of_irreducible_map {F E : Type*} [Field F] [Field E] (φ : F →+* E)
    {P : F[X]} (hmon : P.Monic) (hirr : Irreducible (P.map φ)) : Irreducible P := by
  refine ⟨fun hu ↦ ?_, fun q r hqr ↦ ?_⟩
  · have hdeg0 : P.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hmap_deg : (P.map φ).natDegree = 0 := by
      rw [hmon.natDegree_map, hdeg0]
    exact hirr.natDegree_pos.ne' hmap_deg
  · have hmap : P.map φ = q.map φ * r.map φ := by
      rw [hqr, Polynomial.map_mul]
    have hq0 : q ≠ 0 := fun h0 ↦ hmon.ne_zero (by rw [hqr, h0, zero_mul])
    have hr0 : r ≠ 0 := fun h0 ↦ hmon.ne_zero (by rw [hqr, h0, mul_zero])
    rcases hirr.isUnit_or_isUnit hmap with huq | hur
    · left
      have hdeg0 : (q.map φ).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit huq
      rw [Polynomial.natDegree_map_eq_of_injective φ.injective] at hdeg0
      exact Polynomial.isUnit_iff_degree_eq_zero.mpr
        ((Polynomial.degree_eq_iff_natDegree_eq hq0).mpr hdeg0)
    · right
      have hdeg0 : (r.map φ).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hur
      rw [Polynomial.natDegree_map_eq_of_injective φ.injective] at hdeg0
      exact Polynomial.isUnit_iff_degree_eq_zero.mpr
        ((Polynomial.degree_eq_iff_natDegree_eq hr0).mpr hdeg0)

private theorem norm_algEquiv_eq_of_isAlgebraic_base {F D Ω : Type u}
    [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
    [NontriviallyNormedField D] [NormedAlgebra F D] [Algebra.IsAlgebraic F D]
    [NontriviallyNormedField Ω] [NormedAlgebra D Ω] [NormedAlgebra F Ω]
    [IsScalarTower F D Ω] (N : IntermediateField D Ω) [FiniteDimensional D N]
    (σ : N ≃ₐ[D] N) (z : N) : ‖σ z‖ = ‖z‖ := by
  let M : IntermediateField F Ω := N.restrictScalars F
  have _instAlgDN : Algebra.IsAlgebraic D N := inferInstance
  have _instAlgFM : Algebra.IsAlgebraic F M :=
    ⟨fun x ↦ ((_instAlgDN.isAlgebraic (⟨x.1, x.2⟩ : N)).restrictScalars F)⟩
  let σM : M ≃ₐ[F] M :=
    { toFun := fun x ↦ ⟨(σ ⟨x.1, x.2⟩).1, (σ ⟨x.1, x.2⟩).2⟩
      invFun := fun x ↦ ⟨(σ.symm ⟨x.1, x.2⟩).1, (σ.symm ⟨x.1, x.2⟩).2⟩
      left_inv := fun x ↦ Subtype.ext (congrArg Subtype.val (σ.symm_apply_apply ⟨x.1, x.2⟩))
      right_inv := fun x ↦ Subtype.ext (congrArg Subtype.val (σ.apply_symm_apply ⟨x.1, x.2⟩))
      map_mul' := fun x y ↦ Subtype.ext (congrArg Subtype.val (map_mul σ ⟨x.1, x.2⟩ ⟨y.1, y.2⟩))
      map_add' := fun x y ↦ Subtype.ext (congrArg Subtype.val (map_add σ ⟨x.1, x.2⟩ ⟨y.1, y.2⟩))
      commutes' := fun r ↦ Subtype.ext (by
        have hr_eq : (⟨((algebraMap F M) r).1, ((algebraMap F M) r).2⟩ : N) =
            algebraMap D N (algebraMap F D r) :=
          Subtype.ext (IsScalarTower.algebraMap_apply F D Ω r)
        rw [hr_eq, σ.commutes]
        exact (IsScalarTower.algebraMap_apply F D Ω r).symm) }
  let zM : M := ⟨z.1, z.2⟩
  change ‖σM zM‖ = ‖zM‖
  rw [NormedAlgebra.norm_eq_spectralNorm F (σM zM), NormedAlgebra.norm_eq_spectralNorm F zM,
    ← spectralNorm_eq_of_equiv σM zM]

private theorem isAlgClosed_of_denseRange_of_isAlgebraic {F D Ω : Type u}
    [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
    [NontriviallyNormedField D] [IsUltrametricDist D] [NormedAlgebra F D]
    [Algebra.IsAlgebraic F D] [PerfectField D]
    [NontriviallyNormedField Ω] [NormedAlgebra D Ω]
    [NormedAlgebra F Ω] [IsScalarTower F D Ω] [IsAlgClosed Ω]
    (hdense : DenseRange (algebraMap D Ω)) : IsAlgClosed D := by
  apply IsAlgClosed.of_exists_root
  intro f fmon firr
  have fsep : f.Separable := PerfectField.separable_of_irreducible firr
  let S := f.SplittingField
  let ι : S →ₐ[D] Ω := IsAlgClosed.lift
  let N : IntermediateField D Ω := ι.fieldRange
  let eSN : S ≃ₐ[D] N := AlgEquiv.ofInjectiveField ι
  have _instFinN : FiniteDimensional D N := Module.Finite.equiv eSN.toLinearEquiv
  have _instNormN : Normal D N := Normal.of_algEquiv eSN
  have _instUltN : IsUltrametricDist N := IsUltrametricDist.of_normedAlgebra D
  let aS : S := rootOfSplits (Polynomial.SplittingField.splits f)
    (by simpa using degree_ne_of_natDegree_ne firr.natDegree_pos.ne')
  have haS_eval : f.aeval aS = 0 := by
    rw [← Polynomial.eval_map_algebraMap]
    exact eval_rootOfSplits (Polynomial.SplittingField.splits f)
      (by simpa using degree_ne_of_natDegree_ne firr.natDegree_pos.ne')
  let a : N := eSN aS
  have fa0 : f.aeval a = 0 := by
    change f.aeval (eSN.toAlgHom aS) = 0
    rw [Polynomial.aeval_algHom_apply eSN.toAlgHom aS f, haS_eval, map_zero]
  have hmin_a : minpoly D a = f := (minpoly.eq_of_irreducible_of_monic firr fa0 fmon).symm
  have asep : IsSeparable D a := by
    rw [IsSeparable, hmin_a]
    exact fsep
  have asp : ((minpoly D a).map (algebraMap D N)).Splits := Normal.splits inferInstance a
  classical
  let Rset : Finset N := (((minpoly D a).rootSet N).toFinset).filter fun x ↦ x ≠ a
  let δ : ℝ := if hR : Rset.Nonempty then
    (Rset.image fun x ↦ ‖a - x‖).min' (Rset.image_nonempty.mpr hR) else 1
  have hδ_pos : 0 < δ := by
    by_cases hR : Rset.Nonempty
    · simp only [hR, ↓reduceDIte, δ]
      rw [Finset.lt_min'_iff]
      intro y hy
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp hy
      rw [norm_pos_iff, sub_ne_zero]
      exact (Finset.mem_filter.mp ha').2.symm
    · simp only [hR, ↓reduceDIte, δ]
      exact one_pos
  have hδ_le : ∀ a' : N, a ≠ a' → IsConjRoot D a a' → δ ≤ ‖a - a'‖ := by
    intro a' hne hconj
    have hmem : a' ∈ Rset := by
      rw [Finset.mem_filter, Set.mem_toFinset, ← isConjRoot_iff_mem_minpoly_rootSet asep.isIntegral]
      exact ⟨hconj, hne.symm⟩
    have hR : Rset.Nonempty := ⟨a', hmem⟩
    simp only [hR, ↓reduceDIte, δ]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)
  obtain ⟨b, hb_dist⟩ := Metric.denseRange_iff.mp hdense (a : Ω) δ hδ_pos
  rw [dist_eq_norm] at hb_dist
  have hab_lt : ‖a - algebraMap D N b‖ < δ := hb_dist
  have ha_bot : a ∈ (⊥ : Subalgebra D N) := by
    by_contra ha_not
    obtain ⟨a', hne, hconj⟩ := (notMem_iff_exists_ne_and_isConjRoot asep asp).mp ha_not
    obtain ⟨σ, hσ⟩ := hconj.symm.exists_algEquiv
    have hsub_σ : σ (a - algebraMap D N b) = a' - algebraMap D N b := by
      rw [map_sub, hσ, AlgEquiv.commutes]
    have hnorm_a' : ‖a' - algebraMap D N b‖ < δ := by
      rw [← hsub_σ, norm_algEquiv_eq_of_isAlgebraic_base (F := F) N σ (a - algebraMap D N b)]
      exact hab_lt
    have htri : ‖a - a'‖ ≤ max ‖a - algebraMap D N b‖ ‖a' - algebraMap D N b‖ := by
      have h1 := IsUltrametricDist.norm_add_le_max (a - algebraMap D N b)
        (-(a' - algebraMap D N b))
      rwa [norm_neg, ← sub_eq_add_neg, sub_sub_sub_cancel_right] at h1
    exact (lt_of_le_of_lt (hδ_le a' hne hconj) (htri.trans_lt (max_lt hab_lt hnorm_a'))).false
  obtain ⟨d, hd⟩ := Algebra.mem_bot.mp ha_bot
  refine ⟨d, (algebraMap D N).injective ?_⟩
  rwa [← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, hd, map_zero]

private theorem henselianDefect_congr_ext {F L : Type*} [Field F] [Field L] [Algebra F L]
    {A : ValuationSubring F} {B₁ B₂ : ValuationSubring L}
    (h₁ : B₁.comap (algebraMap F L) = A) (h₂ : B₂.comap (algebraMap F L) = A) (hB : B₁ = B₂) :
    ValuationSubring.henselianDefect h₁ = ValuationSubring.henselianDefect h₂ := by
  subst hB
  rfl

private theorem isDefectless_of_isAlgClosed_union {F D : Type u}
    [NontriviallyNormedField F] [IsUltrametricDist F] [PerfectField F]
    [HenselianLocalRing (valuationSubring F)]
    [Field D] [Algebra F D] [IsAlgClosed D]
    (hcov : ∀ y : D, ∃ (S : Type u) (_ : Field S) (_ : Algebra F S) (_ : FiniteDimensional F S)
      (j : S →ₐ[F] D), y ∈ Set.range j ∧
        ValuationSubring.henselianDefect
          ((valuationSubring F).comap_algebraicExtension (L := S)) = 1) :
    (valuationSubring F).IsDefectless := by
  rw [ValuationSubring.isDefectless_iff_henselianDefect_eq_one]
  intro L _ _ _
  let ι : L →ₐ[F] D := IsAlgClosed.lift
  obtain ⟨r, hr_prim⟩ := Field.exists_primitive_element F L
  obtain ⟨S, _instFieldS, _instAlgFS, _instFinFS, j, ⟨s₀, hs₀⟩, hdefFS⟩ := hcov (ι r)
  have hmem_range : ∀ x : L, ∃ s : S, j s = ι x := by
    have hle : (F⟮r⟯).map ι ≤ j.fieldRange := by
      have hadj : (F⟮r⟯).map ι = F⟮ι r⟯ := by
        simpa only [Set.image_singleton] using IntermediateField.adjoin_map F {r} ι
      rw [hadj]
      exact IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr ⟨s₀, hs₀⟩)
    intro x
    have hx_top : x ∈ F⟮r⟯ := hr_prim.symm ▸ trivial
    exact hle ⟨x, hx_top, rfl⟩
  let ψFun : L → S := fun x ↦ (hmem_range x).choose
  have hψ_spec : ∀ x : L, j (ψFun x) = ι x := fun x ↦ (hmem_range x).choose_spec
  let ψ : L →+* S :=
    { toFun := ψFun
      map_one' := j.injective (by
        change j (ψFun 1) = j 1
        rw [hψ_spec, map_one, map_one])
      map_mul' := fun x y ↦ j.injective (by
        change j (ψFun (x * y)) = j (ψFun x * ψFun y)
        rw [hψ_spec, map_mul, map_mul, hψ_spec, hψ_spec])
      map_zero' := j.injective (by
        change j (ψFun 0) = j 0
        rw [hψ_spec, map_zero, map_zero])
      map_add' := fun x y ↦ j.injective (by
        change j (ψFun (x + y)) = j (ψFun x + ψFun y)
        rw [hψ_spec, map_add, map_add, hψ_spec, hψ_spec]) }
  let _instAlgLS : Algebra L S := ψ.toAlgebra
  have _instST : IsScalarTower F L S := IsScalarTower.of_algebraMap_eq fun f ↦
    j.injective (by
      change j (algebraMap F S f) = j (ψFun (algebraMap F L f))
      rw [hψ_spec, j.commutes, ι.commutes])
  have _instFinLS : FiniteDimensional L S := FiniteDimensional.right F L S
  let AF := valuationSubring F
  have hAC : ((AF.algebraicExtension L).algebraicExtension S).comap (algebraMap F S) = AF := by
    rw [IsScalarTower.algebraMap_eq F L S, ← ValuationSubring.comap_comap,
      (AF.algebraicExtension L).comap_algebraicExtension, AF.comap_algebraicExtension]
  have hEq : (AF.algebraicExtension L).algebraicExtension S = AF.algebraicExtension S :=
    (AF.eq_algebraicExtension_iff).mpr hAC
  have htower := ValuationSubring.henselianDefect_tower
    (AF.comap_algebraicExtension (L := L))
    ((AF.algebraicExtension L).comap_algebraicExtension (L := S))
    hAC
  have hdFS : ValuationSubring.henselianDefect hAC = 1 :=
    (henselianDefect_congr_ext hAC (AF.comap_algebraicExtension (L := S)) hEq).trans hdefFS
  rw [hdFS] at htower
  exact Nat.eq_one_of_mul_eq_one_right htower.symm

end DenseAlgClosedHelpers

/-! ### 2. Valuation Properties of `TameTiltUnion` and Bidirectional Transfer -/

section BidirectionalTransfer

attribute [local instance]
  nontriviallyNormedFieldSpectralAlgClosure
  normedAlgebraSpectralAlgClosure
  isUltrametricDistSpectralAlgClosure
  isAlgClosedSpectralAlgClosure
  isAlgebraicSpectralAlgClosure
  charZeroSpectralAlgClosure
  isUltrametricDistIntermediateField
  completeSpaceIntermediateField
  charZeroIntermediateField
  normedAlgebraSpectralAlgClosureOfIntermediateField
  valuedTameUnion
  completeSpaceTameCompletion
  nontriviallyNormedFieldTameCompletion
  normedAlgebraBaseTameCompletion
  normedAlgebraUnionTameCompletion
  isScalarTowerTameCompletion
  isUltrametricDistTameCompletion
  charZeroTameCompletion
  isPerfectoidFieldTameCompletion
  normedAlgebraTiltTameCompletion
  normedAlgebraTiltStage
  isUltrametricDistTameTiltUnion
  charPTameTiltUnion
  perfectRingTameTiltUnion
  perfectFieldTameTiltUnion
  isAlgebraicTameTiltUnion
  normedAlgebraTameTiltUnionCompletion

private theorem henselianLocalRing_tameTiltUnion (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharZero K] [IsPerfectoidField p K] :
    HenselianLocalRing (valuationSubring (TameTiltUnion p K)) := by
  have _instHens : HenselianLocalRing (valuationSubring (Tilt p K)) :=
    henselianLocalRing_valuationSubring (Tilt p K)
  exact (valuationSubring (Tilt p K)).henselianLocalRing_of_comap_eq
    (valuationSubring_comap_algebraMap (Tilt p K) (TameTiltUnion p K))

private theorem exists_pow_valuation_eq_coprime_tameTiltUnion (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharZero K] [IsPerfectoidField p K] {m : ℕ} (hm : 1 ≤ m) (hcop : Nat.Coprime m p)
    (g : (valuationSubring (TameTiltUnion p K)).ValueGroupˣ) :
    ∃ h : (valuationSubring (TameTiltUnion p K)).ValueGroupˣ, h ^ m = g := by
  let W := valuationSubring (TameTiltUnion p K)
  obtain ⟨y, hy⟩ := W.valuation_surjective (g : W.ValueGroup)
  have hy_ne : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at hy
    exact Units.ne_zero g hy.symm
  obtain ⟨E, _instFinE, _instPerfE, hE, yE, hyE⟩ := mem_tameTiltUnion_iff.mp y.2
  have hyE_norm : ‖yE‖ = ‖y‖ := by
    change ‖yE‖ = ‖y.1‖
    rw [← hyE, norm_tiltStageAlgHom]
  have hyE_ne : yE ≠ 0 := norm_pos_iff.mp (hyE_norm.symm ▸ norm_pos_iff.mpr hy_ne)
  let b : E := Tilt.sharp yE
  have hb_norm : ‖b‖ = ‖y‖ := by
    dsimp only [b]
    rw [← Tilt.norm_eq_norm_sharp, hyE_norm]
  have hb_ne : b ≠ 0 := norm_pos_iff.mp (hb_norm.symm ▸ norm_pos_iff.mpr hy_ne)
  let polyB : (SpectralAlgClosure K)[X] := Polynomial.X ^ m - Polynomial.C b.1
  have hpolyB_deg : polyB.degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C (by omega)]
    exact Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨π, hπ_eval⟩ := IsAlgClosed.exists_root polyB hpolyB_deg
  have hπ_pow : π ^ m = algebraMap E (SpectralAlgClosure K) b := by
    have h0 : (Polynomial.X ^ m - Polynomial.C b.1).eval π = 0 := hπ_eval
    rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero] at h0
    exact h0
  have hπ_ne : π ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hπ_pow
    exact hb_ne ((algebraMap E (SpectralAlgClosure K)).injective
      (hπ_pow.symm.trans (algebraMap E (SpectralAlgClosure K)).map_zero.symm))
  have hE' : TameTower p K (adjoinSubfield E π) :=
    TameTower.adjoin_of_pow_coprime hE hπ_ne hb_ne hm hcop hπ_pow
  let E' := adjoinSubfield E π
  have _instFinE' : FiniteDimensional K E' := hE'.finiteDimensional
  have _instPerfE' : IsPerfectoidField p E' := hE'.isPerfectoidField
  let π' : E' := ⟨π, mem_adjoinSubfield_self E π⟩
  obtain ⟨xE', hxE'_norm⟩ := Tilt.exists_norm_eq p E' π'
  let x : TameTiltUnion p K := tiltStageToUnion hE' xE'
  have hx_pow_norm : ‖x ^ m‖ = ‖y‖ := by
    rw [norm_pow, show ‖x‖ = ‖xE'‖ from norm_tiltStageToUnion hE' xE', hxE'_norm]
    change ‖π‖ ^ m = ‖y‖
    rw [← norm_pow, hπ_pow, norm_algebraMap', hb_norm]
  have hx_ne : x ≠ 0 := by
    intro hx0
    rw [hx0, zero_pow (by omega), norm_zero] at hx_pow_norm
    exact hy_ne (norm_eq_zero.mp hx_pow_norm.symm)
  have hval_eq : W.valuation (x ^ m) = W.valuation y :=
    valuation_eq_valuation_iff.mpr hx_pow_norm
  refine ⟨Units.mk0 (W.valuation x) (W.valuation.ne_zero_iff.mpr hx_ne), Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val, Units.val_mk0, ← map_pow, hval_eq, hy]

/-- The valuation subring of `TameTiltUnion p K` has a divisible value group. -/
theorem isDivisibleValueGroup_tameTiltUnion (p : ℕ) [hp : Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharZero K] [IsPerfectoidField p K] :
    (valuationSubring (TameTiltUnion p K)).IsDivisibleValueGroup := by
  let W := valuationSubring (TameTiltUnion p K)
  have hp_div : ∀ g : W.ValueGroupˣ, ∃ h : W.ValueGroupˣ, h ^ p = g := fun g ↦ by
    obtain ⟨y, hy⟩ := W.valuation_surjective (g : W.ValueGroup)
    have hy_ne : y ≠ 0 := by
      rintro rfl
      rw [map_zero] at hy
      exact Units.ne_zero g hy.symm
    obtain ⟨x, hx⟩ := surjective_frobenius (TameTiltUnion p K) p y
    have hx_pow : x ^ p = y := hx
    have hx_ne : x ≠ 0 := by
      rintro rfl
      rw [zero_pow hp.out.ne_zero] at hx_pow
      exact hy_ne hx_pow.symm
    refine ⟨Units.mk0 (W.valuation x) (W.valuation.ne_zero_iff.mpr hx_ne), Units.ext ?_⟩
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, ← map_pow, hx_pow, hy]
  intro n
  refine Nat.strong_induction_on n fun n ih hn0 g ↦ ?_
  by_cases hdvd : p ∣ n
  · obtain ⟨k, rfl⟩ := hdvd
    have hk0 : k ≠ 0 := fun h0 ↦ hn0 (by rw [h0, mul_zero])
    have hk_lt : k < p * k := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hk0) hp.out.one_lt
    obtain ⟨h₁, hh₁⟩ := ih k hk_lt hk0 g
    obtain ⟨h, hh⟩ := hp_div h₁
    refine ⟨h, ?_⟩
    rw [pow_mul, hh, hh₁]
  · have hcop : Nat.Coprime n p := (hp.out.coprime_iff_not_dvd.mpr hdvd).symm
    exact exists_pow_valuation_eq_coprime_tameTiltUnion p K (Nat.pos_of_ne_zero hn0) hcop g

private theorem exists_tameTower_mem_finset_tilt {p : ℕ} [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharZero K] [IsPerfectoidField p K] {ι : Type*} (s : Finset ι)
    (v : ι → TameTiltUnion p K) :
    ∃ (E : IntermediateField K (SpectralAlgClosure K)) (_ : FiniteDimensional K E)
      (_ : IsPerfectoidField p E) (hE : TameTower p K E),
      ∀ i ∈ s, ∃ x : Tilt p E, tiltStageToUnion hE x = v i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hbot : TameTower p K (⊥ : IntermediateField K (SpectralAlgClosure K)) := TameTower.bot
    exact ⟨⊥, hbot.finiteDimensional, hbot.isPerfectoidField, hbot,
      fun _ hi ↦ (Finset.notMem_empty _ hi).elim⟩
  | @insert a s ha ih =>
    obtain ⟨E₁, _, _, hE₁, x₁, hx₁⟩ := mem_tameTiltUnion_iff.mp (v a).2
    obtain ⟨E₂, _, _, hE₂, hs_mem⟩ := ih
    let ES : IntermediateField K (SpectralAlgClosure K) := E₁ ⊔ E₂
    have hsup : TameTower p K ES := hE₁.sup hE₂
    have _instFinS : FiniteDimensional K ES := hsup.finiteDimensional
    have _instPerfS : IsPerfectoidField p ES := hsup.isPerfectoidField
    let _instNA₁ : NormedAlgebra E₁ ES := normedAlgebraOfLe (le_sup_left : E₁ ≤ ES)
    let _instNA₂ : NormedAlgebra E₂ ES := normedAlgebraOfLe (le_sup_right : E₂ ≤ ES)
    refine ⟨ES, _instFinS, _instPerfS, hsup, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · refine ⟨Tilt.mapAlgebra p E₁ ES x₁, Subtype.ext ?_⟩
      change tiltStageAlgHom hsup (Tilt.mapAlgebra p E₁ ES x₁) = (v i).1
      rw [tiltStageAlgHom_comp_of_le hE₁ hsup (le_sup_left : E₁ ≤ ES), hx₁]
    · obtain ⟨x₂, hx₂⟩ := hs_mem i his
      refine ⟨Tilt.mapAlgebra p E₂ ES x₂, Subtype.ext ?_⟩
      change tiltStageAlgHom hsup (Tilt.mapAlgebra p E₂ ES x₂) = (v i).1
      rw [tiltStageAlgHom_comp_of_le hE₂ hsup (le_sup_right : E₂ ≤ ES)]
      exact congrArg Subtype.val hx₂

private theorem exists_monic_lift_poly_tiltStage {p : ℕ} [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharZero K] [IsPerfectoidField p K] {f : (TameTiltUnion p K)[X]} (hf_mon : f.Monic) :
    ∃ (E : IntermediateField K (SpectralAlgClosure K)) (_ : FiniteDimensional K E)
      (_ : IsPerfectoidField p E) (hE : TameTower p K E) (f₀ : (Tilt p E)[X]),
      f₀.Monic ∧ f₀.natDegree = f.natDegree ∧ f₀.map (tiltStageToUnion hE).toRingHom = f := by
  classical
  let d := f.natDegree
  obtain ⟨E, _instFinE, _instPerfE, hE, hmem⟩ :=
    exists_tameTower_mem_finset_tilt (Finset.range d) (fun i ↦ f.coeff i)
  let coeffE : ℕ → Tilt p E := fun i ↦
    if hi : i < d then (hmem i (Finset.mem_range.mpr hi)).choose else 0
  have hcoeffE_spec : ∀ i < d, tiltStageToUnion hE (coeffE i) = f.coeff i := fun i hi ↦ by
    simp only [hi, ↓reduceDIte, coeffE]
    exact (hmem i (Finset.mem_range.mpr hi)).choose_spec
  let f₀ : (Tilt p E)[X] :=
    (∑ i ∈ Finset.range d, Polynomial.monomial i (coeffE i)) + Polynomial.monomial d 1
  have hf₀_coeff : ∀ i, f₀.coeff i = if i < d then coeffE i else if i = d then 1 else 0 := by
    intro i
    dsimp only [f₀]
    rw [Polynomial.coeff_add, Polynomial.coeff_monomial,
      show (∑ j ∈ Finset.range d, Polynomial.monomial j (coeffE j)).coeff i =
          ∑ j ∈ Finset.range d, (Polynomial.monomial j (coeffE j)).coeff i from
        map_sum (Polynomial.lcoeff (Tilt p E) i) _ _]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
    by_cases hlt : i < d
    · simp only [hlt, ↓reduceIte]
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
        (fun hi ↦ absurd (Finset.mem_range.mpr hlt) hi)]
      simp [ne_of_gt hlt]
    · simp only [hlt, ↓reduceIte]
      rw [Finset.sum_eq_zero (fun j hj ↦ by
        have hne : j ≠ i := ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hj) (not_lt.mp hlt))
        simp [hne]), zero_add]
      by_cases heq : i = d
      · subst heq
        simp
      · simp [heq, Ne.symm heq]
  have hf₀_deg : f₀.natDegree = d := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
      rw [hf₀_coeff n]
      simp [not_lt.mpr hn.le, ne_of_gt hn]
    · rw [hf₀_coeff d]
      simp
  have hf₀_mon : f₀.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hf₀_deg, hf₀_coeff d]
    simp
  have hf₀_map : f₀.map (tiltStageToUnion hE).toRingHom = f := by
    refine AddMonoidAlgebra.ext_iff.mpr (DFunLike.ext _ _ fun i ↦ ?_)
    rw [Polynomial.coeff_map, hf₀_coeff i]
    split_ifs with hlt heq
    · exact hcoeffE_spec i hlt
    · rw [map_one, heq, ← Polynomial.leadingCoeff, hf_mon.leadingCoeff]
    · rw [map_zero]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq))).symm
  exact ⟨E, _instFinE, _instPerfE, hE, f₀, hf₀_mon, hf₀_deg, hf₀_map⟩

private theorem comap_valuationSubring_tiltStageToUnion {p : ℕ} [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharZero K] [IsPerfectoidField p K]
    {E : IntermediateField K (SpectralAlgClosure K)} [FiniteDimensional K E]
    [IsPerfectoidField p E] (hE : TameTower p K E) :
    let _instAlgEU : Algebra (Tilt p E) (TameTiltUnion p K) :=
      (tiltStageToUnion hE).toRingHom.toAlgebra
    (valuationSubring (TameTiltUnion p K)).comap (algebraMap (Tilt p E) (TameTiltUnion p K)) =
      valuationSubring (Tilt p E) := by
  dsimp only
  ext x
  rw [ValuationSubring.mem_comap, mem_valuationSubring_iff, mem_valuationSubring_iff]
  change ‖tiltStageToUnion hE x‖ ≤ 1 ↔ ‖x‖ ≤ 1
  rw [norm_tiltStageToUnion]

private theorem residueFieldEquiv_symm_comm {p : ℕ} [Fact p.Prime] {E E' : Type u}
    [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [IsPerfectoidField p E]
    [NontriviallyNormedField E'] [IsUltrametricDist E'] [CompleteSpace E']
    [IsPerfectoidField p E'] [NormedAlgebra E E']
    (r : ResidueField (valuationSubring E)) :
    let _instAlgTilt : Algebra (Tilt p E) (Tilt p E') := (Tilt.mapAlgebra p E E').toAlgebra
    ValuationSubring.residueFieldMap (Tilt.comap_valuationSubring_mapAlgebra p E E')
        ((Tilt.residueFieldEquiv p E).symm r) =
      (Tilt.residueFieldEquiv p E').symm
        (ValuationSubring.residueFieldMap (valuationSubring_comap_algebraMap E E') r) := by
  dsimp only
  let _instAlgTilt : Algebra (Tilt p E) (Tilt p E') := (Tilt.mapAlgebra p E E').toAlgebra
  let hEE' := valuationSubring_comap_algebraMap E E'
  let hTilt := Tilt.comap_valuationSubring_mapAlgebra p E E'
  obtain ⟨x, hx⟩ := IsLocalRing.residue_surjective ((Tilt.residueFieldEquiv p E).symm r)
  have hr_eq : r = Tilt.residueFieldEquiv p E (IsLocalRing.residue _ x) := by
    rw [hx, RingEquiv.apply_symm_apply]
  apply (Tilt.residueFieldEquiv p E').injective
  rw [RingEquiv.apply_symm_apply, ← hx, hr_eq, ValuationSubring.residueFieldMap_residue]
  have hxE : Tilt.sharp (x : Tilt p E) ∈ valuationSubring E := by
    rw [mem_valuationSubring_iff, ← Tilt.norm_eq_norm_sharp]
    exact mem_valuationSubring_iff.mp x.2
  have hxE' :
      Tilt.sharp ((ValuationSubring.restrictAlgebraMap hTilt x : valuationSubring (Tilt p E')) :
        Tilt p E') ∈ valuationSubring E' := by
    rw [mem_valuationSubring_iff, ← Tilt.norm_eq_norm_sharp]
    exact mem_valuationSubring_iff.mp (ValuationSubring.restrictAlgebraMap hTilt x).2
  rw [Tilt.residueFieldEquiv_residue p E x hxE, ValuationSubring.residueFieldMap_residue,
    Tilt.residueFieldEquiv_residue p E' (ValuationSubring.restrictAlgebraMap hTilt x) hxE']
  congr 1
  apply Subtype.ext
  exact Tilt.sharp_mapAlgebra p E E' (x : Tilt p E)

/-- The residue field of `valuationSubring (TameTiltUnion p K)` is algebraically closed. -/
theorem isAlgClosed_residueField_tameTiltUnion (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharZero K] [IsPerfectoidField p K] :
    IsAlgClosed (ResidueField (valuationSubring (TameTiltUnion p K))) := by
  let W := valuationSubring (TameTiltUnion p K)
  apply IsAlgClosed.of_exists_root
  intro gBar hgBar_mon hgBar_irr
  obtain ⟨G, hG_mon, hG_map, _⟩ :=
    exists_monic_map_eq_residue_valuationSubring W gBar hgBar_mon
  let GP : (TameTiltUnion p K)[X] := G.map W.subtype
  have hGP_mon : GP.Monic := hG_mon.map W.subtype
  obtain ⟨E, _instFinE, _instPerfE, hE, f₀, hf₀_mon, _, hf₀_map⟩ :=
    exists_monic_lift_poly_tiltStage (p := p) (K := K) hGP_mon
  let _instAlgEU : Algebra (Tilt p E) (TameTiltUnion p K) :=
    (tiltStageToUnion hE).toRingHom.toAlgebra
  let hEU := comap_valuationSubring_tiltStageToUnion hE
  let ATiltE := valuationSubring (Tilt p E)
  have hf₀_int : ∀ i, f₀.coeff i ∈ ATiltE := fun i ↦ by
    rw [mem_valuationSubring_iff, ← norm_tiltStageToUnion hE]
    change ‖(tiltStageToUnion hE).toRingHom (f₀.coeff i)‖ ≤ 1
    rw [← Polynomial.coeff_map, hf₀_map]
    dsimp only [GP]
    rw [Polynomial.coeff_map]
    exact mem_valuationSubring_iff.mp (G.coeff i).2
  classical
  let G₀ : ATiltE[X] :=
    (∑ i ∈ Finset.range f₀.natDegree, Polynomial.monomial i ⟨f₀.coeff i, hf₀_int i⟩) +
      Polynomial.monomial f₀.natDegree 1
  have hG₀_sub : G₀.map ATiltE.subtype = f₀ := by
    refine AddMonoidAlgebra.ext_iff.mpr (DFunLike.ext _ _ fun i ↦ ?_)
    dsimp only [G₀]
    rw [Polynomial.coeff_map, Polynomial.coeff_add, Polynomial.coeff_monomial,
      show (∑ j ∈ Finset.range f₀.natDegree,
          Polynomial.monomial j (⟨f₀.coeff j, hf₀_int j⟩ : ATiltE)).coeff i =
        ∑ j ∈ Finset.range f₀.natDegree,
          (Polynomial.monomial j (⟨f₀.coeff j, hf₀_int j⟩ : ATiltE)).coeff i from
        map_sum (Polynomial.lcoeff ATiltE i) _ _]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
    by_cases hlt : i < f₀.natDegree
    · rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
        (fun hi ↦ absurd (Finset.mem_range.mpr hlt) hi)]
      simp [ne_of_gt hlt]
    · rw [Finset.sum_eq_zero (fun j hj ↦ by
        have hne : j ≠ i := ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hj) (not_lt.mp hlt))
        simp [hne]), zero_add]
      by_cases heq : i = f₀.natDegree
      · subst heq
        simp only [↓reduceIte, map_one]
        exact hf₀_mon.leadingCoeff.symm
      · simp only [Ne.symm heq, ↓reduceIte, map_zero]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq))).symm
  have hG₀_to_G : G₀.map (ValuationSubring.restrictAlgebraMap hEU) = G := by
    apply Polynomial.map_injective W.subtype Subtype.val_injective
    have hcomp : W.subtype.comp (ValuationSubring.restrictAlgebraMap hEU) =
        (tiltStageToUnion hE).toRingHom.comp ATiltE.subtype := by
      ext x
      rfl
    rw [Polynomial.map_map, hcomp, ← Polynomial.map_map, hG₀_sub, hf₀_map]
  have hG₀_mon : G₀.Monic := by
    have h1 := congrArg (fun P ↦ P.coeff f₀.natDegree) hG₀_sub
    rw [Polynomial.coeff_map] at h1
    have hdeg_eq : G₀.natDegree = f₀.natDegree := by
      rw [← hG₀_sub, Polynomial.natDegree_map_eq_of_injective Subtype.val_injective]
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_eq]
    exact Subtype.ext (h1.trans hf₀_mon.leadingCoeff)
  let gBar₀ : (ResidueField ATiltE)[X] := G₀.map (IsLocalRing.residue ATiltE)
  have hgBar₀_map : gBar₀.map (ValuationSubring.residueFieldMap hEU) = gBar := by
    dsimp only [gBar₀]
    rw [Polynomial.map_map]
    have hcomp : (ValuationSubring.residueFieldMap hEU).comp (IsLocalRing.residue ATiltE) =
        (IsLocalRing.residue W).comp (ValuationSubring.restrictAlgebraMap hEU) := by
      ext x
      exact ValuationSubring.residueFieldMap_residue hEU x
    rw [hcomp, ← Polynomial.map_map, hG₀_to_G, hG_map]
  have hgBar₀_mon : gBar₀.Monic := hG₀_mon.map _
  have hgBar₀_irr : Irreducible gBar₀ :=
    irreducible_of_irreducible_map (ValuationSubring.residueFieldMap hEU) hgBar₀_mon
      (hgBar₀_map.symm ▸ hgBar_irr)
  let AE := valuationSubring E
  let gResE : (ResidueField AE)[X] := gBar₀.map (Tilt.residueFieldEquiv p E).toRingHom
  have hgResE_mon : gResE.Monic := hgBar₀_mon.map _
  have hgResE_irr : Irreducible gResE := by
    have hback : gResE.map (Tilt.residueFieldEquiv p E).symm.toRingHom = gBar₀ := by
      dsimp only [gResE]
      rw [Polynomial.map_map]
      simp
    exact irreducible_of_irreducible_map (Tilt.residueFieldEquiv p E).symm.toRingHom hgResE_mon
      (hback.symm ▸ hgBar₀_irr)
  obtain ⟨gE, hgE_mon, hgE_map, hgE_deg⟩ :=
    exists_monic_map_eq_residue_valuationSubring AE gResE hgResE_mon
  let gCl : (SpectralAlgClosure K)[X] :=
    gE.map ((algebraMap E (SpectralAlgClosure K)).comp AE.subtype)
  have hgCl_deg : gCl.degree ≠ 0 := by
    have hmonCl : gCl.Monic := hgE_mon.map _
    apply degree_ne_of_natDegree_ne
    rw [hgE_mon.natDegree_map, hgE_deg]
    exact hgResE_irr.natDegree_pos.ne'
  obtain ⟨α, hα_eval⟩ := IsAlgClosed.exists_root gCl hgCl_deg
  have hα_le : ‖α‖ ≤ 1 := by
    have _instHensAE : HenselianLocalRing AE := henselianLocalRing_valuationSubring E
    have hα_int : IsIntegral AE α := ⟨gE, hgE_mon, by
      rw [Polynomial.eval₂_eq_eval_map]
      exact hα_eval⟩
    have hmem_ext : α ∈ AE.algebraicExtension (SpectralAlgClosure K) :=
      (AE.mem_algebraicExtension_iff).mpr hα_int
    rw [← valuationSubring_eq_algebraicExtension E (SpectralAlgClosure K),
      mem_valuationSubring_iff] at hmem_ext
    exact hmem_ext
  have hE' : TameTower p K (adjoinSubfield E α) :=
    TameTower.unramified hE α hα_le gE hgE_mon (hgE_map.symm ▸ hgResE_irr) hα_eval
  let E' := adjoinSubfield E α
  have _instFinE' : FiniteDimensional K E' := hE'.finiteDimensional
  have _instPerfE' : IsPerfectoidField p E' := hE'.isPerfectoidField
  let _instNAEE' : NormedAlgebra E E' := normedAlgebraOfLe (le_adjoinSubfield E α)
  let AE' := valuationSubring E'
  let hEE' := valuationSubring_comap_algebraMap E E'
  let α₀ : AE' := ⟨⟨α, mem_adjoinSubfield_self E α⟩, mem_valuationSubring_iff.mpr hα_le⟩
  have hgE_eval_α₀ : (gE.map (ValuationSubring.restrictAlgebraMap hEE')).eval α₀ = 0 := by
    let φCl : AE' →+* SpectralAlgClosure K := E'.val.toRingHom.comp AE'.subtype
    have hφCl_inj : Function.Injective φCl := E'.val.injective.comp Subtype.val_injective
    apply hφCl_inj
    rw [map_zero, ← Polynomial.eval_map_apply φCl, Polynomial.map_map]
    have hcomp : φCl.comp (ValuationSubring.restrictAlgebraMap hEE') =
        (algebraMap E (SpectralAlgClosure K)).comp AE.subtype := by
      ext x
      rfl
    rw [hcomp]
    exact hα_eval
  let rE' : ResidueField AE' := IsLocalRing.residue AE' α₀
  have hrE'_eval : (gResE.map (ValuationSubring.residueFieldMap hEE')).eval rE' = 0 := by
    rw [← hgE_map, Polynomial.map_map]
    have hcomp : (ValuationSubring.residueFieldMap hEE').comp (IsLocalRing.residue AE) =
        (IsLocalRing.residue AE').comp (ValuationSubring.restrictAlgebraMap hEE') := by
      ext x
      exact ValuationSubring.residueFieldMap_residue hEE' x
    rw [hcomp, ← Polynomial.map_map, Polynomial.eval_map_apply, hgE_eval_α₀, map_zero]
  let _instAlgE'U : Algebra (Tilt p E') (TameTiltUnion p K) :=
    (tiltStageToUnion hE').toRingHom.toAlgebra
  let _instAlgTiltEE' : Algebra (Tilt p E) (Tilt p E') := (Tilt.mapAlgebra p E E').toAlgebra
  have _instSTTilt : IsScalarTower (Tilt p E) (Tilt p E') (TameTiltUnion p K) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ Subtype.ext
      (tiltStageAlgHom_comp_of_le hE hE' (le_adjoinSubfield E α) x).symm
  let hE'U := comap_valuationSubring_tiltStageToUnion hE'
  let hTiltEE' := Tilt.comap_valuationSubring_mapAlgebra p E E'
  let rTiltE' : ResidueField (valuationSubring (Tilt p E')) :=
    (Tilt.residueFieldEquiv p E').symm rE'
  refine ⟨ValuationSubring.residueFieldMap hE'U rTiltE', ?_⟩
  have hgBar₀_eval : (gBar₀.map (ValuationSubring.residueFieldMap hTiltEE')).eval rTiltE' = 0 := by
    have h1 := congrArg ((Tilt.residueFieldEquiv p E').symm) hrE'_eval
    rw [map_zero] at h1
    rw [← h1]
    have hhom : ValuationSubring.residueFieldMap hTiltEE' =
        (Tilt.residueFieldEquiv p E').symm.toRingHom.comp
          ((ValuationSubring.residueFieldMap hEE').comp
            (Tilt.residueFieldEquiv p E).toRingHom) := by
      ext z
      change ValuationSubring.residueFieldMap hTiltEE' z =
        (Tilt.residueFieldEquiv p E').symm
          (ValuationSubring.residueFieldMap hEE' (Tilt.residueFieldEquiv p E z))
      simpa only [RingEquiv.symm_apply_apply] using
        residueFieldEquiv_symm_comm (p := p) (E := E) (E' := E') (Tilt.residueFieldEquiv p E z)
    have hpoly_eq : gBar₀.map (ValuationSubring.residueFieldMap hTiltEE') =
        (gResE.map (ValuationSubring.residueFieldMap hEE')).map
          (Tilt.residueFieldEquiv p E').symm.toRingHom := by
      rw [hhom, ← Polynomial.map_map, ← Polynomial.map_map]
    rw [hpoly_eq]
    change ((gResE.map (ValuationSubring.residueFieldMap hEE')).map
        (Tilt.residueFieldEquiv p E').symm.toRingHom).eval
          ((Tilt.residueFieldEquiv p E').symm.toRingHom rE') =
      (Tilt.residueFieldEquiv p E').symm
        ((gResE.map (ValuationSubring.residueFieldMap hEE')).eval rE')
    rw [Polynomial.eval_map_apply]
    rfl
  rw [← hgBar₀_map, ← ValuationSubring.residueFieldMap_comp hTiltEE' hE'U hEU,
    ← Polynomial.map_map, Polynomial.eval_map_apply, hgBar₀_eval, map_zero]

private theorem exists_root_in_tameTiltUnion_of_unramified {p : ℕ} [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharZero K] [IsPerfectoidField p K]
    {E₀ : IntermediateField K (SpectralAlgClosure K)} [FiniteDimensional K E₀]
    [IsPerfectoidField p E₀] (hE₀ : TameTower p K E₀)
    {g : (valuationSubring (Tilt p E₀))[X]}
    (hg_mon : g.Monic) (hg_gt1 : 1 < g.natDegree)
    (hg_irr : Irreducible (g.map (IsLocalRing.residue (valuationSubring (Tilt p E₀))))) :
    ∃ β : TameTiltUnion p K,
      ((g.map (valuationSubring (Tilt p E₀)).subtype).map
        (tiltStageToUnion hE₀).toRingHom).eval β = 0 := by
  let W := valuationSubring (TameTiltUnion p K)
  have _instHensW : HenselianLocalRing W := henselianLocalRing_tameTiltUnion p K
  have _instAlgClResW : IsAlgClosed (ResidueField W) := isAlgClosed_residueField_tameTiltUnion p K
  let _instAlgE₀U : Algebra (Tilt p E₀) (TameTiltUnion p K) :=
    (tiltStageToUnion hE₀).toRingHom.toAlgebra
  let hE₀U := comap_valuationSubring_tiltStageToUnion hE₀
  let gW : W[X] := g.map (ValuationSubring.restrictAlgebraMap hE₀U)
  have hgW_mon : gW.Monic := hg_mon.map _
  have _instPerfResE₀ : PerfectField (ResidueField (valuationSubring (Tilt p E₀))) :=
    perfectField_residueField p (Tilt p E₀)
  have hg_res_sep : (g.map (IsLocalRing.residue (valuationSubring (Tilt p E₀)))).Separable :=
    PerfectField.separable_of_irreducible hg_irr
  let gWBar : (ResidueField W)[X] := gW.map (IsLocalRing.residue W)
  have hgWBar_eq : gWBar =
      (g.map (IsLocalRing.residue (valuationSubring (Tilt p E₀)))).map
        (ValuationSubring.residueFieldMap hE₀U) := by
    dsimp only [gWBar, gW]
    rw [Polynomial.map_map, Polynomial.map_map]
    rfl
  have hgWBar_sep : gWBar.Separable := by
    rw [hgWBar_eq]
    exact hg_res_sep.map
  have hgWBar_deg : gWBar.degree ≠ 0 := by
    apply degree_ne_of_natDegree_ne
    dsimp only [gWBar, gW]
    rw [(hg_mon.map (ValuationSubring.restrictAlgebraMap hE₀U)).natDegree_map, hg_mon.natDegree_map]
    exact (zero_lt_one.trans hg_gt1).ne'
  obtain ⟨rBar, hrBar_eval⟩ := IsAlgClosed.exists_root gWBar hgWBar_deg
  obtain ⟨a₀, ha₀_res⟩ := IsLocalRing.residue_surjective rBar
  have hgW_max : gW.eval a₀ ∈ maximalIdeal W := by
    rw [← IsLocalRing.residue_eq_zero_iff, ← Polynomial.eval_map_apply, ha₀_res]
    exact hrBar_eval
  have hgW_der_unit : IsUnit (gW.derivative.eval a₀) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff,
      ← Polynomial.eval_map_apply, ← Polynomial.derivative_map, ha₀_res]
    intro hder0
    obtain ⟨uP, vP, huvP⟩ := hgWBar_sep
    have h1 := congrArg (Polynomial.eval rBar) huvP
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, hrBar_eval, hder0,
      mul_zero, mul_zero, add_zero, Polynomial.eval_one] at h1
    exact zero_ne_one h1
  obtain ⟨β₀, hβ₀_root, _⟩ :=
    HenselianLocalRing.is_henselian gW hgW_mon a₀ hgW_max hgW_der_unit
  refine ⟨(β₀ : TameTiltUnion p K), ?_⟩
  have hpoly_eq : (g.map (valuationSubring (Tilt p E₀)).subtype).map
      (tiltStageToUnion hE₀).toRingHom = gW.map W.subtype := by
    dsimp only [gW]
    rw [Polynomial.map_map, Polynomial.map_map]
    rfl
  rw [hpoly_eq]
  change (gW.map W.subtype).eval (W.subtype β₀) = 0
  rw [Polynomial.eval_map_apply, hβ₀_root.eq_zero, map_zero]

private theorem exists_pow_eq_of_henselian_isAlgClosed_residue {p : ℕ} [hp : Fact p.Prime]
    {U : Type u} [Field U] (W : ValuationSubring U) [HenselianLocalRing W]
    [IsAlgClosed (ResidueField W)] [CharP (ResidueField W) p]
    {m : ℕ} (hm : 1 < m) (hcop : Nat.Coprime m p)
    {w₀ : W} (hw₀_unit : IsUnit w₀) :
    ∃ z₀ : W, z₀ ^ m = w₀ := by
  let polyBar : (ResidueField W)[X] := Polynomial.X ^ m - Polynomial.C (IsLocalRing.residue W w₀)
  have hpolyBar_deg : polyBar.degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C (by omega)]
    exact Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨rBar, hrBar_eval⟩ := IsAlgClosed.exists_root polyBar hpolyBar_deg
  have hrBar_pow : rBar ^ m = IsLocalRing.residue W w₀ := by
    have h0 : (Polynomial.X ^ m - Polynomial.C (IsLocalRing.residue W w₀)).eval rBar = 0 :=
      hrBar_eval
    rwa [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero] at h0
  have hrBar_ne : rBar ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hrBar_pow
    exact ((IsLocalRing.residue_ne_zero_iff_isUnit w₀).mpr hw₀_unit) hrBar_pow.symm
  obtain ⟨a₀, ha₀_res⟩ := IsLocalRing.residue_surjective rBar
  let polyW : W[X] := Polynomial.X ^ m - Polynomial.C w₀
  have hpolyW_mon : polyW.Monic := Polynomial.monic_X_pow_sub_C w₀ (by omega)
  have hpolyW_max : polyW.eval a₀ ∈ maximalIdeal W := by
    rw [← IsLocalRing.residue_eq_zero_iff]
    dsimp only [polyW]
    rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, map_sub,
      map_pow, ha₀_res, hrBar_pow, sub_self]
  have hpolyW_der_unit : IsUnit (polyW.derivative.eval a₀) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]
    dsimp only [polyW]
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      map_mul (IsLocalRing.residue W), map_natCast (IsLocalRing.residue W),
      map_pow (IsLocalRing.residue W), ha₀_res]
    refine mul_ne_zero ?_ (pow_ne_zero _ hrBar_ne)
    intro hm0
    have hp_dvd : p ∣ m := (CharP.cast_eq_zero_iff (ResidueField W) p m).mp hm0
    exact (hp.out.coprime_iff_not_dvd.mp hcop.symm) hp_dvd
  obtain ⟨z₀, hz₀_root, _⟩ :=
    HenselianLocalRing.is_henselian polyW hpolyW_mon a₀ hpolyW_max hpolyW_der_unit
  refine ⟨z₀, ?_⟩
  have h0 : (Polynomial.X ^ m - Polynomial.C w₀).eval z₀ = 0 := hz₀_root
  rwa [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    sub_eq_zero] at h0

private theorem exists_root_in_tameTiltUnion_of_coprime_pow (p : ℕ) [Fact p.Prime]
    (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharZero K] [IsPerfectoidField p K] {m : ℕ} (hm : 1 < m) (hcop : Nat.Coprime m p)
    {u : TameTiltUnion p K} (hu0 : u ≠ 0) :
    ∃ β : TameTiltUnion p K, β ^ m = u := by
  let W := valuationSubring (TameTiltUnion p K)
  have _instHensW : HenselianLocalRing W := henselianLocalRing_tameTiltUnion p K
  have _instAlgClResW : IsAlgClosed (ResidueField W) := isAlgClosed_residueField_tameTiltUnion p K
  have _instCharResK : CharP (ResidueField (valuationSubring (Tilt p K))) p :=
    charP_residueField p (Tilt p K)
  have _instCharResW : CharP (ResidueField W) p :=
    charP_of_injective_ringHom
      (ValuationSubring.residueFieldMap
        (valuationSubring_comap_algebraMap (Tilt p K) (TameTiltUnion p K))).injective p
  let gU : W.ValueGroupˣ := Units.mk0 (W.valuation u) (W.valuation.ne_zero_iff.mpr hu0)
  obtain ⟨hU, hhU⟩ := isDivisibleValueGroup_tameTiltUnion p K m (by omega) gU
  obtain ⟨c, hc_val⟩ := W.valuation_surjective (hU : W.ValueGroup)
  have hc_ne : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc_val
    exact Units.ne_zero hU hc_val.symm
  have hc_pow_norm : ‖c‖ ^ m = ‖u‖ := by
    rw [← norm_pow, ← valuation_eq_valuation_iff, map_pow, hc_val]
    exact congrArg Units.val hhU
  let w : TameTiltUnion p K := u / c ^ m
  have hw_norm : ‖w‖ = 1 := by
    dsimp only [w]
    rw [norm_div, norm_pow, hc_pow_norm]
    exact div_self (norm_pos_iff.mpr hu0).ne'
  let w₀ : W := ⟨w, mem_valuationSubring_iff.mpr hw_norm.le⟩
  have hw₀_unit : IsUnit w₀ := isUnit_valuationSubring_iff.mpr hw_norm
  obtain ⟨z₀, hz₀_eq⟩ := exists_pow_eq_of_henselian_isAlgClosed_residue (p := p) W hm hcop hw₀_unit
  refine ⟨c * (z₀ : TameTiltUnion p K), ?_⟩
  have hz₀_pow : (z₀ : TameTiltUnion p K) ^ m = w := by
    have h1 := congrArg W.subtype hz₀_eq
    rwa [map_pow] at h1
  rw [mul_pow, hz₀_pow]
  dsimp only [w]
  exact mul_div_cancel₀ u (pow_ne_zero m hc_ne)

private theorem not_irreducible_of_subext_root {F₀ L₀ U : Type u} [Field F₀] [Field L₀]
    [Field U] [Algebra F₀ L₀] [FiniteDimensional F₀ L₀] (ι₀ : F₀ →+* U) {f₀ : F₀[X]}
    (hf₀_mon : f₀.Monic) (hf₀_deg : f₀.natDegree = Module.finrank F₀ L₀) {θ : L₀}
    (hθ_aeval : Polynomial.aeval θ f₀ = 0) {γ₀ : L₀}
    (hγ_gt1 : 1 < Module.finrank F₀ F₀⟮γ₀⟯) {β : U}
    (hβ_eval : ((minpoly F₀ γ₀).map ι₀).eval β = 0) :
    ¬ Irreducible (f₀.map ι₀) := by
  intro hf_irr
  let M₀ : IntermediateField F₀ L₀ := F₀⟮γ₀⟯
  have hγ_int : IsIntegral F₀ γ₀ := Algebra.IsIntegral.isIntegral γ₀
  let pb : PowerBasis F₀ M₀ := IntermediateField.adjoin.powerBasis hγ_int
  let _instAlgF₀U : Algebra F₀ U := ι₀.toAlgebra
  have hβ_aeval : Polynomial.aeval β (minpoly F₀ pb.gen) = 0 := by
    have h1 := minpoly.algHom_eq M₀.val M₀.val.injective pb.gen
    have hgen : M₀.val pb.gen = γ₀ := by
      dsimp only [pb]
      rw [IntermediateField.adjoin.powerBasis_gen hγ_int]
      rfl
    rw [hgen] at h1
    rw [← h1, ← Polynomial.eval_map_algebraMap]
    exact hβ_eval
  let φ : M₀ →ₐ[F₀] U := pb.lift β hβ_aeval
  have hθ_intM : IsIntegral M₀ θ := Algebra.IsIntegral.isIntegral θ
  let Q₀ : M₀[X] := minpoly M₀ θ
  have hQ₀_mon : Q₀.Monic := minpoly.monic hθ_intM
  have hQ₀_pos : 0 < Q₀.natDegree := minpoly.natDegree_pos hθ_intM
  have _instFinM₀L₀ : FiniteDimensional M₀ L₀ := FiniteDimensional.right F₀ M₀ L₀
  have hQ₀_le : Q₀.natDegree ≤ Module.finrank M₀ L₀ := by
    rw [← IntermediateField.adjoin.finrank hθ_intM]
    exact LinearMap.finrank_le_finrank_of_injective (f := (M₀⟮θ⟯).val.toLinearMap)
      (M₀⟮θ⟯).val.injective
  have hM₀L₀_lt : Module.finrank M₀ L₀ < f₀.natDegree := by
    rw [hf₀_deg, ← Module.finrank_mul_finrank F₀ M₀ L₀]
    exact lt_mul_of_one_lt_left Module.finrank_pos hγ_gt1
  have hQ₀_dvd : Q₀ ∣ f₀.map (algebraMap F₀ M₀) := by
    refine minpoly.dvd M₀ θ ?_
    rw [Polynomial.aeval_map_algebraMap]
    exact hθ_aeval
  obtain ⟨R₀, hR₀_eq⟩ := hQ₀_dvd
  have hf_fac : f₀.map ι₀ = Q₀.map φ.toRingHom * R₀.map φ.toRingHom := by
    have hcomp : φ.toRingHom.comp (algebraMap F₀ M₀) = ι₀ := RingHom.ext φ.commutes
    rw [← hcomp, ← Polynomial.map_map, hR₀_eq, Polynomial.map_mul]
  have hQ_deg : (Q₀.map φ.toRingHom).natDegree = Q₀.natDegree := hQ₀_mon.natDegree_map _
  have hQ_ne0 : Q₀.map φ.toRingHom ≠ 0 := (hQ₀_mon.map _).ne_zero
  have hR_ne0 : R₀.map φ.toRingHom ≠ 0 :=
    fun h0 ↦ (hf₀_mon.map ι₀).ne_zero (by rw [hf_fac, h0, mul_zero])
  have hdeg_sum : Q₀.natDegree + (R₀.map φ.toRingHom).natDegree = f₀.natDegree := by
    have h1 := congrArg Polynomial.natDegree hf_fac
    rw [hf₀_mon.natDegree_map, Polynomial.natDegree_mul hQ_ne0 hR_ne0, hQ_deg] at h1
    exact h1.symm
  rcases hf_irr.isUnit_or_isUnit hf_fac with huQ | huR
  · have h0 := Polynomial.natDegree_eq_zero_of_isUnit huQ
    omega
  · have h0 := Polynomial.natDegree_eq_zero_of_isUnit huR
    have hlt : Q₀.natDegree < f₀.natDegree := lt_of_le_of_lt hQ₀_le hM₀L₀_lt
    omega

private theorem isAlgClosed_tameTiltUnion_of_isDefectless_tilt (p : ℕ) [hp : Fact p.Prime]
    (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharZero K] [IsPerfectoidField p K]
    (hdefTilt : (valuationSubring (Tilt p K)).IsDefectless) :
    IsAlgClosed (TameTiltUnion p K) := by
  apply IsAlgClosed.of_exists_root
  intro f hf_mon hf_irr
  by_cases hd_gt1 : 1 < f.natDegree
  · exfalso
    obtain ⟨E₀, _instFinE₀, _instPerfE₀, hE₀, f₀, hf₀_mon, hf₀_deg, hf₀_map⟩ :=
      exists_monic_lift_poly_tiltStage hf_mon
    have _instFinTiltE₀ : FiniteDimensional (Tilt p K) (Tilt p E₀) :=
      hE₀.tilt_finiteDimensional_and_finrank.1
    have hf₀_irr : Irreducible f₀ :=
      irreducible_of_irreducible_map (tiltStageToUnion hE₀).toRingHom hf₀_mon
        (hf₀_map.symm ▸ hf_irr)
    have _instFactIrr : Fact (Irreducible f₀) := ⟨hf₀_irr⟩
    let L₀ := AdjoinRoot f₀
    let pbL₀ := AdjoinRoot.powerBasis hf₀_irr.ne_zero
    have _instFinL₀ : FiniteDimensional (Tilt p E₀) L₀ := pbL₀.finite
    have hfinL₀ : Module.finrank (Tilt p E₀) L₀ = f₀.natDegree := by
      rw [pbL₀.finrank, AdjoinRoot.powerBasis_dim]
    have _instHensTiltK : HenselianLocalRing (valuationSubring (Tilt p K)) :=
      henselianLocalRing_valuationSubring (Tilt p K)
    let ATiltE₀ := valuationSubring (Tilt p E₀)
    have _instHensE₀ : HenselianLocalRing ATiltE₀ := henselianLocalRing_valuationSubring (Tilt p E₀)
    have _instCharResE₀ : CharP (ResidueField ATiltE₀) p := charP_residueField p (Tilt p E₀)
    have _instPerfResE₀ : PerfectField (ResidueField ATiltE₀) :=
      perfectField_residueField p (Tilt p E₀)
    have hdivE₀ : ATiltE₀.IsPDivisibleValueGroup p := by
      intro g
      obtain ⟨y, hy⟩ := ATiltE₀.valuation_surjective (g : ATiltE₀.ValueGroup)
      have hy0 : y ≠ 0 := by
        rintro rfl
        rw [map_zero] at hy
        exact Units.ne_zero g hy.symm
      obtain ⟨x, hx⟩ := surjective_frobenius (Tilt p E₀) p y
      have hx_pow : x ^ p = y := hx
      have hx0 : x ≠ 0 := by
        rintro rfl
        rw [zero_pow hp.out.ne_zero] at hx_pow
        exact hy0 hx_pow.symm
      refine ⟨Units.mk0 (ATiltE₀.valuation x) (ATiltE₀.valuation.ne_zero_iff.mpr hx0), Units.ext ?_⟩
      rw [Units.val_pow_eq_pow_val, Units.val_mk0, ← map_pow, hx_pow, hy]
    have hATiltE₀_eq : ATiltE₀ = (valuationSubring (Tilt p K)).algebraicExtension (Tilt p E₀) :=
      ((valuationSubring (Tilt p K)).eq_algebraicExtension_iff).mpr
        (Tilt.comap_valuationSubring_mapAlgebra p K E₀)
    have hdefE₀ : ATiltE₀.IsDefectless := by
      rw [hATiltE₀_eq]
      exact ValuationSubring.isDefectless_algebraicExtension hdefTilt
    have hdefL₀ : ValuationSubring.henselianDefect (ATiltE₀.comap_algebraicExtension (L := L₀)) =
        1 :=
      (ValuationSubring.isDefectless_iff_henselianDefect_eq_one ATiltE₀).mp hdefE₀ L₀
    have hgt1_L₀ : 1 < Module.finrank (Tilt p E₀) L₀ := by
      rw [hfinL₀, hf₀_deg]
      exact hd_gt1
    have hθ_aeval : Polynomial.aeval (AdjoinRoot.root f₀) f₀ = 0 := AdjoinRoot.eval₂_root f₀
    rcases exists_unramified_or_coprime_radical_subext p ATiltE₀ hdivE₀ hgt1_L₀ hdefL₀ with
        ⟨α₀, g, _, hg_mon, hg_gt1, hg_irr, hg_eval_α₀, hfin_α₀⟩ |
        ⟨π₀, m, b₀, _, hb₀_ne, hm_gt1, hm_cop, hπ₀_pow, hfin_π₀, _⟩
    · obtain ⟨β, hβ_eval⟩ := exists_root_in_tameTiltUnion_of_unramified hE₀ hg_mon hg_gt1 hg_irr
      have hg_sub_irr : Irreducible (g.map ATiltE₀.subtype) :=
        irreducible_map_subtype_of_irreducible_residue ATiltE₀ hg_mon hg_irr
      have hg_sub_aeval : Polynomial.aeval α₀ (g.map ATiltE₀.subtype) = 0 := by
        rw [← Polynomial.eval_map_algebraMap, Polynomial.map_map]
        exact hg_eval_α₀
      have hmin_α₀ : minpoly (Tilt p E₀) α₀ = g.map ATiltE₀.subtype :=
        (minpoly.eq_of_irreducible_of_monic hg_sub_irr hg_sub_aeval (hg_mon.map _)).symm
      rw [← hmin_α₀] at hβ_eval
      exact not_irreducible_of_subext_root (tiltStageToUnion hE₀).toRingHom hf₀_mon hfinL₀.symm
        hθ_aeval (hfin_α₀ ▸ hg_gt1) hβ_eval (hf₀_map.symm ▸ hf_irr)
    · have hub₀_ne : tiltStageToUnion hE₀ b₀ ≠ 0 :=
        fun h0 ↦ hb₀_ne ((tiltStageToUnion hE₀).injective (h0.trans (map_zero _).symm))
      obtain ⟨β, hβ_pow⟩ := exists_root_in_tameTiltUnion_of_coprime_pow p K hm_gt1 hm_cop hub₀_ne
      let P₀ : (Tilt p E₀)[X] := Polynomial.X ^ m - Polynomial.C b₀
      have hP₀_mon : P₀.Monic := Polynomial.monic_X_pow_sub_C b₀ (by omega)
      have hP₀_aeval : Polynomial.aeval π₀ P₀ = 0 := by
        dsimp only [P₀]
        rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hπ₀_pow, sub_self]
      have hmin_dvd : minpoly (Tilt p E₀) π₀ ∣ P₀ := minpoly.dvd (Tilt p E₀) π₀ hP₀_aeval
      obtain ⟨R, hR_eq⟩ := hmin_dvd
      have hπ₀_int : IsIntegral (Tilt p E₀) π₀ := ⟨P₀, hP₀_mon, hP₀_aeval⟩
      have hmin_deg : (minpoly (Tilt p E₀) π₀).natDegree = m := by
        rw [← IntermediateField.adjoin.finrank hπ₀_int]
        exact hfin_π₀
      have hP₀_map_eval : (P₀.map (tiltStageToUnion hE₀).toRingHom).eval β = 0 := by
        dsimp only [P₀]
        rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
          Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
        change β ^ m - tiltStageToUnion hE₀ b₀ = 0
        rw [hβ_pow, sub_self]
      have hβ_min_eval : ((minpoly (Tilt p E₀) π₀).map (tiltStageToUnion hE₀).toRingHom).eval β =
          0 := by
        have hR0 : R ≠ 0 := fun h0 ↦ hP₀_mon.ne_zero (by rw [hR_eq, h0, mul_zero])
        have hR_deg0 : R.natDegree = 0 := by
          have h1 := congrArg Polynomial.natDegree hR_eq
          dsimp only [P₀] at h1
          rw [Polynomial.natDegree_X_pow_sub_C (n := m) (a := b₀),
            Polynomial.natDegree_mul (minpoly.ne_zero hπ₀_int) hR0, hmin_deg] at h1
          omega
        have hR_one : R = 1 := by
          have hlc := congrArg Polynomial.leadingCoeff hR_eq
          rw [hP₀_mon.leadingCoeff, Polynomial.leadingCoeff_mul,
            (minpoly.monic hπ₀_int).leadingCoeff, one_mul, Polynomial.leadingCoeff, hR_deg0] at hlc
          rw [Polynomial.eq_C_of_natDegree_eq_zero hR_deg0, ← hlc, map_one]
        rw [hR_one, mul_one] at hR_eq
        rwa [hR_eq] at hP₀_map_eval
      exact not_irreducible_of_subext_root (tiltStageToUnion hE₀).toRingHom hf₀_mon hfinL₀.symm
        hθ_aeval (hfin_π₀ ▸ hm_gt1) hβ_min_eval (hf₀_map.symm ▸ hf_irr)
  · have hd_pos : 0 < f.natDegree := hf_irr.natDegree_pos
    have hd1 : f.natDegree = 1 := by omega
    exact Polynomial.exists_root_of_degree_eq_one
      ((Polynomial.degree_eq_iff_natDegree_eq hf_irr.ne_zero).mpr hd1)

namespace Tilt

/-- **Tilting preservation of defectlessness in characteristic zero**: if `K` is a
characteristic-zero perfectoid field at `p` whose valuation subring is defectless, then
`valuationSubring (Tilt p K)` is defectless. -/
theorem isDefectless_of_isDefectless_of_charZero (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharZero K] [IsPerfectoidField p K] (h : (valuationSubring K).IsDefectless) :
    (valuationSubring (Tilt p K)).IsDefectless := by
  have htop : TameUnion p K = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have _instFin : FiniteDimensional K
        (adjoinSubfield (⊥ : IntermediateField K (SpectralAlgClosure K)) x) := by
      have h0 : TameTower p K (⊥ : IntermediateField K (SpectralAlgClosure K)) := TameTower.bot
      have _instFinB : FiniteDimensional K (⊥ : IntermediateField K (SpectralAlgClosure K)) :=
        h0.finiteDimensional
      let _instNA : NormedAlgebra (⊥ : IntermediateField K (SpectralAlgClosure K))
          (adjoinSubfield (⊥ : IntermediateField K (SpectralAlgClosure K)) x) :=
        normedAlgebraOfLe (le_adjoinSubfield _ x)
      have _instST : IsScalarTower K (⊥ : IntermediateField K (SpectralAlgClosure K))
          (adjoinSubfield (⊥ : IntermediateField K (SpectralAlgClosure K)) x) :=
        IsScalarTower.of_algebraMap_eq fun _ ↦ Subtype.ext rfl
      have hx_int : IsIntegral (⊥ : IntermediateField K (SpectralAlgClosure K)) x :=
        IsIntegral.tower_top (Algebra.IsIntegral.isIntegral (R := K) x)
      have _instFinStep : FiniteDimensional (⊥ : IntermediateField K (SpectralAlgClosure K))
          (adjoinSubfield (⊥ : IntermediateField K (SpectralAlgClosure K)) x) := by
        let e : ((⊥ : IntermediateField K (SpectralAlgClosure K))⟮x⟯ :
            IntermediateField (⊥ : IntermediateField K (SpectralAlgClosure K))
              (SpectralAlgClosure K)) ≃ₗ[(⊥ : IntermediateField K (SpectralAlgClosure K))]
            adjoinSubfield (⊥ : IntermediateField K (SpectralAlgClosure K)) x :=
          { toFun := fun z ↦ ⟨z.1, z.2⟩
            invFun := fun z ↦ ⟨z.1, z.2⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun _ ↦ Subtype.ext rfl
            map_add' := fun _ _ ↦ Subtype.ext rfl
            map_smul' := fun _ _ ↦ Subtype.ext rfl }
        have _instFinAdj : FiniteDimensional (⊥ : IntermediateField K (SpectralAlgClosure K))
            ((⊥ : IntermediateField K (SpectralAlgClosure K))⟮x⟯ :
              IntermediateField (⊥ : IntermediateField K (SpectralAlgClosure K))
                (SpectralAlgClosure K)) :=
          IntermediateField.adjoin.finiteDimensional hx_int
        exact Module.Finite.equiv e
      exact FiniteDimensional.trans K (⊥ : IntermediateField K (SpectralAlgClosure K)) _
    have hE : TameTower p K (adjoinSubfield (⊥ : IntermediateField K (SpectralAlgClosure K)) x) :=
      TameTower.of_isDefectless h _
    exact le_tameUnion hE (mem_adjoinSubfield_self _ x)
  have _instAlgClUnion : IsAlgClosed (TameUnion p K) := by
    apply IsAlgClosed.of_exists_root
    intro P _ Pirr
    have hdeg : (P.map (TameUnion p K).val.toRingHom).degree ≠ 0 := by
      rw [Polynomial.degree_map_eq_of_injective (TameUnion p K).val.injective]
      exact degree_ne_of_natDegree_ne Pirr.natDegree_pos.ne'
    obtain ⟨x, hx_eval⟩ := IsAlgClosed.exists_root (P.map (TameUnion p K).val.toRingHom) hdeg
    have hx_mem : x ∈ TameUnion p K := htop.symm ▸ trivial
    refine ⟨⟨x, hx_mem⟩, Subtype.ext ?_⟩
    change (TameUnion p K).val.toRingHom (P.eval ⟨x, hx_mem⟩) = 0
    rw [← Polynomial.eval_map_apply (TameUnion p K).val.toRingHom]
    exact hx_eval
  have _instAlgClC : IsAlgClosed (TameCompletion p K) :=
    IsAlgClosed.of_denseRange (denseRange_tameUnion p K)
  have _instAlgClTiltC : IsAlgClosed (Tilt p (TameCompletion p K)) :=
    Tilt.isAlgClosed_of_isAlgClosed p (TameCompletion p K)
  have _instAlgClTiltUnion : IsAlgClosed (TameTiltUnion p K) :=
    isAlgClosed_of_denseRange_of_isAlgebraic (F := Tilt p K) (denseRange_tameTiltUnion p K)
  have _instHensTiltK : HenselianLocalRing (valuationSubring (Tilt p K)) :=
    henselianLocalRing_valuationSubring (Tilt p K)
  refine isDefectless_of_isAlgClosed_union (F := Tilt p K) (D := TameTiltUnion p K) fun y ↦ ?_
  obtain ⟨E, _instFinE, _instPerfE, hE, x, hx⟩ := mem_tameTiltUnion_iff.mp y.2
  obtain ⟨_instFinTilt, hfin_eq⟩ := hE.tilt_finiteDimensional_and_finrank
  have hdef_tilt :
      ValuationSubring.henselianDefect (Tilt.comap_valuationSubring_mapAlgebra p K E) = 1 :=
    (Tilt.finrank_and_henselianDefect_of_finrank_le p K E hE.henselianDefect_eq_one hfin_eq.le).2
  have hEq : (valuationSubring (Tilt p K)).algebraicExtension (Tilt p E) =
      valuationSubring (Tilt p E) :=
    (((valuationSubring (Tilt p K)).eq_algebraicExtension_iff).mpr
      (Tilt.comap_valuationSubring_mapAlgebra p K E)).symm
  refine ⟨Tilt p E, inferInstance, inferInstance, _instFinTilt, tiltStageToUnion hE,
    ⟨x, Subtype.ext hx⟩, ?_⟩
  rw [henselianDefect_congr_ext
    ((valuationSubring (Tilt p K)).comap_algebraicExtension (L := Tilt p E))
    (Tilt.comap_valuationSubring_mapAlgebra p K E) hEq]
  exact hdef_tilt

/-- **Untilting preservation of defectlessness in characteristic zero**: if `K` is a
characteristic-zero perfectoid field at `p` whose tilt `Tilt p K` has defectless valuation subring,
then `valuationSubring K` is defectless. -/
theorem isDefectless_of_isDefectless_tilt_of_charZero (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharZero K] [IsPerfectoidField p K] (h : (valuationSubring (Tilt p K)).IsDefectless) :
    (valuationSubring K).IsDefectless := by
  have _instAlgClTiltUnion : IsAlgClosed (TameTiltUnion p K) :=
    isAlgClosed_tameTiltUnion_of_isDefectless_tilt p K h
  have _instAlgClTiltC : IsAlgClosed (Tilt p (TameCompletion p K)) :=
    isAlgClosed_of_denseRange_of_perfectField (denseRange_tameTiltUnion p K)
  have _instAlgClC : IsAlgClosed (TameCompletion p K) :=
    Tilt.isAlgClosed_untilt_of_isAlgClosed p (TameCompletion p K)
  have _instAlgKU : Algebra.IsAlgebraic K (TameUnion p K) :=
    ⟨fun x ↦ by
      obtain ⟨q, hq0, hq_eval⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) x.1
      refine ⟨q, hq0, (TameUnion p K).val.injective ?_⟩
      change (TameUnion p K).val (Polynomial.aeval x q) = 0
      rw [← Polynomial.aeval_algHom_apply (TameUnion p K).val x q]
      exact hq_eval⟩
  have _instPerfU : PerfectField (TameUnion p K) := PerfectField.ofCharZero
  have _instAlgClUnion : IsAlgClosed (TameUnion p K) :=
    isAlgClosed_of_denseRange_of_isAlgebraic (F := K) (denseRange_tameUnion p K)
  have _instPerfK : PerfectField K := PerfectField.ofCharZero
  have _instHensK : HenselianLocalRing (valuationSubring K) := henselianLocalRing_valuationSubring K
  refine isDefectless_of_isAlgClosed_union (F := K) (D := TameUnion p K) fun y ↦ ?_
  obtain ⟨E, hE, hyE⟩ := mem_tameUnion_iff.mp y.2
  have _instFinE : FiniteDimensional K E := hE.finiteDimensional
  have hEq : (valuationSubring K).algebraicExtension E = valuationSubring E :=
    (valuationSubring_eq_algebraicExtension K E).symm
  refine ⟨E, inferInstance, inferInstance, _instFinE, IntermediateField.inclusion (le_tameUnion hE),
    ⟨⟨y.1, hyE⟩, rfl⟩, ?_⟩
  rw [henselianDefect_congr_ext ((valuationSubring K).comap_algebraicExtension (L := E))
    (valuationSubring_comap_algebraMap K E) hEq]
  exact hE.henselianDefect_eq_one

end Tilt

end BidirectionalTransfer

end PerfectoidField
