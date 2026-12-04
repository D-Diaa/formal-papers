module

public import PaperLib.FieldTheory.Galois.WittLifting
public import Mathlib.Algebra.DirectSum.Basic
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
public import TauCeti.RingTheory.Norm.Units
public import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
public import TauCeti.Topology.Algebra.Group.TopologicalAbelianization
public import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.MaximalProP

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Complex
import TauCeti.Algebra.Module.ZMod.Dual
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Character.Separation

/-!
# Purely Inseparable Galois Invariance, Restriction Indices, Witt Torsion-Freeness, & Norm Cokernels

This module develops four reusable foundational pillars on absolute Galois groups, topological
abelianizations, and field norms over arbitrary field extensions, building directly on
`TauCeti.AbsoluteGaloisGroup`, `TauCeti.absoluteGaloisGroupMap`, `TopologicalAbelianization`,
`TauCeti.maximalProPQuotient`, `TauCeti.Algebra.normUnits`, and
`PaperLib.FieldTheory.Galois.WittLifting`:

1. **Purely inseparable invariance & finite-degree restriction index (`absoluteGaloisGroupMap`)**:
   - Along any purely inseparable extension `L / F` and `F`-embedding of separable closures
     `τ : SeparableClosure F →ₐ[F] SeparableClosure L`, `TauCeti.absoluteGaloisGroupMap τ` is a
     bijective topological group isomorphism
     `TauCeti.absoluteGaloisGroupPurelyInseparableEquiv τ :
       TauCeti.AbsoluteGaloisGroup L ≃ₜ* TauCeti.AbsoluteGaloisGroup F`.
   - Along any finite extension `L / K` and `τ : SeparableClosure K →ₐ[K] SeparableClosure L`,
     the image of `TauCeti.absoluteGaloisGroupMap τ` is an open finite-index subgroup of
     `TauCeti.AbsoluteGaloisGroup K` of exact index `Field.finSepDegree K L` (hence equal to
     `Cardinal.toNat (Field.sepDegree K L)`, dividing `Module.finrank K L`, and
     `≤ Module.finrank K L`), and `SeparableClosure L` is finite-dimensional over
     `SeparableClosure K` along `τ` with degree bounded by `Field.finInsepDegree K L` (and by
     `Module.finrank K L`).
   - Functorial index divisibility for `TopologicalAbelianization.map`: for any continuous group
     homomorphism `f : G →ₜ* H`, the index of `(TopologicalAbelianization.map f f.continuous).range`
     divides `f.toMonoidHom.range.index`, preserving `Subgroup.FiniteIndex`; specializing to
     `TauCeti.absoluteGaloisGroupMap τ` yields finite-index restriction on
     `G_L^{\mathrm{ab}} → G_K^{\mathrm{ab}}` with index dividing `Field.finSepDegree K L`.

2. **Witt's `p`-primary torsion-freeness of `G_k^{\mathrm{ab}}` in characteristic `p`**:
   - For every field `k` of prime characteristic `p`,
     `TopologicalAbelianization (TauCeti.AbsoluteGaloisGroup k)` has trivial `p`-primary torsion
     (`CommGroup.primaryComponent ... p = ⊥`), equivalently every `p`-torsion class is trivial
     (`g ^ p = 1 → g = 1`) and the maximal pro-`p` abelian quotient
     `TauCeti.maximalProPQuotient p (TopologicalAbelianization (TauCeti.AbsoluteGaloisGroup k))` is
     torsion-free (`IsMulTorsionFree`), proved via character separation on `G_k^{\mathrm{ab}}(p)`
     and Witt's central Frattini lifting along `ℤ / p^{m+1}ℤ → ℤ / p^mℤ`.

3. **Purely inseparable field norms and injectivity**:
   - For any finite purely inseparable extension `L / K`,
     `algebraMap K L (Algebra.norm K y) = y ^ Module.finrank K L` for all `y : L`, whence both
     `Algebra.norm K : L →* K` and `TauCeti.Algebra.normUnits K : Lˣ →* Kˣ` are injective.

4. **Combined family norm subgroups and finite-exponent norm cokernels**:
   - For any family `(L i)_{i : ι}` of `K`-algebras, `Algebra.iSupNormUnitsRange K L : Subgroup Kˣ`
     and (for commutative `L i`)
     `Algebra.directSumNormUnitsHom K L : (⨁ i, Additive (L i)ˣ) →+ Additive Kˣ` package the
     combined unit-norm image, with `[L i₀ : K]`-power and `n!`-power annihilation bounds on the
     norm cokernel and uniform product-exponent annihilation across families with a finite
     exceptional locus.

## Main declarations

* `TauCeti.bijective_absoluteGaloisGroupMap_of_isPurelyInseparable`,
  `TauCeti.absoluteGaloisGroupPurelyInseparableEquiv`: purely inseparable topological isomorphism
  `G_L ≃ₜ* G_F` along `τ : SeparableClosure F →ₐ[F] SeparableClosure L`.
* `TauCeti.finiteDimensional_separableClosure_of_finiteDimensional`,
  `TauCeti.finrank_separableClosure_le_finInsepDegree`,
  `TauCeti.finrank_separableClosure_le_finrank`: finiteness and inseparable-degree bound for
  `SeparableClosure L / SeparableClosure K` along `τ`.
* `TauCeti.index_range_absoluteGaloisGroupMap`,
  `TauCeti.index_range_absoluteGaloisGroupMap_eq_toNat_sepDegree`,
  `TauCeti.isOpen_range_absoluteGaloisGroupMap`,
  `TauCeti.finiteIndex_range_absoluteGaloisGroupMap`: exact separable-degree index, openness, and
  finite index of `(TauCeti.absoluteGaloisGroupMap τ).toMonoidHom.range`.
* `TopologicalAbelianization.continuousMap`, `TopologicalAbelianization.index_range_map_dvd`,
  `TopologicalAbelianization.finiteIndex_range_map`,
  `TauCeti.finiteIndex_range_topologicalAbelianization_absoluteGaloisGroupMap`: index divisibility
  and finite index on topological abelianizations.
* `TauCeti.pow_prime_eq_one_imp_eq_one_topologicalAbelianization_absoluteGaloisGroup`,
  `TauCeti.primaryComponent_topologicalAbelianization_absoluteGaloisGroup_eq_bot`,
  `TauCeti.isMulTorsionFree_maximalProPQuotient_topologicalAbelianization_absoluteGaloisGroup`:
  Witt's `p`-primary torsion-freeness of `G_k^{\mathrm{ab}}` and torsion-freeness of
  `G_k^{\mathrm{ab}}(p)` in characteristic `p`.
* `IsPurelyInseparable.algebraMap_norm_eq_pow_finrank`, `IsPurelyInseparable.norm_injective`,
  `IsPurelyInseparable.normUnits_injective`: purely inseparable norm power formula and injectivity.
* `Algebra.iSupNormUnitsRange`, `Algebra.directSumNormUnitsHom`,
  `Algebra.pow_finrank_mem_iSupNormUnitsRange`, `Algebra.pow_factorial_mem_iSupNormUnitsRange`,
  `Algebra.pow_prod_finrank_mem_iSupNormUnitsRange_of_notMem_eq_top`: combined family norm subgroups
  and uniform finite-exponent norm cokernel bounds.
* `witness_restrictionIndex_positive`, `witness_not_injective_normUnits_real_complex`,
  `witness_not_charP_primaryComponent_real_ne_bot`: nontrivial positive & negative witnesses.
-/

@[expose] public section

open Function Subgroup IntermediateField Polynomial
open scoped DirectSum

/-! ### 1. Purely Inseparable Galois Invariance and Separable-Closure Degree Bounds -/

namespace TauCeti

section PurelyInseparableInvariance

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [IsPurelyInseparable F L]

/-- Over a purely inseparable extension `L / F`, `L` and the image of any `F`-embedding
`τ : SeparableClosure F →ₐ[F] SeparableClosure L` generate all of `SeparableClosure L`. -/
theorem adjoin_fieldRange_eq_top_of_isPurelyInseparable
    (τ : SeparableClosure F →ₐ[F] SeparableClosure L) :
    IntermediateField.adjoin L (τ.fieldRange : Set (SeparableClosure L)) = ⊤ := by
  let E : IntermediateField L (SeparableClosure L) :=
    IntermediateField.adjoin L (τ.fieldRange : Set (SeparableClosure L))
  have : Algebra.IsSeparable E (SeparableClosure L) :=
    Algebra.isSeparable_tower_top_of_isSeparable L E (SeparableClosure L)
  let τE : SeparableClosure F →+* E :=
    { toFun := fun x ↦ ⟨τ x, IntermediateField.subset_adjoin L _ ⟨x, rfl⟩⟩
      map_one' := Subtype.ext (map_one τ)
      map_mul' := fun x y ↦ Subtype.ext (map_mul τ x y)
      map_zero' := Subtype.ext (map_zero τ)
      map_add' := fun x y ↦ Subtype.ext (map_add τ x y) }
  let _ : Algebra (SeparableClosure F) (SeparableClosure L) := τ.toRingHom.toAlgebra
  let _ : Algebra (SeparableClosure F) E := τE.toAlgebra
  have : IsScalarTower (SeparableClosure F) E (SeparableClosure L) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower F (SeparableClosure F) (SeparableClosure L) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ by
      rw [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, τ.commutes,
        IsScalarTower.algebraMap_apply F L (SeparableClosure L)]
  have : Algebra.IsAlgebraic F (SeparableClosure L) := Algebra.IsAlgebraic.trans F L _
  have : Algebra.IsAlgebraic (SeparableClosure F) (SeparableClosure L) :=
    Algebra.IsAlgebraic.tower_top (K := F) (L := SeparableClosure F) (A := SeparableClosure L)
  have : IsPurelyInseparable (SeparableClosure F) (SeparableClosure L) :=
    Algebra.IsAlgebraic.isPurelyInseparable_of_isSepClosed
  have : IsPurelyInseparable E (SeparableClosure L) :=
    IsPurelyInseparable.tower_top (SeparableClosure F) E (SeparableClosure L)
  refine top_unique fun y _ ↦ ?_
  obtain ⟨z, rfl⟩ :=
    IsPurelyInseparable.surjective_algebraMap_of_isSeparable E (SeparableClosure L) y
  exact z.2

/-- **Purely inseparable invariance of the absolute Galois group**: if `L / F` is purely
inseparable, then `TauCeti.absoluteGaloisGroupMap τ : G_L →ₜ* G_F` is bijective for every
`F`-embedding `τ : SeparableClosure F →ₐ[F] SeparableClosure L`. -/
theorem bijective_absoluteGaloisGroupMap_of_isPurelyInseparable
    (τ : SeparableClosure F →ₐ[F] SeparableClosure L) :
    Bijective (absoluteGaloisGroupMap τ) := by
  refine ⟨?_, ?_⟩
  · change Injective (absoluteGaloisGroupMap τ).toMonoidHom
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro g hg
    have hg_one : absoluteGaloisGroupMap τ g = 1 := hg
    have hfix_range : (τ.fieldRange : Set (SeparableClosure L)) ⊆
        (IntermediateField.fixedField (Subgroup.zpowers g) : Set (SeparableClosure L)) := by
      rintro _ ⟨x, rfl⟩
      rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
      intro f hf
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hf
      have hstep : g (τ x) = τ x := by
        rw [← absoluteGaloisGroupMap_commutes τ g x, hg_one, AlgEquiv.one_apply]
      have hpow : ∀ k : ℕ, (g ^ k) (τ x) = τ x := fun k ↦ by
        induction k with
        | zero => rfl
        | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hstep]
      cases n with
      | ofNat k => exact hpow k
      | negSucc k =>
        exact (g ^ (k + 1)).injective (by simpa [zpow_negSucc] using (hpow (k + 1)).symm)
    have hadj : IntermediateField.adjoin L (τ.fieldRange : Set (SeparableClosure L)) ≤
        IntermediateField.fixedField (Subgroup.zpowers g) :=
      IntermediateField.adjoin_le_iff.mpr hfix_range
    rw [adjoin_fieldRange_eq_top_of_isPurelyInseparable τ, top_le_iff] at hadj
    apply AlgEquiv.ext
    intro y
    have hy : y ∈ IntermediateField.fixedField (Subgroup.zpowers g) := by
      rw [hadj]; exact IntermediateField.mem_top
    exact (IntermediateField.mem_fixedField_iff _ y).mp hy g (Subgroup.mem_zpowers g)
  · intro h
    have : IsScalarTower F (SeparableClosure L) (AlgebraicClosure L) :=
      IsScalarTower.of_algebraMap_eq fun c ↦ by
        rw [IsScalarTower.algebraMap_apply F L (AlgebraicClosure L),
          IsScalarTower.algebraMap_apply F L (SeparableClosure L)]
        rfl
    have : Algebra.IsAlgebraic F (AlgebraicClosure L) := Algebra.IsAlgebraic.trans F L _
    have : Normal F (AlgebraicClosure L) :=
      { isAlgebraic := Algebra.IsAlgebraic.isAlgebraic
        splits' := fun _ ↦ IsAlgClosed.splits _ }
    let ψ : SeparableClosure F →ₐ[F] AlgebraicClosure L :=
      (IsScalarTower.toAlgHom F (SeparableClosure L) (AlgebraicClosure L)).comp τ
    obtain ⟨gBar, hgBar⟩ := AlgHom.restrictNormalHom_surjective ψ h
    have hgBar_L : ∀ c : L, gBar (algebraMap L (AlgebraicClosure L) c) =
        algebraMap L (AlgebraicClosure L) c := by
      let f₁ : L →ₐ[F] AlgebraicClosure L :=
        gBar.toAlgHom.comp (IsScalarTower.toAlgHom F L (AlgebraicClosure L))
      let f₂ : L →ₐ[F] AlgebraicClosure L := IsScalarTower.toAlgHom F L (AlgebraicClosure L)
      have hf_eq : f₁ = f₂ := Subsingleton.elim f₁ f₂
      exact fun c ↦ AlgHom.congr_fun hf_eq c
    let gL : Gal(AlgebraicClosure L / L) := AlgEquiv.ofRingEquiv (f := gBar.toRingEquiv) hgBar_L
    let g : AbsoluteGaloisGroup L := absoluteGaloisGroupRestrictEquiv L gL
    refine ⟨g, (absoluteGaloisGroupMap_eq_iff τ).mpr fun x ↦ ?_⟩
    apply Subtype.ext
    calc
      ((g (τ x) : SeparableClosure L) : AlgebraicClosure L) = gL (τ x : AlgebraicClosure L) :=
        coe_absoluteGaloisGroupRestrictEquiv_apply L gL (τ x)
      _ = gBar (ψ x) := rfl
      _ = ψ (ψ.restrictNormalHom gBar x) := (ψ.restrictNormalHom_commutes gBar x).symm
      _ = ψ (h x) := by rw [hgBar]
      _ = (τ (h x) : AlgebraicClosure L) := rfl

/-- **Purely inseparable topological isomorphism of absolute Galois groups**: for a purely
inseparable field extension `L / F` and any `F`-embedding
`τ : SeparableClosure F →ₐ[F] SeparableClosure L`, restriction `TauCeti.absoluteGaloisGroupMap τ`
is a topological group isomorphism
`TauCeti.AbsoluteGaloisGroup L ≃ₜ* TauCeti.AbsoluteGaloisGroup F`. -/
noncomputable def absoluteGaloisGroupPurelyInseparableEquiv
    (τ : SeparableClosure F →ₐ[F] SeparableClosure L) :
    AbsoluteGaloisGroup L ≃ₜ* AbsoluteGaloisGroup F :=
  have _ : T2Space (AbsoluteGaloisGroup F) := krullTopology_t2
  { toMulEquiv := MulEquiv.ofBijective (absoluteGaloisGroupMap τ)
      (bijective_absoluteGaloisGroupMap_of_isPurelyInseparable τ)
    continuous_toFun := (absoluteGaloisGroupMap τ).continuous
    continuous_invFun := Continuous.continuous_symm_of_equiv_compact_to_t2
      (f := (MulEquiv.ofBijective (absoluteGaloisGroupMap τ)
        (bijective_absoluteGaloisGroupMap_of_isPurelyInseparable τ)).toEquiv)
      (absoluteGaloisGroupMap τ).continuous }

/-- Underlying evaluation of `TauCeti.absoluteGaloisGroupPurelyInseparableEquiv τ` as
`TauCeti.absoluteGaloisGroupMap τ`. -/
@[simp, grind =]
theorem absoluteGaloisGroupPurelyInseparableEquiv_apply
    (τ : SeparableClosure F →ₐ[F] SeparableClosure L) (g : AbsoluteGaloisGroup L) :
    absoluteGaloisGroupPurelyInseparableEquiv τ g = absoluteGaloisGroupMap τ g := rfl

/-- `TauCeti.absoluteGaloisGroupPurelyInseparableEquiv τ` commutes with `τ` on
`SeparableClosure F`. -/
theorem absoluteGaloisGroupPurelyInseparableEquiv_commutes
    (τ : SeparableClosure F →ₐ[F] SeparableClosure L) (g : AbsoluteGaloisGroup L)
    (x : SeparableClosure F) :
    τ (absoluteGaloisGroupPurelyInseparableEquiv τ g x) = g (τ x) :=
  absoluteGaloisGroupMap_commutes τ g x

end PurelyInseparableInvariance

/-! ### 2. Finite Extensions: Separable-Closure Degree and Restriction Subgroup Index -/

section FiniteExtensionRestrictionIndex

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Equipping `SeparableClosure L` with a `SeparableClosure K`-algebra structure along any
`K`-embedding `τ : SeparableClosure K →ₐ[K] SeparableClosure L`, if `L / K` is algebraic then
`SeparableClosure L / SeparableClosure K` is purely inseparable. -/
theorem isPurelyInseparable_separableClosure_of_isAlgebraic [Algebra.IsAlgebraic K L]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    let _ : Algebra (SeparableClosure K) (SeparableClosure L) := τ.toRingHom.toAlgebra
    IsPurelyInseparable (SeparableClosure K) (SeparableClosure L) := by
  let _ : Algebra (SeparableClosure K) (SeparableClosure L) := τ.toRingHom.toAlgebra
  have : IsScalarTower K (SeparableClosure K) (SeparableClosure L) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ by
      rw [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, τ.commutes,
        IsScalarTower.algebraMap_apply K L (SeparableClosure L)]
  have : Algebra.IsAlgebraic K (SeparableClosure L) := Algebra.IsAlgebraic.trans K L _
  have : Algebra.IsAlgebraic (SeparableClosure K) (SeparableClosure L) :=
    Algebra.IsAlgebraic.tower_top (K := K) (L := SeparableClosure K) (A := SeparableClosure L)
  exact Algebra.IsAlgebraic.isPurelyInseparable_of_isSepClosed

/-- Cardinal rank bound `[L^{\mathrm{sep}} : K^{\mathrm{sep}}] ≤ [L : separableClosure K L]` along
any `K`-embedding `τ : SeparableClosure K →ₐ[K] SeparableClosure L` for an algebraic extension
`L / K`. -/
private theorem rank_separableClosure_le_rank_separableClosure_top [Algebra.IsAlgebraic K L]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    let _ : Algebra (SeparableClosure K) (SeparableClosure L) := τ.toRingHom.toAlgebra
    Module.rank (SeparableClosure K) (SeparableClosure L) ≤
      Module.rank (separableClosure K L) L := by
  let _ : Algebra (SeparableClosure K) (SeparableClosure L) := τ.toRingHom.toAlgebra
  set F := separableClosure K L
  let ιFL : F →ₐ[K] SeparableClosure L :=
    (IsScalarTower.toAlgHom K L (SeparableClosure L)).comp F.val
  have htower_KL : IsScalarTower K (SeparableClosure K) (SeparableClosure L) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ by
      rw [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, τ.commutes,
        IsScalarTower.algebraMap_apply K L (SeparableClosure L)]
  have hpure : IsPurelyInseparable (SeparableClosure K) (SeparableClosure L) :=
    isPurelyInseparable_separableClosure_of_isAlgebraic τ
  have hsub : ιFL.fieldRange ≤ τ.fieldRange := by
    rintro _ ⟨x, rfl⟩
    have hx_sep : IsSeparable K (ιFL x) :=
      (Algebra.IsSeparable.isSeparable K x).map ιFL ιFL.injective
    have hx_sep' : IsSeparable (SeparableClosure K) (ιFL x) :=
      IsSeparable.tower_top (SeparableClosure K) hx_sep
    obtain ⟨y, hy⟩ := IsPurelyInseparable.inseparable (SeparableClosure K) (ιFL x) hx_sep'
    exact ⟨y, hy⟩
  obtain ⟨τF⟩ : Nonempty (SeparableClosure F →ₐ[F] SeparableClosure L) := ⟨IsSepClosed.lift⟩
  let E : IntermediateField F (SeparableClosure L) :=
    { __ := τ.fieldRange.toSubfield
      algebraMap_mem' := fun x ↦ hsub ⟨x, rfl⟩ }
  let L_sub : IntermediateField F (SeparableClosure L) :=
    (⊥ : IntermediateField L (SeparableClosure L)).restrictScalars F
  have htower_KFL : IsScalarTower K F (SeparableClosure L) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ by
      rw [IsScalarTower.algebraMap_apply K L (SeparableClosure L),
        IsScalarTower.algebraMap_apply F L (SeparableClosure L)]
      rfl
  have hτF_sub : (τF.fieldRange : Set (SeparableClosure L)) ⊆ (E : Set (SeparableClosure L)) := by
    rintro _ ⟨z, rfl⟩
    have hz_K : IsSeparable K (τF z) :=
      IsSeparable.of_algebra_isSeparable_of_isSeparable K
        ((Algebra.IsSeparable.isSeparable F z).map τF τF.injective)
    have hz_sep' : IsSeparable (SeparableClosure K) (τF z) :=
      IsSeparable.tower_top (SeparableClosure K) hz_K
    obtain ⟨y, hy⟩ := IsPurelyInseparable.inseparable (SeparableClosure K) (τF z) hz_sep'
    exact ⟨y, hy⟩
  have hadj_E : IntermediateField.adjoin E (L_sub : Set (SeparableClosure L)) = ⊤ := by
    refine top_unique fun w _ ↦ ?_
    have hadj_top := adjoin_fieldRange_eq_top_of_isPurelyInseparable τF
    have hw_top : w ∈ IntermediateField.adjoin L (τF.fieldRange : Set (SeparableClosure L)) :=
      hadj_top.symm ▸ IntermediateField.mem_top
    have hle : (IntermediateField.adjoin L (τF.fieldRange : Set (SeparableClosure L))).toSubfield ≤
        (IntermediateField.adjoin E (L_sub : Set (SeparableClosure L))).toSubfield := by
      rw [IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
      · rintro _ ⟨c, rfl⟩
        exact IntermediateField.subset_adjoin E (L_sub : Set (SeparableClosure L)) ⟨c, rfl⟩
      · intro u hu
        exact (IntermediateField.adjoin E _).algebraMap_mem ⟨u, hτF_sub hu⟩
    exact hle hw_top
  let eFL : L_sub ≃ₐ[F] L := (IntermediateField.botEquiv L (SeparableClosure L)).restrictScalars F
  have : Algebra.IsAlgebraic F L := Algebra.IsAlgebraic.tower_top (K := K) (L := F) (A := L)
  have halg_Lsub : Algebra.IsAlgebraic F L_sub := eFL.isAlgebraic_iff.mpr inferInstance
  have hrank_E : Module.rank E (SeparableClosure L) ≤ Module.rank F L := by
    have hrank := IntermediateField.adjoin_rank_le_of_isAlgebraic E L_sub (Or.inr halg_Lsub)
    rw [hadj_E, IntermediateField.rank_top', eFL.toLinearEquiv.rank_eq] at hrank
    exact hrank
  let eKE : SeparableClosure K ≃+* E := τ.equivFieldRange.toRingEquiv
  have hrank_eq : Module.rank (SeparableClosure K) (SeparableClosure L) =
      Module.rank E (SeparableClosure L) :=
    Algebra.rank_eq_of_equiv_equiv eKE (RingEquiv.refl (SeparableClosure L)) (by ext; rfl)
  exact hrank_eq.trans_le hrank_E

/-- **Finite-dimensionality of separable closures along a finite extension**: for any finite
extension `L / K` and `K`-embedding `τ : SeparableClosure K →ₐ[K] SeparableClosure L`,
`SeparableClosure L` is finite-dimensional over `SeparableClosure K` (equipped with
`τ.toRingHom.toAlgebra`). -/
theorem finiteDimensional_separableClosure_of_finiteDimensional [FiniteDimensional K L]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    let _ : Algebra (SeparableClosure K) (SeparableClosure L) := τ.toRingHom.toAlgebra
    FiniteDimensional (SeparableClosure K) (SeparableClosure L) := by
  let _ : Algebra (SeparableClosure K) (SeparableClosure L) := τ.toRingHom.toAlgebra
  have : FiniteDimensional (separableClosure K L) L :=
    Module.Finite.of_restrictScalars_finite K (separableClosure K L) L
  have hlt : Module.rank (SeparableClosure K) (SeparableClosure L) < Cardinal.aleph0 :=
    (rank_separableClosure_le_rank_separableClosure_top τ).trans_lt
      (Module.rank_lt_aleph0 (separableClosure K L) L)
  exact Module.rank_lt_aleph0_iff.mp hlt

/-- **Inseparable-degree bound on separable closures**: for any finite extension `L / K` and
`K`-embedding `τ : SeparableClosure K →ₐ[K] SeparableClosure L`,
`Module.finrank (SeparableClosure K) (SeparableClosure L) ≤ Field.finInsepDegree K L`
(where `SeparableClosure L` carries `τ.toRingHom.toAlgebra`). -/
theorem finrank_separableClosure_le_finInsepDegree [FiniteDimensional K L]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    let _ : Algebra (SeparableClosure K) (SeparableClosure L) := τ.toRingHom.toAlgebra
    Module.finrank (SeparableClosure K) (SeparableClosure L) ≤ Field.finInsepDegree K L := by
  let _ : Algebra (SeparableClosure K) (SeparableClosure L) := τ.toRingHom.toAlgebra
  have : FiniteDimensional (separableClosure K L) L :=
    Module.Finite.of_restrictScalars_finite K (separableClosure K L) L
  exact Cardinal.toNat_le_toNat (rank_separableClosure_le_rank_separableClosure_top τ)
    (Module.rank_lt_aleph0 (separableClosure K L) L)

/-- **Degree bound `[L^{\mathrm{sep}} : K^{\mathrm{sep}}] ≤ [L : K]`**: for any finite extension
`L / K` and `K`-embedding `τ : SeparableClosure K →ₐ[K] SeparableClosure L`,
`Module.finrank (SeparableClosure K) (SeparableClosure L) ≤ Module.finrank K L` (where
`SeparableClosure L` carries `τ.toRingHom.toAlgebra`). -/
theorem finrank_separableClosure_le_finrank [FiniteDimensional K L]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    let _ : Algebra (SeparableClosure K) (SeparableClosure L) := τ.toRingHom.toAlgebra
    Module.finrank (SeparableClosure K) (SeparableClosure L) ≤ Module.finrank K L := by
  let _ : Algebra (SeparableClosure K) (SeparableClosure L) := τ.toRingHom.toAlgebra
  refine (finrank_separableClosure_le_finInsepDegree τ).trans ?_
  have hmul := Field.finSepDegree_mul_finInsepDegree K L
  exact Nat.le_of_dvd Module.finrank_pos ⟨Field.finSepDegree K L, by rw [mul_comm, hmul]⟩

/-- **Exact separable-degree index formula for Galois restriction**: for any finite field extension
`L / K` and `K`-embedding `τ : SeparableClosure K →ₐ[K] SeparableClosure L`, the image of
`TauCeti.absoluteGaloisGroupMap τ : AbsoluteGaloisGroup L →ₜ* AbsoluteGaloisGroup K` has index
equal to `Field.finSepDegree K L`. -/
theorem index_range_absoluteGaloisGroupMap [FiniteDimensional K L]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    (absoluteGaloisGroupMap τ).toMonoidHom.range.index = Field.finSepDegree K L := by
  set F := separableClosure K L
  have : FiniteDimensional K F := inferInstance
  let σF : F →ₐ[K] SeparableClosure K := IsSepClosed.lift
  let τF : SeparableClosure F →ₐ[F] SeparableClosure L := IsSepClosed.lift
  let τ₀ : SeparableClosure K →ₐ[K] SeparableClosure L :=
    compSeparableClosure (separableClosureAlgEquiv K F σF).toAlgHom τF
  obtain ⟨h, rfl⟩ := τ₀.exists_comp_eq_of_normal τ
  have hconj_range : (absoluteGaloisGroupMap (τ₀.comp h.toAlgHom)).toMonoidHom.range =
      (absoluteGaloisGroupMap τ₀).toMonoidHom.range.map (MulAut.conj h⁻¹).toMonoidHom := by
    ext x
    constructor
    · rintro ⟨g, rfl⟩
      have hc : (absoluteGaloisGroupMap (τ₀.comp h.toAlgHom)).toMonoidHom g =
          h⁻¹ * absoluteGaloisGroupMap τ₀ g * h :=
        absoluteGaloisGroupMap_comp τ₀ h g
      rw [hc]
      exact ⟨absoluteGaloisGroupMap τ₀ g, ⟨g, rfl⟩, by simp [mul_assoc]⟩
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      refine ⟨g, ?_⟩
      have hc : (absoluteGaloisGroupMap (τ₀.comp h.toAlgHom)).toMonoidHom g =
          h⁻¹ * (absoluteGaloisGroupMap τ₀).toMonoidHom g * h :=
        absoluteGaloisGroupMap_comp τ₀ h g
      simpa [MulAut.conj_apply, mul_assoc] using hc
  have hidx_conj : (absoluteGaloisGroupMap (τ₀.comp h.toAlgHom)).toMonoidHom.range.index =
      (absoluteGaloisGroupMap τ₀).toMonoidHom.range.index := by
    rw [hconj_range]
    exact Subgroup.index_map_equiv _ (MulAut.conj h⁻¹)
  have hrange_τ₀ : (absoluteGaloisGroupMap τ₀).toMonoidHom.range =
      (galoisSubgroup K F σF).toSubgroup := by
    ext x
    refine ⟨?_, ?_⟩
    · rintro ⟨g, rfl⟩
      have hcomp : (absoluteGaloisGroupMap τ₀).toMonoidHom g =
          absoluteGaloisGroupMap (separableClosureAlgEquiv K F σF).toAlgHom
            (absoluteGaloisGroupMap τF g) :=
        absoluteGaloisGroupMap_compSeparableClosure
          (separableClosureAlgEquiv K F σF).toAlgHom τF g
      rw [hcomp]
      have hmap := DFunLike.congr_fun
        (absoluteGaloisGroupMap_separableClosureAlgEquiv K F σF)
        (absoluteGaloisGroupMap τF g)
      rw [hmap, galoisSubgroup_toSubgroup]
      exact (absoluteGaloisGroupEquivFixingSubgroup K F σF (absoluteGaloisGroupMap τF g)).2
    · intro hx
      have hx' : x ∈ σF.fieldRange.fixingSubgroup := by
        rwa [← galoisSubgroup_toSubgroup K F σF]
      obtain ⟨gL, hgL⟩ := (bijective_absoluteGaloisGroupMap_of_isPurelyInseparable τF).2
        ((absoluteGaloisGroupEquivFixingSubgroup K F σF).symm ⟨x, hx'⟩)
      refine ⟨gL, ?_⟩
      have hcomp : (absoluteGaloisGroupMap τ₀).toMonoidHom gL =
          absoluteGaloisGroupMap (separableClosureAlgEquiv K F σF).toAlgHom
            (absoluteGaloisGroupMap τF gL) :=
        absoluteGaloisGroupMap_compSeparableClosure
          (separableClosureAlgEquiv K F σF).toAlgHom τF gL
      rw [hcomp, hgL]
      have hmap := DFunLike.congr_fun
        (absoluteGaloisGroupMap_separableClosureAlgEquiv K F σF)
        ((absoluteGaloisGroupEquivFixingSubgroup K F σF).symm ⟨x, hx'⟩)
      rw [hmap]
      exact congr_arg Subtype.val
        ((absoluteGaloisGroupEquivFixingSubgroup K F σF).apply_symm_apply ⟨x, hx'⟩)
  rw [hidx_conj, hrange_τ₀, galoisSubgroup_index]
  have hsep_F := Field.finSepDegree_eq_finrank_of_isSeparable K F
  have hmul := Field.finSepDegree_mul_finSepDegree_of_isAlgebraic K F L
  rw [IsPurelyInseparable.finSepDegree_eq_one F L, mul_one] at hmul
  exact hsep_F.symm.trans hmul

/-- Cardinal-form reading of `TauCeti.index_range_absoluteGaloisGroupMap`: the index equals
`Cardinal.toNat (Field.sepDegree K L)`. -/
theorem index_range_absoluteGaloisGroupMap_eq_toNat_sepDegree [FiniteDimensional K L]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    (absoluteGaloisGroupMap τ).toMonoidHom.range.index =
      Cardinal.toNat (Field.sepDegree K L) := by
  rw [index_range_absoluteGaloisGroupMap, Field.finSepDegree_eq]

/-- The index of `(TauCeti.absoluteGaloisGroupMap τ).toMonoidHom.range` divides `[L : K]`. -/
theorem index_range_absoluteGaloisGroupMap_dvd_finrank [FiniteDimensional K L]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    (absoluteGaloisGroupMap τ).toMonoidHom.range.index ∣ Module.finrank K L := by
  rw [index_range_absoluteGaloisGroupMap]
  exact Field.finSepDegree_dvd_finrank K L

/-- The index of `(TauCeti.absoluteGaloisGroupMap τ).toMonoidHom.range` is at most `[L : K]`. -/
theorem index_range_absoluteGaloisGroupMap_le_finrank [FiniteDimensional K L]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    (absoluteGaloisGroupMap τ).toMonoidHom.range.index ≤ Module.finrank K L := by
  rw [index_range_absoluteGaloisGroupMap]
  exact Field.finSepDegree_le_finrank K L

/-- **Finite-index theorem for absolute Galois restriction**: for any finite extension `L / K` and
`K`-embedding `τ : SeparableClosure K →ₐ[K] SeparableClosure L`, the image of
`TauCeti.absoluteGaloisGroupMap τ` has finite index in `TauCeti.AbsoluteGaloisGroup K`. -/
instance finiteIndex_range_absoluteGaloisGroupMap [FiniteDimensional K L]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    (absoluteGaloisGroupMap τ).toMonoidHom.range.FiniteIndex :=
  ⟨by
    rw [index_range_absoluteGaloisGroupMap]
    exact NeZero.ne (Field.finSepDegree K L)⟩

/-- For any finite extension `L / K` and `τ : SeparableClosure K →ₐ[K] SeparableClosure L`, the
image of `TauCeti.absoluteGaloisGroupMap τ` is an open subgroup of
`TauCeti.AbsoluteGaloisGroup K`. -/
theorem isOpen_range_absoluteGaloisGroupMap [FiniteDimensional K L]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    IsOpen (((absoluteGaloisGroupMap τ).toMonoidHom.range :
      Subgroup (AbsoluteGaloisGroup K)) : Set (AbsoluteGaloisGroup K)) := by
  have : T2Space (AbsoluteGaloisGroup K) := krullTopology_t2
  have hclosed : IsClosed (((absoluteGaloisGroupMap τ).toMonoidHom.range :
      Subgroup (AbsoluteGaloisGroup K)) : Set (AbsoluteGaloisGroup K)) :=
    (isCompact_range (absoluteGaloisGroupMap τ).continuous).isClosed
  exact (absoluteGaloisGroupMap τ).toMonoidHom.range.isOpen_of_isClosed_of_finiteIndex hclosed

end FiniteExtensionRestrictionIndex

end TauCeti

/-! ### 3. Functorial Finite-Index Bounds on `TopologicalAbelianization` -/

namespace TopologicalAbelianization

section ContinuousMapFiniteIndex

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- Bundled `ContinuousMonoidHom` version of `TopologicalAbelianization.map` along `f : G →ₜ* H`. -/
def continuousMap (f : G →ₜ* H) :
    TopologicalAbelianization G →ₜ* TopologicalAbelianization H where
  toMonoidHom := TopologicalAbelianization.map f.toMonoidHom f.continuous
  continuous_toFun := TopologicalAbelianization.continuous_map f.toMonoidHom f.continuous

/-- Evaluation of `TopologicalAbelianization.continuousMap f` on the class of `x : G`. -/
@[simp, grind =]
theorem continuousMap_mk (f : G →ₜ* H) (x : G) :
    continuousMap f (x : TopologicalAbelianization G) = (f x : TopologicalAbelianization H) :=
  TopologicalAbelianization.map_mk f.toMonoidHom f.continuous x

/-- Underlying `MonoidHom` of `TopologicalAbelianization.continuousMap f`. -/
@[simp, grind =]
theorem coe_continuousMap (f : G →ₜ* H) :
    (continuousMap f : TopologicalAbelianization G →* TopologicalAbelianization H) =
      TopologicalAbelianization.map f.toMonoidHom f.continuous := rfl

/-- The range of `TopologicalAbelianization.map f hf` is the image of `f.range` under the canonical
quotient map `H →* TopologicalAbelianization H`. -/
theorem range_map_eq_map_mk (f : G →* H) (hf : Continuous f) :
    (TopologicalAbelianization.map f hf).range =
      f.range.map (QuotientGroup.mk' (commutator H).topologicalClosure) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    induction x using QuotientGroup.induction_on with
    | H g => exact ⟨f g, ⟨g, rfl⟩, (TopologicalAbelianization.map_mk f hf g).symm⟩
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨(g : TopologicalAbelianization G), TopologicalAbelianization.map_mk f hf g⟩

/-- For any continuous group homomorphism `f : G →* H`, the index of
`(TopologicalAbelianization.map f hf).range` divides `f.range.index`. -/
theorem index_range_map_dvd (f : G →* H) (hf : Continuous f) :
    (TopologicalAbelianization.map f hf).range.index ∣ f.range.index := by
  rw [range_map_eq_map_mk f hf]
  exact f.range.index_map_dvd (QuotientGroup.mk'_surjective (commutator H).topologicalClosure)

/-- If `f.range` has finite index in `H`, then `(TopologicalAbelianization.map f hf).range` has
finite index in `TopologicalAbelianization H`. -/
theorem finiteIndex_range_map (f : G →* H) (hf : Continuous f) [f.range.FiniteIndex] :
    (TopologicalAbelianization.map f hf).range.FiniteIndex :=
  ⟨ne_zero_of_dvd_ne_zero Subgroup.FiniteIndex.index_ne_zero (index_range_map_dvd f hf)⟩

/-- Under `[f.range.FiniteIndex]`, the abelianized range index is at most `f.range.index`. -/
theorem index_range_map_le (f : G →* H) (hf : Continuous f) [f.range.FiniteIndex] :
    (TopologicalAbelianization.map f hf).range.index ≤ f.range.index :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)
    (index_range_map_dvd f hf)

/-- Instance form of `TopologicalAbelianization.finiteIndex_range_map` for bundled `f : G →ₜ* H`. -/
instance instFiniteIndexRangeContinuousMap (f : G →ₜ* H) [f.toMonoidHom.range.FiniteIndex] :
    (continuousMap f).toMonoidHom.range.FiniteIndex :=
  finiteIndex_range_map f.toMonoidHom f.continuous

end ContinuousMapFiniteIndex

end TopologicalAbelianization

namespace TauCeti

section AbelianizedGaloisRestriction

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- **Abelianized Galois restriction index divisibility**: for any finite extension `L / K` and
`K`-embedding `τ : SeparableClosure K →ₐ[K] SeparableClosure L`, the image of the abelianized
restriction map `G_L^{\mathrm{ab}} → G_K^{\mathrm{ab}}` has index dividing
`Field.finSepDegree K L`. -/
theorem index_range_topologicalAbelianization_absoluteGaloisGroupMap_dvd_finSepDegree
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    (_root_.TopologicalAbelianization.map (absoluteGaloisGroupMap τ).toMonoidHom
      (absoluteGaloisGroupMap τ).continuous).range.index ∣ Field.finSepDegree K L := by
  rw [← index_range_absoluteGaloisGroupMap τ]
  exact _root_.TopologicalAbelianization.index_range_map_dvd _ _

/-- The index of the image of `G_L^{\mathrm{ab}} → G_K^{\mathrm{ab}}` divides
`Module.finrank K L`. -/
theorem index_range_topologicalAbelianization_absoluteGaloisGroupMap_dvd_finrank
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    (_root_.TopologicalAbelianization.map (absoluteGaloisGroupMap τ).toMonoidHom
      (absoluteGaloisGroupMap τ).continuous).range.index ∣ Module.finrank K L :=
  (index_range_topologicalAbelianization_absoluteGaloisGroupMap_dvd_finSepDegree τ).trans
    (Field.finSepDegree_dvd_finrank K L)

/-- The index of the image of `G_L^{\mathrm{ab}} → G_K^{\mathrm{ab}}` is at most
`Module.finrank K L`. -/
theorem index_range_topologicalAbelianization_absoluteGaloisGroupMap_le_finrank
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    (_root_.TopologicalAbelianization.map (absoluteGaloisGroupMap τ).toMonoidHom
      (absoluteGaloisGroupMap τ).continuous).range.index ≤ Module.finrank K L :=
  Nat.le_of_dvd Module.finrank_pos
    (index_range_topologicalAbelianization_absoluteGaloisGroupMap_dvd_finrank τ)

/-- **Finite-index theorem for abelianized absolute Galois restriction**: for any finite extension
`L / K` and `K`-embedding `τ : SeparableClosure K →ₐ[K] SeparableClosure L`, the image of the
abelianized restriction map `G_L^{\mathrm{ab}} → G_K^{\mathrm{ab}}` has finite index. -/
instance finiteIndex_range_topologicalAbelianization_absoluteGaloisGroupMap
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    (_root_.TopologicalAbelianization.map (absoluteGaloisGroupMap τ).toMonoidHom
      (absoluteGaloisGroupMap τ).continuous).range.FiniteIndex :=
  _root_.TopologicalAbelianization.finiteIndex_range_map _ _

end AbelianizedGaloisRestriction

/-! ### 4. Witt's Theorem: `p`-Primary Torsion-Freeness of `G_k^{\mathrm{ab}}` in Char `p` -/

section WittAbelianTorsionFree

/-- Reduction mod `p ^ m` from `ZMod (p ^ (m + 1))` to `ZMod (p ^ m)` (`1 ≤ m`) is a Frattini
extension of `p`-groups (viewed multiplicatively) whose kernel has prime order `p`. -/
private lemma isFrattiniExtension_castHom_zmod_pow {p : ℕ} [Fact p.Prime] {m : ℕ} (hm : 1 ≤ m) :
    let q : Multiplicative (ZMod (p ^ (m + 1))) →* Multiplicative (ZMod (p ^ m)) :=
      AddMonoidHom.toMultiplicative
        (ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)))
    q.IsFrattiniExtension ∧ Nat.card q.ker = p := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero (m + 1) hp.ne_zero⟩
  let fRing : ZMod (p ^ (m + 1)) →+* ZMod (p ^ m) :=
    ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))
  let q : Multiplicative (ZMod (p ^ (m + 1))) →* Multiplicative (ZMod (p ^ m)) :=
    AddMonoidHom.toMultiplicative fRing.toAddMonoidHom
  have hsurj : Surjective q := fun y ↦
    ⟨Multiplicative.ofAdd (y.toAdd.val : ZMod (p ^ (m + 1))),
      Multiplicative.toAdd.injective (by simp [q, fRing])⟩
  have hP : IsPGroup p (Multiplicative (ZMod (p ^ (m + 1)))) :=
    (ZModModule.isPGroup_multiplicative (n := p ^ (m + 1)) (G := ZMod (p ^ (m + 1)))).of_pow
  have hker_card : Nat.card q.ker = p := by
    have hidx : q.ker.index = p ^ m := by
      rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj,
        Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_congr Multiplicative.toAdd,
        Nat.card_zmod]
    have hcard_Z : Nat.card (Multiplicative (ZMod (p ^ (m + 1)))) = p * p ^ m := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, pow_succ']
    have hmul : Nat.card q.ker * p ^ m = p * p ^ m := by
      calc Nat.card q.ker * p ^ m = Nat.card q.ker * q.ker.index := by rw [hidx]
        _ = Nat.card (Multiplicative (ZMod (p ^ (m + 1)))) := Subgroup.card_mul_index q.ker
        _ = p * p ^ m := hcard_Z
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos m) hmul
  refine ⟨⟨hsurj, ?_⟩, hker_card⟩
  rw [← hP.pCommutatorPower_eq_frattini]
  intro x hx
  have hx0 : fRing x.toAdd = 0 := congr_arg Multiplicative.toAdd (MonoidHom.mem_ker.mp hx)
  have hdvd : p ^ m ∣ x.toAdd.val := by
    have hval : x.toAdd = ((x.toAdd.val : ℕ) : ZMod (p ^ (m + 1))) :=
      (ZMod.natCast_zmod_val x.toAdd).symm
    have hcast : ((x.toAdd.val : ℕ) : ZMod (p ^ m)) = 0 := by
      calc ((x.toAdd.val : ℕ) : ZMod (p ^ m)) =
            fRing ((x.toAdd.val : ℕ) : ZMod (p ^ (m + 1))) :=
          (map_natCast fRing x.toAdd.val).symm
        _ = fRing x.toAdd := by rw [← hval]
        _ = 0 := hx0
    exact (ZMod.natCast_eq_zero_iff x.toAdd.val (p ^ m)).mp hcast
  obtain ⟨c, hc⟩ := hdvd
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hx_pow : x = (Multiplicative.ofAdd ((p ^ m' * c : ℕ) : ZMod (p ^ (m' + 1 + 1)))) ^ p := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, ← Nat.cast_mul]
    have hmul_eq : p * (p ^ m' * c) = x.toAdd.val := by
      calc p * (p ^ m' * c) = p ^ (m' + 1) * c := by ring
        _ = x.toAdd.val := hc.symm
    rw [hmul_eq, ZMod.natCast_zmod_val]
  rw [hx_pow]
  exact Subgroup.pow_mem_pCommutatorPower p _

/-- Every continuous surjective character `AbsoluteGaloisGroup k →* Multiplicative (ZMod (p ^ m))`
(`1 ≤ m`) in prime characteristic `p` lifts along `ZMod (p ^ (m + 1)) → ZMod (p ^ m)` to a
continuous character `AbsoluteGaloisGroup k →* Multiplicative (ZMod (p ^ (m + 1)))`. -/
private lemma exists_continuous_zmod_pow_succ_lift_of_surjective {p : ℕ} [Fact p.Prime]
    {k : Type*} [Field k] [CharP k p] {m : ℕ} (hm : 1 ≤ m)
    (ψ : AbsoluteGaloisGroup k →* Multiplicative (ZMod (p ^ m)))
    (hψ_cont : Continuous ψ) (hψ_surj : Surjective ψ) :
    ∃ ψ' : AbsoluteGaloisGroup k →* Multiplicative (ZMod (p ^ (m + 1))),
      Continuous ψ' ∧
        (AddMonoidHom.toMultiplicative
          (ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)))).comp ψ' = ψ := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero (m + 1) hp.ne_zero⟩
  have hopen_ker : IsOpen (ψ.ker : Set (AbsoluteGaloisGroup k)) :=
    (MonoidHom.continuous_iff_isOpen_ker ψ).mp hψ_cont
  let U : OpenNormalSubgroup (AbsoluteGaloisGroup k) := ⟨⟨ψ.ker, hopen_ker⟩, inferInstance⟩
  obtain ⟨E, hfd_E, hgal_E, hUE⟩ := exists_galoisOpenNormalSubgroup_eq U
  have hker_E : E.fixingSubgroup = ψ.ker := by
    have h1 := congr_arg (fun V : OpenNormalSubgroup (AbsoluteGaloisGroup k) ↦ V.toSubgroup) hUE
    simpa [galoisOpenNormalSubgroup_toSubgroup, IntermediateField.fieldRange_val] using h1
  let eGal : Gal(E / k) ≃* AbsoluteGaloisGroup k ⧸ ψ.ker :=
    (quotientFixingSubgroupFieldRangeEquiv k E E.val).symm.trans
      (QuotientGroup.quotientMulEquivOfEq (by rw [IntermediateField.fieldRange_val, hker_E]))
  let φ : Gal(E / k) ≃* Multiplicative (ZMod (p ^ m)) :=
    eGal.trans (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj)
  have hφ_res : ∀ g : AbsoluteGaloisGroup k, φ (AlgEquiv.restrictNormalHom E g) = ψ g := fun g ↦ by
    have hmk : (quotientFixingSubgroupFieldRangeEquiv k E E.val).symm
        (AlgEquiv.restrictNormalHom E g) = QuotientGroup.mk g := by
      apply (quotientFixingSubgroupFieldRangeEquiv k E E.val).injective
      rw [MulEquiv.apply_symm_apply, quotientFixingSubgroupFieldRangeEquiv_mk,
        IntermediateField.restrictNormalHom_val]
    simp only [φ, eGal, MulEquiv.trans_apply, hmk, QuotientGroup.quotientMulEquivOfEq_mk]
    rfl
  obtain ⟨hq_frat, hq_card⟩ := isFrattiniExtension_castHom_zmod_pow (p := p) hm
  have hP_succ : IsPGroup p (Multiplicative (ZMod (p ^ (m + 1)))) :=
    (ZModModule.isPGroup_multiplicative (n := p ^ (m + 1)) (G := ZMod (p ^ (m + 1)))).of_pow
  obtain ⟨L, hEL, hfd_L, hgal_L, φtilde, hcompat, -⟩ :=
    hq_frat.exists_galois_lift_of_card_ker_eq_prime hP_succ hq_card E φ
  let ψ' : AbsoluteGaloisGroup k →* Multiplicative (ZMod (p ^ (m + 1))) :=
    φtilde.toMonoidHom.comp (AlgEquiv.restrictNormalHom L)
  have hψ'_cont : Continuous ψ' := by
    have hcont_φ : Continuous φtilde.toMonoidHom := continuous_of_discreteTopology
    exact hcont_φ.comp (InfiniteGalois.restrictNormalHom_continuous L)
  refine ⟨ψ', hψ'_cont, MonoidHom.ext fun g ↦ ?_⟩
  rw [MonoidHom.comp_apply]
  change (AddMonoidHom.toMultiplicative
      (ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))))
      (φtilde (AlgEquiv.restrictNormalHom L g)) = ψ g
  rw [hcompat (AlgEquiv.restrictNormalHom L g)]
  have hres_EL : (IntermediateField.inclusion hEL).restrictNormalHom
      (AlgEquiv.restrictNormalHom L g) = AlgEquiv.restrictNormalHom E g := by
    rw [← IntermediateField.restrictNormalHom_val L, AlgHom.restrictNormalHom_restrictNormalHom]
    have hcomp_val : L.val.comp (IntermediateField.inclusion hEL) = E.val := by ext; rfl
    rw [hcomp_val, IntermediateField.restrictNormalHom_val]
  rw [hres_EL, hφ_res]

/-- In the maximal pro-`p` quotient of `TopologicalAbelianization (AbsoluteGaloisGroup k)` over a
field `k` of prime characteristic `p`, every element satisfying `y ^ p = 1` is `1`. -/
theorem pow_prime_eq_one_imp_eq_one_maximalProPQuotient_absoluteGaloisGroup
    {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
    {y : maximalProPQuotient p (TopologicalAbelianization (AbsoluteGaloisGroup k))}
    (hy : y ^ p = 1) : y = 1 := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  by_contra hy_ne
  let Y := maximalProPQuotient p (TopologicalAbelianization (AbsoluteGaloisGroup k))
  have hY_proP : IsProP p Y := isProP_maximalProPQuotient
  have hy_notMem : y ∉ (⊥ : Subgroup Y) := by simp [hy_ne]
  obtain ⟨r, χ, hχ_cont, -, hχy⟩ :=
    exists_continuous_zmodChar_of_notMem hY_proP ⊥ isClosed_singleton y hy_notMem
  let πAb : AbsoluteGaloisGroup k →* Y :=
    (maximalProPQuotient.mk p (TopologicalAbelianization (AbsoluteGaloisGroup k))).comp
      (QuotientGroup.mk' (commutator (AbsoluteGaloisGroup k)).topologicalClosure)
  have hπAb_cont : Continuous πAb :=
    (maximalProPQuotient.continuous_mk p _).comp QuotientGroup.continuous_mk
  have hπAb_surj : Surjective πAb :=
    (maximalProPQuotient.mk_surjective p _).comp (QuotientGroup.mk'_surjective _)
  have hP_range : IsPGroup p χ.range :=
    ((ZModModule.isPGroup_multiplicative (n := p ^ r) (G := ZMod (p ^ r))).of_pow).to_subgroup _
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have : Finite (Multiplicative (ZMod (p ^ r))) :=
    Finite.of_equiv (ZMod (p ^ r)) Multiplicative.ofAdd
  obtain ⟨m, hm_card⟩ := IsPGroup.iff_card.mp hP_range
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_zero : m = 0 := Nat.eq_zero_of_not_pos hm0
    rw [hm_zero, pow_zero, Nat.card_eq_one_iff_unique] at hm_card
    have : Subsingleton χ.range := hm_card.1
    have h1 : (⟨χ y, ⟨y, rfl⟩⟩ : χ.range) = 1 := Subsingleton.elim _ _
    exact hχy (congr_arg Subtype.val h1)
  have hcyc_range : IsCyclic χ.range :=
    isCyclic_of_injective χ.range.subtype Subtype.val_injective
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  let eMul : χ.range ≃* Multiplicative (ZMod (p ^ m)) :=
    (zmodCyclicMulEquiv hcyc_range).symm.trans
      (AddEquiv.toMultiplicative (ZMod.ringEquivCongr hm_card).toAddEquiv)
  let toRange : Y →* χ.range := χ.codRestrict χ.range fun w ↦ ⟨w, rfl⟩
  let η : Y →* Multiplicative (ZMod (p ^ m)) := eMul.toMonoidHom.comp toRange
  have hη_cont : Continuous η := by
    have hcont_sub : Continuous toRange := hχ_cont.subtype_mk fun w ↦ ⟨w, rfl⟩
    have hcont_e : Continuous eMul.toMonoidHom := continuous_of_discreteTopology
    exact hcont_e.comp hcont_sub
  have hη_y_ne : η y ≠ 1 := by
    intro h1
    have h2 : toRange y = 1 := eMul.injective (h1.trans (map_one eMul).symm)
    exact hχy (congr_arg Subtype.val h2)
  let ψ : AbsoluteGaloisGroup k →* Multiplicative (ZMod (p ^ m)) := η.comp πAb
  have hψ_cont : Continuous ψ := hη_cont.comp hπAb_cont
  have hψ_surj : Surjective ψ := fun z ↦ by
    obtain ⟨u, rfl⟩ := eMul.surjective z
    obtain ⟨w, hw⟩ := u.2
    obtain ⟨g, rfl⟩ := hπAb_surj w
    refine ⟨g, ?_⟩
    have hto : toRange (πAb g) = u := Subtype.ext hw
    change eMul (toRange (πAb g)) = eMul u
    rw [hto]
  obtain ⟨ψ', hψ'_cont, hψ'_lift⟩ :=
    exists_continuous_zmod_pow_succ_lift_of_surjective hm_pos ψ hψ_cont hψ_surj
  let ψ'Bundled : AbsoluteGaloisGroup k →ₜ* Multiplicative (ZMod (p ^ (m + 1))) :=
    ⟨ψ', hψ'_cont⟩
  let ψ'Ab := _root_.TopologicalAbelianization.lift ψ'Bundled
  have hProP_succ : IsProP p (Multiplicative (ZMod (p ^ (m + 1)))) :=
    isProP_multiplicative_zmod_pow p (m + 1)
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero (m + 1) hp.ne_zero⟩
  let η' : Y →* Multiplicative (ZMod (p ^ (m + 1))) :=
    maximalProPQuotient.lift hProP_succ ψ'Ab.toMonoidHom ψ'Ab.continuous
  let castMul : Multiplicative (ZMod (p ^ (m + 1))) →* Multiplicative (ZMod (p ^ m)) :=
    AddMonoidHom.toMultiplicative
      (ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)))
  have hcast_η' : castMul.comp η' = η := by
    apply QuotientGroup.monoidHom_ext
    apply QuotientGroup.monoidHom_ext
    ext g
    change castMul (η' (πAb g)) = ψ g
    have h1 : η' (πAb g) = ψ' g := by
      change maximalProPQuotient.lift hProP_succ ψ'Ab.toMonoidHom ψ'Ab.continuous
        (maximalProPQuotient.mk p _ (g : TopologicalAbelianization (AbsoluteGaloisGroup k))) = ψ' g
      rw [maximalProPQuotient.mk_apply, maximalProPQuotient.lift_mk]
      exact _root_.TopologicalAbelianization.lift_mk ψ'Bundled g
    rw [h1, ← hψ'_lift, MonoidHom.comp_apply]
  have hpow_η' : (η' y) ^ p = 1 := by rw [← map_pow, hy, map_one]
  have hcast_zero : castMul (η' y) = 1 := by
    have hadd : p • (η' y).toAdd = 0 := by
      simpa using congr_arg Multiplicative.toAdd hpow_η'
    set v : ℕ := (η' y).toAdd.val
    have hdvd : p ^ (m + 1) ∣ p * v := by
      have h0 : ((p * v : ℕ) : ZMod (p ^ (m + 1))) = 0 := by
        simpa [v, nsmul_eq_mul] using hadd
      exact (ZMod.natCast_eq_zero_iff _ _).mp h0
    have hdvd_m : p ^ m ∣ v := by
      have hdvd' : p * p ^ m ∣ p * v := by rwa [← pow_succ']
      exact Nat.dvd_of_mul_dvd_mul_left hp.pos hdvd'
    apply Multiplicative.toAdd.injective
    let fRing : ZMod (p ^ (m + 1)) →+* ZMod (p ^ m) :=
      ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))
    change fRing (η' y).toAdd = 0
    have hval : (η' y).toAdd = ((v : ℕ) : ZMod (p ^ (m + 1))) :=
      (ZMod.natCast_zmod_val (η' y).toAdd).symm
    rw [hval, map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_m
  have hη_y_eq : η y = 1 := by
    rw [← hcast_η', MonoidHom.comp_apply, hcast_zero]
  exact hη_y_ne hη_y_eq

/-- **Witt's `p`-torsion-freeness theorem**: for any field `k` of prime characteristic `p`, every
element `g` of `TopologicalAbelianization (AbsoluteGaloisGroup k)` satisfying `g ^ p = 1` is equal
to `1`. -/
theorem pow_prime_eq_one_imp_eq_one_topologicalAbelianization_absoluteGaloisGroup
    {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
    {g : TopologicalAbelianization (AbsoluteGaloisGroup k)} (hg : g ^ p = 1) : g = 1 := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  by_contra hg_ne
  have hg_not_bot : g ∉ (⊥ : Subgroup (TopologicalAbelianization (AbsoluteGaloisGroup k))) := by
    simp [hg_ne]
  have heq_bot := Subgroup.eq_iInf_sup_openNormalSubgroup
    (G := TopologicalAbelianization (AbsoluteGaloisGroup k)) ⊥ isClosed_singleton
  rw [heq_bot, Subgroup.mem_iInf] at hg_not_bot
  push Not at hg_not_bot
  obtain ⟨U, hgU⟩ := hg_not_bot
  rw [bot_sup_eq] at hgU
  let A := TopologicalAbelianization (AbsoluteGaloisGroup k) ⧸ U.toSubgroup
  have : Finite A := Subgroup.quotient_finite_of_isOpen U.toSubgroup U.toOpenSubgroup.isOpen
  let qU := QuotientGroup.mk' U.toSubgroup
  have hqU_g_ne : qU g ≠ 1 := fun h1 ↦ hgU ((QuotientGroup.eq_one_iff g).mp h1)
  have hqU_pow : (qU g) ^ p = 1 := by rw [← map_pow, hg, map_one]
  obtain ⟨e, c, hc_ndvd, hcard_A⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (Nat.card_pos (α := A)).ne' p hp.ne_one
  have hcop : p.Coprime c := hp.coprime_iff_not_dvd.mpr hc_ndvd
  let Kp : Subgroup A := (powMonoidHom (p ^ e) : A →* A).range
  have hqU_notMem_Kp : qU g ∉ Kp := by
    rintro ⟨x, hx⟩
    have hx' : x ^ p ^ e = qU g := hx
    have hgc : (qU g) ^ c = 1 := by
      rw [← hx', ← pow_mul, ← hcard_A]
      exact pow_card_eq_one'
    have hord_p : orderOf (qU g) ∣ p := orderOf_dvd_of_pow_eq_one hqU_pow
    have hord_c : orderOf (qU g) ∣ c := orderOf_dvd_of_pow_eq_one hgc
    have hdvd_gcd : orderOf (qU g) ∣ p.gcd c := Nat.dvd_gcd hord_p hord_c
    rw [hcop.gcd_eq_one] at hdvd_gcd
    exact hqU_g_ne (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd_gcd))
  let V_sub : Subgroup (TopologicalAbelianization (AbsoluteGaloisGroup k)) := Kp.comap qU
  have hV_open : IsOpen (V_sub : Set (TopologicalAbelianization (AbsoluteGaloisGroup k))) := by
    let _ : DiscreteTopology A := QuotientGroup.discreteTopology U.toOpenSubgroup.isOpen
    exact (isOpen_discrete (Kp : Set A)).preimage QuotientGroup.continuous_mk
  let V : OpenNormalSubgroup (TopologicalAbelianization (AbsoluteGaloisGroup k)) :=
    ⟨⟨V_sub, hV_open⟩, inferInstance⟩
  have hV_pGroup :
      IsPGroup p (TopologicalAbelianization (AbsoluteGaloisGroup k) ⧸ V.toSubgroup) := by
    intro z
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective z
    refine ⟨e, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    change qU (w ^ p ^ e) ∈ Kp
    rw [map_pow]
    exact ⟨qU w, rfl⟩
  let mkProP := maximalProPQuotient.mk p (TopologicalAbelianization (AbsoluteGaloisGroup k))
  have hy_pow : (mkProP g) ^ p = 1 := by rw [← map_pow, hg, map_one]
  have hy_one : mkProP g = 1 :=
    pow_prime_eq_one_imp_eq_one_maximalProPQuotient_absoluteGaloisGroup hy_pow
  have hg_ker : g ∈ proPKernel p (TopologicalAbelianization (AbsoluteGaloisGroup k)) :=
    (QuotientGroup.eq_one_iff g).mp hy_one
  have hg_V : g ∈ V.toSubgroup := proPKernel_le hV_pGroup hg_ker
  exact hqU_notMem_Kp hg_V

/-- **Witt's `p`-primary torsion-freeness theorem**: for any field `k` of prime characteristic `p`,
the `p`-primary torsion subgroup of `TopologicalAbelianization (AbsoluteGaloisGroup k)` is
trivial. -/
@[simp]
theorem primaryComponent_topologicalAbelianization_absoluteGaloisGroup_eq_bot
    (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] :
    CommGroup.primaryComponent (TopologicalAbelianization (AbsoluteGaloisGroup k)) p = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  obtain ⟨m, hm⟩ := CommGroup.mem_primaryComponent.mp hg
  have hind : ∀ n : ℕ, ∀ x : TopologicalAbelianization (AbsoluteGaloisGroup k),
      x ^ p ^ n = 1 → x = 1 := fun n ↦ by
    induction n with
    | zero => intro x hx; simpa using hx
    | succ n ih =>
      intro x hx
      rw [pow_succ', pow_mul] at hx
      exact pow_prime_eq_one_imp_eq_one_topologicalAbelianization_absoluteGaloisGroup
        (ih (x ^ p) hx)
  exact Subgroup.mem_bot.mpr (hind m g hm)

/-- **Witt's theorem on the maximal pro-`p` abelian quotient**: for any field `k` of prime
characteristic `p`, `maximalProPQuotient p (TopologicalAbelianization (AbsoluteGaloisGroup k))` is
torsion-free (`IsMulTorsionFree`). -/
instance isMulTorsionFree_maximalProPQuotient_topologicalAbelianization_absoluteGaloisGroup
    (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] :
    IsMulTorsionFree
      (maximalProPQuotient p (TopologicalAbelianization (AbsoluteGaloisGroup k))) := by
  have hp : p.Prime := Fact.out
  refine IsMulTorsionFree.of_not_isOfFinOrder fun y hy_ne hy_fin ↦ ?_
  have hord_gt : 1 < orderOf y :=
    Nat.lt_of_le_of_ne hy_fin.orderOf_pos (Ne.symm (orderOf_eq_one_iff.not.mpr hy_ne))
  obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hord_gt.ne'
  let z := y ^ (orderOf y / q)
  have hz_ord : orderOf z = q := orderOf_pow_orderOf_div hy_fin.orderOf_pos.ne' hq_dvd
  have hz_ne : z ≠ 1 := orderOf_eq_one_iff.not.mp (hz_ord.symm ▸ hq_prime.ne_one)
  by_cases hqp : q = p
  · have hzp : z ^ p = 1 := by
      calc z ^ p = z ^ q := by rw [hqp]
        _ = z ^ orderOf z := by rw [hz_ord]
        _ = 1 := pow_orderOf_eq_one z
    exact hz_ne (pow_prime_eq_one_imp_eq_one_maximalProPQuotient_absoluteGaloisGroup hzp)
  · have hcop : p.Coprime q := (Nat.coprime_primes hp hq_prime).mpr (Ne.symm hqp)
    have hz_not_bot : z ∉ (⊥ : Subgroup
        (maximalProPQuotient p (TopologicalAbelianization (AbsoluteGaloisGroup k)))) := by
      simp [hz_ne]
    have heq_bot := Subgroup.eq_iInf_sup_openNormalSubgroup
      (G := maximalProPQuotient p (TopologicalAbelianization (AbsoluteGaloisGroup k)))
      ⊥ isClosed_singleton
    rw [heq_bot, Subgroup.mem_iInf] at hz_not_bot
    push Not at hz_not_bot
    obtain ⟨U, hzU⟩ := hz_not_bot
    rw [bot_sup_eq] at hzU
    have hU_pGroup : IsPGroup p
        (maximalProPQuotient p (TopologicalAbelianization (AbsoluteGaloisGroup k)) ⧸
          U.toSubgroup) :=
      isProP_iff.mp isProP_maximalProPQuotient U
    obtain ⟨m, hm⟩ := hU_pGroup (QuotientGroup.mk' U.toSubgroup z)
    have hzk : (QuotientGroup.mk' U.toSubgroup z) ^ p ^ m = 1 := hm
    have hzq : (QuotientGroup.mk' U.toSubgroup z) ^ q = 1 := by
      rw [← map_pow, ← hz_ord, pow_orderOf_eq_one, map_one]
    have hord_dvd_pm : orderOf (QuotientGroup.mk' U.toSubgroup z) ∣ p ^ m :=
      orderOf_dvd_of_pow_eq_one hzk
    have hord_dvd_q : orderOf (QuotientGroup.mk' U.toSubgroup z) ∣ q :=
      orderOf_dvd_of_pow_eq_one hzq
    have hdvd_gcd : orderOf (QuotientGroup.mk' U.toSubgroup z) ∣ (p ^ m).gcd q :=
      Nat.dvd_gcd hord_dvd_pm hord_dvd_q
    rw [(hcop.pow_left m).gcd_eq_one] at hdvd_gcd
    exact hzU ((QuotientGroup.eq_one_iff z).mp (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd_gcd)))

end WittAbelianTorsionFree

end TauCeti

/-! ### 5. Purely Inseparable Field Norms and Injectivity -/

section PurelyInseparableNorm

namespace IsPurelyInseparable

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [IsPurelyInseparable K L]

/-- Helper arithmetic identity: in any field `F` of prime characteristic `p`,
`(-1 : F) ^ p ^ r * (-a) = a`. -/
private lemma neg_one_pow_prime_pow_mul_neg {F : Type*} [Field F] {p : ℕ} (hp : p.Prime)
    [CharP F p] (r : ℕ) (a : F) : (-1 : F) ^ p ^ r * (-a) = a := by
  rcases hp.eq_two_or_odd' with rfl | hodd
  · have hneg1 : (-1 : F) = 1 := CharTwo.neg_eq _
    rw [hneg1, one_pow, one_mul, CharTwo.neg_eq]
  · have hodd_pow : Odd (p ^ r) := hodd.pow
    rw [hodd_pow.neg_one_pow, neg_one_mul, neg_neg]

/-- **Purely inseparable field norm power formula**: for any finite purely inseparable extension
`L / K` and every `y : L`, `algebraMap K L (Algebra.norm K y) = y ^ Module.finrank K L`. -/
theorem algebraMap_norm_eq_pow_finrank (y : L) :
    algebraMap K L (Algebra.norm K y) = y ^ Module.finrank K L := by
  obtain ⟨q, hq_inst⟩ := ExpChar.exists K
  cases hq_inst with
  | zero =>
    have hsurj : Surjective (algebraMap K L) :=
      IsPurelyInseparable.surjective_algebraMap_of_isSeparable K L
    obtain ⟨x, rfl⟩ := hsurj y
    have hdeg1 : Module.finrank K L = 1 := by
      have : ExpChar K 1 := inferInstance
      obtain ⟨n, hn⟩ := IsPurelyInseparable.finrank_eq_pow K L 1
      simpa using hn
    rw [Algebra.norm_algebraMap, hdeg1, pow_one, pow_one]
  | prime hq_prime =>
    have : ExpChar K q := ExpChar.prime hq_prime
    have : CharP L q := charP_of_injective_algebraMap (algebraMap K L).injective q
    have hy_int : IsIntegral K y := Algebra.IsIntegral.isIntegral y
    have : FiniteDimensional K K⟮y⟯ := adjoin.finiteDimensional hy_int
    have : FiniteDimensional K⟮y⟯ L := Module.Finite.of_restrictScalars_finite K K⟮y⟯ L
    obtain ⟨r, a, hmin⟩ := IsPurelyInseparable.minpoly_eq_X_pow_sub_C K q y
    have hy_pow : y ^ q ^ r = algebraMap K L a := by
      have haeval := minpoly.aeval K y
      rw [hmin, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at haeval
      exact haeval
    have hnorm_gen : Algebra.norm K (AdjoinSimple.gen K y) = a := by
      let pb := adjoin.powerBasis hy_int
      have h1 := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb
      rw [adjoin.powerBasis_gen, adjoin.powerBasis_dim, minpoly_gen, hmin,
        natDegree_X_pow_sub_C] at h1
      have hqr_ne : (0 : ℕ) ≠ q ^ r := (pow_ne_zero r hq_prime.ne_zero).symm
      have hcoeff : (X ^ q ^ r - C a : K[X]).coeff 0 = -a := by
        simp [coeff_X_pow, hqr_ne]
      rw [hcoeff, neg_one_pow_prime_pow_mul_neg hq_prime r a] at h1
      exact h1
    have hnorm_K_L : Algebra.norm K y = a ^ Module.finrank K⟮y⟯ L := by
      rw [Algebra.norm_eq_norm_adjoin K y, hnorm_gen]
    have hdeg_Ky : Module.finrank K K⟮y⟯ = q ^ r := by
      rw [adjoin.finrank hy_int, hmin, natDegree_X_pow_sub_C]
    rw [hnorm_K_L, map_pow, ← hy_pow, ← pow_mul, ← hdeg_Ky, Module.finrank_mul_finrank K K⟮y⟯ L]

/-- Unit-group form of `IsPurelyInseparable.algebraMap_norm_eq_pow_finrank`: for `u : Lˣ`,
`Units.map (algebraMap K L : K →* L) (TauCeti.Algebra.normUnits K u) = u ^ Module.finrank K L`. -/
theorem unitsMap_algebraMap_normUnits_eq_pow_finrank (u : Lˣ) :
    Units.map (algebraMap K L : K →* L) (TauCeti.Algebra.normUnits K u) =
      u ^ Module.finrank K L := by
  ext
  simpa using algebraMap_norm_eq_pow_finrank (K := K) (L := L) (u : L)

/-- **Injectivity of the field norm for finite purely inseparable extensions**: for any finite
purely inseparable extension `L / K`, `Algebra.norm K : L →* K` is injective. -/
theorem norm_injective : Injective (Algebra.norm K : L →* K) := by
  intro y₁ y₂ hnorm
  obtain ⟨q, _⟩ := ExpChar.exists K
  have : ExpChar L q := expChar_of_injective_algebraMap (algebraMap K L).injective q
  obtain ⟨m, hm⟩ := IsPurelyInseparable.finrank_eq_pow K L q
  have hpow : y₁ ^ q ^ m = y₂ ^ q ^ m := by
    rw [← hm, ← algebraMap_norm_eq_pow_finrank (K := K), ← algebraMap_norm_eq_pow_finrank (K := K),
      hnorm]
  exact iterateFrobenius_inj L q m hpow

/-- **Injectivity of `TauCeti.Algebra.normUnits` for finite purely inseparable extensions**: for
any finite purely inseparable extension `L / K`, `TauCeti.Algebra.normUnits K : Lˣ →* Kˣ` is
injective. -/
theorem normUnits_injective : Injective (TauCeti.Algebra.normUnits K : Lˣ →* Kˣ) := by
  intro u₁ u₂ hu
  apply Units.ext
  apply norm_injective (K := K) (L := L)
  simpa using congr_arg (Units.val : Kˣ → K) hu

end IsPurelyInseparable

end PurelyInseparableNorm

/-! ### 6. Family Norm Subgroups, Direct-Sum Norms, and Finite-Exponent Norm Cokernels -/

namespace Algebra

section FamilyNormCokernel

/-- The **combined unit-norm subgroup** `⨆ i : ι, (TauCeti.Algebra.normUnits K (S := L i)).range`
generated in `Kˣ` by the unit norms from an indexed family of `K`-algebras `(L i)_{i : ι}`. -/
noncomputable def iSupNormUnitsRange (K : Type*) [CommRing K] {ι : Type*} (L : ι → Type*)
    [∀ i, Ring (L i)] [∀ i, Algebra K (L i)] : Subgroup Kˣ :=
  ⨆ i : ι, (TauCeti.Algebra.normUnits K (S := L i)).range

/-- Definitional unfolding of `Algebra.iSupNormUnitsRange K L`. -/
@[grind =]
theorem iSupNormUnitsRange_def (K : Type*) [CommRing K] {ι : Type*} (L : ι → Type*)
    [∀ i, Ring (L i)] [∀ i, Algebra K (L i)] :
    iSupNormUnitsRange K L = ⨆ i : ι, (TauCeti.Algebra.normUnits K (S := L i)).range := rfl

/-- For every `i : ι` and `u : (L i)ˣ`, `TauCeti.Algebra.normUnits K u` lies in
`Algebra.iSupNormUnitsRange K L`. -/
theorem normUnits_mem_iSupNormUnitsRange {K : Type*} [CommRing K] {ι : Type*} (L : ι → Type*)
    [∀ i, Ring (L i)] [∀ i, Algebra K (L i)] (i : ι) (u : (L i)ˣ) :
    TauCeti.Algebra.normUnits K u ∈ iSupNormUnitsRange K L :=
  Subgroup.mem_iSup_of_mem i ⟨u, rfl⟩

/-- The **additive direct-sum unit-norm homomorphism**
`(⨁ i : ι, Additive (L i)ˣ) →+ Additive Kˣ` summing `TauCeti.Algebra.normUnits K` across a family
of commutative `K`-algebras `(L i)_{i : ι}` (modeling `⊕_{x ∈ E_i} k(x)ˣ → k(y_i)ˣ` in `SK₁` norm
complexes). -/
noncomputable def directSumNormUnitsHom (K : Type*) [CommRing K] {ι : Type*} (L : ι → Type*)
    [∀ i, CommRing (L i)] [∀ i, Algebra K (L i)] :
    (⨁ i : ι, Additive (L i)ˣ) →+ Additive Kˣ := by
  classical
  exact DirectSum.toAddMonoid fun i ↦ (TauCeti.Algebra.normUnits K (S := L i)).toAdditive

/-- Evaluation of `Algebra.directSumNormUnitsHom K L` on a single summand `DirectSum.of _ i x`. -/
@[simp, grind =]
theorem directSumNormUnitsHom_of (K : Type*) [CommRing K] {ι : Type*} [inst : DecidableEq ι]
    (L : ι → Type*) [∀ i, CommRing (L i)] [∀ i, Algebra K (L i)] (i : ι) (x : Additive (L i)ˣ) :
    directSumNormUnitsHom K L (DirectSum.of (fun j ↦ Additive (L j)ˣ) i x) =
      Additive.ofMul (TauCeti.Algebra.normUnits K x.toMul) := by
  have hdec : inst = Classical.decEq ι := Subsingleton.elim _ _
  subst hdec
  classical
  rw [directSumNormUnitsHom, DirectSum.toAddMonoid_of]
  rfl

/-- The additive range of `Algebra.directSumNormUnitsHom K L` equals
`(Algebra.iSupNormUnitsRange K L).toAddSubgroup`. -/
theorem range_directSumNormUnitsHom (K : Type*) [CommRing K] {ι : Type*} (L : ι → Type*)
    [∀ i, CommRing (L i)] [∀ i, Algebra K (L i)] :
    (directSumNormUnitsHom K L).range = (iSupNormUnitsRange K L).toAddSubgroup := by
  classical
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    induction w using DirectSum.induction_on with
    | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
    | of i x =>
      rw [directSumNormUnitsHom_of]
      exact (Additive.mem_toAddSubgroup _ _).mpr (normUnits_mem_iSupNormUnitsRange L i x.toMul)
    | add x y hx hy => rw [map_add]; exact AddSubgroup.add_mem _ hx hy
  · intro y hy
    have hy' : y.toMul ∈ iSupNormUnitsRange K L := (Additive.mem_toAddSubgroup _ _).mp hy
    have hind : ∀ u ∈ iSupNormUnitsRange K L,
        Additive.ofMul u ∈ (directSumNormUnitsHom K L).range := by
      intro u hu
      refine Subgroup.iSup_induction (fun i ↦ (TauCeti.Algebra.normUnits K (S := L i)).range)
        (C := fun v ↦ Additive.ofMul v ∈ (directSumNormUnitsHom K L).range) hu
        (fun i v ⟨w, hw⟩ ↦ ⟨DirectSum.of (fun j ↦ Additive (L j)ˣ) i (Additive.ofMul w), by
          rw [directSumNormUnitsHom_of, toMul_ofMul, hw]⟩)
        ⟨0, by simp⟩
        (fun a b ⟨wa, hwa⟩ ⟨wb, hwb⟩ ↦ ⟨wa + wb, by rw [map_add, hwa, hwb, ofMul_mul]⟩)
    simpa using hind y.toMul hy'

/-- **Single-fiber degree exponent bound**: for any family `(L i)_{i : ι}` of finite field
extensions of `K` and any index `i₀ : ι`, `0 < Module.finrank K (L i₀)` and every unit `u : Kˣ`
satisfies `u ^ Module.finrank K (L i₀) ∈ Algebra.iSupNormUnitsRange K L`. -/
theorem pow_finrank_mem_iSupNormUnitsRange (K : Type*) [Field K] {ι : Type*} (L : ι → Type*)
    [∀ i, Field (L i)] [∀ i, Algebra K (L i)] (i₀ : ι) [FiniteDimensional K (L i₀)] :
    0 < Module.finrank K (L i₀) ∧
      ∀ u : Kˣ, u ^ Module.finrank K (L i₀) ∈ iSupNormUnitsRange K L :=
  ⟨Module.finrank_pos, fun u ↦
    Subgroup.mem_iSup_of_mem i₀ (TauCeti.Algebra.pow_finrank_mem_range_normUnits K u)⟩

/-- **Factorial exponent bound for family unit-norm cokernels**: if a family `(L i)_{i : ι}` of
field extensions of `K` contains a finite extension `L i₀ / K` of degree
`Module.finrank K (L i₀) ≤ n`, then `0 < n.factorial` and
`u ^ n.factorial ∈ Algebra.iSupNormUnitsRange K L` for every `u : Kˣ`. -/
theorem pow_factorial_mem_iSupNormUnitsRange (K : Type*) [Field K] {ι : Type*} (L : ι → Type*)
    [∀ i, Field (L i)] [∀ i, Algebra K (L i)] (i₀ : ι) [FiniteDimensional K (L i₀)] {n : ℕ}
    (hn : Module.finrank K (L i₀) ≤ n) :
    0 < n.factorial ∧ ∀ u : Kˣ, u ^ n.factorial ∈ iSupNormUnitsRange K L := by
  refine ⟨Nat.factorial_pos n, fun u ↦ ?_⟩
  have hdvd : Module.finrank K (L i₀) ∣ n.factorial :=
    Nat.dvd_factorial Module.finrank_pos hn
  exact Subgroup.mem_iSup_of_mem i₀
    (TauCeti.Algebra.range_powMonoidHom_le_range_normUnits K hdvd ⟨u, rfl⟩)

/-- **Uniform product-exponent bound across a finite exceptional locus**: given a family of fields
`(K j)_{j : κ}`, field extensions `(L j i)_{i : ι j}` of `K j`, and a finite exceptional set
`E : Finset κ` such that:
- for every `j ∉ E`, `Algebra.iSupNormUnitsRange (K j) (L j) = ⊤`, and
- for every `j ∈ E`, `i₀ j hj : ι j` selects a finite extension `L j (i₀ j hj) / K j`,
the positive integer `N := ∏ j ∈ E.attach, Module.finrank (K j.1) (L j.1 (i₀ j.1 j.2))`
annihilates every fiberwise norm cokernel: `0 < N` and
`∀ (j : κ) (u : (K j)ˣ), u ^ N ∈ Algebra.iSupNormUnitsRange (K j) (L j)`. -/
theorem pow_prod_finrank_mem_iSupNormUnitsRange_of_notMem_eq_top
    {κ : Type*} (K : κ → Type*) [∀ j, Field (K j)]
    {ι : κ → Type*} (L : (j : κ) → ι j → Type*)
    [∀ j i, Field (L j i)] [∀ j i, Algebra (K j) (L j i)]
    (E : Finset κ) (i₀ : (j : κ) → j ∈ E → ι j)
    [∀ (j : κ) (hj : j ∈ E), FiniteDimensional (K j) (L j (i₀ j hj))]
    (hsurj : ∀ j : κ, j ∉ E → iSupNormUnitsRange (K j) (L j) = ⊤) :
    (0 < ∏ j ∈ E.attach, Module.finrank (K j.1) (L j.1 (i₀ j.1 j.2))) ∧
      ∀ (j : κ) (u : (K j)ˣ),
        u ^ (∏ k ∈ E.attach, Module.finrank (K k.1) (L k.1 (i₀ k.1 k.2))) ∈
          iSupNormUnitsRange (K j) (L j) := by
  classical
  refine ⟨Finset.prod_pos fun k _ ↦ Module.finrank_pos, fun j u ↦ ?_⟩
  by_cases hj : j ∈ E
  · have hdvd : Module.finrank (K j) (L j (i₀ j hj)) ∣
        ∏ k ∈ E.attach, Module.finrank (K k.1) (L k.1 (i₀ k.1 k.2)) :=
      Finset.dvd_prod_of_mem (fun k : {x // x ∈ E} ↦ Module.finrank (K k.1) (L k.1 (i₀ k.1 k.2)))
        (Finset.mem_attach E ⟨j, hj⟩)
    exact Subgroup.mem_iSup_of_mem (i₀ j hj)
      (TauCeti.Algebra.range_powMonoidHom_le_range_normUnits (K j) hdvd ⟨u, rfl⟩)
  · rw [hsurj j hj]
    exact Subgroup.mem_top _

/-- **Diagram-chase cokernel exponent propagation**: given additive homomorphisms `π₁ : A₁ →+ Q₁`,
`π₂ : A₂ →+ Q₂`, `Φ : A₁ →+ A₂`, and `φ : Q₁ →+ Q₂` with `Surjective π₂` and
`π₂.comp Φ = φ.comp π₁`, if `N` annihilates the cokernel of `Φ` (`∀ a₂ : A₂, N • a₂ ∈ Φ.range`),
then `N` annihilates the cokernel of `φ` (`∀ q₂ : Q₂, N • q₂ ∈ φ.range`). -/
theorem nsmul_mem_range_of_surjective_comm {A₁ A₂ Q₁ Q₂ : Type*}
    [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup Q₁] [AddCommGroup Q₂]
    (π₁ : A₁ →+ Q₁) (π₂ : A₂ →+ Q₂) (Φ : A₁ →+ A₂) (φ : Q₁ →+ Q₂)
    (hπ₂ : Surjective π₂) (hcomm : π₂.comp Φ = φ.comp π₁)
    {N : ℕ} (hΦ : ∀ a₂ : A₂, N • a₂ ∈ Φ.range) (q₂ : Q₂) :
    N • q₂ ∈ φ.range := by
  obtain ⟨a₂, rfl⟩ := hπ₂ q₂
  obtain ⟨a₁, ha₁⟩ := hΦ a₂
  refine ⟨π₁ a₁, ?_⟩
  calc φ (π₁ a₁) = π₂ (Φ a₁) := (DFunLike.congr_fun hcomm a₁).symm
    _ = π₂ (N • a₂) := by rw [ha₁]
    _ = N • π₂ a₂ := map_nsmul π₂ N a₂

/-- **Kernel-column cokernel exponent propagation**: if additive homomorphisms `g₁ : Q₁ →+ B₁`,
`g₂ : Q₂ →+ B₂`, `φ : Q₁ →+ Q₂`, and `β : B₁ →+ B₂` satisfy `g₂.comp φ = β.comp g₁` with
`Injective β`, and `∀ q₂ : Q₂, N • q₂ ∈ φ.range`, then for every `v₂ ∈ g₂.ker` there exists
`v₁ ∈ g₁.ker` such that `φ v₁ = N • v₂`. -/
theorem exists_mem_ker_apply_eq_nsmul_of_injective_comm {Q₁ Q₂ B₁ B₂ : Type*}
    [AddCommGroup Q₁] [AddCommGroup Q₂] [AddCommGroup B₁] [AddCommGroup B₂]
    (g₁ : Q₁ →+ B₁) (g₂ : Q₂ →+ B₂) (φ : Q₁ →+ Q₂) (β : B₁ →+ B₂)
    (hβ : Injective β) (hcomm : g₂.comp φ = β.comp g₁)
    {N : ℕ} (hφ : ∀ q₂ : Q₂, N • q₂ ∈ φ.range) {v₂ : Q₂} (hv₂ : v₂ ∈ g₂.ker) :
    ∃ v₁ ∈ g₁.ker, φ v₁ = N • v₂ := by
  obtain ⟨v₁, hv₁⟩ := hφ v₂
  refine ⟨v₁, ?_, hv₁⟩
  apply hβ
  calc β (g₁ v₁) = g₂ (φ v₁) := (DFunLike.congr_fun hcomm v₁).symm
    _ = g₂ (N • v₂) := by rw [hv₁]
    _ = N • g₂ v₂ := map_nsmul g₂ N v₂
    _ = 0 := by rw [AddMonoidHom.mem_ker.mp hv₂, smul_zero]
    _ = β 0 := (map_zero β).symm

/-- Direct-sum reading of `Algebra.pow_prod_finrank_mem_iSupNormUnitsRange_of_notMem_eq_top`:
on `(⨁ j : κ, ⨁ i : ι j, Additive (L j i)ˣ) →+ (⨁ j : κ, Additive (K j)ˣ)`, multiplication by
`N := ∏ k ∈ E.attach, Module.finrank (K k.1) (L k.1 (i₀ k.1 k.2))` lands in the image of the
combined norm homomorphism. -/
theorem nsmul_prod_finrank_mem_range_directSumNormUnitsHom_of_surjective
    {κ : Type*} (K : κ → Type*) [∀ j, Field (K j)]
    {ι : κ → Type*} (L : (j : κ) → ι j → Type*)
    [∀ j i, Field (L j i)] [∀ j i, Algebra (K j) (L j i)]
    (E : Finset κ) (i₀ : (j : κ) → j ∈ E → ι j)
    [∀ (j : κ) (hj : j ∈ E), FiniteDimensional (K j) (L j (i₀ j hj))] :
    (∀ j : κ, j ∉ E → Surjective (directSumNormUnitsHom (K j) (L j))) →
      let N := ∏ k ∈ E.attach, Module.finrank (K k.1) (L k.1 (i₀ k.1 k.2))
      0 < N ∧ ∀ w : ⨁ j : κ, Additive (K j)ˣ,
        N • w ∈ (DirectSum.map fun j ↦ directSumNormUnitsHom (K j) (L j)).range := by
  classical
  intro hsurj N
  have htop : ∀ j : κ, j ∉ E → iSupNormUnitsRange (K j) (L j) = ⊤ := fun j hj ↦ by
    refine top_unique fun u _ ↦ ?_
    have hmem : Additive.ofMul u ∈ (directSumNormUnitsHom (K j) (L j)).range :=
      ⟨_, (hsurj j hj (Additive.ofMul u)).choose_spec⟩
    rw [range_directSumNormUnitsHom] at hmem
    exact (Additive.mem_toAddSubgroup _ _).mp hmem
  obtain ⟨hN_pos, hpow⟩ :=
    pow_prod_finrank_mem_iSupNormUnitsRange_of_notMem_eq_top K L E i₀ htop
  refine ⟨hN_pos, fun w ↦ ?_⟩
  induction w using DirectSum.induction_on with
  | zero => rw [smul_zero]; exact ⟨0, map_zero _⟩
  | of j x =>
    have hmem : Additive.ofMul (x.toMul ^ N) ∈ (directSumNormUnitsHom (K j) (L j)).range := by
      rw [range_directSumNormUnitsHom]
      exact (Additive.mem_toAddSubgroup _ _).mpr (hpow j x.toMul)
    obtain ⟨v, hv⟩ := hmem
    refine ⟨DirectSum.of (fun k ↦ ⨁ i : ι k, Additive (L k i)ˣ) j v, ?_⟩
    rw [DirectSum.map_of, hv, ofMul_pow, ofMul_toMul, ← map_nsmul]
  | add x y hx hy =>
    rw [smul_add]
    exact AddSubgroup.add_mem _ hx hy

end FamilyNormCokernel

end Algebra

/-! ### 7. Nontrivial Positive and Negative Sharpness Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness: `(ZMod 3)ˣ` is nontrivial with injective `normUnits`, and
`ZMod 2` is nontrivial with `finSepDegree = 1` and trivial `2`-primary torsion. -/
theorem witness_restrictionIndex_positive : Nontrivial (ZMod 3)ˣ ∧
    Injective (TauCeti.Algebra.normUnits (ZMod 3) : (ZMod 3)ˣ →* (ZMod 3)ˣ) ∧
    Nontrivial (ZMod 2) ∧ Field.finSepDegree (ZMod 2) (ZMod 2) = 1 ∧ CommGroup.primaryComponent
      (TopologicalAbelianization (TauCeti.AbsoluteGaloisGroup (ZMod 2))) 2 = ⊥ :=
  have : Fact (Nat.Prime 3) := ⟨by decide⟩; have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  ⟨⟨⟨1, -1, by decide⟩⟩, IsPurelyInseparable.normUnits_injective, inferInstance,
    IsPurelyInseparable.finSepDegree_eq_one _ _,
    TauCeti.primaryComponent_topologicalAbelianization_absoluteGaloisGroup_eq_bot 2 (ZMod 2)⟩

/-- Negative sharpness witness for `[IsPurelyInseparable K L]`: `ℂˣ` is nontrivial, `ℂ / ℝ` is
not purely inseparable, and `TauCeti.Algebra.normUnits ℝ : ℂˣ →* ℝˣ` is not injective. -/
theorem witness_not_injective_normUnits_real_complex :
    Nontrivial ℂˣ ∧ ¬ IsPurelyInseparable ℝ ℂ ∧
      ¬ Injective (TauCeti.Algebra.normUnits ℝ : ℂˣ →* ℝˣ) :=
  ⟨⟨⟨1, -1, by norm_num⟩⟩, fun _ ↦ by
    obtain ⟨r, hr⟩ := IsPurelyInseparable.surjective_algebraMap_of_isSeparable ℝ ℂ Complex.I
    simpa using congrArg Complex.im hr,
  fun hinj ↦ (by norm_num : (-1 : ℂˣ) ≠ 1) (hinj <| by ext; simp [Algebra.norm_complex_apply])⟩

/-- Negative sharpness witness for `[CharP k p]`: `¬ CharP ℝ 2` and the `2`-primary torsion of
`TopologicalAbelianization (TauCeti.AbsoluteGaloisGroup ℝ)` is nontrivial. -/
theorem witness_not_charP_primaryComponent_real_ne_bot :
    ¬ CharP ℝ 2 ∧ CommGroup.primaryComponent
      (TopologicalAbelianization (TauCeti.AbsoluteGaloisGroup ℝ)) 2 ≠ ⊥ := by
  refine ⟨fun h ↦ by simpa using @CharP.cast_eq_zero ℝ _ 2 h, fun hbot ↦ ?_⟩
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let σ : ℂ →ₐ[ℝ] SeparableClosure ℝ := IsSepClosed.lift
  let e := (TauCeti.galoisSubgroupEquiv ℝ ℂ σ).symm.toEquiv
  have hU : (TauCeti.galoisSubgroup ℝ ℂ σ).toSubgroup = ⊥ :=
    eq_bot_iff.mpr fun x hx ↦ Subtype.ext_iff.mp (@Subsingleton.elim _ e.subsingleton ⟨x, hx⟩ 1)
  let G := TauCeti.AbsoluteGaloisGroup ℝ
  have hG : Nat.card G = 2 := by
    rw [← Subgroup.index_bot, ← hU, TauCeti.galoisSubgroup_index, Complex.finrank_real_complex]
  have _ : Finite G := Nat.finite_of_card_ne_zero (by omega); have _ : T2Space G := krullTopology_t2
  let _ : CommGroup G := (isCyclic_of_prime_card (p := 2) hG).commGroup
  let A := TopologicalAbelianization G
  let q := QuotientGroup.mk' (commutator G).topologicalClosure
  have hA : Nat.card A = 2 := (Nat.card_congr (Equiv.ofBijective q
    ⟨(MonoidHom.ker_eq_bot_iff q).mp (SetLike.coe_injective <| by simp [q, commutator_eq_bot]),
      QuotientGroup.mk'_surjective _⟩)).symm.trans hG
  have _ : Finite A := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨g, hg⟩ := @exists_ne A (Finite.one_lt_card_iff_nontrivial.mp (by omega)) 1
  exact hg <| Subgroup.mem_bot.mp <| hbot ▸
    CommGroup.mem_primaryComponent.mpr ⟨1, by simp [← hA, pow_card_eq_one']⟩

end Witnesses
