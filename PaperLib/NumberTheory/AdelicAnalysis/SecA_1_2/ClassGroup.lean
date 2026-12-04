/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Algebra.Group.Extension
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Extension

import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient
import TauCeti.NumberTheory.NumberField.Global.Adeles.Discrete
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
import TauCeti.Topology.Algebra.Group.Quotient.Basic

/-!
# The additive adele class group `𝔸[F] / F`

Let `F` be a number field with ring of integers `𝓞 F`, infinite adeles `F∞`, integral finite
adeles `𝒪̂_F = FiniteAdeleRing.integralAdeles (𝓞 F) F`, and full adeles `𝔸[F] = F∞ × 𝔸ᶠ[F]`.

This file establishes the topological short exact sequence
`0 → F → 𝔸[F] → 𝔸[F] / F → 0` (with `F` endowed with the discrete topology), the unique
divisibility of the compact Hausdorff abelian group `𝔸[F] / F`, the canonical topological group
isomorphism `(F∞ × 𝒪̂_F) / 𝓞 F ≃ₜ+ 𝔸[F] / F`, and functoriality of both the short exact sequence
and the presentation isomorphism under field extensions `F' / F` of number fields.

## Main declarations

* `NumberField.AdeleRing.diagonalAddHom`: the diagonal embedding `F →+ 𝔸[F]`.
* `NumberField.AdeleRing.isClosedEmbedding_diagonalAddHom`: with `F` discrete, the diagonal
  embedding is a closed topological embedding.
* `NumberField.AdeleRing.isSES_diagonalAddHom`: the strict topological exactness of
  `0 → F → 𝔸[F] → 𝔸[F] / F → 0` (`TopologicalAddGroup.IsSES`).
* `NumberField.AdeleRing.compactSpace_quotient_principalSubgroup` and
  `NumberField.AdeleRing.t2Space_quotient_principalSubgroup`: `𝔸[F] / F` is compact Hausdorff.
* `NumberField.AdeleRing.instIsAddTorsionFreeQuotientPrincipalSubgroup` and
  `NumberField.AdeleRing.instDivisibleByIntQuotientPrincipalSubgroup`: `𝔸[F] / F` is uniquely
  divisible (both torsion-free and `ℤ`-divisible).
* `NumberField.AdeleRing.ArchimedeanIntegralProduct`: the locally compact abelian group
  `F∞ × FiniteAdeleRing.integralAdeles (𝓞 F) F`.
* `NumberField.AdeleRing.integerDiagonalSubgroup`: the diagonal image of `𝓞 F` in `F∞ × 𝒪̂_F`.
* `NumberField.AdeleRing.archimedeanIntegralQuotientEquiv`: the canonical isomorphism of
  Hausdorff locally compact abelian groups `(F∞ × 𝒪̂_F) / 𝓞 F ≃ₜ+ 𝔸[F] / F`.
* `NumberField.AdeleRing.quotientExtension` and
  `NumberField.AdeleRing.archimedeanIntegralQuotientExtension`: functoriality maps along a field
  extension `F' / F`, together with naturality of the short exact sequence and the isomorphism
  `(F∞ × 𝒪̂_F) / 𝓞 F ≃ₜ+ 𝔸[F] / F`.
-/

public section
noncomputable section

open IsDedekindDomain HeightOneSpectrum NumberField Topology
open scoped NumberField.AdeleRing

namespace NumberField.AdeleRing

section ExactSequence

variable (F : Type*) [Field F] [NumberField F]

/-- The diagonal embedding `F →+ 𝔸[F]` as an additive group homomorphism. -/
def diagonalAddHom : F →+ 𝔸[F] :=
  (algebraMap F 𝔸[F]).toAddMonoidHom

/-- Evaluation of `diagonalAddHom` agrees with `algebraMap F 𝔸[F]`. -/
@[simp]
theorem diagonalAddHom_apply (x : F) :
    diagonalAddHom F x = algebraMap F 𝔸[F] x :=
  (rfl)

/-- The range of `diagonalAddHom F` is `AdeleRing.principalSubgroup (𝓞 F) F`. -/
@[simp]
theorem range_diagonalAddHom :
    (diagonalAddHom F).range = AdeleRing.principalSubgroup (𝓞 F) F :=
  (rfl)

/-- `diagonalAddHom F` is injective. -/
theorem injective_diagonalAddHom : Function.Injective (diagonalAddHom F) :=
  AdeleRing.algebraMap_injective (𝓞 F) F

/-- The image of the diagonal embedding `F → 𝔸[F]` is a discrete additive subgroup of `𝔸[F]`. -/
theorem discreteTopology_range_diagonalAddHom :
    DiscreteTopology (diagonalAddHom F).range :=
  TauCeti.GlobalNumberFields.discreteTopology_principalSubgroup F

/-- The image of the diagonal embedding `F → 𝔸[F]` is a closed subset of `𝔸[F]`. -/
theorem isClosed_range_diagonalAddHom :
    IsClosed (Set.range (diagonalAddHom F)) :=
  TauCeti.GlobalNumberFields.isClosed_principalSubgroup F

/-- Endowing `F` with the discrete topology, the diagonal embedding `F → 𝔸[F]` is a closed
topological embedding (and in particular a closed strict homomorphism). -/
theorem isClosedEmbedding_diagonalAddHom [TopologicalSpace F] [DiscreteTopology F] :
    IsClosedEmbedding (diagonalAddHom F) := by
  have hcont : Continuous (diagonalAddHom F) := continuous_of_discreteTopology
  have hinj : Function.Injective (diagonalAddHom F) := injective_diagonalAddHom F
  have hclosed : IsClosedMap (diagonalAddHom F) := by
    intro s _
    have hdisc : DiscreteTopology (AdeleRing.principalSubgroup (𝓞 F) F) :=
      TauCeti.GlobalNumberFields.discreteTopology_principalSubgroup F
    have hcl_sub : IsClosed (AdeleRing.principalSubgroup (𝓞 F) F : Set 𝔸[F]) :=
      TauCeti.GlobalNumberFields.isClosed_principalSubgroup F
    let t : Set (AdeleRing.principalSubgroup (𝓞 F) F) :=
      Subtype.val ⁻¹' (diagonalAddHom F '' s)
    have ht_closed : IsClosed t := isClosed_discrete t
    have himg : diagonalAddHom F '' s = Subtype.val '' t := by
      ext a
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨diagonalAddHom F x, x, rfl⟩, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨⟨a, _⟩, ha, rfl⟩
        exact ha
    rw [himg]
    exact hcl_sub.isClosedEmbedding_subtypeVal.isClosedMap t ht_closed
  exact Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hcont hinj hclosed

/-- **Strict topological exactness of `0 → F → 𝔸[F] → 𝔸[F] / F → 0`.**
With `F` endowed with the discrete topology, the diagonal embedding `F →+ 𝔸[F]` and the canonical
quotient map `𝔸[F] →+ 𝔸[F] / F` form a strict short exact sequence of topological abelian groups.
-/
theorem isSES_diagonalAddHom [TopologicalSpace F] [DiscreteTopology F] :
    TopologicalAddGroup.IsSES (diagonalAddHom F)
      (QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 F) F)) where
  isClosedEmbedding := isClosedEmbedding_diagonalAddHom F
  isOpenQuotientMap := QuotientAddGroup.isOpenQuotientMap_mk
  exact := by
    intro a
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    rfl

/-- The quotient topological group `𝔸[F] / F` is compact. -/
theorem compactSpace_quotient_principalSubgroup :
    CompactSpace (𝔸[F] ⧸ AdeleRing.principalSubgroup (𝓞 F) F) :=
  TauCeti.GlobalNumberFields.compactSpace_quotient_principalSubgroup F

/-- The quotient topological group `𝔸[F] / F` is Hausdorff. -/
theorem t2Space_quotient_principalSubgroup :
    T2Space (𝔸[F] ⧸ AdeleRing.principalSubgroup (𝓞 F) F) :=
  let _ := TauCeti.GlobalNumberFields.t3Space_quotient_principalSubgroup F
  inferInstance

end ExactSequence

/-! ### Unique divisibility of `𝔸[F] / F` -/

section UniqueDivisibility

variable (F : Type*) [Field F] [NumberField F]

/-- Every element of `𝔸[F]` is uniquely divisible by any nonzero integer `n : ℤ` (in fact `𝔸[F]`
is an `F`-algebra, hence a `ℚ`-vector space). -/
instance instDivisibleByIntAdeleRing : DivisibleBy 𝔸[F] ℤ where
  div a n := algebraMap F 𝔸[F] (n : F)⁻¹ * a
  div_zero a := by simp
  div_cancel {n} a hn := by
    have hnF : (n : F) ≠ 0 := Int.cast_ne_zero.mpr hn
    rw [zsmul_eq_mul, ← mul_assoc, ← map_intCast (algebraMap F 𝔸[F]) n, ← map_mul,
      mul_inv_cancel₀ hnF, map_one, one_mul]

/-- The additive group `𝔸[F]` is `ℕ`-divisible. -/
instance instDivisibleByNatAdeleRing : DivisibleBy 𝔸[F] ℕ :=
  AddGroup.divisibleByNatOfDivisibleByInt 𝔸[F]

/-- The additive group `𝔸[F] / F` is `ℕ`-divisible. -/
instance instDivisibleByNatQuotientPrincipalSubgroup :
    DivisibleBy (𝔸[F] ⧸ AdeleRing.principalSubgroup (𝓞 F) F) ℕ :=
  QuotientAddGroup.divisibleBy (AdeleRing.principalSubgroup (𝓞 F) F)

/-- The additive group `𝔸[F] / F` is `ℤ`-divisible. -/
instance instDivisibleByIntQuotientPrincipalSubgroup :
    DivisibleBy (𝔸[F] ⧸ AdeleRing.principalSubgroup (𝓞 F) F) ℤ :=
  AddGroup.divisibleByIntOfDivisibleByNat _

/-- The additive group `𝔸[F] / F` is torsion-free: if `n • [a] = n • [b]` for `n ≠ 0`, then
`[a] = [b]`. Indeed, `n • (a - b) = ι(x)` for some `x ∈ F`, so `a - b = ι(x / n) ∈ ι(F)` because
`F` has characteristic zero and `𝔸[F]` is an `F`-algebra. -/
instance instIsAddTorsionFreeQuotientPrincipalSubgroup :
    IsAddTorsionFree (𝔸[F] ⧸ AdeleRing.principalSubgroup (𝓞 F) F) := by
  refine ⟨fun n hn a b _ hab ↦ ?_⟩
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ a
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective _ b
  have hsub : n • (QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 F) F) (x - y)) = 0 := by
    rw [map_sub, smul_sub, sub_eq_zero]
    exact hab
  rw [← map_nsmul, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at hsub
  obtain ⟨c, hc⟩ := hsub
  have hnF : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hxy : x - y = algebraMap F 𝔸[F] (c / (n : F)) := by
    have hmul : algebraMap F 𝔸[F] (n : F) * (x - y) = algebraMap F 𝔸[F] c := by
      rw [map_natCast, ← nsmul_eq_mul]
      exact hc.symm
    calc x - y
        = algebraMap F 𝔸[F] (n : F)⁻¹ * (algebraMap F 𝔸[F] (n : F) * (x - y)) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hnF, map_one, one_mul]
      _ = algebraMap F 𝔸[F] (n : F)⁻¹ * algebraMap F 𝔸[F] c := by rw [hmul]
      _ = algebraMap F 𝔸[F] (c / (n : F)) := by
          rw [← map_mul, div_eq_inv_mul]
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq]
  change -x + y ∈ AdeleRing.principalSubgroup (𝓞 F) F
  refine ⟨-(c / (n : F)), ?_⟩
  rw [map_neg, ← hxy]
  abel

/-- Multiplication by any nonzero integer `n : ℤ` on `𝔸[F] / F` is injective. -/
theorem zsmul_right_injective_quotient_principalSubgroup {n : ℤ} (hn : n ≠ 0) :
    Function.Injective (fun q : 𝔸[F] ⧸ AdeleRing.principalSubgroup (𝓞 F) F ↦ n • q) := by
  intro a b hab
  cases n with
  | ofNat k =>
    have hk : k ≠ 0 := Int.ofNat_ne_zero.mp hn
    exact IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute hk (AddCommute.all a b)
      (by simpa [Int.ofNat_eq_natCast] using hab)
  | negSucc k =>
    have hk : k + 1 ≠ 0 := Nat.succ_ne_zero k
    have hneg : (k + 1) • a = (k + 1) • b := neg_injective (by simpa [negSucc_zsmul] using hab)
    exact IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute hk (AddCommute.all a b) hneg

/-- **Unique divisibility of `𝔸[F] / F`.**
For every nonzero integer `n : ℤ` and every element `q : 𝔸[F] / F`, there exists a unique
`r : 𝔸[F] / F` such that `n • r = q`. -/
theorem existsUnique_zsmul_eq_quotient_principalSubgroup {n : ℤ} (hn : n ≠ 0)
    (q : 𝔸[F] ⧸ AdeleRing.principalSubgroup (𝓞 F) F) :
    ∃! r : 𝔸[F] ⧸ AdeleRing.principalSubgroup (𝓞 F) F, n • r = q :=
  ⟨DivisibleBy.div q n, DivisibleBy.div_cancel q hn, fun _ hr ↦
    zsmul_right_injective_quotient_principalSubgroup F hn
      (hr.trans (DivisibleBy.div_cancel q hn).symm)⟩

/-- Multiplication by any nonzero integer `n : ℤ` on `𝔸[F] / F` is bijective. -/
theorem bijective_zsmul_quotient_principalSubgroup {n : ℤ} (hn : n ≠ 0) :
    Function.Bijective (fun q : 𝔸[F] ⧸ AdeleRing.principalSubgroup (𝓞 F) F ↦ n • q) :=
  ⟨zsmul_right_injective_quotient_principalSubgroup F hn, DivisibleBy.surjective_smul _ _ hn⟩

end UniqueDivisibility

/-! ### The canonical isomorphism `(F∞ × 𝒪̂_F) / 𝓞 F ≃ₜ+ 𝔸[F] / F` -/

section ArchimedeanIntegralQuotient

variable (F : Type*) [Field F] [NumberField F]

/-- The locally compact abelian group `F∞ × 𝒪̂_F = InfiniteAdeleRing F × integralAdeles (𝓞 F) F`.
-/
abbrev ArchimedeanIntegralProduct : Type _ :=
  InfiniteAdeleRing F × FiniteAdeleRing.integralAdeles (𝓞 F) F

/-- The canonical continuous inclusion `F∞ × 𝒪̂_F →+ 𝔸[F]`. -/
def archimedeanIntegralToAdele : ArchimedeanIntegralProduct F →+ 𝔸[F] where
  toFun p := (p.1, (p.2 : 𝔸ᶠ[F]))
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
theorem archimedeanIntegralToAdele_fst (p : ArchimedeanIntegralProduct F) :
    (archimedeanIntegralToAdele F p).1 = p.1 :=
  (rfl)

@[simp]
theorem archimedeanIntegralToAdele_snd (p : ArchimedeanIntegralProduct F) :
    (archimedeanIntegralToAdele F p).2 = (p.2 : 𝔸ᶠ[F]) :=
  (rfl)

/-- `archimedeanIntegralToAdele F` is an open embedding into `𝔸[F]`. -/
theorem isOpenEmbedding_archimedeanIntegralToAdele :
    IsOpenEmbedding (archimedeanIntegralToAdele F) := by
  have hfst : IsOpenEmbedding (id : InfiniteAdeleRing F → InfiniteAdeleRing F) :=
    IsOpenEmbedding.id
  have hsnd : IsOpenEmbedding
      ((↑) : FiniteAdeleRing.integralAdeles (𝓞 F) F → 𝔸ᶠ[F]) :=
    (FiniteAdeleRing.isOpen_integralAdeles (𝓞 F) F).isOpenEmbedding_subtypeVal
  exact hfst.prodMap hsnd

/-- `archimedeanIntegralToAdele F` is continuous. -/
@[continuity, fun_prop]
theorem continuous_archimedeanIntegralToAdele :
    Continuous (archimedeanIntegralToAdele F) :=
  (isOpenEmbedding_archimedeanIntegralToAdele F).continuous

/-- `ArchimedeanIntegralProduct F` is locally compact. -/
instance instLocallyCompactSpaceArchimedeanIntegralProduct :
    LocallyCompactSpace (ArchimedeanIntegralProduct F) :=
  let _ : CompactSpace (FiniteAdeleRing.integralAdeles (𝓞 F) F) :=
    isCompact_iff_compactSpace.mp (FiniteAdeleRing.isCompact_integralAdeles (R := 𝓞 F) (K := F))
  inferInstance

/-- `ArchimedeanIntegralProduct F` is Hausdorff. -/
instance instT2SpaceArchimedeanIntegralProduct :
    T2Space (ArchimedeanIntegralProduct F) :=
  inferInstance

/-- The diagonal embedding of `𝓞 F` into `F∞ × 𝒪̂_F`. -/
def integerDiagonalAddHom : 𝓞 F →+ ArchimedeanIntegralProduct F where
  toFun r :=
    (algebraMap F (InfiniteAdeleRing F) (algebraMap (𝓞 F) F r),
      algebraMap (𝓞 F) (FiniteAdeleRing.integralAdeles (𝓞 F) F) r)
  map_zero' := by simp
  map_add' x y := by simp

@[simp]
theorem integerDiagonalAddHom_fst (r : 𝓞 F) :
    (integerDiagonalAddHom F r).1 = algebraMap F (InfiniteAdeleRing F) (algebraMap (𝓞 F) F r) :=
  (rfl)

@[simp]
theorem integerDiagonalAddHom_snd (r : 𝓞 F) :
    ((integerDiagonalAddHom F r).2 : 𝔸ᶠ[F]) = algebraMap F 𝔸ᶠ[F] (algebraMap (𝓞 F) F r) :=
  (rfl)

/-- Composing `integerDiagonalAddHom` with `archimedeanIntegralToAdele` recovers the diagonal
embedding of `𝓞 F ⊆ F` into `𝔸[F]`. -/
@[simp]
theorem archimedeanIntegralToAdele_integerDiagonalAddHom (r : 𝓞 F) :
    archimedeanIntegralToAdele F (integerDiagonalAddHom F r) =
      algebraMap F 𝔸[F] (algebraMap (𝓞 F) F r) :=
  (rfl)

/-- The diagonal copy of `𝓞 F` inside `F∞ × 𝒪̂_F`. -/
abbrev integerDiagonalSubgroup : AddSubgroup (ArchimedeanIntegralProduct F) :=
  (integerDiagonalAddHom F).range

/-- The canonical composite continuous additive homomorphism `F∞ × 𝒪̂_F →+ 𝔸[F] / F`. -/
def archimedeanIntegralToQuotient :
    ArchimedeanIntegralProduct F →+ 𝔸[F] ⧸ AdeleRing.principalSubgroup (𝓞 F) F :=
  (QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 F) F)).comp
    (archimedeanIntegralToAdele F)

@[simp]
theorem archimedeanIntegralToQuotient_apply (p : ArchimedeanIntegralProduct F) :
    archimedeanIntegralToQuotient F p =
      QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 F) F)
        (archimedeanIntegralToAdele F p) :=
  (rfl)

/-- `archimedeanIntegralToQuotient F` is continuous. -/
@[continuity, fun_prop]
theorem continuous_archimedeanIntegralToQuotient :
    Continuous (archimedeanIntegralToQuotient F) :=
  QuotientAddGroup.continuous_mk.comp (continuous_archimedeanIntegralToAdele F)

/-- `archimedeanIntegralToQuotient F` is an open map, being the composite of an open embedding
and the open quotient map `𝔸[F] → 𝔸[F] / F`. -/
theorem isOpenMap_archimedeanIntegralToQuotient :
    IsOpenMap (archimedeanIntegralToQuotient F) :=
  QuotientAddGroup.isOpenMap_coe.comp
    (isOpenEmbedding_archimedeanIntegralToAdele F).isOpenMap

/-- `archimedeanIntegralToQuotient F` is surjective by strong approximation: every finite adele
can be shifted by an element of `F` into `𝒪̂_F`. -/
theorem surjective_archimedeanIntegralToQuotient :
    Function.Surjective (archimedeanIntegralToQuotient F) := by
  intro q
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
  obtain ⟨x, hx⟩ :=
    FiniteAdeleRing.exists_forall_sub_algebraMap_mem_adicCompletionIntegers a.2
  have hmem : a.2 - algebraMap F 𝔸ᶠ[F] x ∈ FiniteAdeleRing.integralAdeles (𝓞 F) F :=
    FiniteAdeleRing.mem_integralAdeles.mpr fun v ↦ by
      rw [FiniteAdeleRing.sub_apply, FiniteAdeleRing.algebraMap_apply]
      exact hx v
  refine ⟨(a.1 - algebraMap F (InfiniteAdeleRing F) x, ⟨_, hmem⟩), ?_⟩
  rw [archimedeanIntegralToQuotient_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply,
    QuotientAddGroup.eq]
  refine ⟨x, ?_⟩
  apply Prod.ext
  · rw [AdeleRing.algebraMap_fst_def]
    change algebraMap F (InfiniteAdeleRing F) x =
      -(a.1 - algebraMap F (InfiniteAdeleRing F) x) + a.1
    abel
  · rw [AdeleRing.algebraMap_snd_def]
    change algebraMap F 𝔸ᶠ[F] x = -(a.2 - algebraMap F 𝔸ᶠ[F] x) + a.2
    abel

/-- The kernel of `archimedeanIntegralToQuotient F` is precisely the diagonal subgroup `𝓞 F`. -/
theorem ker_archimedeanIntegralToQuotient :
    (archimedeanIntegralToQuotient F).ker = integerDiagonalSubgroup F := by
  ext p
  rw [AddMonoidHom.mem_ker, archimedeanIntegralToQuotient_apply, QuotientAddGroup.mk'_apply,
    QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨x, hx⟩
    have hx_fin : algebraMap F 𝔸ᶠ[F] x ∈ FiniteAdeleRing.integralAdeles (𝓞 F) F := by
      have h2 := congrArg Prod.snd hx
      change algebraMap F 𝔸ᶠ[F] x = (p.2 : 𝔸ᶠ[F]) at h2
      rw [h2]
      exact p.2.2
    obtain ⟨r, rfl⟩ :=
      (FiniteAdeleRing.algebraMap_mem_integralAdeles_iff (R := 𝓞 F) x).mp hx_fin
    refine ⟨r, ?_⟩
    apply Prod.ext
    · rw [integerDiagonalAddHom_fst]
      simpa only [AdeleRing.algebraMap_fst_def, archimedeanIntegralToAdele_fst] using
        congrArg Prod.fst hx
    · apply Subtype.ext
      rw [integerDiagonalAddHom_snd]
      simpa only [AdeleRing.algebraMap_snd_def, archimedeanIntegralToAdele_snd] using
        congrArg Prod.snd hx
  · rintro ⟨r, rfl⟩
    exact ⟨algebraMap (𝓞 F) F r, rfl⟩

/-- The diagonal subgroup `𝓞 F ⊆ F∞ × 𝒪̂_F` is closed (being the kernel of a continuous map into
the Hausdorff space `𝔸[F] / F`). -/
theorem isClosed_integerDiagonalSubgroup :
    IsClosed (integerDiagonalSubgroup F : Set (ArchimedeanIntegralProduct F)) := by
  let _ := t2Space_quotient_principalSubgroup F
  rw [← ker_archimedeanIntegralToQuotient F]
  exact isClosed_singleton.preimage (continuous_archimedeanIntegralToQuotient F)

/-- **The canonical isomorphism `(F∞ × 𝒪̂_F) / 𝓞 F ≃ₜ+ 𝔸[F] / F` (Lemma A.1.2.1 (3)).**
The natural continuous homomorphism `F∞ × 𝒪̂_F → 𝔸[F]` induces an isomorphism of Hausdorff locally
compact abelian groups `(F∞ × 𝒪̂_F) / 𝓞 F ≃ₜ+ 𝔸[F] / F`. -/
def archimedeanIntegralQuotientEquiv :
    (ArchimedeanIntegralProduct F ⧸ integerDiagonalSubgroup F) ≃ₜ+
      (𝔸[F] ⧸ AdeleRing.principalSubgroup (𝓞 F) F) :=
  let hstrict : IsStrictMap (archimedeanIntegralToQuotient F) :=
    (isOpenMap_archimedeanIntegralToQuotient F).isStrictMap
      (continuous_archimedeanIntegralToQuotient F)
  (AddSubgroup.quotientContinuousAddEquivOfEq (ker_archimedeanIntegralToQuotient F).symm).trans
    (ContinuousAddEquiv.quotientKerEquivOfSurjective (archimedeanIntegralToQuotient F)
      hstrict (surjective_archimedeanIntegralToQuotient F))

/-- The quotient `(F∞ × 𝒪̂_F) / 𝓞 F` is Hausdorff (via the topological isomorphism to `𝔸[F] / F`).
-/
instance instT2SpaceArchimedeanIntegralQuotient :
    T2Space (ArchimedeanIntegralProduct F ⧸ integerDiagonalSubgroup F) :=
  let _ := t2Space_quotient_principalSubgroup F
  (archimedeanIntegralQuotientEquiv F).toHomeomorph.isEmbedding.t2Space

/-- Evaluation of `archimedeanIntegralQuotientEquiv` on a coset `[(a_∞, a_f)]`. -/
@[simp]
theorem archimedeanIntegralQuotientEquiv_mk (p : ArchimedeanIntegralProduct F) :
    archimedeanIntegralQuotientEquiv F (p : ArchimedeanIntegralProduct F ⧸
        integerDiagonalSubgroup F) =
      QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 F) F)
        (archimedeanIntegralToAdele F p) := by
  simp [archimedeanIntegralQuotientEquiv]

end ArchimedeanIntegralQuotient

/-! ### Functoriality under field extensions `F' / F` -/

section Functoriality

variable (F F' : Type*) [Field F] [NumberField F] [Field F'] [NumberField F'] [Algebra F F']

/-- The additive group homomorphism `𝔸[F] →+ 𝔸[F']` induced by `adeleExtension`. -/
def adeleExtensionAddHom : 𝔸[F] →+ 𝔸[F'] :=
  (adeleExtension (𝓞 F) F (𝓞 F') F').toAddMonoidHom

@[simp]
theorem adeleExtensionAddHom_apply (a : 𝔸[F]) :
    adeleExtensionAddHom F F' a = adeleExtension (𝓞 F) F (𝓞 F') F' a :=
  (rfl)

/-- `adeleExtensionAddHom` is continuous. -/
@[continuity, fun_prop]
theorem continuous_adeleExtensionAddHom : Continuous (adeleExtensionAddHom F F') :=
  continuous_adeleExtension (𝓞 F) F (𝓞 F') F'

/-- The extension map on finite adeles sends integral finite adeles of `F` into integral finite
adeles of `F'`. -/
theorem finiteAdeleExtension_mem_integralAdeles {a : 𝔸ᶠ[F]}
    (ha : a ∈ FiniteAdeleRing.integralAdeles (𝓞 F) F) :
    finiteAdeleExtension (𝓞 F) F (𝓞 F') F' a ∈ FiniteAdeleRing.integralAdeles (𝓞 F') F' := by
  rw [FiniteAdeleRing.mem_integralAdeles] at ha ⊢
  intro w
  rw [finiteAdeleExtension_apply]
  exact HeightOneSpectrum.adicCompletionExtension_mem_adicCompletionIntegers F F'
    (w.under (𝓞 F)) w ⟨a (w.under (𝓞 F)), ha (w.under (𝓞 F))⟩

/-- The induced continuous additive homomorphism `F∞ × 𝒪̂_F →+ F'∞ × 𝒪̂_{F'}` along a field
extension `F' / F`. -/
def archimedeanIntegralExtension :
    ArchimedeanIntegralProduct F →+ ArchimedeanIntegralProduct F' where
  toFun p :=
    (infiniteAdeleExtension F F' p.1,
      ⟨finiteAdeleExtension (𝓞 F) F (𝓞 F') F' p.2,
        finiteAdeleExtension_mem_integralAdeles F F' p.2.2⟩)
  map_zero' := by
    apply Prod.ext
    · exact map_zero (infiniteAdeleExtension F F')
    · apply Subtype.ext
      exact map_zero (finiteAdeleExtension (𝓞 F) F (𝓞 F') F')
  map_add' p q := by
    apply Prod.ext
    · exact map_add (infiniteAdeleExtension F F') p.1 q.1
    · apply Subtype.ext
      exact map_add (finiteAdeleExtension (𝓞 F) F (𝓞 F') F') p.2.1 q.2.1

@[simp]
theorem archimedeanIntegralExtension_fst (p : ArchimedeanIntegralProduct F) :
    (archimedeanIntegralExtension F F' p).1 = infiniteAdeleExtension F F' p.1 :=
  (rfl)

@[simp]
theorem archimedeanIntegralExtension_snd (p : ArchimedeanIntegralProduct F) :
    ((archimedeanIntegralExtension F F' p).2 : 𝔸ᶠ[F']) =
      finiteAdeleExtension (𝓞 F) F (𝓞 F') F' p.2 :=
  (rfl)

/-- `archimedeanIntegralExtension` is continuous. -/
@[continuity, fun_prop]
theorem continuous_archimedeanIntegralExtension :
    Continuous (archimedeanIntegralExtension F F') := by
  refine Continuous.prodMk ?_ ?_
  · exact (continuous_infiniteAdeleExtension F F').comp continuous_fst
  · exact ((continuous_finiteAdeleExtension (𝓞 F) F (𝓞 F') F').comp
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _

/-- `archimedeanIntegralExtension` commutes with the inclusions into the full adele rings. -/
theorem archimedeanIntegralToAdele_archimedeanIntegralExtension (p : ArchimedeanIntegralProduct F) :
    archimedeanIntegralToAdele F' (archimedeanIntegralExtension F F' p) =
      adeleExtensionAddHom F F' (archimedeanIntegralToAdele F p) := by
  apply Prod.ext
  · rw [archimedeanIntegralToAdele_fst, archimedeanIntegralExtension_fst,
      adeleExtensionAddHom_apply, adeleExtension_fst, archimedeanIntegralToAdele_fst]
  · rw [archimedeanIntegralToAdele_snd, archimedeanIntegralExtension_snd,
      adeleExtensionAddHom_apply, adeleExtension_snd, archimedeanIntegralToAdele_snd]

/-- `adeleExtensionAddHom` maps the principal subgroup `F ⊆ 𝔸[F]` into `F' ⊆ 𝔸[F']`. -/
theorem principalSubgroup_le_comap_adeleExtension :
    AdeleRing.principalSubgroup (𝓞 F) F ≤
      (AdeleRing.principalSubgroup (𝓞 F') F').comap (adeleExtensionAddHom F F') := by
  rintro _ ⟨x, rfl⟩
  exact ⟨algebraMap F F' x, (adeleExtension_algebraMap (𝓞 F) F (𝓞 F') F' x).symm⟩

/-- The induced continuous additive homomorphism `𝔸[F] / F →+ 𝔸[F'] / F'` on adele class groups.
-/
def quotientExtension :
    (𝔸[F] ⧸ AdeleRing.principalSubgroup (𝓞 F) F) →+
      (𝔸[F'] ⧸ AdeleRing.principalSubgroup (𝓞 F') F') :=
  QuotientAddGroup.map (AdeleRing.principalSubgroup (𝓞 F) F)
    (AdeleRing.principalSubgroup (𝓞 F') F') (adeleExtensionAddHom F F')
    (principalSubgroup_le_comap_adeleExtension F F')

@[simp]
theorem quotientExtension_mk (a : 𝔸[F]) :
    quotientExtension F F' (a : 𝔸[F] ⧸ AdeleRing.principalSubgroup (𝓞 F) F) =
      (adeleExtension (𝓞 F) F (𝓞 F') F' a : 𝔸[F'] ⧸ AdeleRing.principalSubgroup (𝓞 F') F') :=
  (rfl)

/-- `quotientExtension` is continuous. -/
@[continuity, fun_prop]
theorem continuous_quotientExtension : Continuous (quotientExtension F F') :=
  (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr <|
    QuotientAddGroup.continuous_mk.comp (continuous_adeleExtensionAddHom F F')

/-- **Functoriality of the short exact sequence (A.1.2.1), left square**:
`adeleExtensionAddHom ∘ ι_F = ι_{F'} ∘ algebraMap F F'`. -/
theorem adeleExtensionAddHom_diagonalAddHom (x : F) :
    adeleExtensionAddHom F F' (diagonalAddHom F x) =
      diagonalAddHom F' (algebraMap F F' x) :=
  adeleExtension_algebraMap (𝓞 F) F (𝓞 F') F' x

/-- **Functoriality of the short exact sequence (A.1.2.1), right square**:
`quotientExtension ∘ mk'_F = mk'_{F'} ∘ adeleExtensionAddHom`. -/
theorem quotientExtension_comp_mk' :
    (quotientExtension F F').comp
        (QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 F) F)) =
      (QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 F') F')).comp
        (adeleExtensionAddHom F F') := by
  ext a
  simp

/-- `archimedeanIntegralExtension` maps the diagonal subgroup `𝓞 F` into `𝓞 F'`. -/
theorem integerDiagonalSubgroup_le_comap_archimedeanIntegralExtension :
    integerDiagonalSubgroup F ≤
      (integerDiagonalSubgroup F').comap (archimedeanIntegralExtension F F') := by
  rintro _ ⟨r, rfl⟩
  refine ⟨algebraMap (𝓞 F) (𝓞 F') r, ?_⟩
  apply Prod.ext
  · change algebraMap F' (InfiniteAdeleRing F') (algebraMap (𝓞 F') F' (algebraMap (𝓞 F) (𝓞 F') r)) =
      infiniteAdeleExtension F F' (algebraMap F (InfiniteAdeleRing F) (algebraMap (𝓞 F) F r))
    rw [infiniteAdeleExtension_algebraMap, ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 F') F',
      IsScalarTower.algebraMap_apply (𝓞 F) F F']
  · apply Subtype.ext
    change algebraMap F' 𝔸ᶠ[F'] (algebraMap (𝓞 F') F' (algebraMap (𝓞 F) (𝓞 F') r)) =
      finiteAdeleExtension (𝓞 F) F (𝓞 F') F' (algebraMap F 𝔸ᶠ[F] (algebraMap (𝓞 F) F r))
    rw [finiteAdeleExtension_algebraMap, ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 F') F',
      IsScalarTower.algebraMap_apply (𝓞 F) F F']

/-- The induced continuous additive homomorphism `(F∞ × 𝒪̂_F) / 𝓞 F →+ (F'∞ × 𝒪̂_{F'}) / 𝓞 F'`. -/
def archimedeanIntegralQuotientExtension :
    (ArchimedeanIntegralProduct F ⧸ integerDiagonalSubgroup F) →+
      (ArchimedeanIntegralProduct F' ⧸ integerDiagonalSubgroup F') :=
  QuotientAddGroup.map (integerDiagonalSubgroup F) (integerDiagonalSubgroup F')
    (archimedeanIntegralExtension F F')
    (integerDiagonalSubgroup_le_comap_archimedeanIntegralExtension F F')

@[simp]
theorem archimedeanIntegralQuotientExtension_mk (p : ArchimedeanIntegralProduct F) :
    archimedeanIntegralQuotientExtension F F'
        (p : ArchimedeanIntegralProduct F ⧸ integerDiagonalSubgroup F) =
      (archimedeanIntegralExtension F F' p :
        ArchimedeanIntegralProduct F' ⧸ integerDiagonalSubgroup F') :=
  (rfl)

/-- `archimedeanIntegralQuotientExtension` is continuous. -/
@[continuity, fun_prop]
theorem continuous_archimedeanIntegralQuotientExtension :
    Continuous (archimedeanIntegralQuotientExtension F F') :=
  (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr <|
    QuotientAddGroup.continuous_mk.comp (continuous_archimedeanIntegralExtension F F')

/-- **Naturality of the isomorphism `(F∞ × 𝒪̂_F) / 𝓞 F ≃ₜ+ 𝔸[F] / F` (A.1.2.2) under field
extensions `F' / F`.** -/
theorem quotientExtension_archimedeanIntegralQuotientEquiv
    (q : ArchimedeanIntegralProduct F ⧸ integerDiagonalSubgroup F) :
    quotientExtension F F' (archimedeanIntegralQuotientEquiv F q) =
      archimedeanIntegralQuotientEquiv F'
        (archimedeanIntegralQuotientExtension F F' q) := by
  obtain ⟨p, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
  simp only [QuotientAddGroup.mk'_apply, archimedeanIntegralQuotientEquiv_mk,
    quotientExtension_mk, archimedeanIntegralQuotientExtension_mk]
  rw [← adeleExtensionAddHom_apply, ← archimedeanIntegralToAdele_archimedeanIntegralExtension]

/-- Identity law for `quotientExtension`. -/
@[simp]
theorem quotientExtension_self :
    quotientExtension F F = AddMonoidHom.id _ := by
  ext a
  simp only [AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply, quotientExtension_mk,
    AddMonoidHom.id_apply]
  congr 1
  exact RingHom.congr_fun (adeleExtension_self (𝓞 F) F) a

/-- Identity law for `archimedeanIntegralQuotientExtension`. -/
@[simp]
theorem archimedeanIntegralQuotientExtension_self :
    archimedeanIntegralQuotientExtension F F = AddMonoidHom.id _ := by
  ext p
  simp only [AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
    archimedeanIntegralQuotientExtension_mk, AddMonoidHom.id_apply]
  congr 1
  apply Prod.ext
  · exact RingHom.congr_fun (infiniteAdeleExtension_self F) p.1
  · apply Subtype.ext
    exact RingHom.congr_fun (finiteAdeleExtension_self (𝓞 F) F) p.2.1

/-- Composition law for `quotientExtension` in a tower `F ⊆ F' ⊆ F''` of number fields. -/
@[simp]
theorem quotientExtension_comp (F'' : Type*) [Field F''] [NumberField F''] [Algebra F' F'']
    [Algebra F F''] [IsScalarTower F F' F''] :
    (quotientExtension F' F'').comp (quotientExtension F F') = quotientExtension F F'' := by
  ext a
  simp only [AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply, quotientExtension_mk]
  congr 1
  exact RingHom.congr_fun (adeleExtension_comp (𝓞 F) F (𝓞 F') F' (𝓞 F'') F'') a

/-- Composition law for `archimedeanIntegralQuotientExtension` in a tower `F ⊆ F' ⊆ F''` of
number fields. -/
@[simp]
theorem archimedeanIntegralQuotientExtension_comp (F'' : Type*) [Field F''] [NumberField F'']
    [Algebra F' F''] [Algebra F F''] [IsScalarTower F F' F''] :
    (archimedeanIntegralQuotientExtension F' F'').comp
        (archimedeanIntegralQuotientExtension F F') =
      archimedeanIntegralQuotientExtension F F'' := by
  ext p
  simp only [AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
    archimedeanIntegralQuotientExtension_mk]
  congr 1
  apply Prod.ext
  · exact RingHom.congr_fun (infiniteAdeleExtension_comp F F' F'') p.1
  · apply Subtype.ext
    exact RingHom.congr_fun
      (finiteAdeleExtension_comp (𝓞 F) F (𝓞 F') F' (𝓞 F'') F'') p.2.1

end Functoriality

section RingHomFunctoriality

variable {F F' : Type*} [Field F] [NumberField F] [Field F'] [NumberField F']

/-- Functoriality of the adele ring along any field homomorphism `f : F →+* F'` of number fields.
-/
def adeleMap (f : F →+* F') : 𝔸[F] →+ 𝔸[F'] :=
  let _ : Algebra F F' := f.toAlgebra
  adeleExtensionAddHom F F'

/-- `adeleMap f` is continuous for any field homomorphism `f : F →+* F'`. -/
@[continuity, fun_prop]
theorem continuous_adeleMap (f : F →+* F') : Continuous (adeleMap f) :=
  let _ : Algebra F F' := f.toAlgebra
  continuous_adeleExtensionAddHom F F'

/-- Functoriality of the adele class group `𝔸[F] / F` along any field homomorphism `f : F →+* F'`.
-/
def quotientMap (f : F →+* F') :
    (𝔸[F] ⧸ AdeleRing.principalSubgroup (𝓞 F) F) →+
      (𝔸[F'] ⧸ AdeleRing.principalSubgroup (𝓞 F') F') :=
  let _ : Algebra F F' := f.toAlgebra
  quotientExtension F F'

/-- `quotientMap f` coincides with `quotientExtension F F'` for the algebra structure `f.toAlgebra`.
-/
theorem quotientMap_eq_quotientExtension (f : F →+* F') :
    let _ : Algebra F F' := f.toAlgebra
    quotientMap f = quotientExtension F F' :=
  (rfl)

/-- `quotientMap f` is continuous for any field homomorphism `f : F →+* F'`. -/
@[continuity, fun_prop]
theorem continuous_quotientMap (f : F →+* F') : Continuous (quotientMap f) :=
  let _ : Algebra F F' := f.toAlgebra
  continuous_quotientExtension F F'

/-- Functoriality of `(F∞ × 𝒪̂_F) / 𝓞 F` along any field homomorphism `f : F →+* F'`. -/
def archimedeanIntegralQuotientMap (f : F →+* F') :
    (ArchimedeanIntegralProduct F ⧸ integerDiagonalSubgroup F) →+
      (ArchimedeanIntegralProduct F' ⧸ integerDiagonalSubgroup F') :=
  let _ : Algebra F F' := f.toAlgebra
  archimedeanIntegralQuotientExtension F F'

/-- `archimedeanIntegralQuotientMap f` is continuous for any field homomorphism `f : F →+* F'`. -/
@[continuity, fun_prop]
theorem continuous_archimedeanIntegralQuotientMap (f : F →+* F') :
    Continuous (archimedeanIntegralQuotientMap f) :=
  let _ : Algebra F F' := f.toAlgebra
  continuous_archimedeanIntegralQuotientExtension F F'

/-- **Functoriality of the short exact sequence (A.1.2.1) for an arbitrary field homomorphism
`f : F →+* F'`**: both squares commute (`adeleMap f ∘ ι_F = ι_{F'} ∘ f` and
`quotientMap f ∘ mk'_F = mk'_{F'} ∘ adeleMap f`). -/
theorem isSES_naturality (f : F →+* F') :
    (∀ x : F, adeleMap f (diagonalAddHom F x) = diagonalAddHom F' (f x)) ∧
    (quotientMap f).comp (QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 F) F)) =
      (QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 F') F')).comp (adeleMap f) :=
  let _ : Algebra F F' := f.toAlgebra
  ⟨fun x ↦ adeleExtensionAddHom_diagonalAddHom F F' x, quotientExtension_comp_mk' F F'⟩

/-- **Naturality of the isomorphism `(F∞ × 𝒪̂_F) / 𝓞 F ≃ₜ+ 𝔸[F] / F` (A.1.2.2) for an arbitrary
field homomorphism `f : F →+* F'`.** -/
theorem quotientMap_archimedeanIntegralQuotientEquiv (f : F →+* F')
    (q : ArchimedeanIntegralProduct F ⧸ integerDiagonalSubgroup F) :
    quotientMap f (archimedeanIntegralQuotientEquiv F q) =
      archimedeanIntegralQuotientEquiv F' (archimedeanIntegralQuotientMap f q) :=
  let _ : Algebra F F' := f.toAlgebra
  quotientExtension_archimedeanIntegralQuotientEquiv F F' q

/-- Identity law for `quotientMap`: `quotientMap (RingHom.id F) = id`. -/
@[simp]
theorem quotientMap_id : quotientMap (RingHom.id F) = AddMonoidHom.id _ :=
  let _ : Algebra F F := (RingHom.id F).toAlgebra
  quotientExtension_self F

/-- Composition law for `quotientMap`:
`quotientMap (g.comp f) = (quotientMap g).comp (quotientMap f)`. -/
@[simp]
theorem quotientMap_comp {F'' : Type*} [Field F''] [NumberField F'']
    (f : F →+* F') (g : F' →+* F'') :
    quotientMap (g.comp f) = (quotientMap g).comp (quotientMap f) :=
  let _ : Algebra F F' := f.toAlgebra
  let _ : Algebra F' F'' := g.toAlgebra
  let _ : Algebra F F'' := (g.comp f).toAlgebra
  have _ : IsScalarTower F F' F'' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  (quotientExtension_comp F F' F'').symm

/-- Identity law for `archimedeanIntegralQuotientMap`. -/
@[simp]
theorem archimedeanIntegralQuotientMap_id :
    archimedeanIntegralQuotientMap (RingHom.id F) = AddMonoidHom.id _ :=
  let _ : Algebra F F := (RingHom.id F).toAlgebra
  archimedeanIntegralQuotientExtension_self F

/-- Composition law for `archimedeanIntegralQuotientMap`. -/
@[simp]
theorem archimedeanIntegralQuotientMap_comp {F'' : Type*} [Field F''] [NumberField F'']
    (f : F →+* F') (g : F' →+* F'') :
    archimedeanIntegralQuotientMap (g.comp f) =
      (archimedeanIntegralQuotientMap g).comp (archimedeanIntegralQuotientMap f) :=
  let _ : Algebra F F' := f.toAlgebra
  let _ : Algebra F' F'' := g.toAlgebra
  let _ : Algebra F F'' := (g.comp f).toAlgebra
  have _ : IsScalarTower F F' F'' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  (archimedeanIntegralQuotientExtension_comp F F' F'').symm

end RingHomFunctoriality

end NumberField.AdeleRing
