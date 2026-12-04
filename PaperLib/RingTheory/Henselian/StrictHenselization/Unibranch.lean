module

public import Mathlib.FieldTheory.SeparableDegree
public import TauCeti.RingTheory.LocalRing.Unibranch
public import TauCeti.RingTheory.StrictHenselization.Henselian

import PaperLib.RingTheory.Henselization.Normal.Basic
import PaperLib.RingTheory.Henselization.Normal.Unibranch
import PaperLib.RingTheory.Henselization.Normal.Witness
import PaperLib.RingTheory.Henselian.StrictHenselization.Reduced
import PaperLib.RingTheory.Henselian.StrictHenselization.Transitivity
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.TensorProduct.Nontrivial
import TauCeti.RingTheory.Etale.Galois
import TauCeti.RingTheory.Etale.Normal
import TauCeti.RingTheory.Etale.Splitting
import TauCeti.RingTheory.Henselian.Integral
import TauCeti.RingTheory.StrictHenselization.Etale
import TauCeti.RingTheory.StrictHenselization.IndEtale
import TauCeti.RingTheory.StrictHenselization.Lift
import TauCeti.RingTheory.StrictHenselization.Map
import TauCeti.RingTheory.StrictHenselization.MaximalIdeal
import TauCeti.RingTheory.StrictHenselization.ResidueField

/-!
# Grothendieck's Geometric Unibranch Criterion via Strict Henselization

For any local ring `R`, this module establishes Grothendieck's characterization of geometric
unibranchness (`IsLocalRing.IsGeometricallyUnibranch R`) via the strict henselization, together
with strictly Henselian unibranch equivalences and permanence along separable residue extensions:

1. **Strictly Henselian local rings and reduction invariance**: Without Noetherian hypotheses, a
   strictly Henselian local ring `A` (`HenselianLocalRing A` with `IsSepClosed (ResidueField A)`)
   is geometrically unibranch if and only if it is unibranch, if and only if `A ⧸ nilradical A` is
   an integral domain
   (`PaperLib.IsLocalRing.isGeometricallyUnibranch_iff_isUnibranch_of_isSepClosed`,
   `PaperLib.IsLocalRing.isGeometricallyUnibranch_iff_isDomain_quotient_nilradical_of_isSepClosed`).
   A local ring `R` is geometrically unibranch if and only if its reduction `R ⧸ nilradical R` is
   geometrically unibranch
   (`PaperLib.IsLocalRing.isGeometricallyUnibranch_quotient_nilradical_iff`).
2. **Grothendieck's geometric unibranch criterion**: Without Noetherian hypotheses, for any local
   ring `R` and separably closed separable algebraic extension `Ω` of `ResidueField R`, `R` is
   geometrically unibranch if and only if `algebra R Ω ⧸ nilradical (algebra R Ω)` is an integral
   domain
   (`PaperLib.StrictHenselization.isGeometricallyUnibranch_iff_isDomain_quotient_nilradical`),
   and for reduced `R` if and only if `algebra R Ω` is an integral domain
   (`PaperLib.StrictHenselization.isGeometricallyUnibranch_iff_isDomain_of_isReduced`, Stacks Tag
   06DM). Moreover, `algebra R E` stays geometrically unibranch for every separable algebraic
   extension `E` of `ResidueField R`
   (`PaperLib.StrictHenselization.isGeometricallyUnibranch_algebra`).

## Main results

- `PaperLib.IsLocalRing.isGeometricallyUnibranch_iff_isUnibranch_of_isSepClosed`,
  `PaperLib.IsLocalRing.isGeometricallyUnibranch_iff_isDomain_quotient_nilradical_of_isSepClosed`,
  `PaperLib.IsLocalRing.IsGeometricallyUnibranch.of_henselianLocalRing_of_isSepClosed`,
  `PaperLib.IsLocalRing.isGeometricallyUnibranch_quotient_nilradical_iff`: strictly Henselian
  equivalences and reduction invariance of geometric unibranchness.
- `PaperLib.StrictHenselization.isDomain_quotient_nilradical_of_isGeometricallyUnibranch`,
  `PaperLib.StrictHenselization.isDomain_of_isGeometricallyUnibranch_of_isReduced`,
  `PaperLib.StrictHenselization.isGeometricallyUnibranch_iff_isDomain_quotient_nilradical`,
  `PaperLib.StrictHenselization.isGeometricallyUnibranch_iff_isDomain_of_isReduced`,
  `PaperLib.StrictHenselization.isGeometricallyUnibranch_algebra`,
  `PaperLib.StrictHenselization.isUnibranch_algebra_iff_isGeometricallyUnibranch`,
  `PaperLib.StrictHenselization.isGeometricallyUnibranch_algebra_iff`: Grothendieck's geometric
  unibranch criterion and permanence along separable residue extensions.

## References

- Michel Raynaud, *Anneaux locaux henséliens*, Lecture Notes in Mathematics 169, Springer, 1970
  (DOI: 10.1007/bfb0069571).
- Siegfried Bosch, Werner Lütkebohmert, Michel Raynaud, *Néron Models*, Springer, 1990
  (DOI: 10.1007/978-3-642-51438-8).
- Alexander Grothendieck, Jean Dieudonné, *Éléments de géométrie algébrique: I. Le langage des
  schémas*, Grundlehren der mathematischen Wissenschaften 166, Springer, 1971
  (ISBN: 978-3-540-05113-8).
- Hideyuki Matsumura, *Commutative Ring Theory*, Cambridge Studies in Advanced Mathematics 8,
  Cambridge University Press, 1987 (DOI: 10.1017/cbo9781139171762).
-/

public section

open _root_.IsLocalRing
open scoped Polynomial TensorProduct nonZeroDivisors

universe u

/-! ### Strictly Henselian local rings and reduction invariance of geometric unibranchness -/

namespace PaperLib.IsLocalRing

private theorem isPurelyInseparable_of_ringEquiv_comm {F₁ E₁ F₂ E₂ : Type*}
    [Field F₁] [Field E₁] [Algebra F₁ E₁] [Field F₂] [Field E₂] [Algebra F₂ E₂]
    (eF : F₁ ≃+* F₂) (eE : E₁ ≃+* E₂)
    (hcomm : ∀ x : F₁, eE (algebraMap F₁ E₁ x) = algebraMap F₂ E₂ (eF x))
    [h : IsPurelyInseparable F₁ E₁] : IsPurelyInseparable F₂ E₂ := by
  obtain ⟨q, _⟩ := ExpChar.exists F₁
  have : ExpChar F₂ q := expChar_of_injective_ringHom eF.toRingHom.injective q
  rw [isPurelyInseparable_iff_pow_mem F₁ q] at h
  rw [isPurelyInseparable_iff_pow_mem F₂ q]
  intro x
  obtain ⟨n, y, hy⟩ := h (eE.symm x)
  exact ⟨n, eF y, by rw [← hcomm, ← eE.eq_symm_apply, map_pow, hy]⟩

section StrictlyHenselian

/-- A strictly Henselian local ring `A` is geometrically unibranch iff it is unibranch. -/
theorem isGeometricallyUnibranch_iff_isUnibranch_of_isSepClosed
    (A : Type u) [CommRing A] [HenselianLocalRing A] [IsSepClosed (ResidueField A)] :
    IsGeometricallyUnibranch A ↔ IsUnibranch A := by
  refine ⟨fun h ↦ h.toIsUnibranch, fun hUni ↦ ?_⟩
  have := hUni
  let B := A ⧸ nilradical A
  let A' := integralClosure B (FractionRing B)
  refine { toIsUnibranch := hUni, isPurelyInseparable := ?_ }
  refine ⟨⟨fun y ↦ ?_⟩, fun y hy ↦ Algebra.mem_bot.mp (IsSeparable.mem_bot_of_isSepClosed hy)⟩
  obtain ⟨a', rfl⟩ := residue_surjective y
  have ha'_int : IsIntegral A a' :=
    isIntegral_trans (A := B) a' (Algebra.IsIntegral.isIntegral a')
  exact (ha'_int.map (IsScalarTower.toAlgHom A A' (ResidueField A'))).tower_top

/-- A strictly Henselian local ring `A` is geometrically unibranch iff `A ⧸ nilradical A` is an
integral domain. -/
theorem isGeometricallyUnibranch_iff_isDomain_quotient_nilradical_of_isSepClosed
    (A : Type u) [CommRing A] [HenselianLocalRing A] [IsSepClosed (ResidueField A)] :
    IsGeometricallyUnibranch A ↔ IsDomain (A ⧸ nilradical A) :=
  (isGeometricallyUnibranch_iff_isUnibranch_of_isSepClosed A).trans
    ⟨fun h ↦ h.isDomain,
      fun _ ↦ IsUnibranch.of_henselianLocalRing_of_isDomain_quotient_nilradical A⟩

/-- Every strictly Henselian local integral domain is geometrically unibranch. -/
theorem IsGeometricallyUnibranch.of_henselianLocalRing_of_isSepClosed
    (A : Type u) [CommRing A] [HenselianLocalRing A] [IsSepClosed (ResidueField A)]
    [IsDomain A] : IsGeometricallyUnibranch A :=
  have := IsUnibranch.of_henselianLocalRing A
  (isGeometricallyUnibranch_iff_isUnibranch_of_isSepClosed A).mpr inferInstance

end StrictlyHenselian

section ReductionInvariance

private noncomputable def residueFieldQuotientNilradicalEquiv (R : Type*) [CommRing R]
    [IsLocalRing R] :
    have : Nontrivial (R ⧸ nilradical R) := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ by
      obtain ⟨n, hn⟩ := mem_nilradical.mp (htop ▸ Submodule.mem_top : (1 : R) ∈ nilradical R)
      exact one_ne_zero (by rwa [one_pow] at hn)
    have : IsLocalRing (R ⧸ nilradical R) :=
      .of_surjective' (Ideal.Quotient.mk (nilradical R)) Ideal.Quotient.mk_surjective
    ResidueField R ≃+* ResidueField (R ⧸ nilradical R) := by
  have : Nontrivial (R ⧸ nilradical R) := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ by
    obtain ⟨n, hn⟩ := mem_nilradical.mp (htop ▸ Submodule.mem_top : (1 : R) ∈ nilradical R)
    exact one_ne_zero (by rwa [one_pow] at hn)
  have : IsLocalRing (R ⧸ nilradical R) :=
    .of_surjective' (Ideal.Quotient.mk (nilradical R)) Ideal.Quotient.mk_surjective
  have : IsLocalHom (Ideal.Quotient.mk (nilradical R)) :=
    .of_surjective _ Ideal.Quotient.mk_surjective
  refine RingEquiv.ofBijective (ResidueField.map (Ideal.Quotient.mk (nilradical R)))
    ⟨RingHom.injective _, fun y ↦ ?_⟩
  obtain ⟨b, rfl⟩ := residue_surjective y
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact ⟨residue R r, ResidueField.map_residue (Ideal.Quotient.mk (nilradical R)) r⟩

private noncomputable def integralClosureQuotientNilradicalEquiv
    (R : Type*) [CommRing R] [IsDomain (R ⧸ nilradical R)]
    [IsDomain ((R ⧸ nilradical R) ⧸ nilradical (R ⧸ nilradical R))] :
    integralClosure (R ⧸ nilradical R) (FractionRing (R ⧸ nilradical R)) ≃+*
      integralClosure ((R ⧸ nilradical R) ⧸ nilradical (R ⧸ nilradical R))
        (FractionRing ((R ⧸ nilradical R) ⧸ nilradical (R ⧸ nilradical R))) := by
  let B := R ⧸ nilradical R
  let eRed : B ≃+* B ⧸ nilradical B :=
    (RingEquiv.quotientBot B).symm.trans (Ideal.quotEquivOfEq (nilradical_eq_zero B).symm)
  have hSub : Submonoid.map eRed.toMonoidHom B⁰ = (B ⧸ nilradical B)⁰ := by
    ext b
    rw [Submonoid.mem_map]
    exact ⟨fun ⟨a, ha, h⟩ ↦ h ▸ mem_nonZeroDivisors_iff_ne_zero.mpr
      (by simpa using mem_nonZeroDivisors_iff_ne_zero.mp ha), fun hb ↦
      ⟨eRed.symm b, mem_nonZeroDivisors_iff_ne_zero.mpr
        (by simpa using mem_nonZeroDivisors_iff_ne_zero.mp hb), eRed.apply_symm_apply b⟩⟩
  let eFrac : FractionRing B ≃+* FractionRing (B ⧸ nilradical B) :=
    IsLocalization.ringEquivOfRingEquiv (FractionRing B) (FractionRing (B ⧸ nilradical B))
      eRed hSub
  have hcomp : (algebraMap (B ⧸ nilradical B) (FractionRing (B ⧸ nilradical B))).comp
      eRed.toRingHom = eFrac.toRingHom.comp (algebraMap B (FractionRing B)) :=
    RingHom.ext fun x ↦ (IsLocalization.ringEquivOfRingEquiv_eq hSub x).symm
  have hcompSymm : (algebraMap B (FractionRing B)).comp eRed.symm.toRingHom =
      eFrac.symm.toRingHom.comp
        (algebraMap (B ⧸ nilradical B) (FractionRing (B ⧸ nilradical B))) :=
    RingHom.ext fun y ↦ eFrac.injective <| by
      simpa using IsLocalization.ringEquivOfRingEquiv_eq hSub (eRed.symm y)
  exact
    { toFun x := ⟨eFrac x.1, x.2.map_of_comp_eq eRed.toRingHom eFrac.toRingHom hcomp⟩
      invFun y :=
        ⟨eFrac.symm y.1, y.2.map_of_comp_eq eRed.symm.toRingHom eFrac.symm.toRingHom hcompSymm⟩
      left_inv x := Subtype.ext (eFrac.symm_apply_apply x.1)
      right_inv y := Subtype.ext (eFrac.apply_symm_apply y.1)
      map_mul' x y := Subtype.ext (map_mul eFrac x.1 y.1)
      map_add' x y := Subtype.ext (map_add eFrac x.1 y.1) }

/-- A local ring `R` is geometrically unibranch iff its reduction `R ⧸ nilradical R` (equipped
with its quotient local ring structure) is geometrically unibranch. -/
@[simp]
theorem isGeometricallyUnibranch_quotient_nilradical_iff (R : Type*) [CommRing R]
    [IsLocalRing R] :
    have : Nontrivial (R ⧸ nilradical R) := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ by
      obtain ⟨n, hn⟩ := mem_nilradical.mp (htop ▸ Submodule.mem_top : (1 : R) ∈ nilradical R)
      exact one_ne_zero (by rwa [one_pow] at hn)
    have : IsLocalRing (R ⧸ nilradical R) :=
      .of_surjective' (Ideal.Quotient.mk (nilradical R)) Ideal.Quotient.mk_surjective
    IsGeometricallyUnibranch (R ⧸ nilradical R) ↔ IsGeometricallyUnibranch R := by
  have : Nontrivial (R ⧸ nilradical R) := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ by
    obtain ⟨n, hn⟩ := mem_nilradical.mp (htop ▸ Submodule.mem_top : (1 : R) ∈ nilradical R)
    exact one_ne_zero (by rwa [one_pow] at hn)
  have : IsLocalRing (R ⧸ nilradical R) :=
    .of_surjective' (Ideal.Quotient.mk (nilradical R)) Ideal.Quotient.mk_surjective
  let B := R ⧸ nilradical R
  have : IsLocalHom (Ideal.Quotient.mk (nilradical R)) :=
    .of_surjective _ Ideal.Quotient.mk_surjective
  let eResBase := residueFieldQuotientNilradicalEquiv R
  refine ⟨fun hB ↦ ?_, fun hR ↦ ?_⟩
  · have hUniR : IsUnibranch R := (isUnibranch_quotient_nilradical_iff R).mp hB.toIsUnibranch
    let fInt := integralClosureQuotientNilradicalEquiv R
    refine { toIsUnibranch := hUniR, isPurelyInseparable := ?_ }
    refine isPurelyInseparable_of_ringEquiv_comm eResBase.symm
      (ResidueField.mapEquiv fInt.symm) fun x ↦ ?_
    obtain ⟨b, rfl⟩ := residue_surjective x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hr : eResBase.symm (residue B (Ideal.Quotient.mk (nilradical R) r)) = residue R r :=
      eResBase.injective (by rw [eResBase.apply_symm_apply]; exact ResidueField.map_residue _ r)
    rw [hr]
    change (ResidueField.mapEquiv fInt.symm)
        (ResidueField.map (algebraMap B _) (residue B (Ideal.Quotient.mk (nilradical R) r))) =
      ResidueField.map (algebraMap R _) (residue R r)
    simp only [ResidueField.mapEquiv_apply, ResidueField.map_residue]
    exact congrArg _ (fInt.injective <| (fInt.apply_symm_apply _).trans
      (Subtype.ext (IsLocalization.ringEquivOfRingEquiv_eq _
        (Ideal.Quotient.mk (nilradical R) r))).symm)
  · have hUniB : IsUnibranch B := (isUnibranch_quotient_nilradical_iff R).mpr hR.toIsUnibranch
    let fInt := integralClosureQuotientNilradicalEquiv R
    refine { toIsUnibranch := hUniB, isPurelyInseparable := ?_ }
    refine isPurelyInseparable_of_ringEquiv_comm eResBase (ResidueField.mapEquiv fInt) fun x ↦ ?_
    obtain ⟨r, rfl⟩ := residue_surjective x
    have hr : eResBase (residue R r) = residue B (Ideal.Quotient.mk (nilradical R) r) :=
      ResidueField.map_residue (Ideal.Quotient.mk (nilradical R)) r
    rw [hr]
    change (ResidueField.mapEquiv fInt) (ResidueField.map (algebraMap R _) (residue R r)) =
      ResidueField.map (algebraMap B _) (residue B (Ideal.Quotient.mk (nilradical R) r))
    simp only [ResidueField.mapEquiv_apply, ResidueField.map_residue]
    exact congrArg _ (Subtype.ext
      (IsLocalization.ringEquivOfRingEquiv_eq _ (Ideal.Quotient.mk (nilradical R) r)))

end ReductionInvariance

end PaperLib.IsLocalRing

/-! ### Grothendieck's geometric unibranch criterion via strict henselization -/

namespace PaperLib.StrictHenselization

open TauCeti.StrictHenselization

private theorem isLocalHom_of_isIntegral {R S : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [Nontrivial S] [Algebra R S] [Algebra.IsIntegral R S] :
    IsLocalHom (algebraMap R S) := ⟨fun r hr ↦ by
  by_contra hnr
  have hrm : r ∈ maximalIdeal R := (mem_maximalIdeal r).mpr (mem_nonunits_iff.mpr hnr)
  obtain ⟨M, hM⟩ := Ideal.exists_maximal S
  have hMR : M.under R = maximalIdeal R :=
    eq_maximalIdeal (M.isMaximal_under_of_isIntegral_of_isMaximal (R := R))
  exact hM.ne_top (M.eq_top_of_isUnit_mem (by change r ∈ M.under R; rwa [hMR]) hr)⟩

section GeometricallyUnibranch

private theorem isLocalRing_tensor_of_isPurelyInseparable (k k' F : Type*)
    [Field k] [Field k'] [Algebra k k'] [IsPurelyInseparable k k'] [Field F] [Algebra k F] :
    IsLocalRing (k' ⊗[k] F) := by
  have : Nontrivial (k' ⊗[k] F) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain k k' F
      (algebraMap k k').injective (algebraMap k F).injective
  obtain ⟨q, _⟩ := ExpChar.exists k
  have : ExpChar (k' ⊗[k] F) q :=
    expChar_of_injective_algebraMap (algebraMap k (k' ⊗[k] F)).injective q
  refine _root_.IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun z ↦ ?_
  have hpow : ∀ t : k' ⊗[k] F, ∃ N : ℕ, ∃ c : F, t ^ q ^ N = 1 ⊗ₜ[k] c := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul y c =>
      obtain ⟨n, a, ha⟩ := IsPurelyInseparable.pow_mem k q y
      refine ⟨n, algebraMap k F a * c ^ q ^ n, ?_⟩
      calc (y ⊗ₜ[k] c) ^ q ^ n
        _ = (y ^ q ^ n) ⊗ₜ[k] (c ^ q ^ n) := Algebra.TensorProduct.tmul_pow _ _ _
        _ = (a • (1 : k')) ⊗ₜ[k] (c ^ q ^ n) := by rw [← ha, Algebra.smul_def, mul_one]
        _ = 1 ⊗ₜ[k] (algebraMap k F a * c ^ q ^ n) := by
            rw [TensorProduct.smul_tmul, Algebra.smul_def]
    | add t₁ t₂ ih₁ ih₂ =>
      obtain ⟨N₁, c₁, hc₁⟩ := ih₁
      obtain ⟨N₂, c₂, hc₂⟩ := ih₂
      refine ⟨N₁ + N₂, c₁ ^ q ^ N₂ + c₂ ^ q ^ N₁, ?_⟩
      have h₁ : t₁ ^ q ^ (N₁ + N₂) = 1 ⊗ₜ[k] (c₁ ^ q ^ N₂) := by
        rw [pow_add, pow_mul, hc₁, Algebra.TensorProduct.tmul_pow, one_pow]
      have h₂ : t₂ ^ q ^ (N₁ + N₂) = 1 ⊗ₜ[k] (c₂ ^ q ^ N₁) := by
        rw [add_comm N₁ N₂, pow_add, pow_mul, hc₂, Algebra.TensorProduct.tmul_pow, one_pow]
      rw [add_pow_expChar_pow, h₁, h₂, TensorProduct.tmul_add]
  obtain ⟨N, c, hc⟩ := hpow z
  by_cases hc0 : c = 0
  · exact Or.inr (IsNilpotent.isUnit_one_sub ⟨q ^ N, by rw [hc, hc0, TensorProduct.tmul_zero]⟩)
  · left
    have hu : IsUnit ((1 : k') ⊗ₜ[k] c) :=
      (IsUnit.mk0 c hc0).map Algebra.TensorProduct.includeRight.toRingHom
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (expChar_pow_pos k q N).ne'
    rw [← hc, hm, pow_succ'] at hu
    exact isUnit_of_mul_isUnit_left hu

private theorem isLocalRing_tensor_of_isIntegral_of_isPurelyInseparable
    (R H R' : Type u) [CommRing R] [IsLocalRing R]
    [CommRing H] [IsLocalRing H] [Algebra R H] [IsLocalHom (algebraMap R H)]
    [CommRing R'] [IsLocalRing R'] [Algebra R R'] [Algebra.IsIntegral R R']
    [IsLocalHom (algebraMap R R')] [IsPurelyInseparable (ResidueField R) (ResidueField R')] :
    IsLocalRing (H ⊗[R] R') := by
  let S₀ := ResidueField R' ⊗[ResidueField R] ResidueField H
  have : IsLocalRing S₀ :=
    isLocalRing_tensor_of_isPurelyInseparable (ResidueField R) (ResidueField R') (ResidueField H)
  let πl : H →ₐ[R] S₀ :=
    (Algebra.TensorProduct.includeRight (R := ResidueField R) (A := ResidueField R')
      (B := ResidueField H)).restrictScalars R |>.comp (IsScalarTower.toAlgHom R H (ResidueField H))
  let πr : R' →ₐ[R] S₀ :=
    (Algebra.TensorProduct.includeLeft (R := ResidueField R) (S := ResidueField R)
      (A := ResidueField R') (B := ResidueField H)).restrictScalars R |>.comp
      (IsScalarTower.toAlgHom R R' (ResidueField R'))
  let π : H ⊗[R] R' →+* S₀ := (Algebra.TensorProduct.productMap πl πr).toRingHom
  have hπ_surj : Function.Surjective π := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      obtain ⟨r', rfl⟩ := residue_surjective x
      obtain ⟨h, rfl⟩ := residue_surjective y
      refine ⟨h ⊗ₜ[R] r', ?_⟩
      change Algebra.TensorProduct.productMap πl πr (h ⊗ₜ[R] r') = _
      rw [Algebra.TensorProduct.productMap_apply_tmul]
      change ((1 : ResidueField R') ⊗ₜ[ResidueField R] residue H h) *
        (residue R' r' ⊗ₜ[ResidueField R] (1 : ResidueField H)) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    | add z₁ z₂ ih₁ ih₂ =>
      obtain ⟨t₁, rfl⟩ := ih₁
      obtain ⟨t₂, rfl⟩ := ih₂
      exact ⟨t₁ + t₂, map_add π t₁ t₂⟩
  let J : Ideal (H ⊗[R] R') := (maximalIdeal H).map (algebraMap H (H ⊗[R] R')) ⊔
    (maximalIdeal R').map Algebra.TensorProduct.includeRight.toRingHom
  let iR' : ResidueField R' →+* (H ⊗[R] R') ⧸ J :=
    Ideal.Quotient.lift (maximalIdeal R')
      ((Ideal.Quotient.mk J).comp Algebra.TensorProduct.includeRight.toRingHom)
      fun x hx ↦
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hx))
  let iH : ResidueField H →+* (H ⊗[R] R') ⧸ J :=
    Ideal.Quotient.lift (maximalIdeal H)
      ((Ideal.Quotient.mk J).comp (algebraMap H (H ⊗[R] R')))
      fun y hy ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hy))
  let _ : Algebra (ResidueField R) ((H ⊗[R] R') ⧸ J) :=
    (iR'.comp (algebraMap (ResidueField R) (ResidueField R'))).toAlgebra
  let iR'Alg : ResidueField R' →ₐ[ResidueField R] (H ⊗[R] R') ⧸ J := { iR' with commutes' _ := rfl }
  let iHAlg : ResidueField H →ₐ[ResidueField R] (H ⊗[R] R') ⧸ J :=
    { iH with
      commutes' k := by
        obtain ⟨r, rfl⟩ := residue_surjective k
        change iH (algebraMap R (ResidueField H) r) = iR' (algebraMap R (ResidueField R') r)
        rw [IsScalarTower.algebraMap_apply R H (ResidueField H),
          IsScalarTower.algebraMap_apply R R' (ResidueField R'),
          ResidueField.algebraMap_eq, ResidueField.algebraMap_eq]
        change Ideal.Quotient.mk J (algebraMap H (H ⊗[R] R') (algebraMap R H r)) =
          Ideal.Quotient.mk J (Algebra.TensorProduct.includeRight (algebraMap R R' r))
        rw [← IsScalarTower.algebraMap_apply R H (H ⊗[R] R')]
        exact congrArg (Ideal.Quotient.mk J)
          ((Algebra.TensorProduct.includeRight (R := R) (A := H) (B := R')).commutes r).symm }
  let ψ : S₀ →+* (H ⊗[R] R') ⧸ J := (Algebra.TensorProduct.productMap iR'Alg iHAlg).toRingHom
  have hψπ (t : H ⊗[R] R') : ψ (π t) = Ideal.Quotient.mk J t := by
    induction t using TensorProduct.inductionOn with
    | tmul y x =>
      change Algebra.TensorProduct.productMap iR'Alg iHAlg
        (Algebra.TensorProduct.productMap πl πr (y ⊗ₜ[R] x)) = _
      rw [Algebra.TensorProduct.productMap_apply_tmul]
      change Algebra.TensorProduct.productMap iR'Alg iHAlg
        (((1 : ResidueField R') ⊗ₜ[ResidueField R] residue H y) *
          (residue R' x ⊗ₜ[ResidueField R] (1 : ResidueField H))) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
        Algebra.TensorProduct.productMap_apply_tmul]
      change Ideal.Quotient.mk J ((1 : H) ⊗ₜ[R] x) * Ideal.Quotient.mk J (y ⊗ₜ[R] (1 : R')) = _
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    | add t₁ t₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, map_add]
  have hJ_le_jac : J ≤ Ring.jacobson (H ⊗[R] R') := by
    rw [← Ideal.jacobson_bot, Ideal.jacobson]
    refine le_sInf fun M ⟨_, hM⟩ ↦ sup_le ?_ ?_
    · have : M.IsMaximal := hM
      rw [Ideal.map_le_iff_le_comap]
      exact (eq_maximalIdeal (M.isMaximal_under_of_isIntegral_of_isMaximal (R := H))).ge
    · have : M.IsMaximal := hM
      have hMH : M.comap (algebraMap H (H ⊗[R] R')) = maximalIdeal H :=
        eq_maximalIdeal (M.isMaximal_under_of_isIntegral_of_isMaximal (R := H))
      have hMR : M.comap (algebraMap R (H ⊗[R] R')) = maximalIdeal R := by
        rw [IsScalarTower.algebraMap_eq R H (H ⊗[R] R'), ← Ideal.comap_comap, hMH,
          maximalIdeal_comap (algebraMap R H)]
      let inclR' : R' →+* H ⊗[R] R' := Algebra.TensorProduct.includeRight.toRingHom
      have : (M.comap inclR').IsPrime := Ideal.comap_isPrime _ M
      have hMR'_over : (M.comap inclR').under R = maximalIdeal R := by
        ext r
        have hcomm := (Algebra.TensorProduct.includeRight (R := R) (A := H) (B := R')).commutes r
        simpa [Ideal.mem_comap, inclR', hcomm] using congrArg (r ∈ ·) hMR
      rw [Ideal.map_le_iff_le_comap]
      exact (eq_maximalIdeal (Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := R) _
        (by rw [hMR'_over]; exact maximalIdeal.isMaximal R))).ge
  have : IsLocalHom π := ⟨fun t ht ↦ by
    obtain ⟨s, hs⟩ := hπ_surj ↑ht.unit⁻¹
    have hmem : t * s - 1 ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp <| (hψπ (t * s - 1)).symm.trans
      (by rw [map_sub, map_mul, map_one, hs, ht.mul_val_inv, sub_self, map_zero])
    have hu := Ring.mem_jacobson_iff.mp (hJ_le_jac hmem) 1
    exact isUnit_of_mul_isUnit_left (by simpa using hu : IsUnit (t * s))⟩
  exact π.domain_isLocalRing

private noncomputable def integralClosureDomainEquivReduction (R : Type u)
    [CommRing R] [IsDomain R] :
    integralClosure R (FractionRing R) ≃ₐ[R]
      (integralClosure (R ⧸ nilradical R) (FractionRing (R ⧸ nilradical R))).restrictScalars R := by
  let Rred := R ⧸ nilradical R
  have hN : nilradical R = ⊥ := nilradical_eq_zero R
  have : (nilradical R).IsPrime := hN ▸ Ideal.isPrime_bot
  let eR : R ≃+* Rred := (RingEquiv.quotientBot R).symm.trans (Ideal.quotEquivOfEq hN.symm)
  have : IsFractionRing R (FractionRing Rred) := by
    convert (IsFractionRing.isFractionRing_iff_of_base_ringEquiv
      (S := FractionRing Rred) eR.symm).mp inferInstance
    exact Algebra.algebra_ext _ _ fun a ↦ IsScalarTower.algebraMap_apply R Rred _ a
  have hint : (integralClosure Rred (FractionRing Rred)).restrictScalars R =
      integralClosure R (FractionRing Rred) :=
    Subalgebra.ext fun x ↦ ⟨fun hx ↦ isIntegral_trans x hx, fun hx ↦ hx.tower_top⟩
  exact (FractionRing.algEquiv R (FractionRing Rred)).mapIntegralClosure.trans
    (Subalgebra.equivOfEq _ _ hint.symm)

private theorem isPurelyInseparable_integralClosure_of_isDomain (R : Type u)
    [CommRing R] [IsLocalRing R] [IsDomain R] [IsGeometricallyUnibranch R] :
    have : IsLocalRing (integralClosure R (FractionRing R)) :=
      (isUnibranch_iff_isLocalRing_integralClosure (A := R)).mp inferInstance
    IsPurelyInseparable (ResidueField R) (ResidueField (integralClosure R (FractionRing R))) := by
  intro _
  let Rred' := integralClosure (R ⧸ nilradical R) (FractionRing (R ⧸ nilradical R))
  let R' := integralClosure R (FractionRing R)
  let fInt := integralClosureDomainEquivReduction R
  let fRing : Rred' ≃+* R' := fInt.symm.toRingEquiv
  let eResR' : ResidueField Rred' ≃ₐ[ResidueField R] ResidueField R' :=
    { ResidueField.mapEquiv fRing with
      commutes' x := by
        obtain ⟨r, rfl⟩ := residue_surjective x
        change (ResidueField.mapEquiv fRing) (ResidueField.map (algebraMap R Rred') (residue R r)) =
          ResidueField.map (algebraMap R R') (residue R r)
        simp only [ResidueField.mapEquiv_apply, ResidueField.map_residue]
        exact congrArg (residue R') (fInt.symm.commutes r) }
  exact eResR'.isPurelyInseparable

private theorem isDomain_indEtale_local {A B : Type u} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [CommRing B] [IsLocalRing B] [Algebra A B]
    [TauCeti.Algebra.IndEtale A B] : IsDomain B := by
  let mB := maximalIdeal B
  let eB : B ≃ₐ[B] Localization.AtPrime mB :=
    IsLocalization.atUnits B mB.primeCompl fun x hx ↦ notMem_maximalIdeal.mp hx
  have : IsDomain (Localization.AtPrime mB) :=
    TauCeti.Algebra.IndEtale.isDomain_localization_atPrime_of_isIntegrallyClosed (R := A) mB
  exact eB.toRingEquiv.toMulEquiv.isDomain _

private theorem isDomain_of_flat_injective {R H A : Type u} [CommRing R]
    [CommRing H] [Algebra R H] [Module.Flat R H] [CommRing A] [Algebra R A] [IsDomain (H ⊗[R] A)]
    (hinj : Function.Injective (algebraMap R A)) : IsDomain H := by
  have hinjLin : Function.Injective (LinearMap.lTensor H (Algebra.linearMap R A)) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := H) (Algebra.linearMap R A) hinj
  have hinjLeft : Function.Injective (algebraMap H (H ⊗[R] A)) := fun x y hxy ↦
    (TensorProduct.rid R H).symm.injective
      (hinjLin (by simpa [TensorProduct.rid_symm_apply] using hxy))
  exact hinjLeft.isDomain _

private theorem isDomain_algebra_of_isGeometricallyUnibranch_of_isDomain
    (R E : Type u) [CommRing R] [IsLocalRing R] [IsDomain R] [IsGeometricallyUnibranch R]
    [Field E] [Algebra R E] [IsLocalHom (algebraMap R E)] :
    IsDomain (algebra R E) := by
  let H := algebra R E
  let R' := integralClosure R (FractionRing R)
  have : IsLocalRing R' := (isUnibranch_iff_isLocalRing_integralClosure (A := R)).mp inferInstance
  have : IsIntegrallyClosed R' := IsIntegrallyClosed.of_isIntegrallyClosedIn R' (FractionRing R)
  have : IsLocalHom (algebraMap R R') := isLocalHom_of_isIntegral
  have : IsPurelyInseparable (ResidueField R) (ResidueField R') :=
    isPurelyInseparable_integralClosure_of_isDomain R
  have : IsLocalRing (H ⊗[R] R') := isLocalRing_tensor_of_isIntegral_of_isPurelyInseparable R H R'
  let eSwap : H ⊗[R] R' ≃+* R' ⊗[R] H := (Algebra.TensorProduct.comm R H R').toRingEquiv
  have : IsLocalRing (R' ⊗[R] H) := eSwap.isLocalRing
  have : IsDomain (R' ⊗[R] H) := isDomain_indEtale_local (A := R') (B := R' ⊗[R] H)
  have : IsDomain (H ⊗[R] R') := eSwap.toMulEquiv.isDomain _
  exact isDomain_of_flat_injective (R := R) (H := H) (A := R') fun x y hxy ↦
    IsFractionRing.injective R (FractionRing R) (congrArg Subtype.val hxy)

/-- For any geometrically unibranch local ring `R` and any field `E` connected to `R` by a local
homomorphism `algebraMap R E`, the reduction `algebra R E ⧸ nilradical (algebra R E)` of the
pointed étale colimit is an integral domain, without Noetherian or separability assumptions. -/
theorem isDomain_quotient_nilradical_of_isGeometricallyUnibranch
    (R E : Type u) [CommRing R] [IsLocalRing R] [IsGeometricallyUnibranch R]
    [Field E] [Algebra R E] [IsLocalHom (algebraMap R E)] :
    IsDomain (algebra R E ⧸ nilradical (algebra R E)) := by
  let Rred := R ⧸ nilradical R
  have : IsDomain Rred := IsUnibranch.isDomain
  have : IsLocalRing Rred :=
    .of_surjective' (Ideal.Quotient.mk (nilradical R)) Ideal.Quotient.mk_surjective
  have : IsGeometricallyUnibranch Rred :=
    (IsLocalRing.isGeometricallyUnibranch_quotient_nilradical_iff R).mpr inferInstance
  let _ : Algebra Rred E := quotientNilradicalAlgebra R E
  have : IsLocalHom (algebraMap Rred E) := ⟨fun b hb ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact (isUnit_of_map_unit (algebraMap R E) r hb).map (Ideal.Quotient.mk (nilradical R))⟩
  have : IsDomain (algebra Rred E) :=
    isDomain_algebra_of_isGeometricallyUnibranch_of_isDomain Rred E
  exact (reductionRingEquiv R E).toMulEquiv.isDomain _

/-- For any reduced geometrically unibranch local ring `R` and any field `E` connected to `R` by a
local homomorphism `algebraMap R E`, `algebra R E` is an integral domain. -/
theorem isDomain_of_isGeometricallyUnibranch_of_isReduced
    (R E : Type u) [CommRing R] [IsLocalRing R] [IsReduced R] [IsGeometricallyUnibranch R]
    [Field E] [Algebra R E] [IsLocalHom (algebraMap R E)] :
    IsDomain (algebra R E) := by
  have : IsDomain (algebra R E ⧸ nilradical (algebra R E)) :=
    isDomain_quotient_nilradical_of_isGeometricallyUnibranch R E
  have hnil : nilradical (algebra R E) = ⊥ := nilradical_eq_zero (algebra R E)
  exact ((RingEquiv.quotientBot (algebra R E)).symm.trans
    (Ideal.quotEquivOfEq hnil.symm)).toMulEquiv.isDomain _

private theorem mem_range_of_isSeparable_of_forall_isIdempotentElem
    {k k' Ω : Type*} [Field k] [Field k'] [Algebra k k'] [Field Ω] [Algebra k Ω]
    [IsSepClosed Ω] (hno_idem : ∀ e : Ω ⊗[k] k', IsIdempotentElem e → e = 0 ∨ e = 1)
    {x : k'} (hx : IsSeparable k x) : x ∈ (algebraMap k k').range := by
  let L := IntermediateField.adjoin k {x}
  have : FiniteDimensional k L := IntermediateField.finiteDimensional_adjoin fun y hy ↦
    (Set.mem_singleton_iff.mp hy) ▸ hx.isIntegral
  have : Algebra.IsSeparable k L :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable k k').mpr hx
  have : Algebra.FormallyEtale k L := Algebra.FormallyEtale.of_isSeparable k L
  have : Algebra.FinitePresentation k L := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.Etale k L := {}
  let eSplit : Ω ⊗[k] L ≃ₐ[Ω] ((L →ₐ[k] Ω) → Ω) := Algebra.Etale.tensorProductEquivPi k Ω L
  let ι : Ω ⊗[k] L →ₐ[Ω] Ω ⊗[k] k' := Algebra.TensorProduct.map (AlgHom.id Ω Ω) L.val
  have hι_inj : Function.Injective ι := fun a b hab ↦ by
    have hlin : ι.toLinearMap.restrictScalars k = LinearMap.lTensor Ω L.val.toLinearMap :=
      TensorProduct.ext' fun _ _ ↦ rfl
    have h1 : (ι.toLinearMap.restrictScalars k) a = (ι.toLinearMap.restrictScalars k) b := hab
    rw [hlin] at h1
    exact Module.Flat.lTensor_preserves_injective_linearMap L.val.toLinearMap L.val.injective h1
  have hcard : Nat.card (L →ₐ[k] Ω) = Module.finrank k L :=
    TauCeti.Algebra.Etale.card_algHom_eq_finrank k L Ω
  have hle1 : Module.finrank k L ≤ 1 := by
    by_contra! hgt
    rw [← hcard] at hgt
    have : Finite (L →ₐ[k] Ω) := Nat.finite_of_card_ne_zero (by omega)
    have : Nontrivial (L →ₐ[k] Ω) := Finite.one_lt_card_iff_nontrivial.mp hgt
    obtain ⟨φ₁, φ₂, hne⟩ := exists_pair_ne (L →ₐ[k] Ω)
    classical
    let f : (L →ₐ[k] Ω) → Ω := fun φ ↦ if φ = φ₁ then 1 else 0
    have hf_idem : IsIdempotentElem f := by
      ext φ
      change (if φ = φ₁ then (1 : Ω) else 0) * (if φ = φ₁ then 1 else 0) = if φ = φ₁ then 1 else 0
      by_cases h : φ = φ₁ <;> simp [h]
    have hf_ne0 : f ≠ 0 := fun h0 ↦ (one_ne_zero (α := Ω)) (by simpa [f] using congrFun h0 φ₁)
    have hf_ne1 : f ≠ 1 := fun h1 ↦
      (zero_ne_one (α := Ω)) (by simpa [f, hne.symm] using congrFun h1 φ₂)
    let u : Ω ⊗[k] L := eSplit.symm f
    rcases hno_idem (ι u) ((hf_idem.map eSplit.symm.toRingHom).map ι.toRingHom) with h0 | h1
    · exact hf_ne0 (eSplit.symm.injective
        (hι_inj (h0.trans (map_zero ι.toRingHom).symm) |>.trans (map_zero _).symm))
    · exact hf_ne1 (eSplit.symm.injective
        (hι_inj (h1.trans (map_one ι.toRingHom).symm) |>.trans (map_one _).symm))
  have hbot : L = ⊥ := IntermediateField.finrank_eq_one_iff.mp (le_antisymm hle1 Module.finrank_pos)
  have hxL : x ∈ L := IntermediateField.mem_adjoin_simple_self k x
  rwa [hbot, IntermediateField.mem_bot] at hxL

private theorem isDomain_tensor_integralClosure_of_faithfullyFlat {R H : Type u}
    [CommRing R] [IsDomain R] [CommRing H] [IsDomain H] [Algebra R H]
    [Module.FaithfullyFlat R H] :
    IsDomain (H ⊗[R] integralClosure R (FractionRing R)) := by
  let K := FractionRing R
  let R' := integralClosure R K
  let MH : Submonoid H := Algebra.algebraMapSubmonoid H R⁰
  have hMH_le : MH ≤ H⁰ := by
    rintro _ ⟨r, hr, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero <|
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R H)).mpr (nonZeroDivisors.ne_zero hr)
  have : IsLocalization MH (H ⊗[R] K) := IsLocalization.tensor (S := H) K R⁰
  have : IsDomain (H ⊗[R] K) := IsLocalization.isDomain_of_le_nonZeroDivisors (H ⊗[R] K) hMH_le
  let φ : H ⊗[R] R' →+* H ⊗[R] K := (Algebra.TensorProduct.map (.id R H) R'.val).toRingHom
  have hlin : (Algebra.TensorProduct.map (.id R H) R'.val).toLinearMap =
      LinearMap.lTensor H R'.val.toLinearMap := TensorProduct.ext' fun _ _ ↦ rfl
  have hφ : Function.Injective φ := fun x y hxy ↦ by
    have h1 : (Algebra.TensorProduct.map (.id R H) R'.val).toLinearMap x =
        (Algebra.TensorProduct.map (.id R H) R'.val).toLinearMap y := hxy
    rw [hlin] at h1
    exact Module.Flat.lTensor_preserves_injective_linearMap (M := H) R'.val.toLinearMap
      Subtype.val_injective h1
  exact hφ.isDomain _

private theorem isLocalRing_of_henselian_domain_tensor {R H R' : Type u}
    [CommRing R] [CommRing H] [HenselianLocalRing H] [Algebra R H] [Module.FaithfullyFlat R H]
    [CommRing R'] [Nontrivial R'] [Algebra R R'] [Algebra.IsIntegral R R']
    [IsDomain (H ⊗[R] R')] :
    IsLocalRing (H ⊗[R] R') ∧ IsLocalRing R' := by
  let T := H ⊗[R] R'
  have hLocT : IsLocalRing T := by
    refine _root_.IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun t ↦ ?_
    let S := Algebra.adjoin H {t}
    have : Module.Finite H S :=
      Algebra.finite_adjoin_simple_of_isIntegral (Algebra.IsIntegral.isIntegral t)
    let J : Ideal S := (maximalIdeal H).map (algebraMap H S)
    have : IsArtinianRing (S ⧸ J) := by
      let := Ideal.Quotient.field (maximalIdeal H)
      have : Module.Finite (H ⧸ maximalIdeal H) (S ⧸ J) := .of_restrictScalars_finite H _ _
      exact IsArtinianRing.of_finite (H ⧸ maximalIdeal H) (S ⧸ J)
    have : IsLocalRing S :=
      TauCeti.HenselianRing.isLocalRing_of_forall_isIdempotentElem J fun e he ↦ by
        have he1 : e.1 * e.1 = e.1 := congrArg Subtype.val he.eq
        rcases mul_eq_zero.mp (by rw [mul_sub, mul_one, he1, sub_self] : e.1 * (e.1 - 1) = 0) with
          h0 | h1
        · exact Or.inl (Subtype.ext h0)
        · exact Or.inr (Subtype.ext (sub_eq_zero.mp h1))
    exact (_root_.IsLocalRing.isUnit_or_isUnit_one_sub_self
      (⟨t, Algebra.self_mem_adjoin_singleton H t⟩ : S)).imp (·.map S.val) (·.map S.val)
  let inclR' : R' →+* T := Algebra.TensorProduct.includeRight.toRingHom
  refine ⟨hLocT, ?_⟩
  obtain ⟨m₀, hm₀⟩ := Ideal.exists_maximal R'
  refine _root_.IsLocalRing.of_unique_max_ideal ⟨m₀, hm₀, fun m' hm' ↦ ?_⟩
  have huniq (P : Ideal R') (hP : P.IsMaximal) : P = (maximalIdeal T).comap inclR' := by
    have : P.IsPrime := hP.isPrime
    obtain ⟨Q₀, hQ₀Prime, hQ₀Over⟩ :=
      Ideal.exists_isPrime_liesOver_of_faithfullyFlat (B := R' ⊗[R] H) P
    let eSwap : R' ⊗[R] H ≃+* T := (Algebra.TensorProduct.comm R R' H).toRingEquiv
    let Q : Ideal T := Q₀.map eSwap.toRingHom
    have hQ_ne_top : Q ≠ ⊤ := fun htop ↦ by
      obtain ⟨q₀, hq₀, hq1⟩ :=
        (Ideal.mem_map_iff_of_surjective eSwap.toRingHom eSwap.surjective).mp
          (htop ▸ Submodule.mem_top : (1 : T) ∈ Q)
      exact hQ₀Prime.ne_top
        ((Ideal.eq_top_iff_one Q₀).mpr (eSwap.injective (hq1.trans (map_one eSwap).symm) ▸ hq₀))
    have hover : Q₀.under R' = P := hQ₀Over.over.symm
    have hPle : P ≤ (maximalIdeal T).comap inclR' := by
      rw [← hover]
      exact fun x hx ↦ le_maximalIdeal hQ_ne_top (Ideal.mem_map_of_mem eSwap.toRingHom hx)
    exact hP.eq_of_le (Ideal.comap_isPrime inclR' (maximalIdeal T)).ne_top hPle
  exact (huniq m' hm').trans (huniq m₀ hm₀).symm

private theorem isGeometricallyUnibranch_of_isDomain_algebra
    (R Ω : Type u) [CommRing R] [IsLocalRing R] [IsDomain R]
    [Field Ω] [Algebra R Ω] [Algebra (ResidueField R) Ω] [IsScalarTower R (ResidueField R) Ω]
    [Algebra.IsSeparable (ResidueField R) Ω] [IsSepClosed Ω] [IsDomain (algebra R Ω)] :
    IsGeometricallyUnibranch R := by
  let H := algebra R Ω
  let R' := integralClosure R (FractionRing R)
  have : IsLocalHom (algebraMap R Ω) := by
    rw [IsScalarTower.algebraMap_eq R (ResidueField R) Ω]
    have : IsLocalHom (algebraMap R (ResidueField R)) := .of_surjective _ residue_surjective
    infer_instance
  have : Module.FaithfullyFlat R H := .of_flat_of_isLocalHom
  have : IsDomain (H ⊗[R] R') := isDomain_tensor_integralClosure_of_faithfullyFlat
  obtain ⟨hLocT, hLocR'⟩ := isLocalRing_of_henselian_domain_tensor (R := R) (H := H) (R' := R')
  have hUniR : IsUnibranch R := (isUnibranch_iff_isLocalRing_integralClosure (A := R)).mpr hLocR'
  let Rred := R ⧸ nilradical R
  let Rred' := integralClosure Rred (FractionRing Rred)
  let fInt := integralClosureDomainEquivReduction R
  let qLeft : H →ₐ[R] Ω ⊗[ResidueField R] ResidueField Rred' :=
    (Algebra.TensorProduct.includeLeft (R := ResidueField R) (S := ResidueField R)
      (A := Ω) (B := ResidueField Rred')).restrictScalars R |>.comp (toTarget R Ω)
  let qRight : R' →ₐ[R] Ω ⊗[ResidueField R] ResidueField Rred' :=
    ((Algebra.TensorProduct.includeRight (R := ResidueField R) (A := Ω)
      (B := ResidueField Rred')).restrictScalars R).comp
      ((IsScalarTower.toAlgHom R Rred' (ResidueField Rred')).comp fInt.toAlgHom)
  let qSurj : H ⊗[R] R' →ₐ[R] Ω ⊗[ResidueField R] ResidueField Rred' :=
    Algebra.TensorProduct.productMap qLeft qRight
  have hqSurj : Function.Surjective qSurj := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul ω y =>
      obtain ⟨h, rfl⟩ := toTarget_surjective R Ω ω
      obtain ⟨r'', rfl⟩ := residue_surjective y
      let fRing : R' ≃+* Rred' := fInt.toRingEquiv
      refine ⟨h ⊗ₜ[R] fRing.symm r'', ?_⟩
      rw [Algebra.TensorProduct.productMap_apply_tmul]
      change (toTarget R Ω h ⊗ₜ[ResidueField R] (1 : ResidueField Rred')) *
        ((1 : Ω) ⊗ₜ[ResidueField R] residue Rred' (fRing (fRing.symm r''))) = _
      rw [fRing.apply_symm_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add z₁ z₂ ih₁ ih₂ =>
      obtain ⟨t₁, rfl⟩ := ih₁
      obtain ⟨t₂, rfl⟩ := ih₂
      exact ⟨t₁ + t₂, map_add qSurj t₁ t₂⟩
  have : Nontrivial (Ω ⊗[ResidueField R] ResidueField Rred') :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain
      (ResidueField R) Ω (ResidueField Rred')
      (algebraMap (ResidueField R) Ω).injective
      (algebraMap (ResidueField R) (ResidueField Rred')).injective
  have : IsLocalRing (Ω ⊗[ResidueField R] ResidueField Rred') :=
    .of_surjective' qSurj.toRingHom hqSurj
  have hno_idem (e : Ω ⊗[ResidueField R] ResidueField Rred') (he : IsIdempotentElem e) :
      e = 0 ∨ e = 1 := by
    rcases _root_.IsLocalRing.isUnit_or_isUnit_one_sub_self e with hu | hu1
    · exact Or.inr (hu.mul_left_inj.mp (by rw [he.eq, one_mul]))
    · have h2 : 1 - e = 1 := hu1.mul_left_inj.mp (by rw [he.one_sub.eq, one_mul])
      exact Or.inl (by linear_combination -h2)
  refine { toIsUnibranch := hUniR, isPurelyInseparable := ⟨⟨fun y ↦ ?_⟩,
    fun y hy ↦ mem_range_of_isSeparable_of_forall_isIdempotentElem hno_idem hy⟩ }
  obtain ⟨r'', rfl⟩ := residue_surjective y
  have hr''_int : IsIntegral R r'' :=
    isIntegral_trans (A := Rred) r'' (Algebra.IsIntegral.isIntegral r'')
  exact (hr''_int.map (IsScalarTower.toAlgHom R Rred' (ResidueField Rred'))).tower_top

/-- **Grothendieck's geometric unibranch criterion via strict henselization** (Stacks Tag 06DM):
without Noetherian hypotheses, a local ring `R` is geometrically unibranch iff, for a separably
closed separable algebraic extension `Ω` of `ResidueField R`, the reduction
`algebra R Ω ⧸ nilradical (algebra R Ω)` of its strict henselization is an integral domain. -/
theorem isGeometricallyUnibranch_iff_isDomain_quotient_nilradical
    (R Ω : Type u) [CommRing R] [IsLocalRing R]
    [Field Ω] [Algebra R Ω] [Algebra (ResidueField R) Ω] [IsScalarTower R (ResidueField R) Ω]
    [Algebra.IsSeparable (ResidueField R) Ω] [IsSepClosed Ω] :
    IsGeometricallyUnibranch R ↔ IsDomain (algebra R Ω ⧸ nilradical (algebra R Ω)) := by
  have : IsLocalHom (algebraMap R Ω) := by
    rw [IsScalarTower.algebraMap_eq R (ResidueField R) Ω]
    have : IsLocalHom (algebraMap R (ResidueField R)) := .of_surjective _ residue_surjective
    infer_instance
  refine ⟨fun _ ↦ isDomain_quotient_nilradical_of_isGeometricallyUnibranch R Ω, fun hDomQuot ↦ ?_⟩
  let Rred := R ⧸ nilradical R
  let _ : Algebra Rred Ω := quotientNilradicalAlgebra R Ω
  have : IsDomain (algebra Rred Ω) := (reductionRingEquiv R Ω).symm.toMulEquiv.isDomain _
  have : Nontrivial Rred := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ by
    obtain ⟨n, hn⟩ := mem_nilradical.mp (htop ▸ Submodule.mem_top : (1 : R) ∈ nilradical R)
    exact one_ne_zero (by rwa [one_pow] at hn)
  have : IsLocalRing Rred :=
    .of_surjective' (Ideal.Quotient.mk (nilradical R)) Ideal.Quotient.mk_surjective
  have : IsLocalHom (Ideal.Quotient.mk (nilradical R)) :=
    .of_surjective _ Ideal.Quotient.mk_surjective
  have : IsLocalHom (algebraMap Rred Ω) := ⟨fun b hb ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact (isUnit_of_map_unit (algebraMap R Ω) r hb).map (Ideal.Quotient.mk (nilradical R))⟩
  have : Module.FaithfullyFlat Rred (algebra Rred Ω) := .of_flat_of_isLocalHom
  have : IsDomain Rred := IsDomain.of_faithfulSMul Rred (algebra Rred Ω)
  let eResBase := IsLocalRing.residueFieldQuotientNilradicalEquiv R
  let _ : Algebra (ResidueField Rred) Ω :=
    ((algebraMap (ResidueField R) Ω).comp eResBase.symm.toRingHom).toAlgebra
  have : IsScalarTower Rred (ResidueField Rred) Ω := IsScalarTower.of_algebraMap_eq fun b ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hr : eResBase.symm (residue Rred (Ideal.Quotient.mk (nilradical R) r)) = residue R r :=
      eResBase.injective (by rw [eResBase.apply_symm_apply]; exact ResidueField.map_residue _ r)
    change algebraMap Rred Ω (Ideal.Quotient.mk (nilradical R) r) =
      algebraMap (ResidueField R) Ω
        (eResBase.symm (residue Rred (Ideal.Quotient.mk (nilradical R) r)))
    rw [hr, ← ResidueField.algebraMap_eq, ← IsScalarTower.algebraMap_apply R (ResidueField R) Ω]
    rfl
  have : IsScalarTower (ResidueField R) (ResidueField Rred) Ω :=
    IsScalarTower.of_algebraMap_eq fun k ↦
      congrArg (algebraMap (ResidueField R) Ω) (eResBase.symm_apply_apply k).symm
  have : Algebra.IsSeparable (ResidueField Rred) Ω :=
    Algebra.isSeparable_tower_top_of_isSeparable (ResidueField R) (ResidueField Rred) Ω
  have : IsGeometricallyUnibranch Rred := isGeometricallyUnibranch_of_isDomain_algebra Rred Ω
  exact (IsLocalRing.isGeometricallyUnibranch_quotient_nilradical_iff R).mp inferInstance

/-- For a reduced local ring `R` and a separably closed separable algebraic extension `Ω` of
`ResidueField R`, `R` is geometrically unibranch iff `algebra R Ω` is an integral domain. -/
theorem isGeometricallyUnibranch_iff_isDomain_of_isReduced
    (R Ω : Type u) [CommRing R] [IsLocalRing R] [IsReduced R]
    [Field Ω] [Algebra R Ω] [Algebra (ResidueField R) Ω] [IsScalarTower R (ResidueField R) Ω]
    [Algebra.IsSeparable (ResidueField R) Ω] [IsSepClosed Ω] :
    IsGeometricallyUnibranch R ↔ IsDomain (algebra R Ω) := by
  let H := algebra R Ω
  let eH : H ≃+* H ⧸ nilradical H :=
    (RingEquiv.quotientBot H).symm.trans (Ideal.quotEquivOfEq (nilradical_eq_zero H).symm)
  rw [isGeometricallyUnibranch_iff_isDomain_quotient_nilradical R Ω]
  exact ⟨fun _ ↦ eH.toMulEquiv.isDomain _, fun _ ↦ eH.symm.toMulEquiv.isDomain _⟩

/-- Over a geometrically unibranch local ring `R`, `algebra R E` along any separable algebraic field
extension `E` of `ResidueField R` is again geometrically unibranch. -/
scoped instance isGeometricallyUnibranch_algebra (R E : Type u) [CommRing R] [IsLocalRing R]
    [IsGeometricallyUnibranch R] [Field E] [Algebra R E] [Algebra (ResidueField R) E]
    [IsScalarTower R (ResidueField R) E] [Algebra.IsSeparable (ResidueField R) E] :
    IsGeometricallyUnibranch (algebra R E) := by
  let Ω := SeparableClosure E
  let H_E := algebra R E
  let _ : Algebra R Ω := ((algebraMap E Ω).comp (algebraMap R E)).toAlgebra
  have : IsScalarTower R E Ω := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra (ResidueField R) Ω :=
    ((algebraMap E Ω).comp (algebraMap (ResidueField R) E)).toAlgebra
  have : IsScalarTower R (ResidueField R) Ω := IsScalarTower.of_algebraMap_eq fun r ↦
    congrArg (algebraMap E Ω) (IsScalarTower.algebraMap_apply R (ResidueField R) E r)
  have : IsScalarTower (ResidueField R) E Ω := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.IsSeparable (ResidueField R) Ω := Algebra.IsSeparable.trans (ResidueField R) E Ω
  have : IsDomain (algebra R Ω ⧸ nilradical (algebra R Ω)) :=
    (isGeometricallyUnibranch_iff_isDomain_quotient_nilradical R Ω).mp inferInstance
  let _ : Algebra H_E Ω := ((algebraMap E Ω).comp (toTarget R E).toRingHom).toAlgebra
  have : IsDomain (algebra H_E Ω ⧸ nilradical (algebra H_E Ω)) :=
    (RingEquiv.quotientNilradical (towerSelfRingEquiv R E Ω)).symm.toMulEquiv.isDomain _
  let eResHE := residueFieldEquiv R E
  let _ : Algebra (ResidueField H_E) Ω := ((algebraMap E Ω).comp eResHE.toRingHom).toAlgebra
  have : IsScalarTower H_E (ResidueField H_E) Ω := IsScalarTower.of_algebraMap_eq fun x ↦
    congrArg (algebraMap E Ω) (residueFieldEquiv_residue R E x).symm
  let _ : Algebra E (ResidueField H_E) := eResHE.symm.toRingHom.toAlgebra
  have : IsScalarTower E (ResidueField H_E) Ω := IsScalarTower.of_algebraMap_eq fun e ↦
    congrArg (algebraMap E Ω) (eResHE.apply_symm_apply e).symm
  have : Algebra.IsSeparable (ResidueField H_E) Ω :=
    Algebra.isSeparable_tower_top_of_isSeparable E (ResidueField H_E) Ω
  exact (isGeometricallyUnibranch_iff_isDomain_quotient_nilradical H_E Ω).mpr inferInstance

/-- When `Ω` is a separably closed separable algebraic extension of `ResidueField R`,
`algebra R Ω` is unibranch iff `algebra R Ω` is geometrically unibranch. -/
theorem isUnibranch_algebra_iff_isGeometricallyUnibranch
    (R Ω : Type u) [CommRing R] [IsLocalRing R]
    [Field Ω] [Algebra R Ω] [Algebra (ResidueField R) Ω] [IsScalarTower R (ResidueField R) Ω]
    [Algebra.IsSeparable (ResidueField R) Ω] [IsSepClosed Ω] :
    IsUnibranch (algebra R Ω) ↔ IsGeometricallyUnibranch (algebra R Ω) :=
  (PaperLib.IsLocalRing.isGeometricallyUnibranch_iff_isUnibranch_of_isSepClosed (algebra R Ω)).symm

/-- When `Ω` is a separably closed separable algebraic extension of `ResidueField R`,
`algebra R Ω` is geometrically unibranch iff `R` is geometrically unibranch. -/
theorem isGeometricallyUnibranch_algebra_iff
    (R Ω : Type u) [CommRing R] [IsLocalRing R]
    [Field Ω] [Algebra R Ω] [Algebra (ResidueField R) Ω] [IsScalarTower R (ResidueField R) Ω]
    [Algebra.IsSeparable (ResidueField R) Ω] [IsSepClosed Ω] :
    IsGeometricallyUnibranch (algebra R Ω) ↔ IsGeometricallyUnibranch R := by
  rw [PaperLib.IsLocalRing.isGeometricallyUnibranch_iff_isDomain_quotient_nilradical_of_isSepClosed
      (algebra R Ω),
    isGeometricallyUnibranch_iff_isDomain_quotient_nilradical R Ω]

end GeometricallyUnibranch

end PaperLib.StrictHenselization
