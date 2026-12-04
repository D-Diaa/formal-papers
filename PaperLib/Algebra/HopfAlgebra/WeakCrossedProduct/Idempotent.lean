module

public import PaperLib.Algebra.HopfAlgebra.WeakCrossedProduct.Subadditive
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.RingTheory.Jacobson.Ideal

import PaperLib.Algebra.Algebra.CrossedProduct.Simple
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.RingTheory.SimpleRing.Field
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Idempotent Weak Two-Cocycles, Coset Orders, and Jacobson Radicals

For a group `G` acting by `K`-algebra automorphisms on a commutative integral domain `L` and a
normalized weak `2`-cocycle `f : PaperLib.Algebra.WeakTwoCocycle G L` with inertial subgroup
`H = f.inertialSubgroup` and algebra `A = PaperLib.Algebra.WeakCrossedProduct K L G f`, this module
develops:

1. **Coset partial orders and lower subtractivity**: `f.cosetRel` equips `G ⧸ H` with a
   lower-subtractive partial order (`isPartialOrder_cosetRel`, `cosetRel_lower_subtractive`) with
   least element `QuotientGroup.mk 1`, characterizing exact additivity for `r.idempotentCocycle L`
   (`cosetRel_idempotentCocycle_iff`).
2. **Non-inertial ideal, inertial subalgebra, nilpotency, and Jacobson radical**: `A` decomposes
   into the two-sided ideal `nonInertialIdeal K f` and `K`-subalgebra `inertialSubalgebra K f` with
   `A ⧸ (nonInertialIdeal K f).asIdeal ≃+* inertialSubalgebra K f`. When `G ⧸ H` is finite,
   `(nonInertialIdeal K f).asIdeal ^ Nat.card (G ⧸ H) = ⊥`, so
   `(nonInertialIdeal K f).asIdeal ≤ Ring.jacobson A`, with equality whenever
   `Ring.jacobson (inertialSubalgebra K f) = ⊥` (unconditionally over fields `L` with
   `[FaithfulSMul H L]`, where `inertialSubalgebra K f` is a simple ring). For idempotent `e`,
   `mem_nonInertialIdeal_sq_iff` gives the exact coordinate description of `I_e ^ 2`.
3. **First-layer radical basis locus and double-coset increments**: `firstLayerRadicalLocus K e` is
   `(H, H)`-bi-invariant, characterized by `mem_firstLayerRadicalLocus_tfae`, and yields new
   normalized subadditive maps `r.doubleCosetInc` and `r.doubleCosetIncOfFirstLayer` preserving
   `r.inertialSubgroup`.

Normal-coset invariance, subgroup restriction, and fixed-point inflation criteria for idempotent
weak `2`-cocycles are developed in `PaperLib.Algebra.HopfAlgebra.WeakCrossedProduct.Inflation`.

## Main definitions

* `PaperLib.Algebra.WeakTwoCocycle.cosetRel`: lower-subtractive partial order on `G ⧸ H`.
* `PaperLib.Algebra.WeakCrossedProduct.nonInertialIdeal`,
  `PaperLib.Algebra.WeakCrossedProduct.inertialSubalgebra`,
  `PaperLib.Algebra.WeakCrossedProduct.inertialSubalgebraEquiv`,
  `PaperLib.Algebra.WeakCrossedProduct.quotientNonInertialIdealAlgEquiv`,
  `PaperLib.Algebra.WeakCrossedProduct.quotientNonInertialIdealRingEquiv`,
  `PaperLib.Algebra.WeakCrossedProduct.firstLayerRadicalLocus`: ideal decomposition and first-layer
  radical locus.
* `PaperLib.Group.SubadditiveMap.doubleCosetInc`,
  `PaperLib.Group.SubadditiveMap.doubleCosetIncOfFirstLayer`: double-coset increment subadditive
  maps.

## Main results

* `PaperLib.Algebra.WeakTwoCocycle.isPartialOrder_cosetRel`,
  `PaperLib.Algebra.WeakTwoCocycle.cosetRel_lower_subtractive`,
  `PaperLib.Algebra.WeakTwoCocycle.cosetRel_idempotentCocycle_iff`: coset partial order properties.
* `PaperLib.Algebra.WeakCrossedProduct.pow_card_nonInertialIdeal_eq_bot`,
  `PaperLib.Algebra.WeakCrossedProduct.jacobson_eq_nonInertialIdeal`,
  `PaperLib.Algebra.WeakCrossedProduct.jacobson_eq_nonInertialIdeal_of_field`,
  `PaperLib.Algebra.WeakCrossedProduct.mem_firstLayerRadicalLocus_tfae`: nilpotency, Jacobson
  radical identification, and first-layer radical locus equivalence.
* `PaperLib.Group.SubadditiveMap.inertialSubgroup_doubleCosetInc`,
  `PaperLib.Group.SubadditiveMap.inertialSubgroup_doubleCosetIncOfFirstLayer`: inertial subgroup
  preservation under double-coset increments.

## References

* Darrell E. Haile, *On crossed product algebras arising from weak cocycles*, Journal of Algebra
  (1982), `doi:10.1016/0021-8693(82)90020-5`.
* Abdullah Aljouiee, *On weak crossed products, Frobenius algebras, and the weak Bruhat ordering*,
  Journal of Algebra (2005), `doi:10.1016/j.jalgebra.2004.02.001`.
* Theodora Theohari-Apostolidi, Afroditi Tompoulidou, *On local weak crossed product orders*,
  Colloquium Mathematicum (2014), `doi:10.4064/cm135-1-4`.
-/

public section

universe u v w

namespace PaperLib.Algebra

open TauCeti

/-! ### 1. Coset partial order and lower subtractivity -/

namespace WeakTwoCocycle

section IdempotentBasic
variable {G : Type w} {L : Type v} [Group G] [CommRing L] [MulSemiringAction G L]

private lemma smul_ne_zero_iff (σ : G) (x : L) : σ • x ≠ 0 ↔ x ≠ 0 :=
  ⟨fun h hx ↦ h (by rw [hx, smul_zero]),
    fun hx h0 ↦ hx (by rw [← inv_smul_smul σ x, h0, smul_zero])⟩

/-- Every nonzero value of an idempotent weak `2`-cocycle equals `1`. -/
theorem IsIdempotent.eq_one_of_ne_zero {e : WeakTwoCocycle G L} (he : e.IsIdempotent)
    {σ τ : G} (h : e.toFun σ τ ≠ 0) : e.toFun σ τ = 1 :=
  (he.eq_zero_or_one σ τ).resolve_left h

/-- Every nonzero value of an idempotent weak `2`-cocycle is a unit (`1`) in `L`. -/
theorem IsIdempotent.isUnit_of_ne_zero {e : WeakTwoCocycle G L} (he : e.IsIdempotent)
    {σ τ : G} (h : e.toFun σ τ ≠ 0) : IsUnit (e.toFun σ τ) :=
  he.eq_one_of_ne_zero h ▸ isUnit_one
end IdempotentBasic

section CosetOrder
variable {G : Type w} {L : Type v} [Group G] [CommRing L] [IsDomain L] [MulSemiringAction G L]

/-- Right inertial evaluation for idempotent cocycles: `e(σ, h) = 1` for `h ∈ e.inertialSubgroup`.
-/
theorem IsIdempotent.mul_inertial_eq_one {e : WeakTwoCocycle G L} (he : e.IsIdempotent)
    (σ : G) {h : G} (hh : h ∈ e.inertialSubgroup) : e.toFun σ h = 1 :=
  he.eq_one_of_ne_zero (e.mul_inertial_ne_zero σ hh)

/-- Left inertial evaluation for idempotent cocycles: `e(h, σ) = 1` for `h ∈ e.inertialSubgroup`.
-/
theorem IsIdempotent.inertial_mul_eq_one {e : WeakTwoCocycle G L} (he : e.IsIdempotent)
    {h : G} (hh : h ∈ e.inertialSubgroup) (σ : G) : e.toFun h σ = 1 :=
  he.eq_one_of_ne_zero (e.inertial_mul_ne_zero hh σ)

private lemma toFun_inv_mul_right_iff (f : WeakTwoCocycle G L) (σ τ : G) {h : G}
    (hh : h ∈ f.inertialSubgroup) :
    f.toFun σ (σ⁻¹ * (τ * h)) ≠ 0 ↔ f.toFun σ (σ⁻¹ * τ) ≠ 0 := by
  have hcoc := f.cocycle σ (σ⁻¹ * τ) h
  rw [mul_inv_cancel_left, mul_assoc σ⁻¹ τ h] at hcoc
  have h1 : f.toFun τ h ≠ 0 := f.mul_inertial_ne_zero τ hh
  have h2 : σ • f.toFun (σ⁻¹ * τ) h ≠ 0 :=
    (smul_ne_zero_iff σ _).mpr (f.mul_inertial_ne_zero (σ⁻¹ * τ) hh)
  exact ⟨fun hne ↦ left_ne_zero_of_mul (hcoc ▸ mul_ne_zero h2 hne),
    fun hne ↦ right_ne_zero_of_mul (hcoc.symm ▸ mul_ne_zero hne h1)⟩

private lemma toFun_inv_mul_left_iff (f : WeakTwoCocycle G L) (σ τ : G) {h : G}
    (hh : h ∈ f.inertialSubgroup) :
    f.toFun (σ * h) ((σ * h)⁻¹ * τ) ≠ 0 ↔ f.toFun σ (σ⁻¹ * τ) ≠ 0 := by
  have hcoc := f.cocycle σ h (h⁻¹ * (σ⁻¹ * τ))
  have hmul : h⁻¹ * (σ⁻¹ * τ) = (σ * h)⁻¹ * τ := by rw [mul_inv_rev, mul_assoc]
  rw [mul_inv_cancel_left, hmul] at hcoc
  have h1 : f.toFun σ h ≠ 0 := f.mul_inertial_ne_zero σ hh
  have h2 : σ • f.toFun h ((σ * h)⁻¹ * τ) ≠ 0 :=
    (smul_ne_zero_iff σ _).mpr (f.inertial_mul_ne_zero hh _)
  exact ⟨fun hne ↦ right_ne_zero_of_mul (hcoc ▸ mul_ne_zero h1 hne),
    fun hne ↦ right_ne_zero_of_mul (hcoc.symm ▸ mul_ne_zero h2 hne)⟩

private lemma cosetRel_congr (f : WeakTwoCocycle G L) {σ₁ τ₁ σ₂ τ₂ : G}
    (hσ : QuotientGroup.leftRel f.inertialSubgroup σ₁ σ₂)
    (hτ : QuotientGroup.leftRel f.inertialSubgroup τ₁ τ₂) :
    (f.toFun σ₁ (σ₁⁻¹ * τ₁) ≠ 0) = (f.toFun σ₂ (σ₂⁻¹ * τ₂) ≠ 0) := by
  rw [QuotientGroup.leftRel_apply] at hσ hτ
  refine propext ?_
  have heqσ : σ₂ = σ₁ * (σ₁⁻¹ * σ₂) := (mul_inv_cancel_left σ₁ σ₂).symm
  have heqτ : τ₂ = τ₁ * (τ₁⁻¹ * τ₂) := (mul_inv_cancel_left τ₁ τ₂).symm
  rw [heqσ, heqτ, toFun_inv_mul_left_iff f _ _ hσ, toFun_inv_mul_right_iff f _ _ hτ]

/-- The **coset partial-order relation** `≤_f` on `G ⧸ f.inertialSubgroup` attached to a normalized
weak `2`-cocycle `f`, defined on representatives by
`f.cosetRel (mk σ) (mk τ) ↔ f.toFun σ (σ⁻¹ * τ) ≠ 0`. -/
def cosetRel (f : WeakTwoCocycle G L) :
    G ⧸ f.inertialSubgroup → G ⧸ f.inertialSubgroup → Prop :=
  fun q₁ q₂ ↦ Quotient.liftOn₂' q₁ q₂ (fun σ τ ↦ f.toFun σ (σ⁻¹ * τ) ≠ 0)
    (fun _ _ _ _ hσ hτ ↦ cosetRel_congr f hσ hτ)

@[simp, grind =] theorem cosetRel_mk (f : WeakTwoCocycle G L) (σ τ : G) :
    f.cosetRel (QuotientGroup.mk σ) (QuotientGroup.mk τ) ↔ f.toFun σ (σ⁻¹ * τ) ≠ 0 := Iff.rfl

/-- Representative-free unfolding of `WeakTwoCocycle.cosetRel` via `Quotient.out`. -/
theorem cosetRel_def (f : WeakTwoCocycle G L) (q₁ q₂ : G ⧸ f.inertialSubgroup) :
    f.cosetRel q₁ q₂ ↔ f.toFun q₁.out (q₁.out⁻¹ * q₂.out) ≠ 0 := by
  conv_lhs => rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂, cosetRel_mk]

/-- For an idempotent weak `2`-cocycle `e`, `e.cosetRel (mk σ) (mk τ)` holds iff
`e.toFun σ (σ⁻¹ * τ) = 1`. -/
theorem IsIdempotent.cosetRel_mk_iff_eq_one {e : WeakTwoCocycle G L} (he : e.IsIdempotent)
    (σ τ : G) :
    e.cosetRel (QuotientGroup.mk σ) (QuotientGroup.mk τ) ↔ e.toFun σ (σ⁻¹ * τ) = 1 :=
  ⟨he.eq_one_of_ne_zero, fun h ↦ (e.cosetRel_mk σ τ).mpr (h ▸ one_ne_zero)⟩

/-- Reflexivity of `WeakTwoCocycle.cosetRel`. -/
@[simp] theorem cosetRel_refl (f : WeakTwoCocycle G L) (q : G ⧸ f.inertialSubgroup) :
    f.cosetRel q q := by
  induction q using QuotientGroup.induction_on with | H σ =>
  rw [cosetRel_mk, inv_mul_cancel, f.toFun_one_right]; exact one_ne_zero

/-- The identity coset `QuotientGroup.mk 1` is the least element under `f.cosetRel`. -/
@[simp] theorem cosetRel_one_left (f : WeakTwoCocycle G L) (q : G ⧸ f.inertialSubgroup) :
    f.cosetRel (QuotientGroup.mk 1) q := by
  induction q using QuotientGroup.induction_on with | H τ =>
  rw [cosetRel_mk, inv_one, one_mul, f.toFun_one_left]; exact one_ne_zero

/-- Cocycle equivalence underlying transitivity, antisymmetry, and lower subtractivity of
`WeakTwoCocycle.cosetRel`. -/
theorem cosetRel_and_iff (f : WeakTwoCocycle G L) (σ ρ τ : G) :
    f.cosetRel (QuotientGroup.mk σ) (QuotientGroup.mk ρ) ∧
        f.cosetRel (QuotientGroup.mk ρ) (QuotientGroup.mk τ) ↔
      f.cosetRel (QuotientGroup.mk (σ⁻¹ * ρ)) (QuotientGroup.mk (σ⁻¹ * τ)) ∧
        f.cosetRel (QuotientGroup.mk σ) (QuotientGroup.mk τ) := by
  simp only [cosetRel_mk]
  have hcoc := f.cocycle σ (σ⁻¹ * ρ) (ρ⁻¹ * τ)
  have hmul₁ : σ * (σ⁻¹ * ρ) = ρ := mul_inv_cancel_left σ ρ
  have hmul₂ : (σ⁻¹ * ρ) * (ρ⁻¹ * τ) = σ⁻¹ * τ := by group
  have hmul₃ : (σ⁻¹ * ρ)⁻¹ * (σ⁻¹ * τ) = ρ⁻¹ * τ := by group
  rw [hmul₁, hmul₂] at hcoc
  rw [hmul₃, ← mul_ne_zero_iff, hcoc, mul_ne_zero_iff, smul_ne_zero_iff]

/-- Transitivity of `WeakTwoCocycle.cosetRel`. -/
theorem cosetRel_trans (f : WeakTwoCocycle G L) {q₁ q₂ q₃ : G ⧸ f.inertialSubgroup}
    (h₁₂ : f.cosetRel q₁ q₂) (h₂₃ : f.cosetRel q₂ q₃) : f.cosetRel q₁ q₃ := by
  induction q₁ using QuotientGroup.induction_on with | H σ =>
  induction q₂ using QuotientGroup.induction_on with | H ρ =>
  induction q₃ using QuotientGroup.induction_on with | H τ =>
  exact ((f.cosetRel_and_iff σ ρ τ).mp ⟨h₁₂, h₂₃⟩).2

/-- Antisymmetry of `WeakTwoCocycle.cosetRel`. -/
theorem cosetRel_antisymm (f : WeakTwoCocycle G L) {q₁ q₂ : G ⧸ f.inertialSubgroup}
    (h₁₂ : f.cosetRel q₁ q₂) (h₂₁ : f.cosetRel q₂ q₁) : q₁ = q₂ := by
  induction q₁ using QuotientGroup.induction_on with | H σ =>
  induction q₂ using QuotientGroup.induction_on with | H ρ =>
  have hmem := ((f.cosetRel_and_iff σ ρ σ).mp ⟨h₁₂, h₂₁⟩).1
  rw [cosetRel_mk, inv_mul_cancel, mul_one] at hmem
  exact QuotientGroup.eq.mpr (f.mem_inertialSubgroup_iff.mpr hmem)

/-- `WeakTwoCocycle.cosetRel` is a partial order on `G ⧸ f.inertialSubgroup`. -/
theorem isPartialOrder_cosetRel (f : WeakTwoCocycle G L) :
    IsPartialOrder (G ⧸ f.inertialSubgroup) f.cosetRel where
  refl := f.cosetRel_refl
  trans _ _ _ := f.cosetRel_trans
  antisymm _ _ := f.cosetRel_antisymm

@[simp] theorem cosetRel_one_right_iff (f : WeakTwoCocycle G L) (q : G ⧸ f.inertialSubgroup) :
    f.cosetRel q (QuotientGroup.mk 1) ↔ q = QuotientGroup.mk 1 :=
  ⟨fun h ↦ f.cosetRel_antisymm h (f.cosetRel_one_left q), fun h ↦ h ▸ f.cosetRel_refl _⟩

/-- **Lower subtractivity** of `WeakTwoCocycle.cosetRel`: whenever `f.cosetRel (mk σ) (mk τ)`,
an intermediate coset `mk ρ` satisfies `f.cosetRel (mk σ) (mk ρ) ∧ f.cosetRel (mk ρ) (mk τ)` if
and only if `f.cosetRel (mk (σ⁻¹ * ρ)) (mk (σ⁻¹ * τ))`. -/
theorem cosetRel_lower_subtractive (f : WeakTwoCocycle G L) {σ τ : G} (ρ : G)
    (hστ : f.cosetRel (QuotientGroup.mk σ) (QuotientGroup.mk τ)) :
    f.cosetRel (QuotientGroup.mk σ) (QuotientGroup.mk ρ) ∧
        f.cosetRel (QuotientGroup.mk ρ) (QuotientGroup.mk τ) ↔
      f.cosetRel (QuotientGroup.mk (σ⁻¹ * ρ)) (QuotientGroup.mk (σ⁻¹ * τ)) := by
  rw [f.cosetRel_and_iff σ ρ τ, and_iff_left hστ]

/-- For a normalized subadditive map `r : Group.SubadditiveMap G`, the coset order of
`r.idempotentCocycle L` characterizes exact additivity `r(τ) = r(σ) + r(σ⁻¹ * τ)`. -/
theorem cosetRel_idempotentCocycle_iff (r : Group.SubadditiveMap G) (σ τ : G) :
    (r.idempotentCocycle L).cosetRel (QuotientGroup.mk σ) (QuotientGroup.mk τ) ↔
      r.toFun τ = r.toFun σ + r.toFun (σ⁻¹ * τ) := by
  rw [r.isIdempotent_idempotentCocycle.cosetRel_mk_iff_eq_one,
    r.idempotentCocycle_toFun_eq_one_iff, mul_inv_cancel_left]

end CosetOrder
end WeakTwoCocycle

/-! ### 2. Non-inertial ideal, inertial subalgebra, nilpotency, and Jacobson radical -/

namespace WeakCrossedProduct
section InertialDecomposition
variable (K : Type u) {L : Type v} {G : Type w}
  [CommSemiring K] [CommRing L] [IsDomain L] [Algebra K L]
  [Group G] [MulSemiringAction G L] [SMulCommClass G K L] (f : WeakTwoCocycle G L)

private lemma toFun_eq_zero_of_mul_mem_of_left_notMem {σ τ : G}
    (hσ : σ ∉ f.inertialSubgroup) (hστ : σ * τ ∈ f.inertialSubgroup) :
    f.toFun σ τ = 0 := by
  have hσ_inv : σ⁻¹ ∉ f.inertialSubgroup := fun h ↦ hσ (inv_inv σ ▸ f.inertialSubgroup.inv_mem h)
  rw [WeakTwoCocycle.mem_inertialSubgroup_iff, inv_inv, not_not] at hσ_inv
  have hcoc := f.cocycle σ⁻¹ σ τ
  rw [inv_mul_cancel, hσ_inv, zero_mul] at hcoc
  have hsmul : σ⁻¹ • f.toFun σ τ = 0 :=
    (mul_eq_zero.mp hcoc.symm).resolve_right (f.mul_inertial_ne_zero σ⁻¹ hστ)
  simpa using congrArg (σ • ·) hsmul

private noncomputable def inertialBasisProj (σ : G) :
    WeakCrossedProduct K L f.inertialSubgroup (f.restrict f.inertialSubgroup) :=
  @dite _ (σ ∈ f.inertialSubgroup) (Classical.propDecidable _)
    (fun hσ ↦ basis K (f.restrict f.inertialSubgroup) ⟨σ, hσ⟩) (fun _ ↦ 0)

private lemma inertialBasisProj_of_mem {σ : G} (hσ : σ ∈ f.inertialSubgroup) :
    inertialBasisProj K f σ = basis K (f.restrict f.inertialSubgroup) ⟨σ, hσ⟩ := by
  classical simp [inertialBasisProj, hσ]

private lemma inertialBasisProj_of_notMem {σ : G} (hσ : σ ∉ f.inertialSubgroup) :
    inertialBasisProj K f σ = 0 := by
  classical simp [inertialBasisProj, hσ]

private noncomputable def inertialRetract :
    WeakCrossedProduct K L G f →ₐ[K]
      WeakCrossedProduct K L f.inertialSubgroup (f.restrict f.inertialSubgroup) :=
  lift (inc K (f.restrict f.inertialSubgroup)) (inertialBasisProj K f)
    (fun σ x ↦ by
      by_cases hσ : σ ∈ f.inertialSubgroup
      · rw [inertialBasisProj_of_mem K f hσ, basis_mul_inc]; rfl
      · rw [inertialBasisProj_of_notMem K f hσ, zero_mul, mul_zero])
    (fun σ τ ↦ by
      by_cases hσ : σ ∈ f.inertialSubgroup
      · by_cases hτ : τ ∈ f.inertialSubgroup
        · rw [inertialBasisProj_of_mem K f hσ, inertialBasisProj_of_mem K f hτ,
            inertialBasisProj_of_mem K f (f.inertialSubgroup.mul_mem hσ hτ), basis_mul_basis,
            WeakTwoCocycle.restrict_toFun]
          rfl
        · have hστ : σ * τ ∉ f.inertialSubgroup := fun h ↦
            hτ (inv_mul_cancel_left σ τ ▸ f.inertialSubgroup.mul_mem
              (f.inertialSubgroup.inv_mem hσ) h)
          rw [inertialBasisProj_of_notMem K f hτ, inertialBasisProj_of_notMem K f hστ,
            mul_zero, mul_zero]
      · rw [inertialBasisProj_of_notMem K f hσ, zero_mul]
        by_cases hστ : σ * τ ∈ f.inertialSubgroup
        · rw [toFun_eq_zero_of_mul_mem_of_left_notMem f hσ hστ, map_zero, zero_mul]
        · rw [inertialBasisProj_of_notMem K f hστ, mul_zero])
    (by
      rw [inertialBasisProj_of_mem K f f.inertialSubgroup.one_mem]
      exact basis_one)

private noncomputable def inertialIncl :
    WeakCrossedProduct K L f.inertialSubgroup (f.restrict f.inertialSubgroup) →ₐ[K]
      WeakCrossedProduct K L G f :=
  lift (inc K f) (fun h ↦ basis K f h.1)
    (fun h x ↦ basis_mul_inc h.1 x)
    (fun h₁ h₂ ↦ by rw [basis_mul_basis, WeakTwoCocycle.restrict_toFun]; rfl)
    basis_one

private lemma inertialRetract_comp_inertialIncl :
    (inertialRetract K f).comp (inertialIncl K f) =
      AlgHom.id K (WeakCrossedProduct K L f.inertialSubgroup (f.restrict f.inertialSubgroup)) :=
  algHom_ext (fun x ↦ by simp [inertialRetract, inertialIncl]) fun h ↦ by
    simp [inertialRetract, inertialIncl, inertialBasisProj_of_mem K f h.2]

private lemma repr_inertialRetract (a : WeakCrossedProduct K L G f) (h : f.inertialSubgroup) :
    (basis K (f.restrict f.inertialSubgroup)).repr (inertialRetract K f a) h =
      (basis K f).repr a h.1 := by
  induction a using induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | smul_basis σ x =>
    rw [inertialRetract, lift_smul_basis, ← smul_def]
    by_cases hσ : σ ∈ f.inertialSubgroup
    · rw [inertialBasisProj_of_mem K f hσ]
      simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul]
      by_cases heq : (⟨σ, hσ⟩ : f.inertialSubgroup) = h
      · subst heq; simp
      · have hne : h.1 ≠ σ := fun hs ↦ heq (Subtype.ext hs.symm)
        rw [Finsupp.single_eq_of_ne (Ne.symm heq), Finsupp.single_eq_of_ne hne]
    · have hne : h.1 ≠ σ := fun hs ↦ hσ (hs ▸ h.2)
      rw [inertialBasisProj_of_notMem K f hσ, smul_zero, map_zero, Finsupp.zero_apply,
        map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne hne,
        smul_zero]

private lemma inertialRetract_eq_zero_iff (a : WeakCrossedProduct K L G f) :
    inertialRetract K f a = 0 ↔ ∀ h ∈ f.inertialSubgroup, (basis K f).repr a h = 0 := by
  refine ⟨fun ha h hh ↦ ?_, fun ha ↦ (basis K (f.restrict f.inertialSubgroup)).repr.injective ?_⟩
  · simpa [ha] using (repr_inertialRetract K f a ⟨h, hh⟩).symm
  · ext ⟨h, hh⟩; simp [repr_inertialRetract, ha h hh]

private lemma repr_inertialIncl (b : WeakCrossedProduct K L f.inertialSubgroup
    (f.restrict f.inertialSubgroup)) (g : G) :
    (basis K f).repr (inertialIncl K f b) g =
      @dite _ (g ∈ f.inertialSubgroup) (Classical.propDecidable _)
        (fun hg ↦ (basis K (f.restrict f.inertialSubgroup)).repr b ⟨g, hg⟩) (fun _ ↦ 0) := by
  classical
  induction b using induction_on with
  | zero => simp
  | add b₁ b₂ hb₁ hb₂ =>
    rw [map_add (inertialIncl K f), map_add, Finsupp.add_apply, hb₁, hb₂,
      map_add ((basis K (f.restrict f.inertialSubgroup)).repr)]
    split_ifs <;> simp
  | smul_basis h x =>
    rw [inertialIncl, lift_smul_basis, ← smul_def]
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul]
    split_ifs with hg
    · by_cases heq : h = ⟨g, hg⟩
      · subst heq; simp
      · have hne : g ≠ h.1 := fun hs ↦ heq (Subtype.ext hs.symm)
        rw [Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne (Ne.symm heq)]
    · have hne : g ≠ h.1 := fun hs ↦ hg (hs ▸ h.2)
      rw [Finsupp.single_eq_of_ne hne, mul_zero]

private lemma inertialIncl_inertialRetract_eq_self_iff (a : WeakCrossedProduct K L G f) :
    inertialIncl K f (inertialRetract K f a) = a ↔
      ∀ g, g ∉ f.inertialSubgroup → (basis K f).repr a g = 0 := by
  classical
  refine ⟨fun ha g hg ↦ ?_, fun ha ↦ (basis K f).repr.injective <| Finsupp.ext fun g ↦ ?_⟩
  · have hcoord := congrArg (fun z ↦ (basis K f).repr z g) ha
    simpa [repr_inertialIncl, hg] using hcoord.symm
  · rw [repr_inertialIncl]
    split_ifs with hg
    · exact repr_inertialRetract K f a ⟨g, hg⟩
    · exact (ha g hg).symm

/-- The **non-inertial two-sided ideal** `I_f = bigoplus_{g ∉ H} L u_g` of
`WeakCrossedProduct K L G f` consisting of elements whose coordinates vanish on
`f.inertialSubgroup`. -/
noncomputable def nonInertialIdeal : TwoSidedIdeal (WeakCrossedProduct K L G f) :=
  TwoSidedIdeal.mk'
    {a : WeakCrossedProduct K L G f | ∀ h ∈ f.inertialSubgroup, (basis K f).repr a h = 0}
    (fun _ _ ↦ by simp)
    (fun {x y} hx hy h hh ↦ by simp [hx h hh, hy h hh])
    (fun {x} hx h hh ↦ by simp [hx h hh])
    (fun {x y} hy ↦ (inertialRetract_eq_zero_iff K f (x * y)).mp <| by
      rw [map_mul, (inertialRetract_eq_zero_iff K f y).mpr hy, mul_zero])
    (fun {x y} hx ↦ (inertialRetract_eq_zero_iff K f (x * y)).mp <| by
      rw [map_mul, (inertialRetract_eq_zero_iff K f x).mpr hx, zero_mul])

/-- Definitional carrier characterization of `WeakCrossedProduct.nonInertialIdeal`. -/
theorem nonInertialIdeal_def :
    (nonInertialIdeal K f : Set (WeakCrossedProduct K L G f)) =
      {a | ∀ h ∈ f.inertialSubgroup, (basis K f).repr a h = 0} :=
  TwoSidedIdeal.coe_mk' ..

/-- The **inertial `K`-subalgebra** `B_f = bigoplus_{h ∈ H} L u_h` of
`WeakCrossedProduct K L G f` consisting of elements supported on `f.inertialSubgroup`. -/
noncomputable def inertialSubalgebra : Subalgebra K (WeakCrossedProduct K L G f) where
  carrier := {a | ∀ g, g ∉ f.inertialSubgroup → (basis K f).repr a g = 0}
  algebraMap_mem' r g hg := by
    have hne : g ≠ 1 := fun h1 ↦ hg (h1 ▸ f.inertialSubgroup.one_mem)
    rw [_root_.Algebra.algebraMap_eq_smul_one, one_def, ← algebraMap_smul L r, map_smul,
      Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne hne, smul_zero]
  add_mem' {x y} hx hy g hg := by simp [hx g hg, hy g hg]
  mul_mem' {x y} hx hy := (inertialIncl_inertialRetract_eq_self_iff K f (x * y)).mp <| by
    rw [map_mul, map_mul, (inertialIncl_inertialRetract_eq_self_iff K f x).mpr hx,
      (inertialIncl_inertialRetract_eq_self_iff K f y).mpr hy]

/-- Definitional carrier characterization of `WeakCrossedProduct.inertialSubalgebra`. -/
theorem inertialSubalgebra_def :
    (inertialSubalgebra K f : Set (WeakCrossedProduct K L G f)) =
      {a | ∀ g, g ∉ f.inertialSubgroup → (basis K f).repr a g = 0} := (rfl)

private noncomputable def toInertialSubalgebra :
    WeakCrossedProduct K L f.inertialSubgroup (f.restrict f.inertialSubgroup) →ₐ[K]
      inertialSubalgebra K f :=
  (inertialIncl K f).codRestrict (inertialSubalgebra K f) fun b ↦
    (inertialIncl_inertialRetract_eq_self_iff K f _).mp <| by
      have hcomp := AlgHom.congr_fun (inertialRetract_comp_inertialIncl K f) b
      simpa using congrArg (inertialIncl K f) hcomp

/-- Canonical `K`-algebra isomorphism between `inertialSubalgebra K f` and the restricted weak
crossed product `WeakCrossedProduct K L f.inertialSubgroup (f.restrict f.inertialSubgroup)`. -/
noncomputable def inertialSubalgebraEquiv :
    inertialSubalgebra K f ≃ₐ[K]
      WeakCrossedProduct K L f.inertialSubgroup (f.restrict f.inertialSubgroup) :=
  AlgEquiv.ofAlgHom
    ((inertialRetract K f).comp (inertialSubalgebra K f).val)
    (toInertialSubalgebra K f)
    (AlgHom.ext fun b ↦ AlgHom.congr_fun (inertialRetract_comp_inertialIncl K f) b)
    (AlgHom.ext fun a ↦ Subtype.ext <| (inertialIncl_inertialRetract_eq_self_iff K f a.1).mpr a.2)

@[simp] theorem repr_inertialSubalgebraEquiv (a : inertialSubalgebra K f)
    (h : f.inertialSubgroup) :
    (basis K (f.restrict f.inertialSubgroup)).repr (inertialSubalgebraEquiv K f a) h =
      (basis K f).repr (a : WeakCrossedProduct K L G f) h.1 :=
  repr_inertialRetract K f a.1 h

@[simp] theorem coe_inertialSubalgebraEquiv_symm_basis (h : f.inertialSubgroup) :
    ((inertialSubalgebraEquiv K f).symm
      (basis K (f.restrict f.inertialSubgroup) h) : WeakCrossedProduct K L G f) =
      basis K f h.1 := by
  change inertialIncl K f _ = _; rw [inertialIncl, lift_basis]

@[simp] theorem coe_inertialSubalgebraEquiv_symm_inc (x : L) :
    ((inertialSubalgebraEquiv K f).symm
      (inc K (f.restrict f.inertialSubgroup) x) : WeakCrossedProduct K L G f) =
      inc K f x := by
  change inertialIncl K f _ = _; rw [inertialIncl, lift_inc]

private noncomputable def projInertialSubalgebra :
    WeakCrossedProduct K L G f →ₐ[K] inertialSubalgebra K f :=
  (toInertialSubalgebra K f).comp (inertialRetract K f)

private lemma projInertialSubalgebra_eq_zero_of_mem {a : WeakCrossedProduct K L G f}
    (ha : a ∈ (nonInertialIdeal K f).asIdeal) : projInertialSubalgebra K f a = 0 := by
  rw [TwoSidedIdeal.mem_asIdeal, nonInertialIdeal, TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq,
    ← inertialRetract_eq_zero_iff] at ha
  simp [projInertialSubalgebra, ha]

private lemma sub_coe_projInertialSubalgebra_mem (a : WeakCrossedProduct K L G f) :
    (projInertialSubalgebra K f a : WeakCrossedProduct K L G f) - a ∈
      (nonInertialIdeal K f).asIdeal := by
  rw [TwoSidedIdeal.mem_asIdeal, nonInertialIdeal, TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq,
    ← inertialRetract_eq_zero_iff, map_sub]
  have hcomp := AlgHom.congr_fun (inertialRetract_comp_inertialIncl K f) (inertialRetract K f a)
  change inertialRetract K f (inertialIncl K f (inertialRetract K f a)) - _ = 0
  simpa using sub_eq_zero.mpr hcomp

/-- Canonical `K`-algebra isomorphism between the quotient
`WeakCrossedProduct K L G f ⧸ (nonInertialIdeal K f).asIdeal` and `inertialSubalgebra K f`. -/
noncomputable def quotientNonInertialIdealAlgEquiv :
    (WeakCrossedProduct K L G f ⧸ (nonInertialIdeal K f).asIdeal) ≃ₐ[K] inertialSubalgebra K f :=
  AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ (nonInertialIdeal K f).asIdeal (projInertialSubalgebra K f)
      fun _ ha ↦ projInertialSubalgebra_eq_zero_of_mem K f ha)
    ((Ideal.Quotient.mkₐ K (nonInertialIdeal K f).asIdeal).comp (inertialSubalgebra K f).val)
    (AlgHom.ext fun b ↦ Subtype.ext <|
      (inertialIncl_inertialRetract_eq_self_iff K f b.1).mpr b.2)
    (Ideal.Quotient.algHom_ext K <| AlgHom.ext fun a ↦ by
      change Ideal.Quotient.mk (nonInertialIdeal K f).asIdeal
        (projInertialSubalgebra K f a : WeakCrossedProduct K L G f) =
        Ideal.Quotient.mk (nonInertialIdeal K f).asIdeal a
      exact Ideal.Quotient.eq.mpr (sub_coe_projInertialSubalgebra_mem K f a))

/-- Canonical ring isomorphism between
`WeakCrossedProduct K L G f ⧸ (nonInertialIdeal K f).asIdeal` and `inertialSubalgebra K f`. -/
noncomputable def quotientNonInertialIdealRingEquiv :
    (WeakCrossedProduct K L G f ⧸ (nonInertialIdeal K f).asIdeal) ≃+* inertialSubalgebra K f :=
  (quotientNonInertialIdealAlgEquiv K f).toRingEquiv

/-- Definitional unfolding of `WeakCrossedProduct.quotientNonInertialIdealRingEquiv`. -/
theorem quotientNonInertialIdealRingEquiv_def :
    quotientNonInertialIdealRingEquiv K f =
      (quotientNonInertialIdealAlgEquiv K f).toRingEquiv := (rfl)

@[simp] theorem quotientNonInertialIdealRingEquiv_symm_apply (b : inertialSubalgebra K f) :
    (quotientNonInertialIdealRingEquiv K f).symm b =
      Ideal.Quotient.mk (nonInertialIdeal K f).asIdeal (b : WeakCrossedProduct K L G f) := (rfl)

variable {K f}

@[grind =] theorem mem_nonInertialIdeal_iff {a : WeakCrossedProduct K L G f} :
    a ∈ nonInertialIdeal K f ↔ ∀ h ∈ f.inertialSubgroup, (basis K f).repr a h = 0 :=
  TwoSidedIdeal.mem_mk' ..

/-- A basis element `basis K f σ` belongs to `nonInertialIdeal K f` iff `σ ∉ f.inertialSubgroup`.
-/
@[simp] theorem basis_mem_nonInertialIdeal_iff (σ : G) :
    basis K f σ ∈ nonInertialIdeal K f ↔ σ ∉ f.inertialSubgroup := by
  rw [mem_nonInertialIdeal_iff]
  refine ⟨fun h hσ ↦ (one_ne_zero : (1 : L) ≠ 0)
    (by simpa [Module.Basis.repr_self] using h σ hσ), fun hσ h hh ↦ ?_⟩
  have hne : h ≠ σ := fun heq ↦ hσ (heq ▸ hh)
  rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne hne]

/-- A monomial `x • basis K f σ` belongs to `nonInertialIdeal K f` iff `x = 0` or
`σ ∉ f.inertialSubgroup`. -/
theorem smul_basis_mem_nonInertialIdeal_iff (σ : G) (x : L) :
    x • basis K f σ ∈ nonInertialIdeal K f ↔ x = 0 ∨ σ ∉ f.inertialSubgroup := by
  by_cases hx : x = 0
  · simp [hx]
  · refine ⟨fun h ↦ Or.inr fun hσ ↦ hx ?_, fun h ↦ ?_⟩
    · simpa [Module.Basis.repr_self] using (mem_nonInertialIdeal_iff.mp h) σ hσ
    · rw [smul_def]
      exact (nonInertialIdeal K f).mul_mem_left _ _
        ((basis_mem_nonInertialIdeal_iff σ).mpr (h.resolve_left hx))

@[grind =] theorem mem_inertialSubalgebra_iff {a : WeakCrossedProduct K L G f} :
    a ∈ inertialSubalgebra K f ↔ ∀ g, g ∉ f.inertialSubgroup → (basis K f).repr a g = 0 := Iff.rfl

@[simp] theorem basis_mem_inertialSubalgebra_iff (σ : G) :
    basis K f σ ∈ inertialSubalgebra K f ↔ σ ∈ f.inertialSubgroup := by
  rw [mem_inertialSubalgebra_iff]
  refine ⟨fun h ↦ by_contra fun hσ ↦ (one_ne_zero : (1 : L) ≠ 0)
    (by simpa [Module.Basis.repr_self] using h σ hσ), fun hσ g hg ↦ ?_⟩
  have hne : g ≠ σ := fun heq ↦ hg (heq ▸ hσ)
  rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne hne]

@[simp] theorem inc_mem_inertialSubalgebra (x : L) : inc K f x ∈ inertialSubalgebra K f := by
  intro g hg
  have hne : g ≠ 1 := fun h1 ↦ hg (h1 ▸ f.inertialSubgroup.one_mem)
  rw [inc_apply, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
    Finsupp.single_eq_of_ne hne, smul_zero]

end InertialDecomposition

/-! ### 3. Nilpotency of `nonInertialIdeal`, exact Jacobson radical, and `I_e ^ 2` -/

section SupportInduction
variable {K : Type u} {L : Type v} {G : Type w} [CommSemiring K] [CommRing L] [Algebra K L]
  [Monoid G] [MulSemiringAction G L] [SMulCommClass G K L]

private lemma ideal_sq {R : Type*} [Ring R] (I : Ideal R) : I ^ 2 = I * I := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, Submodule.pow_succ, Submodule.pow_one]

@[elab_as_elim]
private lemma induction_on_support {f : WeakTwoCocycle G L}
    {motive : WeakCrossedProduct K L G f → Prop} (a : WeakCrossedProduct K L G f)
    (zero : motive 0) (add : ∀ x y, motive x → motive y → motive (x + y))
    (smul_basis : ∀ σ, (basis K f).repr a σ ≠ 0 →
      motive ((basis K f).repr a σ • basis K f σ)) : motive a := by
  classical
  have hsum : ∑ σ ∈ ((basis K f).repr a).support, (basis K f).repr a σ • basis K f σ = a := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (basis K f).linearCombination_repr a
  rw [← hsum]
  exact Finset.sum_induction _ motive add zero
    fun σ hσ ↦ smul_basis σ (Finsupp.mem_support_iff.mp hσ)
end SupportInduction

section NilpotencyAndSq
variable {K : Type u} {L : Type v} {G : Type w} [CommSemiring K] [CommRing L] [IsDomain L]
  [Algebra K L] [Group G] [MulSemiringAction G L] [SMulCommClass G K L]

private def HasStrictCosetChain (f : WeakTwoCocycle G L) (k : ℕ) (g : G) : Prop :=
  ∃ p : Fin (k + 1) → G, p (Fin.last k) = g ∧
    ∀ i : Fin k, (p i.castSucc)⁻¹ * p i.succ ∉ f.inertialSubgroup ∧
      f.toFun (p i.castSucc) ((p i.castSucc)⁻¹ * p i.succ) ≠ 0

private lemma hasStrictCosetChain_snoc {f : WeakTwoCocycle G L} {k : ℕ} {g τ : G}
    (hg : HasStrictCosetChain f k g) (hτ : τ ∉ f.inertialSubgroup) (hfgt : f.toFun g τ ≠ 0) :
    HasStrictCosetChain f (k + 1) (g * τ) := by
  obtain ⟨p, hlast, hstep⟩ := hg
  refine ⟨Fin.snoc p (g * τ), by simp, Fin.lastCases ?_ fun j ↦ ?_⟩
  · simp only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, hlast, inv_mul_cancel_left]
    exact ⟨hτ, hfgt⟩
  · simp only [← Fin.castSucc_succ, Fin.snoc_castSucc]; exact hstep j

private lemma hasStrictCosetChain_of_mem_pow {f : WeakTwoCocycle G L} :
    ∀ {k : ℕ} {a : WeakCrossedProduct K L G f},
      a ∈ (nonInertialIdeal K f).asIdeal ^ k →
      ∀ g : G, (basis K f).repr a g ≠ 0 → HasStrictCosetChain f k g
  | 0, _, _, g, _ => ⟨fun _ ↦ g, rfl, fun i ↦ Fin.elim0 i⟩
  | k + 1, a, ha, g, hg => by
    rw [Submodule.pow_succ] at ha
    revert g hg
    refine Submodule.mul_induction_on ha (fun x hx y hy ↦ ?_) fun u v hu hv g hg ↦ ?_
    · refine induction_on_support x (fun g hg ↦ by simp at hg) (fun u₁ u₂ hu₁ hu₂ g hg ↦ ?_)
        fun σ hσ ↦ ?_
      · rw [add_mul, map_add, Finsupp.add_apply] at hg
        by_cases h₁ : (basis K f).repr (u₁ * y) g ≠ 0
        · exact hu₁ g h₁
        · exact hu₂ g (by rw [not_not.mp h₁, zero_add] at hg; exact hg)
      · refine induction_on_support y (fun g hg ↦ by simp at hg) (fun v₁ v₂ hv₁ hv₂ g hg ↦ ?_)
          fun τ hτ g hg ↦ ?_
        · rw [mul_add, map_add, Finsupp.add_apply] at hg
          by_cases h₁ : (basis K f).repr (((basis K f).repr x σ • basis K f σ) * v₁) g ≠ 0
          · exact hv₁ g h₁
          · exact hv₂ g (by rw [not_not.mp h₁, zero_add] at hg; exact hg)
        · rw [smul_basis_mul_smul_basis, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
            smul_eq_mul] at hg
          have hge : σ * τ = g := by_contra fun hne ↦
            hg (by rw [Finsupp.single_eq_of_ne (Ne.symm hne), mul_zero])
          subst hge
          rw [Finsupp.single_eq_same, mul_one] at hg
          have hτ_notMem : τ ∉ f.inertialSubgroup := fun hτ_mem ↦
            hτ ((mem_nonInertialIdeal_iff.mp (TwoSidedIdeal.mem_asIdeal.mp hy)) τ hτ_mem)
          exact hasStrictCosetChain_snoc (hasStrictCosetChain_of_mem_pow hx σ hσ) hτ_notMem
            (right_ne_zero_of_mul hg)
    · rw [map_add, Finsupp.add_apply] at hg
      by_cases h₁ : (basis K f).repr u g ≠ 0
      · exact hu g h₁
      · exact hv g (by rw [not_not.mp h₁, zero_add] at hg; exact hg)

private lemma cosetRel_strict_of_chain {f : WeakTwoCocycle G L} {m : ℕ} {p : Fin (m + 1) → G}
    (hstep : ∀ i : Fin m, (p i.castSucc)⁻¹ * p i.succ ∉ f.inertialSubgroup ∧
      f.toFun (p i.castSucc) ((p i.castSucc)⁻¹ * p i.succ) ≠ 0) :
    ∀ {i j : Fin (m + 1)}, i < j →
      f.cosetRel (QuotientGroup.mk (p i)) (QuotientGroup.mk (p j)) ∧
        (QuotientGroup.mk (p i) : G ⧸ f.inertialSubgroup) ≠ QuotientGroup.mk (p j) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  change i < j at hij
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, j = i + (d + 1) := ⟨j - i - 1, by omega⟩
  induction d with
  | zero =>
    have hs := hstep ⟨i, by omega⟩
    exact ⟨(f.cosetRel_mk _ _).mpr hs.2, fun heq ↦ hs.1 (QuotientGroup.eq.mp heq)⟩
  | succ d ih =>
    have hlt1 : i + (d + 1) < m + 1 := by omega
    obtain ⟨hrel₁, _⟩ := ih hlt1 (by omega)
    have hs := hstep ⟨i + (d + 1), by omega⟩
    have hrel₂ : f.cosetRel (QuotientGroup.mk (p ⟨i + (d + 1), hlt1⟩))
        (QuotientGroup.mk (p ⟨i + (d + 1 + 1), hj⟩)) := (f.cosetRel_mk _ _).mpr hs.2
    have hne₂ : (QuotientGroup.mk (p ⟨i + (d + 1), hlt1⟩) : G ⧸ f.inertialSubgroup) ≠
        QuotientGroup.mk (p ⟨i + (d + 1 + 1), hj⟩) := fun heq ↦ hs.1 (QuotientGroup.eq.mp heq)
    exact ⟨f.cosetRel_trans hrel₁ hrel₂, fun heq ↦ hne₂ (f.cosetRel_antisymm hrel₂ (heq ▸ hrel₁))⟩

variable (K) in
/-- **Nilpotency of `nonInertialIdeal`**: when `G ⧸ f.inertialSubgroup` is finite of cardinality
`m = Nat.card (G ⧸ f.inertialSubgroup)`, `(nonInertialIdeal K f).asIdeal ^ m = ⊥`. -/
theorem pow_card_nonInertialIdeal_eq_bot (f : WeakTwoCocycle G L)
    [Finite (G ⧸ f.inertialSubgroup)] :
    (nonInertialIdeal K f).asIdeal ^ Nat.card (G ⧸ f.inertialSubgroup) = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  rw [Submodule.mem_bot]
  by_contra ha0
  have hsupp : ∃ g : G, (basis K f).repr a g ≠ 0 := by
    by_contra h; push Not at h
    exact ha0 ((basis K f).repr.injective (Finsupp.ext fun g ↦ by simpa using h g))
  obtain ⟨g, hg⟩ := hsupp
  obtain ⟨p, -, hstep⟩ := hasStrictCosetChain_of_mem_pow ha g hg
  let q : Fin (Nat.card (G ⧸ f.inertialSubgroup) + 1) → G ⧸ f.inertialSubgroup :=
    fun i ↦ QuotientGroup.mk (p i)
  have hq_inj : Function.Injective q := fun i j hij ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij (cosetRel_strict_of_chain hstep hlt).2
    · rfl
    · exact absurd hij.symm (cosetRel_strict_of_chain hstep hgt).2
  have hcard := Nat.card_le_card_of_injective q hq_inj
  rw [Nat.card_fin] at hcard; omega

variable (K) in
/-- When `G ⧸ f.inertialSubgroup` is finite, `(nonInertialIdeal K f).asIdeal` is contained in the
Jacobson radical `Ring.jacobson (WeakCrossedProduct K L G f)`. -/
theorem nonInertialIdeal_le_jacobson (f : WeakTwoCocycle G L) [Finite (G ⧸ f.inertialSubgroup)] :
    (nonInertialIdeal K f).asIdeal ≤ Ring.jacobson (WeakCrossedProduct K L G f) := by
  intro x hx
  refine Ring.mem_jacobson_of_forall_isNilpotent_mul fun y ↦ ⟨Nat.card (G ⧸ f.inertialSubgroup), ?_⟩
  have hpow : (y * x) ^ Nat.card (G ⧸ f.inertialSubgroup) ∈
      (nonInertialIdeal K f).asIdeal ^ Nat.card (G ⧸ f.inertialSubgroup) :=
    Ideal.pow_mem_pow ((nonInertialIdeal K f).asIdeal.mul_mem_left y hx) _
  rwa [pow_card_nonInertialIdeal_eq_bot K f, Submodule.mem_bot] at hpow

/-- Explicit coordinate formula for `(nonInertialIdeal K e).asIdeal ^ 2` when `e` is idempotent. -/
theorem mem_nonInertialIdeal_sq_iff {e : WeakTwoCocycle G L} (he : e.IsIdempotent)
    {a : WeakCrossedProduct K L G e} :
    a ∈ (nonInertialIdeal K e).asIdeal ^ 2 ↔
      (∀ h ∈ e.inertialSubgroup, (basis K e).repr a h = 0) ∧
        ∀ g ∉ e.inertialSubgroup,
          (∀ σ ∉ e.inertialSubgroup, ∀ τ ∉ e.inertialSubgroup, σ * τ = g → e.toFun σ τ = 0) →
            (basis K e).repr a g = 0 := by
  refine ⟨fun ha ↦ ?_, fun ⟨haH, haG⟩ ↦ ?_⟩
  · have haI : a ∈ (nonInertialIdeal K e).asIdeal :=
      (Ideal.pow_le_self (by decide : 2 ≠ 0)) ha
    refine ⟨mem_nonInertialIdeal_iff.mp (TwoSidedIdeal.mem_asIdeal.mp haI), fun g _ hzero ↦ ?_⟩
    rw [ideal_sq] at ha
    refine Submodule.mul_induction_on ha (fun x hx y hy ↦ ?_) fun u v hu hv ↦ by simp [hu, hv]
    refine induction_on_support x (by rw [zero_mul, map_zero, Finsupp.zero_apply])
      (fun u₁ u₂ hu₁ hu₂ ↦ by simp [add_mul, hu₁, hu₂]) fun σ hσ ↦ ?_
    refine induction_on_support y (by rw [mul_zero, map_zero, Finsupp.zero_apply])
      (fun v₁ v₂ hv₁ hv₂ ↦ by simp [mul_add, hv₁, hv₂]) fun τ hτ ↦ ?_
    have hσ_not : σ ∉ e.inertialSubgroup := fun h ↦
      hσ ((mem_nonInertialIdeal_iff.mp (TwoSidedIdeal.mem_asIdeal.mp hx)) σ h)
    have hτ_not : τ ∉ e.inertialSubgroup := fun h ↦
      hτ ((mem_nonInertialIdeal_iff.mp (TwoSidedIdeal.mem_asIdeal.mp hy)) τ h)
    rw [smul_basis_mul_smul_basis]
    by_cases hmul : σ * τ = g
    · rw [hzero σ hσ_not τ hτ_not hmul, mul_zero, zero_smul, map_zero, Finsupp.zero_apply]
    · rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne
        (Ne.symm hmul), smul_zero]
  · rw [ideal_sq]
    refine induction_on_support a (Submodule.zero_mem _)
      (fun u v hu hv ↦ Submodule.add_mem _ hu hv) fun g hg ↦ ?_
    have hg_not : g ∉ e.inertialSubgroup := fun h ↦ hg (haH g h)
    have hex : ∃ σ, σ ∉ e.inertialSubgroup ∧ ∃ τ, τ ∉ e.inertialSubgroup ∧
        σ * τ = g ∧ e.toFun σ τ ≠ 0 := by
      by_contra h; push Not at h; exact hg (haG g hg_not h)
    obtain ⟨σ, hσ, τ, hτ, rfl, heστ⟩ := hex
    have hprod : ((basis K e).repr a (σ * τ) • basis K e σ) * ((1 : L) • basis K e τ) =
        (basis K e).repr a (σ * τ) • basis K e (σ * τ) := by
      rw [smul_basis_mul_smul_basis, smul_one, mul_one, he.eq_one_of_ne_zero heστ, mul_one]
    rw [← hprod, one_smul]
    exact Submodule.mul_mem_mul
      (TwoSidedIdeal.mem_asIdeal.mpr
        ((smul_basis_mem_nonInertialIdeal_iff σ _).mpr (Or.inr hσ)))
      (TwoSidedIdeal.mem_asIdeal.mpr ((basis_mem_nonInertialIdeal_iff τ).mpr hτ))

/-- A basis element `basis K e g` of an idempotent weak crossed product belongs to
`(nonInertialIdeal K e).asIdeal ^ 2` iff `g = σ * τ` for some `σ, τ ∉ e.inertialSubgroup` with
`e(σ, τ) = 1`. -/
theorem basis_mem_nonInertialIdeal_sq_iff {e : WeakTwoCocycle G L} (he : e.IsIdempotent) (g : G) :
    basis K e g ∈ (nonInertialIdeal K e).asIdeal ^ 2 ↔
      ∃ σ ∉ e.inertialSubgroup, ∃ τ ∉ e.inertialSubgroup, σ * τ = g ∧ e.toFun σ τ = 1 := by
  rw [mem_nonInertialIdeal_sq_iff he]
  refine ⟨fun ⟨hH, hG⟩ ↦ ?_, fun ⟨σ, hσ, τ, hτ, hmul, he1⟩ ↦ ?_⟩
  · have hg : g ∉ e.inertialSubgroup := fun hg ↦
      (one_ne_zero : (1 : L) ≠ 0) (by simpa [Module.Basis.repr_self] using hH g hg)
    by_contra hnot
    refine (one_ne_zero : (1 : L) ≠ 0)
      (by simpa [Module.Basis.repr_self] using hG g hg fun σ hσ τ hτ hmul ↦ ?_)
    exact (he.eq_zero_or_one σ τ).resolve_right fun he1 ↦ hnot ⟨σ, hσ, τ, hτ, hmul, he1⟩
  · subst hmul
    have hg : σ * τ ∉ e.inertialSubgroup := fun hmem ↦
      one_ne_zero (he1 ▸ toFun_eq_zero_of_mul_mem_of_left_notMem e hσ hmem)
    refine ⟨fun h hh ↦ ?_, fun g' _ hzero ↦ ?_⟩
    · have hne : h ≠ σ * τ := fun heq ↦ hg (heq ▸ hh)
      rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne hne]
    · by_cases heq : σ * τ = g'
      · exact absurd (he1.symm.trans (hzero σ hσ τ hτ heq)) one_ne_zero
      · rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm heq)]

end NilpotencyAndSq

section ExactJacobson

variable {K : Type u} {L : Type v} {G : Type w}
  [CommRing K] [CommRing L] [IsDomain L] [Algebra K L]
  [Group G] [MulSemiringAction G L] [SMulCommClass G K L]

private lemma jacobson_eq_bot_of_ringEquiv {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S)
    (hS : Ring.jacobson S = ⊥) : Ring.jacobson R = ⊥ := by
  have : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  rw [← le_bot_iff]
  have hle := Ring.le_comap_jacobson e.toRingHom
  rw [hS] at hle
  refine hle.trans fun r hr ↦ ?_
  rw [Ideal.mem_comap, Submodule.mem_bot] at hr
  exact (Submodule.mem_bot R).mpr (e.injective (hr.trans (map_zero _).symm))

/-- **Exact Jacobson radical**: when `G ⧸ f.inertialSubgroup` is finite and
`Ring.jacobson (inertialSubalgebra K f) = ⊥`, the Jacobson radical of
`WeakCrossedProduct K L G f` equals `(nonInertialIdeal K f).asIdeal`. -/
theorem jacobson_eq_nonInertialIdeal {f : WeakTwoCocycle G L} [Finite (G ⧸ f.inertialSubgroup)]
    (hjac : Ring.jacobson (inertialSubalgebra K f) = ⊥) :
    Ring.jacobson (WeakCrossedProduct K L G f) = (nonInertialIdeal K f).asIdeal :=
  le_antisymm
    (Ring.jacobson_le_of_eq_bot
      (jacobson_eq_bot_of_ringEquiv (quotientNonInertialIdealRingEquiv K f) hjac))
    (nonInertialIdeal_le_jacobson K f)

end ExactJacobson

section FieldJacobson

private noncomputable def unitCrossedSystem (K : Type u) {L : Type v} {H : Type*}
    [CommRing K] [Field L] [Algebra K L] [Group H] [MulSemiringAction H L] [SMulCommClass H K L]
    {c : WeakTwoCocycle H L} (hc : c.IsUnitValued) : CrossedSystem K L H where
  action h := MulSemiringAction.toAlgAut H K L h
  factor h₁ h₂ := ((c.isUnitValued_iff.mp hc) h₁ h₂).unit
  factor_one_left h := Units.ext <| by rw [IsUnit.unit_spec, c.toFun_one_left, Units.val_one]
  action_mul h₁ h₂ d := by change (h₁ • (h₂ • d)) * _ = _ * ((h₁ * h₂) • d); rw [mul_smul, mul_comm]
  factor_assoc h₁ h₂ h₃ := by simp only [IsUnit.unit_spec]; exact c.cocycle h₁ h₂ h₃

private noncomputable def toUnitCrossedAlgHom (K : Type u) {L : Type v} {H : Type*}
    [CommRing K] [Field L] [Algebra K L] [Group H] [MulSemiringAction H L] [SMulCommClass H K L]
    {c : WeakTwoCocycle H L} (hc : c.IsUnitValued) :
    WeakCrossedProduct K L H c →ₐ[K] CrossedSystem.Algebra (unitCrossedSystem K hc) :=
  lift (CrossedSystem.Algebra.inc (unitCrossedSystem K hc))
    (CrossedSystem.Algebra.basis (unitCrossedSystem K hc))
    (fun h x ↦ CrossedSystem.Algebra.basis_mul_inc h x)
    (fun h₁ h₂ ↦ by
      rw [CrossedSystem.Algebra.basis_mul_basis]
      have hfac : ((unitCrossedSystem K hc).factor h₁ h₂ : L) = c.toFun h₁ h₂ :=
        ((c.isUnitValued_iff.mp hc) h₁ h₂).unit_spec
      rw [hfac])
    CrossedSystem.Algebra.basis_one

private noncomputable def fromUnitCrossedAlgHom (K : Type u) {L : Type v} {H : Type*}
    [CommRing K] [Field L] [Algebra K L] [Group H] [MulSemiringAction H L] [SMulCommClass H K L]
    {c : WeakTwoCocycle H L} (hc : c.IsUnitValued) :
    CrossedSystem.Algebra (unitCrossedSystem K hc) →ₐ[K] WeakCrossedProduct K L H c :=
  CrossedSystem.Algebra.lift (inc K c) (basis K c) (fun h x ↦ basis_mul_inc h x)
    (fun h₁ h₂ ↦ by
      rw [basis_mul_basis]
      have hfac : ((unitCrossedSystem K hc).factor h₁ h₂ : L) = c.toFun h₁ h₂ :=
        ((c.isUnitValued_iff.mp hc) h₁ h₂).unit_spec
      rw [hfac])
    basis_one

private noncomputable def unitCrossedSystemRingEquiv (K : Type u) {L : Type v} {H : Type*}
    [CommRing K] [Field L] [Algebra K L] [Group H] [MulSemiringAction H L] [SMulCommClass H K L]
    {c : WeakTwoCocycle H L} (hc : c.IsUnitValued) :
    WeakCrossedProduct K L H c ≃+* CrossedSystem.Algebra (unitCrossedSystem K hc) :=
  (AlgEquiv.ofAlgHom (toUnitCrossedAlgHom K hc) (fromUnitCrossedAlgHom K hc)
    (CrossedSystem.Algebra.algHom_ext
      (fun x ↦ (congrArg (toUnitCrossedAlgHom K hc)
        (CrossedSystem.Algebra.lift_inc _ _ _ _ _ x)).trans (lift_inc _ _ _ _ _ x))
      fun h ↦ (congrArg (toUnitCrossedAlgHom K hc)
        (CrossedSystem.Algebra.lift_basis _ _ _ _ _ h)).trans (lift_basis _ _ _ _ _ h))
    (algHom_ext
      (fun x ↦ (congrArg (fromUnitCrossedAlgHom K hc)
        (lift_inc _ _ _ _ _ x)).trans (CrossedSystem.Algebra.lift_inc _ _ _ _ _ x))
      fun h ↦ (congrArg (fromUnitCrossedAlgHom K hc)
        (lift_basis _ _ _ _ _ h)).trans
          (CrossedSystem.Algebra.lift_basis _ _ _ _ _ h))).toRingEquiv

variable (K : Type u) {L : Type v} {G : Type w}
  [CommRing K] [Field L] [Algebra K L]
  [Group G] [MulSemiringAction G L] [SMulCommClass G K L]
  (f : WeakTwoCocycle G L) [FaithfulSMul f.inertialSubgroup L]

/-- Over a field `L` on which `f.inertialSubgroup` acts faithfully by `K`-algebra automorphisms,
`inertialSubalgebra K f` is a simple ring. -/
theorem isSimpleRing_inertialSubalgebra : IsSimpleRing (inertialSubalgebra K f) := by
  have hf_unit : (f.restrict f.inertialSubgroup).IsUnitValued :=
    f.isUnitValued_restrict_inertialSubgroup
  let c := unitCrossedSystem K hf_unit
  have hc_outer : PaperLib.CrossedSystem.IsOuterAction c := by
    rw [PaperLib.CrossedSystem.isOuterAction_of_comm]
    intro h hh hact
    refine hh (eq_of_smul_eq_smul fun x : L ↦ ?_)
    simpa [c, unitCrossedSystem] using DFunLike.congr_fun hact x
  exact IsSimpleRing.of_ringEquiv
    ((inertialSubalgebraEquiv K f).toRingEquiv.trans (unitCrossedSystemRingEquiv K hf_unit)).symm
    (PaperLib.CrossedSystem.Algebra.isSimpleRing_of_isOuterAction hc_outer)

/-- Over a field `L` with `[FaithfulSMul f.inertialSubgroup L]` and finite index
`[Finite (G ⧸ f.inertialSubgroup)]`, the Jacobson radical of `WeakCrossedProduct K L G f` equals
`(nonInertialIdeal K f).asIdeal`. -/
theorem jacobson_eq_nonInertialIdeal_of_field [Finite (G ⧸ f.inertialSubgroup)] :
    Ring.jacobson (WeakCrossedProduct K L G f) = (nonInertialIdeal K f).asIdeal := by
  have hsimple := isSimpleRing_inertialSubalgebra K f
  have : Nontrivial (inertialSubalgebra K f) := (isSimpleRing_iff_isTwoSided_imp.mp hsimple).1
  exact jacobson_eq_nonInertialIdeal <|
    ((isSimpleRing_iff_isTwoSided_imp.mp hsimple).2 (Ring.jacobson (inertialSubalgebra K f))
      inferInstance).resolve_right (Ring.jacobson_lt_top (inertialSubalgebra K f)).ne

end FieldJacobson

/-! ### 4. First-layer radical basis locus `N₁(e)` -/

section FirstLayerDef
variable (K : Type u) {L : Type v} {G : Type w} [CommSemiring K] [CommRing L] [Algebra K L]
  [Monoid G] [MulSemiringAction G L] [SMulCommClass G K L] (e : WeakTwoCocycle G L)

/-- The **first-layer radical basis locus**
`N₁(e) = {σ ∈ G | basis K e σ ∈ J(A_e) ∧ basis K e σ ∉ J(A_e) ^ 2}` of a weak crossed product. -/
def firstLayerRadicalLocus : Set G :=
  {σ : G | basis K e σ ∈ Ring.jacobson (WeakCrossedProduct K L G e) ∧
    basis K e σ ∉ Ring.jacobson (WeakCrossedProduct K L G e) ^ 2}

/-- Definitional unfolding of `WeakCrossedProduct.firstLayerRadicalLocus`. -/
theorem firstLayerRadicalLocus_def :
    firstLayerRadicalLocus K e =
      {σ : G | basis K e σ ∈ Ring.jacobson (WeakCrossedProduct K L G e) ∧
        basis K e σ ∉ Ring.jacobson (WeakCrossedProduct K L G e) ^ 2} := (rfl)

variable {K e}
@[simp, grind =] theorem mem_firstLayerRadicalLocus_iff {σ : G} :
    σ ∈ firstLayerRadicalLocus K e ↔
      basis K e σ ∈ Ring.jacobson (WeakCrossedProduct K L G e) ∧
        basis K e σ ∉ Ring.jacobson (WeakCrossedProduct K L G e) ^ 2 := Iff.rfl
end FirstLayerDef

section FirstLayerBiInvariance
variable {K : Type u} {L : Type v} {G : Type w} [CommSemiring K] [CommRing L] [IsDomain L]
  [Algebra K L] [Group G] [MulSemiringAction G L] [SMulCommClass G K L]

private lemma unit_mul_mem_ideal_iff {R : Type*} [Ring R] (I : Ideal R) (u : Rˣ) (x : R) :
    (u : R) * x ∈ I ↔ x ∈ I :=
  ⟨fun h ↦ by simpa [← mul_assoc] using I.mul_mem_left (↑u⁻¹ : R) h, fun h ↦ I.mul_mem_left _ h⟩

private lemma mul_unit_mem_ideal_iff {R : Type*} [Ring R] (I : Ideal R) [I.IsTwoSided]
    (u : Rˣ) (x : R) : x * (u : R) ∈ I ↔ x ∈ I :=
  ⟨fun h ↦ by simpa [mul_assoc] using I.mul_mem_right (↑u⁻¹ : R) h, fun h ↦ I.mul_mem_right _ h⟩

/-- Left invariance of `firstLayerRadicalLocus K e` under `e.inertialSubgroup` for an idempotent
weak `2`-cocycle `e`. -/
theorem mul_mem_firstLayerRadicalLocus {e : WeakTwoCocycle G L} (he : e.IsIdempotent)
    {h a : G} (hh : h ∈ e.inertialSubgroup) (ha : a ∈ firstLayerRadicalLocus K e) :
    h * a ∈ firstLayerRadicalLocus K e := by
  have hu : IsUnit (e.toFun h h⁻¹) := he.isUnit_of_ne_zero (e.mem_inertialSubgroup_iff.mp hh)
  have hmul : (basisUnit K e h hu : WeakCrossedProduct K L G e) * basis K e a =
      basis K e (h * a) := by
    rw [val_basisUnit, basis_mul_basis, he.inertial_mul_eq_one hh a, map_one, one_mul]
  rwa [mem_firstLayerRadicalLocus_iff, ← hmul, unit_mul_mem_ideal_iff, unit_mul_mem_ideal_iff]

/-- Right invariance of `firstLayerRadicalLocus K e` under `e.inertialSubgroup` for an idempotent
weak `2`-cocycle `e`. -/
theorem mem_firstLayerRadicalLocus_mul {e : WeakTwoCocycle G L} (he : e.IsIdempotent)
    {a h : G} (ha : a ∈ firstLayerRadicalLocus K e) (hh : h ∈ e.inertialSubgroup) :
    a * h ∈ firstLayerRadicalLocus K e := by
  have hu : IsUnit (e.toFun h h⁻¹) := he.isUnit_of_ne_zero (e.mem_inertialSubgroup_iff.mp hh)
  have hmul : basis K e a * (basisUnit K e h hu : WeakCrossedProduct K L G e) =
      basis K e (a * h) := by
    rw [val_basisUnit, basis_mul_basis, he.mul_inertial_eq_one a hh, map_one, one_mul]
  rwa [mem_firstLayerRadicalLocus_iff, ← hmul, mul_unit_mem_ideal_iff, mul_unit_mem_ideal_iff]

/-- Double-coset `(H, H)`-bi-invariance of `firstLayerRadicalLocus K e` for an idempotent weak
`2`-cocycle `e`. -/
theorem mul_mul_mem_firstLayerRadicalLocus {e : WeakTwoCocycle G L} (he : e.IsIdempotent)
    {h₁ a h₂ : G} (hh₁ : h₁ ∈ e.inertialSubgroup) (ha : a ∈ firstLayerRadicalLocus K e)
    (hh₂ : h₂ ∈ e.inertialSubgroup) : h₁ * a * h₂ ∈ firstLayerRadicalLocus K e :=
  mem_firstLayerRadicalLocus_mul he (mul_mem_firstLayerRadicalLocus he hh₁ ha) hh₂
end FirstLayerBiInvariance

section FirstLayerTFAE
variable {K : Type u} {L : Type v} {G : Type w} [CommRing K] [CommRing L] [IsDomain L]
  [Algebra K L] [Group G] [MulSemiringAction G L] [SMulCommClass G K L]

private lemma mk_eq_mk_one_iff (H : Subgroup G) (g : G) :
    (QuotientGroup.mk g : G ⧸ H) = QuotientGroup.mk 1 ↔ g ∈ H := by
  rw [eq_comm, QuotientGroup.eq, inv_one, one_mul]

/-- Cocycle-vanishing characterization of `firstLayerRadicalLocus K e` when
`G ⧸ e.inertialSubgroup` is finite and `Ring.jacobson (inertialSubalgebra K e) = ⊥`. -/
theorem mem_firstLayerRadicalLocus_iff_cocycle {e : WeakTwoCocycle G L}
    [Finite (G ⧸ e.inertialSubgroup)] (he : e.IsIdempotent)
    (hjac : Ring.jacobson (inertialSubalgebra K e) = ⊥) {g : G} :
    g ∈ firstLayerRadicalLocus K e ↔
      g ∉ e.inertialSubgroup ∧
        ∀ σ ∉ e.inertialSubgroup, ∀ τ ∉ e.inertialSubgroup, σ * τ = g → e.toFun σ τ = 0 := by
  rw [mem_firstLayerRadicalLocus_iff, jacobson_eq_nonInertialIdeal hjac,
    TwoSidedIdeal.mem_asIdeal, basis_mem_nonInertialIdeal_iff,
    basis_mem_nonInertialIdeal_sq_iff he]
  refine and_congr_right fun _ ↦ ⟨fun hnot σ hσ τ hτ hmul ↦ ?_, fun hzero ⟨σ, hσ, τ, hτ, hm, h1⟩ ↦
    one_ne_zero (h1.symm.trans (hzero σ hσ τ hτ hm))⟩
  exact (he.eq_zero_or_one σ τ).resolve_right fun he1 ↦ hnot ⟨σ, hσ, τ, hτ, hmul, he1⟩

/-- Covering-coset characterization of `firstLayerRadicalLocus K e` in `(G ⧸ H, e.cosetRel)` when
`G ⧸ e.inertialSubgroup` is finite and `Ring.jacobson (inertialSubalgebra K e) = ⊥`. -/
theorem mem_firstLayerRadicalLocus_iff_cosetRel {e : WeakTwoCocycle G L}
    [Finite (G ⧸ e.inertialSubgroup)] (he : e.IsIdempotent)
    (hjac : Ring.jacobson (inertialSubalgebra K e) = ⊥) {g : G} :
    g ∈ firstLayerRadicalLocus K e ↔
      (QuotientGroup.mk g : G ⧸ e.inertialSubgroup) ≠ QuotientGroup.mk 1 ∧
        ∀ q : G ⧸ e.inertialSubgroup, e.cosetRel (QuotientGroup.mk 1) q →
          e.cosetRel q (QuotientGroup.mk g) → q = QuotientGroup.mk 1 ∨ q = QuotientGroup.mk g := by
  rw [mem_firstLayerRadicalLocus_iff_cocycle he hjac, ne_eq, mk_eq_mk_one_iff]
  refine and_congr_right fun _ ↦ ⟨fun hzero q _ hqg ↦ ?_, fun hcov σ hσ τ hτ hmul ↦ ?_⟩
  · induction q using QuotientGroup.induction_on with | H σ =>
    rw [or_iff_not_imp_left]
    intro hσ1
    have hσ : σ ∉ e.inertialSubgroup := mt (mk_eq_mk_one_iff _ σ).mpr hσ1
    by_contra hσg
    have hτ : σ⁻¹ * g ∉ e.inertialSubgroup := mt QuotientGroup.eq.mpr hσg
    exact (e.cosetRel_mk σ g).mp hqg (hzero σ hσ (σ⁻¹ * g) hτ (mul_inv_cancel_left σ g))
  · subst hmul
    by_contra hne0
    have hrel : e.cosetRel (QuotientGroup.mk σ) (QuotientGroup.mk (σ * τ)) := by
      rw [e.cosetRel_mk, inv_mul_cancel_left]; exact hne0
    rcases hcov (QuotientGroup.mk σ) (e.cosetRel_one_left _) hrel with h1 | hστ
    · exact hσ ((mk_eq_mk_one_iff _ σ).mp h1)
    · exact hτ (by simpa [inv_mul_cancel_left] using QuotientGroup.eq.mp hστ)

/-- Three-way equivalence (`List.TFAE`) characterizing `firstLayerRadicalLocus K e` via radical
membership, cocycle vanishing on non-inertial factorizations, and atoms of `e.cosetRel`. -/
theorem mem_firstLayerRadicalLocus_tfae {e : WeakTwoCocycle G L}
    [Finite (G ⧸ e.inertialSubgroup)] (he : e.IsIdempotent)
    (hjac : Ring.jacobson (inertialSubalgebra K e) = ⊥) (g : G) :
    [g ∈ firstLayerRadicalLocus K e,
      g ∉ e.inertialSubgroup ∧
        ∀ σ ∉ e.inertialSubgroup, ∀ τ ∉ e.inertialSubgroup, σ * τ = g → e.toFun σ τ = 0,
      (QuotientGroup.mk g : G ⧸ e.inertialSubgroup) ≠ QuotientGroup.mk 1 ∧
        ∀ q : G ⧸ e.inertialSubgroup, e.cosetRel (QuotientGroup.mk 1) q →
          e.cosetRel q (QuotientGroup.mk g) →
            q = QuotientGroup.mk 1 ∨ q = QuotientGroup.mk g].TFAE := by
  tfae_have 1 ↔ 2 := mem_firstLayerRadicalLocus_iff_cocycle he hjac
  tfae_have 1 ↔ 3 := mem_firstLayerRadicalLocus_iff_cosetRel he hjac
  tfae_finish

end FirstLayerTFAE
end WeakCrossedProduct
end PaperLib.Algebra

/-! ### 5. Double-coset increments in `PaperLib.Group.SubadditiveMap` -/

namespace PaperLib.Group.SubadditiveMap
section DoubleCosetHelpers
variable {G : Type w} [Group G]

private lemma not_mem_doubleCoset_of_mem_subgroup {H : Subgroup G} {a σ : G} (ha : a ∉ H)
    (hσ : σ ∈ H) : σ ∉ DoubleCoset.doubleCoset a (H : Set G) (H : Set G) := by
  intro hmem
  obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hmem
  have ha_eq : a = h₁⁻¹ * (h₁ * a * h₂) * h₂⁻¹ := by group
  exact ha (ha_eq ▸ H.mul_mem (H.mul_mem (H.inv_mem hh₁) hσ) (H.inv_mem hh₂))

private lemma right_mem_doubleCoset_of_mul_mem {H : Subgroup G} {a σ τ : G} (hσ : σ ∈ H)
    (hmul : σ * τ ∈ DoubleCoset.doubleCoset a (H : Set G) (H : Set G)) :
    τ ∈ DoubleCoset.doubleCoset a (H : Set G) (H : Set G) := by
  obtain ⟨h₁, hh₁, h₂, hh₂, heq⟩ := DoubleCoset.mem_doubleCoset.mp hmul
  refine DoubleCoset.mem_doubleCoset.mpr ⟨σ⁻¹ * h₁, H.mul_mem (H.inv_mem hσ) hh₁, h₂, hh₂, ?_⟩
  calc τ = σ⁻¹ * (σ * τ) := (inv_mul_cancel_left σ τ).symm
    _ = (σ⁻¹ * h₁) * a * h₂ := by rw [heq]; group

private lemma left_mem_doubleCoset_of_mul_mem {H : Subgroup G} {a σ τ : G} (hτ : τ ∈ H)
    (hmul : σ * τ ∈ DoubleCoset.doubleCoset a (H : Set G) (H : Set G)) :
    σ ∈ DoubleCoset.doubleCoset a (H : Set G) (H : Set G) := by
  obtain ⟨h₁, hh₁, h₂, hh₂, heq⟩ := DoubleCoset.mem_doubleCoset.mp hmul
  refine DoubleCoset.mem_doubleCoset.mpr ⟨h₁, hh₁, h₂ * τ⁻¹, H.mul_mem hh₂ (H.inv_mem hτ), ?_⟩
  calc σ = (σ * τ) * τ⁻¹ := (mul_inv_cancel_right σ τ).symm
    _ = h₁ * a * (h₂ * τ⁻¹) := by rw [heq]; group

end DoubleCosetHelpers

section DoubleCosetInc
variable {G : Type w} [Group G] [Finite G]

/-- The **double-coset increment** `r'_a : SubadditiveMap G` of `r : SubadditiveMap G` along
`H a H` (`H = r.inertialSubgroup`), adding `1` on `DoubleCoset.doubleCoset a H H` whenever
`a ∉ H` and `r(σ * τ) < r(σ) + r(τ)` for all `σ, τ ∉ H` with `σ * τ ∈ H a H`. -/
noncomputable def doubleCosetInc (r : SubadditiveMap G) {a : G} (haH : a ∉ r.inertialSubgroup)
    (ha : ∀ σ ∉ r.inertialSubgroup, ∀ τ ∉ r.inertialSubgroup,
      σ * τ ∈ DoubleCoset.doubleCoset a (r.inertialSubgroup : Set G) (r.inertialSubgroup : Set G) →
        r.toFun (σ * τ) < r.toFun σ + r.toFun τ) : SubadditiveMap G where
  toFun σ := @ite _
    (σ ∈ DoubleCoset.doubleCoset a (r.inertialSubgroup : Set G) (r.inertialSubgroup : Set G))
    (Classical.propDecidable _) (r.toFun σ + 1) (r.toFun σ)
  map_one' := by
    classical simp [not_mem_doubleCoset_of_mem_subgroup haH r.inertialSubgroup.one_mem]
  map_mul_le' σ τ := by
    classical
    have hbase := r.toFun_mul_le σ τ
    by_cases hστ : σ * τ ∈
        DoubleCoset.doubleCoset a (r.inertialSubgroup : Set G) (r.inertialSubgroup : Set G)
    · by_cases hσ : σ ∈ r.inertialSubgroup
      · have hτD := right_mem_doubleCoset_of_mul_mem hσ hστ
        simp only [hστ, hτD, ↓reduceIte]; split_ifs <;> omega
      · by_cases hτ : τ ∈ r.inertialSubgroup
        · have hσD := left_mem_doubleCoset_of_mul_mem hτ hστ
          simp only [hστ, hσD, ↓reduceIte]; split_ifs <;> omega
        · have hlt := ha σ hσ τ hτ hστ
          simp only [hστ, ↓reduceIte]; split_ifs <;> omega
    · simp only [hστ, ↓reduceIte]; split_ifs <;> omega

/-- Definitional formula for the underlying function of `SubadditiveMap.doubleCosetInc`. -/
theorem doubleCosetInc_def (r : SubadditiveMap G) {a : G} (haH : a ∉ r.inertialSubgroup)
    (ha : ∀ σ ∉ r.inertialSubgroup, ∀ τ ∉ r.inertialSubgroup,
      σ * τ ∈ DoubleCoset.doubleCoset a (r.inertialSubgroup : Set G) (r.inertialSubgroup : Set G) →
        r.toFun (σ * τ) < r.toFun σ + r.toFun τ) :
    (r.doubleCosetInc haH ha).toFun = fun σ ↦ @ite _
      (σ ∈ DoubleCoset.doubleCoset a (r.inertialSubgroup : Set G) (r.inertialSubgroup : Set G))
      (Classical.propDecidable _) (r.toFun σ + 1) (r.toFun σ) := (rfl)

@[simp, grind =] theorem doubleCosetInc_toFun (r : SubadditiveMap G) {a : G}
    (haH : a ∉ r.inertialSubgroup)
    (ha : ∀ σ ∉ r.inertialSubgroup, ∀ τ ∉ r.inertialSubgroup,
      σ * τ ∈ DoubleCoset.doubleCoset a (r.inertialSubgroup : Set G) (r.inertialSubgroup : Set G) →
        r.toFun (σ * τ) < r.toFun σ + r.toFun τ) (σ : G) :
    (r.doubleCosetInc haH ha).toFun σ = @ite _
      (σ ∈ DoubleCoset.doubleCoset a (r.inertialSubgroup : Set G) (r.inertialSubgroup : Set G))
      (Classical.propDecidable _) (r.toFun σ + 1) (r.toFun σ) := (rfl)

/-- On `H a H`, `r.doubleCosetInc` evaluates to `r.toFun σ + 1`. -/
theorem doubleCosetInc_toFun_of_mem (r : SubadditiveMap G) {a : G} (haH : a ∉ r.inertialSubgroup)
    (ha : ∀ σ ∉ r.inertialSubgroup, ∀ τ ∉ r.inertialSubgroup,
      σ * τ ∈ DoubleCoset.doubleCoset a (r.inertialSubgroup : Set G) (r.inertialSubgroup : Set G) →
        r.toFun (σ * τ) < r.toFun σ + r.toFun τ) {σ : G}
    (hσ : σ ∈ DoubleCoset.doubleCoset a (r.inertialSubgroup : Set G) (r.inertialSubgroup : Set G)) :
    (r.doubleCosetInc haH ha).toFun σ = r.toFun σ + 1 := by
  classical simp [doubleCosetInc_toFun, hσ]

/-- Outside `H a H`, `r.doubleCosetInc` evaluates to `r.toFun σ`. -/
theorem doubleCosetInc_toFun_of_notMem (r : SubadditiveMap G) {a : G}
    (haH : a ∉ r.inertialSubgroup)
    (ha : ∀ σ ∉ r.inertialSubgroup, ∀ τ ∉ r.inertialSubgroup,
      σ * τ ∈ DoubleCoset.doubleCoset a (r.inertialSubgroup : Set G) (r.inertialSubgroup : Set G) →
        r.toFun (σ * τ) < r.toFun σ + r.toFun τ) {σ : G}
    (hσ : σ ∉ DoubleCoset.doubleCoset a (r.inertialSubgroup : Set G) (r.inertialSubgroup : Set G)) :
    (r.doubleCosetInc haH ha).toFun σ = r.toFun σ := by
  classical simp [doubleCosetInc_toFun, hσ]

/-- Incrementing `r` along `H a H` preserves `r.inertialSubgroup`. -/
@[simp] theorem inertialSubgroup_doubleCosetInc (r : SubadditiveMap G) {a : G}
    (haH : a ∉ r.inertialSubgroup)
    (ha : ∀ σ ∉ r.inertialSubgroup, ∀ τ ∉ r.inertialSubgroup,
      σ * τ ∈ DoubleCoset.doubleCoset a (r.inertialSubgroup : Set G) (r.inertialSubgroup : Set G) →
        r.toFun (σ * τ) < r.toFun σ + r.toFun τ) :
    (r.doubleCosetInc haH ha).inertialSubgroup = r.inertialSubgroup := by
  classical
  ext σ
  have hle : r.toFun σ ≤ (r.doubleCosetInc haH ha).toFun σ := by
    rw [doubleCosetInc_toFun]; split_ifs <;> omega
  rw [mem_inertialSubgroup_iff, mem_inertialSubgroup_iff]
  refine ⟨fun h0 ↦ Nat.eq_zero_of_le_zero (h0 ▸ hle), fun h0 ↦ ?_⟩
  have hnot := not_mem_doubleCoset_of_mem_subgroup haH (r.mem_inertialSubgroup_iff.mpr h0)
  simp [doubleCosetInc_toFun, hnot, h0]

section FirstLayerSpecialization
variable {K : Type u} {L : Type v} [CommSemiring K] [CommRing L] [IsDomain L] [Algebra K L]
  [MulSemiringAction G L] [SMulCommClass G K L]

/-- Every element of `firstLayerRadicalLocus K (r.idempotentCocycle L)` lies outside
`r.inertialSubgroup`. -/
theorem notMem_inertialSubgroup_of_mem_firstLayerRadicalLocus (r : SubadditiveMap G) {a : G}
    (ha : a ∈ Algebra.WeakCrossedProduct.firstLayerRadicalLocus K (r.idempotentCocycle L)) :
    a ∉ r.inertialSubgroup := by
  intro haH
  rw [← r.inertialSubgroup_idempotentCocycle (L := L),
    Algebra.WeakTwoCocycle.mem_inertialSubgroup_iff] at haH
  have hu : IsUnit ((r.idempotentCocycle L).toFun a a⁻¹) :=
    r.isIdempotent_idempotentCocycle.isUnit_of_ne_zero haH
  let u := Algebra.WeakCrossedProduct.basisUnit K (r.idempotentCocycle L) a hu
  have hmem := (Algebra.WeakCrossedProduct.mem_firstLayerRadicalLocus_iff.mp ha).1
  have h1 : (1 : Algebra.WeakCrossedProduct K L G (r.idempotentCocycle L)) ∈
      Ring.jacobson (Algebra.WeakCrossedProduct K L G (r.idempotentCocycle L)) := by
    have hmul := (Ring.jacobson _).mul_mem_left (↑u⁻¹ : _) hmem
    rwa [← Algebra.WeakCrossedProduct.val_basisUnit K _ a hu, Units.inv_mul] at hmul
  exact (Ring.jacobson_lt_top (Algebra.WeakCrossedProduct K L G (r.idempotentCocycle L))).ne
    (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

/-- Strict subadditivity `r(σ * τ) < r(σ) + r(τ)` on non-inertial factorizations landing in
`H a H` for `a ∈ firstLayerRadicalLocus K (r.idempotentCocycle L)`. -/
theorem toFun_mul_lt_of_mem_firstLayerRadicalLocus (r : SubadditiveMap G) {a : G}
    (ha : a ∈ Algebra.WeakCrossedProduct.firstLayerRadicalLocus K (r.idempotentCocycle L))
    {σ τ : G} (hσ : σ ∉ r.inertialSubgroup) (hτ : τ ∉ r.inertialSubgroup)
    (hmul : σ * τ ∈
      DoubleCoset.doubleCoset a (r.inertialSubgroup : Set G) (r.inertialSubgroup : Set G)) :
    r.toFun (σ * τ) < r.toFun σ + r.toFun τ := by
  rw [← r.idempotentCocycle_toFun_eq_zero_iff (L := L)]
  by_contra hne0
  have he1 : (r.idempotentCocycle L).toFun σ τ = 1 :=
    r.isIdempotent_idempotentCocycle.eq_one_of_ne_zero hne0
  obtain ⟨h₁, hh₁, h₂, hh₂, heq⟩ := DoubleCoset.mem_doubleCoset.mp hmul
  rw [← r.inertialSubgroup_idempotentCocycle (L := L)] at hσ hτ
  rw [SetLike.mem_coe, ← r.inertialSubgroup_idempotentCocycle (L := L)] at hh₁ hh₂
  have hστ_first : σ * τ ∈
      Algebra.WeakCrossedProduct.firstLayerRadicalLocus K (r.idempotentCocycle L) :=
    heq ▸ Algebra.WeakCrossedProduct.mul_mul_mem_firstLayerRadicalLocus
      r.isIdempotent_idempotentCocycle hh₁ ha hh₂
  have hbσ : Algebra.WeakCrossedProduct.basis K (r.idempotentCocycle L) σ ∈
      Ring.jacobson (Algebra.WeakCrossedProduct K L G (r.idempotentCocycle L)) :=
    Algebra.WeakCrossedProduct.nonInertialIdeal_le_jacobson K (r.idempotentCocycle L)
      (TwoSidedIdeal.mem_asIdeal.mpr
        ((Algebra.WeakCrossedProduct.basis_mem_nonInertialIdeal_iff σ).mpr hσ))
  have hbτ : Algebra.WeakCrossedProduct.basis K (r.idempotentCocycle L) τ ∈
      Ring.jacobson (Algebra.WeakCrossedProduct K L G (r.idempotentCocycle L)) :=
    Algebra.WeakCrossedProduct.nonInertialIdeal_le_jacobson K (r.idempotentCocycle L)
      (TwoSidedIdeal.mem_asIdeal.mpr
        ((Algebra.WeakCrossedProduct.basis_mem_nonInertialIdeal_iff τ).mpr hτ))
  have hprod : Algebra.WeakCrossedProduct.basis K (r.idempotentCocycle L) (σ * τ) ∈
      Ring.jacobson (Algebra.WeakCrossedProduct K L G (r.idempotentCocycle L)) ^ 2 := by
    have hmul_b : Algebra.WeakCrossedProduct.basis K (r.idempotentCocycle L) σ *
        Algebra.WeakCrossedProduct.basis K (r.idempotentCocycle L) τ =
        Algebra.WeakCrossedProduct.basis K (r.idempotentCocycle L) (σ * τ) := by
      rw [Algebra.WeakCrossedProduct.basis_mul_basis, he1, map_one, one_mul]
    rw [show (2 : ℕ) = 1 + 1 from rfl, Submodule.pow_succ, Submodule.pow_one, ← hmul_b]
    exact Submodule.mul_mem_mul hbσ hbτ
  exact (Algebra.WeakCrossedProduct.mem_firstLayerRadicalLocus_iff.mp hστ_first).2 hprod

/-- Specialization of `SubadditiveMap.doubleCosetInc` to any first-layer radical generator
`a ∈ WeakCrossedProduct.firstLayerRadicalLocus K (r.idempotentCocycle L)`. -/
noncomputable def doubleCosetIncOfFirstLayer (r : SubadditiveMap G) {a : G}
    (ha : a ∈ Algebra.WeakCrossedProduct.firstLayerRadicalLocus K (r.idempotentCocycle L)) :
    SubadditiveMap G :=
  r.doubleCosetInc (notMem_inertialSubgroup_of_mem_firstLayerRadicalLocus r ha)
    fun _ hσ _ hτ hmul ↦ toFun_mul_lt_of_mem_firstLayerRadicalLocus r ha hσ hτ hmul

/-- Definitional unfolding of `SubadditiveMap.doubleCosetIncOfFirstLayer`. -/
theorem doubleCosetIncOfFirstLayer_def (r : SubadditiveMap G) {a : G}
    (ha : a ∈ Algebra.WeakCrossedProduct.firstLayerRadicalLocus K (r.idempotentCocycle L)) :
    r.doubleCosetIncOfFirstLayer ha =
      r.doubleCosetInc (notMem_inertialSubgroup_of_mem_firstLayerRadicalLocus r ha)
        (fun _ hσ _ hτ hmul ↦ toFun_mul_lt_of_mem_firstLayerRadicalLocus r ha hσ hτ hmul) := (rfl)

@[simp, grind =] theorem doubleCosetIncOfFirstLayer_toFun (r : SubadditiveMap G) {a : G}
    (ha : a ∈ Algebra.WeakCrossedProduct.firstLayerRadicalLocus K (r.idempotentCocycle L)) (σ : G) :
    (r.doubleCosetIncOfFirstLayer ha).toFun σ = @ite _
      (σ ∈ DoubleCoset.doubleCoset a (r.inertialSubgroup : Set G) (r.inertialSubgroup : Set G))
      (Classical.propDecidable _) (r.toFun σ + 1) (r.toFun σ) := (rfl)

/-- On `H a H`, `r.doubleCosetIncOfFirstLayer ha` evaluates to `r.toFun σ + 1`. -/
theorem doubleCosetIncOfFirstLayer_toFun_of_mem (r : SubadditiveMap G) {a : G}
    (ha : a ∈ Algebra.WeakCrossedProduct.firstLayerRadicalLocus K (r.idempotentCocycle L)) {σ : G}
    (hσ : σ ∈ DoubleCoset.doubleCoset a (r.inertialSubgroup : Set G) (r.inertialSubgroup : Set G)) :
    (r.doubleCosetIncOfFirstLayer ha).toFun σ = r.toFun σ + 1 :=
  r.doubleCosetInc_toFun_of_mem _ _ hσ

/-- Outside `H a H`, `r.doubleCosetIncOfFirstLayer ha` evaluates to `r.toFun σ`. -/
theorem doubleCosetIncOfFirstLayer_toFun_of_notMem (r : SubadditiveMap G) {a : G}
    (ha : a ∈ Algebra.WeakCrossedProduct.firstLayerRadicalLocus K (r.idempotentCocycle L)) {σ : G}
    (hσ : σ ∉ DoubleCoset.doubleCoset a (r.inertialSubgroup : Set G) (r.inertialSubgroup : Set G)) :
    (r.doubleCosetIncOfFirstLayer ha).toFun σ = r.toFun σ :=
  r.doubleCosetInc_toFun_of_notMem _ _ hσ

@[simp] theorem inertialSubgroup_doubleCosetIncOfFirstLayer (r : SubadditiveMap G) {a : G}
    (ha : a ∈ Algebra.WeakCrossedProduct.firstLayerRadicalLocus K (r.idempotentCocycle L)) :
    (r.doubleCosetIncOfFirstLayer ha).inertialSubgroup = r.inertialSubgroup :=
  r.inertialSubgroup_doubleCosetInc _ _
end FirstLayerSpecialization
end DoubleCosetInc
end PaperLib.Group.SubadditiveMap
