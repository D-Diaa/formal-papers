module

public import PaperLib.Algebra.Order.OrderedGroup
public import PaperLib.Algebra.Tropical.Valuation
public import PaperLib.AlgebraicGeometry.Berkovich.ValuativeTree.ValueGroup
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Algebraic.Defs

import PaperLib.RingTheory.Henselian.Valuation
import Mathlib.RingTheory.Valuation.Algebraic

/-!
# Additive Valuations on Polynomial Quotients and Algebraic Field Extensions

Order-theoretic, quotient, and algebraic-extension infrastructure for additive valuations
`AddValuation R Γ₀` and `AddValuation R (WithTop Γ)`: pointwise `PartialOrder`, `IsKrull`,
`IsExtensionOf`, incomparability on fields and maximality on PIDs, `ResidueField` characterizations,
`AdjoinRoot.quotientAlgEquiv`, `quotientExtensionEquiv`/`adjoinRootExtensionEquiv`, value-group
torsion, uniqueness, and canonical prolongations of `ValuationSubring` extensions via
`DivisibleHull.liftOrderAddMonoidHom`, plus concrete examples over `ℚ` and `ℚ[X]`.

## Main declarations

- Order, Krull, extensions, residue field: `AddValuation.instPartialOrder`, `AddValuation.le_def`,
  `AddValuation.lt_def`, `AddValuation.comap_apply`, `AddValuation.comap_mono`,
  `AddValuation.supp_le_supp_of_le`, `AddValuation.IsKrull`, `AddValuation.IsExtensionOf`,
  `AddValuation.eq_of_le_of_field`, `AddValuation.eq_of_le_of_isMaximal_supp`,
  `AddValuation.eq_of_le_of_not_isKrull`, `AddValuation.ResidueField`,
  `AddValuation.residue_eq_zero_iff`, `AddValuation.residue_eq_iff`,
  `AddValuation.residue_ne_zero_iff`, `AddValuation.valueGroup_le_of_isExtensionOf`.
- Quotients & `AdjoinRoot`: `AdjoinRoot.quotientAlgEquiv`, `AddValuation.quotientExtensionEquiv`,
  `AddValuation.valueGroup_quotientExtensionEquiv`, `AddValuation.adjoinRootExtensionEquiv`,
  `AddValuation.valueGroup_adjoinRootExtensionEquiv`.
- Algebraic prolongations: `ValuationSubring.exists_pow_mem_range_of_isAlgebraic`,
  `AddValuation.valuationSubring_toValuation`, `AddValuation.isEquiv_iff_valuationSubring`,
  `AddValuation.exists_nsmul_eq_algebraMap_of_isAlgebraic`,
  `AddValuation.valuationSubring_eq_of_comap_eq`,
  `AddValuation.ofValuationSubringExtensionToDivisibleHull`,
  `AddValuation.ofValuationSubringExtension`, `AddValuation.exists_comap_eq_of_isAlgebraic`,
  `AddValuation.valuationSubringExtensionsEquiv`.
- Examples: `AddValuation.ratTrivialVal`, `AddValuation.ratPolyTrivialVal`,
  `AddValuation.ratPolyEvalZeroVal`, `AddValuation.exists_isKrull_and_not_isKrull_ratPoly`,
  `AddValuation.ratPolyTrivialVal_lt_ratPolyEvalZeroVal`,
  `AddValuation.eq_ratPolyEvalZeroVal_of_le`.
-/

public section

open scoped Polynomial

/-! ### 1. Pointwise Partial Order and Pullback Evaluation -/

namespace AddValuation

section PartialOrder
variable {R Γ₀ : Type*} [Ring R] [LinearOrderedAddCommMonoidWithTop Γ₀]

@[simp, grind =]
theorem comap_apply {S : Type*} [Ring S] (f : S →+* R) (v : AddValuation R Γ₀) (s : S) :
    v.comap f s = v (f s) := (rfl)

/-- Pointwise partial order on `AddValuation R Γ₀`: `v ≤ w` holds iff `v x ≤ w x` for all `x`. -/
instance instPartialOrder : PartialOrder (AddValuation R Γ₀) where
  le v w := ∀ x : R, v x ≤ w x
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ x := (h₁ x).trans (h₂ x)
  le_antisymm _ _ h₁ h₂ := ext fun x ↦ le_antisymm (h₁ x) (h₂ x)

/-- Characterization of pointwise inequality `v ≤ w`. -/
theorem le_def {v w : AddValuation R Γ₀} : v ≤ w ↔ ∀ x : R, v x ≤ w x := Iff.rfl

/-- Characterization of strict pointwise inequality `v < w`. -/
theorem lt_def {v w : AddValuation R Γ₀} :
    v < w ↔ (∀ x : R, v x ≤ w x) ∧ ∃ x : R, v x < w x := by
  rw [lt_iff_le_not_ge, le_def, le_def]; refine and_congr_right fun _ ↦ ?_; push Not; rfl

/-- Pullback of additive valuations along `f : S →+* R` is monotone. -/
theorem comap_mono {S : Type*} [Ring S] (f : S →+* R) :
    Monotone (fun v : AddValuation R Γ₀ ↦ v.comap f) := fun _ _ h s ↦ h (f s)
end PartialOrder

/-! ### 2. Krull Valuations, Extensions, and Maximality -/

section Krull
variable {R Γ₀ : Type*} [CommRing R] [LinearOrderedAddCommMonoidWithTop Γ₀]

/-- Pointwise inequality of additive valuations implies inclusion of their support ideals. -/
theorem supp_le_supp_of_le {v w : AddValuation R Γ₀} (h : v ≤ w) : v.supp ≤ w.supp := fun x hx ↦ by
  rw [mem_supp_iff] at hx ⊢; exact top_unique (hx ▸ h x)

/-- An additive valuation `v` on a commutative ring `R` is *Krull* if its support ideal is `⊥`. -/
def IsKrull (v : AddValuation R Γ₀) : Prop := v.supp = ⊥

theorem isKrull_def (v : AddValuation R Γ₀) : v.IsKrull = (v.supp = ⊥) := by rfl

@[simp, grind =] theorem isKrull_iff (v : AddValuation R Γ₀) : v.IsKrull ↔ v.supp = ⊥ := Iff.rfl

/-- An additive valuation `v` is Krull iff every nonzero element has value `≠ ⊤`. -/
theorem isKrull_iff_forall_ne_top (v : AddValuation R Γ₀) :
    v.IsKrull ↔ ∀ x : R, x ≠ 0 → v x ≠ ⊤ := by
  rw [isKrull_iff, Submodule.eq_bot_iff]
  refine ⟨fun h x hx htop ↦ hx (h x ((v.mem_supp_iff x).mpr htop)), fun h x hx ↦ ?_⟩
  by_contra hx0; exact h x hx0 ((v.mem_supp_iff x).mp hx)

/-- If `v ≤ w` and `w` is Krull, then `v` is also Krull. -/
theorem isKrull_of_le {v w : AddValuation R Γ₀} (hvw : v ≤ w) (hw : w.IsKrull) : v.IsKrull :=
  eq_bot_iff.mpr ((supp_le_supp_of_le hvw).trans (hw ▸ le_rfl))

/-- Every additive valuation on a field with nontrivial value monoid is Krull. -/
theorem isKrull_of_field {K : Type*} [Field K] [Nontrivial Γ₀] (v : AddValuation K Γ₀) :
    v.IsKrull := (v.isKrull_iff_forall_ne_top).mpr fun _ hx ↦ v.ne_top_iff.mpr hx
end Krull

section IsExtensionOf
variable {R S T Γ₀ : Type*} [Ring R] [Ring S] [Ring T] [LinearOrderedAddCommMonoidWithTop Γ₀]

/-- An additive valuation `w : AddValuation S Γ₀` *extends* `v : AddValuation R Γ₀` along
`φ : R →+* S` if `w.comap φ = v`. -/
def IsExtensionOf (φ : R →+* S) (v : AddValuation R Γ₀) (w : AddValuation S Γ₀) : Prop :=
  w.comap φ = v

theorem isExtensionOf_def (φ : R →+* S) (v : AddValuation R Γ₀) (w : AddValuation S Γ₀) :
    IsExtensionOf φ v w = (w.comap φ = v) := by rfl

@[grind =]
theorem isExtensionOf_iff (φ : R →+* S) (v : AddValuation R Γ₀) (w : AddValuation S Γ₀) :
    IsExtensionOf φ v w ↔ ∀ x : R, w (φ x) = v x :=
  ⟨fun h x ↦ DFunLike.congr_fun h x, fun h ↦ ext h⟩

theorem isExtensionOf_apply {φ : R →+* S} {v : AddValuation R Γ₀} {w : AddValuation S Γ₀}
    (h : IsExtensionOf φ v w) (x : R) : w (φ x) = v x := (isExtensionOf_iff φ v w).mp h x

/-- Every additive valuation extends itself along the identity homomorphism. -/
theorem isExtensionOf_refl (v : AddValuation R Γ₀) : IsExtensionOf (RingHom.id R) v v := v.comap_id

/-- Extensions compose along ring homomorphisms. -/
theorem isExtensionOf_comp {φ : R →+* S} {ψ : S →+* T} {u : AddValuation R Γ₀}
    {v : AddValuation S Γ₀} {w : AddValuation T Γ₀}
    (huv : IsExtensionOf φ u v) (hvw : IsExtensionOf ψ v w) :
    IsExtensionOf (ψ.comp φ) u w := by rw [isExtensionOf_def, comap_comp, hvw, huv]

/-- Specialization of `IsExtensionOf` to polynomial rings along `Polynomial.C`. -/
theorem isExtensionOf_polynomial_iff {A : Type*} [CommRing A]
    (v : AddValuation A Γ₀) (w : AddValuation A[X] Γ₀) :
    IsExtensionOf Polynomial.C v w ↔ ∀ c : A, w (Polynomial.C c) = v c :=
  isExtensionOf_iff Polynomial.C v w
end IsExtensionOf

section Comparison
variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

private lemma inv_eq_coe_neg {K : Type*} [Field K] (v : AddValuation K (WithTop Γ))
    {x : K} (hx : x ≠ 0) {α : Γ} (hα : v x = (α : WithTop Γ)) :
    v x⁻¹ = ((-α : Γ) : WithTop Γ) := by
  have hsum : v x + v x⁻¹ = 0 := by rw [← v.map_mul, mul_inv_cancel₀ hx, v.map_one]
  obtain ⟨α', hα'⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr (inv_ne_zero hx))
  rw [hα, ← hα', ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_inj] at hsum
  rw [← hα', WithTop.coe_inj]; exact eq_neg_of_add_eq_zero_right hsum

/-- **Incomparability on a field**: two additive valuations `v, w : AddValuation K (WithTop Γ)`
on a field `K` satisfying `v ≤ w` are equal. -/
theorem eq_of_le_of_field {K : Type*} [Field K] {v w : AddValuation K (WithTop Γ)}
    (h : v ≤ w) : v = w := by
  ext x; by_cases hx : x = 0; · simp [hx]
  obtain ⟨α, hα⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hx)
  obtain ⟨β, hβ⟩ := WithTop.ne_top_iff_exists.mp (w.ne_top_iff.mpr hx)
  have hle₁ : α ≤ β := WithTop.coe_le_coe.mp (hα.trans_le ((h x).trans_eq hβ.symm))
  have hle₂ : -α ≤ -β := WithTop.coe_le_coe.mp
    ((inv_eq_coe_neg v hx hα.symm) ▸ (inv_eq_coe_neg w hx hβ.symm) ▸ h x⁻¹)
  rw [← hα, ← hβ, WithTop.coe_inj]; exact le_antisymm hle₁ (neg_le_neg_iff.mp hle₂)

/-- If `v.supp` is a maximal ideal of a commutative ring `R`, then any `w ≥ v` equals `v`. -/
theorem eq_of_le_of_isMaximal_supp {R : Type*} [CommRing R] {v w : AddValuation R (WithTop Γ)}
    (hmax : v.supp.IsMaximal) (h : v ≤ w) : v = w := by
  have : v.supp.IsMaximal := hmax
  let _ : Field (R ⧸ v.supp) := Ideal.Quotient.field v.supp
  have hq : v.onQuot le_rfl ≤ w.onQuot (supp_le_supp_of_le h) := fun q ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q; exact h a
  ext a; exact DFunLike.congr_fun (eq_of_le_of_field hq) (Ideal.Quotient.mk v.supp a)

/-- **Maximality of non-Krull valuations on a PID (in particular `K[X]`)**: if `v` is not Krull
and `v ≤ w`, then `v = w`. -/
theorem eq_of_le_of_not_isKrull {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {v w : AddValuation R (WithTop Γ)} (hv : ¬ v.IsKrull) (h : v ≤ w) : v = w :=
  eq_of_le_of_isMaximal_supp (IsPrime.to_maximal_ideal hv) h
end Comparison

/-! ### 3. Residue Field of an Additive Valuation on a Field -/

section ResidueField
variable {K Γ₀ : Type*} [Field K] [LinearOrderedAddCommMonoidWithTop Γ₀]

/-- The residue field `𝒪_w / 𝔪_w` of an additive valuation `w : AddValuation K Γ₀` on `K`. -/
abbrev ResidueField (w : AddValuation K Γ₀) := IsLocalRing.ResidueField w.valuationSubring

/-- The residue of `x : w.valuationSubring` vanishes iff `0 < w (x : K)`. -/
@[grind =]
theorem residue_eq_zero_iff [Nontrivial Γ₀] (w : AddValuation K Γ₀) (x : w.valuationSubring) :
    IsLocalRing.residue w.valuationSubring x = 0 ↔ 0 < w (x : K) := by
  rw [IsLocalRing.residue_eq_zero_iff, w.mem_maximalIdeal_valuationSubring_iff]

/-- Two elements `x, y : w.valuationSubring` share a residue iff `0 < w ((x : K) - (y : K))`. -/
@[grind =]
theorem residue_eq_iff [Nontrivial Γ₀] (w : AddValuation K Γ₀) (x y : w.valuationSubring) :
    IsLocalRing.residue w.valuationSubring x = IsLocalRing.residue w.valuationSubring y ↔
      0 < w ((x : K) - (y : K)) := by
  rw [← sub_eq_zero, ← _root_.map_sub, w.residue_eq_zero_iff]; rfl

/-- The residue of `x : w.valuationSubring` is nonzero iff `w (x : K) = 0`. -/
theorem residue_ne_zero_iff [Nontrivial Γ₀] (w : AddValuation K Γ₀) (x : w.valuationSubring) :
    IsLocalRing.residue w.valuationSubring x ≠ 0 ↔ w (x : K) = 0 := by
  rw [ne_eq, w.residue_eq_zero_iff, not_lt]; exact ⟨fun h ↦ le_antisymm h x.2, fun h ↦ h.le⟩

/-- If `w` extends `v` along `φ : R →+* S`, then `v.valueGroup ≤ w.valueGroup`. -/
theorem valueGroup_le_of_isExtensionOf {R S Γ : Type*} [CommRing R] [CommRing S]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    {φ : R →+* S} {v : AddValuation R (WithTop Γ)} {w : AddValuation S (WithTop Γ)}
    (h : IsExtensionOf φ v w) : v.valueGroup ≤ w.valueGroup := by
  rw [← h]; exact valueGroup_comap_le φ w
end ResidueField

end AddValuation

/-! ### 4. Quotient and `AdjoinRoot` Bridges -/

namespace AdjoinRoot

section QuotientAlgEquiv
variable {R : Type*} [CommRing R]

private theorem ker_mkₐ_eq_span (f : R[X]) : RingHom.ker (AdjoinRoot.mkₐ f) = Ideal.span {f} := by
  ext g; simp [RingHom.mem_ker, AdjoinRoot.mk_eq_zero, Ideal.mem_span_singleton]

/-- Canonical `R`-algebra isomorphism identifying `R[X] ⧸ Ideal.span {f}` with `AdjoinRoot f`. -/
noncomputable def quotientAlgEquiv (f : R[X]) : (R[X] ⧸ Ideal.span {f}) ≃ₐ[R] AdjoinRoot f :=
  (Ideal.quotientEquivAlgOfEq R (ker_mkₐ_eq_span f).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := AdjoinRoot.mkₐ f) AdjoinRoot.mk_surjective)

@[simp, grind =] theorem quotientAlgEquiv_mk (f g : R[X]) :
    quotientAlgEquiv f (Ideal.Quotient.mk (Ideal.span {f}) g) = AdjoinRoot.mk f g := by
  rw [quotientAlgEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk]
  exact Ideal.quotientKerAlgEquivOfSurjective_mk (f := AdjoinRoot.mkₐ f) AdjoinRoot.mk_surjective g

@[simp, grind =] theorem quotientAlgEquiv_symm_mk (f g : R[X]) :
    (quotientAlgEquiv f).symm (AdjoinRoot.mk f g) = Ideal.Quotient.mk (Ideal.span {f}) g := by
  apply (quotientAlgEquiv f).injective; simp

@[simp] theorem quotientAlgEquiv_symm_root (f : R[X]) :
    (quotientAlgEquiv f).symm (AdjoinRoot.root f) = Ideal.Quotient.mk (Ideal.span {f}) .X := by
  rw [← AdjoinRoot.mk_X, quotientAlgEquiv_symm_mk]
end QuotientAlgEquiv

end AdjoinRoot

namespace AddValuation

section QuotientExtensionEquiv
variable {K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  (v₀ : AddValuation K (WithTop Γ)) {F : K[X]} (hF : Irreducible F)

/-- **Quotient extension bijection**: for irreducible `F : K[X]` and `v₀ : AddValuation K
(WithTop Γ)`, valuations on `K[X]` extending `v₀` with support `(F)` correspond canonically to
valuations on `K[X] ⧸ Ideal.span {F}` extending `v₀`. -/
noncomputable def quotientExtensionEquiv :
    {ν : AddValuation K[X] (WithTop Γ) // ν.supp = Ideal.span {F} ∧ ν.comap Polynomial.C = v₀} ≃
      {w : AddValuation (K[X] ⧸ Ideal.span {F}) (WithTop Γ) //
        w.comap (algebraMap K (K[X] ⧸ Ideal.span {F})) = v₀} where
  toFun ν := ⟨ν.1.onQuot ν.2.1.ge, ext fun c ↦ DFunLike.congr_fun ν.2.2 c⟩
  invFun w :=
    ⟨w.1.comap (Ideal.Quotient.mk (Ideal.span {F})), by
      have : (Ideal.span {F} : Ideal K[X]).IsMaximal :=
        PrincipalIdealRing.isMaximal_of_irreducible hF
      let _ : Field (K[X] ⧸ Ideal.span {F}) := Ideal.Quotient.field (Ideal.span {F})
      refine ⟨?_, ext fun c ↦ DFunLike.congr_fun w.2 c⟩
      ext g; rw [mem_supp_iff, comap_apply, top_iff, Ideal.Quotient.eq_zero_iff_mem]⟩
  left_inv ν := Subtype.ext (ν.1.onQuot_comap_eq ν.2.1.ge)
  right_inv w := Subtype.ext <| ext fun q ↦ by
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective q; rfl

@[simp, grind =]
theorem quotientExtensionEquiv_apply_mk
    (ν : {ν : AddValuation K[X] (WithTop Γ) //
      ν.supp = Ideal.span {F} ∧ ν.comap Polynomial.C = v₀}) (g : K[X]) :
    (quotientExtensionEquiv v₀ hF ν).1 (Ideal.Quotient.mk (Ideal.span {F}) g) = ν.1 g := by rfl

@[simp, grind =]
theorem quotientExtensionEquiv_symm_apply
    (w : {w : AddValuation (K[X] ⧸ Ideal.span {F}) (WithTop Γ) //
      w.comap (algebraMap K (K[X] ⧸ Ideal.span {F})) = v₀}) (g : K[X]) :
    ((quotientExtensionEquiv v₀ hF).symm w).1 g =
      w.1 (Ideal.Quotient.mk (Ideal.span {F}) g) := by rfl

/-- Descending along `quotientExtensionEquiv` preserves the value group. -/
theorem valueGroup_quotientExtensionEquiv
    (ν : {ν : AddValuation K[X] (WithTop Γ) //
      ν.supp = Ideal.span {F} ∧ ν.comap Polynomial.C = v₀}) :
    (quotientExtensionEquiv v₀ hF ν).1.valueGroup = ν.1.valueGroup :=
  ν.1.valueGroup_onQuot ν.2.1.ge

/-- Canonical bijection between valuations on `K[X]` of support `(F)` extending `v₀` and
valuations on `AdjoinRoot F` extending `v₀`. -/
noncomputable def adjoinRootExtensionEquiv :
    {ν : AddValuation K[X] (WithTop Γ) // ν.supp = Ideal.span {F} ∧ ν.comap Polynomial.C = v₀} ≃
      {w : AddValuation (AdjoinRoot F) (WithTop Γ) //
        w.comap (algebraMap K (AdjoinRoot F)) = v₀} :=
  (quotientExtensionEquiv v₀ hF).trans
    { toFun := fun w ↦ ⟨w.1.comap (AdjoinRoot.quotientAlgEquiv F).symm.toRingHom, ext fun c ↦
        (congrArg w.1 ((AdjoinRoot.quotientAlgEquiv F).symm.commutes c)).trans
          (DFunLike.congr_fun w.2 c)⟩
      invFun := fun w ↦ ⟨w.1.comap (AdjoinRoot.quotientAlgEquiv F).toRingHom, ext fun c ↦
        (congrArg w.1 ((AdjoinRoot.quotientAlgEquiv F).commutes c)).trans
          (DFunLike.congr_fun w.2 c)⟩
      left_inv := fun _ ↦ Subtype.ext <| ext fun _ ↦ by simp [comap_apply]
      right_inv := fun _ ↦ Subtype.ext <| ext fun _ ↦ by simp [comap_apply] }

@[grind =]
theorem adjoinRootExtensionEquiv_apply_mk
    (ν : {ν : AddValuation K[X] (WithTop Γ) //
      ν.supp = Ideal.span {F} ∧ ν.comap Polynomial.C = v₀}) (g : K[X]) :
    (adjoinRootExtensionEquiv v₀ hF ν).1 (AdjoinRoot.mk F g) = ν.1 g := by
  change (quotientExtensionEquiv v₀ hF ν).1
    ((AdjoinRoot.quotientAlgEquiv F).symm (AdjoinRoot.mk F g)) = ν.1 g
  rw [AdjoinRoot.quotientAlgEquiv_symm_mk, quotientExtensionEquiv_apply_mk]

@[grind =]
theorem adjoinRootExtensionEquiv_symm_apply
    (w : {w : AddValuation (AdjoinRoot F) (WithTop Γ) //
      w.comap (algebraMap K (AdjoinRoot F)) = v₀}) (g : K[X]) :
    ((adjoinRootExtensionEquiv v₀ hF).symm w).1 g = w.1 (AdjoinRoot.mk F g) := by
  change w.1 (AdjoinRoot.quotientAlgEquiv F (Ideal.Quotient.mk (Ideal.span {F}) g)) = _
  rw [AdjoinRoot.quotientAlgEquiv_mk]

/-- Descending along `adjoinRootExtensionEquiv` preserves the value group. -/
theorem valueGroup_adjoinRootExtensionEquiv
    (ν : {ν : AddValuation K[X] (WithTop Γ) //
      ν.supp = Ideal.span {F} ∧ ν.comap Polynomial.C = v₀}) :
    (adjoinRootExtensionEquiv v₀ hF ν).1.valueGroup = ν.1.valueGroup := by
  rw [valueGroup_def, valueGroup_def]; apply congrArg AddSubgroup.closure; ext γ
  simp only [mem_valueSet_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨g, hg⟩ ↦
    ⟨AdjoinRoot.mk F g, by rwa [adjoinRootExtensionEquiv_apply_mk]⟩⟩
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
  exact ⟨g, by rwa [adjoinRootExtensionEquiv_apply_mk] at hx⟩
end QuotientExtensionEquiv

end AddValuation

/-! ### 5. Algebraic Extensions: Torsion, Uniqueness, and Divisible Prolongations -/

namespace ValuationSubring

section AlgebraicTorsion
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]

/-- **Torsion of the value group in an algebraic extension**: for every valuation subring `B` of
`L` and unit `x : Lˣ`, some positive power `(B.valuation x) ^ n` equals
`B.valuation (algebraMap K L a)` for a unit `a : Kˣ`. -/
theorem exists_pow_mem_range_of_isAlgebraic (B : ValuationSubring L) (x : Lˣ) :
    ∃ (n : ℕ) (a : Kˣ), 0 < n ∧
      (B.valuation (x : L)) ^ n = B.valuation (algebraMap K L (a : K)) := by
  obtain ⟨n, r, hn, -, heq⟩ := B.valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic (R := K) (x : L))
  have hr : r ≠ 0 := fun hr0 ↦ by
    rw [hr0, map_zero, B.valuation.map_zero] at heq
    exact pow_ne_zero n (B.valuation.ne_zero_iff.mpr x.ne_zero) heq
  exact ⟨n, Units.mk0 r hr, hn, heq⟩
end AlgebraicTorsion

end ValuationSubring

namespace AddValuation

section ValuationSubringBridge
variable {K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

@[simp]
theorem valuationSubring_toValuation (w : AddValuation K (WithTop Γ)) :
    (w.toValuation).valuationSubring = w.valuationSubring := by ext x; rfl

/-- Two additive valuations on `K` are equivalent iff they share the same valuation subring. -/
theorem isEquiv_iff_valuationSubring {Γ₁ Γ₂ : Type*}
    [AddCommGroup Γ₁] [LinearOrder Γ₁] [IsOrderedAddMonoid Γ₁]
    [AddCommGroup Γ₂] [LinearOrder Γ₂] [IsOrderedAddMonoid Γ₂]
    (w₁ : AddValuation K (WithTop Γ₁)) (w₂ : AddValuation K (WithTop Γ₂)) :
    w₁.IsEquiv w₂ ↔ w₁.valuationSubring = w₂.valuationSubring := by
  change (w₁.toValuation).IsEquiv (w₂.toValuation) ↔ _
  rw [Valuation.isEquiv_iff_valuationSubring, valuationSubring_toValuation,
    valuationSubring_toValuation]
end ValuationSubringBridge

section AlgebraicUniqueness
variable {K L Γ : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- **Additive value-group torsion in an algebraic extension**: for any `w : AddValuation L
(WithTop Γ)` and `x : Lˣ`, some positive multiple `n • w x` equals `w (algebraMap K L a)`. -/
theorem exists_nsmul_eq_algebraMap_of_isAlgebraic (w : AddValuation L (WithTop Γ)) (x : Lˣ) :
    ∃ (n : ℕ) (a : Kˣ), 0 < n ∧ n • w (x : L) = w (algebraMap K L (a : K)) := by
  obtain ⟨n, r, hn, -, heq⟩ := w.toValuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic (R := K) (x : L))
  have hr : r ≠ 0 := fun hr0 ↦ by
    rw [hr0, _root_.map_zero, Valuation.map_zero] at heq
    exact pow_ne_zero n (w.toValuation.ne_zero_iff.mpr x.ne_zero) heq
  refine ⟨n, Units.mk0 r hr, hn, ?_⟩
  rw [← w.map_pow]
  have h1 : w.toValuation ((x : L) ^ n) = w.toValuation (algebraMap K L r) := by
    rw [Valuation.map_pow, heq]
  exact OrderDual.toDual.injective (Multiplicative.ofAdd.injective h1)

/-- **Uniqueness of additive prolongations**: two additive valuations on an algebraic field
extension `L / K` that agree on `K` and induce the same valuation subring of `L` are equal. -/
theorem valuationSubring_eq_of_comap_eq {w₁ w₂ : AddValuation L (WithTop Γ)}
    (hcomap : w₁.comap (algebraMap K L) = w₂.comap (algebraMap K L))
    (hsub : w₁.valuationSubring = w₂.valuationSubring) : w₁ = w₂ := by
  have hequiv : w₁.IsEquiv w₂ := (isEquiv_iff_valuationSubring w₁ w₂).mpr hsub
  ext x; by_cases hx : x = 0; · simp [hx]
  obtain ⟨n, a, hn, hmul⟩ := exists_nsmul_eq_algebraMap_of_isAlgebraic (K := K) w₁ (Units.mk0 x hx)
  have hpow₁ : w₁ (x ^ n) = w₁ (algebraMap K L (a : K)) := by simpa [w₁.map_pow] using hmul
  have hpow₂ : w₂ (x ^ n) = w₂ (algebraMap K L (a : K)) := hequiv.val_eq.mp hpow₁
  have hnsmul : n • w₁ x = n • w₂ x := by
    rw [← w₁.map_pow, ← w₂.map_pow, hpow₁, hpow₂]
    exact DFunLike.congr_fun hcomap (a : K)
  obtain ⟨γ₁, hγ₁⟩ := WithTop.ne_top_iff_exists.mp (w₁.ne_top_iff.mpr hx)
  obtain ⟨γ₂, hγ₂⟩ := WithTop.ne_top_iff_exists.mp (w₂.ne_top_iff.mpr hx)
  rw [← hγ₁, ← hγ₂] at hnsmul ⊢
  exact congrArg WithTop.some <| nsmul_right_injective hn.ne' <|
    WithTop.coe_inj.mp (by simpa only [← WithTop.coe_nsmul] using hnsmul)
end AlgebraicUniqueness

/-! #### Prolongation via `DivisibleHull Γ` -/

section DivisibleHullProlongation
variable {K L Γ : Type*} [Field K] [Field L] [Algebra K L]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

private theorem comap_val_le_iff {v₀ : AddValuation K (WithTop Γ)} {B : ValuationSubring L}
    (hB : B.comap (algebraMap K L) = v₀.valuationSubring) {a b : K} :
    B.valuation (algebraMap K L a) ≤ B.valuation (algebraMap K L b) ↔ v₀ b ≤ v₀ a := by
  by_cases hb : b = 0; · subst hb; simp [map_eq_zero_iff _ (algebraMap K L).injective]
  have hbv : B.valuation (algebraMap K L b) ≠ 0 :=
    B.valuation.ne_zero_iff.mpr ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hb)
  have h1 : B.valuation (algebraMap K L a) ≤ B.valuation (algebraMap K L b) ↔
      a / b ∈ v₀.valuationSubring := by
    rw [← hB, ValuationSubring.mem_comap, ← B.valuation_le_one_iff, _root_.map_div₀,
      _root_.map_div₀, div_le_one₀ (zero_lt_iff.mpr hbv)]
  rw [h1, mem_valuationSubring_iff, v₀.map_div]
  obtain ⟨β, hβ⟩ := WithTop.ne_top_iff_exists.mp (v₀.ne_top_iff.mpr hb)
  cases ha : v₀ a using WithTop.recTopCoe with
  | top => rw [← hβ]; simp [le_top]
  | coe α =>
    rw [← hβ, ← WithTop.LinearOrderedAddCommGroup.coe_sub, ← WithTop.coe_zero,
      WithTop.coe_le_coe, WithTop.coe_le_coe, sub_nonneg]

private theorem comap_val_eq_iff {v₀ : AddValuation K (WithTop Γ)} {B : ValuationSubring L}
    (hB : B.comap (algebraMap K L) = v₀.valuationSubring) {a b : K} :
    B.valuation (algebraMap K L a) = B.valuation (algebraMap K L b) ↔ v₀ a = v₀ b := by
  rw [le_antisymm_iff, le_antisymm_iff, comap_val_le_iff hB, comap_val_le_iff hB, and_comm]

private noncomputable def untopUnit (v₀ : AddValuation K (WithTop Γ)) (a : Kˣ) : Γ :=
  (v₀ (a : K)).untop (v₀.ne_top_iff.mpr a.ne_zero)

private theorem coe_untopUnit (v₀ : AddValuation K (WithTop Γ)) (a : Kˣ) :
    ((untopUnit v₀ a : Γ) : WithTop Γ) = v₀ (a : K) := WithTop.coe_untop _ _

private theorem untopUnit_pow (v₀ : AddValuation K (WithTop Γ)) (a : Kˣ) (n : ℕ) :
    untopUnit v₀ (a ^ n) = n • untopUnit v₀ a := WithTop.coe_injective <| by
  rw [coe_untopUnit, Units.val_pow_eq_pow_val, v₀.map_pow, WithTop.coe_nsmul, coe_untopUnit]

private theorem untopUnit_mul (v₀ : AddValuation K (WithTop Γ)) (a b : Kˣ) :
    untopUnit v₀ (a * b) = untopUnit v₀ a + untopUnit v₀ b := WithTop.coe_injective <| by
  rw [coe_untopUnit, Units.val_mul, v₀.map_mul, WithTop.coe_add, coe_untopUnit, coe_untopUnit]

private theorem untopUnit_one (v₀ : AddValuation K (WithTop Γ)) : untopUnit v₀ 1 = 0 :=
  WithTop.coe_injective <| by rw [coe_untopUnit, Units.val_one, v₀.map_one, WithTop.coe_zero]

variable [Algebra.IsAlgebraic K L] (v₀ : AddValuation K (WithTop Γ)) (B : ValuationSubring L)

private noncomputable def hullValFun (x : L) : WithTop (DivisibleHull Γ) := by
  classical
  exact if hx : x = 0 then ⊤ else
    let h := B.exists_pow_mem_range_of_isAlgebraic (K := K) (Units.mk0 x hx)
    (DivisibleHull.mk (untopUnit v₀ h.choose_spec.choose)
      (⟨h.choose, h.choose_spec.choose_spec.1⟩ : ℕ+) : WithTop (DivisibleHull Γ))

private theorem hullValFun_zero : hullValFun v₀ B 0 = ⊤ := by simp [hullValFun]

variable {v₀ B} in
private theorem hullValFun_eq_mk (hB : B.comap (algebraMap K L) = v₀.valuationSubring)
    {x : L} (hx : x ≠ 0) {n : ℕ+} {a : Kˣ}
    (hpow : (B.valuation x) ^ n.val = B.valuation (algebraMap K L (a : K))) :
    hullValFun v₀ B x = (DivisibleHull.mk (untopUnit v₀ a) n : WithTop (DivisibleHull Γ)) := by
  classical
  let hex := B.exists_pow_mem_range_of_isAlgebraic (K := K) (Units.mk0 x hx)
  let n₀ : ℕ := hex.choose; let p₀ : ℕ+ := ⟨n₀, hex.choose_spec.choose_spec.1⟩
  let a₀ : Kˣ := hex.choose_spec.choose
  have hdef : hullValFun v₀ B x = (DivisibleHull.mk (untopUnit v₀ a₀) p₀ :
      WithTop (DivisibleHull Γ)) := by simp [hullValFun, hx, a₀, p₀, n₀]
  rw [hdef, WithTop.coe_inj, DivisibleHull.mk_eq_mk_iff_smul_eq_smul]
  have hpow₀ : (B.valuation x) ^ n₀ = B.valuation (algebraMap K L (a₀ : K)) :=
    hex.choose_spec.choose_spec.2
  have hmul : B.valuation (algebraMap K L ((a₀ ^ n.val : Kˣ) : K)) =
      B.valuation (algebraMap K L ((a ^ n₀ : Kˣ) : K)) := by
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, _root_.map_pow, _root_.map_pow,
      _root_.map_pow, _root_.map_pow, ← hpow₀, ← hpow, ← pow_mul, ← pow_mul, mul_comm]
  have hv₀ := (comap_val_eq_iff hB).mp hmul
  rw [← coe_untopUnit, ← coe_untopUnit, WithTop.coe_inj, untopUnit_pow, untopUnit_pow] at hv₀
  exact hv₀

variable {v₀ B} in
private theorem hullValFun_le_iff (hB : B.comap (algebraMap K L) = v₀.valuationSubring)
    (x y : L) : hullValFun v₀ B x ≤ hullValFun v₀ B y ↔ B.valuation y ≤ B.valuation x := by
  by_cases hy : y = 0
  · subst hy; simp [hullValFun_zero, B.valuation.map_zero]
  · by_cases hx : x = 0
    · subst hx
      obtain ⟨n, a, hn, hpow⟩ := B.exists_pow_mem_range_of_isAlgebraic (K := K) (Units.mk0 y hy)
      rw [Units.val_mk0] at hpow; let p : ℕ+ := ⟨n, hn⟩
      rw [hullValFun_zero, hullValFun_eq_mk hB hy (n := p) hpow]; simp [hy]
    · obtain ⟨n₁, a₁, hn₁, hpow₁⟩ := B.exists_pow_mem_range_of_isAlgebraic (K := K) (Units.mk0 x hx)
      obtain ⟨n₂, a₂, hn₂, hpow₂⟩ := B.exists_pow_mem_range_of_isAlgebraic (K := K) (Units.mk0 y hy)
      rw [Units.val_mk0] at hpow₁ hpow₂; let p₁ : ℕ+ := ⟨n₁, hn₁⟩; let p₂ : ℕ+ := ⟨n₂, hn₂⟩
      rw [hullValFun_eq_mk hB hx (n := p₁) hpow₁, hullValFun_eq_mk hB hy (n := p₂) hpow₂,
        WithTop.coe_le_coe, DivisibleHull.mk_le_mk,
        ← pow_le_pow_iff_left₀ (zero_le : 0 ≤ B.valuation y) (zero_le : 0 ≤ B.valuation x)
          (mul_ne_zero hn₁.ne' hn₂.ne')]
      have hL : (B.valuation y) ^ (n₁ * n₂) =
          B.valuation (algebraMap K L ((a₂ ^ n₁ : Kˣ) : K)) := by
        rw [mul_comm, pow_mul, hpow₂, Units.val_pow_eq_pow_val, _root_.map_pow, _root_.map_pow]
      have hR : (B.valuation x) ^ (n₁ * n₂) =
          B.valuation (algebraMap K L ((a₁ ^ n₂ : Kˣ) : K)) := by
        rw [pow_mul, hpow₁, Units.val_pow_eq_pow_val, _root_.map_pow, _root_.map_pow]
      rw [hL, hR, comap_val_le_iff hB, ← coe_untopUnit, ← coe_untopUnit,
        WithTop.coe_le_coe, untopUnit_pow, untopUnit_pow]; rfl

/-- Canonical prolongation of `v₀ : AddValuation K (WithTop Γ)` along an algebraic field extension
`L / K` corresponding to `B : ValuationSubring L` with
`B.comap (algebraMap K L) = v₀.valuationSubring`, valued in `WithTop (DivisibleHull Γ)` without
assuming `Γ` is divisible. -/
noncomputable def ofValuationSubringExtensionToDivisibleHull
    (hB : B.comap (algebraMap K L) = v₀.valuationSubring) :
    AddValuation L (WithTop (DivisibleHull Γ)) :=
  AddValuation.of (hullValFun v₀ B) (hullValFun_zero v₀ B)
    (by
      have h1 : (B.valuation (1 : L)) ^ (1 : ℕ+).val =
          B.valuation (algebraMap K L ((1 : Kˣ) : K)) := by simp
      rw [hullValFun_eq_mk hB one_ne_zero h1, untopUnit_one, DivisibleHull.mk_zero,
        WithTop.coe_zero])
    (fun x y ↦ by
      rw [min_le_iff, hullValFun_le_iff hB, hullValFun_le_iff hB, ← le_max_iff]
      exact B.valuation.map_add x y)
    (fun x y ↦ by
      by_cases hx : x = 0; · subst hx; simp [hullValFun_zero]
      by_cases hy : y = 0; · subst hy; simp [hullValFun_zero]
      obtain ⟨n₁, a₁, hn₁, hpow₁⟩ := B.exists_pow_mem_range_of_isAlgebraic (K := K) (Units.mk0 x hx)
      obtain ⟨n₂, a₂, hn₂, hpow₂⟩ := B.exists_pow_mem_range_of_isAlgebraic (K := K) (Units.mk0 y hy)
      rw [Units.val_mk0] at hpow₁ hpow₂; let p₁ : ℕ+ := ⟨n₁, hn₁⟩; let p₂ : ℕ+ := ⟨n₂, hn₂⟩
      have hpow : (B.valuation (x * y)) ^ (p₁ * p₂).val =
          B.valuation (algebraMap K L ((a₁ ^ n₂ * a₂ ^ n₁ : Kˣ) : K)) := by
        change (B.valuation (x * y)) ^ (n₁ * n₂) = _
        rw [B.valuation.map_mul, mul_pow, pow_mul, hpow₁, mul_comm n₁ n₂, pow_mul, hpow₂]
        simp [_root_.map_mul, _root_.map_pow]
      rw [hullValFun_eq_mk hB (mul_ne_zero hx hy) hpow, hullValFun_eq_mk hB hx (n := p₁) hpow₁,
        hullValFun_eq_mk hB hy (n := p₂) hpow₂, ← WithTop.coe_add, DivisibleHull.mk_add_mk,
        untopUnit_mul, untopUnit_pow, untopUnit_pow]; rfl)

variable (hB : B.comap (algebraMap K L) = v₀.valuationSubring)

@[simp]
theorem ofValuationSubringExtensionToDivisibleHull_algebraMap (c : K) :
    v₀.ofValuationSubringExtensionToDivisibleHull B hB (algebraMap K L c) =
      WithTop.map ((↑) : Γ → DivisibleHull Γ) (v₀ c) := by
  by_cases hc : c = 0; · subst hc; simp
  have hc' : algebraMap K L c ≠ 0 := (map_ne_zero_iff _ (algebraMap K L).injective).mpr hc
  have hpow : (B.valuation (algebraMap K L c)) ^ (1 : ℕ+).val =
      B.valuation (algebraMap K L ((Units.mk0 c hc : Kˣ) : K)) := by simp
  have hc_val : ((untopUnit v₀ (Units.mk0 c hc) : Γ) : WithTop Γ) = v₀ c := by
    simpa using coe_untopUnit v₀ (Units.mk0 c hc)
  change hullValFun v₀ B (algebraMap K L c) = _
  rw [hullValFun_eq_mk hB hc' hpow, ← hc_val, WithTop.map_coe]

@[simp, grind =]
theorem valuationSubring_ofValuationSubringExtensionToDivisibleHull :
    (v₀.ofValuationSubringExtensionToDivisibleHull B hB).valuationSubring = B := by
  ext x
  rw [mem_valuationSubring_iff, ← (v₀.ofValuationSubringExtensionToDivisibleHull B hB).map_one]
  change hullValFun v₀ B 1 ≤ hullValFun v₀ B x ↔ x ∈ B
  rw [hullValFun_le_iff hB, B.valuation.map_one, B.valuation_le_one_iff]

/-- Power-relation formula for `ofValuationSubringExtensionToDivisibleHull`. -/
theorem nsmul_ofValuationSubringExtensionToDivisibleHull_eq {x : L} {n : ℕ} {a : K}
    (hpow : (B.valuation x) ^ n = B.valuation (algebraMap K L a)) :
    n • v₀.ofValuationSubringExtensionToDivisibleHull B hB x =
      WithTop.map ((↑) : Γ → DivisibleHull Γ) (v₀ a) := by
  rw [← (v₀.ofValuationSubringExtensionToDivisibleHull B hB).map_pow,
    ← ofValuationSubringExtensionToDivisibleHull_algebraMap v₀ B hB a]
  change hullValFun v₀ B (x ^ n) = hullValFun v₀ B (algebraMap K L a)
  rw [le_antisymm_iff, hullValFun_le_iff hB, hullValFun_le_iff hB, ← le_antisymm_iff,
    Valuation.map_pow, hpow]

/-! #### Prolongation into an `ℕ`-divisible target `WithTop Γ` -/

private noncomputable def divisibleRetract [DivisibleBy Γ ℕ] : DivisibleHull Γ →+o Γ :=
  DivisibleHull.liftOrderAddMonoidHom
    { toAddMonoidHom := AddMonoidHom.id Γ, monotone' := fun _ _ h ↦ h }

private theorem withTopMap_divisibleRetract_map [DivisibleBy Γ ℕ] (x : WithTop Γ) :
    (divisibleRetract (Γ := Γ)).withTopMap (WithTop.map ((↑) : Γ → DivisibleHull Γ) x) = x := by
  rw [OrderAddMonoidHom.withTopMap_apply, WithTop.map_map]
  cases x with
  | top => rfl
  | coe γ => exact congrArg WithTop.some (DivisibleHull.liftOrderAddMonoidHom_coe _ γ)

variable [DivisibleBy Γ ℕ]

/-- Given `[Algebra.IsAlgebraic K L]` and `[DivisibleBy Γ ℕ]`, construct the unique additive
valuation `w : AddValuation L (WithTop Γ)` extending `v₀ : AddValuation K (WithTop Γ)` with
valuation subring `B` (`B.comap (algebraMap K L) = v₀.valuationSubring`), via
`DivisibleHull.liftOrderAddMonoidHom`. -/
noncomputable def ofValuationSubringExtension : AddValuation L (WithTop Γ) :=
  (v₀.ofValuationSubringExtensionToDivisibleHull B hB).map
    (divisibleRetract (Γ := Γ)).withTopMap (OrderAddMonoidHom.withTopMap_top _)

theorem ofValuationSubringExtension_def :
    v₀.ofValuationSubringExtension B hB =
      (v₀.ofValuationSubringExtensionToDivisibleHull B hB).map
        (DivisibleHull.liftOrderAddMonoidHom
          { toAddMonoidHom := AddMonoidHom.id Γ, monotone' := fun _ _ h ↦ h }).withTopMap
        (OrderAddMonoidHom.withTopMap_top _) := by rfl

@[simp]
theorem ofValuationSubringExtension_algebraMap (c : K) :
    v₀.ofValuationSubringExtension B hB (algebraMap K L c) = v₀ c := by
  rw [ofValuationSubringExtension, map_apply,
    ofValuationSubringExtensionToDivisibleHull_algebraMap, withTopMap_divisibleRetract_map]

@[simp, grind =]
theorem comap_ofValuationSubringExtension :
    (v₀.ofValuationSubringExtension B hB).comap (algebraMap K L) = v₀ :=
  ext (v₀.ofValuationSubringExtension_algebraMap B hB)

@[simp, grind =]
theorem valuationSubring_ofValuationSubringExtension :
    (v₀.ofValuationSubringExtension B hB).valuationSubring = B := by
  have hstrict : StrictMono (divisibleRetract (Γ := Γ)) :=
    (divisibleRetract (Γ := Γ)).monotone'.strictMono_of_injective
      (DivisibleHull.liftOrderAddMonoidHom_injective Function.injective_id)
  ext x
  have hBmem : x ∈ B ↔ 0 ≤ v₀.ofValuationSubringExtensionToDivisibleHull B hB x := by
    rw [← mem_valuationSubring_iff,
      valuationSubring_ofValuationSubringExtensionToDivisibleHull v₀ B hB]
  rw [mem_valuationSubring_iff, hBmem, ofValuationSubringExtension, map_apply,
    OrderAddMonoidHom.withTopMap_apply]
  cases hval : v₀.ofValuationSubringExtensionToDivisibleHull B hB x with
  | top => simp
  | coe g =>
    simp only [WithTop.map_coe, ← WithTop.coe_zero, WithTop.coe_le_coe]
    rw [← _root_.map_zero (divisibleRetract (Γ := Γ))]; exact hstrict.le_iff_le

/-- Power-relation formula for `ofValuationSubringExtension`. -/
theorem nsmul_ofValuationSubringExtension_eq {x : L} {n : ℕ} {a : K}
    (hpow : (B.valuation x) ^ n = B.valuation (algebraMap K L a)) :
    n • v₀.ofValuationSubringExtension B hB x = v₀ a := by
  rw [← (v₀.ofValuationSubringExtension B hB).map_pow, ofValuationSubringExtension, map_apply,
    (v₀.ofValuationSubringExtensionToDivisibleHull B hB).map_pow,
    nsmul_ofValuationSubringExtensionToDivisibleHull_eq v₀ B hB hpow,
    withTopMap_divisibleRetract_map]
end DivisibleHullProlongation

section ExtensionBijection
variable {K L Γ : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [DivisibleBy Γ ℕ]

/-- **Existence of additive prolongations**: when `L / K` is algebraic and `Γ` is `ℕ`-divisible,
every `v₀ : AddValuation K (WithTop Γ)` admits an extension to `L`. -/
theorem exists_comap_eq_of_isAlgebraic (v₀ : AddValuation K (WithTop Γ)) :
    ∃ w : AddValuation L (WithTop Γ), w.comap (algebraMap K L) = v₀ := by
  obtain ⟨B, hB⟩ := ValuationSubring.exists_comap_eq (L := L) v₀.valuationSubring
  exact ⟨v₀.ofValuationSubringExtension B hB, v₀.comap_ofValuationSubringExtension B hB⟩

variable (L) in
/-- **Bijection between valuation-subring extensions and additive prolongations**: for an
algebraic field extension `L / K` and an `ℕ`-divisible linearly ordered abelian group `Γ`,
valuation subrings `B` of `L` contracting to `v₀.valuationSubring` correspond canonically to
additive valuations `w : AddValuation L (WithTop Γ)` extending `v₀`. -/
noncomputable def valuationSubringExtensionsEquiv (v₀ : AddValuation K (WithTop Γ)) :
    {B : ValuationSubring L // B.comap (algebraMap K L) = v₀.valuationSubring} ≃
      {w : AddValuation L (WithTop Γ) // w.comap (algebraMap K L) = v₀} where
  toFun B := ⟨v₀.ofValuationSubringExtension B.1 B.2, v₀.comap_ofValuationSubringExtension B.1 B.2⟩
  invFun w := ⟨w.1.valuationSubring, by rw [← valuationSubring_comap, w.2]⟩
  left_inv B := Subtype.ext (v₀.valuationSubring_ofValuationSubringExtension B.1 B.2)
  right_inv w := Subtype.ext <|
    valuationSubring_eq_of_comap_eq (K := K)
      ((v₀.comap_ofValuationSubringExtension w.1.valuationSubring
        (by rw [← valuationSubring_comap, w.2])).trans w.2.symm)
      (v₀.valuationSubring_ofValuationSubringExtension w.1.valuationSubring _)

@[simp, grind =]
theorem coe_valuationSubringExtensionsEquiv_apply (v₀ : AddValuation K (WithTop Γ))
    (B : {B : ValuationSubring L // B.comap (algebraMap K L) = v₀.valuationSubring}) :
    (v₀.valuationSubringExtensionsEquiv L B).1 = v₀.ofValuationSubringExtension B.1 B.2 := by rfl

@[simp, grind =]
theorem coe_valuationSubringExtensionsEquiv_symm_apply (v₀ : AddValuation K (WithTop Γ))
    (w : {w : AddValuation L (WithTop Γ) // w.comap (algebraMap K L) = v₀}) :
    ((v₀.valuationSubringExtensionsEquiv L).symm w).1 = w.1.valuationSubring := by rfl

theorem valuationSubring_valuationSubringExtensionsEquiv_apply (v₀ : AddValuation K (WithTop Γ))
    (B : {B : ValuationSubring L // B.comap (algebraMap K L) = v₀.valuationSubring}) :
    (v₀.valuationSubringExtensionsEquiv L B).1.valuationSubring = B.1 :=
  v₀.valuationSubring_ofValuationSubringExtension B.1 B.2
end ExtensionBijection

/-! ### 6. Examples over `ℚ` and `ℚ[X]` -/

section Witnesses

private theorem ofValuation_one_apply {R : Type*} [Ring R] [Nontrivial R] [NoZeroDivisors R]
    [DecidablePred fun x : R ↦ x = 0] (x : R) :
    AddValuation.ofValuation (1 : Valuation R (Multiplicative (WithTop ℤ)ᵒᵈ)) x =
      if x = 0 then (⊤ : WithTop ℤ) else 0 := by
  by_cases hx : x = 0; · simp [hx]
  change OrderDual.ofDual (Multiplicative.toAdd
    ((1 : Valuation R (Multiplicative (WithTop ℤ)ᵒᵈ)) x)) = if x = 0 then ⊤ else 0
  simp [hx, Valuation.one_apply_of_ne_zero hx]

/-- The trivial additive valuation on `ℚ` valued in `WithTop ℤ`. -/
noncomputable def ratTrivialVal : AddValuation ℚ (WithTop ℤ) :=
  AddValuation.ofValuation (1 : Valuation ℚ (Multiplicative (WithTop ℤ)ᵒᵈ))

/-- The trivial additive valuation on `ℚ[X]` valued in `WithTop ℤ`. -/
noncomputable def ratPolyTrivialVal : AddValuation ℚ[X] (WithTop ℤ) :=
  AddValuation.ofValuation (1 : Valuation ℚ[X] (Multiplicative (WithTop ℤ)ᵒᵈ))

/-- Non-Krull valuation on `ℚ[X]` pulled back along evaluation at `0 : ℚ` (support `(X)`). -/
noncomputable def ratPolyEvalZeroVal : AddValuation ℚ[X] (WithTop ℤ) :=
  ratTrivialVal.comap (Polynomial.evalRingHom (0 : ℚ))

/-- `ratPolyTrivialVal` is a Krull valuation on `ℚ[X]`. -/
theorem isKrull_ratPolyTrivialVal : ratPolyTrivialVal.IsKrull :=
  (isKrull_iff_forall_ne_top _).mpr fun f hf ↦ by
    rw [ratPolyTrivialVal, ofValuation_one_apply, ite_eq_right hf]; exact WithTop.coe_ne_top

/-- `ratPolyEvalZeroVal` extends `ratTrivialVal` along `Polynomial.C`. -/
theorem isExtensionOf_ratPolyEvalZeroVal :
    IsExtensionOf Polynomial.C ratTrivialVal ratPolyEvalZeroVal :=
  (isExtensionOf_polynomial_iff _ _).mpr fun q ↦ by simp [ratPolyEvalZeroVal]

/-- The support of `ratPolyEvalZeroVal` is the principal maximal ideal `(X)`. -/
theorem supp_ratPolyEvalZeroVal : ratPolyEvalZeroVal.supp = Ideal.span {Polynomial.X} := by
  ext f; rw [mem_supp_iff, Ideal.mem_span_singleton, Polynomial.X_dvd_iff]
  change ratTrivialVal (f.eval 0) = ⊤ ↔ f.coeff 0 = 0
  rw [ratTrivialVal.top_iff, ← Polynomial.coeff_zero_eq_eval_zero]

/-- `ratPolyEvalZeroVal` is not a Krull valuation on `ℚ[X]`. -/
theorem not_isKrull_ratPolyEvalZeroVal : ¬ ratPolyEvalZeroVal.IsKrull := by
  rw [isKrull_iff_forall_ne_top]; push Not
  exact ⟨Polynomial.X, Polynomial.X_ne_zero, by simp [ratPolyEvalZeroVal]⟩

/-- Both Krull and non-Krull additive valuations exist on `ℚ[X]`. -/
theorem exists_isKrull_and_not_isKrull_ratPoly :
    (∃ v : AddValuation ℚ[X] (WithTop ℤ), v.IsKrull) ∧
      (∃ v : AddValuation ℚ[X] (WithTop ℤ), ¬ v.IsKrull) :=
  ⟨⟨ratPolyTrivialVal, isKrull_ratPolyTrivialVal⟩,
    ⟨ratPolyEvalZeroVal, not_isKrull_ratPolyEvalZeroVal⟩⟩

/-- `ratPolyTrivialVal` is strictly below `ratPolyEvalZeroVal` in the pointwise order. -/
theorem ratPolyTrivialVal_lt_ratPolyEvalZeroVal : ratPolyTrivialVal < ratPolyEvalZeroVal := by
  rw [lt_def]; refine ⟨fun f ↦ ?_, Polynomial.X, ?_⟩
  · by_cases hf : f = 0; · simp [hf]
    rw [ratPolyTrivialVal, ofValuation_one_apply, ite_eq_right hf]
    change (0 : WithTop ℤ) ≤ ratTrivialVal (f.eval 0)
    rw [ratTrivialVal, ofValuation_one_apply]; split_ifs <;> [exact le_top; exact le_rfl]
  · rw [ratPolyTrivialVal, ofValuation_one_apply, ite_eq_right Polynomial.X_ne_zero]
    have htop : ratPolyEvalZeroVal Polynomial.X = ⊤ := by simp [ratPolyEvalZeroVal]
    rw [htop]; exact WithTop.coe_lt_top 0

/-- `ratPolyEvalZeroVal` is maximal among additive valuations on `ℚ[X]`. -/
theorem eq_ratPolyEvalZeroVal_of_le {w : AddValuation ℚ[X] (WithTop ℤ)}
    (h : ratPolyEvalZeroVal ≤ w) : ratPolyEvalZeroVal = w :=
  eq_of_le_of_not_isKrull not_isKrull_ratPolyEvalZeroVal h
end Witnesses

end AddValuation
