module

public import PaperLib.Algebra.MvPolynomial.ClosedTwoForm
public import PaperLib.RingTheory.WeylAlgebra.UniversalPBW
public import Mathlib.Algebra.Field.ZMod

import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.Tactic.NoncommRing

/-!
# Positive-Characteristic Center, Restricted PBW Basis, and Tsuchimoto Bases

This module develops the positive-characteristic center and module-basis theory of the universal
Weyl algebra `WeylAlgebra R σ` in prime characteristic `p`:
1. Exact center isomorphism `centerMvPolyAlgEquiv : MvPolynomial (σ ⊕ σ) R ≃ₐ[R]
   Subalgebra.center R (WeylAlgebra R σ)` (`X (inl i) ↦ X_i ^ p`, `X (inr i) ↦ D_i ^ p`) and
   `center_eq_adjoin_gen_pow_char`.
2. Ordered Heisenberg–Weyl monomials `weylPairMonomial`, general center linear independence
   (`weylPairMonomial_linearIndependent_center`, `weylPairMonomial_linearIndependent`), and the
   restricted PBW basis `restrictedCenterBasis` of rank `p ^ (2 * Fintype.card σ)`
   (`finrank_center_weylAlgebra`).
3. Symplectic duals (`symplecticDualOf`, `lie_self_symplecticDualOf`), general Heisenberg–Weyl
   `Z`-basis (`span_weylPairMonomial`, `weylPairCenterBasis`), Tsuchimoto bases (`tsuchimotoBasis`,
   `tsuchimotoHatBasis`, `lie_gen_tsuchimotoHatBasis`, `tsuchimotoHatBasis_pair_pow_pred`), the
   formal-derivation isomorphism `tsuchimotoPsiLinearEquiv` intertwining `⁅φ (gen R s), ·⁆` with
   `MvPolynomial.pderiv s`, center stability (`map_center_le_center`), induced center endomorphism
   (`centerEnd`), and `injective_iff_centerEnd_injective`.
4. Explicit positive and negative `[Nontrivial]` witnesses over `ZMod 2` on `Fin 1`
   (`X_notMem_center_zmod_two`, `center_ne_top_zmod_two`, `shearAutZModTwo`,
   `centerEnd_shearAutZModTwo_ne_id`).

## Main declarations
- `WeylAlgebra.gen_pow_char_mem_center`, `WeylAlgebra.centerMvPolyAlgHom`,
  `WeylAlgebra.centerMvPolyAlgEquiv`, `WeylAlgebra.center_eq_adjoin_gen_pow_char`
- `WeylAlgebra.weylPairMonomial`, `WeylAlgebra.weylPairMonomial_linearIndependent`,
  `WeylAlgebra.restrictedCenterBasis`, `WeylAlgebra.finrank_center_weylAlgebra`
- `WeylAlgebra.symplecticDualOf`, `WeylAlgebra.lie_self_symplecticDualOf`,
  `WeylAlgebra.span_weylPairMonomial`, `WeylAlgebra.weylPairCenterBasis`,
  `WeylAlgebra.tsuchimotoBasis`, `WeylAlgebra.tsuchimotoHatBasis`,
  `WeylAlgebra.lie_gen_tsuchimotoHatBasis`, `WeylAlgebra.tsuchimotoHatBasis_pair_pow_pred`,
  `WeylAlgebra.tsuchimotoPsiLinearEquiv`, `WeylAlgebra.pderiv_tsuchimotoPsiLinearEquiv`,
  `WeylAlgebra.tsuchimotoPsiLinearEquiv_symm_X_pow_pred_mul`, `WeylAlgebra.map_center_le_center`,
  `WeylAlgebra.centerEnd`, `WeylAlgebra.injective_iff_centerEnd_injective`
- `WeylAlgebra.X_notMem_center_zmod_two`, `WeylAlgebra.center_ne_top_zmod_two`,
  `WeylAlgebra.shearAutZModTwo`, `WeylAlgebra.centerEnd_shearAutZModTwo_ne_id`
-/

@[expose] public section
namespace WeylAlgebra

private lemma finset_sum_finsupp_apply {ι α R : Type*} [AddCommMonoid R]
    (s : Finset ι) (g : ι → α →₀ R) (a : α) : (∑ x ∈ s, g x) a = ∑ x ∈ s, g x a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp [hx]

/-! ### 1. Exact center isomorphism in prime characteristic -/

section CenterIso
variable {R σ : Type*} [CommRing R]
/-- Over a commutative ring `R` of characteristic `p`, `gen R s ^ p` belongs to the center of
`WeylAlgebra R σ`. -/
theorem gen_pow_char_mem_center (p : ℕ) [CharP R p] (s : σ ⊕ σ) :
    gen R s ^ p ∈ Subalgebra.center R (WeylAlgebra R σ) :=
  Sum.casesOn s (X_pow_char_mem_center R p) (D_pow_char_mem_center R p)
variable (R σ) in
/-- Canonical `R`-algebra homomorphism `MvPolynomial (σ ⊕ σ) R →ₐ[R] Subalgebra.center R
(WeylAlgebra R σ)` sending `MvPolynomial.X s` to `gen R s ^ p`. -/
noncomputable def centerMvPolyAlgHom (p : ℕ) [CharP R p] :
    MvPolynomial (σ ⊕ σ) R →ₐ[R] Subalgebra.center R (WeylAlgebra R σ) :=
  MvPolynomial.aeval fun s ↦ ⟨gen R s ^ p, gen_pow_char_mem_center p s⟩
variable (R σ) in
/-- Definitional equality for `WeylAlgebra.centerMvPolyAlgHom`. -/
theorem centerMvPolyAlgHom_def (p : ℕ) [CharP R p] : centerMvPolyAlgHom R σ p =
    MvPolynomial.aeval fun s ↦ ⟨gen R s ^ p, gen_pow_char_mem_center p s⟩ := rfl
@[simp, grind =] theorem coe_centerMvPolyAlgHom_X (p : ℕ) [CharP R p] (s : σ ⊕ σ) :
    (centerMvPolyAlgHom R σ p (MvPolynomial.X s) : WeylAlgebra R σ) = gen R s ^ p := by
  simp [centerMvPolyAlgHom_def]
@[grind =] theorem coe_centerMvPolyAlgHom_X_inl (p : ℕ) [CharP R p] (i : σ) :
    (centerMvPolyAlgHom R σ p (MvPolynomial.X (Sum.inl i)) : WeylAlgebra R σ) = X R i ^ p := by simp
@[grind =] theorem coe_centerMvPolyAlgHom_X_inr (p : ℕ) [CharP R p] (i : σ) :
    (centerMvPolyAlgHom R σ p (MvPolynomial.X (Sum.inr i)) : WeylAlgebra R σ) = D R i ^ p := by simp
private lemma XMonomial_smul_mem_center (p : ℕ) [CharP R p] (α : σ →₀ ℕ) :
    XMonomial R (p • α) ∈ Subalgebra.center R (WeylAlgebra R σ) := by
  classical
  induction α using Finsupp.induction with
  | zero => simp
  | single_add i d α _ _ ih =>
    rw [smul_add, XMonomial_add, Finsupp.smul_single, smul_eq_mul, XMonomial_single, pow_mul]
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (X_pow_char_mem_center R p i) d) ih
private lemma DMonomial_smul_mem_center (p : ℕ) [CharP R p] (β : σ →₀ ℕ) :
    DMonomial R (p • β) ∈ Subalgebra.center R (WeylAlgebra R σ) := by
  classical
  induction β using Finsupp.induction with
  | zero => simp
  | single_add i d β _ _ ih =>
    rw [smul_add, DMonomial_add, Finsupp.smul_single, smul_eq_mul, DMonomial_single, pow_mul]
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (D_pow_char_mem_center R p i) d) ih
private lemma coe_centerMvPolyAlgHom_monomial_one (p : ℕ) [CharP R p] (γ : (σ ⊕ σ) →₀ ℕ) :
    (centerMvPolyAlgHom R σ p (MvPolynomial.monomial γ 1) : WeylAlgebra R σ) =
      XMonomial R (p • γ.comapDomain Sum.inl Sum.inl_injective.injOn) *
        DMonomial R (p • γ.comapDomain Sum.inr Sum.inr_injective.injOn) := by
  classical
  induction γ using Finsupp.induction with
  | zero => simp
  | single_add s d γ _ _ ih =>
    rw [add_comm (Finsupp.single s d) γ, MvPolynomial.monomial_add_single, map_mul,
      Subalgebra.coe_mul, ih]
    rcases s with i | i
    · have hX : (centerMvPolyAlgHom R σ p (MvPolynomial.X (Sum.inl i) ^ d) : WeylAlgebra R σ) =
          XMonomial R (p • Finsupp.single i d) := by
        rw [map_pow, Subalgebra.coe_pow, coe_centerMvPolyAlgHom_X, gen_inl, ← pow_mul,
          Finsupp.smul_single, smul_eq_mul, XMonomial_single]
      have hinl : (γ + Finsupp.single (Sum.inl i) d).comapDomain Sum.inl Sum.inl_injective.injOn =
          γ.comapDomain Sum.inl Sum.inl_injective.injOn + Finsupp.single i d := by
        ext j; rcases eq_or_ne j i with rfl | hji <;> simp [*]
      have hinr : (γ + Finsupp.single (Sum.inl i) d).comapDomain Sum.inr Sum.inr_injective.injOn =
          γ.comapDomain Sum.inr Sum.inr_injective.injOn := by ext j; simp
      rw [hX, hinl, hinr, smul_add, XMonomial_add, mul_assoc, Subalgebra.mem_center_iff.mp
        (XMonomial_smul_mem_center (R := R) p (Finsupp.single i d)) _, ← mul_assoc]
    · have hD : (centerMvPolyAlgHom R σ p (MvPolynomial.X (Sum.inr i) ^ d) : WeylAlgebra R σ) =
          DMonomial R (p • Finsupp.single i d) := by
        rw [map_pow, Subalgebra.coe_pow, coe_centerMvPolyAlgHom_X, gen_inr, ← pow_mul,
          Finsupp.smul_single, smul_eq_mul, DMonomial_single]
      have hinl : (γ + Finsupp.single (Sum.inr i) d).comapDomain Sum.inl Sum.inl_injective.injOn =
          γ.comapDomain Sum.inl Sum.inl_injective.injOn := by ext j; simp
      have hinr : (γ + Finsupp.single (Sum.inr i) d).comapDomain Sum.inr Sum.inr_injective.injOn =
          γ.comapDomain Sum.inr Sum.inr_injective.injOn + Finsupp.single i d := by
        ext j; rcases eq_or_ne j i with rfl | hji <;> simp [*]
      rw [hD, hinl, hinr, smul_add, DMonomial_add, mul_assoc]
private lemma coe_centerMvPolyAlgHom_monomial (p : ℕ) [CharP R p] (γ : (σ ⊕ σ) →₀ ℕ) (r : R) :
    (centerMvPolyAlgHom R σ p (MvPolynomial.monomial γ r) : WeylAlgebra R σ) =
      r • (XMonomial R (p • γ.comapDomain Sum.inl Sum.inl_injective.injOn) *
        DMonomial R (p • γ.comapDomain Sum.inr Sum.inr_injective.injOn)) := by
  conv_lhs => rw [← mul_one r, ← MvPolynomial.C_mul_monomial, map_mul, Subalgebra.coe_mul,
    ← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
    Subalgebra.coe_smul, OneMemClass.coe_one, smul_one_mul, coe_centerMvPolyAlgHom_monomial_one]
private lemma splitPair_smul_inj {p : ℕ} (hp : p ≠ 0) {γ₁ γ₂ : (σ ⊕ σ) →₀ ℕ}
    (h : (p • γ₁.comapDomain Sum.inl Sum.inl_injective.injOn,
          p • γ₁.comapDomain Sum.inr Sum.inr_injective.injOn) =
         (p • γ₂.comapDomain Sum.inl Sum.inl_injective.injOn,
          p • γ₂.comapDomain Sum.inr Sum.inr_injective.injOn)) : γ₁ = γ₂ := by
  ext s; rcases Prod.ext_iff.mp h with ⟨hL, hR⟩; rcases s with i | i
  · exact Nat.mul_left_cancel (Nat.pos_of_ne_zero hp)
      (by simpa [Finsupp.comapDomain_apply] using congrArg (fun α : σ →₀ ℕ ↦ α i) hL)
  · exact Nat.mul_left_cancel (Nat.pos_of_ne_zero hp)
      (by simpa [Finsupp.comapDomain_apply] using congrArg (fun β : σ →₀ ℕ ↦ β i) hR)
/-- For `p ≠ 0`, `centerMvPolyAlgHom R σ p` is injective over any commutative ring `R` of
characteristic `p`. -/
theorem centerMvPolyAlgHom_injective {p : ℕ} [CharP R p] (hp : p ≠ 0) :
    Function.Injective (centerMvPolyAlgHom R σ p) := by
  classical
  rw [injective_iff_map_eq_zero]; intro f hf; ext γ
  let q := (p • γ.comapDomain Sum.inl Sum.inl_injective.injOn,
    p • γ.comapDomain Sum.inr Sum.inr_injective.injOn)
  have hrepr : (universalPbwBasis R σ).repr (centerMvPolyAlgHom R σ p f : WeylAlgebra R σ) q =
      f.coeff γ := by
    conv_lhs =>
      rw [f.as_sum, map_sum, ← Subalgebra.val_apply, map_sum, map_sum, finset_sum_finsupp_apply]
    rw [Finset.sum_eq_single γ]
    · rw [Subalgebra.val_apply, coe_centerMvPolyAlgHom_monomial,
        ← universalPbwBasis_apply (k := R) (p := q), map_smul, Module.Basis.repr_self,
        Finsupp.smul_single_one, Finsupp.single_eq_same]
    · intro δ _ hδ
      have hne : (p • δ.comapDomain Sum.inl Sum.inl_injective.injOn,
          p • δ.comapDomain Sum.inr Sum.inr_injective.injOn) ≠ q :=
        fun heq ↦ hδ (splitPair_smul_inj hp heq)
      rw [Subalgebra.val_apply, coe_centerMvPolyAlgHom_monomial,
        ← universalPbwBasis_apply (k := R) (p := (_, _)), map_smul, Module.Basis.repr_self,
        Finsupp.smul_single_one, Finsupp.single_eq_of_ne hne.symm]
    · intro hnot; simp [MvPolynomial.notMem_support_iff.mp hnot]
  have hcoe : (centerMvPolyAlgHom R σ p f : WeylAlgebra R σ) = 0 := congrArg Subtype.val hf
  rw [hcoe, map_zero, Finsupp.zero_apply] at hrepr; exact hrepr.symm
private lemma commute_DMonomial_X_of_apply_eq_zero (i : σ) {α : σ →₀ ℕ} (hα : α i = 0) :
    Commute (DMonomial R α) (X R i) := by
  classical
  induction α using Finsupp.induction with
  | zero => simp [Commute.one_left]
  | single_add j d α hj hd ih =>
    have h0 : (Finsupp.single j d + α) i = 0 := hα
    simp only [Finsupp.coe_add, Pi.add_apply, Nat.add_eq_zero_iff] at h0
    have hji : j ≠ i := fun hje ↦ hd (by simpa [hje] using h0.1)
    rw [DMonomial_add, DMonomial_single]
    exact ((commute_D_X_of_ne hji).pow_left d).mul_left (ih h0.2)
private lemma DMonomial_mul_X (i : σ) (α : σ →₀ ℕ) :
    DMonomial R α * X R i = X R i * DMonomial R α + α i • DMonomial R (α - Finsupp.single i 1) := by
  classical
  have hsplit : α.erase i + Finsupp.single i (α i) = α := by
    ext j; rcases eq_or_ne j i with rfl | hji <;> simp [Finsupp.erase_ne, *]
  have hcomm : Commute (DMonomial R (α.erase i)) (X R i) :=
    commute_DMonomial_X_of_apply_eq_zero i (Finsupp.erase_same (f := α) (a := i))
  have hpow := (isWeylPair_X_D R σ).d_pow_mul_x_self i (α i)
  have hsub : α.erase i + Finsupp.single i (α i - 1) = α - Finsupp.single i 1 := by
    ext j; rcases eq_or_ne j i with rfl | hji <;> simp [Finsupp.erase_ne, *]
  calc DMonomial R α * X R i
      = DMonomial R (α.erase i) * (X R i * D R i ^ α i + α i • D R i ^ (α i - 1)) := by
          conv_lhs => rw [← hsplit, DMonomial_add, DMonomial_single, mul_assoc, hpow]
    _ = (DMonomial R (α.erase i) * X R i) * D R i ^ α i +
          α i • (DMonomial R (α.erase i) * D R i ^ (α i - 1)) := by
          rw [mul_add, ← mul_assoc, mul_smul_comm]
    _ = X R i * DMonomial R α + α i • DMonomial R (α - Finsupp.single i 1) := by
          rw [hcomm.eq, mul_assoc, ← DMonomial_single, ← DMonomial_add, hsplit,
            ← DMonomial_single, ← DMonomial_add, hsub]
private lemma pbwLinearMap_mul_X_sub (i : σ) (c : MvPolynomial σ (MvPolynomial σ R)) :
    pbwLinearMap R σ c * X R i - X R i * pbwLinearMap R σ c =
      pbwLinearMap R σ (MvPolynomial.pderiv i c) := by
  induction c using MvPolynomial.induction_on' with
  | monomial α p =>
    have hcomm : Commute (ofMvPolynomialX R σ p) (X R i) := by
      rw [← ofMvPolynomialX_X R i]; exact (Commute.all _ _).map (ofMvPolynomialX R σ)
    rw [pbwLinearMap_monomial, MvPolynomial.pderiv_monomial, pbwLinearMap_monomial,
      mul_assoc, DMonomial_mul_X, mul_add, ← mul_assoc, hcomm.eq, mul_assoc, add_sub_cancel_left,
      mul_smul_comm, map_mul, map_natCast, ← Nat.cast_smul_eq_nsmul (WeylAlgebra R σ),
      smul_eq_mul, ← mul_assoc, (Nat.cast_commute (α i) (ofMvPolynomialX R σ p)).eq, mul_assoc]
  | add c₁ c₂ ih₁ ih₂ =>
    rw [map_add, add_mul, mul_add, map_add, add_sub_add_comm, ih₁, ih₂, ← map_add]
private lemma D_mul_pbwLinearMap_sub (i : σ) (c : MvPolynomial σ (MvPolynomial σ R)) :
    D R i * pbwLinearMap R σ c - pbwLinearMap R σ c * D R i =
      pbwLinearMap R σ (MvPolynomial.weylSymbolMapPDeriv R i c) := by
  induction c using MvPolynomial.induction_on' with
  | monomial α p =>
    rw [pbwLinearMap_monomial, MvPolynomial.weylSymbolMapPDeriv_monomial, pbwLinearMap_monomial,
      ← mul_assoc, D_mul_ofMvPolynomialX, add_mul, mul_assoc, ← DMonomial_single_one R i,
      ← DMonomial_add, mul_assoc, ← DMonomial_add, add_comm (Finsupp.single i 1) α,
      add_sub_cancel_left]
  | add c₁ c₂ ih₁ ih₂ =>
    rw [map_add, mul_add, add_mul, map_add, add_sub_add_comm, ih₁, ih₂, ← map_add]
private lemma comapDomain_joinSum_inl (α β : σ →₀ ℕ) :
    (α.mapDomain Sum.inl + β.mapDomain Sum.inr).comapDomain Sum.inl Sum.inl_injective.injOn =
      α := by ext i; simp [Finsupp.mapDomain_apply, Sum.inl_injective]
private lemma comapDomain_joinSum_inr (α β : σ →₀ ℕ) :
    (α.mapDomain Sum.inl + β.mapDomain Sum.inr).comapDomain Sum.inr Sum.inr_injective.injOn =
      β := by ext i; simp [Finsupp.mapDomain_apply, Sum.inr_injective]
private lemma coeff_weylSymbolMapPDeriv (i : σ) (c : MvPolynomial σ (MvPolynomial σ R))
    (β : σ →₀ ℕ) :
    (MvPolynomial.weylSymbolMapPDeriv R i c).coeff β = MvPolynomial.pderiv i (c.coeff β) := by
  induction c using MvPolynomial.induction_on' with
  | monomial α p =>
    classical
    rw [MvPolynomial.weylSymbolMapPDeriv_monomial, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_monomial]; split_ifs <;> simp
  | add c₁ c₂ ih₁ ih₂ => simp [ih₁, ih₂]
/-- Over a commutative ring `R` of prime characteristic `p`, `centerMvPolyAlgHom R σ p` is
surjective onto `Subalgebra.center R (WeylAlgebra R σ)`. -/
theorem centerMvPolyAlgHom_surjective (p : ℕ) [Fact p.Prime] [CharP R p] :
    Function.Surjective (centerMvPolyAlgHom R σ p) := by
  classical
  rintro ⟨w, hw⟩; rw [Subalgebra.mem_center_iff] at hw
  let c : MvPolynomial σ (MvPolynomial σ R) := (universalPbwLinearEquiv R σ).symm w
  have hcw : pbwLinearMap R σ c = w := pbwLinearMap_universalPbwLinearEquiv_symm_apply R w
  have hc_mem : c ∈ MvPolynomial.frobeniusSubalgebra (MvPolynomial σ R) σ p := by
    rw [MvPolynomial.mem_frobeniusSubalgebra_iff_forall_pderiv_eq_zero]; intro i
    apply pbwLinearMap_injective_of_commSemiring R σ
    rw [← pbwLinearMap_mul_X_sub, hcw, map_zero, sub_eq_zero, (hw (X R i)).symm]
  have hd_mem : ∀ β : σ →₀ ℕ, c.coeff β ∈ MvPolynomial.frobeniusSubalgebra R σ p := fun β ↦ by
    rw [MvPolynomial.mem_frobeniusSubalgebra_iff_forall_pderiv_eq_zero]; intro i
    have hws : MvPolynomial.weylSymbolMapPDeriv R i c = 0 := by
      apply pbwLinearMap_injective_of_commSemiring R σ
      rw [← D_mul_pbwLinearMap_sub, hcw, map_zero, sub_eq_zero, hw (D R i)]
    have hc0 := congrArg (fun g : MvPolynomial σ (MvPolynomial σ R) ↦ g.coeff β) hws
    rw [coeff_weylSymbolMapPDeriv, AddMonoidAlgebra.coeff_zero] at hc0; exact hc0
  obtain ⟨c', hc'⟩ := (MvPolynomial.mem_frobeniusSubalgebra p).mp hc_mem
  have hcoeff_mem : ∀ β : σ →₀ ℕ, c'.coeff β ∈ MvPolynomial.frobeniusSubalgebra R σ p := fun β ↦ by
    have hce : (MvPolynomial.expand p c').coeff (p • β) = c'.coeff β := by
      conv_lhs => rw [c'.as_sum, map_sum, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single β]
      · rw [MvPolynomial.expand_monomial, MvPolynomial.coeff_monomial,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      · intro γ _ hγ
        rw [MvPolynomial.expand_monomial, MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr]
        exact fun heq ↦ absurd (smul_right_injective _ (Fact.out : p.Prime).ne_zero heq) hγ
      · intro hnot; simp [MvPolynomial.notMem_support_iff.mp hnot]
    rw [← hce, hc']; exact hd_mem (p • β)
  choose g hg using fun β ↦ (MvPolynomial.mem_frobeniusSubalgebra p).mp (hcoeff_mem β)
  refine ⟨∑ β ∈ c'.support, ∑ α ∈ (g β).support,
      MvPolynomial.monomial (α.mapDomain Sum.inl + β.mapDomain Sum.inr) ((g β).coeff α),
    Subtype.ext ?_⟩
  change (centerMvPolyAlgHom R σ p _ : WeylAlgebra R σ) = w
  rw [map_sum, ← Subalgebra.val_apply, map_sum]
  conv_rhs => rw [← hcw, ← hc', c'.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [map_sum, map_sum, MvPolynomial.expand_monomial, pbwLinearMap_monomial]
  conv_rhs => rw [← hg β, (g β).as_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Subalgebra.val_apply, coe_centerMvPolyAlgHom_monomial, comapDomain_joinSum_inl,
    comapDomain_joinSum_inr, MvPolynomial.expand_monomial, ofMvPolynomialX_monomial, smul_mul_assoc]
variable (R σ) in
/-- **Exact center isomorphism in prime characteristic**: over a commutative ring `R` of prime
characteristic `p`, `centerMvPolyAlgEquiv R σ p` identifies `MvPolynomial (σ ⊕ σ) R` with
`Subalgebra.center R (WeylAlgebra R σ)` via `X (Sum.inl i) ↦ X_i ^ p` and
`X (Sum.inr i) ↦ D_i ^ p`. -/
noncomputable def centerMvPolyAlgEquiv (p : ℕ) [Fact p.Prime] [CharP R p] :
    MvPolynomial (σ ⊕ σ) R ≃ₐ[R] Subalgebra.center R (WeylAlgebra R σ) :=
  AlgEquiv.ofBijective (centerMvPolyAlgHom R σ p)
    ⟨centerMvPolyAlgHom_injective (Fact.out : p.Prime).ne_zero, centerMvPolyAlgHom_surjective p⟩
variable (R σ) in
/-- Definitional equality for `WeylAlgebra.centerMvPolyAlgEquiv`. -/
theorem centerMvPolyAlgEquiv_def (p : ℕ) [Fact p.Prime] [CharP R p] :
    centerMvPolyAlgEquiv R σ p = AlgEquiv.ofBijective (centerMvPolyAlgHom R σ p)
      ⟨centerMvPolyAlgHom_injective (Fact.out : p.Prime).ne_zero,
        centerMvPolyAlgHom_surjective p⟩ := rfl
@[simp, grind =] theorem centerMvPolyAlgEquiv_apply (p : ℕ) [Fact p.Prime] [CharP R p]
    (f : MvPolynomial (σ ⊕ σ) R) :
    centerMvPolyAlgEquiv R σ p f = centerMvPolyAlgHom R σ p f := rfl
@[simp, grind =] theorem centerMvPolyAlgEquiv_symm_pow_char (p : ℕ) [Fact p.Prime] [CharP R p]
    (s : σ ⊕ σ)
    (hs : gen R s ^ p ∈ Subalgebra.center R (WeylAlgebra R σ) := gen_pow_char_mem_center p s) :
    (centerMvPolyAlgEquiv R σ p).symm ⟨gen R s ^ p, hs⟩ = MvPolynomial.X s := by
  apply (centerMvPolyAlgEquiv R σ p).injective; ext1; simp
/-- Over a commutative ring `R` of prime characteristic `p`, the center of `WeylAlgebra R σ` is the
`R`-subalgebra generated by `{gen R s ^ p | s : σ ⊕ σ}`. -/
theorem center_eq_adjoin_gen_pow_char (p : ℕ) [Fact p.Prime] [CharP R p] :
    Subalgebra.center R (WeylAlgebra R σ) =
      Algebra.adjoin R (Set.range fun s : σ ⊕ σ ↦ gen R s ^ p) := by
  refine le_antisymm ?_ (Algebra.adjoin_le fun _ ⟨s, hs⟩ ↦ hs ▸ gen_pow_char_mem_center p s)
  have hsub : ∀ f : MvPolynomial (σ ⊕ σ) R,
      (centerMvPolyAlgHom R σ p f : WeylAlgebra R σ) ∈
        Algebra.adjoin R (Set.range fun s : σ ⊕ σ ↦ gen R s ^ p) := fun f ↦ by
    induction f using MvPolynomial.induction_on with
    | C r => rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; exact algebraMap_mem _ r
    | add f g ihf ihg => rw [map_add, Subalgebra.coe_add]; exact add_mem ihf ihg
    | mul_X f s ihf =>
      rw [map_mul, Subalgebra.coe_mul, coe_centerMvPolyAlgHom_X]
      exact mul_mem ihf (Algebra.subset_adjoin ⟨s, rfl⟩)
  intro w hw; obtain ⟨f, hf⟩ := centerMvPolyAlgHom_surjective p ⟨w, hw⟩
  have hcoe : (centerMvPolyAlgHom R σ p f : WeylAlgebra R σ) = w := congrArg Subtype.val hf
  exact hcoe ▸ hsub f
end CenterIso

/-! ### 2. Restricted PBW basis over the center -/

section RestrictedBasis
/-- Ordered monomial `(∏ i, uX i ^ e (inl i)) * (∏ i, uD i ^ e (inr i))` associated to a Weyl
pair `(uX, uD)` over a finite index type `σ`. -/
noncomputable def weylPairMonomial {A : Type*} [Semiring A] {σ : Type*} [Fintype σ]
    {uX uD : σ → A} (h : IsWeylPair uX uD) (e : (σ ⊕ σ) → ℕ) : A :=
  Finset.univ.noncommProd (fun i : σ ↦ uX i ^ e (Sum.inl i))
    (fun i _ j _ _ ↦ (h.commute_x i j).pow_pow _ _) *
  Finset.univ.noncommProd (fun i : σ ↦ uD i ^ e (Sum.inr i))
    (fun i _ j _ _ ↦ (h.commute_d i j).pow_pow _ _)
/-- Definitional equality for `WeylAlgebra.weylPairMonomial`. -/
theorem weylPairMonomial_def {A : Type*} [Semiring A] {σ : Type*} [Fintype σ]
    {uX uD : σ → A} (h : IsWeylPair uX uD) (e : (σ ⊕ σ) → ℕ) :
    weylPairMonomial h e =
      Finset.univ.noncommProd (fun i : σ ↦ uX i ^ e (Sum.inl i))
        (fun i _ j _ _ ↦ (h.commute_x i j).pow_pow _ _) *
      Finset.univ.noncommProd (fun i : σ ↦ uD i ^ e (Sum.inr i))
        (fun i _ j _ _ ↦ (h.commute_d i j).pow_pow _ _) := rfl
private lemma noncommProd_eq_one_of_eq_one {M ι : Type*} [Monoid M] {s : Finset ι}
    {f : ι → M} {hf : (s : Set ι).Pairwise (Function.onFun Commute f)} (h1 : ∀ i ∈ s, f i = 1) :
    s.noncommProd f hf = 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, h1 a (Finset.mem_insert_self a s), one_mul]
    exact ih (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
@[simp, grind =] theorem weylPairMonomial_zero {A : Type*} [Semiring A] {σ : Type*} [Fintype σ]
    {uX uD : σ → A} (h : IsWeylPair uX uD) :
    weylPairMonomial h 0 = 1 := by
  rw [weylPairMonomial_def]; simp only [Pi.zero_apply, pow_zero]
  rw [noncommProd_eq_one_of_eq_one (fun _ _ ↦ rfl), one_mul]
@[simp, grind =] theorem map_weylPairMonomial {A B : Type*} [Semiring A] [Semiring B] {σ : Type*}
    [Fintype σ] (f : A →+* B) {uX uD : σ → A} (h : IsWeylPair uX uD) (e : (σ ⊕ σ) → ℕ) :
    f (weylPairMonomial h e) = weylPairMonomial (h.map f) e := by
  rw [weylPairMonomial_def, weylPairMonomial_def, map_mul]
  congr 1 <;> exact (Finset.map_noncommProd _ _ _ f).trans
    (Finset.noncommProd_congr rfl (fun i _ ↦ map_pow f _ _) _)
private lemma noncommProd_support_eq_univ {M σ : Type*} [Monoid M] [Fintype σ]
    {g : σ → M} (hg : ∀ i j : σ, Commute (g i) (g j)) (α : σ →₀ ℕ) :
    α.support.noncommProd (fun i ↦ g i ^ α i) (fun i _ j _ _ ↦ (hg i j).pow_pow _ _) =
      Finset.univ.noncommProd (fun i ↦ g i ^ α i) (fun i _ j _ _ ↦ (hg i j).pow_pow _ _) := by
  classical
  have h1 : (Finset.univ \ α.support).noncommProd (fun i ↦ g i ^ α i)
      (fun i _ j _ _ ↦ (hg i j).pow_pow _ _) = 1 :=
    noncommProd_eq_one_of_eq_one fun i hi ↦ by
      rw [Finset.mem_sdiff, Finsupp.notMem_support_iff] at hi; rw [hi.2, pow_zero]
  have hunion := Finset.noncommProd_union_of_disjoint
    (s := α.support) (t := Finset.univ \ α.support) disjoint_sdiff_self_right
    (fun i ↦ g i ^ α i) (fun i _ j _ _ ↦ (hg i j).pow_pow _ _)
  rw [h1, mul_one] at hunion
  exact hunion.symm.trans (Finset.noncommProd_congr
    (Finset.union_sdiff_of_subset (Finset.subset_univ _)) (fun _ _ ↦ rfl) _)
private lemma weylPairMonomial_X_D_eq {R σ : Type*} [CommSemiring R] [Fintype σ]
    (e : (σ ⊕ σ) → ℕ) :
    weylPairMonomial (isWeylPair_X_D R σ) e =
      XMonomial R (Finsupp.equivFunOnFinite.symm (fun i ↦ e (Sum.inl i))) *
        DMonomial R (Finsupp.equivFunOnFinite.symm (fun i ↦ e (Sum.inr i))) := by
  rw [weylPairMonomial_def, XMonomial_def, DMonomial_def,
    noncommProd_support_eq_univ (fun i j ↦ commute_X i j),
    noncommProd_support_eq_univ (fun i j ↦ commute_D i j)]; rfl
/-- The `Z`-linear adjoint operator `ad(uD i)` on `Sum.inl i` and `ad(-uX i)` on `Sum.inr i`
associated to a Weyl pair `(uX, uD)` in an `R`-algebra `A`. -/
private noncomputable def weylPairAdOp {R A σ : Type*} [CommRing R] [Ring A] [Algebra R A]
    {uX uD : σ → A} (s : σ ⊕ σ) : Module.End (Subalgebra.center R A) A where
  toFun a := Sum.elim uD (fun i ↦ -uX i) s * a - a * Sum.elim uD (fun i ↦ -uX i) s
  map_add' _ _ := by noncomm_ring
  map_smul' z a := by
    simp only [RingHom.id_apply, Subalgebra.smul_def, smul_eq_mul]
    have hz := Subalgebra.mem_center_iff.mp z.2 (Sum.elim uD (fun i ↦ -uX i) s)
    rw [← mul_assoc, hz, mul_assoc, mul_assoc, ← mul_sub]
private lemma lie_pow_of_lie_eq_one {A : Type*} [Ring A] {d x : A} (h : d * x - x * d = 1) :
    ∀ n : ℕ, d * x ^ n - x ^ n * d = n • x ^ (n - 1)
  | 0 => by simp
  | n + 1 => by
    have ih := lie_pow_of_lie_eq_one h n
    have hstep : d * (x * x ^ n) - (x * x ^ n) * d =
        (d * x - x * d) * x ^ n + x * (d * x ^ n - x ^ n * d) := by noncomm_ring
    rw [pow_succ', hstep, h, one_mul, ih, Nat.add_sub_cancel]
    cases n with
    | zero => simp
    | succ m => rw [Nat.add_sub_cancel, mul_smul_comm, ← pow_succ', add_comm, ← succ_nsmul]
private lemma noncommProd_erase_split {M σ : Type*} [Monoid M] [DecidableEq σ]
    (t : Finset σ) (u : σ → M) (hu : ∀ i j, Commute (u i) (u j)) (f : σ → ℕ)
    {i : σ} (hi : i ∈ t) :
    t.noncommProd (fun j ↦ u j ^ f j) (fun a _ b _ _ ↦ (hu a b).pow_pow _ _) =
      u i ^ f i * (t.erase i).noncommProd (fun j ↦ u j ^ f j)
        (fun a _ b _ _ ↦ (hu a b).pow_pow _ _) :=
  (Finset.noncommProd_congr (Finset.insert_erase hi).symm (fun _ _ ↦ rfl) _).trans
    (Finset.noncommProd_insert_of_notMem _ _ _ _ (Finset.notMem_erase i t))
private lemma noncommProd_univ_split {M σ : Type*} [Monoid M] [Fintype σ] [DecidableEq σ]
    (u : σ → M) (hu : ∀ i j, Commute (u i) (u j)) (f : σ → ℕ) (i : σ) :
    Finset.univ.noncommProd (fun j ↦ u j ^ f j) (fun a _ b _ _ ↦ (hu a b).pow_pow _ _) =
      u i ^ f i * (Finset.univ.erase i).noncommProd (fun j ↦ u j ^ f j)
        (fun a _ b _ _ ↦ (hu a b).pow_pow _ _) :=
  noncommProd_erase_split Finset.univ u hu f (Finset.mem_univ i)
private lemma weylPairAdOp_weylPairMonomial {R A σ : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Fintype σ] [DecidableEq σ] {uX uD : σ → A} (h : IsWeylPair uX uD)
    (s : σ ⊕ σ) (e : (σ ⊕ σ) → ℕ) :
    weylPairAdOp (R := R) (uX := uX) (uD := uD) s (weylPairMonomial h e) =
      e s • weylPairMonomial h (Function.update e s (e s - 1)) := by
  have hce : ∀ (w : A) (u : σ → A) (hu : ∀ i j, Commute (u i) (u j)) (f : σ → ℕ) (t : Finset σ),
      (∀ j ∈ t, Commute w (u j)) →
      Commute w (t.noncommProd (fun j ↦ u j ^ f j) (fun a _ b _ _ ↦ (hu a b).pow_pow _ _)) :=
    fun _ _ _ _ _ hw ↦ Finset.noncommProd_commute _ _ _ _ fun j hj ↦ (hw j hj).pow_right _
  rcases s with i | i
  · change uD i * weylPairMonomial h e - weylPairMonomial h e * uD i = _
    let e' := Function.update e (Sum.inl i) (e (Sum.inl i) - 1)
    let P := (Finset.univ.erase i).noncommProd (fun j ↦ uX j ^ e (Sum.inl j))
      (fun a _ b _ _ ↦ (h.commute_x a b).pow_pow _ _)
    let Q := Finset.univ.noncommProd (fun j ↦ uD j ^ e (Sum.inr j))
      (fun a _ b _ _ ↦ (h.commute_d a b).pow_pow _ _)
    have hL : weylPairMonomial h e = uX i ^ e (Sum.inl i) * P * Q := by
      rw [weylPairMonomial_def, noncommProd_univ_split uX h.commute_x (fun j ↦ e (Sum.inl j)) i]
    have hP : (Finset.univ.erase i).noncommProd (fun j ↦ uX j ^ e' (Sum.inl j))
          (fun a _ b _ _ ↦ (h.commute_x a b).pow_pow _ _) = P :=
      Finset.noncommProd_congr rfl (fun j hj ↦ by
        dsimp only [e']; rw [Function.update_of_ne (by simp [Finset.ne_of_mem_erase hj])]) _
    have hQ : Finset.univ.noncommProd (fun j ↦ uD j ^ e' (Sum.inr j))
          (fun a _ b _ _ ↦ (h.commute_d a b).pow_pow _ _) = Q :=
      Finset.noncommProd_congr rfl
        (fun j _ ↦ by dsimp only [e']; rw [Function.update_of_ne (by simp)]) _
    have hR : weylPairMonomial h e' = uX i ^ (e (Sum.inl i) - 1) * P * Q := by
      rw [weylPairMonomial_def, noncommProd_univ_split uX h.commute_x (fun j ↦ e' (Sum.inl j)) i,
        show e' (Sum.inl i) = e (Sum.inl i) - 1 from Function.update_self .., hP, hQ]
    have hD_c := hce (uD i) uD h.commute_d (fun j ↦ e (Sum.inr j)) Finset.univ
      fun j _ ↦ h.commute_d i j
    have hX_r := hce (uD i) uX h.commute_x (fun j ↦ e (Sum.inl j)) (Finset.univ.erase i)
      fun j hj ↦ h.2.2.1 (Finset.ne_of_mem_erase hj).symm
    have hpow := lie_pow_of_lie_eq_one
      (show uD i * uX i - uX i * uD i = 1 by rw [h.d_mul_x_self i, add_sub_cancel_left])
      (e (Sum.inl i))
    have h1 : uX i ^ e (Sum.inl i) * P * Q * uD i = uX i ^ e (Sum.inl i) * uD i * P * Q := by
      rw [mul_assoc (uX i ^ _ * P) Q, ← hD_c.eq, ← mul_assoc (uX i ^ _ * P),
        mul_assoc (uX i ^ _) P (uD i), ← hX_r.eq, ← mul_assoc (uX i ^ _)]
    rw [hL, show Function.update e (Sum.inl i) (e (Sum.inl i) - 1) = e' from rfl, hR, h1]
    calc uD i * (uX i ^ e (Sum.inl i) * P * Q) - uX i ^ e (Sum.inl i) * uD i * P * Q
        = (uD i * uX i ^ e (Sum.inl i) - uX i ^ e (Sum.inl i) * uD i) * P * Q := by noncomm_ring
      _ = e (Sum.inl i) • (uX i ^ (e (Sum.inl i) - 1) * P * Q) := by
            rw [hpow, smul_mul_assoc, smul_mul_assoc]
  · change (-uX i) * weylPairMonomial h e - weylPairMonomial h e * (-uX i) = _
    let e' := Function.update e (Sum.inr i) (e (Sum.inr i) - 1)
    let P := Finset.univ.noncommProd (fun j ↦ uX j ^ e (Sum.inl j))
      (fun a _ b _ _ ↦ (h.commute_x a b).pow_pow _ _)
    let Q := (Finset.univ.erase i).noncommProd (fun j ↦ uD j ^ e (Sum.inr j))
      (fun a _ b _ _ ↦ (h.commute_d a b).pow_pow _ _)
    have hL : weylPairMonomial h e = P * (uD i ^ e (Sum.inr i) * Q) := by
      rw [weylPairMonomial_def, noncommProd_univ_split uD h.commute_d (fun j ↦ e (Sum.inr j)) i]
    have hP : Finset.univ.noncommProd (fun j ↦ uX j ^ e' (Sum.inl j))
          (fun a _ b _ _ ↦ (h.commute_x a b).pow_pow _ _) = P :=
      Finset.noncommProd_congr rfl
        (fun j _ ↦ by dsimp only [e']; rw [Function.update_of_ne (by simp)]) _
    have hQ : (Finset.univ.erase i).noncommProd (fun j ↦ uD j ^ e' (Sum.inr j))
          (fun a _ b _ _ ↦ (h.commute_d a b).pow_pow _ _) = Q :=
      Finset.noncommProd_congr rfl (fun j hj ↦ by
        dsimp only [e']; rw [Function.update_of_ne (by simp [Finset.ne_of_mem_erase hj])]) _
    have hR : weylPairMonomial h e' = P * (uD i ^ (e (Sum.inr i) - 1) * Q) := by
      rw [weylPairMonomial_def, noncommProd_univ_split uD h.commute_d (fun j ↦ e' (Sum.inr j)) i,
        show e' (Sum.inr i) = e (Sum.inr i) - 1 from Function.update_self .., hP, hQ]
    have hX_c := hce (-uX i) uX h.commute_x (fun j ↦ e (Sum.inl j)) Finset.univ
      fun j _ ↦ (h.commute_x i j).neg_left
    have hD_r := hce (-uX i) uD h.commute_d (fun j ↦ e (Sum.inr j)) (Finset.univ.erase i)
      fun j hj ↦ (Commute.symm (h.2.2.1 (Finset.ne_of_mem_erase hj))).neg_left
    have hpow := lie_pow_of_lie_eq_one (show (-uX i) * uD i - uD i * (-uX i) = 1 by
      calc (-uX i) * uD i - uD i * (-uX i) = uD i * uX i - uX i * uD i := by noncomm_ring
        _ = 1 := by rw [h.d_mul_x_self i, add_sub_cancel_left]) (e (Sum.inr i))
    have h1 : (-uX i) * (P * (uD i ^ e (Sum.inr i) * Q)) =
        P * ((-uX i) * uD i ^ e (Sum.inr i) * Q) := by
      rw [← mul_assoc (-uX i) P, hX_c.eq, mul_assoc P (-uX i), mul_assoc (-uX i)]
    have h2 : P * (uD i ^ e (Sum.inr i) * Q) * (-uX i) =
        P * (uD i ^ e (Sum.inr i) * (-uX i) * Q) := by
      rw [mul_assoc P, mul_assoc (uD i ^ _), ← hD_r.eq, ← mul_assoc (uD i ^ _)]
    rw [hL, show Function.update e (Sum.inr i) (e (Sum.inr i) - 1) = e' from rfl, hR, h1, h2]
    calc P * ((-uX i) * uD i ^ e (Sum.inr i) * Q) - P * (uD i ^ e (Sum.inr i) * (-uX i) * Q)
        = P * (((-uX i) * uD i ^ e (Sum.inr i) - uD i ^ e (Sum.inr i) * (-uX i)) * Q) := by
            noncomm_ring
      _ = e (Sum.inr i) • (P * (uD i ^ (e (Sum.inr i) - 1) * Q)) := by
            rw [hpow, smul_mul_assoc, mul_smul_comm]
private lemma natCast_center_isUnit {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {p : ℕ} [Fact p.Prime] [CharP R p] {m : ℕ} (hm0 : 0 < m) (hmp : m < p) :
    IsUnit (m : Subalgebra.center R A) := by
  let Z := Subalgebra.center R A
  have hcop : Nat.Coprime m p := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    fun h ↦ absurd (Nat.le_of_dvd hm0 h) (not_le_of_gt hmp)).symm
  have hbez := Nat.gcd_eq_gcd_ab m p; rw [hcop.gcd_eq_one] at hbez
  have hp0 : (p : Z) = 0 := by
    rw [← map_natCast (algebraMap R Z), CharP.cast_eq_zero R p, map_zero]
  have hc := congrArg (Int.castRingHom Z) hbez.symm
  rw [map_add, map_mul, map_mul, map_natCast, map_natCast, map_natCast,
    Nat.cast_one, hp0, zero_mul, add_zero] at hc
  exact isUnit_iff_exists_inv.mpr ⟨(Int.castRingHom Z) (Nat.gcdA m p), hc⟩
private noncomputable def shiftDerivCoeff {σ Z : Type*} [Ring Z] {p : ℕ} [DecidableEq σ]
    (s : σ ⊕ σ) (c : ((σ ⊕ σ) → Fin p) → Z) (f : (σ ⊕ σ) → Fin p) : Z :=
  if hf : (f s : ℕ) + 1 < p then
    (((f s : ℕ) + 1 : ℕ) : Z) * c (Function.update f s ⟨(f s : ℕ) + 1, hf⟩) else 0
private lemma finUpdate_pred_succ {ι : Type*} [DecidableEq ι] {p : ℕ} (g : ι → Fin p) (s : ι)
    (hgs : (g s : ℕ) ≠ 0)
    (hlt : ((Function.update g s ⟨(g s : ℕ) - 1,
      lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hgs) one_pos) (g s).isLt⟩ s : Fin p) : ℕ) + 1 < p) :
    Function.update (Function.update g s ⟨(g s : ℕ) - 1,
      lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hgs) one_pos) (g s).isLt⟩) s ⟨_, hlt⟩ = g := by
  funext t; rcases eq_or_ne t s with rfl | hts
  · apply Fin.ext; simp only [Function.update_self]; omega
  · simp [Function.update_of_ne hts]
private lemma weylPairAdOp_sum_monomial {R A σ : Type*} [CommRing R] [Ring A] [Algebra R A]
    {p : ℕ} [Fintype σ] [DecidableEq σ] {uX uD : σ → A} (h : IsWeylPair uX uD) (s : σ ⊕ σ)
    (c : ((σ ⊕ σ) → Fin p) → Subalgebra.center R A) :
    weylPairAdOp (R := R) (uX := uX) (uD := uD) s
        (∑ e : (σ ⊕ σ) → Fin p, c e • weylPairMonomial h (fun t ↦ (e t : ℕ))) =
      ∑ f : (σ ⊕ σ) → Fin p, shiftDerivCoeff s c f • weylPairMonomial h (fun t ↦ (f t : ℕ)) := by
  let Z := Subalgebra.center R A; let b := fun e : (σ ⊕ σ) → Fin p ↦ weylPairMonomial h (e ·)
  rw [map_sum]
  have hlhs : ∑ g : (σ ⊕ σ) → Fin p, weylPairAdOp (R := R) (uX := uX) (uD := uD) s (c g • b g) =
      ∑ g : (σ ⊕ σ) → Fin p, if hg : (g s : ℕ) = 0 then 0
        else (((g s : ℕ) : Z) * c g) • b (Function.update g s ⟨(g s : ℕ) - 1,
          lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hg) one_pos) (g s).isLt⟩) :=
    Finset.sum_congr rfl fun g _ ↦ by
      rw [map_smul, weylPairAdOp_weylPairMonomial h s (fun t ↦ (g t : ℕ))]; split_ifs with hg
      · simp [hg]
      · rw [← Nat.cast_smul_eq_nsmul Z, smul_smul, mul_comm]; congr 2
        exact funext fun t ↦ by rcases eq_or_ne t s with rfl | hts <;> simp [*]
  rw [hlhs]; symm
  refine Finset.sum_bij_ne_zero
    (fun f _ hf ↦ Function.update f s ⟨(f s : ℕ) + 1, by
      by_contra hge; exact hf (by simp [shiftDerivCoeff, hge])⟩) (fun _ _ _ ↦ Finset.mem_univ _)
    (fun f₁ _ _ f₂ _ _ heq ↦ funext fun t ↦ by
      rcases eq_or_ne t s with rfl | hts
      · have hs := congrArg (fun g : (σ ⊕ σ) → Fin p ↦ (g t : ℕ)) heq
        simp only [Function.update_self] at hs; exact Fin.ext (Nat.succ.inj hs)
      · simpa [Function.update_of_ne hts] using congrArg (· t) heq)
    (fun g _ hg ↦ by
      have hgs : (g s : ℕ) ≠ 0 := fun h0 ↦ hg (by simp [h0])
      let f := Function.update g s ⟨(g s : ℕ) - 1,
        lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hgs) one_pos) (g s).isLt⟩
      have hflt : (f s : ℕ) + 1 < p := by
        have := (g s).isLt; simp only [f, Function.update_self]; omega
      have hupd : Function.update f s ⟨(f s : ℕ) + 1, hflt⟩ = g := finUpdate_pred_succ g s hgs hflt
      refine ⟨f, Finset.mem_univ _, fun hf0 ↦ hg ?_, hupd⟩
      have hfs : (f s : ℕ) + 1 = (g s : ℕ) := by simp only [f, Function.update_self]; omega
      have hval : shiftDerivCoeff s c f • b f = 0 := hf0
      rw [shiftDerivCoeff] at hval; split_ifs at hval
      rw [hupd, hfs] at hval; simpa only [hgs, ↓reduceDIte] using hval)
    (fun f _ hf ↦ by
      have hflt : (f s : ℕ) + 1 < p := by by_contra hge; exact hf (by simp [shiftDerivCoeff, hge])
      simp only [shiftDerivCoeff, hflt, ↓reduceDIte, Function.update_self, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, Nat.add_sub_cancel]; congr 2
      exact funext fun t ↦ by rcases eq_or_ne t s with rfl | hts <;> simp [*])
private lemma sum_deg_update_succ {σ : Type*} {p : ℕ} [Fintype σ] [DecidableEq σ]
    (f : (σ ⊕ σ) → Fin p) (s : σ ⊕ σ) (hlt : (f s : ℕ) + 1 < p) :
    (∑ t : σ ⊕ σ, ((Function.update f s ⟨(f s : ℕ) + 1, hlt⟩ t : Fin p) : ℕ)) =
      (∑ t : σ ⊕ σ, (f t : ℕ)) + 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ s), Function.update_self,
    Finset.sum_congr rfl fun t ht ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]]
  change (f s : ℕ) + 1 + _ = (f s : ℕ) + _ + 1; omega
private lemma deg_pos_of_ne_zero {σ : Type*} {p : ℕ} [Fintype σ] [NeZero p]
    {e : (σ ⊕ σ) → Fin p} (he : e ≠ 0) : 0 < ∑ s : σ ⊕ σ, (e s : ℕ) :=
  let ⟨s, hs⟩ := Function.ne_iff.mp he; lt_of_lt_of_le (Nat.pos_of_ne_zero fun h0 ↦ hs (Fin.ext h0))
    (Finset.single_le_sum (f := fun t : σ ⊕ σ ↦ (e t : ℕ)) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ s))
private lemma shiftDerivCoeff_deg_zero {σ Z : Type*} [Ring Z] {p : ℕ} [Fintype σ] [DecidableEq σ]
    {d : ℕ} {c : ((σ ⊕ σ) → Fin p) → Z} (s : σ ⊕ σ)
    (hdeg : ∀ e, d + 1 < ∑ t : σ ⊕ σ, (e t : ℕ) → c e = 0)
    (f : (σ ⊕ σ) → Fin p) (hf : d < ∑ t : σ ⊕ σ, (f t : ℕ)) : shiftDerivCoeff s c f = 0 := by
  rw [shiftDerivCoeff]; split_ifs with hlt
  · rw [hdeg _ (by rw [sum_deg_update_succ]; omega), mul_zero]
  · rfl
private lemma shiftDerivCoeff_pred {σ Z : Type*} [Ring Z] {p : ℕ} [DecidableEq σ]
    (c : ((σ ⊕ σ) → Fin p) → Z) (e : (σ ⊕ σ) → Fin p) (s : σ ⊕ σ) (hs0 : (e s : ℕ) ≠ 0) :
    shiftDerivCoeff s c (Function.update e s ⟨(e s : ℕ) - 1,
        lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hs0) one_pos) (e s).isLt⟩) =
      ((e s : ℕ) : Z) * c e := by
  let e' := Function.update e s ⟨(e s : ℕ) - 1,
    lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hs0) one_pos) (e s).isLt⟩
  have hlt : (e' s : ℕ) + 1 < p := by
    have := (e s).isLt; simp only [e', Function.update_self]; omega
  have hupd : Function.update e' s ⟨(e' s : ℕ) + 1, hlt⟩ = e := finUpdate_pred_succ e s hs0 hlt
  have heq : (e' s : ℕ) + 1 = (e s : ℕ) := by simp only [e', Function.update_self]; omega
  change shiftDerivCoeff s c e' = _; rw [shiftDerivCoeff]; split_ifs; rw [hupd, heq]
/-- Linear independence over `Subalgebra.center R A` of the restricted monomials
`weylPairMonomial h e` for any Weyl pair `(uX, uD)` in an `R`-algebra `A` in prime characteristic
`p`. -/
theorem weylPairMonomial_linearIndependent_center {R A σ : Type*} [CommRing R] [Ring A]
    [Algebra R A] [Fintype σ] {p : ℕ} [Fact p.Prime] [CharP R p]
    {uX uD : σ → A} (h : IsWeylPair uX uD) :
    LinearIndependent (Subalgebra.center R A)
      (fun e : (σ ⊕ σ) → Fin p ↦ weylPairMonomial h (fun s ↦ (e s : ℕ))) := by
  classical
  let Z := Subalgebra.center R A; let b := fun e : (σ ⊕ σ) → Fin p ↦ weylPairMonomial h (e ·)
  have hb0 : b 0 = 1 := weylPairMonomial_zero h; rw [Fintype.linearIndependent_iff]
  have hind : ∀ d : ℕ, ∀ c : ((σ ⊕ σ) → Fin p) → Z,
      (∀ e, d < ∑ t : σ ⊕ σ, (e t : ℕ) → c e = 0) → (∑ e, c e • b e = 0) → ∀ e, c e = 0 := by
    intro d; induction d with
    | zero =>
      intro c hdeg hsum e; by_cases he : e = 0
      · subst he
        rw [Finset.sum_eq_single 0 (fun e' _ he' ↦ by rw [hdeg e' (deg_pos_of_ne_zero he'),
          zero_smul]) (fun h0 ↦ absurd (Finset.mem_univ 0) h0), hb0] at hsum
        have h1 : (c 0 : A) * 1 = 0 := hsum; exact Subtype.ext (mul_one (c 0 : A) ▸ h1)
      · exact hdeg e (deg_pos_of_ne_zero he)
    | succ d ih =>
      intro c hdeg hsum e₀
      have htop : ∀ e, (∑ t : σ ⊕ σ, (e t : ℕ)) = d + 1 → c e = 0 := fun e he_deg ↦ by
        obtain ⟨s, hs0⟩ : ∃ s, (e s : ℕ) ≠ 0 := by by_contra! hall; simp [hall] at he_deg
        have hc'_sum : ∑ f : (σ ⊕ σ) → Fin p, shiftDerivCoeff s c f • b f = 0 := by
          rw [← weylPairAdOp_sum_monomial (R := R) h s c, hsum, map_zero]
        have hzero := ih (shiftDerivCoeff s c) (shiftDerivCoeff_deg_zero s hdeg) hc'_sum
          (Function.update e s ⟨(e s : ℕ) - 1,
            lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hs0) one_pos) (e s).isLt⟩)
        rw [shiftDerivCoeff_pred c e s hs0] at hzero
        exact (natCast_center_isUnit (R := R) (A := A) (p := p) (Nat.pos_of_ne_zero hs0)
          (e s).isLt).mul_right_eq_zero.mp hzero
      exact ih c (fun e he ↦ (lt_or_eq_of_le (Nat.succ_le_of_lt he)).elim
        (hdeg e) (fun heq ↦ htop e heq.symm)) hsum e₀
  exact fun c hc e ↦ hind (Fintype.card (σ ⊕ σ) * p) c (fun f hf ↦ absurd hf (not_lt.mpr
    ((Finset.sum_le_sum fun t _ ↦ le_of_lt (f t).isLt).trans (by simp)))) hc e
/-- Linear independence over the center `Z` of the restricted monomials `weylPairMonomial h e`
for any Weyl pair `(uX, uD)` in `WeylAlgebra R σ` in prime characteristic `p`. -/
theorem weylPairMonomial_linearIndependent {R σ : Type*} [CommRing R] [Fintype σ]
    {p : ℕ} [Fact p.Prime] [CharP R p] {uX uD : σ → WeylAlgebra R σ} (h : IsWeylPair uX uD) :
    LinearIndependent (Subalgebra.center R (WeylAlgebra R σ))
      (fun e : (σ ⊕ σ) → Fin p ↦ weylPairMonomial h (fun s ↦ (e s : ℕ))) :=
  weylPairMonomial_linearIndependent_center (R := R) h
variable {R σ : Type*} [CommRing R] [Fintype σ]
private noncomputable def pbwJoinMod (p : ℕ)
    (γ : (σ ⊕ σ) →₀ ℕ) (e : (σ ⊕ σ) → Fin p) : (σ →₀ ℕ) × (σ →₀ ℕ) :=
  (p • γ.comapDomain Sum.inl Sum.inl_injective.injOn +
      Finsupp.equivFunOnFinite.symm (fun i ↦ (e (Sum.inl i) : ℕ)),
    p • γ.comapDomain Sum.inr Sum.inr_injective.injOn +
      Finsupp.equivFunOnFinite.symm (fun i ↦ (e (Sum.inr i) : ℕ)))
private lemma coe_center_monomial_mul_weylPair
    (p : ℕ) [Fact p.Prime] [CharP R p] (γ : (σ ⊕ σ) →₀ ℕ) (r : R) (e : (σ ⊕ σ) → Fin p) :
    (centerMvPolyAlgEquiv R σ p (MvPolynomial.monomial γ r) : WeylAlgebra R σ) *
        weylPairMonomial (isWeylPair_X_D R σ) (fun s ↦ (e s : ℕ)) =
      r • universalPbwBasis R σ (pbwJoinMod p γ e) := by
  rw [centerMvPolyAlgEquiv_apply, coe_centerMvPolyAlgHom_monomial, smul_mul_assoc]; congr 1
  simp only [weylPairMonomial_X_D_eq, universalPbwBasis_apply, pbwJoinMod, XMonomial_add,
    DMonomial_add, mul_assoc]
  have hcomm := (Subalgebra.mem_center_iff.mp (DMonomial_smul_mem_center (R := R) p
    (γ.comapDomain Sum.inr Sum.inr_injective.injOn))
    (XMonomial R (Finsupp.equivFunOnFinite.symm fun i ↦ (e (Sum.inl i) : ℕ)))).symm
  rw [← mul_assoc (DMonomial R _), hcomm, mul_assoc]
/-- Linear independence of the restricted PBW monomials over the center of `WeylAlgebra R σ`. -/
theorem restrictedCenterBasis_linearIndependent (p : ℕ) [Fact p.Prime] [CharP R p] :
    LinearIndependent (Subalgebra.center R (WeylAlgebra R σ))
      (fun e : (σ ⊕ σ) → Fin p ↦ weylPairMonomial (isWeylPair_X_D R σ) (fun s ↦ (e s : ℕ))) :=
  weylPairMonomial_linearIndependent (isWeylPair_X_D R σ)
/-- The restricted PBW monomials span `WeylAlgebra R σ` over its center. -/
theorem span_restrictedCenterBasis (p : ℕ) [Fact p.Prime] [CharP R p] :
    ⊤ ≤ Submodule.span (Subalgebra.center R (WeylAlgebra R σ))
      (Set.range fun e : (σ ⊕ σ) → Fin p ↦
        weylPairMonomial (isWeylPair_X_D R σ) (fun s ↦ (e s : ℕ))) := by
  classical
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos; intro w _
  have hpbw : w ∈ Submodule.span R (Set.range (universalPbwBasis R σ)) := by
    rw [(universalPbwBasis R σ).span_eq]; trivial
  refine Submodule.span_induction ?_ (zero_mem _) (fun _ _ _ _ ↦ add_mem) (fun r x _ hx ↦ ?_) hpbw
  · rintro _ ⟨⟨α, β⟩, rfl⟩
    let γ : (σ ⊕ σ) →₀ ℕ := (α.mapRange (· / p) (Nat.zero_div p)).mapDomain Sum.inl +
      (β.mapRange (· / p) (Nat.zero_div p)).mapDomain Sum.inr
    let e : (σ ⊕ σ) → Fin p := Sum.elim (fun i ↦ ⟨α i % p, Nat.mod_lt _ hp_pos⟩)
      (fun i ↦ ⟨β i % p, Nat.mod_lt _ hp_pos⟩)
    have hjoin : pbwJoinMod p γ e = (α, β) := by
      ext i <;> simp only [pbwJoinMod, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, γ, e, Finsupp.equivFunOnFinite, Equiv.coe_fn_symm_mk]
      · rw [comapDomain_joinSum_inl]; simp [Nat.div_add_mod]
      · rw [comapDomain_joinSum_inr]; simp [Nat.div_add_mod]
    have hmem := coe_center_monomial_mul_weylPair (R := R) p γ 1 e
    rw [hjoin, one_smul] at hmem; rw [← hmem]
    exact Submodule.smul_mem _ (centerMvPolyAlgEquiv R σ p (MvPolynomial.monomial γ 1))
      (Submodule.subset_span ⟨e, rfl⟩)
  · rw [← IsScalarTower.algebraMap_smul (Subalgebra.center R (WeylAlgebra R σ)) r x]
    exact Submodule.smul_mem _ (algebraMap R _ r) hx
variable (R σ) in
/-- **Restricted PBW basis over the center**: over a commutative ring `R` of prime characteristic
`p` and finite index type `σ`, the monomials `weylPairMonomial (isWeylPair_X_D R σ) e` with
exponents `e : (σ ⊕ σ) → Fin p` form a `Subalgebra.center R (WeylAlgebra R σ)`-basis of
`WeylAlgebra R σ`. -/
noncomputable def restrictedCenterBasis (p : ℕ) [Fact p.Prime] [CharP R p] :
    Module.Basis ((σ ⊕ σ) → Fin p) (Subalgebra.center R (WeylAlgebra R σ)) (WeylAlgebra R σ) :=
  Module.Basis.mk (restrictedCenterBasis_linearIndependent p) (span_restrictedCenterBasis p)
variable (R σ) in
/-- Definitional equality for `WeylAlgebra.restrictedCenterBasis`. -/
theorem restrictedCenterBasis_def (p : ℕ) [Fact p.Prime] [CharP R p] :
    restrictedCenterBasis R σ p = Module.Basis.mk
      (restrictedCenterBasis_linearIndependent p) (span_restrictedCenterBasis p) := rfl
@[simp, grind =] theorem restrictedCenterBasis_apply (p : ℕ) [Fact p.Prime] [CharP R p]
    (e : (σ ⊕ σ) → Fin p) : restrictedCenterBasis R σ p e =
      weylPairMonomial (isWeylPair_X_D R σ) (fun s ↦ (e s : ℕ)) := by
  simp [restrictedCenterBasis_def]
@[grind =] theorem restrictedCenterBasis_zero (p : ℕ) [Fact p.Prime] [CharP R p] :
    restrictedCenterBasis R σ p 0 = 1 := by
  have h0 : (fun s : σ ⊕ σ ↦ ((0 : (σ ⊕ σ) → Fin p) s : ℕ)) = 0 := funext fun _ ↦ rfl
  rw [restrictedCenterBasis_apply, h0, weylPairMonomial_zero]
variable (R σ) in
/-- Over a nontrivial commutative ring `R` of prime characteristic `p` and finite index type `σ`,
`WeylAlgebra R σ` is free of rank `p ^ (2 * Fintype.card σ)` over its center. -/
theorem finrank_center_weylAlgebra [Nontrivial R] (p : ℕ) [Fact p.Prime] [CharP R p] :
    Module.finrank (Subalgebra.center R (WeylAlgebra R σ)) (WeylAlgebra R σ) =
      p ^ (2 * Fintype.card σ) := by
  classical rw [Module.finrank_eq_card_basis (restrictedCenterBasis R σ p)]
  simp [Fintype.card_sum, two_mul, pow_add]
end RestrictedBasis

/-! ### 3. General Heisenberg–Weyl `Z`-basis theorem, Tsuchimoto isomorphism, and stability -/

section TsuchimotoBasis
section SymplecticDual
/-- Symplectic dual family `symplecticDualOf u : σ ⊕ σ → A` sending `Sum.inl i ↦ -u (Sum.inr i)`
and `Sum.inr i ↦ u (Sum.inl i)`. -/
def symplecticDualOf {A σ : Type*} [Ring A] (u : σ ⊕ σ → A) : σ ⊕ σ → A :=
  Sum.elim (fun i ↦ -u (Sum.inr i)) (fun i ↦ u (Sum.inl i))
/-- Definitional equality for `WeylAlgebra.symplecticDualOf`. -/
theorem symplecticDualOf_def {A σ : Type*} [Ring A] (u : σ ⊕ σ → A) :
    symplecticDualOf u = Sum.elim (fun i ↦ -u (Sum.inr i)) (fun i ↦ u (Sum.inl i)) := rfl
@[simp, grind =] theorem symplecticDualOf_inl {A σ : Type*} [Ring A] (u : σ ⊕ σ → A) (i : σ) :
    symplecticDualOf u (Sum.inl i) = -u (Sum.inr i) := rfl
@[simp, grind =] theorem symplecticDualOf_inr {A σ : Type*} [Ring A] (u : σ ⊕ σ → A) (i : σ) :
    symplecticDualOf u (Sum.inr i) = u (Sum.inl i) := rfl
/-- Kronecker delta commutator pairing `⁅φ (gen R i), symplecticDualOf (fun s ↦ φ (gen R s)) j⁆ =
if i = j then 1 else 0` for any `R`-algebra homomorphism `φ : WeylAlgebra R σ →ₐ[R] A`. -/
theorem lie_self_symplecticDualOf {R A σ : Type*} [CommRing R] [Ring A] [Algebra R A]
    [DecidableEq σ] (φ : WeylAlgebra R σ →ₐ[R] A) (i j : σ ⊕ σ) :
    ⁅φ (gen R i), symplecticDualOf (fun s ↦ φ (gen R s)) j⁆ = if i = j then 1 else 0 := by
  have hu : ∀ s t : σ ⊕ σ, ⁅φ (gen R s), φ (gen R t)⁆ = algebraMap R A (symplecticScalar R s t) :=
    fun s t ↦ by rw [Ring.lie_def, ← map_mul, ← map_mul, ← map_sub, ← Ring.lie_def, lie_gen_gen,
      AlgHom.commutes]
  have hneg : ∀ a b : A, ⁅a, -b⁆ = -⁅a, b⁆ := fun a b ↦ by simp only [Ring.lie_def]; noncomm_ring
  rcases i with l₁ | l₁ <;> rcases j with l₂ | l₂
  · rcases eq_or_ne l₁ l₂ with rfl | hne
    · rw [symplecticDualOf_inl, hneg, hu]; simp
    · rw [symplecticDualOf_inl, hneg, hu]; simp [hne, symplecticScalar_inl_inr_of_ne R hne]
  · rw [symplecticDualOf_inr, hu]; simp
  · rw [symplecticDualOf_inl, hneg, hu]; simp
  · rcases eq_or_ne l₁ l₂ with rfl | hne
    · rw [symplecticDualOf_inr, hu]; simp
    · rw [symplecticDualOf_inr, hu]; simp [hne, symplecticScalar_inr_inl_of_ne R hne]
/-- Symplectic dual Weyl pair `(-uD, uX)` associated to a Weyl pair `(uX, uD)`. -/
theorem isWeylPair_neg_swap {A σ : Type*} [Ring A] {uX uD : σ → A} (h : IsWeylPair uX uD) :
    IsWeylPair (fun i ↦ -uD i) uX :=
  ⟨fun i j ↦ (h.commute_d i j).neg_left.neg_right, fun i j ↦ h.commute_x i j,
   fun _ _ hij ↦ (Commute.symm (h.2.2.1 hij.symm)).neg_right, fun i ↦ by
     calc uX i * (-uD i) = -(uD i * uX i - 1) := by
            rw [h.d_mul_x_self i, add_sub_cancel_right]; noncomm_ring
       _ = (-uD i) * uX i + 1 := by noncomm_ring⟩
end SymplecticDual

section MonomialBasis
variable {R σ : Type*} [CommRing R]
private lemma weylPairMonomial_mul_mem_span [Fintype σ] [IsDomain R]
    (p : ℕ) [Fact p.Prime] [CharP R p] {uX uD : σ → WeylAlgebra R σ} (h : IsWeylPair uX uD)
    (w : WeylAlgebra R σ) : ∃ Δ : Subalgebra.center R (WeylAlgebra R σ), Δ ≠ 0 ∧
      Δ • w ∈ Submodule.span (Subalgebra.center R (WeylAlgebra R σ))
        (Set.range fun e : (σ ⊕ σ) → Fin p ↦ weylPairMonomial h (fun s ↦ (e s : ℕ))) := by
  classical
  let Z := Subalgebra.center R (WeylAlgebra R σ); let B := restrictedCenterBasis R σ p
  let m : ((σ ⊕ σ) → Fin p) → WeylAlgebra R σ := fun e ↦ weylPairMonomial h (fun s ↦ (e s : ℕ))
  let M : Matrix ((σ ⊕ σ) → Fin p) ((σ ⊕ σ) → Fin p) Z := Matrix.of fun i j ↦ B.repr (m j) i
  have hdet : M.det ≠ 0 := fun hdet0 ↦ by
    obtain ⟨v, hv0, hMv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := M)).mpr hdet0
    refine hv0 (funext (Fintype.linearIndependent_iff.mp
      (weylPairMonomial_linearIndependent (R := R) (p := p) h) v (B.repr.injective <| by
        ext i; rw [map_zero, Finsupp.zero_apply, map_sum, finset_sum_finsupp_apply]
        have hi := congrFun hMv i
        simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi
        rw [Finset.sum_congr rfl fun j _ ↦ by
          rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm], hi])))
  refine ⟨M.det, hdet, ?_⟩
  let x : ((σ ⊕ σ) → Fin p) → Z := fun i ↦ B.repr w i; let c := M.adjugate.mulVec x
  have hcomb : M.det • w = ∑ j : (σ ⊕ σ) → Fin p, c j • m j := B.repr.injective <|
    Finsupp.ext fun i ↦ by
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, map_sum, finset_sum_finsupp_apply]
      have hmul : (M * M.adjugate).mulVec x i = (M.det • (1 : Matrix _ _ Z)).mulVec x i := by
        rw [Matrix.mul_adjugate]
      rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
        smul_eq_mul] at hmul
      exact hmul.symm.trans (Finset.sum_congr rfl fun j _ ↦ by
        rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]; rfl)
  rw [hcomb]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
/-- **General Heisenberg–Weyl `Z`-basis theorem**: over an integral domain `R` of prime
characteristic `p` and finite index type `σ`, the restricted monomials `weylPairMonomial h e`
(`e : (σ ⊕ σ) → Fin p`) of *any* Weyl pair `(uX, uD)` in `WeylAlgebra R σ` span `WeylAlgebra R σ`
over its center `Z`. -/
theorem span_weylPairMonomial [Fintype σ] [IsDomain R] (p : ℕ) [Fact p.Prime] [CharP R p]
    {uX uD : σ → WeylAlgebra R σ} (h : IsWeylPair uX uD) :
    ⊤ ≤ Submodule.span (Subalgebra.center R (WeylAlgebra R σ))
      (Set.range fun e : (σ ⊕ σ) → Fin p ↦ weylPairMonomial h (fun s ↦ (e s : ℕ))) := by
  classical
  let Z := Subalgebra.center R (WeylAlgebra R σ)
  let b : ((σ ⊕ σ) → Fin p) → WeylAlgebra R σ := fun e ↦ weylPairMonomial h (fun s ↦ (e s : ℕ))
  have hb0 : b 0 = 1 := weylPairMonomial_zero h
  have hli := weylPairMonomial_linearIndependent (R := R) (p := p) h
  have hdiv_step : ∀ d : ℕ, ∀ (w : WeylAlgebra R σ) (Δ : Z), Δ ≠ 0 →
      ∀ c : ((σ ⊕ σ) → Fin p) → Z, (∀ e, d < ∑ t : σ ⊕ σ, (e t : ℕ) → c e = 0) →
      Δ • w = ∑ e, c e • b e → w ∈ Submodule.span Z (Set.range b) := by
    intro d; induction d with
    | zero =>
      intro w Δ hΔ c hdeg hcomb
      rw [Finset.sum_eq_single 0 (fun e _ he ↦ by rw [hdeg e (deg_pos_of_ne_zero he), zero_smul])
        (fun h0 ↦ absurd (Finset.mem_univ 0) h0), hb0] at hcomb
      have hcomm : w ∈ Subalgebra.center R (WeylAlgebra R σ) := by
        rw [Subalgebra.mem_center_iff]; intro a
        have hmul : (Δ : WeylAlgebra R σ) * (a * w - w * a) = 0 := by
          have hΔa := (Subalgebra.mem_center_iff.mp Δ.2 a).symm
          have hΔw : (Δ : WeylAlgebra R σ) * w = (c 0 : WeylAlgebra R σ) := by
            simpa [Subalgebra.smul_def] using hcomb
          rw [mul_sub, ← mul_assoc, hΔa, mul_assoc, ← mul_assoc (Δ : WeylAlgebra R σ) w a, hΔw,
            sub_eq_zero.mpr (Subalgebra.mem_center_iff.mp (c 0).2 a)]
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left fun h0 ↦ hΔ (Subtype.ext h0))
      have hw1 : w = (⟨w, hcomm⟩ : Z) • b 0 := by change w = w * b 0; rw [hb0, mul_one]
      rw [hw1]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    | succ d ih =>
      intro w Δ hΔ c hdeg hcomb
      have hdvd_top : ∀ e, (∑ t : σ ⊕ σ, (e t : ℕ)) = d + 1 → Δ ∣ c e := fun e he_deg ↦ by
        obtain ⟨s, hs0⟩ : ∃ s, (e s : ℕ) ≠ 0 := by by_contra! hall; simp [hall] at he_deg
        let e' : (σ ⊕ σ) → Fin p := Function.update e s ⟨(e s : ℕ) - 1,
          lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hs0) one_pos) (e s).isLt⟩
        have hderiv : Δ • weylPairAdOp (R := R) (uX := uX) (uD := uD) s w =
            ∑ f : (σ ⊕ σ) → Fin p, shiftDerivCoeff s c f • b f := by
          rw [← map_smul, hcomb, weylPairAdOp_sum_monomial (R := R) h s c]
        obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun Z).mp
          (ih _ Δ hΔ (shiftDerivCoeff s c) (shiftDerivCoeff_deg_zero s hdeg) hderiv)
        have hmatch : ∑ f, (Δ * q f) • b f = ∑ f, shiftDerivCoeff s c f • b f := by
          rw [← hderiv, ← hq, Finset.smul_sum]
          exact Finset.sum_congr rfl fun f _ ↦ by rw [smul_smul]
        have hcoeff := Fintype.linearIndependent_iff.mp hli
          (fun f ↦ Δ * q f - shiftDerivCoeff s c f)
          (by simpa [sub_smul, Finset.sum_sub_distrib, sub_eq_zero] using hmatch) e'
        rw [sub_eq_zero, shiftDerivCoeff_pred c e s hs0] at hcoeff
        obtain ⟨u, hu⟩ := natCast_center_isUnit (R := R) (A := WeylAlgebra R σ) (p := p)
          (Nat.pos_of_ne_zero hs0) (e s).isLt
        exact ⟨(↑u⁻¹ : Z) * q e', by
          calc c e = (↑u⁻¹ : Z) * ((u : Z) * c e) := by rw [← mul_assoc, Units.inv_mul, one_mul]
            _ = Δ * ((↑u⁻¹ : Z) * q e') := by rw [hu, ← hcoeff]; ring⟩
      choose q hq using hdvd_top
      let q' : ((σ ⊕ σ) → Fin p) → Z :=
        fun e ↦ if he : (∑ t : σ ⊕ σ, (e t : ℕ)) = d + 1 then q e he else 0
      have hcomb' : Δ • (w - ∑ e, q' e • b e) = ∑ e, (c e - Δ * q' e) • b e := by
        simp only [smul_sub, hcomb, Finset.smul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun e _ ↦ by rw [sub_smul, smul_smul]
      have hdeg' : ∀ e, d < ∑ t : σ ⊕ σ, (e t : ℕ) → c e - Δ * q' e = 0 := fun e he ↦ by
        rcases lt_or_eq_of_le (Nat.succ_le_of_lt he) with hgt | heq
        · simp only [q', ne_of_gt hgt, ↓reduceDIte, mul_zero, sub_zero, hdeg e hgt]
        · simp only [q', heq.symm, ↓reduceDIte, ← hq e heq.symm, sub_self]
      have hw_eq : w = (w - ∑ e, q' e • b e) + ∑ e, q' e • b e := by abel
      rw [hw_eq]; exact add_mem (ih _ Δ hΔ _ hdeg' hcomb')
        (Submodule.sum_mem _ fun e _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩))
  intro w _
  obtain ⟨Δ, hΔ, hmem⟩ := weylPairMonomial_mul_mem_span (R := R) p h w
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Z).mp hmem
  exact hdiv_step (Fintype.card (σ ⊕ σ) * p) w Δ hΔ c (fun e he ↦ absurd he (not_lt.mpr
    ((Finset.sum_le_sum fun t _ ↦ le_of_lt (e t).isLt).trans (by simp)))) hc.symm
variable (R σ) in
/-- **General Heisenberg–Weyl `Z`-basis**: over an integral domain `R` of prime characteristic `p`
and finite index type `σ`, the restricted monomials `weylPairMonomial h e` of any Weyl pair
`(uX, uD)` in `WeylAlgebra R σ` form a basis of `WeylAlgebra R σ` over its center. -/
noncomputable def weylPairCenterBasis [Fintype σ] [IsDomain R] (p : ℕ) [Fact p.Prime] [CharP R p]
    {uX uD : σ → WeylAlgebra R σ} (h : IsWeylPair uX uD) :
    Module.Basis ((σ ⊕ σ) → Fin p) (Subalgebra.center R (WeylAlgebra R σ)) (WeylAlgebra R σ) :=
  Module.Basis.mk (weylPairMonomial_linearIndependent (R := R) (p := p) h)
    (span_weylPairMonomial (R := R) p h)
variable (R σ) in
/-- Definitional equality for `WeylAlgebra.weylPairCenterBasis`. -/
theorem weylPairCenterBasis_def [Fintype σ] [IsDomain R] (p : ℕ) [Fact p.Prime] [CharP R p]
    {uX uD : σ → WeylAlgebra R σ} (h : IsWeylPair uX uD) :
    weylPairCenterBasis R σ p h = Module.Basis.mk
      (weylPairMonomial_linearIndependent (R := R) (p := p) h)
      (span_weylPairMonomial (R := R) p h) := rfl
@[simp, grind =] theorem weylPairCenterBasis_apply [Fintype σ] [IsDomain R] (p : ℕ) [Fact p.Prime]
    [CharP R p] {uX uD : σ → WeylAlgebra R σ} (h : IsWeylPair uX uD) (e : (σ ⊕ σ) → Fin p) :
    weylPairCenterBasis R σ p h e = weylPairMonomial h (e ·) := by simp [weylPairCenterBasis_def]
variable (R σ) in
/-- **Tsuchimoto basis** associated to an `R`-algebra endomorphism `φ` of `WeylAlgebra R σ`:
the `Z`-basis `e ↦ φ (restrictedCenterBasis R σ p e)`. -/
noncomputable def tsuchimotoBasis [Fintype σ] [IsDomain R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (φ : WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ) :
    Module.Basis ((σ ⊕ σ) → Fin p) (Subalgebra.center R (WeylAlgebra R σ)) (WeylAlgebra R σ) :=
  weylPairCenterBasis R σ p ((isWeylPair_X_D R σ).map φ.toRingHom)
variable (R σ) in
/-- Definitional equality for `WeylAlgebra.tsuchimotoBasis`. -/
theorem tsuchimotoBasis_def [Fintype σ] [IsDomain R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (φ : WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ) : tsuchimotoBasis R σ p φ =
      weylPairCenterBasis R σ p ((isWeylPair_X_D R σ).map φ.toRingHom) := rfl
@[simp, grind =] theorem tsuchimotoBasis_apply [Fintype σ] [IsDomain R] (p : ℕ) [Fact p.Prime]
    [CharP R p] (φ : WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ) (e : (σ ⊕ σ) → Fin p) :
    tsuchimotoBasis R σ p φ e = φ (restrictedCenterBasis R σ p e) := by
  rw [tsuchimotoBasis_def, weylPairCenterBasis_apply, restrictedCenterBasis_apply,
    ← map_weylPairMonomial φ.toRingHom (isWeylPair_X_D R σ)]; rfl
variable (R σ) in
/-- **Symplectic-dual Tsuchimoto basis** associated to an `R`-algebra endomorphism `φ` of
`WeylAlgebra R σ`, built from the dual Weyl pair `(-φ (D R i), φ (X R i))`. -/
noncomputable def tsuchimotoHatBasis [Fintype σ] [IsDomain R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (φ : WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ) :
    Module.Basis ((σ ⊕ σ) → Fin p) (Subalgebra.center R (WeylAlgebra R σ)) (WeylAlgebra R σ) :=
  weylPairCenterBasis R σ p (isWeylPair_neg_swap ((isWeylPair_X_D R σ).map φ.toRingHom))
variable (R σ) in
/-- Definitional equality for `WeylAlgebra.tsuchimotoHatBasis`. -/
theorem tsuchimotoHatBasis_def [Fintype σ] [IsDomain R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (φ : WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ) : tsuchimotoHatBasis R σ p φ =
      weylPairCenterBasis R σ p (isWeylPair_neg_swap ((isWeylPair_X_D R σ).map φ.toRingHom)) := rfl
@[simp, grind =] theorem tsuchimotoHatBasis_apply [Fintype σ] [IsDomain R] (p : ℕ) [Fact p.Prime]
    [CharP R p] (φ : WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ) (e : (σ ⊕ σ) → Fin p) :
    tsuchimotoHatBasis R σ p φ e =
      weylPairMonomial (isWeylPair_neg_swap ((isWeylPair_X_D R σ).map φ.toRingHom))
        (fun s ↦ (e s : ℕ)) := by simp [tsuchimotoHatBasis_def]
@[grind =] theorem tsuchimotoHatBasis_zero [Fintype σ] [IsDomain R] (p : ℕ) [Fact p.Prime]
    [CharP R p] (φ : WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ) :
    tsuchimotoHatBasis R σ p φ 0 = 1 := by
  have h0 : (fun s : σ ⊕ σ ↦ ((0 : (σ ⊕ σ) → Fin p) s : ℕ)) = 0 := funext fun _ ↦ rfl
  rw [tsuchimotoHatBasis_apply, h0, weylPairMonomial_zero]
/-- Formal derivation action of `ad(φ (gen R s))` on `tsuchimotoHatBasis R σ p φ e`. -/
theorem lie_gen_tsuchimotoHatBasis [Fintype σ] [DecidableEq σ] [IsDomain R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (φ : WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ)
    (s : σ ⊕ σ) (e : (σ ⊕ σ) → Fin p) :
    ⁅φ (gen R s), tsuchimotoHatBasis R σ p φ e⁆ = if hs : (e s : ℕ) = 0 then 0
      else (e s : ℕ) • tsuchimotoHatBasis R σ p φ (Function.update e s ⟨(e s : ℕ) - 1,
        lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hs) one_pos) (e s).isLt⟩) := by
  have hgen : Sum.elim (fun i ↦ φ (X R i)) (fun i ↦ -(-φ (D R i))) s = φ (gen R s) := by
    rcases s with i | i <;> simp
  have had := weylPairAdOp_weylPairMonomial (R := R)
    (isWeylPair_neg_swap ((isWeylPair_X_D R σ).map φ.toRingHom)) s (fun t ↦ (e t : ℕ))
  change φ (gen R s) * tsuchimotoHatBasis R σ p φ e -
    tsuchimotoHatBasis R σ p φ e * φ (gen R s) = _
  rw [tsuchimotoHatBasis_apply, ← hgen]
  change weylPairAdOp (R := R) (uX := fun i ↦ -φ (D R i)) (uD := fun i ↦ φ (X R i)) s _ = _
  rw [had]; split_ifs with hs; · simp [hs]
  rw [tsuchimotoHatBasis_apply]; congr 2
  exact funext fun t ↦ by rcases eq_or_ne t s with rfl | hts <;> simp [*]
private lemma noncommProd_univ_single {M : Type*} [Monoid M] [Fintype σ]
    (u : σ → M) (hu : ∀ i j, Commute (u i) (u j)) (f : σ → ℕ) (a : σ) (hf : ∀ c, c ≠ a → f c = 0) :
    Finset.univ.noncommProd (fun c ↦ u c ^ f c) (fun x _ y _ _ ↦ (hu x y).pow_pow _ _) =
      u a ^ f a := by
  classical
  have h1 := noncommProd_univ_split u hu f a
  have h2 : (Finset.univ.erase a).noncommProd (fun c ↦ u c ^ f c)
      (fun x _ y _ _ ↦ (hu x y).pow_pow _ _) = 1 :=
    noncommProd_eq_one_of_eq_one fun c hc ↦ by rw [hf c (Finset.ne_of_mem_erase hc), pow_zero]
  rw [h1, h2, mul_one]
private lemma noncommProd_univ_pair {M : Type*} [Monoid M] [Fintype σ]
    (u : σ → M) (hu : ∀ i j, Commute (u i) (u j)) (f : σ → ℕ) {a b : σ} (hab : a ≠ b)
    (hf : ∀ c, c ≠ a → c ≠ b → f c = 0) :
    Finset.univ.noncommProd (fun c ↦ u c ^ f c) (fun x _ y _ _ ↦ (hu x y).pow_pow _ _) =
      u a ^ f a * u b ^ f b := by
  classical
  have h1 := noncommProd_univ_split u hu f a
  have h2 := noncommProd_erase_split (Finset.univ.erase a) u hu f
    (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
  have h3 : ((Finset.univ.erase a).erase b).noncommProd (fun c ↦ u c ^ f c)
      (fun x _ y _ _ ↦ (hu x y).pow_pow _ _) = 1 :=
    noncommProd_eq_one_of_eq_one fun c hc ↦ by
      rw [Finset.mem_erase, Finset.mem_erase] at hc; rw [hf c hc.2.1 hc.1, pow_zero]
  rw [h1, h2, h3, mul_one]
private lemma weylPairMonomial_pair {A : Type*} [Semiring A] [Fintype σ] [DecidableEq σ]
    {uX uD : σ → A} (h : IsWeylPair uX uD) {i j : σ ⊕ σ} (hij : i ≠ j)
    (hord : ¬ ∃ a b, i = Sum.inr a ∧ j = Sum.inl b) (m n : ℕ) :
    weylPairMonomial h (Function.update (Function.update 0 i m) j n) =
      Sum.elim uX uD i ^ m * Sum.elim uX uD j ^ n := by
  let f := Function.update (Function.update (0 : (σ ⊕ σ) → ℕ) i m) j n
  change weylPairMonomial h f = _; rw [weylPairMonomial_def]
  rcases i with a | a <;> rcases j with b | b
  · have hab : a ≠ b := fun h0 ↦ hij (congrArg Sum.inl h0)
    have hL := noncommProd_univ_pair uX h.commute_x (fun c ↦ f (Sum.inl c)) hab
      (fun c hca hcb ↦ by simp [f, hca, hcb])
    have hR : Finset.univ.noncommProd (fun c ↦ uD c ^ f (Sum.inr c))
        (fun x _ y _ _ ↦ (h.commute_d x y).pow_pow _ _) = 1 :=
      noncommProd_eq_one_of_eq_one (fun c _ ↦ by simp [f])
    rw [hL, hR, mul_one]; simp [f, hab]
  · have hL := noncommProd_univ_single uX h.commute_x (fun c ↦ f (Sum.inl c)) a
      (fun c hca ↦ by simp [f, hca])
    have hR := noncommProd_univ_single uD h.commute_d (fun c ↦ f (Sum.inr c)) b
      (fun c hcb ↦ by simp [f, hcb])
    rw [hL, hR]; simp [f]
  · exact absurd ⟨a, b, rfl, rfl⟩ hord
  · have hab : a ≠ b := fun h0 ↦ hij (congrArg Sum.inr h0)
    have hL : Finset.univ.noncommProd (fun c ↦ uX c ^ f (Sum.inl c))
        (fun x _ y _ _ ↦ (h.commute_x x y).pow_pow _ _) = 1 :=
      noncommProd_eq_one_of_eq_one (fun c _ ↦ by simp [f])
    have hR := noncommProd_univ_pair uD h.commute_d (fun c ↦ f (Sum.inr c)) hab
      (fun c hca hcb ↦ by simp [f, hca, hcb])
    rw [hL, hR, one_mul]; simp [f, hab]
/-- Normal-ordered evaluation of `tsuchimotoHatBasis` at a two-variable `(p - 1)`-exponent tuple
when `(i, j)` respects `Sum.inl` before `Sum.inr`. -/
theorem tsuchimotoHatBasis_pair_pow_pred [Fintype σ] [DecidableEq σ] [IsDomain R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (φ : WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ)
    {i j : σ ⊕ σ} (hij : i ≠ j) (hord : ¬ ∃ a b, i = Sum.inr a ∧ j = Sum.inl b) :
    tsuchimotoHatBasis R σ p φ
        (Function.update
          (Function.update 0 i ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩)
          j ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩) =
      symplecticDualOf (fun s ↦ φ (gen R s)) i ^ (p - 1) *
        symplecticDualOf (fun s ↦ φ (gen R s)) j ^ (p - 1) := by
  let d : Fin p := ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩
  have hfun : (fun s : σ ⊕ σ ↦
        (Function.update (Function.update (0 : (σ ⊕ σ) → Fin p) i d) j d s : ℕ)) =
      Function.update (Function.update (0 : (σ ⊕ σ) → ℕ) i (p - 1)) j (p - 1) := funext fun s ↦ by
    rcases eq_or_ne s j with rfl | hsj; · simp [d]
    rcases eq_or_ne s i with rfl | hsi <;> simp [d, *]
  have hdual : ∀ s : σ ⊕ σ, Sum.elim (fun a ↦ -(φ.toRingHom ∘ D R) a) (φ.toRingHom ∘ X R) s =
      symplecticDualOf (fun t ↦ φ (gen R t)) s := fun s ↦ by rcases s with a | a <;> rfl
  rw [tsuchimotoHatBasis_apply, hfun, weylPairMonomial_pair _ hij hord, hdual i, hdual j]
end MonomialBasis

section TsuchimotoPsi
variable {R σ : Type*} [CommRing R] [IsDomain R]
variable (R σ) in
/-- Forward `R`-linear map underlying `tsuchimotoPsiLinearEquiv`. -/
noncomputable def tsuchimotoPsiLinearMap [Fintype σ] (p : ℕ) [Fact p.Prime] [CharP R p]
    (φ : WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ) : WeylAlgebra R σ →ₗ[R] MvPolynomial (σ ⊕ σ) R :=
  (Finsupp.lsum R fun e : (σ ⊕ σ) → Fin p ↦ ((LinearMap.mulRight R (MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm fun s ↦ (e s : ℕ)) (1 : R))).comp
      (MvPolynomial.expand p).toLinearMap).comp (centerMvPolyAlgEquiv R σ p).symm.toLinearMap).comp
    ((tsuchimotoHatBasis R σ p φ).repr.restrictScalars R).toLinearMap
variable (R σ) in
/-- Definitional equality for `WeylAlgebra.tsuchimotoPsiLinearMap`. -/
theorem tsuchimotoPsiLinearMap_def [Fintype σ] (p : ℕ) [Fact p.Prime] [CharP R p]
    (φ : WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ) : tsuchimotoPsiLinearMap R σ p φ =
      (Finsupp.lsum R fun e : (σ ⊕ σ) → Fin p ↦ ((LinearMap.mulRight R (MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm fun s ↦ (e s : ℕ)) (1 : R))).comp
          (MvPolynomial.expand p).toLinearMap).comp
        (centerMvPolyAlgEquiv R σ p).symm.toLinearMap).comp
      ((tsuchimotoHatBasis R σ p φ).repr.restrictScalars R).toLinearMap := rfl
variable (R σ) in
/-- Inverse `R`-linear map underlying `tsuchimotoPsiLinearEquiv`. -/
noncomputable def tsuchimotoPsiSymmLinearMap [Fintype σ] (p : ℕ) [Fact p.Prime] [CharP R p]
    (φ : WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ) : MvPolynomial (σ ⊕ σ) R →ₗ[R] WeylAlgebra R σ :=
  (Finsupp.lsum R fun α : (σ ⊕ σ) →₀ ℕ ↦ LinearMap.toSpanSingleton R (WeylAlgebra R σ)
      ((centerMvPolyAlgEquiv R σ p (MvPolynomial.monomial (α.mapRange (· / p) (Nat.zero_div p))
          (1 : R)) : WeylAlgebra R σ) * tsuchimotoHatBasis R σ p φ
        (fun s ↦ ⟨α s % p, Nat.mod_lt _ (Fact.out : p.Prime).pos⟩))).comp
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap
variable (R σ) in
/-- Definitional equality for `WeylAlgebra.tsuchimotoPsiSymmLinearMap`. -/
theorem tsuchimotoPsiSymmLinearMap_def [Fintype σ] (p : ℕ) [Fact p.Prime] [CharP R p]
    (φ : WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ) : tsuchimotoPsiSymmLinearMap R σ p φ =
      (Finsupp.lsum R fun α : (σ ⊕ σ) →₀ ℕ ↦ LinearMap.toSpanSingleton R (WeylAlgebra R σ)
          ((centerMvPolyAlgEquiv R σ p (MvPolynomial.monomial (α.mapRange (· / p) (Nat.zero_div p))
              (1 : R)) : WeylAlgebra R σ) * tsuchimotoHatBasis R σ p φ
            (fun s ↦ ⟨α s % p, Nat.mod_lt _ (Fact.out : p.Prime).pos⟩))).comp
        (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap := rfl
private lemma tsuchimotoPsiSymmLinearMap_monomial [Fintype σ] (p : ℕ) [Fact p.Prime] [CharP R p]
    (φ : WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ) (α : (σ ⊕ σ) →₀ ℕ) (r : R) :
    tsuchimotoPsiSymmLinearMap R σ p φ (MvPolynomial.monomial α r) =
      (centerMvPolyAlgEquiv R σ p
          (MvPolynomial.monomial (α.mapRange (· / p) (Nat.zero_div p)) r) : WeylAlgebra R σ) *
        tsuchimotoHatBasis R σ p φ (fun s ↦ ⟨α s % p, Nat.mod_lt _ (Fact.out : p.Prime).pos⟩) := by
  have hr : MvPolynomial.monomial (α.mapRange (· / p) (Nat.zero_div p)) r =
      r • MvPolynomial.monomial (α.mapRange (· / p) (Nat.zero_div p)) (1 : R) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [tsuchimotoPsiSymmLinearMap_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  change (Finsupp.lsum R _) (Finsupp.single α r) = _
  rw [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, hr, map_smul, Subalgebra.coe_smul,
    smul_mul_assoc]
private lemma tsuchimotoPsiLinearMap_center_mul_hatBasis [Fintype σ] (p : ℕ) [Fact p.Prime]
    [CharP R p] (φ : WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ)
    (f : MvPolynomial (σ ⊕ σ) R) (e₀ : (σ ⊕ σ) → Fin p) :
    tsuchimotoPsiLinearMap R σ p φ
        ((centerMvPolyAlgEquiv R σ p f : WeylAlgebra R σ) * tsuchimotoHatBasis R σ p φ e₀) =
      MvPolynomial.expand p f *
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun s ↦ (e₀ s : ℕ)) 1 := by
  let z := centerMvPolyAlgEquiv R σ p f; let B := tsuchimotoHatBasis R σ p φ
  change tsuchimotoPsiLinearMap R σ p φ (z • B e₀) = _
  have hrepr : B.repr (z • B e₀) = Finsupp.single e₀ z := by
    rw [map_smul, Module.Basis.repr_self, Finsupp.smul_single_one]
  rw [tsuchimotoPsiLinearMap_def, LinearMap.comp_apply]
  change (Finsupp.lsum R _) (B.repr (z • B e₀)) = _
  rw [hrepr, Finsupp.lsum_single]
  dsimp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgHom.toLinearMap_apply,
    LinearMap.mulRight_apply, z]
  rw [AlgEquiv.symm_apply_apply]
private lemma tsuchimotoPsiSymmLinearMap_expand_mul_monomial [Fintype σ] (p : ℕ) [Fact p.Prime]
    [CharP R p] (φ : WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ)
    (f : MvPolynomial (σ ⊕ σ) R) (e : (σ ⊕ σ) → Fin p) :
    tsuchimotoPsiSymmLinearMap R σ p φ (MvPolynomial.expand p f *
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun s ↦ (e s : ℕ)) 1) =
      (centerMvPolyAlgEquiv R σ p f : WeylAlgebra R σ) * tsuchimotoHatBasis R σ p φ e := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  induction f using MvPolynomial.induction_on' with
  | monomial γ r =>
    let e_fs : (σ ⊕ σ) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun s ↦ (e s : ℕ)
    rw [MvPolynomial.expand_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
      tsuchimotoPsiSymmLinearMap_monomial]
    have hdiv : (p • γ + e_fs).mapRange (· / p) (Nat.zero_div p) = γ := by
      ext s; simp [e_fs, Nat.mul_add_div hp, Nat.div_eq_of_lt (e s).isLt]
    have hmod : (fun s ↦ (⟨(p • γ + e_fs) s % p, Nat.mod_lt _ hp⟩ : Fin p)) = e := by
      funext s; apply Fin.ext; simp [e_fs, Nat.mod_eq_of_lt (e s).isLt]
    rw [hdiv, hmod]
  | add f₁ f₂ ih₁ ih₂ =>
    rw [map_add, add_mul, map_add, ih₁, ih₂, map_add, Subalgebra.coe_add, add_mul]
/-- Left-inverse identity for `tsuchimotoPsiLinearMap` and `tsuchimotoPsiSymmLinearMap`. -/
theorem tsuchimotoPsiLinearMap_comp_symm [Fintype σ] (p : ℕ) [Fact p.Prime] [CharP R p]
    (φ : WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ) :
    (tsuchimotoPsiLinearMap R σ p φ).comp (tsuchimotoPsiSymmLinearMap R σ p φ) = LinearMap.id := by
  refine LinearMap.ext fun P ↦ ?_
  induction P using MvPolynomial.induction_on' with
  | monomial α r =>
    rw [LinearMap.comp_apply, LinearMap.id_apply, tsuchimotoPsiSymmLinearMap_monomial,
      tsuchimotoPsiLinearMap_center_mul_hatBasis, MvPolynomial.expand_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one]
    refine congrArg (MvPolynomial.monomial · r) (Finsupp.ext fun s ↦ ?_)
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finsupp.mapRange_apply, Finsupp.equivFunOnFinite, Equiv.coe_fn_symm_mk]
    exact Nat.div_add_mod (α s) p
  | add P₁ P₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
/-- Right-inverse identity for `tsuchimotoPsiSymmLinearMap` and `tsuchimotoPsiLinearMap`. -/
theorem tsuchimotoPsiSymmLinearMap_comp [Fintype σ] (p : ℕ) [Fact p.Prime] [CharP R p]
    (φ : WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ) :
    (tsuchimotoPsiSymmLinearMap R σ p φ).comp (tsuchimotoPsiLinearMap R σ p φ) = LinearMap.id := by
  classical
  ext w; let B := tsuchimotoHatBasis R σ p φ
  conv_lhs => rw [LinearMap.comp_apply, ← B.sum_repr w]
  conv_rhs => rw [LinearMap.id_apply, ← B.sum_repr w]
  simp only [Subalgebra.smul_def, smul_eq_mul, map_sum]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  let f := (centerMvPolyAlgEquiv R σ p).symm (B.repr w e)
  have hz : B.repr w e = centerMvPolyAlgEquiv R σ p f := (AlgEquiv.apply_symm_apply _ _).symm
  rw [hz, tsuchimotoPsiLinearMap_center_mul_hatBasis,
    tsuchimotoPsiSymmLinearMap_expand_mul_monomial]
variable (R σ) in
/-- **Tsuchimoto formal-derivation linear isomorphism**: over an integral domain `R` of prime
characteristic `p` and finite index type `σ`, `tsuchimotoPsiLinearEquiv R σ p φ` identifies
`WeylAlgebra R σ` `R`-linearly with `MvPolynomial (σ ⊕ σ) R` by sending
`(centerMvPolyAlgEquiv R σ p f : WeylAlgebra R σ) * tsuchimotoHatBasis R σ p φ e` to
`MvPolynomial.expand p f * MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm e) 1`. -/
noncomputable def tsuchimotoPsiLinearEquiv [Finite σ] (p : ℕ) [Fact p.Prime] [CharP R p]
    (φ : WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ) : WeylAlgebra R σ ≃ₗ[R] MvPolynomial (σ ⊕ σ) R :=
  let _ : Fintype σ := Fintype.ofFinite σ
  LinearEquiv.ofLinearMap (tsuchimotoPsiLinearMap R σ p φ) (tsuchimotoPsiSymmLinearMap R σ p φ)
    (tsuchimotoPsiLinearMap_comp_symm p φ) (tsuchimotoPsiSymmLinearMap_comp p φ)
variable (R σ) in
/-- Definitional equality for `WeylAlgebra.tsuchimotoPsiLinearEquiv`. -/
theorem tsuchimotoPsiLinearEquiv_def [Finite σ] (p : ℕ) [Fact p.Prime] [CharP R p]
    (φ : WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ) : tsuchimotoPsiLinearEquiv R σ p φ =
      let _ : Fintype σ := Fintype.ofFinite σ
      LinearEquiv.ofLinearMap (tsuchimotoPsiLinearMap R σ p φ) (tsuchimotoPsiSymmLinearMap R σ p φ)
        (tsuchimotoPsiLinearMap_comp_symm p φ) (tsuchimotoPsiSymmLinearMap_comp p φ) := rfl
private lemma tsuchimotoPsiLinearEquiv_apply_fintype [inst : Fintype σ] (p : ℕ) [Fact p.Prime]
    [CharP R p] (φ : WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ) (w : WeylAlgebra R σ) :
    tsuchimotoPsiLinearEquiv R σ p φ w = tsuchimotoPsiLinearMap R σ p φ w :=
  congrArg (fun i : Fintype σ ↦ @tsuchimotoPsiLinearMap R σ _ _ i p _ _ φ w)
    (Subsingleton.elim (Fintype.ofFinite σ) inst)
/-- Evaluation of `tsuchimotoPsiLinearEquiv` on `(centerMvPolyAlgEquiv R σ p f) *
tsuchimotoHatBasis R σ p φ e`. -/
@[grind =] theorem tsuchimotoPsiLinearEquiv_center_mul_hatBasis [Fintype σ] (p : ℕ) [Fact p.Prime]
    [CharP R p] (φ : WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ)
    (f : MvPolynomial (σ ⊕ σ) R) (e : (σ ⊕ σ) → Fin p) :
    tsuchimotoPsiLinearEquiv R σ p φ
        ((centerMvPolyAlgEquiv R σ p f : WeylAlgebra R σ) * tsuchimotoHatBasis R σ p φ e) =
      MvPolynomial.expand p f *
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun s ↦ (e s : ℕ)) 1 := by
  rw [tsuchimotoPsiLinearEquiv_apply_fintype, tsuchimotoPsiLinearMap_center_mul_hatBasis]
@[simp, grind =] theorem tsuchimotoPsiLinearEquiv_centerMvPolyAlgHom [Finite σ] (p : ℕ)
    [Fact p.Prime] [CharP R p] (φ : WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ)
    (f : MvPolynomial (σ ⊕ σ) R) :
    tsuchimotoPsiLinearEquiv R σ p φ (centerMvPolyAlgHom R σ p f : WeylAlgebra R σ) =
      MvPolynomial.expand p f := by
  cases nonempty_fintype σ
  have h0 : (Finsupp.equivFunOnFinite.symm fun s : σ ⊕ σ ↦
    ((0 : (σ ⊕ σ) → Fin p) s : ℕ)) = 0 := by ext; rfl
  have h := tsuchimotoPsiLinearEquiv_center_mul_hatBasis p φ f 0
  rw [centerMvPolyAlgEquiv_apply, tsuchimotoHatBasis_zero, mul_one, h0, MvPolynomial.monomial_zero',
    map_one, mul_one] at h; exact h
/-- Evaluation of `tsuchimotoPsiLinearEquiv` on central elements `centerMvPolyAlgEquiv R σ p f`. -/
@[grind =] theorem tsuchimotoPsiLinearEquiv_centerMvPolyAlgEquiv [Finite σ] (p : ℕ) [Fact p.Prime]
    [CharP R p] (φ : WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ) (f : MvPolynomial (σ ⊕ σ) R) :
    tsuchimotoPsiLinearEquiv R σ p φ (centerMvPolyAlgEquiv R σ p f : WeylAlgebra R σ) =
      MvPolynomial.expand p f := tsuchimotoPsiLinearEquiv_centerMvPolyAlgHom p φ f
@[simp, grind =] theorem tsuchimotoPsiLinearEquiv_symm_expand [Finite σ] (p : ℕ) [Fact p.Prime]
    [CharP R p] (φ : WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ) (f : MvPolynomial (σ ⊕ σ) R) :
    (tsuchimotoPsiLinearEquiv R σ p φ).symm (MvPolynomial.expand p f) =
      (centerMvPolyAlgEquiv R σ p f : WeylAlgebra R σ) :=
  (tsuchimotoPsiLinearEquiv R σ p φ).symm_apply_eq.mpr
    (tsuchimotoPsiLinearEquiv_centerMvPolyAlgEquiv p φ f).symm
/-- `tsuchimotoPsiLinearEquiv.symm` maps the Frobenius subalgebra into the center of
`WeylAlgebra R σ`, and in fact characterizes membership in the Frobenius subalgebra. -/
@[grind =] theorem tsuchimotoPsiLinearEquiv_symm_mem_center_iff [Finite σ] (p : ℕ) [Fact p.Prime]
    [CharP R p] (φ : WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ) (g : MvPolynomial (σ ⊕ σ) R) :
    (tsuchimotoPsiLinearEquiv R σ p φ).symm g ∈ Subalgebra.center R (WeylAlgebra R σ) ↔
      g ∈ MvPolynomial.frobeniusSubalgebra R (σ ⊕ σ) p := by
  rw [MvPolynomial.mem_frobeniusSubalgebra]
  refine ⟨fun hmem ↦ ⟨(centerMvPolyAlgEquiv R σ p).symm ⟨_, hmem⟩, ?_⟩, ?_⟩
  · rw [← tsuchimotoPsiLinearEquiv_centerMvPolyAlgEquiv p φ, AlgEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  · rintro ⟨f, rfl⟩; rw [tsuchimotoPsiLinearEquiv_symm_expand]
    exact (centerMvPolyAlgEquiv R σ p f).2
/-- Every polynomial in `MvPolynomial.frobeniusSubalgebra R (σ ⊕ σ) p` maps into the center of
`WeylAlgebra R σ` under `(tsuchimotoPsiLinearEquiv R σ p φ).symm`. -/
theorem tsuchimotoPsiLinearEquiv_symm_mem_center [Finite σ] (p : ℕ) [Fact p.Prime] [CharP R p]
    (φ : WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ) {g : MvPolynomial (σ ⊕ σ) R}
    (hg : g ∈ MvPolynomial.frobeniusSubalgebra R (σ ⊕ σ) p) :
    (tsuchimotoPsiLinearEquiv R σ p φ).symm g ∈ Subalgebra.center R (WeylAlgebra R σ) :=
  (tsuchimotoPsiLinearEquiv_symm_mem_center_iff p φ g).mpr hg
/-- **Intertwining of partial derivations and inner derivations**: `tsuchimotoPsiLinearEquiv`
intertwines `MvPolynomial.pderiv s` with `⁅φ (gen R s), ·⁆`. -/
@[simp, grind =] theorem pderiv_tsuchimotoPsiLinearEquiv [Finite σ] (p : ℕ) [Fact p.Prime]
    [CharP R p] (φ : WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ) (s : σ ⊕ σ) (w : WeylAlgebra R σ) :
    MvPolynomial.pderiv s (tsuchimotoPsiLinearEquiv R σ p φ w) =
      tsuchimotoPsiLinearEquiv R σ p φ ⁅φ (gen R s), w⁆ := by
  cases nonempty_fintype σ; classical
  let B := tsuchimotoHatBasis R σ p φ
  conv_lhs => rw [← B.sum_repr w, map_sum, map_sum]
  conv_rhs =>
    rw [← B.sum_repr w]
    change tsuchimotoPsiLinearEquiv R σ p φ
      (φ (gen R s) * ∑ e, B.repr w e • B e - (∑ e, B.repr w e • B e) * φ (gen R s))
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, map_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  let f : MvPolynomial (σ ⊕ σ) R := (centerMvPolyAlgEquiv R σ p).symm (B.repr w e)
  have hz : B.repr w e = centerMvPolyAlgEquiv R σ p f := (AlgEquiv.apply_symm_apply _ _).symm
  have hcomm := Subalgebra.mem_center_iff.mp (B.repr w e).2 (φ (gen R s))
  have hlie : φ (gen R s) * (B.repr w e • B e) - (B.repr w e • B e) * φ (gen R s) =
      (centerMvPolyAlgEquiv R σ p f : WeylAlgebra R σ) * ⁅φ (gen R s), B e⁆ := by
    change φ (gen R s) * ((B.repr w e : WeylAlgebra R σ) * B e) -
        ((B.repr w e : WeylAlgebra R σ) * B e) * φ (gen R s) = _
    rw [← mul_assoc, hcomm, mul_assoc, mul_assoc, ← mul_sub, hz]; rfl
  rw [hlie, Subalgebra.smul_def, smul_eq_mul, hz, tsuchimotoPsiLinearEquiv_center_mul_hatBasis,
    MvPolynomial.pderiv_mul, MvPolynomial.pderiv_expand, zero_mul, zero_add,
    MvPolynomial.pderiv_monomial, one_mul, lie_gen_tsuchimotoHatBasis]
  split_ifs with hs; · simp [hs]
  let e' := Function.update e s ⟨(e s : ℕ) - 1,
    lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hs) one_pos) (e s).isLt⟩
  have hsub : (Finsupp.equivFunOnFinite.symm fun t ↦ (e t : ℕ)) - Finsupp.single s 1 =
      Finsupp.equivFunOnFinite.symm fun t ↦ (e' t : ℕ) := by
    ext t; rcases eq_or_ne t s with rfl | hts <;> simp [e', *]
  rw [mul_smul_comm, map_nsmul, tsuchimotoPsiLinearEquiv_center_mul_hatBasis, hsub]
  change _ = (e s : ℕ) • (MvPolynomial.expand p f * _)
  rw [← mul_smul_comm, ← Nat.cast_smul_eq_nsmul R, MvPolynomial.smul_monomial, smul_eq_mul,
    mul_one]; rfl
@[simp, grind =] theorem tsuchimotoPsiLinearEquiv_symm_pderiv [Finite σ] (p : ℕ) [Fact p.Prime]
    [CharP R p] (φ : WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ)
    (s : σ ⊕ σ) (g : MvPolynomial (σ ⊕ σ) R) :
    (tsuchimotoPsiLinearEquiv R σ p φ).symm (MvPolynomial.pderiv s g) =
      ⁅φ (gen R s), (tsuchimotoPsiLinearEquiv R σ p φ).symm g⁆ :=
  (tsuchimotoPsiLinearEquiv R σ p φ).injective <| by
    rw [LinearEquiv.apply_symm_apply, ← pderiv_tsuchimotoPsiLinearEquiv,
      LinearEquiv.apply_symm_apply]
/-- Preimage under `tsuchimotoPsiLinearEquiv` of a two-variable `(p - 1)`-power differential form
representative `expand p g * X i ^ (p - 1) * X j ^ (p - 1)` when `(i, j)` respects `Sum.inl` before
`Sum.inr`. -/
theorem tsuchimotoPsiLinearEquiv_symm_X_pow_pred_mul [Finite σ] (p : ℕ) [Fact p.Prime] [CharP R p]
    (φ : WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ) {i j : σ ⊕ σ} (hij : i ≠ j)
    (hord : ¬ ∃ a b, i = Sum.inr a ∧ j = Sum.inl b) (g : MvPolynomial (σ ⊕ σ) R) :
    (tsuchimotoPsiLinearEquiv R σ p φ).symm
        (MvPolynomial.expand p g * MvPolynomial.X i ^ (p - 1) * MvPolynomial.X j ^ (p - 1)) =
      (centerMvPolyAlgEquiv R σ p g : WeylAlgebra R σ) *
        symplecticDualOf (fun s ↦ φ (gen R s)) i ^ (p - 1) *
        symplecticDualOf (fun s ↦ φ (gen R s)) j ^ (p - 1) := by
  cases nonempty_fintype σ; classical
  let d : Fin p := ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩
  let e : (σ ⊕ σ) → Fin p := Function.update (Function.update 0 i d) j d
  have hfs : (Finsupp.equivFunOnFinite.symm fun s ↦ (e s : ℕ)) =
      Finsupp.single i (p - 1) + Finsupp.single j (p - 1) := by
    ext s; rcases eq_or_ne s j with rfl | hsj; · simp [e, d, hij]
    rcases eq_or_ne s i with rfl | hsi <;> simp [e, d, *]
  have hmon : MvPolynomial.X i ^ (p - 1) * MvPolynomial.X j ^ (p - 1) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun s ↦ (e s : ℕ)) (1 : R) := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul, hfs]
  apply (tsuchimotoPsiLinearEquiv R σ p φ).symm_apply_eq.mpr
  rw [mul_assoc (centerMvPolyAlgEquiv R σ p g : WeylAlgebra R σ),
    ← tsuchimotoHatBasis_pair_pow_pred p φ hij hord,
    tsuchimotoPsiLinearEquiv_center_mul_hatBasis, ← hmon, ← mul_assoc]
end TsuchimotoPsi

section CenterStability
variable {R σ : Type*} [CommRing R] [IsDomain R] [Finite σ]
/-- **Center stability**: over an integral domain `R` of prime characteristic `p` and finite index
type `σ`, every `R`-algebra endomorphism `φ` of `WeylAlgebra R σ` maps the center into itself. -/
theorem map_center_le_center (p : ℕ) [Fact p.Prime] [CharP R p]
    (φ : WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ) :
    (Subalgebra.center R (WeylAlgebra R σ)).map φ ≤ Subalgebra.center R (WeylAlgebra R σ) := by
  cases nonempty_fintype σ; rintro _ ⟨z, hz, rfl⟩; rw [Subalgebra.mem_center_iff]; intro w
  have hmem : w ∈ Submodule.span (Subalgebra.center R (WeylAlgebra R σ))
      (Set.range (tsuchimotoBasis R σ p φ)) := by rw [(tsuchimotoBasis R σ p φ).span_eq]; trivial
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [add_mul, mul_add, ha, hb])
    (fun c a _ ha ↦ by
      have ha' : a * φ z = φ z * a := ha
      change (c : WeylAlgebra R σ) * a * φ z = φ z * ((c : WeylAlgebra R σ) * a)
      rw [mul_assoc, ha', ← mul_assoc, ← Subalgebra.mem_center_iff.mp c.2 (φ z), mul_assoc]) hmem
  rintro _ ⟨e, rfl⟩; change tsuchimotoBasis R σ p φ e * φ z = φ z * tsuchimotoBasis R σ p φ e
  rw [tsuchimotoBasis_apply, ← map_mul, ← map_mul, Subalgebra.mem_center_iff.mp hz]
/-- Every element of the center of `WeylAlgebra R σ` maps into the center under any `R`-algebra
endomorphism `φ`. -/
theorem map_mem_center_of_mem_center (p : ℕ) [Fact p.Prime] [CharP R p]
    (φ : WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ) {z : WeylAlgebra R σ}
    (hz : z ∈ Subalgebra.center R (WeylAlgebra R σ)) :
    φ z ∈ Subalgebra.center R (WeylAlgebra R σ) := map_center_le_center p φ ⟨z, hz, rfl⟩
variable (R σ) in
/-- **Induced polynomial endomorphism on the center**: for an `R`-algebra endomorphism `φ` of
`WeylAlgebra R σ`, `centerEnd R σ p φ` is the induced `R`-algebra endomorphism of
`MvPolynomial (σ ⊕ σ) R` obtained by conjugating the restriction of `φ` to the center by
`centerMvPolyAlgEquiv R σ p`. -/
noncomputable def centerEnd (p : ℕ) [Fact p.Prime] [CharP R p]
    (φ : WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ) :
    MvPolynomial (σ ⊕ σ) R →ₐ[R] MvPolynomial (σ ⊕ σ) R :=
  ((centerMvPolyAlgEquiv R σ p).symm.toAlgHom.comp
    ((φ.comp (Subalgebra.center R (WeylAlgebra R σ)).val).codRestrict
      (Subalgebra.center R (WeylAlgebra R σ)) fun z ↦ map_mem_center_of_mem_center p φ z.2)).comp
    (centerMvPolyAlgEquiv R σ p).toAlgHom
variable (R σ) in
/-- Definitional equality for `WeylAlgebra.centerEnd`. -/
theorem centerEnd_def (p : ℕ) [Fact p.Prime] [CharP R p]
    (φ : WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ) : centerEnd R σ p φ =
      ((centerMvPolyAlgEquiv R σ p).symm.toAlgHom.comp
        ((φ.comp (Subalgebra.center R (WeylAlgebra R σ)).val).codRestrict
          (Subalgebra.center R (WeylAlgebra R σ))
          fun z ↦ map_mem_center_of_mem_center p φ z.2)).comp
        (centerMvPolyAlgEquiv R σ p).toAlgHom := rfl
@[grind =] theorem coe_centerMvPolyAlgEquiv_centerEnd (p : ℕ) [Fact p.Prime] [CharP R p]
    (φ : WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ) (f : MvPolynomial (σ ⊕ σ) R) :
    (centerMvPolyAlgEquiv R σ p (centerEnd R σ p φ f) : WeylAlgebra R σ) =
      φ (centerMvPolyAlgEquiv R σ p f : WeylAlgebra R σ) := by
  change (centerMvPolyAlgEquiv R σ p ((centerMvPolyAlgEquiv R σ p).symm
    ⟨φ (centerMvPolyAlgEquiv R σ p f : WeylAlgebra R σ),
      map_mem_center_of_mem_center p φ (centerMvPolyAlgEquiv R σ p f).2⟩) : WeylAlgebra R σ) = _
  rw [AlgEquiv.apply_symm_apply]
@[simp, grind =] theorem coe_centerMvPolyAlgHom_centerEnd (p : ℕ) [Fact p.Prime] [CharP R p]
    (φ : WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ) (f : MvPolynomial (σ ⊕ σ) R) :
    (centerMvPolyAlgHom R σ p (centerEnd R σ p φ f) : WeylAlgebra R σ) =
      φ (centerMvPolyAlgHom R σ p f : WeylAlgebra R σ) :=
  coe_centerMvPolyAlgEquiv_centerEnd p φ f
@[simp, grind =] theorem centerEnd_id (p : ℕ) [Fact p.Prime] [CharP R p] :
    centerEnd R σ p (AlgHom.id R (WeylAlgebra R σ)) = AlgHom.id R (MvPolynomial (σ ⊕ σ) R) := by
  refine AlgHom.ext fun f ↦ (centerMvPolyAlgEquiv R σ p).injective (Subtype.ext ?_)
  rw [coe_centerMvPolyAlgEquiv_centerEnd, AlgHom.id_apply, AlgHom.id_apply]
@[simp, grind =] theorem centerEnd_comp (p : ℕ) [Fact p.Prime] [CharP R p]
    (ψ φ : WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ) :
    centerEnd R σ p (ψ.comp φ) = (centerEnd R σ p ψ).comp (centerEnd R σ p φ) := by
  refine AlgHom.ext fun f ↦ (centerMvPolyAlgEquiv R σ p).injective (Subtype.ext ?_)
  rw [coe_centerMvPolyAlgEquiv_centerEnd, AlgHom.comp_apply, AlgHom.comp_apply,
    coe_centerMvPolyAlgEquiv_centerEnd, coe_centerMvPolyAlgEquiv_centerEnd]
/-- **Injectivity equivalence**: over an integral domain `R` of prime characteristic `p` and finite
index type `σ`, an `R`-algebra endomorphism `φ` of `WeylAlgebra R σ` is injective if and only if
its induced center endomorphism `centerEnd R σ p φ` is injective. -/
theorem injective_iff_centerEnd_injective (p : ℕ) [Fact p.Prime] [CharP R p]
    (φ : WeylAlgebra R σ →ₐ[R] WeylAlgebra R σ) :
    Function.Injective φ ↔ Function.Injective (centerEnd R σ p φ) := by
  cases nonempty_fintype σ; classical
  refine ⟨fun hφ f₁ f₂ hEq ↦ (centerMvPolyAlgEquiv R σ p).injective <| Subtype.ext <| hφ <| by
    rw [← coe_centerMvPolyAlgEquiv_centerEnd, ← coe_centerMvPolyAlgEquiv_centerEnd, hEq],
    fun hC ↦ injective_iff_map_eq_zero _ |>.mpr fun w hw ↦ ?_⟩
  let B := restrictedCenterBasis R σ p
  have hw_exp : w = ∑ e : (σ ⊕ σ) → Fin p, B.repr w e • B e := (B.sum_repr w).symm
  have hφ_sum : ∑ e : (σ ⊕ σ) → Fin p,
      (⟨φ (B.repr w e : WeylAlgebra R σ), map_mem_center_of_mem_center p φ (B.repr w e).2⟩ :
        Subalgebra.center R (WeylAlgebra R σ)) • tsuchimotoBasis R σ p φ e = 0 := by
    rw [← hw]; conv_rhs => rw [hw_exp, map_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    change φ (B.repr w e : WeylAlgebra R σ) * tsuchimotoBasis R σ p φ e =
      φ ((B.repr w e : WeylAlgebra R σ) * B e)
    rw [map_mul, tsuchimotoBasis_apply]
  have hcoeff := Fintype.linearIndependent_iff.mp (tsuchimotoBasis R σ p φ).linearIndependent
    _ hφ_sum
  rw [hw_exp]; refine Finset.sum_eq_zero fun e _ ↦ ?_
  have he0 : B.repr w e = 0 := (centerMvPolyAlgEquiv R σ p).symm.injective <| by
    rw [map_zero]; refine hC ?_; rw [map_zero]
    refine (centerMvPolyAlgEquiv R σ p).injective (Subtype.ext ?_)
    rw [coe_centerMvPolyAlgEquiv_centerEnd, AlgEquiv.apply_symm_apply]
    simpa using congrArg Subtype.val (hcoeff e)
  rw [he0, zero_smul]
end CenterStability
end TsuchimotoBasis

/-! ### 4. Characteristic-2 positive and negative `[Nontrivial]` witnesses -/

section Witnesses
/-- In `WeylAlgebra (ZMod 2) (Fin 1)`, the generator `X (ZMod 2) 0` does not belong to the center
(whereas `X (ZMod 2) 0 ^ 2` does by `X_pow_char_mem_center`). -/
theorem X_notMem_center_zmod_two :
    X (ZMod 2) (0 : Fin 1) ∉ Subalgebra.center (ZMod 2) (WeylAlgebra (ZMod 2) (Fin 1)) := by
  intro hmem; have hdx := D_mul_X_sub_X_mul_D_self (R := ZMod 2) (0 : Fin 1)
  rw [Subalgebra.mem_center_iff.mp hmem (D (ZMod 2) 0), sub_self] at hdx; exact zero_ne_one hdx
/-- In `WeylAlgebra (ZMod 2) (Fin 1)`, the center is a proper subalgebra (`≠ ⊤`). -/
theorem center_ne_top_zmod_two :
    Subalgebra.center (ZMod 2) (WeylAlgebra (ZMod 2) (Fin 1)) ≠ ⊤ :=
  fun htop ↦ X_notMem_center_zmod_two (htop ▸ Algebra.mem_top)
/-- The sheared pair `(X 0 + D 0 ^ 2, D 0)` in `WeylAlgebra (ZMod 2) (Fin 1)` satisfies the Weyl
commutation relations. -/
theorem isWeylPair_shearZModTwo :
    IsWeylPair (fun i : Fin 1 ↦ X (ZMod 2) i + D (ZMod 2) i ^ 2) (D (ZMod 2)) :=
  ⟨fun i j ↦ Subsingleton.elim i j ▸ rfl, fun i j ↦ Subsingleton.elim i j ▸ rfl,
   fun i j hij ↦ absurd (Subsingleton.elim i j) hij, fun i ↦ by
     fin_cases i
     have hcomm : D (ZMod 2) (0 : Fin 1) * D (ZMod 2) 0 ^ 2 = D (ZMod 2) 0 ^ 2 * D (ZMod 2) 0 := by
       rw [← pow_succ', ← pow_succ]
     calc D (ZMod 2) (0 : Fin 1) * (X (ZMod 2) 0 + D (ZMod 2) 0 ^ 2)
         = X (ZMod 2) 0 * D (ZMod 2) 0 + 1 + D (ZMod 2) 0 ^ 2 * D (ZMod 2) 0 := by
             rw [mul_add, D_mul_X_self, hcomm]
       _ = (X (ZMod 2) 0 + D (ZMod 2) 0 ^ 2) * D (ZMod 2) 0 + 1 := by noncomm_ring⟩
/-- Explicit nontrivial `ZMod 2`-algebra shear endomorphism of `WeylAlgebra (ZMod 2) (Fin 1)`
sending `X 0 ↦ X 0 + D 0 ^ 2` and `D 0 ↦ D 0`. -/
def shearAutZModTwo : WeylAlgebra (ZMod 2) (Fin 1) →ₐ[ZMod 2] WeylAlgebra (ZMod 2) (Fin 1) :=
  lift (ZMod 2) ⟨(fun i ↦ X (ZMod 2) i + D (ZMod 2) i ^ 2, D (ZMod 2)), isWeylPair_shearZModTwo⟩
/-- Definitional equality for `WeylAlgebra.shearAutZModTwo`. -/
theorem shearAutZModTwo_def : shearAutZModTwo = lift (ZMod 2)
    ⟨(fun i ↦ X (ZMod 2) i + D (ZMod 2) i ^ 2, D (ZMod 2)), isWeylPair_shearZModTwo⟩ := rfl
/-- The shear endomorphism `shearAutZModTwo` is involutive (`shearAutZModTwo ∘ shearAutZModTwo =
id`), hence injective with active center injectivity equivalence, while inducing a non-identity map
`centerEnd ≠ id` on the center (`X (inl 0) ↦ X (inl 0) + X (inr 0) ^ 2`). -/
theorem centerEnd_shearAutZModTwo_ne_id :
    Function.Injective shearAutZModTwo ∧ centerEnd (ZMod 2) (Fin 1) 2 shearAutZModTwo ≠
      AlgHom.id (ZMod 2) (MvPolynomial (Fin 1 ⊕ Fin 1) (ZMod 2)) := by
  have h2 : ∀ w : WeylAlgebra (ZMod 2) (Fin 1), w + w = 0 := fun w ↦ by
    have h0 : ((2 : ℕ) : WeylAlgebra (ZMod 2) (Fin 1)) = 0 := by
      rw [← map_natCast (algebraMap (ZMod 2) _), CharP.cast_eq_zero (ZMod 2) 2, map_zero]
    rw [← two_nsmul, ← Nat.cast_smul_eq_nsmul (WeylAlgebra (ZMod 2) (Fin 1)) 2 w, h0, zero_smul]
  have hinv : shearAutZModTwo.comp shearAutZModTwo =
      AlgHom.id (ZMod 2) (WeylAlgebra (ZMod 2) (Fin 1)) := by
    apply algHom_ext <;> intro i <;> fin_cases i
    · simp [shearAutZModTwo_def, add_assoc, h2]
    · simp [shearAutZModTwo_def]
  refine ⟨Function.LeftInverse.injective fun w ↦ congrArg (· w) hinv, fun hid ↦ ?_⟩
  have hcoe := congrArg (fun f ↦ (centerMvPolyAlgEquiv (ZMod 2) (Fin 1) 2 f :
    WeylAlgebra (ZMod 2) (Fin 1))) (congrArg (· (MvPolynomial.X (Sum.inl (0 : Fin 1)))) hid)
  rw [coe_centerMvPolyAlgEquiv_centerEnd, centerMvPolyAlgEquiv_apply, coe_centerMvPolyAlgHom_X_inl,
    AlgHom.id_apply, centerMvPolyAlgEquiv_apply, coe_centerMvPolyAlgHom_X_inl] at hcoe
  have hmap : shearAutZModTwo (X (ZMod 2) 0 ^ 2) = X (ZMod 2) 0 ^ 2 + D (ZMod 2) 0 ^ 4 := by
    have hc := Subalgebra.mem_center_iff.mp
      (D_pow_char_mem_center (ZMod 2) 2 (0 : Fin 1)) (X (ZMod 2) 0)
    rw [map_pow, shearAutZModTwo_def, lift_X, sq, mul_add, add_mul, add_mul, ← hc,
      add_assoc (X _ 0 * X _ 0), ← add_assoc (X _ 0 * D _ 0 ^ 2), h2, zero_add, ← sq, ← pow_add]
  rw [hmap] at hcoe
  have hd4 : D (ZMod 2) (0 : Fin 1) ^ 4 = 0 := add_left_cancel (hcoe.trans (add_zero _).symm)
  have hd_mem : D (ZMod 2) (0 : Fin 1) ^ 4 = (centerMvPolyAlgHom (ZMod 2) (Fin 1) 2
      (MvPolynomial.X (Sum.inr 0) ^ 2) : WeylAlgebra (ZMod 2) (Fin 1)) := by
    rw [map_pow, Subalgebra.coe_pow, coe_centerMvPolyAlgHom_X_inr, ← pow_mul]
  have hne : (MvPolynomial.X (Sum.inr (0 : Fin 1)) ^ 2 :
      MvPolynomial (Fin 1 ⊕ Fin 1) (ZMod 2)) ≠ 0 := fun h0 ↦ by
    simpa using congrArg (MvPolynomial.aeval (fun _ : Fin 1 ⊕ Fin 1 ↦ (1 : ZMod 2))) h0
  exact hne (centerMvPolyAlgHom_injective (by decide : 2 ≠ 0)
    (Subtype.ext (by rw [← hd_mem, hd4, map_zero, ZeroMemClass.coe_zero])))
end Witnesses
end WeylAlgebra
