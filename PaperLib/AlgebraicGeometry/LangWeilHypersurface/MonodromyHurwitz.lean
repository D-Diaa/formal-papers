/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Polynomial.Dickson
public import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.OrderOfElement
import TauCeti.FieldTheory.FunctionField.Basic
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.Map
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Tower
import TauCeti.FieldTheory.FunctionField.Place.Extension.Equiv
import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
import TauCeti.FieldTheory.FunctionField.Place.Extension.Decomposition
import TauCeti.FieldTheory.FunctionField.Place.Extension.Inertia
import TauCeti.FieldTheory.FunctionField.Place.Extension.RamificationGroup
import TauCeti.FieldTheory.FunctionField.Place.Extension.TameInertia
import TauCeti.FieldTheory.FunctionField.Place.Extension.Abhyankar
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.SchurTheorem
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.BurnsideTheorem
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.DicksonDescent
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.MonodromyGalois

/-!
# Tame Inertia, Branch Cycle Structure, and the Fried–Turnwald Theorem over `K = K̄`

This module completes the CFSG-free Fried–Turnwald proof over an algebraically closed field `K`:

1. **Abstract Tame Inertia & Abhyankar Dictionary**: For any finite Galois extension `L / F` of
   function fields over `K = K̄`, every place `Q` has residue degree `1`, its inertia group equals
   its stabilizer, tameness forces the inertia group to be cyclic of order `e(Q | P₀)`, and
   Abhyankar's lemma computes `e(Q | P₀)` in composita.
2. **Orbit–Ramification Correspondence**: For a transitive Galois action on roots with
   `E₀ ≃ₐ[F] F⟮x₀⟯`, the orbits of a tame inertia generator `g` correspond bijectively
   to the places of `E₀` above `Q ∩ F`, with orbit sizes equal to the ramification indices.
3. **Infinity Cycle & Finite Fiber Ramification**: Applying the correspondence to
   `monodromyPoly f = f(Z) - f(x)` over `baseField f = K(f(x))` yields an `n`-cycle at `∞` (for
   Schur's theorem when `n` is composite) and relates finite branch multiplicities of `f - C c` to
   cycle lengths of inertia generators (for Burnside's theorem when `n = p` is prime).
4. **Prime-Degree Critical-Value Accounting**: Assuming `G` is not `2`-transitive in prime degree
   `p > 4`, Burnside's theorem restricts inertia generators to `p`-cycles (giving
   `f - C c = α (X - r)^p`, a Dickson polynomial with `a = 0`) or elements of order `d ∣ p - 1`
   with one fixed point. Summing derivative multiplicities forces exactly two finite branch values
   with `d = 2`, yielding the polynomial Pell equations and hence a Dickson polynomial via
   `Polynomial.dickson_of_pell_form`.
5. **Main Theorem**: `Polynomial.irreducible_bivariate_of_indec_of_not_dickson`.
-/

namespace Polynomial

open TauCeti
open scoped IntermediateField

section AbstractTameInertia

variable {K F L : Type*} [Field K] [Field F] [Field L] [IsAlgClosed K]
variable [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
variable [FiniteDimensional F L] [IsGalois F L]

private theorem isSeparable_residueField_of_isAlgClosed (hF : IsFunctionField K F)
    (Q : Place K L) :
    Algebra.IsSeparable (Q.restrict K F).ResidueField Q.ResidueField := by
  have hL : IsFunctionField K L := hF.finite_extension
  have hQ : Q.degree = 1 := Place.degree_eq_one_of_isAlgClosed_of_isFunctionField Q hL
  have hP : (Q.restrict K F).degree = 1 :=
    Place.degree_eq_one_of_isAlgClosed_of_isFunctionField (Q.restrict K F) hF
  exact (Place.isSeparable_residueField_iff_of_degree_eq_one Q hQ hP).mpr inferInstance

private theorem relativeDegree_eq_one_of_isAlgClosed (hF : IsFunctionField K F) (Q : Place K L) :
    Place.relativeDegree K F Q = 1 := by
  have hL : IsFunctionField K L := hF.finite_extension
  have hQ : Q.degree = 1 := Place.degree_eq_one_of_isAlgClosed_of_isFunctionField Q hL
  have hP : (Q.restrict K F).degree = 1 :=
    Place.degree_eq_one_of_isAlgClosed_of_isFunctionField (Q.restrict K F) hF
  have hmul := Place.degree_eq_degree_restrict_mul_relativeDegree K F Q
  rw [hQ, hP, one_mul] at hmul
  exact hmul.symm

private theorem fixingSubgroup_inertiaField_eq_stabilizer (hF : IsFunctionField K F)
    (Q : Place K L) :
    (Place.inertiaField F Q).fixingSubgroup = MulAction.stabilizer (L ≃ₐ[F] L) Q := by
  have : Algebra.IsSeparable (Q.restrict K F).ResidueField Q.ResidueField :=
    isSeparable_residueField_of_isAlgClosed hF Q
  rw [Place.fixingSubgroup_inertiaField, Place.stabilizer_eq_decompositionSubgroup]
  set D := Q.integers.decompositionSubgroup F
  set I := Q.integers.inertiaSubgroup F
  have hle : I.map D.subtype ≤ D := by
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  have hcard_I : Nat.card ↥(I.map D.subtype) = Place.ramificationIdx F Q := by
    rw [Nat.card_congr
      (Subgroup.equivMapOfInjective I D.subtype (Subgroup.subtype_injective D)).symm.toEquiv]
    exact Place.card_inertiaSubgroup F Q
  have hcard_D : Nat.card D = Place.ramificationIdx F Q := by
    rw [Place.card_decompositionSubgroup F Q, relativeDegree_eq_one_of_isAlgClosed hF Q, mul_one]
  have hpos : 0 < Place.ramificationIdx F Q := Place.ramificationIdx_pos F Q
  have hsub_card : Nat.card ↥((I.map D.subtype).subgroupOf D) = Nat.card D := by
    rw [hcard_D, ← hcard_I]
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, hle x.2⟩, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hidx : ((I.map D.subtype).subgroupOf D).index = 1 := by
    have hmul := Subgroup.card_mul_index ((I.map D.subtype).subgroupOf D)
    rw [hsub_card] at hmul
    exact Nat.eq_of_mul_eq_mul_left (hcard_D ▸ hpos) (by simpa using hmul)
  have htop : (I.map D.subtype).subgroupOf D = ⊤ := Subgroup.index_eq_one.mp hidx
  refine le_antisymm hle fun x hx => ?_
  have hmem : (⟨x, hx⟩ : D) ∈ (I.map D.subtype).subgroupOf D := htop ▸ Subgroup.mem_top _
  exact hmem

private theorem exists_zpowers_eq_stabilizer_of_tame (hF : IsFunctionField K F) (Q : Place K L)
    (htame : (Place.ramificationIdx F Q : K) ≠ 0) :
    ∃ g : L ≃ₐ[F] L, Subgroup.zpowers g = MulAction.stabilizer (L ≃ₐ[F] L) Q ∧
      orderOf g = Place.ramificationIdx F Q := by
  have : Algebra.IsSeparable (Q.restrict K F).ResidueField Q.ResidueField :=
    isSeparable_residueField_of_isAlgClosed hF Q
  have hfin0 : Finite (Place.ramificationGroup F Q 0) :=
    Finite.of_injective (fun g : Place.ramificationGroup F Q 0 => (g : L ≃ₐ[F] L))
      (fun _ _ h => Subtype.ext (Subtype.ext h))
  have hG1 : Place.ramificationGroup F Q 1 = ⊥ := by
    obtain ⟨p, hp⟩ := CharP.exists Q.ResidueField
    rcases CharP.char_is_prime_or_zero Q.ResidueField p with hprime | rfl
    · have : Fact p.Prime := ⟨hprime⟩
      have hndvd : ¬ p ∣ Place.ramificationIdx F Q := fun hdvd => htame <| by
        apply (algebraMap K Q.ResidueField).injective
        rw [map_natCast, map_zero]
        exact (CharP.cast_eq_zero_iff Q.ResidueField p _).mpr hdvd
      exact (Place.ramificationGroup_one_eq_bot_iff_not_dvd_ramificationIdx F Q p).mpr hndvd
    · have : CharZero Q.ResidueField := (CharP.charP_zero_iff_charZero _).mp hp
      have : Finite (Place.ramificationGroup F Q 1) :=
        Finite.of_injective (fun g : Place.ramificationGroup F Q 1 => (g : L ≃ₐ[F] L))
          (fun _ _ h => Subtype.ext (Subtype.ext h))
      exact Place.ramificationGroup_one_eq_bot F Q
  let N := (Place.ramificationGroup F Q 1).subgroupOf (Place.ramificationGroup F Q 0)
  have hN : N = ⊥ := by
    dsimp only [N]
    rw [hG1, Subgroup.bot_subgroupOf]
  have hcyc_q : IsCyclic (Place.ramificationGroup F Q 0 ⧸ N) :=
    Place.isCyclic_quotient_ramificationGroup_one F Q
  obtain ⟨q₀, hq₀⟩ := IsCyclic.exists_generator (α := Place.ramificationGroup F Q 0 ⧸ N)
  obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective q₀
  let ι : Place.ramificationGroup F Q 0 →* L ≃ₐ[F] L :=
    (Q.integers.decompositionSubgroup F).subtype.comp (Place.ramificationGroup F Q 0).subtype
  have hrange : ι.range = MulAction.stabilizer (L ≃ₐ[F] L) Q := by
    rw [← fixingSubgroup_inertiaField_eq_stabilizer hF Q, Place.fixingSubgroup_inertiaField,
      ← Place.ramificationGroup_zero, MonoidHom.range_comp, Subgroup.range_subtype]
  have hstab : Subgroup.zpowers (ι g₀) = MulAction.stabilizer (L ≃ₐ[F] L) Q := by
    refine le_antisymm ?_ ?_
    · rw [Subgroup.zpowers_le, ← hrange]
      exact ⟨g₀, rfl⟩
    · intro σ hσ
      rw [← hrange] at hσ
      obtain ⟨x, rfl⟩ := hσ
      obtain ⟨k, hk⟩ := hq₀ (QuotientGroup.mk x)
      have hmk : QuotientGroup.mk (g₀ ^ k) = (QuotientGroup.mk x : _ ⧸ N) := by
        simpa [map_zpow] using hk
      have hmemN : (g₀ ^ k)⁻¹ * x ∈ N := QuotientGroup.eq.mp hmk
      rw [hN, Subgroup.mem_bot] at hmemN
      have hx : x = g₀ ^ k := inv_mul_eq_one.mp hmemN |>.symm
      rw [hx, map_zpow]
      exact ⟨k, rfl⟩
  refine ⟨ι g₀, hstab, ?_⟩
  rw [← Nat.card_zpowers, hstab, Place.stabilizer_eq_decompositionSubgroup,
    Place.card_decompositionSubgroup F Q, relativeDegree_eq_one_of_isAlgClosed hF Q, mul_one]

private theorem ramificationIdx_eq_of_finset_sup_eq_top (hF : IsFunctionField K F) (Q : Place K L)
    {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (E : ι → IntermediateField F L)
    (hsup : S.sup E = ⊤) {n : ℕ} (hnK : (n : K) ≠ 0)
    (he : ∀ i ∈ S, Place.ramificationIdx F (Q.restrict K (E i)) = n) :
    Place.ramificationIdx F Q = n := by
  have : Algebra.IsSeparable (Q.restrict K F).ResidueField Q.ResidueField :=
    isSeparable_residueField_of_isAlgClosed hF Q
  let rIdx : IntermediateField F L → ℕ :=
    fun M => M.fixingSubgroup.relIndex (Place.inertiaField F Q).fixingSubgroup
  have hrIdx : ∀ M : IntermediateField F L,
      Place.ramificationIdx F (Q.restrict K M) = rIdx M :=
    fun M => Place.ramificationIdx_restrict_eq_relIndex Q M
  have hind : ∀ (T : Finset ι), T.Nonempty →
      (∀ i ∈ T, rIdx (E i) = n) → rIdx (T.sup E) = n := by
    intro T hT
    refine Finset.Nonempty.cons_induction (fun a h => ?_) (fun a s ha hs ih h => ?_) hT
    · rw [Finset.sup_singleton]
      exact h a (Finset.mem_singleton_self a)
    · rw [Finset.sup_cons]
      have ha_eq : rIdx (E a) = n := h a (Finset.mem_cons_self a s)
      have hs_eq : rIdx (s.sup E) = n := ih (fun i hi => h i (Finset.mem_cons_of_mem hi))
      rw [← hrIdx (E a ⊔ s.sup E),
        Place.ramificationIdx_restrict_sup_of_isGalois Q (E a) (s.sup E)
          (by rw [hrIdx, ha_eq]; exact hnK),
        hrIdx (E a), hrIdx (s.sup E), ha_eq, hs_eq, Nat.lcm_self]
  have htop : rIdx (⊤ : IntermediateField F L) = n := by
    rw [← hsup]
    exact hind S hS fun i hi => (hrIdx (E i)).symm.trans (he i hi)
  dsimp only [rIdx] at htop
  have hfix : (⊤ : IntermediateField F L).fixingSubgroup = ⊥ :=
    IntermediateField.fixingSubgroup_top
  rw [hfix, Subgroup.relIndex_bot_left, fixingSubgroup_inertiaField_eq_stabilizer hF Q,
    Place.stabilizer_eq_decompositionSubgroup, Place.card_decompositionSubgroup F Q,
    relativeDegree_eq_one_of_isAlgClosed hF Q, mul_one] at htop
  exact htop

end AbstractTameInertia

section OrbitRamification

private theorem mem_fixingSubgroup_adjoin_simple_iff {F L : Type*} [Field F] [Field L]
    [Algebra F L] (x : L) (σ : L ≃ₐ[F] L) :
    σ ∈ F⟮x⟯.fixingSubgroup ↔ σ x = x := by
  refine ⟨fun h => (IntermediateField.mem_fixingSubgroup_iff _ _).mp h x
    (IntermediateField.mem_adjoin_simple_self F x), fun hx => ?_⟩
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro z hz
  have hle : F⟮x⟯ ≤ IntermediateField.fixedField (Subgroup.zpowers σ) := by
    rw [IntermediateField.adjoin_simple_le_iff]
    intro ⟨h, hh⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
    have hpow : ∀ n : ℕ, (σ ^ n) x = x := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hx]
    have hinv : σ⁻¹ x = x := by
      apply σ.injective
      rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, hx]
    cases k with
    | ofNat n => simpa using hpow n
    | negSucc n =>
      have hpow_inv : ∀ m : ℕ, (σ⁻¹ ^ m) x = x := fun m => by
        induction m with
        | zero => rfl
        | succ m ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hinv]
      simpa [zpow_negSucc, inv_pow] using hpow_inv (n + 1)
  exact hle hz ⟨σ, Subgroup.mem_zpowers σ⟩

/-- **Orbit–Ramification Dictionary**: in a finite Galois extension `L / F` of function fields
over `K = K̄`, given a transitive action of `G ≃* Gal(L/F)` on a set `α` embedded in `L` and
an isomorphism `ex : E₀ ≃ₐ[F] F⟮val x₀⟯`, any tamely ramified place `Q` of `L` yields a
generator `g` of its inertia group and a surjection
`Ψ : α → {P' : Place K E₀ // P' | (Q ∩ F)}` whose fibres are the `⟨g⟩`-orbits and whose
ramification indices equal the `⟨g⟩`-orbit sizes. -/
private theorem orbit_ramification_correspondence
    {K F L E₀ G α : Type*} [Field K] [Field F] [Field L] [Field E₀] [IsAlgClosed K]
    [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
    [Algebra K E₀] [Algebra F E₀] [IsScalarTower K F E₀]
    [FiniteDimensional F L] [IsGalois F L] [FiniteDimensional F E₀]
    [Group G] [MulAction G α] [MulAction.IsPretransitive G α]
    (hF : IsFunctionField K F) (eG : G ≃* (L ≃ₐ[F] L))
    (val : α → L) (hval_inj : Function.Injective val)
    (hval_smul : ∀ (σ : G) (x : α), val (σ • x) = eG σ (val x))
    (x₀ : α) (ex : E₀ ≃ₐ[F] F⟮val x₀⟯)
    (Q : Place K L) (htame : (Place.ramificationIdx F Q : K) ≠ 0) :
    ∃ (g : G) (Ψ : α → Place K E₀),
      orderOf g = Place.ramificationIdx F Q ∧
      (∀ x : α, (Ψ x).restrict K F = Q.restrict K F) ∧
      (∀ P' : Place K E₀, P'.restrict K F = Q.restrict K F → ∃ x : α, Ψ x = P') ∧
      (∀ x₁ x₂ : α, Ψ x₁ = Ψ x₂ ↔
        ∃ h ∈ Subgroup.zpowers g, h • x₁ = x₂) ∧
      (∀ x : α, Place.ramificationIdx F (Ψ x) =
        Nat.card (MulAction.orbit (Subgroup.zpowers g) x)) := by
  obtain ⟨gL, hgL_eq, hgL_ord⟩ := exists_zpowers_eq_stabilizer_of_tame hF Q htame
  let g : G := eG.symm gL
  have hgL : eG g = gL := eG.apply_symm_apply gL
  have hg_ord : orderOf g = Place.ramificationIdx F Q := by
    rw [← orderOf_injective eG.toMonoidHom eG.injective g, MulEquiv.coe_toMonoidHom, hgL, hgL_ord]
  have hmem_zpowers_iff : ∀ h : G, h ∈ Subgroup.zpowers g ↔ eG h • Q = Q := fun h => by
    constructor
    · rintro ⟨k, rfl⟩
      have h1 : eG (g ^ k) ∈ Subgroup.zpowers gL := ⟨k, by rw [map_zpow, hgL]⟩
      rw [hgL_eq] at h1
      exact h1
    · intro hQ
      have h1 : eG h ∈ Subgroup.zpowers gL := hgL_eq.symm ▸ hQ
      obtain ⟨k, hk⟩ := h1
      refine ⟨k, eG.injective ?_⟩
      rw [map_zpow, hgL]
      exact hk
  let Fx := F⟮val x₀⟯
  let exK : E₀ ≃ₐ[K] Fx := ex.restrictScalars K
  let pick : α → G := fun x => Classical.choose (MulAction.exists_smul_eq G x₀ x)
  have hpick : ∀ x : α, pick x • x₀ = x := fun x =>
    Classical.choose_spec (MulAction.exists_smul_eq G x₀ x)
  let Ψ : α → Place K E₀ := fun x =>
    (((eG (pick x))⁻¹ • Q).restrict K Fx).map exK.symm
  have hΨ_of_smul : ∀ (σ : G) (x : α), σ • x₀ = x →
      Ψ x = (((eG σ)⁻¹ • Q).restrict K Fx).map exK.symm := by
    intro σ x hσ
    dsimp only [Ψ]
    congr 1
    let τ : L ≃ₐ[F] L := (eG (pick x))⁻¹ * eG σ
    have hτx₀ : τ (val x₀) = val x₀ := by
      have h1 : ((pick x)⁻¹ * σ) • x₀ = x₀ := by
        rw [mul_smul, hσ, inv_smul_eq_iff, hpick x]
      have h2 := hval_smul ((pick x)⁻¹ * σ) x₀
      rw [h1, map_mul, map_inv] at h2
      exact h2.symm
    have hτfix : ∀ z : Fx, τ z.1 = z.1 := by
      have hmem := (mem_fixingSubgroup_adjoin_simple_iff (val x₀) τ).mpr hτx₀
      exact fun z => (IntermediateField.mem_fixingSubgroup_iff _ _).mp hmem z.1 z.2
    apply Place.integers_injective
    ext z
    rw [Place.mem_integers_restrict_iff, Place.mem_integers_restrict_iff,
      Place.mem_integers_iff_ord_nonneg, Place.mem_integers_iff_ord_nonneg,
      Place.ord_smul, Place.ord_smul]
    have hsymm : ∀ (a : L ≃ₐ[F] L) (w : L), (a⁻¹).symm w = a w := fun a w => rfl
    rw [hsymm, hsymm]
    have hmul : eG σ z.1 = eG (pick x) z.1 := by
      calc
        eG σ z.1 = (eG (pick x) * τ) z.1 := by simp [τ]
        _ = eG (pick x) (τ z.1) := rfl
        _ = eG (pick x) z.1 := by rw [hτfix z]
    change 0 ≤ Q.ord (eG (pick x) z.1) ↔ 0 ≤ Q.ord (eG σ z.1)
    rw [hmul]
  have hΨ_over : ∀ x : α, (Ψ x).restrict K F = Q.restrict K F := by
    intro x
    dsimp only [Ψ]
    rw [Place.restrict_map exK.symm (AlgEquiv.refl (R := K) (A₁ := F))
      (fun c => ex.symm.commutes c), Place.map_refl, Place.restrict_restrict, Place.restrict_smul]
  have hΨ_surj : ∀ P' : Place K E₀,
      P'.restrict K F = Q.restrict K F → ∃ x : α, Ψ x = P' := by
    intro P' hP'
    let R : Place K Fx := P'.map exK
    have hR_over : R.restrict K F = Q.restrict K F := by
      dsimp only [R]
      rw [Place.restrict_map exK (AlgEquiv.refl (R := K) (A₁ := F)) (fun c => ex.commutes c),
        Place.map_refl, hP']
    have hFxFF : IsFunctionField K Fx := hF.finite_extension
    have hLFF : IsFunctionField K L := hF.finite_extension
    obtain ⟨Q', hQ'⟩ := Place.restrict_surjective_of_finiteDimensional (k := K) (k' := K)
      hFxFF hLFF R
    have hQ'' : Q'.restrict K Fx = R := hQ'
    have hQ'_over : Q'.restrict K F = Q.restrict K F := by
      rw [← Place.restrict_restrict (k₀ := K) (F₀ := F) (k₁ := K) (F₁ := Fx),
        hQ'', hR_over]
    obtain ⟨τ, hτ⟩ := Place.exists_smul_eq_of_restrict_eq hQ'_over.symm
    let σ : G := eG.symm τ⁻¹
    refine ⟨σ • x₀, ?_⟩
    rw [hΨ_of_smul σ (σ • x₀) rfl]
    have hσinv : (eG σ)⁻¹ = τ := by
      simp [σ]
    rw [hσinv, hτ, hQ'']
    exact Place.map_symm_map exK P'
  have hΨ_eq_iff : ∀ x₁ x₂ : α,
      Ψ x₁ = Ψ x₂ ↔ ∃ h ∈ Subgroup.zpowers g, h • x₁ = x₂ := by
    intro x₁ x₂
    constructor
    · intro heq
      have hR : ((eG (pick x₁))⁻¹ • Q).restrict K Fx =
          ((eG (pick x₂))⁻¹ • Q).restrict K Fx := by
        have h1 := congrArg (fun P => P.map exK) heq
        simpa only [Ψ, Place.map_map_symm] using h1
      obtain ⟨τ, hτ⟩ := Place.exists_smul_eq_of_restrict_eq hR
      let τF : L ≃ₐ[F] L := τ.restrictScalars F
      have hτ_smul : τF • ((eG (pick x₁))⁻¹ • Q) = (eG (pick x₂))⁻¹ • Q := by
        rw [← hτ]
        exact Place.ext (Valuation.ext fun _ => rfl)
      have hτ_val : τF (val x₀) = val x₀ :=
        τ.commutes ⟨val x₀, IntermediateField.mem_adjoin_simple_self F (val x₀)⟩
      let h : G := pick x₂ * eG.symm τF * (pick x₁)⁻¹
      refine ⟨h, (hmem_zpowers_iff h).mpr ?_, ?_⟩
      · have heGh : eG h = eG (pick x₂) * τF * (eG (pick x₁))⁻¹ := by
          simp [h]
        rw [heGh, mul_smul, mul_smul, hτ_smul, smul_inv_smul]
      · have hτx₀ : eG.symm τF • x₀ = x₀ :=
          hval_inj (by rw [hval_smul, eG.apply_symm_apply, hτ_val])
        calc
          h • x₁ =
              pick x₂ • (eG.symm τF • ((pick x₁)⁻¹ • (pick x₁ • x₀))) := by
            simp only [h, mul_smul, hpick x₁]
          _ = pick x₂ • (eG.symm τF • x₀) := by rw [inv_smul_smul]
          _ = pick x₂ • x₀ := by rw [hτx₀]
          _ = x₂ := hpick x₂
    · rintro ⟨h, hh, rfl⟩
      have hQ : eG h • Q = Q := (hmem_zpowers_iff h).mp hh
      have hsmul : (h * pick x₁) • x₀ = h • x₁ := by rw [mul_smul, hpick x₁]
      rw [hΨ_of_smul (h * pick x₁) (h • x₁) hsmul]
      have hQinv : (eG h)⁻¹ • Q = Q := by
        rw [inv_smul_eq_iff, hQ]
      have hinv : (eG (h * pick x₁))⁻¹ • Q = (eG (pick x₁))⁻¹ • Q := by
        rw [map_mul, mul_inv_rev, mul_smul, hQinv]
      rw [hinv]
  have hΨ_ram : ∀ x : α, Place.ramificationIdx F (Ψ x) =
      Nat.card (MulAction.orbit (Subgroup.zpowers g) x) := by
    intro x
    let σ : G := pick x
    let Q₁ : Place K L := (eG σ)⁻¹ • Q
    have hram1 : Place.ramificationIdx F (Ψ x) = Place.ramificationIdx F (Q₁.restrict K Fx) := by
      dsimp only [Ψ, Q₁]
      exact Place.ramificationIdx_map exK.symm (RingEquiv.refl F) (fun c => ex.symm.commutes c) _
    rw [hram1]
    have : Algebra.IsSeparable (Q₁.restrict K F).ResidueField Q₁.ResidueField :=
      isSeparable_residueField_of_isAlgClosed hF Q₁
    rw [Place.ramificationIdx_restrict_eq_relIndex Q₁ Fx,
      fixingSubgroup_inertiaField_eq_stabilizer hF Q₁]
    set H₁ : Subgroup (L ≃ₐ[F] L) := MulAction.stabilizer (L ≃ₐ[F] L) Q₁
    set H : Subgroup G := Subgroup.zpowers g
    have hconj_mem : ∀ τ : L ≃ₐ[F] L,
        τ ∈ H₁ ↔ eG.symm (eG σ * τ * (eG σ)⁻¹) ∈ H := fun τ => by
      rw [hmem_zpowers_iff, eG.apply_symm_apply]
      change τ • ((eG σ)⁻¹ • Q) = (eG σ)⁻¹ • Q ↔
        (eG σ * τ * (eG σ)⁻¹) • Q = Q
      rw [mul_smul, mul_smul]
      exact ⟨fun h => by rw [h, smul_inv_smul],
        fun h => by rw [← inv_smul_eq_iff]; exact h⟩
    let φ : H₁ ≃* H :=
      { toFun := fun τ => ⟨eG.symm (eG σ * τ.1 * (eG σ)⁻¹), (hconj_mem τ.1).mp τ.2⟩
        invFun := fun h => ⟨(eG σ)⁻¹ * eG h.1 * eG σ, (hconj_mem _).mpr (by
          have : eG σ * ((eG σ)⁻¹ * eG h.1 * eG σ) * (eG σ)⁻¹ = eG h.1 := by group
          rw [this, eG.symm_apply_apply]; exact h.2)⟩
        left_inv := fun τ => by
          apply Subtype.ext
          change (eG σ)⁻¹ * eG (eG.symm (eG σ * τ.1 * (eG σ)⁻¹)) * eG σ = τ.1
          rw [eG.apply_symm_apply]
          group
        right_inv := fun h => by
          apply Subtype.ext
          change eG.symm (eG σ * ((eG σ)⁻¹ * eG h.1 * eG σ) * (eG σ)⁻¹) = h.1
          have : eG σ * ((eG σ)⁻¹ * eG h.1 * eG σ) * (eG σ)⁻¹ = eG h.1 := by group
          rw [this, eG.symm_apply_apply]
        map_mul' := fun τ₁ τ₂ => by
          apply Subtype.ext
          change eG.symm (eG σ * (τ₁.1 * τ₂.1) * (eG σ)⁻¹) =
            eG.symm (eG σ * τ₁.1 * (eG σ)⁻¹) * eG.symm (eG σ * τ₂.1 * (eG σ)⁻¹)
          have hmul : eG σ * (τ₁.1 * τ₂.1) * (eG σ)⁻¹ =
              (eG σ * τ₁.1 * (eG σ)⁻¹) * (eG σ * τ₂.1 * (eG σ)⁻¹) := by group
          rw [hmul, map_mul] }
    have hmap_eq : (Fx.fixingSubgroup.subgroupOf H₁).map φ.toMonoidHom =
        MulAction.stabilizer H x := by
      ext ⟨h, hh⟩
      simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulAction.mem_stabilizer_iff]
      constructor
      · rintro ⟨⟨τ, hτ⟩, hτfix, heq⟩
        have hτx₀ : τ (val x₀) = val x₀ :=
          (mem_fixingSubgroup_adjoin_simple_iff (val x₀) τ).mp hτfix
        have hh_eq : eG h = eG σ * τ * (eG σ)⁻¹ := by
          have := congrArg (fun z : H => eG z.1) heq
          simpa [φ] using this.symm
        apply hval_inj
        change val (h • x) = val x
        rw [hval_smul, hh_eq, ← hpick x, hval_smul]
        have hcancel : (eG σ)⁻¹ (eG σ (val x₀)) = val x₀ := by
          rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
        change eG σ (τ ((eG σ)⁻¹ (eG σ (val x₀)))) = eG σ (val x₀)
        rw [hcancel, hτx₀]
      · intro hhx
        refine ⟨φ.symm ⟨h, hh⟩, ?_, φ.apply_symm_apply _⟩
        rw [mem_fixingSubgroup_adjoin_simple_iff]
        change ((eG σ)⁻¹ * eG h * eG σ) (val x₀) = val x₀
        have h1 : eG h (eG σ (val x₀)) = eG σ (val x₀) := by
          have h2 : val (h • x) = val x := congrArg val hhx
          rw [hval_smul, ← hpick x, hval_smul] at h2
          exact h2
        change (eG σ)⁻¹ (eG h (eG σ (val x₀))) = val x₀
        rw [h1, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    rw [Subgroup.relIndex, ← Subgroup.index_map_equiv (Fx.fixingSubgroup.subgroupOf H₁) φ]
    change ((Fx.fixingSubgroup.subgroupOf H₁).map φ.toMonoidHom).index = _
    rw [hmap_eq, Nat.card_congr (MulAction.orbitEquivQuotientStabilizer H x)]
    rfl
  exact ⟨g, Ψ, hg_ord, hΨ_over, hΨ_surj, hΨ_eq_iff, hΨ_ram⟩

end OrbitRamification

section MonodromyRamification

variable {K : Type*} [Field K] {f : K[X]}

private theorem restrict_infty_eq_map_baseFieldEquiv (hdeg : 1 ≤ f.natDegree)
    [FiniteDimensional (baseField f) (RatFunc K)] :
    (Place.infty K).restrict K (baseField f) = (Place.infty K).map (baseFieldEquiv hdeg) := by
  let e := baseFieldEquiv hdeg
  have hlt : (((Place.infty K).restrict K (baseField f)).map e.symm).ord RatFunc.X < 0 := by
    rw [Place.ord_map, AlgEquiv.symm_symm]
    have hord := Place.ord_algebraMap_restrict K (baseField f) (Place.infty K) (e RatFunc.X)
    change (Place.infty K).ord (e RatFunc.X : RatFunc K) = _ at hord
    rw [baseFieldEquiv_X hdeg, Place.ord_infty, RatFunc.intDegree_polynomial] at hord
    have hpos : (0 : ℤ) < Place.ramificationIdx (baseField f) (Place.infty K) :=
      by exact_mod_cast Place.ramificationIdx_pos (baseField f) (Place.infty K)
    nlinarith
  have h1 : ((Place.infty K).restrict K (baseField f)).map e.symm = Place.infty K :=
    Place.X_notMem_integers_iff_eq_infty.mp (by
      rw [Place.mem_integers_iff_ord_nonneg, not_le]; exact hlt)
  calc (Place.infty K).restrict K (baseField f)
      = (((Place.infty K).restrict K (baseField f)).map e.symm).map e :=
        (Place.map_map_symm e _).symm
    _ = (Place.infty K).map e := by rw [h1]

private theorem ramificationIdx_infty_baseField (hdeg : 1 ≤ f.natDegree)
    [FiniteDimensional (baseField f) (RatFunc K)] :
    Place.ramificationIdx (baseField f) (Place.infty K) = f.natDegree := by
  let e := baseFieldEquiv hdeg
  have hord := Place.ord_algebraMap_restrict K (baseField f) (Place.infty K) (e RatFunc.X)
  change (Place.infty K).ord (e RatFunc.X : RatFunc K) = _ at hord
  rw [baseFieldEquiv_X hdeg, Place.ord_infty, RatFunc.intDegree_polynomial,
    restrict_infty_eq_map_baseFieldEquiv hdeg, Place.ord_map_apply, Place.ord_infty,
    RatFunc.intDegree_X] at hord
  omega

private theorem eq_infty_of_restrict_eq_restrict_infty (hdeg : 1 ≤ f.natDegree)
    [FiniteDimensional (baseField f) (RatFunc K)] {P : Place K (RatFunc K)}
    (hP : P.restrict K (baseField f) = (Place.infty K).restrict K (baseField f)) :
    P = Place.infty K := by
  rcases Place.eq_infty_or_exists_eq_adicOfIrreducible P with rfl | ⟨q, hq, rfl⟩
  · rfl
  · exfalso
    let e := baseFieldEquiv hdeg
    have hord := Place.ord_algebraMap_restrict K (baseField f) (Place.adicOfIrreducible hq)
      (e RatFunc.X)
    change (Place.adicOfIrreducible hq).ord (e RatFunc.X : RatFunc K) = _ at hord
    rw [baseFieldEquiv_X hdeg, hP, restrict_infty_eq_map_baseFieldEquiv hdeg, Place.ord_map_apply,
      Place.ord_infty, RatFunc.intDegree_X, Place.ord_adicOfIrreducible_algebraMap hq] at hord
    have hpos : (0 : ℤ) < Place.ramificationIdx (baseField f) (Place.adicOfIrreducible hq) :=
      by exact_mod_cast Place.ramificationIdx_pos (baseField f) (Place.adicOfIrreducible hq)
    have hnn : (0 : ℤ) ≤ (multiplicity q f : ℤ) := Nat.cast_nonneg _
    nlinarith

private theorem baseFieldEquiv_X_sub_C (hdeg : 1 ≤ f.natDegree) (c : K) :
    (baseFieldEquiv hdeg (RatFunc.X - RatFunc.C c) : RatFunc K) =
      algebraMap K[X] (RatFunc K) (f - C c) := by
  rw [map_sub, map_sub, AddSubgroupClass.coe_sub, baseFieldEquiv_X hdeg, RatFunc.algebraMap_C]
  congr 1
  rw [← RatFunc.algebraMap_eq_C, AlgEquiv.commutes]
  rfl

variable [IsAlgClosed K]

private theorem restrict_adic_eq_iff_eval_eq (hdeg : 1 ≤ f.natDegree)
    [FiniteDimensional (baseField f) (RatFunc K)] (c : K) (P : Place K (RatFunc K)) :
    P.restrict K (baseField f) =
      (Place.adicOfIrreducible (irreducible_X_sub_C c)).map (baseFieldEquiv hdeg) ↔
    ∃ r : K, f.eval r = c ∧ P = Place.adicOfIrreducible (irreducible_X_sub_C r) := by
  classical
  let e := baseFieldEquiv hdeg
  let Pc : Place K (baseField f) :=
    (Place.adicOfIrreducible (irreducible_X_sub_C c)).map e
  have hf_sub_ne : f - C c ≠ 0 := by
    intro h0
    have hf : f = C c := sub_eq_zero.mp h0
    rw [hf, natDegree_C] at hdeg
    omega
  constructor
  · intro hP
    have hord := Place.ord_algebraMap_restrict K (baseField f) P (e (RatFunc.X - RatFunc.C c))
    change P.ord (e (RatFunc.X - RatFunc.C c) : RatFunc K) = _ at hord
    rw [baseFieldEquiv_X_sub_C hdeg c, hP, Place.ord_map_apply,
      Place.ord_adicOfIrreducible_X_sub_C_self] at hord
    have hpos : (0 : ℤ) < P.ord (algebraMap K[X] (RatFunc K) (f - C c)) := by
      have hrpos : (0 : ℤ) < Place.ramificationIdx (baseField f) P :=
        by exact_mod_cast Place.ramificationIdx_pos (baseField f) P
      omega
    have hP_deg : P.degree = 1 :=
      Place.degree_eq_one_of_isAlgClosed_of_isFunctionField P (IsFunctionField.ratFunc K)
    rcases Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C hP_deg with rfl | ⟨r, rfl⟩
    · rw [Place.ord_infty, RatFunc.intDegree_polynomial] at hpos
      have hdeg_sub : (f - C c).natDegree = f.natDegree := by
        rw [natDegree_sub_C]
      omega
    · rw [Place.ord_adicOfIrreducible_algebraMap (irreducible_X_sub_C r)] at hpos
      have hrm : 0 < (f - C c).rootMultiplicity r := by
        rw [rootMultiplicity_eq_multiplicity]
        simp only [hf_sub_ne, ↓reduceIte]
        exact_mod_cast hpos
      have hroot : (f - C c).IsRoot r := (rootMultiplicity_pos hf_sub_ne).mp hrm
      rw [IsRoot.def, eval_sub, eval_C, sub_eq_zero] at hroot
      exact ⟨r, hroot, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    let Pr : Place K (RatFunc K) := Place.adicOfIrreducible (irreducible_X_sub_C r)
    have hroot : (f - C c).IsRoot r := by rw [IsRoot.def, eval_sub, eval_C, hr, sub_self]
    have hrm_pos : 0 < (f - C c).rootMultiplicity r := (rootMultiplicity_pos hf_sub_ne).mpr hroot
    have hord_Pr : 0 < Pr.ord (algebraMap K[X] (RatFunc K) (f - C c)) := by
      rw [Place.ord_adicOfIrreducible_algebraMap (irreducible_X_sub_C r)]
      rw [rootMultiplicity_eq_multiplicity] at hrm_pos
      simp only [hf_sub_ne, ↓reduceIte] at hrm_pos
      exact_mod_cast hrm_pos
    have hord_base : 0 < ((Pr.restrict K (baseField f)).map e.symm).ord
        (RatFunc.X - RatFunc.C c) := by
      rw [Place.ord_map, AlgEquiv.symm_symm]
      have hord := Place.ord_algebraMap_restrict K (baseField f) Pr (e (RatFunc.X - RatFunc.C c))
      change Pr.ord (e (RatFunc.X - RatFunc.C c) : RatFunc K) = _ at hord
      rw [baseFieldEquiv_X_sub_C hdeg c] at hord
      have hrpos : (0 : ℤ) < Place.ramificationIdx (baseField f) Pr :=
        by exact_mod_cast Place.ramificationIdx_pos (baseField f) Pr
      nlinarith
    have h1 := Place.ord_X_sub_C_pos_iff.mp hord_base
    rw [← h1, Place.map_map_symm]

private theorem ramificationIdx_adic_eq_rootMultiplicity (hdeg : 1 ≤ f.natDegree)
    [FiniteDimensional (baseField f) (RatFunc K)] {c r : K} (hr : f.eval r = c) :
    Place.ramificationIdx (baseField f) (Place.adicOfIrreducible (irreducible_X_sub_C r)) =
      (f - C c).rootMultiplicity r := by
  classical
  let e := baseFieldEquiv hdeg
  let Pr : Place K (RatFunc K) := Place.adicOfIrreducible (irreducible_X_sub_C r)
  have hf_sub_ne : f - C c ≠ 0 := by
    intro h0
    have hf : f = C c := sub_eq_zero.mp h0
    rw [hf, natDegree_C] at hdeg
    omega
  have hrestrict : Pr.restrict K (baseField f) =
      (Place.adicOfIrreducible (irreducible_X_sub_C c)).map e :=
    (restrict_adic_eq_iff_eval_eq hdeg c Pr).mpr ⟨r, hr, rfl⟩
  have hord := Place.ord_algebraMap_restrict K (baseField f) Pr (e (RatFunc.X - RatFunc.C c))
  change Pr.ord (e (RatFunc.X - RatFunc.C c) : RatFunc K) = _ at hord
  rw [baseFieldEquiv_X_sub_C hdeg c, hrestrict, Place.ord_map_apply,
    Place.ord_adicOfIrreducible_X_sub_C_self, mul_one,
    Place.ord_adicOfIrreducible_algebraMap (irreducible_X_sub_C r)] at hord
  rw [rootMultiplicity_eq_multiplicity]
  simp only [hf_sub_ne, ↓reduceIte]
  exact_mod_cast hord.symm

private theorem isScalarTower_algebra_toSMul {k F L : Type*} [Field k] [Field F] [Field L]
    [Algebra k F] [Algebra k L] [Algebra F L]
    (h : ∀ x : k, algebraMap F L (algebraMap k F x) = algebraMap k L x) :
    IsScalarTower k F L :=
  IsScalarTower.of_algebraMap_eq fun x => (h x).symm

private theorem sup_adjoin_rootSet_eq_top {F : Type*} [Field F] (p : F[X])
    [Fintype (p.rootSet p.SplittingField)] :
    (Finset.univ : Finset (p.rootSet p.SplittingField)).sup
      (fun x : p.rootSet p.SplittingField => F⟮(x : p.SplittingField)⟯) = ⊤ := by
  let L := p.SplittingField
  let E : p.rootSet L → IntermediateField F L := fun x => F⟮(x : L)⟯
  let S : IntermediateField F L := (Finset.univ : Finset (p.rootSet L)).sup E
  refine top_unique fun z _ => ?_
  have hmem : z ∈ (⊤ : Subalgebra F L) := Algebra.mem_top
  rw [← SplittingField.adjoin_rootSet p] at hmem
  have hle : Algebra.adjoin F (p.rootSet L) ≤ S.toSubalgebra := by
    rw [Algebra.adjoin_le_iff]
    intro r hr
    have hle_x : E ⟨r, hr⟩ ≤ S := Finset.le_sup (Finset.mem_univ (⟨r, hr⟩ : p.rootSet L))
    exact hle_x (IntermediateField.mem_adjoin_simple_self F r)
  exact hle hmem

private theorem exists_cycle_of_monodromy_aux (hdeg : 2 ≤ f.natDegree)
    (hnK : (f.natDegree : K) ≠ 0)
    [Algebra K (monodromyPoly f).SplittingField]
    (hcomp : ∀ x : K, algebraMap (baseField f) (monodromyPoly f).SplittingField
      (algebraMap K (baseField f) x) = algebraMap K (monodromyPoly f).SplittingField x) :
    ∃ σ : (monodromyPoly f).Gal,
      (MulAction.toPermHom (monodromyPoly f).Gal
        ((monodromyPoly f).rootSet (monodromyPoly f).SplittingField) σ).IsCycle ∧
      ∀ x : (monodromyPoly f).rootSet (monodromyPoly f).SplittingField, σ • x ≠ x := by
  classical
  have hdeg1 : 1 ≤ f.natDegree := by omega
  let _ := isScalarTower_algebra_toSMul hcomp
  let α := (monodromyPoly f).rootSet (monodromyPoly f).SplittingField
  have hFF_F : IsFunctionField K (baseField f) := isFunctionField_baseField hdeg1
  let _ : FiniteDimensional (baseField f) (RatFunc K) := finiteDimensional_baseField_ratFunc hdeg1
  let _ : IsGalois (baseField f) (monodromyPoly f).SplittingField :=
    isGalois_splittingField hdeg1 hnK
  let _ : MulAction.IsPretransitive (monodromyPoly f).Gal α :=
    isPretransitive_gal_rootSet hdeg1
  have hFF_L : IsFunctionField K (monodromyPoly f).SplittingField := hFF_F.finite_extension
  let P_inf : Place K (baseField f) := (Place.infty K).restrict K (baseField f)
  obtain ⟨Q_inf, hQ_inf⟩ := Place.restrict_surjective_of_finiteDimensional (k := K) (k' := K)
    hFF_F hFF_L P_inf
  have hQ_inf' : Q_inf.restrict K (baseField f) = P_inf := hQ_inf
  obtain ⟨x₀⟩ := nonempty_rootSet_monodromyPoly hdeg1 hnK
  let _ : Fintype α := Fintype.ofFinite α
  have hsup : (Finset.univ : Finset α).sup
      (fun x : α => (baseField f)⟮(x : (monodromyPoly f).SplittingField)⟯) = ⊤ :=
    sup_adjoin_rootSet_eq_top (monodromyPoly f)
  have hram_each : ∀ x : α, x ∈ (Finset.univ : Finset α) →
      Place.ramificationIdx (baseField f)
        (Q_inf.restrict K (baseField f)⟮(x : (monodromyPoly f).SplittingField)⟯) =
      f.natDegree := by
    intro x _
    let ex := adjoinRootEquiv hdeg1 x
    let R : Place K (RatFunc K) :=
      (Q_inf.restrict K (baseField f)⟮(x : (monodromyPoly f).SplittingField)⟯).map
        (ex.symm.restrictScalars K)
    have hR_over : R.restrict K (baseField f) = P_inf := by
      dsimp only [R]
      rw [Place.restrict_map (ex.symm.restrictScalars K)
        (AlgEquiv.refl (R := K) (A₁ := baseField f))
        (fun c => ex.symm.commutes c), Place.map_refl, Place.restrict_restrict, hQ_inf']
    have hR_inf : R = Place.infty K := eq_infty_of_restrict_eq_restrict_infty hdeg1 hR_over
    have hram_eq : Place.ramificationIdx (baseField f)
          (Q_inf.restrict K (baseField f)⟮(x : (monodromyPoly f).SplittingField)⟯) =
        Place.ramificationIdx (baseField f) R :=
      (Place.ramificationIdx_map (ex.symm.restrictScalars K) (RingEquiv.refl (baseField f))
        (fun c => ex.symm.commutes c) _).symm
    rw [hram_eq, hR_inf]
    exact ramificationIdx_infty_baseField hdeg1
  have hram_Q : Place.ramificationIdx (baseField f) Q_inf = f.natDegree :=
    ramificationIdx_eq_of_finset_sup_eq_top hFF_F Q_inf Finset.univ ⟨x₀, Finset.mem_univ x₀⟩
      (fun x : α => (baseField f)⟮(x : (monodromyPoly f).SplittingField)⟯) hsup hnK hram_each
  obtain ⟨σ, Ψ, _, hΨ_over, _, hΨ_eq_iff, hΨ_ram⟩ :=
    orbit_ramification_correspondence hFF_F (MulEquiv.refl (monodromyPoly f).Gal)
      (val := fun x : α => (x : (monodromyPoly f).SplittingField)) Subtype.val_injective
      (fun _ _ => rfl) x₀ (adjoinRootEquiv hdeg1 x₀) Q_inf (by rw [hram_Q]; exact hnK)
  have hΨ_inf : ∀ x : α, Ψ x = Place.infty K := fun x =>
    eq_infty_of_restrict_eq_restrict_infty hdeg1 ((hΨ_over x).trans hQ_inf')
  have hno_fix : ∀ x : α, σ • x ≠ x := by
    intro x hfix
    have hcard : Nat.card (MulAction.orbit (Subgroup.zpowers σ) x) = f.natDegree := by
      rw [← hΨ_ram x, hΨ_inf x, ramificationIdx_infty_baseField hdeg1]
    have horb_sub : ∀ y : MulAction.orbit (Subgroup.zpowers σ) x,
        y = ⟨x, MulAction.mem_orbit_self x⟩ := by
      rintro ⟨y, ⟨⟨h, hh⟩, rfl⟩⟩
      apply Subtype.ext
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
      have hpow : ∀ n : ℕ, (σ ^ n) • x = x := fun n => by
        induction n with
        | zero => exact one_smul _ x
        | succ n ih => rw [pow_succ', mul_smul, ih, hfix]
      have hinv : σ⁻¹ • x = x := by rw [inv_smul_eq_iff, hfix]
      cases k with
      | ofNat n => simpa using hpow n
      | negSucc n =>
        have hpow_inv : ∀ m : ℕ, (σ⁻¹ ^ m) • x = x := fun m => by
          induction m with
          | zero => exact one_smul _ x
          | succ m ih => rw [pow_succ', mul_smul, ih, hinv]
        simpa [zpow_negSucc, inv_pow] using hpow_inv (n + 1)
    let _ : Unique (MulAction.orbit (Subgroup.zpowers σ) x) :=
      { default := ⟨x, MulAction.mem_orbit_self x⟩
        uniq := horb_sub }
    have h1 : Nat.card (MulAction.orbit (Subgroup.zpowers σ) x) = 1 := Nat.card_unique
    omega
  refine ⟨σ, ⟨x₀, hno_fix x₀, fun y _ => ?_⟩, hno_fix⟩
  have hsame : ∃ h ∈ Subgroup.zpowers σ, h • x₀ = y :=
    (hΨ_eq_iff x₀ y).mp ((hΨ_inf x₀).trans (hΨ_inf y).symm)
  obtain ⟨h, hh, rfl⟩ := hsame
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
  refine ⟨k, ?_⟩
  rw [← map_zpow]
  rfl

private theorem exists_cycle_of_monodromy (hdeg : 2 ≤ f.natDegree)
    (hnK : (f.natDegree : K) ≠ 0) :
    ∃ σ : (monodromyPoly f).Gal,
      (MulAction.toPermHom (monodromyPoly f).Gal
        ((monodromyPoly f).rootSet (monodromyPoly f).SplittingField) σ).IsCycle ∧
      ∀ x : (monodromyPoly f).rootSet (monodromyPoly f).SplittingField, σ • x ≠ x :=
  @exists_cycle_of_monodromy_aux K _ f _ hdeg hnK
    (Algebra.compHom _ (algebraMap K (baseField f))) (fun _ => rfl)

private theorem exists_inertia_generator_at_value_aux (hdeg : 1 ≤ f.natDegree)
    (hnK : (f.natDegree : K) ≠ 0)
    (hG : (Nat.card (monodromyPoly f).Gal : K) ≠ 0) (c : K)
    [Algebra K (monodromyPoly f).SplittingField]
    (hcomp : ∀ x : K, algebraMap (baseField f) (monodromyPoly f).SplittingField
      (algebraMap K (baseField f) x) = algebraMap K (monodromyPoly f).SplittingField x) :
    ∃ (g : (monodromyPoly f).Gal)
      (ψ : (monodromyPoly f).rootSet (monodromyPoly f).SplittingField → K),
      (∀ x, f.eval (ψ x) = c) ∧
      (∀ r : K, f.eval r = c → ∃ x, ψ x = r) ∧
      (∀ x₁ x₂, ψ x₁ = ψ x₂ ↔ ∃ h ∈ Subgroup.zpowers g, h • x₁ = x₂) ∧
      (∀ x, (f - C c).rootMultiplicity (ψ x) =
        Nat.card (MulAction.orbit (Subgroup.zpowers g) x)) := by
  let _ := isScalarTower_algebra_toSMul hcomp
  let α := (monodromyPoly f).rootSet (monodromyPoly f).SplittingField
  have hFF_F : IsFunctionField K (baseField f) := isFunctionField_baseField hdeg
  let _ : FiniteDimensional (baseField f) (RatFunc K) := finiteDimensional_baseField_ratFunc hdeg
  let _ : IsGalois (baseField f) (monodromyPoly f).SplittingField :=
    isGalois_splittingField hdeg hnK
  let _ : MulAction.IsPretransitive (monodromyPoly f).Gal α :=
    isPretransitive_gal_rootSet hdeg
  have hFF_L : IsFunctionField K (monodromyPoly f).SplittingField := hFF_F.finite_extension
  let Pc : Place K (baseField f) :=
    (Place.adicOfIrreducible (irreducible_X_sub_C c)).map (baseFieldEquiv hdeg)
  obtain ⟨Qc, hQc⟩ := Place.restrict_surjective_of_finiteDimensional (k := K) (k' := K)
    hFF_F hFF_L Pc
  have hQc' : Qc.restrict K (baseField f) = Pc := hQc
  have htame : (Place.ramificationIdx (baseField f) Qc : K) ≠ 0 := by
    have hdvd : Place.ramificationIdx (baseField f) Qc ∣ Nat.card (monodromyPoly f).Gal := by
      have hcard_D : Nat.card (Qc.integers.decompositionSubgroup (baseField f)) =
          Place.ramificationIdx (baseField f) Qc := by
        rw [Place.card_decompositionSubgroup (baseField f) Qc,
          relativeDegree_eq_one_of_isAlgClosed hFF_F Qc, mul_one]
      rw [← hcard_D]
      exact Subgroup.card_subgroup_dvd_card _
    intro h0
    obtain ⟨m, hm⟩ := hdvd
    apply hG
    rw [hm, Nat.cast_mul, h0, zero_mul]
  obtain ⟨x₀⟩ := nonempty_rootSet_monodromyPoly hdeg hnK
  obtain ⟨g, Ψ, _, hΨ_over, hΨ_surj, hΨ_eq_iff, hΨ_ram⟩ :=
    orbit_ramification_correspondence hFF_F (MulEquiv.refl (monodromyPoly f).Gal)
      (val := fun x : α => (x : (monodromyPoly f).SplittingField)) Subtype.val_injective
      (fun _ _ => rfl) x₀ (adjoinRootEquiv hdeg x₀) Qc htame
  have hΨ_exists : ∀ x : α, ∃ r : K, f.eval r = c ∧
      Ψ x = Place.adicOfIrreducible (irreducible_X_sub_C r) := fun x =>
    (restrict_adic_eq_iff_eval_eq hdeg c (Ψ x)).mp ((hΨ_over x).trans hQc')
  let ψ : α → K := fun x => Classical.choose (hΨ_exists x)
  have hψ_eval : ∀ x : α, f.eval (ψ x) = c := fun x =>
    (Classical.choose_spec (hΨ_exists x)).1
  have hψ_place : ∀ x : α,
      Ψ x = Place.adicOfIrreducible (irreducible_X_sub_C (ψ x)) := fun x =>
    (Classical.choose_spec (hΨ_exists x)).2
  refine ⟨g, ψ, hψ_eval, ?_, ?_, ?_⟩
  · intro r hr
    let Pr : Place K (RatFunc K) := Place.adicOfIrreducible (irreducible_X_sub_C r)
    have hPr_over : Pr.restrict K (baseField f) = Qc.restrict K (baseField f) := by
      rw [hQc']
      exact (restrict_adic_eq_iff_eval_eq hdeg c Pr).mpr ⟨r, hr, rfl⟩
    obtain ⟨x, hx⟩ := hΨ_surj Pr hPr_over
    refine ⟨x, Place.adicOfIrreducible_X_sub_C_injective ?_⟩
    dsimp only
    rw [← hψ_place x, hx]
  · intro x₁ x₂
    rw [← hΨ_eq_iff x₁ x₂, hψ_place x₁, hψ_place x₂]
    exact ⟨fun h => by rw [h], fun h => Place.adicOfIrreducible_X_sub_C_injective h⟩
  · intro x
    rw [← hΨ_ram x, hψ_place x]
    exact (ramificationIdx_adic_eq_rootMultiplicity hdeg (hψ_eval x)).symm

private theorem exists_inertia_generator_at_value (hdeg : 1 ≤ f.natDegree)
    (hnK : (f.natDegree : K) ≠ 0)
    (hG : (Nat.card (monodromyPoly f).Gal : K) ≠ 0) (c : K) :
    ∃ (g : (monodromyPoly f).Gal)
      (ψ : (monodromyPoly f).rootSet (monodromyPoly f).SplittingField → K),
      (∀ x, f.eval (ψ x) = c) ∧
      (∀ r : K, f.eval r = c → ∃ x, ψ x = r) ∧
      (∀ x₁ x₂, ψ x₁ = ψ x₂ ↔ ∃ h ∈ Subgroup.zpowers g, h • x₁ = x₂) ∧
      (∀ x, (f - C c).rootMultiplicity (ψ x) =
        Nat.card (MulAction.orbit (Subgroup.zpowers g) x)) :=
  @exists_inertia_generator_at_value_aux K _ f _ hdeg hnK hG c
    (Algebra.compHom _ (algebraMap K (baseField f))) (fun _ => rfl)

end MonodromyRamification

section PrimeDegreeClassification

private theorem natCast_ne_zero_of_ringChar_lt {K : Type*} [Field K] {n k : ℕ}
    (hchar : ringChar K = 0 ∨ n < ringChar K) (hk0 : 0 < k) (hkn : k ≤ n) :
    (k : K) ≠ 0 := by
  intro hk
  rcases hchar with h0 | hlt
  · have hcz : CharZero K := (CharP.charP_zero_iff_charZero K).mp (h0 ▸ ringChar.charP K)
    exact absurd (Nat.cast_eq_zero.mp hk) (by omega)
  · have hdvd : ringChar K ∣ k := (ringChar.spec K k).mp hk
    have hle := Nat.le_of_dvd hk0 hdvd
    omega

private theorem natCast_ne_zero_of_dvd_mul {K : Type*} [Field K] {p m : ℕ}
    (hp2 : 2 ≤ p) (hchar : ringChar K = 0 ∨ p < ringChar K) (hm0 : m ≠ 0)
    (hdvd : m ∣ p * (p - 1)) :
    (m : K) ≠ 0 := by
  intro hm
  rcases hchar with h0 | hlt
  · have hcz : CharZero K := (CharP.charP_zero_iff_charZero K).mp (h0 ▸ ringChar.charP K)
    exact hm0 (Nat.cast_eq_zero.mp hm)
  · have hq_prime : (ringChar K).Prime :=
      (CharP.char_is_prime_or_zero K (ringChar K)).resolve_right (by omega)
    have hq_dvd_m : ringChar K ∣ m := (ringChar.spec K m).mp hm
    have hq_dvd : ringChar K ∣ p * (p - 1) := dvd_trans hq_dvd_m hdvd
    rcases hq_prime.dvd_mul.mp hq_dvd with h1 | h2
    · have := Nat.le_of_dvd (by omega) h1
      omega
    · have := Nat.le_of_dvd (by omega) h2
      omega

/-- Elementary derivative root multiplicity lemma: if `m = rootMultiplicity r (f - C (f.eval r))`
satisfies `1 ≤ m` and `(m : K) ≠ 0`, then `f.derivative.rootMultiplicity r = m - 1`. -/
private theorem rootMultiplicity_derivative_eq {K : Type*} [Field K] (f : K[X]) (r : K)
    (hf : 1 ≤ f.natDegree)
    (hmK : ((f - C (f.eval r)).rootMultiplicity r : K) ≠ 0) :
    f.derivative.rootMultiplicity r = (f - C (f.eval r)).rootMultiplicity r - 1 := by
  set g : K[X] := f - C (f.eval r)
  set m : ℕ := g.rootMultiplicity r
  have hg0 : g ≠ 0 := by
    intro h0
    have heq : f = C (f.eval r) := sub_eq_zero.mp h0
    rw [heq, natDegree_C] at hf
    omega
  have hm1 : 1 ≤ m := by
    have hrt : g.IsRoot r := by simp [g, IsRoot.def]
    exact (rootMultiplicity_pos hg0).mpr hrt
  have hderiv : f.derivative = g.derivative := by
    simp [g, derivative_sub, derivative_C]
  rw [hderiv]
  obtain ⟨q, hq⟩ := pow_rootMultiplicity_dvd g r
  change g = (X - C r) ^ m * q at hq
  have hq_not_dvd : ¬ (X - C r) ∣ q := by
    intro hdvd
    obtain ⟨q', rfl⟩ := hdvd
    have hdvd_succ : (X - C r) ^ (m + 1) ∣ g := by
      refine ⟨q', ?_⟩
      rw [hq, pow_succ]
      ring
    have hle : m + 1 ≤ m := (le_rootMultiplicity_iff hg0).mpr hdvd_succ
    omega
  have hq_eval : q.eval r ≠ 0 := fun h0 => hq_not_dvd (dvd_iff_isRoot.mpr h0)
  have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm1
  have hderiv_pow : ((X - C r) ^ m).derivative = C (m : K) * (X - C r) ^ (m - 1) := by
    rw [derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one]
  have hderiv_g : g.derivative =
      (X - C r) ^ (m - 1) * (C (m : K) * q + (X - C r) * q.derivative) := by
    rw [hq, derivative_mul, hderiv_pow]
    conv_lhs =>
      rhs
      rw [← hm_eq, pow_succ]
    ring
  set h : K[X] := C (m : K) * q + (X - C r) * q.derivative
  have hh_eval : h.eval r ≠ 0 := by
    simp only [h, eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, zero_mul, add_zero]
    exact mul_ne_zero hmK hq_eval
  have hh0 : h ≠ 0 := fun h0 => hh_eval (by simp [h0])
  have hpow0 : (X - C r) ^ (m - 1) ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero r)
  have hprod0 : (X - C r) ^ (m - 1) * h ≠ 0 := mul_ne_zero hpow0 hh0
  have hh_mult : h.rootMultiplicity r = 0 :=
    rootMultiplicity_eq_zero_iff.mpr fun hroot => absurd hroot hh_eval
  rw [hderiv_g, rootMultiplicity_mul hprod0, rootMultiplicity_X_sub_C_pow, hh_mult, add_zero]

private theorem natDegree_derivative_eq_of_ne_zero {K : Type*} [Field K] {f : K[X]}
    (hdeg : 1 ≤ f.natDegree) (hnK : (f.natDegree : K) ≠ 0) :
    f.derivative.natDegree = f.natDegree - 1 := by
  have hf0 : f ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hdeg; omega
  have hcoeff : f.derivative.coeff (f.natDegree - 1) ≠ 0 := by
    rw [coeff_derivative, Nat.sub_add_cancel hdeg, coeff_natDegree]
    have hcast : ((f.natDegree - 1 : ℕ) : K) + 1 = (f.natDegree : K) := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel hdeg]
    rw [hcast]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hf0) hnK
  exact le_antisymm (natDegree_derivative_le f) (le_natDegree_of_ne_zero hcoeff)

private theorem eq_leadingCoeff_mul_X_sub_C_pow_of_rootMultiplicity {K : Type*} [Field K]
    {g : K[X]} {r : K} (hg0 : g ≠ 0) (hm : g.rootMultiplicity r = g.natDegree) :
    g = C g.leadingCoeff * (X - C r) ^ g.natDegree := by
  obtain ⟨q, hq⟩ := pow_rootMultiplicity_dvd g r
  rw [hm] at hq
  have hpow_monic : ((X - C r) ^ g.natDegree).Monic := (monic_X_sub_C r).pow g.natDegree
  have hq0 : q ≠ 0 := fun h0 => hg0 (by rw [hq, h0, mul_zero])
  have hdeg_mul := natDegree_mul hpow_monic.ne_zero hq0
  rw [← hq, (monic_X_sub_C r).natDegree_pow g.natDegree, natDegree_X_sub_C, mul_one] at hdeg_mul
  have hqdeg : q.natDegree = 0 := by omega
  have hqC : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero hqdeg
  have hlc := congrArg leadingCoeff hq
  rw [leadingCoeff_mul, hpow_monic.leadingCoeff, one_mul, hqC, leadingCoeff_C] at hlc
  calc g = (X - C r) ^ g.natDegree * q := hq
    _ = q * (X - C r) ^ g.natDegree := mul_comm _ _
    _ = C g.leadingCoeff * (X - C r) ^ g.natDegree := by rw [hqC, ← hlc]

private theorem eq_leadingCoeff_mul_linear_mul_sq {K : Type*} [Field K] [IsAlgClosed K]
    {g : K[X]} (hg0 : g ≠ 0) {r₀ : K} {T : Finset K}
    (hr₀_notMem : r₀ ∉ T)
    (hr₀_mult : g.rootMultiplicity r₀ = 1)
    (hT_mult : ∀ r ∈ T, g.rootMultiplicity r = 2)
    (hroots : ∀ r : K, g.IsRoot r → r = r₀ ∨ r ∈ T) :
    g = C g.leadingCoeff * (X - C r₀) * (∏ r ∈ T, (X - C r)) ^ 2 := by
  classical
  have hsplits : g.Splits := IsAlgClosed.splits g
  have hcard : Multiset.card g.roots = g.natDegree := hsplits.natDegree_eq_card_roots.symm
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have htoFinset : g.roots.toFinset = insert r₀ T := by
    ext r
    simp only [Multiset.mem_toFinset, mem_roots hg0, Finset.mem_insert]
    constructor
    · exact hroots r
    · rintro (rfl | hr)
      · exact (rootMultiplicity_pos hg0).mp (by omega)
      · exact (rootMultiplicity_pos hg0).mp (by have := hT_mult r hr; omega)
  have hprod : (g.roots.map fun a => X - C a).prod =
      (X - C r₀) * (∏ r ∈ T, (X - C r)) ^ 2 := by
    rw [Finset.prod_multiset_map_count, htoFinset, Finset.prod_insert hr₀_notMem]
    simp only [count_roots, hr₀_mult, pow_one]
    congr 1
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun r hr => ?_
    rw [hT_mult r hr]
  calc
    g = C g.leadingCoeff * (g.roots.map fun a => X - C a).prod := hfac.symm
    _ = C g.leadingCoeff * ((X - C r₀) * (∏ r ∈ T, (X - C r)) ^ 2) := by rw [hprod]
    _ = C g.leadingCoeff * (X - C r₀) * (∏ r ∈ T, (X - C r)) ^ 2 := by ring

/-- In prime degree `p > 4` with `char K = 0 ∨ p < char K`, a non-affine-Dickson polynomial over
an algebraically closed field `K` has a `2`-transitive monodromy Galois group. -/
private theorem two_pretransitive_of_prime_degree {K : Type*} [Field K] [IsAlgClosed K]
    {f : K[X]} (hdeg : 4 < f.natDegree) (hp : f.natDegree.Prime)
    (hchar : ringChar K = 0 ∨ f.natDegree < ringChar K)
    (hdickson : ∀ α a b c : K, α ≠ 0 →
      f ≠ C α * (dickson 1 a f.natDegree).comp (X + C b) + C c) :
    MulAction.IsMultiplyPretransitive (monodromyPoly f).Gal
      ((monodromyPoly f).rootSet (monodromyPoly f).SplittingField) 2 := by
  classical
  have hf0 : f ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hdeg; omega
  have hflc0 : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0
  set p := f.natDegree with hp_def
  have hdeg1 : 1 ≤ p := by omega
  have hpK : (p : K) ≠ 0 := natCast_ne_zero_of_ringChar_lt hchar (by omega) (le_refl p)
  by_contra hnot2
  let G := (monodromyPoly f).Gal
  let α := (monodromyPoly f).rootSet (monodromyPoly f).SplittingField
  have hfaith : FaithfulSMul G α := faithfulSMul_gal_rootSet
  have htrans : MulAction.IsPretransitive G α := isPretransitive_gal_rootSet hdeg1
  let _ : Fintype α := Fintype.ofFinite α
  have hcard_α : Fintype.card α = p := by
    rw [← Nat.card_eq_fintype_card]
    exact card_rootSet_monodromyPoly hdeg1 hpK
  obtain ⟨hGdvd, hGstruct⟩ :=
    MulAction.affine_structure_of_prime_degree_of_not_two_pretransitive hp hcard_α hnot2
  have hG0 : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have hGK : (Nat.card G : K) ≠ 0 := natCast_ne_zero_of_dvd_mul (by omega) hchar hG0 hGdvd
  -- Derivative degree and sum of multiplicities over critical points `S`.
  have hderiv_deg : f.derivative.natDegree = p - 1 :=
    natDegree_derivative_eq_of_ne_zero hdeg1 hpK
  have hderiv0 : f.derivative ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hderiv_deg; omega
  let S : Finset K := f.derivative.roots.toFinset
  let C_crit : Finset K := S.image f.eval
  have hsum_S : ∑ r ∈ S, f.derivative.rootMultiplicity r = p - 1 := by
    have h1 := Multiset.toFinset_sum_count_eq f.derivative.roots
    simp only [count_roots] at h1
    rw [h1, (IsAlgClosed.splits f.derivative).natDegree_eq_card_roots.symm, hderiv_deg]
  have hsum_crit : ∑ c ∈ C_crit,
      ∑ r ∈ S.filter (fun r => f.eval r = c), f.derivative.rootMultiplicity r = p - 1 := by
    rw [← hsum_S]
    exact Finset.sum_fiberwise_of_maps_to (fun r hr => Finset.mem_image_of_mem f.eval hr) _
  -- Analyze every critical value `c ∈ C_crit`.
  have hcrit_data : ∀ c ∈ C_crit,
      ∃ (d : ℕ) (r₀ : K),
        2 ≤ d ∧
        r₀ ∉ S.filter (fun r => f.eval r = c) ∧
        (f - C c).rootMultiplicity r₀ = 1 ∧
        (∀ r ∈ S.filter (fun r => f.eval r = c),
          (f - C c).rootMultiplicity r = d ∧ f.derivative.rootMultiplicity r = d - 1) ∧
        (∀ r : K, (f - C c).IsRoot r → r = r₀ ∨ r ∈ S.filter (fun r => f.eval r = c)) ∧
        (S.filter (fun r => f.eval r = c)).card * d = p - 1 := by
    intro c hc
    obtain ⟨r_crit, hr_crit_S, hr_crit_eval⟩ := Finset.mem_image.mp hc
    have hfc0 : f - C c ≠ 0 := by
      intro h0
      have hfC : f = C c := sub_eq_zero.mp h0
      have : p = 0 := by rw [hp_def, hfC, natDegree_C]
      omega
    have hfc_deg : (f - C c).natDegree = p := natDegree_sub_C
    have hfc_lc : (f - C c).leadingCoeff = f.leadingCoeff := by
      have hlt : (C c).degree < f.degree := by
        rw [degree_eq_natDegree hf0]
        exact lt_of_le_of_lt degree_C_le (by exact_mod_cast (by omega : 0 < p))
      exact leadingCoeff_sub_of_degree_lt hlt
    obtain ⟨g, ψ, hψ_eval, hψ_surj, hψ_eq_iff, hψ_ram⟩ :=
      exists_inertia_generator_at_value hdeg1 hpK hGK c
    have hderiv_mult : ∀ r : K, f.eval r = c →
        f.derivative.rootMultiplicity r = (f - C c).rootMultiplicity r - 1 := fun r hr => by
      have hm_pos : 0 < (f - C c).rootMultiplicity r :=
        (rootMultiplicity_pos hfc0).mpr (by rw [IsRoot.def, eval_sub, eval_C, hr, sub_self])
      have hm_le : (f - C c).rootMultiplicity r ≤ p := by
        rw [← hfc_deg, ← count_roots]
        exact le_trans (Multiset.count_le_card r (f - C c).roots) (card_roots' (f - C c))
      have hmK : ((f - C (f.eval r)).rootMultiplicity r : K) ≠ 0 := by
        rw [hr]; exact natCast_ne_zero_of_ringChar_lt hchar hm_pos hm_le
      simpa [hr] using rootMultiplicity_derivative_eq f r hdeg1 hmK
    have hg_ne_one : g ≠ 1 := by
      intro hg1
      obtain ⟨x_crit, hx_crit⟩ := hψ_surj r_crit hr_crit_eval
      have hm_eq : (f - C c).rootMultiplicity r_crit =
          Nat.card (MulAction.orbit (Subgroup.zpowers g) x_crit) := by
        rw [← hx_crit]; exact hψ_ram x_crit
      have horb1 : Nat.card (MulAction.orbit (Subgroup.zpowers g) x_crit) = 1 := by
        let _ : Unique (MulAction.orbit (Subgroup.zpowers g) x_crit) :=
          { default := ⟨x_crit, MulAction.mem_orbit_self x_crit⟩
            uniq := by
              rintro ⟨_, ⟨⟨h, hh⟩, rfl⟩⟩
              apply Subtype.ext
              obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
              simp [hg1] }
        exact Nat.card_unique
      have hdm : 0 < f.derivative.rootMultiplicity r_crit :=
        (rootMultiplicity_pos hderiv0).mpr
          ((mem_roots hderiv0).mp (Multiset.mem_toFinset.mp hr_crit_S))
      have hdm_eq := hderiv_mult r_crit hr_crit_eval
      omega
    rcases hGstruct g hg_ne_one with
      ⟨_, hall_p⟩ | ⟨hd2, _, ⟨x₀, ⟨hx₀_fix, hx₀_other⟩, _⟩⟩
    · -- Case 1: `g` is a `p`-cycle, forcing `f - C c = C α * (X - C r) ^ p`.
      exfalso
      obtain ⟨x₀⟩ := nonempty_rootSet_monodromyPoly hdeg1 hpK
      have hm_p : (f - C c).rootMultiplicity (ψ x₀) = (f - C c).natDegree := by
        rw [hψ_ram x₀, hall_p x₀, hfc_deg]
      have hpow := eq_leadingCoeff_mul_X_sub_C_pow_of_rootMultiplicity hfc0 hm_p
      rw [hfc_lc, hfc_deg] at hpow
      obtain ⟨α', a', b', c', hα', heq⟩ := dickson_of_pow_form hdeg1 hflc0 hpow
      exact hdickson α' a' b' c' hα' heq
    · -- Case 2: `g` fixes a unique root `x₀` and moves all other roots in `d`-cycles.
      set d := orderOf g
      set r₀ := ψ x₀
      have hr₀_mult : (f - C c).rootMultiplicity r₀ = 1 := by
        rw [hψ_ram x₀]
        have horb_sub : ∀ y : MulAction.orbit (Subgroup.zpowers g) x₀,
            y = ⟨x₀, MulAction.mem_orbit_self x₀⟩ := by
          rintro ⟨y, ⟨⟨h, hh⟩, rfl⟩⟩
          apply Subtype.ext
          obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
          have hpow : ∀ n : ℕ, (g ^ n) • x₀ = x₀ := fun n => by
            induction n with
            | zero => exact one_smul _ x₀
            | succ n ih => rw [pow_succ', mul_smul, ih, hx₀_fix]
          have hinv : g⁻¹ • x₀ = x₀ := by rw [inv_smul_eq_iff, hx₀_fix]
          cases k with
          | ofNat n => simpa using hpow n
          | negSucc n =>
            have hpow_inv : ∀ m : ℕ, (g⁻¹ ^ m) • x₀ = x₀ := fun m => by
              induction m with
              | zero => exact one_smul _ x₀
              | succ m ih => rw [pow_succ', mul_smul, ih, hinv]
            simpa [zpow_negSucc, inv_pow] using hpow_inv (n + 1)
        let _ : Unique (MulAction.orbit (Subgroup.zpowers g) x₀) :=
          { default := ⟨x₀, MulAction.mem_orbit_self x₀⟩
            uniq := horb_sub }
        exact Nat.card_unique
      have hr₀_notMem : r₀ ∉ S.filter (fun r => f.eval r = c) := by
        intro hmem
        have hr₀_S : r₀ ∈ S := (Finset.mem_filter.mp hmem).1
        have hpos : 0 < f.derivative.rootMultiplicity r₀ :=
          (rootMultiplicity_pos hderiv0).mpr
            ((mem_roots hderiv0).mp (Multiset.mem_toFinset.mp hr₀_S))
        have hdm := hderiv_mult r₀ (hψ_eval x₀)
        omega
      have hother_mult : ∀ r : K,
          f.eval r = c → r ≠ r₀ → (f - C c).rootMultiplicity r = d := by
        intro r hr hne
        obtain ⟨x, rfl⟩ := hψ_surj r hr
        have hx_ne : x ≠ x₀ := fun h => hne (by rw [h])
        rw [hψ_ram x, hx₀_other x hx_ne]
      have hT_mult : ∀ r ∈ S.filter (fun r => f.eval r = c),
          (f - C c).rootMultiplicity r = d ∧ f.derivative.rootMultiplicity r = d - 1 := by
        intro r hr
        have hreval : f.eval r = c := (Finset.mem_filter.mp hr).2
        have hne : r ≠ r₀ := fun h => hr₀_notMem (h ▸ hr)
        have h1 := hother_mult r hreval hne
        have h2 := hderiv_mult r hreval
        exact ⟨h1, by omega⟩
      have hroots_cover : ∀ r : K, (f - C c).IsRoot r →
          r = r₀ ∨ r ∈ S.filter (fun r => f.eval r = c) := by
        intro r hr
        rw [IsRoot.def, eval_sub, eval_C, sub_eq_zero] at hr
        by_cases hne : r = r₀
        · exact Or.inl hne
        · right
          refine Finset.mem_filter.mpr ⟨?_, hr⟩
          rw [Multiset.mem_toFinset, mem_roots hderiv0, ← rootMultiplicity_pos hderiv0,
            hderiv_mult r hr, hother_mult r hr hne]
          omega
      have hcard_mul : (S.filter (fun r => f.eval r = c)).card * d = p - 1 := by
        have htoF : (f - C c).roots.toFinset = insert r₀ (S.filter (fun r => f.eval r = c)) := by
          ext r
          simp only [Multiset.mem_toFinset, mem_roots hfc0, Finset.mem_insert]
          refine ⟨hroots_cover r, ?_⟩
          rintro (rfl | hr)
          · exact (rootMultiplicity_pos hfc0).mp (by omega)
          · exact (rootMultiplicity_pos hfc0).mp (by have := (hT_mult r hr).1; omega)
        have hsum_fc := Multiset.toFinset_sum_count_eq (f - C c).roots
        simp only [count_roots] at hsum_fc
        rw [htoF, Finset.sum_insert hr₀_notMem, hr₀_mult,
          (IsAlgClosed.splits (f - C c)).natDegree_eq_card_roots.symm, hfc_deg] at hsum_fc
        have hsum_T : ∑ r ∈ S.filter (fun r => f.eval r = c), (f - C c).rootMultiplicity r =
            (S.filter (fun r => f.eval r = c)).card * d := by
          rw [Finset.sum_congr rfl (fun r hr => (hT_mult r hr).1), Finset.sum_const, smul_eq_mul]
        rw [hsum_T] at hsum_fc
        omega
      exact ⟨d, r₀, hd2, hr₀_notMem, hr₀_mult, hT_mult, hroots_cover, hcard_mul⟩
  -- For each `c ∈ C_crit`, let `w c = ∑ r ∈ T_c, f.derivative.rootMultiplicity r`.
  -- Show `p - 1 ≤ 2 * w c` (equality iff `d = 2`) and `w c < p - 1`.
  let w : K → ℕ := fun c =>
    ∑ r ∈ S.filter (fun r => f.eval r = c), f.derivative.rootMultiplicity r
  have hw_bounds : ∀ c ∈ C_crit, p - 1 ≤ 2 * w c ∧ w c < p - 1 := by
    intro c hc
    obtain ⟨d, _, hd2, _, _, hT_mult, _, hkd⟩ := hcrit_data c hc
    set k := (S.filter (fun r => f.eval r = c)).card
    have hw_eq : w c = k * (d - 1) := by
      dsimp only [w]
      rw [Finset.sum_congr rfl (fun r hr => (hT_mult r hr).2), Finset.sum_const, smul_eq_mul]
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, zero_mul] at hkd
      omega
    have h1 : 2 * (k * (d - 1)) = k * d + k * (d - 2) := by
      zify [show 1 ≤ d by omega, hd2]
      ring
    have h2 : k * (d - 1) + k = k * d := by
      zify [show 1 ≤ d by omega]
      ring
    omega
  -- Arithmetic forces `C_crit.card = 2`.
  have hC_card : C_crit.card = 2 := by
    have hle2 : C_crit.card ≤ 2 := by
      have h1 : C_crit.card * (p - 1) ≤ ∑ c ∈ C_crit, 2 * w c := by
        calc
          C_crit.card * (p - 1) = ∑ _c ∈ C_crit, (p - 1) := by
            rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ c ∈ C_crit, 2 * w c := Finset.sum_le_sum fun c hc => (hw_bounds c hc).1
      rw [← Finset.mul_sum] at h1
      have hsum_w : ∑ c ∈ C_crit, w c = p - 1 := hsum_crit
      rw [hsum_w] at h1
      exact Nat.le_of_mul_le_mul_right h1 (by omega)
    have hne0 : C_crit.card ≠ 0 := by
      intro h0
      have hEmp : C_crit = ∅ := Finset.card_eq_zero.mp h0
      rw [hEmp, Finset.sum_empty] at hsum_crit
      omega
    have hne1 : C_crit.card ≠ 1 := by
      intro h1
      obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp h1
      have hc_mem : c ∈ C_crit := hc_eq ▸ Finset.mem_singleton_self c
      have hlt := (hw_bounds c hc_mem).2
      have hsum_w : ∑ x ∈ C_crit, w x = p - 1 := hsum_crit
      rw [hc_eq, Finset.sum_singleton] at hsum_w
      omega
    omega
  obtain ⟨c₁, c₂, hc_ne, hC_eq⟩ := Finset.card_eq_two.mp hC_card
  have hc₁_mem : c₁ ∈ C_crit := hC_eq ▸ Finset.mem_insert_self c₁ {c₂}
  have hc₂_mem : c₂ ∈ C_crit :=
    hC_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c₂)
  have hsum_two : w c₁ + w c₂ = p - 1 := by
    have hsum_w : ∑ x ∈ C_crit, w x = p - 1 := hsum_crit
    rw [hC_eq, Finset.sum_pair hc_ne] at hsum_w
    exact hsum_w
  have hw₁_eq : 2 * w c₁ = p - 1 := by
    have h1 := (hw_bounds c₁ hc₁_mem).1
    have h2 := (hw_bounds c₂ hc₂_mem).1
    omega
  have hw₂_eq : 2 * w c₂ = p - 1 := by
    have h1 := (hw_bounds c₁ hc₁_mem).1
    have h2 := (hw_bounds c₂ hc₂_mem).1
    omega
  -- Both critical values must have `d = 2`, giving the two polynomial Pell factorizations.
  have hpell : ∀ c ∈ C_crit, 2 * w c = p - 1 →
      ∃ (r₀ : K) (u : K[X]), f - C c = C f.leadingCoeff * (X - C r₀) * u ^ 2 := by
    intro c hc hw_half
    obtain ⟨d, r₀, hd2, hr₀_notMem, hr₀_mult, hT_mult, hroots_cover, hkd⟩ :=
      hcrit_data c hc
    set T := S.filter (fun r => f.eval r = c)
    have hw_eq : w c = T.card * (d - 1) := by
      dsimp only [w, T]
      rw [Finset.sum_congr rfl (fun r hr => (hT_mult r hr).2), Finset.sum_const, smul_eq_mul]
    have hk_pos : 1 ≤ T.card := by
      by_contra h0
      have hk0 : T.card = 0 := by omega
      rw [hk0, zero_mul] at hkd
      omega
    have hd_eq2 : d = 2 := by
      have h1 : 2 * (T.card * (d - 1)) = T.card * d + T.card * (d - 2) := by
        zify [show 1 ≤ d by omega, hd2]
        ring
      have h0 : T.card * (d - 2) = 0 := by omega
      have : d - 2 = 0 := (mul_eq_zero.mp h0).resolve_left (by omega)
      omega
    have hfc0 : f - C c ≠ 0 := by
      intro h0
      have hfC : f = C c := sub_eq_zero.mp h0
      have : p = 0 := by rw [hp_def, hfC, natDegree_C]
      omega
    have hfc_lc : (f - C c).leadingCoeff = f.leadingCoeff := by
      have hlt : (C c).degree < f.degree := by
        rw [degree_eq_natDegree hf0]
        exact lt_of_le_of_lt degree_C_le (by exact_mod_cast (by omega : 0 < p))
      exact leadingCoeff_sub_of_degree_lt hlt
    refine ⟨r₀, ∏ r ∈ T, (X - C r), ?_⟩
    rw [← hfc_lc]
    exact eq_leadingCoeff_mul_linear_mul_sq hfc0 hr₀_notMem hr₀_mult
      (fun r hr => hd_eq2 ▸ (hT_mult r hr).1) hroots_cover
  obtain ⟨r₁, u₁, hf1⟩ := hpell c₁ hc₁_mem hw₁_eq
  obtain ⟨r₂, u₂, hf2⟩ := hpell c₂ hc₂_mem hw₂_eq
  obtain ⟨α', a', b', c', hα', heq⟩ :=
    dickson_of_pell_form hdeg hchar hflc0 hc_ne hf1 hf2
  exact hdickson α' a' b' c' hα' heq

end PrimeDegreeClassification

section MainTheorem

/-- **Fried–Turnwald irreducibility over an algebraically closed field**: for an algebraically
closed field `K` and an indecomposable non-affine-Dickson polynomial `f ∈ K[X]` of degree
`4 < deg(f)` with `char K = 0 ∨ deg(f) < char K`, the bivariate difference quotient `φ`
satisfying `(X₀ - X₁) * φ = f(X₀) - f(X₁)` is irreducible in `MvPolynomial (Fin 2) K`. -/
public theorem irreducible_bivariate_of_indec_of_not_dickson
    {K : Type*} [Field K] [IsAlgClosed K] {f : K[X]} {φ : MvPolynomial (Fin 2) K}
    (hdeg : 4 < f.natDegree)
    (hchar : ringChar K = 0 ∨ f.natDegree < ringChar K)
    (hindec : ∀ g h : K[X], 2 ≤ g.natDegree → 2 ≤ h.natDegree → f ≠ g.comp h)
    (hdickson : ∀ α a b c : K, α ≠ 0 →
      f ≠ C α * (dickson 1 a f.natDegree).comp (X + C b) + C c)
    (hφ : (MvPolynomial.X 0 - MvPolynomial.X 1) * φ =
      aeval (MvPolynomial.X 0) f - aeval (MvPolynomial.X 1) f) :
    Irreducible φ := by
  have hdeg2 : 2 ≤ f.natDegree := by omega
  have hdeg1 : 1 ≤ f.natDegree := by omega
  have hnK : (f.natDegree : K) ≠ 0 :=
    natCast_ne_zero_of_ringChar_lt hchar (by omega) (le_refl f.natDegree)
  have h2 : MulAction.IsMultiplyPretransitive (monodromyPoly f).Gal
      ((monodromyPoly f).rootSet (monodromyPoly f).SplittingField) 2 := by
    by_cases hp : f.natDegree.Prime
    · exact two_pretransitive_of_prime_degree hdeg hp hchar hdickson
    · let _ : Fintype ((monodromyPoly f).rootSet (monodromyPoly f).SplittingField) :=
        Fintype.ofFinite _
      have hprim : MulAction.IsPreprimitive (monodromyPoly f).Gal
          ((monodromyPoly f).rootSet (monodromyPoly f).SplittingField) :=
        isPreprimitive_gal_rootSet_of_indec hdeg2 hnK hindec
      have hcard : Fintype.card ((monodromyPoly f).rootSet (monodromyPoly f).SplittingField) =
          f.natDegree := by
        rw [← Nat.card_eq_fintype_card]
        exact card_rootSet_monodromyPoly hdeg1 hnK
      obtain ⟨σ, hσ_cyc, hσ_supp⟩ := exists_cycle_of_monodromy hdeg2 hnK
      exact MulAction.is_two_pretransitive_of_isPreprimitive_of_composite_of_isCycle
        ⟨by omega, by rwa [hcard]⟩ hσ_cyc hσ_supp
  exact irreducible_bivariate_of_two_pretransitive hdeg2 hnK hφ h2

end MainTheorem

end Polynomial
