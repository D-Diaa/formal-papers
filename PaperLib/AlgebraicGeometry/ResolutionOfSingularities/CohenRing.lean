/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.PurelyInseparable.PBasis
public import Mathlib.FieldTheory.PerfectClosure
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.WittVector.Basic

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Domain
import Mathlib.RingTheory.WittVector.Frobenius
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Verschiebung
import TauCeti.RingTheory.AdicCompletion.Limit
import TauCeti.RingTheory.LocalRing.CoefficientField

/-!
# Coefficient Fields and Mixed-Characteristic Cohen Rings

This module builds the foundational Cohen structure theory needed for complete local rings,
including imperfect residue fields of positive characteristic:

1. **Equicharacteristic coefficient fields** (`exists_coefficientField_of_charZero`,
   `exists_coefficientField_of_charP`): every complete local ring `(A, 𝔪)` of equicharacteristic
   `0` or equicharacteristic `p` admits a coefficient field, i.e., a ring section
   `σ : ResidueField A →+* A` of `residue A`.
2. **Mixed-characteristic Cohen rings** (`CohenRing k p`, `cohenResidue`, `exists_cohenRing_hom`):
   for an arbitrary (possibly imperfect) field `k` of characteristic `p`, `CohenRing k p` is
   constructed inside `WittVector p (PerfectClosure k p)` via a `p`-basis of `k` as a complete
   discrete valuation ring of characteristic `0` with uniformizer `p` and residue field `k`,
   together with its lifting property into any complete local ring of residue characteristic `p`.

Power-series lifting and Cohen Noether normalization in dimension at most two are proved in
`PaperLib.AlgebraicGeometry.ResolutionOfSingularities.CohenNormalization`.

## References

* H. Matsumura, *Commutative Ring Theory*, Section 29 (Theorems 29.1–29.4).
* The Stacks Project, Section 10.160 (Tag 0323) and Section 15.12 (Tag 0328).
-/

public section

universe u v

namespace AlgebraicGeometry

open IsLocalRing PaperLib.Field

/-! ### Section 1: Equicharacteristic coefficient fields -/

section EquicharCoefficientField

/-- Every complete local ring whose residue field has characteristic zero admits a coefficient
field, i.e., a ring section `σ : ResidueField A →+* A` of `residue A`. -/
theorem exists_coefficientField_of_charZero (A : Type u) [CommRing A]
    [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A] [CharZero (ResidueField A)] :
    ∃ σ : ResidueField A →+* A, (residue A).comp σ = RingHom.id (ResidueField A) := by
  have hintUnit : ∀ y : nonZeroDivisors ℤ, IsUnit (Int.castRingHom A y.1) := fun y ↦ by
    have hy0 : y.1 ≠ 0 := nonZeroDivisors.ne_zero y.2
    refine (residue_ne_zero_iff_isUnit _).mp ?_
    simpa only [eq_intCast, map_intCast] using Int.cast_ne_zero.mpr hy0
  let qHom : ℚ →+* A := IsLocalization.lift (M := nonZeroDivisors ℤ) (g := Int.castRingHom A)
    hintUnit
  let _ : Algebra ℚ A := qHom.toAlgebra
  obtain ⟨σ, hσ⟩ := TauCeti.exists_residueFieldSection ℚ A
  exact ⟨σ, RingHom.ext hσ⟩

/-- Every complete local ring of prime characteristic `p` admits a coefficient field, i.e., a ring
section `σ : ResidueField A →+* A` of `residue A`, even when `ResidueField A` is imperfect. -/
theorem exists_coefficientField_of_charP (A : Type u) (p : ℕ) [CommRing A]
    [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A] [Fact p.Prime] [CharP A p] :
    ∃ σ : ResidueField A →+* A, (residue A).comp σ = RingHom.id (ResidueField A) := by
  let _ : Algebra (ZMod p) A := (ZMod.castHom dvd_rfl A).toAlgebra
  obtain ⟨σ, hσ⟩ := TauCeti.exists_residueFieldSection (ZMod p) A
  exact ⟨σ, RingHom.ext hσ⟩

end EquicharCoefficientField

/-! ### Section 3: Mixed-characteristic Cohen rings -/

section MixedCharCohenRing

section Construction

variable (k : Type u) [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]

/-- Iterated Witt-vector Frobenius ring endomorphism `F^n : 𝕎 k →+* 𝕎 k`. -/
private noncomputable def wittFrobPow : ℕ → WittVector p k →+* WittVector p k
  | 0 => RingHom.id _
  | n + 1 => WittVector.frobenius.comp (wittFrobPow n)

private theorem wittFrobPow_coeff (n : ℕ) (w : WittVector p k) (j : ℕ) :
    (wittFrobPow k p n w).coeff j = (w.coeff j) ^ (p ^ n) := by
  induction n with
  | zero => simp [wittFrobPow]
  | succ n ih =>
    simp only [wittFrobPow, RingHom.comp_apply, WittVector.coeff_frobenius_charP, ih,
      ← pow_mul, ← pow_succ]

private theorem wittFrobPow_add (m d : ℕ) (w : WittVector p k) :
    wittFrobPow k p (m + d) w = wittFrobPow k p m (wittFrobPow k p d w) := by
  ext j; simp [wittFrobPow_coeff, pow_add, pow_mul, mul_comm (p ^ m)]

private theorem wittFrobPow_teichmuller (n : ℕ) (a : k) :
    wittFrobPow k p n (WittVector.teichmuller p a) = (WittVector.teichmuller p a) ^ (p ^ n) := by
  induction n with
  | zero => simp [wittFrobPow]
  | succ n ih =>
    simp only [wittFrobPow, RingHom.comp_apply, ih, map_pow, pow_succ', pow_mul]
    congr 1
    have htp : (WittVector.teichmuller p a) ^ p = WittVector.teichmuller p (a ^ p) :=
      (map_pow (WittVector.teichmuller p) a p).symm
    rw [htp]
    ext j
    rw [WittVector.coeff_frobenius_charP]
    cases j with
    | zero => simp only [WittVector.teichmuller_coeff_zero]
    | succ j =>
      simp only [WittVector.teichmuller_coeff_pos (p := p) _ _ (Nat.succ_pos j),
        zero_pow hp.out.ne_zero]

private theorem wittFrobPow_verschiebung (n : ℕ) (u : WittVector p k) :
    wittFrobPow k p (n + 1) (WittVector.verschiebung u) = p * wittFrobPow k p n u := by
  rw [show n + 1 = n + 1 from rfl, wittFrobPow_add k p n 1]
  change wittFrobPow k p n (WittVector.frobenius (WittVector.verschiebung u)) = _
  rw [WittVector.frobenius_verschiebung, map_mul, map_natCast, mul_comm]

/-- Chosen `p`-basis of `k`, fixed once to define `CohenRing k p`. -/
private noncomputable def chosenPBasis : Set k := (exists_isPBasis k p).choose

private theorem chosenPBasis_spec : IsPBasis k p (chosenPBasis k p) :=
  (exists_isPBasis k p).choose_spec

/-- The `n`-th approximating map `MvPolynomial B (𝕎 k) →+* 𝕎 (PerfectClosure k p)` sending
constants via `F^n` and variables `b ∈ B` to Teichmüller lifts `[ι b]`. -/
private noncomputable def cohenEval (n : ℕ) :
    MvPolynomial (chosenPBasis k p) (WittVector p k) →+* WittVector p (PerfectClosure k p) :=
  MvPolynomial.eval₂Hom ((WittVector.map (PerfectClosure.of k p)).comp (wittFrobPow k p n))
    (fun b ↦ WittVector.teichmuller p (PerfectClosure.of k p b.1))

/-- The `n`-th approximating subring `S_n ⊆ 𝕎 (PerfectClosure k p)`. -/
private noncomputable def cohenSubringStep (n : ℕ) : Subring (WittVector p (PerfectClosure k p)) :=
  (cohenEval k p n).range

private theorem cohenEval_kill_rel (n : ℕ) (b : chosenPBasis k p) :
    cohenEval k p n (MvPolynomial.X b ^ (p ^ n) -
      MvPolynomial.C (WittVector.teichmuller p b.1)) = 0 := by
  simp only [cohenEval, map_sub, map_pow, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C,
    RingHom.comp_apply, wittFrobPow_teichmuller, map_pow, WittVector.map_teichmuller, sub_self]

private theorem cohenEval_add (m d : ℕ) (P : MvPolynomial (chosenPBasis k p) (WittVector p k)) :
    cohenEval k p (m + d) P = cohenEval k p m (MvPolynomial.map (wittFrobPow k p d) P) := by
  induction P using MvPolynomial.induction_on with
  | C w =>
    simp only [cohenEval, MvPolynomial.eval₂Hom_C, MvPolynomial.map_C, RingHom.comp_apply,
      wittFrobPow_add]
  | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | mul_X p₁ b h₁ =>
    rw [map_mul, map_mul, MvPolynomial.map_X, map_mul, h₁]
    simp only [cohenEval, MvPolynomial.eval₂Hom_X']

private theorem cohenSubringStep_antitone {m n : ℕ} (hmn : m ≤ n) :
    cohenSubringStep k p n ≤ cohenSubringStep k p m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rintro _ ⟨P, rfl⟩
  exact ⟨MvPolynomial.map (wittFrobPow k p d) P, (cohenEval_add k p m d P).symm⟩

private theorem cohenEval_coeff_zero (n : ℕ)
    (P : MvPolynomial (chosenPBasis k p) (WittVector p k)) :
    (cohenEval k p n P).coeff 0 =
      PerfectClosure.of k p
        (MvPolynomial.eval₂Hom (iterateFrobenius k p n) (fun b : chosenPBasis k p ↦ (b : k))
          (MvPolynomial.map WittVector.constantCoeff P)) := by
  induction P using MvPolynomial.induction_on with
  | C w =>
    simp only [cohenEval, MvPolynomial.eval₂Hom_C, MvPolynomial.map_C, RingHom.comp_apply,
      WittVector.map_coeff, wittFrobPow_coeff, iterateFrobenius_def,
      WittVector.constantCoeff_apply]
  | add p₁ p₂ h₁ h₂ =>
    rw [map_add, WittVector.add_coeff_zero, h₁, h₂, map_add, map_add, map_add]
  | mul_X p₁ b h₁ =>
    rw [map_mul, WittVector.mul_coeff_zero, h₁, map_mul, map_mul, map_mul]
    simp only [cohenEval, MvPolynomial.eval₂Hom_X', WittVector.teichmuller_coeff_zero,
      MvPolynomial.map_X]

private theorem exists_cohenEval_coeff_zero (n : ℕ) (a : k) :
    ∃ P : MvPolynomial (chosenPBasis k p) (WittVector p k),
      (cohenEval k p n P).coeff 0 = PerfectClosure.of k p a := by
  classical
  let hB := chosenPBasis_spec k p
  let bas := hB.pPowBasis n
  have hrepr : ∑ m ∈ (bas.repr a).support, (bas.repr a m) • bas m = a := by
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using bas.linearCombination_repr a
  choose root hroot using fun m ↦ mem_pPowSubfield_iff.mp (bas.repr a m).2
  refine ⟨∑ m ∈ (bas.repr a).support,
    MvPolynomial.monomial m.1 (WittVector.teichmuller p (root m)), ?_⟩
  rw [cohenEval_coeff_zero]
  congr 1
  rw [map_sum, map_sum]
  conv_rhs => rw [← hrepr]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [MvPolynomial.map_monomial, WittVector.constantCoeff_apply,
    WittVector.teichmuller_coeff_zero, MvPolynomial.eval₂Hom_monomial, iterateFrobenius_def,
    hroot, bas, hB.pPowBasis_apply n m, Algebra.smul_def, evalPMonomial_def]
  rfl

/-- If a reduced polynomial `Q` (all exponents `< p^n`) satisfies `(cohenEval n Q).coeff 0 = 0`,
then every coefficient `Q.coeff m` has constant term `0`, hence lies in the image of
`WittVector.verschiebung`. -/
private theorem coeff_zero_eq_zero_of_cohenEval_coeff_zero {n : ℕ}
    {Q : MvPolynomial (chosenPBasis k p) (WittVector p k)}
    (hQ_deg : ∀ m ∈ Q.support, ∀ b, m b < p ^ n)
    (hQ0 : (cohenEval k p n Q).coeff 0 = 0) :
    ∀ m ∈ Q.support, (Q.coeff m).coeff 0 = 0 := by
  classical
  let hB := chosenPBasis_spec k p
  let bas := hB.pPowBasis n
  have hlin := linearIndependent_iff'.mp bas.linearIndependent
  have hQ_ev : MvPolynomial.eval₂Hom (iterateFrobenius k p n) (fun b : chosenPBasis k p ↦ (b : k))
      (MvPolynomial.map WittVector.constantCoeff Q) = 0 := by
    apply (PerfectClosure.of k p).injective
    rw [← cohenEval_coeff_zero, hQ0, map_zero]
  let toMon : {m // m ∈ Q.support} → PMonomial (chosenPBasis k p) (p ^ n) :=
    fun m ↦ ⟨m.1, hQ_deg m.1 m.2⟩
  let sQ : Finset (PMonomial (chosenPBasis k p) (p ^ n)) := Q.support.attach.image toMon
  have hsumQ : ∑ m ∈ sQ,
      (⟨((Q.coeff m.1).coeff 0) ^ (p ^ n), mem_pPowSubfield_iff.mpr ⟨_, rfl⟩⟩ :
        pPowSubfield k p n) • bas m = 0 := by
    rw [← hQ_ev]
    conv_rhs => rw [MvPolynomial.as_sum Q]
    rw [map_sum, map_sum, ← Finset.sum_attach Q.support]
    have himg : ∑ m ∈ Q.support.attach.image toMon,
        (⟨((Q.coeff m.1).coeff 0) ^ (p ^ n), mem_pPowSubfield_iff.mpr ⟨_, rfl⟩⟩ :
          pPowSubfield k p n) • bas m =
        ∑ m ∈ Q.support.attach,
          (⟨((Q.coeff (toMon m).1).coeff 0) ^ (p ^ n), mem_pPowSubfield_iff.mpr ⟨_, rfl⟩⟩ :
            pPowSubfield k p n) • bas (toMon m) :=
      Finset.sum_image fun x _ y _ h ↦
        Subtype.ext (show x.1 = y.1 from
          congrArg (fun z : PMonomial (chosenPBasis k p) (p ^ n) ↦ z.1) h)
    change ∑ m ∈ Q.support.attach.image toMon, _ = _
    rw [himg]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [toMon, MvPolynomial.map_monomial, WittVector.constantCoeff_apply,
      MvPolynomial.eval₂Hom_monomial, iterateFrobenius_def, bas, hB.pPowBasis_apply n _,
      Algebra.smul_def, evalPMonomial_def]
    rfl
  intro m hm
  have hm' : toMon ⟨m, hm⟩ ∈ sQ :=
    Finset.mem_image_of_mem toMon (Finset.mem_attach _ ⟨m, hm⟩)
  exact eq_zero_of_pow_eq_zero (congrArg Subtype.val (hlin sQ _ hsumQ (toMon ⟨m, hm⟩) hm'))

private theorem cohenEval_verschiebung_sum (n : ℕ)
    (Q' : MvPolynomial (chosenPBasis k p) (WittVector p k)) :
    cohenEval k p (n + 1)
      (∑ m ∈ Q'.support, MvPolynomial.monomial m (WittVector.verschiebung (Q'.coeff m))) =
      (p : WittVector p (PerfectClosure k p)) * cohenEval k p n Q' := by
  classical
  conv_rhs => rw [MvPolynomial.as_sum Q']
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [cohenEval, MvPolynomial.eval₂Hom_monomial, RingHom.comp_apply,
    wittFrobPow_verschiebung, map_mul, map_natCast, mul_assoc]

private theorem p_mul_mem_cohenSubringStep_succ (n : ℕ)
    {x : WittVector p (PerfectClosure k p)} (hx : x ∈ cohenSubringStep k p n) :
    (p : WittVector p (PerfectClosure k p)) * x ∈ cohenSubringStep k p (n + 1) := by
  classical
  obtain ⟨P, rfl⟩ := hx
  exact ⟨∑ m ∈ P.support, MvPolynomial.monomial m (WittVector.verschiebung (P.coeff m)),
    cohenEval_verschiebung_sum k p n P⟩

/-- Key division step: if `x ∈ S_{n+1}` has `x.coeff 0 = 0`, then `x = p * y` for some `y ∈ S_n`. -/
private theorem exists_cohenSubringStep_of_coeff_zero (n : ℕ)
    {x : WittVector p (PerfectClosure k p)} (hx : x ∈ cohenSubringStep k p (n + 1))
    (hx0 : x.coeff 0 = 0) :
    ∃ y ∈ cohenSubringStep k p n, x = (p : WittVector p (PerfectClosure k p)) * y := by
  classical
  obtain ⟨P, rfl⟩ := hx
  obtain ⟨Q, hQ_deg, hPQ⟩ := exists_mvPolynomial_reduced (pow_pos hp.out.pos (n + 1))
    (fun b : chosenPBasis k p ↦ WittVector.teichmuller p b.1) P
  have hJ : Ideal.span (Set.range fun b : chosenPBasis k p ↦
      MvPolynomial.X b ^ (p ^ (n + 1)) - MvPolynomial.C (WittVector.teichmuller p b.1)) ≤
      RingHom.ker (cohenEval k p (n + 1)) := by
    rw [Ideal.span_le]; rintro _ ⟨b, rfl⟩; exact cohenEval_kill_rel k p (n + 1) b
  have hPQ_eq : cohenEval k p (n + 1) P = cohenEval k p (n + 1) Q := by
    have h0 := hJ hPQ
    rw [RingHom.mem_ker, map_sub, sub_eq_zero] at h0
    exact h0
  rw [hPQ_eq] at hx0 ⊢
  have hcoeff0 := coeff_zero_eq_zero_of_cohenEval_coeff_zero k p hQ_deg hx0
  have hex (m : chosenPBasis k p →₀ ℕ) (hm : m ∈ Q.support) :
      ∃ u : WittVector p k, Q.coeff m = WittVector.verschiebung u := by
    refine ⟨(Q.coeff m).shift 1, ?_⟩
    simpa using WittVector.eq_iterate_verschiebung (x := Q.coeff m) (n := 1)
      (fun i hi ↦ by obtain rfl : i = 0 := Nat.lt_one_iff.mp hi; exact hcoeff0 m hm)
  choose u hu using fun m : Q.support ↦ hex m.1 m.2
  let Q' : MvPolynomial (chosenPBasis k p) (WittVector p k) :=
    ∑ m ∈ Q.support.attach, MvPolynomial.monomial m.1 (u m)
  refine ⟨cohenEval k p n Q', ⟨Q', rfl⟩, ?_⟩
  conv_lhs => rw [MvPolynomial.as_sum Q]
  rw [map_sum, map_sum, Finset.mul_sum, ← Finset.sum_attach Q.support]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hu m]
  simp only [cohenEval, MvPolynomial.eval₂Hom_monomial, RingHom.comp_apply,
    wittFrobPow_verschiebung, map_mul, map_natCast, mul_assoc]

private theorem exists_cohenSubringStep_succ_sub_mem_pow :
    ∀ (m n : ℕ), m ≤ n → ∀ x ∈ cohenSubringStep k p n,
      ∃ y ∈ cohenSubringStep k p (n + 1),
        x - y ∈ Ideal.span {(p : WittVector p (PerfectClosure k p))} ^ m := by
  intro m
  induction m with
  | zero =>
    intro n _ x _
    exact ⟨0, zero_mem _, by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top⟩
  | succ m ih =>
    intro n hmn x hx
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    have hx_range : ∃ a : k, x.coeff 0 = PerfectClosure.of k p a := by
      obtain ⟨P, rfl⟩ := hx
      exact ⟨_, cohenEval_coeff_zero k p (n' + 1) P⟩
    obtain ⟨a, ha⟩ := hx_range
    obtain ⟨P₀, hP₀⟩ := exists_cohenEval_coeff_zero k p (n' + 2) a
    let y₀ := cohenEval k p (n' + 2) P₀
    have hy₀ : y₀ ∈ cohenSubringStep k p (n' + 2) := ⟨P₀, rfl⟩
    have hdiff_mem : x - y₀ ∈ cohenSubringStep k p (n' + 1) :=
      sub_mem hx (cohenSubringStep_antitone k p (Nat.le_succ _) hy₀)
    have hdiff0 : (x - y₀).coeff 0 = 0 := by
      change WittVector.constantCoeff (x - y₀) = 0
      rw [map_sub, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply, ha, hP₀,
        sub_self]
    obtain ⟨s₁, hs₁, hxy₀⟩ := exists_cohenSubringStep_of_coeff_zero k p n' hdiff_mem hdiff0
    obtain ⟨t₁, ht₁, hst₁⟩ := ih n' (by omega) s₁ hs₁
    refine ⟨y₀ + (p : WittVector p (PerfectClosure k p)) * t₁,
      add_mem hy₀ (p_mul_mem_cohenSubringStep_succ k p (n' + 1) ht₁), ?_⟩
    have heq : x - (y₀ + (p : WittVector p (PerfectClosure k p)) * t₁) =
        (p : WittVector p (PerfectClosure k p)) * (s₁ - t₁) := by
      rw [← sub_sub, hxy₀]; ring
    rw [heq, pow_succ']
    exact Ideal.mul_mem_mul
      (Ideal.mem_span_singleton_self (p : WittVector p (PerfectClosure k p))) hst₁

/-- The subring of `WittVector p (PerfectClosure k p)` defining the mixed-characteristic Cohen
ring of `k`. -/
noncomputable def cohenRingSubring : Subring (WittVector p (PerfectClosure k p)) where
  carrier := {x | ∀ n : ℕ, ∃ s ∈ cohenSubringStep k p n,
    x - s ∈ Ideal.span {(p : WittVector p (PerfectClosure k p))} ^ n}
  zero_mem' n := ⟨0, zero_mem _, by rw [sub_zero]; exact zero_mem _⟩
  one_mem' n := ⟨1, one_mem _, by rw [sub_self]; exact zero_mem _⟩
  add_mem' {x y} hx hy n := by
    obtain ⟨sx, hsx, hdx⟩ := hx n
    obtain ⟨sy, hsy, hdy⟩ := hy n
    refine ⟨sx + sy, add_mem hsx hsy, ?_⟩
    have : x + y - (sx + sy) = (x - sx) + (y - sy) := by ring
    rw [this]; exact add_mem hdx hdy
  neg_mem' {x} hx n := by
    obtain ⟨sx, hsx, hdx⟩ := hx n
    refine ⟨-sx, neg_mem hsx, ?_⟩
    have : -x - -sx = -(x - sx) := by ring
    rw [this]; exact neg_mem hdx
  mul_mem' {x y} hx hy n := by
    obtain ⟨sx, hsx, hdx⟩ := hx n
    obtain ⟨sy, hsy, hdy⟩ := hy n
    refine ⟨sx * sy, mul_mem hsx hsy, ?_⟩
    have : x * y - sx * sy = (x - sx) * y + sx * (y - sy) := by ring
    rw [this]
    exact add_mem (Ideal.mul_mem_right y _ hdx) (Ideal.mul_mem_left _ sx hdy)

/-- A mixed-characteristic Cohen ring for a (possibly imperfect) field `k` of prime characteristic
`p`: a complete discrete valuation ring of characteristic zero with uniformizer `p` and residue
field `k`. -/
abbrev CohenRing : Type u := cohenRingSubring k p

private theorem p_ne_zero_witt : (p : WittVector p (PerfectClosure k p)) ≠ 0 := by
  intro h
  have h1 := WittVector.irreducible (p := p) (k := PerfectClosure k p)
  exact h1.ne_zero h

private theorem charZero_witt : CharZero (WittVector p (PerfectClosure k p)) := by
  suffices hpos : ∀ d : ℕ, 0 < d → (d : WittVector p (PerfectClosure k p)) ≠ 0 by
    refine ⟨fun m n hmn ↦ ?_⟩
    by_contra hne
    wlog hlt : m < n generalizing m n
    · exact this n m hmn.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    refine hpos (n - m) (Nat.sub_pos_of_lt hlt) ?_
    rw [Nat.cast_sub hlt.le, hmn, sub_self]
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd_pos hd0
    have hd_mod : (d : PerfectClosure k p) = 0 := by
      simpa [WittVector.constantCoeff_apply] using
        congrArg (WittVector.constantCoeff (p := p) (R := PerfectClosure k p)) hd0
    have hdvd : p ∣ d := (CharP.cast_eq_zero_iff (PerfectClosure k p) p d).mp hd_mod
    obtain ⟨q, rfl⟩ := hdvd
    have hq_pos : 0 < q := Nat.pos_of_mul_pos_left hd_pos
    have hq_lt : q < p * q := lt_mul_of_one_lt_left hq_pos hp.out.one_lt
    have hq0 : (q : WittVector p (PerfectClosure k p)) = 0 := by
      rw [Nat.cast_mul, mul_comm] at hd0
      exact WittVector.eq_zero_of_p_mul_eq_zero (q : WittVector p (PerfectClosure k p)) hd0
    exact ih q hq_lt hq_pos hq0

instance instLipU1 : CharZero (CohenRing k p) := by
  have : CharZero (WittVector p (PerfectClosure k p)) := charZero_witt k p
  exact ⟨fun m n h ↦ Nat.cast_injective (R := WittVector p (PerfectClosure k p))
    (congrArg Subtype.val h)⟩

private theorem mem_cohenRing_of_p_mul {x : WittVector p (PerfectClosure k p)}
    (hx : x ∈ cohenRingSubring k p) (hx0 : x.coeff 0 = 0) :
    ∃ y ∈ cohenRingSubring k p, x = (p : WittVector p (PerfectClosure k p)) * y := by
  have hx_ker : x ∈ RingHom.ker (WittVector.constantCoeff (p := p) (R := PerfectClosure k p)) :=
    hx0
  rw [WittVector.ker_constantCoeff, Ideal.mem_span_singleton] at hx_ker
  obtain ⟨y, rfl⟩ := hx_ker
  refine ⟨y, ?_, rfl⟩
  intro n
  obtain ⟨s, hs, hds⟩ := hx (n + 1)
  have hs0 : s.coeff 0 = 0 := by
    have h1 : (p : WittVector p (PerfectClosure k p)) * y - s ∈
        Ideal.span {(p : WittVector p (PerfectClosure k p))} :=
      Ideal.pow_le_self (Nat.succ_ne_zero n) hds
    have hp0 : (p : WittVector p (PerfectClosure k p)).coeff 0 = 0 := by
      have hmem : (p : WittVector p (PerfectClosure k p)) ∈
          RingHom.ker (WittVector.constantCoeff (p := p) (R := PerfectClosure k p)) := by
        rw [WittVector.ker_constantCoeff]; exact Ideal.subset_span rfl
      exact hmem
    rw [← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub, map_mul,
      WittVector.constantCoeff_apply, hp0, zero_mul, zero_sub, neg_eq_zero] at h1
    exact h1
  obtain ⟨s', hs', rfl⟩ := exists_cohenSubringStep_of_coeff_zero k p n hs hs0
  refine ⟨s', hs', ?_⟩
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hds ⊢
  obtain ⟨w, hw⟩ := hds
  refine ⟨w, ?_⟩
  have hmul : ((y - s') - (p : WittVector p (PerfectClosure k p)) ^ n * w) *
      (p : WittVector p (PerfectClosure k p)) = 0 := by
    calc ((y - s') - (p : WittVector p (PerfectClosure k p)) ^ n * w) * p
        = (p * y - p * s') - p ^ (n + 1) * w := by rw [pow_succ']; ring
      _ = 0 := sub_eq_zero.mpr hw
  exact sub_eq_zero.mp (WittVector.eq_zero_of_p_mul_eq_zero _ hmul)

private theorem cohenRing_inter_p_pow (n : ℕ) {x : CohenRing k p}
    (hx : (x : WittVector p (PerfectClosure k p)) ∈
      Ideal.span {(p : WittVector p (PerfectClosure k p))} ^ n) :
    x ∈ Ideal.span {(p : CohenRing k p)} ^ n := by
  induction n generalizing x with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | succ n ih =>
    have hx0 : (x : WittVector p (PerfectClosure k p)).coeff 0 = 0 := by
      have h1 : (x : WittVector p (PerfectClosure k p)) ∈
          Ideal.span {(p : WittVector p (PerfectClosure k p))} :=
        Ideal.pow_le_self (Nat.succ_ne_zero n) hx
      rwa [← WittVector.ker_constantCoeff] at h1
    obtain ⟨y, hy, hxy⟩ := mem_cohenRing_of_p_mul k p x.2 hx0
    have hy_pow : y ∈ Ideal.span {(p : WittVector p (PerfectClosure k p))} ^ n := by
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx ⊢
      obtain ⟨w, hw⟩ := hx
      refine ⟨w, ?_⟩
      have hmul : (y - (p : WittVector p (PerfectClosure k p)) ^ n * w) *
          (p : WittVector p (PerfectClosure k p)) = 0 := by
        calc (y - p ^ n * w) * p = p * y - p ^ (n + 1) * w := by rw [pow_succ']; ring
          _ = (x : WittVector p (PerfectClosure k p)) - p ^ (n + 1) * w := by rw [← hxy]
          _ = 0 := sub_eq_zero.mpr hw
      exact sub_eq_zero.mp (WittVector.eq_zero_of_p_mul_eq_zero _ hmul)
    have hmem : (⟨y, hy⟩ : CohenRing k p) ∈ Ideal.span {(p : CohenRing k p)} ^ n :=
      ih hy_pow
    have hEq : x = (p : CohenRing k p) * ⟨y, hy⟩ := Subtype.ext hxy
    rw [hEq, pow_succ']
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self (p : CohenRing k p)) hmem

private theorem exists_mem_cohenRing_coeff_zero (a : k) :
    ∃ x : CohenRing k p, (x : WittVector p (PerfectClosure k p)).coeff 0 =
      PerfectClosure.of k p a := by
  obtain ⟨P₀, hP₀⟩ := exists_cohenEval_coeff_zero k p 1 a
  let step : ∀ n, {x : WittVector p (PerfectClosure k p) // x ∈ cohenSubringStep k p (n + 1)} →
      {x : WittVector p (PerfectClosure k p) // x ∈ cohenSubringStep k p (n + 2)} :=
    fun n z ↦
      ⟨(exists_cohenSubringStep_succ_sub_mem_pow k p (n + 1) (n + 1) le_rfl z.1 z.2).choose,
       (exists_cohenSubringStep_succ_sub_mem_pow k p (n + 1) (n + 1) le_rfl z.1 z.2).choose_spec.1⟩
  let f : ∀ n : ℕ, {x : WittVector p (PerfectClosure k p) // x ∈ cohenSubringStep k p (n + 1)} :=
    Nat.rec ⟨cohenEval k p 1 P₀, ⟨P₀, rfl⟩⟩ step
  have hf_step (n : ℕ) : (f n).1 - (f (n + 1)).1 ∈
      Ideal.span {(p : WittVector p (PerfectClosure k p))} ^ (n + 1) :=
    (exists_cohenSubringStep_succ_sub_mem_pow k p (n + 1) (n + 1) le_rfl
      (f n).1 (f n).2).choose_spec.2
  have hf_cauchy : ∀ {m n : ℕ}, m ≤ n →
      (f m).1 ≡ (f n).1 [SMOD (Ideal.span {(p : WittVector p (PerfectClosure k p))} ^ m •
        (⊤ : Submodule (WittVector p (PerfectClosure k p))
          (WittVector p (PerfectClosure k p))))] := by
    intro m n hmn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    clear hmn
    induction d with
    | zero => simp
    | succ d ih =>
      have : (f m).1 - (f (m + (d + 1))).1 =
          ((f m).1 - (f (m + d)).1) + ((f (m + d)).1 - (f (m + d + 1)).1) := by
        rw [← add_assoc]; ring
      rw [this]
      exact add_mem ih (Ideal.pow_le_pow_right (by omega) (hf_step (m + d)))
  obtain ⟨L, hL⟩ := IsPrecomplete.prec
    (I := Ideal.span {(p : WittVector p (PerfectClosure k p))})
    (M := WittVector p (PerfectClosure k p))
    (WittVector.isAdicCompleteIdealSpanP (p := p) (k := PerfectClosure k p)).toIsPrecomplete
    (f := fun n ↦ (f n).1) hf_cauchy
  have hL_mem : L ∈ cohenRingSubring k p := fun n ↦ by
    refine ⟨(f n).1, cohenSubringStep_antitone k p (Nat.le_succ n) (f n).2, ?_⟩
    have h1 := SModEq.sub_mem.mp (hL n).symm
    simpa only [smul_eq_mul, Ideal.mul_top] using h1
  refine ⟨⟨L, hL_mem⟩, ?_⟩
  have h1 := SModEq.sub_mem.mp (hL 1)
  simp only [smul_eq_mul, Ideal.mul_top, pow_one, ← WittVector.ker_constantCoeff,
    RingHom.mem_ker, map_sub, sub_eq_zero] at h1
  have h01 : (f 0).1.coeff 0 = (f 1).1.coeff 0 := by
    have hst := hf_step 0
    rw [pow_one, ← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub, sub_eq_zero] at hst
    exact hst
  exact h1.symm.trans (h01.symm.trans hP₀)

private theorem exists_cohenResidue_val (x : CohenRing k p) :
    ∃ a : k, PerfectClosure.of k p a = (x : WittVector p (PerfectClosure k p)).coeff 0 := by
  obtain ⟨s, ⟨P, rfl⟩, hds⟩ := x.2 1
  rw [pow_one, ← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub, sub_eq_zero] at hds
  exact ⟨_, (cohenEval_coeff_zero k p 1 P).symm.trans hds.symm⟩

/-- The canonical residue homomorphism `CohenRing k p →+* k`. -/
noncomputable def cohenResidue : CohenRing k p →+* k where
  toFun x := (exists_cohenResidue_val k p x).choose
  map_one' := (PerfectClosure.of k p).injective (by
    rw [(exists_cohenResidue_val k p 1).choose_spec, map_one]
    exact map_one (WittVector.constantCoeff (p := p) (R := PerfectClosure k p)))
  map_mul' x y := (PerfectClosure.of k p).injective (by
    rw [(exists_cohenResidue_val k p (x * y)).choose_spec, map_mul,
      (exists_cohenResidue_val k p x).choose_spec, (exists_cohenResidue_val k p y).choose_spec]
    exact WittVector.mul_coeff_zero _ _)
  map_zero' := (PerfectClosure.of k p).injective (by
    rw [(exists_cohenResidue_val k p 0).choose_spec, map_zero]
    exact map_zero (WittVector.constantCoeff (p := p) (R := PerfectClosure k p)))
  map_add' x y := (PerfectClosure.of k p).injective (by
    rw [(exists_cohenResidue_val k p (x + y)).choose_spec, map_add,
      (exists_cohenResidue_val k p x).choose_spec, (exists_cohenResidue_val k p y).choose_spec]
    exact WittVector.add_coeff_zero _ _)

private theorem of_cohenResidue (x : CohenRing k p) :
    PerfectClosure.of k p (cohenResidue k p x) =
      (x : WittVector p (PerfectClosure k p)).coeff 0 :=
  (exists_cohenResidue_val k p x).choose_spec

theorem cohenResidue_surjective : Function.Surjective (cohenResidue k p) := fun a ↦ by
  obtain ⟨x, hx⟩ := exists_mem_cohenRing_coeff_zero k p a
  exact ⟨x, (PerfectClosure.of k p).injective ((of_cohenResidue k p x).trans hx)⟩

theorem ker_cohenResidue :
    RingHom.ker (cohenResidue k p) = Ideal.span {(p : CohenRing k p)} := by
  ext x
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro hx
    have hx0 : (x : WittVector p (PerfectClosure k p)).coeff 0 = 0 := by
      rw [← of_cohenResidue, hx, map_zero]
    obtain ⟨y, hy, hxy⟩ := mem_cohenRing_of_p_mul k p x.2 hx0
    exact ⟨⟨y, hy⟩, Subtype.ext hxy⟩
  · rintro ⟨y, rfl⟩
    apply (PerfectClosure.of k p).injective
    rw [of_cohenResidue, map_zero, Subring.coe_mul, WittVector.mul_coeff_zero]
    have hp0 : ((p : CohenRing k p) : WittVector p (PerfectClosure k p)).coeff 0 = 0 := by
      have h1 : (p : WittVector p (PerfectClosure k p)) ∈
          RingHom.ker (WittVector.constantCoeff (p := p) (R := PerfectClosure k p)) := by
        rw [WittVector.ker_constantCoeff]; exact Ideal.subset_span rfl
      exact h1
    rw [hp0, zero_mul]

private theorem isHausdorff_span_p :
    IsHausdorff (Ideal.span {(p : CohenRing k p)}) (CohenRing k p) := by
  refine ⟨fun x hx ↦ ?_⟩
  apply Subtype.ext
  refine IsHausdorff.haus' (I := Ideal.span {(p : WittVector p (PerfectClosure k p))})
    (x := (x : WittVector p (PerfectClosure k p))) fun n ↦ ?_
  have hn := SModEq.sub_mem.mp (hx n)
  simp only [sub_zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at hn
  obtain ⟨y, hy⟩ := hn
  rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
  exact ⟨y.1, by simpa using congrArg Subtype.val hy⟩

private theorem isPrecomplete_span_p :
    IsPrecomplete (Ideal.span {(p : CohenRing k p)}) (CohenRing k p) := by
  refine ⟨fun f hf ↦ ?_⟩
  have hfW : ∀ {m n : ℕ}, m ≤ n →
      (f m : WittVector p (PerfectClosure k p)) ≡ (f n : WittVector p (PerfectClosure k p))
        [SMOD (Ideal.span {(p : WittVector p (PerfectClosure k p))} ^ m •
          (⊤ : Submodule (WittVector p (PerfectClosure k p))
            (WittVector p (PerfectClosure k p))))] := by
    intro m n hmn
    have h1 := SModEq.sub_mem.mp (hf hmn)
    simp only [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] at h1
    obtain ⟨y, hy⟩ := h1
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    refine ⟨y.1, ?_⟩
    have hv := congrArg Subtype.val hy
    simpa only [AddSubgroupClass.coe_sub, Subring.coe_mul, Subring.coe_pow,
      Subring.coe_natCast] using hv
  obtain ⟨L, hL⟩ := IsPrecomplete.prec
    (I := Ideal.span {(p : WittVector p (PerfectClosure k p))})
    (M := WittVector p (PerfectClosure k p))
    (WittVector.isAdicCompleteIdealSpanP (p := p) (k := PerfectClosure k p)).toIsPrecomplete
    (f := fun n ↦ (f n : WittVector p (PerfectClosure k p))) hfW
  have hL_mem : L ∈ cohenRingSubring k p := fun n ↦ by
    obtain ⟨s, hs, hds⟩ := (f n).2 n
    refine ⟨s, hs, ?_⟩
    have hfn := SModEq.sub_mem.mp (hL n).symm
    simp only [smul_eq_mul, Ideal.mul_top] at hfn
    have : L - s = (L - (f n).1) + ((f n).1 - s) := by ring
    rw [this]; exact add_mem hfn hds
  refine ⟨⟨L, hL_mem⟩, fun n ↦ ?_⟩
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  have hfn := SModEq.sub_mem.mp (hL n)
  simp only [smul_eq_mul, Ideal.mul_top] at hfn
  have hfn' : ((f n - ⟨L, hL_mem⟩ : CohenRing k p) : WittVector p (PerfectClosure k p)) ∈
      Ideal.span {(p : WittVector p (PerfectClosure k p))} ^ n := by
    rw [AddSubgroupClass.coe_sub]
    exact hfn
  exact cohenRing_inter_p_pow k p n hfn'

private theorem isAdicComplete_span_p :
    IsAdicComplete (Ideal.span {(p : CohenRing k p)}) (CohenRing k p) where
  toIsHausdorff := isHausdorff_span_p k p
  toIsPrecomplete := isPrecomplete_span_p k p

private theorem isUnit_of_cohenResidue_ne_zero {x : CohenRing k p}
    (hx : cohenResidue k p x ≠ 0) : IsUnit x := by
  let _ : IsAdicComplete (Ideal.span {(p : CohenRing k p)}) (CohenRing k p) :=
    isAdicComplete_span_p k p
  obtain ⟨y₀, hy₀⟩ := cohenResidue_surjective k p (cohenResidue k p x)⁻¹
  let r : CohenRing k p := 1 - x * y₀
  have hr : r ∈ Ideal.span {(p : CohenRing k p)} := by
    rw [← ker_cohenResidue, RingHom.mem_ker, map_sub, map_one, map_mul, hy₀, mul_inv_cancel₀ hx,
      sub_self]
  let f : ℕ → CohenRing k p := fun n ↦ ∑ i ∈ Finset.range n, r ^ i
  have hgeom : ∀ n, (1 - r) * f n = 1 - r ^ n := by
    intro n
    induction n with
    | zero => simp [f]
    | succ n ih =>
      simp only [f, Finset.sum_range_succ, mul_add]
      rw [ih]; ring
  have hf_cauchy : ∀ {m n : ℕ}, m ≤ n →
      f m ≡ f n [SMOD (Ideal.span {(p : CohenRing k p)} ^ m •
        (⊤ : Submodule (CohenRing k p) (CohenRing k p)))] := by
    intro m n hmn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    clear hmn
    induction d with
    | zero => simp
    | succ d ih =>
      have hstep : f m - f (m + (d + 1)) = (f m - f (m + d)) - r ^ (m + d) := by
        simp only [f, ← add_assoc, Finset.sum_range_succ]; ring
      rw [hstep]
      exact sub_mem ih (Ideal.pow_le_pow_right (Nat.le_add_right m d) (Ideal.pow_mem_pow hr _))
  obtain ⟨z, hz⟩ := IsPrecomplete.prec (I := Ideal.span {(p : CohenRing k p)})
    (M := CohenRing k p) inferInstance (f := f) hf_cauchy
  have hmul : (1 - r) * z = 1 := by
    rw [← sub_eq_zero]
    refine IsHausdorff.haus' (I := Ideal.span {(p : CohenRing k p)})
      (x := (1 - r) * z - 1) fun n ↦ ?_
    rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
    have hzn := SModEq.sub_mem.mp (hz n)
    simp only [smul_eq_mul, Ideal.mul_top] at hzn
    have heq : (1 - r) * z - 1 = -(1 - r) * (f n - z) - r ^ n := by
      have h1 : (1 - r) * f n = 1 - r ^ n := hgeom n
      calc (1 - r) * z - 1 = -(1 - r) * (f n - z) + ((1 - r) * f n - 1) := by ring
        _ = -(1 - r) * (f n - z) - r ^ n := by rw [h1]; ring
    rw [heq]
    exact sub_mem (Ideal.mul_mem_left _ _ hzn) (Ideal.pow_mem_pow hr n)
  have hxy : x * (y₀ * z) = 1 := by
    have : 1 - r = x * y₀ := by simp [r]
    rw [this, mul_assoc] at hmul
    exact hmul
  exact IsUnit.of_mul_eq_one (y₀ * z) hxy

instance instLipU2 : IsDomain (CohenRing k p) := inferInstance

instance instLipU3 : IsLocalRing (CohenRing k p) :=
  IsLocalRing.of_nonunits_add fun {a b} ha hb hsum ↦ by
    have ha0 : cohenResidue k p a = 0 := by
      by_contra h; exact ha (isUnit_of_cohenResidue_ne_zero k p h)
    have hb0 : cohenResidue k p b = 0 := by
      by_contra h; exact hb (isUnit_of_cohenResidue_ne_zero k p h)
    have h1 : cohenResidue k p (a + b) = 0 := by rw [map_add, ha0, hb0, add_zero]
    have hne : cohenResidue k p (a + b) ≠ 0 := by
      intro h0
      obtain ⟨u, hu⟩ := hsum.exists_right_inv
      have := congrArg (cohenResidue k p) hu
      rw [map_mul, h0, zero_mul, map_one] at this
      exact zero_ne_one this
    exact hne h1

theorem maximalIdeal_cohenRing :
    maximalIdeal (CohenRing k p) = Ideal.span {(p : CohenRing k p)} := by
  ext x
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← ker_cohenResidue, RingHom.mem_ker]
  constructor
  · intro hnu
    by_contra hne
    exact hnu (isUnit_of_cohenResidue_ne_zero k p hne)
  · intro h0 hu
    obtain ⟨y, hy⟩ := hu.exists_right_inv
    have := congrArg (cohenResidue k p) hy
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this

instance instLipU4 : IsAdicComplete (maximalIdeal (CohenRing k p)) (CohenRing k p) := by
  rw [maximalIdeal_cohenRing]
  exact isAdicComplete_span_p k p

/-- Every nonzero element of `CohenRing k p` has the form `p ^ v * u` with `u` a unit. -/
private theorem exists_eq_p_pow_mul_unit {x : CohenRing k p} (hx : x ≠ 0) :
    ∃ (v : ℕ) (u : (CohenRing k p)ˣ), x = (p : CohenRing k p) ^ v * u := by
  classical
  let _ : IsHausdorff (Ideal.span {(p : CohenRing k p)}) (CohenRing k p) := isHausdorff_span_p k p
  have hex : ∃ n : ℕ, x ∉ Ideal.span {(p : CohenRing k p)} ^ (n + 1) := by
    by_contra hall
    push Not at hall
    have hx0 : x = 0 := IsHausdorff.haus' (I := Ideal.span {(p : CohenRing k p)})
      (x := x) fun n ↦ by
      rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
      cases n with
      | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
      | succ n => exact hall n
    exact hx hx0
  let v := Nat.find hex
  have hv_not : x ∉ Ideal.span {(p : CohenRing k p)} ^ (v + 1) := Nat.find_spec hex
  have hv_mem : x ∈ Ideal.span {(p : CohenRing k p)} ^ v := by
    cases hv : v with
    | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ m =>
      by_contra hnot
      exact Nat.find_min hex (show m < v by omega) hnot
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hv_mem
  obtain ⟨u, hxu⟩ := hv_mem
  have hu : IsUnit u := by
    by_contra hnu
    rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, maximalIdeal_cohenRing] at hnu
    apply hv_not
    rw [hxu, pow_succ]
    have hpv : (p : CohenRing k p) ^ v ∈ Ideal.span {(p : CohenRing k p)} ^ v := by
      rw [Ideal.span_singleton_pow]; exact Ideal.subset_span (Set.mem_singleton _)
    exact Ideal.mul_mem_mul hpv hnu
  exact ⟨v, hu.unit, hxu⟩

instance instLipU5 : IsPrincipalIdealRing (CohenRing k p) := by
  classical
  refine ⟨fun I ↦ ?_⟩
  by_cases hI : I = ⊥
  · subst hI; exact ⟨0, by simp⟩
  · have hne : ∃ x ∈ I, x ≠ 0 := by
      by_contra h; push Not at h
      exact hI (eq_bot_iff.mpr fun x hx ↦ Ideal.mem_bot.mpr (h x hx))
    have hexv : ∃ v : ℕ, ∃ x ∈ I, x ≠ 0 ∧ ∃ u : (CohenRing k p)ˣ,
        x = (p : CohenRing k p) ^ v * u := by
      obtain ⟨x, hxI, hx0⟩ := hne
      obtain ⟨v, u, rfl⟩ := exists_eq_p_pow_mul_unit k p hx0
      exact ⟨v, _, hxI, hx0, u, rfl⟩
    let v₀ := Nat.find hexv
    obtain ⟨x₀, hx₀I, _, u₀, hx₀_eq⟩ := Nat.find_spec hexv
    refine ⟨(p : CohenRing k p) ^ v₀, le_antisymm ?_ ?_⟩
    · intro y hyI
      by_cases hy0 : y = 0
      · subst hy0; exact zero_mem _
      · obtain ⟨v, u, rfl⟩ := exists_eq_p_pow_mul_unit k p hy0
        have hv_ge : v₀ ≤ v := Nat.find_min' hexv ⟨_, hyI, hy0, u, rfl⟩
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hv_ge
        rw [Ideal.mem_span_singleton]
        exact ⟨(p : CohenRing k p) ^ d * u, by rw [pow_add]; ring⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      have : (p : CohenRing k p) ^ v₀ = x₀ * (u₀⁻¹ : (CohenRing k p)ˣ) := by
        rw [hx₀_eq, mul_assoc, Units.mul_inv, mul_one]
      rw [this]
      exact I.mul_mem_right _ hx₀I

instance instLipU6 : IsDiscreteValuationRing (CohenRing k p) where
  not_a_field' := by
    rw [maximalIdeal_cohenRing, ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hp.out.ne_zero

/-- The canonical ring isomorphism `ResidueField (CohenRing k p) ≃+* k`. -/
noncomputable def cohenResidueEquiv : ResidueField (CohenRing k p) ≃+* k :=
  (Ideal.quotEquivOfEq (maximalIdeal_cohenRing k p ▸ (ker_cohenResidue k p).symm)).trans
    (RingHom.quotientKerEquivOfSurjective (cohenResidue_surjective k p))

@[simp]
theorem cohenResidueEquiv_residue (x : CohenRing k p) :
    cohenResidueEquiv k p (residue (CohenRing k p) x) = cohenResidue k p x := by
  simp only [cohenResidueEquiv]
  rfl

end Construction

private theorem witt_map_frobenius {R S : Type*} [CommRing R] [CommRing S] {p : ℕ} [Fact p.Prime]
    (f : R →+* S) (x : WittVector p R) :
    WittVector.map f (WittVector.frobenius x) = WittVector.frobenius (WittVector.map f x) := by
  ext j
  simp only [WittVector.map_coeff, WittVector.coeff_frobenius, MvPolynomial.aeval_def,
    MvPolynomial.hom_eval₂]
  have hf : f.comp (algebraMap ℤ R) = algebraMap ℤ S := RingHom.ext_int _ _
  have hfn : (fun i ↦ f (x.coeff i)) = (WittVector.map f x).coeff :=
    funext fun i ↦ (WittVector.map_coeff f x i).symm
  rw [hf, hfn]

section Lifting

variable {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]

/-- If `p ∈ I` and `u - v ∈ I ^ r` (`r ≥ 1`), then `u ^ p - v ^ p ∈ I ^ (r + 1)`. -/
private theorem pow_p_sub_pow_p_mem {A : Type v} [CommRing A] {I : Ideal A}
    (hpI : (p : A) ∈ I) {r : ℕ} (hr : 1 ≤ r) {u v : A} (huv : u - v ∈ I ^ r) :
    u ^ p - v ^ p ∈ I ^ (r + 1) := by
  let d := u - v
  have hu : u = v + d := by simp [d]
  rw [hu, add_pow, Finset.sum_range_succ]
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
  refine Ideal.sum_mem _ fun i hi ↦ ?_
  have hip : i < p := Finset.mem_range.mp hi
  by_cases hi0 : i = 0
  · subst hi0
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    have hle : r + 1 ≤ r * p := by
      have hp2 : 2 ≤ p := hp.out.two_le
      nlinarith
    exact Ideal.pow_le_pow_right hle (by rw [pow_mul]; exact Ideal.pow_mem_pow huv p)
  · have hpi : p ∣ p.choose i := Nat.Prime.dvd_choose_self hp.out hi0 hip
    obtain ⟨c, hc⟩ := hpi
    have hdp : d ^ (p - i) ∈ I ^ r := by
      have : d ^ (p - i) = d * d ^ (p - i - 1) := by
        conv_lhs => rw [show p - i = (p - i - 1) + 1 by omega]
        rw [pow_succ']
      rw [this]
      exact Ideal.mul_mem_right _ _ huv
    have hEq : v ^ i * d ^ (p - i) * (p.choose i : A) =
        (v ^ i * (c : A)) * ((p : A) * d ^ (p - i)) := by
      rw [hc, Nat.cast_mul]; ring
    rw [hEq, pow_succ']
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hpI hdp)

private theorem pow_p_pow_sub_mem {A : Type v} [CommRing A] {I : Ideal A}
    (hpI : (p : A) ∈ I) : ∀ (m : ℕ) {u v : A}, u - v ∈ I →
      u ^ (p ^ m) - v ^ (p ^ m) ∈ I ^ (m + 1) := by
  intro m
  induction m with
  | zero => intro u v huv; simpa using huv
  | succ m ih =>
    intro u v huv
    rw [pow_succ p m, pow_mul, pow_mul]
    exact pow_p_sub_pow_p_mem hpI (Nat.succ_le_succ (Nat.zero_le m)) (ih huv)

private theorem ghostComponent_sub_mem {A : Type v} [CommRing A] {I : Ideal A}
    (hpI : (p : A) ∈ I) (n : ℕ) {u v : WittVector p A}
    (huv : ∀ j, u.coeff j - v.coeff j ∈ I) :
    WittVector.ghostComponent n u - WittVector.ghostComponent n v ∈ I ^ n := by
  simp only [WittVector.ghostComponent_apply, aeval_wittPolynomial, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hfac : (p : A) ^ j * u.coeff j ^ (p ^ (n - j)) - (p : A) ^ j * v.coeff j ^ (p ^ (n - j)) =
      (p : A) ^ j * (u.coeff j ^ (p ^ (n - j)) - v.coeff j ^ (p ^ (n - j))) := by ring
  rw [hfac]
  by_cases hjeq : j = n
  · rw [hjeq]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hpI n)
  · have hlt : j < n := lt_of_le_of_ne hjn hjeq
    have hpow := pow_p_pow_sub_mem hpI (n - j) (huv j)
    have hmul : (p : A) ^ j * (u.coeff j ^ (p ^ (n - j)) - v.coeff j ^ (p ^ (n - j))) ∈
        I ^ (j + (n - j + 1)) := by
      rw [pow_add]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hpI j) hpow
    exact Ideal.pow_le_pow_right (by omega) hmul

/-- **Universal lifting property of mixed-characteristic Cohen rings**: given any complete local
ring `(A, 𝔪)` of residue characteristic `p` and any residue field embedding
`φ : k →+* ResidueField A`, there exists a local ring homomorphism `ψ : CohenRing k p →+* A`
inducing `φ` on residue fields. -/
theorem exists_cohenRing_hom {A : Type v} [CommRing A]
    [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A] [CharP (ResidueField A) p]
    (φ : k →+* ResidueField A) :
    ∃ ψ : CohenRing k p →+* A, IsLocalHom ψ ∧
      (residue A).comp ψ = φ.comp (cohenResidue k p) := by
  classical
  have hp_mem : (p : A) ∈ maximalIdeal A := by
    rw [← residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero]
  choose sec hsec using fun a : k ↦ residue_surjective (φ a)
  let liftW (w : WittVector p k) : WittVector p A := WittVector.mk p fun j ↦ sec (w.coeff j)
  have hmap_liftW (w : WittVector p k) :
      WittVector.map (residue A) (liftW w) = WittVector.map φ w := by
    ext j; simp [liftW, hsec]
  have hcongr_of_map {u v : WittVector p A}
      (h : WittVector.map (residue A) u = WittVector.map (residue A) v) :
      ∀ j, u.coeff j - v.coeff j ∈ maximalIdeal A := fun j ↦ by
    rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
    have hj := congrArg (fun x : WittVector p (ResidueField A) ↦ x.coeff j) h
    rwa [WittVector.map_coeff (residue A) u j, WittVector.map_coeff (residue A) v j] at hj
  let G (n : ℕ) : WittVector p k →+* A ⧸ maximalIdeal A ^ n :=
    { toFun := fun w ↦
        Ideal.Quotient.mk (maximalIdeal A ^ n) (WittVector.ghostComponent n (liftW w))
      map_one' := by
        change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk (maximalIdeal A ^ n) 1
        rw [Ideal.Quotient.eq, ← map_one (WittVector.ghostComponent (p := p) (R := A) n)]
        exact ghostComponent_sub_mem hp_mem n
          (hcongr_of_map (by rw [hmap_liftW, map_one, map_one]))
      map_mul' := fun x y ↦ by
        change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk (maximalIdeal A ^ n) _ *
          Ideal.Quotient.mk (maximalIdeal A ^ n) _
        rw [← map_mul, Ideal.Quotient.eq,
          ← map_mul (WittVector.ghostComponent (p := p) (R := A) n)]
        exact ghostComponent_sub_mem hp_mem n (hcongr_of_map (by
          rw [hmap_liftW, map_mul, map_mul, hmap_liftW, hmap_liftW]))
      map_zero' := by
        change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk (maximalIdeal A ^ n) 0
        rw [Ideal.Quotient.eq, ← map_zero (WittVector.ghostComponent (p := p) (R := A) n)]
        exact ghostComponent_sub_mem hp_mem n
          (hcongr_of_map (by rw [hmap_liftW, map_zero, map_zero]))
      map_add' := fun x y ↦ by
        change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk (maximalIdeal A ^ n) _ +
          Ideal.Quotient.mk (maximalIdeal A ^ n) _
        rw [← map_add, Ideal.Quotient.eq,
          ← map_add (WittVector.ghostComponent (p := p) (R := A) n)]
        exact ghostComponent_sub_mem hp_mem n (hcongr_of_map (by
          rw [hmap_liftW, map_add, map_add, hmap_liftW, hmap_liftW])) }
  have hG_teich (n : ℕ) (a : k) :
      G n (WittVector.teichmuller p a) =
        Ideal.Quotient.mk (maximalIdeal A ^ n) ((sec a) ^ (p ^ n)) := by
    change Ideal.Quotient.mk _ _ = _
    rw [Ideal.Quotient.eq, ← WittVector.ghostComponent_teichmuller (p := p) (sec a) n]
    exact ghostComponent_sub_mem hp_mem n (hcongr_of_map (by
      rw [hmap_liftW, WittVector.map_teichmuller, WittVector.map_teichmuller, hsec]))
  let mulP (n : ℕ) : A ⧸ maximalIdeal A ^ n →ₗ[A] A ⧸ maximalIdeal A ^ (n + 1) :=
    Submodule.liftQ (maximalIdeal A ^ n)
      (((maximalIdeal A ^ (n + 1)).mkQ).comp (LinearMap.mulLeft A (p : A))) fun a ha ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, pow_succ']
      exact Ideal.mul_mem_mul hp_mem ha
  have hmulP_mk (n : ℕ) (a : A) :
      mulP n (Ideal.Quotient.mk (maximalIdeal A ^ n) a) =
        Ideal.Quotient.mk (maximalIdeal A ^ (n + 1)) ((p : A) * a) := rfl
  have hmulP_mul (n : ℕ) (x : A ⧸ maximalIdeal A ^ n) (r : A) :
      mulP n (x * Ideal.Quotient.mk (maximalIdeal A ^ n) r) =
        mulP n x * Ideal.Quotient.mk (maximalIdeal A ^ (n + 1)) r := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change mulP n (Ideal.Quotient.mk _ (a * r)) = _
    rw [hmulP_mk, hmulP_mk, ← map_mul, mul_assoc]
  have hG_versh (n : ℕ) (u : WittVector p k) :
      G (n + 1) (WittVector.verschiebung u) = mulP n (G n u) := by
    change Ideal.Quotient.mk _ _ = mulP n (Ideal.Quotient.mk _ _)
    rw [hmulP_mk, Ideal.Quotient.eq, ← WittVector.ghostComponent_verschiebung (liftW u) n]
    exact ghostComponent_sub_mem hp_mem (n + 1) (hcongr_of_map (by
      rw [hmap_liftW, WittVector.map_verschiebung, WittVector.map_verschiebung, hmap_liftW]))
  have hG_frob (m d : ℕ) (w : WittVector p k) :
      Ideal.Quotient.factorPow (maximalIdeal A) (Nat.le_add_right m d) (G (m + d) w) =
        G m (wittFrobPow k p d w) := by
    have hfac (a : A) : Ideal.Quotient.factorPow (maximalIdeal A) (Nat.le_add_right m d)
        (Ideal.Quotient.mk (maximalIdeal A ^ (m + d)) a) =
        Ideal.Quotient.mk (maximalIdeal A ^ m) a := rfl
    change Ideal.Quotient.factorPow _ _ (Ideal.Quotient.mk _ _) = Ideal.Quotient.mk _ _
    rw [hfac, Ideal.Quotient.eq]
    have hfrob_ghost : ∀ (t r : ℕ) (x : WittVector p A),
        WittVector.ghostComponent r (WittVector.frobenius^[t] x) =
          WittVector.ghostComponent (r + t) x := by
      intro t
      induction t with
      | zero => intro r x; simp
      | succ t ih =>
        intro r x
        rw [Function.iterate_succ_apply', WittVector.ghostComponent_frobenius, ih,
          show r + 1 + t = r + (t + 1) by omega]
    rw [← hfrob_ghost d m (liftW w)]
    refine ghostComponent_sub_mem hp_mem m (hcongr_of_map ?_)
    have hmap_frob : ∀ t (x : WittVector p A),
        WittVector.map (residue A) (WittVector.frobenius^[t] x) =
          WittVector.frobenius^[t] (WittVector.map (residue A) x) := by
      intro t
      induction t with
      | zero => intro x; rfl
      | succ t ih =>
        intro x
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          witt_map_frobenius (residue A), ih]
    rw [hmap_frob, hmap_liftW, hmap_liftW]
    clear hfrob_ghost hmap_frob hfac
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [Function.iterate_succ_apply', wittFrobPow, RingHom.comp_apply,
        witt_map_frobenius φ, ih]
  let ψ_mv (n : ℕ) : MvPolynomial (chosenPBasis k p) (WittVector p k) →+*
      A ⧸ maximalIdeal A ^ n :=
    MvPolynomial.eval₂Hom (G n) (fun b ↦ Ideal.Quotient.mk (maximalIdeal A ^ n) (sec b.1))
  have hker_eval : ∀ (n : ℕ) (P : MvPolynomial (chosenPBasis k p) (WittVector p k)),
      cohenEval k p n P ∈ Ideal.span {(p : WittVector p (PerfectClosure k p))} ^ n →
        ψ_mv n P = 0 := by
    intro n
    induction n with
    | zero =>
      intro P _
      have htop : maximalIdeal A ^ 0 = ⊤ := by rw [pow_zero, Ideal.one_eq_top]
      have : Subsingleton (A ⧸ maximalIdeal A ^ 0) := by
        rw [htop]; exact Ideal.Quotient.subsingleton_iff.mpr rfl
      exact Subsingleton.elim _ _
    | succ n ih =>
      intro P hP
      obtain ⟨Q, hQ_deg, hPQ⟩ := exists_mvPolynomial_reduced (pow_pos hp.out.pos (n + 1))
        (fun b : chosenPBasis k p ↦ WittVector.teichmuller p b.1) P
      have hJ_ev : Ideal.span (Set.range fun b : chosenPBasis k p ↦
          MvPolynomial.X b ^ (p ^ (n + 1)) - MvPolynomial.C (WittVector.teichmuller p b.1)) ≤
          RingHom.ker (cohenEval k p (n + 1)) := by
        rw [Ideal.span_le]; rintro _ ⟨b, rfl⟩; exact cohenEval_kill_rel k p (n + 1) b
      have hJ_ψ : Ideal.span (Set.range fun b : chosenPBasis k p ↦
          MvPolynomial.X b ^ (p ^ (n + 1)) - MvPolynomial.C (WittVector.teichmuller p b.1)) ≤
          RingHom.ker (ψ_mv (n + 1)) := by
        rw [Ideal.span_le]; rintro _ ⟨b, rfl⟩
        change ψ_mv (n + 1) (MvPolynomial.X b ^ (p ^ (n + 1)) -
          MvPolynomial.C (WittVector.teichmuller p b.1)) = 0
        rw [map_sub, map_pow]
        simp only [ψ_mv, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, hG_teich, ← map_pow,
          sub_self]
      have hQ_ev_eq : cohenEval k p (n + 1) P = cohenEval k p (n + 1) Q := by
        have h0 := hJ_ev hPQ; rw [RingHom.mem_ker, map_sub, sub_eq_zero] at h0; exact h0
      have hQ_ψ_eq : ψ_mv (n + 1) P = ψ_mv (n + 1) Q := by
        have h0 := hJ_ψ hPQ; rw [RingHom.mem_ker, map_sub, sub_eq_zero] at h0; exact h0
      rw [hQ_ev_eq] at hP
      rw [hQ_ψ_eq]
      have hQ0 : (cohenEval k p (n + 1) Q).coeff 0 = 0 := by
        have h1 : cohenEval k p (n + 1) Q ∈
            Ideal.span {(p : WittVector p (PerfectClosure k p))} :=
          Ideal.pow_le_self (Nat.succ_ne_zero n) hP
        rwa [← WittVector.ker_constantCoeff] at h1
      have hcoeff0 := coeff_zero_eq_zero_of_cohenEval_coeff_zero k p hQ_deg hQ0
      have hex (m : chosenPBasis k p →₀ ℕ) (hm : m ∈ Q.support) :
          ∃ u : WittVector p k, Q.coeff m = WittVector.verschiebung u := by
        refine ⟨(Q.coeff m).shift 1, ?_⟩
        simpa using WittVector.eq_iterate_verschiebung (x := Q.coeff m) (n := 1)
          (fun i hi ↦ by obtain rfl : i = 0 := Nat.lt_one_iff.mp hi; exact hcoeff0 m hm)
      choose u hu using fun m : Q.support ↦ hex m.1 m.2
      let Q' : MvPolynomial (chosenPBasis k p) (WittVector p k) :=
        ∑ m ∈ Q.support.attach, MvPolynomial.monomial m.1 (u m)
      have hev_eq : cohenEval k p (n + 1) Q =
          (p : WittVector p (PerfectClosure k p)) * cohenEval k p n Q' := by
        conv_lhs => rw [MvPolynomial.as_sum Q]
        rw [map_sum, map_sum, Finset.mul_sum, ← Finset.sum_attach Q.support]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [hu m]
        simp only [cohenEval, MvPolynomial.eval₂Hom_monomial, RingHom.comp_apply,
          wittFrobPow_verschiebung, map_mul, map_natCast, mul_assoc]
      have hQ'_mem : cohenEval k p n Q' ∈
          Ideal.span {(p : WittVector p (PerfectClosure k p))} ^ n := by
        rw [hev_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hP
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        obtain ⟨w, hw⟩ := hP
        refine ⟨w, ?_⟩
        have hmul : (cohenEval k p n Q' - (p : WittVector p (PerfectClosure k p)) ^ n * w) *
            (p : WittVector p (PerfectClosure k p)) = 0 := by
          calc (cohenEval k p n Q' - p ^ n * w) * p
              = p * cohenEval k p n Q' - p ^ (n + 1) * w := by rw [pow_succ']; ring
            _ = 0 := sub_eq_zero.mpr hw
        exact sub_eq_zero.mp (WittVector.eq_zero_of_p_mul_eq_zero _ hmul)
      have hψ_Q' : ψ_mv n Q' = 0 := ih Q' hQ'_mem
      have hψ_eq : ψ_mv (n + 1) Q = mulP n (ψ_mv n Q') := by
        conv_lhs => rw [MvPolynomial.as_sum Q]
        rw [map_sum, map_sum, map_sum, ← Finset.sum_attach Q.support]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [hu m]
        simp only [ψ_mv, MvPolynomial.eval₂Hom_monomial, hG_versh]
        have hprod (r : ℕ) : (m.1.prod fun b e ↦
            (Ideal.Quotient.mk (maximalIdeal A ^ r) (sec b.1)) ^ e) =
            Ideal.Quotient.mk (maximalIdeal A ^ r) (m.1.prod fun b e ↦ (sec b.1) ^ e) := by
          simp only [Finsupp.prod, map_prod, map_pow]
        rw [hprod (n + 1), hprod n, hmulP_mul]
      rw [hψ_eq, hψ_Q', map_zero]
  -- Define compatible maps `Φ n : CohenRing k p →+* A ⧸ maximalIdeal A ^ n`.
  have hexP (n : ℕ) (x : CohenRing k p) :
      ∃ P : MvPolynomial (chosenPBasis k p) (WittVector p k),
        (x : WittVector p (PerfectClosure k p)) - cohenEval k p n P ∈
          Ideal.span {(p : WittVector p (PerfectClosure k p))} ^ n := by
    obtain ⟨s, ⟨P, rfl⟩, hds⟩ := x.2 n
    exact ⟨P, hds⟩
  choose liftP hliftP using hexP
  have hψ_well (n : ℕ) {x : CohenRing k p} {P : MvPolynomial (chosenPBasis k p) (WittVector p k)}
      (hP : (x : WittVector p (PerfectClosure k p)) - cohenEval k p n P ∈
        Ideal.span {(p : WittVector p (PerfectClosure k p))} ^ n) :
      ψ_mv n P = ψ_mv n (liftP n x) := by
    rw [← sub_eq_zero, ← map_sub]
    refine hker_eval n (P - liftP n x) ?_
    have : cohenEval k p n (P - liftP n x) =
        ((x : WittVector p (PerfectClosure k p)) - cohenEval k p n (liftP n x)) -
        ((x : WittVector p (PerfectClosure k p)) - cohenEval k p n P) := by
      rw [map_sub]; ring
    rw [this]; exact sub_mem (hliftP n x) hP
  let Φ (n : ℕ) : CohenRing k p →+* A ⧸ maximalIdeal A ^ n :=
    { toFun := fun x ↦ ψ_mv n (liftP n x)
      map_one' := by
        rw [← map_one (ψ_mv n)]
        exact (hψ_well n (P := 1) (by simp)).symm
      map_mul' := fun x y ↦ by
        rw [← map_mul (ψ_mv n)]
        refine (hψ_well n (P := liftP n x * liftP n y) ?_).symm
        have : ((x * y : CohenRing k p) : WittVector p (PerfectClosure k p)) -
            cohenEval k p n (liftP n x * liftP n y) =
            ((x : WittVector p (PerfectClosure k p)) - cohenEval k p n (liftP n x)) * y.1 +
            cohenEval k p n (liftP n x) *
              ((y : WittVector p (PerfectClosure k p)) - cohenEval k p n (liftP n y)) := by
          rw [Subring.coe_mul, map_mul]; ring
        rw [this]
        exact add_mem (Ideal.mul_mem_right _ _ (hliftP n x)) (Ideal.mul_mem_left _ _ (hliftP n y))
      map_zero' := by
        rw [← map_zero (ψ_mv n)]
        exact (hψ_well n (P := 0) (by simp)).symm
      map_add' := fun x y ↦ by
        rw [← map_add (ψ_mv n)]
        refine (hψ_well n (P := liftP n x + liftP n y) ?_).symm
        have : ((x + y : CohenRing k p) : WittVector p (PerfectClosure k p)) -
            cohenEval k p n (liftP n x + liftP n y) =
            ((x : WittVector p (PerfectClosure k p)) - cohenEval k p n (liftP n x)) +
            ((y : WittVector p (PerfectClosure k p)) - cohenEval k p n (liftP n y)) := by
          rw [Subring.coe_add, map_add]; ring
        rw [this]; exact add_mem (hliftP n x) (hliftP n y) }
  have hcompat : ∀ {m n : ℕ} (hmn : m ≤ n),
      (Ideal.Quotient.factorPow (maximalIdeal A) hmn).comp (Φ n) = Φ m := by
    intro m n hmn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    ext x
    change Ideal.Quotient.factorPow (maximalIdeal A) (Nat.le_add_right m d)
      (ψ_mv (m + d) (liftP (m + d) x)) = ψ_mv m (liftP m x)
    have hP_m : (x : WittVector p (PerfectClosure k p)) -
        cohenEval k p m (MvPolynomial.map (wittFrobPow k p d) (liftP (m + d) x)) ∈
        Ideal.span {(p : WittVector p (PerfectClosure k p))} ^ m := by
      rw [← cohenEval_add]
      exact Ideal.pow_le_pow_right (Nat.le_add_right m d) (hliftP (m + d) x)
    rw [← hψ_well m hP_m]
    generalize liftP (m + d) x = P
    have hfac (a : A) : Ideal.Quotient.factorPow (maximalIdeal A) (Nat.le_add_right m d)
        (Ideal.Quotient.mk (maximalIdeal A ^ (m + d)) a) =
        Ideal.Quotient.mk (maximalIdeal A ^ m) a := rfl
    induction P using MvPolynomial.induction_on with
    | C w =>
      simp only [ψ_mv, MvPolynomial.eval₂Hom_C, MvPolynomial.map_C]
      exact hG_frob m d w
    | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | mul_X p₁ b h₁ =>
      simp only [ψ_mv, map_mul, MvPolynomial.map_X, MvPolynomial.eval₂Hom_X', h₁, hfac]
  let ψ : CohenRing k p →+* A := IsAdicComplete.liftRingHom (maximalIdeal A) Φ hcompat
  have hres : (residue A).comp ψ = φ.comp (cohenResidue k p) := by
    ext x
    let q1 : A ⧸ maximalIdeal A ^ 1 →+* ResidueField A :=
      Ideal.Quotient.lift (maximalIdeal A ^ 1) (residue A) (by
        rw [pow_one]; intro a ha; exact (residue_eq_zero_iff a).mpr ha)
    have hq1_mk (a : A) : q1 (Ideal.Quotient.mk (maximalIdeal A ^ 1) a) = residue A a := rfl
    change residue A (ψ x) = φ (cohenResidue k p x)
    rw [← hq1_mk, IsAdicComplete.mk_liftRingHom]
    change q1 (ψ_mv 1 (liftP 1 x)) = φ (cohenResidue k p x)
    have hx_eq : cohenResidue k p x =
        MvPolynomial.eval₂Hom (iterateFrobenius k p 1) (fun b : chosenPBasis k p ↦ (b : k))
          (MvPolynomial.map WittVector.constantCoeff (liftP 1 x)) := by
      apply (PerfectClosure.of k p).injective
      rw [of_cohenResidue, ← cohenEval_coeff_zero]
      have h1 := hliftP 1 x
      rw [pow_one, ← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub, sub_eq_zero] at h1
      exact h1
    rw [hx_eq]
    generalize liftP 1 x = P
    induction P using MvPolynomial.induction_on with
    | C w =>
      simp only [ψ_mv, MvPolynomial.eval₂Hom_C, MvPolynomial.map_C,
        WittVector.constantCoeff_apply, iterateFrobenius_def, pow_one]
      change q1 (Ideal.Quotient.mk (maximalIdeal A ^ 1) (WittVector.ghostComponent 1 (liftW w))) =
        φ (w.coeff 0 ^ p)
      rw [hq1_mk, WittVector.ghostComponent_apply, aeval_wittPolynomial, Finset.sum_range_succ,
        Finset.sum_range_one]
      simp only [pow_zero, one_mul, Nat.sub_zero, pow_one, Nat.sub_self, map_add, map_mul,
        map_pow, map_natCast, liftW, hsec, CharP.cast_eq_zero, zero_mul, add_zero]
    | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | mul_X p₁ b h₁ =>
      simp only [ψ_mv, map_mul, MvPolynomial.eval₂Hom_X', hq1_mk, hsec, MvPolynomial.map_X, h₁]
  refine ⟨ψ, ?_, hres⟩
  refine ⟨fun x hx ↦ ?_⟩
  by_contra hnu
  rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, maximalIdeal_cohenRing,
    ← ker_cohenResidue, RingHom.mem_ker] at hnu
  have h0 : residue A (ψ x) = 0 := by
    have := RingHom.congr_fun hres x
    simp only [RingHom.comp_apply, hnu, map_zero] at this
    exact this
  exact (residue_ne_zero_iff_isUnit (ψ x)).mpr hx h0

end Lifting

end MixedCharCohenRing

end AlgebraicGeometry
