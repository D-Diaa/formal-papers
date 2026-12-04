module

public import PaperLib.RingTheory.PrincipalIdealDomain.SmithNormalForm
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Polynomial.Module.AEval
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Matrix.Block
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-!
# Structure Theorems for Finitely Generated Modules over PIDs and Rational Canonical Form

Using the Smith normal form existence theorem from
`PaperLib.RingTheory.PrincipalIdealDomain.SmithNormalForm`, this module derives the
invariant-factor and elementary-divisor structure theorems for finitely generated modules over a
principal ideal domain, proves uniqueness of free rank and invariant factors up to associates, and
specializes to finitely generated abelian groups and the Frobenius rational canonical form of
endomorphisms over a field.

## Main Definitions

- `PaperLib.RingTheory.InjectiveSpecSmith.companion`: the `n × n` Frobenius companion matrix of a
  polynomial `p : R[X]`.

## Main Results

- `PaperLib.RingTheory.InjectiveSpecSmith.fgModule_invariantFactor_decomposition_pid`:
  invariant-factor decomposition of finitely generated modules over a PID.
- `PaperLib.RingTheory.InjectiveSpecSmith.fgModule_invariantFactor_uniqueness_pid`: uniqueness of
  free rank and invariant factors up to associates.
- `PaperLib.RingTheory.InjectiveSpecSmith.fgModule_elementaryDivisor_decomposition_pid`: primary
  cyclic elementary-divisor decomposition for finitely generated modules over a PID.
- `PaperLib.RingTheory.InjectiveSpecSmith.fgAddCommGroup_invariantFactor_and_elementaryDivisor`:
  specialization to finitely generated abelian groups.
- `PaperLib.RingTheory.InjectiveSpecSmith.charpoly_companion`: characteristic polynomial of
  `companion n p` for a monic polynomial `p` of degree `n`.
- `PaperLib.RingTheory.InjectiveSpecSmith.minpoly_companion`: minimal polynomial of `companion`
  for a monic polynomial over a field.
- `PaperLib.RingTheory.InjectiveSpecSmith.frobenius_rationalCanonicalForm_over_field`: rational
  canonical form via `Module.AEval` and companion blocks `companion`.
-/

public section

universe u v

namespace PaperLib.RingTheory.InjectiveSpecSmith

open Polynomial
open scoped DirectSum Matrix

private def splitFinEquivMod {r m : ℕ} (hrm : r ≤ m) : Fin r ⊕ Fin (m - r) ≃ Fin m :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hrm))

/-! ### Structure theorems for finitely generated modules over a PID and specializations -/

section StructureTheoremsPID

private lemma downClosed_iff_lt_card {r : ℕ} {P : Fin r → Prop} [DecidablePred P]
    (hdown : ∀ i j : Fin r, i ≤ j → P j → P i) (i : Fin r) :
    P i ↔ (i : ℕ) < (Finset.univ.filter P).card := by
  constructor
  · intro hi
    have hsub : Finset.Iic i ⊆ Finset.univ.filter P := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hdown j i (Finset.mem_Iic.mp hj) hi⟩
    have hle := Finset.card_le_card hsub; rw [Fin.card_Iic] at hle; omega
  · intro hlt; by_contra hni
    have hsub : Finset.univ.filter P ⊆ Finset.Iio i := fun j hj ↦ Finset.mem_Iio.mpr <| by
      by_contra hge; exact hni (hdown i j (le_of_not_gt hge) (Finset.mem_filter.mp hj).2)
    have hle := Finset.card_le_card hsub; rw [Fin.card_Iio] at hle; omega

private lemma upClosed_iff_sub_le_card {r : ℕ} {P : Fin r → Prop} [DecidablePred P]
    (hup : ∀ i j : Fin r, i ≤ j → P i → P j) (i : Fin r) :
    P i ↔ r - (i : ℕ) ≤ (Finset.univ.filter P).card := by
  constructor
  · intro hi
    have hsub : Finset.Ici i ⊆ Finset.univ.filter P := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hup i j (Finset.mem_Ici.mp hj) hi⟩
    have hle := Finset.card_le_card hsub; rw [Fin.card_Ici] at hle; exact hle
  · intro hge; by_contra hni
    have hsub : Finset.univ.filter P ⊆ Finset.Ioi i := fun j hj ↦ Finset.mem_Ioi.mpr <| by
      by_contra hle; exact hni (hup j i (le_of_not_gt hle) (Finset.mem_filter.mp hj).2)
    have hle := Finset.card_le_card hsub; rw [Fin.card_Ioi] at hle; have := i.2; omega

/-- **Invariant-factor structure theorem for finitely generated modules over a PID.** Every
finitely generated module `M` over a PID `R` decomposes as a product of a finite-rank free
module `(Fin n →₀ R)` and a finite direct sum of cyclic torsion modules `R ⧸ Ideal.span {d i}`
whose nonzero non-unit generators `d : Fin s → R` form a divisibility chain. -/
theorem fgModule_invariantFactor_decomposition_pid {R : Type u} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ (n s : ℕ) (d : Fin s → R),
      (∀ i, d i ≠ 0) ∧ (∀ i, ¬ IsUnit (d i)) ∧ IsDivisibilityChain d ∧
      Nonempty (M ≃ₗ[R] (Fin n →₀ R) × ⨁ i : Fin s, R ⧸ Ideal.span {d i}) := by
  classical
  obtain ⟨m, v, hv⟩ := Module.Finite.exists_fin (R := R) (M := M)
  let π : (Fin m → R) →ₗ[R] M :=
    (Finsupp.linearCombination R v).comp
      (Finsupp.linearEquivFunOnFinite R R (Fin m)).symm.toLinearMap
  have hπ : Function.Surjective π := fun x ↦ by
    obtain ⟨c, rfl⟩ : x ∈ LinearMap.range (Finsupp.linearCombination R v) := by
      rw [Finsupp.range_linearCombination, hv]; exact Submodule.mem_top
    exact ⟨Finsupp.linearEquivFunOnFinite R R (Fin m) c, by simp [π]⟩
  obtain ⟨l, bK⟩ := Submodule.basisOfPid (Pi.basisFun R (Fin m)) (LinearMap.ker π)
  let A : Matrix (Fin m) (Fin l) R := Matrix.of fun i j ↦ (bK j : Fin m → R) i
  have hrangeA : LinearMap.range A.mulVecLin = LinearMap.ker π := by
    ext x; constructor
    · rintro ⟨y, rfl⟩
      have hsum : A.mulVecLin y = ∑ j : Fin l, y j • (bK j : Fin m → R) := by
        ext i; simp [A, Matrix.mulVec, dotProduct, mul_comm]
      rw [hsum]; exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (bK j).2
    · intro hx; refine ⟨fun j ↦ bK.repr ⟨x, hx⟩ j, ?_⟩
      ext i
      let ev : LinearMap.ker π →ₗ[R] R := (LinearMap.proj i).comp (LinearMap.ker π).subtype
      have hrepr := congrArg ev (bK.sum_repr ⟨x, hx⟩)
      simp only [ev, map_sum, map_smul, LinearMap.comp_apply, Submodule.subtype_apply,
        LinearMap.proj_apply, smul_eq_mul] at hrepr
      simpa [A, Matrix.mulVec, dotProduct, mul_comm] using hrepr
  obtain ⟨r, hrm, hrl, P, Q, a, ha₀, ha_chain, hPAQ⟩ := exists_smithNormalForm_pid A
  let eP : (Fin m → R) ≃ₗ[R] (Fin m → R) :=
    LinearEquiv.ofLinearMap (P : Matrix (Fin m) (Fin m) R).mulVecLin
      ((P⁻¹ : GL (Fin m) R) : Matrix (Fin m) (Fin m) R).mulVecLin
      (by rw [← Matrix.mulVecLin_mul, P.mul_inv, Matrix.mulVecLin_one])
      (by rw [← Matrix.mulVecLin_mul, P.inv_mul, Matrix.mulVecLin_one])
  let I_fn : Fin m → Ideal R := fun i ↦ if hi : (i : ℕ) < r then Ideal.span {a ⟨i, hi⟩} else ⊥
  have hmap : Submodule.map (eP : (Fin m → R) →ₗ[R] (Fin m → R)) (LinearMap.ker π) =
      Submodule.pi Set.univ fun i : Fin m ↦ (I_fn i : Submodule R R) := by
    rw [← hrangeA]; ext x
    simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_pi, Set.mem_univ,
      forall_true_left]
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩ i
      let z : Fin l → R := ((Q⁻¹ : GL (Fin l) R) : Matrix (Fin l) (Fin l) R) *ᵥ y
      have hxyz : eP (A.mulVecLin y) = rectDiagonal m l a *ᵥ z := by
        change (P : Matrix _ _ R) *ᵥ (A *ᵥ y) = rectDiagonal m l a *ᵥ z
        rw [← hPAQ, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; simp [Matrix.mul_assoc]
      change (eP (A.mulVecLin y)) i ∈ I_fn i
      rw [hxyz, rectDiagonal_mulVec_apply]
      by_cases hi : (i : ℕ) < r
      · have hil : (i : ℕ) < l := lt_of_lt_of_le hi hrl
        simp only [I_fn, hi, hil, and_self, ↓reduceDIte]
        exact Ideal.mem_span_singleton.mpr ⟨z ⟨i, hil⟩, rfl⟩
      · simp only [I_fn, hi, false_and, ↓reduceDIte, Submodule.mem_bot]
    · intro hx
      let z : Fin l → R := fun j ↦
        if hj : (j : ℕ) < r then
          (Ideal.mem_span_singleton.mp (by
            simpa [I_fn, hj] using hx ⟨j, lt_of_lt_of_le hj hrm⟩)).choose
        else 0
      refine ⟨A.mulVecLin ((Q : Matrix (Fin l) (Fin l) R) *ᵥ z), ⟨_, rfl⟩, ?_⟩
      have hcalc : eP (A.mulVecLin ((Q : Matrix (Fin l) (Fin l) R) *ᵥ z)) =
          rectDiagonal m l a *ᵥ z := by
        change (P : Matrix (Fin m) (Fin m) R) *ᵥ
            (A *ᵥ ((Q : Matrix (Fin l) (Fin l) R) *ᵥ z)) = _
        rw [← hPAQ, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      change eP (A.mulVecLin ((Q : Matrix (Fin l) (Fin l) R) *ᵥ z)) = x
      rw [hcalc]; ext i; rw [rectDiagonal_mulVec_apply]
      by_cases hi : (i : ℕ) < r
      · have hil : (i : ℕ) < l := lt_of_lt_of_le hi hrl
        simp only [hi, hil, and_self, ↓reduceDIte, z]
        exact (Ideal.mem_span_singleton.mp (by
          simpa [I_fn, hi] using hx ⟨i, lt_of_lt_of_le hi hrm⟩)).choose_spec.symm
      · simp only [hi, false_and, ↓reduceDIte]
        exact (show x i = 0 by simpa [I_fn, hi] using hx i).symm
  let ψ : (Fin m → R) →ₗ[R] ∀ i : Fin m, R ⧸ I_fn i :=
    { toFun := fun x i ↦ Ideal.Quotient.mk (I_fn i) (x i)
      map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; rfl }
  have hkerψ : LinearMap.ker ψ =
    Submodule.pi Set.univ fun i : Fin m ↦ (I_fn i : Submodule R R) := by
    ext x; simp [ψ, funext_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hsurjψ : Function.Surjective ψ := fun f ↦
    ⟨fun i ↦ (Ideal.Quotient.mk_surjective (f i)).choose,
      by ext i; exact (Ideal.Quotient.mk_surjective (f i)).choose_spec⟩
  let e1 : M ≃ₗ[R] ∀ i : Fin m, R ⧸ I_fn i :=
    (π.quotKerEquivOfSurjective hπ).symm.trans <|
      (Submodule.Quotient.equiv _ _ eP hmap).trans <|
      (Submodule.quotEquivOfEq _ _ hkerψ.symm).trans (ψ.quotKerEquivOfSurjective hsurjψ)
  let t : ℕ := (Finset.univ.filter fun j : Fin r ↦ IsUnit (a j)).card
  have htr : t ≤ r := by simpa using Finset.card_filter_le (Finset.univ : Finset (Fin r)) _
  have hunit_iff : ∀ j : Fin r, IsUnit (a j) ↔ (j : ℕ) < t :=
    downClosed_iff_lt_card fun i j hij hj ↦ isUnit_of_dvd_unit (ha_chain.mono hij) hj
  let d : Fin (r - t) → R := fun j ↦ a ⟨t + j.1, by omega⟩
  have hdu : ∀ j, ¬ IsUnit (d j) := fun j ↦ by
    rw [hunit_iff]; change ¬ (t + j.1 < t); omega
  have hdc : IsDivisibilityChain d := isDivisibilityChain_iff.mpr fun i j hij ↦
    ha_chain.mono (show (⟨t + i.1, by omega⟩ : Fin r) ≤ ⟨t + j.1, by omega⟩ from
      Nat.add_le_add_left hij t)
  let eIdx : (Fin t ⊕ Fin (r - t)) ⊕ Fin (m - r) ≃ Fin m :=
    (Equiv.sumCongr (splitFinEquivMod htr) (Equiv.refl _)).trans (splitFinEquivMod hrm)
  let e2 : (∀ i : Fin m, R ⧸ I_fn i) ≃ₗ[R]
      ((∀ i : Fin t, R ⧸ I_fn (eIdx (Sum.inl (Sum.inl i)))) ×
       (∀ j : Fin (r - t), R ⧸ I_fn (eIdx (Sum.inl (Sum.inr j))))) ×
       (∀ k : Fin (m - r), R ⧸ I_fn (eIdx (Sum.inr k))) :=
    { toFun := fun f ↦ ((fun i ↦ f _, fun j ↦ f _), fun k ↦ f _)
      invFun := fun g ↦
        (Equiv.piCongrLeft (fun x ↦ R ⧸ I_fn x) eIdx) fun s ↦ match s with
          | Sum.inl (Sum.inl i) => g.1.1 i
          | Sum.inl (Sum.inr j) => g.1.2 j
          | Sum.inr k => g.2 k
      left_inv := fun f ↦ funext fun i ↦ by
        obtain ⟨s, rfl⟩ := eIdx.surjective i
        rcases s with (i | j) | k <;> simp [Equiv.piCongrLeft_apply_apply]
      right_inv := fun ⟨⟨g1, g2⟩, g3⟩ ↦ by
        ext x
        · simp [Equiv.piCongrLeft_apply_apply]
        · simp [Equiv.piCongrLeft_apply_apply]
        · simp [Equiv.piCongrLeft_apply_apply]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hsubT : Subsingleton (∀ i : Fin t, R ⧸ I_fn (eIdx (Sum.inl (Sum.inl i)))) := by
    refine ⟨fun f g ↦ funext fun i ↦ ?_⟩
    have hval : (eIdx (Sum.inl (Sum.inl i)) : ℕ) = i.1 := by
      simp [eIdx, splitFinEquivMod, finSumFinEquiv_apply_left]
    have hI : I_fn (eIdx (Sum.inl (Sum.inl i))) = ⊤ := by
      dsimp only [I_fn]
      simp only [show (eIdx (Sum.inl (Sum.inl i)) : ℕ) < r by omega, ↓reduceDIte,
        Ideal.span_singleton_eq_top]
      exact (hunit_iff ⟨_, by omega⟩).mpr (by dsimp; omega)
    exact (Submodule.Quotient.subsingleton_iff.mpr hI).elim (f i) (g i)
  let eTor : (∀ j : Fin (r - t), R ⧸ I_fn (eIdx (Sum.inl (Sum.inr j)))) ≃ₗ[R]
      ∀ j : Fin (r - t), R ⧸ Ideal.span {d j} :=
    LinearEquiv.piCongrRight fun j ↦ Submodule.quotEquivOfEq _ _ (by
      have hval : (eIdx (Sum.inl (Sum.inr j)) : ℕ) = t + j.1 := by
        simp [eIdx, splitFinEquivMod, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
      dsimp only [I_fn]
      simp only [show (eIdx (Sum.inl (Sum.inr j)) : ℕ) < r by omega, ↓reduceDIte]
      have hfin : (⟨(eIdx (Sum.inl (Sum.inr j)) : ℕ), by omega⟩ : Fin r) =
          ⟨t + j.1, by omega⟩ := Fin.ext hval
      rw [hfin])
  let eFree : (∀ k : Fin (m - r), R ⧸ I_fn (eIdx (Sum.inr k))) ≃ₗ[R] (Fin (m - r) → R) :=
    LinearEquiv.piCongrRight fun k ↦ Submodule.quotEquivOfEqBot _ (by
      have hval : (eIdx (Sum.inr k) : ℕ) = r + k.1 := by
        simp [eIdx, splitFinEquivMod, finSumFinEquiv_apply_right]
      dsimp only [I_fn]; exact dite_eq_right_iff.mpr fun h ↦ by omega)
  let eDrop0 : (((∀ i : Fin t, R ⧸ I_fn (eIdx (Sum.inl (Sum.inl i)))) ×
      (∀ j : Fin (r - t), R ⧸ I_fn (eIdx (Sum.inl (Sum.inr j))))) ×
      (∀ k : Fin (m - r), R ⧸ I_fn (eIdx (Sum.inr k)))) ≃ₗ[R]
      ((∀ k : Fin (m - r), R ⧸ I_fn (eIdx (Sum.inr k))) ×
      (∀ j : Fin (r - t), R ⧸ I_fn (eIdx (Sum.inl (Sum.inr j))))) :=
    { toFun := fun x ↦ (x.2, x.1.2)
      invFun := fun y ↦ ((0, y.2), y.1)
      left_inv := fun x ↦ Prod.ext (Prod.ext (hsubT.elim _ _) rfl) rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let eDrop : (((∀ i : Fin t, R ⧸ I_fn (eIdx (Sum.inl (Sum.inl i)))) ×
      (∀ j : Fin (r - t), R ⧸ I_fn (eIdx (Sum.inl (Sum.inr j))))) ×
      (∀ k : Fin (m - r), R ⧸ I_fn (eIdx (Sum.inr k)))) ≃ₗ[R]
      ((Fin (m - r) →₀ R) × ⨁ j : Fin (r - t), R ⧸ Ideal.span {d j}) :=
    eDrop0.trans <|
      (eFree.trans (Finsupp.linearEquivFunOnFinite R R (Fin (m - r))).symm).prodCongr
        (eTor.trans (DirectSum.linearEquivFunOnFintype R (Fin (r - t)) _).symm)
  exact ⟨m - r, r - t, d, fun j ↦ ha₀ _, hdu, hdc, ⟨e1.trans (e2.trans eDrop)⟩⟩

private lemma associated_of_dvd_irreducible {R : Type u} [CommRing R]
    {z p : R} (hz : Irreducible z) (hp : Irreducible p) (hzp : z ∣ p) : Associated p z := by
  obtain ⟨c, hc⟩ := hzp
  rcases hp.isUnit_or_isUnit hc with hzu | hcu
  · exact absurd hzu hz.not_isUnit
  · exact ⟨(hcu.unit⁻¹ : Rˣ), by
      calc p * ↑(hcu.unit⁻¹ : Rˣ) = z * (c * ↑hcu.unit⁻¹) := by rw [hc, mul_assoc]
        _ = z := by rw [hcu.mul_val_inv, mul_one]⟩

private def pPowTorsionSub {R : Type u} [CommRing R] {T : Type v} [AddCommGroup T] [Module R T]
    (p : R) (k : ℕ) : Submodule R T where
  carrier := {x : T | (∃ y : T, p ^ k • y = x) ∧ p • x = 0}
  add_mem' := fun ⟨⟨y₁, hy₁⟩, h1⟩ ⟨⟨y₂, hy₂⟩, h2⟩ ↦
    ⟨⟨y₁ + y₂, by rw [smul_add, hy₁, hy₂]⟩, by rw [smul_add, h1, h2, add_zero]⟩
  zero_mem' := ⟨⟨0, smul_zero _⟩, smul_zero _⟩
  smul_mem' := fun c _ ⟨⟨y, hy⟩, h1⟩ ↦
    ⟨⟨c • y, by rw [smul_comm, hy]⟩, by rw [smul_comm, h1, smul_zero]⟩

@[instance_reducible]
private def moduleQuotSpanOfAnn {R : Type u} [CommRing R] {W : Type v} [AddCommGroup W]
    [Module R W] (p : R) (hp : ∀ x : W, p • x = 0) : Module (R ⧸ Ideal.span {p}) W where
  smul q x := Quotient.liftOn' q (fun r ↦ r • x) fun r₁ r₂ h ↦ by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (Quotient.sound h))
    exact sub_eq_zero.mp (by rw [← sub_smul, hc, mul_comm, mul_smul, hp x, smul_zero])
  one_smul x := one_smul R x
  mul_smul q₁ q₂ x := Quotient.inductionOn₂' q₁ q₂ fun r₁ r₂ ↦ mul_smul r₁ r₂ x
  smul_zero q := Quotient.inductionOn' q fun r ↦ smul_zero r
  smul_add q x y := Quotient.inductionOn' q fun r ↦ smul_add r x y
  add_smul q₁ q₂ x := Quotient.inductionOn₂' q₁ q₂ fun r₁ r₂ ↦ add_smul r₁ r₂ x
  zero_smul x := zero_smul R x

private lemma finrank_pPowTorsionSub_quotSpan {R : Type u} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {p d : R} (hp : Irreducible p) (hd : d ≠ 0) (k : ℕ)
    [Decidable (p ^ (k + 1) ∣ d)] [Field (R ⧸ Ideal.span {p})]
    [Module (R ⧸ Ideal.span {p}) (pPowTorsionSub (T := R ⧸ Ideal.span {d}) p k)]
    (hsmul : ∀ (r : R) (x : pPowTorsionSub (T := R ⧸ Ideal.span {d}) p k),
      (Ideal.Quotient.mk (Ideal.span {p}) r) • x = r • x) :
    Module.Finite (R ⧸ Ideal.span {p}) (pPowTorsionSub (T := R ⧸ Ideal.span {d}) p k) ∧
      Module.finrank (R ⧸ Ideal.span {p}) (pPowTorsionSub (T := R ⧸ Ideal.span {d}) p k) =
        if p ^ (k + 1) ∣ d then 1 else 0 := by
  let W := pPowTorsionSub (T := R ⧸ Ideal.span {d}) p k
  split_ifs with hdiv
  · obtain ⟨q, hq⟩ := hdiv
    let c : R := p ^ k * q
    have hdc : d = p * c := by dsimp only [c]; rw [hq, pow_succ']; ring
    have hc₀ : c ≠ 0 := fun h ↦ hd (by rw [hdc, h, mul_zero])
    let g : R → W := fun r ↦
      ⟨Ideal.Quotient.mk (Ideal.span {d}) (r * c),
        ⟨⟨Ideal.Quotient.mk (Ideal.span {d}) (r * q), by
          change Ideal.Quotient.mk _ (p ^ k * (r * q)) = Ideal.Quotient.mk _ (r * c)
          congr 1; dsimp only [c]; ring⟩,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨r, by rw [hdc]; ring⟩)⟩⟩
    let φ : (R ⧸ Ideal.span {p}) →ₗ[R ⧸ Ideal.span {p}] W :=
      { toFun := fun z ↦ Quotient.liftOn' z g fun r₁ r₂ h ↦ by
          obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (Quotient.sound h))
          apply Subtype.ext; change Ideal.Quotient.mk _ (r₁ * c) = Ideal.Quotient.mk _ (r₂ * c)
          exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨t, by
            calc r₁ * c - r₂ * c = (r₁ - r₂) * c := by ring
              _ = p * t * c := by rw [ht]
              _ = d * t := by rw [hdc]; ring⟩)
        map_add' := fun z₁ z₂ ↦ Quotient.inductionOn₂' z₁ z₂ fun r₁ r₂ ↦ by
          apply Subtype.ext; change Ideal.Quotient.mk _ ((r₁ + r₂) * c) = _
          rw [add_mul, map_add]; rfl
        map_smul' := fun z₁ z₂ ↦ Quotient.inductionOn₂' z₁ z₂ fun r₁ r₂ ↦ by
          change g (r₁ * r₂) = (Ideal.Quotient.mk (Ideal.span {p}) r₁) • g r₂
          rw [hsmul]; apply Subtype.ext
          change Ideal.Quotient.mk _ ((r₁ * r₂) * c) = r₁ • Ideal.Quotient.mk _ (r₂ * c)
          rw [mul_assoc, map_mul]; rfl }
    have hbij : Function.Bijective φ := ⟨fun z₁ z₂ h ↦ by
      induction z₁ using Quotient.inductionOn' with | h r₁ =>
      induction z₂ using Quotient.inductionOn' with | h r₂ =>
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (congrArg Subtype.val h))
      exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨t,
        mul_right_cancel₀ hc₀ (by rw [sub_mul, ht, hdc]; ring)⟩),
      fun ⟨x, ⟨_, hpx⟩⟩ ↦ by
        induction x using Quotient.inductionOn' with | h r =>
        obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hpx)
        have hrt : r = t * c := mul_left_cancel₀ hp.ne_zero (by
          calc p * r = p • r := rfl
            _ = d * t := ht
            _ = p * (t * c) := by rw [hdc]; ring)
        exact ⟨Ideal.Quotient.mk _ t, Subtype.ext (by
          change Ideal.Quotient.mk _ (t * c) = Ideal.Quotient.mk _ r; rw [hrt])⟩⟩
    let e := LinearEquiv.ofBijective φ hbij
    exact ⟨Module.Finite.equiv e, by simpa [Module.finrank_self] using e.finrank_eq.symm⟩
  · have hsub : Subsingleton W := ⟨fun ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ↦ Subtype.ext <| by
      have h0 : ∀ x : R ⧸ Ideal.span {d},
          ((∃ y : R ⧸ Ideal.span {d}, p ^ k • y = x) ∧ p • x = 0) → x = 0 :=
        fun x ⟨⟨y, hy⟩, hpx⟩ ↦ by
        induction y using Quotient.inductionOn' with | h r =>
        subst hy
        have hdvd : d ∣ p ^ (k + 1) * r := by
          have h1 : p • (p ^ k • Ideal.Quotient.mk (Ideal.span {d}) r) = 0 := hpx
          rw [← mul_smul, ← pow_succ'] at h1
          exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h1)
        have hstep : ∀ (n : ℕ) (a : R), a ≠ 0 → ¬ (p ^ (n + 1) ∣ a) →
            a ∣ p ^ (n + 1) * r → a ∣ p ^ n * r := fun n ↦ by
          induction n with
          | zero =>
            intro a _ hnot h1
            have hcop : IsCoprime p a := isCoprime_of_irreducible_dvd (fun h ↦ hp.ne_zero h.1)
              fun z hz hzp hza ↦ hnot <| by
                simpa using (associated_of_dvd_irreducible hz hp hzp).dvd.trans hza
            exact hcop.symm.dvd_of_dvd_mul_left (by simpa using h1)
          | succ n ih =>
            intro a ha₀ hnot h1
            by_cases hpa : p ∣ a
            · obtain ⟨a', ha'⟩ := hpa
              have ha'₀ : a' ≠ 0 := fun h ↦ ha₀ (by rw [ha', h, mul_zero])
              have hnot' : ¬ (p ^ (n + 1) ∣ a') := fun h ↦ hnot (by
                rw [ha', pow_succ']; exact mul_dvd_mul_left p h)
              have h1' : a' ∣ p ^ (n + 1) * r := by
                obtain ⟨t, ht⟩ := h1
                exact ⟨t, mul_left_cancel₀ hp.ne_zero (by
                  calc p * (p ^ (n + 1) * r) = p ^ (n + 2) * r := by rw [pow_succ']; ring
                    _ = a * t := ht
                    _ = p * (a' * t) := by rw [ha', mul_assoc])⟩
              rw [ha', pow_succ', mul_assoc]
              exact mul_dvd_mul_left p (ih a' ha'₀ hnot' h1')
            · have hcop : IsCoprime (p ^ (n + 2)) a :=
                (isCoprime_of_irreducible_dvd (fun h ↦ hp.ne_zero h.1) fun z hz hzp hza ↦
                  hpa ((associated_of_dvd_irreducible hz hp hzp).dvd.trans hza)).pow_left
              exact dvd_mul_of_dvd_right (hcop.symm.dvd_of_dvd_mul_left h1) _
        exact Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mem_span_singleton.mpr (hstep k d hd hdiv hdvd))
      change x₁ = x₂; rw [h0 x₁ hx₁, h0 x₂ hx₂]⟩
    exact ⟨inferInstance, Module.finrank_zero_of_subsingleton⟩

private lemma associated_of_forall_irreducible_pow_dvd {R : Type u} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {a b : R} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ (p : R), Irreducible p → ∀ k : ℕ, p ^ k ∣ a ↔ p ^ k ∣ b) : Associated a b := by
  have hwf : WellFounded (DvdNotUnit (α := R)) := wellFounded_dvdNotUnit
  induction a using hwf.induction generalizing b with
  | h a ih =>
    by_cases hua : IsUnit a
    · have hub : IsUnit b := by
        by_contra hnb
        obtain ⟨p, hp, hpb⟩ := WfDvdMonoid.exists_irreducible_factor hnb hb
        exact hp.not_isUnit (isUnit_of_dvd_unit
          (by simpa using (h p hp 1).mpr (by simpa using hpb)) hua)
      exact ⟨hub.unit * hua.unit⁻¹, by
        calc a * ↑(hub.unit * hua.unit⁻¹) = (a * ↑hua.unit⁻¹) * ↑hub.unit := by
              rw [Units.val_mul]; ring
          _ = b := by rw [hua.mul_val_inv, one_mul, IsUnit.unit_spec]⟩
    · obtain ⟨p, hp, a', ha'⟩ := WfDvdMonoid.exists_irreducible_factor hua ha
      obtain ⟨b', hb'⟩ : p ∣ b := by simpa using (h p hp 1).mp (by simpa using ⟨a', ha'⟩)
      have ha'₀ : a' ≠ 0 := fun h0 ↦ ha (by rw [ha', h0, mul_zero])
      have hb'₀ : b' ≠ 0 := fun h0 ↦ hb (by rw [hb', h0, mul_zero])
      have hlt : DvdNotUnit a' a := ⟨ha'₀, p, hp.not_isUnit, by rw [ha', mul_comm]⟩
      have h' : ∀ q : R, Irreducible q → ∀ k : ℕ, q ^ k ∣ a' ↔ q ^ k ∣ b' := fun q hq k ↦ by
        by_cases hqp : Associated q p
        · have h1 : q ^ k ∣ a' ↔ q ^ (k + 1) ∣ a := by
            rw [ha', pow_succ', (hqp.mul_right (q ^ k)).dvd_iff_dvd_left]
            exact (mul_dvd_mul_iff_left hp.ne_zero).symm
          have h2 : q ^ k ∣ b' ↔ q ^ (k + 1) ∣ b := by
            rw [hb', pow_succ', (hqp.mul_right (q ^ k)).dvd_iff_dvd_left]
            exact (mul_dvd_mul_iff_left hp.ne_zero).symm
          rw [h1, h2, h q hq (k + 1)]
        · have hnotqp : ¬ (q ∣ p) := fun hqp' ↦ hqp (associated_of_dvd_irreducible hq hp hqp').symm
          have hcop : IsCoprime (q ^ k) p :=
            (isCoprime_of_irreducible_dvd (fun h0 ↦ hq.ne_zero h0.1) fun z hz hzq hzp ↦
              hnotqp ((associated_of_dvd_irreducible hz hq hzq).dvd.trans hzp)).pow_left
          have h1 : q ^ k ∣ a' ↔ q ^ k ∣ a := by
            rw [ha']; exact ⟨fun hd ↦ dvd_mul_of_dvd_right hd p, hcop.dvd_of_dvd_mul_left⟩
          have h2 : q ^ k ∣ b' ↔ q ^ k ∣ b := by
            rw [hb']; exact ⟨fun hd ↦ dvd_mul_of_dvd_right hd p, hcop.dvd_of_dvd_mul_left⟩
          rw [h1, h2, h q hq k]
      rw [ha', hb']; exact (ih a' hlt ha'₀ hb'₀ h').mul_left p

private noncomputable def torsionProdEquiv {R : Type u} [CommRing R] [IsDomain R] {n s : ℕ}
    {d : Fin s → R} (hd₀ : ∀ i, d i ≠ 0) :
    (⨁ i : Fin s, R ⧸ Ideal.span {d i}) ≃ₗ[R]
      Submodule.torsion R ((Fin n →₀ R) × ⨁ i : Fin s, R ⧸ Ideal.span {d i}) := by
  have hmem : ∀ x : (Fin n →₀ R) × ⨁ i : Fin s, R ⧸ Ideal.span {d i},
      x ∈ Submodule.torsion R _ ↔ x.1 = 0 := fun x ↦ ⟨fun ⟨⟨r, hr⟩, hrx⟩ ↦ by
    ext k
    have hk := congrArg (fun f : Fin n →₀ R ↦ f k) (congrArg Prod.fst hrx)
    exact (mul_eq_zero.mp (by simpa using hk)).resolve_left (mem_nonZeroDivisors_iff_ne_zero.mp hr),
    fun hx1 ↦ ⟨⟨∏ i : Fin s, d i, mem_nonZeroDivisors_iff_ne_zero.mpr
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd₀ i)⟩,
      Prod.ext (by simp [hx1]) (by
        ext i; change (∏ j : Fin s, d j) • x.2 i = 0
        induction h : x.2 i using Quotient.inductionOn' with | h r =>
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
          (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem d (Finset.mem_univ i)) r)))⟩⟩
  exact LinearEquiv.ofLinearMap
    { toFun := fun t ↦ ⟨(0, t), (hmem (0, t)).mpr rfl⟩
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
    { toFun := fun x ↦ x.1.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (LinearMap.ext fun x ↦ Subtype.ext (Prod.ext ((hmem x.1).mp x.2).symm rfl))
    (LinearMap.ext fun _ ↦ rfl)

/-- **Uniqueness of invariant factors for finitely generated modules over a PID.** If two
invariant-factor decompositions are `R`-linearly equivalent, they have the same free rank, the
same number of cyclic torsion summands, and pairwise associated invariant factors. -/
theorem fgModule_invariantFactor_uniqueness_pid {R : Type u} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {n₁ n₂ s₁ s₂ : ℕ} {d₁ : Fin s₁ → R} {d₂ : Fin s₂ → R}
    (hd₁₀ : ∀ i, d₁ i ≠ 0) (hd₁u : ∀ i, ¬ IsUnit (d₁ i)) (hd₁c : IsDivisibilityChain d₁)
    (hd₂₀ : ∀ j, d₂ j ≠ 0) (hd₂u : ∀ j, ¬ IsUnit (d₂ j)) (hd₂c : IsDivisibilityChain d₂)
    (e : ((Fin n₁ →₀ R) × ⨁ i : Fin s₁, R ⧸ Ideal.span {d₁ i}) ≃ₗ[R]
      ((Fin n₂ →₀ R) × ⨁ j : Fin s₂, R ⧸ Ideal.span {d₂ j})) :
    n₁ = n₂ ∧ ∃ hs : s₁ = s₂, ∀ i : Fin s₁, Associated (d₁ i) (d₂ (Fin.cast hs i)) := by
  classical
  have htorsion_iff : ∀ {n s : ℕ} {d : Fin s → R} (_ : ∀ i, d i ≠ 0)
      (x : (Fin n →₀ R) × ⨁ i : Fin s, R ⧸ Ideal.span {d i}),
      x ∈ Submodule.torsion R _ ↔ x.1 = 0 := fun hd₀ x ↦
    ⟨fun hx ↦ (congrArg (fun y ↦ y.1.1) ((torsionProdEquiv hd₀).apply_symm_apply ⟨x, hx⟩)).symm,
     fun hx1 ↦ by rw [show x = (0, x.2) from Prod.ext hx1 rfl]; exact (torsionProdEquiv hd₀ x.2).2⟩
  have he_tor : ∀ x, e x ∈ Submodule.torsion R _ ↔ x ∈ Submodule.torsion R _ := fun x ↦
    ⟨fun ⟨⟨r, hr⟩, hrx⟩ ↦ ⟨⟨r, hr⟩, e.injective (by
        have h : e (r • x) = 0 := by rw [map_smul]; exact hrx
        exact h.trans (map_zero e).symm)⟩,
     fun ⟨⟨r, hr⟩, hrx⟩ ↦ ⟨⟨r, hr⟩, by
        have h : r • x = 0 := hrx
        change r • e x = 0; rw [← map_smul, h, map_zero]⟩⟩
  have hn : n₁ = n₂ := by
    let T₁ := Submodule.torsion R ((Fin n₁ →₀ R) × ⨁ i : Fin s₁, R ⧸ Ideal.span {d₁ i})
    let T₂ := Submodule.torsion R ((Fin n₂ →₀ R) × ⨁ j : Fin s₂, R ⧸ Ideal.span {d₂ j})
    let fst₁ := LinearMap.fst R (Fin n₁ →₀ R) (⨁ i : Fin s₁, R ⧸ Ideal.span {d₁ i})
    let fst₂ := LinearMap.fst R (Fin n₂ →₀ R) (⨁ j : Fin s₂, R ⧸ Ideal.span {d₂ j})
    let q₁ := (Submodule.quotEquivOfEq T₁ (LinearMap.ker fst₁)
        (by ext x; exact htorsion_iff hd₁₀ x)).trans
      (fst₁.quotKerEquivOfSurjective fun u ↦ ⟨(u, 0), rfl⟩)
    let q₂ := (Submodule.quotEquivOfEq T₂ (LinearMap.ker fst₂)
        (by ext x; exact htorsion_iff hd₂₀ x)).trans
      (fst₂.quotKerEquivOfSurjective fun u ↦ ⟨(u, 0), rfl⟩)
    have hmap : Submodule.map (e : _ →ₗ[R] _) T₁ = T₂ := by
      ext y; exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ (he_tor x).mpr hx,
        fun hy ↦ ⟨e.symm y, (he_tor (e.symm y)).mp (by
          change e (e.symm y) ∈ T₂; rw [e.apply_symm_apply]; exact hy), e.apply_symm_apply y⟩⟩
    simpa [Module.finrank_finsupp_self] using
      (q₁.symm.trans ((Submodule.Quotient.equiv T₁ T₂ e hmap).trans q₂)).finrank_eq
  let eSub : Submodule.torsion R ((Fin n₁ →₀ R) × ⨁ i : Fin s₁, R ⧸ Ideal.span {d₁ i}) ≃ₗ[R]
      Submodule.torsion R ((Fin n₂ →₀ R) × ⨁ j : Fin s₂, R ⧸ Ideal.span {d₂ j}) :=
    LinearEquiv.ofLinearMap
      { toFun := fun x ↦ ⟨e x.1, (he_tor x.1).mpr x.2⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul e _ _) }
      { toFun := fun y ↦ ⟨e.symm y.1, (he_tor (e.symm y.1)).mp (by
          rw [e.apply_symm_apply]; exact y.2)⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add e.symm _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul e.symm _ _) }
      (LinearMap.ext fun y ↦ Subtype.ext (e.apply_symm_apply y.1))
      (LinearMap.ext fun x ↦ Subtype.ext (e.symm_apply_apply x.1))
  let eT : (⨁ i : Fin s₁, R ⧸ Ideal.span {d₁ i}) ≃ₗ[R] (⨁ j : Fin s₂, R ⧸ Ideal.span {d₂ j}) :=
    (torsionProdEquiv hd₁₀).trans (eSub.trans (torsionProdEquiv hd₂₀).symm)
  have hcount : ∀ (p : R), Irreducible p → ∀ k : ℕ,
      (Finset.univ.filter fun i : Fin s₁ ↦ p ^ (k + 1) ∣ d₁ i).card =
      (Finset.univ.filter fun j : Fin s₂ ↦ p ^ (k + 1) ∣ d₂ j).card := fun p hp k ↦ by
    have _ : (Ideal.span {p}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp
    let _ : Field (R ⧸ Ideal.span {p}) := Ideal.Quotient.field (Ideal.span {p})
    let W₁ := pPowTorsionSub (T := ⨁ i : Fin s₁, R ⧸ Ideal.span {d₁ i}) p k
    let W₂ := pPowTorsionSub (T := ⨁ j : Fin s₂, R ⧸ Ideal.span {d₂ j}) p k
    let _ : Module (R ⧸ Ideal.span {p}) W₁ := moduleQuotSpanOfAnn p fun x ↦ Subtype.ext x.2.2
    let _ : Module (R ⧸ Ideal.span {p}) W₂ := moduleQuotSpanOfAnn p fun x ↦ Subtype.ext x.2.2
    let eW : W₁ ≃ₗ[R ⧸ Ideal.span {p}] W₂ :=
      { toFun := fun x ↦ ⟨eT x.1,
          ⟨⟨eT x.2.1.choose, by rw [← map_smul, x.2.1.choose_spec]⟩,
           by rw [← map_smul, x.2.2, map_zero]⟩⟩
        invFun := fun y ↦ ⟨eT.symm y.1,
          ⟨⟨eT.symm y.2.1.choose, by rw [← map_smul, y.2.1.choose_spec]⟩,
           by rw [← map_smul, y.2.2, map_zero]⟩⟩
        left_inv := fun x ↦ Subtype.ext (eT.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (eT.apply_symm_apply y.1)
        map_add' := fun _ _ ↦ Subtype.ext (map_add eT _ _)
        map_smul' := fun q x ↦ Quotient.inductionOn' q fun r ↦ Subtype.ext (map_smul eT r x.1) }
    have hfin_sum : ∀ {s : ℕ} {d : Fin s → R} (hd₀ : ∀ i, d i ≠ 0)
        (instW : Module (R ⧸ Ideal.span {p})
          (pPowTorsionSub (T := ⨁ i : Fin s, R ⧸ Ideal.span {d i}) p k))
        (_ : ∀ (r : R) (x : pPowTorsionSub (T := ⨁ i : Fin s, R ⧸ Ideal.span {d i}) p k),
          (Ideal.Quotient.mk (Ideal.span {p}) r) • x = r • x),
        @Module.finrank (R ⧸ Ideal.span {p})
            (pPowTorsionSub (T := ⨁ i : Fin s, R ⧸ Ideal.span {d i}) p k) _ _ instW =
          (Finset.univ.filter fun i : Fin s ↦ p ^ (k + 1) ∣ d i).card :=
      fun {s d} hd₀ instW hsmulW ↦ by
      let _ := instW
      let _ : ∀ i : Fin s, Module (R ⧸ Ideal.span {p})
          (pPowTorsionSub (T := R ⧸ Ideal.span {d i}) p k) :=
        fun i ↦ moduleQuotSpanOfAnn p fun x ↦ Subtype.ext x.2.2
      let eDS := DirectSum.linearEquivFunOnFintype R (Fin s) (fun i ↦ R ⧸ Ideal.span {d i})
      let ePi : pPowTorsionSub (T := ⨁ i : Fin s, R ⧸ Ideal.span {d i}) p k ≃ₗ[R ⧸ Ideal.span {p}]
          ∀ i : Fin s, pPowTorsionSub (T := R ⧸ Ideal.span {d i}) p k :=
        { toFun := fun x i ↦ ⟨x.1 i,
            ⟨⟨x.2.1.choose i,
              by simpa [DirectSum.smul_apply] using congrArg (fun f ↦ f i) x.2.1.choose_spec⟩,
             by simpa [DirectSum.smul_apply] using congrArg (fun f ↦ f i) x.2.2⟩⟩
          invFun := fun f ↦ ⟨eDS.symm (fun i ↦ (f i).1),
            ⟨⟨eDS.symm (fun i ↦ (f i).2.1.choose), by
                rw [← map_smul]; congr 1; ext i; exact (f i).2.1.choose_spec⟩,
              by rw [← map_smul]; convert map_zero eDS.symm; ext i; exact (f i).2.2⟩⟩
          left_inv := fun x ↦ Subtype.ext (eDS.symm_apply_apply x.1)
          right_inv := fun f ↦ funext fun i ↦ Subtype.ext (by
            change (eDS (eDS.symm fun j ↦ (f j).1)) i = (f i).1
            rw [eDS.apply_symm_apply])
          map_add' := fun _ _ ↦ by ext i; rfl
          map_smul' := fun q x ↦ Quotient.inductionOn' q fun r ↦ funext fun i ↦
            Subtype.ext (by
              have hx := hsmulW r x
              have h := congrArg (fun z : pPowTorsionSub (T := ⨁ i : Fin s, R ⧸ Ideal.span {d i})
                p k ↦ z.1 i) hx
              change (Ideal.Quotient.mk (Ideal.span {p}) r • x).1 i =
                (r • (⟨x.1 i, _⟩ : pPowTorsionSub (T := R ⧸ Ideal.span {d i}) p k)).1
              exact h) }
      have _ : ∀ i : Fin s, Module.Finite (R ⧸ Ideal.span {p})
          (pPowTorsionSub (T := R ⧸ Ideal.span {d i}) p k) := fun i ↦
        (finrank_pPowTorsionSub_quotSpan hp (hd₀ i) k (fun _ _ ↦ rfl)).1
      rw [ePi.finrank_eq, Module.finrank_pi_fintype]
      simp_rw [(finrank_pPowTorsionSub_quotSpan hp (hd₀ _) k (fun _ _ ↦ rfl)).2]
      rw [Finset.sum_boole]; simp [Nat.cast_id]
    rw [← hfin_sum hd₁₀ _ (fun _ _ ↦ rfl), ← hfin_sum hd₂₀ _ (fun _ _ ↦ rfl)]
    exact eW.finrank_eq
  have hs : s₁ = s₂ := by
    have hle : ∀ {a b : ℕ} {da : Fin a → R} {db : Fin b → R},
        (∀ i, da i ≠ 0) → (∀ i, ¬ IsUnit (da i)) → IsDivisibilityChain da →
        (∀ p : R, Irreducible p →
          (Finset.univ.filter fun i : Fin a ↦ p ^ 1 ∣ da i).card =
          (Finset.univ.filter fun j : Fin b ↦ p ^ 1 ∣ db j).card) → a ≤ b := fun
        {a b da db} hda₀ hdau hdac hc ↦ by
      rcases Nat.eq_zero_or_pos a with rfl | hapos
      · exact Nat.zero_le b
      · obtain ⟨p, hp, hpd⟩ :=
          WfDvdMonoid.exists_irreducible_factor (hdau ⟨0, hapos⟩) (hda₀ ⟨0, hapos⟩)
        have hall : (Finset.univ.filter fun i : Fin a ↦ p ^ 1 ∣ da i) = Finset.univ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, pow_one, iff_true]
          exact hpd.trans (hdac.mono (Nat.zero_le i.1))
        have heq := hc p hp
        rw [hall, Finset.card_univ, Fintype.card_fin] at heq
        rw [heq]; exact (Finset.card_filter_le _ _).trans (by simp)
    exact le_antisymm (hle hd₁₀ hd₁u hd₁c fun p hp ↦ hcount p hp 0)
      (hle hd₂₀ hd₂u hd₂c fun p hp ↦ (hcount p hp 0).symm)
  subst hs
  refine ⟨hn, rfl, fun i ↦ associated_of_forall_irreducible_pow_dvd (hd₁₀ i) (hd₂₀ i) ?_⟩
  intro p hp k
  rcases k with _ | k
  · simp
  · have hi₁ : p ^ (k + 1) ∣ d₁ i ↔
        s₁ - (i : ℕ) ≤ (Finset.univ.filter fun j : Fin s₁ ↦ p ^ (k + 1) ∣ d₁ j).card :=
      upClosed_iff_sub_le_card (P := fun j ↦ p ^ (k + 1) ∣ d₁ j)
        (fun a b hab ha ↦ ha.trans (hd₁c.mono hab)) i
    have hi₂ : p ^ (k + 1) ∣ d₂ (Fin.cast rfl i) ↔
        s₁ - (i : ℕ) ≤ (Finset.univ.filter fun j : Fin s₁ ↦ p ^ (k + 1) ∣ d₂ j).card :=
      upClosed_iff_sub_le_card (P := fun j ↦ p ^ (k + 1) ∣ d₂ j)
        (fun a b hab ha ↦ ha.trans (hd₂c.mono hab)) i
    rw [hi₁, hi₂, hcount p hp k]

/-- **Elementary-divisor structure theorem for finitely generated modules over a PID.** Every
finitely generated module `M` over a PID `R` decomposes as a product of a finite-rank free
module `(Fin n →₀ R)` and a finite direct sum of nontrivial primary cyclic modules
`R ⧸ Ideal.span {p j ^ e j}` with `Irreducible (p j)` and `1 ≤ e j`. -/
theorem fgModule_elementaryDivisor_decomposition_pid {R : Type u} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ (n m : ℕ) (p : Fin m → R) (e : Fin m → ℕ),
      (∀ j, Irreducible (p j)) ∧ (∀ j, 1 ≤ e j) ∧
      Nonempty (M ≃ₗ[R] (Fin n →₀ R) × ⨁ j : Fin m, R ⧸ Ideal.span {p j ^ e j}) := by
  classical
  obtain ⟨n, ι, hfin, p, hp, e, ⟨φ⟩⟩ := Module.equiv_free_prod_directSum R M
  let S := {i : ι // 1 ≤ e i}
  let eFin : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  have hsub_zero : ∀ i : ι, e i = 0 → Subsingleton (R ⧸ Ideal.span {p i ^ e i}) := fun i hi ↦ by
    rw [hi, pow_zero, Submodule.Quotient.subsingleton_iff, Ideal.span_singleton_eq_top]
    exact isUnit_one
  let M₁ := fun i : ι ↦ R ⧸ Ideal.span {p i ^ e i}
  let M₂ := fun j : Fin (Fintype.card S) ↦ R ⧸ Ideal.span {p (eFin.symm j).1 ^ e (eFin.symm j).1}
  let eDropZero : (∀ i : ι, M₁ i) ≃ₗ[R] (∀ s : S, M₁ s.1) :=
    { toFun := fun f s ↦ f s.1
      invFun := fun g i ↦ if hi : 1 ≤ e i then g ⟨i, hi⟩ else 0
      left_inv := fun f ↦ funext fun i ↦ by
        dsimp only
        split_ifs with hi
        · rfl
        · exact (hsub_zero i (by omega)).elim 0 (f i)
      right_inv := fun g ↦ funext fun s ↦ by
        dsimp only
        simp only [s.2, ↓reduceDIte]; rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let eDir : (⨁ i : ι, M₁ i) ≃ₗ[R] (⨁ j : Fin (Fintype.card S), M₂ j) :=
    (DirectSum.linearEquivFunOnFintype R ι M₁).trans <|
      eDropZero.trans <|
      (LinearEquiv.piCongrLeft' R (fun s : S ↦ M₁ s.1) eFin).trans <|
      (DirectSum.linearEquivFunOnFintype R (Fin (Fintype.card S)) M₂).symm
  exact ⟨n, Fintype.card S, fun j ↦ p (eFin.symm j).1, fun j ↦ e (eFin.symm j).1,
    fun j ↦ hp (eFin.symm j).1, fun j ↦ (eFin.symm j).2,
    ⟨φ.trans ((LinearEquiv.refl R _).prodCongr eDir)⟩⟩

/-- **Structure theorem for finitely generated abelian groups** (both invariant-factor and
elementary-divisor forms), obtained by specializing the PID module structure theorems to `R = ℤ`. -/
theorem fgAddCommGroup_invariantFactor_and_elementaryDivisor {A : Type v} [AddCommGroup A]
    [Module.Finite ℤ A] :
    (∃ (n s : ℕ) (d : Fin s → ℕ),
      (∀ i, 2 ≤ d i) ∧ (∀ i j : Fin s, i ≤ j → d i ∣ d j) ∧
      Nonempty (A ≃+ (Fin n →₀ ℤ) × ⨁ i : Fin s, ZMod (d i))) ∧
    (∃ (n m : ℕ) (p : Fin m → ℕ) (e : Fin m → ℕ),
      (∀ j, Nat.Prime (p j)) ∧ (∀ j, 1 ≤ e j) ∧
      Nonempty (A ≃+ (Fin n →₀ ℤ) × ⨁ j : Fin m, ZMod (p j ^ e j))) := by
  classical
  have hquot : ∀ z : ℤ, (ℤ ⧸ Ideal.span {z}) ≃+ ZMod z.natAbs := fun z ↦
    (Submodule.quotEquivOfEq _ _ (Ideal.span_singleton_eq_span_singleton.mpr
      (Int.associated_natAbs z))).toAddEquiv.trans
      (Int.quotientSpanNatEquivZMod z.natAbs).toAddEquiv
  constructor
  · obtain ⟨n, s, d, hd₀, hdu, hdc, ⟨φ⟩⟩ :=
      fgModule_invariantFactor_decomposition_pid (R := ℤ) (M := A)
    let eDir : (⨁ i : Fin s, ℤ ⧸ Ideal.span {d i}) ≃+ (⨁ i : Fin s, ZMod (d i).natAbs) :=
      DFinsupp.mapRange.addEquiv fun i ↦ hquot (d i)
    refine ⟨n, s, fun i ↦ (d i).natAbs, fun i ↦ ?_,
      fun i j hij ↦ Int.natAbs_dvd_natAbs.mpr (hdc.mono hij),
      ⟨φ.toAddEquiv.trans ((AddEquiv.refl _).prodCongr eDir)⟩⟩
    have h0 : (d i).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (hd₀ i)
    have h1 : (d i).natAbs ≠ 1 := fun h ↦ hdu i (Int.isUnit_iff_natAbs_eq.mpr h)
    rcases hk : (d i).natAbs with _ | _ | k
    · exact absurd hk h0
    · exact absurd hk h1
    · change 2 ≤ (d i).natAbs; rw [hk]; exact Nat.le_add_left 2 k
  · obtain ⟨n, m, p, e, hp, he, ⟨φ⟩⟩ :=
      fgModule_elementaryDivisor_decomposition_pid (R := ℤ) (M := A)
    let eDir : (⨁ j : Fin m, ℤ ⧸ Ideal.span {p j ^ e j}) ≃+
        (⨁ j : Fin m, ZMod ((p j).natAbs ^ e j)) :=
      DFinsupp.mapRange.addEquiv fun j ↦
        (hquot (p j ^ e j)).trans (AddEquiv.cast (by rw [Int.natAbs_pow]))
    refine ⟨n, m, fun j ↦ (p j).natAbs, e,
      fun j ↦ Int.prime_iff_natAbs_prime.mp
        (UniqueFactorizationMonoid.irreducible_iff_prime.mp (hp j)),
      he, ⟨φ.toAddEquiv.trans ((AddEquiv.refl _).prodCongr eDir)⟩⟩

section CompanionMatrix

/-- The `n × n` Frobenius companion matrix of a polynomial `p : R[X]` over a ring `R`. -/
@[expose] def companion {R : Type u} [Ring R] (n : ℕ) (p : R[X]) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if j.1 + 1 < n then (if i.1 = j.1 + 1 then 1 else 0) else -p.coeff i.1

/-- Definitional unfolding of `companion`. -/
theorem companion_def {R : Type u} [Ring R] (n : ℕ) (p : R[X]) :
    companion n p =
      Matrix.of fun i j ↦
        if j.1 + 1 < n then (if i.1 = j.1 + 1 then 1 else 0) else -p.coeff i.1 :=
  rfl

/-- Entrywise evaluation of `companion`. -/
@[simp]
theorem companion_apply {R : Type u} [Ring R] (n : ℕ) (p : R[X]) (i j : Fin n) :
    companion n p i j =
      if j.1 + 1 < n then (if i.1 = j.1 + 1 then 1 else 0) else -p.coeff i.1 :=
  rfl

private lemma companion_castSucc_apply {R : Type u} [Ring R] (d : ℕ) (p : R[X])
    (i : Fin (d + 1)) (j : Fin d) :
    companion (d + 1) p i j.castSucc = if i = j.succ then 1 else 0 := by
  rw [companion_apply, Fin.val_castSucc, ite_eq_left (Nat.add_lt_add_right j.2 1)]
  simp only [Fin.ext_iff, Fin.val_succ]

private lemma companion_last_apply {R : Type u} [Ring R] (d : ℕ) (p : R[X]) (i : Fin (d + 1)) :
    companion (d + 1) p i (Fin.last d) = -p.coeff i.1 := by
  rw [companion_apply, Fin.val_last, ite_eq_right (Nat.lt_irrefl (d + 1))]

private lemma coeff_sum_fin_C_mul_X_pow {R : Type u} [CommRing R] {n : ℕ} (r : Fin n → R)
    (i : ℕ) : (∑ j : Fin n, C (r j) * X ^ j.1).coeff i = if h : i < n then r ⟨i, h⟩ else 0 := by
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hi
  · rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin n)]
    · simp only [↓reduceIte]
    · intro k _ hk; exact ite_eq_right fun h ↦ hk (Fin.ext h.symm)
    · intro hmem; exact absurd (Finset.mem_univ (⟨i, hi⟩ : Fin n)) hmem
  · refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right ?_; omega

private lemma charpoly_companion_succ {R : Type u} [CommRing R] (d : ℕ) (p : R[X]) :
    (companion (d + 1) p).charpoly = X * (companion d p.divX).charpoly + C (p.coeff 0) := by
  cases d with
  | zero => simp [Matrix.charpoly, companion_apply]
  | succ m =>
    rw [Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have h0 : (-1 : R[X]) ^ (0 : Fin (m + 2)).1 * (companion (m + 2) p).charmatrix 0 0 *
        ((companion (m + 2) p).charmatrix.submatrix Fin.succ (0 : Fin (m + 2)).succAbove).det =
          X * (companion (m + 1) p.divX).charpoly := by
      have hsub : (companion (m + 2) p).charmatrix.submatrix Fin.succ
          (0 : Fin (m + 2)).succAbove = (companion (m + 1) p.divX).charmatrix := by
        ext r s
        rw [Matrix.submatrix_apply, Fin.succAbove_zero]
        by_cases hrs : r = s
        · subst hrs; rw [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq]; congr 2
          rw [companion_apply, companion_apply, Fin.val_succ]
          by_cases hr : r.1 + 1 < m + 1
          · rw [ite_eq_left (Nat.add_lt_add_right hr 1), ite_eq_left hr,
              ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_self _)),
              ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_self _))]
          · have hr' : ¬ (r.1 + 1 + 1 < m + 2) := fun h ↦ hr (Nat.lt_of_add_lt_add_right h)
            rw [ite_eq_right hr', ite_eq_right hr, Polynomial.coeff_divX]
        · have hrs' : r.succ ≠ s.succ := Fin.succ_inj.ne.mpr hrs
          rw [Matrix.charmatrix_apply_ne _ _ _ hrs', Matrix.charmatrix_apply_ne _ _ _ hrs]; congr 2
          rw [companion_apply, companion_apply, Fin.val_succ, Fin.val_succ]
          by_cases hs : s.1 + 1 < m + 1
          · rw [ite_eq_left (Nat.add_lt_add_right hs 1), ite_eq_left hs]
            simp only [Nat.add_right_cancel_iff]
          · have hs' : ¬ (s.1 + 1 + 1 < m + 2) := fun h ↦ hs (Nat.lt_of_add_lt_add_right h)
            rw [ite_eq_right hs', ite_eq_right hs, Polynomial.coeff_divX]
      have hc00 : companion (m + 2) p 0 0 = 0 := by simp [companion_apply]
      rw [Fin.val_zero, pow_zero, one_mul, Matrix.charmatrix_apply_eq, hc00, map_zero, sub_zero,
        hsub, Matrix.charpoly]
    have hmid : ∑ r : Fin m,
        (-1 : R[X]) ^ r.castSucc.succ.1 * (companion (m + 2) p).charmatrix 0 r.castSucc.succ *
          ((companion (m + 2) p).charmatrix.submatrix Fin.succ
            r.castSucc.succ.succAbove).det = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hne : (0 : Fin (m + 2)) ≠ r.castSucc.succ := (Fin.succ_ne_zero _).symm
      have heq : r.castSucc.succ = (r.succ : Fin (m + 1)).castSucc := by
        ext; simp only [Fin.val_succ, Fin.val_castSucc]
      rw [Matrix.charmatrix_apply_ne _ _ _ hne, heq, companion_castSucc_apply,
        ite_eq_right (Fin.succ_ne_zero _).symm, map_zero, neg_zero, mul_zero, zero_mul]
    have hlast : (-1 : R[X]) ^ (Fin.last m).succ.1 *
        (companion (m + 2) p).charmatrix 0 (Fin.last m).succ *
          ((companion (m + 2) p).charmatrix.submatrix Fin.succ
            (Fin.last m).succ.succAbove).det = C (p.coeff 0) := by
      have hsl : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last m
      rw [hsl, Fin.val_last, Matrix.charmatrix_apply_ne _ _ _ Fin.last_pos.ne, companion_last_apply,
        Fin.val_zero, map_neg, neg_neg, Fin.succAbove_last]
      have htri : ((companion (m + 2) p).charmatrix.submatrix Fin.succ
          Fin.castSucc).IsUpperTriangular := by
        intro r s hsr
        have hne : r.succ ≠ s.castSucc := fun h ↦ by
          have hv : r.1 + 1 = s.1 := congrArg Fin.val h; have : s.1 < r.1 := hsr; omega
        have hne' : r.succ ≠ s.succ := Fin.succ_inj.ne.mpr (Fin.ne_of_gt hsr)
        rw [Matrix.submatrix_apply, Matrix.charmatrix_apply_ne _ _ _ hne, companion_castSucc_apply,
          ite_eq_right hne', map_zero, neg_zero]
      have hdet : ((companion (m + 2) p).charmatrix.submatrix Fin.succ Fin.castSucc).det =
          (-1 : R[X]) ^ (m + 1) := by
        rw [Matrix.det_of_isUpperTriangular htri]
        have hdiag : ∀ r : Fin (m + 1),
            ((companion (m + 2) p).charmatrix.submatrix Fin.succ Fin.castSucc) r r = -1 :=
          fun r ↦ by
            have hne : r.succ ≠ r.castSucc := Fin.castSucc_lt_succ.ne.symm
            rw [Matrix.submatrix_apply, Matrix.charmatrix_apply_ne _ _ _ hne,
              companion_castSucc_apply, ite_eq_left rfl, map_one]
        simp_rw [hdiag]; rw [Finset.prod_const, Finset.card_fin]
      rw [hdet, mul_comm ((-1 : R[X]) ^ (m + 1)) (C (p.coeff 0)), mul_assoc, ← mul_pow,
        neg_one_mul, neg_neg, one_pow, mul_one]
    rw [h0, hmid, zero_add, hlast]

private lemma charpoly_companion_eq {R : Type u} [CommRing R] (n : ℕ) (p : R[X]) :
    (companion n p).charpoly = X ^ n + ∑ k : Fin n, C (p.coeff k.1) * X ^ k.1 := by
  induction n generalizing p with
  | zero => rw [Matrix.charpoly_isEmpty, pow_zero, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  | succ d ih =>
    rw [charpoly_companion_succ, ih p.divX, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one,
      mul_add, Finset.mul_sum]
    have hsum : ∑ i : Fin d, X * (C (p.divX.coeff i.1) * X ^ i.1) =
        ∑ i : Fin d, C (p.coeff i.succ.1) * X ^ i.succ.1 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.coeff_divX, Fin.val_succ, pow_succ]; ring
    rw [hsum, pow_succ']; ring

/-- For a monic polynomial `p : R[X]` of degree `n` over a commutative ring `R`, the
characteristic polynomial of `companion n p` equals `p`. -/
theorem charpoly_companion {R : Type u} [CommRing R] {n : ℕ} {p : R[X]}
    (hp : p.Monic) (hdeg : p.degree = n) : (companion n p).charpoly = p := by
  have hc : p.coeff n = 1 := by
    rw [← natDegree_eq_of_degree_eq_some hdeg, coeff_natDegree, hp.leadingCoeff]
  ext k
  rw [charpoly_companion_eq, coeff_add, coeff_X_pow, coeff_sum_fin_C_mul_X_pow]
  rcases lt_trichotomy k n with hk | rfl | hk
  · rw [ite_eq_right hk.ne, zero_add, dite_eq_left hk]
  · rw [ite_eq_left rfl, dite_eq_right (Nat.lt_irrefl k), add_zero, hc]
  · rw [ite_eq_right hk.ne', zero_add, dite_eq_right (Nat.not_lt.mpr hk.le)]
    exact (coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hdeg.le (WithBot.coe_lt_coe.mpr hk))).symm

private noncomputable def companionQuotEquiv {K : Type u} [Field K] (p : K[X])
    (hp : p.Monic) (hdeg : 1 ≤ p.natDegree) :
    (Fin p.natDegree → K) ≃ₗ[K] (K[X] ⧸ Ideal.span {p}) := by
  let f : (Fin p.natDegree → K) →ₗ[K] (K[X] ⧸ Ideal.span {p}) :=
    { toFun := fun c ↦ Ideal.Quotient.mk (Ideal.span {p})
        (∑ j : Fin p.natDegree, C (c j) * X ^ j.1)
      map_add' := fun c₁ c₂ ↦ by
        rw [← map_add]; congr 1
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by
        change Ideal.Quotient.mk (Ideal.span {p}) (∑ j : Fin p.natDegree, C (a * c j) * X ^ j.1) =
          a • Ideal.Quotient.mk (Ideal.span {p}) (∑ j : Fin p.natDegree, C (c j) * X ^ j.1)
        rw [← Ideal.Quotient.mkₐ_eq_mk K, ← map_smul, Ideal.Quotient.mkₐ_eq_mk]
        congr 1; simp only [Algebra.smul_def, algebraMap_eq, map_mul, mul_assoc, Finset.mul_sum] }
  have hbij : Function.Bijective f := ⟨fun c₁ c₂ h ↦ by
    have hsub : f (c₁ - c₂) = 0 := by rw [map_sub, h, sub_self]
    have hdvd : p ∣ ∑ j : Fin p.natDegree, C ((c₁ - c₂) j) * X ^ j.1 :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hsub)
    have hzero : (∑ j : Fin p.natDegree, C ((c₁ - c₂) j) * X ^ j.1) = 0 := by
      by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd hdvd hne
      have hlt : (∑ j : Fin p.natDegree, C ((c₁ - c₂) j) * X ^ j.1).natDegree ≤ p.natDegree - 1 :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦
          (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := j.2; omega)
      omega
    ext j
    have hcoeff := congrArg (fun q : K[X] ↦ q.coeff j.1) hzero
    rw [coeff_sum_fin_C_mul_X_pow, Polynomial.coeff_zero] at hcoeff
    simp only [j.2, ↓reduceDIte, Pi.sub_apply] at hcoeff
    exact sub_eq_zero.mp hcoeff,
    fun x ↦ by
      induction x using Quotient.inductionOn' with | h q =>
      let r : K[X] := q %ₘ p
      have hrdeg : r.degree < p.degree := Polynomial.degree_modByMonic_lt q hp
      refine ⟨fun j ↦ r.coeff j.1, ?_⟩
      have hrsum : (∑ j : Fin p.natDegree, C (r.coeff j.1) * X ^ j.1) = r := by
        ext k; rw [coeff_sum_fin_C_mul_X_pow]; split_ifs with hk
        · rfl
        · exact (Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hrdeg (by
            rw [Polynomial.degree_eq_natDegree hp.ne_zero]
            exact_mod_cast Nat.le_of_not_lt hk))).symm
      change Ideal.Quotient.mk (Ideal.span {p}) _ = Ideal.Quotient.mk (Ideal.span {p}) q
      rw [hrsum, Ideal.Quotient.eq, Ideal.mem_span_singleton]
      refine ⟨-(q /ₘ p), ?_⟩
      have hdiv := Polynomial.modByMonic_add_div q p
      calc r - q = -(p * (q /ₘ p)) := eq_neg_of_add_eq_zero_left (by
          calc r - q + p * (q /ₘ p) = (r + p * (q /ₘ p)) - q := by ring
            _ = q - q := by rw [hdiv]
            _ = 0 := sub_self q)
        _ = p * -(q /ₘ p) := by ring⟩
  exact LinearEquiv.ofBijective f hbij

private lemma companionQuotEquiv_mulVec {K : Type u} [Field K] (p : K[X])
    (hp : p.Monic) (hdeg : 1 ≤ p.natDegree) (c : Fin p.natDegree → K) :
    companionQuotEquiv p hp hdeg (companion p.natDegree p *ᵥ c) =
      (X : K[X]) • companionQuotEquiv p hp hdeg c := by
  have hbasis : ∀ j : Fin p.natDegree,
      companionQuotEquiv p hp hdeg (companion p.natDegree p *ᵥ Pi.single j 1) =
        (X : K[X]) • companionQuotEquiv p hp hdeg (Pi.single j 1) := fun j ↦ by
    have hsingle : ∀ k : Fin p.natDegree, companionQuotEquiv p hp hdeg (Pi.single k 1) =
        Ideal.Quotient.mk (Ideal.span {p}) (X ^ k.1) := fun k ↦ by
      change Ideal.Quotient.mk (Ideal.span {p}) _ = _
      congr 1
      rw [Finset.sum_eq_single k (fun i _ hik ↦ by simp [Pi.single_eq_of_ne hik]) (by simp)]
      simp
    by_cases hlt : j.1 + 1 < p.natDegree
    · have hmv : companion p.natDegree p *ᵥ Pi.single j 1 =
          Pi.single ⟨j.1 + 1, hlt⟩ 1 := by
        ext i; simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
        rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj]) (by simp)]
        simp [companion_apply, hlt, Fin.ext_iff]
      rw [hmv, hsingle ⟨j.1 + 1, hlt⟩, hsingle j]
      change Ideal.Quotient.mk (Ideal.span {p}) _ =
        Ideal.Quotient.mk (Ideal.span {p}) (X * X ^ j.1)
      rw [pow_succ']
    · have hlast : j.1 + 1 = p.natDegree := by have := j.2; omega
      have hmv : companion p.natDegree p *ᵥ Pi.single j 1 = fun i ↦ -p.coeff i.1 := by
        ext i; simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
        rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj]) (by simp)]
        simp [companion_apply, hlt]
      rw [hmv, hsingle j]
      change Ideal.Quotient.mk (Ideal.span {p}) _ =
        Ideal.Quotient.mk (Ideal.span {p}) (X * X ^ j.1)
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      refine ⟨-1, ?_⟩
      have hp_sum : p = X ^ p.natDegree + ∑ i : Fin p.natDegree, C (p.coeff i.1) * X ^ i.1 := by
        ext k; rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, coeff_sum_fin_C_mul_X_pow]
        by_cases hk : k < p.natDegree
        · simp [hk, Nat.ne_of_lt hk]
        · by_cases heq : k = p.natDegree
          · subst heq; simp [hp.coeff_natDegree]
          · simp [hk, heq, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k)]
      rw [show X * X ^ j.1 = X ^ p.natDegree by rw [← pow_succ', hlast]]
      conv_rhs => rw [hp_sum]
      simp only [map_neg, neg_mul, Finset.sum_neg_distrib, mul_neg_one]; ring
  have hc : c = ∑ j : Fin p.natDegree, c j • Pi.single j 1 := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hc, Matrix.mulVec_sum]
  conv_rhs => rw [hc]
  simp only [Matrix.mulVec_smul, map_sum, map_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hbasis j]
  change (c j • (X : K[X]) • companionQuotEquiv p hp hdeg (Pi.single j 1)) =
    ((X : K[X]) • c j • companionQuotEquiv p hp hdeg (Pi.single j 1))
  rw [smul_comm]

/-- Over a field `K`, the minimal polynomial of `companion (d + 1) p` for a monic polynomial
`p : K[X]` of degree `d + 1` is `p` itself. -/
theorem minpoly_companion {K : Type u} [Field K] {d : ℕ} {p : K[X]}
    (hp : p.Monic) (hdeg : p.degree = (d + 1 : ℕ)) :
    minpoly K (companion (d + 1) p) = p := by
  have hnd : p.natDegree = d + 1 := Polynomial.natDegree_eq_of_degree_eq_some hdeg
  have h1 : 1 ≤ p.natDegree := by omega
  let e := companionQuotEquiv p hp h1
  have hpow : ∀ (m : ℕ) (v : Fin p.natDegree → K),
      e ((companion p.natDegree p ^ m) *ᵥ v) = (X : K[X]) ^ m • e v := fun m ↦ by
    induction m with
    | zero => intro v; simp
    | succ m ih =>
      intro v
      rw [pow_succ, ← Matrix.mulVec_mulVec, ih, companionQuotEquiv_mulVec, smul_smul, ← pow_succ]
  have haeval_mulVec : ∀ (q : K[X]) (c : Fin p.natDegree → K),
      e ((Polynomial.aeval (companion p.natDegree p) q) *ᵥ c) = q • e c := fun q ↦ by
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ =>
      intro c; rw [map_add, Matrix.add_mulVec, map_add, ih₁, ih₂, add_smul]
    | monomial k a =>
      intro c
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
        Matrix.one_mul, Matrix.smul_mulVec, map_smul, hpow, ← smul_assoc,
        show (a • (X : K[X]) ^ k : K[X]) = Polynomial.monomial k a by
          rw [Polynomial.smul_eq_C_mul, Polynomial.C_mul_X_pow_eq_monomial]]
  have haeval_nat : ∀ q : K[X], Polynomial.aeval (companion p.natDegree p) q = 0 ↔ p ∣ q :=
    fun q ↦ ⟨fun hq ↦ by
      obtain ⟨c, hc⟩ := e.surjective (1 : K[X] ⧸ Ideal.span {p})
      have h0 := haeval_mulVec q c
      rw [hq, Matrix.zero_mulVec, map_zero, hc] at h0
      exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (by
        simpa [Algebra.smul_def] using h0.symm)),
    fun ⟨r, hr⟩ ↦ by
      ext i j
      have h0 : e ((Polynomial.aeval (companion p.natDegree p) q) *ᵥ Pi.single j 1) = 0 := by
        rw [haeval_mulVec, hr]
        induction h : e (Pi.single j 1) using Quotient.inductionOn' with | h g =>
        change Ideal.Quotient.mk (Ideal.span {p}) ((p * r) * g) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
          ⟨r * g, by ring⟩)
      have hv : (Polynomial.aeval (companion p.natDegree p) q) *ᵥ Pi.single j 1 = 0 :=
        e.injective (h0.trans (map_zero e).symm)
      have hvi := congrFun hv i
      rw [Matrix.mulVec, dotProduct,
        Finset.sum_eq_single j (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk]) (by simp),
        Pi.single_eq_same, mul_one, Pi.zero_apply] at hvi
      exact hvi⟩
  have hmin_nat : minpoly K (companion p.natDegree p) = p :=
    Polynomial.eq_of_monic_of_associated
      (minpoly.monic (Algebra.IsIntegral.isIntegral (companion p.natDegree p))) hp
      (associated_of_dvd_dvd
        (minpoly.dvd K _ ((haeval_nat p).mpr dvd_rfl))
        ((haeval_nat _).mp (minpoly.aeval K _)))
  let φ := Matrix.reindexAlgEquiv K K (finCongr hnd)
  have hφ : φ (companion p.natDegree p) = companion (d + 1) p := by
    ext i j
    simp [φ, companion_apply, hnd]
  rw [← hφ, minpoly.algEquiv_eq φ (companion p.natDegree p), hmin_nat]

end CompanionMatrix

/-- **Frobenius rational canonical form over a field.** Specializing the PID invariant-factor
theorem to `R = K[X]` and `M = Module.AEval K V T` decomposes `V` into cyclic companion blocks
`companion (f i).natDegree (f i)` for a monic divisibility chain `f : Fin s → K[X]` of
positive-degree polynomials, with `minpoly K T = f (last)` and `T.charpoly = ∏ i, f i`. -/
theorem frobenius_rationalCanonicalForm_over_field {K : Type u} [Field K] {V : Type v}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V] (T : V →ₗ[K] V) :
    ∃ (s : ℕ) (hs : 0 < s) (f : Fin s → K[X]),
      (∀ i, (f i).Monic) ∧
      (∀ i, 1 ≤ (f i).natDegree) ∧
      IsDivisibilityChain f ∧
      Nonempty (Module.AEval K V T ≃ₗ[K[X]] ⨁ i : Fin s, K[X] ⧸ Ideal.span {f i}) ∧
      (∃ e : V ≃ₗ[K] ((Σ i : Fin s, Fin (f i).natDegree) → K),
        e.conj T = Matrix.toLin' (Matrix.blockDiagonal' fun i : Fin s ↦
          companion (f i).natDegree (f i))) ∧
      minpoly K T = f ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ ∧
      T.charpoly = ∏ i : Fin s, f i := by
  classical
  obtain ⟨n, s, d, hd₀, hdu, hdc, ⟨e₀⟩⟩ :=
    fgModule_invariantFactor_decomposition_pid (R := K[X]) (M := Module.AEval K V T)
  have hmin_ne : minpoly K T ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral T)
  have hmin_ann : ∀ m : Module.AEval K V T, minpoly K T • m = 0 := fun m ↦ by
    have h1 := Module.AEval.of_aeval_smul (R := K) (M := V) (a := T) (minpoly K T)
      ((Module.AEval.of K V T).symm m)
    rw [minpoly.aeval K T, zero_smul, map_zero, LinearEquiv.apply_symm_apply] at h1
    exact h1.symm
  have hn0 : n = 0 := by
    by_contra hne; have hpos : 0 < n := Nat.pos_of_ne_zero hne
    let x : (Fin n →₀ K[X]) × ⨁ i : Fin s, K[X] ⧸ Ideal.span {d i} :=
      (Finsupp.single ⟨0, hpos⟩ 1, 0)
    have hfst := congrArg (fun p ↦ p.1 ⟨0, hpos⟩)
      (by simpa using congrArg e₀ (hmin_ann (e₀.symm x)) : minpoly K T • x = 0)
    exact hmin_ne (by simpa [x] using hfst)
  subst hn0
  let f : Fin s → K[X] := fun i ↦ d i * C (d i).leadingCoeff⁻¹
  have hf_assoc : ∀ i, Associated (d i) (f i) := fun i ↦
    ⟨Units.map Polynomial.C.toMonoidHom (Units.mk0 (d i).leadingCoeff⁻¹
      (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (hd₀ i)))), rfl⟩
  have hf_monic : ∀ i, (f i).Monic := fun i ↦ Polynomial.monic_mul_leadingCoeff_inv (hd₀ i)
  have hf_deg : ∀ i, 1 ≤ (f i).natDegree := fun i ↦ by
    by_contra hlt
    obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp (by omega : (f i).natDegree = 0)
    have hc1 : c = 1 := by
      have hm := hf_monic i; rw [← hc, Polynomial.Monic, Polynomial.leadingCoeff_C] at hm; exact hm
    exact hdu i ((hf_assoc i).isUnit_iff.mpr (by rw [← hc, hc1, map_one]; exact isUnit_one))
  have hf_chain : IsDivisibilityChain f := isDivisibilityChain_iff.mpr fun i j hij ↦
    (hf_assoc i).dvd_iff_dvd_left.mp ((hdc.mono hij).trans (hf_assoc j).dvd)
  let eSnd : ((Fin 0 →₀ K[X]) × ⨁ i : Fin s, K[X] ⧸ Ideal.span {d i}) ≃ₗ[K[X]]
      ⨁ i : Fin s, K[X] ⧸ Ideal.span {d i} :=
    { toFun := fun x ↦ x.2
      invFun := fun y ↦ (0, y)
      left_inv := fun x ↦ Prod.ext (Subsingleton.elim _ _) rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let eMod : Module.AEval K V T ≃ₗ[K[X]] ⨁ i : Fin s, K[X] ⧸ Ideal.span {f i} :=
    e₀.trans <| eSnd.trans <|
      DFinsupp.mapRange.linearEquiv fun i ↦ Submodule.quotEquivOfEq _ _
        (Ideal.span_singleton_eq_span_singleton.mpr (hf_assoc i))
  have hs : 0 < s := by
    by_contra hle; have hs0 : s = 0 := by omega
    subst hs0
    exact not_subsingleton V ((Module.AEval.of K V T).toEquiv.trans eMod.toEquiv).subsingleton
  let eK : V ≃ₗ[K] ((Σ i : Fin s, Fin (f i).natDegree) → K) :=
    (Module.AEval.of K V T).trans <| (eMod.restrictScalars K).trans <|
      (DirectSum.linearEquivFunOnFintype K (Fin s) fun i ↦ K[X] ⧸ Ideal.span {f i}).trans <|
      (LinearEquiv.piCongrRight fun i ↦
        (companionQuotEquiv (f i) (hf_monic i) (hf_deg i)).symm).trans
        { toFun := fun g p ↦ g p.1 p.2
          invFun := fun h i j ↦ h ⟨i, j⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
  let B := Matrix.blockDiagonal' fun i : Fin s ↦ companion (f i).natDegree (f i)
  have hconj : eK.conj T = Matrix.toLin' B := by
    refine LinearMap.ext fun (v : (Σ i : Fin s, Fin (f i).natDegree) → K) ↦ funext fun ⟨i, j⟩ ↦ ?_
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      Matrix.toLin'_apply]
    have hmulVec : (B *ᵥ v) ⟨i, j⟩ = (companion (f i).natDegree (f i) *ᵥ
        fun k ↦ v ⟨i, k⟩) j := by
      simp only [B, Matrix.mulVec, dotProduct, Matrix.blockDiagonal'_apply]
      rw [Fintype.sum_sigma]
      rw [Finset.sum_eq_single i (fun i' _ hii ↦ Finset.sum_eq_zero fun k _ ↦ by
        rw [dite_eq_right_iff.mpr (fun h ↦ absurd h.symm hii), zero_mul]) (by simp)]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [↓reduceDIte]; rfl
    rw [hmulVec]
    have hX : eMod (Module.AEval.of K V T (T (eK.symm v))) =
        (X : K[X]) • eMod (Module.AEval.of K V T (eK.symm v)) := by
      have h1 := Module.AEval.of_aeval_smul (R := K) (M := V) (a := T) (X : K[X]) (eK.symm v)
      rw [Polynomial.aeval_X] at h1
      change eMod (Module.AEval.of K V T (T • eK.symm v)) = _
      rw [h1, map_smul]
    have hcomp := congrArg (fun z : ⨁ i : Fin s, K[X] ⧸ Ideal.span {f i} ↦ z i) hX
    simp only [DirectSum.smul_apply] at hcomp
    have hmv := companionQuotEquiv_mulVec (f i) (hf_monic i) (hf_deg i) (fun k ↦ v ⟨i, k⟩)
    have heK_apply : ∀ (u : V) (p : Σ i : Fin s, Fin (f i).natDegree),
        eK u p = (companionQuotEquiv (f p.1) (hf_monic p.1) (hf_deg p.1)).symm
          (eMod (Module.AEval.of K V T u) p.1) p.2 := fun _ _ ↦ rfl
    have heK_symm : companionQuotEquiv (f i) (hf_monic i) (hf_deg i) (fun k ↦ v ⟨i, k⟩) =
        eMod (Module.AEval.of K V T (eK.symm v)) i := by
      have hfun : (fun k ↦ v ⟨i, k⟩) =
          (companionQuotEquiv (f i) (hf_monic i) (hf_deg i)).symm
            (eMod (Module.AEval.of K V T (eK.symm v)) i) := funext fun k ↦ by
        rw [← heK_apply (eK.symm v) ⟨i, k⟩, eK.apply_symm_apply]
      rw [hfun, LinearEquiv.apply_symm_apply]
    rw [heK_symm, ← hcomp] at hmv
    have hstep := congrArg (companionQuotEquiv (f i) (hf_monic i) (hf_deg i)).symm hmv
    rw [LinearEquiv.symm_apply_apply] at hstep
    rw [heK_apply (T (eK.symm v)) ⟨i, j⟩]
    exact congrFun hstep.symm j
  have hchar : T.charpoly = ∏ i : Fin s, f i := by
    rw [← eK.charpoly_conj, hconj, Matrix.charpoly_toLin']
    have hbt : B.BlockTriangular Sigma.fst := Matrix.blockTriangular_blockDiagonal' _
    rw [hbt.charpoly]
    have himg : Finset.image Sigma.fst (Finset.univ : Finset (Σ i : Fin s, Fin (f i).natDegree)) =
        Finset.univ := by
      ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨⟨i, ⟨0, hf_deg i⟩⟩, rfl⟩
    rw [himg]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    let eBl : {p : Σ j : Fin s, Fin (f j).natDegree // p.1 = i} ≃ Fin (f i).natDegree :=
      { toFun := fun p ↦ p.2 ▸ p.1.2
        invFun := fun k ↦ ⟨⟨i, k⟩, rfl⟩
        left_inv := fun ⟨⟨j, k⟩, hj⟩ ↦ by subst hj; rfl
        right_inv := fun _ ↦ rfl }
    have hsub : B.toSquareBlock Sigma.fst i =
        (companion (f i).natDegree (f i)).reindex eBl.symm eBl.symm := by
      ext ⟨⟨j₁, k₁⟩, h₁⟩ ⟨⟨j₂, k₂⟩, h₂⟩
      cases h₁; cases h₂
      simp [B, Matrix.toSquareBlock_def, Matrix.blockDiagonal'_apply_eq, eBl]
    rw [hsub, Matrix.charpoly_reindex]
    exact charpoly_companion (hf_monic i)
      (Polynomial.degree_eq_natDegree (hf_monic i).ne_zero)
  let lastIdx : Fin s := ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩
  have haeval_iff : ∀ q : K[X], Polynomial.aeval T q = 0 ↔ f lastIdx ∣ q := fun q ↦ ⟨fun hq ↦ by
    have hq_ann : ∀ m : Module.AEval K V T, q • m = 0 := fun m ↦ by
      have h1 := Module.AEval.of_aeval_smul (R := K) (M := V) (a := T) q
        ((Module.AEval.of K V T).symm m)
      rw [hq, zero_smul, map_zero, LinearEquiv.apply_symm_apply] at h1; exact h1.symm
    let x : ⨁ i : Fin s, K[X] ⧸ Ideal.span {f i} :=
      DirectSum.lof K[X] (Fin s) (fun i ↦ K[X] ⧸ Ideal.span {f i}) lastIdx 1
    have hlast0 := congrArg (fun z : ⨁ i : Fin s, K[X] ⧸ Ideal.span {f i} ↦ z lastIdx)
      (by simpa using congrArg eMod (hq_ann (eMod.symm x)) : q • x = 0)
    simp only [DirectSum.smul_apply, DirectSum.zero_apply, x, DirectSum.lof_eq_of,
      DirectSum.of_eq_same] at hlast0
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (by
      simpa [Algebra.smul_def] using hlast0)),
    fun hdvd ↦ by
      refine LinearMap.ext fun v ↦ (Module.AEval.of K V T).injective ?_
      change Module.AEval.of K V T (Polynomial.aeval T q • v) = Module.AEval.of K V T 0
      rw [Module.AEval.of_aeval_smul, map_zero]
      apply eMod.injective; rw [map_smul, map_zero]; ext i
      simp only [DirectSum.smul_apply, DirectSum.zero_apply]
      have hfi : f i ∣ q := (hf_chain.mono (show i ≤ lastIdx by
        change i.1 ≤ s - 1; have := i.2; omega)).trans hdvd
      induction h : eMod (Module.AEval.of K V T v) i using Quotient.inductionOn' with | h g =>
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_singleton.mpr (dvd_mul_of_dvd_left hfi g))⟩
  have hmin : minpoly K T = f lastIdx := Polynomial.eq_of_monic_of_associated
    (minpoly.monic (Algebra.IsIntegral.isIntegral T)) (hf_monic lastIdx)
    (associated_of_dvd_dvd (minpoly.dvd K T ((haeval_iff (f lastIdx)).mpr dvd_rfl))
      ((haeval_iff (minpoly K T)).mp (minpoly.aeval K T)))
  exact ⟨s, hs, f, hf_monic, hf_deg, hf_chain, ⟨eMod⟩, ⟨eK, hconj⟩, hmin, hchar⟩

end StructureTheoremsPID

/-! ### Positive non-vacuity witness -/

section Witnesses

/-- Explicit `2 × 2` rational canonical form witness over `ℚ`: `!![1, 2; 0, 3]` is conjugate to
`companion 2 (X ^ 2 - 4 * X + 3)` with matching characteristic and minimal polynomials. -/
private theorem rationalCanonicalForm_rat_twoByTwo_witness :
    let A : Matrix (Fin 2) (Fin 2) ℚ := !![1, 2; 0, 3]
    let f : ℚ[X] := X ^ 2 - C 4 * X + C 3
    ∃ P : GL (Fin 2) ℚ,
      ((P⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) * A *
          (P : Matrix (Fin 2) (Fin 2) ℚ) = companion 2 f ∧
      A.charpoly = f ∧ minpoly ℚ A = f := by
  intro A f
  let P : GL (Fin 2) ℚ :=
    ⟨!![0, 2; 1, 3], !![-(3 / 2), 1; 1 / 2, 0],
     by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two],
     by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]⟩
  have hPP : (P : Matrix (Fin 2) (Fin 2) ℚ) * ((P⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
      1 := P.mul_inv
  have hP'P : ((P⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) * (P : Matrix (Fin 2) (Fin 2) ℚ) =
      1 := P.inv_mul
  have hconj : ((P⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) * A *
      (P : Matrix (Fin 2) (Fin 2) ℚ) = companion 2 f := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [P, A, f, Matrix.mul_apply, Fin.sum_univ_two, companion_apply,
        Polynomial.coeff_X, Polynomial.coeff_C]
  have hf_eq : f = (X - C 1) * (X - C 3) := by
    have h4 : (C (4 : ℚ) : ℚ[X]) = 1 + C 3 := by
      rw [← C_1, ← C_add]; norm_num
    simp only [f, h4, C_1]; ring
  have hf_monic : f.Monic := by
    rw [hf_eq]; exact (Polynomial.monic_X_sub_C 1).mul (Polynomial.monic_X_sub_C 3)
  have hf_deg : f.degree = (2 : ℕ) := by
    rw [hf_eq, Polynomial.degree_mul, Polynomial.degree_X_sub_C, Polynomial.degree_X_sub_C]; rfl
  have hchar : A.charpoly = f := by
    rw [← charpoly_companion hf_monic hf_deg, ← hconj, Matrix.charpoly_mul_comm,
      ← Matrix.mul_assoc, hPP, Matrix.one_mul]
  let P₀ : Matrix (Fin 2) (Fin 2) ℚ := (P : Matrix (Fin 2) (Fin 2) ℚ)
  let P₁ : Matrix (Fin 2) (Fin 2) ℚ := ((P⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)
  let φ : Matrix (Fin 2) (Fin 2) ℚ ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
    { toFun := fun M ↦ P₁ * M * P₀
      invFun := fun M ↦ P₀ * M * P₁
      left_inv := fun M ↦ by
        dsimp only
        calc P₀ * (P₁ * M * P₀) * P₁ = (P₀ * P₁) * M * (P₀ * P₁) := by simp only [Matrix.mul_assoc]
          _ = M := by rw [show P₀ * P₁ = 1 from hPP, Matrix.one_mul, Matrix.mul_one]
      right_inv := fun M ↦ by
        dsimp only
        calc P₁ * (P₀ * M * P₁) * P₀ = (P₁ * P₀) * M * (P₁ * P₀) := by simp only [Matrix.mul_assoc]
          _ = M := by rw [show P₁ * P₀ = 1 from hP'P, Matrix.one_mul, Matrix.mul_one]
      map_mul' := fun M N ↦ by
        calc P₁ * (M * N) * P₀ = (P₁ * M) * (P₀ * P₁) * (N * P₀) := by
              rw [show P₀ * P₁ = 1 from hPP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (P₁ * M * P₀) * (P₁ * N * P₀) := by simp only [Matrix.mul_assoc]
      map_add' := fun M N ↦ by simp [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun c ↦ by
        simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        rw [show P₁ * P₀ = 1 from hP'P] }
  have hmin : minpoly ℚ A = f := by
    rw [← minpoly.algEquiv_eq φ A]
    change minpoly ℚ (P₁ * A * P₀) = f
    rw [show P₁ * A * P₀ = companion 2 f from hconj]
    exact minpoly_companion hf_monic hf_deg
  exact ⟨P, hconj, hchar, hmin⟩


end Witnesses

end PaperLib.RingTheory.InjectiveSpecSmith
