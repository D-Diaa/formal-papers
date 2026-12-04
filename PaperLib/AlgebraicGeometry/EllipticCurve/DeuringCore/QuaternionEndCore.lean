module

public import PaperLib.Algebra.CentralSimple.ReducedCharpoly
public import PaperLib.AlgebraicGeometry.EllipticCurve.DeuringCore.HomModuleRank
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.Algebra.CentralSimple.Index
public import TauCeti.Algebra.CentralSimple.Splitting
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree

import PaperLib.AlgebraicGeometry.EllipticCurve.DeuringCore.IsogenyRankBound
import PaperLib.NumberTheory.GlobalBrauerAdmissibility.IndexPeriod
import Mathlib.Data.Matrix.Basis
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.Tactic.ComputeDegree
import TauCeti.Algebra.BrauerGroup.BaseChange
import TauCeti.Algebra.BrauerGroup.Division
import TauCeti.Algebra.CentralSimple.BaseChange
import TauCeti.Algebra.CentralSimple.Wedderburn
import TauCeti.Algebra.Subalgebra.Center
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Height.Supersingular
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Factorisation
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Determinant
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Hom
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Factorisation
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Point
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Supersingular
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Verschiebung.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Separability
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.InfinitePlace
import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.SumFormula
import TauCeti.NumberTheory.ClassFieldTheory.Global.InvariantSum
import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalInvariant
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Deuring's Quaternion Algebra and ABHN Uniqueness for Supersingular Endomorphisms

This module proves, under standard Lean axioms, Deuring's structural classification of the
rational endomorphism algebra of a supersingular elliptic curve `E` over an algebraically closed
field `Ω` of prime characteristic `p`.

## Main definitions

- `PaperLib.WeierstrassCurve.endAlg`: rational endomorphism algebra `ℚ ⊗[ℤ] End(W)`.
- `PaperLib.WeierstrassCurve.endOrder`, `PaperLib.WeierstrassCurve.endRingEquivEndOrder`:
  integral endomorphism subalgebra and canonical ring equivalence with `End(W)`.
- `PaperLib.WeierstrassCurve.IsQuaternionDefiniteAtPrime`: predicate characterizing definite
  quaternion `ℚ`-algebras ramified exclusively at `p` and `∞`.

## Main results

1. **Central simple quaternion structure (`deg = 2`, `finrank = 4`, division algebra)**:
   `PaperLib.WeierstrassCurve.endAlgDivisionRing`,
   `PaperLib.WeierstrassCurve.endAlg_isCentral_of_isSupersingular`,
   `PaperLib.WeierstrassCurve.endAlg_deg_eq_two_of_isSupersingular`, and
   `PaperLib.WeierstrassCurve.endAlg_reducedNorm_tmul_eq_degree`.
2. **Archimedean ramification (`¬ IsSplittingField ℚ E.endAlg ℝ`)**:
   `PaperLib.WeierstrassCurve.not_isSplittingField_real_endAlg_of_isSupersingular`,
   established via positive-definiteness of `reducedNorm` on `ℚ` and 4-step orthogonal
   diagonalization extending to `ℝ ⊗[ℚ] E.endAlg`.
3. **`q`-adic splitting at primes `q ≠ p`**:
   `PaperLib.WeierstrassCurve.isSplittingField_padic_endAlg_of_ne`, via
   `end_torsionRepresentation_surjective_of_isSupersingular` lifting an idempotent matrix modulo `q`
   and Hensel's lemma in `ℤ_[q]`.
4. **Ramification at `p` and Albert–Brauer–Hasse–Noether uniqueness**:
   `PaperLib.WeierstrassCurve.not_isSplittingField_padic_endAlg_self`,
   `PaperLib.WeierstrassCurve.isQuaternionDefiniteAtPrime_endAlg_of_isSupersingular`, and
   `PaperLib.WeierstrassCurve.exists_algEquiv_of_isQuaternionDefiniteAtPrime`, transporting
   `E.endAlg : Type u` to a `Type 0` representative `E.endAlgZero` and applying
   `TauCeti.ClassFieldTheory.sumLocalInv_brLocalization_eq_zero`,
   `TauCeti.ClassFieldTheory.brLocalization_injective`, and
   `TauCeti.BrauerGroup.nonempty_algEquiv_of_mk_eq_mk`.

## References

- M. Deuring, *Die Typen der Multiplikatorenringe elliptischer Funktionenkörper*,
  Abh. Math. Sem. Hansischen Univ. **14** (1941), 197–272.
- W. C. Waterhouse, *Abelian varieties over finite fields*,
  Ann. Sci. École Norm. Sup. (4) **2** (1969), 521–560.
- J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed.,
  Graduate Texts in Mathematics, vol. 106, Springer, 2009.
- J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics, vol. 288, Springer, 2021.
-/

public section

open _root_.WeierstrassCurve

namespace PaperLib.WeierstrassCurve

open PaperLib.WeierstrassCurve TauCeti
open scoped NumberField TensorProduct

universe u v

noncomputable section

/-! ### Section 1: Rational endomorphism algebra and integral order -/

section BasicEndAlg

/-- The rational endomorphism algebra `ℚ ⊗[ℤ] End(W)` of an elliptic Weierstrass curve `W`. -/
abbrev endAlg {K : Type u} [Field K] (W : WeierstrassCurve K) [W.IsElliptic] : Type u :=
  ℚ ⊗[ℤ] TauCeti.Isogeny.Hom W.toAffine W.toAffine

/-- The integral endomorphism subalgebra inside `W.endAlg` spanned by `1 ⊗ₜ φ`. -/
def endOrder {K : Type u} [Field K] (W : WeierstrassCurve K) [W.IsElliptic] :
    Subalgebra ℤ (endAlg W) :=
  (Algebra.TensorProduct.includeRight :
    TauCeti.Isogeny.Hom W.toAffine W.toAffine →ₐ[ℤ] endAlg W).range

/-- Definitional formula for `PaperLib.WeierstrassCurve.endOrder`. -/
theorem endOrder_def {K : Type u} [Field K] (W : WeierstrassCurve K) [W.IsElliptic] :
    endOrder W = (Algebra.TensorProduct.includeRight :
      TauCeti.Isogeny.Hom W.toAffine W.toAffine →ₐ[ℤ] endAlg W).range := (rfl)

/-- Membership in `W.endOrder`: `x ∈ W.endOrder` iff `x = 1 ⊗ₜ φ` for some `φ : End(W)`. -/
@[grind =]
theorem mem_endOrder_iff {K : Type u} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]
    (x : endAlg W) :
    x ∈ endOrder W ↔ ∃ φ : TauCeti.Isogeny.Hom W.toAffine W.toAffine, (1 : ℚ) ⊗ₜ[ℤ] φ = x :=
  (Iff.rfl)

/-- The canonical map `φ ↦ (1 : ℚ) ⊗ₜ[ℤ] φ` on `Hom W₁.toAffine W₂.toAffine` is injective. -/
theorem tmul_one_end_injective {K : Type u} [Field K] (W₁ W₂ : WeierstrassCurve K)
    [W₂.IsElliptic] :
    Function.Injective (fun φ : TauCeti.Isogeny.Hom W₁.toAffine W₂.toAffine ↦
      ((1 : ℚ) ⊗ₜ[ℤ] φ : ℚ ⊗[ℤ] TauCeti.Isogeny.Hom W₁.toAffine W₂.toAffine)) := by
  let _ := isTorsionFree_hom_of_isElliptic W₁.toAffine W₂.toAffine
  have hinj := Module.Flat.rTensor_preserves_injective_linearMap
    (M := TauCeti.Isogeny.Hom W₁.toAffine W₂.toAffine) (Algebra.linearMap ℤ ℚ)
    (RingHom.injective_int (algebraMap ℤ ℚ))
  exact fun f g h ↦ (TensorProduct.lid ℤ _).symm.injective (hinj (by simpa using h))

/-- Canonical ring isomorphism between `End(W)` and `W.endOrder`. -/
def endRingEquivEndOrder {K : Type u} [Field K] (W : WeierstrassCurve K) [W.IsElliptic] :
    TauCeti.Isogeny.Hom W.toAffine W.toAffine ≃+* endOrder W :=
  RingEquiv.ofBijective
    ({ toFun := fun φ ↦ ⟨(1 : ℚ) ⊗ₜ[ℤ] φ, ⟨φ, rfl⟩⟩
       map_one' := by ext; rfl
       map_mul' := fun φ ψ ↦ by ext; simp
       map_zero' := by ext; simp
       map_add' := fun φ ψ ↦ by ext; simp [TensorProduct.tmul_add] } :
      TauCeti.Isogeny.Hom W.toAffine W.toAffine →+* endOrder W)
    ⟨fun φ ψ h ↦ tmul_one_end_injective W W (congrArg Subtype.val h),
      fun ⟨_, φ, hφ⟩ ↦ ⟨φ, Subtype.ext hφ⟩⟩

/-- Every rational endomorphism `z` can be cleared to `1 ⊗ₜ φ` by a positive natural scalar. -/
theorem exists_nat_pos_nsmul_eq_tmul {K : Type u} [Field K] (W : WeierstrassCurve K)
    [W.IsElliptic] (z : endAlg W) :
    ∃ (N : ℕ) (φ : TauCeti.Isogeny.Hom W.toAffine W.toAffine),
      0 < N ∧ (N : ℚ) • z = (1 : ℚ) ⊗ₜ[ℤ] φ := by
  induction z using TensorProduct.inductionOn with
  | tmul q f =>
    exact ⟨q.den, q.num • f, q.pos, by
      rw [TensorProduct.smul_tmul', smul_eq_mul, Rat.den_mul_eq_num, ← zsmul_one,
        TensorProduct.smul_tmul]⟩
  | add x₁ x₂ ih₁ ih₂ =>
    obtain ⟨N₁, φ₁, hN₁, hz₁⟩ := ih₁; obtain ⟨N₂, φ₂, hN₂, hz₂⟩ := ih₂
    refine ⟨N₁ * N₂, (N₂ : ℤ) • φ₁ + (N₁ : ℤ) • φ₂, Nat.mul_pos hN₁ hN₂, ?_⟩
    have h1 : ((N₁ * N₂ : ℕ) : ℚ) • x₁ = (N₂ : ℚ) • ((N₁ : ℚ) • x₁) := by
      rw [Nat.cast_mul, mul_comm (N₁ : ℚ), mul_smul]
    have h2 : ((N₁ * N₂ : ℕ) : ℚ) • x₂ = (N₁ : ℚ) • ((N₂ : ℚ) • x₂) := by
      rw [Nat.cast_mul, mul_smul]
    rw [smul_add, h1, h2, hz₁, hz₂, ← Int.cast_natCast N₂, ← Int.cast_natCast N₁,
      Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, TensorProduct.smul_tmul',
      TensorProduct.smul_tmul', TensorProduct.smul_tmul, TensorProduct.smul_tmul,
      TensorProduct.tmul_add]

/-- Over an algebraically closed field `Ω`, `E.endAlg` is finite-dimensional over `ℚ`. -/
theorem endAlg_finiteDimensional_of_isElliptic {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (E : WeierstrassCurve Ω) [E.IsElliptic] : FiniteDimensional ℚ (endAlg E) := by
  obtain ⟨hfin, -, hfree, -⟩ := hom_finite_free_finrank_le_four E E
  have _ := hfin; have _ := hfree
  let b := Module.Free.chooseBasis ℤ (TauCeti.Isogeny.Hom E.toAffine E.toAffine)
  have _ := Module.Finite.finite_basis b
  exact Module.Finite.of_basis (b.baseChange ℚ)

/-- Over an algebraically closed field `Ω`, `E.endAlg` is a division ring. -/
@[instance_reducible]
def endAlgDivisionRing {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (E : WeierstrassCurve Ω) [E.IsElliptic] : DivisionRing (endAlg E) := by
  let _ : FiniteDimensional ℚ (endAlg E) := endAlg_finiteDimensional_of_isElliptic E
  let _ : Nontrivial (endAlg E) := ⟨⟨0, 1, fun h ↦ zero_ne_one
    (tmul_one_end_injective E E (by simpa [Algebra.TensorProduct.one_def] using h))⟩⟩
  let _ : NoZeroDivisors (endAlg E) := ⟨fun {a b} hab ↦ by
    by_contra hne0; push Not at hne0
    obtain ⟨ia, -, hia⟩ := exists_mul_eq_one_ratEnd_of_ne_zero E hne0.1
    obtain ⟨ib, hib, -⟩ := exists_mul_eq_one_ratEnd_of_ne_zero E hne0.2
    exact one_ne_zero (calc (1 : endAlg E) = (ia * a) * (b * ib) := by rw [hia, hib, one_mul]
      _ = ia * (a * b) * ib := by simp only [mul_assoc]
      _ = 0 := by rw [hab, mul_zero, zero_mul])⟩
  let _ : IsDomain (endAlg E) := NoZeroDivisors.to_isDomain (endAlg E)
  exact divisionRingOfFiniteDimensional ℚ (endAlg E)

end BasicEndAlg

/-! ### Section 2: Central simple degree-two structure and reduced invariants -/

section CentralSimpleStructure

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {p : ℕ} [Fact p.Prime] [CharP Ω p]

/-- For a supersingular elliptic curve `E / Ω`, `E.endAlg` has `ℚ`-dimension `4`. -/
theorem endAlg_finrank_eq_four_of_isSupersingular (E : WeierstrassCurve Ω) [E.IsElliptic]
    (hE : E.IsSupersingular p) : Module.finrank ℚ (endAlg E) = 4 := by
  obtain ⟨-, htf, hfree, h4⟩ := hom_free_finrank_eq_four_of_isSupersingular E hE
  rw [Module.finrank_baseChange, h4]

omit [Fact p.Prime] [CharP Ω p] in
/-- For a supersingular elliptic curve `E / Ω`, `E.endAlg` is a simple ring. -/
theorem endAlg_isSimpleRing_of_isSupersingular (E : WeierstrassCurve Ω) [E.IsElliptic]
    (_hE : E.IsSupersingular p) : IsSimpleRing (endAlg E) := by
  let _ : DivisionRing (endAlg E) := endAlgDivisionRing E
  infer_instance

private lemma eq_zero_of_smul_add_smul_eq_zero {A : Type*} [Ring A] [Algebra ℚ A] [Nontrivial A]
    {z : A} (hz : z ∉ Set.range (algebraMap ℚ A)) {a b : ℚ} (hab : a • (1 : A) + b • z = 0) :
    a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hbn; apply hz; refine ⟨-(b⁻¹ * a), ?_⟩
    have h1 := congrArg (b⁻¹ • ·) hab
    rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hbn, one_smul, smul_zero] at h1
    rw [Algebra.algebraMap_eq_smul_one, neg_smul]
    exact (eq_neg_of_add_eq_zero_right h1).symm
  rw [hb, zero_smul, add_zero] at hab
  have ha : a = 0 := by
    by_contra han
    have h1 := congrArg (a⁻¹ • ·) hab
    rw [smul_smul, inv_mul_cancel₀ han, one_smul, smul_zero] at h1
    exact one_ne_zero h1
  exact ⟨ha, hb⟩

/-- For a supersingular elliptic curve `E / Ω`, `E.endAlg` is central over `ℚ`. -/
theorem endAlg_isCentral_of_isSupersingular (E : WeierstrassCurve Ω) [E.IsElliptic]
    (hE : E.IsSupersingular p) : Algebra.IsCentral ℚ (endAlg E) := by
  let _ : DivisionRing (endAlg E) := endAlgDivisionRing E
  let _ : FiniteDimensional ℚ (endAlg E) := endAlg_finiteDimensional_of_isElliptic E
  refine ⟨fun z hz ↦ ?_⟩
  by_contra hz_not
  have hz_comm : ∀ y : endAlg E, y * z = z * y := Subalgebra.mem_center_iff.mp hz
  obtain ⟨f, g, hfg⟩ := exists_mul_ne_end_of_isSupersingular E hE
  set x : endAlg E := (1 : ℚ) ⊗ₜ[ℤ] f; set w : endAlg E := (1 : ℚ) ⊗ₜ[ℤ] g
  have hxw : x * w ≠ w * x := fun h ↦ by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul] at h
    exact hfg (tmul_one_end_injective E E h)
  have hx_not_center : x ∉ Subalgebra.center ℚ (endAlg E) := fun hx ↦
    hxw ((Subalgebra.mem_center_iff.mp hx w).symm)
  have hli : LinearIndependent ℚ ![1, z, x, z * x] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : (c 0 • (1 : endAlg E) + c 1 • z) +
        (c 2 • (1 : endAlg E) + c 3 • z) * x = 0 := by
      have h0 : c 0 • (1 : endAlg E) + c 1 • z + c 2 • x + c 3 • (z * x) = 0 := by
        simpa [Fin.sum_univ_four] using hc
      rw [add_mul, smul_mul_assoc, one_mul, smul_mul_assoc]
      calc (c 0 • (1 : endAlg E) + c 1 • z) + (c 2 • x + c 3 • (z * x))
          = c 0 • (1 : endAlg E) + c 1 • z + c 2 • x + c 3 • (z * x) := by abel
        _ = 0 := h0
    set u : endAlg E := c 0 • (1 : endAlg E) + c 1 • z
    set v : endAlg E := c 2 • (1 : endAlg E) + c 3 • z
    have hcomm_comb : ∀ a b : ℚ, ∀ y : endAlg E,
        y * (a • (1 : endAlg E) + b • z) = (a • (1 : endAlg E) + b • z) * y := fun a b y ↦ by
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hz_comm y]
    have hv0 : v = 0 := by
      by_contra hv_ne
      apply hx_not_center; refine Subalgebra.mem_center_iff.mpr fun y ↦ ?_
      have hinv_c : y * v⁻¹ = v⁻¹ * y := calc
        y * v⁻¹ = (v⁻¹ * v) * (y * v⁻¹) := by rw [inv_mul_cancel₀ hv_ne, one_mul]
        _ = v⁻¹ * (y * v) * v⁻¹ := by
            rw [mul_assoc v⁻¹ v, ← mul_assoc v y, ← hcomm_comb _ _ y, ← mul_assoc]
        _ = v⁻¹ * y := by simp only [mul_assoc, mul_inv_cancel₀ hv_ne, mul_one]
      have hx_eq : x = -(v⁻¹ * u) := by
        have h1 := congrArg (v⁻¹ * ·) hc'
        rw [mul_add, ← mul_assoc v⁻¹ v x, inv_mul_cancel₀ hv_ne, one_mul, mul_zero] at h1
        exact eq_neg_of_add_eq_zero_right h1
      rw [hx_eq, mul_neg, neg_mul]; congr 1
      calc y * (v⁻¹ * u) = (v⁻¹ * y) * u := by rw [← mul_assoc, hinv_c]
        _ = v⁻¹ * (u * y) := by rw [mul_assoc, hcomm_comb _ _ y]
        _ = (v⁻¹ * u) * y := (mul_assoc _ _ _).symm
    obtain ⟨hc2, hc3⟩ := eq_zero_of_smul_add_smul_eq_zero hz_not hv0
    obtain ⟨hc0, hc1⟩ := eq_zero_of_smul_add_smul_eq_zero hz_not (by simpa [v, hc2, hc3] using hc')
    intro i; fin_cases i <;> tauto
  have hsp : Submodule.span ℚ (Set.range ![1, z, x, z * x]) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hli, Fintype.card_fin,
        endAlg_finrank_eq_four_of_isSupersingular E hE])
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hsp ▸ Submodule.mem_top :
    w ∈ Submodule.span ℚ (Set.range ![1, z, x, z * x]))
  have hw_eq : w = c 0 • (1 : endAlg E) + c 1 • z + c 2 • x + c 3 • (z * x) := by
    simpa [Fin.sum_univ_four] using hc.symm
  apply hxw; rw [hw_eq]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
    ← mul_assoc, hz_comm x]

/-- For a supersingular elliptic curve `E / Ω`, `E.endAlg` has degree `2`. -/
theorem endAlg_deg_eq_two_of_isSupersingular (E : WeierstrassCurve Ω) [E.IsElliptic]
    (hE : E.IsSupersingular p) : TauCeti.Algebra.deg ℚ (endAlg E) = 2 :=
  TauCeti.Algebra.deg_eq_of_finrank_eq_sq
    (by rw [endAlg_finrank_eq_four_of_isSupersingular E hE]; norm_num)

private lemma rat_smul_tmul_eq_int_smul {K : Type u} [Field K] (W : WeierstrassCurve K)
    [W.IsElliptic] {φ : TauCeti.Isogeny.Hom W.toAffine W.toAffine} {q : ℚ}
    (hq : algebraMap ℚ (endAlg W) q = (1 : ℚ) ⊗ₜ[ℤ] φ) :
    (q.den : ℤ) • φ = q.num • (1 : TauCeti.Isogeny.Hom W.toAffine W.toAffine) :=
  tmul_one_end_injective W W <| by
    calc (1 : ℚ) ⊗ₜ[ℤ] ((q.den : ℤ) • φ)
        = ((q.den : ℤ) • (1 : ℚ)) ⊗ₜ[ℤ] φ := (TensorProduct.smul_tmul _ _ _).symm
      _ = (q.den : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] φ) := by
          rw [zsmul_one, Int.cast_natCast, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      _ = algebraMap ℚ (endAlg W) ((q.den : ℚ) * q) := by
          rw [← hq, Algebra.smul_def, map_mul, map_natCast]
      _ = (1 : ℚ) ⊗ₜ[ℤ] (q.num • (1 : TauCeti.Isogeny.Hom W.toAffine W.toAffine)) := by
          rw [Rat.den_mul_eq_num, map_intCast, ← zsmul_one, Algebra.TensorProduct.one_def,
            TensorProduct.smul_tmul', TensorProduct.smul_tmul]

private lemma reducedCharpoly_tmul_eq_quadratic {K : Type u} [Field K] (W : WeierstrassCurve K)
    [W.IsElliptic] [Algebra.IsCentral ℚ (endAlg W)] [IsSimpleRing (endAlg W)]
    [FiniteDimensional ℚ (endAlg W)] (hdeg : TauCeti.Algebra.deg ℚ (endAlg W) = 2)
    (φ : TauCeti.Isogeny.Hom W.toAffine W.toAffine)
    (hx : ((1 : ℚ) ⊗ₜ[ℤ] φ : endAlg W) ∉ Set.range (algebraMap ℚ (endAlg W))) :
    let t : ℤ := QuadraticMap.polar (fun h : TauCeti.Isogeny.Hom W.toAffine W.toAffine ↦
      (h.degree : ℤ)) φ 1
    TauCeti.Algebra.reducedCharpoly ℚ ((1 : ℚ) ⊗ₜ[ℤ] φ : endAlg W) =
      Polynomial.X ^ 2 - Polynomial.C (t : ℚ) * Polynomial.X + Polynomial.C (φ.degree : ℚ) := by
  let ιR : TauCeti.Isogeny.Hom W.toAffine W.toAffine →ₐ[ℤ] endAlg W :=
    Algebra.TensorProduct.includeRight
  set x : endAlg W := (1 : ℚ) ⊗ₜ[ℤ] φ
  set t : ℤ := QuadraticMap.polar (fun h : TauCeti.Isogeny.Hom W.toAffine W.toAffine ↦
    (h.degree : ℤ)) φ 1
  let P : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C (t : ℚ) * Polynomial.X +
    Polynomial.C (φ.degree : ℚ)
  have hP_monic : P.Monic := by dsimp [P]; monicity!
  have hP_deg : P.natDegree = 2 := by dsimp [P]; compute_degree!
  have hP_aeval : Polynomial.aeval x P = 0 := by
    have hsq := congrArg ιR (TauCeti.Isogeny.Hom.mul_self_eq_polar_smul_sub_degree φ)
    simp only [map_mul, map_sub, map_zsmul, map_one, ιR,
      Algebra.TensorProduct.includeRight_apply] at hsq
    have hx2 : x ^ 2 = (t : ℚ) • x - (φ.degree : ℚ) • (1 : endAlg W) := by
      rw [sq, hsq, ← Int.cast_smul_eq_zsmul ℚ t x, natCast_zsmul,
        ← Nat.cast_smul_eq_nsmul ℚ φ.degree (1 : endAlg W)]
    dsimp [P]
    simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hx2,
      Algebra.smul_def, mul_one]; abel
  have hint : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have hdvd_min : minpoly ℚ x ∣ P := minpoly.dvd ℚ x hP_aeval
  have hmin_monic : (minpoly ℚ x).Monic := minpoly.monic hint
  have hmin_le : (minpoly ℚ x).natDegree ≤ 2 :=
    hP_deg ▸ Polynomial.natDegree_le_of_dvd hdvd_min hP_monic.ne_zero
  have hmin_pos : 0 < (minpoly ℚ x).natDegree := minpoly.natDegree_pos hint
  have hmin_ne_one : (minpoly ℚ x).natDegree ≠ 1 := fun h1 ↦ by
    have heq := Polynomial.eq_X_add_C_of_natDegree_le_one h1.le
    rw [show (minpoly ℚ x).coeff 1 = 1 from h1 ▸ hmin_monic.leadingCoeff, map_one, one_mul] at heq
    have h0 : Polynomial.aeval x (minpoly ℚ x) = 0 := minpoly.aeval ℚ x
    rw [heq, map_add, Polynomial.aeval_X, Polynomial.aeval_C, add_eq_zero_iff_eq_neg,
      ← map_neg] at h0
    exact hx ⟨_, h0.symm⟩
  have hmin_deg : (minpoly ℚ x).natDegree = 2 := by omega
  have hmin_eq : minpoly ℚ x = P :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmin_monic hP_monic hdvd_min
      (hP_deg.trans hmin_deg.symm).le).symm
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hP_monic
    (TauCeti.Algebra.monic_reducedCharpoly ℚ x)
    (by change P ∣ _; rw [← hmin_eq]; exact TauCeti.Algebra.minpoly_dvd_reducedCharpoly ℚ x)
    (by rw [TauCeti.Algebra.natDegree_reducedCharpoly, hdeg, hP_deg])

/-- For a supersingular elliptic curve `E / Ω` and `φ : End(E)`, the reduced norm of `1 ⊗ₜ φ`
equals `(φ.degree : ℚ)`. -/
theorem endAlg_reducedNorm_tmul_eq_degree {K : Type u} [Field K] (W : WeierstrassCurve K)
    [W.IsElliptic] [Algebra.IsCentral ℚ (endAlg W)] [IsSimpleRing (endAlg W)]
    [FiniteDimensional ℚ (endAlg W)] (hdeg : TauCeti.Algebra.deg ℚ (endAlg W) = 2)
    (φ : TauCeti.Isogeny.Hom W.toAffine W.toAffine) :
    TauCeti.Algebra.reducedNorm ℚ (endAlg W) ((1 : ℚ) ⊗ₜ[ℤ] φ) = (φ.degree : ℚ) := by
  set x : endAlg W := (1 : ℚ) ⊗ₜ[ℤ] φ
  by_cases hx : x ∈ Set.range (algebraMap ℚ (endAlg W))
  · obtain ⟨q, hq⟩ := hx
    rw [← hq, TauCeti.Algebra.reducedNorm_algebraMap, hdeg]
    have hden2 : (q.den : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_pos.mpr q.pos).ne'
    have hdeg_eq := congrArg TauCeti.Isogeny.Hom.degree (rat_smul_tmul_eq_int_smul W hq)
    rw [TauCeti.Isogeny.Hom.degree_zsmul, TauCeti.Isogeny.Hom.degree_zsmul,
      TauCeti.Isogeny.Hom.one_def, TauCeti.Isogeny.Hom.degree_id, mul_one,
      Int.natAbs_natCast] at hdeg_eq
    have hcast : (q.den : ℚ) ^ 2 * (φ.degree : ℚ) = (q.num : ℚ) ^ 2 := by
      simpa [Nat.cast_mul, Nat.cast_pow, sq_abs] using congrArg (Nat.cast (R := ℚ)) hdeg_eq
    calc q ^ 2 = ((q.den : ℚ) * q) ^ 2 / (q.den : ℚ) ^ 2 := by
          rw [mul_pow, mul_div_cancel_left₀ _ hden2]
      _ = (φ.degree : ℚ) := by rw [Rat.den_mul_eq_num, ← hcast, mul_div_cancel_left₀ _ hden2]
  · rw [TauCeti.Algebra.reducedNorm_def, hdeg, reducedCharpoly_tmul_eq_quadratic W hdeg φ hx]
    norm_num

/-- For a degree-`2` central simple `W.endAlg`, the reduced trace of `1 ⊗ₜ φ` equals the polar
trace of `φ` with `1`. -/
theorem endAlg_reducedTrace_tmul_eq_polar {K : Type u} [Field K] (W : WeierstrassCurve K)
    [W.IsElliptic] [Algebra.IsCentral ℚ (endAlg W)] [IsSimpleRing (endAlg W)]
    [FiniteDimensional ℚ (endAlg W)] (hdeg : TauCeti.Algebra.deg ℚ (endAlg W) = 2)
    (φ : TauCeti.Isogeny.Hom W.toAffine W.toAffine) :
    TauCeti.Algebra.reducedTrace ℚ (endAlg W) ((1 : ℚ) ⊗ₜ[ℤ] φ) =
      (QuadraticMap.polar (fun h : TauCeti.Isogeny.Hom W.toAffine W.toAffine ↦
        (h.degree : ℤ)) φ 1 : ℚ) := by
  let H := TauCeti.Isogeny.Hom W.toAffine W.toAffine
  let Q : QuadraticMap ℤ H ℤ := TauCeti.Isogeny.Hom.degreeForm W.toAffine W.toAffine
  set x : endAlg W := (1 : ℚ) ⊗ₜ[ℤ] φ
  by_cases hx : x ∈ Set.range (algebraMap ℚ (endAlg W))
  · obtain ⟨q, hq⟩ := hx
    rw [← hq, TauCeti.Algebra.reducedTrace_algebraMap, hdeg, nsmul_eq_mul, Nat.cast_ofNat]
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
    have hpol := congrArg (fun u : H ↦ Q.polarBilin u 1) (rat_smul_tmul_eq_int_smul W hq)
    rw [map_zsmul, map_zsmul, LinearMap.smul_apply, LinearMap.smul_apply,
      zsmul_eq_mul, zsmul_eq_mul, QuadraticMap.polarBilin_apply_apply,
      QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul] at hpol
    have hQ1 : Q 1 = 1 := by
      dsimp only [Q]
      rw [TauCeti.Isogeny.Hom.degreeForm_apply, TauCeti.Isogeny.Hom.one_def,
        TauCeti.Isogeny.Hom.degree_id]; rfl
    have hQφ : QuadraticMap.polar (⇑Q) φ 1 =
        QuadraticMap.polar (fun h : H ↦ (h.degree : ℤ)) φ 1 := by
      dsimp only [Q, QuadraticMap.polar]
      rw [TauCeti.Isogeny.Hom.degreeForm_apply, TauCeti.Isogeny.Hom.degreeForm_apply,
        TauCeti.Isogeny.Hom.degreeForm_apply]
    rw [hQ1, hQφ] at hpol
    have hpolq := congrArg (Int.cast (R := ℚ)) hpol
    push_cast at hpolq
    rw [← Rat.den_mul_eq_num q] at hpolq
    exact mul_left_cancel₀ hden_ne (by
      simp only [QuadraticMap.polar] at hpolq ⊢
      push_cast at hpolq ⊢
      linarith)
  · rw [TauCeti.Algebra.reducedTrace_def, hdeg, reducedCharpoly_tmul_eq_quadratic W hdeg φ hx]
    simp [QuadraticMap.polar]

/-- On `E.endAlg`, the reduced norm of every nonzero element is strictly positive in `ℚ`. -/
theorem endAlg_reducedNorm_pos_of_ne_zero (E : WeierstrassCurve Ω) [E.IsElliptic]
    (hE : E.IsSupersingular p) [Algebra.IsCentral ℚ (endAlg E)] [IsSimpleRing (endAlg E)]
    [FiniteDimensional ℚ (endAlg E)] {x : endAlg E} (hx : x ≠ 0) :
    0 < TauCeti.Algebra.reducedNorm ℚ (endAlg E) x := by
  have hdeg := endAlg_deg_eq_two_of_isSupersingular E hE
  obtain ⟨N, φ, hN, hNφ⟩ := exists_nat_pos_nsmul_eq_tmul E x
  have hN_ne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hφ0 : φ ≠ 0 := fun h0 ↦ hx (smul_right_injective _ hN_ne (by subst h0; simpa using hNφ))
  have hφ_pos : (0 : ℚ) < φ.degree := Nat.cast_pos.mpr
    (Nat.pos_of_ne_zero ((TauCeti.Isogeny.Hom.degree_eq_zero_iff φ).not.mpr hφ0))
  rw [show x = (N : ℚ)⁻¹ • ((1 : ℚ) ⊗ₜ[ℤ] φ) by rw [← hNφ, inv_smul_smul₀ hN_ne],
    TauCeti.Algebra.reducedNorm_smul, hdeg, endAlg_reducedNorm_tmul_eq_degree E hdeg φ]
  positivity

end CentralSimpleStructure

/-! ### Section 3: Ramification at the infinite place -/

section InfinitePlaceRamification

private lemma reducedCharpoly_deg_two_aeval {K A : Type*} [Field K] [Ring A] [Algebra K A]
    [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]
    (hdeg : TauCeti.Algebra.deg K A = 2) (x : A) :
    x * x = (TauCeti.Algebra.reducedTrace K A x) • x -
      algebraMap K A (TauCeti.Algebra.reducedNorm K A x) := by
  have hc : TauCeti.Algebra.reducedCharpoly K x =
      Polynomial.X ^ 2 - Polynomial.C (TauCeti.Algebra.reducedTrace K A x) * Polynomial.X +
        Polynomial.C (TauCeti.Algebra.reducedNorm K A x) := by
    ext n
    rcases lt_trichotomy n 2 with hn | rfl | hn
    · interval_cases n
      · simp [TauCeti.Algebra.coeff_reducedCharpoly_zero, hdeg]
      · have h1 : 1 = TauCeti.Algebra.deg K A - 1 := by omega
        rw [h1, TauCeti.Algebra.coeff_reducedCharpoly_deg_sub_one]; simp [hdeg]
    · have hnat : (TauCeti.Algebra.reducedCharpoly K x).natDegree = 2 := by
        rw [TauCeti.Algebra.natDegree_reducedCharpoly, hdeg]
      have hlc : (TauCeti.Algebra.reducedCharpoly K x).coeff 2 = 1 := by
        rw [← hnat]; exact (TauCeti.Algebra.monic_reducedCharpoly K x).leadingCoeff
      rw [hlc]; simp [Polynomial.coeff_X_pow]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
          (by rw [TauCeti.Algebra.natDegree_reducedCharpoly, hdeg]; exact hn)]
      have h1n : 1 ≠ n := by omega
      have h0n : n ≠ 0 := by omega
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_C, Polynomial.coeff_X, hn.ne', h1n, h0n]
  have haev := TauCeti.Algebra.aeval_self_reducedCharpoly K x
  rw [hc] at haev
  simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at haev
  calc x * x = (x ^ 2 - algebraMap K A (TauCeti.Algebra.reducedTrace K A x) * x +
          algebraMap K A (TauCeti.Algebra.reducedNorm K A x)) +
        (algebraMap K A (TauCeti.Algebra.reducedTrace K A x) * x -
          algebraMap K A (TauCeti.Algebra.reducedNorm K A x)) := by rw [sq]; abel
    _ = (TauCeti.Algebra.reducedTrace K A x) • x -
          algebraMap K A (TauCeti.Algebra.reducedNorm K A x) := by
        rw [haev, zero_add, Algebra.smul_def]

private def normPolarBilin (K A : Type*) [Field K] [Ring A] [Algebra K A]
    [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A] :
    LinearMap.BilinForm K A :=
  LinearMap.mk₂ K
    (fun x y ↦ TauCeti.Algebra.reducedTrace K A x * TauCeti.Algebra.reducedTrace K A y -
      TauCeti.Algebra.reducedTrace K A (x * y))
    (fun x₁ x₂ y ↦ by simp only [map_add, add_mul]; ring)
    (fun c x y ↦ by simp only [map_smul, smul_eq_mul, smul_mul_assoc]; ring)
    (fun x y₁ y₂ ↦ by simp only [map_add, mul_add]; ring)
    (fun c x y ↦ by simp only [map_smul, smul_eq_mul, mul_smul_comm]; ring)

private lemma normPolarBilin_symm {K A : Type*} [Field K] [Ring A] [Algebra K A]
    [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A] :
    LinearMap.IsSymm (normPolarBilin K A) := ⟨fun x y ↦ by
  dsimp [normPolarBilin]
  rw [mul_comm (TauCeti.Algebra.reducedTrace K A y), TauCeti.Algebra.reducedTrace_mul_comm]⟩

private lemma normPolarBilin_self {K A : Type*} [Field K] [Ring A] [Algebra K A]
    [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]
    (hdeg : TauCeti.Algebra.deg K A = 2) (x : A) :
    normPolarBilin K A x x = 2 * TauCeti.Algebra.reducedNorm K A x := by
  dsimp [normPolarBilin]
  rw [reducedCharpoly_deg_two_aeval hdeg x, map_sub, map_smul, smul_eq_mul,
    TauCeti.Algebra.reducedTrace_algebraMap, hdeg, nsmul_eq_mul, Nat.cast_ofNat]
  ring

private lemma normPolarBilin_baseChange_tmul {K F A : Type*} [Field K] [Field F] [Algebra K F]
    [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]
    (a b : A) :
    normPolarBilin F (F ⊗[K] A) ((1 : F) ⊗ₜ[K] a) ((1 : F) ⊗ₜ[K] b) =
      algebraMap K F (normPolarBilin K A a b) := by
  simp only [normPolarBilin, LinearMap.mk₂_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    TauCeti.Algebra.reducedTrace_includeRight, map_sub, map_mul]

/-- For a supersingular elliptic curve `E / Ω`, `ℝ` does not split `E.endAlg`. -/
theorem not_isSplittingField_real_endAlg_of_isSupersingular {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {p : ℕ} [Fact p.Prime] [CharP Ω p] (E : WeierstrassCurve Ω) [E.IsElliptic]
    (hE : E.IsSupersingular p) :
    ¬ TauCeti.Algebra.IsSplittingField ℚ (endAlg E) ℝ := fun hsplit ↦ by
  have _ := endAlg_isCentral_of_isSupersingular E hE
  have _ := endAlg_isSimpleRing_of_isSupersingular E hE
  have _ := endAlg_finiteDimensional_of_isElliptic E
  have hdeg := endAlg_deg_eq_two_of_isSupersingular E hE
  obtain ⟨u, hu⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (normPolarBilin_symm (K := ℚ) (A := endAlg E))
  let B_R := normPolarBilin ℝ (ℝ ⊗[ℚ] endAlg E)
  have hdegR : TauCeti.Algebra.deg ℝ (ℝ ⊗[ℚ] endAlg E) = 2 := by
    rw [TauCeti.Algebra.deg_baseChange, hdeg]
  let uR := u.baseChange ℝ
  have hnormR : ∀ z : ℝ ⊗[ℚ] endAlg E,
      TauCeti.Algebra.reducedNorm ℝ (ℝ ⊗[ℚ] endAlg E) z =
        ∑ i, (uR.repr z i) ^ 2 * (TauCeti.Algebra.reducedNorm ℚ (endAlg E) (u i) : ℝ) := fun z ↦ by
    have hz : z = ∑ i, uR.repr z i • ((1 : ℝ) ⊗ₜ[ℚ] u i) := by
      simpa [uR] using (uR.sum_repr z).symm
    have hBzz : B_R z z = ∑ i, ∑ j, uR.repr z i * uR.repr z j *
        ((normPolarBilin ℚ (endAlg E) (u i) (u j) : ℚ) : ℝ) := by
      conv_lhs => rw [hz]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hsymm : normPolarBilin ℚ (endAlg E) (u j) (u i) =
          normPolarBilin ℚ (endAlg E) (u i) (u j) :=
        (normPolarBilin_symm (K := ℚ) (A := endAlg E)).eq (u j) (u i)
      rw [normPolarBilin_baseChange_tmul, hsymm, eq_ratCast]
      ring
    have hdiag : B_R z z = ∑ i, (uR.repr z i) ^ 2 *
        (2 * (TauCeti.Algebra.reducedNorm ℚ (endAlg E) (u i) : ℝ)) := by
      rw [hBzz]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [hu hji.symm, Rat.cast_zero, mul_zero])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      rw [normPolarBilin_self hdeg (u i), Rat.cast_mul, Rat.cast_ofNat]; ring
    rw [normPolarBilin_self hdegR z] at hdiag
    have hdiag' : 2 * TauCeti.Algebra.reducedNorm ℝ (ℝ ⊗[ℚ] endAlg E) z =
        2 * ∑ i, (uR.repr z i) ^ 2 * (TauCeti.Algebra.reducedNorm ℚ (endAlg E) (u i) : ℝ) := by
      rw [hdiag, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    exact mul_left_cancel₀ two_ne_zero hdiag'
  have hposR : ∀ z : ℝ ⊗[ℚ] endAlg E, z ≠ 0 →
      0 < TauCeti.Algebra.reducedNorm ℝ (ℝ ⊗[ℚ] endAlg E) z := fun z hz ↦ by
    rw [hnormR z]
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, uR.repr z i₀ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hz (uR.repr.injective (Finsupp.ext fun i ↦ hall i))
    have hterm_pos : 0 < (uR.repr z i₀) ^ 2 *
        (TauCeti.Algebra.reducedNorm ℚ (endAlg E) (u i₀) : ℝ) :=
      mul_pos (sq_pos_of_ne_zero hi₀)
        (Rat.cast_pos.mpr (endAlg_reducedNorm_pos_of_ne_zero E hE (u.ne_zero i₀)))
    have hnonneg : ∀ i, 0 ≤ (uR.repr z i) ^ 2 *
        (TauCeti.Algebra.reducedNorm ℚ (endAlg E) (u i) : ℝ) := fun i ↦
      mul_nonneg (sq_nonneg _)
        (Rat.cast_nonneg.mpr (endAlg_reducedNorm_pos_of_ne_zero E hE (u.ne_zero i)).le)
    exact lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (fun i _ ↦ hnonneg i) (Finset.mem_univ i₀))
  obtain ⟨e⟩ := (TauCeti.Algebra.isSplittingField_iff_deg ℚ (endAlg E) ℝ).mp hsplit
  rw [hdeg] at e
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
  have hM0 : M ≠ 0 := fun h ↦ one_ne_zero (congr_fun₂ h 0 0)
  have hz0 : e.symm M ≠ 0 := fun h ↦ hM0 (e.symm.injective (h.trans (map_zero e.symm).symm))
  have hdet0 := hposR (e.symm M) hz0
  rw [← TauCeti.Algebra.reducedNorm_algEquiv ℝ e (e.symm M), e.apply_symm_apply,
    TauCeti.Algebra.reducedNorm_matrix, Matrix.det_fin_two] at hdet0
  simp [M] at hdet0

private lemma isSplittingField_of_algEquiv_field {K : Type*} {A : Type*} {M₁ M₂ : Type*}
    [Field K] [Ring A] [Algebra K A] [Field M₁] [Algebra K M₁] [Field M₂] [Algebra K M₂]
    (f : M₁ ≃ₐ[K] M₂) (h : TauCeti.Algebra.IsSplittingField K A M₂) :
    TauCeti.Algebra.IsSplittingField K A M₁ := by
  obtain ⟨n, ⟨eR⟩⟩ := (TauCeti.Algebra.isSplittingField_iff K A M₂).mp h
  refine (TauCeti.Algebra.isSplittingField_iff K A M₁).mpr ⟨n, ⟨AlgEquiv.ofRingEquiv
    (f := (Algebra.TensorProduct.congr f (AlgEquiv.refl : A ≃ₐ[K] A)).toRingEquiv.trans
      (eR.toRingEquiv.trans f.symm.toRingEquiv.mapMatrix))
    (fun c ↦ by
      change f.symm.toRingEquiv.mapMatrix
        (eR ((Algebra.TensorProduct.congr f (AlgEquiv.refl : A ≃ₐ[K] A))
          (algebraMap M₁ (M₁ ⊗[K] A) c))) = algebraMap M₁ (Matrix (Fin n) (Fin n) M₁) c
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.congr_apply,
        Algebra.TensorProduct.map_tmul]
      change f.symm.toRingEquiv.mapMatrix (eR (f c ⊗ₜ[K] 1)) = _
      have htmul : (f c : M₂) ⊗ₜ[K] (1 : A) = algebraMap M₂ (M₂ ⊗[K] A) (f c) := rfl
      rw [htmul, eR.commutes]
      ext i j; by_cases hij : i = j <;> simp [Matrix.algebraMap_matrix_apply, hij])⟩⟩

private lemma isSplittingField_congr_field {K A L₁ L₂ : Type*} [Field K] [Ring A] [Algebra K A]
    [Field L₁] [Algebra K L₁] [Field L₂] [Algebra K L₂] (e : L₁ ≃ₐ[K] L₂) :
    TauCeti.Algebra.IsSplittingField K A L₁ ↔ TauCeti.Algebra.IsSplittingField K A L₂ :=
  ⟨isSplittingField_of_algEquiv_field e.symm, isSplittingField_of_algEquiv_field e⟩

/-- For a supersingular elliptic curve `E / Ω`, no infinite place of `ℚ` splits `E.endAlg`. -/
theorem not_isSplittingField_infinitePlace_endAlg_of_isSupersingular {Ω : Type u} [Field Ω]
    [IsAlgClosed Ω] {p : ℕ} [Fact p.Prime] [CharP Ω p] (E : WeierstrassCurve Ω) [E.IsElliptic]
    (hE : E.IsSupersingular p) (w : NumberField.InfinitePlace ℚ) :
    ¬ TauCeti.Algebra.IsSplittingField ℚ (endAlg E) w.Completion := by
  obtain rfl := Subsingleton.elim w Rat.infinitePlace
  let eC : Rat.infinitePlace.Completion ≃ₐ[ℚ] ℝ := AlgEquiv.ofRingEquiv
    (f := NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace)
    (fun q ↦ by simp)
  rw [isSplittingField_congr_field eC]
  exact not_isSplittingField_real_endAlg_of_isSupersingular E hE

end InfinitePlaceRamification

/-! ### Section 4: `q`-adic splitting for every prime `q ≠ p` -/

section PadicSplittingNe

private lemma noZeroDivisors_of_algEquiv_matrix_one {K B D : Type*} [Field K] [Ring B] [Algebra K B]
    [DivisionRing D] [Algebra K D] (eW : B ≃ₐ[K] Matrix (Fin 1) (Fin 1) D) :
    NoZeroDivisors B := ⟨fun {a b} hab ↦ by
  have h00 : eW a 0 0 * eW b 0 0 = 0 := by
    have h0 := congr_fun₂ (by rw [← map_mul, hab, map_zero] : eW a * eW b = 0) 0 0
    simpa [Matrix.mul_apply] using h0
  rcases mul_eq_zero.mp h00 with ha | hb
  · left; apply eW.injective; rw [map_zero]; ext i j; fin_cases i; fin_cases j; exact ha
  · right; apply eW.injective; rw [map_zero]; ext i j; fin_cases i; fin_cases j; exact hb⟩

/-- For every prime `q ≠ p`, `ℚ_[q]` splits `E.endAlg`. -/
theorem isSplittingField_padic_endAlg_of_ne {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {p : ℕ} [Fact p.Prime] [CharP Ω p] (E : WeierstrassCurve Ω) [E.IsElliptic]
    (hE : E.IsSupersingular p) (q : ℕ) [Fact q.Prime] (hq : q ≠ p) :
    TauCeti.Algebra.IsSplittingField ℚ (endAlg E) ℚ_[q] := by
  classical
  have _ := endAlg_isCentral_of_isSupersingular E hE
  have _ := endAlg_isSimpleRing_of_isSupersingular E hE
  have _ := endAlg_finiteDimensional_of_isElliptic E
  have hdeg := endAlg_deg_eq_two_of_isSupersingular E hE
  have hq_omega : (q : Ω) ≠ 0 := fun h0 ↦ hq
    ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp
      ((CharP.cast_eq_zero_iff Ω p q).mp h0)).symm
  obtain ⟨bT⟩ := E.nonempty_basis_torsionBy q hq_omega
  let M₀ : Matrix (Fin 2) (Fin 2) (ZMod q) := !![1, 0; 0, 0]
  obtain ⟨e, he⟩ := end_torsionRepresentation_surjective_of_isSupersingular E hE q hq_omega
    ((LinearMap.toMatrix bT bT).symm M₀)
  have he_mat : LinearMap.toMatrix bT bT (e.torsionLinearMap q) = M₀ := by
    rw [← TauCeti.Isogeny.Hom.torsionRepresentation_apply E.toAffine q e, he]
    exact (LinearMap.toMatrix bT bT).apply_symm_apply M₀
  set t : ℤ := QuadraticMap.polar (fun h : TauCeti.Isogeny.Hom E.toAffine E.toAffine ↦
    (h.degree : ℤ)) e 1
  have hsq : e * e - t • e + (e.degree : ℤ) • (1 : TauCeti.Isogeny.Hom E.toAffine E.toAffine) =
    0 := by
    rw [TauCeti.Isogeny.Hom.mul_self_eq_polar_smul_sub_degree e]; abel
  have hmat_eq : M₀ * M₀ - t • M₀ + (e.degree : ℤ) • (1 : Matrix (Fin 2) (Fin 2) (ZMod q)) = 0 := by
    have h0 := congrArg (fun u : TauCeti.Isogeny.Hom E.toAffine E.toAffine ↦
      LinearMap.toMatrix bT bT (u.torsionLinearMap q)) hsq
    rw [TauCeti.Isogeny.Hom.torsionLinearMap_zero, map_zero] at h0
    simp only [TauCeti.Isogeny.Hom.torsionLinearMap_add, TauCeti.Isogeny.Hom.torsionLinearMap_sub,
      TauCeti.Isogeny.Hom.torsionLinearMap_zsmul, TauCeti.Isogeny.Hom.mul_def,
      TauCeti.Isogeny.Hom.torsionLinearMap_comp, TauCeti.Isogeny.Hom.one_def,
      TauCeti.Isogeny.Hom.torsionLinearMap_id, LinearMap.toMatrix_comp bT bT bT,
      map_add, map_sub, map_zsmul, LinearMap.toMatrix_id, he_mat] at h0
    exact h0
  have hM0_sq : M₀ * M₀ = M₀ := by ext i j; fin_cases i <;> fin_cases j <;> simp [M₀]
  rw [hM0_sq] at hmat_eq
  have hdvd_deg : (q : ℤ) ∣ (e.degree : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp <| by
    have h11 := congr_fun₂ hmat_eq 1 1
    rw [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, Matrix.zero_apply] at h11
    simpa [M₀, zsmul_eq_mul] using h11
  have hdvd_t : (q : ℤ) ∣ t - 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp <| by
    have h00 := congr_fun₂ hmat_eq 0 0
    have hdeg_z : ((e.degree : ℤ) : ZMod q) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hdvd_deg
    rw [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, Matrix.zero_apply] at h00
    simp only [M₀, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      zsmul_eq_mul, mul_one] at h00
    rw [hdeg_z, add_zero] at h00; push_cast; linear_combination -h00
  let F : Polynomial ℤ :=
    Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + Polynomial.C (e.degree : ℤ)
  have hF1_dvd : (q : ℤ) ∣ F.eval 1 := by
    have hev : F.eval 1 = -(t - 1) + (e.degree : ℤ) := by dsimp [F]; simp
    rw [hev]; exact dvd_add hdvd_t.neg_right hdvd_deg
  have hFder1_ndvd : ¬ (q : ℤ) ∣ F.derivative.eval 1 := by
    have hev : F.derivative.eval 1 = 1 - (t - 1) := by dsimp [F]; simp; ring
    rw [hev]; intro hq1
    have h1 : (q : ℤ) ∣ 1 := by simpa using dvd_add hq1 hdvd_t
    exact (Fact.out : q.Prime).not_dvd_one (Int.natCast_dvd_natCast.mp h1)
  have hnorm_lt : ‖F.aeval (1 : ℤ_[q])‖ < ‖F.derivative.aeval (1 : ℤ_[q])‖ ^ 2 := by
    have h1 : F.aeval (1 : ℤ_[q]) = ((F.eval 1 : ℤ) : ℤ_[q]) := by dsimp [F]; simp
    have hder : F.derivative = Polynomial.C 2 * Polynomial.X - Polynomial.C t := by
      dsimp [F]; simp
    have h2 : F.derivative.aeval (1 : ℤ_[q]) = ((F.derivative.eval 1 : ℤ) : ℤ_[q]) := by
      rw [hder, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      simp
    rw [h1, h2]
    have hlt1 : ‖((F.eval 1 : ℤ) : ℤ_[q])‖ < 1 := (PadicInt.norm_int_lt_one_iff_dvd _).mpr hF1_dvd
    have hle1 := PadicInt.norm_le_one ((F.derivative.eval 1 : ℤ) : ℤ_[q])
    have hnlt1 : ¬ ‖((F.derivative.eval 1 : ℤ) : ℤ_[q])‖ < 1 :=
      mt (PadicInt.norm_int_lt_one_iff_dvd _).mp hFder1_ndvd
    have heq1 : ‖((F.derivative.eval 1 : ℤ) : ℤ_[q])‖ = 1 := le_antisymm hle1 (not_lt.mp hnlt1)
    rw [heq1, one_pow]; exact hlt1
  obtain ⟨z, hz, -, -, -⟩ := hensels_lemma hnorm_lt
  let r : ℚ_[q] := (z : ℚ_[q])
  have hr : r ^ 2 - (t : ℚ_[q]) * r + (e.degree : ℚ_[q]) = 0 := by
    have hz' := congrArg (algebraMap ℤ_[q] ℚ_[q]) hz
    simp only [F, map_add, map_sub, map_pow, map_mul, Polynomial.aeval_X,
      map_intCast, map_natCast, eq_intCast, map_zero] at hz'
    exact hz'
  set x : endAlg E := (1 : ℚ) ⊗ₜ[ℤ] e
  have hx_not : x ∉ Set.range (algebraMap ℚ (endAlg E)) := by
    rintro ⟨c, hc⟩
    have hmat_c := congrArg (fun u : TauCeti.Isogeny.Hom E.toAffine E.toAffine ↦
      LinearMap.toMatrix bT bT (u.torsionLinearMap q)) (rat_smul_tmul_eq_int_smul E hc)
    simp only [TauCeti.Isogeny.Hom.torsionLinearMap_zsmul, TauCeti.Isogeny.Hom.one_def,
      TauCeti.Isogeny.Hom.torsionLinearMap_id, map_zsmul, LinearMap.toMatrix_id, he_mat] at hmat_c
    have hnum_z : (c.num : ZMod q) = 0 := by
      simpa [M₀, zsmul_eq_mul] using (congr_fun₂ hmat_c 1 1).symm
    have hden_z : (c.den : ZMod q) = 0 := by
      simpa [M₀, zsmul_eq_mul, hnum_z] using congr_fun₂ hmat_c 0 0
    exact (Fact.out : q.Prime).not_dvd_one (c.reduced ▸ Nat.dvd_gcd
      (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hnum_z))
      ((ZMod.natCast_eq_zero_iff _ q).mp hden_z))
  have hx_quad : x * x - (t : ℚ) • x + (e.degree : ℚ) • (1 : endAlg E) = 0 := by
    have h0 := congrArg (Algebra.TensorProduct.includeRight :
      TauCeti.Isogeny.Hom E.toAffine E.toAffine →ₐ[ℤ] endAlg E) hsq
    simp only [map_sub, map_add, map_mul, map_zsmul, map_one,
      Algebra.TensorProduct.includeRight_apply, TensorProduct.tmul_zero] at h0
    rwa [← Int.cast_smul_eq_zsmul ℚ t x, natCast_zsmul,
      ← Nat.cast_smul_eq_nsmul ℚ e.degree (1 : endAlg E)] at h0
  let Bq := ℚ_[q] ⊗[ℚ] endAlg E
  set xq : Bq := (1 : ℚ_[q]) ⊗ₜ[ℚ] x
  have hxq_quad : xq * xq - (t : ℚ_[q]) • xq + (e.degree : ℚ_[q]) • (1 : Bq) = 0 := by
    have h0 := congrArg (Algebra.TensorProduct.includeRight : endAlg E →ₐ[ℚ] Bq) hx_quad
    simp only [map_sub, map_add, map_mul, map_smul, map_one,
      Algebra.TensorProduct.includeRight_apply, TensorProduct.tmul_zero] at h0
    exact h0
  let a : Bq := algebraMap ℚ_[q] Bq r - xq
  let b : Bq := algebraMap ℚ_[q] Bq (r - t) + xq
  have hab : a * b = 0 := by
    have hcomm : ∀ c : ℚ_[q], algebraMap ℚ_[q] Bq c * xq = xq * algebraMap ℚ_[q] Bq c :=
      fun c ↦ Algebra.commutes c xq
    have h1 : a * b = algebraMap ℚ_[q] Bq (r ^ 2 - (t : ℚ_[q]) * r) +
        (t : ℚ_[q]) • xq - xq * xq := by
      dsimp [a, b]
      rw [sub_mul, mul_add, mul_add, ← map_mul, hcomm r, map_sub,
        show r * (r - (t : ℚ_[q])) = r ^ 2 - (t : ℚ_[q]) * r by ring]
      calc algebraMap ℚ_[q] Bq (r ^ 2 - (t : ℚ_[q]) * r) + xq * algebraMap ℚ_[q] Bq r -
            (xq * (algebraMap ℚ_[q] Bq r - algebraMap ℚ_[q] Bq (t : ℚ_[q])) + xq * xq)
          = algebraMap ℚ_[q] Bq (r ^ 2 - (t : ℚ_[q]) * r) +
              (xq * algebraMap ℚ_[q] Bq r -
                xq * (algebraMap ℚ_[q] Bq r - algebraMap ℚ_[q] Bq (t : ℚ_[q]))) - xq * xq := by abel
        _ = algebraMap ℚ_[q] Bq (r ^ 2 - (t : ℚ_[q]) * r) + (t : ℚ_[q]) • xq - xq * xq := by
            rw [← mul_sub, sub_sub_cancel, ← hcomm t, Algebra.smul_def]
    have hr' : r ^ 2 - (t : ℚ_[q]) * r = -(e.degree : ℚ_[q]) := by linear_combination hr
    rw [h1, hr', map_neg, Algebra.algebraMap_eq_smul_one]
    calc -((e.degree : ℚ_[q]) • (1 : Bq)) + (t : ℚ_[q]) • xq - xq * xq
        = -(xq * xq - (t : ℚ_[q]) • xq + (e.degree : ℚ_[q]) • (1 : Bq)) := by abel
      _ = 0 := by rw [hxq_quad, neg_zero]
  let S : Submodule ℚ (endAlg E) := Submodule.span ℚ ({1} : Set (endAlg E))
  have hxS : x ∉ S := fun hxmem ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hxmem
    exact hx_not ⟨c, by rw [Algebra.algebraMap_eq_smul_one, hc]⟩
  let qx : endAlg E ⧸ S := Submodule.Quotient.mk x
  have hqx0 : qx ≠ 0 := fun h0 ↦ hxS ((Submodule.Quotient.mk_eq_zero S).mp h0)
  obtain ⟨g, hg⟩ : ∃ g : Module.Dual ℚ (endAlg E ⧸ S), g qx ≠ 0 := by
    by_contra h0; push Not at h0
    exact hqx0 ((Module.forall_dual_apply_eq_zero_iff ℚ qx).mp h0)
  let f : endAlg E →ₗ[ℚ] ℚ := (g qx)⁻¹ • (g.comp S.mkQ)
  have hf1 : f 1 = 0 := by
    have h1S : (1 : endAlg E) ∈ S := Submodule.subset_span (Set.mem_singleton 1)
    simp [f, (Submodule.mkQ_apply S 1), (Submodule.Quotient.mk_eq_zero S).mpr h1S]
  have hfx : f x = 1 := by
    simp only [f, LinearMap.smul_apply, LinearMap.comp_apply, Submodule.mkQ_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hg
  let proj : Bq →ₗ[ℚ] ℚ_[q] :=
    TensorProduct.lift (LinearMap.mk₂ ℚ (fun c y ↦ c * (f y : ℚ_[q]))
      (fun _ _ _ ↦ by rw [add_mul])
      (fun q c y ↦ by simp only [Algebra.smul_def, eq_ratCast]; ring)
      (fun _ _ _ ↦ by simp [mul_add])
      (fun q c y ↦ by
        rw [map_smul, smul_eq_mul, Rat.cast_mul]
        simp only [Algebra.smul_def, eq_ratCast]; ring))
  have ha0 : a ≠ 0 := fun h0 ↦ by
    have ha_tmul : a = r ⊗ₜ[ℚ] (1 : endAlg E) - (1 : ℚ_[q]) ⊗ₜ[ℚ] x := rfl
    have hp := congrArg proj (ha_tmul ▸ h0)
    dsimp only [proj] at hp
    rw [map_sub, map_zero, TensorProduct.lift.tmul, TensorProduct.lift.tmul,
      LinearMap.mk₂_apply, LinearMap.mk₂_apply, hf1, hfx, Rat.cast_zero, Rat.cast_one,
      mul_zero, mul_one, zero_sub, neg_eq_zero] at hp
    exact one_ne_zero hp
  have hb0 : b ≠ 0 := fun h0 ↦ by
    have hb_tmul : b = (r - t) ⊗ₜ[ℚ] (1 : endAlg E) + (1 : ℚ_[q]) ⊗ₜ[ℚ] x := rfl
    have hp := congrArg proj (hb_tmul ▸ h0)
    dsimp only [proj] at hp
    rw [map_add, map_zero, TensorProduct.lift.tmul, TensorProduct.lift.tmul,
      LinearMap.mk₂_apply, LinearMap.mk₂_apply, hf1, hfx, Rat.cast_zero, Rat.cast_one,
      mul_zero, mul_one, zero_add] at hp
    exact one_ne_zero hp
  have hidx_dvd : TauCeti.Algebra.index ℚ_[q] Bq ∣ 2 := by
    have hdeg_q : TauCeti.Algebra.deg ℚ_[q] Bq = 2 := by rw [TauCeti.Algebra.deg_baseChange, hdeg]
    exact hdeg_q ▸ TauCeti.Algebra.index_dvd_deg ℚ_[q] Bq
  have hidx_ne2 : TauCeti.Algebra.index ℚ_[q] Bq ≠ 2 := fun h2 ↦ by
    obtain ⟨n, hn, D, hDdiv, hDalg, hDcent, hDfin, -, ⟨eW⟩⟩ :=
      IsSimpleRing.exists_algEquiv_matrix_centralDivisionRing ℚ_[q] Bq
    let _ := hDdiv; let _ := hDalg; let _ := hDcent; let _ := hDfin
    have hdeg_eq := TauCeti.Algebra.deg_eq_mul_index_of_algEquiv_matrix eW
    rw [TauCeti.Algebra.deg_baseChange, hdeg, h2] at hdeg_eq
    have hn1 : n = 1 := by omega
    subst hn1
    have _ := noZeroDivisors_of_algEquiv_matrix_one eW
    rcases mul_eq_zero.mp hab with ha | hb <;> [exact ha0 ha; exact hb0 hb]
  have hidx1 : TauCeti.Algebra.index ℚ_[q] Bq = 1 := by
    rcases Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two _ hidx_dvd with h1 | h2
    · exact h1
    · exact absurd h2 hidx_ne2
  exact (TauCeti.Algebra.isSplittingField_baseChange_self_iff ℚ (endAlg E) ℚ_[q]).mp
    ((TauCeti.Algebra.isSplittingField_self_iff_index_eq_one ℚ_[q] Bq).mpr hidx1)

end PadicSplittingNe

/-! ### Section 5: `Type 0` transport, `IsQuaternionDefiniteAtPrime`, ramification at `p`,
  and ABHN -/

section RamificationAtPrimeAndABHN

/-- Regular representation subalgebra inside `End_ℚ(ℚ^n)` of a finite-dimensional `ℚ`-algebra,
living in `Type 0`. -/
def regularMatrixSubalgebra (B : Type v) [Ring B] [Algebra ℚ B] [FiniteDimensional ℚ B] :
    Subalgebra ℚ (Module.End ℚ (Fin (Module.finrank ℚ B) → ℚ)) :=
  let b := Module.finBasis ℚ B
  (((b.equivFun.conjAlgEquiv ℚ).toAlgHom).comp (Algebra.lmul ℚ B)).range

/-- Canonical `Type 0` model of a finite-dimensional `ℚ`-algebra `B : Type v`. -/
abbrev AlgebraTypeZero (B : Type v) [Ring B] [Algebra ℚ B] [FiniteDimensional ℚ B] : Type :=
  ↥(regularMatrixSubalgebra B)

/-- Canonical `ℚ`-algebra isomorphism `B ≃ₐ[ℚ] AlgebraTypeZero B`. -/
def algebraTypeZeroEquiv (B : Type v) [Ring B] [Algebra ℚ B] [FiniteDimensional ℚ B] :
    B ≃ₐ[ℚ] AlgebraTypeZero B :=
  let b := Module.finBasis ℚ B
  let ι : B →ₐ[ℚ] Module.End ℚ (Fin (Module.finrank ℚ B) → ℚ) :=
    ((b.equivFun.conjAlgEquiv ℚ).toAlgHom).comp (Algebra.lmul ℚ B)
  have hι : Function.Injective ι := by
    refine (b.equivFun.conjAlgEquiv ℚ).injective.comp fun a₁ a₂ h ↦ ?_
    simpa using LinearMap.congr_fun h (1 : B)
  AlgEquiv.ofInjective ι hι

/-- Regular representation subalgebra of `E.endAlg` in `Type 0`. -/
def endAlgZeroSubalgebra {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (E : WeierstrassCurve Ω)
    [E.IsElliptic] :
    Subalgebra ℚ (Module.End ℚ (Fin (Module.finrank ℚ (endAlg E)) → ℚ)) :=
  let _ := endAlg_finiteDimensional_of_isElliptic E
  regularMatrixSubalgebra (endAlg E)

/-- Canonical `Type 0` representative of `E.endAlg`. -/
abbrev endAlgZero {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (E : WeierstrassCurve Ω)
    [E.IsElliptic] : Type :=
  ↥(endAlgZeroSubalgebra E)

/-- Canonical `ℚ`-algebra isomorphism `E.endAlg ≃ₐ[ℚ] E.endAlgZero`. -/
def endAlgEquivEndAlgZero {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (E : WeierstrassCurve Ω)
    [E.IsElliptic] : endAlg E ≃ₐ[ℚ] endAlgZero E :=
  let _ := endAlg_finiteDimensional_of_isElliptic E
  algebraTypeZeroEquiv (endAlg E)

/-- A `ℚ`-algebra `B` is a **definite quaternion algebra ramified exclusively at `p` and `∞`**
if `B` is a finite-dimensional central simple `ℚ`-algebra of degree `2` that is not split over
`ℚ_[p]` or over `w.Completion` for any infinite place `w` of `ℚ`, and is split over `ℚ_[q]` for
every prime `q ≠ p`. -/
def IsQuaternionDefiniteAtPrime (p : ℕ) [Fact p.Prime] (B : Type v) [Ring B] [Algebra ℚ B] :
    Prop :=
  Algebra.IsCentral ℚ B ∧ IsSimpleRing B ∧ FiniteDimensional ℚ B ∧
    TauCeti.Algebra.deg ℚ B = 2 ∧
    ¬ TauCeti.Algebra.IsSplittingField ℚ B ℚ_[p] ∧
    (∀ w : NumberField.InfinitePlace ℚ, ¬ TauCeti.Algebra.IsSplittingField ℚ B w.Completion) ∧
    (∀ (q : ℕ) [Fact q.Prime], q ≠ p → TauCeti.Algebra.IsSplittingField ℚ B ℚ_[q])

/-- Unfolding lemma for `PaperLib.WeierstrassCurve.IsQuaternionDefiniteAtPrime`. -/
@[grind =]
theorem isQuaternionDefiniteAtPrime_iff (p : ℕ) [Fact p.Prime] (B : Type v) [Ring B]
    [Algebra ℚ B] :
    IsQuaternionDefiniteAtPrime p B ↔
      Algebra.IsCentral ℚ B ∧ IsSimpleRing B ∧ FiniteDimensional ℚ B ∧
        TauCeti.Algebra.deg ℚ B = 2 ∧
        ¬ TauCeti.Algebra.IsSplittingField ℚ B ℚ_[p] ∧
        (∀ w : NumberField.InfinitePlace ℚ, ¬ TauCeti.Algebra.IsSplittingField ℚ B w.Completion) ∧
        (∀ (q : ℕ) [Fact q.Prime], q ≠ p → TauCeti.Algebra.IsSplittingField ℚ B ℚ_[q]) :=
  (Iff.rfl)

namespace IsQuaternionDefiniteAtPrime

variable {p : ℕ} [Fact p.Prime] {B : Type v} [Ring B] [Algebra ℚ B]

/-- Every definite quaternion algebra over `ℚ` has `ℚ`-dimension `4`. -/
theorem finrank_eq_four (hB : IsQuaternionDefiniteAtPrime p B) : Module.finrank ℚ B = 4 := by
  obtain ⟨_, _, _, hdeg, -⟩ := (isQuaternionDefiniteAtPrime_iff p B).mp hB
  rw [← TauCeti.Algebra.deg_sq ℚ B, hdeg]; norm_num

/-- Every definite quaternion algebra ramified at `p` has Schur index `2`. -/
theorem index_eq_two (hB : IsQuaternionDefiniteAtPrime p B) :
    have := ((isQuaternionDefiniteAtPrime_iff p B).mp hB).1
    have := ((isQuaternionDefiniteAtPrime_iff p B).mp hB).2.1
    have := ((isQuaternionDefiniteAtPrime_iff p B).mp hB).2.2.1
    TauCeti.Algebra.index ℚ B = 2 := by
  obtain ⟨_, _, _, hdeg, hnp, -⟩ := (isQuaternionDefiniteAtPrime_iff p B).mp hB
  have hdvd : TauCeti.Algebra.index ℚ B ∣ 2 := hdeg ▸ TauCeti.Algebra.index_dvd_deg ℚ B
  rcases Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two _ hdvd with h1 | h2
  · have hsp := (TauCeti.Algebra.isSplittingField_self_iff_index_eq_one ℚ B).mpr h1
    exact (hnp (hsp.of_isScalarTower ℚ B ℚ ℚ_[p])).elim
  · exact h2

/-- A definite quaternion algebra ramified at `∞` is not split over `ℝ`. -/
theorem not_isSplittingField_real (hB : IsQuaternionDefiniteAtPrime p B) :
    ¬ TauCeti.Algebra.IsSplittingField ℚ B ℝ := fun hR ↦ by
  obtain ⟨_, _, _, _, _, hninf, -⟩ := (isQuaternionDefiniteAtPrime_iff p B).mp hB
  let eC : Rat.infinitePlace.Completion ≃ₐ[ℚ] ℝ := AlgEquiv.ofRingEquiv
    (f := NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace)
    (fun q ↦ by simp)
  exact hninf Rat.infinitePlace ((isSplittingField_congr_field eC).mpr hR)

/-- Transport of `IsQuaternionDefiniteAtPrime` along a `ℚ`-algebra isomorphism. -/
theorem congr {B' : Type*} [Ring B'] [Algebra ℚ B'] (hB : IsQuaternionDefiniteAtPrime p B)
    (e : B ≃ₐ[ℚ] B') : IsQuaternionDefiniteAtPrime p B' := by
  obtain ⟨hC, hS, hF, hdeg, hnp, hninf, hsplit⟩ := (isQuaternionDefiniteAtPrime_iff p B).mp hB
  refine ⟨Algebra.IsCentral.of_algEquiv' ℚ e, IsSimpleRing.of_ringEquiv e.toRingEquiv hS,
    Module.Finite.equiv e.toLinearEquiv, (TauCeti.Algebra.deg_eq_of_algEquiv e).symm.trans hdeg,
    fun h ↦ hnp ((TauCeti.Algebra.isSplittingField_congr ℚ B ℚ_[p] e).mpr h),
    fun w h ↦ hninf w ((TauCeti.Algebra.isSplittingField_congr ℚ B w.Completion e).mpr h),
    fun q _ hqp ↦ (TauCeti.Algebra.isSplittingField_congr ℚ B ℚ_[q] e).mp (hsplit q hqp)⟩

end IsQuaternionDefiniteAtPrime

private lemma noZeroDivisors_of_isQuaternionDefiniteAtPrime {p : ℕ} [Fact p.Prime] {B : Type*}
    [Ring B] [Algebra ℚ B] (hB : IsQuaternionDefiniteAtPrime p B) : NoZeroDivisors B := by
  obtain ⟨_, _, _, hdeg, hnp, -⟩ := (isQuaternionDefiniteAtPrime_iff p B).mp hB
  obtain ⟨n, hn, D, hDdiv, hDalg, hDcent, hDfin, -, ⟨eW⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_centralDivisionRing ℚ B
  let _ := hDdiv; let _ := hDalg; let _ := hDcent; let _ := hDfin
  have hidx := hB.index_eq_two
  have hdeg_eq := TauCeti.Algebra.deg_eq_mul_index_of_algEquiv_matrix eW
  rw [hdeg, hidx] at hdeg_eq
  have hn1 : n = 1 := by omega
  subst hn1
  exact noZeroDivisors_of_algEquiv_matrix_one eW

private def ratAdicCompletionAlgEquivPadic
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    [Fact (Nat.Prime (Rat.HeightOneSpectrum.natGenerator v))] :
    v.adicCompletion ℚ ≃ₐ[ℚ] ℚ_[Rat.HeightOneSpectrum.natGenerator v] :=
  have : Fact (Nat.Prime ↑(Rat.HeightOneSpectrum.primesEquiv v)) :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  let iA := IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ (S := ℚ) v
  let e := Rat.HeightOneSpectrum.adicCompletion.padicEquiv v
  let eA : @AlgEquiv ℚ (v.adicCompletion ℚ)
      ℚ_[↑(Rat.HeightOneSpectrum.primesEquiv v)] _ _ _ iA _ :=
    @ContinuousAlgEquiv.toAlgEquiv ℚ _ _ _ _ _ _ _ iA _ e
  let f : v.adicCompletion ℚ ≃+* ℚ_[Rat.HeightOneSpectrum.natGenerator v] :=
    @AlgEquiv.toRingEquiv ℚ (v.adicCompletion ℚ)
      ℚ_[↑(Rat.HeightOneSpectrum.primesEquiv v)] _ _ _ iA _ eA
  @AlgEquiv.ofRingEquiv ℚ (v.adicCompletion ℚ) ℚ_[Rat.HeightOneSpectrum.natGenerator v]
    _ _ _ DivisionRing.toRatAlgebra _ (f := f) (fun q ↦ by
      have h1 : @algebraMap ℚ (v.adicCompletion ℚ) _ _ DivisionRing.toRatAlgebra q =
          (q : v.adicCompletion ℚ) := eq_ratCast _ q
      have h2 : algebraMap ℚ ℚ_[Rat.HeightOneSpectrum.natGenerator v] q =
          (q : ℚ_[Rat.HeightOneSpectrum.natGenerator v]) := eq_ratCast _ q
      rw [h1, h2, map_ratCast])

private lemma infiniteInvAt_eq_half_of_not_isSplittingField (B : Type) [Ring B] [Algebra ℚ B]
    [Algebra.IsCentral ℚ B] [IsSimpleRing B] [FiniteDimensional ℚ B]
    (w : NumberField.InfinitePlace ℚ)
    (hw : ¬ TauCeti.Algebra.IsSplittingField ℚ B w.Completion) :
    TauCeti.ClassFieldTheory.infiniteInvAt ℚ w (TauCeti.ClassFieldTheory.brauerGroupEquivBr ℚ
      (Additive.ofMul (TauCeti.BrauerGroup.mk (TauCeti.CSA.of ℚ B)))) =
      ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
  classical
  have hnw : TauCeti.BrauerGroup.baseChange ℚ w.Completion
      (TauCeti.BrauerGroup.mk (TauCeti.CSA.of ℚ B)) ≠ 1 := fun h1 ↦
    hw ((TauCeti.BrauerGroup.mk_mem_ker_baseChange_iff_isSplittingField ℚ w.Completion).mp h1)
  have hy0 : TauCeti.ClassFieldTheory.brauerGroupEquivBr w.Completion
      (Additive.ofMul (TauCeti.BrauerGroup.baseChange ℚ w.Completion
        (TauCeti.BrauerGroup.mk (TauCeti.CSA.of ℚ B)))) ≠ 0 := fun h0 ↦
    hnw (Additive.ofMul.injective ((TauCeti.ClassFieldTheory.brauerGroupEquivBr
      w.Completion).map_eq_zero_iff.mp h0))
  rw [TauCeti.ClassFieldTheory.infiniteInvAt_apply,
    ← TauCeti.ClassFieldTheory.brauerGroupEquivBr_baseChange,
    TauCeti.ClassFieldTheory.infiniteInvMap_apply_eq_ite,
    ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hy0]

private lemma isSplittingField_congr_algebra {K A L : Type*} [Field K] [Ring A] [Algebra K A]
    [Field L] (inst₁ inst₂ : Algebra K L)
    (hcompat : ∀ c : K, @algebraMap K L _ _ inst₁ c = @algebraMap K L _ _ inst₂ c)
    (h : @TauCeti.Algebra.IsSplittingField K A L _ _ _ _ inst₂) :
    @TauCeti.Algebra.IsSplittingField K A L _ _ _ _ inst₁ := by
  let eId : @AlgEquiv K L L _ _ _ inst₁ inst₂ :=
    @AlgEquiv.ofRingEquiv K L L _ _ _ inst₁ inst₂ (RingEquiv.refl L) hcompat
  exact @isSplittingField_of_algEquiv_field K A L L _ _ _ _ inst₁ _ inst₂ eId h

private lemma finiteInvAt_eq_zero_of_isSplittingField (B : Type) [Ring B] [Algebra ℚ B]
    [Algebra.IsCentral ℚ B] [IsSimpleRing B] [FiniteDimensional ℚ B]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (hv : TauCeti.Algebra.IsSplittingField ℚ B (v.adicCompletion ℚ)) :
    TauCeti.ClassFieldTheory.finiteInvAt ℚ v (TauCeti.ClassFieldTheory.brauerGroupEquivBr ℚ
      (Additive.ofMul (TauCeti.BrauerGroup.mk (TauCeti.CSA.of ℚ B)))) = 0 := by
  let iA := IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ (S := ℚ) v
  have hv' : @TauCeti.Algebra.IsSplittingField ℚ B (v.adicCompletion ℚ) _ _ _ _ iA :=
    isSplittingField_congr_algebra iA DivisionRing.toRatAlgebra (fun q ↦ by
      have h1 : @algebraMap ℚ (v.adicCompletion ℚ) _ _ iA q = (q : v.adicCompletion ℚ) :=
        eq_ratCast (@algebraMap ℚ (v.adicCompletion ℚ) _ _ iA) q
      have h2 : @algebraMap ℚ (v.adicCompletion ℚ) _ _ DivisionRing.toRatAlgebra q =
          (q : v.adicCompletion ℚ) :=
        eq_ratCast (@algebraMap ℚ (v.adicCompletion ℚ) _ _ DivisionRing.toRatAlgebra) q
      exact h1.trans h2.symm) hv
  rw [TauCeti.ClassFieldTheory.finiteInvAt_eq_zero_iff,
    ← TauCeti.ClassFieldTheory.brauerGroupEquivBr_baseChange,
    MonoidHom.mem_ker.mp ((@TauCeti.BrauerGroup.mk_mem_ker_baseChange_iff_isSplittingField
      ℚ _ (v.adicCompletion ℚ) _ iA B _ _ _ _ _).mpr hv'),
    ofMul_one, map_zero]

private lemma finiteInvAt_and_infiniteInvAt_of_isQuaternionDefiniteAtPrime (p : ℕ) [Fact p.Prime]
    (B : Type) [Ring B] [Algebra ℚ B] (hB : IsQuaternionDefiniteAtPrime p B) :
    let _ := ((isQuaternionDefiniteAtPrime_iff p B).mp hB).1
    let _ := ((isQuaternionDefiniteAtPrime_iff p B).mp hB).2.1
    let _ := ((isQuaternionDefiniteAtPrime_iff p B).mp hB).2.2.1
    let y := TauCeti.ClassFieldTheory.brauerGroupEquivBr ℚ
      (Additive.ofMul (TauCeti.BrauerGroup.mk (TauCeti.CSA.of ℚ B)))
    (∀ w : NumberField.InfinitePlace ℚ,
      TauCeti.ClassFieldTheory.infiniteInvAt ℚ w y = ((1 / 2 : ℚ) : AddCircle (1 : ℚ))) ∧
    (∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ),
      Rat.HeightOneSpectrum.natGenerator v ≠ p →
      TauCeti.ClassFieldTheory.finiteInvAt ℚ v y = 0) ∧
    (∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ),
      Rat.HeightOneSpectrum.natGenerator v = p →
      TauCeti.ClassFieldTheory.finiteInvAt ℚ v y = ((1 / 2 : ℚ) : AddCircle (1 : ℚ))) := by
  classical
  obtain ⟨_, _, _, _, _, hninf, hsplit⟩ := (isQuaternionDefiniteAtPrime_iff p B).mp hB
  let y := TauCeti.ClassFieldTheory.brauerGroupEquivBr ℚ
    (Additive.ofMul (TauCeti.BrauerGroup.mk (TauCeti.CSA.of ℚ B)))
  have hinf : ∀ w, TauCeti.ClassFieldTheory.infiniteInvAt ℚ w y =
      ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) :=
    fun w ↦ infiniteInvAt_eq_half_of_not_isSplittingField B w (hninf w)
  have hfin_ne : ∀ v, Rat.HeightOneSpectrum.natGenerator v ≠ p →
      TauCeti.ClassFieldTheory.finiteInvAt ℚ v y = 0 := fun v hv ↦ by
    have : Fact (Rat.HeightOneSpectrum.natGenerator v).Prime :=
      ⟨Rat.HeightOneSpectrum.prime_natGenerator v⟩
    exact finiteInvAt_eq_zero_of_isSplittingField B v
      ((isSplittingField_congr_field (ratAdicCompletionAlgEquivPadic v)).mpr
        (hsplit (Rat.HeightOneSpectrum.natGenerator v) hv))
  refine ⟨hinf, hfin_ne, fun v hv ↦ ?_⟩
  let S := insert v (TauCeti.ClassFieldTheory.brauerSupport ℚ y)
  have hsum := TauCeti.ClassFieldTheory.sumLocalInv_brLocalization_eq_zero ℚ y
  rw [TauCeti.ClassFieldTheory.sumLocalInv_brLocalization ℚ y (Finset.subset_insert v _)] at hsum
  have hfinS : ∑ u ∈ S, TauCeti.ClassFieldTheory.finiteInvAt ℚ u y =
      TauCeti.ClassFieldTheory.finiteInvAt ℚ v y :=
    Finset.sum_eq_single v (fun u _ huv ↦ hfin_ne u fun hup ↦ huv <|
      Rat.HeightOneSpectrum.absNorm_asIdeal_injective (by
        dsimp only; rw [Rat.HeightOneSpectrum.absNorm_asIdeal,
          Rat.HeightOneSpectrum.absNorm_asIdeal, hup, hv]))
      (fun hvS ↦ absurd (Finset.mem_insert_self v _) hvS)
  have hinfS : ∑ w : NumberField.InfinitePlace ℚ, TauCeti.ClassFieldTheory.infiniteInvAt ℚ w y =
      ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
    rw [Fintype.sum_subsingleton _ Rat.infinitePlace, hinf]
  rw [hfinS, hinfS, add_eq_zero_iff_eq_neg] at hsum
  rw [hsum, neg_eq_iff_add_eq_zero, ← QuotientAddGroup.mk_add,
    show (1 / 2 : ℚ) + (1 / 2 : ℚ) = (1 : ℚ) by norm_num]
  exact AddCircle.coe_period (1 : ℚ)

/-- For a supersingular elliptic curve `E / Ω` in characteristic `p`, `ℚ_[p]` does not split
`E.endAlg`. -/
theorem not_isSplittingField_padic_endAlg_self {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {p : ℕ} [Fact p.Prime] [CharP Ω p] (E : WeierstrassCurve Ω) [E.IsElliptic]
    (hE : E.IsSupersingular p) :
    ¬ TauCeti.Algebra.IsSplittingField ℚ (endAlg E) ℚ_[p] := fun hsplit_p ↦ by
  classical
  let e0 := endAlgEquivEndAlgZero E; let B0 := endAlgZero E
  have _ := endAlg_isCentral_of_isSupersingular E hE
  have _ := endAlg_isSimpleRing_of_isSupersingular E hE
  have _ := endAlg_finiteDimensional_of_isElliptic E
  have _ : Algebra.IsCentral ℚ B0 := Algebra.IsCentral.of_algEquiv' ℚ e0
  have _ : IsSimpleRing B0 := IsSimpleRing.of_ringEquiv e0.toRingEquiv inferInstance
  have _ : FiniteDimensional ℚ B0 := Module.Finite.equiv e0.toLinearEquiv
  let y := TauCeti.ClassFieldTheory.brauerGroupEquivBr ℚ
    (Additive.ofMul (TauCeti.BrauerGroup.mk (TauCeti.CSA.of ℚ B0)))
  obtain ⟨vp, hvp⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq (Fact.out : p.Prime)
  have hvp_gen : Rat.HeightOneSpectrum.natGenerator vp = p :=
    (Rat.HeightOneSpectrum.absNorm_asIdeal vp).symm.trans hvp
  have hinf : ∀ w, TauCeti.ClassFieldTheory.infiniteInvAt ℚ w y =
      ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := fun w ↦
    infiniteInvAt_eq_half_of_not_isSplittingField B0 w fun hsp ↦
      not_isSplittingField_infinitePlace_endAlg_of_isSupersingular E hE w
        ((TauCeti.Algebra.isSplittingField_congr ℚ (endAlg E) w.Completion e0).mpr hsp)
  have hfin_ne : ∀ v, v ≠ vp → TauCeti.ClassFieldTheory.finiteInvAt ℚ v y = 0 := fun v hvvp ↦ by
    have : Fact (Rat.HeightOneSpectrum.natGenerator v).Prime :=
      ⟨Rat.HeightOneSpectrum.prime_natGenerator v⟩
    have hqp : Rat.HeightOneSpectrum.natGenerator v ≠ p := fun heq ↦ hvvp <|
      Rat.HeightOneSpectrum.absNorm_asIdeal_injective (by
        dsimp only; rw [Rat.HeightOneSpectrum.absNorm_asIdeal,
          Rat.HeightOneSpectrum.absNorm_asIdeal, heq, hvp_gen])
    exact finiteInvAt_eq_zero_of_isSplittingField B0 v
      ((TauCeti.Algebra.isSplittingField_congr ℚ (endAlg E) (v.adicCompletion ℚ) e0).mp
        ((isSplittingField_congr_field (ratAdicCompletionAlgEquivPadic v)).mpr
          (isSplittingField_padic_endAlg_of_ne E hE (Rat.HeightOneSpectrum.natGenerator v) hqp)))
  have hsp_vp : TauCeti.Algebra.IsSplittingField ℚ B0 (vp.adicCompletion ℚ) := by
    have : Fact (Rat.HeightOneSpectrum.natGenerator vp).Prime :=
      ⟨Rat.HeightOneSpectrum.prime_natGenerator vp⟩
    have hgen : ∀ (q : ℕ) [Fact q.Prime], q = p →
        TauCeti.Algebra.IsSplittingField ℚ (endAlg E) ℚ_[q] := fun q _ hq ↦ by
      subst hq; convert hsplit_p
    exact (TauCeti.Algebra.isSplittingField_congr ℚ (endAlg E) (vp.adicCompletion ℚ) e0).mp
      ((isSplittingField_congr_field (ratAdicCompletionAlgEquivPadic vp)).mpr
        (hgen (Rat.HeightOneSpectrum.natGenerator vp) hvp_gen))
  have hfin_vp : TauCeti.ClassFieldTheory.finiteInvAt ℚ vp y = 0 :=
    finiteInvAt_eq_zero_of_isSplittingField B0 vp hsp_vp
  let S := TauCeti.ClassFieldTheory.brauerSupport ℚ y
  have hsum := TauCeti.ClassFieldTheory.sumLocalInv_brLocalization_eq_zero ℚ y
  rw [TauCeti.ClassFieldTheory.sumLocalInv_brLocalization ℚ y (Finset.Subset.refl S)] at hsum
  have hfinS0 : ∑ v ∈ S, TauCeti.ClassFieldTheory.finiteInvAt ℚ v y = 0 :=
    Finset.sum_eq_zero fun v _ ↦ by
      by_cases h : v = vp
      · subst h; exact hfin_vp
      · exact hfin_ne v h
  have hinfS : ∑ w : NumberField.InfinitePlace ℚ, TauCeti.ClassFieldTheory.infiniteInvAt ℚ w y =
      ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
    rw [Fintype.sum_subsingleton _ Rat.infinitePlace, hinf]
  rw [hfinS0, zero_add, hinfS] at hsum
  have hord2 : addOrderOf ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) = 2 := by
    simpa using AddCircle.addOrderOf_period_div_of_ne_zero (1 : ℚ) (n := 2) two_pos
  rw [hsum, addOrderOf_zero] at hord2; omega

/-- For a supersingular elliptic curve `E / Ω` in characteristic `p`, `E.endAlg` is a definite
quaternion algebra over `ℚ` ramified exclusively at `p` and `∞`. -/
theorem isQuaternionDefiniteAtPrime_endAlg_of_isSupersingular {Ω : Type u} [Field Ω]
    [IsAlgClosed Ω] {p : ℕ} [Fact p.Prime] [CharP Ω p]
    (E : WeierstrassCurve Ω) [E.IsElliptic] (hE : E.IsSupersingular p) :
    IsQuaternionDefiniteAtPrime p (endAlg E) :=
  ⟨endAlg_isCentral_of_isSupersingular E hE, endAlg_isSimpleRing_of_isSupersingular E hE,
   endAlg_finiteDimensional_of_isElliptic E, endAlg_deg_eq_two_of_isSupersingular E hE,
   not_isSplittingField_padic_endAlg_self E hE,
   not_isSplittingField_infinitePlace_endAlg_of_isSupersingular E hE,
   fun q _ hqp ↦ isSplittingField_padic_endAlg_of_ne E hE q hqp⟩

/-- **Albert–Brauer–Hasse–Noether uniqueness across arbitrary universes**: any two definite
quaternion algebras over `ℚ` ramified exclusively at `p` and `∞` are isomorphic as
`ℚ`-algebras. -/
theorem exists_algEquiv_of_isQuaternionDefiniteAtPrime {p : ℕ} [Fact p.Prime]
    (B₁ : Type u) [Ring B₁] [Algebra ℚ B₁] (hB₁ : IsQuaternionDefiniteAtPrime p B₁)
    (B₂ : Type v) [Ring B₂] [Algebra ℚ B₂] (hB₂ : IsQuaternionDefiniteAtPrime p B₂) :
    Nonempty (B₁ ≃ₐ[ℚ] B₂) := by
  obtain ⟨_, _, hF₁, -⟩ := (isQuaternionDefiniteAtPrime_iff p B₁).mp hB₁
  obtain ⟨_, _, hF₂, -⟩ := (isQuaternionDefiniteAtPrime_iff p B₂).mp hB₂
  let e₁ := algebraTypeZeroEquiv B₁; let e₂ := algebraTypeZeroEquiv B₂
  let B₁₀ := AlgebraTypeZero B₁; let B₂₀ := AlgebraTypeZero B₂
  have hB₁₀ := hB₁.congr e₁; have hB₂₀ := hB₂.congr e₂
  obtain ⟨hC₁, hS₁, hF₁₀, -⟩ := (isQuaternionDefiniteAtPrime_iff p B₁₀).mp hB₁₀
  obtain ⟨hC₂, hS₂, hF₂₀, -⟩ := (isQuaternionDefiniteAtPrime_iff p B₂₀).mp hB₂₀
  let _ := hC₁; let _ := hS₁; let _ := hF₁₀; let _ := hC₂; let _ := hS₂; let _ := hF₂₀
  have _ := noZeroDivisors_of_isQuaternionDefiniteAtPrime hB₁₀
  have _ := noZeroDivisors_of_isQuaternionDefiniteAtPrime hB₂₀
  have _ : IsDomain B₁₀ := NoZeroDivisors.to_isDomain B₁₀
  have _ : IsDomain B₂₀ := NoZeroDivisors.to_isDomain B₂₀
  let _ : DivisionRing B₁₀ := divisionRingOfFiniteDimensional ℚ B₁₀
  let _ : DivisionRing B₂₀ := divisionRingOfFiniteDimensional ℚ B₂₀
  obtain ⟨h1_inf, h1_ne, h1_eq⟩ := finiteInvAt_and_infiniteInvAt_of_isQuaternionDefiniteAtPrime
    p B₁₀ hB₁₀
  obtain ⟨h2_inf, h2_ne, h2_eq⟩ := finiteInvAt_and_infiniteInvAt_of_isQuaternionDefiniteAtPrime
    p B₂₀ hB₂₀
  have hmk : TauCeti.BrauerGroup.mk (TauCeti.CSA.of ℚ B₁₀) =
      TauCeti.BrauerGroup.mk (TauCeti.CSA.of ℚ B₂₀) := by
    apply Additive.ofMul.injective
    apply (TauCeti.ClassFieldTheory.brauerGroupEquivBr ℚ).injective
    apply TauCeti.ClassFieldTheory.brLocalization_injective ℚ
    refine Prod.ext (DFinsupp.ext fun v ↦ ?_) (funext fun w ↦ ?_)
    · rw [TauCeti.ClassFieldTheory.brLocalization_fst_apply,
        TauCeti.ClassFieldTheory.brLocalization_fst_apply]
      apply (TauCeti.ClassFieldTheory.invMap (v.adicCompletion ℚ)).injective
      rw [← TauCeti.ClassFieldTheory.finiteInvAt_apply,
        ← TauCeti.ClassFieldTheory.finiteInvAt_apply]
      by_cases hv : Rat.HeightOneSpectrum.natGenerator v = p
      · exact (h1_eq v hv).trans (h2_eq v hv).symm
      · exact (h1_ne v hv).trans (h2_ne v hv).symm
    · rw [TauCeti.ClassFieldTheory.brLocalization_snd_apply,
        TauCeti.ClassFieldTheory.brLocalization_snd_apply]
      apply TauCeti.ClassFieldTheory.infiniteInvMap_injective w
      rw [← TauCeti.ClassFieldTheory.infiniteInvAt_apply,
        ← TauCeti.ClassFieldTheory.infiniteInvAt_apply]
      exact (h1_inf w).trans (h2_inf w).symm
  obtain ⟨e₀⟩ := TauCeti.BrauerGroup.nonempty_algEquiv_of_mk_eq_mk hmk
  exact ⟨e₁.trans (e₀.trans e₂.symm)⟩

end RamificationAtPrimeAndABHN

end

end PaperLib.WeierstrassCurve

end
