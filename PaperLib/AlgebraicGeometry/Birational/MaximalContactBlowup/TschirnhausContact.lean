module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.RingTheory.Ideal.Span
public import TauCeti.RingTheory.MvPolynomial.OrderAt

import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tschirnhaus Maximal Contact, Coefficient Ideals, and Characteristic-`p` Obstructions

This module develops characteristic-zero Tschirnhaus maximal-contact hypersurfaces, weighted
coefficient marked ideals of multiplicity `b!`, and positive-characteristic derivative obstructions
following Bierstone–Milman (*Invent. Math.* 128, 1997, §4), Włodarczyk (*J. Amer. Math. Soc.* 18,
2005, §3.5), Kollár (*Lectures on Resolution of Singularities*, Princeton Univ. Press, 2007,
Ch. 3, §§3.53–3.61 and §3.75), and Narasimhan (*Duke Math. J.* 50, 1983).

## Main declarations

* `AlgebraicGeometry.MaximalContactBlowup.TschirnhausContact.IsWeierstrassOfOrder`,
  `AlgebraicGeometry.MaximalContactBlowup.TschirnhausContact.IsDepressedWeierstrass`,
  `AlgebraicGeometry.MaximalContactBlowup.TschirnhausContact.iterDerivZ`,
  `AlgebraicGeometry.MaximalContactBlowup.TschirnhausContact.tschirnhausShift`,
  `AlgebraicGeometry.MaximalContactBlowup.TschirnhausContact.tschirnhausCoord`,
  `AlgebraicGeometry.MaximalContactBlowup.TschirnhausContact.tschirnhausAlgEquiv`,
  `AlgebraicGeometry.MaximalContactBlowup.TschirnhausContact.tschirnhausCentered`,
  `AlgebraicGeometry.MaximalContactBlowup.TschirnhausContact.iterDerivZ_sub_one_of_monic`:
  Weierstrass polynomials, exact `(b - 1)`-th transverse derivatives, and Tschirnhaus centering.
* `AlgebraicGeometry.MaximalContactBlowup.TschirnhausContact.ratZeroLocus`,
  `AlgebraicGeometry.MaximalContactBlowup.TschirnhausContact.ratSingLocus`,
  `AlgebraicGeometry.MaximalContactBlowup.TschirnhausContact.MarkedPolyIdeal`,
  `AlgebraicGeometry.MaximalContactBlowup.TschirnhausContact.zDerivIdeal`,
  `AlgebraicGeometry.MaximalContactBlowup.TschirnhausContact.MaximalContactHypersurface`,
  `AlgebraicGeometry.MaximalContactBlowup.TschirnhausContact.tschirnhausMaximalContact`:
  transverse derivative ideals, maximal-contact hypersurfaces, singular-locus containment, and
  characteristic-zero existence.
* `AlgebraicGeometry.MaximalContactBlowup.TschirnhausContact.coeffWeight`,
  `AlgebraicGeometry.MaximalContactBlowup.TschirnhausContact.coeffIdeal`,
  `AlgebraicGeometry.MaximalContactBlowup.TschirnhausContact.coeffMarkedIdeal`,
  `AlgebraicGeometry.MaximalContactBlowup.TschirnhausContact.depressedWeierstrass_orderAt_ge_iff`,
  `AlgebraicGeometry.MaximalContactBlowup.TschirnhausContact.singLocusEquivSubZeroProd`,
  `AlgebraicGeometry.MaximalContactBlowup.TschirnhausContact.singLocusEquivCoeffSingLocus`,
  `AlgebraicGeometry.MaximalContactBlowup.TschirnhausContact.weierstrassSingLocusEquiv`:
  `b!`-weighted coefficient ideals and exact singular-locus dimension reduction.
* `AlgebraicGeometry.MaximalContactBlowup.TschirnhausContact.cuspMaximalContact`,
  `AlgebraicGeometry.MaximalContactBlowup.TschirnhausContact.cubicMaximalContact`,
  `AlgebraicGeometry.MaximalContactBlowup.TschirnhausContact.diagCharTwoMv`:
  concrete `ℚ`-surface witnesses and characteristic-`2` derivative obstructions.
-/

@[expose] public section
noncomputable section

universe u v
open scoped Polynomial

namespace AlgebraicGeometry.MaximalContactBlowup.TschirnhausContact

/-! ### 1. Weierstrass Marked Elements & Tschirnhaus Centering -/

section WeierstrassAndTschirnhaus
variable {σ : Type u} {K : Type v}

/-- `f ∈ (K[y])[z]` is a *Weierstrass polynomial of order `b`* (`0 < b`, `Monic`, `deg = b`). -/
def IsWeierstrassOfOrder [CommRing K] (b : ℕ) (f : Polynomial (MvPolynomial σ K)) : Prop :=
  0 < b ∧ f.Monic ∧ f.natDegree = b

/-- Characterization of `IsWeierstrassOfOrder`. -/
@[simp] theorem isWeierstrassOfOrder_iff [CommRing K] {b : ℕ} {f : Polynomial (MvPolynomial σ K)} :
    IsWeierstrassOfOrder b f ↔ 0 < b ∧ f.Monic ∧ f.natDegree = b := Iff.rfl

/-- `f ∈ (K[y])[z]` is *depressed Weierstrass of order `b`* if `f.coeff (b - 1) = 0`. -/
def IsDepressedWeierstrass [CommRing K] (b : ℕ) (f : Polynomial (MvPolynomial σ K)) : Prop :=
  IsWeierstrassOfOrder b f ∧ f.coeff (b - 1) = 0

/-- Characterization of `IsDepressedWeierstrass`. -/
@[simp] theorem isDepressedWeierstrass_iff [CommRing K] {b : ℕ}
    {f : Polynomial (MvPolynomial σ K)} :
    IsDepressedWeierstrass b f ↔ IsWeierstrassOfOrder b f ∧ f.coeff (b - 1) = 0 := Iff.rfl

/-- The `k`-th iterated formal `z`-derivative `∂_z^[k] f` on `(MvPolynomial σ K)[X]`. -/
def iterDerivZ [CommRing K] (k : ℕ) (f : Polynomial (MvPolynomial σ K)) :
    Polynomial (MvPolynomial σ K) := Polynomial.derivative^[k] f

/-- Unfolding `iterDerivZ k f` to `Polynomial.derivative^[k] f`. -/
@[simp] theorem iterDerivZ_apply [CommRing K] (k : ℕ) (f : Polynomial (MvPolynomial σ K)) :
    iterDerivZ k f = Polynomial.derivative^[k] f := rfl

/-- Exact `(b - 1)`-th Hasse derivative of a monic degree-`b` polynomial (`b ≥ 1`). -/
theorem hasseDeriv_sub_one_of_monic [CommRing K] {f : Polynomial (MvPolynomial σ K)} {b : ℕ}
    (hf : f.Monic) (hd : f.natDegree = b) (hb : 0 < b) :
    Polynomial.hasseDeriv (b - 1) f =
      Polynomial.C (b : MvPolynomial σ K) * Polynomial.X + Polynomial.C (f.coeff (b - 1)) := by
  refine (fun h ↦ AddMonoidAlgebra.ext (DFunLike.ext _ _ h)) fun n ↦ ?_
  rw [Polynomial.hasseDeriv_coeff]
  rcases n with _ | _ | k
  · simp
  · have h1 : 1 + (b - 1) = b := by omega
    have hchoose : b.choose (b - 1) = b := by
      have hsub : b - (b - 1) = 1 := by omega
      rw [← Nat.choose_symm (Nat.sub_le b 1), hsub, Nat.choose_one_right]
    have hlead : f.coeff b = 1 := by
      rw [← hd]
      exact hf.leadingCoeff
    rw [h1, hchoose, hlead]
    simp
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

/-- Exact `(b - 1)`-th `z`-derivative `∂_z^[b - 1] f = b! * z + (b - 1)! * a_{b - 1}(y)`. -/
theorem iterDerivZ_sub_one_of_monic [CommRing K] {f : Polynomial (MvPolynomial σ K)} {b : ℕ}
    (hf : f.Monic) (hd : f.natDegree = b) (hb : 0 < b) :
    Polynomial.derivative^[b - 1] f =
      Polynomial.C (b.factorial : MvPolynomial σ K) * Polynomial.X +
        Polynomial.C (((b - 1).factorial : MvPolynomial σ K) * f.coeff (b - 1)) := by
  rw [← Polynomial.factorial_smul_hasseDeriv]
  change (b - 1).factorial • Polynomial.hasseDeriv (b - 1) f = _
  rw [hasseDeriv_sub_one_of_monic hf hd hb, smul_add]
  have hfac : (b - 1).factorial * b = b.factorial :=
    mul_comm (b - 1).factorial b ▸ Nat.mul_factorial_pred hb.ne'
  rw [← smul_mul_assoc, Polynomial.smul_C, Polynomial.smul_C, nsmul_eq_mul, nsmul_eq_mul,
    ← Nat.cast_mul, hfac]

/-- `iterDerivZ (b - 1) f` formula for a Weierstrass polynomial of order `b`. -/
theorem iterDerivZ_sub_one_eq [CommRing K] {f : Polynomial (MvPolynomial σ K)} {b : ℕ}
    (hw : IsWeierstrassOfOrder b f) :
    iterDerivZ (b - 1) f =
      Polynomial.C (b.factorial : MvPolynomial σ K) * Polynomial.X +
        Polynomial.C (((b - 1).factorial : MvPolynomial σ K) * f.coeff (b - 1)) :=
  iterDerivZ_sub_one_of_monic hw.2.1 hw.2.2 hw.1

/-- The Tschirnhaus shift `(deg f)⁻¹ • a_{deg f - 1}(y) ∈ K[y]` of `f ∈ (K[y])[z]`. -/
def tschirnhausShift [Field K] (f : Polynomial (MvPolynomial σ K)) : MvPolynomial σ K :=
  (f.natDegree : K)⁻¹ • f.coeff (f.natDegree - 1)

/-- The normalized Tschirnhaus maximal-contact coordinate `z + b⁻¹ • a_{b - 1}(y) ∈ (K[y])[z]`. -/
def tschirnhausCoord [Field K] (f : Polynomial (MvPolynomial σ K)) :
    Polynomial (MvPolynomial σ K) :=
  Polynomial.X + Polynomial.C ((f.natDegree : K)⁻¹ • f.coeff (f.natDegree - 1))

/-- Rewriting `tschirnhausCoord f` when `f.natDegree = b`. -/
theorem tschirnhausCoord_of_natDegree_eq [Field K] {f : Polynomial (MvPolynomial σ K)} {b : ℕ}
    (hd : f.natDegree = b) :
    tschirnhausCoord f = Polynomial.X + Polynomial.C ((b : K)⁻¹ • f.coeff (b - 1)) := by
  rw [tschirnhausCoord, hd]

/-- In characteristic zero, `tschirnhausCoord f = C (C (b!)⁻¹) * ∂_z^[b - 1] f`. -/
theorem tschirnhausCoord_eq_inv_factorial_mul_iterDerivZ [Field K] [CharZero K]
    {f : Polynomial (MvPolynomial σ K)} {b : ℕ}
    (hf : f.Monic) (hd : f.natDegree = b) (hb : 0 < b) :
    tschirnhausCoord f =
      Polynomial.C (MvPolynomial.C (b.factorial : K)⁻¹) * (Polynomial.derivative^[b - 1] f) := by
  rw [tschirnhausCoord_of_natDegree_eq hd, iterDerivZ_sub_one_of_monic hf hd hb, mul_add,
    ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul]
  have hbfac_ne : (b.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
  have hpred_ne : ((b - 1).factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (b - 1))
  have hfac_cast : (b.factorial : K) = (b : K) * ((b - 1).factorial : K) := by
    exact_mod_cast (Nat.mul_factorial_pred hb.ne').symm
  have h1 : MvPolynomial.C (σ := σ) (b.factorial : K)⁻¹ * (b.factorial : MvPolynomial σ K) = 1 := by
    rw [← map_natCast (MvPolynomial.C (σ := σ) (R := K)), ← map_mul, inv_mul_cancel₀ hbfac_ne,
      map_one]
  have hratio : (b.factorial : K)⁻¹ * ((b - 1).factorial : K) = (b : K)⁻¹ := by
    rw [hfac_cast, mul_comm (b : K), mul_inv_rev, mul_assoc, inv_mul_cancel₀ hpred_ne, mul_one]
  have h2 : MvPolynomial.C (b.factorial : K)⁻¹ *
      (((b - 1).factorial : MvPolynomial σ K) * f.coeff (b - 1)) =
      (b : K)⁻¹ • f.coeff (b - 1) := by
    rw [← mul_assoc, ← map_natCast (MvPolynomial.C (σ := σ) (R := K)), ← map_mul, hratio,
      Algebra.smul_def, MvPolynomial.algebraMap_eq]
  rw [h1, Polynomial.C_1, one_mul, h2]

/-- Scalar-multiplication form of `tschirnhausCoord_eq_inv_factorial_mul_iterDerivZ`. -/
theorem tschirnhausCoord_eq_inv_factorial_smul_iterDerivZ [Field K] [CharZero K]
    {f : Polynomial (MvPolynomial σ K)} {b : ℕ}
    (hf : f.Monic) (hd : f.natDegree = b) (hb : 0 < b) :
    tschirnhausCoord f = (b.factorial : K)⁻¹ • (Polynomial.derivative^[b - 1] f) := by
  rw [tschirnhausCoord_eq_inv_factorial_mul_iterDerivZ hf hd hb]
  refine (fun h ↦ AddMonoidAlgebra.ext (DFunLike.ext _ _ h)) fun n ↦ ?_
  simp [Algebra.smul_def, MvPolynomial.algebraMap_eq]

/-- `tschirnhausCoord f` is monic in `z`. -/
theorem monic_tschirnhausCoord [Field K] (f : Polynomial (MvPolynomial σ K)) :
    (tschirnhausCoord f).Monic := Polynomial.monic_X_add_C _

/-- `tschirnhausCoord f` has `z`-degree `1` over any field `K`. -/
@[simp] theorem natDegree_tschirnhausCoord [Field K] (f : Polynomial (MvPolynomial σ K)) :
    (tschirnhausCoord f).natDegree = 1 := Polynomial.natDegree_X_add_C _

/-- Formal `z`-derivative of `tschirnhausCoord f` equals `1`. -/
@[simp] theorem derivative_tschirnhausCoord [Field K] (f : Polynomial (MvPolynomial σ K)) :
    Polynomial.derivative (tschirnhausCoord f) = 1 := Polynomial.derivative_X_add_C _

/-- The `K[y]`-algebra automorphism of `(K[y])[z]` sending `X ↦ X - C (tschirnhausShift f)`. -/
def tschirnhausAlgEquiv [Field K] (f : Polynomial (MvPolynomial σ K)) :
    Polynomial (MvPolynomial σ K) ≃ₐ[MvPolynomial σ K] Polynomial (MvPolynomial σ K) :=
  Polynomial.taylorEquiv (-tschirnhausShift f)

/-- Action of `tschirnhausAlgEquiv f` on `X` when `f.natDegree = b`. -/
theorem tschirnhausAlgEquiv_X [Field K] {f : Polynomial (MvPolynomial σ K)} {b : ℕ}
    (hd : f.natDegree = b) :
    tschirnhausAlgEquiv f Polynomial.X =
      Polynomial.X - Polynomial.C ((b : K)⁻¹ • f.coeff (b - 1)) := by
  change Polynomial.taylor (-tschirnhausShift f) Polynomial.X = _
  simp [tschirnhausShift, hd, sub_eq_add_neg]

/-- The inverse `(tschirnhausAlgEquiv f).symm` sends `X` to `tschirnhausCoord f`. -/
@[simp] theorem tschirnhausAlgEquiv_symm_X [Field K] (f : Polynomial (MvPolynomial σ K)) :
    (tschirnhausAlgEquiv f).symm Polynomial.X = tschirnhausCoord f := by
  change Polynomial.taylor (- -tschirnhausShift f) Polynomial.X = _
  simp [tschirnhausCoord, tschirnhausShift]

/-- The Tschirnhaus-centered polynomial `f_centered(z') = f(z' - s_f(y))`. -/
def tschirnhausCentered [Field K] (f : Polynomial (MvPolynomial σ K)) :
    Polynomial (MvPolynomial σ K) := tschirnhausAlgEquiv f f

/-- `tschirnhausCentered f` preserves `natDegree`. -/
@[simp] theorem natDegree_tschirnhausCentered [Field K] (f : Polynomial (MvPolynomial σ K)) :
    (tschirnhausCentered f).natDegree = f.natDegree :=
  Polynomial.natDegree_taylor f (-tschirnhausShift f)

/-- `tschirnhausCentered f` preserves monicity. -/
theorem monic_tschirnhausCentered [Field K] {f : Polynomial (MvPolynomial σ K)} (hf : f.Monic) :
    (tschirnhausCentered f).Monic := by
  rw [Polynomial.Monic, tschirnhausCentered, tschirnhausAlgEquiv]
  change (Polynomial.taylor (-tschirnhausShift f) f).leadingCoeff = 1
  rw [Polynomial.leadingCoeff_taylor]
  exact hf.leadingCoeff

/-- In characteristic zero, `tschirnhausCentered f` has vanishing `(b - 1)`-th coefficient. -/
theorem coeff_sub_one_tschirnhausCentered [Field K] [CharZero K]
    {f : Polynomial (MvPolynomial σ K)} {b : ℕ}
    (hf : f.Monic) (hd : f.natDegree = b) (hb : 0 < b) :
    (tschirnhausCentered f).coeff (b - 1) = 0 := by
  change (Polynomial.taylor (-tschirnhausShift f) f).coeff (b - 1) = 0
  rw [Polynomial.taylor_coeff, hasseDeriv_sub_one_of_monic hf hd hb]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    tschirnhausShift, hd]
  have hb_ne : (b : K) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hcancel : (b : MvPolynomial σ K) * -((b : K)⁻¹ • f.coeff (b - 1)) = -f.coeff (b - 1) := by
    rw [mul_neg, Algebra.smul_def, MvPolynomial.algebraMap_eq, ← mul_assoc,
      ← map_natCast (MvPolynomial.C (σ := σ) (R := K)), ← map_mul, mul_inv_cancel₀ hb_ne,
      map_one, one_mul]
  rw [hcancel, neg_add_cancel]

/-- Centering a Weierstrass polynomial of order `b` in char `0` yields a depressed Weierstrass
polynomial of order `b`. -/
theorem isDepressedWeierstrass_tschirnhausCentered [Field K] [CharZero K]
    {f : Polynomial (MvPolynomial σ K)} {b : ℕ} (hw : IsWeierstrassOfOrder b f) :
    IsDepressedWeierstrass b (tschirnhausCentered f) := by
  rcases hw with ⟨hb, hf, hd⟩
  refine ⟨⟨hb, monic_tschirnhausCentered hf, ?_⟩, coeff_sub_one_tschirnhausCentered hf hd hb⟩
  rw [natDegree_tschirnhausCentered, hd]

/-- Substituting `tschirnhausCoord f` back into `tschirnhausCentered f` recovers `f`. -/
@[simp] theorem comp_tschirnhausCoord_tschirnhausCentered [Field K]
    (f : Polynomial (MvPolynomial σ K)) :
    (tschirnhausCentered f).comp (tschirnhausCoord f) = f := by
  have h : (tschirnhausAlgEquiv f).symm (tschirnhausCentered f) = f :=
    (tschirnhausAlgEquiv f).symm_apply_apply f
  have hsymm : - -tschirnhausShift f = tschirnhausShift f := neg_neg _
  change (tschirnhausCentered f).comp (Polynomial.X + Polynomial.C (tschirnhausShift f)) = f
  rw [← hsymm]
  exact h

end WeierstrassAndTschirnhaus

/-! ### 2. Maximal Contact Hypersurface Structure & Singular-Locus Containment -/

section MaximalContact
variable {τ : Type*} {σ : Type u} {K : Type v}

/-- The rational zero locus `V_rat(h) = {x : τ → K | eval x h = 0}`. -/
def ratZeroLocus [CommRing K] (h : MvPolynomial τ K) : Set (τ → K) :=
  { x | MvPolynomial.eval x h = 0 }

/-- Membership in `ratZeroLocus h`. -/
@[simp] theorem mem_ratZeroLocus_iff [CommRing K] {h : MvPolynomial τ K} {x : τ → K} :
    x ∈ ratZeroLocus h ↔ MvPolynomial.eval x h = 0 := Iff.rfl

/-- The rational order-`≥ b` singular locus `Sing_rat(I, b)` via `MvPolynomial.orderAt`. -/
def ratSingLocus [CommRing K] (I : Ideal (MvPolynomial τ K)) (b : ℕ) : Set (τ → K) :=
  { x | ∀ P ∈ I, (b : ℕ∞) ≤ P.orderAt x }

/-- Membership in `ratSingLocus I b`. -/
@[simp] theorem mem_ratSingLocus_iff [CommRing K] {I : Ideal (MvPolynomial τ K)} {b : ℕ}
    {x : τ → K} : x ∈ ratSingLocus I b ↔ ∀ P ∈ I, (b : ℕ∞) ≤ P.orderAt x := Iff.rfl

/-- A marked polynomial ideal `(I, b)` on `MvPolynomial τ K`. -/
structure MarkedPolyIdeal (τ : Type*) (K : Type*) [CommRing K] where
  /-- Underlying polynomial ideal. -/
  ideal : Ideal (MvPolynomial τ K)
  /-- Marked multiplicity threshold. -/
  mult : ℕ

/-- The rational singular locus `Sing_rat(M) = ratSingLocus M.ideal M.mult`. -/
def MarkedPolyIdeal.singLocus [CommRing K] (M : MarkedPolyIdeal τ K) : Set (τ → K) :=
  ratSingLocus M.ideal M.mult

/-- Membership in `MarkedPolyIdeal.singLocus`. -/
@[simp] theorem MarkedPolyIdeal.mem_singLocus_iff [CommRing K] {M : MarkedPolyIdeal τ K}
    {x : τ → K} : x ∈ M.singLocus ↔ ∀ P ∈ M.ideal, (M.mult : ℕ∞) ≤ P.orderAt x := Iff.rfl

/-- The `k`-th partial-`z`-derivative ideal of `I` with respect to `z = X none`. -/
def zDerivIdeal [CommRing K] (k : ℕ) (I : Ideal (MvPolynomial (Option σ) K)) :
    Ideal (MvPolynomial (Option σ) K) :=
  Ideal.span { Q | ∃ j ≤ k, ∃ P ∈ I, Q = (MvPolynomial.pderiv (none : Option σ))^[j] P }

/-- `I` is contained in `zDerivIdeal k I` (`j = 0`). -/
theorem le_zDerivIdeal [CommRing K] (k : ℕ) (I : Ideal (MvPolynomial (Option σ) K)) :
    I ≤ zDerivIdeal k I := fun P hP ↦ Ideal.subset_span ⟨0, Nat.zero_le k, P, hP, rfl⟩

/-- Any `j`-th partial `z`-derivative (`j ≤ k`) of `P ∈ I` lies in `zDerivIdeal k I`. -/
theorem iter_pderiv_none_mem_zDerivIdeal [CommRing K] {k j : ℕ}
    {I : Ideal (MvPolynomial (Option σ) K)} {P : MvPolynomial (Option σ) K}
    (hj : j ≤ k) (hP : P ∈ I) :
    (MvPolynomial.pderiv (none : Option σ))^[j] P ∈ zDerivIdeal k I :=
  Ideal.subset_span ⟨j, hj, P, hP, rfl⟩

/-- **Maximal Contact Hypersurface** for `(I, b)` with respect to `z = X none`. -/
structure MaximalContactHypersurface (σ : Type u) (K : Type v) [CommRing K]
    (I : Ideal (MvPolynomial (Option σ) K)) (b : ℕ) where
  /-- Positivity `b ≥ 1` of the marked multiplicity. -/
  pos_mult : 0 < b
  /-- Defining equation `h ∈ K[y, z]` of the maximal-contact hypersurface `H = V(h)`. -/
  carrier : MvPolynomial (Option σ) K
  /-- Nonvanishing unit transverse derivative `∂_z h = 1`. -/
  pderiv_none_carrier : MvPolynomial.pderiv (none : Option σ) carrier = 1
  /-- Membership of `h` in `zDerivIdeal (b - 1) I`. -/
  carrier_mem_zDerivIdeal : carrier ∈ zDerivIdeal (b - 1) I

private theorem optionEquivLeft_rename_some [CommRing K] (q : MvPolynomial σ K) :
    MvPolynomial.optionEquivLeft K σ (MvPolynomial.rename Option.some q) = Polynomial.C q := by
  induction q using MvPolynomial.induction_on with
  | C r => simp
  | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X p₁ s ih => simp [ih]

/-- `optionEquivLeft` intertwines `MvPolynomial.pderiv none` with `Polynomial.derivative`. -/
theorem optionEquivLeft_pderiv_none [CommRing K] (P : MvPolynomial (Option σ) K) :
    MvPolynomial.optionEquivLeft K σ (MvPolynomial.pderiv (none : Option σ) P) =
      Polynomial.derivative (MvPolynomial.optionEquivLeft K σ P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o ih =>
    cases o with
    | none =>
      simp [ih]
      ring
    | some s =>
      simp [MvPolynomial.pderiv_X_of_ne (Option.some_ne_none s), ih]
      ring

/-- `optionEquivLeft` intertwines iterated `pderiv none` with iterated `Polynomial.derivative`. -/
theorem optionEquivLeft_iter_pderiv_none [CommRing K] (k : ℕ) (P : MvPolynomial (Option σ) K) :
    MvPolynomial.optionEquivLeft K σ ((MvPolynomial.pderiv (none : Option σ))^[k] P) =
      Polynomial.derivative^[k] (MvPolynomial.optionEquivLeft K σ P) := by
  induction k generalizing P with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', optionEquivLeft_pderiv_none, ih]

/-- Taking a partial derivative drops ambient vanishing order at a rational point by at most `1`. -/
theorem le_orderAt_pderiv [CommRing K] {P : MvPolynomial τ K} {x : τ → K} {n : ℕ} (v : τ)
    (hord : ((n + 1 : ℕ) : ℕ∞) ≤ P.orderAt x) :
    (n : ℕ∞) ≤ (MvPolynomial.pderiv v P).orderAt x := by
  rw [MvPolynomial.le_orderAt_iff] at hord ⊢
  intro m hm
  rw [← MvPolynomial.pderiv_taylor, MvPolynomial.coeff_pderiv]
  have hm' : (((m + Finsupp.single v 1).degree : ℕ) : ℕ∞) < ((n + 1 : ℕ) : ℕ∞) := by
    rw [map_add, Finsupp.degree_single]
    exact Nat.cast_lt.mpr (Nat.add_lt_add_right (Nat.cast_lt.mp hm) 1)
  rw [hord (m + Finsupp.single v 1) hm', zero_mul]

/-- Iterating `pderiv none` `j` times on order `≥ b` leaves vanishing order `≥ b - j`. -/
theorem le_orderAt_iter_pderiv_none [CommRing K] {P : MvPolynomial (Option σ) K}
    {x : Option σ → K} {b : ℕ} (j : ℕ) (hord : (b : ℕ∞) ≤ P.orderAt x) :
    ((b - j : ℕ) : ℕ∞) ≤ ((MvPolynomial.pderiv (none : Option σ))^[j] P).orderAt x := by
  induction j generalizing b P with
  | zero => simpa using hord
  | succ j ih =>
    cases b with
    | zero => simp
    | succ b' =>
      rw [Nat.succ_sub_succ_eq_sub, Function.iterate_succ_apply]
      exact ih (le_orderAt_pderiv (none : Option σ) hord)

/-- Every polynomial in `zDerivIdeal (b - 1) I` (`b ≥ 1`) vanishes on `ratSingLocus I b`. -/
theorem eval_eq_zero_of_mem_zDerivIdeal [CommRing K] {I : Ideal (MvPolynomial (Option σ) K)}
    {b : ℕ} (hb : 0 < b) {x : Option σ → K} (hx : x ∈ ratSingLocus I b)
    {Q : MvPolynomial (Option σ) K} (hQ : Q ∈ zDerivIdeal (b - 1) I) :
    MvPolynomial.eval x Q = 0 := by
  have hle : zDerivIdeal (b - 1) I ≤ RingHom.ker (MvPolynomial.eval x) := by
    rw [zDerivIdeal, Ideal.span_le]
    rintro R ⟨j, hj, P, hP, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, ← MvPolynomial.orderAt_pos_iff]
    have h1 : ((1 : ℕ) : ℕ∞) ≤ ((b - j : ℕ) : ℕ∞) := Nat.cast_le.mpr (by omega)
    exact lt_of_lt_of_le (by norm_num) (h1.trans (le_orderAt_iter_pderiv_none j (hx P hP)))
  exact RingHom.mem_ker.mp (hle hQ)

/-- **Singular-Locus Containment (`Sing_rat(I, b) ⊆ V_rat(h)`)** for a maximal-contact
hypersurface. -/
theorem MaximalContactHypersurface.singLocus_subset_zeroLocus [CommRing K]
    {I : Ideal (MvPolynomial (Option σ) K)} {b : ℕ} (D : MaximalContactHypersurface σ K I b) :
    ratSingLocus I b ⊆ ratZeroLocus D.carrier :=
  fun _ hx ↦ eval_eq_zero_of_mem_zDerivIdeal D.pos_mult hx D.carrier_mem_zDerivIdeal

/-- Smoothness of `V_rat(D.carrier)`: `D.carrier` has exact order `1` at each of its zeros. -/
theorem MaximalContactHypersurface.orderAt_carrier_eq_one [CommRing K] [Nontrivial K]
    {I : Ideal (MvPolynomial (Option σ) K)} {b : ℕ} (D : MaximalContactHypersurface σ K I b)
    {x : Option σ → K} (hx : x ∈ ratZeroLocus D.carrier) : D.carrier.orderAt x = 1 := by
  apply MvPolynomial.orderAt_eq_one_of_eval_pderiv_ne_zero hx (i := (none : Option σ))
  rw [D.pderiv_none_carrier, map_one]
  exact one_ne_zero

/-- In characteristic zero, `∂_z h = 1` forces `D.carrier = X none + rename some c(y)`. -/
theorem MaximalContactHypersurface.carrier_eq_X_none_add_rename_some [Field K] [CharZero K]
    {I : Ideal (MvPolynomial (Option σ) K)} {b : ℕ} (D : MaximalContactHypersurface σ K I b) :
    D.carrier =
      MvPolynomial.X none +
        MvPolynomial.rename Option.some ((MvPolynomial.optionEquivLeft K σ D.carrier).coeff 0) := by
  apply (MvPolynomial.optionEquivLeft K σ).injective
  have hderiv : Polynomial.derivative (MvPolynomial.optionEquivLeft K σ D.carrier) = 1 := by
    rw [← optionEquivLeft_pderiv_none, D.pderiv_none_carrier, map_one]
  rw [map_add, MvPolynomial.optionEquivLeft_X_none, optionEquivLeft_rename_some]
  refine (fun h ↦ AddMonoidAlgebra.ext (DFunLike.ext _ _ h)) fun n ↦ ?_
  rcases n with _ | _ | k
  · simp
  · simpa [Polynomial.coeff_derivative] using congrArg (fun p ↦ p.coeff 0) hderiv
  · have hck := congrArg (fun p ↦ p.coeff (k + 1)) hderiv
    rw [Polynomial.coeff_derivative, Polynomial.coeff_one,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k))] at hck
    have hk2 : k + 2 ≠ 0 := by omega
    have hcast_ne : ((k + 2 : ℕ) : MvPolynomial σ K) ≠ 0 := by
      rw [← map_natCast (MvPolynomial.C (σ := σ) (R := K))]
      intro hzero
      exact Nat.cast_ne_zero.mpr hk2 (by simpa using congrArg MvPolynomial.constantCoeff hzero)
    have hcast_eq : ((k + 1 : ℕ) : MvPolynomial σ K) + 1 = ((k + 2 : ℕ) : MvPolynomial σ K) := by
      norm_cast
    rw [hcast_eq] at hck
    have hzero : (MvPolynomial.optionEquivLeft K σ D.carrier).coeff (k + 1 + 1) = 0 :=
      (mul_eq_zero.mp hck).resolve_right hcast_ne
    simp [hzero, Polynomial.coeff_X]

/-- **Existence of Tschirnhaus Maximal Contact in Characteristic Zero**. -/
def tschirnhausMaximalContact [Field K] [CharZero K]
    {I : Ideal (MvPolynomial (Option σ) K)} {b : ℕ}
    {f : Polynomial (MvPolynomial σ K)} (hw : IsWeierstrassOfOrder b f)
    (hfI : (MvPolynomial.optionEquivLeft K σ).symm f ∈ I) :
    MaximalContactHypersurface σ K I b where
  pos_mult := hw.1
  carrier := (MvPolynomial.optionEquivLeft K σ).symm (tschirnhausCoord f)
  pderiv_none_carrier := by
    apply (MvPolynomial.optionEquivLeft K σ).injective
    rw [optionEquivLeft_pderiv_none, AlgEquiv.apply_symm_apply, derivative_tschirnhausCoord,
      map_one]
  carrier_mem_zDerivIdeal := by
    rcases hw with ⟨hb, hf, hd⟩
    rw [tschirnhausCoord_eq_inv_factorial_mul_iterDerivZ hf hd hb, map_mul]
    have hC : (MvPolynomial.optionEquivLeft K σ).symm
        (Polynomial.C (MvPolynomial.C (b.factorial : K)⁻¹)) = MvPolynomial.C (b.factorial : K)⁻¹ :=
      by simp
    have hD : (MvPolynomial.optionEquivLeft K σ).symm (Polynomial.derivative^[b - 1] f) =
        (MvPolynomial.pderiv (none : Option σ))^[b - 1]
          ((MvPolynomial.optionEquivLeft K σ).symm f) := by
      apply (MvPolynomial.optionEquivLeft K σ).injective
      rw [AlgEquiv.apply_symm_apply, optionEquivLeft_iter_pderiv_none, AlgEquiv.apply_symm_apply]
    rw [hC, hD]
    exact Ideal.mul_mem_left _ _ (iter_pderiv_none_mem_zDerivIdeal le_rfl hfI)

/-- Defining carrier equation of `tschirnhausMaximalContact`. -/
theorem tschirnhausMaximalContact_carrier [Field K] [CharZero K]
    {I : Ideal (MvPolynomial (Option σ) K)} {b : ℕ}
    {f : Polynomial (MvPolynomial σ K)} (hw : IsWeierstrassOfOrder b f)
    (hfI : (MvPolynomial.optionEquivLeft K σ).symm f ∈ I) :
    (tschirnhausMaximalContact hw hfI).carrier =
      (MvPolynomial.optionEquivLeft K σ).symm (tschirnhausCoord f) := rfl

end MaximalContact

/-! ### 3. Coefficient Ideals on `H = V(z')` & Exact Order-`≥ b` Locus Bijection -/

section CoefficientIdeal
variable {τ : Type*} {σ : Type u} {K : Type v}

/-- The homogenizing exponent `coeffWeight b k = b! / (b - k)`. -/
def coeffWeight (b k : ℕ) : ℕ := b.factorial / (b - k)

/-- For `k < b`, `b - k` divides `b!`. -/
theorem dvd_factorial_sub {b k : ℕ} (hk : k < b) : (b - k) ∣ b.factorial :=
  Nat.dvd_factorial (Nat.sub_pos_of_lt hk) (Nat.sub_le b k)

/-- Exact product identity `coeffWeight b k * (b - k) = b!` for all `k < b`. -/
theorem coeffWeight_mul_sub_eq_factorial {b k : ℕ} (hk : k < b) :
    coeffWeight b k * (b - k) = b.factorial := Nat.div_mul_cancel (dvd_factorial_sub hk)

/-- Positivity `0 < coeffWeight b k` for all `k < b`. -/
theorem coeffWeight_pos {b k : ℕ} (hk : k < b) : 0 < coeffWeight b k := by
  by_contra hle
  have hfac := coeffWeight_mul_sub_eq_factorial hk
  rw [Nat.eq_zero_of_not_pos hle, zero_mul] at hfac
  exact Nat.factorial_ne_zero b hfac.symm

/-- The weighted coefficient ideal `Coeff_b(g)` generated by `(g.coeff k)^{b! / (b - k)}`. -/
def coeffIdeal [CommRing K] (g : Polynomial (MvPolynomial σ K)) (b : ℕ) :
    Ideal (MvPolynomial σ K) := Ideal.span { p | ∃ k < b, p = (g.coeff k) ^ coeffWeight b k }

/-- Each weighted power `(g.coeff k) ^ coeffWeight b k` (`k < b`) belongs to `coeffIdeal g b`. -/
theorem pow_coeff_mem_coeffIdeal [CommRing K] (g : Polynomial (MvPolynomial σ K)) {b k : ℕ}
    (hk : k < b) : (g.coeff k) ^ coeffWeight b k ∈ coeffIdeal g b :=
  Ideal.subset_span ⟨k, hk, rfl⟩

/-- The weighted coefficient marked ideal `(coeffIdeal g b, b!)` on `MvPolynomial σ K`. -/
def coeffMarkedIdeal [CommRing K] (g : Polynomial (MvPolynomial σ K)) (b : ℕ) :
    MarkedPolyIdeal σ K := ⟨coeffIdeal g b, b.factorial⟩

/-- Span characterization of `ratSingLocus (Ideal.span S) B`. -/
theorem ratSingLocus_span [CommRing K] (S : Set (MvPolynomial τ K)) (B : ℕ) (x : τ → K) :
    x ∈ ratSingLocus (Ideal.span S) B ↔ ∀ P ∈ S, (B : ℕ∞) ≤ P.orderAt x := by
  refine ⟨fun hx P hP ↦ hx P (Ideal.subset_span hP), fun hS ↦ ?_⟩
  let J : Ideal (MvPolynomial τ K) :=
    { carrier := { P | (B : ℕ∞) ≤ P.orderAt x }
      add_mem' := fun {p q} hp hq ↦
        (le_min hp hq).trans (MvPolynomial.min_orderAt_le_orderAt_add p q x)
      zero_mem' := by simp
      smul_mem' := fun r {p} hp ↦ by
        rw [smul_eq_mul]
        exact hp.trans (le_add_self.trans (MvPolynomial.le_orderAt_mul r p x)) }
  have hsub : S ⊆ (J : Set (MvPolynomial τ K)) := fun P hP ↦ hS P hP
  exact fun P hP ↦ Ideal.span_le.mpr hsub hP

/-- Principal-ideal specialization of `ratSingLocus_span`. -/
theorem ratSingLocus_span_singleton [CommRing K] (P : MvPolynomial τ K) (B : ℕ)
    (x : τ → K) : x ∈ ratSingLocus (Ideal.span {P}) B ↔ (B : ℕ∞) ≤ P.orderAt x := by
  rw [ratSingLocus_span]
  simp

/-- Over a field `K`, for `k < b`, `orderAt (g.coeff k) ≥ b - k` iff
`orderAt ((g.coeff k) ^ coeffWeight b k) ≥ b!`. -/
theorem le_orderAt_coeff_iff_factorial_le_orderAt_pow [Field K]
    (g : Polynomial (MvPolynomial σ K)) {b k : ℕ} (hk : k < b) (y₀ : σ → K) :
    ((b - k : ℕ) : ℕ∞) ≤ (g.coeff k).orderAt y₀ ↔
      (b.factorial : ℕ∞) ≤ ((g.coeff k) ^ coeffWeight b k).orderAt y₀ := by
  rw [MvPolynomial.orderAt_pow]
  have hw_pos : 0 < coeffWeight b k := coeffWeight_pos hk
  have hw_mul : coeffWeight b k * (b - k) = b.factorial := coeffWeight_mul_sub_eq_factorial hk
  cases hord : (g.coeff k).orderAt y₀ with
  | top =>
    obtain ⟨w, hw_eq⟩ := Nat.exists_eq_succ_of_ne_zero hw_pos.ne'
    rw [hw_eq, succ_nsmul, add_top]
    simp
  | coe m =>
    change ((b - k : ℕ) : ℕ∞) ≤ (m : ℕ∞) ↔
      (b.factorial : ℕ∞) ≤ ((coeffWeight b k * m : ℕ) : ℕ∞)
    rw [Nat.cast_le, Nat.cast_le, ← hw_mul, Nat.mul_le_mul_left_iff hw_pos]

/-- Characterization of `Sing_rat(coeffMarkedIdeal g b)` at rational points `y₀ : σ → K`. -/
theorem mem_singLocus_coeffMarkedIdeal_iff [Field K]
    (g : Polynomial (MvPolynomial σ K)) (b : ℕ) (y₀ : σ → K) :
    y₀ ∈ (coeffMarkedIdeal g b).singLocus ↔
      ∀ k < b, ((b - k : ℕ) : ℕ∞) ≤ (g.coeff k).orderAt y₀ := by
  rw [MarkedPolyIdeal.singLocus, coeffMarkedIdeal, coeffIdeal, ratSingLocus_span]
  refine ⟨fun h k hk ↦ ?_, fun h P hP ↦ ?_⟩
  · rw [le_orderAt_coeff_iff_factorial_le_orderAt_pow g hk y₀]
    exact h ((g.coeff k) ^ coeffWeight b k) ⟨k, hk, rfl⟩
  · rcases hP with ⟨k, hk, rfl⟩
    exact (le_orderAt_coeff_iff_factorial_le_orderAt_pow g hk y₀).mp (h k hk)

private theorem optionEquivLeft_taylor_zero [CommRing K]
    (y₀ : σ → K) (G : MvPolynomial (Option σ) K) :
    MvPolynomial.optionEquivLeft K σ (MvPolynomial.taylor (fun o ↦ Option.elim o 0 y₀) G) =
      (MvPolynomial.optionEquivLeft K σ G).map (MvPolynomial.taylor y₀) := by
  induction G using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o ih =>
    cases o with
    | none => simp [ih]
    | some s => simp [ih]

private theorem degree_optionElim_eq (k : ℕ) (u : σ →₀ ℕ) :
    (u.optionElim k).degree = k + u.degree := by
  classical
  change (∑ o ∈ (u.optionElim k).support, u.optionElim k o) = k + ∑ s ∈ u.support, u s
  by_cases hk : k = 0
  · subst hk
    have hsupp :
        (u.optionElim 0).support = u.support.map ⟨Option.some, Option.some_injective σ⟩ := by
      ext o
      cases o with
      | none => simp
      | some s => simp
    rw [hsupp, Finset.sum_map, zero_add]
    simp
  · have hmem : (none : Option σ) ∉ u.support.map ⟨Option.some, Option.some_injective σ⟩ := by simp
    have hsupp : (u.optionElim k).support =
        insert none (u.support.map ⟨Option.some, Option.some_injective σ⟩) := by
      ext o
      cases o with
      | none => simp [hk]
      | some s => simp
    rw [hsupp, Finset.sum_insert hmem, Finset.sum_map]
    simp

private theorem optionElim_some_none (d : Option σ →₀ ℕ) : d.some.optionElim (d none) = d := by
  ext o
  cases o with
  | none => simp
  | some s => simp

/-- Along `z' = 0`, `Ψ⁻¹(g)` has order `≥ b` at `(0, y₀)` iff `orderAt (g.coeff k) y₀ ≥ b - k`
for all `k < b`. -/
theorem orderAt_optionElim_zero_ge_iff [CommRing K]
    (g : Polynomial (MvPolynomial σ K)) (b : ℕ) (y₀ : σ → K) :
    (b : ℕ∞) ≤ ((MvPolynomial.optionEquivLeft K σ).symm g).orderAt (fun o ↦ Option.elim o 0 y₀) ↔
      ∀ k < b, ((b - k : ℕ) : ℕ∞) ≤ (g.coeff k).orderAt y₀ := by
  simp only [MvPolynomial.le_orderAt_iff]
  have htaylor_coeff : ∀ (k : ℕ) (u : σ →₀ ℕ),
      (MvPolynomial.taylor (fun o ↦ Option.elim o 0 y₀)
          ((MvPolynomial.optionEquivLeft K σ).symm g)).coeff (u.optionElim k) =
        (MvPolynomial.taylor y₀ (g.coeff k)).coeff u := by
    intro k u
    rw [← MvPolynomial.optionEquivLeft_coeff_coeff K, optionEquivLeft_taylor_zero,
      AlgEquiv.apply_symm_apply, Polynomial.coeff_map]
    rfl
  refine ⟨fun h k hk u hu ↦ ?_, fun h d hd ↦ ?_⟩
  · have hu' : u.degree < b - k := Nat.cast_lt.mp hu
    have hdeg : (((u.optionElim k).degree : ℕ) : ℕ∞) < (b : ℕ∞) := by
      rw [degree_optionElim_eq]
      exact Nat.cast_lt.mpr (by omega)
    rw [← htaylor_coeff k u]
    exact h (u.optionElim k) hdeg
  · have hd' : d.degree < b := Nat.cast_lt.mp hd
    rw [← optionElim_some_none d] at hd' ⊢
    rw [degree_optionElim_eq] at hd'
    rw [htaylor_coeff (d none) d.some]
    exact h (d none) (by omega) d.some (Nat.cast_lt.mpr (by omega))

/-- **Kollár Theorem 3.55 / Włodarczyk Proposition 3.5.2 (Pointwise Order Equivalence)**. -/
theorem depressedWeierstrass_orderAt_ge_iff [Field K] [CharZero K]
    {g : Polynomial (MvPolynomial σ K)} {b : ℕ} (hg : IsDepressedWeierstrass b g)
    (z₀ : K) (y₀ : σ → K) :
    (b : ℕ∞) ≤ ((MvPolynomial.optionEquivLeft K σ).symm g).orderAt (fun o ↦ Option.elim o z₀ y₀) ↔
      z₀ = 0 ∧ ∀ k < b, ((b - k : ℕ) : ℕ∞) ≤ (g.coeff k).orderAt y₀ := by
  rcases hg with ⟨hw, hdep⟩
  refine ⟨fun hord ↦ ?_, fun ⟨hz, hcoeff⟩ ↦ hz ▸ (orderAt_optionElim_zero_ge_iff g b y₀).mpr hcoeff⟩
  have hsing := (ratSingLocus_span_singleton _ b _).mpr hord
  let D := tschirnhausMaximalContact hw (Ideal.subset_span (Set.mem_singleton _))
  have hcarrier : D.carrier = MvPolynomial.X none := by
    change (MvPolynomial.optionEquivLeft K σ).symm (tschirnhausCoord g) = MvPolynomial.X none
    rw [tschirnhausCoord_of_natDegree_eq hw.2.2, hdep, smul_zero, map_zero, add_zero,
      MvPolynomial.optionEquivLeft_symm_X]
  have hz0 : z₀ = 0 := by
    have hz := D.singLocus_subset_zeroLocus hsing
    rw [mem_ratZeroLocus_iff, hcarrier, MvPolynomial.eval_X] at hz
    exact hz
  subst hz0
  exact ⟨rfl, (orderAt_optionElim_zero_ge_iff g b y₀).mp hord⟩

/-- Ideal-level order-`≥ b` locus characterization via `coeffMarkedIdeal g b`. -/
theorem mem_ratSingLocus_depressedWeierstrass_iff [Field K] [CharZero K]
    {g : Polynomial (MvPolynomial σ K)} {b : ℕ} (hg : IsDepressedWeierstrass b g)
    (x : Option σ → K) :
    x ∈ ratSingLocus (Ideal.span {(MvPolynomial.optionEquivLeft K σ).symm g}) b ↔
      x none = 0 ∧ (fun s ↦ x (some s)) ∈ (coeffMarkedIdeal g b).singLocus := by
  have hx_eta : (fun o ↦ Option.elim o (x none) (fun s ↦ x (some s))) = x := by
    ext o
    cases o with
    | none => rfl
    | some s => rfl
  rw [ratSingLocus_span_singleton]
  conv_lhs => rw [← hx_eta]
  rw [depressedWeierstrass_orderAt_ge_iff hg, mem_singLocus_coeffMarkedIdeal_iff]

/-- **Exact Dimension-Reduction Bijection (`Sing(⟨g⟩, b) ≃ {0} × Sing(coeffMarkedIdeal g b)`)**. -/
def singLocusEquivSubZeroProd [Field K] [CharZero K]
    {g : Polynomial (MvPolynomial σ K)} {b : ℕ} (hg : IsDepressedWeierstrass b g) :
    ↥(ratSingLocus (Ideal.span {(MvPolynomial.optionEquivLeft K σ).symm g}) b) ≃
      (↥({(0 : K)} : Set K) × ↥((coeffMarkedIdeal g b).singLocus)) where
  toFun x :=
    ⟨⟨x.1 none, (mem_ratSingLocus_depressedWeierstrass_iff hg x.1).mp x.2 |>.1⟩,
      ⟨fun s ↦ x.1 (some s), (mem_ratSingLocus_depressedWeierstrass_iff hg x.1).mp x.2 |>.2⟩⟩
  invFun p := ⟨fun o ↦ Option.elim o p.1.1 p.2.1,
    (mem_ratSingLocus_depressedWeierstrass_iff hg _).mpr ⟨p.1.2, p.2.2⟩⟩
  left_inv x := by
    ext o
    cases o with
    | none => rfl
    | some s => rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl

/-- Projection equivalence `Sing_{Option σ}(⟨g⟩, b) ≃ Sing_σ(coeffMarkedIdeal g b)`. -/
def singLocusEquivCoeffSingLocus [Field K] [CharZero K]
    {g : Polynomial (MvPolynomial σ K)} {b : ℕ} (hg : IsDepressedWeierstrass b g) :
    ↥(ratSingLocus (Ideal.span {(MvPolynomial.optionEquivLeft K σ).symm g}) b) ≃
      ↥((coeffMarkedIdeal g b).singLocus) where
  toFun x := ⟨fun s ↦ x.1 (some s), (mem_ratSingLocus_depressedWeierstrass_iff hg x.1).mp x.2 |>.2⟩
  invFun y := ⟨fun o ↦ Option.elim o 0 y.1,
    (mem_ratSingLocus_depressedWeierstrass_iff hg _).mpr ⟨rfl, y.2⟩⟩
  left_inv x := by
    have hz0 : x.1 none = 0 := (mem_ratSingLocus_depressedWeierstrass_iff hg x.1).mp x.2 |>.1
    ext o
    cases o with
    | none => exact hz0.symm
    | some s => rfl
  right_inv _ := Subtype.ext (funext fun _ ↦ rfl)

private theorem optionEquivLeft_aeval_shift [Field K] (s : MvPolynomial σ K)
    (p : Polynomial (MvPolynomial σ K)) :
    MvPolynomial.optionEquivLeft K σ
        (MvPolynomial.aeval
          (fun o ↦ Option.elim o (MvPolynomial.X none + MvPolynomial.rename Option.some s)
            (fun i ↦ MvPolynomial.X (some i)))
          ((MvPolynomial.optionEquivLeft K σ).symm p)) =
      Polynomial.taylor s p := by
  have hhom : (MvPolynomial.optionEquivLeft K σ).toRingHom.comp
      ((MvPolynomial.aeval
          (fun o ↦ Option.elim o (MvPolynomial.X none + MvPolynomial.rename Option.some s)
            (fun i ↦ MvPolynomial.X (some i)))).toRingHom.comp
        (MvPolynomial.optionEquivLeft K σ).symm.toRingHom) =
      (Polynomial.taylorAlgHom s).toRingHom := by
    apply Polynomial.ringHom_ext'
    · ext r
      · simp
      · simp
    · simp [optionEquivLeft_rename_some, Polynomial.taylor_X]
  exact RingHom.congr_fun hhom p

/-- Ambient vanishing order invariance under the affine Tschirnhaus coordinate diffeomorphism. -/
theorem orderAt_weierstrass_eq_orderAt_centered [Field K]
    (f : Polynomial (MvPolynomial σ K)) (x : Option σ → K) :
    ((MvPolynomial.optionEquivLeft K σ).symm f).orderAt x =
      ((MvPolynomial.optionEquivLeft K σ).symm (tschirnhausCentered f)).orderAt
        (fun o ↦
          Option.elim o (x none + MvPolynomial.eval (fun s ↦ x (some s)) (tschirnhausShift f))
            (fun s ↦ x (some s))) := by
  let s := tschirnhausShift f
  let fwd : Option σ → MvPolynomial (Option σ) K :=
    fun o ↦ Option.elim o (MvPolynomial.X none + MvPolynomial.rename Option.some s)
      (fun i ↦ MvPolynomial.X (some i))
  let bwd : Option σ → MvPolynomial (Option σ) K :=
    fun o ↦ Option.elim o (MvPolynomial.X none + MvPolynomial.rename Option.some (-s))
      (fun i ↦ MvPolynomial.X (some i))
  let x' : Option σ → K := fun o ↦
    Option.elim o (x none + MvPolynomial.eval (fun i ↦ x (some i)) s) (fun i ↦ x (some i))
  have haeval_cent : MvPolynomial.aeval fwd
      ((MvPolynomial.optionEquivLeft K σ).symm (tschirnhausCentered f)) =
      (MvPolynomial.optionEquivLeft K σ).symm f := by
    apply (MvPolynomial.optionEquivLeft K σ).injective
    rw [AlgEquiv.apply_symm_apply, optionEquivLeft_aeval_shift]
    change Polynomial.taylor s (Polynomial.taylor (-s) f) = f
    rw [Polynomial.taylor_taylor, add_neg_cancel, Polynomial.taylor_zero]
  have haeval_orig : MvPolynomial.aeval bwd ((MvPolynomial.optionEquivLeft K σ).symm f) =
      (MvPolynomial.optionEquivLeft K σ).symm (tschirnhausCentered f) := by
    apply (MvPolynomial.optionEquivLeft K σ).injective
    rw [AlgEquiv.apply_symm_apply, optionEquivLeft_aeval_shift]
    rfl
  have heval_fwd : (fun o ↦ MvPolynomial.eval x (fwd o)) = x' := by
    ext o
    cases o with
    | none =>
      simp [fwd, x', MvPolynomial.eval_rename]
      rfl
    | some i => simp [fwd, x']
  have heval_bwd : (fun o ↦ MvPolynomial.eval x' (bwd o)) = x := by
    ext o
    cases o with
    | none =>
      simp only [bwd, x', Option.elim_none, map_add, map_neg, MvPolynomial.eval_X,
        MvPolynomial.eval_rename]
      have hcomp : x' ∘ Option.some = fun i ↦ x (some i) := rfl
      rw [hcomp]
      ring
    | some i => simp [bwd, x']
  refine le_antisymm ?_ ?_
  · have h1 := MvPolynomial.orderAt_le_orderAt_aeval bwd x'
      ((MvPolynomial.optionEquivLeft K σ).symm f)
    rwa [heval_bwd, haeval_orig] at h1
  · have h2 := MvPolynomial.orderAt_le_orderAt_aeval fwd x
      ((MvPolynomial.optionEquivLeft K σ).symm (tschirnhausCentered f))
    rwa [heval_fwd, haeval_cent] at h2

/-- **Uncentered Weierstrass Dimension-Reduction Bijection**. -/
def weierstrassSingLocusEquiv [Field K] [CharZero K]
    {f : Polynomial (MvPolynomial σ K)} {b : ℕ} (hw : IsWeierstrassOfOrder b f) :
    ↥(ratSingLocus (Ideal.span {(MvPolynomial.optionEquivLeft K σ).symm f}) b) ≃
      ↥((coeffMarkedIdeal (tschirnhausCentered f) b).singLocus) := by
  have hdep := isDepressedWeierstrass_tschirnhausCentered hw
  have hto : ∀ x : ↥(ratSingLocus (Ideal.span {(MvPolynomial.optionEquivLeft K σ).symm f}) b),
      (fun s ↦ x.1 (some s)) ∈ (coeffMarkedIdeal (tschirnhausCentered f) b).singLocus := by
    intro x
    have hord := (ratSingLocus_span_singleton _ b x.1).mp x.2
    rw [orderAt_weierstrass_eq_orderAt_centered, depressedWeierstrass_orderAt_ge_iff hdep] at hord
    exact (mem_singLocus_coeffMarkedIdeal_iff (tschirnhausCentered f) b _).mpr hord.2
  have hinv : ∀ y : ↥((coeffMarkedIdeal (tschirnhausCentered f) b).singLocus),
      (fun o ↦ Option.elim o (-MvPolynomial.eval y.1 (tschirnhausShift f)) y.1) ∈
        ratSingLocus (Ideal.span {(MvPolynomial.optionEquivLeft K σ).symm f}) b := by
    intro y
    rw [ratSingLocus_span_singleton, orderAt_weierstrass_eq_orderAt_centered]
    simp only [Option.elim_none, Option.elim_some, neg_add_cancel]
    rw [depressedWeierstrass_orderAt_ge_iff hdep]
    exact ⟨rfl, (mem_singLocus_coeffMarkedIdeal_iff (tschirnhausCentered f) b y.1).mp y.2⟩
  refine { toFun := fun x ↦ ⟨fun s ↦ x.1 (some s), hto x⟩
           invFun := fun y ↦
             ⟨fun o ↦ Option.elim o (-MvPolynomial.eval y.1 (tschirnhausShift f)) y.1, hinv y⟩
           left_inv := fun x ↦ ?_
           right_inv := fun _ ↦ by
             ext s
             rfl }
  have hord := (ratSingLocus_span_singleton _ b x.1).mp x.2
  rw [orderAt_weierstrass_eq_orderAt_centered, depressedWeierstrass_orderAt_ge_iff hdep] at hord
  ext o
  cases o with
  | none => exact (eq_neg_of_add_eq_zero_left hord.1).symm
  | some s => rfl

/-- Packaged inductive dimension-reduction summary in characteristic zero. -/
theorem tschirnhaus_inductive_dimension_reduction [Field K] [CharZero K]
    {f : Polynomial (MvPolynomial σ K)} {b : ℕ} (hw : IsWeierstrassOfOrder b f) :
    ∃ D : MaximalContactHypersurface σ K
        (Ideal.span {(MvPolynomial.optionEquivLeft K σ).symm f}) b,
      ratSingLocus (Ideal.span {(MvPolynomial.optionEquivLeft K σ).symm f}) b ⊆
          ratZeroLocus D.carrier ∧
        IsDepressedWeierstrass b (tschirnhausCentered f) ∧
        Nonempty
          (↥(ratSingLocus (Ideal.span {(MvPolynomial.optionEquivLeft K σ).symm f}) b) ≃
            ↥((coeffMarkedIdeal (tschirnhausCentered f) b).singLocus)) :=
  have hfI := Ideal.subset_span (Set.mem_singleton ((MvPolynomial.optionEquivLeft K σ).symm f))
  ⟨tschirnhausMaximalContact hw hfI,
    (tschirnhausMaximalContact hw hfI).singLocus_subset_zeroLocus,
    isDepressedWeierstrass_tschirnhausCentered hw, ⟨weierstrassSingLocusEquiv hw⟩⟩

end CoefficientIdeal

/-! ### 4. Concrete Characteristic-Zero Surface Witnesses & Characteristic-`2` Obstructions -/

section ConcreteWitnesses

private theorem isWeierstrassOfOrder_X_pow_add {σ : Type*} {K : Type*} [CommRing K] [Nontrivial K]
    {b : ℕ} (hb : 0 < b) {r : Polynomial (MvPolynomial σ K)} (hr : r.natDegree < b) :
    IsWeierstrassOfOrder b (Polynomial.X ^ b + r) := by
  have hdeg : r.degree < (b : WithBot ℕ) :=
    (Polynomial.degree_lt_iff_coeff_zero r b).mpr fun m hm ↦
      Polynomial.coeff_eq_zero_of_natDegree_lt (hr.trans_le hm)
  refine ⟨hb, Polynomial.monic_X_pow_add hdeg, ?_⟩
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact Polynomial.natDegree_X_pow b
  · rwa [Polynomial.natDegree_X_pow]

/-- Witness 1 (`b = 2`): shifted semicubical cusp `(z + y_0)^2 - y_1^3 ∈ ℚ[y_0, y_1][z]`. -/
def cuspPoly : Polynomial (MvPolynomial (Fin 2) ℚ) :=
  (Polynomial.X + Polynomial.C (MvPolynomial.X 0)) ^ 2 - Polynomial.C (MvPolynomial.X 1 ^ 3)

/-- Ambient surface ideal `⟨(z + y_0)^2 - y_1^3⟩ ⊆ ℚ[y_0, y_1, z]`. -/
def cuspIdeal : Ideal (MvPolynomial (Option (Fin 2)) ℚ) :=
  Ideal.span {(MvPolynomial.optionEquivLeft ℚ (Fin 2)).symm cuspPoly}

/-- Concrete `MarkedPolyIdeal` witness 1 (`b = 2`) for `(z + y_0)^2 - y_1^3` over `ℚ`. -/
def cuspMarkedIdeal : MarkedPolyIdeal (Option (Fin 2)) ℚ := ⟨cuspIdeal, 2⟩

private theorem cuspPoly_expand :
    cuspPoly = Polynomial.X ^ 2 + (Polynomial.C (2 * MvPolynomial.X 0) * Polynomial.X +
      Polynomial.C (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 3)) := by
  dsimp [cuspPoly]
  simp only [map_mul, map_ofNat, map_sub, map_pow]
  ring

/-- `cuspPoly` is a Weierstrass polynomial of order `2`. -/
theorem isWeierstrassOfOrder_cuspPoly : IsWeierstrassOfOrder 2 cuspPoly := by
  rw [cuspPoly_expand]
  refine isWeierstrassOfOrder_X_pow_add (by norm_num)
    ((Polynomial.natDegree_add_le _ _).trans_lt ?_)
  rw [max_lt_iff, Polynomial.natDegree_C]
  refine ⟨Polynomial.natDegree_mul_le.trans_lt ?_, by norm_num⟩
  rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X]
  norm_num

private theorem coeff_one_cuspPoly : cuspPoly.coeff 1 = 2 * MvPolynomial.X 0 := by
  rw [cuspPoly_expand]
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
    Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

/-- Concrete `iterDerivZ` evaluation on `cuspPoly` (`b - 1 = 1`): `∂_z cuspPoly = 2 z + 2 y_0`. -/
theorem iterDerivZ_cuspPoly :
    iterDerivZ 1 cuspPoly =
      Polynomial.C 2 * Polynomial.X + Polynomial.C (2 * MvPolynomial.X 0) := by
  simpa [coeff_one_cuspPoly] using iterDerivZ_sub_one_eq isWeierstrassOfOrder_cuspPoly

/-- `tschirnhausCoord cuspPoly` recovers `z + y_0`. -/
theorem tschirnhausCoord_cuspPoly :
    tschirnhausCoord cuspPoly = Polynomial.X + Polynomial.C (MvPolynomial.X 0) := by
  rw [tschirnhausCoord_of_natDegree_eq isWeierstrassOfOrder_cuspPoly.2.2, coeff_one_cuspPoly]
  have htwo : (2 : MvPolynomial (Fin 2) ℚ) = (2 : ℚ) • (1 : MvPolynomial (Fin 2) ℚ) := by
    rw [Algebra.smul_def, mul_one, MvPolynomial.algebraMap_eq, map_ofNat]
  rw [htwo, smul_mul_assoc, one_mul, smul_smul]
  norm_num

/-- `tschirnhausShift cuspPoly` equals `y_0`. -/
theorem tschirnhausShift_cuspPoly : tschirnhausShift cuspPoly = MvPolynomial.X 0 := by
  simpa [tschirnhausCoord, tschirnhausShift] using
    congrArg (fun p ↦ p.coeff 0) tschirnhausCoord_cuspPoly

/-- Tschirnhaus centering transforms `cuspPoly` into `(z')^2 - y_1^3`. -/
theorem tschirnhausCentered_cuspPoly :
    tschirnhausCentered cuspPoly = Polynomial.X ^ 2 - Polynomial.C (MvPolynomial.X 1 ^ 3) := by
  change Polynomial.taylor (-tschirnhausShift cuspPoly) cuspPoly = _
  rw [tschirnhausShift_cuspPoly, Polynomial.taylor_apply]
  dsimp [cuspPoly]
  simp only [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.add_comp, Polynomial.X_comp,
    Polynomial.C_comp, map_neg]
  ring

private theorem coeff_zero_centered_cuspPoly :
    (tschirnhausCentered cuspPoly).coeff 0 = -(MvPolynomial.X 1 ^ 3) := by
  rw [tschirnhausCentered_cuspPoly]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
  norm_num

private theorem coeff_one_centered_cuspPoly : (tschirnhausCentered cuspPoly).coeff 1 = 0 := by
  rw [tschirnhausCentered_cuspPoly]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
  norm_num

/-- `tschirnhausCentered cuspPoly` is a depressed Weierstrass polynomial of order `2`. -/
theorem isDepressedWeierstrass_centered_cuspPoly :
    IsDepressedWeierstrass 2 (tschirnhausCentered cuspPoly) :=
  isDepressedWeierstrass_tschirnhausCentered isWeierstrassOfOrder_cuspPoly

/-- Concrete `MaximalContactHypersurface` producer on `(cuspIdeal, 2)` over `ℚ`. -/
def cuspMaximalContact : MaximalContactHypersurface (Fin 2) ℚ cuspIdeal 2 :=
  tschirnhausMaximalContact isWeierstrassOfOrder_cuspPoly
    (Ideal.subset_span (Set.mem_singleton _))

/-- Defining equation `z + y_0` of `cuspMaximalContact`. -/
theorem carrier_cuspMaximalContact :
    cuspMaximalContact.carrier = MvPolynomial.X none + MvPolynomial.X (some 0) := by
  change (MvPolynomial.optionEquivLeft ℚ (Fin 2)).symm (tschirnhausCoord cuspPoly) = _
  rw [tschirnhausCoord_cuspPoly]
  simp

/-- `coeffIdeal (tschirnhausCentered cuspPoly) 2 = ⟨y_1^3⟩ ⊆ ℚ[y_0, y_1]`. -/
theorem coeffIdeal_centered_cuspPoly :
    coeffIdeal (tschirnhausCentered cuspPoly) 2 =
      Ideal.span {MvPolynomial.X (1 : Fin 2) ^ 3} := by
  apply le_antisymm
  · rw [coeffIdeal, Ideal.span_le]
    rintro p ⟨k, hk, rfl⟩
    interval_cases k
    · have hw0 : coeffWeight 2 0 = 1 := by decide
      rw [hw0, pow_one, coeff_zero_centered_cuspPoly]
      exact neg_mem (Ideal.subset_span (Set.mem_singleton _))
    · have hw1 : coeffWeight 2 1 = 2 := by decide
      rw [coeff_one_centered_cuspPoly, hw1, zero_pow (by decide)]
      exact Ideal.zero_mem _
  · rw [Ideal.span_singleton_le_iff_mem]
    have hmem := pow_coeff_mem_coeffIdeal (tschirnhausCentered cuspPoly) (b := 2) (k := 0)
      (by decide)
    have hw0 : coeffWeight 2 0 = 1 := by decide
    rw [hw0, pow_one, coeff_zero_centered_cuspPoly] at hmem
    simpa using neg_mem hmem

/-- The nonzero ridge point `(-1, 1, 0)` belongs to `ratSingLocus cuspIdeal 2`. -/
theorem mem_ratSingLocus_cuspIdeal_ridge :
    (fun o : Option (Fin 2) ↦ Option.elim o (-1 : ℚ) ![1, 0]) ∈ ratSingLocus cuspIdeal 2 := by
  rw [cuspIdeal, ratSingLocus_span_singleton, orderAt_weierstrass_eq_orderAt_centered]
  simp only [Option.elim_none, Option.elim_some, tschirnhausShift_cuspPoly, MvPolynomial.eval_X,
    Matrix.cons_val_zero, neg_add_cancel]
  rw [depressedWeierstrass_orderAt_ge_iff isDepressedWeierstrass_centered_cuspPoly]
  refine ⟨rfl, fun k hk ↦ ?_⟩
  interval_cases k
  · have hordX1 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ).orderAt ![1, 0] = 1 := by
      simpa using MvPolynomial.orderAt_X_sub_C (![1, 0] : Fin 2 → ℚ) 1
    rw [coeff_zero_centered_cuspPoly, MvPolynomial.orderAt_neg, MvPolynomial.orderAt_pow, hordX1]
    norm_num
  · rw [coeff_one_centered_cuspPoly, MvPolynomial.orderAt_zero]
    exact le_top

/-- Marked-ideal singular locus membership on `cuspMarkedIdeal`. -/
theorem mem_singLocus_cuspMarkedIdeal_ridge :
    (fun o : Option (Fin 2) ↦ Option.elim o (-1 : ℚ) ![1, 0]) ∈ cuspMarkedIdeal.singLocus :=
  mem_ratSingLocus_cuspIdeal_ridge

/-- Non-collapse check: `(1, 1, 1)` does not belong to `ratSingLocus cuspIdeal 2`. -/
theorem notMem_ratSingLocus_cuspIdeal_unit :
    (fun _ : Option (Fin 2) ↦ (1 : ℚ)) ∉ ratSingLocus cuspIdeal 2 := by
  intro hmem
  have hpos : 0 < ((MvPolynomial.optionEquivLeft ℚ (Fin 2)).symm cuspPoly).orderAt (fun _ ↦ 1) :=
    lt_of_lt_of_le (by norm_num) ((ratSingLocus_span_singleton _ 2 _).mp hmem)
  rw [MvPolynomial.orderAt_pos_iff] at hpos
  have heval : MvPolynomial.eval (fun _ : Option (Fin 2) ↦ (1 : ℚ))
      ((MvPolynomial.optionEquivLeft ℚ (Fin 2)).symm cuspPoly) = 3 := by
    simp [cuspPoly]
    norm_num
  rw [hpos] at heval
  norm_num at heval

/-- Witness 2 (`b = 3`): shifted cubic surface `z^3 + 3 y_0 z^2 + y_1^4 ∈ ℚ[y_0, y_1][z]`. -/
def cubicPoly : Polynomial (MvPolynomial (Fin 2) ℚ) :=
  Polynomial.X ^ 3 + Polynomial.C (3 * MvPolynomial.X 0) * Polynomial.X ^ 2 +
    Polynomial.C (MvPolynomial.X 1 ^ 4)

/-- Ambient surface ideal `⟨z^3 + 3 y_0 z^2 + y_1^4⟩ ⊆ ℚ[y_0, y_1, z]`. -/
def cubicIdeal : Ideal (MvPolynomial (Option (Fin 2)) ℚ) :=
  Ideal.span {(MvPolynomial.optionEquivLeft ℚ (Fin 2)).symm cubicPoly}

/-- Concrete `MarkedPolyIdeal` witness 2 (`b = 3`) for `z^3 + 3 y_0 z^2 + y_1^4` over `ℚ`. -/
def cubicMarkedIdeal : MarkedPolyIdeal (Option (Fin 2)) ℚ := ⟨cubicIdeal, 3⟩

/-- `cubicPoly` is a Weierstrass polynomial of order `3`. -/
theorem isWeierstrassOfOrder_cubicPoly : IsWeierstrassOfOrder 3 cubicPoly := by
  dsimp [cubicPoly]
  rw [add_assoc]
  refine isWeierstrassOfOrder_X_pow_add (by norm_num)
    ((Polynomial.natDegree_add_le _ _).trans_lt ?_)
  rw [max_lt_iff, Polynomial.natDegree_C]
  refine ⟨Polynomial.natDegree_mul_le.trans_lt ?_, by norm_num⟩
  rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]
  norm_num

private theorem coeff_two_cubicPoly : cubicPoly.coeff 2 = 3 * MvPolynomial.X 0 := by
  dsimp [cubicPoly]
  simp only [Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_C]
  norm_num

/-- Concrete `iterDerivZ` evaluation on `cubicPoly`: `∂_z^[2] cubicPoly = 6 z + 6 y_0`. -/
theorem iterDerivZ_cubicPoly :
    iterDerivZ 2 cubicPoly =
      Polynomial.C 6 * Polynomial.X + Polynomial.C (6 * MvPolynomial.X 0) := by
  have h := iterDerivZ_sub_one_eq isWeierstrassOfOrder_cubicPoly
  have hfac3 : (3 : ℕ).factorial = 6 := by decide
  have hfac2 : (3 - 1 : ℕ).factorial = 2 := by decide
  rw [show (3 - 1 : ℕ) = 2 from rfl] at h hfac2
  rw [h, hfac3, hfac2, coeff_two_cubicPoly, Nat.cast_ofNat, Nat.cast_ofNat, ← mul_assoc]
  norm_num

/-- `tschirnhausCoord cubicPoly` recovers `z + y_0`. -/
theorem tschirnhausCoord_cubicPoly :
    tschirnhausCoord cubicPoly = Polynomial.X + Polynomial.C (MvPolynomial.X 0) := by
  rw [tschirnhausCoord_of_natDegree_eq isWeierstrassOfOrder_cubicPoly.2.2, coeff_two_cubicPoly]
  have hthree : (3 : MvPolynomial (Fin 2) ℚ) = (3 : ℚ) • (1 : MvPolynomial (Fin 2) ℚ) := by
    rw [Algebra.smul_def, mul_one, MvPolynomial.algebraMap_eq, map_ofNat]
  rw [hthree, smul_mul_assoc, one_mul, smul_smul]
  norm_num

/-- `tschirnhausShift cubicPoly` equals `y_0`. -/
theorem tschirnhausShift_cubicPoly : tschirnhausShift cubicPoly = MvPolynomial.X 0 := by
  simpa [tschirnhausCoord, tschirnhausShift] using
    congrArg (fun p ↦ p.coeff 0) tschirnhausCoord_cubicPoly

/-- Tschirnhaus centering transforms `cubicPoly` into `(z')^3 - 3 y_0^2 z' + (2 y_0^3 + y_1^4)`. -/
theorem tschirnhausCentered_cubicPoly :
    tschirnhausCentered cubicPoly =
      Polynomial.X ^ 3 - Polynomial.C (3 * MvPolynomial.X 0 ^ 2) * Polynomial.X +
        Polynomial.C (2 * MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 4) := by
  change Polynomial.taylor (-tschirnhausShift cubicPoly) cubicPoly = _
  rw [tschirnhausShift_cubicPoly, Polynomial.taylor_apply]
  dsimp [cubicPoly]
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.C_comp]
  simp only [map_neg, map_add, map_mul, map_pow, map_ofNat]
  ring

private theorem coeff_zero_centered_cubicPoly :
    (tschirnhausCentered cubicPoly).coeff 0 =
      MvPolynomial.C 2 * MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 4 := by
  rw [tschirnhausCentered_cubicPoly]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num
  rfl

private theorem coeff_one_centered_cubicPoly :
    (tschirnhausCentered cubicPoly).coeff 1 = -(MvPolynomial.C 3 * MvPolynomial.X 0 ^ 2) := by
  rw [tschirnhausCentered_cubicPoly]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num
  rfl

/-- `tschirnhausCentered cubicPoly` is a depressed Weierstrass polynomial of order `3`. -/
theorem isDepressedWeierstrass_centered_cubicPoly :
    IsDepressedWeierstrass 3 (tschirnhausCentered cubicPoly) :=
  isDepressedWeierstrass_tschirnhausCentered isWeierstrassOfOrder_cubicPoly

/-- Second concrete `MaximalContactHypersurface` producer on `(cubicIdeal, 3)` over `ℚ`. -/
def cubicMaximalContact : MaximalContactHypersurface (Fin 2) ℚ cubicIdeal 3 :=
  tschirnhausMaximalContact isWeierstrassOfOrder_cubicPoly
    (Ideal.subset_span (Set.mem_singleton _))

/-- Defining equation `z + y_0` of `cubicMaximalContact`. -/
theorem carrier_cubicMaximalContact :
    cubicMaximalContact.carrier = MvPolynomial.X none + MvPolynomial.X (some 0) := by
  change (MvPolynomial.optionEquivLeft ℚ (Fin 2)).symm (tschirnhausCoord cubicPoly) = _
  rw [tschirnhausCoord_cubicPoly]
  simp

/-- The origin `(0, 0, 0)` belongs to `ratSingLocus cubicIdeal 3`. -/
theorem mem_ratSingLocus_cubicIdeal_origin :
    (0 : Option (Fin 2) → ℚ) ∈ ratSingLocus cubicIdeal 3 := by
  rw [cubicIdeal, ratSingLocus_span_singleton, orderAt_weierstrass_eq_orderAt_centered]
  have hpt : (fun o : Option (Fin 2) ↦
      Option.elim o ((0 : Option (Fin 2) → ℚ) none +
        MvPolynomial.eval (fun s ↦ (0 : Option (Fin 2) → ℚ) (some s))
          (tschirnhausShift cubicPoly)) (fun s ↦ (0 : Option (Fin 2) → ℚ) (some s))) =
      fun o ↦ Option.elim o 0 (0 : Fin 2 → ℚ) := by
    ext o
    cases o with
    | none => simp [tschirnhausShift_cubicPoly]
    | some s => rfl
  rw [hpt, depressedWeierstrass_orderAt_ge_iff isDepressedWeierstrass_centered_cubicPoly]
  have hord0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ).orderAt 0 = 1 := by
    simpa using MvPolynomial.orderAt_X_sub_C (0 : Fin 2 → ℚ) 0
  have hord1 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ).orderAt 0 = 1 := by
    simpa using MvPolynomial.orderAt_X_sub_C (0 : Fin 2 → ℚ) 1
  refine ⟨rfl, fun k hk ↦ ?_⟩
  interval_cases k
  · rw [coeff_zero_centered_cubicPoly]
    refine le_trans ?_ (MvPolynomial.min_orderAt_le_orderAt_add _ _ 0)
    rw [le_min_iff, MvPolynomial.orderAt_mul, MvPolynomial.orderAt_C_of_ne_zero (by norm_num),
      zero_add, MvPolynomial.orderAt_pow, MvPolynomial.orderAt_pow, hord0, hord1]
    norm_num
  · rw [coeff_one_centered_cubicPoly, MvPolynomial.orderAt_neg, MvPolynomial.orderAt_mul,
      MvPolynomial.orderAt_C_of_ne_zero (by norm_num), zero_add, MvPolynomial.orderAt_pow, hord0]
    norm_num
  · rw [isDepressedWeierstrass_centered_cubicPoly.2, MvPolynomial.orderAt_zero]
    exact le_top

/-- Marked-ideal singular locus membership on `cubicMarkedIdeal`. -/
theorem mem_singLocus_cubicMarkedIdeal_origin :
    (0 : Option (Fin 2) → ℚ) ∈ cubicMarkedIdeal.singLocus :=
  mem_ratSingLocus_cubicIdeal_origin

/-- Unlike `cuspIdeal`, `(-1, 1, 0)` is excluded from `ratSingLocus cubicIdeal 3`. -/
theorem notMem_ratSingLocus_cubicIdeal_ridge :
    (fun o : Option (Fin 2) ↦ Option.elim o (-1 : ℚ) ![1, 0]) ∉ ratSingLocus cubicIdeal 3 := by
  intro hmem
  rw [cubicIdeal, ratSingLocus_span_singleton, orderAt_weierstrass_eq_orderAt_centered] at hmem
  simp only [Option.elim_none, Option.elim_some, tschirnhausShift_cubicPoly, MvPolynomial.eval_X,
    Matrix.cons_val_zero, neg_add_cancel] at hmem
  rw [depressedWeierstrass_orderAt_ge_iff isDepressedWeierstrass_centered_cubicPoly] at hmem
  have hk1 := hmem.2 1 (by norm_num)
  rw [coeff_one_centered_cubicPoly] at hk1
  have hpos := lt_of_lt_of_le (by norm_num : (0 : ℕ∞) < ↑(3 - 1)) hk1
  rw [MvPolynomial.orderAt_pos_iff] at hpos
  simp at hpos

end ConcreteWitnesses

section CharTwoObstruction

private theorem two_eq_zero_mv_charTwo (α : Type*) : (2 : MvPolynomial α (ZMod 2)) = 0 := by
  change ((2 : ℕ) : MvPolynomial α (ZMod 2)) = 0
  rw [← map_natCast (MvPolynomial.C (σ := α) (R := ZMod 2))]
  have hz2 : ((2 : ℕ) : ZMod 2) = 0 := rfl
  rw [hz2, map_zero]

/-- Characteristic-`2` surface `f_1(z) = z^2 + x z + y^3 ∈ (ZMod 2)[x, y][z]` (Kollár Ex. 3.56). -/
def artinSchreierCharTwoPoly : Polynomial (MvPolynomial (Fin 2) (ZMod 2)) :=
  Polynomial.X ^ 2 + Polynomial.C (MvPolynomial.X 0) * Polynomial.X +
    Polynomial.C (MvPolynomial.X 1 ^ 3)

/-- `artinSchreierCharTwoPoly` is a Weierstrass polynomial of order `2` over `ZMod 2`. -/
theorem isWeierstrassOfOrder_artinSchreierCharTwoPoly :
    IsWeierstrassOfOrder 2 artinSchreierCharTwoPoly := by
  dsimp [artinSchreierCharTwoPoly]
  rw [add_assoc]
  refine isWeierstrassOfOrder_X_pow_add (by norm_num)
    ((Polynomial.natDegree_add_le _ _).trans_lt ?_)
  rw [max_lt_iff, Polynomial.natDegree_C]
  refine ⟨Polynomial.natDegree_mul_le.trans_lt ?_, by norm_num⟩
  rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X]
  norm_num

/-- Over `ZMod 2`, `∂_z (z^2 + x z + y^3) = x`, losing the linear `z` term. -/
theorem derivative_artinSchreierCharTwoPoly :
    Polynomial.derivative artinSchreierCharTwoPoly = Polynomial.C (MvPolynomial.X 0) := by
  dsimp [artinSchreierCharTwoPoly]
  rw [Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.derivative_X_sq,
    Polynomial.derivative_C_mul_X, Polynomial.derivative_C, two_eq_zero_mv_charTwo,
    Polynomial.C_0, zero_mul, zero_add, add_zero]

/-- `∂_z (z^2 + x z + y^3)` has `z`-degree `0` (`≠ 1`), failing transverse regularity. -/
theorem natDegree_derivative_artinSchreierCharTwoPoly :
    (Polynomial.derivative artinSchreierCharTwoPoly).natDegree = 0 := by
  rw [derivative_artinSchreierCharTwoPoly, Polynomial.natDegree_C]

/-- Narasimhan's characteristic-`2` surface polynomial `g_Nar = z^2 + x y^2 ∈ (ZMod 2)[x, y, z]`. -/
def narasimhanCharTwoMv : MvPolynomial (Option (Fin 2)) (ZMod 2) :=
  MvPolynomial.X none ^ 2 + MvPolynomial.X (some 0) * MvPolynomial.X (some 1) ^ 2

/-- `∂_z (z^2 + x y^2) = 0` in `(ZMod 2)[x, y, z]`. -/
theorem pderiv_none_narasimhanCharTwoMv :
    MvPolynomial.pderiv (none : Option (Fin 2)) narasimhanCharTwoMv = 0 := by
  dsimp [narasimhanCharTwoMv]
  rw [map_add, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow]
  simp [two_eq_zero_mv_charTwo]

/-- `∂_x (z^2 + x y^2) = y^2` in `(ZMod 2)[x, y, z]`. -/
theorem pderiv_some_zero_narasimhanCharTwoMv :
    MvPolynomial.pderiv (some (0 : Fin 2)) narasimhanCharTwoMv =
      MvPolynomial.X (some 1) ^ 2 := by
  dsimp [narasimhanCharTwoMv]
  rw [map_add, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow]
  have hne : (some (1 : Fin 2) : Option (Fin 2)) ≠ some 0 := by decide
  simp [MvPolynomial.pderiv_X_of_ne hne]

/-- `∂_y (z^2 + x y^2) = 0` in `(ZMod 2)[x, y, z]`. -/
theorem pderiv_some_one_narasimhanCharTwoMv :
    MvPolynomial.pderiv (some (1 : Fin 2)) narasimhanCharTwoMv = 0 := by
  dsimp [narasimhanCharTwoMv]
  rw [map_add, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow]
  have hne : (some (0 : Fin 2) : Option (Fin 2)) ≠ some 1 := by decide
  simp [MvPolynomial.pderiv_X_of_ne hne, two_eq_zero_mv_charTwo]

/-- Along the plane `y = 0`, ALL first-order partial derivatives of `z^2 + x y^2` vanish. -/
theorem eval_pderiv_narasimhanCharTwoMv_plane_eq_zero (z₀ x₀ : ZMod 2) (v : Option (Fin 2)) :
    MvPolynomial.eval (fun o ↦ Option.elim o z₀ ![x₀, 0])
        (MvPolynomial.pderiv v narasimhanCharTwoMv) = 0 := by
  cases v with
  | none => rw [pderiv_none_narasimhanCharTwoMv, map_zero]
  | some j =>
    fin_cases j
    · dsimp
      rw [pderiv_some_zero_narasimhanCharTwoMv]
      simp
    · dsimp
      rw [pderiv_some_one_narasimhanCharTwoMv, map_zero]

/-- Yet at `(z, x, y) = (1, 0, 0)` on the plane `y = 0`, `g_Nar(1, 0, 0) = 1 ≠ 0`. -/
theorem eval_narasimhanCharTwoMv_nonvanishing :
    MvPolynomial.eval (fun o : Option (Fin 2) ↦ Option.elim o (1 : ZMod 2) ![0, 0])
        narasimhanCharTwoMv = 1 := by
  dsimp [narasimhanCharTwoMv]
  simp

/-- Inseparable diagonal Weierstrass polynomial `g_diag(z) = z^2 + x^2 ∈ (ZMod 2)[x][z]`. -/
def diagCharTwoPoly : Polynomial (MvPolynomial Unit (ZMod 2)) :=
  Polynomial.X ^ 2 + Polynomial.C (MvPolynomial.X () ^ 2)

/-- Ambient multivariate polynomial `G_diag = z^2 + x^2 ∈ (ZMod 2)[x, z]`. -/
def diagCharTwoMv : MvPolynomial (Option Unit) (ZMod 2) :=
  (MvPolynomial.optionEquivLeft (ZMod 2) Unit).symm diagCharTwoPoly

/-- `diagCharTwoPoly` is a Weierstrass polynomial of order `2` over `ZMod 2`. -/
theorem isWeierstrassOfOrder_diagCharTwoPoly : IsWeierstrassOfOrder 2 diagCharTwoPoly := by
  refine isWeierstrassOfOrder_X_pow_add (by norm_num) ?_
  rw [Polynomial.natDegree_C]
  norm_num

/-- `(Polynomial.derivative^[1] diagCharTwoPoly) = 0` in `(ZMod 2)[x][z]`. -/
theorem derivative_diagCharTwoPoly_eq_zero :
    Polynomial.derivative^[1] diagCharTwoPoly = 0 := by
  change Polynomial.derivative diagCharTwoPoly = 0
  dsimp [diagCharTwoPoly]
  rw [Polynomial.derivative_add, Polynomial.derivative_X_sq, Polynomial.derivative_C,
    two_eq_zero_mv_charTwo, Polynomial.C_0, zero_mul, add_zero]

private theorem diagCharTwoMv_eq :
    diagCharTwoMv = MvPolynomial.X none ^ 2 + MvPolynomial.X (some ()) ^ 2 := by
  dsimp [diagCharTwoMv, diagCharTwoPoly]
  simp

private theorem diagCharTwoMv_eq_add_sq :
    diagCharTwoMv = (MvPolynomial.X none + MvPolynomial.X (some ())) ^ 2 := by
  rw [diagCharTwoMv_eq]
  have hexp : (MvPolynomial.X (none : Option Unit) + MvPolynomial.X (some ()) :
      MvPolynomial (Option Unit) (ZMod 2)) ^ 2 =
      MvPolynomial.X none ^ 2 + 2 * (MvPolynomial.X none * MvPolynomial.X (some ())) +
        MvPolynomial.X (some ()) ^ 2 := by ring
  rw [hexp, two_eq_zero_mv_charTwo, zero_mul, add_zero]

/-- ALL first-order partial derivatives (`∂_z` and `∂_x`) of `diagCharTwoMv` are identically `0`. -/
theorem pderiv_diagCharTwoMv_eq_zero (v : Option Unit) :
    MvPolynomial.pderiv v diagCharTwoMv = 0 := by
  rw [diagCharTwoMv_eq, map_add, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_pow]
  simp [two_eq_zero_mv_charTwo]

/-- The rational order-`≥ 2` singular locus of `⟨z^2 + x^2⟩` over `ZMod 2` is `{z + x = 0}`. -/
theorem ratSingLocus_diagCharTwoMv_eq :
    ratSingLocus (Ideal.span {diagCharTwoMv}) 2 =
      { pt : Option Unit → ZMod 2 | pt none + pt (some ()) = 0 } := by
  let L : MvPolynomial (Option Unit) (ZMod 2) := MvPolynomial.X none + MvPolynomial.X (some ())
  ext pt
  change pt ∈ ratSingLocus (Ideal.span {diagCharTwoMv}) 2 ↔ pt none + pt (some ()) = 0
  rw [ratSingLocus_span_singleton, diagCharTwoMv_eq_add_sq, MvPolynomial.orderAt_pow]
  refine ⟨fun hord ↦ ?_, fun hsum ↦ ?_⟩
  · have hpos : 0 < L.orderAt pt := by
      by_contra hnp
      rw [le_antisymm (not_lt.mp hnp) zero_le, smul_zero] at hord
      norm_num at hord
    simpa [L] using MvPolynomial.orderAt_pos_iff.mp hpos
  · have hpos : (1 : ℕ∞) ≤ L.orderAt pt := by
      rw [Order.one_le_iff_pos, MvPolynomial.orderAt_pos_iff]
      simpa [L] using hsum
    exact (by norm_num : (2 : ℕ∞) = 2 • (1 : ℕ∞)).trans_le (nsmul_le_nsmul_right hpos 2)

/-- Because `∂_z G_diag = 0`, the first transverse derivative ideal collapses to `⟨G_diag⟩`. -/
theorem zDerivIdeal_diagCharTwoMv_eq :
    zDerivIdeal 1 (Ideal.span {diagCharTwoMv}) = Ideal.span {diagCharTwoMv} := by
  refine le_antisymm ?_ (le_zDerivIdeal 1 _)
  rw [zDerivIdeal, Ideal.span_le]
  rintro Q ⟨j, hj, P, hP, rfl⟩
  interval_cases j
  · exact hP
  · rw [Ideal.mem_span_singleton] at hP
    rcases hP with ⟨R, rfl⟩
    change MvPolynomial.pderiv none (diagCharTwoMv * R) ∈ Ideal.span {diagCharTwoMv}
    rw [MvPolynomial.pderiv_mul, pderiv_diagCharTwoMv_eq_zero, zero_mul, zero_add]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))

/-- **No Linear Maximal Contact in Characteristic `2`**: every nonzero polynomial
`h ∈ span {G_diag, ∂_z G_diag, ∂_x G_diag} = ⟨z^2 + x^2⟩` has total degree at least `2`. -/
theorem two_le_totalDegree_of_mem_span_diagCharTwoMv
    {h : MvPolynomial (Option Unit) (ZMod 2)}
    (hh : h ∈ Ideal.span {diagCharTwoMv,
      MvPolynomial.pderiv none diagCharTwoMv,
      MvPolynomial.pderiv (some ()) diagCharTwoMv})
    (hne : h ≠ 0) :
    2 ≤ h.totalDegree := by
  rw [pderiv_diagCharTwoMv_eq_zero none, pderiv_diagCharTwoMv_eq_zero (some ())] at hh
  have hspan : Ideal.span ({diagCharTwoMv, 0, 0} : Set (MvPolynomial (Option Unit) (ZMod 2))) =
      Ideal.span {diagCharTwoMv} := by
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_mono (fun _ hp ↦ Or.inl hp))
    rintro p (rfl | rfl | rfl)
    · exact Ideal.subset_span (Set.mem_singleton _)
    · exact Ideal.zero_mem _
    · exact Ideal.zero_mem _
  rw [hspan, Ideal.mem_span_singleton] at hh
  rcases hh with ⟨q, rfl⟩
  have hQ_ne : MvPolynomial.optionEquivLeft (ZMod 2) Unit q ≠ 0 :=
    (EmbeddingLike.map_ne_zero_iff (f := MvPolynomial.optionEquivLeft (ZMod 2) Unit)).mpr
      (right_ne_zero_of_mul hne)
  have hmonic : (MvPolynomial.optionEquivLeft (ZMod 2) Unit diagCharTwoMv).Monic := by
    simpa [diagCharTwoMv] using isWeierstrassOfOrder_diagCharTwoPoly.2.1
  have hdeg_diag : (MvPolynomial.optionEquivLeft (ZMod 2) Unit diagCharTwoMv).natDegree = 2 := by
    simpa [diagCharTwoMv] using isWeierstrassOfOrder_diagCharTwoPoly.2.2
  have hdeg_none : 2 ≤ (diagCharTwoMv * q).degreeOf none := by
    rw [← MvPolynomial.natDegree_optionEquivLeft (ZMod 2), map_mul,
      hmonic.natDegree_mul' hQ_ne, hdeg_diag]
    exact Nat.le_add_right 2 _
  exact hdeg_none.trans (MvPolynomial.degreeOf_le_totalDegree (diagCharTwoMv * q) none)

/-- **Sharpness of Characteristic Zero**: `MaximalContactHypersurface` for `(⟨z^2 + x^2⟩, 2)` over
`ZMod 2` is empty despite `diagCharTwoPoly` being a Weierstrass polynomial of order `2`. -/
theorem isEmpty_maximalContactHypersurface_diagCharTwoMv :
    IsEmpty (MaximalContactHypersurface Unit (ZMod 2) (Ideal.span {diagCharTwoMv}) 2) := by
  refine ⟨fun D ↦ ?_⟩
  have hmem := D.carrier_mem_zDerivIdeal
  change D.carrier ∈ zDerivIdeal 1 (Ideal.span {diagCharTwoMv}) at hmem
  rw [zDerivIdeal_diagCharTwoMv_eq, Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨q, hq⟩
  have hpderiv := D.pderiv_none_carrier
  rw [hq, MvPolynomial.pderiv_mul, pderiv_diagCharTwoMv_eq_zero, zero_mul, zero_add] at hpderiv
  have heval := congrArg (MvPolynomial.eval (0 : Option Unit → ZMod 2)) hpderiv
  have hdiag0 : MvPolynomial.eval (0 : Option Unit → ZMod 2) diagCharTwoMv = 0 := by
    simp [diagCharTwoMv_eq]
  rw [map_mul, hdiag0, zero_mul, map_one] at heval
  exact zero_ne_one heval

end CharTwoObstruction

end AlgebraicGeometry.MaximalContactBlowup.TschirnhausContact
