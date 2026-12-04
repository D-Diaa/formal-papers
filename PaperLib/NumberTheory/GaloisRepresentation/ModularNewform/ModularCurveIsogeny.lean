module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveSpan

import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ZSMul
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.DivisionValues
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Weighted

/-!
# Meromorphic $\ell$-Torsion Coordinates on `X1Upper1` and Deck Equivariance

Over the intermediate Galois cover $X(\Gamma_1(L) \cap \Gamma^1(\ell))$ of $X_1(L; \ell)$, this
module constructs the canonical Tate normal form variable change `tateVarChange`, proves the
complex uniformization `exists_smul_triple_eq_uhp` for triples $(E, P, Q)$ of orders $(L, \ell)$,
constructs the meromorphic $\ell$-torsion coordinates `(xQFunc, yQFunc)` on `tateCurveUpper1 L ℓ`,
computes the exact orders of `meromorphicPointP` and `meromorphicPointQ`, and proves
$(\mathbb{Z}/\ell\mathbb{Z})^\times$-equivariance under `upper1DeckAut`.

All results are proved under standard Lean axioms.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Springer, 2005, §§1.5, 5.2, 7.7.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Springer, 2009, Chapter III.
-/

public noncomputable section

open Complex CongruenceSubgroup Filter Function IsDedekindDomain Matrix Matrix.SpecialLinearGroup
  MulAction OnePoint PeriodPair Polynomial Set Subgroup Subgroup.CompactifiedQuotient TauCeti
  TauCeti.AlgebraicGeometry TauCeti.EisensteinSeries TauCeti.Fuchsian TauCeti.ModularGroup
  UpperHalfPlane WeierstrassCurve
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveModel
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveHecke
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveVelu
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveSpan
open scoped Manifold MatrixGroups ModularForm Pointwise Topology WithZero
open scoped PaperLib.GaloisRepresentation.ModularNewform.ModularCurveModel
open scoped PaperLib.GaloisRepresentation.ModularNewform.ModularCurveHecke
open scoped PaperLib.GaloisRepresentation.ModularNewform.ModularCurveSpan

namespace PaperLib.GaloisRepresentation.ModularNewform.ModularCurveIsogeny

/-! ### Section 1: Tate Normal Form Variable Change and Complex $\ell$-Torsion Point -/

section ComplexTorsion

private lemma tateNormalForm_isElliptic_of_uhp {L : ℕ} (hL : 4 ≤ L) (z : ℍ) :
    (tateNormalForm (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.1
      (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.2).IsElliptic := by
  obtain ⟨_, hmem⟩ := (PointedWeierstrassCurve.mem_tateNormalFormExactOrder_iff).mp
    (tateNormalFormCoeffs_pointedWeierstrassCurve_mem_tateNormalFormExactOrder hL z)
  simpa using ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp hmem).1

private lemma nsmul_weierstrassPoint_one_div_ne_zero {L : ℕ} (hL : 4 ≤ L) (z : ℍ) {k : ℕ}
    (hk0 : k ≠ 0) (hkL : k < L) :
    k • z.periodPair.weierstrassPoint (1 / L) ≠ 0 := by
  have : NeZero L := ⟨by omega⟩
  exact nsmul_ne_zero_of_lt_addOrderOf hk0 (by rw [addOrderOf_weierstrassPoint_one_div]; exact hkL)

private lemma evalEval_ψ₂_one_div_ne_zero {L : ℕ} (hL : 4 ≤ L) (z : ℍ) :
    z.periodPair.weierstrassCurve.ψ₂.evalEval
      (℘[z.periodPair] (1 / L)) (℘'[z.periodPair] (1 / L) / 2) ≠ 0 := by
  have h1 : (1 / (L : ℂ)) ∉ z.periodPair.lattice := by
    rw [← PeriodPair.weierstrassPoint_eq_zero_iff]
    simpa using nsmul_weierstrassPoint_one_div_ne_zero hL z (k := 1) one_ne_zero (by omega)
  have hns := z.periodPair.nonsingular_weierstrassP h1
  have h2 := nsmul_weierstrassPoint_one_div_ne_zero hL z (k := 2) (by omega) (by omega)
  rw [z.periodPair.weierstrassPoint_of_notMem h1] at h2
  exact (WeierstrassCurve.evalEval_ψ₂_eq_zero_iff_nsmul_eq_zero _ hns).not.mpr h2

private lemma eval_Ψ₃_one_div_ne_zero {L : ℕ} (hL : 4 ≤ L) (z : ℍ) :
    z.periodPair.weierstrassCurve.Ψ₃.eval (℘[z.periodPair] (1 / L)) ≠ 0 := by
  have h1 : (1 / (L : ℂ)) ∉ z.periodPair.lattice := by
    rw [← PeriodPair.weierstrassPoint_eq_zero_iff]
    simpa using nsmul_weierstrassPoint_one_div_ne_zero hL z (k := 1) one_ne_zero (by omega)
  have hns := z.periodPair.nonsingular_weierstrassP h1
  have h3 := nsmul_weierstrassPoint_one_div_ne_zero hL z (k := 3) (by omega) (by omega)
  rw [z.periodPair.weierstrassPoint_of_notMem h1] at h3
  exact (WeierstrassCurve.eval_Ψ₃_eq_zero_iff_nsmul_eq_zero _ hns).not.mpr h3

/-- The unique change of variables carrying `(E_z, 1/L)` to its Tate normal form. -/
def tateVarChange {L : ℕ} (hL : 4 ≤ L) (z : ℍ) : VariableChange ℂ :=
  WeierstrassCurve.toTateNormalForm
    (evalEval_ψ₂_one_div_ne_zero hL z).isUnit (eval_Ψ₃_one_div_ne_zero hL z).isUnit

theorem tateVarChange_smul_pointed {L : ℕ} (hL : 4 ≤ L) (z : ℍ) :
    ∃ hb : (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.2 ≠ 0,
      tateVarChange hL z • z.pointedWeierstrassCurve L =
        PointedWeierstrassCurve.tateNormalForm
          (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.1 hb := by
  have h2 : 2 • (z.pointedWeierstrassCurve L).point ≠ 0 := by
    rw [UpperHalfPlane.pointedWeierstrassCurve_def]
    exact nsmul_weierstrassPoint_one_div_ne_zero hL z (k := 2) (by omega) (by omega)
  have h3 : 3 • (z.pointedWeierstrassCurve L).point ≠ 0 := by
    rw [UpperHalfPlane.pointedWeierstrassCurve_def]
    exact nsmul_weierstrassPoint_one_div_ne_zero hL z (k := 3) (by omega) (by omega)
  obtain ⟨hb, _, _, _⟩ :=
    PointedWeierstrassCurve.existsUnique_smul_eq_tateNormalForm (z.pointedWeierstrassCurve L) h2 h3
  have h1 : (1 / (L : ℂ)) ∉ z.periodPair.lattice := by
    rw [← PeriodPair.weierstrassPoint_eq_zero_iff]
    simpa using nsmul_weierstrassPoint_one_div_ne_zero hL z (k := 1) one_ne_zero (by omega)
  have hns := z.periodPair.nonsingular_weierstrassP h1
  have hsmul : tateVarChange hL z • z.periodPair.weierstrassCurve =
      tateNormalForm (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.1
        (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.2 := by
    have hEq := WeierstrassCurve.toTateNormalForm_smul
      (evalEval_ψ₂_one_div_ne_zero hL z).isUnit (eval_Ψ₃_one_div_ne_zero hL z).isUnit hns.1
    rw [tateVarChange, hEq]
    have hcoeff : (z.pointedWeierstrassCurve L).tateNormalFormCoeffs =
        (⟨z.periodPair.weierstrassCurve, .some (℘[z.periodPair] (1 / L))
          (℘'[z.periodPair] (1 / L) / 2) hns⟩ : PointedWeierstrassCurve ℂ).tateNormalFormCoeffs :=
      congrArg PointedWeierstrassCurve.tateNormalFormCoeffs
        (by rw [pointedWeierstrassCurve_def, z.periodPair.weierstrassPoint_of_notMem h1])
    rw [hcoeff, PointedWeierstrassCurve.tateNormalFormCoeffs_mk_some]
    congr 1 <;> simp [toTateNormalForm_s, Units.val_inv_eq_inv_val]
  refine ⟨hb, ?_⟩
  conv_lhs => rw [pointedWeierstrassCurve_def, z.periodPair.weierstrassPoint_of_notMem h1]
  rw [PointedWeierstrassCurve.tateNormalForm_def,
    PointedWeierstrassCurve.smul_mk_some_eq_mk_some_iff]
  exact ⟨hsmul, by simp [tateVarChange], by simp [tateVarChange]⟩

theorem tateVarChange_smul_curve {L : ℕ} (hL : 4 ≤ L) (z : ℍ) :
    tateVarChange hL z • z.periodPair.weierstrassCurve =
      tateNormalForm (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.1
        (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.2 := by
  obtain ⟨_, h⟩ := tateVarChange_smul_pointed hL z
  simpa using congrArg PointedWeierstrassCurve.curve h

theorem tateVarChange_mul_rescaling {L : ℕ} (hL : 4 ≤ L) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 L)
    (z : ℍ) :
    tateVarChange hL (γ • z) *
      (⟨(Units.mk0 _ (denom_ne_zero γ z))⁻¹, 0, 0, 0⟩ : VariableChange ℂ) =
      tateVarChange hL z := by
  have : NeZero L := ⟨by omega⟩
  obtain ⟨-, h11, h10⟩ := (Gamma1_mem L γ).mp hγ
  have hD : z.periodPair.weierstrassPoint (1 / L) =
      z.periodPair.weierstrassPoint (denom γ z / L) := by
    rw [PeriodPair.weierstrassPoint_eq_weierstrassPoint_iff]
    convert div_mem_lattice_periodPair_of_intCast_comp_eq_zero (N := L)
      (b := ![-γ 1 0, 1 - γ 1 1]) z (by ext i; fin_cases i <;> simp [h10, h11]) using 1
    simp only [ModularGroup.denom_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; push_cast; ring
  have hres : (⟨(Units.mk0 _ (denom_ne_zero γ z))⁻¹, 0, 0, 0⟩ : VariableChange ℂ) •
      z.pointedWeierstrassCurve L = (γ • z).pointedWeierstrassCurve L := by
    rw [pointedWeierstrassCurve_def z, hD, smul_mk_weierstrassPoint_denom_div]
  obtain ⟨hb, h1⟩ := tateVarChange_smul_pointed hL z
  obtain ⟨hb', h2⟩ := tateVarChange_smul_pointed hL (γ • z)
  have hcoeff : ((γ • z).pointedWeierstrassCurve L).tateNormalFormCoeffs =
      (z.pointedWeierstrassCurve L).tateNormalFormCoeffs :=
    tateNormalFormCoeffs_pointedWeierstrassCurve_smul_of_mem hγ z
  have h2' : (tateVarChange hL (γ • z) *
      (⟨(Units.mk0 _ (denom_ne_zero γ z))⁻¹, 0, 0, 0⟩ : VariableChange ℂ)) •
      z.pointedWeierstrassCurve L =
      PointedWeierstrassCurve.tateNormalForm
        (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.1 hb := by
    rw [mul_smul, hres, h2]
    have hext : ∀ {a₁ a₂ b₁ b₂ : ℂ} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0), a₁ = a₂ → b₁ = b₂ →
        PointedWeierstrassCurve.tateNormalForm a₁ hb₁ =
          PointedWeierstrassCurve.tateNormalForm a₂ hb₂ := by
      rintro a _ b _ _ _ rfl rfl; rfl
    exact hext hb' hb (congrArg Prod.fst hcoeff) (congrArg Prod.snd hcoeff)
  have h2p : 2 • (z.pointedWeierstrassCurve L).point ≠ 0 := by
    rw [UpperHalfPlane.pointedWeierstrassCurve_def]
    exact nsmul_weierstrassPoint_one_div_ne_zero hL z (k := 2) (by omega) (by omega)
  have h3p : 3 • (z.pointedWeierstrassCurve L).point ≠ 0 := by
    rw [UpperHalfPlane.pointedWeierstrassCurve_def]
    exact nsmul_weierstrassPoint_one_div_ne_zero hL z (k := 3) (by omega) (by omega)
  obtain ⟨_, _, _, huniq⟩ :=
    PointedWeierstrassCurve.existsUnique_smul_eq_tateNormalForm (z.pointedWeierstrassCurve L)
      h2p h3p
  exact (huniq _ h2').trans (huniq _ h1).symm

/-- The $\ell$-torsion point $z/\ell$ transported to the Tate normal form of $(E_z, 1/L)$. -/
def tatePointQ {L ℓ : ℕ} (hL : 4 ≤ L) (z : ℍ) :
    (tateNormalForm (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.1
      (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.2).toAffine.Point :=
  Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point)
      (tateVarChange_smul_curve hL z))
    ((Affine.Point.equivVariableChange z.periodPair.weierstrassCurve (tateVarChange hL z)).symm
      (z.periodPair.weierstrassPoint ((z : ℂ) / (ℓ : ℂ))))

theorem tatePointQ_eq {L ℓ : ℕ} (hL : 4 ≤ L) (z : ℍ) :
    tatePointQ (L := L) (ℓ := ℓ) hL z =
      Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point)
          (tateVarChange_smul_curve hL z))
        ((Affine.Point.equivVariableChange z.periodPair.weierstrassCurve (tateVarChange hL z)).symm
          (z.periodPair.weierstrassPoint ((z : ℂ) / (ℓ : ℂ)))) := by rfl

theorem addOrderOf_tatePointQ {L ℓ : ℕ} (hL : 4 ≤ L) (hℓ : 2 ≤ ℓ) (z : ℍ) :
    addOrderOf (tatePointQ (L := L) (ℓ := ℓ) hL z) = ℓ := by
  have h1 : addOrderOf (z.periodPair.weierstrassPoint ((z : ℂ) / (ℓ : ℂ))) = ℓ := by
    refine (addOrderOf_eq_iff (by omega)).mpr ⟨?_, fun m hmℓ hm0 hmz ↦ ?_⟩
    · rw [PeriodPair.nsmul_weierstrassPoint, PeriodPair.weierstrassPoint_eq_zero_iff]
      have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [mul_div_cancel₀ _ hℓC]
      exact UpperHalfPlane.periodPair_ω₁ z ▸ z.periodPair.ω₁_mem_lattice
    · rw [PeriodPair.nsmul_weierstrassPoint, PeriodPair.weierstrassPoint_eq_zero_iff] at hmz
      obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hmz
      simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one] at hab
      have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h1' : (m : ℂ) * (z : ℂ) = (ℓ : ℂ) * ((a : ℂ) * (z : ℂ) + (b : ℂ)) := by
        calc (m : ℂ) * (z : ℂ) = (ℓ : ℂ) * ((m : ℂ) * ((z : ℂ) / (ℓ : ℂ))) := by field_simp [hℓC]
          _ = (ℓ : ℂ) * ((a : ℂ) * (z : ℂ) + (b : ℂ)) := by rw [hab]
      have him := congrArg Complex.im h1'
      simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, Complex.add_im,
        Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero] at him
      have hm1 : (m : ℝ) = (ℓ : ℝ) * (a : ℝ) :=
        mul_right_cancel₀ (show (z : ℂ).im ≠ 0 from z.im_pos.ne') (by linear_combination him)
      have hmZ : (m : ℤ) = (ℓ : ℤ) * a := by exact_mod_cast hm1
      have hle := Int.le_of_dvd (by exact_mod_cast hm0) ⟨a, hmZ⟩
      omega
  have hcast_ord : ∀ {E₁ E₂ : WeierstrassCurve ℂ} (h : E₁ = E₂) (P : E₁.toAffine.Point),
      addOrderOf (Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) h) P) =
        addOrderOf P := by rintro E _ rfl P; rfl
  rw [tatePointQ, hcast_ord (tateVarChange_smul_curve hL z),
    ← Affine.Point.coe_addEquivVariableChange_symm, AddEquiv.addOrderOf_eq, h1]

/-- The affine $x$-coordinate on $\mathbb{H}$ of the $\ell$-torsion point `tatePointQ`. -/
def xQUhp (L ℓ : ℕ) (hL : 4 ≤ L) (z : ℍ) : ℂ :=
  Affine.Point.xCoord (tatePointQ (L := L) (ℓ := ℓ) hL z)

/-- The affine $y$-coordinate on $\mathbb{H}$ of the $\ell$-torsion point `tatePointQ`. -/
def yQUhp (L ℓ : ℕ) (hL : 4 ≤ L) (z : ℍ) : ℂ :=
  Affine.Point.yCoord (tatePointQ (L := L) (ℓ := ℓ) hL z)

theorem tatePointQ_eq_some {L ℓ : ℕ} (hL : 4 ≤ L) (hℓ : 2 ≤ ℓ) (z : ℍ) :
    ∃ hns : (tateNormalForm (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.1
      (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.2).toAffine.Nonsingular
        (xQUhp L ℓ hL z) (yQUhp L ℓ hL z),
      tatePointQ (L := L) (ℓ := ℓ) hL z = .some (xQUhp L ℓ hL z) (yQUhp L ℓ hL z) hns := by
  have hne0 : tatePointQ (L := L) (ℓ := ℓ) hL z ≠ 0 := by
    intro h0
    have hord := addOrderOf_tatePointQ hL hℓ z
    rw [h0, addOrderOf_zero] at hord; omega
  cases hQ : tatePointQ (L := L) (ℓ := ℓ) hL z with
  | zero => exact (hne0 hQ).elim
  | some x y hns =>
    have hx : xQUhp L ℓ hL z = x := by simp [xQUhp, hQ]
    have hy : yQUhp L ℓ hL z = y := by simp [yQUhp, hQ]
    exact ⟨hx ▸ hy ▸ hns, by subst hx hy; rfl⟩

private lemma z_div_ell_notMem_lattice {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (z : ℍ) :
    ((z : ℂ) / (ℓ : ℂ)) ∉ z.periodPair.lattice := by
  rw [← PeriodPair.weierstrassPoint_eq_zero_iff]
  intro h0
  have hord := addOrderOf_tatePointQ (L := 4) (ℓ := ℓ) le_rfl hℓ z
  have hQ0 : tatePointQ (L := 4) (ℓ := ℓ) le_rfl z = 0 := by
    rw [tatePointQ, h0, ← Affine.Point.coe_addEquivVariableChange_symm, map_zero]
    have hcz : ∀ {E₁ E₂ : WeierstrassCurve ℂ} (h : E₁ = E₂),
        Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) h)
          (0 : E₁.toAffine.Point) = 0 := by rintro E _ rfl; rfl
    exact hcz (tateVarChange_smul_curve (L := 4) le_rfl z)
  rw [hQ0, addOrderOf_zero] at hord; omega

private lemma xQUhp_yQUhp_formula {L ℓ : ℕ} (hL : 4 ≤ L) (hℓ : 2 ≤ ℓ) (z : ℍ) :
    let V := tateVarChange hL z
    xQUhp L ℓ hL z = (V.u⁻¹ : ℂ) ^ 2 * (℘[z.periodPair] ((z : ℂ) / (ℓ : ℂ)) - V.r) ∧
    yQUhp L ℓ hL z = (V.u⁻¹ : ℂ) ^ 3 *
      (℘'[z.periodPair] ((z : ℂ) / (ℓ : ℂ)) / 2 - V.t -
        V.s * (℘[z.periodPair] ((z : ℂ) / (ℓ : ℂ)) - V.r)) := by
  intro V
  have hnot := z_div_ell_notMem_lattice hℓ z
  have hE := tateVarChange_smul_curve hL z
  have hx_cast : ∀ {E₁ E₂ : WeierstrassCurve ℂ} (h : E₁ = E₂) (P : E₁.toAffine.Point),
      Affine.Point.xCoord (Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) h)
        P) = Affine.Point.xCoord P := by rintro E _ rfl P; rfl
  have hy_cast : ∀ {E₁ E₂ : WeierstrassCurve ℂ} (h : E₁ = E₂) (P : E₁.toAffine.Point),
      Affine.Point.yCoord (Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) h)
        P) = Affine.Point.yCoord P := by rintro E _ rfl P; rfl
  constructor
  · rw [xQUhp, tatePointQ, hx_cast hE, z.periodPair.weierstrassPoint_of_notMem hnot,
      Affine.Point.equivVariableChange_symm_some]
    simp only [Affine.Point.xCoord_some, VariableChange.inv_def, Units.val_inv_eq_inv_val, V]
    ring
  · rw [yQUhp, tatePointQ, hy_cast hE, z.periodPair.weierstrassPoint_of_notMem hnot,
      Affine.Point.equivVariableChange_symm_some]
    simp only [Affine.Point.yCoord_some, VariableChange.inv_def, Units.val_inv_eq_inv_val, V]
    ring

private lemma mdifferentiable_xQUhp_yQUhp {L ℓ : ℕ} (hL : 4 ≤ L) (hℓ : 2 ≤ ℓ) :
    MDiff (xQUhp L ℓ hL) ∧ MDiff (yQUhp L ℓ hL) := by
  have hwpL : MDiff fun z : ℍ ↦ ℘[z.periodPair] (1 / (L : ℂ)) := by
    simpa using mdifferentiable_weierstrassP_periodPair_div (N := L) ![0, 1]
  have hdwpL : MDiff fun z : ℍ ↦ ℘'[z.periodPair] (1 / (L : ℂ)) := by
    simpa using mdifferentiable_derivWeierstrassP_periodPair_div (N := L) ![0, 1]
  have hwpQ : MDiff fun z : ℍ ↦ ℘[z.periodPair] ((z : ℂ) / (ℓ : ℂ)) := by
    simpa using mdifferentiable_weierstrassP_periodPair_div (N := ℓ) ![1, 0]
  have hdwpQ : MDiff fun z : ℍ ↦ ℘'[z.periodPair] ((z : ℂ) / (ℓ : ℂ)) := by
    simpa using mdifferentiable_derivWeierstrassP_periodPair_div (N := ℓ) ![1, 0]
  have hg2 : MDiff fun z : ℍ ↦ z.periodPair.g₂ := mdifferentiable_g₂_periodPair
  have hg3 : MDiff fun z : ℍ ↦ z.periodPair.g₃ := mdifferentiable_g₃_periodPair
  have hΨ₃ : MDiff fun z : ℍ ↦ z.periodPair.weierstrassCurve.Ψ₃.eval (℘[z.periodPair] (1 / L)) := by
    have h (z : ℍ) : z.periodPair.weierstrassCurve.Ψ₃.eval (℘[z.periodPair] (1 / L)) =
        3 * ℘[z.periodPair] (1 / L) ^ 4 - 3 / 2 * z.periodPair.g₂ * ℘[z.periodPair] (1 / L) ^ 2 -
          3 * z.periodPair.g₃ * ℘[z.periodPair] (1 / L) - z.periodPair.g₂ ^ 2 / 16 := by
      simp [WeierstrassCurve.eval_Ψ₃]; ring
    rw [funext h]
    exact (((mdifferentiable_const.mul (hwpL.pow 4)).sub
      ((mdifferentiable_const.mul hg2).mul (hwpL.pow 2))).sub
        ((mdifferentiable_const.mul hg3).mul hwpL)).sub
          ((hg2.pow 2).div mdifferentiable_const fun _ ↦ by norm_num)
  have hψ₂_eq (z : ℍ) : z.periodPair.weierstrassCurve.ψ₂.evalEval
      (℘[z.periodPair] (1 / L)) (℘'[z.periodPair] (1 / L) / 2) = ℘'[z.periodPair] (1 / L) := by
    simp [WeierstrassCurve.evalEval_ψ₂_of_isCharNeTwoNF]; ring
  have hdwpL_ne (z : ℍ) : ℘'[z.periodPair] (1 / (L : ℂ)) ≠ 0 :=
    derivWeierstrassP_periodPair_one_div_ne_zero (by omega) z
  have huinv : MDiff fun z : ℍ ↦ ((tateVarChange hL z).u⁻¹ : ℂ) := by
    have h (z : ℍ) : ((tateVarChange hL z).u⁻¹ : ℂ) =
        z.periodPair.weierstrassCurve.Ψ₃.eval (℘[z.periodPair] (1 / L)) /
          ℘'[z.periodPair] (1 / L) ^ 3 := by
      rw [tateVarChange, toTateNormalForm_u, Units.val_inv_eq_inv_val, inv_inv, Units.val_mul,
        Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, IsUnit.unit_spec, IsUnit.unit_spec,
        hψ₂_eq, inv_pow, ← div_eq_mul_inv]
    rw [funext h]
    exact hΨ₃.div (hdwpL.pow 3) fun z ↦ pow_ne_zero 3 (hdwpL_ne z)
  have hs : MDiff fun z : ℍ ↦ (tateVarChange hL z).s := by
    have h (z : ℍ) : (tateVarChange hL z).s =
        (-z.periodPair.g₂ / 4 + 3 * ℘[z.periodPair] (1 / L) ^ 2) / ℘'[z.periodPair] (1 / L) := by
      rw [tateVarChange, toTateNormalForm_s]
      simp only [Units.val_inv_eq_inv_val, IsUnit.unit_spec, hψ₂_eq,
        PeriodPair.weierstrassCurve_a₁, PeriodPair.weierstrassCurve_a₂,
        PeriodPair.weierstrassCurve_a₄]
      ring
    rw [funext h]
    exact ((hg2.neg.div mdifferentiable_const fun _ ↦ by norm_num).add
      (mdifferentiable_const.mul (hwpL.pow 2))).div hdwpL hdwpL_ne
  constructor
  · have h : xQUhp L ℓ hL = fun z : ℍ ↦ ((tateVarChange hL z).u⁻¹ : ℂ) ^ 2 *
        (℘[z.periodPair] ((z : ℂ) / (ℓ : ℂ)) - ℘[z.periodPair] (1 / L)) :=
      funext fun z ↦ by simpa [tateVarChange] using (xQUhp_yQUhp_formula hL hℓ z).1
    rw [h]
    exact (huinv.pow 2).mul (hwpQ.sub hwpL)
  · have h : yQUhp L ℓ hL = fun z : ℍ ↦ ((tateVarChange hL z).u⁻¹ : ℂ) ^ 3 *
        (℘'[z.periodPair] ((z : ℂ) / (ℓ : ℂ)) / 2 - ℘'[z.periodPair] (1 / L) / 2 -
          (tateVarChange hL z).s *
            (℘[z.periodPair] ((z : ℂ) / (ℓ : ℂ)) - ℘[z.periodPair] (1 / L))) :=
      funext fun z ↦ by simpa [tateVarChange] using (xQUhp_yQUhp_formula hL hℓ z).2
    rw [h]
    exact (huinv.pow 3).mul (((hdwpQ.div mdifferentiable_const fun _ ↦ by norm_num).sub
      (hdwpL.div mdifferentiable_const fun _ ↦ by norm_num)).sub (hs.mul (hwpQ.sub hwpL)))

theorem tatePointQ_smul_gamma1Upper0 {L ℓ : ℕ} (hL : 4 ≤ L) [NeZero ℓ] {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma1Upper0 L ℓ) (z : ℍ) :
    Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point)
        (by rw [tateNormalFormCoeffs_pointedWeierstrassCurve_smul_of_mem hγ.1 z]))
      (tatePointQ (L := L) (ℓ := ℓ) hL (γ • z)) =
      (γ 0 0 : ℤ) • tatePointQ (L := L) (ℓ := ℓ) hL z := by
  have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  obtain ⟨k, hk⟩ := hγ.2
  have hlat := lattice_periodPair_smul γ z
  have hpt_of_eq : ∀ {X Y : PointedWeierstrassCurve ℂ} (h : X = Y),
      Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point)
        (congrArg PointedWeierstrassCurve.curve h)) X.point = Y.point := by
    rintro X _ rfl; rfl
  let Rγ : VariableChange ℂ := ⟨(Units.mk0 _ (denom_ne_zero γ z))⁻¹, 0, 0, 0⟩
  have hsm_Q : Rγ • (⟨z.periodPair.weierstrassCurve,
      (γ 0 0 : ℤ) • z.periodPair.weierstrassPoint ((z : ℂ) / (ℓ : ℂ))⟩ :
      PointedWeierstrassCurve ℂ) =
      ⟨(γ • z).periodPair.weierstrassCurve,
        (γ • z).periodPair.weierstrassPoint (((γ • z : ℍ) : ℂ) / (ℓ : ℂ))⟩ := by
    have hsm := PeriodPair.smul_mk_weierstrassPoint hlat
      (((γ 0 0 : ℤ) : ℂ) * ((z : ℂ) / (ℓ : ℂ)))
    have hzsm : z.periodPair.weierstrassPoint (((γ 0 0 : ℤ) : ℂ) * ((z : ℂ) / (ℓ : ℂ))) =
        (γ 0 0 : ℤ) • z.periodPair.weierstrassPoint ((z : ℂ) / (ℓ : ℂ)) := by
      simpa [zsmul_eq_mul] using map_zsmul z.periodPair.weierstrassPointHom (γ 0 0 : ℤ)
        ((z : ℂ) / (ℓ : ℂ))
    rw [hzsm] at hsm
    refine hsm.trans ?_
    rw [PointedWeierstrassCurve.mk_inj, PeriodPair.weierstrassPoint_eq_weierstrassPoint_iff]
    have hnum : (((γ • z : ℍ) : ℂ)) =
        (((γ 0 0 : ℤ) : ℂ) * (z : ℂ) + ((γ 0 1 : ℤ) : ℂ)) / denom γ z := by
      simpa [ModularGroup.denom_apply] using
        congrArg UpperHalfPlane.coe (UpperHalfPlane.specialLinearGroup_apply γ z)
    have hdiff : (((Units.mk0 _ (denom_ne_zero γ z))⁻¹ : ℂˣ) : ℂ) *
        (((γ 0 0 : ℤ) : ℂ) * ((z : ℂ) / (ℓ : ℂ))) -
        (((γ • z : ℍ) : ℂ) / (ℓ : ℂ)) =
        (-k : ℂ) * (denom γ z)⁻¹ := by
      rw [hnum, hk, Units.val_inv_eq_inv_val, Units.val_mk0]; push_cast
      field_simp [hℓC, denom_ne_zero γ z]; ring
    rw [hdiff, hlat]
    refine PeriodPair.mem_lattice.mpr ⟨0, -k, ?_⟩
    simp [UpperHalfPlane.periodPair_ω₂, Units.val_inv_eq_inv_val, mul_comm]
  have hmulV := tateVarChange_mul_rescaling hL hγ.1 z
  have hsm_all : tateVarChange hL (γ • z) • (⟨(γ • z).periodPair.weierstrassCurve,
        (γ • z).periodPair.weierstrassPoint (((γ • z : ℍ) : ℂ) / (ℓ : ℂ))⟩ :
        PointedWeierstrassCurve ℂ) =
      tateVarChange hL z • (⟨z.periodPair.weierstrassCurve,
        (γ 0 0 : ℤ) • z.periodPair.weierstrassPoint ((z : ℂ) / (ℓ : ℂ))⟩ :
        PointedWeierstrassCurve ℂ) := by
    rw [← hsm_Q, ← mul_smul, hmulV]
  have hpt_all := hpt_of_eq hsm_all
  have hcast_eq :
      Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point)
          (by rw [tateNormalFormCoeffs_pointedWeierstrassCurve_smul_of_mem hγ.1 z]))
        (tatePointQ (L := L) (ℓ := ℓ) hL (γ • z)) =
      Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point)
          (tateVarChange_smul_curve hL z))
        ((Affine.Point.equivVariableChange z.periodPair.weierstrassCurve (tateVarChange hL z)).symm
          ((γ 0 0 : ℤ) • z.periodPair.weierstrassPoint ((z : ℂ) / (ℓ : ℂ)))) := by
    rw [tatePointQ]
    have hsubst : ∀ {A B C : WeierstrassCurve ℂ} (hAB : A = B) (hBC : B = C) (Q : A.toAffine.Point),
        Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) hBC)
          (Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) hAB) Q) =
        Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) (hAB.trans hBC)) Q :=
      by rintro A _ _ rfl rfl Q; rfl
    have hpt_all' : Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point)
        (congrArg PointedWeierstrassCurve.curve hsm_all))
        ((Affine.Point.equivVariableChange (γ • z).periodPair.weierstrassCurve
          (tateVarChange hL (γ • z))).symm
          ((γ • z).periodPair.weierstrassPoint (((γ • z : ℍ) : ℂ) / (ℓ : ℂ)))) =
        (Affine.Point.equivVariableChange z.periodPair.weierstrassCurve (tateVarChange hL z)).symm
          ((γ 0 0 : ℤ) • z.periodPair.weierstrassPoint ((z : ℂ) / (ℓ : ℂ))) := hpt_all
    rw [← hpt_all',
      hsubst (congrArg PointedWeierstrassCurve.curve hsm_all) (tateVarChange_smul_curve hL z),
      hsubst (tateVarChange_smul_curve hL (γ • z))
        (by rw [tateNormalFormCoeffs_pointedWeierstrassCurve_smul_of_mem hγ.1 z])]
  rw [hcast_eq, tatePointQ, ← Affine.Point.coe_addEquivVariableChange_symm, map_zsmul,
    Affine.Point.coe_addEquivVariableChange_symm]
  have hcz : ∀ {E₁ E₂ : WeierstrassCurve ℂ} (h : E₁ = E₂) (m : ℤ) (P : E₁.toAffine.Point),
      Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) h) (m • P) =
        m • Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) h) P := by
    rintro E _ rfl m P; rfl
  exact hcz (tateVarChange_smul_curve hL z) (γ 0 0 : ℤ) _

theorem xQUhp_yQUhp_Gamma1Upper1_inv {L ℓ : ℕ} (hL : 4 ≤ L) (hℓ : 2 ≤ ℓ) [NeZero ℓ] {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma1Upper1 L ℓ) (z : ℍ) :
    xQUhp L ℓ hL (γ • z) = xQUhp L ℓ hL z ∧ yQUhp L ℓ hL (γ • z) = yQUhp L ℓ hL z := by
  have hord : (ℓ : ℤ) • tatePointQ (L := L) (ℓ := ℓ) hL z = 0 := by
    have h := addOrderOf_nsmul_eq_zero (tatePointQ (L := L) (ℓ := ℓ) hL z)
    rw [addOrderOf_tatePointQ hL hℓ z] at h
    simpa [natCast_zsmul] using h
  have hsm := tatePointQ_smul_gamma1Upper0 hL (mem_Gamma1Upper1.mp hγ).1 z
  obtain ⟨k, hk⟩ : (ℓ : ℤ) ∣ 1 - γ 0 0 :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (γ 0 0) 1 ℓ).mp (by simpa using (mem_Gamma1Upper1.mp hγ).2)
  have h1 : (γ 0 0 : ℤ) • tatePointQ (L := L) (ℓ := ℓ) hL z =
      tatePointQ (L := L) (ℓ := ℓ) hL z := by
    have : (γ 0 0 : ℤ) = 1 - k * (ℓ : ℤ) := by linarith
    rw [this, sub_zsmul, one_zsmul, mul_zsmul, hord, zsmul_zero]; simp
  rw [h1] at hsm
  have hx_cast : ∀ {E₁ E₂ : WeierstrassCurve ℂ} (h : E₁ = E₂) (P : E₁.toAffine.Point),
      Affine.Point.xCoord (Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) h)
        P) = Affine.Point.xCoord P := by rintro E _ rfl P; rfl
  have hy_cast : ∀ {E₁ E₂ : WeierstrassCurve ℂ} (h : E₁ = E₂) (P : E₁.toAffine.Point),
      Affine.Point.yCoord (Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) h)
        P) = Affine.Point.yCoord P := by rintro E _ rfl P; rfl
  have hE : tateNormalForm ((γ • z).pointedWeierstrassCurve L).tateNormalFormCoeffs.1
        ((γ • z).pointedWeierstrassCurve L).tateNormalFormCoeffs.2 =
      tateNormalForm (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.1
        (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.2 := by
    rw [tateNormalFormCoeffs_pointedWeierstrassCurve_smul_of_mem (mem_Gamma1Upper1.mp hγ).1.1 z]
  exact ⟨by
      have hx := congrArg Affine.Point.xCoord hsm
      rw [hx_cast hE] at hx; exact hx,
    by
      have hy := congrArg Affine.Point.yCoord hsm
      rw [hy_cast hE] at hy; exact hy⟩

/-- Every complex elliptic curve with points of exact orders $L$ and $\ell$ ($\ell$ prime,
$\gcd(\ell, L) = 1$) is isomorphic to $(E_z, 1/L, z/\ell)$ for some $z \in \mathbb{H}$. -/
theorem exists_smul_triple_eq_uhp {L ℓ : ℕ} (hL : 4 ≤ L) (hℓ : Nat.Prime ℓ)
    (hcop : Nat.Coprime ℓ L) {W : WeierstrassCurve ℂ} [W.IsElliptic] {P Q : W.toAffine.Point}
    (hP : addOrderOf P = L) (hQ : addOrderOf Q = ℓ) :
    ∃ (z : ℍ) (V : VariableChange ℂ) (hW : V • z.periodPair.weierstrassCurve = W),
      Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) hW)
        ((Affine.Point.equivVariableChange z.periodPair.weierstrassCurve V).symm
          (z.periodPair.weierstrassPoint (1 / L))) = P ∧
      Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) hW)
        ((Affine.Point.equivVariableChange z.periodPair.weierstrassCurve V).symm
          (z.periodPair.weierstrassPoint ((z : ℂ) / (ℓ : ℂ)))) = Q := by
  have : NeZero L := ⟨by omega⟩
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hX : (⟨W, P⟩ : PointedWeierstrassCurve ℂ) ∈ PointedWeierstrassCurve.exactOrder ℂ L :=
    (PointedWeierstrassCurve.mem_exactOrder_iff _).mpr ⟨inferInstance, hP⟩
  obtain ⟨τ, C, hC⟩ := UpperHalfPlane.exists_smul_pointedWeierstrassCurve_eq hX
  have hC_curve : C • τ.periodPair.weierstrassCurve = W := by
    simpa [PointedWeierstrassCurve.smul_curve] using congrArg PointedWeierstrassCurve.curve hC
  let Q₁ : τ.periodPair.weierstrassCurve.toAffine.Point :=
    Affine.Point.equivVariableChange τ.periodPair.weierstrassCurve C
      (Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) hC_curve.symm) Q)
  have hQ₁_ord : addOrderOf Q₁ = ℓ := by
    have hco : ∀ {E₁ E₂ : WeierstrassCurve ℂ} (h : E₁ = E₂) (R : E₁.toAffine.Point),
        addOrderOf (Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) h) R) =
          addOrderOf R := by rintro E _ rfl R; rfl
    have h1 : addOrderOf Q₁ = addOrderOf
        (Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point)
          hC_curve.symm) Q) := by
      dsimp only [Q₁]
      rw [← Affine.Point.coe_addEquivVariableChange τ.periodPair.weierstrassCurve C,
        AddEquiv.addOrderOf_eq]
    rw [h1, hco hC_curve.symm Q, hQ]
  obtain ⟨w, hw⟩ := τ.periodPair.weierstrassPoint_surjective Q₁
  have hℓw : (ℓ : ℂ) * w ∈ τ.periodPair.lattice := by
    rw [← PeriodPair.weierstrassPoint_eq_zero_iff, ← PeriodPair.nsmul_weierstrassPoint, hw,
      ← hQ₁_ord, addOrderOf_nsmul_eq_zero]
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hℓw
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one] at hmn
  have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have hw_eq : w = (m * (τ : ℂ) + n) / (ℓ : ℂ) := by
    rw [hmn, mul_div_cancel_left₀ _ hℓC]
  have hmn_ne : ((m : ZMod ℓ) ≠ 0) ∨ ((n : ZMod ℓ) ≠ 0) := by
    by_contra hall
    push Not at hall
    obtain ⟨m', hm'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd m ℓ).mp hall.1
    obtain ⟨n', hn'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd n ℓ).mp hall.2
    have hw_mem : w ∈ τ.periodPair.lattice := by
      rw [hw_eq, hm', hn']; push_cast
      have : ((ℓ : ℂ) * (m' : ℂ) * (τ : ℂ) + (ℓ : ℂ) * (n' : ℂ)) / (ℓ : ℂ) =
          (m' : ℂ) * (τ : ℂ) + (n' : ℂ) := by field_simp [hℓC]
      rw [this]
      exact PeriodPair.mem_lattice.mpr ⟨m', n', by simp [UpperHalfPlane.periodPair_ω₁,
        UpperHalfPlane.periodPair_ω₂]⟩
    have hQ₁0 : Q₁ = 0 := by rw [← hw]; exact (PeriodPair.weierstrassPoint_eq_zero_iff _).mpr hw_mem
    rw [hQ₁0, addOrderOf_zero] at hQ₁_ord
    exact hℓ.ne_one hQ₁_ord.symm
  let Mℓ : SL(2, ZMod ℓ) :=
    if hm : (m : ZMod ℓ) ≠ 0 then
      ⟨!![(m : ZMod ℓ), (n : ZMod ℓ); 0, (m : ZMod ℓ)⁻¹], by
        rw [Matrix.det_fin_two_of]; simp [mul_inv_cancel₀ hm]⟩
    else
      ⟨!![(m : ZMod ℓ), (n : ZMod ℓ); -((n : ZMod ℓ)⁻¹), 0], by
        have hn : (n : ZMod ℓ) ≠ 0 := hmn_ne.resolve_left hm
        rw [Matrix.det_fin_two_of]; simp [mul_inv_cancel₀ hn]⟩
  obtain ⟨γ, hγspec⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_prod_surjective hcop.symm (1, Mℓ)
  have hγL : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod L)) γ = 1 :=
    congrArg Prod.fst hγspec
  have hγℓ : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod ℓ)) γ = Mℓ :=
    congrArg Prod.snd hγspec
  have hγG1 : γ ∈ Gamma1 L := by
    refine Gamma_le_Gamma1 L (CongruenceSubgroup.Gamma_mem.mpr ⟨?_, ?_, ?_, ?_⟩)
    · simpa using congrArg (fun M : SL(2, ZMod L) ↦ (M : Matrix (Fin 2) (Fin 2) (ZMod L)) 0 0) hγL
    · simpa using congrArg (fun M : SL(2, ZMod L) ↦ (M : Matrix (Fin 2) (Fin 2) (ZMod L)) 0 1) hγL
    · simpa using congrArg (fun M : SL(2, ZMod L) ↦ (M : Matrix (Fin 2) (Fin 2) (ZMod L)) 1 0) hγL
    · simpa using congrArg (fun M : SL(2, ZMod L) ↦ (M : Matrix (Fin 2) (Fin 2) (ZMod L)) 1 1) hγL
  have hγ00 : ((γ 0 0 : ℤ) : ZMod ℓ) = (m : ZMod ℓ) := by
    have h := congrArg (fun M : SL(2, ZMod ℓ) ↦ (M : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) 0 0) hγℓ
    by_cases hm : (m : ZMod ℓ) ≠ 0 <;> simpa [Mℓ, hm] using h
  have hγ01 : ((γ 0 1 : ℤ) : ZMod ℓ) = (n : ZMod ℓ) := by
    have h := congrArg (fun M : SL(2, ZMod ℓ) ↦ (M : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) 0 1) hγℓ
    by_cases hm : (m : ZMod ℓ) ≠ 0 <;> simpa [Mℓ, hm] using h
  let Rγ : VariableChange ℂ := ⟨(Units.mk0 _ (denom_ne_zero γ τ))⁻¹, 0, 0, 0⟩
  have hRγ_curve : Rγ • τ.periodPair.weierstrassCurve = (γ • τ).periodPair.weierstrassCurve := by
    simpa [Rγ, PointedWeierstrassCurve.smul_curve] using
      congrArg PointedWeierstrassCurve.curve (smul_mk_weierstrassPoint_denom_div L γ τ)
  have hRγ_P : Rγ • τ.pointedWeierstrassCurve L = (γ • τ).pointedWeierstrassCurve L := by
    obtain ⟨-, h11, h10⟩ := (Gamma1_mem L γ).mp hγG1
    have hD : τ.periodPair.weierstrassPoint (1 / L) =
        τ.periodPair.weierstrassPoint (denom γ τ / L) := by
      rw [PeriodPair.weierstrassPoint_eq_weierstrassPoint_iff]
      convert div_mem_lattice_periodPair_of_intCast_comp_eq_zero (N := L)
        (b := ![-γ 1 0, 1 - γ 1 1]) τ (by ext i; fin_cases i <;> simp [h10, h11]) using 1
      simp only [ModularGroup.denom_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]; push_cast; ring
    rw [pointedWeierstrassCurve_def τ, hD, smul_mk_weierstrassPoint_denom_div]
  have hRγ_Q : Rγ • (⟨τ.periodPair.weierstrassCurve, Q₁⟩ : PointedWeierstrassCurve ℂ) =
      ⟨(γ • τ).periodPair.weierstrassCurve,
        (γ • τ).periodPair.weierstrassPoint (((γ • τ : ℍ) : ℂ) / (ℓ : ℂ))⟩ := by
    have hsm := PeriodPair.smul_mk_weierstrassPoint (lattice_periodPair_smul γ τ) w
    rw [hw] at hsm
    refine hsm.trans ?_
    rw [PointedWeierstrassCurve.mk_inj, PeriodPair.weierstrassPoint_eq_weierstrassPoint_iff]
    have hnum : (((γ • τ : ℍ) : ℂ)) =
        (((γ 0 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 0 1 : ℤ) : ℂ)) / denom γ τ := by
      simpa [ModularGroup.denom_apply] using
        congrArg UpperHalfPlane.coe (UpperHalfPlane.specialLinearGroup_apply γ τ)
    obtain ⟨a, ha⟩ : (ℓ : ℤ) ∣ m - γ 0 0 :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub (γ 0 0) m ℓ).mp hγ00
    obtain ⟨b, hb⟩ : (ℓ : ℤ) ∣ n - γ 0 1 :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub (γ 0 1) n ℓ).mp hγ01
    have hdiff : (((Units.mk0 _ (denom_ne_zero γ τ))⁻¹ : ℂˣ) : ℂ) * w -
        (((γ • τ : ℍ) : ℂ) / (ℓ : ℂ)) =
        (denom γ τ)⁻¹ * ((a : ℂ) * (τ : ℂ) + (b : ℂ)) := by
      rw [hw_eq, hnum, Units.val_inv_eq_inv_val, Units.val_mk0]
      have hm' : (m : ℂ) = (γ 0 0 : ℂ) + (ℓ : ℂ) * (a : ℂ) := by
        exact_mod_cast (by linarith : m = γ 0 0 + (ℓ : ℤ) * a)
      have hn' : (n : ℂ) = (γ 0 1 : ℂ) + (ℓ : ℂ) * (b : ℂ) := by
        exact_mod_cast (by linarith : n = γ 0 1 + (ℓ : ℤ) * b)
      rw [hm', hn']; field_simp [hℓC, denom_ne_zero γ τ]; ring
    rw [hdiff, lattice_periodPair_smul γ τ]
    refine PeriodPair.mem_lattice.mpr ⟨a, b, ?_⟩
    simp only [PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, UpperHalfPlane.periodPair_ω₁,
      UpperHalfPlane.periodPair_ω₂, Units.val_inv_eq_inv_val, Units.val_mk0]
    ring
  have hpt_of_eq : ∀ {X Y : PointedWeierstrassCurve ℂ} (h : X = Y),
      Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point)
        (congrArg PointedWeierstrassCurve.curve h)) X.point = Y.point := by
    rintro X _ rfl; rfl
  refine ⟨γ • τ, C * Rγ⁻¹, ?_, ?_, ?_⟩
  · rw [mul_smul, ← hRγ_curve, inv_smul_smul, hC_curve]
  · have h1 : (C * Rγ⁻¹) • (γ • τ).pointedWeierstrassCurve L = ⟨W, P⟩ := by
      rw [mul_smul, ← hRγ_P, inv_smul_smul, hC]
    rw [pointedWeierstrassCurve_def] at h1
    exact hpt_of_eq h1
  · have h1 : (C * Rγ⁻¹) • (⟨(γ • τ).periodPair.weierstrassCurve,
        (γ • τ).periodPair.weierstrassPoint (((γ • τ : ℍ) : ℂ) / (ℓ : ℂ))⟩ :
        PointedWeierstrassCurve ℂ) = ⟨W, Q⟩ := by
      rw [mul_smul, ← hRγ_Q, inv_smul_smul, PointedWeierstrassCurve.smul_mk]
      refine PointedWeierstrassCurve.ext_cast hC_curve ?_
      simp [Q₁]
    exact hpt_of_eq h1

end ComplexTorsion

/-! ### Section 2: Meromorphic Coordinates `xQFunc`, `yQFunc` and Deck Equivariance -/

section MeromorphicTorsion

/-- The Tate normal form elliptic curve over $\mathcal{M}(X(\Gamma_1(L) \cap \Gamma^1(\ell)))$. -/
def tateCurveUpper1 (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    WeierstrassCurve (RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ)) :=
  tateNormalForm (comapUpper1ToX1 L ℓ (tateA L)) (comapUpper1ToX1 L ℓ (tateB L))

theorem tateCurveUpper1_eq (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    tateCurveUpper1 L ℓ =
      tateNormalForm (comapUpper1ToX1 L ℓ (tateA L)) (comapUpper1ToX1 L ℓ (tateB L)) := by rfl

@[simp]
theorem tateCurveUpper1_a₁ (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    (tateCurveUpper1 L ℓ).a₁ = comapUpper1ToX1 L ℓ (tateA L) := by simp [tateCurveUpper1]

@[simp]
theorem tateCurveUpper1_a₂ (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    (tateCurveUpper1 L ℓ).a₂ = comapUpper1ToX1 L ℓ (tateB L) := by simp [tateCurveUpper1]

@[simp]
theorem tateCurveUpper1_a₃ (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    (tateCurveUpper1 L ℓ).a₃ = comapUpper1ToX1 L ℓ (tateB L) := by simp [tateCurveUpper1]

@[simp]
theorem tateCurveUpper1_a₄ (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    (tateCurveUpper1 L ℓ).a₄ = 0 := by simp [tateCurveUpper1]

@[simp]
theorem tateCurveUpper1_a₆ (L ℓ : ℕ) [NeZero L] [NeZero ℓ] :
    (tateCurveUpper1 L ℓ).a₆ = 0 := by simp [tateCurveUpper1]

/-- The Tate normal form over the local ring `RegAt (.ofQuotient ⟦z⟧)` on `X1Upper1 L ℓ`. -/
def tateCurveUpper1RegAt {L ℓ : ℕ} (hL : 4 ≤ L) [NeZero L] [NeZero ℓ] (z : ℍ) :
    WeierstrassCurve (RegAt (.ofQuotient (Quotient.mk'' z) : X1Upper1 L ℓ)) :=
  tateNormalForm
    ⟨comapUpper1ToX1 L ℓ (tateA L), by
      rw [mem_RegAt, comapUpper1ToX1_apply_ofQuotient_mk, tateA_ofQuotient_mk (by omega)]
      exact OnePoint.coe_ne_infty _⟩
    ⟨comapUpper1ToX1 L ℓ (tateB L), by
      rw [mem_RegAt, comapUpper1ToX1_apply_ofQuotient_mk, tateB_ofQuotient_mk (by omega)]
      exact OnePoint.coe_ne_infty _⟩

theorem map_val_tateCurveUpper1RegAt {L ℓ : ℕ} (hL : 4 ≤ L) [NeZero L] [NeZero ℓ] (z : ℍ) :
    (tateCurveUpper1RegAt (L := L) (ℓ := ℓ) hL z).map
        (RegAt (.ofQuotient (Quotient.mk'' z) : X1Upper1 L ℓ)).val.toRingHom =
      tateCurveUpper1 L ℓ := by
  simp [tateCurveUpper1RegAt, tateCurveUpper1]

theorem map_evalRegAt_tateCurveUpper1RegAt {L ℓ : ℕ} (hL : 4 ≤ L) [NeZero L] [NeZero ℓ] (z : ℍ) :
    (tateCurveUpper1RegAt (L := L) (ℓ := ℓ) hL z).map
        (evalRegAt (.ofQuotient (Quotient.mk'' z) : X1Upper1 L ℓ)).toRingHom =
      tateNormalForm (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.1
        (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.2 := by
  simp only [tateCurveUpper1RegAt, map_tateNormalForm, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    evalRegAt_apply,
    RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe
      ((comapUpper1ToX1_apply_ofQuotient_mk L ℓ (tateA L) z).trans
        (tateA_ofQuotient_mk (by omega) z)),
    RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe
      ((comapUpper1ToX1_apply_ofQuotient_mk L ℓ (tateB L) z).trans
        (tateB_ofQuotient_mk (by omega) z))]

theorem isElliptic_tateCurveUpper1 {L ℓ : ℕ} (hL : 4 ≤ L) [NeZero L] [NeZero ℓ] :
    (tateCurveUpper1 L ℓ).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr fun h0 ↦ ?_⟩
  let z : ℍ := UpperHalfPlane.I
  let Wreg := tateCurveUpper1RegAt (L := L) (ℓ := ℓ) hL z
  have hΔ0 : Wreg.Δ = 0 := Subtype.ext (by
    have h := (map_Δ Wreg (RegAt _).val.toRingHom).symm
    rw [map_val_tateCurveUpper1RegAt, h0] at h; exact h)
  have hΔz : (Wreg.map (evalRegAt _).toRingHom).Δ = 0 := by rw [map_Δ, hΔ0, map_zero]
  rw [map_evalRegAt_tateCurveUpper1RegAt] at hΔz
  exact (tateNormalForm_isElliptic_of_uhp hL z).isUnit.ne_zero hΔz

private lemma exists_xQFunc {L ℓ : ℕ} (hL : 4 ≤ L) (hℓ : 2 ≤ ℓ) [NeZero L] [NeZero ℓ] :
    ∃ F : RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ),
      ∀ z : ℍ, F (.ofQuotient (Quotient.mk'' z)) = (xQUhp L ℓ hL z : OnePoint ℂ) := by
  have hℓK : (ℓ : RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ)) ≠ 0 := by
    have hne : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact fun h0 ↦ hne ((algebraMap ℂ (RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ))).injective
      (by simpa using h0))
  let W := tateCurveUpper1 L ℓ
  let c : RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ) := (ℓ : _) ^ 2
  have hc0 : c ≠ 0 := pow_ne_zero 2 hℓK
  let p : Polynomial (RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ)) := C c⁻¹ * W.ΨSq ℓ
  have hp : p.Monic := by
    have hlc : (W.ΨSq ℓ).leadingCoeff = c := by
      simpa [c] using W.leadingCoeff_ΨSq (n := (ℓ : ℤ)) (by simpa using hℓK)
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hlc,
      inv_mul_cancel₀ hc0]
  have hpoly : ∀ z : ℍ, (∀ i, p.coeff i (.ofQuotient (Quotient.mk'' z)) ≠ (∞ : OnePoint ℂ)) →
      ∑ i ∈ Finset.range (p.natDegree + 1),
        (p.coeff i).finitePart (.ofQuotient (Quotient.mk'' z)) * xQUhp L ℓ hL z ^ i = 0 := by
    intro z _
    let x : X1Upper1 L ℓ := .ofQuotient (Quotient.mk'' z)
    let Wreg := tateCurveUpper1RegAt (L := L) (ℓ := ℓ) hL z
    let cReg : RegAt x := algebraMap ℂ (RegAt x) ((ℓ : ℂ) ^ 2)⁻¹
    let pReg : Polynomial (RegAt x) := C cReg * Wreg.ΨSq ℓ
    have hpReg_map : pReg.map (RegAt x).val.toRingHom = p := by
      rw [Polynomial.map_mul, Polynomial.map_C, ← WeierstrassCurve.map_ΨSq,
        map_val_tateCurveUpper1RegAt]
      simp [p, cReg, c, W]
    have hev_z : (pReg.map (evalRegAt x).toRingHom).eval (xQUhp L ℓ hL z) = 0 := by
      rw [Polynomial.map_mul, Polynomial.map_C, ← WeierstrassCurve.map_ΨSq,
        map_evalRegAt_tateCurveUpper1RegAt, Polynomial.eval_mul, Polynomial.eval_C]
      obtain ⟨hns, hQ⟩ := tatePointQ_eq_some hL hℓ z
      have hord : (ℓ : ℤ) • (Affine.Point.some (xQUhp L ℓ hL z) (yQUhp L ℓ hL z) hns) = 0 := by
        rw [← hQ]
        have h := addOrderOf_nsmul_eq_zero (tatePointQ (L := L) (ℓ := ℓ) hL z)
        rw [addOrderOf_tatePointQ hL hℓ z] at h
        simpa [natCast_zsmul] using h
      rw [(WeierstrassCurve.eval_ΨSq_eq_zero_iff_zsmul_eq_zero _ hns (ℓ : ℤ)).mpr
        (WeierstrassCurve.zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero.mpr hord), mul_zero]
    rw [Polynomial.eval_eq_sum_range] at hev_z
    have hdeg_le : (pReg.map (evalRegAt x).toRingHom).natDegree ≤ p.natDegree := by
      rw [← hpReg_map, Polynomial.natDegree_map_eq_of_injective
        (show Function.Injective (RegAt x).val.toRingHom from Subtype.val_injective)]
      exact Polynomial.natDegree_map_le
    have hsum_eq : ∑ i ∈ Finset.range (p.natDegree + 1),
        (pReg.map (evalRegAt x).toRingHom).coeff i * xQUhp L ℓ hL z ^ i = 0 := by
      rw [← hev_z]
      refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg_le)) fun i _ hi ↦ ?_).symm
      rw [Finset.mem_range, not_lt] at hi
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hi), zero_mul]
    rw [← hsum_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1; rw [Polynomial.coeff_map, ← hpReg_map, Polynomial.coeff_map]
    exact (evalRegAt_apply x (pReg.coeff i)).symm
  have hinv : ∀ (g : (Gamma1Upper1 L ℓ).map sl2zToPSL2R) (z : ℍ),
      xQUhp L ℓ hL (g • z) = xQUhp L ℓ hL z := by
    rintro ⟨_, ⟨γ, hγ, rfl⟩⟩ z
    change xQUhp L ℓ hL (sl2zToPSL2R γ • z) = xQUhp L ℓ hL z
    rw [sl2zToPSL2R_smul]
    exact (xQUhp_yQUhp_Gamma1Upper1_inv hL hℓ hγ z).1
  have hd : 0 < p.natDegree := by
    have hdeg_pos : 0 < (W.ΨSq ℓ).natDegree :=
      W.natDegree_ΨSq_pos (n := (ℓ : ℤ)) (by omega) (by simpa using hℓK)
    have hdeg_p : p.natDegree = (W.ΨSq ℓ).natDegree :=
      Polynomial.natDegree_C_mul (inv_ne_zero hc0)
    omega
  let coeffs : Fin p.natDegree → RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ) :=
    fun i ↦ p.coeff i.1
  have hpoly' : ∀ z : ℍ,
      (∀ i : Fin p.natDegree, coeffs i (.ofQuotient (Quotient.mk'' z)) ≠ (∞ : OnePoint ℂ)) →
      xQUhp L ℓ hL z ^ p.natDegree + ∑ i : Fin p.natDegree,
        (coeffs i).finitePart (.ofQuotient (Quotient.mk'' z)) * xQUhp L ℓ hL z ^ (i : ℕ) = 0 := by
    intro z _
    have h1 := hpoly z fun i ↦ by
      let pt : X1Upper1 L ℓ := .ofQuotient (Quotient.mk'' z)
      let Wreg := tateCurveUpper1RegAt (L := L) (ℓ := ℓ) hL z
      let cReg : RegAt pt := algebraMap ℂ (RegAt pt) ((ℓ : ℂ) ^ 2)⁻¹
      let pReg : Polynomial (RegAt pt) := C cReg * Wreg.ΨSq ℓ
      have hpReg_map : pReg.map (RegAt pt).val.toRingHom = p := by
        rw [Polynomial.map_mul, Polynomial.map_C, ← WeierstrassCurve.map_ΨSq,
          map_val_tateCurveUpper1RegAt]
        simp [p, cReg, c, W]
      rw [← hpReg_map, Polynomial.coeff_map, ← mem_RegAt]; exact (pReg.coeff i).2
    rw [Finset.sum_range_succ, hp.coeff_natDegree,
      RiemannSurface.MeromorphicFunction.finitePart_one, Pi.one_apply, one_mul, add_comm] at h1
    dsimp only [coeffs]
    rwa [Fin.sum_univ_eq_sum_range (fun i ↦ (p.coeff i).finitePart (.ofQuotient (Quotient.mk'' z)) *
      xQUhp L ℓ hL z ^ i)]
  exact meromorphicFunction_of_integral_uhp (Γ := (Gamma1Upper1 L ℓ).map sl2zToPSL2R)
    (xQUhp L ℓ hL) hinv (mdifferentiable_xQUhp_yQUhp hL hℓ).1 hd coeffs hpoly'

/-- The meromorphic $x$-coordinate on $X(\Gamma_1(L) \cap \Gamma^1(\ell))$ of the $\ell$-torsion
point $z/\ell$ on the Tate normal form of $(E_z, 1/L)$. -/
def xQFunc {L ℓ : ℕ} (hL : 4 ≤ L) (hℓ : 2 ≤ ℓ) [NeZero L] [NeZero ℓ] :
    RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ) :=
  (exists_xQFunc hL hℓ).choose

theorem xQFunc_ofQuotient_mk {L ℓ : ℕ} (hL : 4 ≤ L) (hℓ : 2 ≤ ℓ) [NeZero L] [NeZero ℓ] (z : ℍ) :
    xQFunc (L := L) (ℓ := ℓ) hL hℓ (.ofQuotient (Quotient.mk'' z)) =
      (xQUhp L ℓ hL z : OnePoint ℂ) :=
  (exists_xQFunc hL hℓ).choose_spec z

private lemma exists_yQFunc {L ℓ : ℕ} (hL : 4 ≤ L) (hℓ : 2 ≤ ℓ) [NeZero L] [NeZero ℓ] :
    ∃ F : RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ),
      ∀ z : ℍ, F (.ofQuotient (Quotient.mk'' z)) = (yQUhp L ℓ hL z : OnePoint ℂ) := by
  let A := comapUpper1ToX1 L ℓ (tateA L)
  let B := comapUpper1ToX1 L ℓ (tateB L)
  let xQ := xQFunc (L := L) (ℓ := ℓ) hL hℓ
  let p : Polynomial (RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ)) :=
    X ^ 2 + C (A * xQ + B) * X - C (xQ ^ 3 + B * xQ ^ 2)
  have hlt_deg : (C (A * xQ + B) * X - C (xQ ^ 3 + B * xQ ^ 2)).degree <
      (X ^ 2 : Polynomial (RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ))).degree := by
    rw [Polynomial.degree_X_pow 2]
    refine (Polynomial.degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · exact (Polynomial.degree_C_mul_X_le _).trans_lt (by decide)
    · exact Polynomial.degree_C_le.trans_lt (by decide)
  have hp : p.Monic := by
    have hadd : p = X ^ 2 + (C (A * xQ + B) * X - C (xQ ^ 3 + B * xQ ^ 2)) := by
      simp [p, add_sub_assoc]
    rw [hadd]
    exact (Polynomial.monic_X_pow 2).add_of_left hlt_deg
  have hpoly : ∀ z : ℍ, (∀ i, p.coeff i (.ofQuotient (Quotient.mk'' z)) ≠ (∞ : OnePoint ℂ)) →
      ∑ i ∈ Finset.range (p.natDegree + 1),
        (p.coeff i).finitePart (.ofQuotient (Quotient.mk'' z)) * yQUhp L ℓ hL z ^ i = 0 := by
    intro z _
    let pt : X1Upper1 L ℓ := .ofQuotient (Quotient.mk'' z)
    let Wreg := tateCurveUpper1RegAt (L := L) (ℓ := ℓ) hL z
    let A' : RegAt pt := Wreg.a₁
    let B' : RegAt pt := Wreg.a₃
    let xQ' : RegAt pt := ⟨xQ, by
      rw [mem_RegAt, xQFunc_ofQuotient_mk]; exact OnePoint.coe_ne_infty _⟩
    let pReg : Polynomial (RegAt pt) :=
      X ^ 2 + C (A' * xQ' + B') * X - C (xQ' ^ 3 + B' * xQ' ^ 2)
    have hpReg_map : pReg.map (RegAt pt).val.toRingHom = p := by
      simp [pReg, p, A', B', xQ', Wreg, tateCurveUpper1RegAt, A, B, xQ]
    have hevA : evalRegAt pt A' = (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.1 := by
      rw [evalRegAt_apply]; simp only [A', Wreg, tateCurveUpper1RegAt, tateNormalForm_a₁]
      exact RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe
        ((comapUpper1ToX1_apply_ofQuotient_mk L ℓ (tateA L) z).trans
          (tateA_ofQuotient_mk (by omega) z))
    have hevB : evalRegAt pt B' = (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.2 := by
      rw [evalRegAt_apply]; simp only [B', Wreg, tateCurveUpper1RegAt, tateNormalForm_a₃]
      exact RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe
        ((comapUpper1ToX1_apply_ofQuotient_mk L ℓ (tateB L) z).trans
          (tateB_ofQuotient_mk (by omega) z))
    have hevx : evalRegAt pt xQ' = xQUhp L ℓ hL z := by
      rw [evalRegAt_apply]
      exact RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe (xQFunc_ofQuotient_mk hL hℓ z)
    obtain ⟨hns, _⟩ := tatePointQ_eq_some hL hℓ z
    have heq_z := hns.1
    rw [WeierstrassCurve.Affine.equation_iff] at heq_z
    simp only [tateNormalForm_a₁, tateNormalForm_a₂, tateNormalForm_a₃, tateNormalForm_a₄,
      tateNormalForm_a₆, zero_mul, add_zero] at heq_z
    have hev0 : (pReg.map (evalRegAt pt).toRingHom).eval (yQUhp L ℓ hL z) = 0 := by
      simp only [pReg, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_add,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      simp only [map_add, map_mul, map_pow, hevA, hevB, hevx]
      linear_combination heq_z
    rw [Polynomial.eval_eq_sum_range] at hev0
    have hdeg_le : (pReg.map (evalRegAt pt).toRingHom).natDegree ≤ p.natDegree := by
      rw [← hpReg_map, Polynomial.natDegree_map_eq_of_injective
        (show Function.Injective (RegAt pt).val.toRingHom from Subtype.val_injective)]
      exact Polynomial.natDegree_map_le
    have hsum_eq : ∑ i ∈ Finset.range (p.natDegree + 1),
        (pReg.map (evalRegAt pt).toRingHom).coeff i * yQUhp L ℓ hL z ^ i = 0 := by
      rw [← hev0]
      refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg_le)) fun i _ hi ↦ ?_).symm
      rw [Finset.mem_range, not_lt] at hi
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hi), zero_mul]
    rw [← hsum_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1; rw [Polynomial.coeff_map, ← hpReg_map, Polynomial.coeff_map]
    exact (evalRegAt_apply pt (pReg.coeff i)).symm
  have hinv : ∀ (g : (Gamma1Upper1 L ℓ).map sl2zToPSL2R) (z : ℍ),
      yQUhp L ℓ hL (g • z) = yQUhp L ℓ hL z := by
    rintro ⟨_, ⟨γ, hγ, rfl⟩⟩ z
    change yQUhp L ℓ hL (sl2zToPSL2R γ • z) = yQUhp L ℓ hL z
    rw [sl2zToPSL2R_smul]
    exact (xQUhp_yQUhp_Gamma1Upper1_inv hL hℓ hγ z).2
  have hd : 0 < p.natDegree := by
    have hadd : p = X ^ 2 + (C (A * xQ + B) * X - C (xQ ^ 3 + B * xQ ^ 2)) := by
      simp [p, add_sub_assoc]
    have hdeg2 : p.natDegree = 2 := by
      rw [hadd, Polynomial.natDegree_add_eq_left_of_degree_lt hlt_deg, Polynomial.natDegree_X_pow]
    omega
  let coeffs : Fin p.natDegree → RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ) :=
    fun i ↦ p.coeff i.1
  have hpoly' : ∀ z : ℍ,
      (∀ i : Fin p.natDegree, coeffs i (.ofQuotient (Quotient.mk'' z)) ≠ (∞ : OnePoint ℂ)) →
      yQUhp L ℓ hL z ^ p.natDegree + ∑ i : Fin p.natDegree,
        (coeffs i).finitePart (.ofQuotient (Quotient.mk'' z)) * yQUhp L ℓ hL z ^ (i : ℕ) = 0 := by
    intro z _
    have h1 := hpoly z fun i ↦ by
      let pt : X1Upper1 L ℓ := .ofQuotient (Quotient.mk'' z)
      let Wreg := tateCurveUpper1RegAt (L := L) (ℓ := ℓ) hL z
      let xQ' : RegAt pt := ⟨xQ, by
        rw [mem_RegAt, xQFunc_ofQuotient_mk]; exact OnePoint.coe_ne_infty _⟩
      let pReg : Polynomial (RegAt pt) :=
        X ^ 2 + C (Wreg.a₁ * xQ' + Wreg.a₃) * X - C (xQ' ^ 3 + Wreg.a₃ * xQ' ^ 2)
      have hpReg_map : pReg.map (RegAt pt).val.toRingHom = p := by
        simp [pReg, p, xQ', Wreg, tateCurveUpper1RegAt, A, B, xQ]
      rw [← hpReg_map, Polynomial.coeff_map, ← mem_RegAt]; exact (pReg.coeff i).2
    rw [Finset.sum_range_succ, hp.coeff_natDegree,
      RiemannSurface.MeromorphicFunction.finitePart_one, Pi.one_apply, one_mul, add_comm] at h1
    dsimp only [coeffs]
    rwa [Fin.sum_univ_eq_sum_range (fun i ↦ (p.coeff i).finitePart (.ofQuotient (Quotient.mk'' z)) *
      yQUhp L ℓ hL z ^ i)]
  exact meromorphicFunction_of_integral_uhp (Γ := (Gamma1Upper1 L ℓ).map sl2zToPSL2R)
    (yQUhp L ℓ hL) hinv (mdifferentiable_xQUhp_yQUhp hL hℓ).2 hd coeffs hpoly'

/-- The meromorphic $y$-coordinate on $X(\Gamma_1(L) \cap \Gamma^1(\ell))$ of the $\ell$-torsion
point $z/\ell$ on the Tate normal form of $(E_z, 1/L)$. -/
def yQFunc {L ℓ : ℕ} (hL : 4 ≤ L) (hℓ : 2 ≤ ℓ) [NeZero L] [NeZero ℓ] :
    RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ) :=
  (exists_yQFunc hL hℓ).choose

theorem yQFunc_ofQuotient_mk {L ℓ : ℕ} (hL : 4 ≤ L) (hℓ : 2 ≤ ℓ) [NeZero L] [NeZero ℓ] (z : ℍ) :
    yQFunc (L := L) (ℓ := ℓ) hL hℓ (.ofQuotient (Quotient.mk'' z)) =
      (yQUhp L ℓ hL z : OnePoint ℂ) :=
  (exists_yQFunc hL hℓ).choose_spec z

theorem nonsingular_zero_tateCurveUpper1 {L ℓ : ℕ} (hL : 4 ≤ L) [NeZero L] [NeZero ℓ] :
    (tateCurveUpper1 L ℓ).toAffine.Nonsingular 0 0 := by
  have : (tateCurveUpper1 L ℓ).IsElliptic := isElliptic_tateCurveUpper1 hL
  exact WeierstrassCurve.nonsingular_tateNormalForm_zero _
    (WeierstrassCurve.isUnit_of_isUnit_tateNormalForm_Δ (tateCurveUpper1 L ℓ).isUnit_Δ).ne_zero

theorem nonsingular_xQFunc_yQFunc {L ℓ : ℕ} (hL : 4 ≤ L) (hℓ : 2 ≤ ℓ) [NeZero L] [NeZero ℓ] :
    (tateCurveUpper1 L ℓ).toAffine.Nonsingular
      (xQFunc (L := L) (ℓ := ℓ) hL hℓ) (yQFunc (L := L) (ℓ := ℓ) hL hℓ) := by
  have : (tateCurveUpper1 L ℓ).IsElliptic := isElliptic_tateCurveUpper1 hL
  refine ((tateCurveUpper1 L ℓ).toAffine.equation_iff_nonsingular_of_Δ_ne_zero
    (tateCurveUpper1 L ℓ).isUnit_Δ.ne_zero).mp ?_
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [tateCurveUpper1, tateNormalForm_a₁, tateNormalForm_a₂, tateNormalForm_a₃,
    tateNormalForm_a₄, tateNormalForm_a₆, zero_mul, add_zero]
  refine Subgroup.CompactifiedQuotient.meromorphicFunction_ext
    (Γ := (Gamma1Upper1 L ℓ).map sl2zToPSL2R) fun z ↦ ?_
  let pt : X1Upper1 L ℓ := .ofQuotient (Quotient.mk'' z)
  let Wreg := tateCurveUpper1RegAt (L := L) (ℓ := ℓ) hL z
  have hx : xQFunc (L := L) (ℓ := ℓ) hL hℓ ∈ RegAt pt := by
    rw [mem_RegAt, xQFunc_ofQuotient_mk]; exact OnePoint.coe_ne_infty _
  have hy : yQFunc (L := L) (ℓ := ℓ) hL hℓ ∈ RegAt pt := by
    rw [mem_RegAt, yQFunc_ofQuotient_mk]; exact OnePoint.coe_ne_infty _
  let lhs : RegAt pt := ⟨yQFunc hL hℓ, hy⟩ ^ 2 + Wreg.a₁ * ⟨xQFunc hL hℓ, hx⟩ * ⟨yQFunc hL hℓ, hy⟩ +
    Wreg.a₃ * ⟨yQFunc hL hℓ, hy⟩
  let rhs : RegAt pt := ⟨xQFunc hL hℓ, hx⟩ ^ 3 + Wreg.a₃ * ⟨xQFunc hL hℓ, hx⟩ ^ 2
  have hlhs : lhs.1 = yQFunc (L := L) (ℓ := ℓ) hL hℓ ^ 2 +
      comapUpper1ToX1 L ℓ (tateA L) * xQFunc (L := L) (ℓ := ℓ) hL hℓ *
        yQFunc (L := L) (ℓ := ℓ) hL hℓ +
      comapUpper1ToX1 L ℓ (tateB L) * yQFunc (L := L) (ℓ := ℓ) hL hℓ := by
    simp [lhs, Wreg, tateCurveUpper1RegAt]
  have hrhs : rhs.1 = xQFunc (L := L) (ℓ := ℓ) hL hℓ ^ 3 +
      comapUpper1ToX1 L ℓ (tateB L) * xQFunc (L := L) (ℓ := ℓ) hL hℓ ^ 2 := by
    simp [rhs, Wreg, tateCurveUpper1RegAt]
  rw [← hlhs, ← hrhs, ← coe_evalRegAt pt lhs, ← coe_evalRegAt pt rhs, OnePoint.coe_eq_coe]
  obtain ⟨hns, _⟩ := tatePointQ_eq_some hL hℓ z
  have heq := hns.1
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  simp only [tateNormalForm_a₁, tateNormalForm_a₂, tateNormalForm_a₃, tateNormalForm_a₄,
    tateNormalForm_a₆, zero_mul, add_zero] at heq
  have hevA : evalRegAt pt Wreg.a₁ = (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.1 := by
    rw [evalRegAt_apply]; simp only [Wreg, tateCurveUpper1RegAt, tateNormalForm_a₁]
    exact RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe
      ((comapUpper1ToX1_apply_ofQuotient_mk L ℓ (tateA L) z).trans
        (tateA_ofQuotient_mk (by omega) z))
  have hevB : evalRegAt pt Wreg.a₃ = (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.2 := by
    rw [evalRegAt_apply]; simp only [Wreg, tateCurveUpper1RegAt, tateNormalForm_a₃]
    exact RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe
      ((comapUpper1ToX1_apply_ofQuotient_mk L ℓ (tateB L) z).trans
        (tateB_ofQuotient_mk (by omega) z))
  have hevx : evalRegAt pt ⟨xQFunc hL hℓ, hx⟩ = xQUhp L ℓ hL z := by
    rw [evalRegAt_apply]
    exact RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe (xQFunc_ofQuotient_mk hL hℓ z)
  have hevy : evalRegAt pt ⟨yQFunc hL hℓ, hy⟩ = yQUhp L ℓ hL z := by
    rw [evalRegAt_apply]
    exact RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe (yQFunc_ofQuotient_mk hL hℓ z)
  simp only [lhs, rhs, map_add, map_mul, map_pow, hevA, hevB, hevx, hevy]
  exact heq

/-- The meromorphic $L$-torsion point $(0, 0)$ on `tateCurveUpper1 L ℓ`. -/
def meromorphicPointP {L ℓ : ℕ} (hL : 4 ≤ L) [NeZero L] [NeZero ℓ] :
    (tateCurveUpper1 L ℓ).toAffine.Point :=
  .some 0 0 (nonsingular_zero_tateCurveUpper1 hL)

theorem meromorphicPointP_eq {L ℓ : ℕ} (hL : 4 ≤ L) [NeZero L] [NeZero ℓ] :
    meromorphicPointP (L := L) (ℓ := ℓ) hL =
      .some 0 0 (nonsingular_zero_tateCurveUpper1 hL) := by rfl

/-- The meromorphic $\ell$-torsion point `(xQFunc, yQFunc)` on `tateCurveUpper1 L ℓ`. -/
def meromorphicPointQ {L ℓ : ℕ} (hL : 4 ≤ L) (hℓ : 2 ≤ ℓ) [NeZero L] [NeZero ℓ] :
    (tateCurveUpper1 L ℓ).toAffine.Point :=
  .some (xQFunc (L := L) (ℓ := ℓ) hL hℓ) (yQFunc (L := L) (ℓ := ℓ) hL hℓ)
    (nonsingular_xQFunc_yQFunc hL hℓ)

theorem meromorphicPointQ_eq {L ℓ : ℕ} (hL : 4 ≤ L) (hℓ : 2 ≤ ℓ) [NeZero L] [NeZero ℓ] :
    meromorphicPointQ (L := L) (ℓ := ℓ) hL hℓ =
      .some (xQFunc (L := L) (ℓ := ℓ) hL hℓ) (yQFunc (L := L) (ℓ := ℓ) hL hℓ)
        (nonsingular_xQFunc_yQFunc hL hℓ) := by rfl

theorem addOrderOf_meromorphicPointP {L ℓ : ℕ} (hL : 4 ≤ L) [NeZero L] [NeZero ℓ]
    [DecidableEq (RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ))] :
    addOrderOf (meromorphicPointP (L := L) (ℓ := ℓ) hL) = L := by
  have : (tateCurveUpper1 L ℓ).IsElliptic := isElliptic_tateCurveUpper1 hL
  refine (addOrderOf_eq_iff (by omega)).mpr ⟨?_, fun m hmL hm0 heq ↦ ?_⟩
  · rw [← natCast_zsmul, meromorphicPointP,
      ← WeierstrassCurve.zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero,
      ← WeierstrassCurve.eval_ΨSq_eq_zero_iff_zsmul_eq_zero (tateCurveUpper1 L ℓ)
        (nonsingular_zero_tateCurveUpper1 (L := L) (ℓ := ℓ) hL)]
    refine Subgroup.CompactifiedQuotient.meromorphicFunction_ext
      (Γ := (Gamma1Upper1 L ℓ).map sl2zToPSL2R) fun z ↦ ?_
    let pt : X1Upper1 L ℓ := .ofQuotient (Quotient.mk'' z)
    let Wreg := tateCurveUpper1RegAt (L := L) (ℓ := ℓ) hL z
    have hval : ((Wreg.ΨSq (L : ℤ)).eval 0).1 = ((tateCurveUpper1 L ℓ).ΨSq (L : ℤ)).eval 0 := by
      have h := Polynomial.eval_map_apply (f := (RegAt pt).val.toRingHom) (x := (0 : RegAt pt))
        (p := Wreg.ΨSq (L : ℤ))
      rw [← WeierstrassCurve.map_ΨSq, map_val_tateCurveUpper1RegAt] at h
      simpa using h.symm
    rw [← hval, ← coe_evalRegAt pt]
    simp only [RiemannSurface.MeromorphicFunction.coe_zero, OnePoint.coe_eq_coe]
    have hev : evalRegAt pt ((Wreg.ΨSq (L : ℤ)).eval 0) =
        ((Wreg.map (evalRegAt pt).toRingHom).ΨSq (L : ℤ)).eval 0 := by
      have h := Polynomial.eval_map_apply (f := (evalRegAt pt).toRingHom) (x := (0 : RegAt pt))
        (p := Wreg.ΨSq (L : ℤ))
      rw [← WeierstrassCurve.map_ΨSq] at h
      simpa using h.symm
    rw [hev, map_evalRegAt_tateCurveUpper1RegAt]
    obtain ⟨hb, hmem⟩ := (PointedWeierstrassCurve.mem_tateNormalFormExactOrder_iff).mp
      (tateNormalFormCoeffs_pointedWeierstrassCurve_mem_tateNormalFormExactOrder hL z)
    have hord := ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp hmem).2
    have hord' : addOrderOf (Affine.Point.some 0 0 (nonsingular_tateNormalForm_zero
        (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.1 hb)) = L :=
      (congrArg (fun X : PointedWeierstrassCurve ℂ ↦ addOrderOf X.point)
        (PointedWeierstrassCurve.tateNormalForm_def _ hb)).symm.trans hord
    have hL0 : (L : ℤ) • (Affine.Point.some 0 0 (nonsingular_tateNormalForm_zero
        (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.1 hb)) = 0 := by
      have h := addOrderOf_nsmul_eq_zero (Affine.Point.some 0 0 (nonsingular_tateNormalForm_zero
        (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.1 hb))
      rw [hord'] at h
      simpa [natCast_zsmul] using h
    exact (WeierstrassCurve.eval_ΨSq_eq_zero_iff_zsmul_eq_zero _
      (nonsingular_tateNormalForm_zero _ hb) (L : ℤ)).mpr
      (WeierstrassCurve.zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero.mpr hL0)
  · rw [← natCast_zsmul, meromorphicPointP,
      ← WeierstrassCurve.zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero,
      ← WeierstrassCurve.eval_ΨSq_eq_zero_iff_zsmul_eq_zero (tateCurveUpper1 L ℓ)
        (nonsingular_zero_tateCurveUpper1 (L := L) (ℓ := ℓ) hL)] at heq
    let z : ℍ := UpperHalfPlane.I
    let pt : X1Upper1 L ℓ := .ofQuotient (Quotient.mk'' z)
    let Wreg := tateCurveUpper1RegAt (L := L) (ℓ := ℓ) hL z
    have hval : ((Wreg.ΨSq (m : ℤ)).eval 0).1 = 0 := by
      have h := Polynomial.eval_map_apply (f := (RegAt pt).val.toRingHom) (x := (0 : RegAt pt))
        (p := Wreg.ΨSq (m : ℤ))
      rw [← WeierstrassCurve.map_ΨSq, map_val_tateCurveUpper1RegAt, map_zero, heq] at h
      exact h.symm
    have hzero_reg : (Wreg.ΨSq (m : ℤ)).eval (0 : RegAt pt) = 0 := Subtype.ext hval
    have hzero : evalRegAt pt ((Wreg.ΨSq (m : ℤ)).eval 0) = 0 := by rw [hzero_reg, map_zero]
    have hev : evalRegAt pt ((Wreg.ΨSq (m : ℤ)).eval 0) =
        ((Wreg.map (evalRegAt pt).toRingHom).ΨSq (m : ℤ)).eval 0 := by
      have h := Polynomial.eval_map_apply (f := (evalRegAt pt).toRingHom) (x := (0 : RegAt pt))
        (p := Wreg.ΨSq (m : ℤ))
      rw [← WeierstrassCurve.map_ΨSq] at h
      simpa using h.symm
    rw [hev, map_evalRegAt_tateCurveUpper1RegAt] at hzero
    obtain ⟨hb, hmem⟩ := (PointedWeierstrassCurve.mem_tateNormalFormExactOrder_iff).mp
      (tateNormalFormCoeffs_pointedWeierstrassCurve_mem_tateNormalFormExactOrder hL z)
    have hord := ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp hmem).2
    have hord' : addOrderOf (Affine.Point.some 0 0 (nonsingular_tateNormalForm_zero
        (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.1 hb)) = L :=
      (congrArg (fun X : PointedWeierstrassCurve ℂ ↦ addOrderOf X.point)
        (PointedWeierstrassCurve.tateNormalForm_def _ hb)).symm.trans hord
    have hm_zero := WeierstrassCurve.zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero.mp
      ((WeierstrassCurve.eval_ΨSq_eq_zero_iff_zsmul_eq_zero _
        (nonsingular_tateNormalForm_zero _ hb) (m : ℤ)).mp hzero)
    rw [natCast_zsmul] at hm_zero
    exact nsmul_ne_zero_of_lt_addOrderOf (by omega) (by rw [hord']; exact hmL) hm_zero

theorem addOrderOf_meromorphicPointQ {L ℓ : ℕ} (hL : 4 ≤ L) (hℓ : 2 ≤ ℓ) [NeZero L] [NeZero ℓ]
    [DecidableEq (RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ))] :
    addOrderOf (meromorphicPointQ (L := L) (ℓ := ℓ) hL hℓ) = ℓ := by
  have : (tateCurveUpper1 L ℓ).IsElliptic := isElliptic_tateCurveUpper1 hL
  refine (addOrderOf_eq_iff (by omega)).mpr ⟨?_, fun m hmℓ hm0 heq ↦ ?_⟩
  · rw [← natCast_zsmul, meromorphicPointQ,
      ← WeierstrassCurve.zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero,
      ← WeierstrassCurve.eval_ΨSq_eq_zero_iff_zsmul_eq_zero (tateCurveUpper1 L ℓ)
        (nonsingular_xQFunc_yQFunc hL hℓ)]
    refine Subgroup.CompactifiedQuotient.meromorphicFunction_ext
      (Γ := (Gamma1Upper1 L ℓ).map sl2zToPSL2R) fun z ↦ ?_
    let pt : X1Upper1 L ℓ := .ofQuotient (Quotient.mk'' z)
    let Wreg := tateCurveUpper1RegAt (L := L) (ℓ := ℓ) hL z
    have hx : xQFunc (L := L) (ℓ := ℓ) hL hℓ ∈ RegAt pt := by
      rw [mem_RegAt, xQFunc_ofQuotient_mk]; exact OnePoint.coe_ne_infty _
    have hval : ((Wreg.ΨSq (ℓ : ℤ)).eval ⟨xQFunc hL hℓ, hx⟩).1 =
        ((tateCurveUpper1 L ℓ).ΨSq (ℓ : ℤ)).eval (xQFunc hL hℓ) := by
      have h := Polynomial.eval_map_apply (f := (RegAt pt).val.toRingHom)
        (x := ⟨xQFunc hL hℓ, hx⟩) (p := Wreg.ΨSq (ℓ : ℤ))
      rw [← WeierstrassCurve.map_ΨSq, map_val_tateCurveUpper1RegAt] at h
      simpa using h.symm
    rw [← hval, ← coe_evalRegAt pt]
    simp only [RiemannSurface.MeromorphicFunction.coe_zero, OnePoint.coe_eq_coe]
    have hev : evalRegAt pt ((Wreg.ΨSq (ℓ : ℤ)).eval ⟨xQFunc hL hℓ, hx⟩) =
        ((Wreg.map (evalRegAt pt).toRingHom).ΨSq (ℓ : ℤ)).eval (xQUhp L ℓ hL z) := by
      have h := Polynomial.eval_map_apply (f := (evalRegAt pt).toRingHom)
        (x := ⟨xQFunc hL hℓ, hx⟩) (p := Wreg.ΨSq (ℓ : ℤ))
      have hevx : evalRegAt pt ⟨xQFunc hL hℓ, hx⟩ = xQUhp L ℓ hL z := by
        rw [evalRegAt_apply]
        exact RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe (xQFunc_ofQuotient_mk hL hℓ z)
      rw [← WeierstrassCurve.map_ΨSq] at h
      simpa [hevx] using h.symm
    rw [hev, map_evalRegAt_tateCurveUpper1RegAt]
    obtain ⟨hns, hQ⟩ := tatePointQ_eq_some hL hℓ z
    have hℓ0 : (ℓ : ℤ) • (Affine.Point.some (xQUhp L ℓ hL z) (yQUhp L ℓ hL z) hns) = 0 := by
      rw [← hQ]
      have h := addOrderOf_nsmul_eq_zero (tatePointQ (L := L) (ℓ := ℓ) hL z)
      rw [addOrderOf_tatePointQ hL hℓ z] at h
      simpa [natCast_zsmul] using h
    exact (WeierstrassCurve.eval_ΨSq_eq_zero_iff_zsmul_eq_zero _ hns (ℓ : ℤ)).mpr
      (WeierstrassCurve.zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero.mpr hℓ0)
  · rw [← natCast_zsmul, meromorphicPointQ,
      ← WeierstrassCurve.zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero,
      ← WeierstrassCurve.eval_ΨSq_eq_zero_iff_zsmul_eq_zero (tateCurveUpper1 L ℓ)
        (nonsingular_xQFunc_yQFunc hL hℓ)] at heq
    let z : ℍ := UpperHalfPlane.I
    let pt : X1Upper1 L ℓ := .ofQuotient (Quotient.mk'' z)
    let Wreg := tateCurveUpper1RegAt (L := L) (ℓ := ℓ) hL z
    have hx : xQFunc (L := L) (ℓ := ℓ) hL hℓ ∈ RegAt pt := by
      rw [mem_RegAt, xQFunc_ofQuotient_mk]; exact OnePoint.coe_ne_infty _
    have hval : ((Wreg.ΨSq (m : ℤ)).eval ⟨xQFunc hL hℓ, hx⟩).1 = 0 := by
      have h := Polynomial.eval_map_apply (f := (RegAt pt).val.toRingHom)
        (x := ⟨xQFunc hL hℓ, hx⟩) (p := Wreg.ΨSq (m : ℤ))
      rw [← WeierstrassCurve.map_ΨSq, map_val_tateCurveUpper1RegAt] at h
      change ((RegAt pt).val.toRingHom) ((Wreg.ΨSq (m : ℤ)).eval ⟨xQFunc hL hℓ, hx⟩) = 0
      rw [← h]; exact heq
    have hzero_reg : (Wreg.ΨSq (m : ℤ)).eval ⟨xQFunc hL hℓ, hx⟩ = 0 := Subtype.ext hval
    have hzero : evalRegAt pt ((Wreg.ΨSq (m : ℤ)).eval ⟨xQFunc hL hℓ, hx⟩) = 0 := by
      rw [hzero_reg, map_zero]
    have hev : evalRegAt pt ((Wreg.ΨSq (m : ℤ)).eval ⟨xQFunc hL hℓ, hx⟩) =
        ((Wreg.map (evalRegAt pt).toRingHom).ΨSq (m : ℤ)).eval (xQUhp L ℓ hL z) := by
      have h := Polynomial.eval_map_apply (f := (evalRegAt pt).toRingHom)
        (x := ⟨xQFunc hL hℓ, hx⟩) (p := Wreg.ΨSq (m : ℤ))
      have hevx : evalRegAt pt ⟨xQFunc hL hℓ, hx⟩ = xQUhp L ℓ hL z := by
        rw [evalRegAt_apply]
        exact RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe (xQFunc_ofQuotient_mk hL hℓ z)
      rw [← WeierstrassCurve.map_ΨSq] at h
      simpa [hevx] using h.symm
    rw [hev, map_evalRegAt_tateCurveUpper1RegAt] at hzero
    obtain ⟨hns, hQ⟩ := tatePointQ_eq_some hL hℓ z
    have hm_zero := WeierstrassCurve.zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero.mp
      ((WeierstrassCurve.eval_ΨSq_eq_zero_iff_zsmul_eq_zero _ hns (m : ℤ)).mp hzero)
    rw [← hQ, natCast_zsmul] at hm_zero
    exact nsmul_ne_zero_of_lt_addOrderOf (by omega)
      (by rw [addOrderOf_tatePointQ (L := L) (ℓ := ℓ) hL hℓ z]; exact hmℓ) hm_zero

/-- The deck automorphism `upper1DeckAut hcop c` fixes `tateCurveUpper1 L ℓ`. -/
theorem map_upper1DeckAut_tateCurveUpper1 {L ℓ : ℕ} [NeZero L] [NeZero ℓ]
    (hcop : Nat.Coprime ℓ L) (c : (ZMod ℓ)ˣ) :
    (tateCurveUpper1 L ℓ).map (upper1DeckAut hcop c).toRingHom = tateCurveUpper1 L ℓ := by
  have hfix (F : RiemannSurface.MeromorphicFunction (X1 L)) :
      upper1DeckAut hcop c (comapUpper1ToX1 L ℓ F) = comapUpper1ToX1 L ℓ F := by
    refine Subgroup.CompactifiedQuotient.meromorphicFunction_ext
      (Γ := (Gamma1Upper1 L ℓ).map sl2zToPSL2R) fun z ↦ ?_
    have hγ := gamma1Upper0Twist_mem_Gamma1Upper0 hcop c
    rw [upper1DeckAut_apply_ofQuotient hcop hγ (gamma1Upper0Twist_apply_zero_zero hcop c),
      comapUpper1ToX1_apply_ofQuotient_mk, comapUpper1ToX1_apply_ofQuotient_mk]
    congr 2; apply Quotient.sound
    exact ⟨⟨sl2zToPSL2R (gamma1Upper0Twist hcop c), Subgroup.mem_map_of_mem _ hγ.1⟩,
      sl2zToPSL2R_smul _ z⟩
  rw [tateCurveUpper1, map_tateNormalForm]
  change tateNormalForm (upper1DeckAut hcop c (comapUpper1ToX1 L ℓ (tateA L)))
    (upper1DeckAut hcop c (comapUpper1ToX1 L ℓ (tateB L))) = _
  rw [hfix, hfix]

/-- The deck automorphism `upper1DeckAut hcop c` carries `(xQFunc, yQFunc)` to the coordinates of
`c.val • meromorphicPointQ`. -/
theorem upper1DeckAut_xQFunc_yQFunc {L ℓ : ℕ} (hL : 4 ≤ L) (hℓ : 2 ≤ ℓ)
    [NeZero L] [NeZero ℓ] [DecidableEq (RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ))]
    (hcop : Nat.Coprime ℓ L) (c : (ZMod ℓ)ˣ) :
    upper1DeckAut hcop c (xQFunc (L := L) (ℓ := ℓ) hL hℓ) =
      Affine.Point.xCoord ((c : ZMod ℓ).val • meromorphicPointQ (L := L) (ℓ := ℓ) hL hℓ) ∧
    upper1DeckAut hcop c (yQFunc (L := L) (ℓ := ℓ) hL hℓ) =
      Affine.Point.yCoord ((c : ZMod ℓ).val • meromorphicPointQ (L := L) (ℓ := ℓ) hL hℓ) := by
  have : (tateCurveUpper1 L ℓ).IsElliptic := isElliptic_tateCurveUpper1 hL
  have : Fact (1 < ℓ) := ⟨by omega⟩
  let K₁ := RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ)
  let m := (c : ZMod ℓ).val
  have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h0 ↦ c.ne_zero ((ZMod.val_eq_zero _).mp h0))
  have hmℓ : m < ℓ := ZMod.val_lt _
  have hmP_ne : m • meromorphicPointQ (L := L) (ℓ := ℓ) hL hℓ ≠ 0 :=
    nsmul_ne_zero_of_lt_addOrderOf hm0.ne' (by rw [addOrderOf_meromorphicPointQ hL hℓ]; exact hmℓ)
  cases hmP : (c : ZMod ℓ).val • meromorphicPointQ (L := L) (ℓ := ℓ) hL hℓ with
  | zero => exact (hmP_ne hmP).elim
  | some xm ym hmns =>
    simp only [Affine.Point.xCoord_some, Affine.Point.yCoord_some]
    have hpt : ∀ z : ℍ,
        upper1DeckAut hcop c (xQFunc hL hℓ) (.ofQuotient (Quotient.mk'' z)) =
          xm (.ofQuotient (Quotient.mk'' z)) ∧
        upper1DeckAut hcop c (yQFunc hL hℓ) (.ofQuotient (Quotient.mk'' z)) =
          ym (.ofQuotient (Quotient.mk'' z)) := fun z ↦ by
      let pt : X1Upper1 L ℓ := .ofQuotient (Quotient.mk'' z)
      let Wreg := tateCurveUpper1RegAt (L := L) (ℓ := ℓ) hL z
      have hxQ : xQFunc (L := L) (ℓ := ℓ) hL hℓ ∈ RegAt pt := by
        rw [mem_RegAt, xQFunc_ofQuotient_mk]; exact OnePoint.coe_ne_infty _
      have hyQ : yQFunc (L := L) (ℓ := ℓ) hL hℓ ∈ RegAt pt := by
        rw [mem_RegAt, yQFunc_ofQuotient_mk]; exact OnePoint.coe_ne_infty _
      have hevx : evalRegAt pt ⟨xQFunc hL hℓ, hxQ⟩ = xQUhp L ℓ hL z := by
        rw [evalRegAt_apply]
        exact RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe (xQFunc_ofQuotient_mk hL hℓ z)
      have hevy : evalRegAt pt ⟨yQFunc hL hℓ, hyQ⟩ = yQUhp L ℓ hL z := by
        rw [evalRegAt_apply]
        exact RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe (yQFunc_ofQuotient_mk hL hℓ z)
      obtain ⟨hns_z, hQ_z⟩ := tatePointQ_eq_some hL hℓ z
      have h1_val : (Wreg.map (RegAt pt).val.toRingHom).toAffine.Nonsingular
          (xQFunc hL hℓ) (yQFunc hL hℓ) := by
        rw [map_val_tateCurveUpper1RegAt]; exact nonsingular_xQFunc_yQFunc hL hℓ
      have h1_ev : (Wreg.map (evalRegAt pt).toRingHom).toAffine.Nonsingular
          (evalRegAt pt ⟨xQFunc hL hℓ, hxQ⟩) (evalRegAt pt ⟨yQFunc hL hℓ, hyQ⟩) := by
        rw [map_evalRegAt_tateCurveUpper1RegAt, hevx, hevy]; exact hns_z
      have hord_ev : addOrderOf (Affine.Point.some (evalRegAt pt ⟨xQFunc hL hℓ, hxQ⟩)
          (evalRegAt pt ⟨yQFunc hL hℓ, hyQ⟩) h1_ev) = ℓ := by
        have hEq : Affine.Point.some (evalRegAt pt ⟨xQFunc hL hℓ, hxQ⟩)
            (evalRegAt pt ⟨yQFunc hL hℓ, hyQ⟩) h1_ev =
            Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point)
              (map_evalRegAt_tateCurveUpper1RegAt hL z).symm)
              (tatePointQ (L := L) (ℓ := ℓ) hL z) := by
          rw [hQ_z]
          have hc : ∀ {E₁ E₂ : WeierstrassCurve ℂ} (h : E₁ = E₂) {x₁ y₁ x₂ y₂ : ℂ}
              (h₁ : E₁.toAffine.Nonsingular x₁ y₁) (h₂ : E₂.toAffine.Nonsingular x₂ y₂),
              x₁ = x₂ → y₁ = y₂ →
              Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) h)
                (.some x₁ y₁ h₁) = .some x₂ y₂ h₂ := by
            rintro E _ rfl _ _ _ _ _ _ rfl rfl; rfl
          exact (hc (map_evalRegAt_tateCurveUpper1RegAt (L := L) (ℓ := ℓ) hL z).symm
            hns_z h1_ev hevx.symm hevy.symm).symm
        have hco : ∀ {E₁ E₂ : WeierstrassCurve ℂ} (h : E₁ = E₂) (R : E₁.toAffine.Point),
            addOrderOf (Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) h) R) =
              addOrderOf R := by rintro E _ rfl R; rfl
        rw [hEq, hco (map_evalRegAt_tateCurveUpper1RegAt (L := L) (ℓ := ℓ) hL z).symm,
          addOrderOf_tatePointQ hL hℓ z]
      obtain ⟨xm', ym', hxm', hym', hm', hm'c, hm_eq, hmc_eq⟩ :=
        evalRegAt_point_nsmul Wreg hxQ hyQ h1_val h1_ev hord_ev hm0 hmℓ
      have hxy_eq : xm' = xm ∧ ym' = ym := by
        have hval := map_val_tateCurveUpper1RegAt (L := L) (ℓ := ℓ) hL z
        have htr : ∀ {E₁ E₂ : WeierstrassCurve K₁} (_h : E₁ = E₂) (n : ℕ)
            {x₁ y₁ x₂ y₂ : K₁} (ha : E₁.toAffine.Nonsingular x₁ y₁)
            (hb : E₂.toAffine.Nonsingular x₁ y₁)
            (hc : E₁.toAffine.Nonsingular x₂ y₂),
            n • Affine.Point.some x₁ y₁ ha = Affine.Point.some x₂ y₂ hc →
            ∀ {x₃ y₃ : K₁} (he : E₂.toAffine.Nonsingular x₃ y₃),
            n • Affine.Point.some x₁ y₁ hb = Affine.Point.some x₃ y₃ he →
            x₂ = x₃ ∧ y₂ = y₃ := by
          rintro E _ rfl n _ _ _ _ _ _ _ hA _ _ _ hB
          have hAB := hA.symm.trans hB
          injection hAB with hx hy
          exact ⟨hx, hy⟩
        exact htr hval m h1_val (nonsingular_xQFunc_yQFunc hL hℓ) hm' hm_eq hmns hmP
      have hγ := gamma1Upper0Twist_mem_Gamma1Upper0 hcop c
      have hc := gamma1Upper0Twist_apply_zero_zero hcop c
      rw [upper1DeckAut_apply_ofQuotient hcop hγ hc, upper1DeckAut_apply_ofQuotient hcop hγ hc,
        xQFunc_ofQuotient_mk, yQFunc_ofQuotient_mk, ← hxy_eq.1, ← hxy_eq.2,
        ← coe_evalRegAt pt ⟨xm', hxm'⟩, ← coe_evalRegAt pt ⟨ym', hym'⟩, OnePoint.coe_eq_coe,
        OnePoint.coe_eq_coe]
      have hsm := tatePointQ_smul_gamma1Upper0 hL hγ z
      have hord_z : (ℓ : ℤ) • tatePointQ (L := L) (ℓ := ℓ) hL z = 0 := by
        have h := addOrderOf_nsmul_eq_zero (tatePointQ (L := L) (ℓ := ℓ) hL z)
        rw [addOrderOf_tatePointQ hL hℓ z] at h
        simpa [natCast_zsmul] using h
      obtain ⟨k, hk⟩ : (ℓ : ℤ) ∣ (m : ℤ) - gamma1Upper0Twist hcop c 0 0 :=
        (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ ℓ).mp (by simp [m, hc])
      have hsm_m : (gamma1Upper0Twist hcop c 0 0 : ℤ) • tatePointQ (L := L) (ℓ := ℓ) hL z =
          m • tatePointQ (L := L) (ℓ := ℓ) hL z := by
        have : (gamma1Upper0Twist hcop c 0 0 : ℤ) = (m : ℤ) - k * (ℓ : ℤ) := by linarith
        rw [this, sub_zsmul, natCast_zsmul, mul_zsmul, hord_z, zsmul_zero]; simp
      rw [hsm_m] at hsm
      have hmz_eq : m • tatePointQ (L := L) (ℓ := ℓ) hL z =
          Affine.Point.some (evalRegAt pt ⟨xm', hxm'⟩) (evalRegAt pt ⟨ym', hym'⟩)
            (map_evalRegAt_tateCurveUpper1RegAt (L := L) (ℓ := ℓ) hL z ▸ hm'c) := by
        have hW := map_evalRegAt_tateCurveUpper1RegAt (L := L) (ℓ := ℓ) hL z
        have htr : ∀ {E₁ E₂ : WeierstrassCurve ℂ} (h : E₁ = E₂) (n : ℕ)
            {x₁ y₁ x₂ y₂ x₃ y₃ : ℂ} (ha : E₁.toAffine.Nonsingular x₁ y₁)
            (hb : E₂.toAffine.Nonsingular x₂ y₂)
            (hc : E₁.toAffine.Nonsingular x₃ y₃),
            x₁ = x₂ → y₁ = y₂ →
            n • Affine.Point.some x₁ y₁ ha = Affine.Point.some x₃ y₃ hc →
            n • Affine.Point.some x₂ y₂ hb = Affine.Point.some x₃ y₃ (h ▸ hc) := by
          rintro E _ rfl n _ _ _ _ _ _ _ _ _ rfl rfl hA; exact hA
        rw [hQ_z]
        exact htr hW m h1_ev hns_z hm'c hevx hevy hmc_eq
      rw [hmz_eq] at hsm
      have hx_cast : ∀ {E₁ E₂ : WeierstrassCurve ℂ} (h : E₁ = E₂) (R : E₁.toAffine.Point),
          Affine.Point.xCoord (Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point)
            h) R) = Affine.Point.xCoord R := by rintro E _ rfl R; rfl
      have hy_cast : ∀ {E₁ E₂ : WeierstrassCurve ℂ} (h : E₁ = E₂) (R : E₁.toAffine.Point),
          Affine.Point.yCoord (Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point)
            h) R) = Affine.Point.yCoord R := by rintro E _ rfl R; rfl
      have hE : tateNormalForm
            ((gamma1Upper0Twist hcop c • z).pointedWeierstrassCurve L).tateNormalFormCoeffs.1
            ((gamma1Upper0Twist hcop c • z).pointedWeierstrassCurve L).tateNormalFormCoeffs.2 =
          tateNormalForm (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.1
            (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.2 := by
        rw [tateNormalFormCoeffs_pointedWeierstrassCurve_smul_of_mem hγ.1 z]
      exact ⟨by
          have := congrArg Affine.Point.xCoord hsm
          rw [hx_cast hE] at this; simpa [xQUhp] using this,
        by
          have := congrArg Affine.Point.yCoord hsm
          rw [hy_cast hE] at this; simpa [yQUhp] using this⟩
    exact ⟨Subgroup.CompactifiedQuotient.meromorphicFunction_ext
        (Γ := (Gamma1Upper1 L ℓ).map sl2zToPSL2R) fun z ↦ (hpt z).1,
      Subgroup.CompactifiedQuotient.meromorphicFunction_ext
        (Γ := (Gamma1Upper1 L ℓ).map sl2zToPSL2R) fun z ↦ (hpt z).2⟩

end MeromorphicTorsion

end PaperLib.GaloisRepresentation.ModularNewform.ModularCurveIsogeny
