module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.ClassNumberOne.CMJValues
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.ComplexMultiplication

import PaperLib.NumberTheory.ClassGroup.ClassNumberBounds
import PaperLib.NumberTheory.ClassFieldHecke.ComplexTorus
import PaperLib.NumberTheory.ClassFieldHecke.DeuringReduction
import PaperLib.NumberTheory.ClassFieldHecke.SingularModuli
import PaperLib.NumberTheory.ClassFieldHecke.VeluPointMap
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Place
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny
import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
import TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem
import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Pair
import TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization

/-!
# Rational Elliptic Curves with Geometric Complex Multiplication

This module bridges geometric complex multiplication (`WeierstrassCurve.HasGeometricCM`) for
elliptic curves over `ℚ` to the thirteen imaginary quadratic orders of Picard number one and the
thirteen rational CM `j`-invariants `WeierstrassCurve.cmJInvariantsRat`:

1. **Invariance under `j`-equality (standard Lean axioms)**: over any field `F`, two elliptic curves
   with equal `j`-invariants simultaneously have or lack geometric complex multiplication
   (`WeierstrassCurve.hasGeometricCM_iff_of_j_eq`).
2. **Characterization via Picard number one (standard Lean axioms)**: an elliptic curve `W` over `ℚ`
   satisfies `W.HasGeometricCM` if and only if `(W.j : ℂ) = j(principalRoot n hn)` for some `-n < 0`
   with `#(TauCeti.primitiveReducedForms n) = 1`
   (`WeierstrassCurve.hasGeometricCM_iff_exists_pic_eq_one`). In particular, `W.j ∈ ℤ`
   (`WeierstrassCurve.exists_intCast_j_of_hasGeometricCM`), and every `W` with
   `W.j ∈ WeierstrassCurve.cmJInvariantsRat` has geometric complex multiplication
   (`WeierstrassCurve.hasGeometricCM_of_j_mem_cmJInvariantsRat`).
3. **Complete 13-value classification (`@[megatheorem_corollary]`)**: combining the unmarked
   Picard-number-one equivalence with
   `PaperLib.NumberTheory.ClassGroup.classNumberBounds_corollaries` yields
   `WeierstrassCurve.hasGeometricCM_iff_j_mem_cmJInvariantsRat` for elliptic curves over `ℚ`.

## Main declarations

- `WeierstrassCurve.hasGeometricCM_iff_of_j_eq`,
  `WeierstrassCurve.hasGeometricCM_iff_exists_pic_eq_one`,
  `WeierstrassCurve.exists_intCast_j_of_hasGeometricCM`,
  `WeierstrassCurve.not_hasGeometricCM_of_j_eq_one_half`,
  `WeierstrassCurve.hasGeometricCM_of_j_mem_cmJInvariantsRat`,
  `WeierstrassCurve.hasGeometricCM_shortCurve_j_neg_heegner`,
  `WeierstrassCurve.hasGeometricCM_iff_j_mem_cmJInvariantsRat`.
-/

public section

open Complex Filter Topology Polynomial WeierstrassCurve WeierstrassCurve.Affine
open TauCeti TauCeti.Isogeny TauCeti.BinaryQuadraticForm UpperHalfPlane
open scoped UpperHalfPlane ModularForm Finset PeriodPair

namespace WeierstrassCurve

/-! ### 1. Invariance of `HasGeometricCM` Under `j`-Equality -/

private lemma hasGeometricCM_of_j_eq {F : Type*} [Field F]
    (W₁ W₂ : WeierstrassCurve F) [W₁.IsElliptic] [W₂.IsElliptic] (hj : W₁.j = W₂.j)
    (h : W₁.HasGeometricCM) : W₂.HasGeometricCM := by
  classical
  let L := SeparableClosure F
  obtain ⟨f, hf⟩ := hasGeometricCM_iff.mp h
  have hjL : (W₁.baseChange L).j = (W₂.baseChange L).j := by
    change (W₁.map (algebraMap F L)).j = (W₂.map (algebraMap F L)).j
    rw [WeierstrassCurve.map_j, WeierstrassCurve.map_j, hj]
  obtain ⟨C, hC⟩ :=
    WeierstrassCurve.exists_variableChange_of_j_eq (W₁.baseChange L) (W₂.baseChange L) hjL
  let ι : Isogeny (W₁.baseChange L).toAffine (W₂.baseChange L).toAffine :=
    variableChangeIsogeny C hC
  let ι_inv : Isogeny (W₂.baseChange L).toAffine (W₁.baseChange L).toAffine :=
    variableChangeIsogeny C⁻¹ (by rw [← hC, inv_smul_smul])
  let g : W₂.GeometricEnd := (Hom.ofIsogeny ι).comp (f.comp (Hom.ofIsogeny ι_inv))
  refine hasGeometricCM_iff.mpr ⟨g, ?_⟩
  rintro ⟨n, hn⟩
  apply hf
  refine ⟨n, ?_⟩
  have hι_left : (Hom.ofIsogeny ι_inv).comp (Hom.ofIsogeny ι) = 1 := by
    rw [Hom.ofIsogeny_comp_ofIsogeny, variableChangeIsogeny_inv_comp, Hom.one_def, Hom.id_def]
  have hstep1 : f = ((Hom.ofIsogeny ι_inv).comp g).comp (Hom.ofIsogeny ι) := by
    dsimp only [g]
    rw [← Hom.comp_assoc (Hom.ofIsogeny ι_inv) (Hom.ofIsogeny ι), hι_left, Hom.one_def,
      Hom.id_comp, Hom.comp_assoc, hι_left, Hom.one_def, Hom.comp_id]
  have hstep2 : ((Hom.ofIsogeny ι_inv).comp g).comp (Hom.ofIsogeny ι) =
      (Hom.ofIsogeny ι_inv).comp ((n : W₂.GeometricEnd).comp (Hom.ofIsogeny ι)) := by
    rw [← hn, Hom.comp_assoc]
  have hstep3 : (Hom.ofIsogeny ι_inv).comp ((n : W₂.GeometricEnd).comp (Hom.ofIsogeny ι)) =
      (n : W₁.GeometricEnd) := by
    rw [← zsmul_one n, Hom.zsmul_comp, Hom.one_def, Hom.id_comp, Hom.comp_zsmul, hι_left,
      zsmul_one]
  exact (hstep1.trans (hstep2.trans hstep3)).symm

/-- Over any field `F`, two elliptic curves with the same `j`-invariant simultaneously have or lack
geometric complex multiplication. -/
private theorem hasGeometricCM_iff_of_j_eq {F : Type*} [Field F]
    (W₁ W₂ : WeierstrassCurve F) [W₁.IsElliptic] [W₂.IsElliptic] (hj : W₁.j = W₂.j) :
    W₁.HasGeometricCM ↔ W₂.HasGeometricCM :=
  ⟨hasGeometricCM_of_j_eq W₁ W₂ hj, hasGeometricCM_of_j_eq W₂ W₁ hj.symm⟩

/-! ### 2. Complex Endomorphism on `τ.periodPair.weierstrassCurve` and Descent -/

private noncomputable def quadUpperRoot {b c : ℤ} (hdisc : b ^ 2 - 4 * c < 0) : ℍ :=
  ⟨((b : ℂ) + (Real.sqrt (4 * c - b ^ 2).toNat : ℂ) * Complex.I) / 2, by
    set D : ℕ := (4 * c - b ^ 2).toNat
    have hD_int : (D : ℤ) = 4 * c - b ^ 2 := Int.toNat_of_nonneg (by linarith)
    have hD_pos : 0 < D := by omega
    have hsqrt_pos : (0 : ℝ) < Real.sqrt D := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hD_pos)
    simp only [div_ofNat_im, add_im, intCast_im, mul_im, ofReal_re, Complex.I_im, mul_one,
      ofReal_im, Complex.I_re, mul_zero, add_zero, zero_add]
    linarith⟩

private lemma quadUpperRoot_principalRoot {n : ℕ} [NeZero n]
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) :
    let b : ℤ := -((-n : ℤ) % 2)
    let c : ℤ := ((-n : ℤ) % 2 + (n : ℤ)) / 4
    have hdisc : b ^ 2 - 4 * c < 0 := by
      have hn_pos : 0 < (n : ℤ) := Int.natCast_pos.mpr (NeZero.pos n)
      have h4c : 4 * c = (-n : ℤ) % 2 + (n : ℤ) :=
        Int.mul_ediv_cancel' (Int.dvd_iff_emod_eq_zero.mpr (by omega))
      have hb2 : b ^ 2 = (-n : ℤ) % 2 := by
        rcases Int.emod_two_eq_zero_or_one (-n : ℤ) with h2 | h2 <;> simp [b, h2]
      linarith
    quadUpperRoot hdisc = principalRoot n hn := by
  intro b c hdisc
  have h4c : 4 * c = (-n : ℤ) % 2 + (n : ℤ) :=
    Int.mul_ediv_cancel' (Int.dvd_iff_emod_eq_zero.mpr (by omega))
  have hb2 : b ^ 2 = (-n : ℤ) % 2 := by
    rcases Int.emod_two_eq_zero_or_one (-n : ℤ) with h2 | h2 <;> simp [b, h2]
  have hD_eq : (4 * c - b ^ 2).toNat = n := by
    have : 4 * c - b ^ 2 = (n : ℤ) := by linarith
    rw [this, Int.toNat_natCast]
  refine UpperHalfPlane.ext_re_im ?_ ?_
  · rw [re_principalRoot]
    change (((b : ℂ) + (Real.sqrt (4 * c - b ^ 2).toNat : ℂ) * Complex.I) / 2).re = _
    simp only [Complex.div_ofNat_re, Complex.add_re, Complex.intCast_re, Complex.mul_re,
      Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, b]
    push_cast; ring
  · rw [im_principalRoot]
    change (((b : ℂ) + (Real.sqrt (4 * c - b ^ 2).toNat : ℂ) * Complex.I) / 2).im = _
    simp only [Complex.div_ofNat_im, Complex.add_im, Complex.intCast_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero,
      add_zero, zero_add, hD_eq]

private lemma valuation_sum_lt_one_comm {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) {ι : Type*} (s : Finset ι)
    (f : ι → K) (hf : ∀ i ∈ s, v (f i) < 1) : v (∑ i ∈ s, f i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact v.map_add_lt (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem exists_cm_hom_periodPair {b c : ℤ} (hdisc : b ^ 2 - 4 * c < 0) :
    let τ := quadUpperRoot hdisc
    ∃ φ : Hom τ.periodPair.weierstrassCurve.toAffine τ.periodPair.weierstrassCurve.toAffine,
      φ ^ 2 - b • φ + c • (1 : Hom _ _) = 0 := by
  classical
  set D : ℕ := (4 * c - b ^ 2).toNat
  have hD_int : (D : ℤ) = 4 * c - b ^ 2 := Int.toNat_of_nonneg (by linarith)
  have hc_pos : 0 < c := by nlinarith [sq_nonneg b]
  set cN : ℕ := c.toNat
  have hcN_int : (cN : ℤ) = c := Int.toNat_of_nonneg hc_pos.le
  have hcN_pos : 0 < cN := by omega
  let τ : ℍ := quadUpperRoot hdisc
  have hτ_eq : (τ : ℂ) ^ 2 - (b : ℂ) * (τ : ℂ) + (c : ℂ) = 0 := by
    have hD_real : (Real.sqrt D : ℂ) ^ 2 = (D : ℂ) := by
      exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg D)
    have hD_c : (D : ℂ) = 4 * (c : ℂ) - (b : ℂ) ^ 2 := by exact_mod_cast hD_int
    change (((b : ℂ) + (Real.sqrt D : ℂ) * Complex.I) / 2) ^ 2 -
      (b : ℂ) * (((b : ℂ) + (Real.sqrt D : ℂ) * Complex.I) / 2) + (c : ℂ) = 0
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination ((Real.sqrt D : ℂ) ^ 2 * hI - hD_real - hD_c) / 4
  have hτ_ne : (τ : ℂ) ≠ 0 := τ.ne_zero
  let uτ : ℂˣ := Units.mk0 (τ : ℂ) hτ_ne
  let L : PeriodPair := τ.periodPair
  let L' : PeriodPair := uτ⁻¹ • L
  have hL_im : 0 < (τ : ℂ).im := τ.im_pos
  have hmem_L' : ∀ z : ℂ, z ∈ L'.lattice ↔ (τ : ℂ) * z ∈ L.lattice := fun z ↦ by
    have h1 := PeriodPair.mul_mem_lattice_smul_iff (L := L) (c := uτ⁻¹) (x := (τ : ℂ) * z)
    simpa [L', uτ, inv_mul_cancel_left₀ hτ_ne] using h1
  have hL_le_L' : L.lattice ≤ L'.lattice := by
    intro z hz
    rw [hmem_L']
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
    have h1 : (τ : ℂ) * (m * L.ω₁ + n * L.ω₂) =
        ((m * b + n : ℤ) : ℂ) * (τ : ℂ) + ((-m * c : ℤ) : ℂ) := by
      simp only [L, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one]
      push_cast
      linear_combination (m : ℂ) * hτ_eq
    rw [h1]
    exact UpperHalfPlane.intCast_mul_add_intCast_mem_lattice_periodPair τ (m * b + n) (-m * c)
  have hc_inv_mem : (cN : ℂ) * (τ : ℂ)⁻¹ ∈ L.lattice := by
    have h1 : (cN : ℂ) * (τ : ℂ)⁻¹ = (-1 : ℤ) * (τ : ℂ) + (b : ℤ) := by
      have hcC : (cN : ℂ) = (c : ℂ) := by exact_mod_cast hcN_int
      rw [hcC, mul_inv_eq_iff_eq_mul₀ hτ_ne]
      push_cast
      linear_combination hτ_eq
    rw [h1]
    exact UpperHalfPlane.intCast_mul_add_intCast_mem_lattice_periodPair τ (-1) b
  have hk_inv_mem_L' : ∀ k : ℤ, (k : ℂ) * (τ : ℂ)⁻¹ ∈ L'.lattice := fun k ↦ by
    rw [hmem_L', mul_left_comm, mul_inv_cancel₀ hτ_ne, mul_one]
    simpa using UpperHalfPlane.intCast_mul_add_intCast_mem_lattice_periodPair τ 0 k
  have hk_mem_L_iff :
      ∀ k : ℤ, (k : ℂ) * (τ : ℂ)⁻¹ ∈ L.lattice ↔ (c : ℤ) ∣ k := by
    intro k
    constructor
    · intro hk
      obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hk
      have hmul : (k : ℂ) = ((m * b + n : ℤ) : ℂ) * (τ : ℂ) + ((-m * c : ℤ) : ℂ) := by
        have h2 := congrArg ((τ : ℂ) * ·) hmn
        simp only [L, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one,
          mul_left_comm _ (k : ℂ), mul_inv_cancel₀ hτ_ne] at h2
        push_cast
        linear_combination -h2 + (m : ℂ) * hτ_eq
      have him := congrArg Complex.im hmul
      simp only [intCast_im, add_im, mul_im, intCast_re, zero_mul, add_zero] at him
      have hmbn : (m * b + n : ℤ) = 0 := by
        have h0 : ((m * b + n : ℤ) : ℝ) = 0 := (mul_eq_zero.mp him.symm).resolve_right hL_im.ne'
        exact_mod_cast h0
      have hre := congrArg Complex.re hmul
      simp only [hmbn, Int.cast_zero, zero_mul, zero_add, intCast_re] at hre
      have hk_eq : k = -m * c := by exact_mod_cast hre
      exact ⟨-m, by linarith⟩
    · rintro ⟨q, rfl⟩
      have h1 : ((c * q : ℤ) : ℂ) * (τ : ℂ)⁻¹ = q • ((cN : ℂ) * (τ : ℂ)⁻¹) := by
        have hcC : (cN : ℂ) = (c : ℂ) := by exact_mod_cast hcN_int
        rw [zsmul_eq_mul, hcC]
        push_cast
        ring
      rw [h1]
      exact Submodule.smul_mem L.lattice q hc_inv_mem
  have hcoset : ∀ z ∈ L'.lattice,
      ∃ k ∈ Finset.range cN, z - (k : ℂ) * (τ : ℂ)⁻¹ ∈ L.lattice := by
    intro z hz
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp ((hmem_L' z).mp hz)
    set r : ℕ := (n % c).toNat
    have hr_nonneg : 0 ≤ n % c := Int.emod_nonneg n hc_pos.ne'
    have hr_int : (r : ℤ) = n % c := Int.toNat_of_nonneg hr_nonneg
    have hr_lt : r < cN := by
      have hlt : n % c < c := Int.emod_lt_of_pos n hc_pos
      omega
    refine ⟨r, Finset.mem_range.mpr hr_lt, ?_⟩
    have hz_eq : z = (m : ℂ) + (n : ℂ) * (τ : ℂ)⁻¹ := by
      simp only [L, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂,
        mul_one] at hmn
      have h1 : (τ : ℂ) * z = (τ : ℂ) * ((m : ℂ) + (n : ℂ) * (τ : ℂ)⁻¹) := by
        rw [mul_add, mul_left_comm, mul_inv_cancel₀ hτ_ne, mul_one,
          mul_comm (τ : ℂ) (m : ℂ)]
        exact hmn.symm
      exact mul_left_cancel₀ hτ_ne h1
    have hdiff : z - (r : ℂ) * (τ : ℂ)⁻¹ =
        (m : ℂ) + ((n - r : ℤ) : ℂ) * (τ : ℂ)⁻¹ := by
      rw [hz_eq]; push_cast; ring
    rw [hdiff]
    refine add_mem
      (by simpa using UpperHalfPlane.intCast_mul_add_intCast_mem_lattice_periodPair τ 0 m)
      ((hk_mem_L_iff (n - r)).mpr ?_)
    rw [hr_int]
    exact ⟨n / c, by linarith [Int.emod_add_mul_ediv n c]⟩
  let E_L : WeierstrassCurve.Affine ℂ := L.weierstrassCurve.toAffine
  let equivE := Affine.Point.equivBaseChangeSelf E_L
  let Φ : AddSubgroup (E_L⁄ℂ).toAffine.Point :=
    (L'.lattice.toAddSubgroup.map L.weierstrassPointHom).map equivE.toAddMonoidHom
  let fΦ : Fin cN → Φ := fun k ↦
    ⟨equivE (L.weierstrassPoint ((k.1 : ℂ) * (τ : ℂ)⁻¹)),
      ⟨L.weierstrassPoint ((k.1 : ℂ) * (τ : ℂ)⁻¹),
        ⟨(k.1 : ℂ) * (τ : ℂ)⁻¹, by simpa using hk_inv_mem_L' k.1,
          L.weierstrassPointHom_apply _⟩, rfl⟩⟩
  have hfΦ_bij : Function.Bijective fΦ := by
    constructor
    · intro k₁ k₂ h
      have h1 : L.weierstrassPoint ((k₁.1 : ℂ) * (τ : ℂ)⁻¹) =
          L.weierstrassPoint ((k₂.1 : ℂ) * (τ : ℂ)⁻¹) :=
        equivE.injective (congrArg Subtype.val h)
      have hsub :
          (((k₁.1 : ℤ) - (k₂.1 : ℤ) : ℤ) : ℂ) * (τ : ℂ)⁻¹ ∈ L.lattice := by
        rw [← L.weierstrassPoint_eq_zero_iff]
        have heq : (((k₁.1 : ℤ) - (k₂.1 : ℤ) : ℤ) : ℂ) * (τ : ℂ)⁻¹ =
            (k₁.1 : ℂ) * (τ : ℂ)⁻¹ + -((k₂.1 : ℂ) * (τ : ℂ)⁻¹) := by
          push_cast; ring
        rw [heq, L.weierstrassPoint_add, L.weierstrassPoint_neg, h1, add_neg_cancel]
      have hdvd : c ∣ ((k₁.1 : ℤ) - (k₂.1 : ℤ)) := (hk_mem_L_iff _).mp hsub
      have hlt₁ : (k₁.1 : ℤ) < c := by omega
      have hlt₂ : (k₂.1 : ℤ) < c := by omega
      obtain ⟨q, hq⟩ := hdvd
      have hq0 : q = 0 := by nlinarith
      subst hq0
      exact Fin.ext (by omega)
    · rintro ⟨Q, ⟨P, ⟨z, hz, rfl⟩, rfl⟩⟩
      obtain ⟨k, hk, hzk⟩ := hcoset z hz
      refine ⟨⟨k, Finset.mem_range.mp hk⟩, Subtype.ext (congrArg equivE ?_)⟩
      have hz_eq : z = (k : ℂ) * (τ : ℂ)⁻¹ +
          (⟨z - (k : ℂ) * (τ : ℂ)⁻¹, hzk⟩ : L.lattice) := by simp
      conv_rhs => rw [hz_eq]
      rw [L.weierstrassPointHom_apply]
      exact (L.weierstrassPoint_add_coe _ _).symm
  have hΦ_fin : Finite Φ := Finite.of_surjective fΦ hfΦ_bij.2
  let _ : Fintype Φ := Fintype.ofFinite Φ
  let G : ℂ → ℂ := fun z ↦
    ℘[L'] z - ∑ k : Fin cN,
      if k.1 = 0 then ℘[L] z
      else ℘[L] (z + (k.1 : ℂ) * (τ : ℂ)⁻¹) - ℘[L] ((k.1 : ℂ) * (τ : ℂ)⁻¹)
  have hk_not_mem : ∀ k : Fin cN, k.1 ≠ 0 → (k.1 : ℂ) * (τ : ℂ)⁻¹ ∉ L.lattice := by
    intro k hk hmem
    have hdvd : c ∣ (k.1 : ℤ) := by simpa using (hk_mem_L_iff (k.1 : ℤ)).mp hmem
    obtain ⟨q, hq⟩ := hdvd
    have hlt : (k.1 : ℤ) < c := by omega
    have hq0 : q = 0 := by nlinarith
    subst hq0; omega
  have hG_per : ∀ w ∈ L'.lattice, Function.Periodic G w := by
    intro w hw z
    have hL'_eq : ℘[L'] (z + w) = ℘[L'] z := L'.weierstrassP_add_coe z ⟨w, hw⟩
    obtain ⟨kw, hkw_mem, hkw_sub⟩ := hcoset w hw
    let σ : Fin cN ≃ Fin cN :=
      { toFun := fun k ↦ ⟨(k.1 + kw) % cN, Nat.mod_lt _ hcN_pos⟩
        invFun := fun k ↦ ⟨(k.1 + (cN - kw)) % cN, Nat.mod_lt _ hcN_pos⟩
        left_inv := fun k ↦ by
          ext; dsimp
          have hkw_lt : kw < cN := Finset.mem_range.mp hkw_mem
          have h1 : (k.1 + kw) % cN + (cN - kw) ≡ k.1 + cN [MOD cN] := by
            have := Nat.ModEq.add_right (cN - kw) (Nat.mod_modEq (k.1 + kw) cN)
            simpa [Nat.add_assoc, Nat.add_sub_of_le hkw_lt.le] using this
          rw [Nat.ModEq] at h1
          simpa [Nat.mod_eq_of_lt k.2] using h1
        right_inv := fun k ↦ by
          ext; dsimp
          have hkw_lt : kw < cN := Finset.mem_range.mp hkw_mem
          have h1 : (k.1 + (cN - kw)) % cN + kw ≡ k.1 + cN [MOD cN] := by
            have := Nat.ModEq.add_right kw (Nat.mod_modEq (k.1 + (cN - kw)) cN)
            simpa [Nat.add_assoc, Nat.sub_add_cancel hkw_lt.le] using this
          rw [Nat.ModEq] at h1
          simpa [Nat.mod_eq_of_lt k.2] using h1 }
    have hshift : ∀ k : Fin cN,
        ℘[L] (z + w + (k.1 : ℂ) * (τ : ℂ)⁻¹) =
          ℘[L] (z + ((σ k).1 : ℂ) * (τ : ℂ)⁻¹) := by
      intro k
      have hmod : (c : ℤ) ∣ (((k.1 : ℤ) + (kw : ℤ)) - ((σ k).1 : ℤ)) := by
        have hdiv : (cN : ℤ) * ((k.1 + kw) / cN : ℕ) + ((k.1 + kw) % cN : ℕ) =
            (k.1 : ℤ) + (kw : ℤ) := by
          exact_mod_cast Nat.div_add_mod (k.1 + kw) cN
        refine ⟨((k.1 + kw) / cN : ℕ), ?_⟩
        change (k.1 : ℤ) + (kw : ℤ) - ((k.1 + kw) % cN : ℕ) = c * ((k.1 + kw) / cN : ℕ)
        rw [← hcN_int]; linarith
      have hdiff_L : (w - (kw : ℂ) * (τ : ℂ)⁻¹) +
          ((((k.1 : ℤ) + (kw : ℤ)) - ((σ k).1 : ℤ) : ℤ) : ℂ) * (τ : ℂ)⁻¹ ∈
            L.lattice :=
        add_mem hkw_sub ((hk_mem_L_iff _).mpr hmod)
      have heq : z + w + (k.1 : ℂ) * (τ : ℂ)⁻¹ =
          (z + ((σ k).1 : ℂ) * (τ : ℂ)⁻¹) +
            ((⟨_, hdiff_L⟩ : L.lattice) : ℂ) := by
        push_cast; ring
      rw [heq, L.weierstrassP_add_coe]
    have hsum_eq :
        (∑ k : Fin cN, if k.1 = 0 then ℘[L] (z + w)
          else ℘[L] (z + w + (k.1 : ℂ) * (τ : ℂ)⁻¹) -
            ℘[L] ((k.1 : ℂ) * (τ : ℂ)⁻¹)) =
        (∑ k : Fin cN, if k.1 = 0 then ℘[L] z
          else ℘[L] (z + (k.1 : ℂ) * (τ : ℂ)⁻¹) -
            ℘[L] ((k.1 : ℂ) * (τ : ℂ)⁻¹)) := by
      have hsplit : ∀ u : ℂ,
          (∑ k : Fin cN, if k.1 = 0 then ℘[L] u
            else ℘[L] (u + (k.1 : ℂ) * (τ : ℂ)⁻¹) -
              ℘[L] ((k.1 : ℂ) * (τ : ℂ)⁻¹)) =
          (∑ k : Fin cN, ℘[L] (u + (k.1 : ℂ) * (τ : ℂ)⁻¹)) -
          (∑ k : Fin cN,
            if k.1 = 0 then (0 : ℂ) else ℘[L] ((k.1 : ℂ) * (τ : ℂ)⁻¹)) := by
        intro u
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs with hk0 <;> simp [hk0]
      rw [hsplit (z + w), hsplit z]
      congr 1
      calc ∑ k : Fin cN, ℘[L] (z + w + (k.1 : ℂ) * (τ : ℂ)⁻¹)
          = ∑ k : Fin cN, ℘[L] (z + ((σ k).1 : ℂ) * (τ : ℂ)⁻¹) :=
            Finset.sum_congr rfl fun k _ ↦ hshift k
        _ = ∑ k : Fin cN, ℘[L] (z + (k.1 : ℂ) * (τ : ℂ)⁻¹) :=
            Equiv.sum_comp σ fun k ↦ ℘[L] (z + (k.1 : ℂ) * (τ : ℂ)⁻¹)
    simp only [G, hL'_eq, hsum_eq]
  have hG_off : ∀ z ∉ L'.lattice, DifferentiableAt ℂ G z := by
    intro z hz
    have h1 : DifferentiableAt ℂ ℘[L'] z :=
      (L'.analyticOnNhd_weierstrassP z hz).differentiableAt
    have h2 : DifferentiableAt ℂ (fun u ↦ ∑ k : Fin cN,
        if k.1 = 0 then ℘[L] u
        else ℘[L] (u + (k.1 : ℂ) * (τ : ℂ)⁻¹) -
          ℘[L] ((k.1 : ℂ) * (τ : ℂ)⁻¹)) z := by
      refine DifferentiableAt.fun_sum fun k _ ↦ ?_
      split_ifs with hk0
      · exact (L.analyticOnNhd_weierstrassP z (fun h ↦ hz (hL_le_L' h))).differentiableAt
      · have hnotL : z + (k.1 : ℂ) * (τ : ℂ)⁻¹ ∉ L.lattice := fun h ↦ by
          have : z = (z + (k.1 : ℂ) * (τ : ℂ)⁻¹) - (k.1 : ℂ) * (τ : ℂ)⁻¹ := by ring
          exact hz (this ▸ sub_mem (hL_le_L' h) (hk_inv_mem_L' k.1))
        exact ((L.analyticOnNhd_weierstrassP _ hnotL).differentiableAt.comp z
          (differentiableAt_id.add (differentiableAt_const _))).sub (differentiableAt_const _)
    exact h1.sub h2
  have hG_zero_val : G 0 = 0 := by simp [G, PeriodPair.weierstrassP_zero]
  have hG_at_zero : DifferentiableAt ℂ G 0 := by
    let H : ℂ → ℂ := fun z ↦
      (L'.weierstrassPExcept 0 z - L.weierstrassPExcept 0 z) - ∑ k : Fin cN,
        if k.1 = 0 then (0 : ℂ)
        else ℘[L] (z + (k.1 : ℂ) * (τ : ℂ)⁻¹) - ℘[L] ((k.1 : ℂ) * (τ : ℂ)⁻¹)
    have hH_diff : DifferentiableAt ℂ H 0 := by
      have h1 : DifferentiableAt ℂ
          (fun z ↦ L'.weierstrassPExcept 0 z - L.weierstrassPExcept 0 z) 0 :=
        (L'.analyticAt_weierstrassPExcept 0).differentiableAt.sub
          (L.analyticAt_weierstrassPExcept 0).differentiableAt
      have h2 : DifferentiableAt ℂ (fun z ↦ ∑ k : Fin cN,
          if k.1 = 0 then (0 : ℂ)
          else ℘[L] (z + (k.1 : ℂ) * (τ : ℂ)⁻¹) -
            ℘[L] ((k.1 : ℂ) * (τ : ℂ)⁻¹)) 0 := by
        refine DifferentiableAt.fun_sum fun k _ ↦ ?_
        split_ifs with hk0
        · exact differentiableAt_const _
        · have hnot : (0 : ℂ) + (k.1 : ℂ) * (τ : ℂ)⁻¹ ∉ L.lattice := by
            simpa using hk_not_mem k hk0
          exact ((L.analyticOnNhd_weierstrassP _ hnot).differentiableAt.comp
            0 (differentiableAt_id.add (differentiableAt_const _))).sub
            (differentiableAt_const _)
      exact h1.sub h2
    refine hH_diff.congr_of_eventuallyEq ?_
    filter_upwards [Filter.univ_mem] with z _
    rcases eq_or_ne z 0 with rfl | _
    · simp [H, hG_zero_val]
    · have h0L' : L'.weierstrassPExcept 0 z = ℘[L'] z - 1 / z ^ 2 := by
        have hd := L'.weierstrassPExcept_def ⟨0, zero_mem _⟩ z
        simp only [sq, mul_zero, div_zero, sub_zero, zero_sub] at hd
        linear_combination hd
      have h0L : L.weierstrassPExcept 0 z = ℘[L] z - 1 / z ^ 2 := by
        have hd := L.weierstrassPExcept_def ⟨0, zero_mem _⟩ z
        simp only [sq, mul_zero, div_zero, sub_zero, zero_sub] at hd
        linear_combination hd
      have hsum_diff :
          (∑ k : Fin cN, if k.1 = 0 then ℘[L] z
            else ℘[L] (z + (k.1 : ℂ) * (τ : ℂ)⁻¹) -
              ℘[L] ((k.1 : ℂ) * (τ : ℂ)⁻¹)) -
          (∑ k : Fin cN, if k.1 = 0 then (0 : ℂ)
            else ℘[L] (z + (k.1 : ℂ) * (τ : ℂ)⁻¹) -
              ℘[L] ((k.1 : ℂ) * (τ : ℂ)⁻¹)) =
          ℘[L] z := by
        rw [← Finset.sum_sub_distrib]
        have hterm : ∀ k : Fin cN,
            (if k.1 = 0 then ℘[L] z
              else ℘[L] (z + (k.1 : ℂ) * (τ : ℂ)⁻¹) -
                ℘[L] ((k.1 : ℂ) * (τ : ℂ)⁻¹)) -
            (if k.1 = 0 then (0 : ℂ)
              else ℘[L] (z + (k.1 : ℂ) * (τ : ℂ)⁻¹) -
                ℘[L] ((k.1 : ℂ) * (τ : ℂ)⁻¹)) =
            if k = ⟨0, hcN_pos⟩ then ℘[L] z else 0 := by
          intro k
          by_cases hk0 : k.1 = 0
          · have : k = ⟨0, hcN_pos⟩ := Fin.ext hk0
            simp [this]
          · have : k ≠ ⟨0, hcN_pos⟩ := fun h ↦ hk0 (congrArg Fin.val h)
            simp [hk0, this]
        simp [hterm]
      simp only [G, H, h0L', h0L]
      linear_combination -hsum_diff
  have hG_diff : Differentiable ℂ G := L'.differentiable_of_periodic hG_per hG_at_zero hG_off
  have hG_eq_zero : ∀ z : ℂ, G z = 0 := fun z ↦ by
    have hconst := Differentiable.apply_eq_apply_of_bounded hG_diff
      (IsZLattice.isCompact_range_of_periodic L'.lattice G hG_diff.continuous
        (fun u w hw ↦ hG_per w hw u)).isBounded z 0
    rwa [hG_zero_val] at hconst
  have hx_sum : ∀ z ∉ L'.lattice,
      ℘[L'] z = ∑ Q : Φ,
        (Point.xCoord (equivE (L.weierstrassPoint z) + Q.1) - Point.xCoord Q.1) := by
    intro z hz
    have hGz := sub_eq_zero.mp (hG_eq_zero z)
    rw [hGz, ← hfΦ_bij.sum_comp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hzk_notL : z + (k.1 : ℂ) * (τ : ℂ)⁻¹ ∉ L.lattice := fun h ↦
      hz (by simpa using sub_mem (hL_le_L' h) (hk_inv_mem_L' k.1))
    have hadd : equivE (L.weierstrassPoint z) + (fΦ k).1 =
        equivE (L.weierstrassPoint (z + (k.1 : ℂ) * (τ : ℂ)⁻¹)) := by
      simp only [fΦ, ← map_add, ← L.weierstrassPoint_add]
    have hx_add : Point.xCoord (equivE (L.weierstrassPoint z) + (fΦ k).1) =
        ℘[L] (z + (k.1 : ℂ) * (τ : ℂ)⁻¹) := by
      rw [hadd, L.weierstrassPoint_of_notMem hzk_notL, Point.equivBaseChangeSelf_some,
        Point.xCoord_some]
    split_ifs with hk0
    · have hk_eq : (k.1 : ℂ) * (τ : ℂ)⁻¹ = 0 := by simp [hk0]
      have hQ0 : (fΦ k).1 = 0 := by simp [fΦ, hk_eq, L.weierstrassPoint_zero]
      rw [hx_add, hQ0, hk_eq, add_zero, Point.xCoord_zero, sub_zero]
    · rw [hx_add]
      have hxQ : Point.xCoord (fΦ k).1 = ℘[L] ((k.1 : ℂ) * (τ : ℂ)⁻¹) := by
        change Point.xCoord (equivE (L.weierstrassPoint ((k.1 : ℂ) * (τ : ℂ)⁻¹))) = _
        rw [L.weierstrassPoint_of_notMem (hk_not_mem k hk0), Point.equivBaseChangeSelf_some,
          Point.xCoord_some]
      rw [hxQ]
  have hy_sum_const : (∑ Q : Φ, Point.yCoord Q.1) = 0 := by
    have hneg : ∀ Q : Φ, Point.yCoord (-Q.1) = -Point.yCoord Q.1 := fun Q ↦ by
      rcases Q.1 with _ | ⟨x, y, hxy⟩
      · change Point.yCoord (-(0 : (E_L⁄ℂ).toAffine.Point)) = -Point.yCoord (0 : _)
        simp
      · simp [Point.neg_some, WeierstrassCurve.Affine.negY, E_L]
    have h1 : (∑ Q : Φ, Point.yCoord Q.1) = -(∑ Q : Φ, Point.yCoord Q.1) := by
      calc ∑ Q : Φ, Point.yCoord Q.1
          = ∑ Q : Φ, Point.yCoord (-Q).1 :=
            (Fintype.sum_equiv (Equiv.neg Φ) _ _ fun _ ↦ rfl).symm
        _ = ∑ Q : Φ, -Point.yCoord Q.1 := Finset.sum_congr rfl fun Q _ ↦ hneg Q
        _ = -(∑ Q : Φ, Point.yCoord Q.1) :=
            Finset.sum_neg_distrib (s := Finset.univ) (f := fun Q : Φ ↦ Point.yCoord Q.1)
    linear_combination h1 / 2
  have hy_sum : ∀ z ∉ L'.lattice,
      ℘'[L'] z / 2 = ∑ Q : Φ,
        (Point.yCoord (equivE (L.weierstrassPoint z) + Q.1) - Point.yCoord Q.1) := by
    intro z hz
    have hderiv_G : HasDerivAt G
        (℘'[L'] z - ∑ k : Fin cN,
          if k.1 = 0 then ℘'[L] z else ℘'[L] (z + (k.1 : ℂ) * (τ : ℂ)⁻¹)) z := by
      refine (L'.hasDerivAt_weierstrassP hz).sub ?_
      refine HasDerivAt.fun_sum fun k _ ↦ ?_
      split_ifs with hk0
      · exact L.hasDerivAt_weierstrassP (fun h ↦ hz (hL_le_L' h))
      · have hnotL : z + (k.1 : ℂ) * (τ : ℂ)⁻¹ ∉ L.lattice := fun h ↦
          hz (by simpa using sub_mem (hL_le_L' h) (hk_inv_mem_L' k.1))
        simpa using ((L.hasDerivAt_weierstrassP hnotL).comp z
          ((hasDerivAt_id z).add_const ((k.1 : ℂ) * (τ : ℂ)⁻¹))).sub_const
          (℘[L] ((k.1 : ℂ) * (τ : ℂ)⁻¹))
    have hderiv_zero : HasDerivAt G 0 z := by
      simpa [show G = fun _ ↦ (0 : ℂ) from funext hG_eq_zero] using hasDerivAt_const z (0 : ℂ)
    have hEq := sub_eq_zero.mp (hderiv_G.unique hderiv_zero)
    rw [Finset.sum_sub_distrib, hy_sum_const, sub_zero, ← hfΦ_bij.sum_comp, hEq, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hzk_notL : z + (k.1 : ℂ) * (τ : ℂ)⁻¹ ∉ L.lattice := fun h ↦
      hz (by simpa using sub_mem (hL_le_L' h) (hk_inv_mem_L' k.1))
    have hadd : equivE (L.weierstrassPoint z) + (fΦ k).1 =
        equivE (L.weierstrassPoint (z + (k.1 : ℂ) * (τ : ℂ)⁻¹)) := by
      simp only [fΦ, ← map_add, ← L.weierstrassPoint_add]
    rw [hadd, L.weierstrassPoint_of_notMem hzk_notL, Point.equivBaseChangeSelf_some,
      Point.yCoord_some]
    split_ifs with hk0
    · simp [hk0]
    · rfl
  have hval_velu : ∀ z ∉ L'.lattice,
      let w := (E_L.pointEquivDegreeOnePlace (L.weierstrassPoint z)).1
      w.valuation (veluX E_L Φ - algebraMap ℂ E_L.FunctionField (℘[L'] z)) < 1 ∧
      w.valuation (veluY E_L Φ - algebraMap ℂ E_L.FunctionField (℘'[L'] z / 2)) < 1 := by
    intro z hz w
    have htrans_lt : ∀ Q : Φ,
        w.valuation (translation E_L Q.1 (genericX E_L) -
          algebraMap ℂ E_L.FunctionField
            (Point.xCoord (equivE (L.weierstrassPoint z) + Q.1))) < 1 ∧
        w.valuation (translation E_L Q.1 (genericY E_L) -
          algebraMap ℂ E_L.FunctionField
            (Point.yCoord (equivE (L.weierstrassPoint z) + Q.1))) < 1 := by
      intro Q
      obtain ⟨k, hk⟩ := hfΦ_bij.2 Q
      let R : E_L.Point := L.weierstrassPoint ((k.1 : ℂ) * (τ : ℂ)⁻¹)
      have hQR : Q.1 = equivE R := by rw [← hk]
      have hzk_notL : z + (k.1 : ℂ) * (τ : ℂ)⁻¹ ∉ L.lattice := fun h ↦
        hz (by simpa using sub_mem (hL_le_L' h) (hk_inv_mem_L' k.1))
      have hPR : L.weierstrassPoint z + R =
          .some (℘[L] (z + (k.1 : ℂ) * (τ : ℂ)⁻¹))
            (℘'[L] (z + (k.1 : ℂ) * (τ : ℂ)⁻¹) / 2)
            (L.nonsingular_weierstrassP hzk_notL) := by
        rw [← L.weierstrassPoint_add, L.weierstrassPoint_of_notMem hzk_notL]
      have hplace : (translation E_L Q.1)⁻¹ • w =
          (E_L.pointEquivDegreeOnePlace (L.weierstrassPoint z + R)).1 := by
        rw [hQR, ← translation_neg, ← map_neg, translation_smul_pointEquivDegreeOnePlace,
          sub_neg_eq_add]
      have hxC : Point.xCoord (equivE (L.weierstrassPoint z) + Q.1) =
          ℘[L] (z + (k.1 : ℂ) * (τ : ℂ)⁻¹) := by
        rw [hQR, ← map_add, hPR, Point.equivBaseChangeSelf_some, Point.xCoord_some]
      have hyC : Point.yCoord (equivE (L.weierstrassPoint z) + Q.1) =
          ℘'[L] (z + (k.1 : ℂ) * (τ : ℂ)⁻¹) / 2 := by
        rw [hQR, ← map_add, hPR, Point.equivBaseChangeSelf_some, Point.yCoord_some]
      have hval_rew : ∀ f : E_L.FunctionField,
          w.valuation (translation E_L Q.1 f) =
            ((translation E_L Q.1)⁻¹ • w).valuation f := fun f ↦ by
        rw [Place.valuation_smul]; rfl
      have hmap_sub_x : translation E_L Q.1 (genericX E_L) -
          algebraMap ℂ E_L.FunctionField (℘[L] (z + (k.1 : ℂ) * (τ : ℂ)⁻¹)) =
          translation E_L Q.1 (genericX E_L -
            algebraMap ℂ E_L.FunctionField (℘[L] (z + (k.1 : ℂ) * (τ : ℂ)⁻¹))) := by
        rw [map_sub, AlgEquiv.commutes]
      have hmap_sub_y : translation E_L Q.1 (genericY E_L) -
          algebraMap ℂ E_L.FunctionField (℘'[L] (z + (k.1 : ℂ) * (τ : ℂ)⁻¹) / 2) =
          translation E_L Q.1 (genericY E_L -
            algebraMap ℂ E_L.FunctionField
              (℘'[L] (z + (k.1 : ℂ) * (τ : ℂ)⁻¹) / 2)) := by
        rw [map_sub, AlgEquiv.commutes]
      rw [hxC, hyC, hmap_sub_x, hmap_sub_y, hval_rew, hval_rew, hplace, hPR,
        coe_pointEquivDegreeOnePlace_some]
      exact ⟨valuation_pointPlace_genericX_sub_lt_one E_L (L.equation_weierstrassP hzk_notL),
        valuation_pointPlace_genericY_sub_lt_one E_L (L.equation_weierstrassP hzk_notL)⟩
    constructor
    · have hrew : veluX E_L Φ - algebraMap ℂ E_L.FunctionField (℘[L'] z) =
          ∑ Q : Φ, (translation E_L Q.1 (genericX E_L) -
            algebraMap ℂ E_L.FunctionField
              (Point.xCoord (equivE (L.weierstrassPoint z) + Q.1))) := by
        rw [hx_sum z hz, veluX_def, Finset.sum_sub_distrib, map_sub, map_sum, map_sum,
          sub_sub_sub_cancel_right, Finset.sum_sub_distrib]
      rw [hrew]
      exact valuation_sum_lt_one_comm w.valuation Finset.univ _ fun Q _ ↦ (htrans_lt Q).1
    · have hrew : veluY E_L Φ - algebraMap ℂ E_L.FunctionField (℘'[L'] z / 2) =
          ∑ Q : Φ, (translation E_L Q.1 (genericY E_L) -
            algebraMap ℂ E_L.FunctionField
              (Point.yCoord (equivE (L.weierstrassPoint z) + Q.1))) := by
        rw [hy_sum z hz, veluY_def, Finset.sum_sub_distrib, map_sub, map_sum, map_sum,
          sub_sub_sub_cancel_right, Finset.sum_sub_distrib]
      rw [hrew]
      exact valuation_sum_lt_one_comm w.valuation Finset.univ _ fun Q _ ↦ (htrans_lt Q).2
  let V : WeierstrassCurve ℂ := veluCurve E_L Φ
  have hV_eq_pt : ∀ z ∉ L'.lattice, V.toAffine.Equation (℘[L'] z) (℘'[L'] z / 2) := by
    intro z hz
    let w := (E_L.pointEquivDegreeOnePlace (L.weierstrassPoint z)).1
    have hw_deg : w.degree = 1 := (E_L.pointEquivDegreeOnePlace (L.weierstrassPoint z)).2
    have hXY_ns :
        (V.baseChange E_L.FunctionField).toAffine.Nonsingular (veluX E_L Φ) (veluY E_L Φ) :=
      (equation_iff_nonsingular).mp (equation_veluX_veluY E_L Φ)
    have hred := reductionOfDegreeEqOne_some V.toAffine hw_deg hXY_ns (hval_velu z hz).1
      (hval_velu z hz).2
    have hns : ((V.toAffine)⁄ℂ).toAffine.Nonsingular (℘[L'] z) (℘'[L'] z / 2) := by
      have hthis := hred
      rcases h :
          reductionOfDegreeEqOne V.toAffine hw_deg (.some (veluX E_L Φ) (veluY E_L Φ) hXY_ns)
        with _ | ⟨a, b, hab⟩
      · rw [h] at hthis; exact absurd hthis (Point.some_ne_zero _).symm
      · rw [h] at hthis
        obtain ⟨rfl, rfl⟩ := Point.some.inj hthis.symm
        exact hab
    exact ((V.toAffine.map_nonsingular (algebraMap ℂ ℂ).injective _ _).mp hns).1
  have hV_eq_L' : V = L'.weierstrassCurve := by
    have hdiff_eq : ∀ z ∉ L'.lattice,
        (V.a₁ * ℘[L'] z + V.a₃) * (℘'[L'] z / 2) =
          V.a₂ * (℘[L'] z) ^ 2 + (V.a₄ - L'.weierstrassCurve.a₄) * ℘[L'] z +
            (V.a₆ - L'.weierstrassCurve.a₆) := by
      intro z hz
      have h1 := (Affine.equation_iff ..).mp (hV_eq_pt z hz)
      have h2 := (Affine.equation_iff ..).mp (L'.equation_weierstrassP hz)
      simp only [PeriodPair.weierstrassCurve_a₁, PeriodPair.weierstrassCurve_a₂,
        PeriodPair.weierstrassCurve_a₃] at h2
      linear_combination h1 - h2
    have hquad : ∀ x : ℂ,
        V.a₂ * x ^ 2 + (V.a₄ - L'.weierstrassCurve.a₄) * x +
          (V.a₆ - L'.weierstrassCurve.a₆) = 0 := by
      intro x
      obtain ⟨z, hz, rfl⟩ := L'.exists_weierstrassP_eq x
      have hpos := hdiff_eq z hz
      have hneg := hdiff_eq (-z) (fun h ↦ hz (by simpa using neg_mem h))
      rw [L'.weierstrassP_neg, L'.derivWeierstrassP_neg] at hneg
      linear_combination -(hpos + hneg) / 2
    have ha₆ : V.a₆ = L'.weierstrassCurve.a₆ := by
      have h0 := hquad 0; linear_combination h0
    have ha₂ : V.a₂ = 0 := by
      have h1 := hquad 1; have h2 := hquad (-1); linear_combination (h1 + h2) / 2 - ha₆
    have ha₄ : V.a₄ = L'.weierstrassCurve.a₄ := by
      have h1 := hquad 1; have h2 := hquad (-1); linear_combination (h1 - h2) / 2
    have hlin : ∀ x : ℂ,
        x ^ 3 + L'.weierstrassCurve.a₄ * x + L'.weierstrassCurve.a₆ ≠ 0 →
        V.a₁ * x + V.a₃ = 0 := by
      intro x hx
      obtain ⟨z, hz, rfl⟩ := L'.exists_weierstrassP_eq x
      have h1 := hdiff_eq z hz
      rw [ha₂, ha₄, ha₆] at h1
      have hy0 : ℘'[L'] z / 2 ≠ 0 := by
        intro h0
        have heq := (Affine.equation_iff ..).mp (L'.equation_weierstrassP hz)
        simp only [PeriodPair.weierstrassCurve_a₁, PeriodPair.weierstrassCurve_a₂,
          PeriodPair.weierstrassCurve_a₃] at heq
        apply hx
        linear_combination -heq + (℘'[L'] z / 2) * h0
      exact (mul_eq_zero.mp (by linear_combination h1)).resolve_right hy0
    let cub : ℂ[X] := X ^ 3 + C L'.weierstrassCurve.a₄ * X + C L'.weierstrassCurve.a₆
    have hcub_ne : cub ≠ 0 := by
      intro h0
      have h3 := congrArg (fun p : ℂ[X] ↦ p.coeff 3) h0
      simp [cub] at h3
    have hinf : ({x : ℂ | cub.eval x ≠ 0}).Infinite :=
      (Set.infinite_univ.sdiff (Polynomial.finite_setOfPred_isRoot hcub_ne)).mono fun x hx ↦
        (Set.mem_sdiff x).mp hx |>.2
    obtain ⟨x₁, hx₁⟩ := hinf.nonempty
    obtain ⟨x₂, hx₂, hne⟩ := (hinf.sdiff (Set.finite_singleton x₁)).nonempty
    have hlin₁ := hlin x₁ (by simpa [cub] using hx₁)
    have hlin₂ := hlin x₂ (by simpa [cub] using hx₂)
    have ha₁ : V.a₁ = 0 := by
      have hmul : V.a₁ * (x₁ - x₂) = 0 := by linear_combination hlin₁ - hlin₂
      exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr (Ne.symm hne))
    have ha₃ : V.a₃ = 0 := by linear_combination hlin₁ - x₁ * ha₁
    exact WeierstrassCurve.ext (by simp [ha₁]) (by simp [ha₂]) (by simp [ha₃]) ha₄ ha₆
  have hC : (⟨uτ, 0, 0, 0⟩ : VariableChange ℂ) • V = L.weierstrassCurve := by
    rw [hV_eq_L', PeriodPair.weierstrassCurve_smul (L := L) (c := uτ⁻¹), ← mul_smul]
    have h1 : (⟨uτ, 0, 0, 0⟩ * ⟨uτ⁻¹, 0, 0, 0⟩ : VariableChange ℂ) = 1 := by
      apply VariableChange.ext
      · exact mul_inv_cancel uτ
      · simp [VariableChange.mul_def, VariableChange.one_def]
      · simp [VariableChange.mul_def, VariableChange.one_def]
      · simp [VariableChange.mul_def, VariableChange.one_def]
    rw [h1, one_smul]
  let ψ_velu : Isogeny E_L V.toAffine := veluIsogeny E_L Φ
  let ψ_scale : Isogeny V.toAffine E_L := variableChangeIsogeny ⟨uτ, 0, 0, 0⟩ hC
  let φ : Hom E_L E_L := Hom.ofIsogeny (ψ_scale.comp ψ_velu)
  have hφ_pt : ∀ z : ℂ,
      φ.pointMap (L.weierstrassPoint z) = L.weierstrassPoint ((τ : ℂ) * z) := by
    intro z
    by_cases hz : z ∈ L'.lattice
    · have hτz : (τ : ℂ) * z ∈ L.lattice := (hmem_L' z).mp hz
      rw [L.weierstrassPoint_of_mem hτz]
      have hker : (Hom.ofIsogeny ψ_velu).pointMap (L.weierstrassPoint z) = 0 := by
        rw [Hom.pointMap_ofIsogeny_eq_toPointHom, ← Isogeny.mem_ker_iff_toPointHom_eq_zero,
          ker_veluIsogeny]
        exact ⟨L.weierstrassPoint z, ⟨z, hz, L.weierstrassPointHom_apply z⟩, rfl⟩
      dsimp only [φ]
      rw [← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap, hker, Hom.pointMap_zero]
    · have hτz_notL : (τ : ℂ) * z ∉ L.lattice := fun h ↦ hz ((hmem_L' z).mpr h)
      have hQ_notΦ : equivE (L.weierstrassPoint z) ∉ Φ := by
        intro hmem
        obtain ⟨P, ⟨w, hw, hPw0⟩, hPw⟩ := hmem
        have hPt : L.weierstrassPoint w = L.weierstrassPoint z := by
          rw [← L.weierstrassPointHom_apply, hPw0]
          exact equivE.injective hPw
        have hzw : z - w ∈ L.lattice := by
          rw [← L.weierstrassPoint_eq_zero_iff, sub_eq_add_neg, L.weierstrassPoint_add,
            L.weierstrassPoint_neg, hPt, add_neg_cancel]
        exact hz (add_sub_cancel w z ▸ add_mem hw (hL_le_L' hzw))
      have hvelu_coords := TauCeti.VeluPointMap.pointMap_velu_coords Φ ψ_velu
        (fieldPullback_veluIsogeny_genericX E_L Φ)
        (fieldPullback_veluIsogeny_genericY E_L Φ) hQ_notΦ
      have hvelu_x : ((Hom.ofIsogeny ψ_velu).pointMap (L.weierstrassPoint z)).xCoord = ℘[L'] z := by
        rw [hvelu_coords.2.1, hx_sum z hz]
        refine Fintype.sum_congr _ _ fun R ↦ ?_
        have hR : equivE (L.weierstrassPoint z + equivE.symm R.1) =
            equivE (L.weierstrassPoint z) + R.1 := by
          rw [map_add, AddEquiv.apply_symm_apply]
        rw [← hR, Point.xCoord_equivBaseChangeSelf]
      have hvelu_y :
          ((Hom.ofIsogeny ψ_velu).pointMap (L.weierstrassPoint z)).yCoord = ℘'[L'] z / 2 := by
        rw [hvelu_coords.2.2, hy_sum z hz]
        refine Fintype.sum_congr _ _ fun R ↦ ?_
        have hR : equivE (L.weierstrassPoint z + equivE.symm R.1) =
            equivE (L.weierstrassPoint z) + R.1 := by
          rw [map_add, AddEquiv.apply_symm_apply]
        rw [← hR, Point.yCoord_equivBaseChangeSelf]
      rcases hvelu_some : (Hom.ofIsogeny ψ_velu).pointMap (L.weierstrassPoint z) with
        _ | ⟨xv, yv, hxv⟩
      · exact (hvelu_coords.1 hvelu_some).elim
      · have hxv_eq : xv = ℘[L'] z := by simpa [hvelu_some] using hvelu_x
        have hyv_eq : yv = ℘'[L'] z / 2 := by simpa [hvelu_some] using hvelu_y
        have hsc := TauCeti.VeluPointMap.pointMap_variableChangeIsogeny_some
          (⟨uτ, 0, 0, 0⟩ : VariableChange ℂ) hC hxv
        have hx_scale : (uτ : ℂ)⁻¹ ^ 2 * ℘[L'] z = ℘[L] ((τ : ℂ) * z) := by
          have h1 := PeriodPair.weierstrassP_smul (L := L) (c := uτ⁻¹) ((τ : ℂ) * z)
          have h2 : (uτ⁻¹ : ℂˣ) * ((τ : ℂ) * z) = z := by
            simp [uτ, inv_mul_cancel_left₀ hτ_ne]
          rw [h2] at h1
          change (uτ : ℂ)⁻¹ ^ 2 * ℘[uτ⁻¹ • L] z = ℘[L] ((τ : ℂ) * z)
          rw [h1]; simp only [Units.val_inv_eq_inv_val]; field_simp [uτ.ne_zero]
        have hy_scale : (uτ : ℂ)⁻¹ ^ 3 * (℘'[L'] z / 2) = ℘'[L] ((τ : ℂ) * z) / 2 := by
          have h1 := PeriodPair.derivWeierstrassP_smul (L := L) (c := uτ⁻¹) ((τ : ℂ) * z)
          have h2 : (uτ⁻¹ : ℂˣ) * ((τ : ℂ) * z) = z := by
            simp [uτ, inv_mul_cancel_left₀ hτ_ne]
          rw [h2] at h1
          change (uτ : ℂ)⁻¹ ^ 3 * (℘'[uτ⁻¹ • L] z / 2) = ℘'[L] ((τ : ℂ) * z) / 2
          rw [h1]; simp only [Units.val_inv_eq_inv_val]; field_simp [uτ.ne_zero]
        dsimp only [φ]
        rw [← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap, hvelu_some,
          L.weierstrassPoint_of_notMem hτz_notL]
        rcases hsc_some :
            (Hom.ofIsogeny ψ_scale).pointMap (.some xv yv hxv) with _ | ⟨x', y', hx'⟩
        · exact (hsc.1 hsc_some).elim
        · have hx'_eq : x' = ℘[L] ((τ : ℂ) * z) := by
            have h1 := hsc.2.1
            change ((Hom.ofIsogeny ψ_scale).pointMap (.some xv yv hxv)).xCoord = _ at h1
            rw [hsc_some, Point.xCoord_some, VariableChange.inv_def] at h1
            simp only [Units.val_inv_eq_inv_val, neg_zero, zero_mul, add_zero,
              hxv_eq, hx_scale] at h1
            exact h1
          have hy'_eq : y' = ℘'[L] ((τ : ℂ) * z) / 2 := by
            have h1 := hsc.2.2
            change ((Hom.ofIsogeny ψ_scale).pointMap (.some xv yv hxv)).yCoord = _ at h1
            rw [hsc_some, Point.yCoord_some, VariableChange.inv_def] at h1
            simp only [Units.val_inv_eq_inv_val, neg_zero, zero_mul, sub_zero, add_zero,
              mul_zero, hyv_eq, hy_scale] at h1
            exact h1
          subst hx'_eq hy'_eq
          rfl
  refine ⟨φ, ?_⟩
  apply Hom.ext_pointMap_of_prime_zsmul_eq_zero
  intro p _ _ P _
  obtain ⟨z, rfl⟩ := L.weierstrassPoint_surjective P
  rw [Hom.add_pointMap, Hom.sub_pointMap, Hom.pow_pointMap, Hom.zsmul_pointMap, Hom.zsmul_pointMap,
    Hom.one_def, Hom.id_pointMap, Hom.zero_pointMap]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, hφ_pt]
  rw [← L.weierstrassPointHom_apply, ← L.weierstrassPointHom_apply,
    ← L.weierstrassPointHom_apply, ← map_zsmul, ← map_zsmul, ← map_sub, ← map_add,
    L.weierstrassPointHom_apply]
  have hzero : (τ : ℂ) * ((τ : ℂ) * z) - b • ((τ : ℂ) * z) + c • z = 0 := by
    rw [zsmul_eq_mul, zsmul_eq_mul]; linear_combination z * hτ_eq
  rw [hzero, L.weierstrassPoint_zero]

private lemma exists_variableChange_map_eq {K E : Type*} [Field K] [Field E] [CharZero K]
    [IsAlgClosed K] (ι : K →+* E) {V W : WeierstrassCurve K} [W.IsElliptic]
    (D : VariableChange E) (hD : D • (V.map ι) = W.map ι) :
    ∃ D₀ : VariableChange K, D₀.map ι = D ∧ D₀ • V = W := by
  have h12 : (D.u : E) ^ 12 * ι W.Δ = ι V.Δ := by
    have h := congrArg WeierstrassCurve.Δ hD
    rw [variableChange_Δ, WeierstrassCurve.map_Δ, WeierstrassCurve.map_Δ] at h
    have hu : (D.u : E) ≠ 0 := D.u.ne_zero
    have hinv : ((D.u⁻¹ : Eˣ) : E) = (D.u : E)⁻¹ := Units.val_inv_eq_inv_val D.u
    rw [hinv, inv_pow, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero 12 hu)] at h
    exact h.symm
  have hroots_eq : ∃ u₀ : K, ι u₀ = (D.u : E) := by
    let p : K[X] := X ^ 12 - C (V.Δ / W.Δ)
    have hp_deg : p.natDegree = 12 := by simp [p]
    have hroot : Polynomial.IsRoot (p.map ι) (D.u : E) := by
      simp only [Polynomial.IsRoot, p, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, map_div₀]
      rw [sub_eq_zero, eq_div_iff (map_ne_zero_iff ι ι.injective |>.mpr W.isUnit_Δ.ne_zero)]
      exact h12
    have hne : p ≠ 0 := fun h ↦ by simp [h] at hp_deg
    have hfac := Polynomial.Splits.eq_prod_roots (IsAlgClosed.splits p)
    have hmap_fac := congrArg (Polynomial.map ι) hfac
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
      Multiset.map_map] at hmap_fac
    have hev := congrArg (Polynomial.eval (D.u : E)) hmap_fac
    rw [hroot, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod] at hev
    have hlc : ι p.leadingCoeff ≠ 0 :=
      (map_ne_zero_iff ι ι.injective).mpr (Polynomial.leadingCoeff_ne_zero.mpr hne)
    have hprod0 := (mul_eq_zero.mp hev.symm).resolve_left hlc
    rw [Multiset.prod_eq_zero_iff] at hprod0
    obtain ⟨q, hq_mem, hq0⟩ := Multiset.mem_map.mp hprod0
    obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hq_mem
    simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hq0
    exact ⟨r, hq0.symm⟩
  obtain ⟨u₀, hu₀⟩ := hroots_eq
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ D.u.ne_zero (by rw [← hu₀, h, map_zero])
  let uK : Kˣ := Units.mk0 u₀ hu₀_ne
  let sK : K := (u₀ * W.a₁ - V.a₁) / 2
  let rK : K := (u₀ ^ 2 * W.a₂ - V.a₂ + sK * V.a₁ + sK ^ 2) / 3
  let tK : K := (u₀ ^ 3 * W.a₃ - V.a₃ - rK * V.a₁) / 2
  have ha₁ := congrArg WeierstrassCurve.a₁ hD
  have ha₂ := congrArg WeierstrassCurve.a₂ hD
  have ha₃ := congrArg WeierstrassCurve.a₃ hD
  have h2E : (2 : E) ≠ 0 := by
    rw [← map_ofNat ι 2]; exact (map_ne_zero_iff ι ι.injective).mpr two_ne_zero
  have h3E : (3 : E) ≠ 0 := by
    rw [← map_ofNat ι 3]; exact (map_ne_zero_iff ι ι.injective).mpr three_ne_zero
  have hs_eq : ι sK = D.s := by
    simp only [variableChange_a₁, WeierstrassCurve.map_a₁, Units.val_inv_eq_inv_val] at ha₁
    have h1 : (D.u : E) * ι W.a₁ = ι V.a₁ + 2 * D.s := by
      have hmul := congrArg ((D.u : E) * ·) ha₁
      rw [← mul_assoc, mul_inv_cancel₀ D.u.ne_zero, one_mul] at hmul
      exact hmul.symm
    simp only [sK, map_div₀, map_sub, map_mul, map_ofNat, hu₀]
    rw [div_eq_iff h2E]; linear_combination h1
  have hr_eq : ι rK = D.r := by
    simp only [variableChange_a₂, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₁,
      Units.val_inv_eq_inv_val] at ha₂
    have h1 : (D.u : E) ^ 2 * ι W.a₂ = ι V.a₂ - D.s * ι V.a₁ + 3 * D.r - D.s ^ 2 := by
      have hmul := congrArg ((D.u : E) ^ 2 * ·) ha₂
      rw [inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 D.u.ne_zero), one_mul] at hmul
      exact hmul.symm
    simp only [rK, map_div₀, map_add, map_sub, map_mul, map_pow, map_ofNat, hu₀, hs_eq]
    rw [div_eq_iff h3E]; linear_combination h1
  have ht_eq : ι tK = D.t := by
    simp only [variableChange_a₃, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₁,
      Units.val_inv_eq_inv_val] at ha₃
    have h1 : (D.u : E) ^ 3 * ι W.a₃ = ι V.a₃ + D.r * ι V.a₁ + 2 * D.t := by
      have hmul := congrArg ((D.u : E) ^ 3 * ·) ha₃
      rw [inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 D.u.ne_zero), one_mul] at hmul
      exact hmul.symm
    simp only [tK, map_div₀, map_sub, map_mul, map_pow, map_ofNat, hu₀, hr_eq]
    rw [div_eq_iff h2E]; linear_combination h1
  let D₀ : VariableChange K := ⟨uK, rK, sK, tK⟩
  have hD₀_map : D₀.map ι = D := by
    ext
    · simpa [D₀, uK] using hu₀
    · exact hr_eq
    · exact hs_eq
    · exact ht_eq
  refine ⟨D₀, hD₀_map, ?_⟩
  have hmap_eq : (D₀ • V).map ι = W.map ι := by
    rw [← WeierstrassCurve.map_variableChange, hD₀_map, hD]
  exact WeierstrassCurve.ext
    (ι.injective (by simpa using congrArg WeierstrassCurve.a₁ hmap_eq))
    (ι.injective (by simpa using congrArg WeierstrassCurve.a₂ hmap_eq))
    (ι.injective (by simpa using congrArg WeierstrassCurve.a₃ hmap_eq))
    (ι.injective (by simpa using congrArg WeierstrassCurve.a₄ hmap_eq))
    (ι.injective (by simpa using congrArg WeierstrassCurve.a₆ hmap_eq))

private theorem descend_cm_to_sepClosure {b c : ℤ} (hdisc : b ^ 2 - 4 * c < 0)
    (W₀ : WeierstrassCurve ℚ) [W₀.IsElliptic]
    (φ₁ : Hom (W₀⁄ℂ).toAffine (W₀⁄ℂ).toAffine)
    (hφ₁_eq : φ₁ ^ 2 - b • φ₁ + c • (1 : Hom _ _) = 0) :
    ∃ ψ : W₀.GeometricEnd, ψ ^ 2 - b • ψ + c • (1 : W₀.GeometricEnd) = 0 := by
  classical
  let Lbar := SeparableClosure ℚ
  have hchar0 : CharZero Lbar := charZero_of_injective_algebraMap (algebraMap ℚ Lbar).injective
  have halg_Lbar : IsAlgClosed Lbar := IsSepClosed.isAlgClosed_of_perfectField Lbar
  let ι : Lbar →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let W₀C := W₀⁄ℂ
  have hc_pos : 0 < c := by nlinarith [sq_nonneg b]
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hφ₁_ne : φ₁ ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, smul_zero, sub_zero, zero_add, zsmul_one] at hφ₁_eq
    exact hc_ne (Int.cast_eq_zero.mp hφ₁_eq)
  obtain ⟨ψ₁, hψ₁⟩ := (φ₁.eq_zero_or_exists_ofIsogeny).resolve_left hφ₁_ne
  have hW₀C_eq : (W₀⁄Lbar).map (ι : Lbar →+* ℂ) = W₀C := W₀.map_baseChange ι
  let e_map : ((W₀⁄Lbar).toAffine.Point) →+ (W₀C.toAffine.Point) :=
    Point.map (W' := W₀.toAffine) ι
  have he_map_inj : Function.Injective e_map := Point.map_injective (W' := W₀.toAffine) ι
  have he_map_tor_surj : ∀ P : W₀C.toAffine.Point, c • P = 0 →
      ∃ Q : (W₀⁄Lbar).toAffine.Point, e_map Q = P := by
    have hc_Lbar : (c : Lbar) ≠ 0 := Int.cast_ne_zero.mpr hc_ne
    have hc_C : (c : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hc_ne
    let S₁ : Set (W₀⁄Lbar).toAffine.Point := {Q | c • Q = 0}
    let S₂ : Set W₀C.toAffine.Point := {P | c • P = 0}
    have hcard₁ : Nat.card S₁ = c.natAbs ^ 2 :=
      (W₀⁄Lbar).toAffine.natCard_setOf_zsmul_eq_zero hc_Lbar
    have hcard₂ : Nat.card S₂ = c.natAbs ^ 2 := W₀C.toAffine.natCard_setOf_zsmul_eq_zero hc_C
    have hfin₁ : S₁.Finite := Nat.finite_of_card_ne_zero
      (hcard₁ ▸ pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hc_ne))
    have hfin₂ : S₂.Finite := Nat.finite_of_card_ne_zero
      (hcard₂ ▸ pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hc_ne))
    let ftor : S₁ → S₂ := fun Q ↦ ⟨e_map Q.1, by
      change c • e_map Q.1 = 0
      rw [← map_zsmul]
      have hQ : c • Q.1 = 0 := Q.2
      rw [hQ, map_zero]⟩
    have hftor_inj : Function.Injective ftor := fun a b h ↦
      Subtype.ext (he_map_inj (congrArg Subtype.val h))
    have hftor_bij : Function.Bijective ftor := by
      have hfinS₁ : Finite S₁ := hfin₁.to_subtype
      have hfinS₂ : Finite S₂ := hfin₂.to_subtype
      have hftS₁ : Fintype S₁ := Fintype.ofFinite S₁
      have hftS₂ : Fintype S₂ := Fintype.ofFinite S₂
      refine (Fintype.bijective_iff_injective_and_card ftor).mpr ⟨hftor_inj, ?_⟩
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard₁, hcard₂]
    intro P hP
    obtain ⟨⟨Q, _⟩, hQ⟩ := hftor_bij.2 ⟨P, hP⟩
    exact ⟨Q, congrArg Subtype.val hQ⟩
  have hker_tor : ∀ Q ∈ ψ₁.ker,
      c • ((Point.equivBaseChangeSelf W₀C.toAffine).symm Q) = 0 := by
    intro Q hQ
    let P := (Point.equivBaseChangeSelf W₀C.toAffine).symm Q
    have hψP : φ₁.pointMap P = 0 := by
      rw [hψ₁, Hom.pointMap_ofIsogeny_eq_toPointHom, ← Isogeny.mem_ker_iff_toPointHom_eq_zero]
      simpa [P, W₀C] using hQ
    have h1 := congrArg (fun f : Hom W₀C.toAffine W₀C.toAffine ↦ f.pointMap P) hφ₁_eq
    rw [Hom.add_pointMap, Hom.sub_pointMap, Hom.pow_pointMap, Hom.zsmul_pointMap,
      Hom.zsmul_pointMap, Hom.one_def, Hom.id_pointMap, Hom.zero_pointMap] at h1
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, hψP,
      Hom.pointMap_zero, smul_zero, sub_self, zero_add] at h1
    exact h1
  let e_bc : ((W₀⁄Lbar)⁄Lbar).toAffine.Point →+ (W₀C⁄ℂ).toAffine.Point :=
    (Point.equivBaseChangeSelf W₀C.toAffine).toAddMonoidHom.comp
      (e_map.comp (Point.equivBaseChangeSelf (W₀⁄Lbar).toAffine).symm.toAddMonoidHom)
  have he_bc_inj : Function.Injective e_bc :=
    (Point.equivBaseChangeSelf _).injective.comp
      (he_map_inj.comp (Point.equivBaseChangeSelf _).symm.injective)
  let Φ : AddSubgroup ((W₀⁄Lbar)⁄Lbar).toAffine.Point := ψ₁.ker.comap e_bc
  have hΦ_fin : Finite Φ := by
    have hfinKer : Finite ψ₁.ker := Isogeny.finite_ker ψ₁
    exact Finite.of_injective (fun x : Φ ↦ (⟨e_bc x.1, x.2⟩ : ψ₁.ker)) fun a b h ↦
      Subtype.ext (he_bc_inj (congrArg Subtype.val h))
  have hΦ_card : Nat.card Φ = Nat.card ψ₁.ker := by
    let g : Φ → ψ₁.ker := fun x ↦ ⟨e_bc x.1, x.2⟩
    have hg_bij : Function.Bijective g := by
      refine ⟨fun a b h ↦ Subtype.ext (he_bc_inj (congrArg Subtype.val h)), fun y ↦ ?_⟩
      obtain ⟨Q, hQ⟩ := he_map_tor_surj _ (hker_tor y.1 y.2)
      refine ⟨⟨Point.equivBaseChangeSelf _ Q, ?_⟩, Subtype.ext ?_⟩
      · change e_bc (Point.equivBaseChangeSelf _ Q) ∈ ψ₁.ker
        simp only [e_bc, AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom,
          AddEquiv.symm_apply_apply, hQ, AddEquiv.apply_symm_apply]
        exact y.2
      · simp only [g, e_bc, AddMonoidHom.coe_comp, Function.comp_apply,
          AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply, hQ, AddEquiv.apply_symm_apply]
    exact Nat.card_congr (Equiv.ofBijective g hg_bij)
  let ψ₀ : Isogeny (W₀⁄Lbar).toAffine (veluCurve (W₀⁄Lbar).toAffine Φ).toAffine :=
    veluIsogeny (W₀⁄Lbar).toAffine Φ
  let V : WeierstrassCurve Lbar := veluCurve (W₀⁄Lbar).toAffine Φ
  let ψ₀C_raw :
      Isogeny ((W₀⁄Lbar).map (ι : Lbar →+* ℂ)).toAffine (V.map (ι : Lbar →+* ℂ)).toAffine :=
    ψ₀.map (ι : Lbar →+* ℂ)
  let castW : Isogeny W₀C.toAffine ((W₀⁄Lbar).map (ι : Lbar →+* ℂ)).toAffine :=
    variableChangeIsogeny 1 (by rw [one_smul, hW₀C_eq])
  let castW_inv : Isogeny ((W₀⁄Lbar).map (ι : Lbar →+* ℂ)).toAffine W₀C.toAffine :=
    variableChangeIsogeny 1 (by rw [one_smul, hW₀C_eq])
  let ψ₀C : Isogeny W₀C.toAffine (V.map (ι : Lbar →+* ℂ)).toAffine := ψ₀C_raw.comp castW
  have hψ₀C_deg : ψ₀C.degree = ψ₁.degree := by
    rw [Isogeny.degree_comp, Isogeny.degree_variableChangeIsogeny, mul_one,
      Isogeny.degree_map, degree_veluIsogeny, hΦ_card, Isogeny.card_ker_eq_degree]
  have hψ₀C_ker : ψ₀C.ker = ψ₁.ker := by
    have hle : ψ₁.ker ≤ ψ₀C.ker := by
      intro Q hQ
      obtain ⟨P, hP⟩ := he_map_tor_surj _ (hker_tor Q hQ)
      have hP_mem : Point.equivBaseChangeSelf _ P ∈ Φ := by
        change e_bc (Point.equivBaseChangeSelf _ P) ∈ ψ₁.ker
        simp only [e_bc, AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom,
          AddEquiv.symm_apply_apply, hP, AddEquiv.apply_symm_apply]
        exact hQ
      have hψ₀P : (Hom.ofIsogeny ψ₀).pointMap P = 0 := by
        rw [Hom.pointMap_ofIsogeny_eq_toPointHom, ← Isogeny.mem_ker_iff_toPointHom_eq_zero,
          ker_veluIsogeny]
        exact hP_mem
      have hmap_pt :
          (Hom.ofIsogeny ψ₀C_raw).pointMap
            (P.mapAlong (ι : Lbar →+* ℂ) (ι : Lbar →+* ℂ).injective) = 0 := by
        rw [show Hom.ofIsogeny ψ₀C_raw = (Hom.ofIsogeny ψ₀).map (ι : Lbar →+* ℂ) from
          (Hom.ofIsogeny_map _ _).symm, Hom.pointMap_map, hψ₀P, Point.mapAlong_zero]
      have hcast_pt : (Hom.ofIsogeny castW).pointMap ((Point.equivBaseChangeSelf _).symm Q) =
          P.mapAlong (ι : Lbar →+* ℂ) (ι : Lbar →+* ℂ).injective := by
        have haux : ∀ (U₁ U₂ : WeierstrassCurve ℂ) [U₁.IsElliptic] [U₂.IsElliptic]
            (h : U₁ = U₂) (R : U₁.toAffine.Point),
            (Hom.ofIsogeny (variableChangeIsogeny (1 : VariableChange ℂ)
              (by rw [one_smul, h]))).pointMap R =
              cast (congrArg (fun U : WeierstrassCurve ℂ ↦ U.toAffine.Point) h) R := by
          rintro U₁ _ _ _ rfl R
          simp [variableChangeIsogeny_one, ← Hom.id_def, Hom.id_pointMap]
        have h1 := haux W₀C ((W₀⁄Lbar).map (ι : Lbar →+* ℂ)) hW₀C_eq.symm
          ((Point.equivBaseChangeSelf _).symm Q)
        rw [h1, ← hP]
        change cast (congrArg (fun U : WeierstrassCurve ℂ ↦ U.toAffine.Point) hW₀C_eq.symm)
            (Point.map (W' := W₀.toAffine) ι P) = _
        rw [Point.map_eq_cast_mapAlong (W := W₀) ι P, cast_cast, cast_eq]
      have hQ_eq : Q = Point.equivBaseChangeSelf _ ((Point.equivBaseChangeSelf _).symm Q) :=
        (AddEquiv.apply_symm_apply _ Q).symm
      rw [hQ_eq, Isogeny.mem_ker_iff_toPointHom_eq_zero, ← Hom.pointMap_ofIsogeny_eq_toPointHom,
        ← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap, hcast_pt, hmap_pt]
    have hcard_eq : Nat.card ψ₁.ker = Nat.card ψ₀C.ker := by
      rw [Isogeny.card_ker_eq_degree ψ₁, Isogeny.card_ker_eq_degree ψ₀C, hψ₀C_deg]
    exact (AddSubgroup.eq_of_le_of_card_ge hle (by rw [hcard_eq])).symm
  obtain ⟨D_C, ⟨hD_C, hcomp_C⟩, -⟩ :=
    Isogeny.existsUnique_variableChangeIsogeny_comp_eq_of_ker_eq
      (Isogeny.card_ker_eq_degree ψ₀C) (Isogeny.card_ker_eq_degree ψ₁) hψ₀C_ker
  have hD_C' : D_C • V.map (ι : Lbar →+* ℂ) = (W₀⁄Lbar).map (ι : Lbar →+* ℂ) := by
    rw [hD_C, hW₀C_eq]
  obtain ⟨D₀, hD₀_map, hD₀⟩ :=
    exists_variableChange_map_eq (ι : Lbar →+* ℂ) D_C hD_C'
  let ψ_bar : Isogeny (W₀⁄Lbar).toAffine (W₀⁄Lbar).toAffine :=
    (variableChangeIsogeny D₀ hD₀).comp ψ₀
  have hψ_bar_eq : (Hom.ofIsogeny ψ_bar) ^ 2 - b • (Hom.ofIsogeny ψ_bar) +
      c • (1 : Hom _ _) = 0 := by
    have hcast_lr : (Hom.ofIsogeny castW).comp (Hom.ofIsogeny castW_inv) = 1 := by
      rw [Hom.ofIsogeny_comp_ofIsogeny, variableChangeIsogeny_comp]
      have h1 : (1 : VariableChange ℂ) * 1 = 1 := one_mul 1
      simp [h1, variableChangeIsogeny_one, Hom.one_def, Hom.id_def]
    have hcast_rl : (Hom.ofIsogeny castW_inv).comp (Hom.ofIsogeny castW) = 1 := by
      rw [Hom.ofIsogeny_comp_ofIsogeny, variableChangeIsogeny_comp]
      have h1 : (1 : VariableChange ℂ) * 1 = 1 := one_mul 1
      simp [h1, variableChangeIsogeny_one, Hom.one_def, Hom.id_def]
    have hvc : (variableChangeIsogeny D₀ hD₀).map (ι : Lbar →+* ℂ) =
        castW.comp (variableChangeIsogeny D_C hD_C) := by
      rw [TauCeti.DeuringReduction.map_variableChangeIsogeny (ι : Lbar →+* ℂ) D₀ hD₀
          (by change (D₀.map (ι : Lbar →+* ℂ) • V.map (ι : Lbar →+* ℂ)).toAffine =
              ((W₀⁄Lbar).map (ι : Lbar →+* ℂ)).toAffine
              rw [WeierstrassCurve.map_variableChange, hD₀]),
        variableChangeIsogeny_comp]
      exact (variableChangeIsogeny_inj ..).mpr (by rw [hD₀_map, one_mul])
    have hψ_map : (ψ_bar.map (ι : Lbar →+* ℂ)).comp castW = castW.comp ψ₁ := by
      rw [← hcomp_C]
      change (((variableChangeIsogeny D₀ hD₀).comp ψ₀).map
        (ι : Lbar →+* ℂ)).comp castW = _
      rw [Isogeny.comp_map, Isogeny.comp_assoc, hvc, Isogeny.comp_assoc]
    have hmap_eq : (Hom.ofIsogeny ψ_bar).map (ι : Lbar →+* ℂ) =
        (Hom.ofIsogeny castW).comp (φ₁.comp (Hom.ofIsogeny castW_inv)) := by
      calc (Hom.ofIsogeny ψ_bar).map (ι : Lbar →+* ℂ)
          = (Hom.ofIsogeny (ψ_bar.map (ι : Lbar →+* ℂ))).comp
              ((Hom.ofIsogeny castW).comp (Hom.ofIsogeny castW_inv)) := by
            rw [hcast_lr, Hom.one_def, Hom.comp_id, Hom.ofIsogeny_map]
        _ = (Hom.ofIsogeny ((ψ_bar.map (ι : Lbar →+* ℂ)).comp castW)).comp
              (Hom.ofIsogeny castW_inv) := by
            rw [← Hom.comp_assoc, Hom.ofIsogeny_comp_ofIsogeny]
        _ = (Hom.ofIsogeny castW).comp
              ((Hom.ofIsogeny ψ₁).comp (Hom.ofIsogeny castW_inv)) := by
            rw [hψ_map, ← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_assoc]
        _ = _ := by rw [← hψ₁]
    apply Hom.map_injective (ι : Lbar →+* ℂ)
    dsimp only
    have hLHS : ((Hom.ofIsogeny ψ_bar) ^ 2 - b • (Hom.ofIsogeny ψ_bar) +
        c • (1 : Hom _ _)).map (ι : Lbar →+* ℂ) =
        ((Hom.ofIsogeny ψ_bar).map (ι : Lbar →+* ℂ)) ^ 2 -
          b • ((Hom.ofIsogeny ψ_bar).map (ι : Lbar →+* ℂ)) + c • 1 := by
      simp only [← Hom.mapRingHom_apply, map_add, map_sub, map_pow, map_zsmul, map_one]
    rw [hLHS, Hom.zero_map, hmap_eq]
    have hsq2 : ((Hom.ofIsogeny castW).comp (φ₁.comp (Hom.ofIsogeny castW_inv))) ^ 2 =
        (Hom.ofIsogeny castW).comp ((φ₁ ^ 2).comp (Hom.ofIsogeny castW_inv)) := by
      simp only [sq, Hom.mul_def, Hom.comp_assoc]
      rw [← Hom.comp_assoc (Hom.ofIsogeny castW_inv) (Hom.ofIsogeny castW), hcast_rl,
        Hom.one_def, Hom.id_comp]
    calc ((Hom.ofIsogeny castW).comp (φ₁.comp (Hom.ofIsogeny castW_inv))) ^ 2 -
            b • ((Hom.ofIsogeny castW).comp (φ₁.comp (Hom.ofIsogeny castW_inv))) + c • 1
        = (Hom.ofIsogeny castW).comp
            ((φ₁ ^ 2 - b • φ₁ + c • 1).comp (Hom.ofIsogeny castW_inv)) := by
          rw [Hom.add_comp, Hom.sub_comp, Hom.zsmul_comp, Hom.zsmul_comp, Hom.comp_add,
            Hom.comp_sub, Hom.comp_zsmul, Hom.comp_zsmul, hsq2]
          congr 2
          rw [← hcast_lr]
          congr 1
          rw [Hom.one_def, Hom.id_comp]
      _ = 0 := by rw [hφ₁_eq, Hom.zero_comp, Hom.comp_zero]
  exact ⟨Hom.ofIsogeny ψ_bar, hψ_bar_eq⟩

/-! ### 3. Unmarked Characterization via Picard Number One -/

private lemma hasGeometricCM_forward {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (hCM : W.HasGeometricCM) :
    ∃ (n : ℕ) (_ : NeZero n) (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1),
      #(TauCeti.primitiveReducedForms n) = 1 ∧
      (W.j : ℂ) = TauCeti.ModularForm.j (principalRoot n hn) := by
  classical
  let Lbar := SeparableClosure ℚ
  let ι : Lbar →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨f, hf⟩ := hasGeometricCM_iff.mp hCM
  have hW_eq : (W.baseChange Lbar).map (ι : Lbar →+* ℂ) = W⁄ℂ := by
    change (W.map (algebraMap ℚ Lbar)).map (ι : Lbar →+* ℂ) = W.map (algebraMap ℚ ℂ)
    rw [WeierstrassCurve.map_map]
    congr 1
    exact RingHom.ext fun r ↦ ι.commutes r
  let castC : Isogeny ((W.baseChange Lbar).map (ι : Lbar →+* ℂ)).toAffine (W⁄ℂ).toAffine :=
    variableChangeIsogeny 1 (by rw [one_smul, hW_eq])
  let castC_inv : Isogeny (W⁄ℂ).toAffine ((W.baseChange Lbar).map (ι : Lbar →+* ℂ)).toAffine :=
    variableChangeIsogeny 1 (by rw [one_smul, hW_eq])
  let fC : Hom (W⁄ℂ).toAffine (W⁄ℂ).toAffine :=
    (Hom.ofIsogeny castC).comp ((f.map (ι : Lbar →+* ℂ)).comp (Hom.ofIsogeny castC_inv))
  have hcast_rl : (Hom.ofIsogeny castC_inv).comp (Hom.ofIsogeny castC) = 1 := by
    rw [Hom.ofIsogeny_comp_ofIsogeny, variableChangeIsogeny_comp]
    have h1 : (1 : VariableChange ℂ) * 1 = 1 := one_mul 1
    simp [h1, variableChangeIsogeny_one, Hom.one_def, Hom.id_def]
  have hfC_not : fC ∉ Set.range ((↑) : ℤ → Hom (W⁄ℂ).toAffine (W⁄ℂ).toAffine) := by
    rintro ⟨m, hm⟩
    apply hf
    refine ⟨m, Hom.map_injective (ι : Lbar →+* ℂ) ?_⟩
    have h1 : f.map (ι : Lbar →+* ℂ) =
        ((Hom.ofIsogeny castC_inv).comp fC).comp (Hom.ofIsogeny castC) := by
      dsimp only [fC]
      rw [← Hom.comp_assoc (Hom.ofIsogeny castC_inv) (Hom.ofIsogeny castC), hcast_rl,
        Hom.one_def, Hom.id_comp, Hom.comp_assoc, hcast_rl, Hom.one_def, Hom.comp_id]
    have h2 : ((Hom.ofIsogeny castC_inv).comp fC).comp (Hom.ofIsogeny castC) =
        (Hom.ofIsogeny castC_inv).comp
          ((m : Hom (W⁄ℂ).toAffine (W⁄ℂ).toAffine).comp (Hom.ofIsogeny castC)) := by
      rw [← hm, Hom.comp_assoc]
    have h3 : (Hom.ofIsogeny castC_inv).comp
        ((m : Hom (W⁄ℂ).toAffine (W⁄ℂ).toAffine).comp (Hom.ofIsogeny castC)) =
        (m : Hom ((W.baseChange Lbar).map (ι : Lbar →+* ℂ)).toAffine _) := by
      rw [← zsmul_one m, Hom.zsmul_comp, Hom.one_def, Hom.id_comp, Hom.comp_zsmul, hcast_rl,
        zsmul_one]
    have h4 : (m : Hom ((W.baseChange Lbar).map (ι : Lbar →+* ℂ)).toAffine _) =
        ((m : W.GeometricEnd).map (ι : Lbar →+* ℂ)) := by
      rw [← Hom.mapRingHom_apply, map_intCast]
    exact (h1.trans (h2.trans (h3.trans h4))).symm
  obtain ⟨τ, C, hC⟩ := (W⁄ℂ).exists_variableChange_smul_weierstrassCurve_periodPair_eq
  have hj_eq : (W.j : ℂ) = ModularForm.j τ := by
    have h1 : (W⁄ℂ).j = (W.j : ℂ) := by
      change (W.map (algebraMap ℚ ℂ)).j = (algebraMap ℚ ℂ) W.j
      exact W.map_j _
    have h2 : (W⁄ℂ).j = τ.periodPair.weierstrassCurve.j := by
      have h := variableChange_j τ.periodPair.weierstrassCurve C
      simpa only [hC] using h
    rw [← h1, h2, UpperHalfPlane.weierstrassCurve_j_periodPair]
  let ιC : Isogeny τ.periodPair.weierstrassCurve.toAffine (W⁄ℂ).toAffine :=
    variableChangeIsogeny C hC
  let ιC_inv : Isogeny (W⁄ℂ).toAffine τ.periodPair.weierstrassCurve.toAffine :=
    variableChangeIsogeny C⁻¹ (by rw [← hC, inv_smul_smul])
  let ψ : Hom τ.periodPair.weierstrassCurve.toAffine τ.periodPair.weierstrassCurve.toAffine :=
    (Hom.ofIsogeny ιC_inv).comp (fC.comp (Hom.ofIsogeny ιC))
  have hψ_not : ψ ∉ Set.range ((↑) : ℤ → Hom _ _) := by
    rintro ⟨m, hm⟩
    apply hfC_not
    refine ⟨m, ?_⟩
    have hιC_right : (Hom.ofIsogeny ιC).comp (Hom.ofIsogeny ιC_inv) = 1 := by
      rw [Hom.ofIsogeny_comp_ofIsogeny, variableChangeIsogeny_comp]
      have h1 : C * C⁻¹ = 1 := mul_inv_cancel C
      simp [h1, variableChangeIsogeny_one, Hom.one_def, Hom.id_def]
    have h1 : fC = ((Hom.ofIsogeny ιC).comp ψ).comp (Hom.ofIsogeny ιC_inv) := by
      dsimp only [ψ]
      rw [← Hom.comp_assoc (Hom.ofIsogeny ιC) (Hom.ofIsogeny ιC_inv), hιC_right, Hom.one_def,
        Hom.id_comp, Hom.comp_assoc, hιC_right, Hom.one_def, Hom.comp_id]
    have h2 : ((Hom.ofIsogeny ιC).comp ψ).comp (Hom.ofIsogeny ιC_inv) =
        (Hom.ofIsogeny ιC).comp ((m : Hom _ _).comp (Hom.ofIsogeny ιC_inv)) := by
      rw [← hm, Hom.comp_assoc]
    have h3 : (Hom.ofIsogeny ιC).comp ((m : Hom _ _).comp (Hom.ofIsogeny ιC_inv)) =
        (m : Hom (W⁄ℂ).toAffine (W⁄ℂ).toAffine) := by
      rw [← zsmul_one m, Hom.zsmul_comp, Hom.one_def, Hom.id_comp, Hom.comp_zsmul, hιC_right,
        zsmul_one]
    exact (h1.trans (h2.trans h3)).symm
  obtain ⟨lam, hlam⟩ := TauCeti.ComplexTorus.exists_mul_weierstrassPoint_eq τ.periodPair ψ
  have h1_mem : (1 : ℂ) ∈ τ.periodPair.lattice := by
    simpa [UpperHalfPlane.periodPair_ω₂] using τ.periodPair.ω₂_mem_lattice
  have hτ_mem : (τ : ℂ) ∈ τ.periodPair.lattice := by
    simpa [UpperHalfPlane.periodPair_ω₁] using τ.periodPair.ω₁_mem_lattice
  have hlam_mem : lam ∈ τ.periodPair.lattice := by
    rw [← τ.periodPair.weierstrassPoint_eq_zero_iff, ← mul_one lam, ← hlam 1,
      τ.periodPair.weierstrassPoint_of_mem h1_mem, Hom.pointMap_zero]
  have hlamτ_mem : lam * (τ : ℂ) ∈ τ.periodPair.lattice := by
    rw [← τ.periodPair.weierstrassPoint_eq_zero_iff, ← hlam (τ : ℂ),
      τ.periodPair.weierstrassPoint_of_mem hτ_mem, Hom.pointMap_zero]
  obtain ⟨p, q, hpq⟩ := PeriodPair.mem_lattice.mp hlam_mem
  obtain ⟨r, s, hrs⟩ := PeriodPair.mem_lattice.mp hlamτ_mem
  have hlam_pq : lam = (p : ℂ) * (τ : ℂ) + (q : ℂ) := by
    simpa [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂] using hpq.symm
  have hlamτ_rs : lam * (τ : ℂ) = (r : ℂ) * (τ : ℂ) + (s : ℂ) := by
    simpa [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂] using hrs.symm
  have hp_ne : p ≠ 0 := by
    intro hp0
    have hlam_q : lam = (q : ℂ) := by simpa [hp0] using hlam_pq
    apply hψ_not
    refine ⟨q, ?_⟩
    apply Hom.ext_pointMap_of_prime_zsmul_eq_zero
    intro _ _ _ P _
    obtain ⟨z, rfl⟩ := τ.periodPair.weierstrassPoint_surjective P
    symm
    rw [hlam, hlam_q, ← zsmul_eq_mul, ← τ.periodPair.weierstrassPointHom_apply, map_zsmul,
      τ.periodPair.weierstrassPointHom_apply, ← zsmul_one q, Hom.zsmul_pointMap, Hom.one_def,
      Hom.id_pointMap]
  have hquad_pqrs :
      (p : ℂ) * (τ : ℂ) ^ 2 + ((q - r : ℤ) : ℂ) * (τ : ℂ) + ((-s : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination -congrArg (· * (τ : ℂ)) hlam_pq + hlamτ_rs
  let f₀ : BinaryQuadraticForm ℤ := if 0 < p then ⟨p, q - r, -s⟩ else ⟨-p, -(q - r), s⟩
  have hf₀_pos : 0 < f₀.a := by
    dsimp only [f₀]
    split_ifs with hp_pos
    · exact hp_pos
    · change 0 < -p
      omega
  have hf₀_ne : f₀ ≠ 0 := fun h ↦ by
    have ha0 : f₀.a = 0 := by rw [h]; rfl
    omega
  have hf₀_quad : (f₀.a : ℂ) * (τ : ℂ) ^ 2 + (f₀.b : ℂ) * (τ : ℂ) + (f₀.c : ℂ) = 0 := by
    dsimp only [f₀]
    split_ifs with hp_pos
    · exact hquad_pqrs
    · change ((-p : ℤ) : ℂ) * (τ : ℂ) ^ 2 + ((-(q - r) : ℤ) : ℂ) * (τ : ℂ) + (s : ℂ) = 0
      push_cast at hquad_pqrs ⊢
      linear_combination -hquad_pqrs
  let f₁ : BinaryQuadraticForm ℤ := f₀.primPart
  have hf₁_prim : f₁.IsPrimitive := f₀.isPrimitive_primPart hf₀_ne
  have hf₀_cont_pos : 0 < f₀.content := (f₀.content_pos_iff).mpr hf₀_ne
  have hfa_mul : (f₀.content : ℤ) * f₁.a = f₀.a := by
    have h := congrArg BinaryQuadraticForm.a f₀.content_smul_primPart
    simpa only [smul_a', nsmul_eq_mul] using h
  have hfb_mul : (f₀.content : ℤ) * f₁.b = f₀.b := by
    have h := congrArg BinaryQuadraticForm.b f₀.content_smul_primPart
    simpa only [smul_b', nsmul_eq_mul] using h
  have hfc_mul : (f₀.content : ℤ) * f₁.c = f₀.c := by
    have h := congrArg BinaryQuadraticForm.c f₀.content_smul_primPart
    simpa only [smul_c', nsmul_eq_mul] using h
  have hf₁_pos : 0 < f₁.a := by nlinarith
  have hf₁_quad : (f₁.a : ℂ) * (τ : ℂ) ^ 2 + (f₁.b : ℂ) * (τ : ℂ) + (f₁.c : ℂ) = 0 := by
    have ha : ((f₀.content : ℤ) : ℂ) * (f₁.a : ℂ) = (f₀.a : ℂ) := by exact_mod_cast hfa_mul
    have hb : ((f₀.content : ℤ) : ℂ) * (f₁.b : ℂ) = (f₀.b : ℂ) := by exact_mod_cast hfb_mul
    have hc : ((f₀.content : ℤ) : ℂ) * (f₁.c : ℂ) = (f₀.c : ℂ) := by exact_mod_cast hfc_mul
    have hmul : ((f₀.content : ℤ) : ℂ) *
        ((f₁.a : ℂ) * (τ : ℂ) ^ 2 + (f₁.b : ℂ) * (τ : ℂ) + (f₁.c : ℂ)) = 0 := by
      linear_combination (τ : ℂ) ^ 2 * ha + (τ : ℂ) * hb + hc + hf₀_quad
    exact (mul_eq_zero.mp hmul).resolve_left (by exact_mod_cast hf₀_cont_pos.ne')
  have hdisc_neg : f₁.discrim < 0 := by
    have hsq : (2 * (f₁.a : ℂ) * (τ : ℂ) + (f₁.b : ℂ)) ^ 2 = (f₁.discrim : ℂ) := by
      have hd : (f₁.discrim : ℂ) = (f₁.b : ℂ) ^ 2 - 4 * (f₁.a : ℂ) * (f₁.c : ℂ) := by
        simp [discrim_def, discrim]
      rw [hd]
      linear_combination 4 * (f₁.a : ℂ) * hf₁_quad
    have hre := congrArg Complex.re hsq
    have him := congrArg Complex.im hsq
    simp only [sq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, mul_zero, add_zero, sub_zero] at hre him
    have h2aim : 2 * (f₁.a : ℝ) * (τ : ℂ).im ≠ 0 := by
      have him_pos : 0 < (τ : ℂ).im := τ.im_pos
      positivity
    have hre0 : 2 * (f₁.a : ℝ) * (τ : ℂ).re + (f₁.b : ℝ) = 0 := by
      have h0 : 2 * ((2 * (f₁.a : ℝ) * (τ : ℂ).re + (f₁.b : ℝ)) *
          (2 * (f₁.a : ℝ) * (τ : ℂ).im)) = 0 := by linarith
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left two_ne_zero)).resolve_right h2aim
    have hdiscR : (f₁.discrim : ℝ) = -((2 * (f₁.a : ℝ) * (τ : ℂ).im) ^ 2) := by nlinarith
    have hnegR : (f₁.discrim : ℝ) < 0 := by
      rw [hdiscR]
      exact neg_lt_zero.mpr (sq_pos_of_ne_zero h2aim)
    exact_mod_cast hnegR
  set n : ℕ := (-f₁.discrim).toNat
  have hn_eq : f₁.discrim = -(n : ℤ) := by omega
  have hn_pos : 0 < n := by omega
  have hNe : NeZero n := ⟨hn_pos.ne'⟩
  have hn_mod : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1 :=
    hn_eq ▸ f₁.discrim_emod_four_eq_zero_or_one
  let f_mem : ↥(posDef n ⊓ primitiveForms (-n)) :=
    ⟨f₁, (mem_posDef_inf_primitiveForms n).mpr ⟨hn_eq, hf₁_pos, hf₁_prim⟩⟩
  have hroot : τ = BinaryQuadraticForm.root ⟨f_mem.1, f_mem.2.1⟩ :=
    (eq_root_iff ⟨f_mem.1, f_mem.2.1⟩ τ).mpr hf₁_quad
  let q₁ : PosDefProperClass n := Quotient.mk _ f_mem
  have hj_sing : (W.j : ℂ) = singularModulus n q₁ := by
    rw [hj_eq, hroot, ← singularModulus_mk]
  obtain ⟨⟨P, hP, -⟩, _, _, _, _, _, _, hminpolyQ, _⟩ :=
    complexMultiplication_ringClassField_corollaries.1 n hn_mod
  have hminpoly_rat : minpoly ℚ (singularModulus n q₁) = Polynomial.X - Polynomial.C W.j := by
    rw [← hj_sing]
    have haev : Polynomial.aeval (algebraMap ℚ ℂ W.j) (Polynomial.X - Polynomial.C W.j) = 0 := by
      simp
    exact (minpoly.eq_of_irreducible_of_monic (Polynomial.irreducible_X_sub_C W.j) haev
      (Polynomial.monic_X_sub_C W.j)).symm
  have hcard1 : #(TauCeti.primitiveReducedForms n) = 1 := by
    have hmp := hminpolyQ q₁ hP
    rw [hminpoly_rat] at hmp
    have hdeg1 : (P.map (Int.castRingHom ℚ)).natDegree = 1 := by
      rw [← hmp, Polynomial.natDegree_X_sub_C]
    have hdegP : P.natDegree = 1 := by
      rwa [Polynomial.natDegree_map_eq_of_injective Int.cast_injective] at hdeg1
    have hdegH : (hilbertClassPolynomial n).natDegree = 1 := by
      rw [← hP, Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hdegP]
    rwa [natDegree_hilbertClassPolynomial] at hdegH
  have hsing_eq : singularModulus n q₁ = ModularForm.j (principalRoot n hn_mod) := by
    obtain ⟨g, hg⟩ := posDefProperClass_mk_primitiveReducedForms_bijective.2 q₁
    have hg_mem : g.1 = principalForm (-n) := Finset.mem_singleton.mp
      (((card_primitiveReducedForms_eq_one_iff_eq_singleton_principalForm hn_mod).mp hcard1) ▸ g.2)
    have hq_eq : q₁ = Quotient.mk _
        ⟨principalForm (-n), principalForm_mem_posDef_inf_primitiveForms n hn_mod⟩ :=
      hg.symm.trans (congrArg Quotient.mk'' (Subtype.ext hg_mem))
    rw [hq_eq, singularModulus_mk]
    exact congrArg ModularForm.j (principalRoot_def n hn_mod).symm
  exact ⟨n, hNe, hn_mod, hcard1, hj_sing.trans hsing_eq⟩

private lemma hasGeometricCM_of_j_eq_j_principalRoot {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {n : ℕ} [NeZero n] (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1)
    (hj : (W.j : ℂ) = TauCeti.ModularForm.j (principalRoot n hn)) :
    W.HasGeometricCM := by
  classical
  set b : ℤ := -((-n : ℤ) % 2)
  set c : ℤ := ((-n : ℤ) % 2 + (n : ℤ)) / 4
  have hdisc : b ^ 2 - 4 * c < 0 := by
    have hn_pos : 0 < (n : ℤ) := Int.natCast_pos.mpr (NeZero.pos n)
    have h4c : 4 * c = (-n : ℤ) % 2 + (n : ℤ) :=
      Int.mul_ediv_cancel' (Int.dvd_iff_emod_eq_zero.mpr (by omega))
    have hb2 : b ^ 2 = (-n : ℤ) % 2 := by
      rcases Int.emod_two_eq_zero_or_one (-n : ℤ) with h2 | h2 <;> simp [b, h2]
    linarith
  let τ := quadUpperRoot hdisc
  obtain ⟨φ₀, hφ₀⟩ := exists_cm_hom_periodPair hdisc
  have hroot : τ = principalRoot n hn := quadUpperRoot_principalRoot hn
  have hj_τ : τ.periodPair.weierstrassCurve.j = (W⁄ℂ).j := by
    have hW : (W⁄ℂ).j = (W.j : ℂ) := by
      change (W.map (algebraMap ℚ ℂ)).j = (algebraMap ℚ ℂ) W.j
      exact W.map_j _
    rw [hW, hj, UpperHalfPlane.weierstrassCurve_j_periodPair, hroot]
  obtain ⟨C, hC⟩ :=
    WeierstrassCurve.exists_variableChange_of_j_eq τ.periodPair.weierstrassCurve (W⁄ℂ) hj_τ
  let ι : Isogeny τ.periodPair.weierstrassCurve.toAffine (W⁄ℂ).toAffine :=
    variableChangeIsogeny C hC
  let ι_inv : Isogeny (W⁄ℂ).toAffine τ.periodPair.weierstrassCurve.toAffine :=
    variableChangeIsogeny C⁻¹ (by rw [← hC, inv_smul_smul])
  let φ₁ : Hom (W⁄ℂ).toAffine (W⁄ℂ).toAffine :=
    (Hom.ofIsogeny ι).comp (φ₀.comp (Hom.ofIsogeny ι_inv))
  have hι_left : (Hom.ofIsogeny ι_inv).comp (Hom.ofIsogeny ι) = 1 := by
    rw [Hom.ofIsogeny_comp_ofIsogeny, variableChangeIsogeny_inv_comp, Hom.one_def, Hom.id_def]
  have hι_right : (Hom.ofIsogeny ι).comp (Hom.ofIsogeny ι_inv) = 1 := by
    rw [Hom.ofIsogeny_comp_ofIsogeny, variableChangeIsogeny_comp]
    have hmul : C * C⁻¹ = 1 := mul_inv_cancel C
    simp [hmul, variableChangeIsogeny_one, Hom.one_def, Hom.id_def]
  have hφ₁_eq : φ₁ ^ 2 - b • φ₁ + c • (1 : Hom _ _) = 0 := by
    have hsq : φ₁ ^ 2 = (Hom.ofIsogeny ι).comp ((φ₀ ^ 2).comp (Hom.ofIsogeny ι_inv)) := by
      simp only [sq, φ₁, Hom.mul_def, Hom.comp_assoc]
      rw [← Hom.comp_assoc (Hom.ofIsogeny ι_inv) (Hom.ofIsogeny ι), hι_left, Hom.one_def,
        Hom.id_comp]
    calc φ₁ ^ 2 - b • φ₁ + c • 1
        = (Hom.ofIsogeny ι).comp ((φ₀ ^ 2 - b • φ₀ + c • 1).comp (Hom.ofIsogeny ι_inv)) := by
          rw [Hom.add_comp, Hom.sub_comp, Hom.zsmul_comp, Hom.zsmul_comp, Hom.comp_add,
            Hom.comp_sub, Hom.comp_zsmul, Hom.comp_zsmul, hsq]
          congr 2
          rw [← hι_right]
          congr 1
          rw [Hom.one_def, Hom.id_comp]
      _ = 0 := by rw [hφ₀, Hom.zero_comp, Hom.comp_zero]
  obtain ⟨ψ, hψ⟩ := descend_cm_to_sepClosure hdisc W φ₁ hφ₁_eq
  refine hasGeometricCM_iff.mpr ⟨ψ, ?_⟩
  rintro ⟨m, hm⟩
  have h0 : (m ^ 2 - b * m + c : ℤ) • (Hom.id (W.baseChange (SeparableClosure ℚ)).toAffine) =
      0 := by
    have hsub := hψ
    rw [← hm, ← zsmul_one m] at hsub
    have h1 : ((m • (1 : W.GeometricEnd)) ^ 2 - b • (m • (1 : W.GeometricEnd)) +
        c • (1 : W.GeometricEnd)) = (m ^ 2 - b * m + c : ℤ) • (1 : W.GeometricEnd) := by
      rw [sq, smul_mul_assoc, mul_smul_comm, mul_one, smul_smul, smul_smul, ← sq, ← sub_smul,
        ← add_smul]
    rw [h1] at hsub
    simpa only [Hom.one_def] using hsub
  have heq : m ^ 2 - b * m + c = 0 := Hom.zsmul_id_injective h0
  nlinarith [sq_nonneg (2 * m - b)]

/-- **Unmarked characterization of rational CM elliptic curves**: an elliptic curve `W` over `ℚ`
has geometric complex multiplication if and only if `(W.j : ℂ) = j(principalRoot n hn)` for some
positive integer `n` with `(-n : ℤ) ≡ 0, 1 (mod 4)` and `#(TauCeti.primitiveReducedForms n) = 1`.
-/
theorem hasGeometricCM_iff_exists_pic_eq_one (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    W.HasGeometricCM ↔
      ∃ (n : ℕ) (_ : NeZero n) (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1),
        #(TauCeti.primitiveReducedForms n) = 1 ∧
        (W.j : ℂ) = TauCeti.ModularForm.j (principalRoot n hn) :=
  ⟨hasGeometricCM_forward, fun ⟨_, _, hn, _, hj⟩ ↦ hasGeometricCM_of_j_eq_j_principalRoot hn hj⟩

/-- **Integrality of rational CM `j`-invariants** (proved under standard Lean axioms): every
elliptic curve over `ℚ` with geometric complex multiplication has an integer `j`-invariant. -/
theorem exists_intCast_j_of_hasGeometricCM {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (hCM : W.HasGeometricCM) : ∃ m : ℤ, W.j = m := by
  obtain ⟨n, hNe, hn, hcard1, hj⟩ := (hasGeometricCM_iff_exists_pic_eq_one W).mp hCM
  let q₀ : PosDefProperClass n :=
    Quotient.mk _ ⟨principalForm (-n), principalForm_mem_posDef_inf_primitiveForms n hn⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hm_int⟩ :=
    complexMultiplication_ringClassField_corollaries.1 n hn
  obtain ⟨m, hm⟩ := hm_int hcard1 q₀
  have hsing : singularModulus n q₀ = (W.j : ℂ) := by
    rw [hj, singularModulus_mk]
    exact congrArg ModularForm.j (principalRoot_def n hn).symm
  rw [hsing] at hm
  exact ⟨m, Rat.cast_injective (α := ℂ) (by simpa using hm)⟩

/-- **Non-tautology witness (standard Lean axioms)**: any elliptic curve over `ℚ` with
`j`-invariant `1 / 2` does not have geometric complex multiplication. -/
theorem not_hasGeometricCM_of_j_eq_one_half {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (hj : W.j = 1 / 2) : ¬ W.HasGeometricCM := by
  intro hCM
  obtain ⟨m, hm⟩ := exists_intCast_j_of_hasGeometricCM hCM
  rw [hj] at hm
  have h1 : (1 : ℤ) = 2 * m := by
    exact_mod_cast (by linarith : (1 : ℚ) = 2 * (m : ℚ))
  omega

/-- **Sufficiency of the thirteen rational CM `j`-invariants (standard Lean axioms)**: if
`W.j ∈ WeierstrassCurve.cmJInvariantsRat`, then `W` has geometric complex multiplication. -/
theorem hasGeometricCM_of_j_mem_cmJInvariantsRat {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (hj : W.j ∈ cmJInvariantsRat) : W.HasGeometricCM := by
  obtain ⟨n, _, hn, _, hjn⟩ := exists_mem_heegnerOrderDiscriminants_j_principalRoot_eq hj
  exact hasGeometricCM_of_j_eq_j_principalRoot hn hjn.symm

/-- **Concrete CM witness at `j = -262537412640768000` (standard Lean axioms)**: any rational
elliptic curve with `j = -262537412640768000` (corresponding to discriminant `-163`) has geometric
complex multiplication. -/
theorem hasGeometricCM_shortCurve_j_neg_heegner {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (hj : W.j = -262537412640768000) : W.HasGeometricCM :=
  hasGeometricCM_of_j_mem_cmJInvariantsRat (hj ▸ by simp)

/-! ### 4. Complete Classification via
`PaperLib.NumberTheory.ClassGroup.classNumberBounds_corollaries` -/

/-- **Classification of rational elliptic curves with geometric complex multiplication**: an
elliptic curve `W` over `ℚ` has geometric complex multiplication if and only if its `j`-invariant
belongs to the thirteen-element set `WeierstrassCurve.cmJInvariantsRat`. -/
@[megatheorem_corollary]
theorem hasGeometricCM_iff_j_mem_cmJInvariantsRat (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    W.HasGeometricCM ↔ W.j ∈ cmJInvariantsRat := by
  refine ⟨fun hCM ↦ ?_, hasGeometricCM_of_j_mem_cmJInvariantsRat⟩
  obtain ⟨n, _, hn, hcard1, hj⟩ := (hasGeometricCM_iff_exists_pic_eq_one W).mp hCM
  have hmem_ord : n ∈ TauCeti.heegnerOrderDiscriminants :=
    PaperLib.NumberTheory.ClassGroup.classNumberBounds_corollaries.{0}.2.1.mp hcard1
  obtain ⟨r, hr, hrc⟩ := j_principalRoot_mem_cmJInvariantsRat hmem_ord hn
  have hj_rat : W.j = r := Rat.cast_injective (α := ℂ) (hj.trans hrc.symm)
  rwa [hj_rat]

end WeierstrassCurve
