module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Irreducible

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import TauCeti.RepresentationTheory.CharacterTable.IrreducibleClassification

/-!
# Explicit Matrix Representations and Trigonometric Orthogonality of Dihedral Groups

This module develops the explicit real orthogonal (and complex irreducible) matrix representations
of the dihedral groups `DihedralGroup n` together with finite trigonometric orthogonality on
`ZMod n` under standard Lean axioms:

1. **Finite trigonometric orthogonality (`PaperLib.DihedralGroup`)**: exact `ZMod n` sums
   `PaperLib.DihedralGroup.sum_cos_zmod`, `PaperLib.DihedralGroup.sum_sin_zmod`,
   `PaperLib.DihedralGroup.sum_cos_sq_zmod`, `PaperLib.DihedralGroup.sum_sin_sq_zmod`,
   `PaperLib.DihedralGroup.sum_cos_mul_sin_zmod`, and two-frequency product sums for `1 ≤ n`.
2. **Matrix-homomorphism bridge (`PaperLib.Representation`)**: `PaperLib.Representation.ofMat`
   associating a linear representation on `m → R` to `σ : G →* Matrix m m R`, its complexification
   `PaperLib.Representation.complexMatRep`, and `PaperLib.Representation.baseChangeOfMatEquiv`.
3. **Explicit real orthogonal matrix representations (`PaperLib.DihedralGroup`)**:
   `PaperLib.DihedralGroup.trivMatRep`, `PaperLib.DihedralGroup.altMatRep`,
   `PaperLib.DihedralGroup.phiMatRep`, `PaperLib.DihedralGroup.psiMatRep`,
   `PaperLib.DihedralGroup.twoDimMatRep`, and `PaperLib.DihedralGroup.stdMatRep`
   (following Mathlib's convention `sr j = sr 0 * r j` and `r j * sr 0 = sr (-j)`),
   transpose-inverse laws `(M g)ᵀ = M g⁻¹`, `rot90Matrix` conjugacy
   `PaperLib.DihedralGroup.stdMatRep_isConj_twoDimMatRep_one`, and the `n = 2` splitting
   `PaperLib.DihedralGroup.stdMatRepTwoEquivPhiProdPsi` into `phi ⊕ psi`.
4. **Irreducible index, irreducibility, inequivalence, and completeness**:
   `PaperLib.DihedralGroup.DihedralIrrepIndex`, `PaperLib.DihedralGroup.irrepDeg`,
   `PaperLib.DihedralGroup.irrepMatRep`, `PaperLib.DihedralGroup.irrepRealRep`,
   `PaperLib.DihedralGroup.irrepComplexRep`, real and complex irreducibility, character separation
   at `1`, `r 1`, and `sr 0`, pairwise inequivalence,
   `PaperLib.DihedralGroup.sum_irrepDeg_sq_eq_card`, and complete classification of complex
   irreducible representations of `DihedralGroup n` for `1 ≤ n`, accompanied by concrete private
   witnesses at `n = 2`, `n = 3`, and `n = 4`.

## Main declarations

* `PaperLib.DihedralGroup.sum_cos_zmod`, `PaperLib.DihedralGroup.sum_sin_zmod`,
  `PaperLib.DihedralGroup.sum_cos_sq_zmod`, `PaperLib.DihedralGroup.sum_sin_sq_zmod`,
  `PaperLib.DihedralGroup.sum_cos_mul_sin_zmod`: finite trigonometric orthogonality sums over
  `ZMod n` for `1 ≤ n`.
* `PaperLib.Representation.ofMat`, `PaperLib.Representation.complexMatRep`,
  `PaperLib.Representation.baseChangeOfMatEquiv`: linear representation attached to a matrix monoid
  homomorphism and its compatibility with complex scalar extension.
* `PaperLib.DihedralGroup.trivMatRep`, `PaperLib.DihedralGroup.altMatRep`,
  `PaperLib.DihedralGroup.phiMatRep`, `PaperLib.DihedralGroup.psiMatRep`,
  `PaperLib.DihedralGroup.twoDimMatRep`, `PaperLib.DihedralGroup.stdMatRep`: explicit real
  orthogonal matrix representations of `DihedralGroup n`.
* `PaperLib.DihedralGroup.stdMatRep_isConj_twoDimMatRep_one`,
  `PaperLib.DihedralGroup.stdMatRepTwoEquivPhiProdPsi`: `rot90Matrix` conjugacy between
  `stdMatRep n` and `twoDimMatRep n 1`, and splitting of `ofMat (stdMatRep 2)` as `phi ⊕ psi`.
* `PaperLib.DihedralGroup.DihedralIrrepIndex`, `PaperLib.DihedralGroup.irrepDeg`,
  `PaperLib.DihedralGroup.irrepMatRep`, `PaperLib.DihedralGroup.irrepComplexRep`: complete index
  of complex irreducible representations of `DihedralGroup n` (`1 ≤ n`).
* `PaperLib.DihedralGroup.isIrreducible_irrepComplexRep`,
  `PaperLib.DihedralGroup.isIrreducible_baseChange_irrepRealRep`,
  `PaperLib.DihedralGroup.pairwise_isEmpty_equiv_irrepComplexRep`,
  `PaperLib.DihedralGroup.sum_irrepDeg_sq_eq_card`,
  `PaperLib.DihedralGroup.existsUnique_nonempty_equiv_irrepComplexRep`: irreducibility, pairwise
  inequivalence, Burnside degree-square identity, and exhaustion of all complex irreducibles.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, GTM 42, Springer, 1977.
* W. Fulton and J. Harris, *Representation Theory: A First Course*, GTM 129, Springer, 2004.
* C. W. Curtis and I. Reiner, *Methods of Representation Theory, Vol. I*, Wiley, 1981.
-/

public section

open scoped Matrix TensorProduct

namespace PaperLib.DihedralGroup

/-! ### 1. Finite Trigonometric Orthogonality over `ZMod n` -/

section TrigOrthogonality

private lemma sum_zmod_eq_sum_range {n : ℕ} [NeZero n] {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) :
    (∑ j : ZMod n, f j.val) = ∑ j ∈ Finset.range n, f j :=
  Finset.sum_bij (fun j _ ↦ j.val)
    (fun j _ ↦ Finset.mem_range.mpr (ZMod.val_lt j))
    (fun _ _ _ _ h ↦ ZMod.val_injective n h)
    (fun i hi ↦ ⟨(i : ZMod n), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)⟩)
    (fun _ _ ↦ rfl)

private lemma sum_cexp_zmod_int (n : ℕ) [NeZero n] (k : ℤ) :
    (∑ j : ZMod n, Complex.exp (2 * Real.pi * Complex.I * k * j.val / n)) =
      if (n : ℤ) ∣ k then (n : ℂ) else 0 := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * k / n)
  have hterm (j : ℕ) : Complex.exp (2 * Real.pi * Complex.I * k * (j : ℂ) / n) = ζ ^ j := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  rw [sum_zmod_eq_sum_range (fun j ↦ Complex.exp (2 * Real.pi * Complex.I * k * j / n))]
  simp_rw [hterm]
  by_cases hdvd : (n : ℤ) ∣ k
  · simp only [hdvd, ↓reduceIte]; obtain ⟨m, rfl⟩ := hdvd
    have hζ1 : ζ = 1 := Complex.exp_eq_one_iff.mpr ⟨m, by
      simp only [Int.cast_mul, Int.cast_natCast]; field_simp [hn0]⟩
    simp [hζ1]
  · simp only [hdvd, ↓reduceIte]
    have hζ_ne : ζ ≠ 1 := fun h1 ↦ by
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hfrac : ((k : ℂ) / n) * (2 * Real.pi * Complex.I) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        simpa only [mul_div_assoc, mul_comm ((k : ℂ) / n)] using hm
      have hkn : (k : ℂ) = (m : ℂ) * n := (div_eq_iff hn0).mp (mul_right_cancel₀ h2piI hfrac)
      exact hdvd ⟨m, by exact_mod_cast (show (k : ℂ) = ((n * m : ℤ) : ℂ) by
        push_cast; rw [mul_comm, hkn])⟩
    have hζn : ζ ^ n = 1 := by
      rw [show ζ ^ n = Complex.exp ((n : ℂ) * (2 * Real.pi * Complex.I * k / n)) from
        (Complex.exp_nat_mul _ n).symm]
      exact Complex.exp_eq_one_iff.mpr ⟨k, by field_simp [hn0]⟩
    exact (mul_eq_zero.mp (by rw [mul_geom_sum, hζn, sub_self])).resolve_left
      (sub_ne_zero.mpr hζ_ne)

private lemma cexp_angle_re_im (n : ℕ) (k : ℤ) (j : ℕ) :
    (Complex.exp (2 * Real.pi * Complex.I * k * j / n)).re = Real.cos (2 * Real.pi * k * j / n) ∧
    (Complex.exp (2 * Real.pi * Complex.I * k * j / n)).im =
      Real.sin (2 * Real.pi * k * j / n) := by
  have harg : (2 * (Real.pi : ℂ) * Complex.I * k * j / n) =
      (((2 * Real.pi * k * j / n : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  exact ⟨rfl, rfl⟩

private lemma sum_cos_zmod_int (n : ℕ) [NeZero n] (k : ℤ) :
    ∑ j : ZMod n, Real.cos (2 * Real.pi * k * j.val / n) =
      if (n : ℤ) ∣ k then (n : ℝ) else 0 := by
  have hre := congrArg Complex.re (sum_cexp_zmod_int n k)
  rw [Complex.re_sum, Finset.sum_congr rfl fun j _ ↦ (cexp_angle_re_im n k j.val).1] at hre
  rw [hre]; split_ifs <;> simp

private lemma sum_sin_zmod_int (n : ℕ) [NeZero n] (k : ℤ) :
    ∑ j : ZMod n, Real.sin (2 * Real.pi * k * j.val / n) = 0 := by
  have him := congrArg Complex.im (sum_cexp_zmod_int n k)
  rw [Complex.im_sum, Finset.sum_congr rfl fun j _ ↦ (cexp_angle_re_im n k j.val).2] at him
  rw [him]; split_ifs <;> simp

/-- Orthogonality sum of cosines over `ZMod n` for `1 ≤ n` and `k : ℕ`:
`∑ j : ZMod n, cos (2π k j.val / n)` equals `n` when `n ∣ k` and `0` otherwise. -/
theorem sum_cos_zmod (n : ℕ) [NeZero n] (k : ℕ) :
    ∑ j : ZMod n, Real.cos (2 * Real.pi * k * j.val / n) = if n ∣ k then (n : ℝ) else 0 := by
  simpa only [Int.cast_natCast, Int.natCast_dvd_natCast] using sum_cos_zmod_int n k

/-- Orthogonality sum of sines over `ZMod n` for `1 ≤ n` and `k : ℕ`. -/
theorem sum_sin_zmod (n : ℕ) [NeZero n] (k : ℕ) :
    ∑ j : ZMod n, Real.sin (2 * Real.pi * k * j.val / n) = 0 := by
  simpa only [Int.cast_natCast] using sum_sin_zmod_int n k

private lemma trig_add_sub_arg (n k₁ k₂ : ℕ) (j : ZMod n) :
    2 * Real.pi * k₁ * j.val / n + 2 * Real.pi * k₂ * j.val / n =
      2 * Real.pi * ((k₁ + k₂ : ℕ) : ℝ) * j.val / n ∧
    2 * Real.pi * k₁ * j.val / n - 2 * Real.pi * k₂ * j.val / n =
      2 * Real.pi * (((k₁ : ℤ) - k₂ : ℤ) : ℝ) * j.val / n := by
  push_cast; exact ⟨by ring, by ring⟩

/-- Two-frequency cosine product orthogonality over `ZMod n` for `1 ≤ n`. -/
theorem sum_cos_mul_cos_zmod (n : ℕ) [NeZero n] (k₁ k₂ : ℕ) :
    ∑ j : ZMod n, Real.cos (2 * Real.pi * k₁ * j.val / n) *
        Real.cos (2 * Real.pi * k₂ * j.val / n) =
      (if n ∣ k₁ + k₂ then (n : ℝ) / 2 else 0) +
        (if (n : ℤ) ∣ (k₁ : ℤ) - k₂ then (n : ℝ) / 2 else 0) := by
  have hterm (j : ZMod n) :
      Real.cos (2 * Real.pi * k₁ * j.val / n) * Real.cos (2 * Real.pi * k₂ * j.val / n) =
        (Real.cos (2 * Real.pi * ((k₁ + k₂ : ℕ) : ℝ) * j.val / n) +
          Real.cos (2 * Real.pi * (((k₁ : ℤ) - k₂ : ℤ) : ℝ) * j.val / n)) / 2 := by
    have ⟨ha, hb⟩ := trig_add_sub_arg n k₁ k₂ j
    rw [← ha, ← hb, Real.cos_add, Real.cos_sub]; ring
  simp_rw [hterm, div_eq_mul_inv _ (2 : ℝ)]
  rw [← Finset.sum_mul, Finset.sum_add_distrib, sum_cos_zmod, sum_cos_zmod_int]
  split_ifs <;> ring

/-- Two-frequency sine product orthogonality over `ZMod n` for `1 ≤ n`. -/
theorem sum_sin_mul_sin_zmod (n : ℕ) [NeZero n] (k₁ k₂ : ℕ) :
    ∑ j : ZMod n, Real.sin (2 * Real.pi * k₁ * j.val / n) *
        Real.sin (2 * Real.pi * k₂ * j.val / n) =
      (if (n : ℤ) ∣ (k₁ : ℤ) - k₂ then (n : ℝ) / 2 else 0) -
        (if n ∣ k₁ + k₂ then (n : ℝ) / 2 else 0) := by
  have hterm (j : ZMod n) :
      Real.sin (2 * Real.pi * k₁ * j.val / n) * Real.sin (2 * Real.pi * k₂ * j.val / n) =
        (Real.cos (2 * Real.pi * (((k₁ : ℤ) - k₂ : ℤ) : ℝ) * j.val / n) -
          Real.cos (2 * Real.pi * ((k₁ + k₂ : ℕ) : ℝ) * j.val / n)) / 2 := by
    have ⟨ha, hb⟩ := trig_add_sub_arg n k₁ k₂ j
    rw [← ha, ← hb, Real.cos_add, Real.cos_sub]; ring
  simp_rw [hterm, div_eq_mul_inv _ (2 : ℝ)]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, sum_cos_zmod, sum_cos_zmod_int]
  split_ifs <;> ring

/-- Two-frequency cosine-sine cross-product orthogonality over `ZMod n` for `1 ≤ n`. -/
theorem sum_cos_mul_sin_pair_zmod (n : ℕ) [NeZero n] (k₁ k₂ : ℕ) :
    ∑ j : ZMod n, Real.cos (2 * Real.pi * k₁ * j.val / n) *
        Real.sin (2 * Real.pi * k₂ * j.val / n) = 0 := by
  have hterm (j : ZMod n) :
      Real.cos (2 * Real.pi * k₁ * j.val / n) * Real.sin (2 * Real.pi * k₂ * j.val / n) =
        (Real.sin (2 * Real.pi * ((k₁ + k₂ : ℕ) : ℝ) * j.val / n) -
          Real.sin (2 * Real.pi * (((k₁ : ℤ) - k₂ : ℤ) : ℝ) * j.val / n)) / 2 := by
    have ⟨ha, hb⟩ := trig_add_sub_arg n k₁ k₂ j
    rw [← ha, ← hb, Real.sin_add, Real.sin_sub]; ring
  simp_rw [hterm, div_eq_mul_inv _ (2 : ℝ)]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, sum_sin_zmod, sum_sin_zmod_int]
  ring

/-- Sum of squared cosines over `ZMod n` (`n` if `n ∣ 2 * k`, else `n / 2`). -/
theorem sum_cos_sq_zmod (n : ℕ) [NeZero n] (k : ℕ) :
    ∑ j : ZMod n, Real.cos (2 * Real.pi * k * j.val / n) ^ 2 =
      if n ∣ 2 * k then (n : ℝ) else (n : ℝ) / 2 := by
  simp_rw [sq]; rw [sum_cos_mul_cos_zmod n k k]
  rw [ite_eq_left (by simp : (n : ℤ) ∣ (k : ℤ) - k), ← two_mul]; split_ifs <;> ring

/-- Sum of squared sines over `ZMod n` (`0` if `n ∣ 2 * k`, else `n / 2`). -/
theorem sum_sin_sq_zmod (n : ℕ) [NeZero n] (k : ℕ) :
    ∑ j : ZMod n, Real.sin (2 * Real.pi * k * j.val / n) ^ 2 =
      if n ∣ 2 * k then 0 else (n : ℝ) / 2 := by
  simp_rw [sq]; rw [sum_sin_mul_sin_zmod n k k]
  rw [ite_eq_left (by simp : (n : ℤ) ∣ (k : ℤ) - k), ← two_mul]; split_ifs <;> ring

/-- Mixed cosine-sine sum over `ZMod n` for `1 ≤ n` vanishes identically. -/
theorem sum_cos_mul_sin_zmod (n : ℕ) [NeZero n] (k : ℕ) :
    ∑ j : ZMod n, Real.cos (2 * Real.pi * k * j.val / n) *
        Real.sin (2 * Real.pi * k * j.val / n) = 0 :=
  sum_cos_mul_sin_pair_zmod n k k

end TrigOrthogonality

end PaperLib.DihedralGroup

/-! ### 2. Matrix-Homomorphism Representations and Complexification -/

namespace PaperLib.Representation

section MatrixHom

variable {R G m : Type*} [CommSemiring R] [Monoid G] [Fintype m] [DecidableEq m]

/-- Linear representation of `G` on `m → R` induced by `σ : G →* Matrix m m R`. -/
def ofMat (σ : G →* Matrix m m R) : _root_.Representation R G (m → R) :=
  (MonoidHom.ofClass (Matrix.toLinAlgEquiv' (R := R) (n := m))).comp σ

/-- Definitional expansion of `PaperLib.Representation.ofMat`. -/
theorem ofMat_def (σ : G →* Matrix m m R) :
    ofMat σ = (MonoidHom.ofClass (Matrix.toLinAlgEquiv' (R := R) (n := m))).comp σ :=
  (rfl)

@[simp, grind =] theorem ofMat_apply (σ : G →* Matrix m m R) (g : G) :
    ofMat σ g = Matrix.mulVecLin (σ g) := (rfl)

@[grind =] theorem ofMat_apply_apply (σ : G →* Matrix m m R) (g : G) (v : m → R) :
    ofMat σ g v = σ g *ᵥ v := (rfl)

/-- Character of a matrix-homomorphism representation over a field equals the matrix trace. -/
@[simp] theorem char_ofMat {k : Type*} [Field k] (σ : G →* Matrix m m k) (g : G) :
    (ofMat σ).character g = Matrix.trace (σ g) := by
  rw [_root_.Representation.character, ofMat_apply, ← Matrix.toLin'_apply']
  exact Matrix.trace_toLin'_eq (σ g)

end MatrixHom

section ComplexMatrixHom

/-- Complexification of a real matrix homomorphism `σ : G →* Matrix m m ℝ`. -/
noncomputable def complexMatRep {G m : Type*} [Monoid G] [Fintype m] [DecidableEq m]
    (σ : G →* Matrix m m ℝ) : G →* Matrix m m ℂ :=
  (Complex.ofRealHom.mapMatrix : Matrix m m ℝ →+* Matrix m m ℂ).toMonoidHom.comp σ

/-- Definitional expansion of `PaperLib.Representation.complexMatRep`. -/
theorem complexMatRep_def {G m : Type*} [Monoid G] [Fintype m] [DecidableEq m]
    (σ : G →* Matrix m m ℝ) :
    complexMatRep σ =
      (Complex.ofRealHom.mapMatrix : Matrix m m ℝ →+* Matrix m m ℂ).toMonoidHom.comp σ :=
  (rfl)

@[simp, grind =] theorem complexMatRep_apply {G m : Type*} [Monoid G] [Fintype m] [DecidableEq m]
    (σ : G →* Matrix m m ℝ) (g : G) (i j : m) : complexMatRep σ g i j = (σ g i j : ℂ) := (rfl)

/-- Canonical `ℂ`-linear equivalence `ℂ ⊗[ℝ] (Fin d → ℝ) ≃ₗ[ℂ] (Fin d → ℂ)`. -/
noncomputable def complexTensorPiEquiv (d : ℕ) : (ℂ ⊗[ℝ] (Fin d → ℝ)) ≃ₗ[ℂ] (Fin d → ℂ) :=
  (TensorProduct.piRight ℝ ℂ ℂ (fun _ : Fin d ↦ ℝ)).trans
    (LinearEquiv.piCongrRight fun _ ↦ TensorProduct.AlgebraTensorModule.rid ℝ ℂ ℂ)

@[simp, grind =] theorem complexTensorPiEquiv_tmul (d : ℕ) (c : ℂ) (v : Fin d → ℝ) (i : Fin d) :
    complexTensorPiEquiv d (c ⊗ₜ[ℝ] v) i = c * (v i : ℂ) := by
  simp [complexTensorPiEquiv]; ring

/-- Equivalence of `ℂ`-representations between `_root_.Representation.baseChange ℂ (ofMat σ)`
and `ofMat (complexMatRep σ)`. -/
noncomputable def baseChangeOfMatEquiv {G : Type*} [Monoid G] {d : ℕ}
    (σ : G →* Matrix (Fin d) (Fin d) ℝ) :
    (_root_.Representation.baseChange ℂ (ofMat σ)).Equiv (ofMat (complexMatRep σ)) :=
  _root_.Representation.Equiv.mk (complexTensorPiEquiv d) fun g ↦ LinearMap.ext fun x ↦ by
    induction x with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul c v =>
      ext i
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, _root_.Representation.baseChange_apply,
        LinearMap.baseChange_tmul, ofMat_apply_apply, complexTensorPiEquiv_tmul,
        Matrix.mulVec, dotProduct, complexMatRep_apply]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

@[simp] theorem baseChangeOfMatEquiv_tmul {G : Type*} [Monoid G] {d : ℕ}
    (σ : G →* Matrix (Fin d) (Fin d) ℝ) (c : ℂ) (v : Fin d → ℝ) (i : Fin d) :
    baseChangeOfMatEquiv σ (c ⊗ₜ[ℝ] v) i = c * (v i : ℂ) :=
  complexTensorPiEquiv_tmul d c v i

end ComplexMatrixHom

end PaperLib.Representation

/-! ### 3. Explicit Real Orthogonal Matrix Homomorphisms of `DihedralGroup n` -/

namespace PaperLib.DihedralGroup

section OneDimMatReps

/-- Trivial `1 × 1` real matrix representation of `DihedralGroup n`, constant `1`. -/
def trivMatRep (n : ℕ) : DihedralGroup n →* Matrix (Fin 1) (Fin 1) ℝ where
  toFun _ := 1
  map_one' := rfl
  map_mul' _ _ := (mul_one 1).symm

/-- Definitional expansion of `PaperLib.DihedralGroup.trivMatRep`. -/
theorem trivMatRep_def (n : ℕ) (g : DihedralGroup n) : trivMatRep n g = 1 := (rfl)

@[simp, grind =] theorem trivMatRep_apply (n : ℕ) (g : DihedralGroup n) :
    trivMatRep n g = 1 := (rfl)

theorem trivMatRep_transpose (n : ℕ) (g : DihedralGroup n) :
    (trivMatRep n g)ᵀ = trivMatRep n g⁻¹ := by simp

/-- Alternating `1 × 1` real matrix representation of `DihedralGroup n`: `r j ↦ 1`,
`sr j ↦ -1`. -/
def altMatRep (n : ℕ) : DihedralGroup n →* Matrix (Fin 1) (Fin 1) ℝ where
  toFun | .r _ => 1 | .sr _ => Matrix.of fun _ _ ↦ (-1 : ℝ)
  map_one' := rfl
  map_mul' := by
    rintro (i | i) (j | j) <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply]

/-- Definitional expansion of `PaperLib.DihedralGroup.altMatRep`. -/
theorem altMatRep_def (n : ℕ) (g : DihedralGroup n) :
    altMatRep n g = match g with | .r _ => 1 | .sr _ => Matrix.of fun _ _ ↦ (-1 : ℝ) := by
  cases g <;> rfl

@[simp, grind =] theorem altMatRep_r (n : ℕ) (j : ZMod n) : altMatRep n (.r j) = 1 := (rfl)

@[simp, grind =] theorem altMatRep_sr (n : ℕ) (j : ZMod n) :
    altMatRep n (.sr j) = Matrix.of fun _ _ ↦ (-1 : ℝ) := (rfl)

@[simp] theorem altMatRep_sr_apply (n : ℕ) (j : ZMod n) (a b : Fin 1) :
    altMatRep n (.sr j) a b = -1 := (rfl)

@[simp] theorem altMatRep_transpose (n : ℕ) (g : DihedralGroup n) :
    (altMatRep n g)ᵀ = altMatRep n g⁻¹ := by
  cases g with | r j => simp | sr j => ext a b; simp

private lemma neg_one_pow_val_add {n : ℕ} (hn : Even n) (i j : ZMod n) :
    (-1 : ℝ) ^ (i + j).val = (-1 : ℝ) ^ i.val * (-1 : ℝ) ^ j.val := by
  rcases eq_or_ne n 0 with rfl | hn0
  · let i' : ℤ := i; let j' : ℤ := j
    change (-1 : ℝ) ^ (i' + j').natAbs = (-1 : ℝ) ^ i'.natAbs * (-1 : ℝ) ^ j'.natAbs
    have hpar (z : ℤ) : (-1 : ℝ) ^ z.natAbs = (-1 : ℝ) ^ z := by
      rw [← zpow_natCast]
      rcases Int.natAbs_eq z with h | h
      · conv_rhs => rw [h]
      · conv_rhs => rw [h, zpow_neg]
        refine eq_inv_of_mul_eq_one_left ?_
        rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul, zpow_two]
        norm_num
    rw [hpar (i' + j'), hpar i', hpar j', zpow_add₀ (by norm_num)]
  · have : NeZero n := ⟨hn0⟩
    rw [ZMod.val_add, neg_one_pow_eq_pow_mod_two, Nat.mod_mod_of_dvd _ hn.two_dvd,
      ← neg_one_pow_eq_pow_mod_two, pow_add]

private lemma neg_one_pow_val_sub {n : ℕ} (hn : Even n) (i j : ZMod n) :
    (-1 : ℝ) ^ (j - i).val = (-1 : ℝ) ^ i.val * (-1 : ℝ) ^ j.val := by
  have h := neg_one_pow_val_add hn i (j - i)
  rw [add_sub_cancel] at h
  have hsq : ((-1 : ℝ) ^ i.val) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  calc (-1 : ℝ) ^ (j - i).val
      = (-1 : ℝ) ^ (j - i).val * ((-1 : ℝ) ^ i.val) ^ 2 := by rw [hsq, mul_one]
    _ = (-1 : ℝ) ^ i.val * ((-1 : ℝ) ^ i.val * (-1 : ℝ) ^ (j - i).val) := by ring
    _ = (-1 : ℝ) ^ i.val * (-1 : ℝ) ^ j.val := by rw [← h]

private lemma neg_one_pow_val_neg {n : ℕ} (hn : Even n) (i : ZMod n) :
    (-1 : ℝ) ^ (-i).val = (-1 : ℝ) ^ i.val := by
  simpa using neg_one_pow_val_sub hn i 0

/-- For `Even n`, the `1 × 1` real matrix representation `φ` of `DihedralGroup n` sending
`r j ↦ (-1) ^ j.val` and `sr j ↦ (-1) ^ j.val`. -/
def phiMatRep {n : ℕ} (hn : Even n) : DihedralGroup n →* Matrix (Fin 1) (Fin 1) ℝ where
  toFun
    | .r j => Matrix.of fun _ _ ↦ (-1 : ℝ) ^ j.val
    | .sr j => Matrix.of fun _ _ ↦ (-1 : ℝ) ^ j.val
  map_one' := by
    change Matrix.of (fun _ _ ↦ (-1 : ℝ) ^ (0 : ZMod n).val) = 1
    ext a b; fin_cases a; fin_cases b; simp
  map_mul' := by
    rintro (i | i) (j | j) <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, neg_one_pow_val_add hn, neg_one_pow_val_sub hn]

/-- Definitional expansion of `PaperLib.DihedralGroup.phiMatRep`. -/
theorem phiMatRep_def {n : ℕ} (hn : Even n) (g : DihedralGroup n) :
    phiMatRep hn g = match g with
      | .r j => Matrix.of fun _ _ ↦ (-1 : ℝ) ^ j.val
      | .sr j => Matrix.of fun _ _ ↦ (-1 : ℝ) ^ j.val := by
  cases g <;> rfl

@[simp, grind =] theorem phiMatRep_r {n : ℕ} (hn : Even n) (j : ZMod n) :
    phiMatRep hn (.r j) = Matrix.of fun _ _ ↦ (-1 : ℝ) ^ j.val := (rfl)

@[simp, grind =] theorem phiMatRep_sr {n : ℕ} (hn : Even n) (j : ZMod n) :
    phiMatRep hn (.sr j) = Matrix.of fun _ _ ↦ (-1 : ℝ) ^ j.val := (rfl)

@[simp] theorem phiMatRep_r_apply {n : ℕ} (hn : Even n) (j : ZMod n) (a b : Fin 1) :
    phiMatRep hn (.r j) a b = (-1 : ℝ) ^ j.val := (rfl)

@[simp] theorem phiMatRep_sr_apply {n : ℕ} (hn : Even n) (j : ZMod n) (a b : Fin 1) :
    phiMatRep hn (.sr j) a b = (-1 : ℝ) ^ j.val := (rfl)

@[simp] theorem phiMatRep_transpose {n : ℕ} (hn : Even n) (g : DihedralGroup n) :
    (phiMatRep hn g)ᵀ = phiMatRep hn g⁻¹ := by
  cases g with | r j => ext a b; simp [neg_one_pow_val_neg hn] | sr j => ext a b; simp

/-- For `Even n`, the `1 × 1` real matrix representation `ψ` of `DihedralGroup n` sending
`r j ↦ (-1) ^ j.val` and `sr j ↦ -((-1) ^ j.val)`. -/
def psiMatRep {n : ℕ} (hn : Even n) : DihedralGroup n →* Matrix (Fin 1) (Fin 1) ℝ where
  toFun
    | .r j => Matrix.of fun _ _ ↦ (-1 : ℝ) ^ j.val
    | .sr j => Matrix.of fun _ _ ↦ -((-1 : ℝ) ^ j.val)
  map_one' := by
    change Matrix.of (fun _ _ ↦ (-1 : ℝ) ^ (0 : ZMod n).val) = 1
    ext a b; fin_cases a; fin_cases b; simp
  map_mul' := by
    rintro (i | i) (j | j) <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, neg_one_pow_val_add hn, neg_one_pow_val_sub hn]

/-- Definitional expansion of `PaperLib.DihedralGroup.psiMatRep`. -/
theorem psiMatRep_def {n : ℕ} (hn : Even n) (g : DihedralGroup n) :
    psiMatRep hn g = match g with
      | .r j => Matrix.of fun _ _ ↦ (-1 : ℝ) ^ j.val
      | .sr j => Matrix.of fun _ _ ↦ -((-1 : ℝ) ^ j.val) := by
  cases g <;> rfl

@[simp, grind =] theorem psiMatRep_r {n : ℕ} (hn : Even n) (j : ZMod n) :
    psiMatRep hn (.r j) = Matrix.of fun _ _ ↦ (-1 : ℝ) ^ j.val := (rfl)

@[simp, grind =] theorem psiMatRep_sr {n : ℕ} (hn : Even n) (j : ZMod n) :
    psiMatRep hn (.sr j) = Matrix.of fun _ _ ↦ -((-1 : ℝ) ^ j.val) := (rfl)

@[simp] theorem psiMatRep_r_apply {n : ℕ} (hn : Even n) (j : ZMod n) (a b : Fin 1) :
    psiMatRep hn (.r j) a b = (-1 : ℝ) ^ j.val := (rfl)

@[simp] theorem psiMatRep_sr_apply {n : ℕ} (hn : Even n) (j : ZMod n) (a b : Fin 1) :
    psiMatRep hn (.sr j) a b = -((-1 : ℝ) ^ j.val) := (rfl)

@[simp] theorem psiMatRep_transpose {n : ℕ} (hn : Even n) (g : DihedralGroup n) :
    (psiMatRep hn g)ᵀ = psiMatRep hn g⁻¹ := by
  cases g with | r j => ext a b; simp [neg_one_pow_val_neg hn] | sr j => ext a b; simp

end OneDimMatReps

section TwoDimMatReps

private noncomputable def rotMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.cos θ | 0, 1 => -Real.sin θ | 1, 0 => Real.sin θ | 1, 1 => Real.cos θ

private noncomputable def reflMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.cos θ | 0, 1 => -Real.sin θ | 1, 0 => -Real.sin θ | 1, 1 => -Real.cos θ

private noncomputable def stdReflMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -Real.cos θ | 0, 1 => Real.sin θ | 1, 0 => Real.sin θ | 1, 1 => Real.cos θ

private lemma rotMat_zero : rotMat 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotMat]

private lemma rotMat_add (α β : ℝ) : rotMat (α + β) = rotMat α * rotMat β := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotMat, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

private lemma rotMat_mul_reflMat (α β : ℝ) : rotMat α * reflMat β = reflMat (β - α) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotMat, reflMat, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_sub, Real.sin_sub] <;> ring

private lemma reflMat_mul_rotMat (α β : ℝ) : reflMat α * rotMat β = reflMat (α + β) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotMat, reflMat, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

private lemma reflMat_mul_reflMat (α β : ℝ) : reflMat α * reflMat β = rotMat (β - α) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotMat, reflMat, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_sub, Real.sin_sub] <;> ring

private lemma rotMat_mul_stdReflMat (α β : ℝ) :
    rotMat α * stdReflMat β = stdReflMat (β - α) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotMat, stdReflMat, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_sub, Real.sin_sub] <;>
      ring

private lemma stdReflMat_mul_rotMat (α β : ℝ) :
    stdReflMat α * rotMat β = stdReflMat (α + β) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotMat, stdReflMat, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;>
      ring

private lemma stdReflMat_mul_stdReflMat (α β : ℝ) :
    stdReflMat α * stdReflMat β = rotMat (β - α) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotMat, stdReflMat, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_sub, Real.sin_sub] <;>
      ring

private noncomputable def dAngle (n k : ℕ) (j : ZMod n) : ℝ :=
  2 * Real.pi * (k : ℝ) * (j.val : ℝ) / (n : ℝ)

private lemma dAngle_add_two_pi_mul (n : ℕ) [NeZero n] (k : ℕ) (i j : ZMod n) :
    ∃ m : ℤ, dAngle n k i + dAngle n k j = dAngle n k (i + j) + (m : ℝ) * (2 * Real.pi) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  set q : ℕ := (i.val + j.val) / n
  have hval : ((i + j).val : ℝ) + (n : ℝ) * (q : ℝ) = (i.val : ℝ) + (j.val : ℝ) := by
    exact_mod_cast (by rw [ZMod.val_add, Nat.mod_add_div] :
      (i + j).val + n * q = i.val + j.val)
  refine ⟨(k : ℤ) * (q : ℤ), ?_⟩
  simp only [dAngle, Int.cast_mul, Int.cast_natCast]
  rw [show 2 * Real.pi * k * i.val / n + 2 * Real.pi * k * j.val / n =
    2 * Real.pi * k * (i.val + j.val) / n by ring, ← hval]
  field_simp [hnR]

private lemma cos_sin_dAngle_add (n : ℕ) [NeZero n] (k : ℕ) (i j : ZMod n) :
    Real.cos (dAngle n k (i + j)) = Real.cos (dAngle n k i + dAngle n k j) ∧
      Real.sin (dAngle n k (i + j)) = Real.sin (dAngle n k i + dAngle n k j) := by
  obtain ⟨m, hm⟩ := dAngle_add_two_pi_mul n k i j
  rw [hm]
  exact ⟨(Real.cos_add_int_mul_two_pi _ m).symm, (Real.sin_add_int_mul_two_pi _ m).symm⟩

private lemma cos_sin_dAngle_sub (n : ℕ) [NeZero n] (k : ℕ) (i j : ZMod n) :
    Real.cos (dAngle n k (j - i)) = Real.cos (dAngle n k j - dAngle n k i) ∧
      Real.sin (dAngle n k (j - i)) = Real.sin (dAngle n k j - dAngle n k i) := by
  have h := cos_sin_dAngle_add n k i (j - i); rw [add_sub_cancel] at h
  have hid := Real.sin_sq_add_cos_sq (dAngle n k i)
  have hcos : Real.cos (dAngle n k (j - i)) =
      Real.cos (dAngle n k i + dAngle n k (j - i)) * Real.cos (dAngle n k i) +
        Real.sin (dAngle n k i + dAngle n k (j - i)) * Real.sin (dAngle n k i) := by
    rw [Real.cos_add, Real.sin_add]
    calc Real.cos (dAngle n k (j - i))
        = Real.cos (dAngle n k (j - i)) *
            (Real.sin (dAngle n k i) ^ 2 + Real.cos (dAngle n k i) ^ 2) := by rw [hid, mul_one]
      _ = _ := by ring
  have hsin : Real.sin (dAngle n k (j - i)) =
      Real.sin (dAngle n k i + dAngle n k (j - i)) * Real.cos (dAngle n k i) -
        Real.cos (dAngle n k i + dAngle n k (j - i)) * Real.sin (dAngle n k i) := by
    rw [Real.cos_add, Real.sin_add]
    calc Real.sin (dAngle n k (j - i))
        = Real.sin (dAngle n k (j - i)) *
            (Real.sin (dAngle n k i) ^ 2 + Real.cos (dAngle n k i) ^ 2) := by rw [hid, mul_one]
      _ = _ := by ring
  rw [← h.1, ← h.2] at hcos hsin
  rw [hcos, hsin, Real.cos_sub, Real.sin_sub]; exact ⟨by ring, by ring⟩

private lemma cos_sin_dAngle_neg (n : ℕ) [NeZero n] (k : ℕ) (i : ZMod n) :
    Real.cos (dAngle n k (-i)) = Real.cos (dAngle n k i) ∧
      Real.sin (dAngle n k (-i)) = -Real.sin (dAngle n k i) := by
  simpa [dAngle] using cos_sin_dAngle_sub n k i 0

/-- Two-dimensional real orthogonal matrix representation of `DihedralGroup n` (`1 ≤ n`) of
frequency `k`: `r j` maps to `[[cos θ, -sin θ], [sin θ, cos θ]]` and `sr j` maps to
`[[cos θ, -sin θ], [-sin θ, -cos θ]]`, where `θ = 2π k j.val / n`. -/
noncomputable def twoDimMatRep (n : ℕ) [NeZero n] (k : ℕ) :
    DihedralGroup n →* Matrix (Fin 2) (Fin 2) ℝ where
  toFun
    | .r j => rotMat (2 * Real.pi * k * j.val / n)
    | .sr j => reflMat (2 * Real.pi * k * j.val / n)
  map_one' := by change rotMat (dAngle n k 0) = 1; simp [dAngle, rotMat_zero]
  map_mul' := by
    rintro (i | i) (j | j)
    · have h := cos_sin_dAngle_add n k i j
      rw [DihedralGroup.r_mul_r, ← rotMat_add]; ext a b; fin_cases a <;> fin_cases b <;>
        simp [rotMat, dAngle] at h ⊢ <;> simp [h.1, h.2]
    · have h := cos_sin_dAngle_sub n k i j
      rw [DihedralGroup.r_mul_sr, rotMat_mul_reflMat]; ext a b; fin_cases a <;> fin_cases b <;>
        simp [reflMat, dAngle] at h ⊢ <;> simp [h.1, h.2]
    · have h := cos_sin_dAngle_add n k i j
      rw [DihedralGroup.sr_mul_r, reflMat_mul_rotMat]; ext a b; fin_cases a <;> fin_cases b <;>
        simp [reflMat, dAngle] at h ⊢ <;> simp [h.1, h.2]
    · have h := cos_sin_dAngle_sub n k i j
      rw [DihedralGroup.sr_mul_sr, reflMat_mul_reflMat]; ext a b; fin_cases a <;> fin_cases b <;>
        simp [rotMat, dAngle] at h ⊢ <;> simp [h.1, h.2]

/-- Definitional expansion of `PaperLib.DihedralGroup.twoDimMatRep`. -/
theorem twoDimMatRep_def (n : ℕ) [NeZero n] (k : ℕ) (g : DihedralGroup n) :
    twoDimMatRep n k g = match g with
      | .r j => Matrix.of fun a b ↦ match a, b with
          | 0, 0 => Real.cos (2 * Real.pi * k * j.val / n)
          | 0, 1 => -Real.sin (2 * Real.pi * k * j.val / n)
          | 1, 0 => Real.sin (2 * Real.pi * k * j.val / n)
          | 1, 1 => Real.cos (2 * Real.pi * k * j.val / n)
      | .sr j => Matrix.of fun a b ↦ match a, b with
          | 0, 0 => Real.cos (2 * Real.pi * k * j.val / n)
          | 0, 1 => -Real.sin (2 * Real.pi * k * j.val / n)
          | 1, 0 => -Real.sin (2 * Real.pi * k * j.val / n)
          | 1, 1 => -Real.cos (2 * Real.pi * k * j.val / n) := by cases g <;> rfl

@[simp, grind =] theorem twoDimMatRep_r (n : ℕ) [NeZero n] (k : ℕ) (j : ZMod n) :
    twoDimMatRep n k (.r j) = Matrix.of fun a b ↦ match a, b with
      | 0, 0 => Real.cos (2 * Real.pi * k * j.val / n)
      | 0, 1 => -Real.sin (2 * Real.pi * k * j.val / n)
      | 1, 0 => Real.sin (2 * Real.pi * k * j.val / n)
      | 1, 1 => Real.cos (2 * Real.pi * k * j.val / n) := (rfl)

@[simp, grind =] theorem twoDimMatRep_sr (n : ℕ) [NeZero n] (k : ℕ) (j : ZMod n) :
    twoDimMatRep n k (.sr j) = Matrix.of fun a b ↦ match a, b with
      | 0, 0 => Real.cos (2 * Real.pi * k * j.val / n)
      | 0, 1 => -Real.sin (2 * Real.pi * k * j.val / n)
      | 1, 0 => -Real.sin (2 * Real.pi * k * j.val / n)
      | 1, 1 => -Real.cos (2 * Real.pi * k * j.val / n) := (rfl)

/-- On `r j * sr 0 = sr (-j)`, `twoDimMatRep n k` evaluates to
`[[cos θ, sin θ], [sin θ, -cos θ]]`. -/
theorem twoDimMatRep_r_mul_sr_zero (n : ℕ) [NeZero n] (k : ℕ) (j : ZMod n) :
    twoDimMatRep n k (.r j * .sr 0) = Matrix.of fun a b ↦ match a, b with
      | 0, 0 => Real.cos (2 * Real.pi * k * j.val / n)
      | 0, 1 => Real.sin (2 * Real.pi * k * j.val / n)
      | 1, 0 => Real.sin (2 * Real.pi * k * j.val / n)
      | 1, 1 => -Real.cos (2 * Real.pi * k * j.val / n) := by
  have h := cos_sin_dAngle_neg n k j
  rw [DihedralGroup.r_mul_sr, zero_sub, twoDimMatRep_sr]
  ext a b; fin_cases a <;> fin_cases b <;> simp [dAngle] at h ⊢ <;> simp [h.1, h.2]

@[simp] theorem twoDimMatRep_transpose (n : ℕ) [NeZero n] (k : ℕ) (g : DihedralGroup n) :
    (twoDimMatRep n k g)ᵀ = twoDimMatRep n k g⁻¹ := by
  cases g with
  | r j =>
    have h := cos_sin_dAngle_neg n k j
    rw [DihedralGroup.inv_r, twoDimMatRep_r, twoDimMatRep_r]
    ext a b; fin_cases a <;> fin_cases b <;> simp [dAngle] at h ⊢ <;> simp [h.1, h.2]
  | sr j =>
    rw [DihedralGroup.inv_sr, twoDimMatRep_sr]; ext a b; fin_cases a <;> fin_cases b <;> simp

theorem trace_twoDimMatRep_r (n : ℕ) [NeZero n] (k : ℕ) (j : ZMod n) :
    Matrix.trace (twoDimMatRep n k (.r j)) = 2 * Real.cos (2 * Real.pi * k * j.val / n) := by
  rw [Matrix.trace, Fin.sum_univ_two, twoDimMatRep_r]
  simp only [Matrix.diag_apply, Matrix.of_apply]; ring

theorem trace_twoDimMatRep_sr (n : ℕ) [NeZero n] (k : ℕ) (j : ZMod n) :
    Matrix.trace (twoDimMatRep n k (.sr j)) = 0 := by
  rw [Matrix.trace, Fin.sum_univ_two, twoDimMatRep_sr]; simp

/-- Standard geometric real matrix representation of `DihedralGroup n` (`1 ≤ n`) on `ℝ²`:
`r j` maps to `[[cos(2π j / n), -sin(2π j / n)], [sin(2π j / n), cos(2π j / n)]]` and `sr 0`
maps to `diag(-1, 1)`, so `sr j = sr 0 * r j` maps to
`[[-cos(2π j / n), sin(2π j / n)], [sin(2π j / n), cos(2π j / n)]]`. -/
noncomputable def stdMatRep (n : ℕ) [NeZero n] :
    DihedralGroup n →* Matrix (Fin 2) (Fin 2) ℝ where
  toFun
    | .r j => rotMat (2 * Real.pi * j.val / n)
    | .sr j => stdReflMat (2 * Real.pi * j.val / n)
  map_one' := by change rotMat (2 * Real.pi * (0 : ZMod n).val / n) = 1; simp [rotMat_zero]
  map_mul' := by
    rintro (i | i) (j | j)
    · have h := cos_sin_dAngle_add n 1 i j
      rw [DihedralGroup.r_mul_r, ← rotMat_add]; ext a b; fin_cases a <;> fin_cases b <;>
        simp [rotMat, dAngle] at h ⊢ <;> simp [h.1, h.2]
    · have h := cos_sin_dAngle_sub n 1 i j
      rw [DihedralGroup.r_mul_sr, rotMat_mul_stdReflMat]; ext a b
      fin_cases a <;> fin_cases b <;>
        simp [stdReflMat, dAngle] at h ⊢ <;> simp [h.1, h.2]
    · have h := cos_sin_dAngle_add n 1 i j
      rw [DihedralGroup.sr_mul_r, stdReflMat_mul_rotMat]; ext a b
      fin_cases a <;> fin_cases b <;>
        simp [stdReflMat, dAngle] at h ⊢ <;> simp [h.1, h.2]
    · have h := cos_sin_dAngle_sub n 1 i j
      rw [DihedralGroup.sr_mul_sr, stdReflMat_mul_stdReflMat]; ext a b
      fin_cases a <;> fin_cases b <;>
        simp [rotMat, dAngle] at h ⊢ <;> simp [h.1, h.2]

/-- Definitional expansion of `PaperLib.DihedralGroup.stdMatRep`. -/
theorem stdMatRep_def (n : ℕ) [NeZero n] (g : DihedralGroup n) :
    stdMatRep n g = match g with
      | .r j => Matrix.of fun a b ↦ match a, b with
          | 0, 0 => Real.cos (2 * Real.pi * j.val / n)
          | 0, 1 => -Real.sin (2 * Real.pi * j.val / n)
          | 1, 0 => Real.sin (2 * Real.pi * j.val / n)
          | 1, 1 => Real.cos (2 * Real.pi * j.val / n)
      | .sr j => Matrix.of fun a b ↦ match a, b with
          | 0, 0 => -Real.cos (2 * Real.pi * j.val / n)
          | 0, 1 => Real.sin (2 * Real.pi * j.val / n)
          | 1, 0 => Real.sin (2 * Real.pi * j.val / n)
          | 1, 1 => Real.cos (2 * Real.pi * j.val / n) := by cases g <;> rfl

@[simp, grind =] theorem stdMatRep_r (n : ℕ) [NeZero n] (j : ZMod n) :
    stdMatRep n (.r j) = Matrix.of fun a b ↦ match a, b with
      | 0, 0 => Real.cos (2 * Real.pi * j.val / n)
      | 0, 1 => -Real.sin (2 * Real.pi * j.val / n)
      | 1, 0 => Real.sin (2 * Real.pi * j.val / n)
      | 1, 1 => Real.cos (2 * Real.pi * j.val / n) := (rfl)

@[simp, grind =] theorem stdMatRep_sr (n : ℕ) [NeZero n] (j : ZMod n) :
    stdMatRep n (.sr j) = Matrix.of fun a b ↦ match a, b with
      | 0, 0 => -Real.cos (2 * Real.pi * j.val / n)
      | 0, 1 => Real.sin (2 * Real.pi * j.val / n)
      | 1, 0 => Real.sin (2 * Real.pi * j.val / n)
      | 1, 1 => Real.cos (2 * Real.pi * j.val / n) := (rfl)

theorem stdMatRep_sr_zero (n : ℕ) [NeZero n] :
    stdMatRep n (.sr 0) = Matrix.of fun a b ↦ match a, b with
      | 0, 0 => (-1 : ℝ) | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp

@[simp] theorem stdMatRep_transpose (n : ℕ) [NeZero n] (g : DihedralGroup n) :
    (stdMatRep n g)ᵀ = stdMatRep n g⁻¹ := by
  cases g with
  | r j =>
    have h := cos_sin_dAngle_neg n 1 j
    rw [DihedralGroup.inv_r, stdMatRep_r, stdMatRep_r]
    ext a b; fin_cases a <;> fin_cases b <;> simp [dAngle] at h ⊢ <;> simp [h.1, h.2]
  | sr j => rw [DihedralGroup.inv_sr, stdMatRep_sr]; ext a b; fin_cases a <;> fin_cases b <;> simp

/-- Quarter-turn `90°` rotation matrix `[[0, -1], [1, 0]]`. -/
def rot90Matrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 0 | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => 0

/-- Definitional expansion of `PaperLib.DihedralGroup.rot90Matrix`. -/
theorem rot90Matrix_def :
    rot90Matrix =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => (0 : ℝ) | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => 0 := (rfl)

@[simp, grind =] theorem rot90Matrix_apply (i j : Fin 2) :
    rot90Matrix i j = match i, j with | 0, 0 => 0 | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => 0 := (rfl)

@[simp] theorem rot90Matrix_mul_transpose : rot90Matrix * rot90Matrixᵀ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem transpose_mul_rot90Matrix : rot90Matrixᵀ * rot90Matrix = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem rot90Matrix_inv : rot90Matrix⁻¹ = rot90Matrixᵀ :=
  Matrix.inv_eq_right_inv rot90Matrix_mul_transpose

/-- Conjugating `PaperLib.DihedralGroup.stdMatRep n` by `PaperLib.DihedralGroup.rot90Matrix` yields
`PaperLib.DihedralGroup.twoDimMatRep n 1`. -/
theorem stdMatRep_isConj_twoDimMatRep_one (n : ℕ) [NeZero n] (g : DihedralGroup n) :
    rot90Matrix * stdMatRep n g * rot90Matrixᵀ = twoDimMatRep n 1 g := by
  cases g with
  | r j => ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  | sr j => ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Conjugating `PaperLib.DihedralGroup.stdMatRep n` by `PaperLib.DihedralGroup.rot90Matrix`
(with `⁻¹`) yields `PaperLib.DihedralGroup.twoDimMatRep n 1`. -/
theorem stdMatRep_conj_rot90Matrix_inv (n : ℕ) [NeZero n] (g : DihedralGroup n) :
    rot90Matrix * stdMatRep n g * rot90Matrix⁻¹ = twoDimMatRep n 1 g := by
  rw [rot90Matrix_inv, stdMatRep_isConj_twoDimMatRep_one]

/-- Representation equivalence between `Representation.ofMat (stdMatRep n)` and
`Representation.ofMat (twoDimMatRep n 1)`. -/
noncomputable def stdMatRepEquivTwoDimMatRepOne (n : ℕ) [NeZero n] :
    (Representation.ofMat (stdMatRep n)).Equiv
      (Representation.ofMat (twoDimMatRep n 1)) :=
  Representation.Equiv.mk
    { toFun := fun v ↦ rot90Matrix *ᵥ v
      map_add' := fun u v ↦ Matrix.mulVec_add rot90Matrix u v
      map_smul' := fun c v ↦ Matrix.mulVec_smul rot90Matrix c v
      invFun := fun v ↦ rot90Matrixᵀ *ᵥ v
      left_inv := fun v ↦ by
        dsimp only; rw [Matrix.mulVec_mulVec, transpose_mul_rot90Matrix, Matrix.one_mulVec]
      right_inv := fun v ↦ by
        dsimp only; rw [Matrix.mulVec_mulVec, rot90Matrix_mul_transpose, Matrix.one_mulVec] }
    fun g ↦ LinearMap.ext fun v ↦ funext fun i ↦ by
      have hmul : rot90Matrix * stdMatRep n g = twoDimMatRep n 1 g * rot90Matrix := by
        calc rot90Matrix * stdMatRep n g
            = (rot90Matrix * stdMatRep n g) * (rot90Matrixᵀ * rot90Matrix) := by
                rw [transpose_mul_rot90Matrix, Matrix.mul_one]
          _ = (rot90Matrix * stdMatRep n g * rot90Matrixᵀ) * rot90Matrix := by
                simp only [Matrix.mul_assoc]
          _ = twoDimMatRep n 1 g * rot90Matrix := by rw [stdMatRep_isConj_twoDimMatRep_one]
      change (rot90Matrix *ᵥ (stdMatRep n g *ᵥ v)) i = (twoDimMatRep n 1 g *ᵥ (rot90Matrix *ᵥ v)) i
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmul]

/-- For `n = 2`, `Representation.ofMat (stdMatRep 2)` splits explicitly as `phi ⊕ psi`. -/
noncomputable def stdMatRepTwoEquivPhiProdPsi :
    (Representation.ofMat (stdMatRep 2)).Equiv
      ((Representation.ofMat (phiMatRep (by decide : Even 2))).prod
        (Representation.ofMat (psiMatRep (by decide : Even 2)))) :=
  Representation.Equiv.mk
    { toFun := fun v ↦ (fun _ ↦ v 1, fun _ ↦ v 0)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun p i ↦ match i with | 0 => p.2 0 | 1 => p.1 0
      left_inv := fun v ↦ funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun i ↦ by fin_cases i; rfl)
        (funext fun i ↦ by fin_cases i; rfl) }
    fun g ↦ LinearMap.ext fun v ↦ by
      cases g with
      | r j =>
        have hj : j.val = 0 ∨ j.val = 1 := by have := ZMod.val_lt j; omega
        rcases hj with hj | hj <;>
          refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
          · fin_cases i
            simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hj]
      | sr j =>
        have hj : j.val = 0 ∨ j.val = 1 := by have := ZMod.val_lt j; omega
        rcases hj with hj | hj <;>
          refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
          · fin_cases i
            simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hj]

end TwoDimMatReps

/-! ### 4. Complete Irreducible Index, Irreducibility, Inequivalence, and Exhaustion -/

section IrrepIndex

/-- Complete index type for the isomorphism classes of complex irreducible representations of
`DihedralGroup n` (`1 ≤ n`). -/
inductive DihedralIrrepIndex (n : ℕ) : Type
  | tau : DihedralIrrepIndex n
  | alpha : DihedralIrrepIndex n
  | phi (hn : Even n) : DihedralIrrepIndex n
  | psi (hn : Even n) : DihedralIrrepIndex n
  | twoDim (k : ℕ) (hk : 0 < k ∧ 2 * k < n) : DihedralIrrepIndex n
  deriving DecidableEq

/-- Canonical equivalence classifying `DihedralIrrepIndex n` into five disjoint summands. -/
def irrepIndexEquiv (n : ℕ) :
    DihedralIrrepIndex n ≃
      Unit ⊕ Unit ⊕ { _u : Unit // n % 2 = 0 } ⊕ { _u : Unit // n % 2 = 0 } ⊕
        Fin ((n - 1) / 2) where
  toFun
    | .tau => Sum.inl ()
    | .alpha => Sum.inr (Sum.inl ())
    | .phi hn => Sum.inr (Sum.inr (Sum.inl ⟨(), Nat.even_iff.mp hn⟩))
    | .psi hn => Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(), Nat.even_iff.mp hn⟩)))
    | .twoDim k hk => Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨k - 1, by omega⟩)))
  invFun
    | Sum.inl () => .tau
    | Sum.inr (Sum.inl ()) => .alpha
    | Sum.inr (Sum.inr (Sum.inl ⟨(), h⟩)) => .phi (Nat.even_iff.mpr h)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(), h⟩))) => .psi (Nat.even_iff.mpr h)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr i))) => .twoDim (i.val + 1) (by omega)
  left_inv x := by
    cases x with
    | tau | alpha | phi _ | psi _ => rfl
    | twoDim k hk => simp [Nat.sub_add_cancel hk.1]
  right_inv y := by rcases y with ⟨⟩ | ⟨⟩ | ⟨⟨⟩, h⟩ | ⟨⟨⟩, h⟩ | i <;> simp

instance (n : ℕ) : Fintype (DihedralIrrepIndex n) :=
  Fintype.ofEquiv _ (irrepIndexEquiv n).symm

/-- Exact cardinality of `DihedralIrrepIndex n`. -/
theorem card_dihedralIrrepIndex (n : ℕ) :
    Fintype.card (DihedralIrrepIndex n) = 2 + (if Even n then 2 else 0) + (n - 1) / 2 := by
  rw [Fintype.card_congr (irrepIndexEquiv n), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_sum, Fintype.card_sum, Fintype.card_unique, Fintype.card_fin]
  by_cases hn : Even n
  · have hmod : n % 2 = 0 := Nat.even_iff.mp hn
    have : Unique { _u : Unit // n % 2 = 0 } := ⟨⟨⟨(), hmod⟩⟩, fun ⟨(), _⟩ ↦ rfl⟩
    rw [ite_eq_left hn, Fintype.card_unique]; omega
  · have hmod : n % 2 ≠ 0 := mt Nat.even_iff.mpr hn
    have : IsEmpty { _u : Unit // n % 2 = 0 } := ⟨fun ⟨(), h⟩ ↦ hmod h⟩
    rw [ite_eq_right hn, Fintype.card_eq_zero]; omega

/-- Dimension (`1` or `2`) of the representation indexed by `α : DihedralIrrepIndex n`. -/
@[expose] def irrepDeg {n : ℕ} : DihedralIrrepIndex n → ℕ
  | .tau | .alpha | .phi _ | .psi _ => 1
  | .twoDim _ _ => 2

@[simp, grind =] theorem irrepDeg_tau (n : ℕ) : irrepDeg (.tau : DihedralIrrepIndex n) = 1 := (rfl)

@[simp, grind =] theorem irrepDeg_alpha (n : ℕ) :
    irrepDeg (.alpha : DihedralIrrepIndex n) = 1 := (rfl)

@[simp, grind =] theorem irrepDeg_phi {n : ℕ} (hn : Even n) :
    irrepDeg (.phi hn : DihedralIrrepIndex n) = 1 := (rfl)

@[simp, grind =] theorem irrepDeg_psi {n : ℕ} (hn : Even n) :
    irrepDeg (.psi hn : DihedralIrrepIndex n) = 1 := (rfl)

@[simp, grind =] theorem irrepDeg_twoDim {n k : ℕ} (hk : 0 < k ∧ 2 * k < n) :
    irrepDeg (.twoDim k hk : DihedralIrrepIndex n) = 2 := (rfl)

/-- Explicit real orthogonal matrix homomorphism attached to `α : DihedralIrrepIndex n`. -/
noncomputable def irrepMatRep {n : ℕ} (α : DihedralIrrepIndex n) :
    DihedralGroup n →* Matrix (Fin (irrepDeg α)) (Fin (irrepDeg α)) ℝ :=
  match α with
  | .tau => trivMatRep n
  | .alpha => altMatRep n
  | .phi hn => phiMatRep hn
  | .psi hn => psiMatRep hn
  | .twoDim k hk =>
    have : NeZero n := ⟨by omega⟩
    twoDimMatRep n k

/-- Definitional expansion of `PaperLib.DihedralGroup.irrepMatRep`. -/
theorem irrepMatRep_def {n : ℕ} (α : DihedralIrrepIndex n) :
    irrepMatRep α =
      match α with
      | .tau => trivMatRep n | .alpha => altMatRep n
      | .phi hn => phiMatRep hn | .psi hn => psiMatRep hn
      | .twoDim k hk =>
        have : NeZero n := ⟨by omega⟩
        twoDimMatRep n k := (rfl)

@[simp, grind =] theorem irrepMatRep_tau (n : ℕ) :
    irrepMatRep (.tau : DihedralIrrepIndex n) = trivMatRep n := (rfl)

@[simp, grind =] theorem irrepMatRep_alpha (n : ℕ) :
    irrepMatRep (.alpha : DihedralIrrepIndex n) = altMatRep n := (rfl)

@[simp, grind =] theorem irrepMatRep_phi {n : ℕ} (hn : Even n) :
    irrepMatRep (.phi hn : DihedralIrrepIndex n) = phiMatRep hn := (rfl)

@[simp, grind =] theorem irrepMatRep_psi {n : ℕ} (hn : Even n) :
    irrepMatRep (.psi hn : DihedralIrrepIndex n) = psiMatRep hn := (rfl)

@[simp, grind =] theorem irrepMatRep_twoDim {n : ℕ} [NeZero n] {k : ℕ} (hk : 0 < k ∧ 2 * k < n) :
    irrepMatRep (.twoDim k hk : DihedralIrrepIndex n) = twoDimMatRep n k := (rfl)

@[simp] theorem irrepMatRep_transpose {n : ℕ} (α : DihedralIrrepIndex n) (g : DihedralGroup n) :
    (irrepMatRep α g)ᵀ = irrepMatRep α g⁻¹ := by
  cases α with
  | tau => exact trivMatRep_transpose n g
  | alpha => exact altMatRep_transpose n g
  | phi hn => exact phiMatRep_transpose hn g
  | psi hn => exact psiMatRep_transpose hn g
  | twoDim k hk =>
    have : NeZero n := ⟨by omega⟩
    exact twoDimMatRep_transpose n k g

/-- Real linear representation `Fin (irrepDeg α) → ℝ` attached to `irrepMatRep α`. -/
noncomputable def irrepRealRep {n : ℕ} (α : DihedralIrrepIndex n) :
    Representation ℝ (DihedralGroup n) (Fin (irrepDeg α) → ℝ) :=
  Representation.ofMat (irrepMatRep α)

theorem irrepRealRep_def {n : ℕ} (α : DihedralIrrepIndex n) :
    irrepRealRep α = Representation.ofMat (irrepMatRep α) := (rfl)

/-- Complexified linear representation `Fin (irrepDeg α) → ℂ` attached to `irrepMatRep α`. -/
noncomputable def irrepComplexRep {n : ℕ} (α : DihedralIrrepIndex n) :
    Representation ℂ (DihedralGroup n) (Fin (irrepDeg α) → ℂ) :=
  Representation.ofMat (Representation.complexMatRep (irrepMatRep α))

theorem irrepComplexRep_def {n : ℕ} (α : DihedralIrrepIndex n) :
    irrepComplexRep α =
      Representation.ofMat (Representation.complexMatRep (irrepMatRep α)) := (rfl)

/-- Equivalence between `Representation.baseChange ℂ (irrepRealRep α)` and `irrepComplexRep α`. -/
noncomputable def baseChangeIrrepRealRepEquiv {n : ℕ} (α : DihedralIrrepIndex n) :
    (Representation.baseChange ℂ (irrepRealRep α)).Equiv (irrepComplexRep α) :=
  Representation.baseChangeOfMatEquiv (irrepMatRep α)

/-- Burnside degree-square identity for `1 ≤ n`:
`∑ α : DihedralIrrepIndex n, irrepDeg α ^ 2 = Fintype.card (DihedralGroup n)`. -/
theorem sum_irrepDeg_sq_eq_card (n : ℕ) [NeZero n] :
    ∑ α : DihedralIrrepIndex n, irrepDeg α ^ 2 = Fintype.card (DihedralGroup n) := by
  have hsum :
      (∑ α : DihedralIrrepIndex n, irrepDeg α ^ 2) =
        ∑ y : Unit ⊕ Unit ⊕ { _u : Unit // n % 2 = 0 } ⊕ { _u : Unit // n % 2 = 0 } ⊕
            Fin ((n - 1) / 2),
          irrepDeg ((irrepIndexEquiv n).symm y) ^ 2 :=
    Fintype.sum_equiv (irrepIndexEquiv n) _ _ fun α ↦ by simp
  rw [hsum, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  have hsub1 : (∑ x : Unit, irrepDeg ((irrepIndexEquiv n).symm (Sum.inl x)) ^ 2) = 1 := by
    simp [irrepIndexEquiv]
  have hsub2 :
      (∑ x : Unit, irrepDeg ((irrepIndexEquiv n).symm (Sum.inr (Sum.inl x))) ^ 2) = 1 := by
    simp [irrepIndexEquiv]
  have hsub3 :
      (∑ x : { _u : Unit // n % 2 = 0 },
          irrepDeg ((irrepIndexEquiv n).symm (Sum.inr (Sum.inr (Sum.inl x)))) ^ 2) =
        if n % 2 = 0 then 1 else 0 := by
    by_cases hn : n % 2 = 0
    · have : Unique { _u : Unit // n % 2 = 0 } := ⟨⟨⟨(), hn⟩⟩, fun ⟨(), _⟩ ↦ rfl⟩
      rw [ite_eq_left hn, Fintype.sum_unique]; rfl
    · have : IsEmpty { _u : Unit // n % 2 = 0 } := ⟨fun x ↦ hn x.2⟩
      rw [ite_eq_right hn, Fintype.sum_empty]
  have hsub4 :
      (∑ x : { _u : Unit // n % 2 = 0 },
          irrepDeg ((irrepIndexEquiv n).symm (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))) ^ 2) =
        if n % 2 = 0 then 1 else 0 := by
    by_cases hn : n % 2 = 0
    · have : Unique { _u : Unit // n % 2 = 0 } := ⟨⟨⟨(), hn⟩⟩, fun ⟨(), _⟩ ↦ rfl⟩
      rw [ite_eq_left hn, Fintype.sum_unique]; rfl
    · have : IsEmpty { _u : Unit // n % 2 = 0 } := ⟨fun x ↦ hn x.2⟩
      rw [ite_eq_right hn, Fintype.sum_empty]
  have hfin :
      (∑ i : Fin ((n - 1) / 2),
          irrepDeg ((irrepIndexEquiv n).symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))) ^ 2) =
        4 * ((n - 1) / 2) := by
    have h4 (i : Fin ((n - 1) / 2)) :
        irrepDeg ((irrepIndexEquiv n).symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))) ^ 2 = 4 := rfl
    simp_rw [h4, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  rw [hsub1, hsub2, hsub3, hsub4, hfin, DihedralGroup.card]
  have hn1 : 1 ≤ n := NeZero.one_le
  by_cases hn2 : n % 2 = 0 <;> simp only [hn2, ↓reduceIte] <;> omega

end IrrepIndex

section Irreducibility

private lemma sin_two_pi_mul_div_pos {n k : ℕ} (hk : 0 < k ∧ 2 * k < n) :
    0 < Real.sin (2 * Real.pi * (k : ℝ) / (n : ℝ)) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk.1
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ((div_lt_iff₀ hn0).mpr ?_)
  have hklt : (2 * (k : ℝ)) < (n : ℝ) := by exact_mod_cast hk.2
  nlinarith [Real.pi_pos]

private lemma val_one_eq_one_of_two_le {n : ℕ} (hn : 2 ≤ n) : (1 : ZMod n).val = 1 := by
  let _ : Fact (1 < n) := ⟨by omega⟩
  exact ZMod.val_one n

private lemma subrep_eq_top_of_finTwo {k G : Type*} [Field k] [Monoid G]
    (ρ : Representation k G (Fin 2 → k)) (W : Subrepresentation ρ)
    (e0 e1 : Fin 2 → k) (he0 : e0 ∈ W.toSubmodule) (he1 : e1 ∈ W.toSubmodule)
    (h0 : e0 0 = 1 ∧ e0 1 = 0) (h1 : e1 0 = 0 ∧ e1 1 = 1) : W = ⊤ := by
  refine Subrepresentation.toSubmodule_injective (eq_top_iff.mpr fun x _ ↦ ?_)
  have hx : x = x 0 • e0 + x 1 • e1 := by
    ext i; fin_cases i <;> simp [h0.1, h0.2, h1.1, h1.2]
  rw [hx]
  exact W.toSubmodule.add_mem (W.toSubmodule.smul_mem _ he0) (W.toSubmodule.smul_mem _ he1)

/-- For `0 < k` and `2 * k < n`, `irrepComplexRep (.twoDim k hk)` is irreducible. -/
theorem isIrreducible_irrepComplexRep_twoDim {n k : ℕ} (hk : 0 < k ∧ 2 * k < n) :
    (irrepComplexRep (.twoDim k hk)).IsIrreducible := by
  have : NeZero n := ⟨by omega⟩
  let ρ : Representation ℂ (DihedralGroup n) (Fin 2 → ℂ) :=
    Representation.ofMat (Representation.complexMatRep (twoDimMatRep n k))
  change ρ.IsIrreducible
  have hval1 : (1 : ZMod n).val = 1 := val_one_eq_one_of_two_le (by omega)
  set θ : ℝ := 2 * Real.pi * (k : ℝ) / (n : ℝ)
  have hsin_ne : (Real.sin θ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sin_two_pi_mul_div_pos hk).ne'
  let c : ℂ := (Real.cos θ : ℂ); let s : ℂ := (Real.sin θ : ℂ)
  let e0 : Fin 2 → ℂ := fun i ↦ match i with | 0 => 1 | 1 => 0
  let e1 : Fin 2 → ℂ := fun i ↦ match i with | 0 => 0 | 1 => 1
  let vp : Fin 2 → ℂ := fun i ↦ match i with | 0 => 1 | 1 => -Complex.I
  let vm : Fin 2 → ℂ := fun i ↦ match i with | 0 => 1 | 1 => Complex.I
  have hr1_apply (w : Fin 2 → ℂ) : ρ (.r 1) w =
      fun i ↦ match i with | 0 => c * w 0 - s * w 1 | 1 => s * w 0 + c * w 1 := by
    ext i; fin_cases i <;>
      simp only [ρ, Representation.ofMat_apply_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Representation.complexMatRep_apply, twoDimMatRep_r, Matrix.of_apply,
        hval1, Nat.cast_one, mul_one, θ, c, s, Complex.ofReal_neg, neg_mul,
        sub_eq_add_neg]
  have hsr0_apply (w : Fin 2 → ℂ) : ρ (.sr 0) w = fun i ↦ match i with | 0 => w 0 | 1 => -w 1 := by
    ext i; fin_cases i <;> simp [ρ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hnt : Nontrivial (Subrepresentation ρ) := ⟨⟨⊥, ⊤, fun h ↦ by
    have he : e0 ∈ (⊤ : Subrepresentation ρ).toSubmodule := Submodule.mem_top
    rw [← h] at he
    exact one_ne_zero (congrFun ((Submodule.mem_bot ℂ).mp he) 0)⟩⟩
  refine ⟨fun W ↦ (em (W = ⊥)).imp_right fun hW ↦ ?_⟩
  obtain ⟨w, hwW, hw0⟩ := (Submodule.ne_bot_iff _).mp
    (fun h ↦ hW (Subrepresentation.toSubmodule_injective h))
  have hwp : ρ (.r 1) w - (c - Complex.I * s) • w =
      (Complex.I * s * (w 0 + Complex.I * w 1)) • vp := by
    ext i; fin_cases i <;> simp only [Pi.sub_apply, Pi.smul_apply, hr1_apply, smul_eq_mul, vp] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring
  have hwm : ρ (.r 1) w - (c + Complex.I * s) • w =
      (-(Complex.I * s * (w 0 - Complex.I * w 1))) • vm := by
    ext i; fin_cases i <;> simp only [Pi.sub_apply, Pi.smul_apply, hr1_apply, smul_eq_mul, vm] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring
  have hvp_mem : vp ∈ W.toSubmodule := by
    by_cases hp : w 0 + Complex.I * w 1 = 0
    · have hm : w 0 - Complex.I * w 1 ≠ 0 := fun hm0 ↦ by
        have hw0' : w 0 = 0 := by linear_combination (hp + hm0) / 2
        have hw1' : w 1 = 0 :=
          mul_left_cancel₀ Complex.I_ne_zero (by linear_combination (hp - hm0) / 2)
        exact hw0 (funext (Fin.forall_fin_two.mpr ⟨hw0', hw1'⟩))
      have hcoef : -(Complex.I * s * (w 0 - Complex.I * w 1)) ≠ 0 :=
        neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hsin_ne) hm)
      have hvmW : vm ∈ W.toSubmodule := by
        have hmem := W.toSubmodule.smul_mem (-(Complex.I * s * (w 0 - Complex.I * w 1)))⁻¹
          (hwm ▸ W.toSubmodule.sub_mem (W.apply_mem_toSubmodule (.r 1) hwW)
            (W.toSubmodule.smul_mem _ hwW))
        rwa [inv_smul_smul₀ hcoef] at hmem
      have hsr : ρ (.sr 0) vm = vp := by rw [hsr0_apply]
      exact hsr ▸ W.apply_mem_toSubmodule (.sr 0) hvmW
    · have hcoef : Complex.I * s * (w 0 + Complex.I * w 1) ≠ 0 :=
        mul_ne_zero (mul_ne_zero Complex.I_ne_zero hsin_ne) hp
      have hmem := W.toSubmodule.smul_mem (Complex.I * s * (w 0 + Complex.I * w 1))⁻¹
        (hwp ▸ W.toSubmodule.sub_mem (W.apply_mem_toSubmodule (.r 1) hwW)
          (W.toSubmodule.smul_mem _ hwW))
      rwa [inv_smul_smul₀ hcoef] at hmem
  have hvm_mem : vm ∈ W.toSubmodule := by
    have hsr : ρ (.sr 0) vp = vm := by rw [hsr0_apply]; ext i; fin_cases i <;> simp [vp, vm]
    exact hsr ▸ W.apply_mem_toSubmodule (.sr 0) hvp_mem
  have he0_mem : e0 ∈ W.toSubmodule := by
    have h : (2 : ℂ)⁻¹ • (vp + vm) = e0 := by ext i; fin_cases i <;> simp [e0, vp, vm]; ring
    exact h ▸ W.toSubmodule.smul_mem _ (W.toSubmodule.add_mem hvp_mem hvm_mem)
  have he1_mem : e1 ∈ W.toSubmodule := by
    have h : (Complex.I / 2) • (vp - vm) = e1 := by
      ext i; fin_cases i <;> simp [e1, vp, vm]; ring_nf; simp [Complex.I_sq]
    exact h ▸ W.toSubmodule.smul_mem _ (W.toSubmodule.sub_mem hvp_mem hvm_mem)
  exact subrep_eq_top_of_finTwo _ W e0 e1 he0_mem he1_mem ⟨rfl, rfl⟩ ⟨rfl, rfl⟩

/-- Every complexified dihedral representation `irrepComplexRep α` (`α : DihedralIrrepIndex n`) is
irreducible over `ℂ`. -/
theorem isIrreducible_irrepComplexRep {n : ℕ} (α : DihedralIrrepIndex n) :
    (irrepComplexRep α).IsIrreducible := by
  cases α with
  | tau | alpha | phi _ | psi _ =>
    exact Representation.isIrreducible_of_finrank_eq_one _ (Module.finrank_fin_fun ℂ)
  | twoDim k hk => exact isIrreducible_irrepComplexRep_twoDim hk

/-- Every scalar-extended representation `Representation.baseChange ℂ (irrepRealRep α)` is
irreducible over `ℂ`. -/
theorem isIrreducible_baseChange_irrepRealRep {n : ℕ} (α : DihedralIrrepIndex n) :
    (Representation.baseChange ℂ (irrepRealRep α)).IsIrreducible :=
  Representation.isIrreducible_of_linearEquiv (baseChangeIrrepRealRepEquiv α).symm.toLinearEquiv
    (fun g v ↦ LinearMap.congr_fun ((baseChangeIrrepRealRepEquiv α).symm.isIntertwining' g) v)
    (isIrreducible_irrepComplexRep α)

/-- Every real dihedral representation `irrepRealRep α` (`α : DihedralIrrepIndex n`) is
irreducible over `ℝ`. -/
theorem isIrreducible_irrepRealRep {n : ℕ} (α : DihedralIrrepIndex n) :
    (irrepRealRep α).IsIrreducible := by
  cases α with
  | tau | alpha | phi _ | psi _ =>
    exact Representation.isIrreducible_of_finrank_eq_one _ (Module.finrank_fin_fun ℝ)
  | twoDim k hk =>
    have : NeZero n := ⟨by omega⟩
    change (Representation.ofMat (twoDimMatRep n k)).IsIrreducible
    have hval1 : (1 : ZMod n).val = 1 := val_one_eq_one_of_two_le (by omega)
    set θ : ℝ := 2 * Real.pi * (k : ℝ) / (n : ℝ)
    have hsin_pos : 0 < Real.sin θ := sin_two_pi_mul_div_pos hk
    let e0 : Fin 2 → ℝ := fun i ↦ match i with | 0 => 1 | 1 => 0
    let e1 : Fin 2 → ℝ := fun i ↦ match i with | 0 => 0 | 1 => 1
    have hnt : Nontrivial (Subrepresentation (Representation.ofMat (twoDimMatRep n k))) :=
      ⟨⟨⊥, ⊤, fun h ↦ by
        have he : e0 ∈ (⊤ : Subrepresentation
            (Representation.ofMat (twoDimMatRep n k))).toSubmodule := Submodule.mem_top
        rw [← h] at he
        exact one_ne_zero (congrFun ((Submodule.mem_bot ℝ).mp he) 0)⟩⟩
    refine ⟨fun W ↦ (em (W = ⊥)).imp_right fun hW ↦ ?_⟩
    obtain ⟨w, hwW, hw0⟩ := (Submodule.ne_bot_iff _).mp
      (fun h ↦ hW (Subrepresentation.toSubmodule_injective h))
    let rw := Representation.ofMat (twoDimMatRep n k) (.r 1) w
    have hrw : rw = fun i ↦ match i with
        | 0 => Real.cos θ * w 0 - Real.sin θ * w 1 | 1 => Real.sin θ * w 0 + Real.cos θ * w 1 := by
      ext i; fin_cases i <;>
        simp only [rw, Representation.ofMat_apply_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, twoDimMatRep_r, Matrix.of_apply, hval1, Nat.cast_one, mul_one, θ,
          sub_eq_add_neg]; ring
    have hsq_pos : 0 < w 0 ^ 2 + w 1 ^ 2 := by
      by_contra hle; push Not at hle
      have h0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
      have h1 : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
      exact hw0 (funext (Fin.forall_fin_two.mpr ⟨h0, h1⟩))
    have hdet_ne : w 0 * rw 1 - w 1 * rw 0 ≠ 0 := by
      rw [show w 0 * rw 1 - w 1 * rw 0 = (w 0 ^ 2 + w 1 ^ 2) * Real.sin θ by rw [hrw]; ring]
      exact (mul_pos hsq_pos hsin_pos).ne'
    have he0_mem : e0 ∈ W.toSubmodule := by
      have h : (w 0 * rw 1 - w 1 * rw 0)⁻¹ • (rw 1 • w - w 1 • rw) = e0 := by
        rw [inv_smul_eq_iff₀ hdet_ne]; ext i; fin_cases i <;> simp [e0] <;> ring
      exact h ▸ W.toSubmodule.smul_mem _ (W.toSubmodule.sub_mem (W.toSubmodule.smul_mem _ hwW)
        (W.toSubmodule.smul_mem _ (W.apply_mem_toSubmodule (.r 1) hwW)))
    have he1_mem : e1 ∈ W.toSubmodule := by
      have h : (w 0 * rw 1 - w 1 * rw 0)⁻¹ • (w 0 • rw - rw 0 • w) = e1 := by
        rw [inv_smul_eq_iff₀ hdet_ne]; ext i; fin_cases i <;> simp [e1] <;> ring
      exact h ▸ W.toSubmodule.smul_mem _ (W.toSubmodule.sub_mem
        (W.toSubmodule.smul_mem _ (W.apply_mem_toSubmodule (.r 1) hwW))
        (W.toSubmodule.smul_mem _ hwW))
    exact subrep_eq_top_of_finTwo _ W e0 e1 he0_mem he1_mem ⟨rfl, rfl⟩ ⟨rfl, rfl⟩

end Irreducibility

section CharactersAndInequivalence

@[simp] theorem char_irrepComplexRep {n : ℕ} (α : DihedralIrrepIndex n) (g : DihedralGroup n) :
    (irrepComplexRep α).character g = ((Matrix.trace (irrepMatRep α g) : ℝ) : ℂ) := by
  rw [irrepComplexRep_def, Representation.char_ofMat, Matrix.trace, Matrix.trace]
  simp

theorem char_baseChange_irrepRealRep {n : ℕ} (α : DihedralIrrepIndex n)
    (g : DihedralGroup n) :
    (Representation.baseChange ℂ (irrepRealRep α)).character g =
      (irrepComplexRep α).character g :=
  congrFun (Representation.char_iso (baseChangeIrrepRealRepEquiv α)) g

theorem char_irrepComplexRep_one {n : ℕ} (α : DihedralIrrepIndex n) :
    (irrepComplexRep α).character 1 = (irrepDeg α : ℂ) := by
  rw [Representation.char_one, Module.finrank_fin_fun]

/-- Character of `irrepComplexRep α` at `r 1` for `2 ≤ n`. -/
theorem char_irrepComplexRep_r_one {n : ℕ} (hn : 2 ≤ n) (α : DihedralIrrepIndex n) :
    (irrepComplexRep α).character (.r 1) = match α with
      | .tau => 1 | .alpha => 1 | .phi _ => -1 | .psi _ => -1
      | .twoDim k _ => (2 * Real.cos (2 * Real.pi * k / n) : ℂ) := by
  have : NeZero n := ⟨by omega⟩
  have hval1 : (1 : ZMod n).val = 1 := val_one_eq_one_of_two_le hn
  rw [char_irrepComplexRep]
  cases α with
  | tau =>
    change ((Matrix.trace (trivMatRep n (.r 1)) : ℝ) : ℂ) = 1
    simp [Matrix.trace]
  | alpha =>
    change ((Matrix.trace (altMatRep n (.r 1)) : ℝ) : ℂ) = 1
    simp [Matrix.trace]
  | phi hn' =>
    change ((Matrix.trace (phiMatRep hn' (.r 1)) : ℝ) : ℂ) = -1
    simp [Matrix.trace, hval1]
  | psi hn' =>
    change ((Matrix.trace (psiMatRep hn' (.r 1)) : ℝ) : ℂ) = -1
    simp [Matrix.trace, hval1]
  | twoDim k hk =>
    change ((Matrix.trace (twoDimMatRep n k (.r 1)) : ℝ) : ℂ) =
      (2 * Real.cos (2 * Real.pi * k / n) : ℂ)
    rw [trace_twoDimMatRep_r, hval1]
    push_cast; simp

theorem char_irrepComplexRep_sr_zero {n : ℕ} (α : DihedralIrrepIndex n) :
    (irrepComplexRep α).character (.sr 0) = match α with
      | .tau => 1 | .alpha => -1 | .phi _ => 1 | .psi _ => -1 | .twoDim _ _ => 0 := by
  rw [char_irrepComplexRep]
  cases α with
  | tau => change ((Matrix.trace (trivMatRep n (.sr 0)) : ℝ) : ℂ) = 1; simp [Matrix.trace]
  | alpha => change ((Matrix.trace (altMatRep n (.sr 0)) : ℝ) : ℂ) = -1; simp [Matrix.trace]
  | phi hn' => change ((Matrix.trace (phiMatRep hn' (.sr 0)) : ℝ) : ℂ) = 1; simp [Matrix.trace]
  | psi hn' => change ((Matrix.trace (psiMatRep hn' (.sr 0)) : ℝ) : ℂ) = -1; simp [Matrix.trace]
  | twoDim k hk =>
    have : NeZero n := ⟨by omega⟩
    change ((Matrix.trace (twoDimMatRep n k (.sr 0)) : ℝ) : ℂ) = 0
    rw [trace_twoDimMatRep_sr, Complex.ofReal_zero]

private lemma two_le_of_neZero_of_even {n : ℕ} [NeZero n] (hn : Even n) : 2 ≤ n :=
  Nat.succ_le_of_lt (Nat.lt_of_le_of_ne NeZero.one_le fun h1 ↦ (by decide : ¬ Even 1) (h1 ▸ hn))

/-- Distinct indices in `DihedralIrrepIndex n` (`1 ≤ n`) have distinct complex characters on
`{1, r 1, sr 0}`. -/
theorem char_irrepComplexRep_ne_of_ne {n : ℕ} [NeZero n] {α β : DihedralIrrepIndex n}
    (h : α ≠ β) : (irrepComplexRep α).character ≠ (irrepComplexRep β).character := by
  intro hchar
  have h1 : (irrepComplexRep α).character 1 = (irrepComplexRep β).character 1 :=
    congrFun hchar 1
  have hsr : (irrepComplexRep α).character (.sr 0) = (irrepComplexRep β).character (.sr 0) :=
    congrFun hchar (.sr 0)
  have hr1 : (irrepComplexRep α).character (.r 1) = (irrepComplexRep β).character (.r 1) :=
    congrFun hchar (.r 1)
  cases α <;> cases β
  all_goals
    try exact h rfl
    try (simp only [char_irrepComplexRep_one, irrepDeg_tau, irrepDeg_alpha, irrepDeg_phi,
      irrepDeg_psi, irrepDeg_twoDim] at h1; norm_num at h1; done)
    try (simp only [char_irrepComplexRep_sr_zero] at hsr; norm_num at hsr; done)
    try (
      have hn2 := two_le_of_neZero_of_even ‹Even n›;
      rw [char_irrepComplexRep_r_one hn2, char_irrepComplexRep_r_one hn2] at hr1;
      norm_num at hr1)
  · rename_i k₁ hk₁ k₂ hk₂
    have hn2 : 2 ≤ n := by omega
    rw [char_irrepComplexRep_r_one hn2, char_irrepComplexRep_r_one hn2] at hr1
    have hcosC : (Real.cos (2 * Real.pi * k₁ / n) : ℂ) =
        (Real.cos (2 * Real.pi * k₂ / n) : ℂ) :=
      mul_left_cancel₀ two_ne_zero (by simpa using hr1)
    have hreal : Real.cos (2 * Real.pi * k₁ / n) = Real.cos (2 * Real.pi * k₂ / n) :=
      Complex.ofReal_injective hcosC
    have hmem (k : ℕ) (hk : 0 < k ∧ 2 * k < n) :
        2 * Real.pi * (k : ℝ) / (n : ℝ) ∈ Set.Icc 0 Real.pi := by
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      refine ⟨by positivity, (div_le_iff₀ hnR).mpr ?_⟩
      have hk2 : (2 * (k : ℝ)) ≤ (n : ℝ) := by exact_mod_cast hk.2.le
      nlinarith [Real.pi_pos]
    have heq := Real.injOn_cos (hmem k₁ hk₁) (hmem k₂ hk₂) hreal
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk_eq : (k₁ : ℝ) = (k₂ : ℝ) := by
      have hmul := congrArg (· * (n : ℝ)) heq
      rw [div_mul_cancel₀ _ hnR, div_mul_cancel₀ _ hnR] at hmul
      exact mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) hmul
    exact h (by congr 1; exact_mod_cast hk_eq)

/-- Pairwise inequivalence over `ℂ` of `irrepComplexRep α` for `1 ≤ n`. -/
theorem pairwise_isEmpty_equiv_irrepComplexRep (n : ℕ) [NeZero n] :
    Pairwise fun α β : DihedralIrrepIndex n ↦
      IsEmpty ((irrepComplexRep α).Equiv (irrepComplexRep β)) :=
  fun _ _ hab ↦ ⟨fun φ ↦ char_irrepComplexRep_ne_of_ne hab (Representation.char_iso φ)⟩

/-- Pairwise inequivalence over `ℂ` of `Representation.baseChange ℂ (irrepRealRep α)` for
`1 ≤ n`. -/
theorem pairwise_isEmpty_equiv_baseChange_irrepRealRep (n : ℕ) [NeZero n] :
    Pairwise fun α β : DihedralIrrepIndex n ↦
      IsEmpty ((Representation.baseChange ℂ (irrepRealRep α)).Equiv
        (Representation.baseChange ℂ (irrepRealRep β))) :=
  fun α β hab ↦ ⟨fun φ ↦ (pairwise_isEmpty_equiv_irrepComplexRep n hab).elim'
    (((baseChangeIrrepRealRepEquiv α).symm.trans φ).trans (baseChangeIrrepRealRepEquiv β))⟩

private lemma exists_wedderburn_block_equiv (n : ℕ) [NeZero n] :
    ∃ (m : ℕ) (d : Fin m → ℕ) (_ : ∀ i, NeZero (d i))
      (e : MonoidAlgebra ℂ (DihedralGroup n) ≃ₐ[ℂ] Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ)
      (f : DihedralIrrepIndex n ≃ Fin m),
      ∀ α, Nonempty ((irrepComplexRep α).Equiv (TauCeti.blockRepresentation e (f α))) := by
  let _ : NeZero (Nat.card (DihedralGroup n) : ℂ) := by
    rw [Nat.card_eq_fintype_card, DihedralGroup.card]
    exact ⟨Nat.cast_ne_zero.mpr (by have := NeZero.ne n; omega)⟩
  let _ : Invertible (Nat.card (DihedralGroup n) : ℂ) := invertibleOfNonzero (NeZero.ne _)
  obtain ⟨m, d, hd, ⟨e⟩⟩ := TauCeti.exists_algEquiv_pi_matrix ℂ (DihedralGroup n)
  let _ : ∀ α : DihedralIrrepIndex n, (irrepComplexRep α).IsIrreducible :=
    isIrreducible_irrepComplexRep
  choose f hf using fun α : DihedralIrrepIndex n ↦
    TauCeti.exists_nonempty_equiv_blockRepresentation e (irrepComplexRep α)
  have hfinj : Function.Injective f := fun α β hfab ↦ by
    by_contra hne
    obtain ⟨φ⟩ := hf α; obtain ⟨ψ⟩ := hf β; rw [hfab] at φ
    exact (pairwise_isEmpty_equiv_irrepComplexRep n hne).elim' (φ.trans ψ.symm)
  have hdf (α : DihedralIrrepIndex n) : d (f α) = irrepDeg α := by
    obtain ⟨φ⟩ := hf α
    simpa [Module.finrank_fin_fun] using φ.toLinearEquiv.finrank_eq.symm
  have hsum_eq : ∑ i ∈ Finset.univ.image f, d i ^ 2 = ∑ i : Fin m, d i ^ 2 := by
    rw [Finset.sum_image (fun α _ β _ h ↦ hfinj h)]
    have hcard_eq : (∑ i : Fin m, d i ^ 2) = Fintype.card (DihedralGroup n) := by
      simpa [Nat.card_eq_fintype_card] using e.sum_sq_eq_card_of_pi_matrix
    rw [hcard_eq, ← sum_irrepDeg_sq_eq_card n]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [hdf α]
  have hf_surj : Function.Surjective f := fun i ↦ by
    by_contra hi
    have hi_not : i ∉ Finset.univ.image f := fun hm ↦
      let ⟨α, _, hα⟩ := Finset.mem_image.mp hm; hi ⟨α, hα⟩
    have hle := Finset.sum_le_sum_of_subset (f := fun j : Fin m ↦ d j ^ 2)
      (Finset.subset_univ (insert i (Finset.univ.image f)))
    rw [Finset.sum_insert hi_not, hsum_eq] at hle
    have hpos : 0 < d i ^ 2 := sq_pos_of_pos (NeZero.pos (d i))
    omega
  exact ⟨m, d, hd, e, Equiv.ofBijective f ⟨hfinj, hf_surj⟩, hf⟩

/-- Every irreducible complex representation of `DihedralGroup n` (`1 ≤ n`) is equivalent to
`irrepComplexRep α` for a unique `α : DihedralIrrepIndex n`. -/
theorem existsUnique_nonempty_equiv_irrepComplexRep {n : ℕ} [NeZero n]
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (DihedralGroup n) V) [σ.IsIrreducible] :
    ∃! α : DihedralIrrepIndex n, Nonempty (σ.Equiv (irrepComplexRep α)) := by
  let _ : Invertible (Nat.card (DihedralGroup n) : ℂ) := by
    refine invertibleOfNonzero ?_
    rw [Nat.card_eq_fintype_card, DihedralGroup.card]
    exact Nat.cast_ne_zero.mpr (by have := NeZero.ne n; omega)
  obtain ⟨m, d, hd, e, f, hf⟩ := exists_wedderburn_block_equiv n
  obtain ⟨i, ⟨φ⟩⟩ := TauCeti.exists_nonempty_equiv_blockRepresentation e σ
  obtain ⟨α, rfl⟩ := f.surjective i
  obtain ⟨ψ⟩ := hf α
  refine ⟨α, ⟨φ.trans ψ.symm⟩, fun β ⟨χ⟩ ↦ ?_⟩
  by_contra hne
  exact (pairwise_isEmpty_equiv_irrepComplexRep n hne).elim' (ψ.trans (φ.symm.trans χ)).symm

/-- Every irreducible complex representation of `DihedralGroup n` (`1 ≤ n`) is equivalent to the
complexification `Representation.baseChange ℂ (irrepRealRep α)` for a unique
`α : DihedralIrrepIndex n`. -/
theorem existsUnique_nonempty_equiv_baseChange_irrepRealRep {n : ℕ} [NeZero n]
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (DihedralGroup n) V) [σ.IsIrreducible] :
    ∃! α : DihedralIrrepIndex n,
      Nonempty (σ.Equiv (Representation.baseChange ℂ (irrepRealRep α))) := by
  obtain ⟨α, ⟨φ⟩, huniq⟩ := existsUnique_nonempty_equiv_irrepComplexRep σ
  refine ⟨α, ⟨φ.trans (baseChangeIrrepRealRepEquiv α).symm⟩, fun β ⟨ψ⟩ ↦ huniq β ?_⟩
  exact ⟨ψ.trans (baseChangeIrrepRealRepEquiv β)⟩

/-- The number of indices in `DihedralIrrepIndex n` (`1 ≤ n`) equals the number of conjugacy
classes of `DihedralGroup n`. -/
theorem card_dihedralIrrepIndex_eq_card_conjClasses (n : ℕ) [NeZero n] :
    Fintype.card (DihedralIrrepIndex n) = Nat.card (ConjClasses (DihedralGroup n)) := by
  obtain ⟨m, d, hd, e, f, -⟩ := exists_wedderburn_block_equiv n
  rw [Fintype.card_congr f, ← Nat.card_eq_fintype_card]
  exact e.card_eq_card_conjClasses_of_pi_matrix

end CharactersAndInequivalence

/-! ### 5. Concrete Witnesses (`n = 2`, `n = 3`, `n = 4`) -/

section Witnesses

/-- Concrete witness for `DihedralGroup 3`: `3` irreducibles (`tau, alpha, twoDim 1`), degree-square
sum `6 = |D₃|`, irreducibility, inequivalence, and character `(2, -1, 0)` on `(1, r 1, sr 0)`. -/
private theorem dihedralThree_irrep_witness :
    let hk : 0 < 1 ∧ 2 * 1 < 3 := by decide
    let α₂ : DihedralIrrepIndex 3 := .twoDim 1 hk
    Fintype.card (DihedralIrrepIndex 3) = 3 ∧
      (∀ α : DihedralIrrepIndex 3, α = .tau ∨ α = .alpha ∨ α = α₂) ∧
      (∑ α : DihedralIrrepIndex 3, irrepDeg α ^ 2 = 6) ∧
      (irrepComplexRep α₂).IsIrreducible ∧
      IsEmpty ((irrepComplexRep (.tau : DihedralIrrepIndex 3)).Equiv (irrepComplexRep α₂)) ∧
      (irrepComplexRep α₂).character 1 = 2 ∧
      (irrepComplexRep α₂).character (.r 1) = -1 ∧
      (irrepComplexRep α₂).character (.sr 0) = 0 := by
  intro hk α₂
  have hcard : Fintype.card (DihedralIrrepIndex 3) = 3 := by
    rw [card_dihedralIrrepIndex]; simp [show ¬ Even 3 by decide]
  have hexh : ∀ α : DihedralIrrepIndex 3, α = .tau ∨ α = .alpha ∨ α = α₂ := by
    intro α; cases α with
    | tau => exact Or.inl rfl
    | alpha => exact Or.inr (Or.inl rfl)
    | phi hn | psi hn => exfalso; exact (by decide : ¬ Even 3) hn
    | twoDim k hk' =>
      have hk1 : k = 1 := by omega
      subst hk1; exact Or.inr (Or.inr rfl)
  have hr1 : (irrepComplexRep α₂).character (.r 1) = -1 := by
    rw [char_irrepComplexRep_r_one (by decide : 2 ≤ 3)]
    have hcos : Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = -(1 / 2 : ℝ) := by
      rw [show (2 * Real.pi * ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) : ℝ) = Real.pi - Real.pi / 3 by
        push_cast; ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    dsimp only [α₂]
    rw [hcos]
    norm_num
  exact ⟨hcard, hexh, by rw [sum_irrepDeg_sq_eq_card 3, _root_.DihedralGroup.card],
    isIrreducible_irrepComplexRep α₂,
    pairwise_isEmpty_equiv_irrepComplexRep 3 (fun h ↦ by dsimp [α₂] at h; cases h),
    by simp [α₂], hr1, by dsimp only [α₂]; rw [char_irrepComplexRep_sr_zero]⟩

/-- Concrete witness for `DihedralGroup 4`: `5` irreducibles (`tau, alpha, phi, psi, twoDim 1`),
degree-square sum `8 = |D₄|`, `twoDimMatRep 4 1 (.r 1) = rot90Matrix`, irreducibility,
inequivalence, and character `(2, 0, 0)` on `(1, r 1, sr 0)`. -/
private theorem dihedralFour_irrep_witness :
    let he : Even 4 := by decide
    let hk : 0 < 1 ∧ 2 * 1 < 4 := by decide
    let α₂ : DihedralIrrepIndex 4 := .twoDim 1 hk
    Fintype.card (DihedralIrrepIndex 4) = 5 ∧
      (∀ α : DihedralIrrepIndex 4,
        α = .tau ∨ α = .alpha ∨ α = .phi he ∨ α = .psi he ∨ α = α₂) ∧
      (∑ α : DihedralIrrepIndex 4, irrepDeg α ^ 2 = 8) ∧
      twoDimMatRep 4 1 (.r 1) = rot90Matrix ∧
      (irrepComplexRep α₂).IsIrreducible ∧
      IsEmpty ((irrepComplexRep (.phi he : DihedralIrrepIndex 4)).Equiv
        (irrepComplexRep (.psi he))) ∧
      (irrepComplexRep α₂).character 1 = 2 ∧
      (irrepComplexRep α₂).character (.r 1) = 0 ∧
      (irrepComplexRep α₂).character (.sr 0) = 0 := by
  intro he hk α₂
  have hcard : Fintype.card (DihedralIrrepIndex 4) = 5 := by
    rw [card_dihedralIrrepIndex]; simp [he]
  have hexh : ∀ α : DihedralIrrepIndex 4,
      α = .tau ∨ α = .alpha ∨ α = .phi he ∨ α = .psi he ∨ α = α₂ := by
    intro α; cases α with
    | tau => exact Or.inl rfl
    | alpha => exact Or.inr (Or.inl rfl)
    | phi _ => exact Or.inr (Or.inr (Or.inl rfl))
    | psi _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | twoDim k hk' =>
      have hk1 : k = 1 := by omega
      subst hk1; exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  have hmat : twoDimMatRep 4 1 (.r 1) = rot90Matrix := by
    have hval1 : ((1 : ZMod 4).val : ℝ) = 1 := by
      rw [val_one_eq_one_of_two_le (by decide : 2 ≤ 4)]; norm_num
    have harg : 2 * Real.pi * 1 * ((1 : ZMod 4).val : ℝ) / 4 = Real.pi / 2 := by
      rw [hval1]; ring
    rw [twoDimMatRep_r]; ext a b; fin_cases a <;> fin_cases b <;>
      simp only [Matrix.of_apply, rot90Matrix_apply, Nat.cast_one, Nat.cast_ofNat] <;>
      rw [harg] <;> simp
  have hr1 : (irrepComplexRep α₂).character (.r 1) = 0 := by
    rw [char_irrepComplexRep]
    change ((Matrix.trace (twoDimMatRep 4 1 (.r 1)) : ℝ) : ℂ) = 0
    rw [hmat]; simp [Matrix.trace]
  exact ⟨hcard, hexh, by rw [sum_irrepDeg_sq_eq_card 4, _root_.DihedralGroup.card], hmat,
    isIrreducible_irrepComplexRep α₂,
    pairwise_isEmpty_equiv_irrepComplexRep 4 (fun h ↦ by cases h),
    by simp [α₂], hr1, by dsimp only [α₂]; rw [char_irrepComplexRep_sr_zero]⟩

/-- Concrete witness for `n = 2`: `Representation.ofMat (stdMatRep 2)` splits explicitly as
`phi ⊕ psi` and conjugates via `rot90Matrix` to `twoDimMatRep 2 1`, with `stdMatRep 2 (.r 1) = -1`
and `stdMatRep 2 (.sr 0) = diag(-1, 1)`. -/
private theorem stdMatRep_two_splitting_witness :
    Nonempty ((Representation.ofMat (stdMatRep 2)).Equiv
      ((Representation.ofMat (phiMatRep (by decide : Even 2))).prod
        (Representation.ofMat (psiMatRep (by decide : Even 2))))) ∧
      (∀ g : _root_.DihedralGroup 2,
        rot90Matrix * stdMatRep 2 g * rot90Matrixᵀ = twoDimMatRep 2 1 g) ∧
      stdMatRep 2 (.r 1) = -1 ∧
      stdMatRep 2 (.sr 0) = Matrix.of fun a b ↦ match a, b with
        | 0, 0 => (-1 : ℝ) | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1 := by
  have hr1 : stdMatRep 2 (.r 1) = -1 := by
    have hval1 : ((1 : ZMod 2).val : ℝ) = 1 := by
      rw [val_one_eq_one_of_two_le (by decide : 2 ≤ 2)]; norm_num
    have harg : 2 * Real.pi * ((1 : ZMod 2).val : ℝ) / 2 = Real.pi := by
      rw [hval1]; ring
    rw [stdMatRep_r]; ext a b; fin_cases a <;> fin_cases b <;>
      simp only [Matrix.of_apply, Matrix.neg_apply, Matrix.one_apply, Nat.cast_ofNat] <;>
      rw [harg] <;> simp
  exact ⟨⟨stdMatRepTwoEquivPhiProdPsi⟩, stdMatRep_isConj_twoDimMatRep_one 2, hr1,
    stdMatRep_sr_zero 2⟩

end Witnesses

end PaperLib.DihedralGroup
