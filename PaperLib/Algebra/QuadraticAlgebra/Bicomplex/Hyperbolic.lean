module

public import PaperLib.Algebra.QuadraticAlgebra.Bicomplex.Real
public import PaperLib.Algebra.QuadraticAlgebra.SplitComplex

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Positivity

/-!
# Hyperbolic Numbers, Peirce Coordinates, and Hyperbolic Balls in Real Bicomplex Space

This module develops Peirce idempotent coordinates, the hyperbolic subalgebra `ℍ` and its closed
nonnegative cone `ℍ⁺`, the hyperbolic norm `hypNorm`, the hyperbolic partial orders `hypLe` and
`hypLt`, open hyperbolic balls `hypBall`, and the hyperbolic infimum `hypInf` on `Bicomplex ℝ`:

1. **Peirce / idempotent coordinates**: projections `fst` and `snd`, ring homomorphisms
   `fstRingHom` and `sndRingHom`, reconstructions `ofIdempotent` and `ofRealIdempotent`, `n`-th
   roots (`exists_pow_eq`), units (`isUnit_iff`, `Ring.inverse`), `ofComplexIReal` range, and
   product topology convergence (`tendsto_nhds_iff`).
2. **Hyperbolic numbers `ℍ` and nonnegative cone `ℍ⁺`**: subalgebra `hyperbolicNumbers`,
   isomorphisms `hyperbolicAlgEquivProd : hyperbolicNumbers ≃ₐ[ℝ] ℝ × ℝ` and
   `hyperbolicAlgEquivSplitComplex : hyperbolicNumbers ≃ₐ[ℝ] SplitComplex ℝ`, and closed cone
   `nonnegHyperbolic`.
3. **Hyperbolic norm, partial order, balls, and infimum**: multiplicative hyperbolic norm `hypNorm`
   (`z * conjIJ z = hypNorm z ^ 2`), hyperbolic orders `hypLe` / `hypLt` (`hypNorm_add_hypLe`),
   open hyperbolic balls `hypBall` forming a neighborhood basis, and guarded greatest lower bound
   `hypInf`.

## Main declarations

* `PaperLib.Bicomplex.fst`, `PaperLib.Bicomplex.snd`, `PaperLib.Bicomplex.fstRingHom`,
  `PaperLib.Bicomplex.sndRingHom`, `PaperLib.Bicomplex.ofIdempotent`,
  `PaperLib.Bicomplex.ofRealIdempotent`, `PaperLib.Bicomplex.idempotent_ext`,
  `PaperLib.Bicomplex.idempotent_ext_iff`, `PaperLib.Bicomplex.pow_eq_iff`,
  `PaperLib.Bicomplex.exists_pow_eq`, `PaperLib.Bicomplex.isUnit_iff`,
  `PaperLib.Bicomplex.not_isUnit_iff`, `PaperLib.Bicomplex.ringInverse_of_isUnit`,
  `PaperLib.Bicomplex.mem_range_ofComplexIReal_iff`,
  `PaperLib.Bicomplex.mem_range_ofComplexIReal_iff_imJ_imIJ`,
  `PaperLib.Bicomplex.eq_ofComplexIReal_fst_of_fst_eq_snd`, `PaperLib.Bicomplex.tendsto_nhds_iff`.
* `PaperLib.Bicomplex.hyperbolicNumbers`, `PaperLib.Bicomplex.hyperbolicAlgEquivProd`,
  `PaperLib.Bicomplex.hyperbolicAlgEquivSplitComplex`, `PaperLib.Bicomplex.nonnegHyperbolic`,
  `PaperLib.Bicomplex.isClosed_nonnegHyperbolic`.
* `PaperLib.Bicomplex.hypNorm`, `PaperLib.Bicomplex.mul_conjIJ_self`, `PaperLib.Bicomplex.hypLe`,
  `PaperLib.Bicomplex.hypLt`, `PaperLib.Bicomplex.hypNorm_add_hypLe`,
  `PaperLib.Bicomplex.hypBall`, `PaperLib.Bicomplex.isOpen_hypBall`,
  `PaperLib.Bicomplex.peirceComplexContinuousLinearEquiv_image_hypBall`,
  `PaperLib.Bicomplex.nhds_hasBasis_hypBall`, `PaperLib.Bicomplex.hypInf`,
  `PaperLib.Bicomplex.hypInf_hypLe`, `PaperLib.Bicomplex.hypLe_hypInf`.

## References

* M. E. Luna-Elizarrarás, M. Shapiro, D. C. Struppa, A. Vajiac, *Bicomplex Holomorphic Functions*,
  Springer, 2015.
* D. Alpay, M. E. Luna-Elizarrarás, M. Shapiro, D. C. Struppa, *Basics of Functional Analysis with
  Bicomplex Scalars, and Bicomplex Schur Analysis*, Springer, 2014.
* M. E. Luna-Elizarrarás, C. O. Perez-Regalado, M. Shapiro, "On Linear Functionals and
  Hahn-Banach Theorems for Hyperbolic and Bicomplex Modules", *Adv. Appl. Clifford Algebras*
  24 (2014), 1105-1129.
-/

public section

namespace PaperLib.Bicomplex

open Filter Topology

/-! ### 1. Peirce / idempotent coordinates -/

/-- First (positive) Peirce complex coordinate `(z.re + z.imIJ) + (z.imI - z.imJ) I`. -/
noncomputable def fst (z : Bicomplex ℝ) : ℂ := (peirceComplexAlgEquiv z).1

/-- Explicit definition of `Bicomplex.fst`. -/
theorem fst_def (z : Bicomplex ℝ) : fst z = (peirceComplexAlgEquiv z).1 := by rfl

/-- Second (negative) Peirce complex coordinate `(z.re - z.imIJ) + (z.imI + z.imJ) I`. -/
noncomputable def snd (z : Bicomplex ℝ) : ℂ := (peirceComplexAlgEquiv z).2

/-- Explicit definition of `Bicomplex.snd`. -/
theorem snd_def (z : Bicomplex ℝ) : snd z = (peirceComplexAlgEquiv z).2 := by rfl

@[simp] theorem re_fst (z : Bicomplex ℝ) : z.fst.re = z.re + z.imIJ := by rfl

@[simp] theorem im_fst (z : Bicomplex ℝ) : z.fst.im = z.imI - z.imJ := by rfl

@[simp] theorem re_snd (z : Bicomplex ℝ) : z.snd.re = z.re - z.imIJ := by rfl

@[simp] theorem im_snd (z : Bicomplex ℝ) : z.snd.im = z.imI + z.imJ := by rfl

@[simp] theorem fst_zero : (0 : Bicomplex ℝ).fst = 0 := by rw [fst_def, map_zero, Prod.fst_zero]

@[simp] theorem fst_one : (1 : Bicomplex ℝ).fst = 1 := by rw [fst_def, map_one, Prod.fst_one]

@[simp] theorem fst_add (z w : Bicomplex ℝ) : (z + w).fst = z.fst + w.fst := by
  rw [fst_def, fst_def, fst_def, map_add, Prod.fst_add]

@[simp] theorem fst_neg (z : Bicomplex ℝ) : (-z).fst = -z.fst := by rw [fst_def, map_neg]; rfl

@[simp] theorem fst_sub (z w : Bicomplex ℝ) : (z - w).fst = z.fst - w.fst := by
  rw [fst_def, fst_def, fst_def, map_sub, Prod.fst_sub]

@[simp] theorem fst_mul (z w : Bicomplex ℝ) : (z * w).fst = z.fst * w.fst := by
  rw [fst_def, fst_def, fst_def, map_mul, Prod.fst_mul]

@[simp] theorem fst_pow (z : Bicomplex ℝ) (n : ℕ) : (z ^ n).fst = z.fst ^ n := by
  rw [fst_def, fst_def, map_pow]; rfl

@[simp, norm_cast] theorem fst_natCast (n : ℕ) : (n : Bicomplex ℝ).fst = n := by
  rw [fst_def, map_natCast, Prod.fst_natCast]

@[simp, norm_cast] theorem fst_intCast (n : ℤ) : (n : Bicomplex ℝ).fst = n := by
  rw [fst_def, map_intCast, Prod.fst_intCast]

@[simp] theorem fst_real_smul (r : ℝ) (z : Bicomplex ℝ) : (r • z).fst = (r : ℂ) * z.fst := by
  rw [fst_def, fst_def, map_smul]; exact Complex.real_smul

theorem fst_ofComplexIReal (c : ℂ) : (ofComplexIReal c).fst = c := by
  apply Complex.ext <;> simp

@[simp] theorem fst_ePlus : (ePlus : Bicomplex ℝ).fst = 1 := by
  apply Complex.ext <;> simp [invOf_eq_inv]; norm_num

@[simp] theorem fst_eMinus : (eMinus : Bicomplex ℝ).fst = 0 := by
  apply Complex.ext <;> simp [invOf_eq_inv]

@[simp] theorem fst_i : (i : Bicomplex ℝ).fst = Complex.I := by apply Complex.ext <;> simp

@[simp] theorem fst_j : (j : Bicomplex ℝ).fst = -Complex.I := by apply Complex.ext <;> simp

@[simp] theorem fst_ij : (ij : Bicomplex ℝ).fst = 1 := by apply Complex.ext <;> simp

@[simp] theorem fst_conjI (z : Bicomplex ℝ) : (conjI z).fst = starRingEnd ℂ z.snd := by
  apply Complex.ext <;> simp <;> ring

@[simp] theorem fst_conjJ (z : Bicomplex ℝ) : (conjJ z).fst = z.snd := by
  apply Complex.ext <;> simp; ring

@[simp] theorem fst_conjIJ (z : Bicomplex ℝ) : (conjIJ z).fst = starRingEnd ℂ z.fst := by
  apply Complex.ext <;> simp; ring

@[simp, norm_cast] theorem fst_coe (r : ℝ) : (r : Bicomplex ℝ).fst = r := by
  apply Complex.ext <;> simp

@[simp] theorem snd_zero : (0 : Bicomplex ℝ).snd = 0 := by rw [snd_def, map_zero, Prod.snd_zero]

@[simp] theorem snd_one : (1 : Bicomplex ℝ).snd = 1 := by rw [snd_def, map_one, Prod.snd_one]

@[simp] theorem snd_add (z w : Bicomplex ℝ) : (z + w).snd = z.snd + w.snd := by
  rw [snd_def, snd_def, snd_def, map_add, Prod.snd_add]

@[simp] theorem snd_neg (z : Bicomplex ℝ) : (-z).snd = -z.snd := by rw [snd_def, map_neg]; rfl

@[simp] theorem snd_sub (z w : Bicomplex ℝ) : (z - w).snd = z.snd - w.snd := by
  rw [snd_def, snd_def, snd_def, map_sub, Prod.snd_sub]

@[simp] theorem snd_mul (z w : Bicomplex ℝ) : (z * w).snd = z.snd * w.snd := by
  rw [snd_def, snd_def, snd_def, map_mul, Prod.snd_mul]

@[simp] theorem snd_pow (z : Bicomplex ℝ) (n : ℕ) : (z ^ n).snd = z.snd ^ n := by
  rw [snd_def, snd_def, map_pow]; rfl

@[simp, norm_cast] theorem snd_natCast (n : ℕ) : (n : Bicomplex ℝ).snd = n := by
  rw [snd_def, map_natCast, Prod.snd_natCast]

@[simp, norm_cast] theorem snd_intCast (n : ℤ) : (n : Bicomplex ℝ).snd = n := by
  rw [snd_def, map_intCast, Prod.snd_intCast]

@[simp] theorem snd_real_smul (r : ℝ) (z : Bicomplex ℝ) : (r • z).snd = (r : ℂ) * z.snd := by
  rw [snd_def, snd_def, map_smul]; exact Complex.real_smul

theorem snd_ofComplexIReal (c : ℂ) : (ofComplexIReal c).snd = c := by
  apply Complex.ext <;> simp

@[simp] theorem snd_ePlus : (ePlus : Bicomplex ℝ).snd = 0 := by
  apply Complex.ext <;> simp [invOf_eq_inv]

@[simp] theorem snd_eMinus : (eMinus : Bicomplex ℝ).snd = 1 := by
  apply Complex.ext <;> simp [invOf_eq_inv]; norm_num

@[simp] theorem snd_i : (i : Bicomplex ℝ).snd = Complex.I := by apply Complex.ext <;> simp

@[simp] theorem snd_j : (j : Bicomplex ℝ).snd = Complex.I := by apply Complex.ext <;> simp

@[simp] theorem snd_ij : (ij : Bicomplex ℝ).snd = -1 := by apply Complex.ext <;> simp

@[simp] theorem snd_conjI (z : Bicomplex ℝ) : (conjI z).snd = starRingEnd ℂ z.fst := by
  apply Complex.ext <;> simp; ring

@[simp] theorem snd_conjJ (z : Bicomplex ℝ) : (conjJ z).snd = z.fst := by
  apply Complex.ext <;> simp; ring

@[simp] theorem snd_conjIJ (z : Bicomplex ℝ) : (conjIJ z).snd = starRingEnd ℂ z.snd := by
  apply Complex.ext <;> simp; ring

@[simp, norm_cast] theorem snd_coe (r : ℝ) : (r : Bicomplex ℝ).snd = r := by
  apply Complex.ext <;> simp

/-- First Peirce projection `Bicomplex ℝ →+* ℂ` sending `z ↦ z.fst`. -/
noncomputable def fstRingHom : Bicomplex ℝ →+* ℂ :=
  (RingHom.fst ℂ ℂ).comp peirceComplexAlgEquiv.toRingEquiv.toRingHom

/-- Explicit definition of `Bicomplex.fstRingHom`. -/
theorem fstRingHom_def :
    fstRingHom = (RingHom.fst ℂ ℂ).comp peirceComplexAlgEquiv.toRingEquiv.toRingHom := by rfl

@[simp] theorem fstRingHom_apply (z : Bicomplex ℝ) : fstRingHom z = z.fst := by rfl

/-- Second Peirce projection `Bicomplex ℝ →+* ℂ` sending `z ↦ z.snd`. -/
noncomputable def sndRingHom : Bicomplex ℝ →+* ℂ :=
  (RingHom.snd ℂ ℂ).comp peirceComplexAlgEquiv.toRingEquiv.toRingHom

/-- Explicit definition of `Bicomplex.sndRingHom`. -/
theorem sndRingHom_def :
    sndRingHom = (RingHom.snd ℂ ℂ).comp peirceComplexAlgEquiv.toRingEquiv.toRingHom := by rfl

@[simp] theorem sndRingHom_apply (z : Bicomplex ℝ) : sndRingHom z = z.snd := by rfl

/-- Reconstructs a real bicomplex number from its complex Peirce coordinates `(a, b)`. -/
noncomputable def ofIdempotent (a b : ℂ) : Bicomplex ℝ := peirceComplexAlgEquiv.symm (a, b)

/-- Explicit definition of `Bicomplex.ofIdempotent`. -/
theorem ofIdempotent_def (a b : ℂ) :
    ofIdempotent a b = peirceComplexAlgEquiv.symm (a, b) := by rfl

@[simp] theorem fst_ofIdempotent (a b : ℂ) : (ofIdempotent a b).fst = a := by
  rw [fst_def, ofIdempotent_def, AlgEquiv.apply_symm_apply]

@[simp] theorem snd_ofIdempotent (a b : ℂ) : (ofIdempotent a b).snd = b := by
  rw [snd_def, ofIdempotent_def, AlgEquiv.apply_symm_apply]

@[simp] theorem ofIdempotent_fst_snd (z : Bicomplex ℝ) : ofIdempotent z.fst z.snd = z := by
  rw [ofIdempotent_def, fst_def, snd_def, Prod.mk.eta, AlgEquiv.symm_apply_apply]

/-- Extensionality for `Bicomplex ℝ` in Peirce idempotent coordinates. -/
theorem idempotent_ext {z w : Bicomplex ℝ} (h₁ : z.fst = w.fst) (h₂ : z.snd = w.snd) : z = w := by
  rw [← ofIdempotent_fst_snd z, ← ofIdempotent_fst_snd w, h₁, h₂]

/-- Equivalence characterization of equality in `Bicomplex ℝ` via Peirce coordinates. -/
theorem idempotent_ext_iff (z w : Bicomplex ℝ) : z = w ↔ z.fst = w.fst ∧ z.snd = w.snd :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h₁, h₂⟩ ↦ idempotent_ext h₁ h₂⟩

/-- Idempotent sum `ofIdempotent a b = ofComplexIReal a * ePlus + ofComplexIReal b * eMinus`. -/
theorem ofIdempotent_eq_idempotent_sum (a b : ℂ) :
    ofIdempotent a b = ofComplexIReal a * ePlus + ofComplexIReal b * eMinus := by
  rw [ofIdempotent_def, peirceComplexAlgEquiv_symm_eq_idempotent_sum]

theorem ofIdempotent_zero : ofIdempotent 0 0 = 0 := by apply idempotent_ext <;> simp

theorem ofIdempotent_one : ofIdempotent 1 1 = 1 := by apply idempotent_ext <;> simp

@[simp] theorem ofIdempotent_add (a₁ b₁ a₂ b₂ : ℂ) : ofIdempotent a₁ b₁ + ofIdempotent a₂ b₂ =
    ofIdempotent (a₁ + a₂) (b₁ + b₂) := by apply idempotent_ext <;> simp

@[simp] theorem ofIdempotent_neg (a b : ℂ) :
    -ofIdempotent a b = ofIdempotent (-a) (-b) := by apply idempotent_ext <;> simp

@[simp] theorem ofIdempotent_sub (a₁ b₁ a₂ b₂ : ℂ) : ofIdempotent a₁ b₁ - ofIdempotent a₂ b₂ =
    ofIdempotent (a₁ - a₂) (b₁ - b₂) := by apply idempotent_ext <;> simp

@[simp] theorem ofIdempotent_mul (a₁ b₁ a₂ b₂ : ℂ) : ofIdempotent a₁ b₁ * ofIdempotent a₂ b₂ =
    ofIdempotent (a₁ * a₂) (b₁ * b₂) := by apply idempotent_ext <;> simp

@[simp] theorem ofIdempotent_pow (a b : ℂ) (n : ℕ) :
    ofIdempotent a b ^ n = ofIdempotent (a ^ n) (b ^ n) := by apply idempotent_ext <;> simp

@[simp] theorem conjIJ_ofIdempotent (a b : ℂ) : conjIJ (ofIdempotent a b) =
    ofIdempotent (starRingEnd ℂ a) (starRingEnd ℂ b) := by apply idempotent_ext <;> simp

@[simp] theorem ofIdempotent_same (a : ℂ) : ofIdempotent a a = ofComplexIReal a := by
  apply idempotent_ext <;> [rw [fst_ofIdempotent, fst_ofComplexIReal];
    rw [snd_ofIdempotent, snd_ofComplexIReal]]

/-- Embeds `(a, b) : ℝ × ℝ` into the hyperbolic subalgebra as `ofIdempotent a b`. -/
noncomputable def ofRealIdempotent (a b : ℝ) : Bicomplex ℝ := ofIdempotent a b

/-- Explicit definition of `Bicomplex.ofRealIdempotent`. -/
theorem ofRealIdempotent_def (a b : ℝ) : ofRealIdempotent a b = ofIdempotent a b := by rfl

@[simp] theorem fst_ofRealIdempotent (a b : ℝ) : (ofRealIdempotent a b).fst = a := by
  rw [ofRealIdempotent_def, fst_ofIdempotent]

@[simp] theorem snd_ofRealIdempotent (a b : ℝ) : (ofRealIdempotent a b).snd = b := by
  rw [ofRealIdempotent_def, snd_ofIdempotent]

@[simp] theorem re_ofRealIdempotent (a b : ℝ) : (ofRealIdempotent a b).re =
  (2 : ℝ)⁻¹ * (a + b) := by simp [ofRealIdempotent_def, ofIdempotent_def]

@[simp] theorem imI_ofRealIdempotent (a b : ℝ) : (ofRealIdempotent a b).imI = 0 := by
  simp [ofRealIdempotent_def, ofIdempotent_def]

@[simp] theorem imJ_ofRealIdempotent (a b : ℝ) : (ofRealIdempotent a b).imJ = 0 := by
  simp [ofRealIdempotent_def, ofIdempotent_def]

@[simp] theorem imIJ_ofRealIdempotent (a b : ℝ) :
    (ofRealIdempotent a b).imIJ = (2 : ℝ)⁻¹ * (a - b) := by
  simp [ofRealIdempotent_def, ofIdempotent_def]

@[simp] theorem ofRealIdempotent_zero : ofRealIdempotent 0 0 = 0 := by
  apply idempotent_ext <;> simp

@[simp] theorem ofRealIdempotent_one : ofRealIdempotent 1 1 = 1 := by
  apply idempotent_ext <;> simp

@[simp] theorem ofRealIdempotent_add (a₁ b₁ a₂ b₂ : ℝ) :
    ofRealIdempotent a₁ b₁ + ofRealIdempotent a₂ b₂ =
      ofRealIdempotent (a₁ + a₂) (b₁ + b₂) := by apply idempotent_ext <;> simp

@[simp] theorem ofRealIdempotent_neg (a b : ℝ) :
    -ofRealIdempotent a b = ofRealIdempotent (-a) (-b) := by apply idempotent_ext <;> simp

@[simp] theorem ofRealIdempotent_sub (a₁ b₁ a₂ b₂ : ℝ) :
    ofRealIdempotent a₁ b₁ - ofRealIdempotent a₂ b₂ =
      ofRealIdempotent (a₁ - a₂) (b₁ - b₂) := by apply idempotent_ext <;> simp

@[simp] theorem ofRealIdempotent_mul (a₁ b₁ a₂ b₂ : ℝ) :
    ofRealIdempotent a₁ b₁ * ofRealIdempotent a₂ b₂ =
      ofRealIdempotent (a₁ * a₂) (b₁ * b₂) := by apply idempotent_ext <;> simp

@[simp] theorem ofRealIdempotent_pow (a b : ℝ) (n : ℕ) : ofRealIdempotent a b ^ n =
    ofRealIdempotent (a ^ n) (b ^ n) := by apply idempotent_ext <;> simp

@[simp] theorem conjIJ_ofRealIdempotent (a b : ℝ) :
    conjIJ (ofRealIdempotent a b) = ofRealIdempotent a b := by apply idempotent_ext <;> simp

theorem ofRealIdempotent_same (a : ℝ) : ofRealIdempotent a a = (a : Bicomplex ℝ) := by
  apply idempotent_ext <;> simp

/-- Power equality `w ^ n = z` in `Bicomplex ℝ` reduces to coordinatewise equality in `ℂ`. -/
theorem pow_eq_iff (w z : Bicomplex ℝ) (n : ℕ) :
    w ^ n = z ↔ w.fst ^ n = z.fst ∧ w.snd ^ n = z.snd := by
  rw [idempotent_ext_iff, fst_pow, snd_pow]

/-- Every element of `Bicomplex ℝ` admits an `n`-th root for every positive integer `n`. -/
theorem exists_pow_eq (z : Bicomplex ℝ) {n : ℕ} (hn : 0 < n) : ∃ w : Bicomplex ℝ, w ^ n = z := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq z.fst hn
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq z.snd hn
  exact ⟨ofIdempotent a b, (pow_eq_iff _ z n).mpr ⟨by simpa using ha, by simpa using hb⟩⟩

/-- Unit criterion: `z : Bicomplex ℝ` is a unit iff both Peirce coordinates are nonzero. -/
theorem isUnit_iff (z : Bicomplex ℝ) : IsUnit z ↔ z.fst ≠ 0 ∧ z.snd ≠ 0 :=
  isUnit_iff_peirce_ne_zero

/-- Non-unit characterization: `z` is not a unit iff at least one Peirce coordinate vanishes. -/
theorem not_isUnit_iff (z : Bicomplex ℝ) : ¬ IsUnit z ↔ z.fst = 0 ∨ z.snd = 0 := by
  rw [isUnit_iff, not_and_or, not_ne_iff, not_ne_iff]

/-- Explicit multiplicative inverse `Ring.inverse z = ofIdempotent z.fst⁻¹ z.snd⁻¹` for units. -/
theorem ringInverse_of_isUnit {z : Bicomplex ℝ} (hz : IsUnit z) :
    Ring.inverse z = ofIdempotent z.fst⁻¹ z.snd⁻¹ := by
  obtain ⟨u, rfl⟩ := hz
  have h12 := (isUnit_iff (u : Bicomplex ℝ)).mp u.isUnit
  rw [Ring.inverse_unit]; symm; apply Units.eq_inv_of_mul_eq_one_right
  apply idempotent_ext <;> simp [h12.1, h12.2]

/-- If `z.fst = z.snd`, then `z` equals `ofComplexIReal z.fst`. -/
theorem eq_ofComplexIReal_fst_of_fst_eq_snd {z : Bicomplex ℝ} (h : z.fst = z.snd) :
    z = ofComplexIReal z.fst := by
  calc z = ofIdempotent z.fst z.snd := (ofIdempotent_fst_snd z).symm
    _ = ofIdempotent z.fst z.fst := by rw [h]
    _ = ofComplexIReal z.fst := ofIdempotent_same z.fst

/-- Range of `ofComplexIReal` in Peirce coordinates: `z.fst = z.snd`. -/
theorem mem_range_ofComplexIReal_iff (z : Bicomplex ℝ) :
    z ∈ Set.range ofComplexIReal ↔ z.fst = z.snd := by
  constructor
  · rintro ⟨c, rfl⟩; rw [fst_ofComplexIReal, snd_ofComplexIReal]
  · intro h; exact ⟨z.fst, (eq_ofComplexIReal_fst_of_fst_eq_snd h).symm⟩

/-- Range of `ofComplexIReal` in standard coordinates: `z.imJ = 0 ∧ z.imIJ = 0`. -/
theorem mem_range_ofComplexIReal_iff_imJ_imIJ (z : Bicomplex ℝ) :
    z ∈ Set.range ofComplexIReal ↔ z.imJ = 0 ∧ z.imIJ = 0 := by
  constructor
  · rintro ⟨c, rfl⟩; simp
  · rintro ⟨hJ, hIJ⟩; exact ⟨⟨z.re, z.imI⟩, by ext <;> simp [hJ, hIJ]⟩

@[continuity] theorem continuous_fst : Continuous fst :=
  _root_.continuous_fst.comp peirceComplexContinuousLinearEquiv.continuous

@[continuity] theorem continuous_snd : Continuous snd :=
  _root_.continuous_snd.comp peirceComplexContinuousLinearEquiv.continuous

@[continuity] theorem continuous_ofIdempotent : Continuous (fun p : ℂ × ℂ ↦ ofIdempotent p.1 p.2) :=
  peirceComplexContinuousLinearEquiv.symm.continuous

/-- Topological convergence in `Bicomplex ℝ` is equivalent to convergence of `fst` and `snd`. -/
theorem tendsto_nhds_iff {α : Type*} {l : Filter α} {f : α → Bicomplex ℝ} {z : Bicomplex ℝ} :
    Filter.Tendsto f l (nhds z) ↔
      Filter.Tendsto (fun a ↦ (f a).fst) l (nhds z.fst) ∧
        Filter.Tendsto (fun a ↦ (f a).snd) l (nhds z.snd) := by
  rw [peirceComplexContinuousLinearEquiv.toHomeomorph.isInducing.tendsto_nhds_iff,
    nhds_prod_eq, Filter.tendsto_prod_iff']
  rfl

/-! ### 2. Hyperbolic numbers `ℍ` and nonnegative cone `ℍ⁺` -/

/-- The `ℝ`-subalgebra `ℍ = { z : Bicomplex ℝ | z.imI = 0 ∧ z.imJ = 0 }` of hyperbolic numbers. -/
def hyperbolicNumbers : Subalgebra ℝ (Bicomplex ℝ) where
  carrier := { z | z.imI = 0 ∧ z.imJ = 0 }
  mul_mem' {a b} ha hb :=
    ⟨by simp [ha.1, ha.2, hb.1, hb.2], by simp [ha.1, ha.2, hb.1, hb.2]⟩
  one_mem' := ⟨rfl, rfl⟩
  add_mem' {a b} ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  algebraMap_mem' _ := ⟨rfl, rfl⟩

/-- Explicit carrier description of `Bicomplex.hyperbolicNumbers`. -/
theorem hyperbolicNumbers_def :
    (hyperbolicNumbers : Set (Bicomplex ℝ)) = { z | z.imI = 0 ∧ z.imJ = 0 } := by rfl

@[simp] theorem mem_hyperbolicNumbers_iff {z : Bicomplex ℝ} :
    z ∈ hyperbolicNumbers ↔ z.imI = 0 ∧ z.imJ = 0 := Iff.rfl

/-- Hyperbolic numbers are precisely real linear combinations `x + y * ij` (`x, y : ℝ`). -/
theorem mem_hyperbolicNumbers_iff_exists_real {z : Bicomplex ℝ} :
    z ∈ hyperbolicNumbers ↔ ∃ x y : ℝ, z = (x : Bicomplex ℝ) + (y : Bicomplex ℝ) * ij := by
  rw [mem_hyperbolicNumbers_iff]
  constructor
  · rintro ⟨hI, hJ⟩; exact ⟨z.re, z.imIJ, by ext <;> simp [hI, hJ]⟩
  · rintro ⟨x, y, rfl⟩; simp

/-- `z ∈ hyperbolicNumbers` iff both Peirce coordinates have zero imaginary part. -/
theorem mem_hyperbolicNumbers_iff_im_eq_zero {z : Bicomplex ℝ} :
    z ∈ hyperbolicNumbers ↔ z.fst.im = 0 ∧ z.snd.im = 0 := by
  rw [mem_hyperbolicNumbers_iff, im_fst, im_snd]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- `z ∈ hyperbolicNumbers` iff `z = ofRealIdempotent a b` for some `a, b : ℝ`. -/
theorem mem_hyperbolicNumbers_iff_exists_ofRealIdempotent {z : Bicomplex ℝ} :
    z ∈ hyperbolicNumbers ↔ ∃ a b : ℝ, z = ofRealIdempotent a b := by
  constructor
  · intro hz
    obtain ⟨h1, h2⟩ := mem_hyperbolicNumbers_iff_im_eq_zero.mp hz
    refine ⟨z.fst.re, z.snd.re, ?_⟩
    apply idempotent_ext
    · rw [fst_ofRealIdempotent]; exact Complex.ext rfl h1
    · rw [snd_ofRealIdempotent]; exact Complex.ext rfl h2
  · rintro ⟨a, b, rfl⟩
    exact ⟨imI_ofRealIdempotent a b, imJ_ofRealIdempotent a b⟩

theorem ofRealIdempotent_mem_hyperbolicNumbers (a b : ℝ) :
    ofRealIdempotent a b ∈ hyperbolicNumbers :=
  ⟨imI_ofRealIdempotent a b, imJ_ofRealIdempotent a b⟩

theorem i_notMem_hyperbolicNumbers : (i : Bicomplex ℝ) ∉ hyperbolicNumbers :=
  fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using h.1)

/-- `hyperbolicNumbers` is a proper subalgebra of `Bicomplex ℝ`. -/
theorem hyperbolicNumbers_ssubset_univ : (hyperbolicNumbers : Set (Bicomplex ℝ)) ⊂ Set.univ :=
  ⟨Set.subset_univ _, fun h ↦ i_notMem_hyperbolicNumbers (h (Set.mem_univ i))⟩

/-- Total conjugation `conjIJ` fixes every element of `hyperbolicNumbers`. -/
theorem conjIJ_eq_self_of_mem_hyperbolicNumbers {z : Bicomplex ℝ} (hz : z ∈ hyperbolicNumbers) :
    conjIJ z = z := by
  rw [mem_hyperbolicNumbers_iff] at hz; ext <;> simp [hz.1, hz.2]

/-- Canonical `ℝ`-algebra isomorphism `hyperbolicNumbers ≃ₐ[ℝ] ℝ × ℝ`. -/
noncomputable def hyperbolicAlgEquivProd : hyperbolicNumbers ≃ₐ[ℝ] ℝ × ℝ where
  toFun z := (z.1.fst.re, z.1.snd.re)
  invFun p := ⟨ofRealIdempotent p.1 p.2, ofRealIdempotent_mem_hyperbolicNumbers p.1 p.2⟩
  left_inv z := by
    ext1; obtain ⟨a, b, hab⟩ := mem_hyperbolicNumbers_iff_exists_ofRealIdempotent.mp z.2; simp [hab]
  right_inv p := by ext <;> simp
  map_mul' z w := by
    obtain ⟨hz1, hz2⟩ := mem_hyperbolicNumbers_iff_im_eq_zero.mp z.2
    obtain ⟨hw1, hw2⟩ := mem_hyperbolicNumbers_iff_im_eq_zero.mp w.2
    ext
    · rw [Prod.fst_mul, Subalgebra.coe_mul, fst_mul, Complex.mul_re, hz1, hw1, mul_zero, sub_zero]
    · rw [Prod.snd_mul, Subalgebra.coe_mul, snd_mul, Complex.mul_re, hz2, hw2, mul_zero, sub_zero]
  map_add' z w := by ext <;> simp
  commutes' r := by ext <;> simp

@[simp] theorem hyperbolicAlgEquivProd_apply (z : hyperbolicNumbers) :
    hyperbolicAlgEquivProd z = (z.1.fst.re, z.1.snd.re) := by rfl

@[simp] theorem hyperbolicAlgEquivProd_symm_apply (p : ℝ × ℝ) :
    hyperbolicAlgEquivProd.symm p =
      ⟨ofRealIdempotent p.1 p.2, ofRealIdempotent_mem_hyperbolicNumbers p.1 p.2⟩ := by rfl

/-- Canonical `ℝ`-algebra isomorphism `hyperbolicNumbers ≃ₐ[ℝ] SplitComplex ℝ`. -/
def hyperbolicAlgEquivSplitComplex : hyperbolicNumbers ≃ₐ[ℝ] SplitComplex ℝ where
  toFun z := ⟨z.1.re, z.1.imIJ⟩
  invFun w := ⟨⟨w.re, 0, 0, w.im⟩, by simp⟩
  left_inv z := by ext1; ext <;> simp [z.2.1, z.2.2]
  right_inv w := by ext <;> rfl
  map_mul' z w := by ext <;> simp [z.2.1, z.2.2, w.2.1, w.2.2]
  map_add' z w := by ext <;> simp
  commutes' r := by ext <;> simp

@[simp] theorem hyperbolicAlgEquivSplitComplex_apply (z : hyperbolicNumbers) :
    hyperbolicAlgEquivSplitComplex z = ⟨z.1.re, z.1.imIJ⟩ := by rfl

@[simp] theorem hyperbolicAlgEquivSplitComplex_symm_apply (w : SplitComplex ℝ) :
    hyperbolicAlgEquivSplitComplex.symm w = ⟨⟨w.re, 0, 0, w.im⟩, by simp⟩ := by rfl

/-- The nonnegative hyperbolic cone `ℍ⁺ = { z ∈ ℍ | 0 ≤ z.fst.re ∧ 0 ≤ z.snd.re }`. -/
def nonnegHyperbolic : Set (Bicomplex ℝ) :=
  { z | z ∈ hyperbolicNumbers ∧ 0 ≤ z.fst.re ∧ 0 ≤ z.snd.re }

/-- Explicit definition of `Bicomplex.nonnegHyperbolic`. -/
theorem nonnegHyperbolic_def :
    nonnegHyperbolic = { z | z ∈ hyperbolicNumbers ∧ 0 ≤ z.fst.re ∧ 0 ≤ z.snd.re } := by rfl

theorem mem_nonnegHyperbolic_iff {z : Bicomplex ℝ} :
    z ∈ nonnegHyperbolic ↔ z ∈ hyperbolicNumbers ∧ 0 ≤ z.fst.re ∧ 0 ≤ z.snd.re := Iff.rfl

/-- An element lies in `nonnegHyperbolic` iff it is `ofRealIdempotent a b` with `0 ≤ a, b`. -/
theorem mem_nonnegHyperbolic_iff_exists_ofRealIdempotent {z : Bicomplex ℝ} :
    z ∈ nonnegHyperbolic ↔ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ z = ofRealIdempotent a b := by
  constructor
  · rintro ⟨hz, ha, hb⟩
    obtain ⟨a, b, rfl⟩ := mem_hyperbolicNumbers_iff_exists_ofRealIdempotent.mp hz
    exact ⟨a, b, by simpa using ha, by simpa using hb, rfl⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨ofRealIdempotent_mem_hyperbolicNumbers a b, by simpa using ha, by simpa using hb⟩

theorem ofRealIdempotent_mem_nonnegHyperbolic_iff (a b : ℝ) :
    ofRealIdempotent a b ∈ nonnegHyperbolic ↔ 0 ≤ a ∧ 0 ≤ b := by
  simp [mem_nonnegHyperbolic_iff]

/-- The nonnegative hyperbolic cone `nonnegHyperbolic` is closed in `Bicomplex ℝ`. -/
theorem isClosed_nonnegHyperbolic : IsClosed nonnegHyperbolic := by
  simpa only [nonnegHyperbolic_def, mem_hyperbolicNumbers_iff, Set.ofPred_and,
    Function.comp_apply] using
    ((isClosed_eq continuous_imI continuous_const).inter
      (isClosed_eq continuous_imJ continuous_const)).inter
      ((isClosed_le continuous_const (Complex.continuous_re.comp continuous_fst)).inter
        (isClosed_le continuous_const (Complex.continuous_re.comp continuous_snd)))

theorem zero_mem_nonnegHyperbolic : (0 : Bicomplex ℝ) ∈ nonnegHyperbolic := by
  simp [mem_nonnegHyperbolic_iff]

theorem one_mem_nonnegHyperbolic : (1 : Bicomplex ℝ) ∈ nonnegHyperbolic := by
  simp [mem_nonnegHyperbolic_iff]

/-- `nonnegHyperbolic` is closed under addition. -/
theorem add_mem_nonnegHyperbolic {z w : Bicomplex ℝ}
    (hz : z ∈ nonnegHyperbolic) (hw : w ∈ nonnegHyperbolic) : z + w ∈ nonnegHyperbolic :=
  ⟨hyperbolicNumbers.add_mem hz.1 hw.1, by simpa using add_nonneg hz.2.1 hw.2.1,
    by simpa using add_nonneg hz.2.2 hw.2.2⟩

/-- `nonnegHyperbolic` is closed under multiplication. -/
theorem mul_mem_nonnegHyperbolic {z w : Bicomplex ℝ}
    (hz : z ∈ nonnegHyperbolic) (hw : w ∈ nonnegHyperbolic) : z * w ∈ nonnegHyperbolic := by
  obtain ⟨hz1, hz2⟩ := mem_hyperbolicNumbers_iff_im_eq_zero.mp hz.1
  obtain ⟨hw1, hw2⟩ := mem_hyperbolicNumbers_iff_im_eq_zero.mp hw.1
  refine ⟨hyperbolicNumbers.mul_mem hz.1 hw.1, ?_, ?_⟩
  · simp only [fst_mul, Complex.mul_re, hz1, hw1, mul_zero, sub_zero]
    exact mul_nonneg hz.2.1 hw.2.1
  · simp only [snd_mul, Complex.mul_re, hz2, hw2, mul_zero, sub_zero]
    exact mul_nonneg hz.2.2 hw.2.2

/-- Inclusion of `nonnegHyperbolic` into `hyperbolicNumbers`. -/
theorem nonnegHyperbolic_subset_hyperbolicNumbers :
    nonnegHyperbolic ⊆ (hyperbolicNumbers : Set (Bicomplex ℝ)) := fun _ hz ↦ hz.1

/-! ### 3. Hyperbolic norm, partial order, open hyperbolic balls, and hyperbolic infimum -/

/-- Hyperbolic norm `hypNorm z = ofRealIdempotent ‖z.fst‖ ‖z.snd‖` on `Bicomplex ℝ`. -/
noncomputable def hypNorm (z : Bicomplex ℝ) : Bicomplex ℝ := ofRealIdempotent ‖z.fst‖ ‖z.snd‖

/-- Explicit definition of `Bicomplex.hypNorm`. -/
theorem hypNorm_def (z : Bicomplex ℝ) : hypNorm z = ofRealIdempotent ‖z.fst‖ ‖z.snd‖ := by rfl

@[simp] theorem fst_hypNorm (z : Bicomplex ℝ) : (hypNorm z).fst = ‖z.fst‖ := by simp [hypNorm_def]

@[simp] theorem snd_hypNorm (z : Bicomplex ℝ) : (hypNorm z).snd = ‖z.snd‖ := by simp [hypNorm_def]

theorem hypNorm_mem_nonnegHyperbolic (z : Bicomplex ℝ) : hypNorm z ∈ nonnegHyperbolic := by
  rw [hypNorm_def, ofRealIdempotent_mem_nonnegHyperbolic_iff]; exact ⟨norm_nonneg _, norm_nonneg _⟩

theorem hypNorm_mem_hyperbolicNumbers (z : Bicomplex ℝ) : hypNorm z ∈ hyperbolicNumbers :=
  ofRealIdempotent_mem_hyperbolicNumbers _ _

@[simp] theorem hypNorm_mul (z w : Bicomplex ℝ) : hypNorm (z * w) = hypNorm z * hypNorm w := by
  rw [hypNorm_def, hypNorm_def, hypNorm_def, ofRealIdempotent_mul]; simp

@[simp] theorem hypNorm_zero : hypNorm 0 = 0 := by simp [hypNorm_def]

@[simp] theorem hypNorm_one : hypNorm 1 = 1 := by simp [hypNorm_def]

@[simp] theorem hypNorm_neg (z : Bicomplex ℝ) : hypNorm (-z) = hypNorm z := by simp [hypNorm_def]

@[simp] theorem hypNorm_conjIJ (z : Bicomplex ℝ) : hypNorm (conjIJ z) = hypNorm z := by
  simp [hypNorm_def]

@[simp] theorem hypNorm_eq_zero_iff (z : Bicomplex ℝ) : hypNorm z = 0 ↔ z = 0 := by
  rw [idempotent_ext_iff (hypNorm z) 0, fst_hypNorm, snd_hypNorm, fst_zero, snd_zero]
  simp [idempotent_ext_iff]

theorem hypNorm_ofComplexIReal (c : ℂ) :
    hypNorm (ofComplexIReal c) = (‖c‖ : Bicomplex ℝ) := by
  rw [hypNorm_def, fst_ofComplexIReal, snd_ofComplexIReal, ofRealIdempotent_same]

/-- Fundamental hyperbolic modulus identity `z * conjIJ z = hypNorm z ^ 2`. -/
theorem mul_conjIJ_self (z : Bicomplex ℝ) : z * conjIJ z = hypNorm z ^ 2 := by
  apply idempotent_ext <;>
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Hyperbolic partial order `z ≤_H w`: `z, w ∈ hyperbolicNumbers` and componentwise `≤`. -/
def hypLe (z w : Bicomplex ℝ) : Prop :=
  z ∈ hyperbolicNumbers ∧ w ∈ hyperbolicNumbers ∧ z.fst.re ≤ w.fst.re ∧ z.snd.re ≤ w.snd.re

/-- Strict hyperbolic order `z <_H w`: `z, w ∈ hyperbolicNumbers` and componentwise `<`. -/
def hypLt (z w : Bicomplex ℝ) : Prop :=
  z ∈ hyperbolicNumbers ∧ w ∈ hyperbolicNumbers ∧ z.fst.re < w.fst.re ∧ z.snd.re < w.snd.re

/-- Explicit definition of `Bicomplex.hypLe`. -/
theorem hypLe_def (z w : Bicomplex ℝ) :
    hypLe z w ↔ z ∈ hyperbolicNumbers ∧ w ∈ hyperbolicNumbers ∧
      z.fst.re ≤ w.fst.re ∧ z.snd.re ≤ w.snd.re := Iff.rfl

/-- Explicit definition of `Bicomplex.hypLt`. -/
theorem hypLt_def (z w : Bicomplex ℝ) :
    hypLt z w ↔ z ∈ hyperbolicNumbers ∧ w ∈ hyperbolicNumbers ∧
      z.fst.re < w.fst.re ∧ z.snd.re < w.snd.re := Iff.rfl

@[simp] theorem hypLe_ofRealIdempotent_iff (a₁ b₁ a₂ b₂ : ℝ) :
    hypLe (ofRealIdempotent a₁ b₁) (ofRealIdempotent a₂ b₂) ↔
      a₁ ≤ a₂ ∧ b₁ ≤ b₂ := by simp [hypLe_def]

@[simp] theorem hypLt_ofRealIdempotent_iff (a₁ b₁ a₂ b₂ : ℝ) :
    hypLt (ofRealIdempotent a₁ b₁) (ofRealIdempotent a₂ b₂) ↔
      a₁ < a₂ ∧ b₁ < b₂ := by simp [hypLt_def]

/-- Reflexivity of `hypLe` on `hyperbolicNumbers`. -/
theorem hypLe_refl {z : Bicomplex ℝ} (hz : z ∈ hyperbolicNumbers) : hypLe z z :=
  ⟨hz, hz, le_rfl, le_rfl⟩

/-- Transitivity of `hypLe`. -/
theorem hypLe_trans {x y z : Bicomplex ℝ} (hxy : hypLe x y) (hyz : hypLe y z) : hypLe x z :=
  ⟨hxy.1, hyz.2.1, hxy.2.2.1.trans hyz.2.2.1, hxy.2.2.2.trans hyz.2.2.2⟩

/-- Antisymmetry of `hypLe`. -/
theorem hypLe_antisymm {z w : Bicomplex ℝ} (hzw : hypLe z w) (hwz : hypLe w z) : z = w := by
  obtain ⟨hz1, hz2⟩ := mem_hyperbolicNumbers_iff_im_eq_zero.mp hzw.1
  obtain ⟨hw1, hw2⟩ := mem_hyperbolicNumbers_iff_im_eq_zero.mp hzw.2.1
  apply idempotent_ext
  · exact Complex.ext (le_antisymm hzw.2.2.1 hwz.2.2.1) (hz1.trans hw1.symm)
  · exact Complex.ext (le_antisymm hzw.2.2.2 hwz.2.2.2) (hz2.trans hw2.symm)

/-- Weakening from strict hyperbolic order `hypLt` to `hypLe`. -/
theorem hypLe_of_hypLt {z w : Bicomplex ℝ} (h : hypLt z w) : hypLe z w :=
  ⟨h.1, h.2.1, h.2.2.1.le, h.2.2.2.le⟩

@[simp] theorem zero_hypLe_iff (z : Bicomplex ℝ) :
    hypLe 0 z ↔ z ∈ nonnegHyperbolic := by simp [hypLe_def, mem_nonnegHyperbolic_iff]

/-- Hyperbolic triangle inequality `hypLe (hypNorm (z + w)) (hypNorm z + hypNorm w)`. -/
theorem hypNorm_add_hypLe (z w : Bicomplex ℝ) :
    hypLe (hypNorm (z + w)) (hypNorm z + hypNorm w) := by
  rw [hypNorm_def, hypNorm_def, hypNorm_def, ofRealIdempotent_add, hypLe_ofRealIdempotent_iff]
  exact ⟨by simpa using norm_add_le z.fst w.fst, by simpa using norm_add_le z.snd w.snd⟩

/-- Open hyperbolic ball `hypBall c R = { z : Bicomplex ℝ | hypLt (hypNorm (z - c)) R }`. -/
def hypBall (c R : Bicomplex ℝ) : Set (Bicomplex ℝ) := { z | hypLt (hypNorm (z - c)) R }

/-- Explicit definition of `Bicomplex.hypBall`. -/
theorem hypBall_def (c R : Bicomplex ℝ) :
    hypBall c R = { z | hypLt (hypNorm (z - c)) R } := by rfl

theorem mem_hypBall_iff {c R z : Bicomplex ℝ} :
    z ∈ hypBall c R ↔ R ∈ hyperbolicNumbers ∧ ‖z.fst - c.fst‖ < R.fst.re ∧
      ‖z.snd - c.snd‖ < R.snd.re := by
  change hypLt (hypNorm (z - c)) R ↔ _
  rw [hypLt_def]
  simp only [hypNorm_mem_hyperbolicNumbers, true_and, fst_hypNorm, snd_hypNorm,
    Complex.ofReal_re, fst_sub, snd_sub]

/-- The center `c` belongs to `hypBall c R` whenever `hypLt 0 R` (`0 <_H R`). -/
theorem self_mem_hypBall {c R : Bicomplex ℝ} (hR : hypLt 0 R) : c ∈ hypBall c R := by
  rw [mem_hypBall_iff]; exact ⟨hR.2.1, by simpa using hR.2.2.1, by simpa using hR.2.2.2⟩

/-- Every hyperbolic ball `hypBall c R` is open in `Bicomplex ℝ`. -/
theorem isOpen_hypBall (c R : Bicomplex ℝ) : IsOpen (hypBall c R) := by
  by_cases hR : R ∈ hyperbolicNumbers
  · rw [show hypBall c R = { z : Bicomplex ℝ | ‖z.fst - c.fst‖ < R.fst.re } ∩
        { z : Bicomplex ℝ | ‖z.snd - c.snd‖ < R.snd.re } by ext z; simp [mem_hypBall_iff, hR]]
    exact IsOpen.inter
      (isOpen_lt (continuous_fst.sub continuous_const).norm continuous_const)
      (isOpen_lt (continuous_snd.sub continuous_const).norm continuous_const)
  · rw [show hypBall c R = ∅ by ext z; simp [mem_hypBall_iff, hR]]
    exact isOpen_empty

/-- Image of `hypBall c (ofRealIdempotent r₁ r₂)` under `peirceComplexContinuousLinearEquiv`. -/
theorem peirceComplexContinuousLinearEquiv_image_hypBall (c : Bicomplex ℝ) (r₁ r₂ : ℝ) :
    peirceComplexContinuousLinearEquiv '' hypBall c (ofRealIdempotent r₁ r₂) =
      Metric.ball c.fst r₁ ×ˢ Metric.ball c.snd r₂ := by
  ext ⟨u, v⟩; rw [ContinuousLinearEquiv.image_eq_preimage_symm]
  change ofIdempotent u v ∈ hypBall c (ofRealIdempotent r₁ r₂) ↔
    u ∈ Metric.ball c.fst r₁ ∧ v ∈ Metric.ball c.snd r₂
  simp [mem_hypBall_iff, Metric.mem_ball, dist_eq_norm]

/-- Open hyperbolic balls `hypBall c (ofRealIdempotent r₁ r₂)` (`0 < r₁, r₂`) form a basis. -/
theorem nhds_hasBasis_hypBall (c : Bicomplex ℝ) :
    (nhds c).HasBasis (fun p : ℝ × ℝ ↦ 0 < p.1 ∧ 0 < p.2)
      (fun p ↦ hypBall c (ofRealIdempotent p.1 p.2)) := by
  have hprod : (nhds (c.fst, c.snd)).HasBasis (fun p : ℝ × ℝ ↦ 0 < p.1 ∧ 0 < p.2)
      (fun p ↦ Metric.ball c.fst p.1 ×ˢ Metric.ball c.snd p.2) := by
    simpa only [nhds_prod_eq] using Metric.nhds_basis_ball.prod_nhds Metric.nhds_basis_ball
  have hmap := hprod.map peirceComplexContinuousLinearEquiv.toHomeomorph.symm
  rw [Homeomorph.map_nhds_eq, show peirceComplexContinuousLinearEquiv.toHomeomorph.symm
    (c.fst, c.snd) = c from ofIdempotent_fst_snd c] at hmap
  convert hmap using 2 with p
  rw [← peirceComplexContinuousLinearEquiv_image_hypBall c p.1 p.2]
  exact (peirceComplexContinuousLinearEquiv.toEquiv.symm_image_image _).symm

/-- Hyperbolic infimum `hypInf S` of `S : Set (Bicomplex ℝ)` via componentwise `sInf`. -/
noncomputable def hypInf (S : Set (Bicomplex ℝ)) : Bicomplex ℝ :=
  ofRealIdempotent (sInf ((fun z : Bicomplex ℝ ↦ z.fst.re) '' S))
    (sInf ((fun z : Bicomplex ℝ ↦ z.snd.re) '' S))

/-- Explicit definition of `Bicomplex.hypInf`. -/
theorem hypInf_def (S : Set (Bicomplex ℝ)) : hypInf S = ofRealIdempotent
    (sInf ((fun z : Bicomplex ℝ ↦ z.fst.re) '' S))
    (sInf ((fun z : Bicomplex ℝ ↦ z.snd.re) '' S)) := by rfl

theorem hypInf_mem_hyperbolicNumbers (S : Set (Bicomplex ℝ)) :
    hypInf S ∈ hyperbolicNumbers := ofRealIdempotent_mem_hyperbolicNumbers _ _

/-- Lower-bound property of `hypInf S` on bounded-below subsets of `hyperbolicNumbers`. -/
theorem hypInf_hypLe {S : Set (Bicomplex ℝ)} (hS : S ⊆ hyperbolicNumbers)
    (hBdd₁ : BddBelow ((fun z : Bicomplex ℝ ↦ z.fst.re) '' S))
    (hBdd₂ : BddBelow ((fun z : Bicomplex ℝ ↦ z.snd.re) '' S))
    {z : Bicomplex ℝ} (hz : z ∈ S) : hypLe (hypInf S) z := by
  refine ⟨hypInf_mem_hyperbolicNumbers S, hS hz, ?_, ?_⟩
  · simpa [hypInf_def] using csInf_le hBdd₁ (Set.mem_image_of_mem _ hz)
  · simpa [hypInf_def] using csInf_le hBdd₂ (Set.mem_image_of_mem _ hz)

/-- Greatest-lower-bound property of `hypInf S` for nonempty subsets `S`. -/
theorem hypLe_hypInf {S : Set (Bicomplex ℝ)} (hne : S.Nonempty)
    {b : Bicomplex ℝ} (hb : b ∈ hyperbolicNumbers) (hS : ∀ z ∈ S, hypLe b z) :
    hypLe b (hypInf S) := by
  refine ⟨hb, hypInf_mem_hyperbolicNumbers S, ?_, ?_⟩
  · simp only [hypInf_def, fst_ofRealIdempotent, Complex.ofReal_re]
    exact le_csInf (hne.image _) (by rintro _ ⟨z, hz, rfl⟩; exact (hS z hz).2.2.1)
  · simp only [hypInf_def, snd_ofRealIdempotent, Complex.ofReal_re]
    exact le_csInf (hne.image _) (by rintro _ ⟨z, hz, rfl⟩; exact (hS z hz).2.2.2)

/-- Non-degenerate witness for `hypNorm`, `hypLt`, `hypBall`, and `hypInf`. -/
private theorem hyperbolic_and_hypBall_witness :
    hypNorm (1 + (i : Bicomplex ℝ)) = (√2 : Bicomplex ℝ) ∧
      hypNorm (2 + 3 * (ij : Bicomplex ℝ)) = ofRealIdempotent 5 1 ∧
      hypLt 0 (ofRealIdempotent (2 : ℝ) 3) ∧
      ofIdempotent (1 : ℂ) Complex.I ≠ 0 ∧
      ofIdempotent (1 : ℂ) Complex.I ∈ hypBall 0 (ofRealIdempotent (2 : ℝ) 3) ∧
      hypInf ({ofRealIdempotent 1 4, ofRealIdempotent 3 2} : Set (Bicomplex ℝ)) =
        ofRealIdempotent 1 2 := by
  have hnorm1I : ‖(1 : ℂ) + Complex.I‖ = √2 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; norm_num
  have hnorm1i : hypNorm (1 + (i : Bicomplex ℝ)) = (√2 : Bicomplex ℝ) := by
    rw [hypNorm_def, fst_add, fst_one, fst_i, snd_add, snd_one, snd_i, hnorm1I,
      ofRealIdempotent_same]
  have h23_fst : (2 + 3 * (ij : Bicomplex ℝ)).fst = (5 : ℂ) := by
    apply Complex.ext <;> simp; norm_num
  have h23_snd : (2 + 3 * (ij : Bicomplex ℝ)).snd = (-1 : ℂ) := by
    apply Complex.ext <;> simp; norm_num
  have hnorm23 : hypNorm (2 + 3 * (ij : Bicomplex ℝ)) = ofRealIdempotent 5 1 := by
    rw [hypNorm_def, h23_fst, h23_snd]; norm_num
  have hR : hypLt 0 (ofRealIdempotent (2 : ℝ) 3) := by
    rw [← ofRealIdempotent_zero, hypLt_ofRealIdempotent_iff]; norm_num
  have hne : ofIdempotent (1 : ℂ) Complex.I ≠ 0 := by
    intro h; have hfst := congrArg fst h; simp at hfst
  have hball : ofIdempotent (1 : ℂ) Complex.I ∈ hypBall 0 (ofRealIdempotent (2 : ℝ) 3) := by
    rw [mem_hypBall_iff]; exact ⟨ofRealIdempotent_mem_hyperbolicNumbers 2 3, by simp, by simp⟩
  have hinf : hypInf ({ofRealIdempotent 1 4, ofRealIdempotent 3 2} : Set (Bicomplex ℝ)) =
      ofRealIdempotent 1 2 := by
    rw [hypInf_def, Set.image_pair, Set.image_pair]
    simp only [fst_ofRealIdempotent, Complex.ofReal_re, snd_ofRealIdempotent, csInf_pair]
    norm_num
  exact ⟨hnorm1i, hnorm23, hR, hne, hball, hinf⟩

end PaperLib.Bicomplex

end
