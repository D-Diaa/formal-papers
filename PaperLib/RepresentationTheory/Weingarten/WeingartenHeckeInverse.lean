module

public import PaperLib.RepresentationTheory.Weingarten.HeckeJucysMurphy

import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Orthogonal/Symplectic Weingarten Group-Algebra Inversion and Gram Invertibility

Group-algebra inverse characterization and operator-norm Gram invertibility for the orthogonal and
symplectic Weingarten functions, continuing
`PaperLib.RepresentationTheory.Weingarten.HeckeJucysMurphy`:

- **Group-algebra inverse elements**: `Weingarten.orthoWeingartenElem` and
  `Weingarten.sympWeingartenElem`, satisfying the Hecke convolution inverse identities
  `Weingarten.orthoCosetSumElem_mul_orthoWeingartenElem` and
  `Weingarten.sympCosetSumElem_mul_sympWeingartenElem`.
- **Operator-norm invertibility**: `Weingarten.isUnit_evenJucysMurphyProd_of_lt_norm`,
  `Weingarten.isUnit_orthoPairingGramMatrix_of_lt_norm`,
  `Weingarten.orthoWeingartenComplex_eq_coeff_inv_evenJucysMurphyProd_mul`,
  `Weingarten.isUnit_sympPairingGramMatrix_of_lt_norm`,
  `Weingarten.sympWeingartenComplex_eq_coeff_inv_evenJucysMurphyProd_mul`,
  `Weingarten.isUnit_orthoPairingGramMatrix_natCast`, and
  `Weingarten.isUnit_sympPairingGramMatrix_sub_half`.

## Main declarations

- `Weingarten.orthoWeingartenElem`, `Weingarten.sympWeingartenElem`,
  `Weingarten.orthoCosetSumElem_mul_orthoWeingartenElem`,
  `Weingarten.sympCosetSumElem_mul_sympWeingartenElem`.
- `Weingarten.isUnit_evenJucysMurphyProd_of_lt_norm`,
  `Weingarten.isUnit_orthoPairingGramMatrix_of_lt_norm`,
  `Weingarten.orthoWeingartenComplex_eq_coeff_inv_evenJucysMurphyProd_mul`,
  `Weingarten.isUnit_sympPairingGramMatrix_of_lt_norm`,
  `Weingarten.sympWeingartenComplex_eq_coeff_inv_evenJucysMurphyProd_mul`,
  `Weingarten.isUnit_orthoPairingGramMatrix_natCast`,
  `Weingarten.isUnit_sympPairingGramMatrix_sub_half`.
-/

public section

namespace Weingarten

open TauCeti
open scoped Matrix BigOperators MonoidAlgebra

/-! ### 1. Group-algebra inverse characterization and norm-bound invertibility -/

private lemma two_pow_mul_factorial_ne_zero (d : ℕ) : ((2 ^ d * d.factorial : ℕ) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.pow_pos (by decide)) d.factorial_pos).ne'

private def permChar {α : Type*} [Fintype α] [DecidableEq α] (s : Bool) (g : Equiv.Perm α) : ℂ :=
  if s then ((Equiv.Perm.sign g : ℤ) : ℂ) else 1

private lemma permChar_one {α : Type*} [Fintype α] [DecidableEq α] (s : Bool) :
    permChar s (1 : Equiv.Perm α) = 1 := by cases s <;> simp [permChar]

private lemma permChar_mul {α : Type*} [Fintype α] [DecidableEq α] (s : Bool)
    (g h : Equiv.Perm α) : permChar s (g * h) = permChar s g * permChar s h := by
  cases s <;> simp [permChar, map_mul, Units.val_mul]

private lemma permChar_mul_self {α : Type*} [Fintype α] [DecidableEq α] (s : Bool)
    (g : Equiv.Perm α) : permChar s g * permChar s g = 1 := by
  cases s
  · simp [permChar]
  · simp only [permChar, ↓reduceIte]
    simpa only [Units.val_mul, Int.cast_mul, Units.val_one, Int.cast_one] using
      congrArg (fun u : ℤˣ ↦ ((u : ℤ) : ℂ)) (Int.units_mul_self (Equiv.Perm.sign g))

private lemma permChar_inv {α : Type*} [Fintype α] [DecidableEq α] (s : Bool)
    (g : Equiv.Perm α) : permChar s g⁻¹ = permChar s g := by
  cases s <;> simp [permChar, map_inv, Int.units_inv_eq_self]

private lemma coeff_sum_single {G : Type*} [Fintype G] (f : G → ℂ) (π : G) :
    (∑ g : G, f g • MonoidAlgebra.single g (1 : ℂ)).coeff π = f π := by
  classical
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single π]
  · simp
  · intro g _ hne; simp [MonoidAlgebra.smul_single, MonoidAlgebra.coeff_single, hne.symm]
  · exact fun habs ↦ absurd (Finset.mem_univ _) habs

private noncomputable def charIdempotent (d : ℕ) (s : Bool) :
    MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d))) :=
  if s then hyperoctahedralSignedIdempotent d else hyperoctahedralIdempotent d

private lemma coeff_charIdempotent (d : ℕ) (s : Bool) (π : Equiv.Perm (Fin (2 * d))) :
    (charIdempotent d s).coeff π =
      if π ∈ hyperoctahedralPairSubgroup d then
        ((2 ^ d * d.factorial : ℕ) : ℂ)⁻¹ * permChar s π
      else 0 := by
  cases s <;> simp [charIdempotent, permChar]

private lemma single_mul_charIdempotent {d : ℕ} (s : Bool) {ζ : Equiv.Perm (Fin (2 * d))}
    (hζ : ζ ∈ hyperoctahedralPairSubgroup d) :
    MonoidAlgebra.single ζ 1 * charIdempotent d s = permChar s ζ • charIdempotent d s := by
  cases s
  · simpa [charIdempotent, permChar] using single_mul_hyperoctahedralIdempotent hζ
  · simpa [charIdempotent, permChar] using single_mul_hyperoctahedralSignedIdempotent hζ

private lemma charIdempotent_mul_single {d : ℕ} (s : Bool) {ζ : Equiv.Perm (Fin (2 * d))}
    (hζ : ζ ∈ hyperoctahedralPairSubgroup d) :
    charIdempotent d s * MonoidAlgebra.single ζ 1 = permChar s ζ • charIdempotent d s := by
  cases s
  · simpa [charIdempotent, permChar] using hyperoctahedralIdempotent_mul_single hζ
  · simpa [charIdempotent, permChar] using hyperoctahedralSignedIdempotent_mul_single hζ

private lemma charIdempotent_mul_self (d : ℕ) (s : Bool) :
    charIdempotent d s * charIdempotent d s = charIdempotent d s := by
  cases s <;> simp [charIdempotent]

private noncomputable def genCosetSumElem (d : ℕ) (s : Bool) (w : ℂ) :
    MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d))) :=
  if s then sympCosetSumElem d (w / 2) else orthoCosetSumElem d w

private lemma coeff_genCosetSumElem (d : ℕ) (s : Bool) (w : ℂ) (π : Equiv.Perm (Fin (2 * d))) :
    (genCosetSumElem d s w).coeff π =
      ((2 ^ d * d.factorial : ℕ) : ℂ)⁻¹ *
        ((if s then (-1 : ℂ) else 1) ^ (d - cosetComponentCount π) *
          permChar s π * w ^ cosetComponentCount π) := by
  cases s
  · simp [genCosetSumElem, permChar]
  · simp [genCosetSumElem, permChar, show 2 * (w / 2) = w by ring]

private lemma genCosetSumElem_eq_evenJucysMurphyProd_mul (d : ℕ) (s : Bool) (w : ℂ) :
    genCosetSumElem d s w = evenJucysMurphyProd d w * charIdempotent d s := by
  cases s
  · simpa [genCosetSumElem, charIdempotent] using orthoCosetSumElem_eq_evenJucysMurphyProd_mul d w
  · simpa [genCosetSumElem, charIdempotent, show 2 * (w / 2) = w by ring] using
      sympCosetSumElem_eq_evenJucysMurphyProd_mul d (w / 2)

private noncomputable def genPairingGramMatrix (d : ℕ) (s : Bool) (w : ℂ) :
    Matrix (CanonicalPairing d) (CanonicalPairing d) ℂ :=
  if s then sympPairingGramMatrix d (w / 2) else orthoPairingGramMatrix d w

private lemma genPairingGramMatrix_apply (d : ℕ) (s : Bool) (w : ℂ)
    (σ τ : CanonicalPairing d) :
    genPairingGramMatrix d s w σ τ =
      (if s then (-1 : ℂ) else 1) ^ (d - cosetComponentCount (σ.1⁻¹ * τ.1)) *
        permChar s (σ.1⁻¹ * τ.1) * w ^ cosetComponentCount (σ.1⁻¹ * τ.1) := by
  cases s
  · simp [genPairingGramMatrix, permChar]
  · simp [genPairingGramMatrix, permChar, show 2 * (w / 2) = w by ring]

private noncomputable def genWeingartenComplex (d : ℕ) (s : Bool) (w : ℂ)
    (π : Equiv.Perm (Fin (2 * d))) : ℂ :=
  if s then sympWeingartenComplex d (w / 2) π else orthoWeingartenComplex d w π

private lemma genWeingartenComplex_inv_mul {d : ℕ} (s : Bool) (w : ℂ)
    (σ τ : CanonicalPairing d) :
    genWeingartenComplex d s w (σ.1⁻¹ * τ.1) = (genPairingGramMatrix d s w)⁻¹ σ τ := by
  cases s
  · simpa [genWeingartenComplex, genPairingGramMatrix] using
      orthoWeingartenComplex_inv_mul_eq_inv_gramMatrix w σ τ
  · simpa [genWeingartenComplex, genPairingGramMatrix] using
      sympWeingartenComplex_inv_mul_eq_inv_gramMatrix (w / 2) σ τ

private lemma genWeingartenComplex_mul_mem {d : ℕ} (s : Bool) (w : ℂ)
    {ζ₁ ζ₂ : Equiv.Perm (Fin (2 * d))}
    (hζ₁ : ζ₁ ∈ hyperoctahedralPairSubgroup d) (hζ₂ : ζ₂ ∈ hyperoctahedralPairSubgroup d)
    (π : Equiv.Perm (Fin (2 * d))) :
    genWeingartenComplex d s w (ζ₁ * π * ζ₂) =
      permChar s ζ₁ * permChar s ζ₂ * genWeingartenComplex d s w π := by
  cases s
  · simpa [genWeingartenComplex, permChar] using
      orthoWeingartenComplex_mul_mem_hyperoctahedralPairSubgroup w hζ₁ hζ₂ π
  · simpa [genWeingartenComplex, permChar] using
      sympWeingartenComplex_mul_mem_hyperoctahedralPairSubgroup (w / 2) hζ₁ hζ₂ π

private lemma monoidAlgebra_eq_sum_coeff {G : Type*} [Fintype G] (x : MonoidAlgebra ℂ G) :
    x = ∑ g : G, x.coeff g • MonoidAlgebra.single g 1 :=
  MonoidAlgebra.ext (Finsupp.ext fun π ↦ (coeff_sum_single x.coeff π).symm)

private lemma coeff_mul_eq_sum {G : Type*} [Group G] [Fintype G]
    (x y : MonoidAlgebra ℂ G) (π : G) :
    (x * y).coeff π = ∑ g : G, x.coeff g * y.coeff (g⁻¹ * π) := by
  classical
  conv_lhs => rw [monoidAlgebra_eq_sum_coeff x, monoidAlgebra_eq_sum_coeff y]
  rw [Finset.sum_mul, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Finset.mul_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single (g⁻¹ * π)]
  · simp [MonoidAlgebra.single_mul_single, MonoidAlgebra.smul_single]
  · intro h _ hne
    have hmul_ne : π ≠ g * h := fun heq ↦ hne (by rw [heq, inv_mul_cancel_left])
    simp [MonoidAlgebra.single_mul_single, MonoidAlgebra.smul_single, MonoidAlgebra.coeff_single,
      hmul_ne]
  · exact fun habs ↦ absurd (Finset.mem_univ _) habs

private lemma coeff_single_one_mul {G : Type*} [Group G] (g q : G) (Y : MonoidAlgebra ℂ G) :
    (MonoidAlgebra.single g 1 * Y).coeff (g * q) = Y.coeff q := by
  classical
  induction Y using MonoidAlgebra.induction_on with
  | of h =>
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul,
      MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single]
    simp [Finsupp.single_apply]
  | add a b iha ihb => simp [mul_add, iha, ihb]
  | smul c a iha => simp [Algebra.mul_smul_comm, iha]

private lemma coeff_mul_single_one {G : Type*} [Group G] (g q : G) (Y : MonoidAlgebra ℂ G) :
    (Y * MonoidAlgebra.single g 1).coeff (q * g) = Y.coeff q := by
  classical
  induction Y using MonoidAlgebra.induction_on with
  | of h =>
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, mul_one,
      MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single]
    simp [Finsupp.single_apply]
  | add a b iha ihb => simp [add_mul, iha, ihb]
  | smul c a iha => simp [Algebra.smul_mul_assoc, iha]

private def IsBiEquiv {d : ℕ} (s : Bool)
    (X : MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d)))) : Prop :=
  ∀ ⦃ζ₁ ζ₂ : Equiv.Perm (Fin (2 * d))⦄,
    ζ₁ ∈ hyperoctahedralPairSubgroup d → ζ₂ ∈ hyperoctahedralPairSubgroup d →
      ∀ π, X.coeff (ζ₁ * π * ζ₂) = permChar s ζ₁ * permChar s ζ₂ * X.coeff π

private lemma charIdempotent_mul_of_left_equiv {d : ℕ} (s : Bool)
    {X : MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d)))}
    (hX : ∀ ζ ∈ hyperoctahedralPairSubgroup d, ∀ π, X.coeff (ζ * π) = permChar s ζ * X.coeff π) :
    charIdempotent d s * X = X := by
  refine MonoidAlgebra.ext (Finsupp.ext fun π ↦ ?_)
  have hdef : charIdempotent d s =
      (((2 ^ d * d.factorial : ℕ) : ℂ)⁻¹) •
        ∑ ζ : hyperoctahedralPairSubgroup d, MonoidAlgebra.single ζ.1 (permChar s ζ.1) := by
    cases s
    · simp only [charIdempotent, Bool.false_eq_true, ↓reduceIte, hyperoctahedralIdempotent_def,
        permChar]
    · simp only [charIdempotent, ↓reduceIte, hyperoctahedralSignedIdempotent_def, permChar]
  rw [hdef, Algebra.smul_mul_assoc, Finset.sum_mul, MonoidAlgebra.coeff_smul,
    Finsupp.smul_apply, smul_eq_mul, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hterm (ζ : hyperoctahedralPairSubgroup d) :
      (MonoidAlgebra.single ζ.1 (permChar s ζ.1) * X).coeff π = X.coeff π := by
    rw [show MonoidAlgebra.single ζ.1 (permChar s ζ.1) =
        permChar s ζ.1 • MonoidAlgebra.single ζ.1 1 by simp [MonoidAlgebra.smul_single],
      Algebra.smul_mul_assoc, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
    conv_lhs => rw [show π = ζ.1 * (ζ.1⁻¹ * π) by simp]
    rw [coeff_single_one_mul, hX ζ.1⁻¹ (inv_mem ζ.2), permChar_inv, ← mul_assoc, permChar_mul_self,
      one_mul]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, card_hyperoctahedralPairSubgroup,
    nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (two_pow_mul_factorial_ne_zero d), one_mul]

private lemma mul_charIdempotent_of_right_equiv {d : ℕ} (s : Bool)
    {X : MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d)))}
    (hX : ∀ ζ ∈ hyperoctahedralPairSubgroup d, ∀ π, X.coeff (π * ζ) = permChar s ζ * X.coeff π) :
    X * charIdempotent d s = X := by
  refine MonoidAlgebra.ext (Finsupp.ext fun π ↦ ?_)
  have hdef : charIdempotent d s =
      (((2 ^ d * d.factorial : ℕ) : ℂ)⁻¹) •
        ∑ ζ : hyperoctahedralPairSubgroup d, MonoidAlgebra.single ζ.1 (permChar s ζ.1) := by
    cases s
    · simp only [charIdempotent, Bool.false_eq_true, ↓reduceIte, hyperoctahedralIdempotent_def,
        permChar]
    · simp only [charIdempotent, ↓reduceIte, hyperoctahedralSignedIdempotent_def, permChar]
  rw [hdef, Algebra.mul_smul_comm, Finset.mul_sum, MonoidAlgebra.coeff_smul,
    Finsupp.smul_apply, smul_eq_mul, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hterm (ζ : hyperoctahedralPairSubgroup d) :
      (X * MonoidAlgebra.single ζ.1 (permChar s ζ.1)).coeff π = X.coeff π := by
    rw [show MonoidAlgebra.single ζ.1 (permChar s ζ.1) =
        permChar s ζ.1 • MonoidAlgebra.single ζ.1 1 by simp [MonoidAlgebra.smul_single],
      Algebra.mul_smul_comm, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
    conv_lhs => rw [show π = (π * ζ.1⁻¹) * ζ.1 by simp]
    rw [coeff_mul_single_one, hX ζ.1⁻¹ (inv_mem ζ.2), permChar_inv, ← mul_assoc, permChar_mul_self,
      one_mul]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, card_hyperoctahedralPairSubgroup,
    nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (two_pow_mul_factorial_ne_zero d), one_mul]

private lemma isBiEquiv_of_mul_charIdempotent {d : ℕ} (s : Bool)
    {X : MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d)))}
    (hL : charIdempotent d s * X = X) (hR : X * charIdempotent d s = X) :
    IsBiEquiv s X := by
  intro ζ₁ ζ₂ hζ₁ hζ₂ π
  have h1 : MonoidAlgebra.single ζ₁⁻¹ 1 * X = permChar s ζ₁ • X := by
    rw [← hL, ← mul_assoc, single_mul_charIdempotent s (inv_mem hζ₁), permChar_inv,
      Algebra.smul_mul_assoc]
  have hc1 := congrArg (fun a : MonoidAlgebra ℂ _ ↦ a.coeff (ζ₁⁻¹ * (ζ₁ * π * ζ₂))) h1
  rw [coeff_single_one_mul, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at hc1
  simp only [mul_assoc, inv_mul_cancel_left] at hc1
  have h2 : X * MonoidAlgebra.single ζ₂⁻¹ 1 = permChar s ζ₂ • X := by
    rw [← hR, mul_assoc, charIdempotent_mul_single s (inv_mem hζ₂), permChar_inv,
      Algebra.mul_smul_comm]
  have hc2 := congrArg (fun a : MonoidAlgebra ℂ _ ↦ a.coeff ((π * ζ₂) * ζ₂⁻¹)) h2
  rw [coeff_mul_single_one, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at hc2
  simp only [mul_assoc, mul_inv_cancel, mul_one] at hc2
  rw [mul_assoc, hc1, hc2, ← mul_assoc]

/-- Group-algebra orthogonal Weingarten element
$\sum_{\pi \in \mathfrak{S}_{2d}} \mathrm{Wg}^{\mathrm{O}}(\pi; z) \pi$. -/
noncomputable def orthoWeingartenElem (d : ℕ) (z : ℂ) :
    MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d))) :=
  ∑ π : Equiv.Perm (Fin (2 * d)), orthoWeingartenComplex d z π • MonoidAlgebra.single π 1

/-- Definitional formula for `Weingarten.orthoWeingartenElem`. -/
theorem orthoWeingartenElem_def (d : ℕ) (z : ℂ) :
    orthoWeingartenElem d z =
      ∑ π : Equiv.Perm (Fin (2 * d)),
        orthoWeingartenComplex d z π • MonoidAlgebra.single π 1 := by rfl

/-- Coefficient of `π` in `Weingarten.orthoWeingartenElem d z`. -/
@[simp]
theorem coeff_orthoWeingartenElem (d : ℕ) (z : ℂ) (π : Equiv.Perm (Fin (2 * d))) :
    (orthoWeingartenElem d z).coeff π = orthoWeingartenComplex d z π :=
  coeff_sum_single _ π

/-- Group-algebra symplectic Weingarten element
$\sum_{\pi \in \mathfrak{S}_{2d}} \mathrm{Wg}^{\mathrm{Sp}}(\pi; z) \pi$. -/
noncomputable def sympWeingartenElem (d : ℕ) (z : ℂ) :
    MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d))) :=
  ∑ π : Equiv.Perm (Fin (2 * d)), sympWeingartenComplex d z π • MonoidAlgebra.single π 1

/-- Definitional formula for `Weingarten.sympWeingartenElem`. -/
theorem sympWeingartenElem_def (d : ℕ) (z : ℂ) :
    sympWeingartenElem d z =
      ∑ π : Equiv.Perm (Fin (2 * d)),
        sympWeingartenComplex d z π • MonoidAlgebra.single π 1 := by rfl

/-- Coefficient of `π` in `Weingarten.sympWeingartenElem d z`. -/
@[simp]
theorem coeff_sympWeingartenElem (d : ℕ) (z : ℂ) (π : Equiv.Perm (Fin (2 * d))) :
    (sympWeingartenElem d z).coeff π = sympWeingartenComplex d z π :=
  coeff_sum_single _ π

/-- Left absorption of `Weingarten.hyperoctahedralIdempotent` by
`Weingarten.orthoWeingartenElem`. -/
theorem hyperoctahedralIdempotent_mul_orthoWeingartenElem (d : ℕ) (z : ℂ) :
    hyperoctahedralIdempotent d * orthoWeingartenElem d z = orthoWeingartenElem d z :=
  charIdempotent_mul_of_left_equiv false fun ζ hζ π ↦ by
    simpa [permChar] using orthoWeingartenComplex_mul_mem_hyperoctahedralPairSubgroup z
      hζ (one_mem _) π

/-- Right absorption of `Weingarten.hyperoctahedralIdempotent` by
`Weingarten.orthoWeingartenElem`. -/
theorem orthoWeingartenElem_mul_hyperoctahedralIdempotent (d : ℕ) (z : ℂ) :
    orthoWeingartenElem d z * hyperoctahedralIdempotent d = orthoWeingartenElem d z :=
  mul_charIdempotent_of_right_equiv false fun ζ hζ π ↦ by
    simpa [permChar] using orthoWeingartenComplex_mul_mem_hyperoctahedralPairSubgroup z
      (one_mem _) hζ π

/-- Left absorption of `Weingarten.hyperoctahedralSignedIdempotent` by
`Weingarten.sympWeingartenElem`. -/
theorem hyperoctahedralSignedIdempotent_mul_sympWeingartenElem (d : ℕ) (z : ℂ) :
    hyperoctahedralSignedIdempotent d * sympWeingartenElem d z = sympWeingartenElem d z :=
  charIdempotent_mul_of_left_equiv true fun ζ hζ π ↦ by
    simpa [permChar] using sympWeingartenComplex_mul_mem_hyperoctahedralPairSubgroup z
      hζ (one_mem _) π

/-- Right absorption of `Weingarten.hyperoctahedralSignedIdempotent` by
`Weingarten.sympWeingartenElem`. -/
theorem sympWeingartenElem_mul_hyperoctahedralSignedIdempotent (d : ℕ) (z : ℂ) :
    sympWeingartenElem d z * hyperoctahedralSignedIdempotent d = sympWeingartenElem d z :=
  mul_charIdempotent_of_right_equiv true fun ζ hζ π ↦ by
    simpa [permChar] using sympWeingartenComplex_mul_mem_hyperoctahedralPairSubgroup z
      (one_mem _) hζ π

private noncomputable def leftCosetDecompEquiv (d : ℕ) :
    CanonicalPairing d × hyperoctahedralPairSubgroup d ≃ Equiv.Perm (Fin (2 * d)) where
  toFun p := p.1.1 * p.2.1
  invFun π := (canonicalPairingOfPerm π,
    ⟨(canonicalPairingOfPerm π).1⁻¹ * π, canonicalPairingOfPerm_spec π⟩)
  left_inv := fun ⟨σ, ζ⟩ ↦ by
    have hσ : canonicalPairingOfPerm (σ.1 * ζ.1) = σ := by
      rw [canonicalPairingOfPerm_mul_mem_right σ.1 ζ.2, canonicalPairingOfPerm_eq_self]
    refine Prod.ext hσ (Subtype.ext ?_); dsimp only; rw [hσ, inv_mul_cancel_left]
  right_inv π := by dsimp only; exact mul_inv_cancel_left _ _

private noncomputable def heckeMatrix (d : ℕ)
    (X : MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d)))) :
    Matrix (CanonicalPairing d) (CanonicalPairing d) ℂ :=
  Matrix.of fun σ τ ↦ ((2 ^ d * d.factorial : ℕ) : ℂ) * X.coeff (σ.1⁻¹ * τ.1)

private lemma eq_of_isBiEquiv_of_heckeMatrix_eq {d : ℕ} (s : Bool)
    {X Y : MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d)))}
    (hX : IsBiEquiv s X) (hY : IsBiEquiv s Y) (hm : heckeMatrix d X = heckeMatrix d Y) :
    X = Y := by
  refine MonoidAlgebra.ext (Finsupp.ext fun π ↦ ?_)
  set σ := canonicalPairingOfPerm π
  have hπ : π = 1 * ((1 : Equiv.Perm (Fin (2 * d)))⁻¹ * σ.1) * (σ.1⁻¹ * π) := by simp
  have hent := mul_left_cancel₀ (two_pow_mul_factorial_ne_zero d)
    (congrFun (congrFun hm ⟨1, isCanonicalPairing_one d⟩) σ)
  rw [hπ, hX (one_mem _) (canonicalPairingOfPerm_spec π),
    hY (one_mem _) (canonicalPairingOfPerm_spec π)]
  congr 1

private lemma isBiEquiv_mul {d : ℕ} (s : Bool)
    {X Y : MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d)))}
    (hX : IsBiEquiv s X) (hY : IsBiEquiv s Y) : IsBiEquiv s (X * Y) := by
  intro ζ₁ ζ₂ hζ₁ hζ₂ π
  rw [coeff_mul_eq_sum, coeff_mul_eq_sum, ← Equiv.sum_comp (Equiv.mulLeft ζ₁), Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  have h1 : (Equiv.mulLeft ζ₁) h = ζ₁ * h * 1 := by simp
  have h2 : (ζ₁ * h * 1)⁻¹ * (ζ₁ * π * ζ₂) = 1 * (h⁻¹ * π) * ζ₂ := by simp [mul_assoc]
  rw [h1, h2]
  rw [hX hζ₁ (one_mem _) h, hY (one_mem _) hζ₂ (h⁻¹ * π), permChar_one]; ring

private lemma heckeMatrix_mul {d : ℕ} (s : Bool)
    {X Y : MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d)))}
    (hX : IsBiEquiv s X) (hY : IsBiEquiv s Y) :
    heckeMatrix d (X * Y) = heckeMatrix d X * heckeMatrix d Y := by
  ext σ τ
  simp only [heckeMatrix, Matrix.of_apply, Matrix.mul_apply]
  let e := (leftCosetDecompEquiv d).trans (Equiv.mulLeft σ.1⁻¹)
  rw [coeff_mul_eq_sum, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hinner (ρ : CanonicalPairing d) (η : hyperoctahedralPairSubgroup d) :
      X.coeff (e (ρ, η)) * Y.coeff ((e (ρ, η))⁻¹ * (σ.1⁻¹ * τ.1)) =
        X.coeff (σ.1⁻¹ * ρ.1) * Y.coeff (ρ.1⁻¹ * τ.1) := by
    have h1 : e (ρ, η) = 1 * (σ.1⁻¹ * ρ.1) * η.1 := by
      simp [e, leftCosetDecompEquiv, mul_assoc]
    have h2 : (1 * (σ.1⁻¹ * ρ.1) * η.1)⁻¹ * (σ.1⁻¹ * τ.1) = η.1⁻¹ * (ρ.1⁻¹ * τ.1) * 1 := by
      simp [mul_assoc]
    rw [h1, h2]
    rw [hX (one_mem _) η.2 (σ.1⁻¹ * ρ.1), hY (inv_mem η.2) (one_mem _) (ρ.1⁻¹ * τ.1),
      permChar_one, permChar_inv]
    linear_combination (X.coeff (σ.1⁻¹ * ρ.1) * Y.coeff (ρ.1⁻¹ * τ.1)) * permChar_mul_self s η.1
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, card_hyperoctahedralPairSubgroup,
    nsmul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ρ _ ↦ by ring

private lemma isBiEquiv_charIdempotent (d : ℕ) (s : Bool) : IsBiEquiv s (charIdempotent d s) :=
  isBiEquiv_of_mul_charIdempotent s (charIdempotent_mul_self d s) (charIdempotent_mul_self d s)

private lemma heckeMatrix_charIdempotent (d : ℕ) (s : Bool) :
    heckeMatrix d (charIdempotent d s) = 1 := by
  ext σ τ
  simp only [heckeMatrix, Matrix.of_apply, coeff_charIdempotent, Matrix.one_apply]
  by_cases hστ : σ = τ
  · subst hστ
    rw [inv_mul_cancel, ite_eq_left_iff.mpr fun h ↦ absurd (one_mem _) h, permChar_one, mul_one,
      mul_inv_cancel₀ (two_pow_mul_factorial_ne_zero d), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · have hnot : σ.1⁻¹ * τ.1 ∉ hyperoctahedralPairSubgroup d := fun hm ↦
      hστ (canonicalPairing_eq_of_mem_leftCoset (by simpa using inv_mem hm))
    simp [hστ, hnot]

private lemma isBiEquiv_genCosetSumElem (d : ℕ) (s : Bool) (w : ℂ) :
    IsBiEquiv s (genCosetSumElem d s w) := by
  intro ζ₁ ζ₂ hζ₁ hζ₂ π
  rw [coeff_genCosetSumElem, coeff_genCosetSumElem,
    cosetComponentCount_mul_mem_hyperoctahedralPairSubgroup hζ₁ hζ₂, permChar_mul, permChar_mul]
  ring

private lemma heckeMatrix_genCosetSumElem (d : ℕ) (s : Bool) (w : ℂ) :
    heckeMatrix d (genCosetSumElem d s w) = genPairingGramMatrix d s w := by
  ext σ τ
  simp only [heckeMatrix, Matrix.of_apply, coeff_genCosetSumElem, genPairingGramMatrix_apply]
  rw [← mul_assoc, mul_inv_cancel₀ (two_pow_mul_factorial_ne_zero d), one_mul]

private noncomputable def genWeingartenElem (d : ℕ) (s : Bool) (w : ℂ) :
    MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d))) :=
  ∑ π : Equiv.Perm (Fin (2 * d)), genWeingartenComplex d s w π • MonoidAlgebra.single π 1

private lemma isBiEquiv_genWeingartenElem (d : ℕ) (s : Bool) (w : ℂ) :
    IsBiEquiv s (genWeingartenElem d s w) := by
  intro ζ₁ ζ₂ hζ₁ hζ₂ π
  rw [genWeingartenElem, coeff_sum_single, coeff_sum_single]
  exact genWeingartenComplex_mul_mem s w hζ₁ hζ₂ π

private lemma genCosetSumElem_mul_genWeingartenElem {d : ℕ} (s : Bool) {w : ℂ}
    (hG : IsUnit (genPairingGramMatrix d s w)) :
    genCosetSumElem d s w * genWeingartenElem d s w =
      ((2 ^ d * d.factorial : ℕ) : ℂ) • charIdempotent d s := by
  have hscaled : genCosetSumElem d s w *
      (((2 ^ d * d.factorial : ℕ) : ℂ)⁻¹ • genWeingartenElem d s w) = charIdempotent d s := by
    refine eq_of_isBiEquiv_of_heckeMatrix_eq s
      (isBiEquiv_mul s (isBiEquiv_genCosetSumElem d s w) fun ζ₁ ζ₂ h₁ h₂ π ↦ by
        simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
        rw [isBiEquiv_genWeingartenElem d s w h₁ h₂]; ring)
      (isBiEquiv_charIdempotent d s) ?_
    rw [heckeMatrix_mul s (isBiEquiv_genCosetSumElem d s w) (fun ζ₁ ζ₂ h₁ h₂ π ↦ by
      simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
      rw [isBiEquiv_genWeingartenElem d s w h₁ h₂]; ring),
      heckeMatrix_genCosetSumElem, heckeMatrix_charIdempotent]
    have hW : heckeMatrix d (((2 ^ d * d.factorial : ℕ) : ℂ)⁻¹ • genWeingartenElem d s w) =
        (genPairingGramMatrix d s w)⁻¹ := by
      ext σ τ
      simp only [heckeMatrix, Matrix.of_apply, MonoidAlgebra.coeff_smul, Finsupp.smul_apply,
        smul_eq_mul, genWeingartenElem, coeff_sum_single, genWeingartenComplex_inv_mul]
      rw [← mul_assoc, mul_inv_cancel₀ (two_pow_mul_factorial_ne_zero d), one_mul]
    rw [hW, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hG)]
  rw [← hscaled, Algebra.mul_smul_comm, smul_smul,
    mul_inv_cancel₀ (two_pow_mul_factorial_ne_zero d), one_smul]

/-- When `orthoPairingGramMatrix d z` is invertible, multiplying `orthoCosetSumElem d z` by
`orthoWeingartenElem d z` yields `(2^d d!) • hyperoctahedralIdempotent d`. -/
theorem orthoCosetSumElem_mul_orthoWeingartenElem {d : ℕ} {z : ℂ}
    (hG : IsUnit (orthoPairingGramMatrix d z)) :
    orthoCosetSumElem d z * orthoWeingartenElem d z =
      ((2 ^ d * d.factorial : ℕ) : ℂ) • hyperoctahedralIdempotent d := by
  have hw : orthoWeingartenElem d z = genWeingartenElem d false z := by
    simp [orthoWeingartenElem_def, genWeingartenElem, genWeingartenComplex]
  change genCosetSumElem d false z * orthoWeingartenElem d z =
    ((2 ^ d * d.factorial : ℕ) : ℂ) • charIdempotent d false
  rw [hw]
  exact genCosetSumElem_mul_genWeingartenElem false hG

/-- When `sympPairingGramMatrix d z` is invertible, multiplying `sympCosetSumElem d z` by
`sympWeingartenElem d z` yields `(2^d d!) • hyperoctahedralSignedIdempotent d`. -/
theorem sympCosetSumElem_mul_sympWeingartenElem {d : ℕ} {z : ℂ}
    (hG : IsUnit (sympPairingGramMatrix d z)) :
    sympCosetSumElem d z * sympWeingartenElem d z =
      ((2 ^ d * d.factorial : ℕ) : ℂ) • hyperoctahedralSignedIdempotent d := by
  have hw : sympWeingartenElem d z = genWeingartenElem d true (2 * z) := by
    simp [sympWeingartenElem_def, genWeingartenElem, genWeingartenComplex]
  have hc : sympCosetSumElem d z = genCosetSumElem d true (2 * z) := by
    simp [genCosetSumElem]
  have hm : hyperoctahedralSignedIdempotent d = charIdempotent d true := rfl
  have hg : IsUnit (genPairingGramMatrix d true (2 * z)) := by
    simpa [genPairingGramMatrix] using hG
  rw [hc, hw, hm]
  exact genCosetSumElem_mul_genWeingartenElem true hg

private noncomputable def leftRegCLM {G : Type*} [Group G] [Fintype G] (g : G) :
    (G → ℂ) →L[ℂ] (G → ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun v π ↦ v (g⁻¹ * π)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun v ↦ by
      rw [one_mul]
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun π ↦ norm_le_pi_norm v (g⁻¹ * π))

private lemma norm_leftRegCLM_le {G : Type*} [Group G] [Fintype G] (g : G) :
    ‖leftRegCLM g‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private noncomputable def leftRegMonoidHom (G : Type*) [Group G] [Fintype G] :
    G →* ((G → ℂ) →L[ℂ] (G → ℂ)) where
  toFun := leftRegCLM
  map_one' := by ext v π; simp [leftRegCLM]
  map_mul' g₁ g₂ := by ext v π; simp [leftRegCLM, mul_assoc]

private noncomputable def leftRegAlgHom (G : Type*) [Group G] [Fintype G] :
    MonoidAlgebra ℂ G →ₐ[ℂ] ((G → ℂ) →L[ℂ] (G → ℂ)) :=
  MonoidAlgebra.lift ℂ _ _ (leftRegMonoidHom G)

private lemma leftRegAlgHom_single {G : Type*} [Group G] [Fintype G] (g : G) (c : ℂ) :
    leftRegAlgHom G (MonoidAlgebra.single g c) = c • leftRegCLM g :=
  MonoidAlgebra.lift_single (leftRegMonoidHom G) g c

private noncomputable def evalCoeffCLM {G : Type*} [Group G] [Fintype G] (π : G) :
    ((G → ℂ) →L[ℂ] (G → ℂ)) →L[ℂ] ℂ := by
  classical
  exact (ContinuousLinearMap.proj π).comp
    (ContinuousLinearMap.apply ℂ (G → ℂ) (Pi.single (1 : G) (1 : ℂ) : G → ℂ))

private lemma evalCoeffCLM_leftRegAlgHom {G : Type*} [Group G] [Fintype G]
    (x : MonoidAlgebra ℂ G) (π : G) :
    evalCoeffCLM π (leftRegAlgHom G x) = x.coeff π := by
  classical
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    rw [MonoidAlgebra.of_apply, leftRegAlgHom_single, one_smul]
    change (Pi.single (1 : G) (1 : ℂ) : G → ℂ) (g⁻¹ * π) =
      (MonoidAlgebra.single g (1 : ℂ)).coeff π
    by_cases h : g = π
    · subst h; simp
    · have h1 : g⁻¹ * π ≠ 1 := fun heq ↦ h (inv_mul_eq_one.mp heq)
      simp [Pi.single_eq_of_ne h1, MonoidAlgebra.coeff_single, h]
  | add a b iha ihb => simp [map_add, iha, ihb]
  | smul c a iha => simp [map_smul, iha]

private lemma isUnit_of_isUnit_leftRegAlgHom {G : Type*} [Group G] [Fintype G]
    {x : MonoidAlgebra ℂ G} (hu : IsUnit (leftRegAlgHom G x)) : IsUnit x := by
  let L : MonoidAlgebra ℂ G →ₗ[ℂ] MonoidAlgebra ℂ G := LinearMap.mulLeft ℂ x
  have hinj : Function.Injective L := fun a b hab ↦ by
    have hmap : leftRegAlgHom G x * leftRegAlgHom G a = leftRegAlgHom G x * leftRegAlgHom G b := by
      rw [← map_mul, ← map_mul]; exact congrArg (leftRegAlgHom G) hab
    have heq := hu.mul_left_cancel hmap
    exact MonoidAlgebra.ext (Finsupp.ext fun π ↦ by
      rw [← evalCoeffCLM_leftRegAlgHom, ← evalCoeffCLM_leftRegAlgHom, heq])
  obtain ⟨y, hy⟩ := LinearMap.injective_iff_surjective.mp hinj 1
  change x * y = 1 at hy
  exact ⟨⟨x, y, hy, hinj (by change x * (y * x) = x * 1; rw [← mul_assoc, hy, one_mul, mul_one])⟩,
    rfl⟩

private lemma norm_leftRegAlgHom_jucysMurphy_two_mul_le {d : ℕ} (r : Fin d) :
    ‖leftRegAlgHom (Equiv.Perm (Fin (2 * d)))
        (Equiv.Perm.jucysMurphy ℂ ⟨2 * r.1, by omega⟩)‖ ≤
      ((2 * d - 2 : ℕ) : ℝ) := by
  rw [Equiv.Perm.jucysMurphy_def, map_sum]
  have hterm (x : Fin (2 * d)) :
      ‖leftRegAlgHom (Equiv.Perm (Fin (2 * d)))
          (MonoidAlgebra.single (Equiv.swap x ⟨2 * r.1, by omega⟩) 1)‖ ≤ 1 := by
    rw [leftRegAlgHom_single, one_smul]
    exact norm_leftRegCLM_le (Equiv.swap x ⟨2 * r.1, by omega⟩)
  have hcard : (Finset.univ.filter fun x : Fin (2 * d) ↦ x < ⟨2 * r.1, by omega⟩).card =
      2 * r.1 := by
    rw [show (Finset.univ.filter fun x : Fin (2 * d) ↦ x < ⟨2 * r.1, by omega⟩) =
      Finset.Iio ⟨2 * r.1, by omega⟩ by ext x; simp, Fin.card_Iio]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun x _ ↦ hterm x).trans ?_
  rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
  exact_mod_cast (by have := r.2; omega : 2 * r.1 ≤ 2 * d - 2)

private lemma list_prod_isUnit {M : Type*} [Monoid M] :
    ∀ {L : List M}, (∀ a ∈ L, IsUnit a) → IsUnit L.prod
  | [], _ => isUnit_one
  | a :: _, h => (h a List.mem_cons_self).mul
      (list_prod_isUnit fun b hb ↦ h b (List.mem_cons_of_mem _ hb))

private lemma norm_leftRegAlgHom_inv_smul_jucysMurphy_lt_one {d : ℕ} {w : ℂ}
    (hw : ((2 * d - 2 : ℕ) : ℝ) < ‖w‖) (r : Fin d) :
    ‖leftRegAlgHom (Equiv.Perm (Fin (2 * d)))
        ((-w⁻¹) • Equiv.Perm.jucysMurphy ℂ ⟨2 * r.1, by omega⟩)‖ < 1 := by
  have hw_pos : 0 < ‖w‖ := lt_of_le_of_lt (Nat.cast_nonneg _) hw
  rw [map_smul, norm_smul, norm_neg, norm_inv]
  calc
    ‖w‖⁻¹ * ‖leftRegAlgHom _ (Equiv.Perm.jucysMurphy ℂ ⟨2 * r.1, by omega⟩)‖
      ≤ ‖w‖⁻¹ * ((2 * d - 2 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (norm_leftRegAlgHom_jucysMurphy_two_mul_le r)
          (inv_nonneg.mpr hw_pos.le)
    _ < ‖w‖⁻¹ * ‖w‖ := mul_lt_mul_of_pos_left hw (inv_pos.mpr hw_pos)
    _ = 1 := inv_mul_cancel₀ hw_pos.ne'

/-- `Weingarten.evenJucysMurphyProd d w` is a unit in
`MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d)))` whenever $d = 0$ or $2d - 2 < \|w\|$. -/
theorem isUnit_evenJucysMurphyProd_of_lt_norm {d : ℕ} {w : ℂ}
    (hw : d = 0 ∨ ((2 * d - 2 : ℕ) : ℝ) < ‖w‖) :
    IsUnit (evenJucysMurphyProd d w) := by
  rcases hw with rfl | hw
  · rw [evenJucysMurphyProd_zero]; exact isUnit_one
  · have hw_ne : w ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (Nat.cast_nonneg _) hw)
    rw [evenJucysMurphyProd_def]
    refine list_prod_isUnit fun a ha ↦ ?_
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp ha
    have hfac : w • (1 : MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d)))) +
        Equiv.Perm.jucysMurphy ℂ ⟨2 * r.1, by omega⟩ =
        (w • 1) * (1 - (-w⁻¹) • Equiv.Perm.jucysMurphy ℂ ⟨2 * r.1, by omega⟩) := by
      simp [smul_smul, mul_inv_cancel₀ hw_ne]
    rw [hfac, ← Algebra.algebraMap_eq_smul_one]
    refine ((Ne.isUnit hw_ne).map (algebraMap ℂ _)).mul (isUnit_of_isUnit_leftRegAlgHom ?_)
    rw [map_sub, map_one]
    exact isUnit_one_sub_of_norm_lt_one (norm_leftRegAlgHom_inv_smul_jucysMurphy_lt_one hw r)

private lemma genPairingGramMatrix_isUnit_and_weingarten_eq {d : ℕ} (s : Bool) {w : ℂ}
    (hw : d = 0 ∨ ((2 * d - 2 : ℕ) : ℝ) < ‖w‖) :
    IsUnit (genPairingGramMatrix d s w) ∧
      ∀ π : Equiv.Perm (Fin (2 * d)), genWeingartenComplex d s w π =
        ((2 ^ d * d.factorial : ℕ) : ℂ) *
          (Ring.inverse (evenJucysMurphyProd d w) * charIdempotent d s).coeff π := by
  obtain ⟨u₀, hu₀⟩ := isUnit_evenJucysMurphyProd_of_lt_norm hw
  set M := charIdempotent d s
  set C := genCosetSumElem d s w
  have hM_idem : M * M = M := charIdempotent_mul_self d s
  have hC_eq : C = (u₀ : MonoidAlgebra ℂ _) * M :=
    (genCosetSumElem_eq_evenJucysMurphyProd_mul d s w).trans (by rw [← hu₀])
  have hMC : M * C = C := charIdempotent_mul_of_left_equiv s fun ζ hζ π ↦ by
    simpa [permChar_one] using isBiEquiv_genCosetSumElem d s w hζ (one_mem _) π
  let V : Submodule ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d)))) :=
    { carrier := {y | M * y = y}
      add_mem' := fun {a b} ha hb ↦ by change M * (a + b) = a + b; rw [mul_add, ha, hb]
      zero_mem' := by change M * 0 = 0; rw [mul_zero]
      smul_mem' := fun c {a} ha ↦ by change M * (c • a) = c • a; rw [Algebra.mul_smul_comm, ha] }
  let T : V →ₗ[ℂ] V :=
    { toFun := fun y ↦ ⟨C * y.1, by change M * (C * y.1) = C * y.1; rw [← mul_assoc, hMC]⟩
      map_add' := fun a b ↦ Subtype.ext (mul_add C a.1 b.1)
      map_smul' := fun c a ↦ Subtype.ext (Algebra.mul_smul_comm c C a.1) }
  have hT_inj : Function.Injective T := fun a b hab ↦ by
    have hval : C * a.1 = C * b.1 := congrArg Subtype.val hab
    rw [hC_eq, mul_assoc, a.2, mul_assoc, b.2] at hval
    exact Subtype.ext (u₀.mul_right_inj.mp hval)
  obtain ⟨y₀, hy₀⟩ := LinearMap.injective_iff_surjective.mp hT_inj ⟨M, hM_idem⟩
  have hy₀_eq : (u₀ : MonoidAlgebra ℂ _) * y₀.1 = M := by
    have h1 : C * y₀.1 = M := congrArg Subtype.val hy₀; rwa [hC_eq, mul_assoc, y₀.2] at h1
  set X := Ring.inverse (evenJucysMurphyProd d w) * M
  have hX_eq : X = ↑u₀⁻¹ * M := by dsimp only [X]; rw [← hu₀, Ring.inverse_unit]
  have hy₀_X : y₀.1 = X := by rw [hX_eq, ← hy₀_eq, ← mul_assoc, Units.inv_mul, one_mul]
  have hMX : M * X = X := hy₀_X ▸ y₀.2
  have hXM : X * M = X := by dsimp only [X]; rw [mul_assoc, hM_idem]
  have hX_bi : IsBiEquiv s X := isBiEquiv_of_mul_charIdempotent s hMX hXM
  have hCX : C * X = M := by rw [hC_eq, mul_assoc, hMX, hX_eq, ← mul_assoc, Units.mul_inv, one_mul]
  have hmat : genPairingGramMatrix d s w * heckeMatrix d X = 1 := by
    rw [← heckeMatrix_genCosetSumElem, ← heckeMatrix_mul s (isBiEquiv_genCosetSumElem d s w) hX_bi,
      hCX, heckeMatrix_charIdempotent]
  have hunit : IsUnit (genPairingGramMatrix d s w) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.of_mul_eq_one (heckeMatrix d X).det
      (by rw [← Matrix.det_mul, hmat, Matrix.det_one]))
  have hinv_eq : (genPairingGramMatrix d s w)⁻¹ = heckeMatrix d X := Matrix.inv_eq_right_inv hmat
  have hW_eq : genWeingartenElem d s w = ((2 ^ d * d.factorial : ℕ) : ℂ) • X := by
    refine eq_of_isBiEquiv_of_heckeMatrix_eq s (isBiEquiv_genWeingartenElem d s w)
      (fun ζ₁ ζ₂ h₁ h₂ π ↦ by
        simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
        rw [hX_bi h₁ h₂]; ring) ?_
    ext σ τ
    simp only [heckeMatrix, Matrix.of_apply, genWeingartenElem, coeff_sum_single,
      genWeingartenComplex_inv_mul, hinv_eq, MonoidAlgebra.coeff_smul, Finsupp.smul_apply,
      smul_eq_mul]
  refine ⟨hunit, fun π ↦ ?_⟩
  have hc := congrArg (fun a : MonoidAlgebra ℂ _ ↦ a.coeff π) hW_eq
  rw [genWeingartenElem, coeff_sum_single, MonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    smul_eq_mul] at hc
  exact hc

/-- When $d = 0$ or $2d - 2 < \|z\|$, `orthoPairingGramMatrix d z` is invertible (`IsUnit`). -/
theorem isUnit_orthoPairingGramMatrix_of_lt_norm {d : ℕ} {z : ℂ}
    (hz : d = 0 ∨ ((2 * d - 2 : ℕ) : ℝ) < ‖z‖) :
    IsUnit (orthoPairingGramMatrix d z) :=
  (genPairingGramMatrix_isUnit_and_weingarten_eq false hz).1

/-- Explicit Jucys–Murphy inverse formula for `orthoWeingartenComplex d z π` when $d = 0$ or
$2d - 2 < \|z\|$. -/
theorem orthoWeingartenComplex_eq_coeff_inv_evenJucysMurphyProd_mul {d : ℕ} {z : ℂ}
    (hz : d = 0 ∨ ((2 * d - 2 : ℕ) : ℝ) < ‖z‖) (π : Equiv.Perm (Fin (2 * d))) :
    orthoWeingartenComplex d z π =
      ((2 ^ d * d.factorial : ℕ) : ℂ) *
        (Ring.inverse (evenJucysMurphyProd d z) * hyperoctahedralIdempotent d).coeff π :=
  (genPairingGramMatrix_isUnit_and_weingarten_eq false hz).2 π

/-- When $d = 0$ or $2d - 2 < \|2z\|$, `sympPairingGramMatrix d z` is invertible (`IsUnit`). -/
theorem isUnit_sympPairingGramMatrix_of_lt_norm {d : ℕ} {z : ℂ}
    (hz : d = 0 ∨ ((2 * d - 2 : ℕ) : ℝ) < ‖2 * z‖) :
    IsUnit (sympPairingGramMatrix d z) := by
  have h : IsUnit (genPairingGramMatrix d true (2 * z)) :=
    (genPairingGramMatrix_isUnit_and_weingarten_eq true hz).1
  simpa [genPairingGramMatrix] using h

/-- Explicit Jucys–Murphy inverse formula for `sympWeingartenComplex d z π` when $d = 0$ or
$2d - 2 < \|2z\|$. -/
theorem sympWeingartenComplex_eq_coeff_inv_evenJucysMurphyProd_mul {d : ℕ} {z : ℂ}
    (hz : d = 0 ∨ ((2 * d - 2 : ℕ) : ℝ) < ‖2 * z‖) (π : Equiv.Perm (Fin (2 * d))) :
    sympWeingartenComplex d z π =
      ((2 ^ d * d.factorial : ℕ) : ℂ) *
        (Ring.inverse (evenJucysMurphyProd d (2 * z)) *
          hyperoctahedralSignedIdempotent d).coeff π := by
  simpa [genWeingartenComplex, charIdempotent] using
    (genPairingGramMatrix_isUnit_and_weingarten_eq true hz).2 π

/-- For any $d, N \in \mathbb{N}$ with $2d - 1 \le N$, `orthoPairingGramMatrix d (N : ℂ)` is
invertible (`IsUnit`). -/
theorem isUnit_orthoPairingGramMatrix_natCast {d N : ℕ} (hN : 2 * d - 1 ≤ N) :
    IsUnit (orthoPairingGramMatrix d (N : ℂ)) := by
  refine isUnit_orthoPairingGramMatrix_of_lt_norm ?_
  by_cases hd : d = 0
  · exact Or.inl hd
  · right; rw [Complex.norm_natCast]; exact_mod_cast (by omega : 2 * d - 2 < N)

/-- For any $d, N \in \mathbb{N}$ with $d \le N$, `sympPairingGramMatrix d ((N : ℂ) - 1 / 2)` is
invertible (`IsUnit`). -/
theorem isUnit_sympPairingGramMatrix_sub_half {d N : ℕ} (hN : d ≤ N) :
    IsUnit (sympPairingGramMatrix d ((N : ℂ) - 1 / 2)) := by
  refine isUnit_sympPairingGramMatrix_of_lt_norm ?_
  by_cases hd : d = 0
  · exact Or.inl hd
  · right
    have h2 : 2 * ((N : ℂ) - 1 / 2) = ((2 * N - 1 : ℕ) : ℂ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * N)]; push_cast; ring
    rw [h2, Complex.norm_natCast]; exact_mod_cast (by omega : 2 * d - 2 < 2 * N - 1)


end Weingarten
