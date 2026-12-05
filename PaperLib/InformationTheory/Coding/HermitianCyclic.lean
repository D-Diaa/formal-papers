module

public import PaperLib.FieldTheory.Finite.QuadraticInvolution
public import PaperLib.InformationTheory.Coding.CyclicCode
public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import PaperLib.NumberTheory.Cyclotomic.Coset
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.InformationTheory.Coding.GaloisDual.Basic
public import TauCeti.InformationTheory.Coding.Matrix

import PaperLib.InformationTheory.Coding.CyclicIdempotent
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Tactic.FinCases
import TauCeti.FieldTheory.Finite.Four

/-!
# Hermitian Cyclic Codes, Cyclotomic Coset Criteria, and Row-Circulant Generators

Hermitian duality theory for cyclic linear codes over fields equipped with an involutive ring
automorphism, proved under standard Lean axioms: involutive automorphisms and the Hermitian
diagonal self-orthogonality criterion, cyclic coordinate/polynomial reversal and modular exchange
identities, Hermitian reciprocal dual generator polynomials, skew-symmetric and skew-asymmetric
cyclotomic coset characterizations on `ZMod.cyclotomicCoset`, row-circulant generator matrices of
cyclic codes on `Matrix.rowCirculant`, and concrete positive and negative witnesses over
`GaloisField 2 2`.

## Main declarations

* `RingHom.involutiveRingEquiv`, `RingEquiv.le_galoisDual_comm`,
  `RingEquiv.le_galoisDual_iff_forall_mul_map_self_eq_zero`.
* `CodingTheory.cyclicReverseWord`, `CodingTheory.cyclicReversePoly`,
  `CodingTheory.modCyclicWord`, `CodingTheory.dotProduct_modCyclicWord_mul_left_of_degree_lt`,
  `CodingTheory.sum_modCyclicWord_mul_map_of_degree_lt`, `CodingTheory.sum_modCyclicWord_mul_map`.
* `CodingTheory.hermitianDualGenPoly`, `CodingTheory.monic_hermitianDualGenPoly`,
  `CodingTheory.hermitianDualGenPoly_dvd_X_pow_sub_one`,
  `CodingTheory.hermitianDualGenPoly_hermitianDualGenPoly`,
  `CodingTheory.galoisDual_cyclicCodeOfGenPoly_eq`, `CodingTheory.cyclicCodeOfGenPoly_le_iff_dvd`,
  `CodingTheory.hermitianDualGenPoly_dvd_iff`,
  `CodingTheory.forall_sum_modCyclicWord_mul_eq_zero_iff_dvd`,
  `CodingTheory.forall_sum_modCyclicWord_mul_eq_zero_iff_dvd_and_dvd`.
* `CodingTheory.cyclicDefiningSet`, `CodingTheory.IsSkewSymmetricCoset`,
  `CodingTheory.IsSkewAsymmetricPair`, `CodingTheory.isSkewAsymmetricPair_comm`,
  `CodingTheory.disjoint_image_neg_mul_iff_of_cyclotomicCoset_subset`,
  `CodingTheory.cyclotomicCoset_subset_cyclicDefiningSet`,
  `CodingTheory.mem_cyclicDefiningSet_hermitianDualGenPoly_iff`,
  `CodingTheory.dvd_hermitianDualGenPoly_iff_disjoint_cyclicDefiningSet`,
  `CodingTheory.galoisDual_cyclicCodeOfGenPoly_le_iff_disjoint_cyclicDefiningSet`,
  `CodingTheory.disjoint_cyclicDefiningSet_iff`,
  `CodingTheory.not_disjoint_cyclicDefiningSet_of_isSkewSymmetricCoset`,
  `CodingTheory.not_disjoint_cyclicDefiningSet_of_isSkewAsymmetricPair`,
  `CodingTheory.exists_isPrimitiveRoot_splittingField_of_coprime`.
* `CodingTheory.rowCirculant_row`, `CodingTheory.generatedBy_rowCirculant_eq`.
* `CodingTheory.hermitian_cyclic_witness_five_galoisField_two_two`,
  `CodingTheory.not_hermitian_cyclic_witness_three_galoisField_two_two`,
  `CodingTheory.isSkewSymmetricCoset_witness_three_galoisField_two_two`,
  `CodingTheory.isSkewAsymmetricPair_witness_five_two`.
-/

@[expose] public section

open Finset Polynomial
open scoped Matrix

/-! ### Involutive ring automorphisms and Hermitian diagonal criterion -/

namespace RingHom

variable {E : Type*} [Semiring E]

/-- Promote an involutive ring endomorphism `σ : E →+* E` to a ring automorphism `E ≃+* E`. -/
def involutiveRingEquiv (σ : E →+* E) (hσ : Function.Involutive σ) : E ≃+* E where
  toFun := σ; invFun := σ; left_inv := hσ; right_inv := hσ
  map_mul' := σ.map_mul; map_add' := σ.map_add

theorem involutiveRingEquiv_def (σ : E →+* E) (hσ : Function.Involutive σ) :
    (σ.involutiveRingEquiv hσ : E → E) = σ := (rfl)

@[simp, grind =] theorem involutiveRingEquiv_apply (σ : E →+* E) (hσ : Function.Involutive σ)
    (x : E) : σ.involutiveRingEquiv hσ x = σ x := (rfl)

@[simp, grind =] theorem involutiveRingEquiv_symm_apply (σ : E →+* E) (hσ : Function.Involutive σ)
    (x : E) : (σ.involutiveRingEquiv hσ).symm x = σ x := (rfl)

theorem involutiveRingEquiv_symm (σ : E →+* E) (hσ : Function.Involutive σ) :
    (σ.involutiveRingEquiv hσ).symm = σ.involutiveRingEquiv hσ := (rfl)

theorem toRingHom_involutiveRingEquiv (σ : E →+* E) (hσ : Function.Involutive σ) :
    (σ.involutiveRingEquiv hσ).toRingHom = σ := (rfl)

theorem involutiveRingEquiv_involutive (σ : E →+* E) (hσ : Function.Involutive σ) :
    Function.Involutive (σ.involutiveRingEquiv hσ) := hσ

end RingHom

namespace RingEquiv

/-- For an involutive ring automorphism `σ`, containment in the Galois dual is symmetric. -/
theorem le_galoisDual_comm {R ι : Type*} [CommSemiring R] [Fintype ι] (σ : R ≃+* R)
    (hσ : Function.Involutive σ) {C D : Submodule R (ι → R)} :
    C ≤ σ.galoisDual D ↔ D ≤ σ.galoisDual C := by
  have hswap : ∀ (x y : ι → R), ∑ i : ι, x i * σ (y i) = 0 ↔ ∑ i : ι, y i * σ (x i) = 0 := by
    intro x y; rw [← show σ (∑ i : ι, x i * σ (y i)) = ∑ i : ι, y i * σ (x i) by
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, hσ, mul_comm],
      map_eq_zero_iff σ σ.injective]
  exact ⟨fun h y hy ↦ (mem_galoisDual σ C y).mpr fun x hx ↦
      (hswap x y).mpr ((mem_galoisDual σ D x).mp (h hx) y hy),
    fun h x hx ↦ (mem_galoisDual σ D x).mpr fun y hy ↦
      (hswap y x).mpr ((mem_galoisDual σ C y).mp (h hy) x hx)⟩

/-- **Hermitian self-orthogonality diagonal criterion**: over an integral domain `E` with a
nontrivial involutive ring automorphism `σ`, `C ≤ σ.galoisDual C` iff
`∑ i, c i * σ (c i) = 0` for all `c ∈ C`. -/
theorem le_galoisDual_iff_forall_mul_map_self_eq_zero {E ι : Type*} [CommRing E] [IsDomain E]
    [Fintype ι] {σ : E ≃+* E} (hσ : Function.Involutive σ) (hne : σ ≠ RingEquiv.refl E)
    (C : Submodule E (ι → E)) :
    C ≤ σ.galoisDual C ↔ ∀ c ∈ C, ∑ i : ι, c i * σ (c i) = 0 := by
  refine ⟨fun h c hc ↦ (mem_galoisDual σ C c).mp (h hc) c hc, fun hdiag x hx ↦ ?_⟩
  rw [mem_galoisDual]; intro y hy; let B : (ι → E) → (ι → E) → E := fun u v ↦ ∑ i, u i * σ (v i)
  have hB_swap : ∀ u v, B v u = σ (B u v) := fun u v ↦ by
    simp only [B, map_sum, map_mul]
    exact (Finset.sum_congr rfl fun i _ ↦ by rw [hσ, mul_comm]).symm
  have hB_exp : ∀ α : E, B (y + α • x) (y + α • x) =
      B y y + α * B x y + σ α * B y x + (α * σ α) * B x x := fun α ↦ by
    simp only [B, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [fun i : ι ↦ show (y i + α * x i) * σ (y i + α * x i) = y i * σ (y i) +
        α * (x i * σ (y i)) + σ α * (y i * σ (x i)) + (α * σ α) * (x i * σ (x i)) by
      rw [map_add, map_mul]; ring, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hxx : B x x = 0 := hdiag x hx; have hyy : B y y = 0 := hdiag y hy
  have hneg : σ (B y x) = -B y x := by
    have h1 := (hB_exp 1).symm.trans (hdiag (y + 1 • x) (by simpa using C.add_mem hy hx))
    simp only [one_mul, map_one, mul_one, hxx, hyy, zero_add, add_zero] at h1
    rw [← hB_swap y x, add_eq_zero_iff_eq_neg.mp h1]
  obtain ⟨α, hα⟩ : ∃ α : E, σ α ≠ α := by
    by_contra hall; push Not at hall; exact hne (RingEquiv.ext hall)
  have hpol := (hB_exp α).symm.trans (hdiag (y + α • x) (C.add_mem hy (C.smul_mem α hx)))
  rw [hxx, hyy, zero_add, mul_zero, add_zero, hB_swap y x, hneg] at hpol
  exact (mul_eq_zero.mp (show (σ α - α) * B y x = 0 by linear_combination hpol)).resolve_left
    (sub_ne_zero.mpr hα)

end RingEquiv

/-! ### Cyclic reversal, modular polynomial codewords, and exchange laws -/

namespace CodingTheory

open TauCeti

section CyclicReverseWord

/-- Cyclic coordinate reversal on `Fin n → R`: fixes `0` and maps `i ≠ 0` to `n - i`. -/
def cyclicReverseWord {R : Type*} (n : ℕ) (v : Fin n → R) : Fin n → R :=
  fun i : Fin n ↦ if _ : (i : ℕ) = 0 then v i else v ⟨n - (i : ℕ), by have := i.isLt; omega⟩

theorem cyclicReverseWord_def {R : Type*} (n : ℕ) (v : Fin n → R) :
    cyclicReverseWord n v = fun i : Fin n ↦
      if _ : (i : ℕ) = 0 then v i else v ⟨n - (i : ℕ), by have := i.isLt; omega⟩ := (rfl)

@[simp, grind =] theorem cyclicReverseWord_apply {R : Type*} (n : ℕ) (v : Fin n → R) (i : Fin n) :
    cyclicReverseWord n v i =
      if _ : (i : ℕ) = 0 then v i else v ⟨n - (i : ℕ), by have := i.isLt; omega⟩ := (rfl)

theorem cyclicReverseWord_apply_zero {R : Type*} {n : ℕ} [NeZero n] (v : Fin n → R) :
    cyclicReverseWord n v 0 = v 0 := by simp

theorem cyclicReverseWord_apply_of_ne_zero {R : Type*} {n : ℕ} (v : Fin n → R) {i : Fin n}
    (hi : (i : ℕ) ≠ 0) :
    cyclicReverseWord n v i = v ⟨n - (i : ℕ), by have := i.isLt; omega⟩ := dite_eq_right hi

theorem cyclicReverseWord_apply_succ {R : Type*} {m : ℕ} (v : Fin (m + 1) → R) (i : Fin m) :
    cyclicReverseWord (m + 1) v i.succ = v i.rev.succ := by
  rw [cyclicReverseWord_apply_of_ne_zero v (Nat.succ_ne_zero _)]
  exact congrArg v (Fin.ext (by simp [Fin.rev]; have := i.isLt; omega))

/-- `cyclicReverseWord n` is an involution on `Fin n → R`. -/
@[simp] theorem cyclicReverseWord_cyclicReverseWord {R : Type*} (n : ℕ) (v : Fin n → R) :
    cyclicReverseWord n (cyclicReverseWord n v) = v := by
  ext i; by_cases hi : (i : ℕ) = 0; · simp [hi]
  · rw [cyclicReverseWord_apply_of_ne_zero _ hi,
      cyclicReverseWord_apply_of_ne_zero v (by dsimp only; have := i.isLt; omega)]
    exact congrArg v (Fin.ext (by dsimp only; have := i.isLt; omega))

@[simp] theorem cyclicReverseWord_zero {R : Type*} [Zero R] (n : ℕ) :
    cyclicReverseWord n (0 : Fin n → R) = 0 := by ext i; by_cases hi : (i : ℕ) = 0 <;> simp [hi]

theorem cyclicReverseWord_add {R : Type*} [Add R] (n : ℕ) (u v : Fin n → R) :
    cyclicReverseWord n (u + v) = cyclicReverseWord n u + cyclicReverseWord n v := by
  ext i; by_cases hi : (i : ℕ) = 0 <;> simp [hi]

theorem cyclicReverseWord_smul {S R : Type*} [SMul S R] (n : ℕ) (c : S) (v : Fin n → R) :
    cyclicReverseWord n (c • v) = c • cyclicReverseWord n v := by
  ext i; by_cases hi : (i : ℕ) = 0 <;> simp [hi]

theorem cyclicReverseWord_comp {R S : Type*} (n : ℕ) (φ : R → S) (v : Fin n → R) :
    cyclicReverseWord n (φ ∘ v) = φ ∘ cyclicReverseWord n v := by
  ext i; by_cases hi : (i : ℕ) = 0 <;> simp [hi]

end CyclicReverseWord

section CyclicReversePoly

variable {R : Type*} [Semiring R]

/-- Cyclic reversal of `f : R[X]` at length `n`: `f_0 + f_{n-1} X + … + f_1 X^{n-1}`. -/
noncomputable def cyclicReversePoly (n : ℕ) (f : R[X]) : R[X] :=
  codewordToPoly (cyclicReverseWord n (polyToCodeword n f))

theorem cyclicReversePoly_def (n : ℕ) (f : R[X]) :
    cyclicReversePoly n f = codewordToPoly (cyclicReverseWord n (polyToCodeword n f)) := (rfl)

theorem degree_cyclicReversePoly_lt (n : ℕ) (f : R[X]) :
    (cyclicReversePoly n f).degree < (n : WithBot ℕ) := degree_codewordToPoly_lt _

theorem natDegree_cyclicReversePoly_lt {n : ℕ} [NeZero n] (f : R[X]) :
    (cyclicReversePoly n f).natDegree < n := natDegree_codewordToPoly_lt _

/-- Coefficients of `cyclicReversePoly n f`. -/
theorem coeff_cyclicReversePoly (n : ℕ) (f : R[X]) (k : ℕ) :
    (cyclicReversePoly n f).coeff k =
      if _ : k < n then if k = 0 then f.coeff 0 else f.coeff (n - k) else 0 := by
  rw [cyclicReversePoly_def]; by_cases hk : k < n
  · rw [dite_eq_left hk]; have hidx : (⟨k, hk⟩ : Fin n).1 = k := rfl
    rw [← hidx, coeff_codewordToPoly, cyclicReverseWord_apply]; by_cases hk0 : k = 0
    · simp [hk0]
    · rw [dite_eq_right (by simpa [hidx] using hk0), ite_eq_right hk0, polyToCodeword_apply]
  · rw [dite_eq_right hk]; exact coeff_codewordToPoly_of_ge _ (Nat.not_lt.mp hk)

@[simp] theorem cyclicReversePoly_zero (n : ℕ) : cyclicReversePoly n (0 : R[X]) = 0 := by
  rw [cyclicReversePoly_def, map_zero, cyclicReverseWord_zero, map_zero]

theorem cyclicReversePoly_add (n : ℕ) (f g : R[X]) :
    cyclicReversePoly n (f + g) = cyclicReversePoly n f + cyclicReversePoly n g := by
  rw [cyclicReversePoly_def, map_add, cyclicReverseWord_add, map_add]; rfl

theorem cyclicReversePoly_smul (n : ℕ) (c : R) (f : R[X]) :
    cyclicReversePoly n (c • f) = c • cyclicReversePoly n f := by
  rw [cyclicReversePoly_def, map_smul, cyclicReverseWord_smul, map_smul]; rfl

@[simp] theorem cyclicReversePoly_C {n : ℕ} [NeZero n] (c : R) :
    cyclicReversePoly n (C c : R[X]) = C c := by
  ext k; rw [coeff_cyclicReversePoly]; split_ifs with hk hk0
  · simp [hk0]
  · rw [coeff_C, coeff_C, ite_eq_right (by omega), ite_eq_right hk0]
  · rw [coeff_C, ite_eq_right (by have := NeZero.pos n; omega)]

/-- For `0 < k < n`, `cyclicReversePoly n (X ^ k) = X ^ (n - k)`. -/
theorem cyclicReversePoly_X_pow {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    cyclicReversePoly n (X ^ k : R[X]) = X ^ (n - k) := by
  ext m; rw [coeff_cyclicReversePoly]; split_ifs with hm hm0
  · simp only [hm0, coeff_X_pow]; rw [ite_eq_right hk0.ne, ite_eq_right (by omega)]
  · simp only [coeff_X_pow]; by_cases hmk : n - m = k
    · rw [ite_eq_left hmk, ite_eq_left (by omega)]
    · rw [ite_eq_right hmk, ite_eq_right (by omega)]
  · rw [coeff_X_pow, ite_eq_right (by omega)]

theorem cyclicReversePoly_map {S : Type*} [Semiring S] (σ : R →+* S) (n : ℕ) (f : R[X]) :
    (cyclicReversePoly n f).map σ = cyclicReversePoly n (f.map σ) := by
  ext k; rw [Polynomial.coeff_map, coeff_cyclicReversePoly, coeff_cyclicReversePoly]
  split_ifs <;> simp

/-- On polynomials of degree `< n`, `cyclicReversePoly n` is an involution. -/
theorem cyclicReversePoly_cyclicReversePoly_of_degree_lt {n : ℕ} {f : R[X]}
    (hf : f.degree < (n : WithBot ℕ)) : cyclicReversePoly n (cyclicReversePoly n f) = f := by
  rw [cyclicReversePoly_def, cyclicReversePoly_def, polyToCodeword_codewordToPoly,
    cyclicReverseWord_cyclicReverseWord, codewordToPoly_polyToCodeword_of_degree_lt hf]

end CyclicReversePoly

section ModCyclicWord

variable {F : Type*} [Field F]

/-- The cyclic remainder word of `f : F[X]` at length `n`: `polyToCodeword n (f % (X ^ n - 1))`. -/
noncomputable def modCyclicWord (n : ℕ) (f : F[X]) : Fin n → F := polyToCodeword n (f % (X ^ n - 1))

theorem modCyclicWord_def (n : ℕ) (f : F[X]) :
    modCyclicWord n f = polyToCodeword n (f % (X ^ n - 1)) := (rfl)

@[simp, grind =] theorem modCyclicWord_apply (n : ℕ) (f : F[X]) (i : Fin n) :
    modCyclicWord n f i = (f % (X ^ n - 1)).coeff (i : ℕ) := (rfl)

@[simp] theorem modCyclicWord_zero (n : ℕ) : modCyclicWord n (0 : F[X]) = 0 := by ext i; simp

@[simp] theorem modCyclicWord_add (n : ℕ) (f g : F[X]) :
    modCyclicWord n (f + g) = modCyclicWord n f + modCyclicWord n g := by
  rw [modCyclicWord_def, Polynomial.add_mod, map_add]; rfl

@[simp] theorem modCyclicWord_sub (n : ℕ) (f g : F[X]) :
    modCyclicWord n (f - g) = modCyclicWord n f - modCyclicWord n g := by
  rw [modCyclicWord_def, Polynomial.sub_mod, map_sub]; rfl

@[simp] theorem modCyclicWord_neg (n : ℕ) (f : F[X]) :
    modCyclicWord n (-f) = -modCyclicWord n f := by
  rw [modCyclicWord_def, Polynomial.neg_mod, map_neg]; rfl

@[simp] theorem modCyclicWord_smul (n : ℕ) (c : F) (f : F[X]) :
    modCyclicWord n (c • f) = c • modCyclicWord n f := by
  by_cases hn : n = 0; · subst hn; exact Subsingleton.elim _ _
  · have hmon : (X ^ n - 1 : F[X]).Monic := by simpa only [C_1] using monic_X_pow_sub_C (1 : F) hn
    rw [modCyclicWord_def, modCyclicWord_def, ← modByMonic_eq_mod (c • f) hmon,
      ← modByMonic_eq_mod f hmon, smul_modByMonic, map_smul]

@[simp] theorem modCyclicWord_C_mul (n : ℕ) (c : F) (f : F[X]) :
    modCyclicWord n (C c * f) = c • modCyclicWord n f := by rw [← smul_eq_C_mul, modCyclicWord_smul]

theorem modCyclicWord_eq_polyToCodeword_of_degree_lt {n : ℕ} {f : F[X]}
    (hf : f.degree < (n : WithBot ℕ)) : modCyclicWord n f = polyToCodeword n f := by
  by_cases hn : n = 0; · subst hn; exact Subsingleton.elim _ _
  · rw [modCyclicWord_def, (Polynomial.mod_eq_self_iff (by
      simpa only [C_1] using (monic_X_pow_sub_C (1 : F) hn).ne_zero)).mpr (by
      rwa [show (X ^ n - 1 : F[X]).degree = (n : WithBot ℕ) by
        simpa only [C_1] using degree_X_pow_sub_C (Nat.pos_of_ne_zero hn) (1 : F)])]

theorem modCyclicWord_eq_polyToCodeword_of_natDegree_lt {n : ℕ} {f : F[X]}
    (hf : f.natDegree < n) : modCyclicWord n f = polyToCodeword n f :=
  modCyclicWord_eq_polyToCodeword_of_degree_lt (by
    by_cases hf0 : f = 0; · subst hf0; simp
    · exact (natDegree_lt_iff_degree_lt hf0).mp hf)

@[simp] theorem modCyclicWord_codewordToPoly (n : ℕ) (v : Fin n → F) :
    modCyclicWord n (codewordToPoly v) = v := by
  rw [modCyclicWord_eq_polyToCodeword_of_degree_lt (degree_codewordToPoly_lt v),
    polyToCodeword_codewordToPoly]

theorem codewordToPoly_modCyclicWord {n : ℕ} [NeZero n] (f : F[X]) :
    codewordToPoly (modCyclicWord n f) = f % (X ^ n - 1) :=
  codewordToPoly_polyToCodeword_of_degree_lt (by
    rw [show (n : WithBot ℕ) = (X ^ n - 1 : F[X]).degree by
      simpa only [C_1] using (degree_X_pow_sub_C (NeZero.pos n) (1 : F)).symm]
    exact Polynomial.degree_mod_lt f (by
      simpa only [C_1] using (monic_X_pow_sub_C (1 : F) (NeZero.ne n)).ne_zero))

/-- For `n ≠ 0`, `modCyclicWord n f = 0` iff `X ^ n - 1 ∣ f`. -/
theorem modCyclicWord_eq_zero_iff_dvd {n : ℕ} [NeZero n] (f : F[X]) :
    modCyclicWord n f = 0 ↔ (X ^ n - 1 : F[X]) ∣ f := by
  rw [← codewordToPoly_injective.eq_iff, map_zero, codewordToPoly_modCyclicWord,
    EuclideanDomain.mod_eq_zero]

theorem modCyclicWord_eq_of_dvd_sub {n : ℕ} {f g : F[X]} (h : (X ^ n - 1 : F[X]) ∣ f - g) :
    modCyclicWord n f = modCyclicWord n g := by
  rw [modCyclicWord_def, modCyclicWord_def, Polynomial.mod_eq_of_dvd_sub h]

theorem modCyclicWord_mul_mod_left (n : ℕ) (f g : F[X]) :
    modCyclicWord n ((f % (X ^ n - 1)) * g) = modCyclicWord n (f * g) :=
  modCyclicWord_eq_of_dvd_sub (by
    have h : (X ^ n - 1 : F[X]) ∣ f % (X ^ n - 1) - f :=
      ⟨-(f / (X ^ n - 1)), by rw [EuclideanDomain.mod_eq_sub_mul_div]; ring⟩
    simpa only [sub_mul] using dvd_mul_of_dvd_left h g)

theorem modCyclicWord_map {E : Type*} [Field E] (σ : F →+* E) (n : ℕ) (f : F[X]) (i : Fin n) :
    modCyclicWord n (f.map σ) i = σ (modCyclicWord n f i) := by
  rw [modCyclicWord_apply, modCyclicWord_apply,
    ← show (X ^ n - 1 : F[X]).map σ = X ^ n - 1 by simp, ← Polynomial.map_mod, Polynomial.coeff_map]

/-- For `n ≠ 0`, `modCyclicWord n (X * f) = cyclicShift F n (modCyclicWord n f)`. -/
theorem modCyclicWord_X_mul {n : ℕ} [NeZero n] (f : F[X]) :
    modCyclicWord n (X * f) = cyclicShift F n (modCyclicWord n f) := by
  rw [← modCyclicWord_codewordToPoly n (cyclicShift F n (modCyclicWord n f))]
  refine modCyclicWord_eq_of_dvd_sub ?_
  rw [codewordToPoly_cyclicShift, codewordToPoly_modCyclicWord]
  have hq : (X ^ n - 1 : F[X]) ∣ f - f % (X ^ n - 1) :=
    ⟨f / (X ^ n - 1), by rw [EuclideanDomain.mod_eq_sub_mul_div]; ring⟩
  rw [show X * f - (X * (f % (X ^ n - 1)) - C (modCyclicWord n f
      ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) * (X ^ n - 1)) =
      X * (f - f % (X ^ n - 1)) + C (modCyclicWord n f
      ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) * (X ^ n - 1) by ring]
  exact dvd_add (dvd_mul_of_dvd_right hq X) (dvd_mul_left _ _)

theorem modCyclicWord_mul_X {n : ℕ} [NeZero n] (f : F[X]) :
    modCyclicWord n (f * X) = cyclicShift F n (modCyclicWord n f) := by
  rw [mul_comm, modCyclicWord_X_mul]

theorem modCyclicWord_X_pow_mul {n : ℕ} [NeZero n] (k : ℕ) (f : F[X]) :
    modCyclicWord n (X ^ k * f) = ((cyclicShift F n) ^ k) (modCyclicWord n f) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, modCyclicWord_X_mul, ih, pow_succ', mul_apply_eq_comp]

theorem modCyclicWord_mul_X_pow {n : ℕ} [NeZero n] (f : F[X]) (k : ℕ) :
    modCyclicWord n (f * X ^ k) = ((cyclicShift F n) ^ k) (modCyclicWord n f) := by
  rw [mul_comm, modCyclicWord_X_pow_mul]

theorem modCyclicWord_mul_mem_cyclicCodeOfGenPoly {n : ℕ} [NeZero n] {g : F[X]}
    (hg : g ∣ X ^ n - 1) (a : F[X]) : modCyclicWord n (a * g) ∈ cyclicCodeOfGenPoly n g := by
  rw [mem_cyclicCodeOfGenPoly, codewordToPoly_modCyclicWord, EuclideanDomain.mod_eq_sub_mul_div]
  exact dvd_sub (dvd_mul_left g a) (dvd_mul_of_dvd_left hg _)

/-- When `n ≠ 0` and `g ∣ X ^ n - 1`, `v ∈ cyclicCodeOfGenPoly n g` iff
`v = modCyclicWord n (a * g)` for some `a : F[X]`. -/
theorem mem_cyclicCodeOfGenPoly_iff_exists_modCyclicWord {n : ℕ} [NeZero n] {g : F[X]}
    (hg : g ∣ X ^ n - 1) {v : Fin n → F} :
    v ∈ cyclicCodeOfGenPoly n g ↔ ∃ a : F[X], modCyclicWord n (a * g) = v := by
  refine ⟨fun hv ↦ ?_, fun ⟨a, ha⟩ ↦ ha ▸ modCyclicWord_mul_mem_cyclicCodeOfGenPoly hg a⟩
  obtain ⟨q, hq⟩ := mem_cyclicCodeOfGenPoly.mp hv
  exact ⟨q, by rw [mul_comm, ← hq, modCyclicWord_codewordToPoly]⟩

end ModCyclicWord

section ExchangeLaw

private lemma cyclicShift_pow_apply {R : Type*} [Semiring R] (n k : ℕ) (v : Fin n → R) :
    ((cyclicShift R n) ^ k) v = ((cyclicShiftEquiv R n) ^ k) v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ih, cyclicShift_def]; rfl

private lemma dotProduct_cyclicShift_pow {R : Type*} [CommSemiring R] {n : ℕ} (k : ℕ)
    (u v : Fin n → R) : ((cyclicShift R n) ^ k) u ⬝ᵥ ((cyclicShift R n) ^ k) v = u ⬝ᵥ v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, dotProduct_cyclicShift, ih]

/-- For `k ≤ n`, `((cyclicShift R n) ^ k) u ⬝ᵥ v = u ⬝ᵥ ((cyclicShift R n) ^ (n - k)) v`. -/
theorem dotProduct_cyclicShift_pow_left {R : Type*} [CommSemiring R] {n k : ℕ}
    (hk : k ≤ n) (u v : Fin n → R) :
    ((cyclicShift R n) ^ k) u ⬝ᵥ v = u ⬝ᵥ ((cyclicShift R n) ^ (n - k)) v := by
  rw [← dotProduct_cyclicShift_pow (n - k) (((cyclicShift R n) ^ k) u) v, ← mul_apply_eq_comp,
    ← pow_add, Nat.sub_add_cancel hk, cyclicShift_pow_apply, cyclicShiftEquiv_pow_self]; rfl

/-- **Euclidean cyclic exchange law**: for `n ≠ 0` and `f.degree < n`,
`modCyclicWord n (f * g) ⬝ᵥ modCyclicWord n h =
  modCyclicWord n g ⬝ᵥ modCyclicWord n (cyclicReversePoly n f * h)`. -/
theorem dotProduct_modCyclicWord_mul_left_of_degree_lt {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {f : F[X]} (hf : f.degree < (n : WithBot ℕ)) (g h : F[X]) :
    modCyclicWord n (f * g) ⬝ᵥ modCyclicWord n h =
      modCyclicWord n g ⬝ᵥ modCyclicWord n (cyclicReversePoly n f * h) := by
  have hfn : f.natDegree < n := by
    by_cases hf0 : f = 0; · subst hf0; simp [NeZero.pos n]
    · exact (Polynomial.natDegree_lt_iff_degree_lt hf0).mpr hf
  have hf_sum : f = ∑ k ∈ Finset.range n, C (f.coeff k) * X ^ k := by
    simpa only [← C_mul_X_pow_eq_monomial] using f.as_sum_range' n hfn
  have hrev_sum : cyclicReversePoly n (∑ k ∈ Finset.range n, C (f.coeff k) * X ^ k) =
      ∑ k ∈ Finset.range n, C (f.coeff k) * cyclicReversePoly n (X ^ k) := by
    induction (Finset.range n) using Finset.induction_on with
    | empty => simp
    | @insert k s hks ih => rw [Finset.sum_insert hks, Finset.sum_insert hks,
        cyclicReversePoly_add, ih, ← smul_eq_C_mul, cyclicReversePoly_smul, smul_eq_C_mul]
  have hmod_sum : ∀ (p : ℕ → F[X]) (u : F[X]),
      modCyclicWord n ((∑ k ∈ Finset.range n, C (f.coeff k) * p k) * u) =
        ∑ k ∈ Finset.range n, f.coeff k • modCyclicWord n (p k * u) := fun p u ↦ by
    induction (Finset.range n) using Finset.induction_on with
    | empty => simp
    | @insert k s hks ih => rw [Finset.sum_insert hks, add_mul, Finset.sum_insert hks,
        modCyclicWord_add, ih, mul_assoc, modCyclicWord_C_mul]
  conv_lhs => rw [hf_sum, hmod_sum (fun k ↦ X ^ k) g]
  conv_rhs => rw [hf_sum, hrev_sum, hmod_sum (fun k ↦ cyclicReversePoly n (X ^ k)) h]
  rw [sum_dotProduct, dotProduct_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [smul_dotProduct, dotProduct_smul]; congr 1; have hkn := Finset.mem_range.mp hk
  by_cases hk0 : k = 0
  · subst hk0; rw [pow_zero, one_mul,
      show cyclicReversePoly n (1 : F[X]) = 1 by rw [← C_1, cyclicReversePoly_C, C_1], one_mul]
  · rw [cyclicReversePoly_X_pow (Nat.pos_of_ne_zero hk0) hkn, modCyclicWord_X_pow_mul,
      modCyclicWord_X_pow_mul, dotProduct_cyclicShift_pow_left hkn.le]

/-- **Hermitian cyclic exchange law** (degree-bounded form): for `n ≠ 0`, involutive `σ : E →+* E`,
and `f.degree < n`,
`∑ i, modCyclicWord n (f * g) i * σ (modCyclicWord n h i) =
  ∑ i, modCyclicWord n g i * σ (modCyclicWord n (cyclicReversePoly n (f.map σ) * h) i)`. -/
theorem sum_modCyclicWord_mul_map_of_degree_lt {E : Type*} [Field E] {σ : E →+* E}
    (hσ : Function.Involutive σ) {n : ℕ} [NeZero n] {f : E[X]}
    (hf : f.degree < (n : WithBot ℕ)) (g h : E[X]) :
    ∑ i : Fin n, modCyclicWord n (f * g) i * σ (modCyclicWord n h i) =
      ∑ i : Fin n,
        modCyclicWord n g i * σ (modCyclicWord n (cyclicReversePoly n (f.map σ) * h) i) := by
  rw [show (∑ i : Fin n, modCyclicWord n (f * g) i * σ (modCyclicWord n h i)) =
      modCyclicWord n (f * g) ⬝ᵥ modCyclicWord n (h.map σ) from
      Finset.sum_congr rfl fun i _ ↦ by rw [modCyclicWord_map],
    show (∑ i : Fin n,
      modCyclicWord n g i * σ (modCyclicWord n (cyclicReversePoly n (f.map σ) * h) i)) =
      modCyclicWord n g ⬝ᵥ modCyclicWord n (cyclicReversePoly n f * h.map σ) from
      Finset.sum_congr rfl fun i _ ↦ by
        rw [← modCyclicWord_map σ, Polynomial.map_mul, cyclicReversePoly_map, Polynomial.map_map,
          show σ.comp σ = RingHom.id E from RingHom.ext hσ, Polynomial.map_id]]
  exact dotProduct_modCyclicWord_mul_left_of_degree_lt hf g (h.map σ)

/-- **Hermitian cyclic exchange law** (general form via `f % (X ^ n - 1)`). -/
theorem sum_modCyclicWord_mul_map {E : Type*} [Field E] {σ : E →+* E}
    (hσ : Function.Involutive σ) {n : ℕ} [NeZero n] (f g h : E[X]) :
    ∑ i : Fin n, modCyclicWord n (f * g) i * σ (modCyclicWord n h i) =
      ∑ i : Fin n, modCyclicWord n g i *
        σ (modCyclicWord n (cyclicReversePoly n ((f % (X ^ n - 1)).map σ) * h) i) := by
  rw [← modCyclicWord_mul_mod_left n f g]
  exact sum_modCyclicWord_mul_map_of_degree_lt hσ (by
    rw [show (n : WithBot ℕ) = (X ^ n - 1 : E[X]).degree by
      simpa only [C_1] using (degree_X_pow_sub_C (NeZero.pos n) (1 : E)).symm]
    exact Polynomial.degree_mod_lt f (by
      simpa only [C_1] using (monic_X_pow_sub_C (1 : E) (NeZero.ne n)).ne_zero)) g h

end ExchangeLaw

/-! ### Hermitian dual generator polynomial and cyclic code duality -/

section HermitianDualGenPoly

variable {E : Type*} [Field E]

/-- The **Hermitian dual generator polynomial** of `g : E[X]` at block length `n` with respect to
`σ : E →+* E`, equal to the monic normalize of `(((X ^ n - 1) / g).map σ).reverse`. -/
noncomputable def hermitianDualGenPoly (σ : E →+* E) (n : ℕ) (g : E[X]) : E[X] :=
  let q := (((X ^ n - 1) / g).map σ).reverse; q * C q.leadingCoeff⁻¹

theorem hermitianDualGenPoly_def (σ : E →+* E) (n : ℕ) (g : E[X]) :
    hermitianDualGenPoly σ n g = (((X ^ n - 1) / g).map σ).reverse *
      C ((((X ^ n - 1) / g).map σ).reverse.leadingCoeff)⁻¹ := (rfl)

theorem hermitianDualGenPoly_eq_normalize [DecidableEq E] (σ : E →+* E) (n : ℕ) (g : E[X]) :
    hermitianDualGenPoly σ n g = normalize ((((X ^ n - 1) / g).map σ).reverse) := by
  set q := (((X ^ n - 1) / g).map σ).reverse; change q * C q.leadingCoeff⁻¹ = normalize q
  by_cases hq : q = 0; · rw [hq, zero_mul, normalize_zero]
  · rw [normalize_apply, coe_normUnit_of_ne_zero hq]

private lemma reverse_map_of_injective {R S : Type*} [Semiring R] [Semiring S] (σ : R →+* S)
    (hσ : Function.Injective σ) (p : R[X]) : (p.map σ).reverse = p.reverse.map σ := by
  rw [reverse, reverse, natDegree_map_eq_of_injective hσ, reflect_map]

private lemma X_pow_sub_one_ne_zero_of_neZero {n : ℕ} [NeZero n] : (X ^ n - 1 : E[X]) ≠ 0 := by
  simpa only [C_1] using (monic_X_pow_sub_C (1 : E) (NeZero.ne n)).ne_zero

private lemma div_ne_zero_of_dvd_X_pow_sub_one {n : ℕ} [NeZero n] {g : E[X]}
    (hg : g ∣ X ^ n - 1) : (X ^ n - 1) / g ≠ 0 := fun h0 ↦
  X_pow_sub_one_ne_zero_of_neZero (by
    have hmul := EuclideanDomain.mul_div_cancel' (ne_zero_of_dvd_X_pow_sub_one hg) hg
    rw [h0, mul_zero] at hmul; exact hmul.symm)

theorem hermitianDualGenPoly_ne_zero (σ : E →+* E) {n : ℕ} [NeZero n] {g : E[X]}
    (hg : g ∣ X ^ n - 1) : hermitianDualGenPoly σ n g ≠ 0 := by
  have hq0 : (((X ^ n - 1) / g).map σ).reverse ≠ 0 :=
    reverse_eq_zero.not.mpr (Polynomial.map_ne_zero (div_ne_zero_of_dvd_X_pow_sub_one hg))
  rw [hermitianDualGenPoly_def]
  exact mul_ne_zero hq0 (C_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hq0)))

/-- When `n ≠ 0` and `g ∣ X ^ n - 1`, `hermitianDualGenPoly σ n g` is monic. -/
theorem monic_hermitianDualGenPoly (σ : E →+* E) {n : ℕ} [NeZero n] {g : E[X]}
    (hg : g ∣ X ^ n - 1) : (hermitianDualGenPoly σ n g).Monic := by
  have hq0 : (((X ^ n - 1) / g).map σ).reverse ≠ 0 :=
    reverse_eq_zero.not.mpr (Polynomial.map_ne_zero (div_ne_zero_of_dvd_X_pow_sub_one hg))
  rw [hermitianDualGenPoly_def]; exact monic_mul_leadingCoeff_inv hq0

/-- When `g ∣ X ^ n - 1`, `hermitianDualGenPoly σ n g ∣ X ^ n - 1`. -/
theorem hermitianDualGenPoly_dvd_X_pow_sub_one (σ : E →+* E) {n : ℕ} {g : E[X]}
    (hg : g ∣ X ^ n - 1) : hermitianDualGenPoly σ n g ∣ X ^ n - 1 := by
  by_cases hn : n = 0; · subst hn; simp
  · have : NeZero n := ⟨hn⟩
    have hmul := EuclideanDomain.mul_div_cancel' (ne_zero_of_dvd_X_pow_sub_one hg) hg
    have hmap : (((X ^ n - 1) / g).map σ) * (g.map σ) = X ^ n - 1 := by
      rw [← Polynomial.map_mul, mul_comm, hmul, Polynomial.map_sub, Polynomial.map_pow, map_X,
        Polynomial.map_one]
    have hq0 : (((X ^ n - 1) / g).map σ).reverse ≠ 0 :=
      reverse_eq_zero.not.mpr (Polynomial.map_ne_zero (div_ne_zero_of_dvd_X_pow_sub_one hg))
    rw [hermitianDualGenPoly_def, mul_comm,
      Polynomial.C_mul_dvd (inv_ne_zero (leadingCoeff_ne_zero.mpr hq0))]
    exact reverse_dvd_X_pow_sub_one hmap

/-- For an involutive `σ : E →+* E`, `n ≠ 0`, and monic `g ∣ X ^ n - 1`,
`hermitianDualGenPoly σ n (hermitianDualGenPoly σ n g) = g`. -/
theorem hermitianDualGenPoly_hermitianDualGenPoly {σ : E →+* E} (hσ : Function.Involutive σ)
    {n : ℕ} [NeZero n] {g : E[X]} (hg_monic : g.Monic) (hg : g ∣ X ^ n - 1) :
    hermitianDualGenPoly σ n (hermitianDualGenPoly σ n g) = g := by
  have hmul := EuclideanDomain.mul_div_cancel' hg_monic.ne_zero hg
  set h := (X ^ n - 1) / g; set q := (h.map σ).reverse
  have hq0 : q ≠ 0 := reverse_eq_zero.not.mpr
    (Polynomial.map_ne_zero (div_ne_zero_of_dvd_X_pow_sub_one hg))
  have hlc0 := leadingCoeff_ne_zero.mpr hq0
  have hrev_mul : q * (g.map σ).reverse = -(X ^ n - 1) := by
    rw [← reverse_mul_of_domain, ← Polynomial.map_mul, mul_comm, hmul, Polynomial.map_sub,
      Polynomial.map_pow, map_X, Polynomial.map_one, reverse_X_pow_sub_one]
  have hdiv_dual : (X ^ n - 1) / hermitianDualGenPoly σ n g =
      -C q.leadingCoeff * (g.map σ).reverse := by
    rw [← show (-C q.leadingCoeff * (g.map σ).reverse) * hermitianDualGenPoly σ n g = X ^ n - 1 by
      rw [hermitianDualGenPoly_def]
      calc (-C q.leadingCoeff * (g.map σ).reverse) * (q * C q.leadingCoeff⁻¹)
          = -(q * (g.map σ).reverse) * (C q.leadingCoeff * C q.leadingCoeff⁻¹) := by ring
        _ = X ^ n - 1 := by
            rw [hrev_mul, neg_neg, ← C.map_mul, mul_inv_cancel₀ hlc0, map_one, mul_one],
      _root_.mul_div_cancel_right₀ _ (hermitianDualGenPoly_ne_zero σ hg)]
  have hrev_rev : g.reverse.reverse = g := by
    ext k; rw [coeff_reverse, coeff_reverse, natDegree_reverse_of_dvd_X_pow_sub_one hg, revAt_invol]
  have hinner : (((X ^ n - 1) / hermitianDualGenPoly σ n g).map σ).reverse =
      C (-σ q.leadingCoeff) * g := by
    rw [hdiv_dual, Polynomial.map_mul, Polynomial.map_neg, map_C, ← map_neg,
      reverse_map_of_injective σ σ.injective, Polynomial.map_map,
      show σ.comp σ = RingHom.id E from RingHom.ext hσ, Polynomial.map_id,
      reverse_mul_of_domain, reverse_C, hrev_rev]
  have hc0 : -σ q.leadingCoeff ≠ 0 := neg_ne_zero.mpr ((_root_.map_ne_zero σ).mpr hlc0)
  rw [hermitianDualGenPoly_def, hinner, leadingCoeff_mul, leadingCoeff_C, hg_monic.leadingCoeff,
    mul_one, mul_right_comm, ← C.map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]

/-- For `n ≠ 0`, involutive `σ : E →+* E`, and `g ∣ X ^ n - 1`,
`(σ.involutiveRingEquiv hσ).galoisDual (cyclicCodeOfGenPoly n g) =
  cyclicCodeOfGenPoly n (hermitianDualGenPoly σ n g)`. -/
theorem galoisDual_cyclicCodeOfGenPoly_eq {σ : E →+* E} (hσ : Function.Involutive σ)
    {n : ℕ} [NeZero n] {g : E[X]} (hg : g ∣ X ^ n - 1) :
    (σ.involutiveRingEquiv hσ).galoisDual (cyclicCodeOfGenPoly n g) =
      cyclicCodeOfGenPoly n (hermitianDualGenPoly σ n g) := by
  have hq0 : (((X ^ n - 1) / g).map σ).reverse ≠ 0 :=
    reverse_eq_zero.not.mpr (Polynomial.map_ne_zero (div_ne_zero_of_dvd_X_pow_sub_one hg))
  ext y; simp only [RingEquiv.mem_galoisDual, RingHom.involutiveRingEquiv_apply]
  have hpoly_comp : codewordToPoly (σ ∘ y) = (codewordToPoly y).map σ := by
    ext k; by_cases hk : k < n
    · have hidx : (⟨k, hk⟩ : Fin n).1 = k := rfl
      rw [Polynomial.coeff_map, ← hidx, coeff_codewordToPoly, coeff_codewordToPoly]; rfl
    · rw [Polynomial.coeff_map, coeff_codewordToPoly_of_ge _ (Nat.not_lt.mp hk),
        coeff_codewordToPoly_of_ge _ (Nat.not_lt.mp hk), map_zero]
  have hdvd_map : ((X ^ n - 1) / g).reverse ∣ (codewordToPoly y).map σ ↔
      (((X ^ n - 1) / g).reverse).map σ ∣ codewordToPoly y := by
    refine ⟨fun hd ↦ ?_, fun hd ↦ ?_⟩ <;>
    · have hm := Polynomial.map_dvd σ hd
      rwa [Polynomial.map_map, show σ.comp σ = RingHom.id E from RingHom.ext hσ,
        Polynomial.map_id] at hm
  rw [show (∀ x ∈ cyclicCodeOfGenPoly n g, ∑ i : Fin n, x i * σ (y i) = 0) ↔
      (σ ∘ y) ∈ Submodule.euclideanDual (cyclicCodeOfGenPoly n g) by
    rw [Submodule.mem_euclideanDual]; rfl,
    euclideanDual_cyclicCodeOfGenPoly_of_dvd hg, mem_cyclicCodeOfGenPoly, mem_cyclicCodeOfGenPoly,
    hpoly_comp, hdvd_map, ← reverse_map_of_injective σ σ.injective, hermitianDualGenPoly_def,
    mul_comm, Polynomial.C_mul_dvd (inv_ne_zero (leadingCoeff_ne_zero.mpr hq0))]

/-- For `n ≠ 0` and `f, g ∣ X ^ n - 1`,
`cyclicCodeOfGenPoly n f ≤ cyclicCodeOfGenPoly n g ↔ g ∣ f`. -/
theorem cyclicCodeOfGenPoly_le_iff_dvd {n : ℕ} [NeZero n] {f g : E[X]}
    (hf : f ∣ X ^ n - 1) (hg : g ∣ X ^ n - 1) :
    cyclicCodeOfGenPoly n f ≤ cyclicCodeOfGenPoly n g ↔ g ∣ f := by
  refine ⟨fun hle ↦ ?_, fun hgf ↦ cyclicCodeOfGenPoly_antitone hgf⟩
  have hf0 : f ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hf
  rcases lt_or_eq_of_le (natDegree_le_of_dvd_X_pow_sub_one hf) with hlt | heq
  · have hmem_g := hle (show modCyclicWord n f ∈ cyclicCodeOfGenPoly n f by
      simpa only [one_mul] using modCyclicWord_mul_mem_cyclicCodeOfGenPoly hf 1)
    rwa [modCyclicWord_eq_polyToCodeword_of_natDegree_lt hlt, mem_cyclicCodeOfGenPoly,
      codewordToPoly_polyToCodeword_of_degree_lt
        ((natDegree_lt_iff_degree_lt hf0).mp hlt)] at hmem_g
  · obtain ⟨q, hq⟩ := hf
    have hq0 : q ≠ 0 := fun hq0' ↦ X_pow_sub_one_ne_zero_of_neZero (by rw [hq, hq0', mul_zero])
    have hqdeg : q.natDegree = 0 := by
      have hd := congrArg natDegree hq
      rw [show (X ^ n - 1 : E[X]).natDegree = n by rw [← C_1, natDegree_X_pow_sub_C],
        natDegree_mul hf0 hq0, heq] at hd; omega
    obtain ⟨c, hqc⟩ := natDegree_eq_zero.mp hqdeg
    have hc0 : c ≠ 0 := fun hc0' ↦ hq0 (by rw [← hqc, hc0', map_zero])
    exact hg.trans ⟨C c⁻¹, by
      rw [hq, ← hqc, mul_assoc, ← C.map_mul, mul_inv_cancel₀ hc0, map_one, mul_one]⟩

/-- For `n ≠ 0`, involutive `σ : E →+* E`, and `f, g ∣ X ^ n - 1`,
`hermitianDualGenPoly σ n g ∣ f ↔ hermitianDualGenPoly σ n f ∣ g`. -/
theorem hermitianDualGenPoly_dvd_iff {σ : E →+* E} (hσ : Function.Involutive σ) {n : ℕ} [NeZero n]
    {f g : E[X]} (hf : f ∣ X ^ n - 1) (hg : g ∣ X ^ n - 1) :
    hermitianDualGenPoly σ n g ∣ f ↔ hermitianDualGenPoly σ n f ∣ g := by
  have hg' := hermitianDualGenPoly_dvd_X_pow_sub_one σ hg
  have hf' := hermitianDualGenPoly_dvd_X_pow_sub_one σ hf
  rw [← cyclicCodeOfGenPoly_le_iff_dvd hf hg', ← cyclicCodeOfGenPoly_le_iff_dvd hg hf',
    ← galoisDual_cyclicCodeOfGenPoly_eq hσ hg, ← galoisDual_cyclicCodeOfGenPoly_eq hσ hf]
  exact RingEquiv.le_galoisDual_comm (σ.involutiveRingEquiv hσ) hσ

/-- When `n ≠ 0`, `σ` is involutive, and `g ∣ X ^ n - 1`,
`(∀ a b : E[X], ∑ i, modCyclicWord n (a * f) i * σ (modCyclicWord n (b * g) i) = 0)`
iff `hermitianDualGenPoly σ n g ∣ f`. -/
theorem forall_sum_modCyclicWord_mul_eq_zero_iff_dvd {σ : E →+* E} (hσ : Function.Involutive σ)
    {n : ℕ} [NeZero n] (f : E[X]) {g : E[X]} (hg : g ∣ X ^ n - 1) :
    (∀ a b : E[X], ∑ i : Fin n, modCyclicWord n (a * f) i * σ (modCyclicWord n (b * g) i) = 0) ↔
      hermitianDualGenPoly σ n g ∣ f := by
  have hg' := hermitianDualGenPoly_dvd_X_pow_sub_one σ hg
  have hflip : ∀ u v : Fin n → E,
      (∑ i : Fin n, u i * σ (v i) = 0) ↔ (∑ i : Fin n, v i * σ (u i) = 0) := fun u v ↦ by
    have hmap : σ (∑ i : Fin n, u i * σ (v i)) = ∑ i : Fin n, v i * σ (u i) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, hσ, mul_comm]
    rw [← hmap, map_eq_zero_iff σ σ.injective]
  rw [show (∀ a b : E[X],
      ∑ i : Fin n, modCyclicWord n (a * f) i * σ (modCyclicWord n (b * g) i) = 0) ↔
      ∀ a : E[X], modCyclicWord n (a * f) ∈
        (σ.involutiveRingEquiv hσ).galoisDual (cyclicCodeOfGenPoly n g) by
    simp only [RingEquiv.mem_galoisDual, RingHom.involutiveRingEquiv_apply]
    refine ⟨fun h a v hv ↦ ?_, fun h a b ↦ (hflip _ _).mp ?_⟩
    · obtain ⟨b, rfl⟩ := (mem_cyclicCodeOfGenPoly_iff_exists_modCyclicWord hg).mp hv
      exact (hflip _ _).mp (h a b)
    · exact h a (modCyclicWord n (b * g)) (modCyclicWord_mul_mem_cyclicCodeOfGenPoly hg b),
    galoisDual_cyclicCodeOfGenPoly_eq hσ hg]
  simp_rw [show ∀ a : E[X], modCyclicWord n (a * f) ∈
      cyclicCodeOfGenPoly n (hermitianDualGenPoly σ n g) ↔ hermitianDualGenPoly σ n g ∣ a * f by
    intro a; rw [mem_cyclicCodeOfGenPoly, codewordToPoly_modCyclicWord,
      EuclideanDomain.mod_eq_sub_mul_div]
    refine ⟨fun hd ↦ ?_, fun hd ↦ dvd_sub hd (dvd_mul_of_dvd_left hg' _)⟩
    have hadd := dvd_add hd (dvd_mul_of_dvd_left hg' (a * f / (X ^ n - 1)))
    rwa [sub_add_cancel] at hadd]
  exact ⟨fun h ↦ by simpa only [one_mul] using h 1, fun hd a ↦ dvd_mul_of_dvd_right hd a⟩

/-- When `n ≠ 0`, `σ` is involutive, and `f, g ∣ X ^ n - 1`,
`(∀ a b : E[X], ∑ i, modCyclicWord n (a * f) i * σ (modCyclicWord n (b * g) i) = 0)`
iff `hermitianDualGenPoly σ n g ∣ f ∧ hermitianDualGenPoly σ n f ∣ g`. -/
theorem forall_sum_modCyclicWord_mul_eq_zero_iff_dvd_and_dvd {σ : E →+* E}
    (hσ : Function.Involutive σ) {n : ℕ} [NeZero n] {f g : E[X]}
    (hf : f ∣ X ^ n - 1) (hg : g ∣ X ^ n - 1) :
    (∀ a b : E[X], ∑ i : Fin n, modCyclicWord n (a * f) i * σ (modCyclicWord n (b * g) i) = 0) ↔
      hermitianDualGenPoly σ n g ∣ f ∧ hermitianDualGenPoly σ n f ∣ g := by
  rw [forall_sum_modCyclicWord_mul_eq_zero_iff_dvd hσ f hg,
    hermitianDualGenPoly_dvd_iff hσ hf hg, and_self]

end HermitianDualGenPoly

/-! ### Cyclotomic cosets, defining sets, skew-symmetric cosets, and skew-asymmetric pairs -/

section CyclotomicCosets

/-- The **defining set** of `g : E[X]` at `ζ : K` modulo `n`:
`{i : ZMod n | aeval (ζ ^ i.val) g = 0}`. -/
noncomputable def cyclicDefiningSet {E K : Type*} [CommSemiring E] [Semiring K] [Algebra E K]
    (ζ : K) (n : ℕ) [NeZero n] (g : E[X]) : Finset (ZMod n) :=
  let _ := Classical.decEq K; Finset.univ.filter fun i : ZMod n ↦ aeval (ζ ^ i.val) g = 0

theorem cyclicDefiningSet_def {E K : Type*} [CommSemiring E] [Semiring K] [Algebra E K]
    (ζ : K) (n : ℕ) [NeZero n] (g : E[X]) :
    cyclicDefiningSet ζ n g =
      let _ := Classical.decEq K
      Finset.univ.filter fun i : ZMod n ↦ aeval (ζ ^ i.val) g = 0 := (rfl)

@[simp, grind =] theorem mem_cyclicDefiningSet {E K : Type*} [CommSemiring E] [Semiring K]
    [Algebra E K] {ζ : K} {n : ℕ} [NeZero n] {g : E[X]} {i : ZMod n} :
    i ∈ cyclicDefiningSet ζ n g ↔ aeval (ζ ^ i.val) g = 0 := by
  let _ := Classical.decEq K; rw [cyclicDefiningSet_def]; simp

theorem cyclicDefiningSet_subset_of_dvd {E K : Type*} [CommSemiring E] [Semiring K] [Algebra E K]
    (ζ : K) (n : ℕ) [NeZero n] {f g : E[X]} (h : f ∣ g) :
    cyclicDefiningSet ζ n f ⊆ cyclicDefiningSet ζ n g := fun _ hi ↦
  mem_cyclicDefiningSet.mpr (aeval_eq_zero_of_dvd_aeval_eq_zero h (mem_cyclicDefiningSet.mp hi))

/-- A `q^2`-cyclotomic coset of `i : ZMod n` is **skew-symmetric** when
`-(q : ZMod n) * i ∈ ZMod.cyclotomicCoset n (q ^ 2) i`. -/
def IsSkewSymmetricCoset (n q : ℕ) (i : ZMod n) : Prop :=
  -(q : ZMod n) * i ∈ ZMod.cyclotomicCoset n (q ^ 2) i

theorem isSkewSymmetricCoset_def (n q : ℕ) (i : ZMod n) :
    IsSkewSymmetricCoset n q i ↔ -(q : ZMod n) * i ∈ ZMod.cyclotomicCoset n (q ^ 2) i := Iff.rfl

theorem isSkewSymmetricCoset_iff {n q : ℕ} [NeZero n] {i : ZMod n} :
    IsSkewSymmetricCoset n q i ↔
      ∃ k : ℕ, ((q ^ 2 : ℕ) : ZMod n) ^ k * i = -(q : ZMod n) * i := by
  rw [isSkewSymmetricCoset_def, ZMod.mem_cyclotomicCoset]
  exact exists_congr fun k ↦ by rw [mul_comm i, eq_comm]

/-- Elements `i, j : ZMod n` represent a **skew-asymmetric pair** of `q^2`-cyclotomic cosets when
`i` does not generate a skew-symmetric `q^2`-coset and the `q^2`-coset of `-(q : ZMod n) * i`
equals that of `j`. -/
def IsSkewAsymmetricPair (n q : ℕ) (i j : ZMod n) : Prop :=
  ¬ IsSkewSymmetricCoset n q i ∧
    ZMod.cyclotomicCoset n (q ^ 2) (-(q : ZMod n) * i) = ZMod.cyclotomicCoset n (q ^ 2) j

theorem isSkewAsymmetricPair_def (n q : ℕ) (i j : ZMod n) :
    IsSkewAsymmetricPair n q i j ↔
      ¬ IsSkewSymmetricCoset n q i ∧
        ZMod.cyclotomicCoset n (q ^ 2) (-(q : ZMod n) * i) =
          ZMod.cyclotomicCoset n (q ^ 2) j := Iff.rfl

@[simp, grind =] theorem isSkewAsymmetricPair_iff {n q : ℕ} {i j : ZMod n} :
    IsSkewAsymmetricPair n q i j ↔
      ¬ IsSkewSymmetricCoset n q i ∧
        ZMod.cyclotomicCoset n (q ^ 2) (-(q : ZMod n) * i) =
          ZMod.cyclotomicCoset n (q ^ 2) j := Iff.rfl

/-- When `Nat.Coprime n q`, `IsSkewAsymmetricPair n q` is symmetric. -/
theorem IsSkewAsymmetricPair.symm {n q : ℕ} [NeZero n] (hcop : Nat.Coprime n q)
    {i j : ZMod n} (h : IsSkewAsymmetricPair n q i j) : IsSkewAsymmetricPair n q j i := by
  rcases h with ⟨hnot, heq⟩; have hcop2 : (q ^ 2).Coprime n := hcop.symm.pow_left 2
  obtain ⟨k, hk⟩ := ZMod.mem_cyclotomicCoset.mp
    (heq.symm ▸ ZMod.self_mem_cyclotomicCoset n (q ^ 2) j)
  have hqj_mem : -(q : ZMod n) * j ∈ ZMod.cyclotomicCoset n (q ^ 2) i :=
    ZMod.mem_cyclotomicCoset.mpr ⟨k + 1, by rw [hk, pow_succ]; push_cast; ring⟩
  have heq' : ZMod.cyclotomicCoset n (q ^ 2) (-(q : ZMod n) * j) =
      ZMod.cyclotomicCoset n (q ^ 2) i :=
    ZMod.cyclotomicCoset_eq_of_mem hcop2 hqj_mem
  refine ⟨fun hskew_j ↦ hnot ((isSkewSymmetricCoset_def n q i).mpr ?_), heq'⟩
  have hji : ZMod.cyclotomicCoset n (q ^ 2) (-(q : ZMod n) * i) =
      ZMod.cyclotomicCoset n (q ^ 2) i :=
    heq.trans ((ZMod.cyclotomicCoset_eq_of_mem hcop2 hskew_j).symm.trans heq')
  exact hji ▸ ZMod.self_mem_cyclotomicCoset n (q ^ 2) (-(q : ZMod n) * i)

/-- When `Nat.Coprime n q`, `IsSkewAsymmetricPair n q i j ↔ IsSkewAsymmetricPair n q j i`. -/
theorem isSkewAsymmetricPair_comm {n q : ℕ} [NeZero n] (hcop : Nat.Coprime n q) {i j : ZMod n} :
    IsSkewAsymmetricPair n q i j ↔ IsSkewAsymmetricPair n q j i :=
  ⟨fun h ↦ h.symm hcop, fun h ↦ h.symm hcop⟩

/-- For any `T : Finset (ZMod n)` closed under `q^2`-cyclotomic cosets, `T` is disjoint from its
`-(q : ZMod n) * ·` image iff `T` contains no `i` with `IsSkewSymmetricCoset n q i` and no
`i, j ∈ T` forming `IsSkewAsymmetricPair n q i j`. -/
theorem disjoint_image_neg_mul_iff_of_cyclotomicCoset_subset {n q : ℕ} [NeZero n]
    {T : Finset (ZMod n)} (hT : ∀ i ∈ T, ZMod.cyclotomicCoset n (q ^ 2) i ⊆ T) :
    Disjoint T (Finset.image (fun j : ZMod n ↦ -(q : ZMod n) * j) T) ↔
      (∀ i ∈ T, ¬ IsSkewSymmetricCoset n q i) ∧
        ∀ i ∈ T, ∀ j ∈ T, ¬ IsSkewAsymmetricPair n q i j := by
  rw [Finset.disjoint_left]
  refine ⟨fun hdisj ↦ ⟨fun i hi hskew ↦ hdisj (hT i hi hskew) (Finset.mem_image.mpr ⟨i, hi, rfl⟩),
    fun i hi j hj hasym ↦ ?_⟩, fun ⟨hno_sym, hno_asym⟩ x hxT hxim ↦ ?_⟩
  · exact hdisj (hT j hj (hasym.2 ▸ ZMod.self_mem_cyclotomicCoset n (q ^ 2) (-(q : ZMod n) * i)))
      (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
  · obtain ⟨i, hiT, rfl⟩ := Finset.mem_image.mp hxim
    exact hno_asym i hiT (-(q : ZMod n) * i) hxT ⟨hno_sym i hiT, rfl⟩

/-- Any skew-symmetric `q^2`-cyclotomic coset contained in `cyclicDefiningSet ζ n g` prevents
`cyclicDefiningSet ζ n g` from being disjoint from its `-(q : ZMod n) * ·` image. -/
theorem not_disjoint_cyclicDefiningSet_of_isSkewSymmetricCoset {E K : Type*} [CommSemiring E]
    [Semiring K] [Algebra E K] (ζ : K) {n q : ℕ} [NeZero n] (g : E[X]) {i : ZMod n}
    (hskew : IsSkewSymmetricCoset n q i)
    (hsub : (ZMod.cyclotomicCoset n (q ^ 2) i : Set (ZMod n)) ⊆ cyclicDefiningSet ζ n g) :
    ¬ Disjoint (cyclicDefiningSet ζ n g)
        (Finset.image (fun j : ZMod n ↦ -(q : ZMod n) * j) (cyclicDefiningSet ζ n g)) := by
  intro hdisj; have hi := hsub (Finset.mem_coe.mpr (ZMod.self_mem_cyclotomicCoset n (q ^ 2) i))
  exact Finset.disjoint_left.mp hdisj (hsub (Finset.mem_coe.mpr hskew))
    (Finset.mem_image.mpr ⟨i, hi, rfl⟩)

/-- Any skew-asymmetric pair of `q^2`-cyclotomic cosets both contained in `cyclicDefiningSet ζ n g`
prevents `cyclicDefiningSet ζ n g` from being disjoint from its `-(q : ZMod n) * ·` image. -/
theorem not_disjoint_cyclicDefiningSet_of_isSkewAsymmetricPair {E K : Type*} [CommSemiring E]
    [Semiring K] [Algebra E K] (ζ : K) {n q : ℕ} [NeZero n] (g : E[X]) {i j : ZMod n}
    (hasym : IsSkewAsymmetricPair n q i j)
    (hi : (ZMod.cyclotomicCoset n (q ^ 2) i : Set (ZMod n)) ⊆ cyclicDefiningSet ζ n g)
    (hj : (ZMod.cyclotomicCoset n (q ^ 2) j : Set (ZMod n)) ⊆ cyclicDefiningSet ζ n g) :
    ¬ Disjoint (cyclicDefiningSet ζ n g)
        (Finset.image (fun k : ZMod n ↦ -(q : ZMod n) * k) (cyclicDefiningSet ζ n g)) := by
  intro hdisj; have hi_mem := hi (Finset.mem_coe.mpr (ZMod.self_mem_cyclotomicCoset n (q ^ 2) i))
  have hqi_mem : -(q : ZMod n) * i ∈ ZMod.cyclotomicCoset n (q ^ 2) j :=
    hasym.2 ▸ ZMod.self_mem_cyclotomicCoset n (q ^ 2) (-(q : ZMod n) * i)
  exact Finset.disjoint_left.mp hdisj (hj (Finset.mem_coe.mpr hqi_mem))
    (Finset.mem_image.mpr ⟨i, hi_mem, rfl⟩)

section QuadraticInvolutionDefiningSet

private lemma X_pow_sub_one_eq_prod_zmod {K : Type*} [Field K] {n : ℕ} [NeZero n]
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    (X ^ n - 1 : K[X]) = ∏ z : ZMod n, (X - C (ζ ^ z.val)) := by
  have hpow_inj : Function.Injective (fun z : ZMod n ↦ ζ ^ z.val) :=
    fun a b hab ↦ ZMod.val_injective n (hζ.pow_inj a.val_lt b.val_lt hab)
  have hmon : (∏ z : ZMod n, (X - C (ζ ^ z.val))).Monic :=
    monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hdeg : (∏ z : ZMod n, (X - C (ζ ^ z.val))).natDegree = n := by
    rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]; simp_rw [natDegree_X_sub_C]; simp
  obtain ⟨q, hq⟩ : (∏ z : ZMod n, (X - C (ζ ^ z.val))) ∣ (X ^ n - 1 : K[X]) := by
    refine Finset.prod_dvd_of_coprime (fun _ _ _ _ hab ↦
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
        (sub_ne_zero.mpr (hpow_inj.ne hab)))) fun z _ ↦ ?_
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, eval_one, ← pow_mul, mul_comm,
      pow_mul, hζ.pow_eq_one, one_pow, sub_self]
  have hq0 : q ≠ 0 := fun h0 ↦ X_pow_sub_one_ne_zero_of_neZero (by simpa [h0] using hq)
  have hq_deg : q.natDegree = 0 := by
    have hd := congrArg natDegree hq
    rw [← C_1, natDegree_X_pow_sub_C, natDegree_mul hmon.ne_zero hq0, hdeg] at hd; omega
  have hmon1 : (X ^ n - 1 : K[X]).Monic := by
    simpa only [C_1] using monic_X_pow_sub_C (1 : K) (NeZero.ne n)
  have hq_lc : q.leadingCoeff = 1 := by
    have hlc := congrArg leadingCoeff hq
    rw [hmon1.leadingCoeff, leadingCoeff_mul, hmon.leadingCoeff, one_mul] at hlc; exact hlc.symm
  rw [hq, Polynomial.eq_C_of_natDegree_eq_zero hq_deg,
    show C (q.coeff 0) = 1 by simpa [Polynomial.leadingCoeff, hq_deg] using congrArg C hq_lc,
    mul_one]

private lemma aeval_pow_eq_pow_of_quadraticInvolution {E K : Type*} [Field E] [Finite E]
    {σ : E →+* E} [hσ : FiniteField.IsQuadraticInvolution σ] [Field K] [Algebra E K]
    (h : E[X]) (y : K) :
    (aeval y (h.map σ)) ^ Nat.card (σ.eqLocusField (RingHom.id E)) =
      aeval (y ^ Nat.card (σ.eqLocusField (RingHom.id E))) h := by
  let F₀ := σ.eqLocusField (RingHom.id E); let _ := Fintype.ofFinite F₀
  obtain ⟨p, _, d, hp, hcard⟩ := FiniteField.card' F₀
  have : Fact p.Prime := ⟨hp⟩; have hcharE : CharP E p := charP_of_injective_algebraMap' F₀ p
  have hcharK : CharP K p := charP_of_injective_algebraMap' E p
  set q : ℕ := Nat.card F₀; have hq_eq : q = p ^ (d : ℕ) := Nat.card_eq_fintype_card.trans hcard
  let φ : K →+* K := iterateFrobenius K p d
  have hφ : ∀ z : K, φ z = z ^ q := fun z ↦ by
    change (iterateFrobenius K p d) z = z ^ q; rw [iterateFrobenius_def, hq_eq]
  have hcomp : φ.comp ((algebraMap E K).comp σ) = algebraMap E K := by
    ext c; rw [RingHom.comp_apply, RingHom.comp_apply, hφ, ← map_pow,
      ← hσ.apply_eq_pow_natCard_eqLocusField (σ c), hσ.involutive c]
  calc (aeval y (h.map σ)) ^ q = φ (eval₂ (algebraMap E K) y (h.map σ)) := (hφ _).symm
    _ = eval₂ (φ.comp ((algebraMap E K).comp σ)) (φ y) h := by rw [eval₂_map, Polynomial.hom_eval₂]
    _ = aeval (y ^ q) h := by rw [hcomp, hφ]; rfl

private lemma aeval_pow_card_eq_zero_of_aeval_eq_zero {E K : Type*} [Field E] [Finite E]
    [Field K] [Algebra E K] (h : E[X]) (y : K) (hy : aeval y h = 0) :
    aeval (y ^ Nat.card E) h = 0 := by
  let _ := Fintype.ofFinite E; obtain ⟨p, _, d, hp, hcard⟩ := FiniteField.card' E
  have : Fact p.Prime := ⟨hp⟩; have hcharK : CharP K p := charP_of_injective_algebraMap' E p
  have hE_eq : Nat.card E = p ^ (d : ℕ) := Nat.card_eq_fintype_card.trans hcard
  let φ : K →+* K := iterateFrobenius K p d
  have hφ : ∀ z : K, φ z = z ^ Nat.card E := fun z ↦ by
    change (iterateFrobenius K p d) z = z ^ Nat.card E; rw [iterateFrobenius_def, hE_eq]
  have hcomp : φ.comp (algebraMap E K) = algebraMap E K := by
    ext c; rw [RingHom.comp_apply, hφ, ← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]
  calc aeval (y ^ Nat.card E) h = eval₂ (φ.comp (algebraMap E K)) (φ y) h := by
        rw [hcomp, hφ]; rfl
    _ = φ (aeval y h) := (Polynomial.hom_eval₂ h (algebraMap E K) φ y).symm
    _ = 0 := by rw [hy, map_zero]

/-- For finite `E` with `FiniteField.IsQuadraticInvolution σ`, `q = Nat.card (σ.eqLocusField id)`,
`ζ : K` with `ζ ^ n = 1`, and `g : E[X]`, every `q^2`-cyclotomic coset of an element of
`cyclicDefiningSet ζ n g` is contained in `cyclicDefiningSet ζ n g`. -/
theorem cyclotomicCoset_subset_cyclicDefiningSet {E K : Type*} [Field E] [Finite E]
    {σ : E →+* E} [hσ : FiniteField.IsQuadraticInvolution σ] [Field K] [Algebra E K]
    {n : ℕ} [NeZero n] {ζ : K} (hζ : ζ ^ n = 1) (g : E[X]) {i : ZMod n}
    (hi : i ∈ cyclicDefiningSet ζ n g) :
    (ZMod.cyclotomicCoset n (Nat.card (σ.eqLocusField (RingHom.id E)) ^ 2) i : Set (ZMod n)) ⊆
      cyclicDefiningSet ζ n g := by
  intro j hj; rw [Finset.mem_coe, ZMod.mem_cyclotomicCoset] at hj; obtain ⟨k, rfl⟩ := hj
  rw [Finset.mem_coe, mem_cyclicDefiningSet]
  have hpow_mul : ∀ (b : ℕ) (a : ZMod n), ζ ^ (((b : ZMod n) * a).val) = (ζ ^ a.val) ^ b := by
    intro b a; rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod, show ζ ^ (b * a.val % n) =
        ζ ^ (b * a.val) by
      conv_rhs => rw [← Nat.div_add_mod (b * a.val) n]
      rw [pow_add, pow_mul, hζ, one_pow, one_mul], mul_comm b, pow_mul]
  induction k with
  | zero => simpa using mem_cyclicDefiningSet.mp hi
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, mul_comm (i * _) _, hpow_mul]
    let y := ζ ^ (i * ((Nat.card (σ.eqLocusField (RingHom.id E)) ^ 2 : ℕ) : ZMod n) ^ k).val
    change aeval (y ^ (Nat.card (σ.eqLocusField (RingHom.id E)) ^ 2)) g = 0
    rw [← hσ.natCard_eq_natCard_eqLocusField_sq]
    exact aeval_pow_card_eq_zero_of_aeval_eq_zero g y ih

/-- For finite `E` with `FiniteField.IsQuadraticInvolution σ`, `q = Nat.card (σ.eqLocusField id)`,
`ζ : K` with `ζ ^ n = 1`, and `g : E[X]`, `cyclicDefiningSet ζ n g` is disjoint from its
`-(q : ZMod n) * ·` image iff it contains no `i` with `IsSkewSymmetricCoset n q i` and no `i, j`
forming `IsSkewAsymmetricPair n q i j`. -/
theorem disjoint_cyclicDefiningSet_iff {E K : Type*} [Field E] [Finite E]
    {σ : E →+* E} [FiniteField.IsQuadraticInvolution σ] [Field K] [Algebra E K]
    {n : ℕ} [NeZero n] {ζ : K} (hζ : ζ ^ n = 1) (g : E[X]) :
    Disjoint (cyclicDefiningSet ζ n g)
        (Finset.image (fun j : ZMod n ↦ -(Nat.card (σ.eqLocusField (RingHom.id E)) : ZMod n) * j)
          (cyclicDefiningSet ζ n g)) ↔
      (∀ i ∈ cyclicDefiningSet ζ n g,
        ¬ IsSkewSymmetricCoset n (Nat.card (σ.eqLocusField (RingHom.id E))) i) ∧
      (∀ i ∈ cyclicDefiningSet ζ n g, ∀ j ∈ cyclicDefiningSet ζ n g,
        ¬ IsSkewAsymmetricPair n (Nat.card (σ.eqLocusField (RingHom.id E))) i j) :=
  disjoint_image_neg_mul_iff_of_cyclotomicCoset_subset fun _ hi ↦
    Finset.coe_subset.mp (cyclotomicCoset_subset_cyclicDefiningSet hζ g hi)

/-- For finite `E` with `FiniteField.IsQuadraticInvolution σ`, `q = Nat.card (σ.eqLocusField id)`,
`IsPrimitiveRoot ζ n` in `K`, and `g ∣ X ^ n - 1`:
`j ∈ cyclicDefiningSet ζ n (hermitianDualGenPoly σ n g)` iff
`-(q : ZMod n) * j ∉ cyclicDefiningSet ζ n g`. -/
theorem mem_cyclicDefiningSet_hermitianDualGenPoly_iff {E K : Type*} [Field E] [Finite E]
    {σ : E →+* E} [hσ : FiniteField.IsQuadraticInvolution σ] [Field K] [Algebra E K]
    {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) {g : E[X]}
    (hg : g ∣ X ^ n - 1) (j : ZMod n) :
    j ∈ cyclicDefiningSet ζ n (hermitianDualGenPoly σ n g) ↔
      -(Nat.card (σ.eqLocusField (RingHom.id E)) : ZMod n) * j ∉ cyclicDefiningSet ζ n g := by
  set q : ℕ := Nat.card (σ.eqLocusField (RingHom.id E)); set h : E[X] := (X ^ n - 1) / g
  have hmul := EuclideanDomain.mul_div_cancel' (ne_zero_of_dvd_X_pow_sub_one hg) hg
  have hrev0 : (h.map σ).reverse ≠ 0 :=
    reverse_eq_zero.not.mpr (Polynomial.map_ne_zero (div_ne_zero_of_dvd_X_pow_sub_one hg))
  have hz0 : ζ ^ j.val ≠ 0 := pow_ne_zero _ (hζ.ne_zero (NeZero.ne n))
  have hq_pos : 0 < q := lt_trans Nat.zero_lt_one
    (FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := σ))
  have hcompl : aeval (ζ ^ ((-(q : ZMod n) * j).val)) h = 0 ↔
      aeval (ζ ^ ((-(q : ZMod n) * j).val)) g ≠ 0 := by
    set w := ζ ^ ((-(q : ZMod n) * j).val)
    have hprod : aeval w g * aeval w h = 0 := by
      rw [← map_mul, hmul, map_sub, map_pow, aeval_X, map_one, ← pow_mul, mul_comm, pow_mul,
        hζ.pow_eq_one, one_pow, sub_self]
    refine ⟨fun hw_h hw_g ↦ ?_, fun hw_g ↦ (mul_eq_zero.mp hprod).resolve_left hw_g⟩
    have hsq : (X - C w) ^ 2 ∣ (X ^ n - 1 : K[X]) := by
      rw [sq, show (X ^ n - 1 : K[X]) = (X ^ n - 1 : E[X]).map (algebraMap E K) by simp,
        ← hmul, Polynomial.map_mul]
      exact mul_dvd_mul (dvd_iff_isRoot.mpr (by simpa [IsRoot.def, aeval_def] using hw_g))
        (dvd_iff_isRoot.mpr (by simpa [IsRoot.def, aeval_def] using hw_h))
    set z0 : ZMod n := -(q : ZMod n) * j
    rw [X_pow_sub_one_eq_prod_zmod hζ, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ z0),
      sq, mul_dvd_mul_iff_left (X_sub_C_ne_zero w)] at hsq
    obtain ⟨z1, hz1_mem, hz1_eval⟩ := Finset.prod_eq_zero_iff.mp (by
      simpa only [IsRoot.def, eval_prod] using dvd_iff_isRoot.mp hsq)
    exact (Finset.mem_erase.mp hz1_mem).1 (ZMod.val_injective n (hζ.pow_inj z1.val_lt z0.val_lt
      (by rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hz1_eval; exact hz1_eval.symm)))
  let _ : Invertible (ζ ^ j.val)⁻¹ := ⟨ζ ^ j.val, mul_inv_cancel₀ hz0, inv_mul_cancel₀ hz0⟩
  have hinv : ⅟((ζ ^ j.val)⁻¹) = ζ ^ j.val := rfl
  rw [mem_cyclicDefiningSet, mem_cyclicDefiningSet, hermitianDualGenPoly_def, aeval_mul, aeval_C,
    mul_eq_zero, or_iff_left ((_root_.map_ne_zero _).mpr
      (inv_ne_zero (leadingCoeff_ne_zero.mpr hrev0))),
    show aeval (ζ ^ j.val) ((h.map σ).reverse) = 0 ↔ aeval (ζ ^ j.val)⁻¹ (h.map σ) = 0 by
      simpa only [aeval_def, hinv] using
        eval₂_reverse_eq_zero_iff (algebraMap E K) (ζ ^ j.val)⁻¹ (h.map σ),
    show aeval (ζ ^ j.val)⁻¹ (h.map σ) = 0 ↔ aeval ((ζ ^ j.val)⁻¹ ^ q) h = 0 by
      rw [← pow_eq_zero_iff hq_pos.ne', aeval_pow_eq_pow_of_quadraticInvolution h (ζ ^ j.val)⁻¹],
    inv_pow_eq_pow_neg_mul_val_of_isPrimitiveRoot hζ q j, hcompl]

/-- **Cyclotomic coset criterion for cyclic Hermitian dual-containment**: for finite `E` with
`FiniteField.IsQuadraticInvolution σ`, `q = Nat.card (σ.eqLocusField id)`, `IsPrimitiveRoot ζ n` in
`K`, and `g ∣ X ^ n - 1`, disjointness of `cyclicDefiningSet ζ n g` from its `-(q : ZMod n) * ·`
image is equivalent to `g ∣ hermitianDualGenPoly σ n g`. -/
theorem dvd_hermitianDualGenPoly_iff_disjoint_cyclicDefiningSet {E K : Type*} [Field E] [Finite E]
    {σ : E →+* E} [hσ : FiniteField.IsQuadraticInvolution σ] [Field K] [Algebra E K]
    {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) {g : E[X]} (hg : g ∣ X ^ n - 1) :
    Disjoint (cyclicDefiningSet ζ n g)
        (Finset.image (fun i : ZMod n ↦ -(Nat.card (σ.eqLocusField (RingHom.id E)) : ZMod n) * i)
          (cyclicDefiningSet ζ n g)) ↔
      g ∣ hermitianDualGenPoly σ n g := by
  set q : ℕ := Nat.card (σ.eqLocusField (RingHom.id E))
  rw [show Disjoint (cyclicDefiningSet ζ n g)
        (Finset.image (fun i : ZMod n ↦ -(q : ZMod n) * i) (cyclicDefiningSet ζ n g)) ↔
      cyclicDefiningSet ζ n g ⊆ cyclicDefiningSet ζ n (hermitianDualGenPoly σ n g) by
    rw [Finset.disjoint_left]; refine ⟨fun hdisj i hi ↦ ?_, fun hsub x hx hx_im ↦ ?_⟩
    · rw [mem_cyclicDefiningSet_hermitianDualGenPoly_iff hζ hg]
      exact fun hmem ↦ hdisj hmem (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx_im
      exact (mem_cyclicDefiningSet_hermitianDualGenPoly_iff hζ hg i).mp (hsub hi) hx]
  refine ⟨fun hsub ↦ ?_, fun hdvd ↦ cyclicDefiningSet_subset_of_dvd ζ n hdvd⟩
  rw [← Polynomial.map_dvd_map' (algebraMap E K)]
  have hg_dvd_prod : g.map (algebraMap E K) ∣ ∏ z : ZMod n, (X - C (ζ ^ z.val)) := by
    rw [← X_pow_sub_one_eq_prod_zmod hζ,
      show (X ^ n - 1 : K[X]) = (X ^ n - 1 : E[X]).map (algebraMap E K) by simp]
    exact Polynomial.map_dvd (algebraMap E K) hg
  have hpow_inj : Function.Injective (fun z : ZMod n ↦ ζ ^ z.val) :=
    fun u v huv ↦ ZMod.val_injective n (hζ.pow_inj u.val_lt v.val_lt huv)
  have hprod_def_dvd : (∏ z ∈ cyclicDefiningSet ζ n g, (X - C (ζ ^ z.val))) ∣
      (hermitianDualGenPoly σ n g).map (algebraMap E K) := by
    refine Finset.prod_dvd_of_coprime (fun _ _ _ _ hab ↦
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
        (sub_ne_zero.mpr (hpow_inj.ne hab)))) fun z hz ↦ ?_
    rw [dvd_iff_isRoot, IsRoot.def, eval_map, ← aeval_def]; exact mem_cyclicDefiningSet.mp (hsub hz)
  have hg_dvd_def :
      g.map (algebraMap E K) ∣ ∏ z ∈ cyclicDefiningSet ζ n g, (X - C (ζ ^ z.val)) := by
    classical
    rw [← Finset.prod_mul_prod_compl (cyclicDefiningSet ζ n g) (fun z : ZMod n ↦ X - C (ζ ^ z.val))]
      at hg_dvd_prod
    refine IsRelPrime.dvd_of_dvd_mul_right
      (IsCoprime.isRelPrime (IsCoprime.prod_right fun z hz ↦ ?_)) hg_dvd_prod
    have hnot : ¬ (g.map (algebraMap E K)).IsRoot (ζ ^ z.val) := fun h0 ↦
      (Finset.mem_compl.mp hz) (mem_cyclicDefiningSet.mpr
        (by simpa [IsRoot.def, aeval_def] using h0))
    exact ((irreducible_X_sub_C (ζ ^ z.val)).coprime_iff_not_dvd.mpr
      (mt dvd_iff_isRoot.mp hnot)).symm
  exact hg_dvd_def.trans hprod_def_dvd

/-- Under the hypotheses of `dvd_hermitianDualGenPoly_iff_disjoint_cyclicDefiningSet`,
`(σ.involutiveRingEquiv hσ.involutive).galoisDual (cyclicCodeOfGenPoly n g) ≤
  cyclicCodeOfGenPoly n g` iff `cyclicDefiningSet ζ n g` is disjoint from its `-q · ·` image. -/
theorem galoisDual_cyclicCodeOfGenPoly_le_iff_disjoint_cyclicDefiningSet {E K : Type*} [Field E]
    [Finite E] {σ : E →+* E} [hσ : FiniteField.IsQuadraticInvolution σ] [Field K] [Algebra E K]
    {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) {g : E[X]} (hg : g ∣ X ^ n - 1) :
    (σ.involutiveRingEquiv hσ.involutive).galoisDual (cyclicCodeOfGenPoly n g) ≤
        cyclicCodeOfGenPoly n g ↔
      Disjoint (cyclicDefiningSet ζ n g)
        (Finset.image (fun i : ZMod n ↦ -(Nat.card (σ.eqLocusField (RingHom.id E)) : ZMod n) * i)
          (cyclicDefiningSet ζ n g)) := by
  rw [galoisDual_cyclicCodeOfGenPoly_eq hσ.involutive hg,
    cyclicCodeOfGenPoly_le_iff_dvd (hermitianDualGenPoly_dvd_X_pow_sub_one σ hg) hg,
    dvd_hermitianDualGenPoly_iff_disjoint_cyclicDefiningSet hζ hg]

/-- If `Nat.Coprime n (Nat.card (σ.eqLocusField id))` (`n ≠ 0`) for `σ : E →+* E` on a finite
field `E`, then `X ^ n - 1 : E[X]` is separable and `(X ^ n - 1 : E[X]).SplittingField` contains a
primitive `n`-th root of unity. -/
theorem exists_isPrimitiveRoot_splittingField_of_coprime {E : Type*} [Field E] [Finite E]
    {σ : E →+* E} {n : ℕ} [NeZero n]
    (hcop : Nat.Coprime n (Nat.card (σ.eqLocusField (RingHom.id E)))) :
    (X ^ n - 1 : E[X]).Separable ∧
      ∃ ζ : (X ^ n - 1 : E[X]).SplittingField, IsPrimitiveRoot ζ n := by
  let F₀ := σ.eqLocusField (RingHom.id E); let _ := Fintype.ofFinite F₀
  obtain ⟨p, _, d, hp, hcard⟩ := FiniteField.card' F₀
  have hcharE : CharP E p := charP_of_injective_algebraMap' F₀ p
  have hndvd : ¬ p ∣ n := fun hpn ↦ hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpn
    (by rw [Nat.card_eq_fintype_card, hcard]; exact dvd_pow_self p d.pos.ne'))
  have hnE : (n : E) ≠ 0 := mt (CharP.cast_eq_zero_iff E p n).mp hndvd
  refine ⟨X_pow_sub_one_separable_iff.mpr hnE, ?_⟩; let K := (X ^ n - 1 : E[X]).SplittingField
  have hnK : (n : K) ≠ 0 := by
    rw [← map_natCast (algebraMap E K)]; exact (_root_.map_ne_zero (algebraMap E K)).mpr hnE
  have hsplitK : (X ^ n - 1 : K[X]).Splits := by
    rw [show (X ^ n - 1 : K[X]) = (X ^ n - 1 : E[X]).map (algebraMap E K) by simp]
    exact SplittingField.splits _
  have hnodup : (nthRoots n (1 : K)).Nodup := by
    simpa only [nthRoots, map_one] using
      Polynomial.nodup_roots (X_pow_sub_one_separable_iff.mpr hnK)
  have hdegK : (X ^ n - (1 : K[X])).natDegree = n := by
    have h1 : (X ^ n - C (1 : K)).natDegree = n := natDegree_X_pow_sub_C (1 : K)
    simpa only [C_1] using h1
  have hcard_roots : (nthRoots n (1 : K)).card = n := by
    rw [nthRoots, map_one, ← hsplitK.natDegree_eq_card_roots, hdegK]
  classical
  let e : {x : K // x ∈ nthRoots n (1 : K)} ≃ (nthRoots n (1 : K)).toFinset :=
    { toFun := fun x ↦ ⟨x.1, Multiset.mem_toFinset.mpr x.2⟩
      invFun := fun x ↦ ⟨x.1, Multiset.mem_toFinset.mp x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  refine card_rootsOfUnity_eq_iff_exists_isPrimitiveRoot.mp ?_
  rw [Nat.card_congr ((rootsOfUnityEquivNthRoots K n).trans e), Nat.card_eq_fintype_card,
    Fintype.card_coe, Multiset.toFinset_card_of_nodup hnodup, hcard_roots]

end QuadraticInvolutionDefiningSet

end CyclotomicCosets

/-! ### Row-circulant generator matrices of cyclic codes -/

section RowCirculant

private lemma cyclicShiftPerm_pow_symm_eq_sub {n : ℕ} [NeZero n] (r c : Fin n) :
    ((cyclicShiftPerm n) ^ (r : ℕ)).symm c = c - r := by
  symm; rw [Equiv.eq_symm_apply]; ext
  have hpow : ∀ (x : Fin n) (k : ℕ), (((cyclicShiftPerm n) ^ k) x : ℕ) = (x.1 + k) % n := by
    intro x k; induction k with
    | zero => simp [Nat.mod_eq_of_lt x.isLt]
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, cyclicShiftPerm_apply_val, ih, Nat.mod_add_mod,
        Nat.add_assoc]
  rw [hpow, show ((c - r : Fin n).1 + r.1) % n = ((c - r + r : Fin n) : ℕ) from rfl,
    sub_add_cancel]

private lemma cyclicShiftEquiv_pow_apply' {R : Type*} [Semiring R] (n k : ℕ) (v : Fin n → R)
    (i : Fin n) : ((cyclicShiftEquiv R n) ^ k) v i = v (((cyclicShiftPerm n) ^ k).symm i) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, cyclicShiftEquiv_apply, ih]; rfl

/-- The `r`-th row of `Matrix.rowCirculant v` equals `((cyclicShift R n) ^ (r : ℕ)) v`. -/
theorem rowCirculant_row {R : Type*} [Semiring R] {n : ℕ} (v : Fin n → R) (r : Fin n) :
    (Matrix.rowCirculant v).row r = ((cyclicShift R n) ^ (r : ℕ)) v := by
  rcases n with _ | m; · exact Fin.elim0 r
  · ext c; rw [Matrix.row_apply, Matrix.rowCirculant_apply, cyclicShift_pow_apply,
      cyclicShiftEquiv_pow_apply', cyclicShiftPerm_pow_symm_eq_sub]

/-- Over a field `F` (`n ≠ 0`), `(Matrix.rowCirculant v).generatedBy` equals
`cyclicCodeOfGenPoly n (EuclideanDomain.gcd (codewordToPoly v) (X ^ n - 1))`. -/
theorem generatedBy_rowCirculant_eq {F : Type*} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
    (v : Fin n → F) :
    (Matrix.rowCirculant v).generatedBy =
      cyclicCodeOfGenPoly n (EuclideanDomain.gcd (codewordToPoly v) (X ^ n - 1)) := by
  set g : F[X] := EuclideanDomain.gcd (codewordToPoly v) (X ^ n - 1)
  have hcyc := isCyclicCode_cyclicCodeOfGenPoly (EuclideanDomain.gcd_dvd_right (codewordToPoly v)
    (X ^ n - 1))
  have hpow_mem : ∀ k w, w ∈ cyclicCodeOfGenPoly n g →
      ((cyclicShift F n) ^ k) w ∈ cyclicCodeOfGenPoly n g := fun k w hw ↦ by
    induction k with
    | zero => simpa using hw
    | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact hcyc _ ih
  refine le_antisymm ?_ fun w hw ↦ ?_
  · rw [Matrix.generatedBy_le_iff]; intro r; rw [rowCirculant_row]
    exact hpow_mem r.1 v (mem_cyclicCodeOfGenPoly.mpr (EuclideanDomain.gcd_dvd_left _ _))
  · obtain ⟨q, hq⟩ := mem_cyclicCodeOfGenPoly.mp hw
    have hbez := EuclideanDomain.gcd_eq_gcd_ab (codewordToPoly v) (X ^ n - 1)
    set a := q * EuclideanDomain.gcdA (codewordToPoly v) (X ^ n - 1)
    have hmod_eq : w = modCyclicWord n (a * codewordToPoly v) := by
      rw [← modCyclicWord_codewordToPoly n w, hq, ← sub_eq_zero, ← modCyclicWord_sub,
        modCyclicWord_eq_zero_iff_dvd]
      refine ⟨EuclideanDomain.gcdB (codewordToPoly v) (X ^ n - 1) * q, ?_⟩
      calc g * q - a * codewordToPoly v
          = (codewordToPoly v * EuclideanDomain.gcdA (codewordToPoly v) (X ^ n - 1) +
              (X ^ n - 1) * EuclideanDomain.gcdB (codewordToPoly v) (X ^ n - 1)) * q -
              (q * EuclideanDomain.gcdA (codewordToPoly v) (X ^ n - 1)) * codewordToPoly v := by
            rw [← hbez]
        _ = (X ^ n - 1) * (EuclideanDomain.gcdB (codewordToPoly v) (X ^ n - 1) * q) := by ring
    rw [hmod_eq, show a = ∑ k ∈ Finset.range (a.natDegree + 1), C (a.coeff k) * X ^ k by
      simpa only [← C_mul_X_pow_eq_monomial] using a.as_sum_range' (a.natDegree + 1)
        (Nat.lt_succ_self _)]
    induction (Finset.range (a.natDegree + 1)) using Finset.induction_on with
    | empty => simp
    | @insert k s hks ih =>
      rw [Finset.sum_insert hks, add_mul, modCyclicWord_add]; refine Submodule.add_mem _ ?_ ih
      rw [mul_assoc, modCyclicWord_C_mul, modCyclicWord_X_pow_mul, modCyclicWord_codewordToPoly]
      refine Submodule.smul_mem _ (a.coeff k) ?_
      have hpow_mod : ((cyclicShift F n) ^ k) v = ((cyclicShift F n) ^ (k % n)) v := by
        conv_lhs => rw [← Nat.div_add_mod k n, pow_add, mul_apply_eq_comp]
        rw [show ((cyclicShift F n) ^ (n * (k / n))) (((cyclicShift F n) ^ (k % n)) v) =
            ((cyclicShift F n) ^ (k % n)) v by
          rw [cyclicShift_pow_apply, pow_mul, cyclicShiftEquiv_pow_self, one_pow]; rfl]
      let r : Fin n := ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩
      rw [hpow_mod, show k % n = (r : ℕ) from rfl, ← rowCirculant_row]
      exact Matrix.row_mem_generatedBy (Matrix.rowCirculant v) r

end RowCirculant

/-! ### Concrete positive and negative witnesses over `GaloisField 2 2` -/

section ConcreteWitnesses

private lemma galoisField_two_two_card : Nat.card (GaloisField 2 2) = 4 :=
  GaloisField.card 2 2 (by decide)

private lemma neg_eq_self_poly (p : (GaloisField 2 2)[X]) : -p = p := by
  ext k; simp [CharTwo.neg_eq]

private lemma deg_quad_tail_lt (b : GaloisField 2 2) :
    (C b * X + 1 : (GaloisField 2 2)[X]).degree < ((2 : ℕ) : WithBot ℕ) :=
  (degree_add_le _ _).trans_lt (max_lt
    ((degree_C_mul_X_le b).trans_lt (by decide)) (degree_one_le.trans_lt (by decide)))

private lemma monic_quad_gf4 (b : GaloisField 2 2) :
    (X ^ 2 + C b * X + 1 : (GaloisField 2 2)[X]).Monic := by
  simpa only [add_assoc] using (monic_X_pow 2).add_of_left
    (by simpa only [degree_X_pow] using deg_quad_tail_lt b)

private lemma natDegree_quad_gf4 (b : GaloisField 2 2) :
    (X ^ 2 + C b * X + 1 : (GaloisField 2 2)[X]).natDegree = 2 := by
  rw [add_assoc]; exact (natDegree_add_eq_left_of_degree_lt
    (by simpa only [degree_X_pow] using deg_quad_tail_lt b)).trans (natDegree_X_pow 2)

private lemma reverse_quad_symm (b : GaloisField 2 2) :
    (X ^ 2 + C b * X + 1 : (GaloisField 2 2)[X]).reverse = X ^ 2 + C b * X + 1 := by
  ext m; rw [coeff_reverse, natDegree_quad_gf4 b]
  rcases lt_or_ge 2 m with hm | hm; · rw [revAt_eq_self_of_lt hm]
  · interval_cases m <;> simp [revAt_le, coeff_X_pow, Polynomial.coeff_one]

/-- Positive cyclic Hermitian witness over `GaloisField 2 2` at length `5`:
`g₁ = X ^ 2 + C ω * X + 1` satisfies `g₁ ∣ hermitianDualGenPoly σ 5 g₁`, and `g₂ = (X - 1) * g₁`
generates a Hermitian self-orthogonal `[5, 2]` cyclic code. -/
theorem hermitian_cyclic_witness_five_galoisField_two_two :
    let σ := iterateFrobenius (GaloisField 2 2) 2 1
    let hσ : Function.Involutive σ :=
      (FiniteField.isQuadraticInvolution_frobenius_galoisField_two_two).involutive
    ∃ ω : GaloisField 2 2, ω ^ 2 + ω + 1 = 0 ∧
      let g₁ : (GaloisField 2 2)[X] := X ^ 2 + C ω * X + 1
      let g₂ : (GaloisField 2 2)[X] := (X - 1) * g₁
      g₁ ∣ X ^ 5 - 1 ∧ g₂ ∣ X ^ 5 - 1 ∧
      hermitianDualGenPoly σ 5 g₁ = g₂ ∧ hermitianDualGenPoly σ 5 g₂ = g₁ ∧
      (σ.involutiveRingEquiv hσ).galoisDual (cyclicCodeOfGenPoly 5 g₁) ≤
        cyclicCodeOfGenPoly 5 g₁ ∧
      cyclicCodeOfGenPoly 5 g₂ ≤
        (σ.involutiveRingEquiv hσ).galoisDual (cyclicCodeOfGenPoly 5 g₂) := by
  let σ := iterateFrobenius (GaloisField 2 2) 2 1
  have hσ := (FiniteField.isQuadraticInvolution_frobenius_galoisField_two_two).involutive
  obtain ⟨ω, hω⟩ := exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four galoisField_two_two_card
  have hω3 : ω ^ 3 = 1 := pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω
  let g₁ : (GaloisField 2 2)[X] := X ^ 2 + C ω * X + 1
  let g₂ : (GaloisField 2 2)[X] := (X - 1) * g₁
  let k₁ : (GaloisField 2 2)[X] := X ^ 2 + C (ω ^ 2) * X + 1
  have h2 : (2 : GaloisField 2 2) = 0 := CharTwo.two_eq_zero
  have hfac : g₂ * k₁ = X ^ 5 - 1 := by
    have hs : (C ω + C (ω ^ 2) : (GaloisField 2 2)[X]) = 1 := by
      rw [← map_add, show ω + ω ^ 2 = 1 by linear_combination hω - h2, map_one]
    have hp : (C ω * C (ω ^ 2) : (GaloisField 2 2)[X]) = 1 := by
      rw [← map_mul, show ω * ω ^ 2 = 1 by linear_combination hω3, map_one]
    calc g₂ * k₁ = (X - 1) * (X ^ 4 + (C ω + C (ω ^ 2)) * X ^ 3 + (2 + C ω * C (ω ^ 2)) * X ^ 2 +
            (C ω + C (ω ^ 2)) * X + 1) := by ring
      _ = X ^ 5 - 1 := by
          rw [hs, show (2 : (GaloisField 2 2)[X]) = C (2 : GaloisField 2 2) from map_ofNat C 2,
            h2, map_zero, hp]; ring
  have hg₂_dvd : g₂ ∣ X ^ 5 - 1 := ⟨k₁, hfac.symm⟩
  have hg₁_dvd : g₁ ∣ X ^ 5 - 1 := dvd_trans (dvd_mul_left g₁ (X - 1)) hg₂_dvd
  have hdual₁ : hermitianDualGenPoly σ 5 g₁ = g₂ := by
    have hσ_ω2 : σ (ω ^ 2) = ω := by
      change iterateFrobenius (GaloisField 2 2) 2 1 (ω ^ 2) = ω
      rw [iterateFrobenius_def, pow_one, show (ω ^ 2) ^ 2 = ω ^ 3 * ω by ring, hω3, one_mul]
    have hmon_g₂ : g₂.Monic := by
      simpa only [g₂, C_1] using (monic_X_sub_C (1 : GaloisField 2 2)).mul (monic_quad_gf4 ω)
    rw [hermitianDualGenPoly_def, show (X ^ 5 - 1) / g₁ = (X - 1) * k₁ by
        rw [← show ((X - 1) * k₁) * g₁ = X ^ 5 - 1 by linear_combination hfac,
          _root_.mul_div_cancel_right₀ _ (monic_quad_gf4 ω).ne_zero],
      Polynomial.map_mul, Polynomial.map_sub, map_X, Polynomial.map_one,
      show k₁.map σ = g₁ by simp only [k₁, g₁, Polynomial.map_add, Polynomial.map_pow,
        Polynomial.map_mul, map_X, map_C, Polynomial.map_one, hσ_ω2],
      reverse_mul_of_domain, show (X - 1 : (GaloisField 2 2)[X]).reverse = X - 1 by
        have hr := reverse_X_pow_sub_one (R := GaloisField 2 2) 1
        rw [pow_one] at hr; rw [hr, neg_eq_self_poly],
      reverse_quad_symm ω, show ((X - 1) * g₁ : (GaloisField 2 2)[X]).leadingCoeff = 1 by
        simpa only [g₂] using hmon_g₂.leadingCoeff, inv_one, map_one, mul_one]
  have hdual₂ : hermitianDualGenPoly σ 5 g₂ = g₁ :=
    hdual₁ ▸ hermitianDualGenPoly_hermitianDualGenPoly hσ (monic_quad_gf4 ω) hg₁_dvd
  exact ⟨ω, hω, hg₁_dvd, hg₂_dvd, hdual₁, hdual₂,
    by rw [galoisDual_cyclicCodeOfGenPoly_eq hσ hg₁_dvd, hdual₁]
       exact cyclicCodeOfGenPoly_antitone (dvd_mul_left g₁ (X - 1)),
    by rw [galoisDual_cyclicCodeOfGenPoly_eq hσ hg₂_dvd, hdual₂]
       exact cyclicCodeOfGenPoly_antitone (dvd_mul_left g₁ (X - 1))⟩

/-- Negative cyclic Hermitian witness over `GaloisField 2 2` at length `3`: `X - 1` has
`hermitianDualGenPoly σ 3 (X - 1) = X ^ 2 + X + 1`, and `cyclicCodeOfGenPoly 3 (X - 1)` is
neither Hermitian self-orthogonal nor Hermitian dual-containing. -/
theorem not_hermitian_cyclic_witness_three_galoisField_two_two :
    let σ := iterateFrobenius (GaloisField 2 2) 2 1
    let hσ : Function.Involutive σ :=
      (FiniteField.isQuadraticInvolution_frobenius_galoisField_two_two).involutive
    let g : (GaloisField 2 2)[X] := X - 1
    hermitianDualGenPoly σ 3 g = X ^ 2 + X + 1 ∧
      ¬ (cyclicCodeOfGenPoly 3 g ≤
          (σ.involutiveRingEquiv hσ).galoisDual (cyclicCodeOfGenPoly 3 g)) ∧
      ¬ ((σ.involutiveRingEquiv hσ).galoisDual (cyclicCodeOfGenPoly 3 g) ≤
        cyclicCodeOfGenPoly 3 g) := by
  let σ := iterateFrobenius (GaloisField 2 2) 2 1
  have hσ := (FiniteField.isQuadraticInvolution_frobenius_galoisField_two_two).involutive
  let g : (GaloisField 2 2)[X] := X - 1; have hfac : g * (X ^ 2 + X + 1) = X ^ 3 - 1 := by ring
  have hg_dvd : g ∣ X ^ 3 - 1 := ⟨X ^ 2 + X + 1, hfac.symm⟩
  have hquad_dvd : (X ^ 2 + X + 1 : (GaloisField 2 2)[X]) ∣ X ^ 3 - 1 :=
    ⟨g, by linear_combination hfac⟩
  have hg_mon : g.Monic := by simpa only [g, C_1] using monic_X_sub_C (1 : GaloisField 2 2)
  have hdual : hermitianDualGenPoly σ 3 g = X ^ 2 + X + 1 := by
    have hmon2 : (X ^ 2 + X + 1 : (GaloisField 2 2)[X]).Monic := by
      simpa only [C_1, one_mul] using monic_quad_gf4 1
    rw [hermitianDualGenPoly_def, show (X ^ 3 - 1) / g = X ^ 2 + X + 1 by
        rw [← hfac, mul_comm, _root_.mul_div_cancel_right₀ _ hg_mon.ne_zero],
      show (X ^ 2 + X + 1 : (GaloisField 2 2)[X]).map σ = X ^ 2 + X + 1 by simp,
      show (X ^ 2 + X + 1 : (GaloisField 2 2)[X]).reverse = X ^ 2 + X + 1 by
        simpa only [C_1, one_mul] using reverse_quad_symm 1,
      hmon2.leadingCoeff, inv_one, map_one, mul_one]
  refine ⟨hdual, ?_, ?_⟩
  · rw [galoisDual_cyclicCodeOfGenPoly_eq hσ hg_dvd, hdual,
      cyclicCodeOfGenPoly_le_iff_dvd hg_dvd hquad_dvd]; intro hd
    have hle := Polynomial.natDegree_le_of_dvd hd hg_mon.ne_zero
    rw [show (X ^ 2 + X + 1 : (GaloisField 2 2)[X]).natDegree = 2 by
        simpa only [C_1, one_mul] using natDegree_quad_gf4 1,
      show g.natDegree = 1 from natDegree_X_sub_C 1] at hle; omega
  · rw [galoisDual_cyclicCodeOfGenPoly_eq hσ hg_dvd, hdual,
      cyclicCodeOfGenPoly_le_iff_dvd hquad_dvd hg_dvd]; rintro ⟨q, hq⟩
    have hev := congrArg (eval 1) hq
    simp only [g, eval_mul, eval_sub, eval_X, eval_one, sub_self, zero_mul, eval_add, eval_pow,
      one_pow] at hev; rw [CharTwo.add_self_eq_zero 1, zero_add] at hev; exact one_ne_zero hev

/-- Skew-symmetric coset witness over `GaloisField 2 2` at length `3`: `1 : ZMod 3` is a
skew-symmetric `2`-coset, `ω` gives
`ZMod.cyclotomicCoset 3 (2 ^ 2) 1 ⊆ cyclicDefiningSet ω 3 (X - C ω)`, and both disjointness and
`X - C ω ∣ hermitianDualGenPoly σ 3 (X - C ω)` fail. -/
theorem isSkewSymmetricCoset_witness_three_galoisField_two_two :
    let σ := iterateFrobenius (GaloisField 2 2) 2 1
    let q := Nat.card (σ.eqLocusField (RingHom.id (GaloisField 2 2)))
    ∃ ω : GaloisField 2 2, IsPrimitiveRoot ω 3 ∧ IsSkewSymmetricCoset 3 q (1 : ZMod 3) ∧
      (ZMod.cyclotomicCoset 3 (q ^ 2) (1 : ZMod 3) : Set (ZMod 3)) ⊆
        cyclicDefiningSet ω 3 (X - C ω) ∧
      ¬ Disjoint (cyclicDefiningSet ω 3 (X - C ω))
          (Finset.image (fun j : ZMod 3 ↦ -(q : ZMod 3) * j)
            (cyclicDefiningSet ω 3 (X - C ω))) ∧
      ¬ ((X - C ω) ∣ hermitianDualGenPoly σ 3 (X - C ω)) := by
  let σ := iterateFrobenius (GaloisField 2 2) 2 1
  have hq : Nat.card (σ.eqLocusField (RingHom.id (GaloisField 2 2))) = 2 := by
    have hsq := FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq (σ := σ)
    rw [galoisField_two_two_card] at hsq; nlinarith
  obtain ⟨ω, hω⟩ := exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four galoisField_two_two_card
  have hω3 : ω ^ 3 = 1 := pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω
  have hne01 := (sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four galoisField_two_two_card).mp hω
  have h2 : (2 : GaloisField 2 2) = 0 := CharTwo.two_eq_zero
  have hprim : IsPrimitiveRoot ω 3 := IsPrimitiveRoot.mk_of_lt ω (by decide) hω3 fun l hl0 hl3 ↦ by
    interval_cases l; · simpa using hne01.2
    · exact fun h1 ↦ hne01.1 (by linear_combination hω - h1 - h2)
  have hsub := cyclotomicCoset_subset_cyclicDefiningSet (σ := σ) hω3 (X - C ω)
    (i := (1 : ZMod 3)) (mem_cyclicDefiningSet.mpr (by simp [ZMod.val_one]))
  have hskew' : IsSkewSymmetricCoset 3
      (Nat.card (σ.eqLocusField (RingHom.id (GaloisField 2 2)))) (1 : ZMod 3) :=
    isSkewSymmetricCoset_iff.mpr ⟨0, by rw [hq]; decide⟩
  have hnot_disj := not_disjoint_cyclicDefiningSet_of_isSkewSymmetricCoset ω (X - C ω) hskew' hsub
  have hdvd : (X - C ω : (GaloisField 2 2)[X]) ∣ X ^ 3 - 1 := by
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, eval_one, hω3, sub_self]
  exact ⟨ω, hprim, hskew', hsub, hnot_disj,
    (dvd_hermitianDualGenPoly_iff_disjoint_cyclicDefiningSet hprim hdvd).not.mp hnot_disj⟩

/-- Skew-asymmetric coset pair witness at length `5` with `q = 2`: `(1, 3)` and `(3, 1)` form
symmetric `IsSkewAsymmetricPair 5 2` pairs, while `(0, 0)` does not. -/
theorem isSkewAsymmetricPair_witness_five_two :
    IsSkewAsymmetricPair 5 2 (1 : ZMod 5) (3 : ZMod 5) ∧
      IsSkewAsymmetricPair 5 2 (3 : ZMod 5) (1 : ZMod 5) ∧
      ¬ IsSkewAsymmetricPair 5 2 (0 : ZMod 5) (0 : ZMod 5) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [isSkewAsymmetricPair_def, isSkewSymmetricCoset_def, ZMod.cyclotomicCoset_def]
      decide

end ConcreteWitnesses

end CodingTheory
