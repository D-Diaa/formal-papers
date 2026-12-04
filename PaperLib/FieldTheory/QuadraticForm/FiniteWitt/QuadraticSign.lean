module

public import PaperLib.FieldTheory.QuadraticForm.FiniteWitt.CharTwoClassification
public import PaperLib.GroupTheory.FiniteSimpleGroup.AschbacherSpaces
public import Mathlib.Data.ZMod.Defs

import PaperLib.FieldTheory.QuadraticForm.FiniteWitt.Structure
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.QuadraticForm.Radical
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.LinearAlgebra.QuadraticForm.Hyperbolic
import TauCeti.LinearAlgebra.QuadraticForm.Prod
import TauCeti.LinearAlgebra.QuadraticForm.Radical
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Cancellation

/-!
# Finite-Field Orthogonal Sign Algebra, Nondegeneracy Bridge, and Witt Sign Classification

This module develops the universal finite-field Witt sign algebra and orthogonal-sum sign law over
arbitrary finite fields `K` (both characteristic `2` and odd characteristic):

1. **Orthogonal sign algebra (`Aschbacher.OrthogonalSign`)**: multiplication `mul`, sign reversal
   `flip`, and integer sign value `intVal : OrthogonalSign → ℤ` with `@[simp]` evaluation laws.
2. **Nondegeneracy bridge and universal sign classification (`QuadraticForm`)**: characteristic-free
   `QuadraticForm.orthogonalSign`, the even-dimensional nondegeneracy equivalence
   `Q.Nondegenerate ↔ Q.polarBilin.Nondegenerate`, universal finite-field sign classification of
   even-dimensional polar-nondegenerate quadratic forms, and matching with
   `Aschbacher.standardQuadraticForm`.
3. **Orthogonal-sum sign law (`[KL Prop 2.5.11(ii)]`)**: multiplicative behavior of
   `orthogonalSign` on orthogonal products and polar orthogonal decompositions when at least one
   summand is even-dimensional (or the ambient space is odd-dimensional), together with an explicit
   counterexample when two odd-dimensional subspaces sum to an even-dimensional space.

## Main declarations

- `Aschbacher.OrthogonalSign.mul`, `Aschbacher.OrthogonalSign.flip`,
  `Aschbacher.OrthogonalSign.intVal`, `Aschbacher.OrthogonalSign.intVal_mul`.
- `QuadraticForm.orthogonalSign`, `QuadraticForm.polarBilin_nondegenerate_of_nondegenerate`,
  `QuadraticForm.nondegenerate_of_polarBilin_nondegenerate`,
  `QuadraticForm.nondegenerate_iff_polarBilin_nondegenerate_of_even_finrank`,
  `QuadraticForm.orthogonalSign_congr`, `QuadraticForm.orthogonalSign_hyperbolicPi`,
  `QuadraticForm.orthogonalSign_ellipticPlane_anisotropicCoeff`,
  `QuadraticForm.equivalent_iff_finrank_eq_and_orthogonalSign_eq_of_even_of_finite`,
  `QuadraticForm.polarBilin_standardQuadraticForm_nondegenerate_of_ne_zero`,
  `QuadraticForm.polarBilin_standardQuadraticForm_zero_nondegenerate`,
  `QuadraticForm.orthogonalSign_standardQuadraticForm_plus`,
  `QuadraticForm.orthogonalSign_standardQuadraticForm_zero`,
  `QuadraticForm.orthogonalSign_standardQuadraticForm_minus`,
  `QuadraticForm.exists_nondegenerate_orthogonalSign`.
- `QuadraticForm.orthogonalSign_prod_of_even_left`,
  `QuadraticForm.orthogonalSign_prod_of_even_right`, `QuadraticForm.orthogonalSign_prod`,
  `QuadraticForm.orthogonalSign_eq_mul_restrict_orthogonal`,
  `QuadraticForm.hyperbolicPlane_zmod3_orthogonalSign_ne_mul_restrict`.
-/

public section

/-! ### 1. Orthogonal sign multiplication and integer encoding -/

namespace Aschbacher

namespace OrthogonalSign

/-- Sign multiplication on `Aschbacher.OrthogonalSign`: `.zero` is absorbing, `.plus` is the
identity, and `.minus.mul .minus = .plus`. -/
def mul : OrthogonalSign → OrthogonalSign → OrthogonalSign
  | .zero, _ => .zero
  | _, .zero => .zero
  | .plus, s => s
  | s, .plus => s
  | .minus, .minus => .plus

/-- Definitional formula for `OrthogonalSign.mul`. -/
theorem mul_def :
    mul = fun a b ↦ match a, b with
      | .zero, _ => .zero
      | _, .zero => .zero
      | .plus, s => s
      | s, .plus => s
      | .minus, .minus => .plus := by
  funext a b; exact mul.eq_def a b

/-- `.zero` is left absorbing for `OrthogonalSign.mul`. -/
@[simp, grind =] theorem zero_mul (s : OrthogonalSign) : OrthogonalSign.zero.mul s = .zero := by
  rw [mul_def]

/-- `.zero` is right absorbing for `OrthogonalSign.mul`. -/
@[simp, grind =] theorem mul_zero (s : OrthogonalSign) : s.mul .zero = .zero := by
  rw [mul_def]; cases s <;> rfl

/-- `.plus` is left identity for `OrthogonalSign.mul`. -/
@[simp, grind =] theorem plus_mul (s : OrthogonalSign) : OrthogonalSign.plus.mul s = s := by
  rw [mul_def]; cases s <;> rfl

/-- `.plus` is right identity for `OrthogonalSign.mul`. -/
@[simp, grind =] theorem mul_plus (s : OrthogonalSign) : s.mul .plus = s := by
  rw [mul_def]; cases s <;> rfl

/-- `.minus.mul .minus = .plus`. -/
@[grind =] theorem minus_mul_minus : OrthogonalSign.minus.mul .minus = .plus := by
  rw [mul_def]

/-- `OrthogonalSign.mul` is commutative. -/
theorem mul_comm (a b : OrthogonalSign) : a.mul b = b.mul a := by
  rw [mul_def]; cases a <;> cases b <;> rfl

/-- `OrthogonalSign.mul` is associative. -/
theorem mul_assoc (a b c : OrthogonalSign) : (a.mul b).mul c = a.mul (b.mul c) := by
  rw [mul_def]; cases a <;> cases b <;> cases c <;> rfl

/-- Squaring any nonzero `OrthogonalSign` gives `.plus`. -/
@[simp] theorem mul_self_eq_plus_of_ne_zero {s : OrthogonalSign} (hs : s ≠ .zero) :
    s.mul s = .plus := by
  cases s <;> simp_all [minus_mul_minus]

/-- Sign flip on `Aschbacher.OrthogonalSign`: swaps `.plus` and `.minus` while fixing `.zero`. -/
def flip : OrthogonalSign → OrthogonalSign
  | .zero => .zero
  | .plus => .minus
  | .minus => .plus

/-- Definitional formula for `OrthogonalSign.flip`. -/
theorem flip_def :
    flip = fun s ↦ match s with | .zero => .zero | .plus => .minus | .minus => .plus := by
  funext s; exact flip.eq_def s

/-- `OrthogonalSign.flip .zero = .zero`. -/
@[simp, grind =] theorem flip_zero : OrthogonalSign.zero.flip = .zero := by rw [flip_def]

/-- `OrthogonalSign.flip .plus = .minus`. -/
@[simp, grind =] theorem flip_plus : OrthogonalSign.plus.flip = .minus := by rw [flip_def]

/-- `OrthogonalSign.flip .minus = .plus`. -/
@[simp, grind =] theorem flip_minus : OrthogonalSign.minus.flip = .plus := by rw [flip_def]

/-- `OrthogonalSign.flip` is involutive. -/
@[simp, grind =] theorem flip_flip (s : OrthogonalSign) : s.flip.flip = s := by
  cases s <;> simp

/-- `s.flip = .zero` if and only if `s = .zero`. -/
@[simp, grind =] theorem flip_eq_zero_iff (s : OrthogonalSign) : s.flip = .zero ↔ s = .zero := by
  cases s <;> simp

/-- Left multiplication by `.minus` equals `OrthogonalSign.flip`. -/
@[simp, grind =] theorem minus_mul (s : OrthogonalSign) : OrthogonalSign.minus.mul s = s.flip := by
  cases s <;> simp

/-- Right multiplication by `.minus` equals `OrthogonalSign.flip`. -/
@[simp, grind =] theorem mul_minus (s : OrthogonalSign) : s.mul .minus = s.flip := by
  cases s <;> simp

/-- Integer encoding of `Aschbacher.OrthogonalSign`: `.plus ↦ 1`, `.zero ↦ 0`, `.minus ↦ -1`. -/
def intVal : OrthogonalSign → ℤ
  | .zero => 0
  | .plus => 1
  | .minus => -1

/-- Definitional formula for `OrthogonalSign.intVal`. -/
theorem intVal_def :
    intVal = fun s ↦ match s with | .zero => (0 : ℤ) | .plus => 1 | .minus => -1 := by
  funext s; exact intVal.eq_def s

/-- `OrthogonalSign.zero.intVal = 0`. -/
@[simp, grind =] theorem intVal_zero : OrthogonalSign.zero.intVal = 0 := by rw [intVal_def]

/-- `OrthogonalSign.plus.intVal = 1`. -/
@[simp, grind =] theorem intVal_plus : OrthogonalSign.plus.intVal = 1 := by rw [intVal_def]

/-- `OrthogonalSign.minus.intVal = -1`. -/
@[simp, grind =] theorem intVal_minus : OrthogonalSign.minus.intVal = -1 := by rw [intVal_def]

/-- `OrthogonalSign.intVal` respects multiplication. -/
@[simp, grind =] theorem intVal_mul (a b : OrthogonalSign) :
    (a.mul b).intVal = a.intVal * b.intVal := by
  cases a <;> cases b <;> simp

/-- `OrthogonalSign.intVal` negates under `OrthogonalSign.flip`. -/
@[simp, grind =] theorem intVal_flip (s : OrthogonalSign) : s.flip.intVal = -s.intVal := by
  cases s <;> simp

/-- `s.intVal = 0` if and only if `s = .zero`. -/
@[simp, grind =] theorem intVal_eq_zero_iff (s : OrthogonalSign) : s.intVal = 0 ↔ s = .zero := by
  cases s <;> simp

/-- `s.intVal = 1` if and only if `s = .plus`. -/
@[simp, grind =] theorem intVal_eq_one_iff (s : OrthogonalSign) : s.intVal = 1 ↔ s = .plus := by
  cases s <;> simp

/-- `s.intVal = -1` if and only if `s = .minus`. -/
@[simp, grind =] theorem intVal_eq_neg_one_iff (s : OrthogonalSign) :
    s.intVal = -1 ↔ s = .minus := by
  cases s <;> simp

/-- `OrthogonalSign.intVal` is injective. -/
theorem intVal_injective : Function.Injective intVal := fun a b hab ↦ by
  cases a <;> cases b <;> simp_all

end OrthogonalSign

end Aschbacher

/-! ### 2. Nondegeneracy bridge and universal sign classification -/

open QuadraticMap TauCeti.QuadraticMap

namespace QuadraticForm

section NondegeneracyAndSign

/-- The Witt orthogonal sign `Aschbacher.OrthogonalSign` of a quadratic form: `.zero` in odd
dimension, `.plus` when equivalent to `hyperbolicPi`, and `.minus` otherwise. -/
noncomputable def orthogonalSign {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) : Aschbacher.OrthogonalSign :=
  if Odd (Module.finrank K V) then .zero
  else @ite _ (Q.Equivalent (hyperbolicPi K (Module.finrank K V / 2)))
    (Classical.propDecidable _) .plus .minus

/-- Definitional formula for `QuadraticForm.orthogonalSign`. -/
theorem orthogonalSign_def {K V : Type*} [Field K] [AddCommGroup V] [Module K V] :
    (orthogonalSign : QuadraticForm K V → Aschbacher.OrthogonalSign) = fun Q ↦
      if Odd (Module.finrank K V) then .zero
      else @ite _ (Q.Equivalent (hyperbolicPi K (Module.finrank K V / 2)))
        (Classical.propDecidable _) .plus .minus := by
  funext Q; exact orthogonalSign.eq_def Q

/-- In odd dimension, `Q.orthogonalSign = .zero`. -/
theorem orthogonalSign_of_odd {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} (h : Odd (Module.finrank K V)) :
    Q.orthogonalSign = .zero := by
  rw [orthogonalSign_def]; dsimp only
  exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn

/-- In even dimension, `Q.orthogonalSign` is `.plus` if `Q` is hyperbolic and `.minus` otherwise. -/
theorem orthogonalSign_of_even {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} (h : Even (Module.finrank K V)) :
    Q.orthogonalSign =
      @ite _ (Q.Equivalent (hyperbolicPi K (Module.finrank K V / 2)))
        (Classical.propDecidable _) .plus .minus := by
  rw [orthogonalSign_def]; dsimp only
  exact ite_eq_right_iff.mpr fun hodd ↦ absurd hodd (Nat.not_odd_iff_even.mpr h)

/-- `Q.orthogonalSign = .zero` if and only if `Module.finrank K V` is odd. -/
@[simp] theorem orthogonalSign_eq_zero_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} :
    Q.orthogonalSign = .zero ↔ Odd (Module.finrank K V) := by
  rw [orthogonalSign_def]; dsimp only
  by_cases hodd : Odd (Module.finrank K V)
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hodd hn]; simp [hodd]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hodd]
    by_cases hq : Q.Equivalent (hyperbolicPi K (Module.finrank K V / 2))
    · rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun hn ↦ absurd hq hn]
      simp [hodd]
    · rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h hq]
      simp [hodd]

/-- In even dimension, `Q.orthogonalSign = .plus` iff `Q.Equivalent (hyperbolicPi K _)`. -/
theorem orthogonalSign_eq_plus_iff_of_even {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} (h : Even (Module.finrank K V)) :
    Q.orthogonalSign = .plus ↔ Q.Equivalent (hyperbolicPi K (Module.finrank K V / 2)) := by
  rw [orthogonalSign_of_even h]
  by_cases hq : Q.Equivalent (hyperbolicPi K (Module.finrank K V / 2))
  · rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun hn ↦ absurd hq hn]
    simp [hq]
  · rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h' ↦ absurd h' hq]
    simp [hq]

/-- In even dimension, `Q.orthogonalSign = .minus` iff `¬ Q.Equivalent (hyperbolicPi K _)`. -/
theorem orthogonalSign_eq_minus_iff_of_even {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} (h : Even (Module.finrank K V)) :
    Q.orthogonalSign = .minus ↔ ¬ Q.Equivalent (hyperbolicPi K (Module.finrank K V / 2)) := by
  rw [orthogonalSign_of_even h]
  by_cases hq : Q.Equivalent (hyperbolicPi K (Module.finrank K V / 2))
  · rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun hn ↦ absurd hq hn]
    simp [hq]
  · rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h' ↦ absurd h' hq]
    simp [hq]

private lemma orthogonalSign_eq_minus_of_ne_plus {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {Q : QuadraticForm K V} (he : Even (Module.finrank K V))
    (h : Q.orthogonalSign ≠ .plus) : Q.orthogonalSign = .minus := by
  have hz : Q.orthogonalSign ≠ .zero := by
    rw [ne_eq, orthogonalSign_eq_zero_iff]; exact Nat.not_odd_iff_even.mpr he
  cases hs : Q.orthogonalSign <;> simp_all

/-- `QuadraticForm.orthogonalSign` is invariant under quadratic isometries. -/
theorem orthogonalSign_congr {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {Q₁ : QuadraticForm K V} {Q₂ : QuadraticForm K W}
    (e : Q₁.IsometryEquiv Q₂) : Q₁.orthogonalSign = Q₂.orthogonalSign := by
  have hdim : Module.finrank K V = Module.finrank K W := LinearEquiv.finrank_eq e.toLinearEquiv
  have heqv : Q₁.Equivalent Q₂ := ⟨e⟩
  rcases Nat.even_or_odd (Module.finrank K V) with he | ho
  · have heW : Even (Module.finrank K W) := hdim ▸ he
    by_cases hq : Q₁.Equivalent (hyperbolicPi K (Module.finrank K V / 2))
    · have hqW : Q₂.Equivalent (hyperbolicPi K (Module.finrank K W / 2)) :=
        heqv.symm.trans (hdim ▸ hq)
      rw [(orthogonalSign_eq_plus_iff_of_even he).mpr hq,
        (orthogonalSign_eq_plus_iff_of_even heW).mpr hqW]
    · have hqW : ¬ Q₂.Equivalent (hyperbolicPi K (Module.finrank K W / 2)) :=
        fun h2 ↦ hq (heqv.trans (hdim ▸ h2))
      rw [(orthogonalSign_eq_minus_iff_of_even he).mpr hq,
        (orthogonalSign_eq_minus_iff_of_even heW).mpr hqW]
  · rw [orthogonalSign_of_odd ho, orthogonalSign_of_odd (hdim ▸ ho)]

/-- `QuadraticForm.orthogonalSign` agrees on equivalent quadratic forms. -/
theorem orthogonalSign_eq_of_equivalent {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {Q₁ : QuadraticForm K V} {Q₂ : QuadraticForm K W}
    (h : Q₁.Equivalent Q₂) : Q₁.orthogonalSign = Q₂.orthogonalSign := by
  obtain ⟨e⟩ := h; exact orthogonalSign_congr e

/-- When `2` is invertible, a quadratic form `Q` is nondegenerate iff `Q.polarBilin` is. -/
theorem polarBilin_nondegenerate_of_nondegenerate {K V : Type*} [CommRing K] [Invertible (2 : K)]
    [AddCommGroup V] [Module K V] {Q : QuadraticForm K V} (hQ : Q.Nondegenerate) :
    Q.polarBilin.Nondegenerate :=
  QuadraticMap.nondegenerate_polar_iff.mpr hQ

/-- Any quadratic form with nondegenerate polar bilinear form is nondegenerate. -/
theorem nondegenerate_of_polarBilin_nondegenerate {K V : Type*} [CommRing K] [AddCommGroup V]
    [Module K V] {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate) :
    Q.Nondegenerate :=
  QuadraticMap.nondegenerate_of_ker_polarBilin_eq_bot
    (LinearMap.BilinForm.Nondegenerate.ker_eq_bot hQ)

/-- Over any field `K` and finite-dimensional space `V` of even dimension, `Q.Nondegenerate` is
equivalent to `Q.polarBilin.Nondegenerate` in every characteristic (including characteristic `2`).
-/
theorem nondegenerate_iff_polarBilin_nondegenerate_of_even_finrank {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (hdim : Even (Module.finrank K V))
    (Q : QuadraticForm K V) : Q.Nondegenerate ↔ Q.polarBilin.Nondegenerate := by
  refine ⟨fun hQ ↦ ?_, nondegenerate_of_polarBilin_nondegenerate⟩
  by_cases h2 : (2 : K) = 0
  · have : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl Q.polarBilin.ker
    have hndC : (LinearMap.BilinForm.restrict Q.polarBilin C).Nondegenerate :=
      LinearMap.BilinForm.IsRefl.nondegenerate_restrict_of_isCompl_ker
        (QuadraticMap.isSymm_polarBilin Q).isRefl hC.symm
    have haltC : (LinearMap.BilinForm.restrict Q.polarBilin C).IsAlt := fun v ↦ by
      change Q.polarBilin (v : V) (v : V) = 0
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul,
        Nat.cast_ofNat, CharTwo.two_eq_zero, zero_mul]
    have hevenC : Even (Module.finrank K C) :=
      LinearMap.BilinForm.IsAlt.even_finrank haltC hndC
    have hsum : Module.finrank K Q.polarBilin.ker + Module.finrank K C = Module.finrank K V :=
      Submodule.finrank_add_eq_of_isCompl hC
    have hevenK : Even (Module.finrank K Q.polarBilin.ker) := by
      rcases hdim with ⟨m, hm⟩; rcases hevenC with ⟨k, hk⟩; exact ⟨m - k, by omega⟩
    have hrank_le : Module.finrank K Q.polarBilin.ker ≤ 1 := by
      have hcard : (Module.finrank K Q.polarBilin.ker : Cardinal) ≤ 1 :=
        (Module.finrank_eq_rank K Q.polarBilin.ker).trans_le hQ.rank_rad_polar_le
      exact_mod_cast hcard
    have hfin0 : Module.finrank K Q.polarBilin.ker = 0 := by rcases hevenK with ⟨r, hr⟩; omega
    have hker : Q.polarBilin.ker = ⊥ := Submodule.finrank_eq_zero.mp hfin0
    refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
      (QuadraticMap.isSymm_polarBilin Q).isRefl).mpr fun x hx ↦ ?_
    have hxker : x ∈ Q.polarBilin.ker := LinearMap.mem_ker.mpr (LinearMap.ext hx)
    rwa [hker, Submodule.mem_bot] at hxker
  · let _ : Invertible (2 : K) := invertibleOfNonzero h2
    exact polarBilin_nondegenerate_of_nondegenerate hQ

/-- `hyperbolicPi K m` has nondegenerate polar bilinear form over any commutative ring `K`. -/
theorem polarBilin_hyperbolicPi_nondegenerate (K : Type*) [CommRing K] (m : ℕ) :
    (hyperbolicPi K m).polarBilin.Nondegenerate := by
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (QuadraticMap.isSymm_polarBilin (hyperbolicPi K m)).isRefl).mpr fun x hx ↦ ?_
  have hpol : ∀ y : Fin m → Fin 2 → K,
      (hyperbolicPi K m).polarBilin x y = ∑ k : Fin m, (x k 0 * y k 1 + x k 1 * y k 0) :=
    fun y ↦ by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
      simp only [Pi.add_apply, hyperbolicPi_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
  ext i j
  fin_cases j
  · have h1 := hx (Pi.single i ![0, 1])
    rw [hpol, Finset.sum_eq_single i] at h1
    · simpa using h1
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · have h0 := hx (Pi.single i ![1, 0])
    rw [hpol, Finset.sum_eq_single i] at h0
    · simpa using h0
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro hi; exact absurd (Finset.mem_univ i) hi

/-- `(hyperbolicPi K m).orthogonalSign = .plus` over any field `K`. -/
@[simp] theorem orthogonalSign_hyperbolicPi (K : Type*) [Field K] (m : ℕ) :
    (hyperbolicPi K m).orthogonalSign = .plus := by
  have hfin : Module.finrank K (Fin m → Fin 2 → K) = 2 * m := by
    simp [Module.finrank_pi_fintype]; ring
  have heven : Even (Module.finrank K (Fin m → Fin 2 → K)) := ⟨m, by rw [hfin]; omega⟩
  rw [orthogonalSign_eq_plus_iff_of_even heven, hfin, Nat.mul_div_right m (by decide)]
  exact QuadraticMap.Equivalent.refl _

/-- Over any finite field `K` (of characteristic `2` or odd characteristic),
`ellipticPlane K (Aschbacher.anisotropicCoeff K)` has nondegenerate polar bilinear form. -/
theorem polarBilin_ellipticPlane_anisotropicCoeff_nondegenerate (K : Type*) [Field K] [Finite K] :
    (ellipticPlane K (Aschbacher.anisotropicCoeff K)).polarBilin.Nondegenerate := by
  by_cases h2 : (2 : K) = 0
  · have : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
    exact polarBilin_ellipticPlane_nondegenerate (Aschbacher.anisotropicCoeff K)
  · let _ : Invertible (2 : K) := invertibleOfNonzero h2
    exact polarBilin_nondegenerate_of_nondegenerate
      (anisotropic_ellipticPlane_anisotropicCoeff K).nondegenerate

/-- Over any finite field `K`, `ellipticPlane K (Aschbacher.anisotropicCoeff K)` has orthogonal
sign `.minus`. -/
@[simp] theorem orthogonalSign_ellipticPlane_anisotropicCoeff (K : Type*) [Field K] [Finite K] :
    (ellipticPlane K (Aschbacher.anisotropicCoeff K)).orthogonalSign = .minus := by
  have hfin : Module.finrank K (Fin 2 → K) = 2 := by simp
  have heven : Even (Module.finrank K (Fin 2 → K)) := ⟨1, by rw [hfin]⟩
  rw [orthogonalSign_eq_minus_iff_of_even heven, hfin, Nat.div_self (by decide)]
  intro heqv
  have hani : (hyperbolicPi K 1).Anisotropic :=
    heqv.anisotropic_iff.mp (anisotropic_ellipticPlane_anisotropicCoeff K)
  have h0 : (hyperbolicPi K 1) (fun _ ↦ ![1, 0]) = 0 := by simp [hyperbolicPi_apply]
  exact one_ne_zero (congrFun (congrFun (hani (fun _ ↦ ![1, 0]) h0) 0) 0)

private lemma polarBilin_prod_nondegenerate {K V₁ V₂ : Type*} [CommRing K]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}
    (h₁ : Q₁.polarBilin.Nondegenerate) (h₂ : Q₂.polarBilin.Nondegenerate) :
    (Q₁.prod Q₂).polarBilin.Nondegenerate := by
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (QuadraticMap.isSymm_polarBilin (Q₁.prod Q₂)).isRefl).mpr fun x hx ↦ ?_
  exact Prod.ext (h₁.1 x.1 fun y₁ ↦ by simpa [QuadraticMap.polar_prod] using hx (y₁, 0))
    (h₂.1 x.2 fun y₂ ↦ by simpa [QuadraticMap.polar_prod] using hx (0, y₂))

private lemma polarBilin_nondegenerate_of_equivalent {K V W : Type*} [CommRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {Q₁ : QuadraticForm K V} {Q₂ : QuadraticForm K W}
    (h₁ : Q₁.polarBilin.Nondegenerate) (heqv : Q₁.Equivalent Q₂) :
    Q₂.polarBilin.Nondegenerate := by
  obtain ⟨e⟩ := heqv
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (QuadraticMap.isSymm_polarBilin Q₂).isRefl).mpr fun x hx ↦ ?_
  have hs : e.symm x = 0 := h₁.1 (e.symm x) fun y ↦ by
    have hxy := hx (e y)
    rw [QuadraticMap.polarBilin_apply_apply] at hxy ⊢
    rw [QuadraticMap.polar, ← e.map_app (e.symm x + y), ← e.map_app (e.symm x), ← e.map_app y,
      map_add, e.apply_symm_apply]
    exact hxy
  simpa using congrArg e hs

private noncomputable def isometryEquiv_hyperbolicPi_prod (K : Type*) [CommRing K] (m₁ m₂ : ℕ) :
    ((hyperbolicPi K m₁).prod (hyperbolicPi K m₂)).IsometryEquiv (hyperbolicPi K (m₁ + m₂)) := by
  let e := finSumFinEquiv (m := m₁) (n := m₂)
  let L : ((Fin m₁ → Fin 2 → K) × (Fin m₂ → Fin 2 → K)) ≃ₗ[K] (Fin (m₁ + m₂) → Fin 2 → K) :=
    { toFun := fun p ↦ Sum.elim p.1 p.2 ∘ e.symm
      invFun := fun f ↦ (fun i ↦ f (e (.inl i)), fun j ↦ f (e (.inr j)))
      map_add' := fun p q ↦ by ext k s; obtain ⟨i | j, rfl⟩ := e.surjective k <;> simp
      map_smul' := fun r p ↦ by ext k s; obtain ⟨i | j, rfl⟩ := e.surjective k <;> simp
      left_inv := fun p ↦ Prod.ext (by ext i s; simp) (by ext j s; simp)
      right_inv := fun f ↦ by ext k s; obtain ⟨i | j, rfl⟩ := e.surjective k <;> simp }
  refine { toLinearEquiv := L, map_app' := fun p ↦ ?_ }
  change hyperbolicPi K (m₁ + m₂) (Sum.elim p.1 p.2 ∘ e.symm) =
    (hyperbolicPi K m₁).prod (hyperbolicPi K m₂) p
  rw [hyperbolicPi_apply, QuadraticMap.prod_apply, hyperbolicPi_apply, hyperbolicPi_apply,
    ← Equiv.sum_comp e, Fintype.sum_sum_type]
  simp

private noncomputable def isometryEquiv_hyperbolicPlane_hyperbolicPi_one (K : Type*) [CommRing K] :
    (hyperbolicPlane K).IsometryEquiv (hyperbolicPi K 1) := by
  let L : (Fin 2 → K) ≃ₗ[K] (Fin 1 → Fin 2 → K) :=
    { toFun := fun x _ ↦ x
      invFun := fun y ↦ y 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun y ↦ by ext i j; fin_cases i; rfl }
  refine { toLinearEquiv := L, map_app' := fun x ↦ ?_ }
  change hyperbolicPi K 1 (fun _ ↦ x) = hyperbolicPlane K x
  simp [hyperbolicPi_apply, hyperbolicPlane_apply]

private lemma equivalent_hyperbolicPi_tauCetiHyperbolicPlane (K : Type*) [Field K]
    [Invertible (2 : K)] : (hyperbolicPi K 1).Equivalent (TauCeti.hyperbolicPlane K) := by
  let L : (Fin 1 → Fin 2 → K) ≃ₗ[K] (Fin 2 → K) :=
    { toFun := fun x ↦ ![(x 0 0 + x 0 1) * ⅟(2 : K), (x 0 0 - x 0 1) * ⅟(2 : K)]
      invFun := fun y _ ↦ ![y 0 + y 1, y 0 - y 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun x ↦ by
        ext k i; fin_cases k; fin_cases i
        · change ((x 0 0 + x 0 1) * ⅟(2 : K) + (x 0 0 - x 0 1) * ⅟(2 : K)) = x 0 0
          have h2 : (2 : K) * ⅟(2 : K) = 1 := mul_invOf_self 2
          linear_combination x 0 0 * h2
        · change ((x 0 0 + x 0 1) * ⅟(2 : K) - (x 0 0 - x 0 1) * ⅟(2 : K)) = x 0 1
          have h2 : (2 : K) * ⅟(2 : K) = 1 := mul_invOf_self 2
          linear_combination x 0 1 * h2
      right_inv := fun y ↦ by
        ext i; fin_cases i
        · change ((y 0 + y 1) + (y 0 - y 1)) * ⅟(2 : K) = y 0
          have h2 : (2 : K) * ⅟(2 : K) = 1 := mul_invOf_self 2
          linear_combination y 0 * h2
        · change ((y 0 + y 1) - (y 0 - y 1)) * ⅟(2 : K) = y 1
          have h2 : (2 : K) * ⅟(2 : K) = 1 := mul_invOf_self 2
          linear_combination y 1 * h2 }
  refine ⟨{ toLinearEquiv := L, map_app' := fun x ↦ ?_ }⟩
  change TauCeti.hyperbolicPlane K ![(x 0 0 + x 0 1) * ⅟(2 : K), (x 0 0 - x 0 1) * ⅟(2 : K)] =
    hyperbolicPi K 1 x
  rw [TauCeti.hyperbolicPlane_apply, hyperbolicPi_apply, Fin.sum_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h2 : (2 : K) * ⅟(2 : K) = 1 := mul_invOf_self 2
  calc ((x 0 0 + x 0 1) * ⅟(2 : K)) ^ 2 - ((x 0 0 - x 0 1) * ⅟(2 : K)) ^ 2
      = ((2 * ⅟(2 : K)) * (2 * ⅟(2 : K))) * (x 0 0 * x 0 1) := by ring
    _ = x 0 0 * x 0 1 := by rw [h2, one_mul, one_mul]

private lemma formClass_hyperbolicPi_eq_nsmul {K : Type*} [Field K] [Invertible (2 : K)] (m : ℕ)
    (hm : (hyperbolicPi K m).Nondegenerate) :
    TauCeti.formClass (hyperbolicPi K m) hm = m • TauCeti.hyperbolicClass K := by
  induction m with
  | zero =>
    exact (TauCeti.formClass_eq_zero_iff (hyperbolicPi K 0) hm).mpr
      (by simp [Module.finrank_pi_fintype])
  | succ m ih =>
    have hm' :=
      nondegenerate_of_polarBilin_nondegenerate (polarBilin_hyperbolicPi_nondegenerate K m)
    have h1 := nondegenerate_of_polarBilin_nondegenerate (polarBilin_hyperbolicPi_nondegenerate K 1)
    have heqv : ((hyperbolicPi K m).prod (hyperbolicPi K 1)).Equivalent
        (hyperbolicPi K (m + 1)) := ⟨isometryEquiv_hyperbolicPi_prod K m 1⟩
    have hfc : TauCeti.formClass (hyperbolicPi K (m + 1)) hm =
        TauCeti.formClass ((hyperbolicPi K m).prod (hyperbolicPi K 1)) (hm'.prod h1) :=
      (TauCeti.formClass_eq_iff (hyperbolicPi K (m + 1)) hm
        ((hyperbolicPi K m).prod (hyperbolicPi K 1)) (hm'.prod h1)).mpr heqv.symm
    have hfc1 : TauCeti.formClass (hyperbolicPi K 1) h1 = TauCeti.hyperbolicClass K := by
      rw [← TauCeti.formClass_hyperbolicPlane (K := K)]
      exact (TauCeti.formClass_eq_iff _ h1 _ _).mpr
        (equivalent_hyperbolicPi_tauCetiHyperbolicPlane K)
    rw [hfc, TauCeti.formClass_prod (hyperbolicPi K m) hm' (hyperbolicPi K 1) h1,
      ih hm', hfc1, succ_nsmul]

private lemma signedDiscr_formClass_hyperbolicPi {K : Type*} [Field K] [Invertible (2 : K)]
    (m : ℕ) (hm : (hyperbolicPi K m).Nondegenerate) :
    TauCeti.RegularFormClass.signedDiscr (TauCeti.formClass (hyperbolicPi K m) hm) = 0 := by
  rw [formClass_hyperbolicPi_eq_nsmul]
  simpa using TauCeti.RegularFormClass.signedDiscr_nsmul_hyperbolicClass_add m
    (0 : TauCeti.RegularFormClass K)

private lemma squareClass_eq_of_ne_zero {K : Type*} [Field K] [Finite K] [Invertible (2 : K)]
    {a b : TauCeti.SquareClassGroup K} (ha : a ≠ 0) (hb : b ≠ 0) : a = b := by
  classical
  by_contra hab
  let _ := Fintype.ofFinite (TauCeti.SquareClassGroup K)
  have hcard3 : ({0, a, b} : Finset (TauCeti.SquareClassGroup K)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using hab
    · simp [ha.symm, hb.symm]
  have hle : ({0, a, b} : Finset (TauCeti.SquareClassGroup K)).card ≤
      Nat.card (TauCeti.SquareClassGroup K) := by
    rw [Nat.card_eq_fintype_card]; exact Finset.card_le_univ _
  rw [TauCeti.natCard_squareClassGroup_of_finite, hcard3] at hle; omega

private lemma signedDiscr_prod_even {K V₁ V₂ : Type*} [Field K] [Invertible (2 : K)]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}
    (h₁ : Q₁.Nondegenerate) (h₂ : Q₂.Nondegenerate)
    (he₁ : Even (Module.finrank K V₁)) (he₂ : Even (Module.finrank K V₂)) :
    TauCeti.RegularFormClass.signedDiscr (TauCeti.formClass (Q₁.prod Q₂) (h₁.prod h₂)) =
      TauCeti.RegularFormClass.signedDiscr (TauCeti.formClass Q₁ h₁) +
        TauCeti.RegularFormClass.signedDiscr (TauCeti.formClass Q₂ h₂) := by
  rw [TauCeti.formClass_prod Q₁ h₁ Q₂ h₂, TauCeti.RegularFormClass.signedDiscr_add,
    TauCeti.rank_formClass, TauCeti.rank_formClass]
  rcases he₁ with ⟨a, ha⟩
  rcases he₂ with ⟨b, hb⟩
  rw [show Module.finrank K V₁ * Module.finrank K V₂ = 2 * ((a + a) * b) by rw [ha, hb]; ring,
    mul_nsmul, two_nsmul, ZModModule.add_self, smul_zero, zero_add]

private lemma signedDiscr_ne_zero_of_not_equivalent_hyperbolicPi {K U : Type*} [Field K] [Finite K]
    [Invertible (2 : K)] [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    {Q : QuadraticForm K U} (hU : Q.Nondegenerate) {n : ℕ} (hd : Module.finrank K U = 2 * n)
    (hn : ¬ Q.Equivalent (hyperbolicPi K n)) :
    TauCeti.RegularFormClass.signedDiscr (TauCeti.formClass Q hU) ≠ 0 := by
  intro h0
  apply hn
  have hH_nd :=
    nondegenerate_of_polarBilin_nondegenerate (polarBilin_hyperbolicPi_nondegenerate K n)
  have hH_dim : Module.finrank K (Fin n → Fin 2 → K) = Module.finrank K U := by
    simp [Module.finrank_pi_fintype, hd]; ring
  rw [QuadraticForm.equivalent_iff_finrank_eq_and_discr_eq_of_finite Q hU _ hH_nd]
  refine ⟨hH_dim.symm, ?_⟩
  rw [TauCeti.RegularFormClass.discr_eq_sign_add_signedDiscr,
    TauCeti.RegularFormClass.discr_eq_sign_add_signedDiscr,
    TauCeti.rank_formClass, TauCeti.rank_formClass, hH_dim, h0, signedDiscr_formClass_hyperbolicPi]

/-- **Universal classification of even-dimensional quadratic spaces over finite fields**: over any
finite field `K` (of characteristic `2` or odd characteristic), two even-dimensional quadratic
spaces with nondegenerate polar bilinear forms are isometric iff they have the same dimension and
the same `orthogonalSign`. -/
theorem equivalent_iff_finrank_eq_and_orthogonalSign_eq_of_even_of_finite {K V W : Type*}
    [Field K] [Finite K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {Q₁ : QuadraticForm K V} {Q₂ : QuadraticForm K W}
    (hevenV : Even (Module.finrank K V)) (hevenW : Even (Module.finrank K W))
    (hQ₁ : Q₁.polarBilin.Nondegenerate) (hQ₂ : Q₂.polarBilin.Nondegenerate) :
    Q₁.Equivalent Q₂ ↔
      Module.finrank K V = Module.finrank K W ∧ Q₁.orthogonalSign = Q₂.orthogonalSign := by
  refine ⟨fun ⟨e⟩ ↦ ⟨LinearEquiv.finrank_eq e.toLinearEquiv, orthogonalSign_congr e⟩, ?_⟩
  rintro ⟨hdim, hsign⟩
  by_cases hplus : Q₁.orthogonalSign = .plus
  · have he₁ := (orthogonalSign_eq_plus_iff_of_even hevenV).mp hplus
    have he₂ := (orthogonalSign_eq_plus_iff_of_even hevenW).mp (hsign.symm.trans hplus)
    rw [hdim] at he₁; exact he₁.trans he₂.symm
  · have hm₁ := orthogonalSign_eq_minus_of_ne_plus hevenV hplus
    have hm₂ : Q₂.orthogonalSign = .minus := hsign.symm.trans hm₁
    have hnot₁ := (orthogonalSign_eq_minus_iff_of_even hevenV).mp hm₁
    have hnot₂ := (orthogonalSign_eq_minus_iff_of_even hevenW).mp hm₂
    by_cases h2 : (2 : K) = 0
    · have : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
      rcases equivalent_hyperbolicPi_or_ellipticProdHyperbolicPi_of_charTwo hQ₁ with
        ⟨m₁, hm₁', he₁⟩ | ⟨k₁, hk₁, he₁⟩
      · exact absurd (by rw [show Module.finrank K V / 2 = m₁ by omega]; exact he₁) hnot₁
      · rcases equivalent_hyperbolicPi_or_ellipticProdHyperbolicPi_of_charTwo hQ₂ with
          ⟨m₂, hm₂', he₂⟩ | ⟨k₂, hk₂, he₂⟩
        · exact absurd (by rw [show Module.finrank K W / 2 = m₂ by omega]; exact he₂) hnot₂
        · have hk : k₁ = k₂ := by omega
          subst hk; exact he₁.trans he₂.symm
    · let _ : Invertible (2 : K) := invertibleOfNonzero h2
      have hnd₁ := nondegenerate_of_polarBilin_nondegenerate hQ₁
      have hnd₂ := nondegenerate_of_polarBilin_nondegenerate hQ₂
      have hm_eq : Module.finrank K V = 2 * (Module.finrank K V / 2) := by
        rcases hevenV with ⟨m, hm⟩; omega
      have hsd1 := signedDiscr_ne_zero_of_not_equivalent_hyperbolicPi hnd₁ hm_eq hnot₁
      have hsd2 := signedDiscr_ne_zero_of_not_equivalent_hyperbolicPi hnd₂ (hdim.symm.trans hm_eq)
        (by rwa [← hdim] at hnot₂)
      rw [QuadraticForm.equivalent_iff_finrank_eq_and_discr_eq_of_finite Q₁ hnd₁ Q₂ hnd₂]
      refine ⟨hdim, ?_⟩
      rw [TauCeti.RegularFormClass.discr_eq_sign_add_signedDiscr,
        TauCeti.RegularFormClass.discr_eq_sign_add_signedDiscr,
        TauCeti.rank_formClass, TauCeti.rank_formClass, hdim, squareClass_eq_of_ne_zero hsd1 hsd2]

private lemma orthogonalSign_ellipticPlane_prod_hyperbolicPi (K : Type*) [Field K] [Finite K]
    (k : ℕ) :
    orthogonalSign ((ellipticPlane K (Aschbacher.anisotropicCoeff K)).prod (hyperbolicPi K k)) =
      .minus := by
  have hfin : Module.finrank K ((Fin 2 → K) × (Fin k → Fin 2 → K)) = 2 * (k + 1) := by
    simp [Module.finrank_prod, Module.finrank_pi_fintype]; ring
  have heven : Even (Module.finrank K ((Fin 2 → K) × (Fin k → Fin 2 → K))) :=
    ⟨k + 1, by rw [hfin]; ring⟩
  rw [orthogonalSign_eq_minus_iff_of_even heven, hfin, Nat.mul_div_right (k + 1) (by decide)]
  intro ⟨e⟩
  by_cases h2 : (2 : K) = 0
  · have : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
    let hbE := hasSymplecticPolarBasis_ellipticPlane (K := K) (Aschbacher.anisotropicCoeff K)
    let hbH := hasSymplecticPolarBasis_hyperbolicPi K k
    have harf := arfInvariant_eq_of_isometryEquiv (hbE.prod hbH)
      (hasSymplecticPolarBasis_hyperbolicPi K (k + 1)) e
    rw [arfInvariant_prod hbE hbH, arfInvariant_ellipticPlane, arfInvariant_hyperbolicPi,
      arfInvariant_hyperbolicPi, add_zero] at harf
    exact Aschbacher.mk_anisotropicCoeff_ne_zero K harf
  · let _ : Invertible (2 : K) := invertibleOfNonzero h2
    have hE_nd := (anisotropic_ellipticPlane_anisotropicCoeff K).nondegenerate
    have hH_nd :=
      nondegenerate_of_polarBilin_nondegenerate (polarBilin_hyperbolicPi_nondegenerate K k)
    have hH1_nd := nondegenerate_of_polarBilin_nondegenerate
      (polarBilin_hyperbolicPi_nondegenerate K (k + 1))
    have hfc := congrArg TauCeti.RegularFormClass.signedDiscr
      ((TauCeti.formClass_eq_iff _ (hE_nd.prod hH_nd) _ hH1_nd).mpr ⟨e⟩)
    have heE : Even (Module.finrank K (Fin 2 → K)) := ⟨1, by simp⟩
    have heH : Even (Module.finrank K (Fin k → Fin 2 → K)) :=
      ⟨k, by simp [Module.finrank_pi_fintype]; ring⟩
    rw [signedDiscr_prod_even hE_nd hH_nd heE heH,
      signedDiscr_formClass_hyperbolicPi, signedDiscr_formClass_hyperbolicPi, add_zero] at hfc
    have hE1 : (ellipticPlane K (Aschbacher.anisotropicCoeff K)).Equivalent (hyperbolicPi K 1) := by
      rw [QuadraticForm.equivalent_iff_finrank_eq_and_discr_eq_of_finite _ hE_nd _
        (nondegenerate_of_polarBilin_nondegenerate (polarBilin_hyperbolicPi_nondegenerate K 1))]
      have hdim1 : Module.finrank K (Fin 1 → Fin 2 → K) = 2 := by
        simp [Module.finrank_pi_fintype]
      refine ⟨by simp [hdim1], ?_⟩
      rw [TauCeti.RegularFormClass.discr_eq_sign_add_signedDiscr,
        TauCeti.RegularFormClass.discr_eq_sign_add_signedDiscr,
        TauCeti.rank_formClass, TauCeti.rank_formClass, hfc, signedDiscr_formClass_hyperbolicPi,
        hdim1]
      simp
    have hs := orthogonalSign_eq_of_equivalent hE1
    simp at hs

private noncomputable def finTwoPiEquivFinEven {K : Type*} [CommRing K] {n m : ℕ}
    (hm : 2 * m = n) : (Fin m → Fin 2 → K) ≃ₗ[K] (Fin n → K) where
  toFun x k := x ⟨k.1 / 2, by omega⟩ ⟨k.1 % 2, by omega⟩
  invFun v i j := if j = 0 then v ⟨2 * i.1, by omega⟩ else v ⟨2 * i.1 + 1, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    ext i j; fin_cases j
    · simp [Nat.mul_mod_right]
    · simp [show (2 * i.1 + 1) / 2 = i.1 by omega, show (2 * i.1 + 1) % 2 = 1 by omega]
  right_inv v := by
    ext k
    rcases Nat.mod_two_eq_zero_or_one k.1 with hk | hk
    · simp [show (⟨k.1 % 2, by omega⟩ : Fin 2) = 0 from Fin.ext hk,
        show 2 * (k.1 / 2) = k.1 by omega]
    · simp [show (⟨k.1 % 2, by omega⟩ : Fin 2) = 1 from Fin.ext hk,
        show 2 * (k.1 / 2) + 1 = k.1 by omega]

private lemma hyperbolicQuadraticForm_apply (n : ℕ) (K : Type*) [CommRing K] (v : Fin n → K) :
    Aschbacher.hyperbolicQuadraticForm n K v =
      ∑ i : Fin (n / 2), v ⟨2 * i.1, by omega⟩ * v ⟨2 * i.1 + 1, by omega⟩ := by
  change (∑ i : Fin (n / 2), QuadraticMap.linMulLin
    (LinearMap.proj (R := K) (φ := fun _ : Fin n ↦ K) (⟨2 * i.val, by omega⟩ : Fin n))
    (LinearMap.proj (R := K) (φ := fun _ : Fin n ↦ K) (⟨2 * i.val + 1, by omega⟩ : Fin n)) :
      QuadraticForm K (Fin n → K)) v = _
  simp only [sum_apply, QuadraticMap.linMulLin_apply, LinearMap.proj_apply]

private lemma standardQuadraticForm_zero_apply {n p f : ℕ} [Fact p.Prime] (hn : 0 < n)
    (v : Fin n → GaloisField p f) :
    Aschbacher.standardQuadraticForm .zero n p f v =
      Aschbacher.hyperbolicQuadraticForm n (GaloisField p f) v +
        v ⟨n - 1, by omega⟩ * v ⟨n - 1, by omega⟩ := by
  let K := GaloisField p f
  let pn : (Fin n → K) →ₗ[K] K :=
    LinearMap.proj (R := K) (φ := fun _ : Fin n ↦ K) (⟨n - 1, by omega⟩ : Fin n)
  change (if h : 0 < n then Aschbacher.hyperbolicQuadraticForm n K + QuadraticMap.linMulLin pn pn
    else 0) v = _
  rw [dite_eq_left_iff.mpr fun h ↦ absurd hn h]
  simp only [add_apply, QuadraticMap.linMulLin_apply, LinearMap.proj_apply, pn]; rfl

private lemma standardQuadraticForm_minus_apply {n p f : ℕ} [Fact p.Prime] (hn : 2 ≤ n)
    (v : Fin n → GaloisField p f) :
    Aschbacher.standardQuadraticForm .minus n p f v =
      (∑ i : Fin (n / 2 - 1), v ⟨2 * i.1, by omega⟩ * v ⟨2 * i.1 + 1, by omega⟩) +
        (v ⟨n - 2, by omega⟩ * v ⟨n - 2, by omega⟩ -
          v ⟨n - 2, by omega⟩ * v ⟨n - 1, by omega⟩ +
          Aschbacher.anisotropicCoeff (GaloisField p f) *
            (v ⟨n - 1, by omega⟩ * v ⟨n - 1, by omega⟩)) := by
  let K := GaloisField p f
  let p0 : (Fin n → K) →ₗ[K] K :=
    LinearMap.proj (R := K) (φ := fun _ : Fin n ↦ K) (⟨n - 2, by omega⟩ : Fin n)
  let p1 : (Fin n → K) →ₗ[K] K :=
    LinearMap.proj (R := K) (φ := fun _ : Fin n ↦ K) (⟨n - 1, by omega⟩ : Fin n)
  change (if h : 2 ≤ n then (∑ i : Fin (n / 2 - 1), QuadraticMap.linMulLin
    (LinearMap.proj (R := K) (φ := fun _ : Fin n ↦ K) (⟨2 * i.val, by omega⟩ : Fin n))
    (LinearMap.proj (R := K) (φ := fun _ : Fin n ↦ K) (⟨2 * i.val + 1, by omega⟩ : Fin n))) +
    (QuadraticMap.linMulLin p0 p0 - QuadraticMap.linMulLin p0 p1 +
      Aschbacher.anisotropicCoeff K • QuadraticMap.linMulLin p1 p1) else 0) v = _
  rw [dite_eq_left_iff.mpr fun h ↦ absurd hn h]
  simp only [add_apply, sub_apply, smul_apply, sum_apply, QuadraticMap.linMulLin_apply,
    LinearMap.proj_apply, smul_eq_mul, p0, p1]; rfl

private lemma equivalent_hyperbolicPi_hyperbolicQuadraticForm (K : Type*) [CommRing K] {n : ℕ}
    (hn : Even n) :
    (hyperbolicPi K (n / 2)).Equivalent (Aschbacher.hyperbolicQuadraticForm n K) := by
  have hm : 2 * (n / 2) = n := by rcases hn with ⟨m, rfl⟩; omega
  let L := finTwoPiEquivFinEven (K := K) hm
  refine ⟨{ toLinearEquiv := L, map_app' := fun x ↦ ?_ }⟩
  change Aschbacher.hyperbolicQuadraticForm n K (L x) = hyperbolicPi K (n / 2) x
  rw [hyperbolicQuadraticForm_apply, hyperbolicPi_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [L, finTwoPiEquivFinEven, Nat.mul_mod_right, show (2 * i.1 + 1) / 2 = i.1 by omega,
    show (2 * i.1 + 1) % 2 = 1 by omega]

private lemma equivalent_ellipticProdHyperbolicPi_standardMinus (p f n : ℕ) [Fact p.Prime]
    (hn : Even n) (h2 : 2 ≤ n) :
    ((hyperbolicPi (GaloisField p f) (n / 2 - 1)).prod
      (ellipticPlane (GaloisField p f) (Aschbacher.anisotropicCoeff (GaloisField p f)))).Equivalent
        (Aschbacher.standardQuadraticForm .minus n p f) := by
  let K := GaloisField p f
  let k := n / 2 - 1
  have hm : 2 * k + 2 = n := by rcases hn with ⟨m, rfl⟩; omega
  let L : ((Fin k → Fin 2 → K) × (Fin 2 → K)) ≃ₗ[K] (Fin n → K) :=
    { toFun := fun q r ↦
        if hr : r.1 < 2 * k then q.1 ⟨r.1 / 2, by omega⟩ ⟨r.1 % 2, by omega⟩
        else if r.1 = 2 * k then -q.2 0 else q.2 1
      invFun := fun v ↦
        (fun i j ↦ if j = 0 then v ⟨2 * i.1, by omega⟩ else v ⟨2 * i.1 + 1, by omega⟩,
         ![-v ⟨n - 2, by omega⟩, v ⟨n - 1, by omega⟩])
      map_add' := fun q₁ q₂ ↦ by
        ext r
        by_cases hr : r.1 < 2 * k
        · simp [hr]
        · by_cases hr2 : r.1 = 2 * k <;> simp [hr, hr2]; ring
      map_smul' := fun c q ↦ by
        ext r
        by_cases hr : r.1 < 2 * k
        · simp [hr]
        · by_cases hr2 : r.1 = 2 * k <;> simp [hr, hr2]
      left_inv := fun q ↦ Prod.ext (by
        ext i j; fin_cases j
        · simp [show 2 * i.1 < 2 * k by omega, Nat.mul_mod_right]
        · simp [show 2 * i.1 + 1 < 2 * k by omega, show (2 * i.1 + 1) / 2 = i.1 by omega,
            show (2 * i.1 + 1) % 2 = 1 by omega]) (by
        ext j; fin_cases j
        · simp [show n - 2 = 2 * k by omega]
        · simp [show ¬ (n - 1 < 2 * k) by omega, show n - 1 ≠ 2 * k by omega])
      right_inv := fun v ↦ by
        ext r; dsimp only
        by_cases hr1 : r.1 < 2 * k
        · simp only [hr1, ↓reduceDIte]
          rcases Nat.mod_two_eq_zero_or_one r.1 with hr | hr
          · simp [show (⟨r.1 % 2, by omega⟩ : Fin 2) = 0 from Fin.ext hr,
              show 2 * (r.1 / 2) = r.1 by omega]
          · simp [show (⟨r.1 % 2, by omega⟩ : Fin 2) = 1 from Fin.ext hr,
              show 2 * (r.1 / 2) + 1 = r.1 by omega]
        · by_cases hr2 : r.1 = 2 * k
          · have hn2 : n - 2 < n := by omega
            have hr' : r = ⟨n - 2, hn2⟩ := Fin.ext (by dsimp only; rw [hr2]; omega)
            rw [hr']
            simp [show n - 2 = 2 * k by omega]
          · have hrlt : r.1 < n := r.2
            have hn1 : n - 1 < n := by omega
            have hr' : r = ⟨n - 1, hn1⟩ := Fin.ext (by dsimp only; omega)
            rw [hr']
            simp [show ¬ (n - 1 < 2 * k) by omega, show n - 1 ≠ 2 * k by omega] }
  refine ⟨{ toLinearEquiv := L, map_app' := fun x ↦ ?_ }⟩
  change Aschbacher.standardQuadraticForm .minus n p f (L x) =
    ((hyperbolicPi K k).prod (ellipticPlane K (Aschbacher.anisotropicCoeff K))) x
  rw [standardQuadraticForm_minus_apply h2, QuadraticMap.prod_apply, hyperbolicPi_apply,
    ellipticPlane_apply]
  have hsum : (∑ i : Fin (n / 2 - 1), L x ⟨2 * i.1, by omega⟩ * L x ⟨2 * i.1 + 1, by omega⟩) =
      ∑ i : Fin k, x.1 i 0 * x.1 i 1 :=
    Finset.sum_congr rfl fun i _ ↦ by
      simp [L, show 2 * i.1 < 2 * k by omega, show 2 * i.1 + 1 < 2 * k by omega,
        Nat.mul_mod_right, show (2 * i.1 + 1) / 2 = i.1 by omega,
        show (2 * i.1 + 1) % 2 = 1 by omega]
  have hp0 : L x ⟨n - 2, by omega⟩ = -x.2 0 := by
    simp [L, show n - 2 = 2 * k by omega]
  have hp1 : L x ⟨n - 1, by omega⟩ = x.2 1 := by
    simp [L, show ¬ (n - 1 < 2 * k) by omega, show n - 1 ≠ 2 * k by omega]
  rw [hsum, hp0, hp1]; ring

/-- For `ε ≠ .zero` and `Even n`, `Aschbacher.standardQuadraticForm ε n p f` has nondegenerate
polar bilinear form. -/
theorem polarBilin_standardQuadraticForm_nondegenerate_of_ne_zero {ε : Aschbacher.OrthogonalSign}
    (hε : ε ≠ .zero) {n p f : ℕ} [Fact p.Prime] (hn : Even n)
    (hmin : ε = .minus → 2 ≤ n) :
    (Aschbacher.standardQuadraticForm ε n p f).polarBilin.Nondegenerate := by
  cases ε with
  | zero => exact absurd rfl hε
  | plus =>
    exact polarBilin_nondegenerate_of_equivalent (polarBilin_hyperbolicPi_nondegenerate _ _)
      (equivalent_hyperbolicPi_hyperbolicQuadraticForm _ hn)
  | minus =>
    exact polarBilin_nondegenerate_of_equivalent
      (polarBilin_prod_nondegenerate (polarBilin_hyperbolicPi_nondegenerate _ _)
        (polarBilin_ellipticPlane_anisotropicCoeff_nondegenerate _))
      (equivalent_ellipticProdHyperbolicPi_standardMinus p f n hn (hmin rfl))

/-- For `Odd p` and `Odd n`, `Aschbacher.standardQuadraticForm .zero n p f` has nondegenerate
polar bilinear form. -/
theorem polarBilin_standardQuadraticForm_zero_nondegenerate {n p f : ℕ} [Fact p.Prime]
    (hp : Odd p) (hn : Odd n) :
    (Aschbacher.standardQuadraticForm .zero n p f).polarBilin.Nondegenerate := by
  let K := GaloisField p f
  have h2 : (2 : K) ≠ 0 := fun hzero ↦ by
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using hzero)
    have hpeq : p = 2 := (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp hdvd
    rw [hpeq] at hp
    exact Nat.not_odd_iff_even.mpr (by decide) hp
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  have hn_pos : 0 < n := by rcases hn with ⟨m, rfl⟩; omega
  let m := n / 2
  have hm : 2 * m + 1 = n := by rcases hn with ⟨k, rfl⟩; omega
  let L : ((Fin m → Fin 2 → K) × K) ≃ₗ[K] (Fin n → K) :=
    { toFun := fun q r ↦
        if hr : r.1 < 2 * m then q.1 ⟨r.1 / 2, by omega⟩ ⟨r.1 % 2, by omega⟩ else q.2
      invFun := fun v ↦
        (fun i j ↦ if j = 0 then v ⟨2 * i.1, by omega⟩ else v ⟨2 * i.1 + 1, by omega⟩,
         v ⟨n - 1, by omega⟩)
      map_add' := fun _ _ ↦ by
        ext r; by_cases hr : r.1 < 2 * m <;> simp [hr]
      map_smul' := fun _ _ ↦ by
        ext r; by_cases hr : r.1 < 2 * m <;> simp [hr]
      left_inv := fun q ↦ Prod.ext (by
        ext i j; fin_cases j
        · simp [show 2 * i.1 < 2 * m by omega, Nat.mul_mod_right]
        · simp [show 2 * i.1 + 1 < 2 * m by omega, show (2 * i.1 + 1) / 2 = i.1 by omega,
            show (2 * i.1 + 1) % 2 = 1 by omega]) (by simp [show ¬ (n - 1 < 2 * m) by omega])
      right_inv := fun v ↦ by
        ext r; dsimp only
        by_cases hr : r.1 < 2 * m
        · simp only [hr, ↓reduceDIte]
          rcases Nat.mod_two_eq_zero_or_one r.1 with hr' | hr'
          · simp [show (⟨r.1 % 2, by omega⟩ : Fin 2) = 0 from Fin.ext hr',
              show 2 * (r.1 / 2) = r.1 by omega]
          · simp [show (⟨r.1 % 2, by omega⟩ : Fin 2) = 1 from Fin.ext hr',
              show 2 * (r.1 / 2) + 1 = r.1 by omega]
        · have hrlt : r.1 < n := r.2
          have hn1 : n - 1 < n := by omega
          have hr' : r = ⟨n - 1, hn1⟩ := Fin.ext (by dsimp only; omega)
          rw [hr']
          simp [show ¬ (n - 1 < 2 * m) by omega] }
  have heqv : ((hyperbolicPi K m).prod (QuadraticMap.sq : QuadraticForm K K)).Equivalent
      (Aschbacher.standardQuadraticForm .zero n p f) := by
    refine ⟨{ toLinearEquiv := L, map_app' := fun x ↦ ?_ }⟩
    change Aschbacher.standardQuadraticForm .zero n p f (L x) =
      ((hyperbolicPi K m).prod (QuadraticMap.sq : QuadraticForm K K)) x
    rw [standardQuadraticForm_zero_apply hn_pos, hyperbolicQuadraticForm_apply,
      QuadraticMap.prod_apply, hyperbolicPi_apply, QuadraticMap.sq_apply]
    have hsum : (∑ i : Fin (n / 2), L x ⟨2 * i.1, by omega⟩ * L x ⟨2 * i.1 + 1, by omega⟩) =
        ∑ i : Fin m, x.1 i 0 * x.1 i 1 :=
      Finset.sum_congr rfl fun i _ ↦ by
        simp [L, show 2 * i.1 < 2 * m by omega, show 2 * i.1 + 1 < 2 * m by omega,
          Nat.mul_mod_right, show (2 * i.1 + 1) / 2 = i.1 by omega,
          show (2 * i.1 + 1) % 2 = 1 by omega]
    have hl : L x ⟨n - 1, by omega⟩ = x.2 := by simp [L, show ¬ (n - 1 < 2 * m) by omega]
    rw [hsum, hl]
  have hsq_nd : (QuadraticMap.sq : QuadraticForm K K).polarBilin.Nondegenerate :=
    polarBilin_nondegenerate_of_nondegenerate
      (by simpa using QuadraticMap.nondegenerate_smul_sq (one_ne_zero (α := K)))
  exact polarBilin_nondegenerate_of_equivalent
    (polarBilin_prod_nondegenerate (polarBilin_hyperbolicPi_nondegenerate K m) hsq_nd) heqv

/-- For `Even n`, `(Aschbacher.standardQuadraticForm .plus n p f).orthogonalSign = .plus`. -/
@[simp] theorem orthogonalSign_standardQuadraticForm_plus {n p f : ℕ} [Fact p.Prime]
    (hn : Even n) : (Aschbacher.standardQuadraticForm .plus n p f).orthogonalSign = .plus := by
  change (Aschbacher.hyperbolicQuadraticForm n (GaloisField p f)).orthogonalSign = .plus
  rw [← orthogonalSign_eq_of_equivalent (equivalent_hyperbolicPi_hyperbolicQuadraticForm _ hn),
    orthogonalSign_hyperbolicPi]

/-- For `Odd n`, `(Aschbacher.standardQuadraticForm .zero n p f).orthogonalSign = .zero`. -/
@[simp] theorem orthogonalSign_standardQuadraticForm_zero {n p f : ℕ} [Fact p.Prime] (hn : Odd n) :
    (Aschbacher.standardQuadraticForm .zero n p f).orthogonalSign = .zero :=
  orthogonalSign_of_odd (by simpa using hn)

/-- For `Even n` and `2 ≤ n`, `(Aschbacher.standardQuadraticForm .minus n p f).orthogonalSign =
.minus`. -/
@[simp] theorem orthogonalSign_standardQuadraticForm_minus {n p f : ℕ} [Fact p.Prime]
    (hn : Even n) (h2 : 2 ≤ n) :
    (Aschbacher.standardQuadraticForm .minus n p f).orthogonalSign = .minus := by
  rw [← orthogonalSign_eq_of_equivalent
      (equivalent_ellipticProdHyperbolicPi_standardMinus p f n hn h2)]
  exact (orthogonalSign_eq_of_equivalent ⟨QuadraticMap.IsometryEquiv.prodComm _ _⟩).trans
    (orthogonalSign_ellipticPlane_prod_hyperbolicPi _ _)

/-- Over any finite field `K`, for any even dimension `d` and any nonzero sign `σ ∈ {.plus,
.minus}` (with `2 ≤ d` when `σ = .minus`), there exists a polar-nondegenerate quadratic form on
`Fin d → K` with `orthogonalSign = σ`. -/
theorem exists_nondegenerate_orthogonalSign (K : Type*) [Field K] [Finite K] {d : ℕ}
    (hd : Even d) {σ : Aschbacher.OrthogonalSign} (hσ : σ ≠ .zero)
    (h2 : σ = .minus → 2 ≤ d) :
    ∃ Q : QuadraticForm K (Fin d → K), Q.polarBilin.Nondegenerate ∧ Q.orthogonalSign = σ := by
  cases σ with
  | zero => exact absurd rfl hσ
  | plus =>
    refine ⟨Aschbacher.hyperbolicQuadraticForm d K, ?_, ?_⟩
    · exact polarBilin_nondegenerate_of_equivalent (polarBilin_hyperbolicPi_nondegenerate K _)
        (equivalent_hyperbolicPi_hyperbolicQuadraticForm K hd)
    · rw [← orthogonalSign_eq_of_equivalent
          (equivalent_hyperbolicPi_hyperbolicQuadraticForm K hd), orthogonalSign_hyperbolicPi]
  | minus =>
    have hd2 : 2 ≤ d := h2 rfl
    let k := d / 2 - 1
    have hdim : 2 * (k + 1) = d := by rcases hd with ⟨m, rfl⟩; omega
    let eFin : ((Fin 2 → K) × (Fin k → Fin 2 → K)) ≃ₗ[K] (Fin d → K) :=
      (Module.finBasisOfFinrankEq K ((Fin 2 → K) × (Fin k → Fin 2 → K)) (by
        simp [Module.finrank_prod, Module.finrank_pi_fintype]; omega)).equivFun
    let Q0 := (ellipticPlane K (Aschbacher.anisotropicCoeff K)).prod (hyperbolicPi K k)
    let Q : QuadraticForm K (Fin d → K) := Q0.comp eFin.symm.toLinearMap
    have heqv : Q0.Equivalent Q := ⟨QuadraticMap.isometryEquivOfCompLinearEquiv Q0 eFin.symm⟩
    refine ⟨Q, polarBilin_nondegenerate_of_equivalent ?_ heqv, ?_⟩
    · exact polarBilin_prod_nondegenerate
        (polarBilin_ellipticPlane_anisotropicCoeff_nondegenerate K)
        (polarBilin_hyperbolicPi_nondegenerate K k)
    · rw [← orthogonalSign_eq_of_equivalent heqv]
      exact orthogonalSign_ellipticPlane_prod_hyperbolicPi K k

end NondegeneracyAndSign

/-! ### 3. Orthogonal-sum sign multiplication law -/

section SignMultiplication

private lemma two_le_finrank_of_orthogonalSign_eq_minus {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}
    (he : Even (Module.finrank K V)) (hm : Q.orthogonalSign = .minus) :
    2 ≤ Module.finrank K V := by
  by_contra! hlt
  have hz : Module.finrank K V = 0 := by rcases he with ⟨a, ha⟩; omega
  apply (orthogonalSign_eq_minus_iff_of_even he).mp hm
  rw [hz, Nat.zero_div]
  have : Subsingleton V := Module.finrank_zero_iff.mp hz
  refine ⟨{ toLinearEquiv := LinearEquiv.ofSubsingleton V _, map_app' := fun x ↦ ?_ }⟩
  simp [Subsingleton.elim x 0]

private lemma orthogonalSign_prod_even_plus_left {K V₁ V₂ : Type*} [Field K] [Finite K]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}
    (h₂ : Q₂.polarBilin.Nondegenerate)
    (he₁ : Even (Module.finrank K V₁)) (he₂ : Even (Module.finrank K V₂))
    (hs₁ : Q₁.orthogonalSign = .plus) :
    orthogonalSign (Q₁.prod Q₂) = Q₁.orthogonalSign.mul Q₂.orthogonalSign := by
  have he12 : Even (Module.finrank K (V₁ × V₂)) := by rw [Module.finrank_prod]; exact he₁.add he₂
  have hm₁₂ : Module.finrank K (V₁ × V₂) / 2 =
      Module.finrank K V₁ / 2 + Module.finrank K V₂ / 2 := by
    rw [Module.finrank_prod]
    rcases he₁ with ⟨a, ha⟩
    rcases he₂ with ⟨b, hb⟩
    omega
  have hq1 := (orthogonalSign_eq_plus_iff_of_even he₁).mp hs₁
  by_cases hs2 : Q₂.orthogonalSign = .plus
  · have hq2 := (orthogonalSign_eq_plus_iff_of_even he₂).mp hs2
    rw [hs₁, hs2, Aschbacher.OrthogonalSign.plus_mul, orthogonalSign_eq_plus_iff_of_even he12, hm₁₂]
    exact (hq1.prod hq2).trans ⟨isometryEquiv_hyperbolicPi_prod K _ _⟩
  · have hs2m := orthogonalSign_eq_minus_of_ne_plus he₂ hs2
    rw [hs₁, hs2m, Aschbacher.OrthogonalSign.plus_mul, orthogonalSign_eq_minus_iff_of_even he12,
      hm₁₂]
    intro hprod
    have hq2' : ((hyperbolicPi K (Module.finrank K V₁ / 2)).prod Q₂).Equivalent
        ((hyperbolicPi K (Module.finrank K V₁ / 2)).prod
          (hyperbolicPi K (Module.finrank K V₂ / 2))) :=
      ((hq1.symm.prod (QuadraticMap.Equivalent.refl Q₂)).trans hprod).trans
        ⟨(isometryEquiv_hyperbolicPi_prod K _ _).symm⟩
    have hcancel : Q₂.Equivalent (hyperbolicPi K (Module.finrank K V₂ / 2)) := by
      by_cases h2 : (2 : K) = 0
      · have : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
        exact equivalent_of_prod_equivalent_right_of_charTwo h₂
          (polarBilin_hyperbolicPi_nondegenerate K _) (polarBilin_hyperbolicPi_nondegenerate K _)
          hq2'
      · let _ : Invertible (2 : K) := invertibleOfNonzero h2
        exact TauCeti.equivalent_of_equivalent_prod
          (nondegenerate_of_polarBilin_nondegenerate (polarBilin_hyperbolicPi_nondegenerate K _))
          hq2'
    exact (orthogonalSign_eq_minus_iff_of_even he₂).mp hs2m hcancel

private lemma equivalent_elliptic_prod_hyperbolicPi_of_orthogonalSign_minus {K U : Type*}
    [Field K] [Finite K] [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    (Q : QuadraticForm K U) (hU : Q.polarBilin.Nondegenerate)
    (heU : Even (Module.finrank K U)) (hmU : Q.orthogonalSign = .minus) (k : ℕ)
    (hk : 2 * (k + 1) = Module.finrank K U) :
    Q.Equivalent
      ((ellipticPlane K (Aschbacher.anisotropicCoeff K)).prod (hyperbolicPi K k)) := by
  rw [equivalent_iff_finrank_eq_and_orthogonalSign_eq_of_even_of_finite heU
    ⟨k + 1, by simp [Module.finrank_prod, Module.finrank_pi_fintype]; ring⟩ hU
    (polarBilin_prod_nondegenerate
      (polarBilin_ellipticPlane_anisotropicCoeff_nondegenerate K)
      (polarBilin_hyperbolicPi_nondegenerate K k))]
  exact ⟨by
      simp only [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_self,
        Fintype.card_fin, smul_eq_mul, Finset.sum_const, Finset.card_univ, mul_one]
      omega,
    hmU.trans (orthogonalSign_ellipticPlane_prod_hyperbolicPi K k).symm⟩

private lemma orthogonalSign_prod_even_even {K V₁ V₂ : Type*} [Field K] [Finite K]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}
    (h₁ : Q₁.polarBilin.Nondegenerate) (h₂ : Q₂.polarBilin.Nondegenerate)
    (he₁ : Even (Module.finrank K V₁)) (he₂ : Even (Module.finrank K V₂)) :
    orthogonalSign (Q₁.prod Q₂) = Q₁.orthogonalSign.mul Q₂.orthogonalSign := by
  by_cases hs1 : Q₁.orthogonalSign = .plus
  · exact orthogonalSign_prod_even_plus_left h₂ he₁ he₂ hs1
  · by_cases hs2 : Q₂.orthogonalSign = .plus
    · rw [orthogonalSign_congr (QuadraticMap.IsometryEquiv.prodComm Q₁ Q₂),
        Aschbacher.OrthogonalSign.mul_comm]
      exact orthogonalSign_prod_even_plus_left h₁ he₂ he₁ hs2
    · have hs1m := orthogonalSign_eq_minus_of_ne_plus he₁ hs1
      have hs2m := orthogonalSign_eq_minus_of_ne_plus he₂ hs2
      have he12 : Even (Module.finrank K (V₁ × V₂)) := by
        rw [Module.finrank_prod]; exact he₁.add he₂
      have hm₁₂ : Module.finrank K (V₁ × V₂) / 2 =
          Module.finrank K V₁ / 2 + Module.finrank K V₂ / 2 := by
        rw [Module.finrank_prod]
        rcases he₁ with ⟨a, ha⟩
        rcases he₂ with ⟨b, hb⟩
        omega
      rw [hs1m, hs2m, Aschbacher.OrthogonalSign.minus_mul_minus,
        orthogonalSign_eq_plus_iff_of_even he12, hm₁₂]
      have hpos1 := two_le_finrank_of_orthogonalSign_eq_minus he₁ hs1m
      have hpos2 := two_le_finrank_of_orthogonalSign_eq_minus he₂ hs2m
      let E := ellipticPlane K (Aschbacher.anisotropicCoeff K)
      let k₁ := Module.finrank K V₁ / 2 - 1
      let k₂ := Module.finrank K V₂ / 2 - 1
      have hk1 : 2 * (k₁ + 1) = Module.finrank K V₁ := by rcases he₁ with ⟨a, ha⟩; omega
      have hk2 : 2 * (k₂ + 1) = Module.finrank K V₂ := by rcases he₂ with ⟨b, hb⟩; omega
      have heq1 := equivalent_elliptic_prod_hyperbolicPi_of_orthogonalSign_minus
        Q₁ h₁ he₁ hs1m k₁ hk1
      have heq2 := equivalent_elliptic_prod_hyperbolicPi_of_orthogonalSign_minus
        Q₂ h₂ he₂ hs2m k₂ hk2
      have hprod_eq : (Q₁.prod Q₂).Equivalent ((E.prod E).prod (hyperbolicPi K (k₁ + k₂))) := by
        have hre : ((E.prod (hyperbolicPi K k₁)).prod (E.prod (hyperbolicPi K k₂))).Equivalent
            ((E.prod E).prod ((hyperbolicPi K k₁).prod (hyperbolicPi K k₂))) :=
          ⟨(QuadraticMap.IsometryEquiv.prodAssoc E (hyperbolicPi K k₁)
              (E.prod (hyperbolicPi K k₂))).trans
            (((QuadraticMap.IsometryEquiv.refl E).prod (QuadraticMap.IsometryEquiv.prodLeftComm
              (hyperbolicPi K k₁) E (hyperbolicPi K k₂))).trans
              ((QuadraticMap.IsometryEquiv.prodAssoc E E
                ((hyperbolicPi K k₁).prod (hyperbolicPi K k₂))).symm))⟩
        exact ((heq1.prod heq2).trans hre).trans ((QuadraticMap.Equivalent.refl (E.prod E)).prod
          ⟨isometryEquiv_hyperbolicPi_prod K k₁ k₂⟩)
      have hEE : (E.prod E).Equivalent (hyperbolicPi K 2) := by
        by_cases h2 : (2 : K) = 0
        · have : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
          let h11 := isometryEquiv_hyperbolicPlane_hyperbolicPi_one K
          exact ((equivalent_ellipticPlane_prod K (Aschbacher.anisotropicCoeff K)).trans
            ⟨h11.prod h11⟩).trans ⟨isometryEquiv_hyperbolicPi_prod K 1 1⟩
        · let _ : Invertible (2 : K) := invertibleOfNonzero h2
          have hEE_nd := (anisotropic_ellipticPlane_anisotropicCoeff K).nondegenerate.prod
            (anisotropic_ellipticPlane_anisotropicCoeff K).nondegenerate
          have hH2_nd := nondegenerate_of_polarBilin_nondegenerate
            (polarBilin_hyperbolicPi_nondegenerate K 2)
          have hdim_eq : Module.finrank K ((Fin 2 → K) × (Fin 2 → K)) =
              Module.finrank K (Fin 2 → Fin 2 → K) := by
            simp [Module.finrank_prod, Module.finrank_pi_fintype]
          rw [QuadraticForm.equivalent_iff_finrank_eq_and_discr_eq_of_finite _ hEE_nd _ hH2_nd]
          refine ⟨hdim_eq, ?_⟩
          have hsd_E := signedDiscr_prod_even
            (anisotropic_ellipticPlane_anisotropicCoeff K).nondegenerate
            (anisotropic_ellipticPlane_anisotropicCoeff K).nondegenerate
            ⟨1, by simp⟩ ⟨1, by simp⟩
          rw [TauCeti.RegularFormClass.discr_eq_sign_add_signedDiscr,
            TauCeti.RegularFormClass.discr_eq_sign_add_signedDiscr,
            TauCeti.rank_formClass, TauCeti.rank_formClass, hdim_eq, hsd_E,
            ZModModule.add_self, signedDiscr_formClass_hyperbolicPi]
      have hfin : 2 + (k₁ + k₂) = Module.finrank K V₁ / 2 + Module.finrank K V₂ / 2 := by omega
      exact hprod_eq.trans ((hEE.prod (QuadraticMap.Equivalent.refl _)).trans
        (by rw [← hfin]; exact ⟨isometryEquiv_hyperbolicPi_prod K 2 (k₁ + k₂)⟩))

/-- **Orthogonal-sum sign law (`[KL Prop 2.5.11(ii)]`, left even)**: when `V₁` is even-dimensional
and both `Q₁, Q₂` are polar-nondegenerate, `orthogonalSign (Q₁.prod Q₂) = Q₁.orthogonalSign.mul
Q₂.orthogonalSign`. -/
theorem orthogonalSign_prod_of_even_left {K V₁ V₂ : Type*} [Field K] [Finite K]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}
    (h₁ : Q₁.polarBilin.Nondegenerate) (h₂ : Q₂.polarBilin.Nondegenerate)
    (he₁ : Even (Module.finrank K V₁)) :
    orthogonalSign (Q₁.prod Q₂) = Q₁.orthogonalSign.mul Q₂.orthogonalSign := by
  rcases Nat.even_or_odd (Module.finrank K V₂) with he₂ | ho₂
  · exact orthogonalSign_prod_even_even h₁ h₂ he₁ he₂
  · have ho12 : Odd (Module.finrank K (V₁ × V₂)) := by
      rw [Module.finrank_prod]; exact he₁.add_odd ho₂
    rw [orthogonalSign_of_odd ho12, orthogonalSign_of_odd ho₂, Aschbacher.OrthogonalSign.mul_zero]

/-- **Orthogonal-sum sign law (`[KL Prop 2.5.11(ii)]`, right even)**: when `V₂` is even-dimensional
and both `Q₁, Q₂` are polar-nondegenerate, `orthogonalSign (Q₁.prod Q₂) = Q₁.orthogonalSign.mul
Q₂.orthogonalSign`. -/
theorem orthogonalSign_prod_of_even_right {K V₁ V₂ : Type*} [Field K] [Finite K]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}
    (h₁ : Q₁.polarBilin.Nondegenerate) (h₂ : Q₂.polarBilin.Nondegenerate)
    (he₂ : Even (Module.finrank K V₂)) :
    orthogonalSign (Q₁.prod Q₂) = Q₁.orthogonalSign.mul Q₂.orthogonalSign := by
  rw [orthogonalSign_congr (QuadraticMap.IsometryEquiv.prodComm Q₁ Q₂),
    orthogonalSign_prod_of_even_left h₂ h₁ he₂, Aschbacher.OrthogonalSign.mul_comm]

/-- **Orthogonal-sum sign law (`[KL Prop 2.5.11(ii)]`)**: whenever at least one of `V₁, V₂` is
even-dimensional and both `Q₁, Q₂` are polar-nondegenerate, `orthogonalSign (Q₁.prod Q₂) =
Q₁.orthogonalSign.mul Q₂.orthogonalSign`. -/
theorem orthogonalSign_prod {K V₁ V₂ : Type*} [Field K] [Finite K]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}
    (h₁ : Q₁.polarBilin.Nondegenerate) (h₂ : Q₂.polarBilin.Nondegenerate)
    (he : Even (Module.finrank K V₁) ∨ Even (Module.finrank K V₂)) :
    orthogonalSign (Q₁.prod Q₂) = Q₁.orthogonalSign.mul Q₂.orthogonalSign :=
  he.elim (orthogonalSign_prod_of_even_left h₁ h₂) (orthogonalSign_prod_of_even_right h₁ h₂)

/-- **Orthogonal-complement sign law**: for a polar-nondegenerate subspace `U ≤ V` of a
polar-nondegenerate quadratic space `(V, Q)`, `Q.orthogonalSign = (orthogonalSign (Q.restrict
U)).mul (orthogonalSign (Q.restrict (Q.polarBilin.orthogonal U)))` whenever `U` has even dimension
or `V` has odd dimension. -/
theorem orthogonalSign_eq_mul_restrict_orthogonal {K V : Type*} [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate)
    (U : Submodule K V) (hU : (Q.restrict U).polarBilin.Nondegenerate)
    (hpar : Even (Module.finrank K U) ∨ Odd (Module.finrank K V)) :
    Q.orthogonalSign =
      (orthogonalSign (Q.restrict U)).mul
        (orthogonalSign (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin U))) := by
  have hcomp := isCompl_orthogonal_of_polarBilin_nondegenerate Q U hU
  have hUperp := nondegenerate_polarBilin_restrict_orthogonal hQ U hU
  rw [← orthogonalSign_congr (QuadraticMap.IsometryEquiv.prodRestrictOrthogonal Q U hcomp)]
  have heven : Even (Module.finrank K U) ∨
      Even (Module.finrank K (LinearMap.BilinForm.orthogonal Q.polarBilin U)) := by
    rcases hpar with heU | hoV
    · exact Or.inl heU
    · have hsum := Submodule.finrank_add_eq_of_isCompl hcomp
      rcases Nat.even_or_odd (Module.finrank K U) with heU | hoU
      · exact Or.inl heU
      · right; rcases hoU with ⟨a, ha⟩; rcases hoV with ⟨b, hb⟩; exact ⟨b - a, by omega⟩
  exact orthogonalSign_prod hU hUperp heven

/-- Sharpness counterexample for `orthogonalSign_prod` and
`orthogonalSign_eq_mul_restrict_orthogonal`: decomposing `hyperbolicPlane (ZMod 3)` along the
nonsingular $1$-subspace `K ∙ ![1, 1]` yields two odd-dimensional summands whose orthogonal signs
multiply to `.zero`, whereas `hyperbolicPlane (ZMod 3)` has sign `.plus`. -/
theorem hyperbolicPlane_zmod3_orthogonalSign_ne_mul_restrict :
    let Q := hyperbolicPlane (ZMod 3)
    let U : Submodule (ZMod 3) (Fin 2 → ZMod 3) := Submodule.span (ZMod 3) {![1, 1]}
    Q.polarBilin.Nondegenerate ∧ (Q.restrict U).polarBilin.Nondegenerate ∧
      Q.orthogonalSign ≠ (orthogonalSign (Q.restrict U)).mul
        (orthogonalSign (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin U))) := by
  dsimp only
  let Q := hyperbolicPlane (ZMod 3)
  let U : Submodule (ZMod 3) (Fin 2 → ZMod 3) := Submodule.span (ZMod 3) {![1, 1]}
  have hQ := polarBilin_hyperbolicPlane_nondegenerate (ZMod 3)
  have hdimU : Module.finrank (ZMod 3) U = 1 := finrank_span_singleton (by decide)
  have hU : (Q.restrict U).polarBilin.Nondegenerate := by
    refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
      (QuadraticMap.isSymm_polarBilin (Q.restrict U)).isRefl).mpr fun x hx ↦ ?_
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp x.2
    have hself := hx ⟨![1, 1], Submodule.subset_span (Set.mem_singleton _)⟩
    have hv : (x : Fin 2 → ZMod 3) = c • ![1, 1] := hc.symm
    change Q.polarBilin (x : Fin 2 → ZMod 3) ![1, 1] = 0 at hself
    rw [hv, map_smul, LinearMap.smul_apply, polarBilin_hyperbolicPlane_apply, smul_eq_mul] at hself
    have hval : (1 * 1 + 1 * 1 : ZMod 3) = 2 := by decide
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hval] at hself
    have hc0 : c = 0 := (mul_eq_zero.mp hself).resolve_right (by decide)
    exact Subtype.ext (by change (x : Fin 2 → ZMod 3) = 0; rw [hv, hc0, zero_smul])
  have hsignQ : Q.orthogonalSign = .plus := by
    rw [orthogonalSign_eq_of_equivalent ⟨isometryEquiv_hyperbolicPlane_hyperbolicPi_one (ZMod 3)⟩,
      orthogonalSign_hyperbolicPi]
  have hsignU : orthogonalSign (Q.restrict U) = .zero :=
    orthogonalSign_of_odd (by rw [hdimU]; exact odd_one)
  refine ⟨hQ, hU, ?_⟩
  rw [hsignQ, hsignU, Aschbacher.OrthogonalSign.zero_mul]
  decide

end SignMultiplication

end QuadraticForm
