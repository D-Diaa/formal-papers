module

public import PaperLib.RepresentationTheory.Weingarten.MonotoneFactorization
public import PaperLib.RepresentationTheory.Weingarten.OrthogonalSymplectic

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.GroupTheory.Perm.Partition

/-!
# Hecke–Jucys–Murphy Factorizations and Orthogonal/Symplectic Gram Matrices

Group-algebra factorizations and complex-parameterized pairing Gram matrices for the orthogonal
and symplectic Weingarten calculus (the group-algebra inverse characterization, operator-norm
invertibility, and convergent monotone-walk $1/N$ series are developed in
`PaperLib.RepresentationTheory.Weingarten.WeingartenSeries`):

1. **Hyperoctahedral idempotents**: `Weingarten.hyperoctahedralIdempotent` ($M_d$) and
   `Weingarten.hyperoctahedralSignedIdempotent` ($M_d^\varepsilon$) in
   $\mathbb{C}[\mathfrak{S}_{2d}]$, with $\mathcal{H}_d$-invariance/equivariance and idempotence.
2. **Odd-to-even Jucys–Murphy shift identities**: $J_{2r+1} M_d = (1 + J_{2r}) M_d$ and
   $J_{2r+1} M_d^\varepsilon = (J_{2r} - 1) M_d^\varepsilon$, together with
   `Weingarten.evenJucysMurphyProd` and `Weingarten.oddJucysMurphyProd`.
3. **Zinn-Justin / Matsumoto coset-sum factorizations**: `Weingarten.orthoCosetSumElem` and
   `Weingarten.sympCosetSumElem` factored as products of `evenJucysMurphyProd` with $M_d$ and
   $M_d^\varepsilon$.
4. **Complex-parameterized pairing Gram matrices and Weingarten functions**:
   `Weingarten.orthoPairingGramMatrix`, `Weingarten.sympPairingGramMatrix`,
   `Weingarten.orthoWeingartenComplex`, and `Weingarten.sympWeingartenComplex`, proving
   double-coset invariance/equivariance and inverse-Gram evaluation at $\sigma^{-1}\tau$.

## Main declarations

- `Weingarten.hyperoctahedralIdempotent`, `Weingarten.hyperoctahedralSignedIdempotent`,
  `Weingarten.hyperoctahedralIdempotent_mul_self`,
  `Weingarten.hyperoctahedralSignedIdempotent_mul_self`.
- `Weingarten.jucysMurphy_odd_mul_hyperoctahedralIdempotent`,
  `Weingarten.jucysMurphy_odd_mul_hyperoctahedralSignedIdempotent`,
  `Weingarten.evenJucysMurphyProd`, `Weingarten.oddJucysMurphyProd`,
  `Weingarten.evenJucysMurphyProd_mul_oddJucysMurphyProd_eq_sum_orbitCount`,
  `Weingarten.oddJucysMurphyProd_mul_hyperoctahedralIdempotent`,
  `Weingarten.oddJucysMurphyProd_mul_hyperoctahedralSignedIdempotent`.
- `Weingarten.orbitCount_cosetLoopPerm`, `Weingarten.cosetLoopPerm_swap_mul`,
  `Weingarten.orthoCosetSumElem`, `Weingarten.sympCosetSumElem`,
  `Weingarten.orthoCosetSumElem_eq_evenJucysMurphyProd_mul`,
  `Weingarten.sympCosetSumElem_eq_evenJucysMurphyProd_mul`.
- `Weingarten.orthoPairingGramMatrix`, `Weingarten.sympPairingGramMatrix`,
  `Weingarten.orthoWeingartenComplex`, `Weingarten.sympWeingartenComplex`,
  `Weingarten.orthoWeingartenComplex_inv_mul_eq_inv_gramMatrix`,
  `Weingarten.sympWeingartenComplex_inv_mul_eq_inv_gramMatrix`,
  `Weingarten.orthoWeingartenComplex_eq_of_pairCosetType_eq`.
-/

public section

open TauCeti
open scoped Matrix BigOperators MonoidAlgebra

namespace Weingarten

/-! ### 1. Hyperoctahedral idempotents -/

/-- Membership in `Weingarten.hyperoctahedralPairSubgroup d` is decidable via commutation with
`Weingarten.basePairing d`. -/
instance instDecidablePredMemHyperoctahedralPairSubgroup (d : ℕ) :
    DecidablePred (· ∈ hyperoctahedralPairSubgroup d) :=
  fun ζ ↦ decidable_of_iff (basePairing d * ζ = ζ * basePairing d)
    mem_hyperoctahedralPairSubgroup_iff.symm

private def pairIdxEquiv (d : ℕ) : Fin d × Bool ≃ Fin (2 * d) where
  toFun p := if p.2 then ⟨2 * p.1.1 + 1, by omega⟩ else ⟨2 * p.1.1, by omega⟩
  invFun x := (⟨x.1 / 2, by omega⟩, decide (x.1 % 2 = 1))
  left_inv := fun ⟨_, b⟩ ↦ by cases b <;> ext <;> simp; omega
  right_inv x := by ext; have := x.2; dsimp only; split_ifs <;> simp_all <;> omega

private lemma two_pow_mul_factorial_ne_zero (d : ℕ) : ((2 ^ d * d.factorial : ℕ) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.pow_pos (by decide)) d.factorial_pos).ne'

private def permChar {α : Type*} [Fintype α] [DecidableEq α] (s : Bool) (g : Equiv.Perm α) : ℂ :=
  if s then ((Equiv.Perm.sign g : ℤ) : ℂ) else 1

private def stepSign (s : Bool) : ℂ := if s then -1 else 1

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

private lemma permChar_swap {α : Type*} [Fintype α] [DecidableEq α] (s : Bool)
    {a b : α} (hab : a ≠ b) : permChar s (Equiv.swap a b) = stepSign s := by
  cases s
  · rfl
  · simp only [permChar, stepSign, ↓reduceIte, Equiv.Perm.sign_swap hab]; norm_num

private noncomputable def charIdempotent (d : ℕ) (s : Bool) :
    MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d))) :=
  (((2 ^ d * d.factorial : ℕ) : ℂ)⁻¹) •
    ∑ ζ : hyperoctahedralPairSubgroup d, MonoidAlgebra.single ζ.1 (permChar s ζ.1)

private lemma coeff_charIdempotent (d : ℕ) (s : Bool) (π : Equiv.Perm (Fin (2 * d))) :
    (charIdempotent d s).coeff π =
      if π ∈ hyperoctahedralPairSubgroup d then
        ((2 ^ d * d.factorial : ℕ) : ℂ)⁻¹ * permChar s π
      else 0 := by
  classical
  rw [charIdempotent, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
    MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  by_cases hπ : π ∈ hyperoctahedralPairSubgroup d
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hπ h, Finset.sum_eq_single ⟨π, hπ⟩]
    · simp
    · intro ζ _ hne
      rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (fun h ↦ hne (Subtype.ext h.symm))]
    · exact fun habs ↦ absurd (Finset.mem_univ _) habs
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hπ, Finset.sum_eq_zero, mul_zero]
    intro ζ _; simp [MonoidAlgebra.coeff_single, show π ≠ ζ.1 from fun h ↦ hπ (h ▸ ζ.2)]

private lemma single_mul_charIdempotent {d : ℕ} (s : Bool) {ζ : Equiv.Perm (Fin (2 * d))}
    (hζ : ζ ∈ hyperoctahedralPairSubgroup d) :
    MonoidAlgebra.single ζ 1 * charIdempotent d s = permChar s ζ • charIdempotent d s := by
  rw [charIdempotent, Algebra.mul_smul_comm, smul_comm (permChar s ζ)]; congr 1
  rw [Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_equiv (Equiv.mulLeft (⟨ζ, hζ⟩ : hyperoctahedralPairSubgroup d))
    (fun _ ↦ by simp) fun η _ ↦ ?_
  simp only [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.smul_single, smul_eq_mul]
  congr 1; change permChar s η.1 = permChar s ζ * permChar s (ζ * η.1)
  rw [permChar_mul, ← mul_assoc, permChar_mul_self, one_mul]

private lemma charIdempotent_mul_single {d : ℕ} (s : Bool) {ζ : Equiv.Perm (Fin (2 * d))}
    (hζ : ζ ∈ hyperoctahedralPairSubgroup d) :
    charIdempotent d s * MonoidAlgebra.single ζ 1 = permChar s ζ • charIdempotent d s := by
  rw [charIdempotent, Algebra.smul_mul_assoc, smul_comm (permChar s ζ)]; congr 1
  rw [Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_equiv (Equiv.mulRight (⟨ζ, hζ⟩ : hyperoctahedralPairSubgroup d))
    (fun _ ↦ by simp) fun η _ ↦ ?_
  simp only [MonoidAlgebra.single_mul_single, mul_one, MonoidAlgebra.smul_single, smul_eq_mul]
  congr 1; change permChar s η.1 = permChar s ζ * permChar s (η.1 * ζ)
  rw [permChar_mul, mul_comm (permChar s η.1), ← mul_assoc, permChar_mul_self, one_mul]

private lemma charIdempotent_mul_self (d : ℕ) (s : Bool) :
    charIdempotent d s * charIdempotent d s = charIdempotent d s := by
  nth_rw 1 [charIdempotent]; rw [Algebra.smul_mul_assoc, Finset.sum_mul]
  have hterm (ζ : hyperoctahedralPairSubgroup d) :
      MonoidAlgebra.single ζ.1 (permChar s ζ.1) * charIdempotent d s = charIdempotent d s := by
    rw [show MonoidAlgebra.single ζ.1 (permChar s ζ.1) =
        permChar s ζ.1 • MonoidAlgebra.single ζ.1 1 by simp [MonoidAlgebra.smul_single],
      Algebra.smul_mul_assoc, single_mul_charIdempotent s ζ.2, smul_smul, permChar_mul_self,
      one_smul]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, card_hyperoctahedralPairSubgroup,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (two_pow_mul_factorial_ne_zero d),
    one_smul]

/-- The unsigned hyperoctahedral idempotent
$M_d = (2^d d!)^{-1} \sum_{\zeta \in \mathcal{H}_d} \zeta \in \mathbb{C}[\mathfrak{S}_{2d}]$. -/
noncomputable def hyperoctahedralIdempotent (d : ℕ) :
    MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d))) :=
  (((2 ^ d * d.factorial : ℕ) : ℂ)⁻¹) •
    ∑ ζ : hyperoctahedralPairSubgroup d, MonoidAlgebra.single ζ.1 1

/-- Definitional formula for `Weingarten.hyperoctahedralIdempotent`. -/
theorem hyperoctahedralIdempotent_def (d : ℕ) :
    hyperoctahedralIdempotent d =
      (((2 ^ d * d.factorial : ℕ) : ℂ)⁻¹) •
        ∑ ζ : hyperoctahedralPairSubgroup d, MonoidAlgebra.single ζ.1 1 := by rfl

private lemma hyperoctahedralIdempotent_eq_char (d : ℕ) :
    hyperoctahedralIdempotent d = charIdempotent d false := rfl

/-- Coefficient of a permutation `π` in `Weingarten.hyperoctahedralIdempotent d`. -/
@[simp]
theorem coeff_hyperoctahedralIdempotent (d : ℕ) (π : Equiv.Perm (Fin (2 * d))) :
    (hyperoctahedralIdempotent d).coeff π =
      if π ∈ hyperoctahedralPairSubgroup d then ((2 ^ d * d.factorial : ℕ) : ℂ)⁻¹ else 0 := by
  simpa [hyperoctahedralIdempotent_eq_char, permChar] using coeff_charIdempotent d false π

/-- Left invariance of `Weingarten.hyperoctahedralIdempotent d` under
`ζ ∈ hyperoctahedralPairSubgroup d`. -/
theorem single_mul_hyperoctahedralIdempotent {d : ℕ} {ζ : Equiv.Perm (Fin (2 * d))}
    (hζ : ζ ∈ hyperoctahedralPairSubgroup d) :
    MonoidAlgebra.single ζ 1 * hyperoctahedralIdempotent d = hyperoctahedralIdempotent d := by
  simpa [hyperoctahedralIdempotent_eq_char, permChar] using single_mul_charIdempotent false hζ

/-- Right invariance of `Weingarten.hyperoctahedralIdempotent d` under
`ζ ∈ hyperoctahedralPairSubgroup d`. -/
theorem hyperoctahedralIdempotent_mul_single {d : ℕ} {ζ : Equiv.Perm (Fin (2 * d))}
    (hζ : ζ ∈ hyperoctahedralPairSubgroup d) :
    hyperoctahedralIdempotent d * MonoidAlgebra.single ζ 1 = hyperoctahedralIdempotent d := by
  simpa [hyperoctahedralIdempotent_eq_char, permChar] using charIdempotent_mul_single false hζ

/-- `Weingarten.hyperoctahedralIdempotent d` is an idempotent in
`MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d)))`. -/
@[simp]
theorem hyperoctahedralIdempotent_mul_self (d : ℕ) :
    hyperoctahedralIdempotent d * hyperoctahedralIdempotent d = hyperoctahedralIdempotent d :=
  charIdempotent_mul_self d false

/-- The signed hyperoctahedral idempotent
$M_d^\varepsilon = (2^d d!)^{-1} \sum_{\zeta \in \mathcal{H}_d} \mathrm{sgn}(\zeta)\zeta$. -/
noncomputable def hyperoctahedralSignedIdempotent (d : ℕ) :
    MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d))) :=
  (((2 ^ d * d.factorial : ℕ) : ℂ)⁻¹) •
    ∑ ζ : hyperoctahedralPairSubgroup d,
      MonoidAlgebra.single ζ.1 ((Equiv.Perm.sign ζ.1 : ℤ) : ℂ)

/-- Definitional formula for `Weingarten.hyperoctahedralSignedIdempotent`. -/
theorem hyperoctahedralSignedIdempotent_def (d : ℕ) :
    hyperoctahedralSignedIdempotent d =
      (((2 ^ d * d.factorial : ℕ) : ℂ)⁻¹) •
        ∑ ζ : hyperoctahedralPairSubgroup d,
          MonoidAlgebra.single ζ.1 ((Equiv.Perm.sign ζ.1 : ℤ) : ℂ) := by rfl

/-- Coefficient of a permutation `π` in `Weingarten.hyperoctahedralSignedIdempotent d`. -/
@[simp]
theorem coeff_hyperoctahedralSignedIdempotent (d : ℕ) (π : Equiv.Perm (Fin (2 * d))) :
    (hyperoctahedralSignedIdempotent d).coeff π =
      if π ∈ hyperoctahedralPairSubgroup d then
        ((2 ^ d * d.factorial : ℕ) : ℂ)⁻¹ * ((Equiv.Perm.sign π : ℤ) : ℂ)
      else 0 :=
  coeff_charIdempotent d true π

/-- Left sign-equivariance of `Weingarten.hyperoctahedralSignedIdempotent d` under
`ζ ∈ hyperoctahedralPairSubgroup d`. -/
theorem single_mul_hyperoctahedralSignedIdempotent {d : ℕ} {ζ : Equiv.Perm (Fin (2 * d))}
    (hζ : ζ ∈ hyperoctahedralPairSubgroup d) :
    MonoidAlgebra.single ζ 1 * hyperoctahedralSignedIdempotent d =
      ((Equiv.Perm.sign ζ : ℤ) : ℂ) • hyperoctahedralSignedIdempotent d :=
  single_mul_charIdempotent true hζ

/-- Right sign-equivariance of `Weingarten.hyperoctahedralSignedIdempotent d` under
`ζ ∈ hyperoctahedralPairSubgroup d`. -/
theorem hyperoctahedralSignedIdempotent_mul_single {d : ℕ} {ζ : Equiv.Perm (Fin (2 * d))}
    (hζ : ζ ∈ hyperoctahedralPairSubgroup d) :
    hyperoctahedralSignedIdempotent d * MonoidAlgebra.single ζ 1 =
      ((Equiv.Perm.sign ζ : ℤ) : ℂ) • hyperoctahedralSignedIdempotent d :=
  charIdempotent_mul_single true hζ

/-- `Weingarten.hyperoctahedralSignedIdempotent d` is an idempotent in
`MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d)))`. -/
@[simp]
theorem hyperoctahedralSignedIdempotent_mul_self (d : ℕ) :
    hyperoctahedralSignedIdempotent d * hyperoctahedralSignedIdempotent d =
      hyperoctahedralSignedIdempotent d :=
  charIdempotent_mul_self d true

/-! ### 2. Odd-to-even Jucys–Murphy shift identities and even/odd products -/

private lemma basePairing_lt_two_mul {d : ℕ} {r : Fin d} {i : Fin (2 * d)}
    (hi : i < ⟨2 * r.1, by omega⟩) :
    basePairing d i < ⟨2 * r.1, by omega⟩ := by
  have hi_val : i.1 < 2 * r.1 := Fin.lt_def.mp hi
  let s : Fin d := ⟨i.1 / 2, by omega⟩
  by_cases hmod : i.1 % 2 = 0
  · rw [show i = ⟨2 * s.1, by omega⟩ from Fin.ext (by dsimp [s]; omega), basePairing_two_mul d s,
      Fin.lt_def]; dsimp [s]; omega
  · rw [show i = ⟨2 * s.1 + 1, by omega⟩ from Fin.ext (by dsimp [s]; omega),
      basePairing_two_mul_add_one d s, Fin.lt_def]; dsimp [s]; omega

private lemma swap_pair_odd_even_mem {d : ℕ} (r : Fin d) {i : Fin (2 * d)}
    (hi : i < ⟨2 * r.1, by omega⟩) :
    Equiv.swap (basePairing d i) ⟨2 * r.1, by omega⟩ *
      Equiv.swap i ⟨2 * r.1 + 1, by omega⟩ ∈ hyperoctahedralPairSubgroup d := by
  set a0 : Fin (2 * d) := ⟨2 * r.1, by omega⟩
  set a1 : Fin (2 * d) := ⟨2 * r.1 + 1, by omega⟩
  set i' : Fin (2 * d) := basePairing d i
  have hi' : i' < a0 := basePairing_lt_two_mul hi
  have ha01 : a0 < a1 := by simp [a0, a1, Fin.lt_def]
  have hdisj : Equiv.Perm.Disjoint (Equiv.swap i' a0) (Equiv.swap i a1) := by
    rw [Equiv.Perm.disjoint_iff_disjoint_support,
      Equiv.Perm.support_swap hi'.ne, Equiv.Perm.support_swap (hi.trans ha01).ne]
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨not_or.mpr ⟨basePairing_ne_self d i, (hi'.trans ha01).ne⟩,
      not_or.mpr ⟨hi.ne', ha01.ne⟩⟩
  have hc1 : basePairing d * Equiv.swap i' a0 = Equiv.swap i a1 * basePairing d := by
    rw [Equiv.mul_swap_eq_swap_mul]; simp [i', a0, a1]
  have hc2 : basePairing d * Equiv.swap i a1 = Equiv.swap i' a0 * basePairing d := by
    rw [Equiv.mul_swap_eq_swap_mul]; simp [i', a0, a1]
  rw [mem_hyperoctahedralPairSubgroup_iff, Commute, SemiconjBy, ← mul_assoc, hc1, mul_assoc, hc2,
    ← mul_assoc, hdisj.commute.eq]

private lemma jucysMurphy_odd_mul_aux {d : ℕ} (r : Fin d)
    (M : MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d))))
    (hpair : ∀ i (hi : i < ⟨2 * r.1, by omega⟩),
      MonoidAlgebra.single
        (Equiv.swap (basePairing d i) ⟨2 * r.1, by omega⟩ *
          Equiv.swap i ⟨2 * r.1 + 1, by omega⟩) 1 * M = M) :
    Equiv.Perm.jucysMurphy ℂ ⟨2 * r.1 + 1, by omega⟩ * M =
      MonoidAlgebra.single (Equiv.swap ⟨2 * r.1, by omega⟩ ⟨2 * r.1 + 1, by omega⟩) 1 * M +
        Equiv.Perm.jucysMurphy ℂ ⟨2 * r.1, by omega⟩ * M := by
  set a0 : Fin (2 * d) := ⟨2 * r.1, by omega⟩
  set a1 : Fin (2 * d) := ⟨2 * r.1 + 1, by omega⟩
  have hfilt : Finset.univ.filter (· < a1) = insert a0 (Finset.univ.filter (· < a0)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
      Fin.ext_iff, a0, a1]; omega
  rw [Equiv.Perm.jucysMurphy_def ℂ a1, hfilt, Finset.sum_insert (by simp), add_mul]; congr 1
  rw [Equiv.Perm.jucysMurphy_def ℂ a0, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_bij (fun i _ ↦ basePairing d i)
    (fun i hi ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, basePairing_lt_two_mul (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ (basePairing d).injective h)
    (fun j hj ↦ ⟨basePairing d j, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, basePairing_lt_two_mul (Finset.mem_filter.mp hj).2⟩,
      basePairing_apply_apply d j⟩)
    (fun i hi ↦ ?_)
  have hmul : MonoidAlgebra.single (Equiv.swap i a1) (1 : ℂ) =
      MonoidAlgebra.single (Equiv.swap (basePairing d i) a0) 1 *
        MonoidAlgebra.single (Equiv.swap (basePairing d i) a0 * Equiv.swap i a1) 1 := by
    rw [MonoidAlgebra.single_mul_single, one_mul]; congr 1; simp [← mul_assoc]
  rw [hmul, mul_assoc, hpair i (Finset.mem_filter.mp hi).2]

/-- Odd-to-even Jucys–Murphy shift identity on `Weingarten.hyperoctahedralIdempotent`:
$J_{2r+1} M_d = (1 + J_{2r}) M_d$ for every $r < d$. -/
theorem jucysMurphy_odd_mul_hyperoctahedralIdempotent (d : ℕ) (r : Fin d) :
    Equiv.Perm.jucysMurphy ℂ ⟨2 * r.1 + 1, by omega⟩ * hyperoctahedralIdempotent d =
      (1 + Equiv.Perm.jucysMurphy ℂ ⟨2 * r.1, by omega⟩) * hyperoctahedralIdempotent d := by
  rw [jucysMurphy_odd_mul_aux r _ (fun i hi ↦
      single_mul_hyperoctahedralIdempotent (swap_pair_odd_even_mem r hi)),
    single_mul_hyperoctahedralIdempotent (swap_two_mul_mem_hyperoctahedralPairSubgroup r),
    add_mul, one_mul]

/-- Odd-to-even Jucys–Murphy shift identity on `Weingarten.hyperoctahedralSignedIdempotent`:
$J_{2r+1} M_d^\varepsilon = (J_{2r} - 1) M_d^\varepsilon$ for every $r < d$. -/
theorem jucysMurphy_odd_mul_hyperoctahedralSignedIdempotent (d : ℕ) (r : Fin d) :
    Equiv.Perm.jucysMurphy ℂ ⟨2 * r.1 + 1, by omega⟩ * hyperoctahedralSignedIdempotent d =
      (Equiv.Perm.jucysMurphy ℂ ⟨2 * r.1, by omega⟩ - 1) * hyperoctahedralSignedIdempotent d := by
  rw [jucysMurphy_odd_mul_aux r _ (fun i hi ↦ by
      have hi' : basePairing d i < ⟨2 * r.1, by omega⟩ := basePairing_lt_two_mul hi
      have hi1 : i < ⟨2 * r.1 + 1, by omega⟩ := hi.trans (by simp [Fin.lt_def])
      rw [single_mul_hyperoctahedralSignedIdempotent (swap_pair_odd_even_mem r hi),
        map_mul, Equiv.Perm.sign_swap hi'.ne, Equiv.Perm.sign_swap hi1.ne]; simp),
    single_mul_hyperoctahedralSignedIdempotent (swap_two_mul_mem_hyperoctahedralPairSubgroup r),
    Equiv.Perm.sign_swap (by simp [Fin.ext_iff]), sub_mul, one_mul]
  rw [show ((-1 : ℤˣ) : ℤ) = -1 from rfl, Int.cast_neg, Int.cast_one, neg_one_smul]; abel

/-- Product of even Jucys–Murphy factors $\prod_{r=0}^{d-1} (w + J_{2r})$ in
$\mathbb{C}[\mathfrak{S}_{2d}]$. -/
noncomputable def evenJucysMurphyProd (d : ℕ) (w : ℂ) :
    MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d))) :=
  ((List.finRange d).map fun r : Fin d ↦
    w • 1 + Equiv.Perm.jucysMurphy ℂ ⟨2 * r.1, by omega⟩).prod

/-- Definitional formula for `Weingarten.evenJucysMurphyProd`. -/
theorem evenJucysMurphyProd_def (d : ℕ) (w : ℂ) :
    evenJucysMurphyProd d w =
      ((List.finRange d).map fun r : Fin d ↦
        w • 1 + Equiv.Perm.jucysMurphy ℂ ⟨2 * r.1, by omega⟩).prod := by rfl

/-- At $d = 0$, `Weingarten.evenJucysMurphyProd 0 w` equals `1`. -/
@[simp]
theorem evenJucysMurphyProd_zero (w : ℂ) : evenJucysMurphyProd 0 w = 1 := by
  simp [evenJucysMurphyProd_def]

/-- Product of odd Jucys–Murphy factors $\prod_{r=0}^{d-1} (w + J_{2r+1})$ in
$\mathbb{C}[\mathfrak{S}_{2d}]$. -/
noncomputable def oddJucysMurphyProd (d : ℕ) (w : ℂ) :
    MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d))) :=
  ((List.finRange d).map fun r : Fin d ↦
    w • 1 + Equiv.Perm.jucysMurphy ℂ ⟨2 * r.1 + 1, by omega⟩).prod

/-- Definitional formula for `Weingarten.oddJucysMurphyProd`. -/
theorem oddJucysMurphyProd_def (d : ℕ) (w : ℂ) :
    oddJucysMurphyProd d w =
      ((List.finRange d).map fun r : Fin d ↦
        w • 1 + Equiv.Perm.jucysMurphy ℂ ⟨2 * r.1 + 1, by omega⟩).prod := by rfl

/-- At $d = 0$, `Weingarten.oddJucysMurphyProd 0 w` equals `1`. -/
@[simp]
theorem oddJucysMurphyProd_zero (w : ℂ) : oddJucysMurphyProd 0 w = 1 := by
  simp [oddJucysMurphyProd_def]

private lemma commute_smul_one_add_jucysMurphy {n : ℕ} (w₁ w₂ : ℂ) (k₁ k₂ : Fin n) :
    Commute (w₁ • (1 : MonoidAlgebra ℂ (Equiv.Perm (Fin n))) + Equiv.Perm.jucysMurphy ℂ k₁)
      (w₂ • (1 : MonoidAlgebra ℂ (Equiv.Perm (Fin n))) + Equiv.Perm.jucysMurphy ℂ k₂) := by
  have hc1 (x : MonoidAlgebra ℂ (Equiv.Perm (Fin n))) : Commute (w₁ • (1 : _)) x := by
    rw [← Algebra.algebraMap_eq_smul_one]; exact Algebra.commute_algebraMap_left w₁ x
  have hc2 (x : MonoidAlgebra ℂ (Equiv.Perm (Fin n))) : Commute x (w₂ • (1 : _)) := by
    rw [← Algebra.algebraMap_eq_smul_one]; exact Algebra.commute_algebraMap_right w₂ x
  exact (hc1 _).add_left ((hc2 _).add_right (Equiv.Perm.commute_jucysMurphy ℂ k₁ k₂))

private lemma jucysMurphyEval_prod_list {n : ℕ} {α : Type*} (L : List α) (f : α → Fin n)
    (w : ℂ) :
    jucysMurphyEval ℂ n ((L.map fun a ↦ MvPolynomial.C w + MvPolynomial.X (f a)).prod) =
      (L.map fun a ↦ w • 1 + Equiv.Perm.jucysMurphy ℂ (f a)).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have hC : jucysMurphyEval ℂ n (MvPolynomial.C w) = w • 1 := by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    simp only [List.map_cons, List.prod_cons, map_mul, ih, map_add, hC, jucysMurphyEval_X]

private lemma prod_fin_two_mul {M : Type*} [CommMonoid M] (d : ℕ) (g : Fin (2 * d) → M) :
    (∏ k : Fin (2 * d), g k) =
      (∏ r : Fin d, g ⟨2 * r.1, by omega⟩) * (∏ r : Fin d, g ⟨2 * r.1 + 1, by omega⟩) := by
  rw [← Equiv.prod_comp (pairIdxEquiv d), Fintype.prod_prod_type]
  simp only [Fintype.prod_bool, pairIdxEquiv, Equiv.coe_fn_mk, ↓reduceIte, Bool.false_eq_true]
  rw [Finset.prod_mul_distrib, mul_comm]

/-- The product of `evenJucysMurphyProd d w` and `oddJucysMurphyProd d w` equals the full
Jucys–Murphy product $\prod_{k=0}^{2d-1} (w + J_k)$. -/
theorem evenJucysMurphyProd_mul_oddJucysMurphyProd (d : ℕ) (w : ℂ) :
    evenJucysMurphyProd d w * oddJucysMurphyProd d w =
      ((List.finRange (2 * d)).map fun k ↦ w • 1 + Equiv.Perm.jucysMurphy ℂ k).prod := by
  rw [evenJucysMurphyProd_def, oddJucysMurphyProd_def,
    ← jucysMurphyEval_prod_list (List.finRange d) (fun r : Fin d ↦ ⟨2 * r.1, by omega⟩) w,
    ← jucysMurphyEval_prod_list (List.finRange d) (fun r : Fin d ↦ ⟨2 * r.1 + 1, by omega⟩) w,
    ← jucysMurphyEval_prod_list (List.finRange (2 * d)) (fun k ↦ k) w, ← map_mul]; congr 1
  have hfin (m : ℕ) (g : Fin m → MvPolynomial (Fin (2 * d)) ℂ) :
      ((List.finRange m).map g).prod = ∏ x : Fin m, g x := by
    rw [← List.toFinset_finRange, List.prod_toFinset g (List.nodup_finRange m)]
  rw [hfin, hfin, hfin, prod_fin_two_mul]

/-- For every $w \in \mathbb{C}$, `evenJucysMurphyProd d w * oddJucysMurphyProd d w` equals the
cycle-count generating sum $\sum_{\pi \in \mathfrak{S}_{2d}} w^{c(\pi)} \pi$. -/
theorem evenJucysMurphyProd_mul_oddJucysMurphyProd_eq_sum_orbitCount (d : ℕ) (w : ℂ) :
    evenJucysMurphyProd d w * oddJucysMurphyProd d w =
      ∑ π : Equiv.Perm (Fin (2 * d)), w ^ (TauCeti.orbitCount π) • MonoidAlgebra.single π 1 := by
  classical
  rw [evenJucysMurphyProd_mul_oddJucysMurphyProd,
    ← jucysMurphyEval_prod_list (List.finRange (2 * d)) (fun k ↦ k) w]
  have hfin : ((List.finRange (2 * d)).map
      fun k : Fin (2 * d) ↦ MvPolynomial.C w + MvPolynomial.X k).prod =
      ∏ k : Fin (2 * d), (MvPolynomial.X k + MvPolynomial.C w) := by
    rw [← List.toFinset_finRange,
      ← List.prod_toFinset (fun k : Fin (2 * d) ↦ MvPolynomial.C w + MvPolynomial.X k)
        (List.nodup_finRange (2 * d))]
    exact Finset.prod_congr rfl fun k _ ↦ add_comm _ _
  have hpoly : (∏ k : Fin (2 * d),
      (MvPolynomial.X k + MvPolynomial.C w : MvPolynomial (Fin (2 * d)) ℂ)) =
      ∑ r ∈ Finset.range (2 * d + 1),
        w ^ (2 * d - r) • MvPolynomial.esymm (Fin (2 * d)) ℂ r := by
    rw [Finset.prod_add]
    have hpow : (Finset.univ : Finset (Fin (2 * d))).powerset =
        (Finset.range (2 * d + 1)).biUnion
          (fun r ↦ (Finset.univ : Finset (Fin (2 * d))).powersetCard r) := by
      ext s; simp only [Finset.mem_powerset, Finset.subset_univ, true_iff, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard, true_and]
      exact ⟨s.card, Nat.lt_succ_of_le (by simpa using s.card_le_univ), rfl⟩
    rw [hpow, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [MvPolynomial.esymm, Finset.smul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsdiff : ((Finset.univ : Finset (Fin (2 * d))) \ s).card = 2 * d - r := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, Fintype.card_fin,
          (Finset.mem_powersetCard.mp hs).2]
      rw [Finset.prod_const, hsdiff, ← map_pow, MvPolynomial.smul_eq_C_mul]
      exact mul_comm (∏ i ∈ s, MvPolynomial.X i) (MvPolynomial.C (w ^ (2 * d - r)))
    · intro r₁ _ r₂ _ hne; simp only [Function.onFun, Finset.disjoint_left]; intro s hs₁ hs₂
      exact hne ((Finset.mem_powersetCard.mp hs₁).2.symm.trans (Finset.mem_powersetCard.mp hs₂).2)
  rw [hfin, hpoly, map_sum]
  simp_rw [map_smul, ← cayleySphereSum_eq_jucysMurphyEval_esymm]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := Equiv.Perm.transpositionWordNorm) (t := Finset.range (2 * d + 1))
    (fun π _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le π.transpositionWordNorm_le))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [cayleySphereSum_def, Finset.smul_sum]; refine Finset.sum_congr rfl fun π hπ ↦ ?_
  have hr : 2 * d - r = TauCeti.orbitCount π := by
    have := π.orbitCount_add_transpositionWordNorm; have := (Finset.mem_filter.mp hπ).2; omega
  rw [hr]

private lemma oddJucysMurphyProd_mul_of_shift {d : ℕ} (w₁ w₂ : ℂ)
    (M : MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d))))
    (hshift : ∀ r : Fin d,
      (w₁ • (1 : MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d)))) +
        Equiv.Perm.jucysMurphy ℂ ⟨2 * r.1 + 1, by omega⟩) * M =
      (w₂ • 1 + Equiv.Perm.jucysMurphy ℂ ⟨2 * r.1, by omega⟩) * M) :
    oddJucysMurphyProd d w₁ * M = evenJucysMurphyProd d w₂ * M := by
  suffices h : ∀ L : List (Fin d),
      (L.map fun r : Fin d ↦ w₁ • 1 + Equiv.Perm.jucysMurphy ℂ ⟨2 * r.1 + 1, by omega⟩).prod * M =
      (L.map fun r : Fin d ↦ w₂ • 1 + Equiv.Perm.jucysMurphy ℂ ⟨2 * r.1, by omega⟩).prod * M from
    h (List.finRange d)
  intro L; induction L with
  | nil => simp
  | cons r L ih =>
    simp only [List.map_cons, List.prod_cons]
    have hc (u : ℂ) (k : Fin (2 * d)) : Commute
        (u • (1 : MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d)))) + Equiv.Perm.jucysMurphy ℂ k)
        (L.map fun s : Fin d ↦ w₂ • 1 + Equiv.Perm.jucysMurphy ℂ ⟨2 * s.1, by omega⟩).prod := by
      refine Commute.list_prod_right _ _ fun x hx ↦ ?_
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx; exact commute_smul_one_add_jucysMurphy u w₂ _ _
    rw [mul_assoc, ih, ← mul_assoc, (hc w₁ _).eq, mul_assoc, hshift r, ← mul_assoc,
      (hc w₂ _).symm.eq, mul_assoc]

/-- Shifting the odd Jucys–Murphy product onto `Weingarten.hyperoctahedralIdempotent`:
$\prod_{r=0}^{d-1} (z + J_{2r+1}) M_d = \prod_{r=0}^{d-1} (z + 1 + J_{2r}) M_d$. -/
theorem oddJucysMurphyProd_mul_hyperoctahedralIdempotent (d : ℕ) (z : ℂ) :
    oddJucysMurphyProd d z * hyperoctahedralIdempotent d =
      evenJucysMurphyProd d (z + 1) * hyperoctahedralIdempotent d :=
  oddJucysMurphyProd_mul_of_shift z (z + 1) _ fun r ↦ by
    rw [add_mul, jucysMurphy_odd_mul_hyperoctahedralIdempotent d r, add_mul, add_smul, one_smul,
      add_mul, add_mul]; abel

/-- Shifting the odd Jucys–Murphy product onto `Weingarten.hyperoctahedralSignedIdempotent`:
$\prod_{r=0}^{d-1} (2z + J_{2r+1}) M_d^\varepsilon =
\prod_{r=0}^{d-1} (2z - 1 + J_{2r}) M_d^\varepsilon$. -/
theorem oddJucysMurphyProd_mul_hyperoctahedralSignedIdempotent (d : ℕ) (z : ℂ) :
    oddJucysMurphyProd d (2 * z) * hyperoctahedralSignedIdempotent d =
      evenJucysMurphyProd d (2 * z - 1) * hyperoctahedralSignedIdempotent d :=
  oddJucysMurphyProd_mul_of_shift (2 * z) (2 * z - 1) _ fun r ↦ by
    rw [add_mul, jucysMurphy_odd_mul_hyperoctahedralSignedIdempotent d r, sub_mul, one_mul,
      add_mul, sub_smul, one_smul, sub_mul, one_mul]; abel

/-! ### 3. Zinn-Justin / Matsumoto coset-sum factorizations -/

/-- The disjoint-cycle count of `cosetLoopPerm σ` is twice `cosetComponentCount σ`. -/
theorem orbitCount_cosetLoopPerm {d : ℕ} (σ : Equiv.Perm (Fin (2 * d))) :
    TauCeti.orbitCount (cosetLoopPerm σ) = 2 * cosetComponentCount σ := by
  rw [TauCeti.orbitCount_def, two_mul_cosetComponentCount]

/-- Every permutation `σ` on `Fin (2 * d)` has at most `d` alternating coset components. -/
theorem cosetComponentCount_le {d : ℕ} (σ : Equiv.Perm (Fin (2 * d))) :
    cosetComponentCount σ ≤ d := by
  have h1 := orbitCount_cosetLoopPerm σ; have h2 := (cosetLoopPerm σ).orbitCount_fin_le; omega

/-- Two permutations with equal `pairCosetType` have equal `cosetComponentCount`. -/
theorem cosetComponentCount_eq_of_pairCosetType_eq {d : ℕ}
    {σ τ : Equiv.Perm (Fin (2 * d))} (h : pairCosetType σ = pairCosetType τ) :
    cosetComponentCount σ = cosetComponentCount τ := by
  rw [cosetComponentCount_def, cosetComponentCount_def, h]

/-- Bi-invariance of `cosetComponentCount` under `hyperoctahedralPairSubgroup d`. -/
theorem cosetComponentCount_mul_mem_hyperoctahedralPairSubgroup {d : ℕ}
    {ζ₁ ζ₂ : Equiv.Perm (Fin (2 * d))}
    (hζ₁ : ζ₁ ∈ hyperoctahedralPairSubgroup d) (hζ₂ : ζ₂ ∈ hyperoctahedralPairSubgroup d)
    (π : Equiv.Perm (Fin (2 * d))) :
    cosetComponentCount (ζ₁ * π * ζ₂) = cosetComponentCount π :=
  cosetComponentCount_eq_of_pairCosetType_eq
    ((pairCosetType_eq_iff_mem_doubleCoset _ _).mpr
      (DoubleCoset.mem_doubleCoset.mpr ⟨ζ₁, hζ₁, ζ₂, hζ₂, rfl⟩))

/-- The identity permutation on `Fin (2 * d)` has `d` alternating coset components. -/
@[simp]
theorem cosetComponentCount_one (d : ℕ) :
    cosetComponentCount (1 : Equiv.Perm (Fin (2 * d))) = d := by
  have hloop : cosetLoopPerm (1 : Equiv.Perm (Fin (2 * d))) = 1 := by
    rw [cosetLoopPerm_def]; simp
  have horb := orbitCount_cosetLoopPerm (1 : Equiv.Perm (Fin (2 * d)))
  rw [hloop, TauCeti.orbitCount_one, Nat.card_eq_fintype_card, Fintype.card_fin] at horb; omega

/-- Inversion preserves `cosetComponentCount`. -/
@[simp]
theorem cosetComponentCount_inv {d : ℕ} (σ : Equiv.Perm (Fin (2 * d))) :
    cosetComponentCount σ⁻¹ = cosetComponentCount σ := by
  have hconj : cosetLoopPerm σ⁻¹ = σ⁻¹ * (cosetLoopPerm σ)⁻¹ * σ := by
    rw [cosetLoopPerm_def, cosetLoopPerm_def]; simp [mul_assoc]
  have h1 := orbitCount_cosetLoopPerm σ⁻¹
  have h2 := orbitCount_cosetLoopPerm σ
  have h3 : TauCeti.orbitCount (σ⁻¹ * (cosetLoopPerm σ)⁻¹ * σ) =
      TauCeti.orbitCount (cosetLoopPerm σ)⁻¹ := by
    simpa [mul_assoc] using TauCeti.orbitCount_conj σ⁻¹ (cosetLoopPerm σ)⁻¹
  rw [hconj, h3, Equiv.Perm.orbitCount_inv, h2] at h1; omega

private lemma orbitCount_finCastSuccHom {n : ℕ} (g : Equiv.Perm (Fin n)) :
    TauCeti.orbitCount (Equiv.Perm.finCastSuccHom n g) = TauCeti.orbitCount g + 1 := by
  rw [Equiv.Perm.orbitCount_eq_card_parts_partition,
    Equiv.Perm.orbitCount_eq_card_parts_partition, Equiv.Perm.parts_partition_finCastSuccHom,
    Multiset.card_cons]

private def embedPermTwo (d : ℕ) :
    Equiv.Perm (Fin (2 * d)) →* Equiv.Perm (Fin (2 * (d + 1))) :=
  (Equiv.Perm.finCastSuccHom (2 * d + 1)).comp (Equiv.Perm.finCastSuccHom (2 * d))

private lemma embedPermTwo_injective (d : ℕ) : Function.Injective (embedPermTwo d) :=
  (Equiv.Perm.finCastSuccHom_injective (2 * d + 1)).comp
    (Equiv.Perm.finCastSuccHom_injective (2 * d))

private lemma embedPermTwo_apply_lt {d : ℕ} (π₀ : Equiv.Perm (Fin (2 * d))) (x : Fin (2 * d)) :
    embedPermTwo d π₀ ⟨x.1, by omega⟩ = ⟨(π₀ x).1, by omega⟩ := by
  rw [show (⟨x.1, by omega⟩ : Fin (2 * (d + 1))) = x.castSucc.castSucc from Fin.ext rfl,
    embedPermTwo, MonoidHom.comp_apply, Equiv.Perm.finCastSuccHom_apply_castSucc,
    Equiv.Perm.finCastSuccHom_apply_castSucc]; rfl

private lemma embedPermTwo_apply_u0 {d : ℕ} (π₀ : Equiv.Perm (Fin (2 * d))) :
    embedPermTwo d π₀ ⟨2 * d, by omega⟩ = ⟨2 * d, by omega⟩ := by
  rw [show (⟨2 * d, by omega⟩ : Fin (2 * (d + 1))) = (Fin.last (2 * d)).castSucc from Fin.ext rfl,
    embedPermTwo, MonoidHom.comp_apply, Equiv.Perm.finCastSuccHom_apply_castSucc,
    Equiv.Perm.finCastSuccHom_apply_last]

private lemma embedPermTwo_apply_u1 {d : ℕ} (π₀ : Equiv.Perm (Fin (2 * d))) :
    embedPermTwo d π₀ ⟨2 * d + 1, by omega⟩ = ⟨2 * d + 1, by omega⟩ := by
  rw [show (⟨2 * d + 1, by omega⟩ : Fin (2 * (d + 1))) = Fin.last (2 * d + 1) from Fin.ext rfl,
    embedPermTwo, MonoidHom.comp_apply, Equiv.Perm.finCastSuccHom_apply_last]

private lemma orbitCount_embedPermTwo {d : ℕ} (w : Equiv.Perm (Fin (2 * d))) :
    TauCeti.orbitCount (embedPermTwo d w) = TauCeti.orbitCount w + 2 := by
  rw [embedPermTwo, MonoidHom.comp_apply, orbitCount_finCastSuccHom, orbitCount_finCastSuccHom]

private lemma permChar_embedPermTwo {d : ℕ} (s : Bool) (π₀ : Equiv.Perm (Fin (2 * d))) :
    permChar s (embedPermTwo d π₀) = permChar s π₀ := by
  cases s
  · rfl
  · simp only [permChar, ↓reduceIte]; congr 2; apply Units.ext
    rw [← Equiv.Perm.neg_one_pow_transpositionWordNorm,
      ← Equiv.Perm.neg_one_pow_transpositionWordNorm]; congr 1
    rw [Equiv.Perm.transpositionWordNorm_def, Equiv.Perm.transpositionWordNorm_def,
      orbitCount_embedPermTwo]; omega

private lemma basePairing_succ_lt {d : ℕ} (x : Fin (2 * d)) :
    basePairing (d + 1) ⟨x.1, by omega⟩ = ⟨(basePairing d x).1, by omega⟩ := by
  apply Fin.ext; dsimp only
  let s : Fin d := ⟨x.1 / 2, by omega⟩
  let s' : Fin (d + 1) := ⟨x.1 / 2, by omega⟩
  by_cases hmod : x.1 % 2 = 0
  · rw [show (⟨x.1, by omega⟩ : Fin (2 * (d + 1))) = ⟨2 * s'.1, by omega⟩ from
        Fin.ext (by dsimp [s']; omega), basePairing_two_mul (d + 1) s',
      show x = ⟨2 * s.1, by omega⟩ from Fin.ext (by dsimp [s]; omega), basePairing_two_mul d s]
  · rw [show (⟨x.1, by omega⟩ : Fin (2 * (d + 1))) = ⟨2 * s'.1 + 1, by omega⟩ from
        Fin.ext (by dsimp [s']; omega), basePairing_two_mul_add_one (d + 1) s',
      show x = ⟨2 * s.1 + 1, by omega⟩ from Fin.ext (by dsimp [s]; omega),
      basePairing_two_mul_add_one d s]

private lemma basePairing_succ_mul_embedPermTwo {d : ℕ} (g : Equiv.Perm (Fin (2 * d))) :
    basePairing (d + 1) * embedPermTwo d g =
      embedPermTwo d (basePairing d * g * basePairing d) * basePairing (d + 1) := by
  ext x; simp only [Equiv.Perm.mul_apply]
  by_cases hx : x.1 < 2 * d
  · let x₀ : Fin (2 * d) := ⟨x.1, hx⟩
    rw [show x = ⟨x₀.1, by omega⟩ from Fin.ext rfl, embedPermTwo_apply_lt, basePairing_succ_lt,
      basePairing_succ_lt, embedPermTwo_apply_lt]; simp
  · by_cases hx0 : x.1 = 2 * d
    · rw [show x = ⟨2 * (Fin.last d).1, by omega⟩ from Fin.ext (by simp [hx0]),
        basePairing_two_mul (d + 1) (Fin.last d)]; simp only [Fin.val_last]
      rw [embedPermTwo_apply_u1, embedPermTwo_apply_u0,
        show basePairing (d + 1) ⟨2 * d, by omega⟩ = ⟨2 * d + 1, by omega⟩ from
          basePairing_two_mul (d + 1) (Fin.last d)]
    · rw [show x = ⟨2 * (Fin.last d).1 + 1, by omega⟩ from Fin.ext (by have := x.2; simp; omega),
        basePairing_two_mul_add_one (d + 1) (Fin.last d)]; simp only [Fin.val_last]
      rw [embedPermTwo_apply_u0, embedPermTwo_apply_u1,
        show basePairing (d + 1) ⟨2 * d + 1, by omega⟩ = ⟨2 * d, by omega⟩ from
          basePairing_two_mul_add_one (d + 1) (Fin.last d)]

private lemma embedPermTwo_mem_hyperoctahedralPairSubgroup {d : ℕ}
    {ζ₀ : Equiv.Perm (Fin (2 * d))} (hζ₀ : ζ₀ ∈ hyperoctahedralPairSubgroup d) :
    embedPermTwo d ζ₀ ∈ hyperoctahedralPairSubgroup (d + 1) := by
  rw [mem_hyperoctahedralPairSubgroup_iff] at hζ₀ ⊢
  change basePairing (d + 1) * embedPermTwo d ζ₀ = embedPermTwo d ζ₀ * basePairing (d + 1)
  rw [basePairing_succ_mul_embedPermTwo, hζ₀.eq, mul_assoc, basePairing_mul_self, mul_one]

private lemma cosetLoopPerm_embedPermTwo {d : ℕ} (π₀ : Equiv.Perm (Fin (2 * d))) :
    cosetLoopPerm (embedPermTwo d π₀) = embedPermTwo d (cosetLoopPerm π₀) := by
  rw [cosetLoopPerm_def, cosetLoopPerm_def, ← map_inv (embedPermTwo d),
    mul_assoc (embedPermTwo d π₀), basePairing_succ_mul_embedPermTwo, ← mul_assoc, ← map_mul,
    mul_assoc _ (basePairing (d + 1)), basePairing_mul_self, mul_one]
  simp [mul_assoc]

private lemma cosetComponentCount_embedPermTwo {d : ℕ} (π₀ : Equiv.Perm (Fin (2 * d))) :
    cosetComponentCount (embedPermTwo d π₀) = cosetComponentCount π₀ + 1 := by
  have h1 := orbitCount_cosetLoopPerm (embedPermTwo d π₀)
  rw [cosetLoopPerm_embedPermTwo, orbitCount_embedPermTwo, orbitCount_cosetLoopPerm] at h1; omega

/-- Loop-permutation recurrence under left multiplication by a transposition `Equiv.swap a b`. -/
theorem cosetLoopPerm_swap_mul {d : ℕ} (a b : Fin (2 * d)) (σ : Equiv.Perm (Fin (2 * d))) :
    cosetLoopPerm (Equiv.swap a b * σ) =
      Equiv.swap a b *
        (Equiv.swap ((σ * basePairing d * σ⁻¹) a) ((σ * basePairing d * σ⁻¹) b) *
          cosetLoopPerm σ) := by
  set b0 := basePairing d
  set u := σ * b0 * σ⁻¹
  have hu_inv : u⁻¹ = u := by simp [u, b0, mul_assoc]
  have hu_sq : u * u = 1 := by ext y; simp [u, b0]
  have hc : u * Equiv.swap a b * u = Equiv.swap (u a) (u b) := by
    have hc' : u * Equiv.swap a b * u⁻¹ = Equiv.swap (u a) (u b) := by
      rw [Equiv.mul_swap_eq_swap_mul, mul_inv_cancel_right]
    rwa [hu_inv] at hc'
  rw [cosetLoopPerm_def, cosetLoopPerm_def]
  calc
    (Equiv.swap a b * σ) * b0 * (Equiv.swap a b * σ)⁻¹ * b0
      = Equiv.swap a b * (u * Equiv.swap a b * 1) * b0 := by simp [u, mul_assoc]
    _ = Equiv.swap a b * (u * Equiv.swap a b * u) * (u * b0) := by
          rw [← hu_sq]; simp only [mul_assoc]
    _ = Equiv.swap a b * (Equiv.swap (u a) (u b) * (u * b0)) := by rw [hc, mul_assoc]

private lemma cosetComponentCount_swap_embedPermTwo {d : ℕ} (i : Fin (2 * d))
    (π₀ : Equiv.Perm (Fin (2 * d))) :
    cosetComponentCount
      (Equiv.swap ⟨i.1, by omega⟩ ⟨2 * d, by omega⟩ * embedPermTwo d π₀) =
        cosetComponentCount π₀ := by
  set i' : Fin (2 * (d + 1)) := ⟨i.1, by omega⟩
  set u0 : Fin (2 * (d + 1)) := ⟨2 * d, by omega⟩
  set u1 : Fin (2 * (d + 1)) := ⟨2 * d + 1, by omega⟩
  set σ : Equiv.Perm (Fin (2 * (d + 1))) := embedPermTwo d π₀
  set b0 := basePairing (d + 1)
  set j' : Fin (2 * (d + 1)) := ⟨(π₀ (basePairing d (π₀⁻¹ i))).1, by omega⟩
  have hσ_b_i : (σ * b0 * σ⁻¹) i' = j' := by
    simp only [σ, b0, i', j', Equiv.Perm.mul_apply, ← map_inv (embedPermTwo d)]
    rw [embedPermTwo_apply_lt, basePairing_succ_lt, embedPermTwo_apply_lt]
  have hσ_b_u0 : (σ * b0 * σ⁻¹) u0 = u1 := by
    simp only [σ, Equiv.Perm.mul_apply, ← map_inv (embedPermTwo d)]
    rw [embedPermTwo_apply_u0, show b0 u0 = u1 from basePairing_two_mul (d + 1) (Fin.last d),
      embedPermTwo_apply_u1]
  have hloop_eq : cosetLoopPerm (Equiv.swap i' u0 * σ) =
      Equiv.swap i' u0 * (Equiv.swap j' u1 * cosetLoopPerm σ) := by
    rw [cosetLoopPerm_swap_mul, hσ_b_i, hσ_b_u0]
  set w := cosetLoopPerm σ
  have hw_eq : w = embedPermTwo d (cosetLoopPerm π₀) := cosetLoopPerm_embedPermTwo π₀
  have hw_u1 : w u1 = u1 := by rw [hw_eq]; exact embedPermTwo_apply_u1 _
  have hw_u0 : w u0 = u0 := by rw [hw_eq]; exact embedPermTwo_apply_u0 _
  have hj_ne_u1 : j' ≠ u1 := by simp [j', u1, Fin.ext_iff]; omega
  have hj_ne_u0 : j' ≠ u0 := by simp [j', u0, Fin.ext_iff]; omega
  have hi_ne_u0 : i' ≠ u0 := by simp [i', u0, Fin.ext_iff]; omega
  have hu1_ne_u0 : u1 ≠ u0 := by simp [u1, u0, Fin.ext_iff]
  have horb1 : TauCeti.orbitCount (Equiv.swap j' u1 * w) = TauCeti.orbitCount w - 1 := by
    rw [w.orbitCount_swap_mul_ite hj_ne_u1,
      ite_eq_right_iff.mpr fun h ↦ absurd (h.eq_of_right hw_u1) hj_ne_u1]
  have hw1_u0 : (Equiv.swap j' u1 * w) u0 = u0 := by
    rw [Equiv.Perm.mul_apply, hw_u0, Equiv.swap_apply_of_ne_of_ne hj_ne_u0.symm hu1_ne_u0.symm]
  have horb2 : TauCeti.orbitCount (Equiv.swap i' u0 * (Equiv.swap j' u1 * w)) =
      TauCeti.orbitCount (Equiv.swap j' u1 * w) - 1 := by
    rw [(Equiv.swap j' u1 * w).orbitCount_swap_mul_ite hi_ne_u0,
      ite_eq_right_iff.mpr fun h ↦ absurd (h.eq_of_right hw1_u0) hi_ne_u0]
  have hc_lhs := orbitCount_cosetLoopPerm (Equiv.swap i' u0 * σ)
  have hc_w : TauCeti.orbitCount w = 2 * cosetComponentCount π₀ + 2 := by
    rw [hw_eq, orbitCount_embedPermTwo, orbitCount_cosetLoopPerm]
  rw [hloop_eq, horb2, horb1, hc_w] at hc_lhs; omega

private lemma mapDomainAlgHom_embedPermTwo_jucysMurphy {d : ℕ} (k : Fin (2 * d)) :
    MonoidAlgebra.mapDomainAlgHom ℂ ℂ (embedPermTwo d) (Equiv.Perm.jucysMurphy ℂ k) =
      Equiv.Perm.jucysMurphy ℂ ⟨k.1, by omega⟩ := by
  rw [show (⟨k.1, by omega⟩ : Fin (2 * (d + 1))) = k.castSucc.castSucc from Fin.ext rfl,
    embedPermTwo, MonoidAlgebra.mapDomainAlgHom_comp, AlgHom.comp_apply,
    Equiv.Perm.finCastSuccHom_def (2 * d), mapDomainAlgHom_finSumPerm_jucysMurphy,
    Equiv.Perm.finCastSuccHom_def (2 * d + 1), mapDomainAlgHom_finSumPerm_jucysMurphy]

private lemma evenJucysMurphyProd_succ (d : ℕ) (w : ℂ) :
    evenJucysMurphyProd (d + 1) w =
      MonoidAlgebra.mapDomainAlgHom ℂ ℂ (embedPermTwo d) (evenJucysMurphyProd d w) *
        (w • 1 + Equiv.Perm.jucysMurphy ℂ ⟨2 * d, by omega⟩) := by
  have hmap_list (L : List (Fin d)) :
      MonoidAlgebra.mapDomainAlgHom ℂ ℂ (embedPermTwo d)
        ((L.map fun r : Fin d ↦ w • 1 + Equiv.Perm.jucysMurphy ℂ ⟨2 * r.1, by omega⟩).prod) =
      ((L.map Fin.castSucc).map fun r : Fin (d + 1) ↦
        w • 1 + Equiv.Perm.jucysMurphy ℂ ⟨2 * r.1, by omega⟩).prod := by
    induction L with
    | nil => simp
    | cons r L ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, ih, map_add, map_smul, map_one,
        mapDomainAlgHom_embedPermTwo_jucysMurphy, Fin.val_castSucc]
  rw [evenJucysMurphyProd_def (d + 1) w, List.finRange_succ_last, List.map_append,
    List.prod_append, evenJucysMurphyProd_def d w, hmap_list]; simp

private lemma commute_mapDomain_embedPermTwo_jucysMurphy_two_mul (d : ℕ)
    (x : MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d)))) (w : ℂ) :
    Commute (MonoidAlgebra.mapDomainAlgHom ℂ ℂ (embedPermTwo d) x)
      (w • 1 + Equiv.Perm.jucysMurphy ℂ ⟨2 * d, by omega⟩) := by
  have hjm : Commute (MonoidAlgebra.mapDomainAlgHom ℂ ℂ (embedPermTwo d) x)
      (Equiv.Perm.jucysMurphy ℂ ⟨2 * d, by omega⟩) := by
    induction x using MonoidAlgebra.induction_on with
    | of π₀ =>
      rw [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.of_apply,
        MonoidAlgebra.mapDomain_single, ← MonoidAlgebra.of_apply]
      refine commute_of_jucysMurphy_of_le_imp ℂ fun m hm ↦ ?_
      rw [Fin.le_def] at hm; dsimp only at hm
      by_cases hm0 : m.1 = 2 * d
      · rw [show m = ⟨2 * d, by omega⟩ from Fin.ext hm0, embedPermTwo_apply_u0]
      · rw [show m = ⟨2 * d + 1, by omega⟩ from Fin.ext (by have := m.2; dsimp; omega),
          embedPermTwo_apply_u1]
    | add a b iha ihb => rw [map_add]; exact iha.add_left ihb
    | smul c a iha => rw [map_smul]; exact iha.smul_left c
  have hc_one : Commute (MonoidAlgebra.mapDomainAlgHom ℂ ℂ (embedPermTwo d) x) (w • 1) := by
    rw [← Algebra.algebraMap_eq_smul_one]; exact Algebra.commute_algebraMap_right w _
  exact hc_one.add_right hjm

private def rightCosetRep (d : ℕ) (p : Fin (d + 1) × Bool) :
    Equiv.Perm (Fin (2 * (d + 1))) :=
  let u0 : Fin (2 * (d + 1)) := ⟨2 * d, by omega⟩
  let u1 : Fin (2 * (d + 1)) := ⟨2 * d + 1, by omega⟩
  (if p.2 then 1 else Equiv.swap u0 u1) *
    (Equiv.swap ⟨2 * p.1.1, by omega⟩ u0 * Equiv.swap ⟨2 * p.1.1 + 1, by omega⟩ u1)

private lemma rightCosetRep_mem (d : ℕ) (p : Fin (d + 1) × Bool) :
    rightCosetRep d p ∈ hyperoctahedralPairSubgroup (d + 1) := by
  dsimp only [rightCosetRep]; refine mul_mem ?_ ?_
  · split_ifs
    · exact one_mem _
    · simpa using swap_two_mul_mem_hyperoctahedralPairSubgroup (Fin.last d)
  · simpa using swap_pair_mem_hyperoctahedralPairSubgroup p.1 (Fin.last d)

private lemma rightCosetRep_inv_u1 (d : ℕ) (p : Fin (d + 1) × Bool) :
    (rightCosetRep d p)⁻¹ ⟨2 * d + 1, by omega⟩ = pairIdxEquiv (d + 1) p := by
  refine (rightCosetRep d p).symm_apply_eq.mpr (Eq.symm ?_)
  rcases p with ⟨r, b⟩
  set u0 : Fin (2 * (d + 1)) := ⟨2 * d, by omega⟩
  set u1 : Fin (2 * (d + 1)) := ⟨2 * d + 1, by omega⟩
  have hu01 : u0 ≠ u1 := by simp [u0, u1, Fin.ext_iff]
  by_cases hr : r.1 = d
  · have hr0 : (⟨2 * r.1, by omega⟩ : Fin (2 * (d + 1))) = u0 := Fin.ext (by simp [u0, hr])
    have hr1 : (⟨2 * r.1 + 1, by omega⟩ : Fin (2 * (d + 1))) = u1 := Fin.ext (by simp [u1, hr])
    cases b <;> simp [rightCosetRep, pairIdxEquiv, u0, u1, hr0, hr1]
  · have hne1 : (⟨2 * r.1, by omega⟩ : Fin (2 * (d + 1))) ≠ ⟨2 * r.1 + 1, by omega⟩ := by
      simp [Fin.ext_iff]
    have hne2 : (⟨2 * r.1, by omega⟩ : Fin (2 * (d + 1))) ≠ u1 := by
      simp [u1, Fin.ext_iff]; have := r.2; omega
    cases b
    · simp only [rightCosetRep, pairIdxEquiv, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte,
        Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_left, Equiv.swap_apply_left]
    · simp only [rightCosetRep, pairIdxEquiv, Equiv.coe_fn_mk, ↓reduceIte, one_mul,
        Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne2.symm hu01.symm]

private noncomputable def hyperoctahedralStepEquiv (d : ℕ) :
    hyperoctahedralPairSubgroup d × (Fin (d + 1) × Bool) ≃
      hyperoctahedralPairSubgroup (d + 1) := by
  let f : hyperoctahedralPairSubgroup d × (Fin (d + 1) × Bool) →
      hyperoctahedralPairSubgroup (d + 1) :=
    fun ⟨ζ₀, p⟩ ↦ ⟨embedPermTwo d ζ₀.1 * rightCosetRep d p,
      mul_mem (embedPermTwo_mem_hyperoctahedralPairSubgroup ζ₀.2) (rightCosetRep_mem d p)⟩
  have hinj : Function.Injective f := by
    rintro ⟨ζ₁, p₁⟩ ⟨ζ₂, p₂⟩ h
    have hval : embedPermTwo d ζ₁.1 * rightCosetRep d p₁ =
        embedPermTwo d ζ₂.1 * rightCosetRep d p₂ := congrArg Subtype.val h
    have hinv := congrArg (fun g : Equiv.Perm (Fin (2 * (d + 1))) ↦
      g⁻¹ ⟨2 * d + 1, by omega⟩) hval
    simp only [mul_inv_rev, Equiv.Perm.mul_apply, ← map_inv (embedPermTwo d),
      embedPermTwo_apply_u1, rightCosetRep_inv_u1] at hinv
    have hp : p₁ = p₂ := (pairIdxEquiv (d + 1)).injective hinv; subst hp
    rw [Subtype.ext (embedPermTwo_injective d (mul_right_cancel hval))]
  have hcard : Fintype.card (hyperoctahedralPairSubgroup d × (Fin (d + 1) × Bool)) =
      Fintype.card (hyperoctahedralPairSubgroup (d + 1)) := by
    rw [Fintype.card_prod, Fintype.card_prod, card_hyperoctahedralPairSubgroup,
      card_hyperoctahedralPairSubgroup, Fintype.card_fin, Fintype.card_bool, Nat.pow_succ,
      Nat.factorial_succ]; ring
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)

private lemma charIdempotent_succ (d : ℕ) (s : Bool) :
    charIdempotent (d + 1) s =
      (((2 * (d + 1) : ℕ) : ℂ)⁻¹) •
        (MonoidAlgebra.mapDomainAlgHom ℂ ℂ (embedPermTwo d) (charIdempotent d s) *
          ∑ p : Fin (d + 1) × Bool,
            permChar s (rightCosetRep d p) • MonoidAlgebra.single (rightCosetRep d p) 1) := by
  rw [charIdempotent, ← Equiv.sum_comp (hyperoctahedralStepEquiv d), Fintype.sum_prod_type,
    charIdempotent, map_smul, map_sum, Algebra.smul_mul_assoc, smul_smul, Finset.sum_mul]
  have hsc : (((2 ^ (d + 1) * (d + 1).factorial : ℕ) : ℂ)⁻¹) =
      (((2 * (d + 1) : ℕ) : ℂ)⁻¹) * (((2 ^ d * d.factorial : ℕ) : ℂ)⁻¹) := by
    rw [← mul_inv]; congr 1; push_cast [Nat.pow_succ, Nat.factorial_succ]; ring
  rw [hsc]; congr 1; refine Finset.sum_congr rfl fun ζ₀ _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  change MonoidAlgebra.single (embedPermTwo d ζ₀.1 * rightCosetRep d p)
      (permChar s (embedPermTwo d ζ₀.1 * rightCosetRep d p)) = _
  rw [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single,
    MonoidAlgebra.smul_single, smul_eq_mul, mul_one, MonoidAlgebra.single_mul_single,
    permChar_mul, permChar_embedPermTwo]

private def stepSwap (d : ℕ) : Option (Fin (2 * d)) → Equiv.Perm (Fin (2 * (d + 1)))
  | none => 1
  | some i => Equiv.swap ⟨i.1, by omega⟩ ⟨2 * d, by omega⟩

private noncomputable def permStepEquiv (d : ℕ) :
    Option (Fin (2 * d)) × Equiv.Perm (Fin (2 * d)) × (Fin (d + 1) × Bool) ≃
      Equiv.Perm (Fin (2 * (d + 1))) := by
  let f : Option (Fin (2 * d)) × Equiv.Perm (Fin (2 * d)) × (Fin (d + 1) × Bool) →
      Equiv.Perm (Fin (2 * (d + 1))) :=
    fun ⟨t, π₀, p⟩ ↦ stepSwap d t * embedPermTwo d π₀ * rightCosetRep d p
  have hinj : Function.Injective f := by
    rintro ⟨t₁, π₁, p₁⟩ ⟨t₂, π₂, p₂⟩ h
    change stepSwap d t₁ * embedPermTwo d π₁ * rightCosetRep d p₁ =
      stepSwap d t₂ * embedPermTwo d π₂ * rightCosetRep d p₂ at h
    have hfix (t : Option (Fin (2 * d))) (π₀ : Equiv.Perm (Fin (2 * d))) :
        (stepSwap d t * embedPermTwo d π₀)⁻¹ ⟨2 * d + 1, by omega⟩ = ⟨2 * d + 1, by omega⟩ := by
      rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, Equiv.Perm.mul_apply, embedPermTwo_apply_u1]
      cases t with
      | none => rfl
      | some i =>
        dsimp only [stepSwap]
        exact (Equiv.swap_apply_of_ne_of_ne
          (Fin.ne_of_val_ne (by have := i.2; dsimp; omega))
          (Fin.ne_of_val_ne (by dsimp; omega))).symm
    have hinv : (rightCosetRep d p₁)⁻¹
        ((stepSwap d t₁ * embedPermTwo d π₁)⁻¹ ⟨2 * d + 1, by omega⟩) =
      (rightCosetRep d p₂)⁻¹
        ((stepSwap d t₂ * embedPermTwo d π₂)⁻¹ ⟨2 * d + 1, by omega⟩) :=
      congrArg (fun g : Equiv.Perm (Fin (2 * (d + 1))) ↦ g⁻¹ ⟨2 * d + 1, by omega⟩) h
    rw [hfix t₁ π₁, hfix t₂ π₂, rightCosetRep_inv_u1, rightCosetRep_inv_u1] at hinv
    have hp : p₁ = p₂ := (pairIdxEquiv (d + 1)).injective hinv; subst hp
    have hmid := mul_right_cancel h
    have hu0 := congrArg (fun g : Equiv.Perm (Fin (2 * (d + 1))) ↦ g ⟨2 * d, by omega⟩) hmid
    simp only [Equiv.Perm.mul_apply, embedPermTwo_apply_u0] at hu0
    have ht : t₁ = t₂ := by
      cases t₁ <;> cases t₂
      · rfl
      · simp only [stepSwap, Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_right, Fin.ext_iff] at hu0
        omega
      · simp only [stepSwap, Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_right, Fin.ext_iff] at hu0
        omega
      · simp only [stepSwap, Equiv.swap_apply_right, Fin.ext_iff] at hu0
        exact congrArg some (Fin.ext hu0)
    subst ht; rw [embedPermTwo_injective d (mul_left_cancel hmid)]
  have hcard :
      Fintype.card (Option (Fin (2 * d)) × Equiv.Perm (Fin (2 * d)) × (Fin (d + 1) × Bool)) =
        Fintype.card (Equiv.Perm (Fin (2 * (d + 1)))) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_option,
      Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_bool, show 2 * (d + 1) = (2 * d + 1) + 1 by omega,
      Nat.factorial_succ (2 * d + 1), Nat.factorial_succ (2 * d)]; ring
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)

private lemma stepFactor_eq_sum_option (d : ℕ) (w : ℂ) :
    (w • (1 : MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * (d + 1))))) +
      Equiv.Perm.jucysMurphy ℂ ⟨2 * d, by omega⟩) =
      ∑ t : Option (Fin (2 * d)),
        (match t with | none => w | some _ => 1) • MonoidAlgebra.single (stepSwap d t) 1 := by
  rw [Fintype.sum_option, stepSwap]; congr 1
  rw [Equiv.Perm.jucysMurphy_def]
  let emb : Fin (2 * d) ↪ Fin (2 * (d + 1)) :=
    ⟨fun i ↦ ⟨i.1, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hfilt : (Finset.univ.filter fun x : Fin (2 * (d + 1)) ↦ x < ⟨2 * d, by omega⟩) =
      (Finset.univ : Finset (Fin (2 * d))).map emb := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Finset.mem_map]
    exact ⟨fun hx ↦ ⟨⟨x.1, hx⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ ↦ by rw [← hi]; exact i.2⟩
  rw [hfilt, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [one_smul]; rfl

private lemma coeff_sum_single {G : Type*} [Fintype G] (f : G → ℂ) (π : G) :
    (∑ g : G, f g • MonoidAlgebra.single g (1 : ℂ)).coeff π = f π := by
  classical
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single π]
  · simp
  · intro g _ hne; simp [MonoidAlgebra.smul_single, MonoidAlgebra.coeff_single, hne.symm]
  · exact fun habs ↦ absurd (Finset.mem_univ _) habs

private noncomputable def genCosetSumElem (d : ℕ) (s : Bool) (w : ℂ) :
    MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d))) :=
  (((2 ^ d * d.factorial : ℕ) : ℂ)⁻¹) •
    ∑ π : Equiv.Perm (Fin (2 * d)),
      (stepSign s ^ (d - cosetComponentCount π) * permChar s π * w ^ cosetComponentCount π) •
        MonoidAlgebra.single π 1

private lemma coeff_genCosetSumElem (d : ℕ) (s : Bool) (w : ℂ) (π : Equiv.Perm (Fin (2 * d))) :
    (genCosetSumElem d s w).coeff π =
      ((2 ^ d * d.factorial : ℕ) : ℂ)⁻¹ *
        (stepSign s ^ (d - cosetComponentCount π) * permChar s π * w ^ cosetComponentCount π) := by
  rw [genCosetSumElem, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, coeff_sum_single]

private lemma genCosetSumElem_eq_evenJucysMurphyProd_mul (d : ℕ) (s : Bool) (w : ℂ) :
    genCosetSumElem d s w = evenJucysMurphyProd d w * charIdempotent d s := by
  induction d with
  | zero =>
    refine MonoidAlgebra.ext (Finsupp.ext fun π ↦ ?_)
    rw [show π = 1 from Equiv.ext fun x ↦ x.elim0, evenJucysMurphyProd_zero, one_mul,
      coeff_genCosetSumElem, coeff_charIdempotent]
    simp [one_mem, cosetComponentCount_one]
  | succ d ih =>
    have hc := commute_mapDomain_embedPermTwo_jucysMurphy_two_mul d (evenJucysMurphyProd d w) w
    have hstep : evenJucysMurphyProd (d + 1) w * charIdempotent (d + 1) s =
        (((2 * (d + 1) : ℕ) : ℂ)⁻¹) •
          ((w • 1 + Equiv.Perm.jucysMurphy ℂ ⟨2 * d, by omega⟩) *
            MonoidAlgebra.mapDomainAlgHom ℂ ℂ (embedPermTwo d) (genCosetSumElem d s w) *
            ∑ p : Fin (d + 1) × Bool,
              permChar s (rightCosetRep d p) • MonoidAlgebra.single (rightCosetRep d p) 1) := by
      rw [charIdempotent_succ, evenJucysMurphyProd_succ, Algebra.mul_smul_comm]; congr 1
      rw [hc.eq, ih, map_mul]; simp only [mul_assoc]
    rw [hstep]
    change (((2 ^ (d + 1) * (d + 1).factorial : ℕ) : ℂ)⁻¹) • ∑ π : Equiv.Perm (Fin (2 * (d + 1))),
        (stepSign s ^ (d + 1 - cosetComponentCount π) * permChar s π * w ^ cosetComponentCount π) •
          MonoidAlgebra.single π 1 = _
    have hmap : MonoidAlgebra.mapDomainAlgHom ℂ ℂ (embedPermTwo d) (genCosetSumElem d s w) =
        (((2 ^ d * d.factorial : ℕ) : ℂ)⁻¹) •
          ∑ π₀ : Equiv.Perm (Fin (2 * d)),
            MonoidAlgebra.mapDomainAlgHom ℂ ℂ (embedPermTwo d)
              ((stepSign s ^ (d - cosetComponentCount π₀) * permChar s π₀ *
                w ^ cosetComponentCount π₀) • MonoidAlgebra.single π₀ 1) := by
      simp [genCosetSumElem, map_smul, map_sum]
    rw [hmap, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, stepFactor_eq_sum_option]
    have hsc : (((2 * (d + 1) : ℕ) : ℂ)⁻¹) * (((2 ^ d * d.factorial : ℕ) : ℂ)⁻¹) =
        (((2 ^ (d + 1) * (d + 1).factorial : ℕ) : ℂ)⁻¹) := by
      rw [← mul_inv]; congr 1; push_cast [Nat.pow_succ, Nat.factorial_succ]; ring
    rw [hsc]; congr 1
    rw [← Equiv.sum_comp (permStepEquiv d), Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]; simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun π₀ _ ↦ ?_
    have hκ_right (g : Equiv.Perm (Fin (2 * (d + 1)))) :
        cosetComponentCount (g * rightCosetRep d p) = cosetComponentCount g := by
      simpa using cosetComponentCount_mul_mem_hyperoctahedralPairSubgroup (one_mem _)
        (rightCosetRep_mem d p) g
    change (stepSign s ^ (d + 1 - cosetComponentCount
          (stepSwap d t * embedPermTwo d π₀ * rightCosetRep d p)) *
        permChar s (stepSwap d t * embedPermTwo d π₀ * rightCosetRep d p) *
        w ^ cosetComponentCount (stepSwap d t * embedPermTwo d π₀ * rightCosetRep d p)) •
        MonoidAlgebra.single (stepSwap d t * embedPermTwo d π₀ * rightCosetRep d p) 1 = _
    rw [hκ_right]
    cases t with
    | none =>
      simp only [stepSwap, one_mul, cosetComponentCount_embedPermTwo, Nat.add_sub_add_right,
        pow_succ', permChar_mul, permChar_embedPermTwo, map_smul,
        MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        MonoidAlgebra.single_mul_single, mul_one]
      congr 1; ring
    | some i =>
      have hi_ne : (⟨i.1, by omega⟩ : Fin (2 * (d + 1))) ≠ ⟨2 * d, by omega⟩ := by
        simp [Fin.ext_iff]; omega
      have hsub : d + 1 - cosetComponentCount π₀ = (d - cosetComponentCount π₀) + 1 := by
        have := cosetComponentCount_le π₀; omega
      have hsq : stepSign s * stepSign s = 1 := by cases s <;> norm_num [stepSign]
      simp only [stepSwap, cosetComponentCount_swap_embedPermTwo, hsub, pow_succ,
        permChar_mul, permChar_swap s hi_ne, permChar_embedPermTwo, map_smul,
        MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        MonoidAlgebra.single_mul_single, mul_one]
      congr 1
      linear_combination (stepSign s ^ (d - cosetComponentCount π₀) * permChar s π₀ *
        permChar s (rightCosetRep d p) * w ^ cosetComponentCount π₀) * hsq

/-- Orthogonal coset-type sum
$(2^d d!)^{-1} \sum_{\pi \in \mathfrak{S}_{2d}} z^{\kappa(\pi)} \pi$ in
$\mathbb{C}[\mathfrak{S}_{2d}]$. -/
noncomputable def orthoCosetSumElem (d : ℕ) (z : ℂ) :
    MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d))) :=
  (((2 ^ d * d.factorial : ℕ) : ℂ)⁻¹) •
    ∑ π : Equiv.Perm (Fin (2 * d)), z ^ (cosetComponentCount π) • MonoidAlgebra.single π 1

/-- Definitional formula for `Weingarten.orthoCosetSumElem`. -/
theorem orthoCosetSumElem_def (d : ℕ) (z : ℂ) :
    orthoCosetSumElem d z =
      (((2 ^ d * d.factorial : ℕ) : ℂ)⁻¹) •
        ∑ π : Equiv.Perm (Fin (2 * d)),
          z ^ (cosetComponentCount π) • MonoidAlgebra.single π 1 := by rfl

private lemma orthoCosetSumElem_eq_gen (d : ℕ) (z : ℂ) :
    orthoCosetSumElem d z = genCosetSumElem d false z := by
  simp [orthoCosetSumElem_def, genCosetSumElem, stepSign, permChar]

/-- Coefficient of `π` in `Weingarten.orthoCosetSumElem d z`. -/
@[simp]
theorem coeff_orthoCosetSumElem (d : ℕ) (z : ℂ) (π : Equiv.Perm (Fin (2 * d))) :
    (orthoCosetSumElem d z).coeff π =
      ((2 ^ d * d.factorial : ℕ) : ℂ)⁻¹ * z ^ cosetComponentCount π := by
  rw [orthoCosetSumElem_def, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
    coeff_sum_single]

/-- Symplectic coset-type sum
$(2^d d!)^{-1} \sum_{\pi \in \mathfrak{S}_{2d}} (-1)^{d - \kappa(\pi)} \mathrm{sgn}(\pi)
(2z)^{\kappa(\pi)} \pi$ in $\mathbb{C}[\mathfrak{S}_{2d}]$. -/
noncomputable def sympCosetSumElem (d : ℕ) (z : ℂ) :
    MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d))) :=
  (((2 ^ d * d.factorial : ℕ) : ℂ)⁻¹) •
    ∑ π : Equiv.Perm (Fin (2 * d)),
      ((-1 : ℂ) ^ (d - cosetComponentCount π) *
        ((Equiv.Perm.sign π : ℤ) : ℂ) * (2 * z) ^ (cosetComponentCount π)) •
        MonoidAlgebra.single π 1

/-- Definitional formula for `Weingarten.sympCosetSumElem`. -/
theorem sympCosetSumElem_def (d : ℕ) (z : ℂ) :
    sympCosetSumElem d z =
      (((2 ^ d * d.factorial : ℕ) : ℂ)⁻¹) •
        ∑ π : Equiv.Perm (Fin (2 * d)),
          ((-1 : ℂ) ^ (d - cosetComponentCount π) *
            ((Equiv.Perm.sign π : ℤ) : ℂ) * (2 * z) ^ (cosetComponentCount π)) •
            MonoidAlgebra.single π 1 := by rfl

/-- Coefficient of `π` in `Weingarten.sympCosetSumElem d z`. -/
@[simp]
theorem coeff_sympCosetSumElem (d : ℕ) (z : ℂ) (π : Equiv.Perm (Fin (2 * d))) :
    (sympCosetSumElem d z).coeff π =
      ((2 ^ d * d.factorial : ℕ) : ℂ)⁻¹ *
        ((-1 : ℂ) ^ (d - cosetComponentCount π) *
          ((Equiv.Perm.sign π : ℤ) : ℂ) * (2 * z) ^ cosetComponentCount π) := by
  rw [sympCosetSumElem_def, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
    coeff_sum_single]

/-- **Zinn-Justin / Matsumoto orthogonal factorization**:
`orthoCosetSumElem d z = evenJucysMurphyProd d z * hyperoctahedralIdempotent d` for all $z \in
\mathbb{C}$. -/
theorem orthoCosetSumElem_eq_evenJucysMurphyProd_mul (d : ℕ) (z : ℂ) :
    orthoCosetSumElem d z = evenJucysMurphyProd d z * hyperoctahedralIdempotent d := by
  rw [orthoCosetSumElem_eq_gen, hyperoctahedralIdempotent_eq_char,
    genCosetSumElem_eq_evenJucysMurphyProd_mul]

/-- **Zinn-Justin / Matsumoto symplectic factorization**:
`sympCosetSumElem d z = evenJucysMurphyProd d (2 * z) * hyperoctahedralSignedIdempotent d` for all
$z \in \mathbb{C}$. -/
theorem sympCosetSumElem_eq_evenJucysMurphyProd_mul (d : ℕ) (z : ℂ) :
    sympCosetSumElem d z =
      evenJucysMurphyProd d (2 * z) * hyperoctahedralSignedIdempotent d :=
  genCosetSumElem_eq_evenJucysMurphyProd_mul d true (2 * z)

/-! ### 4. Complex-parameterized pairing Gram matrices and Weingarten functions -/

/-- Orthogonal pairing Gram matrix $G^{\mathrm{O}}(z)_{\sigma, \tau} = z^{\kappa(\sigma^{-1}\tau)}$
indexed by `CanonicalPairing d`. -/
noncomputable def orthoPairingGramMatrix (d : ℕ) (z : ℂ) :
    Matrix (CanonicalPairing d) (CanonicalPairing d) ℂ :=
  Matrix.of fun σ τ ↦ z ^ cosetComponentCount (σ.1⁻¹ * τ.1)

/-- Definitional formula for `Weingarten.orthoPairingGramMatrix`. -/
theorem orthoPairingGramMatrix_def (d : ℕ) (z : ℂ) :
    orthoPairingGramMatrix d z = Matrix.of fun σ τ ↦ z ^ cosetComponentCount (σ.1⁻¹ * τ.1) := by
  rfl

/-- Matrix entry evaluation for `Weingarten.orthoPairingGramMatrix`. -/
@[simp]
theorem orthoPairingGramMatrix_apply (d : ℕ) (z : ℂ) (σ τ : CanonicalPairing d) :
    orthoPairingGramMatrix d z σ τ = z ^ cosetComponentCount (σ.1⁻¹ * τ.1) := by rfl

/-- Symplectic pairing Gram matrix
$G^{\mathrm{Sp}}(z)_{\sigma, \tau} = (-1)^{d - \kappa(\sigma^{-1}\tau)}
\mathrm{sgn}(\sigma^{-1}\tau) (2z)^{\kappa(\sigma^{-1}\tau)}$ indexed by `CanonicalPairing d`. -/
noncomputable def sympPairingGramMatrix (d : ℕ) (z : ℂ) :
    Matrix (CanonicalPairing d) (CanonicalPairing d) ℂ :=
  Matrix.of fun σ τ ↦
    (-1 : ℂ) ^ (d - cosetComponentCount (σ.1⁻¹ * τ.1)) *
      ((Equiv.Perm.sign (σ.1⁻¹ * τ.1) : ℤ) : ℂ) *
      (2 * z) ^ cosetComponentCount (σ.1⁻¹ * τ.1)

/-- Definitional formula for `Weingarten.sympPairingGramMatrix`. -/
theorem sympPairingGramMatrix_def (d : ℕ) (z : ℂ) :
    sympPairingGramMatrix d z = Matrix.of fun σ τ ↦
      (-1 : ℂ) ^ (d - cosetComponentCount (σ.1⁻¹ * τ.1)) *
        ((Equiv.Perm.sign (σ.1⁻¹ * τ.1) : ℤ) : ℂ) *
        (2 * z) ^ cosetComponentCount (σ.1⁻¹ * τ.1) := by rfl

/-- Matrix entry evaluation for `Weingarten.sympPairingGramMatrix`. -/
@[simp]
theorem sympPairingGramMatrix_apply (d : ℕ) (z : ℂ) (σ τ : CanonicalPairing d) :
    sympPairingGramMatrix d z σ τ =
      (-1 : ℂ) ^ (d - cosetComponentCount (σ.1⁻¹ * τ.1)) *
        ((Equiv.Perm.sign (σ.1⁻¹ * τ.1) : ℤ) : ℂ) *
        (2 * z) ^ cosetComponentCount (σ.1⁻¹ * τ.1) := by rfl

/-- Complex-parameterized orthogonal Weingarten function $\mathrm{Wg}^{\mathrm{O}}(\pi; z)$ on
`Equiv.Perm (Fin (2 * d))`. -/
noncomputable def orthoWeingartenComplex (d : ℕ) (z : ℂ)
    (π : Equiv.Perm (Fin (2 * d))) : ℂ :=
  (orthoPairingGramMatrix d z)⁻¹ ⟨1, isCanonicalPairing_one d⟩ (canonicalPairingOfPerm π)

/-- Definitional formula for `Weingarten.orthoWeingartenComplex`. -/
theorem orthoWeingartenComplex_def (d : ℕ) (z : ℂ) (π : Equiv.Perm (Fin (2 * d))) :
    orthoWeingartenComplex d z π =
      (orthoPairingGramMatrix d z)⁻¹ ⟨1, isCanonicalPairing_one d⟩ (canonicalPairingOfPerm π) := by
  rfl

/-- Complex-parameterized symplectic Weingarten function $\mathrm{Wg}^{\mathrm{Sp}}(\pi; z)$ on
`Equiv.Perm (Fin (2 * d))`. -/
noncomputable def sympWeingartenComplex (d : ℕ) (z : ℂ)
    (π : Equiv.Perm (Fin (2 * d))) : ℂ :=
  ((Equiv.Perm.sign ((canonicalPairingOfPerm π).1⁻¹ * π) : ℤ) : ℂ) *
    (sympPairingGramMatrix d z)⁻¹ ⟨1, isCanonicalPairing_one d⟩ (canonicalPairingOfPerm π)

/-- Definitional formula for `Weingarten.sympWeingartenComplex`. -/
theorem sympWeingartenComplex_def (d : ℕ) (z : ℂ) (π : Equiv.Perm (Fin (2 * d))) :
    sympWeingartenComplex d z π =
      ((Equiv.Perm.sign ((canonicalPairingOfPerm π).1⁻¹ * π) : ℤ) : ℂ) *
        (sympPairingGramMatrix d z)⁻¹ ⟨1, isCanonicalPairing_one d⟩
          (canonicalPairingOfPerm π) := by rfl

private noncomputable def genPairingGramMatrix (d : ℕ) (s : Bool) (w : ℂ) :
    Matrix (CanonicalPairing d) (CanonicalPairing d) ℂ :=
  Matrix.of fun σ τ ↦
    stepSign s ^ (d - cosetComponentCount (σ.1⁻¹ * τ.1)) * permChar s (σ.1⁻¹ * τ.1) *
      w ^ cosetComponentCount (σ.1⁻¹ * τ.1)

private lemma orthoPairingGramMatrix_eq_gen (d : ℕ) (z : ℂ) :
    orthoPairingGramMatrix d z = genPairingGramMatrix d false z := by
  ext σ τ; simp [genPairingGramMatrix, stepSign, permChar]

private noncomputable def genWeingartenComplex (d : ℕ) (s : Bool) (w : ℂ)
    (π : Equiv.Perm (Fin (2 * d))) : ℂ :=
  permChar s ((canonicalPairingOfPerm π).1⁻¹ * π) *
    (genPairingGramMatrix d s w)⁻¹ ⟨1, isCanonicalPairing_one d⟩ (canonicalPairingOfPerm π)

private lemma orthoWeingartenComplex_eq_gen (d : ℕ) (z : ℂ) (π : Equiv.Perm (Fin (2 * d))) :
    orthoWeingartenComplex d z π = genWeingartenComplex d false z π := by
  simp [orthoWeingartenComplex_def, genWeingartenComplex, orthoPairingGramMatrix_eq_gen, permChar]

/-- Right multiplication by `ζ ∈ hyperoctahedralPairSubgroup d` preserves
`canonicalPairingOfPerm`. -/
theorem canonicalPairingOfPerm_mul_mem_right {d : ℕ} (π : Equiv.Perm (Fin (2 * d)))
    {ζ : Equiv.Perm (Fin (2 * d))} (hζ : ζ ∈ hyperoctahedralPairSubgroup d) :
    canonicalPairingOfPerm (π * ζ) = canonicalPairingOfPerm π := by
  apply canonicalPairing_eq_of_mem_leftCoset
  have hmem : ((canonicalPairingOfPerm π).1⁻¹ * π) * ζ *
      ((canonicalPairingOfPerm (π * ζ)).1⁻¹ * (π * ζ))⁻¹ ∈ hyperoctahedralPairSubgroup d :=
    mul_mem (mul_mem (canonicalPairingOfPerm_spec π) hζ)
      (inv_mem (canonicalPairingOfPerm_spec (π * ζ)))
  rwa [show ((canonicalPairingOfPerm π).1⁻¹ * π) * ζ *
      ((canonicalPairingOfPerm (π * ζ)).1⁻¹ * (π * ζ))⁻¹ =
      (canonicalPairingOfPerm π).1⁻¹ * (canonicalPairingOfPerm (π * ζ)).1 by
    simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]] at hmem

private noncomputable def permActPairing {d : ℕ} (g : Equiv.Perm (Fin (2 * d))) :
    CanonicalPairing d ≃ CanonicalPairing d where
  toFun σ := canonicalPairingOfPerm (g * σ.1)
  invFun σ := canonicalPairingOfPerm (g⁻¹ * σ.1)
  left_inv σ := by
    dsimp only
    rw [show g⁻¹ * (canonicalPairingOfPerm (g * σ.1)).1 =
        σ.1 * ((canonicalPairingOfPerm (g * σ.1)).1⁻¹ * (g * σ.1))⁻¹ by
          simp [mul_inv_rev, mul_assoc],
      canonicalPairingOfPerm_mul_mem_right σ.1 (inv_mem (canonicalPairingOfPerm_spec _)),
      canonicalPairingOfPerm_eq_self]
  right_inv σ := by
    dsimp only
    rw [show g * (canonicalPairingOfPerm (g⁻¹ * σ.1)).1 =
        σ.1 * ((canonicalPairingOfPerm (g⁻¹ * σ.1)).1⁻¹ * (g⁻¹ * σ.1))⁻¹ by
          simp [mul_inv_rev, mul_assoc],
      canonicalPairingOfPerm_mul_mem_right σ.1 (inv_mem (canonicalPairingOfPerm_spec _)),
      canonicalPairingOfPerm_eq_self]

private lemma inv_matrix_signedPerm_eq {α : Type*} [Fintype α] [DecidableEq α]
    (e : α ≃ α) (sc : α → ℂ) (hsc : ∀ a, sc a * sc a = 1) (G : Matrix α α ℂ)
    (hG : ∀ a b, sc a * sc b * G (e a) (e b) = G a b) (σ τ : α) :
    G⁻¹ σ τ = sc σ * sc τ * G⁻¹ (e σ) (e τ) := by
  let M : Matrix α α ℂ := Matrix.of fun a b ↦ if b = e a then sc a else 0
  have hmul_entry (A : Matrix α α ℂ) (a b : α) :
      (M * A * Mᵀ) a b = sc a * sc b * A (e a) (e b) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.of_apply]
    rw [Finset.sum_eq_single (e b)]
    · simp only [↓reduceIte]; rw [Finset.sum_eq_single (e a)]
      · simp only [↓reduceIte]; ring
      · intro c _ hc; simp [hc]
      · exact fun habs ↦ absurd (Finset.mem_univ _) habs
    · intro c _ hc; simp [hc]
    · exact fun habs ↦ absurd (Finset.mem_univ _) habs
  have hM₁ : M * Mᵀ = 1 := by
    ext a b; have h := hmul_entry 1 a b
    by_cases hab : a = b
    · subst hab; simpa [Matrix.one_apply, hsc] using h
    · simpa [Matrix.one_apply, hab, show e a ≠ e b from fun he ↦ hab (e.injective he)] using h
  have hM₂ : Mᵀ * M = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e.symm a)]
    · by_cases hab : a = b
      · subst hab; simp [hsc]
      · simp [hab, Ne.symm hab]
    · intro c _ hc; simp [show a ≠ e c from fun h ↦ hc (e.symm_apply_eq.mpr h).symm]
    · exact fun habs ↦ absurd (Finset.mem_univ _) habs
  have hMG : M * G * Mᵀ = G := Matrix.ext fun a b ↦ (hmul_entry G a b).trans (hG a b)
  have hinv_mat : M * G⁻¹ * Mᵀ = G⁻¹ := by
    by_cases hu : IsUnit G.det
    · symm; refine Matrix.inv_eq_left_inv ?_
      calc
        (M * G⁻¹ * Mᵀ) * G = (M * G⁻¹ * Mᵀ) * (M * G * Mᵀ) := by nth_rw 2 [← hMG]
        _ = M * (G⁻¹ * ((Mᵀ * M) * G)) * Mᵀ := by simp only [Matrix.mul_assoc]
        _ = M * (G⁻¹ * G) * Mᵀ := by rw [hM₂, Matrix.one_mul]
        _ = 1 := by rw [Matrix.nonsing_inv_mul G hu, Matrix.mul_one, hM₁]
    · rw [Matrix.nonsing_inv_apply_not_isUnit G hu, Matrix.mul_zero, Matrix.zero_mul]
  exact (congrFun (congrFun hinv_mat.symm σ) τ).trans (hmul_entry G⁻¹ σ τ)

private lemma inv_genPairingGramMatrix_permAct {d : ℕ} (s : Bool) (w : ℂ)
    (g : Equiv.Perm (Fin (2 * d))) (σ τ : CanonicalPairing d) :
    (genPairingGramMatrix d s w)⁻¹ σ τ =
      permChar s ((permActPairing g σ).1⁻¹ * (g * σ.1)) *
        permChar s ((permActPairing g τ).1⁻¹ * (g * τ.1)) *
        (genPairingGramMatrix d s w)⁻¹ (permActPairing g σ) (permActPairing g τ) := by
  classical
  have hmem (x : CanonicalPairing d) :
      (permActPairing g x).1⁻¹ * (g * x.1) ∈ hyperoctahedralPairSubgroup d :=
    canonicalPairingOfPerm_spec (g * x.1)
  exact inv_matrix_signedPerm_eq (permActPairing g)
    (fun a ↦ permChar s ((permActPairing g a).1⁻¹ * (g * a.1)))
    (fun _ ↦ permChar_mul_self s _) (genPairingGramMatrix d s w) (fun a b ↦ by
      simp only [genPairingGramMatrix, Matrix.of_apply]
      have hrel : a.1⁻¹ * b.1 =
          ((permActPairing g a).1⁻¹ * (g * a.1))⁻¹ *
            ((permActPairing g a).1⁻¹ * (permActPairing g b).1) *
            ((permActPairing g b).1⁻¹ * (g * b.1)) := by simp [mul_assoc]
      have hκ : cosetComponentCount (a.1⁻¹ * b.1) =
          cosetComponentCount ((permActPairing g a).1⁻¹ * (permActPairing g b).1) := by
        rw [hrel, cosetComponentCount_mul_mem_hyperoctahedralPairSubgroup
          (inv_mem (hmem a)) (hmem b)]
      have hch : permChar s (a.1⁻¹ * b.1) =
          permChar s ((permActPairing g a).1⁻¹ * (g * a.1)) *
            permChar s ((permActPairing g a).1⁻¹ * (permActPairing g b).1) *
            permChar s ((permActPairing g b).1⁻¹ * (g * b.1)) := by
        rw [hrel, permChar_mul, permChar_mul, permChar_inv]
      rw [hκ, hch]; ring) σ τ

private lemma genWeingartenComplex_inv_mul {d : ℕ} (s : Bool) (w : ℂ)
    (σ τ : CanonicalPairing d) :
    genWeingartenComplex d s w (σ.1⁻¹ * τ.1) = (genPairingGramMatrix d s w)⁻¹ σ τ := by
  rw [inv_genPairingGramMatrix_permAct s w σ.1⁻¹ σ τ, genWeingartenComplex]
  have h1 : permActPairing σ.1⁻¹ σ = ⟨1, isCanonicalPairing_one d⟩ := by
    simp [permActPairing, canonicalPairingOfPerm_eq_self ⟨1, isCanonicalPairing_one d⟩]
  rw [h1]; simp [permActPairing, permChar_one]

private lemma genWeingartenComplex_mul_mem {d : ℕ} (s : Bool) (w : ℂ)
    {ζ₁ ζ₂ : Equiv.Perm (Fin (2 * d))}
    (hζ₁ : ζ₁ ∈ hyperoctahedralPairSubgroup d) (hζ₂ : ζ₂ ∈ hyperoctahedralPairSubgroup d)
    (π : Equiv.Perm (Fin (2 * d))) :
    genWeingartenComplex d s w (ζ₁ * π * ζ₂) =
      permChar s ζ₁ * permChar s ζ₂ * genWeingartenComplex d s w π := by
  rw [genWeingartenComplex, canonicalPairingOfPerm_mul_mem_right _ hζ₂, genWeingartenComplex,
    inv_genPairingGramMatrix_permAct s w ζ₁ ⟨1, isCanonicalPairing_one d⟩
      (canonicalPairingOfPerm π)]
  have h1 : permActPairing ζ₁ ⟨1, isCanonicalPairing_one d⟩ = ⟨1, isCanonicalPairing_one d⟩ := by
    simp only [permActPairing, Equiv.coe_fn_mk, mul_one]
    rw [← one_mul ζ₁, canonicalPairingOfPerm_mul_mem_right 1 hζ₁,
      canonicalPairingOfPerm_eq_self ⟨1, isCanonicalPairing_one d⟩]
  have h2 : permActPairing ζ₁ (canonicalPairingOfPerm π) = canonicalPairingOfPerm (ζ₁ * π) := by
    simp only [permActPairing, Equiv.coe_fn_mk]
    rw [show ζ₁ * π = (ζ₁ * (canonicalPairingOfPerm π).1) * ((canonicalPairingOfPerm π).1⁻¹ * π)
        by simp [mul_assoc],
      canonicalPairingOfPerm_mul_mem_right _ (canonicalPairingOfPerm_spec π)]
  rw [h1, h2]
  set η₁ := (canonicalPairingOfPerm (ζ₁ * π)).1⁻¹ * (ζ₁ * (canonicalPairingOfPerm π).1)
  set η₀ := (canonicalPairingOfPerm π).1⁻¹ * π
  have hch_lhs : permChar s ((canonicalPairingOfPerm (ζ₁ * π)).1⁻¹ * (ζ₁ * π * ζ₂)) =
      permChar s η₁ * permChar s η₀ * permChar s ζ₂ := by
    rw [show (canonicalPairingOfPerm (ζ₁ * π)).1⁻¹ * (ζ₁ * π * ζ₂) = η₁ * η₀ * ζ₂ by
      simp [η₁, η₀, mul_assoc], permChar_mul, permChar_mul]
  rw [hch_lhs, show (1 : Equiv.Perm (Fin (2 * d)))⁻¹ * (ζ₁ * 1) = ζ₁ by simp]
  have hsq : permChar s ζ₁ * permChar s ζ₁ = 1 := permChar_mul_self s ζ₁
  linear_combination
    -(permChar s η₁ * permChar s η₀ * permChar s ζ₂ *
      (genPairingGramMatrix d s w)⁻¹ ⟨1, isCanonicalPairing_one d⟩
        (canonicalPairingOfPerm (ζ₁ * π))) * hsq

/-- Evaluating `Weingarten.orthoWeingartenComplex` at `σ.1⁻¹ * τ.1` recovers the `(σ, τ)` entry of
`(orthoPairingGramMatrix d z)⁻¹` for all $z \in \mathbb{C}$. -/
theorem orthoWeingartenComplex_inv_mul_eq_inv_gramMatrix {d : ℕ} (z : ℂ)
    (σ τ : CanonicalPairing d) :
    orthoWeingartenComplex d z (σ.1⁻¹ * τ.1) = (orthoPairingGramMatrix d z)⁻¹ σ τ := by
  rw [orthoWeingartenComplex_eq_gen, orthoPairingGramMatrix_eq_gen, genWeingartenComplex_inv_mul]

/-- Evaluating `Weingarten.sympWeingartenComplex` at `σ.1⁻¹ * τ.1` recovers the `(σ, τ)` entry of
`(sympPairingGramMatrix d z)⁻¹` for all $z \in \mathbb{C}$. -/
theorem sympWeingartenComplex_inv_mul_eq_inv_gramMatrix {d : ℕ} (z : ℂ)
    (σ τ : CanonicalPairing d) :
    sympWeingartenComplex d z (σ.1⁻¹ * τ.1) = (sympPairingGramMatrix d z)⁻¹ σ τ :=
  genWeingartenComplex_inv_mul true (2 * z) σ τ

/-- Double-coset bi-invariance of `Weingarten.orthoWeingartenComplex` under
`hyperoctahedralPairSubgroup d`. -/
theorem orthoWeingartenComplex_mul_mem_hyperoctahedralPairSubgroup {d : ℕ} (z : ℂ)
    {ζ₁ ζ₂ : Equiv.Perm (Fin (2 * d))}
    (hζ₁ : ζ₁ ∈ hyperoctahedralPairSubgroup d) (hζ₂ : ζ₂ ∈ hyperoctahedralPairSubgroup d)
    (π : Equiv.Perm (Fin (2 * d))) :
    orthoWeingartenComplex d z (ζ₁ * π * ζ₂) = orthoWeingartenComplex d z π := by
  simpa [orthoWeingartenComplex_eq_gen, permChar] using
    genWeingartenComplex_mul_mem false z hζ₁ hζ₂ π

/-- `Weingarten.orthoWeingartenComplex d z π` depends on `π` only through `pairCosetType π`. -/
theorem orthoWeingartenComplex_eq_of_pairCosetType_eq {d : ℕ} (z : ℂ)
    {π₁ π₂ : Equiv.Perm (Fin (2 * d))} (h : pairCosetType π₁ = pairCosetType π₂) :
    orthoWeingartenComplex d z π₁ = orthoWeingartenComplex d z π₂ := by
  obtain ⟨ζ₁, hζ₁, ζ₂, hζ₂, rfl⟩ :=
    DoubleCoset.mem_doubleCoset.mp ((pairCosetType_eq_iff_mem_doubleCoset π₁ π₂).mp h)
  exact orthoWeingartenComplex_mul_mem_hyperoctahedralPairSubgroup z hζ₁ hζ₂ π₂

/-- Double-coset sign-equivariance of `Weingarten.sympWeingartenComplex` under
`hyperoctahedralPairSubgroup d`. -/
theorem sympWeingartenComplex_mul_mem_hyperoctahedralPairSubgroup {d : ℕ} (z : ℂ)
    {ζ₁ ζ₂ : Equiv.Perm (Fin (2 * d))}
    (hζ₁ : ζ₁ ∈ hyperoctahedralPairSubgroup d) (hζ₂ : ζ₂ ∈ hyperoctahedralPairSubgroup d)
    (π : Equiv.Perm (Fin (2 * d))) :
    sympWeingartenComplex d z (ζ₁ * π * ζ₂) =
      ((Equiv.Perm.sign ζ₁ : ℤ) : ℂ) * ((Equiv.Perm.sign ζ₂ : ℤ) : ℂ) *
        sympWeingartenComplex d z π :=
  genWeingartenComplex_mul_mem true (2 * z) hζ₁ hζ₂ π


end Weingarten
