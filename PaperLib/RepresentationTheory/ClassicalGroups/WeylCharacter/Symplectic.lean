/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.ClassicalGroups.WeylCharacter.Bialternant
public import PaperLib.RepresentationTheory.ClassicalGroups.WeylCharacter.Dimension

/-!
# Symplectic Weyl Character Formula and Polynomial Character (`Sp (2n)`)

Division-free polynomial Weyl characters, Weyl numerators and denominators, torus regularity,
complex limit evaluation, and identity-value dimension formulas for the symplectic group `Sp (2n)`
(root system `Cₙ`), built on `TauCeti.bialternantQuotient`, `TauCeti.chebyshevS`, and
`TauCeti.spWeylDim`.

## Main declarations

* **Weyl matrix & determinants**: `TauCeti.spWeylMatrix`, `TauCeti.spWeylNum`,
  `TauCeti.spWeylDenom`, `TauCeti.spWeylNum_zero`, `TauCeti.spWeylNum_zpow_spRho`,
  `TauCeti.spWeylMatrix_det_eq_mul_bialternant`, `TauCeti.spWeylDenom_eq_prod`,
  `TauCeti.spWeylDenom_sq`, `TauCeti.spWeylNum_comp_perm`, `TauCeti.spWeylDenom_comp_perm`,
  `TauCeti.spWeylNum_inv_coord`, `TauCeti.spWeylDenom_inv_coord`.
* **Torus regularity**: `TauCeti.IsSpRegularTorus`, `TauCeti.isSpRegularTorus_iff`,
  `TauCeti.isSpRegularTorus_iff_units`, `TauCeti.spWeylDenom_ne_zero_iff`.
* **Polynomial character**: `TauCeti.spCharPoly`, `TauCeti.isSymmetric_spCharPoly`,
  `TauCeti.spCharPoly_zero`, `TauCeti.spCharPoly_rank_zero`, `TauCeti.spCharacter`,
  `TauCeti.spCharacter_zero_weight`, `TauCeti.spCharacter_rank_zero`,
  `TauCeti.spCharacter_comp_perm`, `TauCeti.spCharacter_inv_coord`, `TauCeti.spCharacter_inv`,
  `TauCeti.map_spCharacter`, `TauCeti.spCharacter_mul_spWeylDenom_of_nonneg`,
  `TauCeti.spCharacter_mul_spWeylDenom`, `TauCeti.spCharacter_eq_div_of_ne_zero`,
  `TauCeti.spCharacter_eq_div`.
* **Complex continuity & identity value**: `TauCeti.tendsto_spCharacter`,
  `TauCeti.tendsto_spWeylNum_div_spWeylDenom`, `TauCeti.spCharPoly_eval_two`,
  `TauCeti.spCharacter_one`.
* **Concrete witnesses (`n = 0, 1, 2`)**: `TauCeti.spWeylDenom_zero_rank`,
  `TauCeti.spWeylDenom_one_rank`, `TauCeti.spWeylDenom_two`, `TauCeti.isSpRegularTorus_witness_pos`,
  `TauCeti.not_isSpRegularTorus_witness_one`, `TauCeti.not_isSpRegularTorus_witness_inv`,
  `TauCeti.spCharPoly_one`, `TauCeti.spCharacter_one_rank`, `TauCeti.spCharacter_one_rank_zero`,
  `TauCeti.spCharacter_one_rank_one`, `TauCeti.spCharPoly_two_std`, `TauCeti.spCharacter_two_std`,
  `TauCeti.spWeylDim_two_std`, `TauCeti.spCharacter_two_std_one_witness`,
  `TauCeti.spCharPoly_two_wedge`, `TauCeti.spCharacter_two_wedge`, `TauCeti.spWeylDim_two_wedge`.
-/

@[expose] public section

namespace TauCeti

open Finset

/-! ## Section 1: Internal Helpers for Staircase Monic Families -/

private theorem eq_staircase_of_injective_le {n : ℕ} {k : Fin n → ℕ}
    (hk : Function.Injective k) (hle : ∀ i : Fin n, k i ≤ n - 1 - (i : ℕ)) :
    k = fun i : Fin n ↦ n - 1 - (i : ℕ) := by
  suffices ∀ m : ℕ, ∀ i : Fin n, n - 1 - (i : ℕ) = m → k i = m from
    funext fun i ↦ this (n - 1 - (i : ℕ)) i rfl
  intro m; induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i hm; have hi : (i : ℕ) < n := i.isLt; have hki : k i ≤ m := hm ▸ hle i
    by_contra hne; have hlt : k i < m := lt_of_le_of_ne hki hne
    let j : Fin n := ⟨n - 1 - k i, by omega⟩
    have hj_eq : n - 1 - (j : ℕ) = k i := by dsimp [j]; omega
    have hij : (j : ℕ) = (i : ℕ) := congrArg Fin.val (hk (ih (k i) hlt j hj_eq))
    dsimp [j] at hij; omega

private theorem alternantQuotientTerm_staircase (n : ℕ) :
    alternantQuotientTerm n ℤ (fun i ↦ n - 1 - (i : ℕ)) = 1 :=
  bialternantQuotient_unique (by rw [alternantQuotientTerm_mul_alternant, one_mul])

private theorem bialternantQuotient_eq_one_of_monic_natDegree {n : ℕ} {f : Fin n → Polynomial ℤ}
    (hmon : ∀ i, (f i).Monic) (hdeg : ∀ i, (f i).natDegree = n - 1 - (i : ℕ)) :
    bialternantQuotient f = 1 := by
  rw [bialternantQuotient_def]; let k₀ : Fin n → ℕ := fun i ↦ n - 1 - (i : ℕ)
  have hcoeff : ∀ i : Fin n, (f i).coeff (k₀ i) = 1 := fun i ↦ by
    change (f i).coeff (n - 1 - (i : ℕ)) = 1
    rw [← hdeg i, Polynomial.coeff_natDegree, (hmon i).leadingCoeff]
  have hk₀ : k₀ ∈ Fintype.piFinset (fun i : Fin n ↦ (f i).support) :=
    Fintype.mem_piFinset.mpr fun i ↦
      Polynomial.mem_support_iff.mpr (by rw [hcoeff i]; exact one_ne_zero)
  rw [Finset.sum_eq_single k₀]
  · simp only [hcoeff, prod_const_one, one_smul]; exact alternantQuotientTerm_staircase n
  · intro k hk hne
    have hni : ¬ Function.Injective k := fun hinj ↦ hne <| eq_staircase_of_injective_le hinj
      fun i ↦ by
        rw [← hdeg i]; exact Polynomial.le_natDegree_of_mem_supp _ ((Fintype.mem_piFinset.mp hk) i)
    rw [alternantQuotientTerm_eq_zero_of_not_injective hni, smul_zero]
  · exact fun hnot ↦ absurd hk₀ hnot

private theorem unit_zpow_sub_neg_eq_chebyshevS {K : Type*} [CommRing K] (u : Kˣ) {e : ℤ}
    (he : 0 ≤ e) : ((u ^ e : Kˣ) : K) - ((u ^ (-e) : Kˣ) : K) =
      ((u : K) - ((u⁻¹ : Kˣ) : K)) *
        Polynomial.aeval ((u : K) + ((u⁻¹ : Kˣ) : K)) (chebyshevS e.toNat) := by
  set m : ℕ := e.toNat; have hm : (m : ℤ) = e := Int.toNat_of_nonneg he
  rw [sub_inv_mul_aeval_chebyshevS, ← hm, zpow_natCast, Units.val_pow_eq_pow_val,
    zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]

private theorem unit_mul_inv_eq_one {K : Type*} [CommRing K] (u : Kˣ) :
    (u : K) * ((u⁻¹ : Kˣ) : K) = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

/-! ## Section 2: Symplectic Weyl Matrix, Numerator, Denominator, and Regularity -/

section CommRing
variable {K : Type*} [CommRing K]
/-- The `n × n` symplectic Weyl alternant matrix `(xⱼ^{eᵢ} - xⱼ^{-eᵢ})_{i, j}` for integer
exponents `e : Fin n → ℤ` and torus coordinates `x : Fin n → Kˣ`. -/
def spWeylMatrix (n : ℕ) (e : Fin n → ℤ) (x : Fin n → Kˣ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦ ((x j ^ e i : Kˣ) : K) - ((x j ^ (-e i) : Kˣ) : K)

theorem spWeylMatrix_def (n : ℕ) (e : Fin n → ℤ) (x : Fin n → Kˣ) : spWeylMatrix n e x =
    Matrix.of fun i j ↦ ((x j ^ e i : Kˣ) : K) - ((x j ^ (-e i) : Kˣ) : K) := rfl

@[simp, grind =] theorem spWeylMatrix_apply (n : ℕ) (e : Fin n → ℤ) (x : Fin n → Kˣ)
    (i j : Fin n) :
    spWeylMatrix n e x i j = ((x j ^ e i : Kˣ) : K) - ((x j ^ (-e i) : Kˣ) : K) := rfl

/-- The symplectic (`Cₙ`) Weyl character numerator `det (xⱼ^{λᵢ + ρᵢ} - xⱼ^{-(λᵢ + ρᵢ)})`. -/
def spWeylNum (n : ℕ) (lam : Fin n → ℤ) (x : Fin n → Kˣ) : K :=
  (spWeylMatrix n (lam + spRho n) x).det

theorem spWeylNum_def (n : ℕ) (lam : Fin n → ℤ) (x : Fin n → Kˣ) :
    spWeylNum n lam x = (spWeylMatrix n (lam + spRho n) x).det := rfl

/-- The symplectic (`Cₙ`) Weyl character denominator `det (xⱼ^{ρᵢ} - xⱼ^{-ρᵢ})`. -/
def spWeylDenom (n : ℕ) (x : Fin n → Kˣ) : K := (spWeylMatrix n (spRho n) x).det

theorem spWeylDenom_def (n : ℕ) (x : Fin n → Kˣ) :
    spWeylDenom n x = (spWeylMatrix n (spRho n) x).det := rfl

@[simp] theorem spWeylNum_zero (n : ℕ) (x : Fin n → Kˣ) : spWeylNum n 0 x = spWeylDenom n x := by
  rw [spWeylNum_def, zero_add, spWeylDenom_def]

/-- Principal specialization (`q`-specialization) symmetry: evaluating the symplectic Weyl
numerator at `xⱼ = q^{ρⱼ}` yields the Weyl denominator at `yᵢ = q^{λᵢ + ρᵢ}` by transpose. -/
theorem spWeylNum_zpow_spRho (n : ℕ) (lam : Fin n → ℤ) (q : Kˣ) :
    spWeylNum n lam (fun j ↦ q ^ spRho n j) = spWeylDenom n (fun i ↦ q ^ (lam i + spRho n i)) := by
  rw [spWeylNum_def, spWeylDenom_def, ← Matrix.det_transpose]; congr 1; ext i j
  simp only [Matrix.transpose_apply, spWeylMatrix_apply, Pi.add_apply]
  rw [← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul,
    show spRho n i * (lam j + spRho n j) = (lam j + spRho n j) * spRho n i by ring,
    show spRho n i * -(lam j + spRho n j) = (lam j + spRho n j) * -spRho n i by ring]

private theorem spWeylMatrix_det_comp_perm (n : ℕ) (e : Fin n → ℤ) (x : Fin n → Kˣ)
    (σ : Equiv.Perm (Fin n)) :
    (spWeylMatrix n e (x ∘ σ)).det = Equiv.Perm.sign σ • (spWeylMatrix n e x).det := by
  rw [← Matrix.det_transpose, ← Matrix.det_transpose (spWeylMatrix n e x)]
  have hsub : (spWeylMatrix n e (x ∘ σ)).transpose =
      (spWeylMatrix n e x).transpose.submatrix σ id := by ext i j; rfl
  rw [hsub, Matrix.det_permute, Units.smul_def, zsmul_eq_mul]

private theorem spWeylMatrix_det_inv_coord (n : ℕ) (e : Fin n → ℤ) (x : Fin n → Kˣ) (k : Fin n) :
    (spWeylMatrix n e (Function.update x k (x k)⁻¹)).det = -(spWeylMatrix n e x).det := by
  classical
  let c : Fin n → K := fun j ↦ if j = k then -1 else 1
  have hmat : spWeylMatrix n e (Function.update x k (x k)⁻¹) =
      Matrix.of fun i j ↦ c j * spWeylMatrix n e x i j := by
    ext i j; simp only [spWeylMatrix_apply, Matrix.of_apply, c]
    by_cases hjk : j = k
    · subst hjk; simp only [↓reduceIte, Function.update_self, inv_zpow', neg_one_mul]
      rw [neg_neg, neg_sub]
    · simp only [hjk, ↓reduceIte, Function.update_of_ne hjk, one_mul]
  rw [hmat]
  change (Matrix.of fun i j ↦ c j * spWeylMatrix n e x i j).det = -(spWeylMatrix n e x).det
  rw [Matrix.det_mul_row, Finset.prod_eq_single k (fun j _ hjk ↦ by simp [c, hjk])
    (fun hk ↦ absurd (mem_univ k) hk)]; simp [c]

/-- Permuting torus coordinates multiplies `spWeylNum` by `Equiv.Perm.sign σ`. -/
theorem spWeylNum_comp_perm (n : ℕ) (lam : Fin n → ℤ) (x : Fin n → Kˣ) (σ : Equiv.Perm (Fin n)) :
    spWeylNum n lam (x ∘ σ) = Equiv.Perm.sign σ • spWeylNum n lam x :=
  spWeylMatrix_det_comp_perm n (lam + spRho n) x σ

/-- Permuting torus coordinates multiplies `spWeylDenom` by `Equiv.Perm.sign σ`. -/
theorem spWeylDenom_comp_perm (n : ℕ) (x : Fin n → Kˣ) (σ : Equiv.Perm (Fin n)) :
    spWeylDenom n (x ∘ σ) = Equiv.Perm.sign σ • spWeylDenom n x :=
  spWeylMatrix_det_comp_perm n (spRho n) x σ

/-- Inverting a single torus coordinate negates `spWeylNum`. -/
theorem spWeylNum_inv_coord (n : ℕ) (lam : Fin n → ℤ) (x : Fin n → Kˣ) (k : Fin n) :
    spWeylNum n lam (Function.update x k (x k)⁻¹) = -spWeylNum n lam x :=
  spWeylMatrix_det_inv_coord n (lam + spRho n) x k

/-- Inverting a single torus coordinate negates `spWeylDenom`. -/
theorem spWeylDenom_inv_coord (n : ℕ) (x : Fin n → Kˣ) (k : Fin n) :
    spWeylDenom n (Function.update x k (x k)⁻¹) = -spWeylDenom n x :=
  spWeylMatrix_det_inv_coord n (spRho n) x k

/-- Factorization of `(spWeylMatrix n e x).det` for any nonnegative exponent tuple `e : Fin n → ℤ`
in terms of `bialternantQuotient` of `chebyshevS` polynomials. -/
theorem spWeylMatrix_det_eq_mul_bialternant {n : ℕ} {e : Fin n → ℤ} (he : ∀ i, 0 ≤ e i)
    (x : Fin n → Kˣ) :
    (spWeylMatrix n e x).det = (∏ j : Fin n, ((x j : K) - (((x j)⁻¹ : Kˣ) : K))) *
      MvPolynomial.aeval (fun j ↦ (x j : K) + (((x j)⁻¹ : Kˣ) : K))
        (bialternantQuotient (fun i ↦ chebyshevS (e i).toNat)) *
      ∏ i : Fin n, ∏ j ∈ Ioi i,
        (((x i : K) + (((x i)⁻¹ : Kˣ) : K)) - ((x j : K) + (((x j)⁻¹ : Kˣ) : K))) := by
  let y : Fin n → K := fun j ↦ (x j : K) + (((x j)⁻¹ : Kˣ) : K)
  have hmat : spWeylMatrix n e x = Matrix.of fun i j ↦
      ((x j : K) - (((x j)⁻¹ : Kˣ) : K)) * Polynomial.aeval (y j) (chebyshevS (e i).toNat) := by
    ext i j; exact unit_zpow_sub_neg_eq_chebyshevS (x j) (he i)
  rw [hmat]
  change (Matrix.of fun i j ↦ ((x j : K) - (((x j)⁻¹ : Kˣ) : K)) *
    (Matrix.of fun a b ↦ Polynomial.aeval (y b) (chebyshevS (e a).toNat)) i j).det = _
  rw [Matrix.det_mul_row, det_aeval_bialternant_eq_mul_prod_sub, mul_assoc]

private theorem bialternantQuotient_chebyshevS_spRho (n : ℕ) :
    bialternantQuotient (fun i : Fin n ↦ chebyshevS (spRho n i).toNat) = 1 := by
  have hidx : ∀ i : Fin n, (spRho n i).toNat = (n - 1 - (i : ℕ)) + 1 := fun i ↦ by
    have := i.isLt; simp only [spRho_apply]; omega
  exact bialternantQuotient_eq_one_of_monic_natDegree
    (fun i ↦ hidx i ▸ monic_chebyshevS_succ _) (fun i ↦ by rw [hidx i, natDegree_chebyshevS_succ])

/-- **Symplectic Weyl denominator product formula**: over any commutative ring `K`,
`spWeylDenom n x = (∏ j, (xⱼ - xⱼ⁻¹)) * ∏_{i < j} ((xᵢ + xᵢ⁻¹) - (xⱼ + xⱼ⁻¹))`. -/
theorem spWeylDenom_eq_prod (n : ℕ) (x : Fin n → Kˣ) :
    spWeylDenom n x = (∏ j : Fin n, ((x j : K) - (((x j)⁻¹ : Kˣ) : K))) *
      ∏ i : Fin n, ∏ j ∈ Ioi i,
        (((x i : K) + (((x i)⁻¹ : Kˣ) : K)) - ((x j : K) + (((x j)⁻¹ : Kˣ) : K))) := by
  rw [spWeylDenom_def, spWeylMatrix_det_eq_mul_bialternant (fun i ↦ (spRho_pos n i).le) x,
    bialternantQuotient_chebyshevS_spRho, map_one, mul_one]

/-- Squaring formula for the symplectic Weyl denominator:
`Δ(u²) = Δ(u) * (∏ j, (uⱼ + uⱼ⁻¹)) * ∏_{i < j} ((uᵢ + uᵢ⁻¹) + (uⱼ + uⱼ⁻¹))`. -/
theorem spWeylDenom_sq (n : ℕ) (u : Fin n → Kˣ) :
    spWeylDenom n (fun j ↦ u j ^ 2) =
      spWeylDenom n u * (∏ j : Fin n, ((u j : K) + (((u j)⁻¹ : Kˣ) : K))) *
        ∏ i : Fin n, ∏ j ∈ Ioi i,
          (((u i : K) + (((u i)⁻¹ : Kˣ) : K)) + ((u j : K) + (((u j)⁻¹ : Kˣ) : K))) := by
  rw [spWeylDenom_eq_prod, spWeylDenom_eq_prod]
  have h1 : ∀ j : Fin n, (((u j ^ 2 : Kˣ) : K) - (((u j ^ 2)⁻¹ : Kˣ) : K)) =
      ((u j : K) - (((u j)⁻¹ : Kˣ) : K)) * ((u j : K) + (((u j)⁻¹ : Kˣ) : K)) := fun j ↦ by
    simp only [← inv_pow, Units.val_pow_eq_pow_val]; ring
  have h2 : ∀ i j : Fin n, (((u i ^ 2 : Kˣ) : K) + (((u i ^ 2)⁻¹ : Kˣ) : K)) -
      (((u j ^ 2 : Kˣ) : K) + (((u j ^ 2)⁻¹ : Kˣ) : K)) =
      (((u i : K) + (((u i)⁻¹ : Kˣ) : K)) - ((u j : K) + (((u j)⁻¹ : Kˣ) : K))) *
        (((u i : K) + (((u i)⁻¹ : Kˣ) : K)) + ((u j : K) + (((u j)⁻¹ : Kˣ) : K))) := fun i j ↦ by
    simp only [← inv_pow, Units.val_pow_eq_pow_val]
    linear_combination -2 * unit_mul_inv_eq_one (u i) + 2 * unit_mul_inv_eq_one (u j)
  simp_rw [h1, h2, prod_mul_distrib]; ring

/-- Regularity predicate for the maximal torus of `Sp (2n)`: every coordinate satisfies
`xⱼ ≠ xⱼ⁻¹` and the symmetrized coordinates `xⱼ + xⱼ⁻¹` are pairwise distinct. -/
def IsSpRegularTorus (n : ℕ) (x : Fin n → Kˣ) : Prop :=
  (∀ j, (x j : K) ≠ (((x j)⁻¹ : Kˣ) : K)) ∧
    Function.Injective (fun j ↦ (x j : K) + (((x j)⁻¹ : Kˣ) : K))

@[simp, grind =] theorem isSpRegularTorus_iff (n : ℕ) (x : Fin n → Kˣ) :
    IsSpRegularTorus n x ↔ (∀ j, (x j : K) ≠ (((x j)⁻¹ : Kˣ) : K)) ∧
      Function.Injective (fun j ↦ (x j : K) + (((x j)⁻¹ : Kˣ) : K)) := Iff.rfl

/-- Over an integral domain `K`, `IsSpRegularTorus n x` means `xⱼ ≠ xⱼ⁻¹` for all `j` and for
distinct indices `i ≠ j`, `xᵢ ≠ xⱼ` and `xᵢ ≠ xⱼ⁻¹`. -/
theorem isSpRegularTorus_iff_units [IsDomain K] (n : ℕ) (x : Fin n → Kˣ) :
    IsSpRegularTorus n x ↔
      (∀ j, x j ≠ (x j)⁻¹) ∧ (∀ i j, i ≠ j → x i ≠ x j ∧ x i ≠ (x j)⁻¹) := by
  have hdiff : ∀ a b : Kˣ,
      ((a : K) + ((a⁻¹ : Kˣ) : K) = (b : K) + ((b⁻¹ : Kˣ) : K)) ↔ a = b ∨ a = b⁻¹ := fun a b ↦ by
    have hmul : (a : K) * (b : K) * (((a : K) + ((a⁻¹ : Kˣ) : K)) - ((b : K) + ((b⁻¹ : Kˣ) : K))) =
        ((a : K) - (b : K)) * ((a : K) * (b : K) - 1) := by
      linear_combination (b : K) * unit_mul_inv_eq_one a - (a : K) * unit_mul_inv_eq_one b
    rw [← sub_eq_zero, ← mul_eq_zero_iff_left (mul_ne_zero a.ne_zero b.ne_zero), hmul,
      mul_eq_zero, sub_eq_zero, sub_eq_zero]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl (Units.ext h1))
        (fun h2 ↦ Or.inr (eq_inv_of_mul_eq_one_left (Units.ext (by simpa using h2)))),
      fun h ↦ h.elim (fun h1 ↦ Or.inl (congrArg Units.val h1))
        (fun h2 ↦ Or.inr (by rw [h2, ← Units.val_mul, inv_mul_cancel, Units.val_one]))⟩
  rw [isSpRegularTorus_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun j hj ↦ h1 j (congrArg Units.val hj), fun i j hij ↦
      not_or.mp ((hdiff (x i) (x j)).not.mp fun heq ↦ hij (h2 heq))⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun j hj ↦ h1 j (Units.ext hj), fun i j heq ↦ by
      by_contra hij; exact (not_or.mpr (h2 i j hij)) ((hdiff (x i) (x j)).mp heq)⟩⟩

/-- Over an integral domain `K`, the symplectic Weyl denominator is nonzero if and only if
`x` lies in the regular locus `IsSpRegularTorus n x`. -/
theorem spWeylDenom_ne_zero_iff [IsDomain K] (n : ℕ) (x : Fin n → Kˣ) :
    spWeylDenom n x ≠ 0 ↔ IsSpRegularTorus n x := by
  rw [spWeylDenom_eq_prod, mul_ne_zero_iff, isSpRegularTorus_iff]
  simp only [prod_ne_zero_iff, mem_univ, true_implies, mem_Ioi, sub_ne_zero]
  refine and_congr Iff.rfl ⟨fun h i j hij ↦ ?_, fun hinj i j hij heq ↦ hij.ne (hinj heq)⟩
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd hij (h i j hlt)
  · rfl
  · exact absurd hij.symm (h j i hgt)
end CommRing

/-! ## Section 3: Genuine Polynomial Symplectic Weyl Character (`spCharPoly` & `spCharacter`) -/

section PolynomialCharacter
/-- The integral symmetric polynomial realizing the symplectic (`Sp (2n)`) Weyl character in the
variables `yⱼ = xⱼ + xⱼ⁻¹`, defined as `bialternantQuotient (fun i ↦ chebyshevS (λᵢ + ρᵢ).toNat)`.
Canonical when `0 ≤ λᵢ + ρᵢ` for all `i` (in particular for every `IsSpDominantWeight n lam`);
negative values of `λᵢ + ρᵢ` are clamped to `0` by `Int.toNat`. -/
noncomputable def spCharPoly (n : ℕ) (lam : Fin n → ℤ) : MvPolynomial (Fin n) ℤ :=
  bialternantQuotient (fun i : Fin n ↦ chebyshevS (lam i + spRho n i).toNat)

theorem spCharPoly_def (n : ℕ) (lam : Fin n → ℤ) : spCharPoly n lam =
    bialternantQuotient (fun i : Fin n ↦ chebyshevS (lam i + spRho n i).toNat) := rfl

/-- `TauCeti.spCharPoly n lam` is a symmetric multivariate polynomial over `ℤ`. -/
theorem isSymmetric_spCharPoly (n : ℕ) (lam : Fin n → ℤ) : (spCharPoly n lam).IsSymmetric :=
  isSymmetric_bialternantQuotient _

/-- The trivial representation (`lam = 0`) has character polynomial `1`. -/
@[simp] theorem spCharPoly_zero (n : ℕ) : spCharPoly n 0 = 1 := by
  rw [spCharPoly_def]
  simpa only [Pi.zero_apply, zero_add] using bialternantQuotient_chebyshevS_spRho n

/-- Rank-`0` character polynomial is `1`. -/
@[simp] theorem spCharPoly_rank_zero (lam : Fin 0 → ℤ) : spCharPoly 0 lam = 1 := by
  rw [show lam = 0 from funext fun i ↦ i.elim0, spCharPoly_zero]
section CommRing
variable {K : Type*} [CommRing K]
/-- The division-free symplectic (`Sp (2n)`) Weyl character evaluated on torus coordinates
`x : Fin n → Kˣ` over any commutative ring `K`. Canonical when `0 ≤ λᵢ + ρᵢ` for all `i`
(in particular for all `IsSpDominantWeight n lam`). -/
noncomputable def spCharacter (n : ℕ) (lam : Fin n → ℤ) (x : Fin n → Kˣ) : K :=
  MvPolynomial.aeval (fun j ↦ (x j : K) + (((x j)⁻¹ : Kˣ) : K)) (spCharPoly n lam)

theorem spCharacter_def (n : ℕ) (lam : Fin n → ℤ) (x : Fin n → Kˣ) : spCharacter n lam x =
    MvPolynomial.aeval (fun j ↦ (x j : K) + (((x j)⁻¹ : Kˣ) : K)) (spCharPoly n lam) := rfl

/-- The trivial representation has character identically `1`. -/
@[simp] theorem spCharacter_zero_weight (n : ℕ) (x : Fin n → Kˣ) : spCharacter n 0 x = 1 := by
  rw [spCharacter_def, spCharPoly_zero, map_one]

/-- In rank `0`, `spCharacter 0 lam x = 1`. -/
@[simp] theorem spCharacter_rank_zero (lam : Fin 0 → ℤ) (x : Fin 0 → Kˣ) :
    spCharacter 0 lam x = 1 := by rw [spCharacter_def, spCharPoly_rank_zero, map_one]

/-- `spCharacter` is invariant under permuting the torus coordinates. -/
theorem spCharacter_comp_perm (n : ℕ) (lam : Fin n → ℤ) (x : Fin n → Kˣ)
    (σ : Equiv.Perm (Fin n)) : spCharacter n lam (x ∘ σ) = spCharacter n lam x := by
  rw [spCharacter_def, spCharacter_def]
  have hsym := congrArg (MvPolynomial.aeval (fun j ↦ (x j : K) + (((x j)⁻¹ : Kˣ) : K)))
    (isSymmetric_spCharPoly n lam σ)
  rw [MvPolynomial.aeval_rename] at hsym; simpa only [Function.comp_def] using hsym

/-- `spCharacter` is invariant under inverting a single torus coordinate `x k ↦ (x k)⁻¹`. -/
theorem spCharacter_inv_coord (n : ℕ) (lam : Fin n → ℤ) (x : Fin n → Kˣ) (k : Fin n) :
    spCharacter n lam (Function.update x k (x k)⁻¹) = spCharacter n lam x := by
  classical rw [spCharacter_def, spCharacter_def]
  rw [show (fun j : Fin n ↦ ((Function.update x k (x k)⁻¹ j : K) +
      (((Function.update x k (x k)⁻¹ j)⁻¹ : Kˣ) : K))) =
    fun j ↦ (x j : K) + (((x j)⁻¹ : Kˣ) : K) from funext fun j ↦ by
      by_cases hjk : j = k
      · subst hjk; simp [add_comm]
      · simp [Function.update_of_ne hjk]]

/-- `spCharacter` is invariant under inverting all torus coordinates `x ↦ x⁻¹`. -/
theorem spCharacter_inv (n : ℕ) (lam : Fin n → ℤ) (x : Fin n → Kˣ) :
    spCharacter n lam (fun j ↦ (x j)⁻¹) = spCharacter n lam x := by
  rw [spCharacter_def, spCharacter_def,
    show (fun j : Fin n ↦ (((x j)⁻¹ : Kˣ) : K) + ((((x j)⁻¹)⁻¹ : Kˣ) : K)) =
      fun j ↦ (x j : K) + (((x j)⁻¹ : Kˣ) : K) from funext fun j ↦ by simp [add_comm]]

/-- Functoriality of `spCharacter` along any ring homomorphism `φ : K →+* L`. -/
theorem map_spCharacter {L : Type*} [CommRing L] (φ : K →+* L) (n : ℕ) (lam : Fin n → ℤ)
    (x : Fin n → Kˣ) :
    φ (spCharacter n lam x) = spCharacter n lam (fun j ↦ Units.map φ.toMonoidHom (x j)) := by
  rw [spCharacter_def, spCharacter_def, MvPolynomial.aeval_def, MvPolynomial.aeval_def,
    MvPolynomial.hom_eval₂]
  refine congrArg₂ (fun f g ↦ MvPolynomial.eval₂ f g (spCharPoly n lam)) (by ext; simp)
    (funext fun j ↦ (map_add φ _ _).trans (congrArg (φ (x j : K) + ·) ?_))
  rw [← map_inv (Units.map φ.toMonoidHom)]; rfl

/-- **Division-free symplectic Weyl character formula** (general nonnegative shift hypothesis):
over any commutative ring `K`, if `0 ≤ λᵢ + ρᵢ` for all `i`, then
`spCharacter n lam x * spWeylDenom n x = spWeylNum n lam x` for every `x : Fin n → Kˣ`. -/
theorem spCharacter_mul_spWeylDenom_of_nonneg {n : ℕ} {lam : Fin n → ℤ}
    (hnn : ∀ i, 0 ≤ lam i + spRho n i) (x : Fin n → Kˣ) :
    spCharacter n lam x * spWeylDenom n x = spWeylNum n lam x := by
  rw [spCharacter_def, spCharPoly_def, spWeylDenom_eq_prod, spWeylNum_def,
    spWeylMatrix_det_eq_mul_bialternant (e := lam + spRho n) hnn x]
  simp only [Pi.add_apply]; ring

/-- **Division-free symplectic Weyl character formula**: over any commutative ring `K`, for any
symplectic dominant weight `lam` and every `x : Fin n → Kˣ`,
`spCharacter n lam x * spWeylDenom n x = spWeylNum n lam x`. -/
theorem spCharacter_mul_spWeylDenom {n : ℕ} {lam : Fin n → ℤ} (hlam : IsSpDominantWeight n lam)
    (x : Fin n → Kˣ) : spCharacter n lam x * spWeylDenom n x = spWeylNum n lam x :=
  spCharacter_mul_spWeylDenom_of_nonneg (fun i ↦ add_nonneg (hlam.2 i) (spRho_pos n i).le) x
end CommRing
section Field
variable {K : Type*} [Field K]
/-- Quotient form of the symplectic Weyl character formula whenever `spWeylDenom n x ≠ 0`. -/
theorem spCharacter_eq_div_of_ne_zero {n : ℕ} {lam : Fin n → ℤ} (hlam : IsSpDominantWeight n lam)
    {x : Fin n → Kˣ} (hden : spWeylDenom n x ≠ 0) :
    spCharacter n lam x = spWeylNum n lam x / spWeylDenom n x :=
  eq_div_of_mul_eq hden (spCharacter_mul_spWeylDenom hlam x)

/-- Quotient form of the symplectic Weyl character formula on the regular locus
`IsSpRegularTorus n x`. -/
theorem spCharacter_eq_div {n : ℕ} {lam : Fin n → ℤ} (hlam : IsSpDominantWeight n lam)
    {x : Fin n → Kˣ} (hx : IsSpRegularTorus n x) :
    spCharacter n lam x = spWeylNum n lam x / spWeylDenom n x :=
  spCharacter_eq_div_of_ne_zero hlam ((spWeylDenom_ne_zero_iff n x).mpr hx)
end Field
end PolynomialCharacter

/-! ## Section 4: Complex Continuity and Limit Evaluation -/

section ComplexLimit
/-- Continuity of the complex symplectic character `spCharacter n lam` along any coordinatewise
converging filter `F` of torus elements `γ : ι → Fin n → ℂˣ`. -/
theorem tendsto_spCharacter {ι : Type*} {n : ℕ} (lam : Fin n → ℤ) {F : Filter ι}
    {γ : ι → Fin n → ℂˣ} {x₀ : Fin n → ℂˣ}
    (hγ : ∀ j, Filter.Tendsto (fun a ↦ (γ a j : ℂ)) F (nhds (x₀ j : ℂ))) :
    Filter.Tendsto (fun a ↦ spCharacter n lam (γ a)) F (nhds (spCharacter n lam x₀)) := by
  have hy : Filter.Tendsto (fun a j ↦ (γ a j : ℂ) + (((γ a j)⁻¹ : ℂˣ) : ℂ)) F
      (nhds (fun j ↦ (x₀ j : ℂ) + (((x₀ j)⁻¹ : ℂˣ) : ℂ))) :=
    tendsto_pi_nhds.mpr fun j ↦ (hγ j).add <| by
      simpa only [Units.val_inv_eq_inv_val] using (hγ j).inv₀ (x₀ j).ne_zero
  simp_rw [spCharacter_def, spCharPoly_def]
  exact ((continuous_eval_bialternantQuotient
    (fun i : Fin n ↦ chebyshevS (lam i + spRho n i).toNat)).tendsto _).comp hy

/-- Limit formula for `spWeylNum / spWeylDenom` along any filter of eventually regular torus
elements converging coordinatewise to `x₀` (including singular hyperplanes such as `x₀ = 1`). -/
theorem tendsto_spWeylNum_div_spWeylDenom {ι : Type*} {n : ℕ} {lam : Fin n → ℤ}
    (hlam : IsSpDominantWeight n lam) {F : Filter ι} {γ : ι → Fin n → ℂˣ} {x₀ : Fin n → ℂˣ}
    (hγ : ∀ j, Filter.Tendsto (fun a ↦ (γ a j : ℂ)) F (nhds (x₀ j : ℂ)))
    (hden : ∀ᶠ a in F, spWeylDenom n (γ a) ≠ 0) :
    Filter.Tendsto (fun a ↦ spWeylNum n lam (γ a) / spWeylDenom n (γ a)) F
      (nhds (spCharacter n lam x₀)) :=
  (tendsto_spCharacter lam hγ).congr'
    (hden.mono fun _ ha ↦ spCharacter_eq_div_of_ne_zero hlam ha)
end ComplexLimit

/-! ## Section 5: Value at the Identity Equals the Symplectic Weyl Dimension -/

section IdentityValue
private theorem pow_add_inv_sub_eq {K : Type*} [Field K] {z : K} (hz : z ≠ 0) {a b : ℕ}
    (hab : b ≤ a) : (z ^ a + (z ^ a)⁻¹) - (z ^ b + (z ^ b)⁻¹) =
      (z ^ a)⁻¹ * ((z ^ (a - b) - 1) * (z ^ (a + b) - 1)) := by
  have hza : z ^ a ≠ 0 := pow_ne_zero a hz; have hzb : z ^ b ≠ 0 := pow_ne_zero b hz
  have hba : (z ^ a)⁻¹ * z ^ (a - b) = (z ^ b)⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul₀ hza, ← mul_left_inj' hzb, ← pow_add,
      Nat.sub_add_cancel hab, mul_assoc, inv_mul_cancel₀ hzb, mul_one]
  have hpa : (z ^ a)⁻¹ * z ^ (a + b) = z ^ b := by
    rw [pow_add, ← mul_assoc, inv_mul_cancel₀ hza, one_mul]
  have h2a : (z ^ a)⁻¹ * (z ^ (a - b) * z ^ (a + b)) = z ^ a := by
    rw [← pow_add, show (a - b) + (a + b) = a + a by omega, pow_add, ← mul_assoc,
      inv_mul_cancel₀ hza, one_mul]
  linear_combination -h2a + hba + hpa

private theorem zpow_sub_inv_eq_geom_sum {z : ℂ} (hz : z ≠ 0) (a : ℕ) :
    z ^ a - (z ^ a)⁻¹ = (z - 1) * ((z ^ a)⁻¹ * ∑ k ∈ range (2 * a), z ^ k) := by
  rw [show (z - 1) * ((z ^ a)⁻¹ * ∑ k ∈ range (2 * a), z ^ k) =
      (z ^ a)⁻¹ * ((∑ k ∈ range (2 * a), z ^ k) * (z - 1)) by ring, geom_sum_mul,
    two_mul, pow_add, mul_sub, mul_one, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero a hz), one_mul]

private theorem zpow_add_inv_sub_eq_geom_sum {z : ℂ} (hz : z ≠ 0) {a b : ℕ} (hab : b ≤ a) :
    (z ^ a + (z ^ a)⁻¹) - (z ^ b + (z ^ b)⁻¹) = (z - 1) ^ 2 *
      ((z ^ a)⁻¹ * (∑ k ∈ range (a - b), z ^ k) * ∑ k ∈ range (a + b), z ^ k) := by
  rw [pow_add_inv_sub_eq hz hab,
    show z ^ (a - b) - 1 = (z - 1) * ∑ k ∈ range (a - b), z ^ k by rw [mul_comm, geom_sum_mul],
    show z ^ (a + b) - 1 = (z - 1) * ∑ k ∈ range (a + b), z ^ k by rw [mul_comm, geom_sum_mul]]
  ring

private theorem tendsto_sum_finset_complex {α ι : Type*} {F : Filter α} (s : Finset ι)
    {f : ι → α → ℂ} {l : ι → ℂ} (h : ∀ i ∈ s, Filter.Tendsto (f i) F (nhds (l i))) :
    Filter.Tendsto (fun a ↦ ∑ i ∈ s, f i a) F (nhds (∑ i ∈ s, l i)) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simpa only [sum_insert hi] using
      (h i (mem_insert_self i s)).add (ih fun j hj ↦ h j (mem_insert_of_mem hj))

private theorem tendsto_prod_finset_complex {α ι : Type*} {F : Filter α} (s : Finset ι)
    {f : ι → α → ℂ} {l : ι → ℂ} (h : ∀ i ∈ s, Filter.Tendsto (f i) F (nhds (l i))) :
    Filter.Tendsto (fun a ↦ ∏ i ∈ s, f i a) F (nhds (∏ i ∈ s, l i)) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simpa only [prod_insert hi] using
      (h i (mem_insert_self i s)).mul (ih fun j hj ↦ h j (mem_insert_of_mem hj))

private theorem tendsto_geom_sum_one {F : Filter ℝ}
    (ht : Filter.Tendsto (fun t : ℝ ↦ (t : ℂ)) F (nhds 1)) (m : ℕ) :
    Filter.Tendsto (fun t : ℝ ↦ ∑ k ∈ range m, (t : ℂ) ^ k) F (nhds (m : ℂ)) := by
  simpa only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] using
    tendsto_sum_finset_complex (range m) fun k _ ↦ ht.pow k

private theorem tendsto_div_of_mul_eq {F : Filter ℝ} {c f g f' g' : ℝ → ℂ} {a b : ℂ}
    (hf : Filter.Tendsto f' F (nhds a)) (hg : Filter.Tendsto g' F (nhds b)) (hb : b ≠ 0)
    (heq : ∀ᶠ t in F, c t ≠ 0 ∧ f t = c t * f' t ∧ g t = c t * g' t) :
    Filter.Tendsto (fun t ↦ f t / g t) F (nhds (a / b)) :=
  (hf.div hg hb).congr' (heq.mono fun t ⟨hc, h1, h2⟩ ↦ by
    change f' t / g' t = f t / g t; rw [h1, h2, mul_div_mul_left _ _ hc])

private theorem tendsto_ratio_sub_inv {F : Filter ℝ}
    (ht : Filter.Tendsto (fun t : ℝ ↦ (t : ℂ)) F (nhds 1))
    (hgt : ∀ᶠ t : ℝ in F, 1 < t) (a : ℕ) {b : ℕ} (hb : 0 < b) :
    Filter.Tendsto (fun t : ℝ ↦
        ((t : ℂ) ^ a - ((t : ℂ) ^ a)⁻¹) / ((t : ℂ) ^ b - ((t : ℂ) ^ b)⁻¹)) F
      (nhds ((a : ℂ) / (b : ℂ))) := by
  have h1 := ((ht.pow a).inv₀ (by norm_num)).mul (tendsto_geom_sum_one ht (2 * a))
  have h2 := ((ht.pow b).inv₀ (by norm_num)).mul (tendsto_geom_sum_one ht (2 * b))
  simp only [one_pow, inv_one, one_mul] at h1 h2
  rw [← mul_div_mul_left (a : ℂ) (b : ℂ) two_ne_zero, ← Nat.cast_ofNat, ← Nat.cast_mul,
    ← Nat.cast_mul]
  refine tendsto_div_of_mul_eq (c := fun t ↦ (t : ℂ) - 1) h1 h2
    (by exact_mod_cast (by omega : 2 * b ≠ 0)) (hgt.mono fun t ht1 ↦ ?_)
  have hz : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  exact ⟨sub_ne_zero.mpr fun h ↦ ht1.ne' (Complex.ofReal_injective (by simpa using h)),
    zpow_sub_inv_eq_geom_sum hz a, zpow_sub_inv_eq_geom_sum hz b⟩

private theorem tendsto_ratio_add_inv_sub {F : Filter ℝ}
    (ht : Filter.Tendsto (fun t : ℝ ↦ (t : ℂ)) F (nhds 1))
    (hgt : ∀ᶠ t : ℝ in F, 1 < t) {a b c d : ℕ} (hab : b < a) (hcd : d < c) :
    Filter.Tendsto (fun t : ℝ ↦
        (((t : ℂ) ^ a + ((t : ℂ) ^ a)⁻¹) - ((t : ℂ) ^ b + ((t : ℂ) ^ b)⁻¹)) /
          (((t : ℂ) ^ c + ((t : ℂ) ^ c)⁻¹) - ((t : ℂ) ^ d + ((t : ℂ) ^ d)⁻¹))) F
      (nhds (((a : ℂ) ^ 2 - (b : ℂ) ^ 2) / ((c : ℂ) ^ 2 - (d : ℂ) ^ 2))) := by
  have h1 := (((ht.pow a).inv₀ (by norm_num)).mul (tendsto_geom_sum_one ht (a - b))).mul
    (tendsto_geom_sum_one ht (a + b))
  have h2 := (((ht.pow c).inv₀ (by norm_num)).mul (tendsto_geom_sum_one ht (c - d))).mul
    (tendsto_geom_sum_one ht (c + d))
  simp only [one_pow, inv_one, one_mul] at h1 h2
  rw [show ((a : ℂ) ^ 2 - (b : ℂ) ^ 2) / ((c : ℂ) ^ 2 - (d : ℂ) ^ 2) =
      (((a - b : ℕ) : ℂ) * ((a + b : ℕ) : ℂ)) / (((c - d : ℕ) : ℂ) * ((c + d : ℕ) : ℂ)) by
    rw [Nat.cast_sub hab.le, Nat.cast_sub hcd.le, Nat.cast_add, Nat.cast_add]; ring]
  refine tendsto_div_of_mul_eq (c := fun t ↦ ((t : ℂ) - 1) ^ 2) h1 h2
    (mul_ne_zero (by exact_mod_cast (by omega : c - d ≠ 0))
      (by exact_mod_cast (by omega : c + d ≠ 0))) (hgt.mono fun t ht1 ↦ ?_)
  have hz : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have h1ne : (t : ℂ) - 1 ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ ht1.ne' (Complex.ofReal_injective (by simpa using h))
  exact ⟨pow_ne_zero 2 h1ne, zpow_add_inv_sub_eq_geom_sum hz hab.le,
    zpow_add_inv_sub_eq_geom_sum hz hcd.le⟩

private theorem spCharacter_one_complex {n : ℕ} {lam : Fin n → ℤ}
    (hlam : IsSpDominantWeight n lam) : spCharacter (K := ℂ) n lam 1 = (spWeylDim n lam : ℂ) := by
  classical
  let F : Filter ℝ := nhdsWithin 1 (Set.Ioi 1)
  have : F.NeBot := nhdsWithin_Ioi_neBot (le_refl (1 : ℝ))
  have ht : Filter.Tendsto (fun t : ℝ ↦ (t : ℂ)) F (nhds 1) := by
    rw [← Complex.ofReal_one]; exact Complex.continuous_ofReal.continuousWithinAt
  have hgt : ∀ᶠ t : ℝ in F, 1 < t := self_mem_nhdsWithin
  let u : ℝ → ℂˣ := fun t ↦
    if ht0 : 0 < t then Units.mk0 (t : ℂ) (Complex.ofReal_ne_zero.mpr ht0.ne') else 1
  let γ : ℝ → Fin n → ℂˣ := fun t j ↦ u t ^ spRho n j
  let r : Fin n → ℕ := fun i ↦ (spRho n i).toNat
  let l : Fin n → ℕ := fun i ↦ (lam i + spRho n i).toNat
  have hr_c : ∀ i, (r i : ℤ) = spRho n i := fun i ↦ Int.toNat_of_nonneg (spRho_pos n i).le
  have hl_c : ∀ i, (l i : ℤ) = lam i + spRho n i :=
    fun i ↦ Int.toNat_of_nonneg (add_nonneg (hlam.2 i) (spRho_pos n i).le)
  have hr_pos : ∀ i, 0 < r i := fun i ↦ by have := spRho_pos n i; have := hr_c i; omega
  have hr_anti : StrictAnti r := fun i j hij ↦ by
    have := strictAnti_spRho n hij; have := hr_c i; have := hr_c j; omega
  have hl_anti : StrictAnti l := fun i j hij ↦ by
    have := hlam.1 hij.le; have := strictAnti_spRho n hij; have := hl_c i; have := hl_c j; omega
  have hu_p : ∀ {t : ℝ}, 1 < t → ∀ m : ℕ, ((u t ^ (m : ℤ) : ℂˣ) : ℂ) = (t : ℂ) ^ m := by
    intro t ht1 m; have ht0 : 0 < t := by linarith
    simp [u, ht0, zpow_natCast]
  have hu_n : ∀ {t : ℝ}, 1 < t → ∀ m : ℕ, (((u t ^ (m : ℤ))⁻¹ : ℂˣ) : ℂ) = ((t : ℂ) ^ m)⁻¹ :=
    fun ht1 m ↦ by rw [Units.val_inv_eq_inv_val, hu_p ht1 m]
  have hγ_lim : ∀ j : Fin n,
      Filter.Tendsto (fun t ↦ (γ t j : ℂ)) F (nhds (((1 : Fin n → ℂˣ) j : ℂ))) := fun j ↦ by
    refine (by simpa only [one_pow, Pi.one_apply, Units.val_one] using ht.pow (r j) :
      Filter.Tendsto (fun t : ℝ ↦ (t : ℂ) ^ r j) F
        (nhds (((1 : Fin n → ℂˣ) j : ℂ)))).congr' (hgt.mono fun t ht1 ↦ ?_)
    change (t : ℂ) ^ r j = ((u t ^ spRho n j : ℂˣ) : ℂ); rw [← hr_c j, hu_p ht1]
  have hden_ne : ∀ᶠ t in F, spWeylDenom n (γ t) ≠ 0 := hgt.mono fun t ht1 ↦ by
    rw [spWeylDenom_eq_prod]
    refine mul_ne_zero (prod_ne_zero_iff.mpr fun j _ ↦ ?_)
      (prod_ne_zero_iff.mpr fun i _ ↦ prod_ne_zero_iff.mpr fun j hj ↦ ?_)
    · change ((u t ^ spRho n j : ℂˣ) : ℂ) - (((u t ^ spRho n j)⁻¹ : ℂˣ) : ℂ) ≠ 0
      rw [← hr_c j, hu_p ht1, hu_n ht1]
      have hlt1 : (1 : ℝ) < t ^ r j := one_lt_pow₀ ht1 (hr_pos j).ne'
      have hpos : (0 : ℝ) < t ^ r j - (t ^ r j)⁻¹ := by linarith [inv_lt_one_of_one_lt₀ hlt1]
      exact_mod_cast hpos.ne'
    · change (((u t ^ spRho n i : ℂˣ) : ℂ) + (((u t ^ spRho n i)⁻¹ : ℂˣ) : ℂ)) -
        (((u t ^ spRho n j : ℂˣ) : ℂ) + (((u t ^ spRho n j)⁻¹ : ℂˣ) : ℂ)) ≠ 0
      rw [← hr_c i, ← hr_c j, hu_p ht1, hu_n ht1, hu_p ht1, hu_n ht1]
      have hlt : r j < r i := hr_anti (mem_Ioi.mp hj)
      have h1 : (1 : ℝ) < t ^ (r i - r j) := one_lt_pow₀ ht1 (by omega)
      have h2 : (1 : ℝ) < t ^ (r i + r j) := one_lt_pow₀ ht1 (by have := hr_pos i; omega)
      exact_mod_cast (show (0 : ℝ) < (t ^ r i + (t ^ r i)⁻¹) - (t ^ r j + (t ^ r j)⁻¹) by
        rw [pow_add_inv_sub_eq (by linarith : t ≠ 0) hlt.le]; positivity).ne'
  have hprod_lim := (tendsto_prod_finset_complex univ fun i _ ↦
    tendsto_ratio_sub_inv ht hgt (l i) (hr_pos i)).mul
    (tendsto_prod_finset_complex univ fun i _ ↦ tendsto_prod_finset_complex (Ioi i) fun j hj ↦
      tendsto_ratio_add_inv_sub ht hgt (hl_anti (mem_Ioi.mp hj)) (hr_anti (mem_Ioi.mp hj)))
  have hlc : ∀ i, (l i : ℂ) = (lam i : ℂ) + (spRho n i : ℂ) := fun i ↦ by exact_mod_cast hl_c i
  have hrc : ∀ i, (r i : ℂ) = (spRho n i : ℂ) := fun i ↦ by exact_mod_cast hr_c i
  rw [show (∏ i : Fin n, (l i : ℂ) / (r i : ℂ)) * ∏ i : Fin n, ∏ j ∈ Ioi i,
      (((l i : ℂ) ^ 2 - (l j : ℂ) ^ 2) / ((r i : ℂ) ^ 2 - (r j : ℂ) ^ 2)) =
      (spWeylDim n lam : ℂ) by
    rw [spWeylDim_eq_prod_div (K := ℂ) hlam, ← prod_mul_distrib]; simp_rw [hlc, hrc]] at hprod_lim
  refine tendsto_nhds_unique (tendsto_spWeylNum_div_spWeylDenom hlam hγ_lim hden_ne)
    (hprod_lim.congr' (hgt.mono fun t ht1 ↦ ?_))
  change _ = spWeylNum n lam (fun j ↦ u t ^ spRho n j) / spWeylDenom n (fun j ↦ u t ^ spRho n j)
  rw [spWeylNum_zpow_spRho, spWeylDenom_eq_prod, spWeylDenom_eq_prod, mul_div_mul_comm,
    ← prod_div_distrib, ← prod_div_distrib]
  congr 1
  · exact prod_congr rfl fun i _ ↦ by
      rw [← hl_c i, ← hr_c i, hu_p ht1, hu_n ht1, hu_p ht1, hu_n ht1]
  · exact prod_congr rfl fun i _ ↦ by
      rw [← prod_div_distrib]; exact prod_congr rfl fun j _ ↦ by
        rw [← hl_c i, ← hl_c j, ← hr_c i, ← hr_c j, hu_p ht1, hu_n ht1, hu_p ht1, hu_n ht1,
          hu_p ht1, hu_n ht1, hu_p ht1, hu_n ht1]

private theorem aeval_two_eq_intCast_eval {K : Type*} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin n) ℤ) : MvPolynomial.aeval (fun _ : Fin n ↦ ((1 : K) + 1)) p =
      ((MvPolynomial.eval (fun _ : Fin n ↦ (2 : ℤ)) p : ℤ) : K) := by
  rw [MvPolynomial.aeval_def]
  have h := MvPolynomial.hom_eval₂ p (RingHom.id ℤ) (Int.castRingHom K) (fun _ ↦ (2 : ℤ))
  rw [show (Int.castRingHom K).comp (RingHom.id ℤ) = algebraMap ℤ K by ext; simp,
    show (fun _ : Fin n ↦ (Int.castRingHom K) 2) = fun _ ↦ ((1 : K) + 1) by
      funext _; simp; norm_num] at h
  exact h.symm

/-- Evaluation of the integral polynomial `spCharPoly n lam` at `(2, …, 2)` equals the symplectic
Weyl dimension `spWeylDim n lam`. -/
theorem spCharPoly_eval_two {n : ℕ} {lam : Fin n → ℤ} (hlam : IsSpDominantWeight n lam) :
    MvPolynomial.eval (fun _ ↦ (2 : ℤ)) (spCharPoly n lam) = (spWeylDim n lam : ℤ) := by
  have hc := spCharacter_one_complex hlam
  rw [spCharacter_def, show (fun j : Fin n ↦ (((1 : Fin n → ℂˣ) j : ℂ) +
      ((((1 : Fin n → ℂˣ) j)⁻¹ : ℂˣ) : ℂ))) = fun _ ↦ ((1 : ℂ) + 1) by funext _; simp,
    aeval_two_eq_intCast_eval] at hc
  exact Int.cast_injective (by simpa only [Int.cast_natCast] using hc)

/-- **Symplectic Weyl dimension specialization**: over EVERY commutative ring `K`, the value of the
polynomial symplectic character `spCharacter n lam` at the identity torus element `1` equals
`(spWeylDim n lam : K)`. -/
theorem spCharacter_one {K : Type*} [CommRing K] {n : ℕ} {lam : Fin n → ℤ}
    (hlam : IsSpDominantWeight n lam) : spCharacter (K := K) n lam 1 = (spWeylDim n lam : K) := by
  rw [spCharacter_def, show (fun j : Fin n ↦ (((1 : Fin n → Kˣ) j : K) +
      ((((1 : Fin n → Kˣ) j)⁻¹ : Kˣ) : K))) = fun _ ↦ ((1 : K) + 1) by funext _; simp,
    aeval_two_eq_intCast_eval, spCharPoly_eval_two hlam, Int.cast_natCast]
end IdentityValue

/-! ## Section 6: Concrete Formulas and Non-Vacuity Witnesses (`n = 0, 1, 2`) -/

section Witnesses
private theorem prod_sub_fin_two_sp {R : Type*} [CommRing R] (a : Fin 2 → R) :
    (∏ i : Fin 2, ∏ j ∈ Ioi i, (a i - a j)) = a 0 - a 1 := by
  rw [Fin.prod_univ_two, show Ioi (0 : Fin 2) = {1} by decide,
    show Ioi (1 : Fin 2) = ∅ by decide]; simp

/-- Rank-`0` symplectic Weyl denominator is `1`. -/
@[simp] theorem spWeylDenom_zero_rank {K : Type*} [CommRing K] (x : Fin 0 → Kˣ) :
    spWeylDenom 0 x = 1 := by rw [spWeylDenom_eq_prod]; simp

/-- Rank-`1` symplectic Weyl denominator is `x₀ - x₀⁻¹`. -/
theorem spWeylDenom_one_rank {K : Type*} [CommRing K] (x : Fin 1 → Kˣ) :
    spWeylDenom 1 x = (x 0 : K) - (((x 0)⁻¹ : Kˣ) : K) := by
  rw [spWeylDenom_eq_prod, Fin.prod_univ_one, Fin.prod_univ_one,
    show Ioi (0 : Fin 1) = ∅ by decide, prod_empty, mul_one]

/-- Rank-`2` (`Sp 4`) symplectic Weyl denominator formula. -/
theorem spWeylDenom_two {K : Type*} [CommRing K] (x : Fin 2 → Kˣ) :
    spWeylDenom 2 x = ((x 0 : K) - (((x 0)⁻¹ : Kˣ) : K)) * ((x 1 : K) - (((x 1)⁻¹ : Kˣ) : K)) *
      (((x 0 : K) + (((x 0)⁻¹ : Kˣ) : K)) - ((x 1 : K) + (((x 1)⁻¹ : Kˣ) : K))) := by
  rw [spWeylDenom_eq_prod, Fin.prod_univ_two,
    prod_sub_fin_two_sp (fun i : Fin 2 ↦ (x i : K) + (((x i)⁻¹ : Kˣ) : K))]

/-- Positive non-vacuity witness for `IsSpRegularTorus` over `ℚ` in rank `2`: `![2, 3]`. -/
theorem isSpRegularTorus_witness_pos :
    IsSpRegularTorus (K := ℚ) 2 ![Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num)] ∧
      spWeylDenom (K := ℚ) 2 ![Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num)] ≠ 0 := by
  have hne : spWeylDenom (K := ℚ) 2 ![Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num)] ≠ 0 :=
    by rw [spWeylDenom_two]; norm_num
  exact ⟨(spWeylDenom_ne_zero_iff 2 _).mp hne, hne⟩

/-- Negative witness for `IsSpRegularTorus` over `ℚ` (`x₀ = 1` fails `x₀ ≠ x₀⁻¹`). -/
theorem not_isSpRegularTorus_witness_one :
    ¬ IsSpRegularTorus (K := ℚ) 2 ![1, Units.mk0 2 (by norm_num)] ∧
      spWeylDenom (K := ℚ) 2 ![1, Units.mk0 2 (by norm_num)] = 0 := by
  have h0 : spWeylDenom (K := ℚ) 2 ![1, Units.mk0 2 (by norm_num)] = 0 := by
    rw [spWeylDenom_two]; norm_num
  exact ⟨fun h ↦ ((spWeylDenom_ne_zero_iff 2 _).mpr h) h0, h0⟩

/-- Negative witness for `IsSpRegularTorus` over `ℚ` (`x₁ = x₀⁻¹` fails `xᵢ + xᵢ⁻¹` injectivity). -/
theorem not_isSpRegularTorus_witness_inv :
    ¬ IsSpRegularTorus (K := ℚ) 2 ![Units.mk0 2 (by norm_num), (Units.mk0 2 (by norm_num))⁻¹] ∧
      spWeylDenom (K := ℚ) 2 ![Units.mk0 2 (by norm_num), (Units.mk0 2 (by norm_num))⁻¹] = 0 := by
  have h0 : spWeylDenom (K := ℚ) 2
      ![Units.mk0 2 (by norm_num), (Units.mk0 2 (by norm_num))⁻¹] = 0 := by
    rw [spWeylDenom_two]; norm_num
  exact ⟨fun h ↦ ((spWeylDenom_ne_zero_iff 2 _).mpr h) h0, h0⟩

private theorem aeval_chebyshevS_succ_eq_sum {K : Type*} [CommRing K] (u : Kˣ) (d : ℕ) :
    Polynomial.aeval ((u : K) + ((u⁻¹ : Kˣ) : K)) (chebyshevS (d + 1)) =
      ∑ k ∈ range (d + 1), ((u ^ ((d : ℤ) - 2 * k) : Kˣ) : K) := by
  have hshift : ∀ (c a b : ℤ) (n : ℕ), c + a = b →
      ∑ k ∈ range n, ((u ^ c : Kˣ) : K) * ((u ^ (a - 2 * k) : Kˣ) : K) =
        ∑ k ∈ range n, ((u ^ (b - 2 * k) : Kˣ) : K) := fun c a b n hab ↦
    sum_congr rfl fun k _ ↦ by
      rw [← Units.val_mul, ← zpow_add, show c + (a - 2 * k) = b - 2 * k by omega]
  induction d using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [show chebyshevS 2 = Polynomial.X from chebyshevS_two, Polynomial.aeval_X,
      sum_range_succ, sum_range_one]; simp
  | more d ih₀ ih₁ =>
    rw [chebyshevS_add_two (d + 1), map_sub, map_mul, Polynomial.aeval_X, ih₁, ih₀,
      add_mul, mul_sum, mul_sum, Nat.cast_add, Nat.cast_one]
    have h1 := hshift 1 (d + 1) ((d + 2 : ℕ) : ℤ) (d + 2) (by push_cast; ring)
    have h2 := hshift (-1) (d + 1) d (d + 2) (by ring)
    simp only [zpow_one, zpow_neg_one] at h1 h2
    rw [h1, h2, sum_range_succ (fun k ↦ ((u ^ ((d : ℤ) - 2 * k) : Kˣ) : K)) (d + 1),
      show (d : ℤ) - 2 * ((d + 1 : ℕ) : ℤ) = ((d + 2 : ℕ) : ℤ) - 2 * ((d + 2 : ℕ) : ℤ) by
        push_cast; ring,
      sum_range_succ (fun k ↦ ((u ^ (((d + 2 : ℕ) : ℤ) - 2 * k) : Kˣ) : K)) (d + 2)]; ring

/-- Explicit rank-`1` (`Sp 2 ≅ SL 2`) character polynomial: `chebyshevS (d + 1)` at `X 0`. -/
theorem spCharPoly_one (d : ℕ) : spCharPoly 1 ![(d : ℤ)] =
    Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ) (chebyshevS (d + 1)) := by
  symm; rw [spCharPoly_def]; refine eq_bialternantQuotient_of_mul_alternant_eq _ ?_
  have halt : alternant (Fin 1) ℤ (fun j ↦ 1 - 1 - (j : ℕ)) = 1 := by
    rw [alternant_staircase_eq_prod_sub, Fin.prod_univ_one,
      show Ioi (0 : Fin 1) = ∅ by decide, prod_empty]
  have hidx : (fun i : Fin 1 ↦ chebyshevS ((![(d : ℤ)] : Fin 1 → ℤ) i + spRho 1 i).toNat) =
      fun _ ↦ chebyshevS (d + 1) := by funext i; fin_cases i; simp [spRho_apply]
  rw [hidx, halt, mul_one, bialternantMatrix_def, Matrix.det_unique]; rfl

/-- Rank-`1` (`Sp 2 ≅ SL 2`) character formula matching `SL₂` symmetric powers:
`spCharacter 1 ![d] ![x] = ∑_{k = 0}^d x^{d - 2k}`. -/
theorem spCharacter_one_rank {K : Type*} [CommRing K] (d : ℕ) (x : Kˣ) :
    spCharacter 1 ![(d : ℤ)] ![x] = ∑ k ∈ range (d + 1), ((x ^ ((d : ℤ) - 2 * k) : Kˣ) : K) := by
  rw [spCharacter_def, spCharPoly_one,
    ← Polynomial.aeval_algHom_apply (MvPolynomial.aeval _) (MvPolynomial.X 0)]
  simp only [MvPolynomial.aeval_X, Matrix.cons_val_zero]; exact aeval_chebyshevS_succ_eq_sum x d

/-- Rank-`1` trivial character (`d = 0`): `spCharacter 1 ![0] ![x] = 1`. -/
theorem spCharacter_one_rank_zero {K : Type*} [CommRing K] (x : Kˣ) :
    spCharacter 1 ![0] ![x] = 1 := by simpa using spCharacter_one_rank (K := K) 0 x

/-- Rank-`1` standard representation (`d = 1`): `spCharacter 1 ![1] ![x] = x + x⁻¹`. -/
theorem spCharacter_one_rank_one {K : Type*} [CommRing K] (x : Kˣ) :
    spCharacter 1 ![1] ![x] = (x : K) + ((x⁻¹ : Kˣ) : K) := by
  have h := spCharacter_one_rank (K := K) 1 x
  rw [sum_range_succ, sum_range_one] at h; simpa using h

private theorem chebyshevS_three : chebyshevS 3 = Polynomial.X ^ 2 - 1 := by
  rw [show (3 : ℕ) = 1 + 2 by rfl, chebyshevS_add_two, chebyshevS_two, chebyshevS_one]; ring

private theorem spCharPoly_two_eq {lam : Fin 2 → ℤ} {p : MvPolynomial (Fin 2) ℤ}
    (hp : p * (MvPolynomial.X 0 - MvPolynomial.X 1) =
      Polynomial.aeval (MvPolynomial.X 0) (chebyshevS (lam 0 + spRho 2 0).toNat) *
        Polynomial.aeval (MvPolynomial.X 1) (chebyshevS (lam 1 + spRho 2 1).toNat) -
      Polynomial.aeval (MvPolynomial.X 1) (chebyshevS (lam 0 + spRho 2 0).toNat) *
        Polynomial.aeval (MvPolynomial.X 0) (chebyshevS (lam 1 + spRho 2 1).toNat)) :
    spCharPoly 2 lam = p := by
  symm; rw [spCharPoly_def]; refine eq_bialternantQuotient_of_mul_alternant_eq _ ?_
  rw [alternant_staircase_eq_prod_sub,
    prod_sub_fin_two_sp (fun i : Fin 2 ↦ (MvPolynomial.X i : MvPolynomial (Fin 2) ℤ)),
    bialternantMatrix_def, Matrix.det_fin_two]
  simpa only [Matrix.of_apply] using hp

private theorem six_mul_spWeylDim_two {lam : Fin 2 → ℤ} (hlam : IsSpDominantWeight 2 lam) :
    6 * (spWeylDim 2 lam : ℤ) =
      (lam 0 + 2) * (lam 1 + 1) * ((lam 0 + 2) ^ 2 - (lam 1 + 1) ^ 2) := by
  have h := spWeylDim_mul_denom hlam
  rw [prod_range_succ, prod_range_one, Fin.prod_univ_two, show Ioi (0 : Fin 2) = {1} by decide,
    show Ioi (1 : Fin 2) = ∅ by decide] at h
  simp only [prod_singleton, prod_empty, mul_one, spRho_apply] at h; norm_num at h; linarith

/-- Character polynomial of the `4`-dimensional standard rep `![1, 0]` of `Sp 4`: `X 0 + X 1`. -/
theorem spCharPoly_two_std : spCharPoly 2 ![1, 0] = MvPolynomial.X 0 + MvPolynomial.X 1 := by
  refine spCharPoly_two_eq ?_
  have h0 : ((![1, 0] : Fin 2 → ℤ) 0 + spRho 2 0).toNat = 3 := by decide
  have h1 : ((![1, 0] : Fin 2 → ℤ) 1 + spRho 2 1).toNat = 1 := by decide
  simp only [h0, h1, chebyshevS_three, chebyshevS_one, map_sub, map_pow, map_one,
    Polynomial.aeval_X]; ring

/-- Character of the standard representation `![1, 0]` of `Sp 4`: `x₀ + x₀⁻¹ + x₁ + x₁⁻¹`. -/
theorem spCharacter_two_std {K : Type*} [CommRing K] (x : Fin 2 → Kˣ) :
    spCharacter 2 ![1, 0] x =
      (x 0 : K) + (((x 0)⁻¹ : Kˣ) : K) + (x 1 : K) + (((x 1)⁻¹ : Kˣ) : K) := by
  rw [spCharacter_def, spCharPoly_two_std, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  ring

/-- The standard weight `![1, 0]` of `Sp 4` has dimension `4`. -/
theorem spWeylDim_two_std : spWeylDim 2 ![1, 0] = 4 := by
  have h := six_mul_spWeylDim_two (lam := ![1, 0])
    ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all, fun i ↦ by fin_cases i <;> decide⟩
  norm_num at h; omega

/-- Non-vacuity witness for `spCharacter_one`:
`spCharacter 2 ![1, 0] 1 = 4 = spWeylDim 2 ![1, 0]`. -/
theorem spCharacter_two_std_one_witness {K : Type*} [CommRing K] :
    spCharacter (K := K) 2 ![1, 0] 1 = 4 ∧
      spCharacter (K := K) 2 ![1, 0] 1 = (spWeylDim 2 ![1, 0] : K) := by
  have h1 : spCharacter (K := K) 2 ![1, 0] 1 = 4 := by rw [spCharacter_two_std]; simp; norm_num
  exact ⟨h1, by rw [h1, spWeylDim_two_std]; norm_num⟩

/-- Character polynomial of the `5`-dimensional rep `![1, 1]` (`⋀²₀ V`) of `Sp 4`. -/
theorem spCharPoly_two_wedge :
    spCharPoly 2 ![1, 1] = MvPolynomial.X 0 * MvPolynomial.X 1 + 1 := by
  refine spCharPoly_two_eq ?_
  have h0 : ((![1, 1] : Fin 2 → ℤ) 0 + spRho 2 0).toNat = 3 := by decide
  have h1 : ((![1, 1] : Fin 2 → ℤ) 1 + spRho 2 1).toNat = 2 := by decide
  simp only [h0, h1, chebyshevS_three, chebyshevS_two, map_sub, map_pow, map_one,
    Polynomial.aeval_X]; ring

/-- Character of the `5`-dimensional representation `![1, 1]` of `Sp 4`. -/
theorem spCharacter_two_wedge {K : Type*} [CommRing K] (x : Fin 2 → Kˣ) :
    spCharacter 2 ![1, 1] x =
      ((x 0 : K) + (((x 0)⁻¹ : Kˣ) : K)) * ((x 1 : K) + (((x 1)⁻¹ : Kˣ) : K)) + 1 := by
  rw [spCharacter_def, spCharPoly_two_wedge, map_add, map_mul, map_one,
    MvPolynomial.aeval_X, MvPolynomial.aeval_X]

/-- The fundamental weight `![1, 1]` of `Sp 4` has dimension `5`. -/
theorem spWeylDim_two_wedge : spWeylDim 2 ![1, 1] = 5 := by
  have h := six_mul_spWeylDim_two (lam := ![1, 1])
    ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all, fun i ↦ by fin_cases i <;> decide⟩
  norm_num at h; omega
end Witnesses
end TauCeti
