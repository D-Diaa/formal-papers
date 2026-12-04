module

public import PaperLib.RepresentationTheory.PadicGroups.IwahoriHecke.DominantCoweight
public import Mathlib.LinearAlgebra.Basis.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Bernstein Coweight Elements, Demazure–Lusztig Operators, and Commutation Relations

This module constructs Joseph Bernstein's commutative coweight subalgebra embedding and proves the
polynomial Bernstein–Lusztig commutation relation over any commutative ring `R`, unit `qHalf : Rˣ`
with `q = (qHalf : R) ^ 2`, and `H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A`:

1. **Bernstein coweight elements and group-algebra homomorphism**: decomposing each coweight as
   `bernsteinDomPos lam - bernsteinDomNeg lam` defines `PadicGroups.bernsteinTheta`, independent of
   the dominant decomposition (`PadicGroups.bernsteinTheta_eq_of_isDominant_sub`), assembling into
   `PadicGroups.bernsteinThetaUnit` and `PadicGroups.bernsteinSubalgHom`.
2. **Simple coroots and fundamental coweights**: `PadicGroups.bernsteinCoroot i hi` satisfies
   `twoRhoEval (bernsteinCoroot i hi) = 2` and governs adjacent coordinate reflections. Fundamental
   coweights `PadicGroups.bernsteinFundamentalCoweight` satisfy the quadratic conjugation identity
   `T_{s_i} Θ_{s_i(ϖ_{i+1})} T_{s_i} = q Θ_{ϖ_{i+1}}`.
3. **Demazure–Lusztig divided-difference operators and Bernstein–Lusztig commutation**:
   `PadicGroups.bernsteinDemazure R i hi` satisfies the exact polynomial division identity against
   `1 - e^{-α_i^∨}`, the twisted Leibniz rule `PadicGroups.bernsteinDemazure_mul`, and the
   commutation relation `PadicGroups.bernsteinLusztig_commutation`.

## Main declarations

* `PadicGroups.bernsteinDomNeg`, `PadicGroups.bernsteinDomPos`, `PadicGroups.bernsteinTheta`,
  `PadicGroups.bernsteinTheta_eq_of_isDominant_sub`, `PadicGroups.bernsteinThetaUnit`,
  `PadicGroups.bernsteinSubalgHom`
* `PadicGroups.bernsteinCoroot`, `PadicGroups.bernsteinFundamentalCoweight`,
  `PadicGroups.bernsteinPermAlgHom`
* `PadicGroups.demazureCoweight`, `PadicGroups.bernsteinDemazure`,
  `PadicGroups.bernsteinDemazure_mul_one_sub_coroot`, `PadicGroups.bernsteinDemazure_mul`,
  `PadicGroups.bernsteinLusztig_commutation`, `PadicGroups.bernsteinTheta_commutation_single`

## References

* G. Lusztig (1989), *Affine Hecke algebras and their graded version*, J. Amer. Math. Soc. 2,
  599–635.
* N. Chriss and V. Ginzburg (1997), *Representation Theory and Complex Geometry*, Birkhäuser,
  Chapter 7.
-/

@[expose] public section

namespace PadicGroups

private lemma isDominantCoweight_iff {n : ℕ} {μ : CoweightLattice n} :
    IsDominantCoweight μ ↔ ∀ i j : Fin n, i ≤ j → μ j ≤ μ i :=
  Iff.rfl

private lemma twoRhoEval_eq {n : ℕ} (μ : CoweightLattice n) :
    twoRhoEval μ = ∑ p ∈ upperPairs n, (μ p.1 - μ p.2) :=
  rfl

private lemma iwahoriPairLength_eq {n : ℕ} (w : ExtendedAffineWeyl n) (a b : Fin n) :
    iwahoriPairLength w a b =
      if w.perm a < w.perm b then
        (w.coweight (w.perm a) - w.coweight (w.perm b)).natAbs
      else
        (w.coweight (w.perm b) - w.coweight (w.perm a) + 1).natAbs :=
  rfl

private lemma iwahoriLength_eq {n : ℕ} (w : ExtendedAffineWeyl n) :
    iwahoriLength w = ∑ p ∈ upperPairs n, iwahoriPairLength w p.1 p.2 :=
  rfl

private lemma coweightElem_coweight {n : ℕ} (μ : CoweightLattice n) :
    (coweightElem μ).coweight = μ :=
  rfl

private lemma coweightElem_perm {n : ℕ} (μ : CoweightLattice n) :
    (coweightElem μ).perm = 1 :=
  rfl

private lemma simpleFiniteRefl_coweight {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    (simpleFiniteRefl i hi).coweight = 0 :=
  rfl

private lemma simpleFiniteRefl_perm {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    (simpleFiniteRefl i hi).perm = Equiv.swap i ⟨i.val + 1, hi⟩ :=
  rfl

/-! ### 1. Bernstein Coweight Elements and Commutative Group-Algebra Embedding -/

section BernsteinTheta

variable {R : Type*} [CommRing R] {n : ℕ} {A : Type*} [Ring A] [Algebra R A]

/-- Canonical dominant negative staircase part of a coweight `lam : CoweightLattice n`. -/
def bernsteinDomNeg {n : ℕ} (lam : CoweightLattice n) : CoweightLattice n :=
  fun i ↦ ((n - 1 - i.val : ℕ) : ℤ) * ((∑ k : Fin n, (lam k).natAbs : ℕ) + 1)

/-- Canonical dominant positive shifted part `lam + bernsteinDomNeg lam` of a coweight `lam`. -/
def bernsteinDomPos {n : ℕ} (lam : CoweightLattice n) : CoweightLattice n :=
  lam + bernsteinDomNeg lam

theorem isDominantCoweight_bernsteinDomNeg {n : ℕ} (lam : CoweightLattice n) :
    IsDominantCoweight (bernsteinDomNeg lam) := by
  rw [isDominantCoweight_iff]
  intro i j hij
  unfold bernsteinDomNeg
  have hijv : i.val ≤ j.val := hij
  have hle : ((n - 1 - j.val : ℕ) : ℤ) ≤ ((n - 1 - i.val : ℕ) : ℤ) := by omega
  exact Int.mul_le_mul_of_nonneg_right hle (by positivity)

theorem isDominantCoweight_bernsteinDomPos {n : ℕ} (lam : CoweightLattice n) :
    IsDominantCoweight (bernsteinDomPos lam) := by
  refine bernsteinIsDominant_of_adjacent fun i hi ↦ ?_
  let j : Fin n := ⟨i.val + 1, hi⟩
  unfold bernsteinDomPos bernsteinDomNeg
  simp only [Pi.add_apply]
  change lam j + ((n - 1 - (i.val + 1) : ℕ) : ℤ) * ((∑ k : Fin n, (lam k).natAbs : ℕ) + 1) ≤
    lam i + ((n - 1 - i.val : ℕ) : ℤ) * ((∑ k : Fin n, (lam k).natAbs : ℕ) + 1)
  have hstep_nat : ((n - 1 - i.val : ℕ) : ℤ) = ((n - 1 - (i.val + 1) : ℕ) : ℤ) + 1 := by omega
  have hij : i ≠ j := fun h ↦ by
    have hv := congrArg Fin.val h
    change i.val = i.val + 1 at hv
    omega
  have hpair : (lam i).natAbs + (lam j).natAbs ≤ ∑ k : Fin n, (lam k).natAbs := by
    have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun k : Fin n ↦ (lam k).natAbs) (fun _ _ _ ↦ Nat.zero_le _)
    rwa [Finset.sum_pair hij] at hsum2
  have hdiff : lam j - lam i ≤ ((∑ k : Fin n, (lam k).natAbs : ℕ) : ℤ) + 1 := by omega
  rw [hstep_nat, add_one_mul]
  linarith

@[simp]
theorem bernsteinDomPos_sub_bernsteinDomNeg {n : ℕ} (lam : CoweightLattice n) :
    bernsteinDomPos lam - bernsteinDomNeg lam = lam :=
  add_sub_cancel_right lam (bernsteinDomNeg lam)

/-- Bernstein's normalized coweight element `Θ_lam ∈ A`, defined for any `lam ∈ X_*(T_n)` as
`q^{-⟨ρ, lam⟩} T_{(μ, 1)} T_{(ν, 1)}⁻¹` for dominant `μ, ν` with `lam = μ - ν`. -/
noncomputable def bernsteinTheta (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A)
    (lam : CoweightLattice n) : A :=
  algebraMap R A ((qHalf ^ (-twoRhoEval lam) : Rˣ) : R) *
    (dominantCoweightUnit qHalf H (bernsteinDomPos lam)
      (isDominantCoweight_bernsteinDomPos lam) : A) *
    (↑(dominantCoweightUnit qHalf H (bernsteinDomNeg lam)
      (isDominantCoweight_bernsteinDomNeg lam))⁻¹ : A)

/-- Independence of `bernsteinTheta` from the choice of dominant decomposition `lam = μ - ν`. -/
theorem bernsteinTheta_eq_of_isDominant_sub (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A)
    {lam μ ν : CoweightLattice n} (hμ : IsDominantCoweight μ) (hν : IsDominantCoweight ν)
    (hsub : lam = μ - ν) :
    bernsteinTheta qHalf H lam =
      algebraMap R A ((qHalf ^ (-twoRhoEval lam) : Rˣ) : R) *
        H.basis (coweightElem μ) *
        (↑(dominantCoweightUnit qHalf H ν hν)⁻¹ : A) := by
  let p₀ := bernsteinDomPos lam
  let m₀ := bernsteinDomNeg lam
  have hp₀ : IsDominantCoweight p₀ := isDominantCoweight_bernsteinDomPos lam
  have hm₀ : IsDominantCoweight m₀ := isDominantCoweight_bernsteinDomNeg lam
  have hadd : p₀ + ν = μ + m₀ := by
    dsimp [p₀, m₀, bernsteinDomPos]
    rw [hsub]
    abel
  let uν : Aˣ := dominantCoweightUnit qHalf H ν hν
  let um₀ : Aˣ := dominantCoweightUnit qHalf H m₀ hm₀
  have hcross : H.basis (coweightElem p₀) * (uν : A) = (um₀ : A) * H.basis (coweightElem μ) := by
    simp only [uν, um₀, dominantCoweightUnit_val]
    rw [← bernsteinDominantBasis_mul_add qHalf H hp₀ hν, hadd, add_comm μ m₀,
      bernsteinDominantBasis_mul_add qHalf H hm₀ hμ]
  have hquot :
      H.basis (coweightElem p₀) * (↑um₀⁻¹ : A) =
        H.basis (coweightElem μ) * (↑uν⁻¹ : A) := by
    have hcomm_m₀ :
        H.basis (coweightElem p₀) * (um₀ : A) = (um₀ : A) * H.basis (coweightElem p₀) :=
      bernsteinDominantBasis_comm qHalf H hp₀ hm₀
    have h1 :
        (um₀ : A) * (H.basis (coweightElem p₀) * (↑um₀⁻¹ : A)) * (uν : A) =
          (um₀ : A) * H.basis (coweightElem μ) := by
      calc
        (um₀ : A) * (H.basis (coweightElem p₀) * (↑um₀⁻¹ : A)) * (uν : A)
          = ((um₀ : A) * H.basis (coweightElem p₀)) * (↑um₀⁻¹ : A) * (uν : A) := by
            simp [mul_assoc]
        _ = (H.basis (coweightElem p₀) * ((um₀ : A) * (↑um₀⁻¹ : A))) * (uν : A) := by
            rw [← hcomm_m₀]
            simp [mul_assoc]
        _ = H.basis (coweightElem p₀) * (uν : A) := by rw [Units.mul_inv, mul_one]
        _ = (um₀ : A) * H.basis (coweightElem μ) := hcross
    have h2 :
        H.basis (coweightElem p₀) * (↑um₀⁻¹ : A) * (uν : A) = H.basis (coweightElem μ) := by
      calc
        H.basis (coweightElem p₀) * (↑um₀⁻¹ : A) * (uν : A)
          = (↑um₀⁻¹ : A) *
              ((um₀ : A) * (H.basis (coweightElem p₀) * (↑um₀⁻¹ : A)) * (uν : A)) := by
            simp [← mul_assoc]
        _ = (↑um₀⁻¹ : A) * ((um₀ : A) * H.basis (coweightElem μ)) := by rw [h1]
        _ = H.basis (coweightElem μ) := by simp [← mul_assoc]
    calc
      H.basis (coweightElem p₀) * (↑um₀⁻¹ : A)
        = (H.basis (coweightElem p₀) * (↑um₀⁻¹ : A) * (uν : A)) * (↑uν⁻¹ : A) := by
          simp [mul_assoc]
      _ = H.basis (coweightElem μ) * (↑uν⁻¹ : A) := by rw [h2]
  unfold bernsteinTheta
  rw [dominantCoweightUnit_val]
  calc
    algebraMap R A ((qHalf ^ (-twoRhoEval lam) : Rˣ) : R) * H.basis (coweightElem p₀) *
        (↑um₀⁻¹ : A)
      = algebraMap R A ((qHalf ^ (-twoRhoEval lam) : Rˣ) : R) *
          (H.basis (coweightElem p₀) * (↑um₀⁻¹ : A)) := by rw [mul_assoc]
    _ = algebraMap R A ((qHalf ^ (-twoRhoEval lam) : Rˣ) : R) *
          (H.basis (coweightElem μ) * (↑uν⁻¹ : A)) := by rw [hquot]
    _ = algebraMap R A ((qHalf ^ (-twoRhoEval lam) : Rˣ) : R) *
          H.basis (coweightElem μ) * (↑uν⁻¹ : A) := by rw [← mul_assoc]

/-- Evaluation of `bernsteinTheta` on a dominant coweight `μ`: `Θ_μ = q^{-⟨ρ, μ⟩} T_{(μ, 1)}`. -/
theorem bernsteinTheta_of_isDominant (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A)
    {μ : CoweightLattice n} (hμ : IsDominantCoweight μ) :
    bernsteinTheta qHalf H μ =
      algebraMap R A ((qHalf ^ (-twoRhoEval μ) : Rˣ) : R) * H.basis (coweightElem μ) := by
  rw [bernsteinTheta_eq_of_isDominant_sub qHalf H hμ (isDominantCoweight_zero n) (sub_zero μ).symm]
  simp

/-- Inverse normalization formula `T_{(μ, 1)} = q^{⟨ρ, μ⟩} Θ_μ` for dominant coweights `μ`. -/
theorem bernsteinBasis_coweightElem_of_isDominant (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A)
    {μ : CoweightLattice n} (hμ : IsDominantCoweight μ) :
    H.basis (coweightElem μ) =
      algebraMap R A ((qHalf ^ (twoRhoEval μ) : Rˣ) : R) * bernsteinTheta qHalf H μ := by
  rw [bernsteinTheta_of_isDominant qHalf H hμ, ← mul_assoc, ← map_mul]
  have hmul :
      ((qHalf ^ (twoRhoEval μ) : Rˣ) : R) * ((qHalf ^ (-twoRhoEval μ) : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
  rw [hmul, map_one, one_mul]

@[simp]
theorem bernsteinTheta_zero (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A) :
    bernsteinTheta qHalf H 0 = 1 := by
  rw [bernsteinTheta_of_isDominant qHalf H (isDominantCoweight_zero n)]
  simp [H.basis_one]

/-- Multiplicativity `Θ_{lam + μ} = Θ_lam * Θ_μ` across the entire coweight lattice `X_*(T_n)`. -/
theorem bernsteinTheta_add (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A)
    (lam μ : CoweightLattice n) :
    bernsteinTheta qHalf H (lam + μ) =
      bernsteinTheta qHalf H lam * bernsteinTheta qHalf H μ := by
  let p₁ := bernsteinDomPos lam
  let m₁ := bernsteinDomNeg lam
  let p₂ := bernsteinDomPos μ
  let m₂ := bernsteinDomNeg μ
  have hp₁ : IsDominantCoweight p₁ := isDominantCoweight_bernsteinDomPos lam
  have hm₁ : IsDominantCoweight m₁ := isDominantCoweight_bernsteinDomNeg lam
  have hp₂ : IsDominantCoweight p₂ := isDominantCoweight_bernsteinDomPos μ
  have hm₂ : IsDominantCoweight m₂ := isDominantCoweight_bernsteinDomNeg μ
  have hsub : lam + μ = (p₁ + p₂) - (m₁ + m₂) := by
    have h₁ : p₁ - m₁ = lam := bernsteinDomPos_sub_bernsteinDomNeg lam
    have h₂ : p₂ - m₂ = μ := bernsteinDomPos_sub_bernsteinDomNeg μ
    rw [← h₁, ← h₂]
    abel
  rw [bernsteinTheta_eq_of_isDominant_sub qHalf H (bernsteinIsDominant_add hp₁ hp₂)
      (bernsteinIsDominant_add hm₁ hm₂) hsub]
  rw [bernsteinTheta_eq_of_isDominant_sub qHalf H hp₁ hm₁
      (bernsteinDomPos_sub_bernsteinDomNeg lam).symm]
  rw [bernsteinTheta_eq_of_isDominant_sub qHalf H hp₂ hm₂
      (bernsteinDomPos_sub_bernsteinDomNeg μ).symm]
  have hscalar :
      algebraMap R A ((qHalf ^ (-twoRhoEval (lam + μ)) : Rˣ) : R) =
        algebraMap R A ((qHalf ^ (-twoRhoEval lam) : Rˣ) : R) *
          algebraMap R A ((qHalf ^ (-twoRhoEval μ) : Rˣ) : R) := by
    rw [← map_mul, ← Units.val_mul, ← zpow_add, twoRhoEval_add]
    have hneg : -(twoRhoEval lam + twoRhoEval μ) = -twoRhoEval lam + -twoRhoEval μ := by ring
    rw [hneg]
  rw [hscalar, bernsteinDominantBasis_mul_add qHalf H hp₁ hp₂,
    dominantCoweightUnit_add qHalf H hm₁ hm₂, mul_inv_rev]
  let c₁ : A := algebraMap R A ((qHalf ^ (-twoRhoEval lam) : Rˣ) : R)
  let c₂ : A := algebraMap R A ((qHalf ^ (-twoRhoEval μ) : Rˣ) : R)
  let up₁ : A := H.basis (coweightElem p₁)
  let up₂ : A := H.basis (coweightElem p₂)
  let um₁ : Aˣ := dominantCoweightUnit qHalf H m₁ hm₁
  let um₂ : Aˣ := dominantCoweightUnit qHalf H m₂ hm₂
  have hcomm_m₁_p₂ : (↑um₁⁻¹ : A) * up₂ = up₂ * (↑um₁⁻¹ : A) := by
    have hc : up₂ * (um₁ : A) = (um₁ : A) * up₂ :=
      bernsteinDominantBasis_comm qHalf H hp₂ hm₁
    calc
      (↑um₁⁻¹ : A) * up₂ = (↑um₁⁻¹ : A) * (up₂ * (um₁ : A)) * (↑um₁⁻¹ : A) := by simp [mul_assoc]
      _ = (↑um₁⁻¹ : A) * ((um₁ : A) * up₂) * (↑um₁⁻¹ : A) := by rw [hc]
      _ = up₂ * (↑um₁⁻¹ : A) := by simp [← mul_assoc]
  have hcomm_m₂_m₁ : (↑um₂⁻¹ : A) * (↑um₁⁻¹ : A) = (↑um₁⁻¹ : A) * (↑um₂⁻¹ : A) := by
    have hc : um₁ * um₂ = um₂ * um₁ := by
      ext
      exact bernsteinDominantBasis_comm qHalf H hm₁ hm₂
    calc
      (↑um₂⁻¹ : A) * (↑um₁⁻¹ : A) = (↑((um₁ * um₂)⁻¹) : A) := by rw [mul_inv_rev, Units.val_mul]
      _ = (↑((um₂ * um₁)⁻¹) : A) := by rw [hc]
      _ = (↑um₁⁻¹ : A) * (↑um₂⁻¹ : A) := by rw [mul_inv_rev, Units.val_mul]
  have hc₂_comm : ∀ x : A, x * c₂ = c₂ * x :=
    fun x ↦ (Algebra.commutes ((qHalf ^ (-twoRhoEval μ) : Rˣ) : R) x).symm
  change c₁ * c₂ * (up₁ * up₂) * ((↑um₂⁻¹ : A) * (↑um₁⁻¹ : A)) =
    c₁ * up₁ * (↑um₁⁻¹ : A) * (c₂ * up₂ * (↑um₂⁻¹ : A))
  calc
    c₁ * c₂ * (up₁ * up₂) * ((↑um₂⁻¹ : A) * (↑um₁⁻¹ : A))
      = c₁ * (c₂ * up₁) * (up₂ * (↑um₁⁻¹ : A)) * (↑um₂⁻¹ : A) := by
        rw [hcomm_m₂_m₁]
        simp [mul_assoc]
    _ = c₁ * (up₁ * c₂) * ((↑um₁⁻¹ : A) * up₂) * (↑um₂⁻¹ : A) := by
        rw [← hc₂_comm up₁, hcomm_m₁_p₂]
    _ = c₁ * up₁ * (c₂ * (↑um₁⁻¹ : A)) * up₂ * (↑um₂⁻¹ : A) := by simp [mul_assoc]
    _ = c₁ * up₁ * ((↑um₁⁻¹ : A) * c₂) * up₂ * (↑um₂⁻¹ : A) := by rw [← hc₂_comm (↑um₁⁻¹ : A)]
    _ = c₁ * up₁ * (↑um₁⁻¹ : A) * (c₂ * up₂ * (↑um₂⁻¹ : A)) := by simp [mul_assoc]

/-- Bernstein coweight elements commute pairwise in `A`. -/
theorem bernsteinTheta_mul_comm (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A)
    (lam μ : CoweightLattice n) :
    bernsteinTheta qHalf H lam * bernsteinTheta qHalf H μ =
      bernsteinTheta qHalf H μ * bernsteinTheta qHalf H lam := by
  rw [← bernsteinTheta_add, add_comm lam μ, bernsteinTheta_add]

@[simp]
theorem bernsteinTheta_mul_neg (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A)
    (lam : CoweightLattice n) :
    bernsteinTheta qHalf H lam * bernsteinTheta qHalf H (-lam) = 1 := by
  rw [← bernsteinTheta_add, add_neg_cancel, bernsteinTheta_zero]

@[simp]
theorem bernsteinTheta_neg_mul (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A)
    (lam : CoweightLattice n) :
    bernsteinTheta qHalf H (-lam) * bernsteinTheta qHalf H lam = 1 := by
  rw [← bernsteinTheta_add, neg_add_cancel, bernsteinTheta_zero]

/-- Group homomorphism `Multiplicative (CoweightLattice n) →* Aˣ` sending `ofAdd lam` to `Θ_lam`. -/
noncomputable def bernsteinThetaUnit (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A) :
    Multiplicative (CoweightLattice n) →* Aˣ where
  toFun x :=
    { val := bernsteinTheta qHalf H (Multiplicative.toAdd x)
      inv := bernsteinTheta qHalf H (-Multiplicative.toAdd x)
      val_inv := bernsteinTheta_mul_neg qHalf H (Multiplicative.toAdd x)
      inv_val := bernsteinTheta_neg_mul qHalf H (Multiplicative.toAdd x) }
  map_one' := by
    ext
    exact bernsteinTheta_zero qHalf H
  map_mul' x y := by
    ext
    exact bernsteinTheta_add qHalf H (Multiplicative.toAdd x) (Multiplicative.toAdd y)

@[simp]
theorem bernsteinThetaUnit_val (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A)
    (lam : CoweightLattice n) :
    (bernsteinThetaUnit qHalf H (Multiplicative.ofAdd lam) : A) = bernsteinTheta qHalf H lam :=
  rfl

@[simp]
theorem bernsteinThetaUnit_inv_val (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A)
    (lam : CoweightLattice n) :
    (↑(bernsteinThetaUnit qHalf H (Multiplicative.ofAdd lam))⁻¹ : A) =
      bernsteinTheta qHalf H (-lam) :=
  rfl

/-- Canonical `R`-algebra homomorphism `R[X_*(T_n)] →ₐ[R] A` sending `e^lam ↦ Θ_lam`. -/
noncomputable def bernsteinSubalgHom (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A) :
    MonoidAlgebra R (Multiplicative (CoweightLattice n)) →ₐ[R] A :=
  MonoidAlgebra.lift R A (Multiplicative (CoweightLattice n))
    ((Units.coeHom A).comp (bernsteinThetaUnit qHalf H))

@[simp]
theorem bernsteinSubalgHom_single (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A)
    (lam : CoweightLattice n) (r : R) :
    bernsteinSubalgHom qHalf H (MonoidAlgebra.single (Multiplicative.ofAdd lam) r) =
      algebraMap R A r * bernsteinTheta qHalf H lam := by
  unfold bernsteinSubalgHom
  rw [MonoidAlgebra.lift_single, Algebra.smul_def]
  rfl

theorem bernsteinSubalgHom_mul_comm (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A)
    (f g : MonoidAlgebra R (Multiplicative (CoweightLattice n))) :
    bernsteinSubalgHom qHalf H f * bernsteinSubalgHom qHalf H g =
      bernsteinSubalgHom qHalf H g * bernsteinSubalgHom qHalf H f := by
  rw [← map_mul, mul_comm f g, map_mul]

end BernsteinTheta

/-! ### 2. Simple Coroots, Fundamental Coweights, and Base Commutation Identities -/

/-- The `i`-th simple coroot `α_i^∨ = e_i - e_{i+1}` in `CoweightLattice n` for `i + 1 < n`. -/
def bernsteinCoroot {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) : CoweightLattice n :=
  Pi.single i (1 : ℤ) - Pi.single ⟨i.val + 1, hi⟩ (1 : ℤ)

@[simp]
theorem coroot_apply_self {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    bernsteinCoroot i hi i = 1 := by
  unfold bernsteinCoroot
  have hne : i ≠ ⟨i.val + 1, hi⟩ := fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  simp [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne]

@[simp]
theorem coroot_apply_succ {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    bernsteinCoroot i hi ⟨i.val + 1, hi⟩ = -1 := by
  unfold bernsteinCoroot
  have hne : (⟨i.val + 1, hi⟩ : Fin n) ≠ i := fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  simp [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne]

theorem coroot_apply_of_ne {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) {k : Fin n}
    (hki : k ≠ i) (hkj : k ≠ ⟨i.val + 1, hi⟩) :
    bernsteinCoroot i hi k = 0 := by
  unfold bernsteinCoroot
  simp [Pi.sub_apply, Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]

/-- Simple reflection action `s_i(lam) = lam - (lam_i - lam_{i+1}) • α_i^∨`. -/
theorem coroot_coweightPermAct_swap {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    (lam : CoweightLattice n) :
    coweightPermAct (Equiv.swap i ⟨i.val + 1, hi⟩) lam =
      lam - (lam i - lam ⟨i.val + 1, hi⟩) • bernsteinCoroot i hi := by
  let j : Fin n := ⟨i.val + 1, hi⟩
  funext k
  rw [coweightPermAct_apply, Equiv.swap_inv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hki : k = i
  · subst hki
    rw [Equiv.swap_apply_left, coroot_apply_self]
    ring
  · by_cases hkj : k = j
    · subst hkj
      rw [Equiv.swap_apply_right, coroot_apply_succ]
      ring
    · rw [Equiv.swap_apply_of_ne_of_ne hki hkj, coroot_apply_of_ne i hi hki hkj]
      ring

/-- Pairing of any simple coroot `α_i^∨` with `2ρ` equals `2`. -/
@[simp]
theorem coroot_twoRhoEval {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    twoRhoEval (bernsteinCoroot i hi) = 2 := by
  let j : Fin n := ⟨i.val + 1, hi⟩
  let s : Equiv.Perm (Fin n) := Equiv.swap i j
  let α : CoweightLattice n := bernsteinCoroot i hi
  have hai : α i = 1 := coroot_apply_self i hi
  have haj : α j = -1 := coroot_apply_succ i hi
  have hij : (i, j) ∈ upperPairs n := by
    rw [mem_upperPairs_iff, Fin.lt_def]
    exact Nat.lt_succ_self i.val
  have hsα : ∀ x : Fin n, α (s x) = -α x := by
    intro x
    have hact := congrFun (coroot_coweightPermAct_swap i hi α) x
    rw [coweightPermAct_apply, Equiv.swap_inv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hact
    change α (s x) = α x - (α i - α j) * α x at hact
    rw [hact, hai, haj]
    ring
  rw [twoRhoEval_eq, ← Finset.add_sum_erase _ _ hij]
  dsimp only
  have hhead : α i - α j = 2 := by omega
  have htail : ∑ p ∈ (upperPairs n).erase (i, j), (α p.1 - α p.2) = 0 := by
    have hre := bernsteinSumUpperPairs_erase_adj i hi (fun p : Fin n × Fin n ↦ α p.1 - α p.2)
    have hneg :
        ∑ p ∈ (upperPairs n).erase (i, j), (α (s p.1) - α (s p.2)) =
          -∑ p ∈ (upperPairs n).erase (i, j), (α p.1 - α p.2) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [hsα p.1, hsα p.2]
      ring
    change ∑ p ∈ (upperPairs n).erase (i, j), (α (s p.1) - α (s p.2)) =
      ∑ p ∈ (upperPairs n).erase (i, j), (α p.1 - α p.2) at hre
    omega
  rw [hhead, htail, add_zero]

/-- Fundamental coweight `ϖ_k = (1, ..., 1, 0, ..., 0)` with `k` leading ones in `X_*(T_n)`. -/
def bernsteinFundamentalCoweight (n k : ℕ) : CoweightLattice n :=
  fun m ↦ if m.val < k then 1 else 0

theorem isDominantCoweight_bernsteinFundamentalCoweight (n k : ℕ) :
    IsDominantCoweight (bernsteinFundamentalCoweight n k) := by
  rw [isDominantCoweight_iff]
  intro i j hij
  have hijv : i.val ≤ j.val := hij
  unfold bernsteinFundamentalCoweight
  split_ifs with hj hi
  · exact le_rfl
  · omega
  · omega
  · exact le_rfl

@[simp]
theorem bernsteinFundamentalCoweight_zero (n : ℕ) :
    bernsteinFundamentalCoweight n 0 = 0 := by
  funext m
  simp [bernsteinFundamentalCoweight]

theorem bernsteinFundamentalCoweight_sub_swap {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    let ϖ := bernsteinFundamentalCoweight n (i.val + 1)
    ϖ - coweightPermAct (Equiv.swap i ⟨i.val + 1, hi⟩) ϖ = bernsteinCoroot i hi := by
  intro ϖ
  rw [coroot_coweightPermAct_swap i hi ϖ]
  have h1 : ϖ i = 1 := by
    dsimp [ϖ, bernsteinFundamentalCoweight]
    have hlt : i.val < i.val + 1 := Nat.lt_succ_self i.val
    simp [hlt]
  have h2 : ϖ ⟨i.val + 1, hi⟩ = 0 := by
    dsimp [ϖ, bernsteinFundamentalCoweight]
    simp
  rw [h1, h2]
  simp

section CommutationBase

variable {R : Type*} [CommRing R] {n : ℕ} {A : Type*} [Ring A] [Algebra R A]

private def flatStepStaircase {n : ℕ} (i : Fin n) (lam : CoweightLattice n) : CoweightLattice n :=
  fun k ↦
    (if k.val ≤ i.val then ((n - 1 - k.val : ℕ) : ℤ) else ((n - k.val : ℕ) : ℤ)) *
      ((∑ m : Fin n, (lam m).natAbs : ℕ) + 1)

/-- Whenever `lam_i = lam_{i+1}`, `T_{s_i}` commutes with `Θ_lam`. -/
theorem bernsteinTheta_comm_simpleFiniteRefl_of_eq (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A)
    {lam : CoweightLattice n} (i : Fin n) (hi : i.val + 1 < n)
    (heq : lam i = lam ⟨i.val + 1, hi⟩) :
    H.basis (simpleFiniteRefl i hi) * bernsteinTheta qHalf H lam =
      bernsteinTheta qHalf H lam * H.basis (simpleFiniteRefl i hi) := by
  let j : Fin n := ⟨i.val + 1, hi⟩
  let ν : CoweightLattice n := flatStepStaircase i lam
  let μ : CoweightLattice n := lam + ν
  let M : ℤ := ((∑ m : Fin n, (lam m).natAbs : ℕ) : ℤ) + 1
  have hM_pos : 0 ≤ M := by positivity
  have hν_step : ∀ (a : Fin n) (ha : a.val + 1 < n),
      ν a - ν ⟨a.val + 1, ha⟩ = if a = i then 0 else M := by
    intro a ha
    dsimp [ν, flatStepStaircase, M]
    by_cases hai : a = i
    · subst hai
      have h1 : a.val ≤ a.val := le_rfl
      have h2 : ¬ a.val + 1 ≤ a.val := by omega
      have h3 : ((n - 1 - a.val : ℕ) : ℤ) = ((n - (a.val + 1) : ℕ) : ℤ) := by omega
      simp only [h1, h2, ↓reduceIte, h3, sub_self]
    · have haiv : a.val ≠ i.val := fun h ↦ hai (Fin.ext h)
      by_cases hle : a.val ≤ i.val
      · have hle2 : a.val + 1 ≤ i.val := by omega
        have hstep : ((n - 1 - a.val : ℕ) : ℤ) = ((n - 1 - (a.val + 1) : ℕ) : ℤ) + 1 := by omega
        simp only [hle, hle2, hai, ↓reduceIte]
        rw [hstep]
        ring
      · have hle2 : ¬ a.val + 1 ≤ i.val := by omega
        have hstep : ((n - a.val : ℕ) : ℤ) = ((n - (a.val + 1) : ℕ) : ℤ) + 1 := by omega
        simp only [hle, hle2, hai, ↓reduceIte]
        rw [hstep]
        ring
  have hν_dom : IsDominantCoweight ν := by
    refine bernsteinIsDominant_of_adjacent fun a ha ↦ ?_
    have hst := hν_step a ha
    by_cases hai : a = i
    · subst hai
      simp only [↓reduceIte] at hst
      omega
    · simp only [hai, ↓reduceIte] at hst
      linarith
  have hμ_dom : IsDominantCoweight μ := by
    refine bernsteinIsDominant_of_adjacent fun a ha ↦ ?_
    have hst := hν_step a ha
    dsimp [μ]
    by_cases hai : a = i
    · subst hai
      simp only [↓reduceIte] at hst
      have hj_eq : (⟨a.val + 1, ha⟩ : Fin n) = ⟨a.val + 1, hi⟩ := rfl
      rw [hj_eq] at hst ⊢
      omega
    · simp only [hai, ↓reduceIte] at hst
      have hane : a ≠ ⟨a.val + 1, ha⟩ := fun h ↦ by
        have hv := congrArg Fin.val h
        dsimp at hv
        omega
      have hpair : (lam a).natAbs + (lam ⟨a.val + 1, ha⟩).natAbs ≤
          ∑ m : Fin n, (lam m).natAbs := by
        have hsub : ({a, ⟨a.val + 1, ha⟩} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (f := fun m : Fin n ↦ (lam m).natAbs) (fun _ _ _ ↦ Nat.zero_le _)
        rwa [Finset.sum_pair hane] at hs
      have hdiff : lam ⟨a.val + 1, ha⟩ - lam a ≤ M := by
        dsimp [M]
        omega
      linarith
  have hν_eq : ν i = ν j := by
    have hst := hν_step i hi
    simp only [↓reduceIte] at hst
    dsimp [j]
    omega
  have hμ_eq : μ i = μ j := by
    dsimp [μ]
    rw [heq, hν_eq]
  have hsub : lam = μ - ν := (add_sub_cancel_right lam ν).symm
  rw [bernsteinTheta_eq_of_isDominant_sub qHalf H hμ_dom hν_dom hsub]
  let T : A := H.basis (simpleFiniteRefl i hi)
  let c : A := algebraMap R A ((qHalf ^ (-twoRhoEval lam) : Rˣ) : R)
  let uν : Aˣ := dominantCoweightUnit qHalf H ν hν_dom
  have hc_comm : T * c = c * T := (Algebra.commutes _ T).symm
  have hμ_comm : T * H.basis (coweightElem μ) = H.basis (coweightElem μ) * T :=
    bernsteinDominantBasis_comm_simpleFiniteRefl_of_eq qHalf H hμ_dom i hi hμ_eq
  have hν_comm : T * (uν : A) = (uν : A) * T :=
    bernsteinDominantBasis_comm_simpleFiniteRefl_of_eq qHalf H hν_dom i hi hν_eq
  have hν_inv_comm : T * (↑uν⁻¹ : A) = (↑uν⁻¹ : A) * T := by
    calc
      T * (↑uν⁻¹ : A) = (↑uν⁻¹ : A) * ((uν : A) * T) * (↑uν⁻¹ : A) := by simp [← mul_assoc]
      _ = (↑uν⁻¹ : A) * (T * (uν : A)) * (↑uν⁻¹ : A) := by rw [← hν_comm]
      _ = (↑uν⁻¹ : A) * T := by simp [mul_assoc]
  change T * (c * H.basis (coweightElem μ) * (↑uν⁻¹ : A)) =
    (c * H.basis (coweightElem μ) * (↑uν⁻¹ : A)) * T
  calc
    T * (c * H.basis (coweightElem μ) * (↑uν⁻¹ : A))
      = (T * c) * H.basis (coweightElem μ) * (↑uν⁻¹ : A) := by simp [mul_assoc]
    _ = c * (T * H.basis (coweightElem μ)) * (↑uν⁻¹ : A) := by
        rw [hc_comm]
        simp [mul_assoc]
    _ = c * H.basis (coweightElem μ) * (T * (↑uν⁻¹ : A)) := by
        rw [hμ_comm]
        simp [mul_assoc]
    _ = (c * H.basis (coweightElem μ) * (↑uν⁻¹ : A)) * T := by
        rw [hν_inv_comm]
        simp [mul_assoc]

/-- Quadratic conjugation formula `T_{s_i} Θ_{s_i(ϖ_{i+1})} T_{s_i} = q Θ_{ϖ_{i+1}}` on fundamental
coweights. -/
theorem bernsteinTheta_conj_simpleFiniteRefl_fundamental (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A)
    (i : Fin n) (hi : i.val + 1 < n) :
    let ϖ := bernsteinFundamentalCoweight n (i.val + 1)
    let s := Equiv.swap i ⟨i.val + 1, hi⟩
    H.basis (simpleFiniteRefl i hi) * bernsteinTheta qHalf H (coweightPermAct s ϖ) *
        H.basis (simpleFiniteRefl i hi) =
      algebraMap R A ((qHalf : R) ^ 2) * bernsteinTheta qHalf H ϖ := by
  intro ϖ s
  let j : Fin n := ⟨i.val + 1, hi⟩
  let u : ExtendedAffineWeyl n := simpleFiniteRefl i hi * coweightElem ϖ
  let μ₂ : CoweightLattice n := coweightPermAct s ϖ + ϖ
  have hϖ_dom : IsDominantCoweight ϖ :=
    isDominantCoweight_bernsteinFundamentalCoweight n (i.val + 1)
  have hμ₂_val : ∀ k : Fin n,
      μ₂ k = if k.val < i.val then 2 else if k.val ≤ i.val + 1 then 1 else 0 := by
    intro k
    change coweightPermAct (Equiv.swap i j) ϖ k + ϖ k =
      if k.val < i.val then 2 else if k.val ≤ i.val + 1 then 1 else 0
    rw [coweightPermAct_apply, Equiv.swap_inv]
    dsimp [ϖ, bernsteinFundamentalCoweight]
    by_cases hki : k = i
    · subst hki
      rw [Equiv.swap_apply_left]
      have h1 : ¬ k.val < k.val := Nat.lt_irrefl _
      have h2 : k.val ≤ k.val + 1 := Nat.le_succ _
      have h3 : ¬ (j.val < k.val + 1) := by
        dsimp [j]
        omega
      have h4 : k.val < k.val + 1 := Nat.lt_succ_self _
      simp only [h1, h2, h3, h4, ↓reduceIte]
      ring
    · by_cases hkj : k = j
      · subst hkj
        rw [Equiv.swap_apply_right]
        dsimp [j]
        have h1 : ¬ (i.val + 1 < i.val) := by omega
        have h2 : i.val + 1 ≤ i.val + 1 := le_rfl
        have h3 : i.val < i.val + 1 := Nat.lt_succ_self _
        have h4 : ¬ (i.val + 1 < i.val + 1) := Nat.lt_irrefl _
        simp only [h1, h2, h3, h4, ↓reduceIte]
        ring
      · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
        have hkiv : k.val ≠ i.val := fun h ↦ hki (Fin.ext h)
        have hkjv : k.val ≠ i.val + 1 := fun h ↦ hkj (Fin.ext h)
        by_cases hlt : k.val < i.val
        · have hlt2 : k.val < i.val + 1 := by omega
          simp only [hlt, hlt2, ↓reduceIte]
          ring
        · have hnot1 : ¬ k.val ≤ i.val + 1 := by omega
          have hnot2 : ¬ k.val < i.val + 1 := by omega
          simp only [hlt, hnot1, hnot2, ↓reduceIte]
          ring
  have hμ₂_dom : IsDominantCoweight μ₂ := by
    refine bernsteinIsDominant_of_adjacent fun a ha ↦ ?_
    rw [hμ₂_val a, hμ₂_val ⟨a.val + 1, ha⟩]
    dsimp
    split_ifs with h1 h2 h3 h4
    all_goals omega
  have hμ₂_eq : (-μ₂) i = (-μ₂) j := by
    simp only [Pi.neg_apply, hμ₂_val]
    dsimp [j]
    have h2 : i.val ≤ i.val + 1 := Nat.le_succ _
    have h3 : ¬ i.val + 1 < i.val := by omega
    simp [h2, h3]
  have hu_sq : u * u = coweightElem μ₂ := by
    apply ExtendedAffineWeyl.ext
    · funext k
      simp [u, simpleFiniteRefl_coweight, simpleFiniteRefl_perm, coweightElem_coweight,
        coweightElem_perm, μ₂, s]
    · simp [u, simpleFiniteRefl_perm, coweightElem_perm]
  have hsu_eq : simpleFiniteRefl i hi * u = coweightElem ϖ := by
    dsimp [u]
    rw [← mul_assoc, simpleFiniteRefl_mul_self, one_mul]
  have hij : (i, j) ∈ upperPairs n := by
    rw [mem_upperPairs_iff, Fin.lt_def]
    exact Nat.lt_succ_self i.val
  have hlen_ϖ_u : iwahoriLength (coweightElem ϖ) = 1 + iwahoriLength u := by
    rw [iwahoriLength_eq (coweightElem ϖ), iwahoriLength_eq u,
      ← Finset.add_sum_erase _ _ hij,
      ← Finset.add_sum_erase (upperPairs n) (fun p ↦ iwahoriPairLength u p.1 p.2) hij]
    have hhead_ϖ : iwahoriPairLength (coweightElem ϖ) i j = 1 := by
      rw [iwahoriPairLength_eq, coweightElem_perm, coweightElem_coweight]
      have hlt : i < j := mem_upperPairs_iff.mp hij
      have h1 : ϖ i = 1 := by
        dsimp [ϖ, bernsteinFundamentalCoweight]
        simp [Nat.lt_succ_self i.val]
      have h2 : ϖ j = 0 := by
        dsimp [ϖ, j, bernsteinFundamentalCoweight]
        simp
      simp [hlt, h1, h2]
    have hhead_u : iwahoriPairLength u i j = 0 := by
      rw [iwahoriPairLength_eq]
      have hup_i : u.perm i = j := by
        simp [u, simpleFiniteRefl_perm, coweightElem_perm, j, Equiv.swap_apply_left]
      have hup_j : u.perm j = i := by
        simp [u, simpleFiniteRefl_perm, coweightElem_perm, j, Equiv.swap_apply_right]
      have hnot : ¬ j < i := by
        rw [Fin.lt_def]
        dsimp [j]
        omega
      have hcw_i : u.coweight i = ϖ j := by
        simp [u, simpleFiniteRefl_coweight, simpleFiniteRefl_perm, coweightElem_coweight, j,
          Equiv.swap_inv, Equiv.swap_apply_left]
      have hcw_j : u.coweight j = ϖ i := by
        simp [u, simpleFiniteRefl_coweight, simpleFiniteRefl_perm, coweightElem_coweight, j,
          Equiv.swap_inv, Equiv.swap_apply_right]
      have h1 : ϖ i = 1 := by
        dsimp [ϖ, bernsteinFundamentalCoweight]
        simp [Nat.lt_succ_self i.val]
      have h2 : ϖ j = 0 := by
        dsimp [ϖ, j, bernsteinFundamentalCoweight]
        simp
      rw [hup_i, hup_j]
      simp [hnot, hcw_i, hcw_j, h1, h2]
    have htail_eq :
        ∑ p ∈ (upperPairs n).erase (i, j), iwahoriPairLength (coweightElem ϖ) p.1 p.2 =
          ∑ p ∈ (upperPairs n).erase (i, j), iwahoriPairLength u p.1 p.2 := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hne : p ≠ (i, j) := (Finset.mem_erase.mp hp).1
      have hpup : p ∈ upperPairs n := (Finset.mem_erase.mp hp).2
      have hp_lt : p.1 < p.2 := mem_upperPairs_iff.mp hpup
      have hs_lt : s p.1 < s p.2 := bernsteinSwapAdj_lt_of_ne i hi hpup hne
      rw [iwahoriPairLength_eq, iwahoriPairLength_eq, coweightElem_perm, coweightElem_coweight]
      have hup1 : u.perm p.1 = s p.1 := by simp [u, simpleFiniteRefl_perm, coweightElem_perm, s]
      have hup2 : u.perm p.2 = s p.2 := by simp [u, simpleFiniteRefl_perm, coweightElem_perm, s]
      have huc1 : u.coweight (s p.1) = ϖ p.1 := by
        simp [u, simpleFiniteRefl_coweight, simpleFiniteRefl_perm, coweightElem_coweight, s,
          Equiv.swap_inv, Equiv.swap_apply_self]
      have huc2 : u.coweight (s p.2) = ϖ p.2 := by
        simp [u, simpleFiniteRefl_coweight, simpleFiniteRefl_perm, coweightElem_coweight, s,
          Equiv.swap_inv, Equiv.swap_apply_self]
      rw [hup1, hup2]
      simp [hp_lt, hs_lt, huc1, huc2]
    rw [hhead_ϖ, hhead_u, htail_eq, zero_add]
  have hrho_μ₂ : twoRhoEval μ₂ = 2 * twoRhoEval ϖ - 2 := by
    have hsub := bernsteinFundamentalCoweight_sub_swap i hi
    have hsϖ : coweightPermAct s ϖ = ϖ - bernsteinCoroot i hi := by
      dsimp [ϖ, s, j] at hsub ⊢
      calc
        coweightPermAct (Equiv.swap i ⟨i.val + 1, hi⟩) ϖ
          = ϖ - (ϖ - coweightPermAct (Equiv.swap i ⟨i.val + 1, hi⟩) ϖ) := by abel
        _ = ϖ - bernsteinCoroot i hi := by rw [hsub]
    dsimp [μ₂]
    rw [twoRhoEval_add, hsϖ, bernsteinTwoRhoEval_sub, coroot_twoRhoEval]
    ring
  have hlen_uu : iwahoriLength (u * u) = iwahoriLength u + iwahoriLength u := by
    have hcast : (iwahoriLength (u * u) : ℤ) = (iwahoriLength u + iwahoriLength u : ℕ) := by
      rw [hu_sq, bernsteinIwahoriLength_coweight_of_isDominant hμ₂_dom, hrho_μ₂]
      have hlen_ϖ_z := bernsteinIwahoriLength_coweight_of_isDominant hϖ_dom
      omega
    exact Int.ofNat.inj hcast
  let T : A := H.basis (simpleFiniteRefl i hi)
  have hmul1 : H.basis (coweightElem ϖ) = T * H.basis u := by
    have hl : iwahoriLength (simpleFiniteRefl i hi * u) =
        iwahoriLength (simpleFiniteRefl i hi) + iwahoriLength u := by
      rw [hsu_eq, bernsteinIwahoriLength_simpleFiniteRefl, hlen_ϖ_u]
    rw [← hsu_eq, ← H.mul_of_length_add _ _ hl]
  have hmul2 : H.basis u * H.basis u = H.basis (coweightElem μ₂) := by
    rw [H.mul_of_length_add u u hlen_uu, hu_sq]
  have hbu_eq : H.basis (coweightElem ϖ) * H.basis u = T * H.basis (coweightElem μ₂) := by
    rw [hmul1, mul_assoc, hmul2]
  let r : ℤ := twoRhoEval ϖ
  let cr : A := algebraMap R A ((qHalf ^ r : Rˣ) : R)
  let crInv : A := algebraMap R A ((qHalf ^ (-r) : Rˣ) : R)
  let c2 : A := algebraMap R A ((qHalf ^ (2 * r - 2) : Rˣ) : R)
  have hcr_inv : crInv * cr = 1 := by
    dsimp [cr, crInv]
    rw [← map_mul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, map_one]
  have hBϖ : H.basis (coweightElem ϖ) = cr * bernsteinTheta qHalf H ϖ :=
    bernsteinBasis_coweightElem_of_isDominant qHalf H hϖ_dom
  have hBμ₂ : H.basis (coweightElem μ₂) = c2 * bernsteinTheta qHalf H μ₂ := by
    rw [bernsteinBasis_coweightElem_of_isDominant qHalf H hμ₂_dom, hrho_μ₂]
  have hu_sol :
      H.basis u = crInv * bernsteinTheta qHalf H (-ϖ) * T * c2 * bernsteinTheta qHalf H μ₂ := by
    have hleft_inv : (crInv * bernsteinTheta qHalf H (-ϖ)) * H.basis (coweightElem ϖ) = 1 := by
      rw [hBϖ]
      have hcomm_cr : bernsteinTheta qHalf H (-ϖ) * cr = cr * bernsteinTheta qHalf H (-ϖ) :=
        (Algebra.commutes _ _).symm
      calc
        (crInv * bernsteinTheta qHalf H (-ϖ)) * (cr * bernsteinTheta qHalf H ϖ)
          = crInv * (bernsteinTheta qHalf H (-ϖ) * cr) * bernsteinTheta qHalf H ϖ := by
            simp [mul_assoc]
        _ = (crInv * cr) * (bernsteinTheta qHalf H (-ϖ) * bernsteinTheta qHalf H ϖ) := by
            rw [hcomm_cr]
            simp [mul_assoc]
        _ = 1 := by rw [hcr_inv, bernsteinTheta_neg_mul, mul_one]
    calc
      H.basis u
        = ((crInv * bernsteinTheta qHalf H (-ϖ)) * H.basis (coweightElem ϖ)) * H.basis u := by
          rw [hleft_inv, one_mul]
      _ = (crInv * bernsteinTheta qHalf H (-ϖ)) * (H.basis (coweightElem ϖ) * H.basis u) := by
          rw [mul_assoc]
      _ = (crInv * bernsteinTheta qHalf H (-ϖ)) * (T * (c2 * bernsteinTheta qHalf H μ₂)) := by
          rw [hbu_eq, hBμ₂]
      _ = crInv * bernsteinTheta qHalf H (-ϖ) * T * c2 * bernsteinTheta qHalf H μ₂ := by
          simp [mul_assoc]
  have hθ_decomp :
      bernsteinTheta qHalf H (-ϖ) =
        bernsteinTheta qHalf H (coweightPermAct s ϖ) * bernsteinTheta qHalf H (-μ₂) := by
    rw [← bernsteinTheta_add]
    congr 1
    dsimp [μ₂]
    abel
  have hcomm_neg_μ₂ :
      bernsteinTheta qHalf H (-μ₂) * T = T * bernsteinTheta qHalf H (-μ₂) :=
    (bernsteinTheta_comm_simpleFiniteRefl_of_eq qHalf H i hi hμ₂_eq).symm
  have hcore :
      bernsteinTheta qHalf H (-ϖ) * T * bernsteinTheta qHalf H μ₂ =
        bernsteinTheta qHalf H (coweightPermAct s ϖ) * T := by
    rw [hθ_decomp]
    calc
      bernsteinTheta qHalf H (coweightPermAct s ϖ) * bernsteinTheta qHalf H (-μ₂) * T *
          bernsteinTheta qHalf H μ₂
        = bernsteinTheta qHalf H (coweightPermAct s ϖ) * (bernsteinTheta qHalf H (-μ₂) * T) *
            bernsteinTheta qHalf H μ₂ := by simp [mul_assoc]
      _ = bernsteinTheta qHalf H (coweightPermAct s ϖ) * T *
            (bernsteinTheta qHalf H (-μ₂) * bernsteinTheta qHalf H μ₂) := by
          rw [hcomm_neg_μ₂]
          simp [mul_assoc]
      _ = bernsteinTheta qHalf H (coweightPermAct s ϖ) * T := by
          rw [bernsteinTheta_neg_mul, mul_one]
  have hmain_scaled :
      (crInv * c2) * (T * bernsteinTheta qHalf H (coweightPermAct s ϖ) * T) =
        cr * bernsteinTheta qHalf H ϖ := by
    have hc1 : ∀ x : A, x * crInv = crInv * x := fun x ↦ (Algebra.commutes _ x).symm
    have hc2 : ∀ x : A, x * c2 = c2 * x := fun x ↦ (Algebra.commutes _ x).symm
    calc
      (crInv * c2) * (T * bernsteinTheta qHalf H (coweightPermAct s ϖ) * T)
        = (crInv * c2) *
            (T * (bernsteinTheta qHalf H (-ϖ) * T * bernsteinTheta qHalf H μ₂)) := by
          rw [hcore]
          simp only [mul_assoc]
      _ = T * (crInv * bernsteinTheta qHalf H (-ϖ) * T * c2 * bernsteinTheta qHalf H μ₂) := by
          calc
            (crInv * c2) * (T * (bernsteinTheta qHalf H (-ϖ) * T * bernsteinTheta qHalf H μ₂))
              = crInv * (c2 * (T * bernsteinTheta qHalf H (-ϖ) * T)) *
                  bernsteinTheta qHalf H μ₂ := by simp [mul_assoc]
            _ = crInv * ((T * bernsteinTheta qHalf H (-ϖ) * T) * c2) *
                  bernsteinTheta qHalf H μ₂ := by rw [← hc2 (T * bernsteinTheta qHalf H (-ϖ) * T)]
            _ = (crInv * T) * bernsteinTheta qHalf H (-ϖ) * T * c2 *
                  bernsteinTheta qHalf H μ₂ := by simp [mul_assoc]
            _ = (T * crInv) * bernsteinTheta qHalf H (-ϖ) * T * c2 *
                  bernsteinTheta qHalf H μ₂ := by rw [hc1 T]
            _ = T * (crInv * bernsteinTheta qHalf H (-ϖ) * T * c2 *
                  bernsteinTheta qHalf H μ₂) := by simp [mul_assoc]
      _ = T * H.basis u := by rw [← hu_sol]
      _ = H.basis (coweightElem ϖ) := hmul1.symm
      _ = cr * bernsteinTheta qHalf H ϖ := hBϖ
  let cScaleInv : A := algebraMap R A ((qHalf ^ (2 - r) : Rˣ) : R)
  have hcancel_l : cScaleInv * (crInv * c2) = 1 := by
    dsimp [cScaleInv, crInv, c2]
    rw [← map_mul, ← map_mul, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
    have hexp : (2 - r) + (-r + (2 * r - 2)) = 0 := by ring
    rw [hexp, zpow_zero, Units.val_one, map_one]
  have hcancel_r : cScaleInv * cr = algebraMap R A ((qHalf : R) ^ 2) := by
    dsimp [cScaleInv, cr]
    rw [← map_mul, ← Units.val_mul, ← zpow_add]
    have hexp : (2 - r) + r = (2 : ℤ) := by ring
    rw [hexp]
    rfl
  calc
    T * bernsteinTheta qHalf H (coweightPermAct s ϖ) * T
      = (cScaleInv * (crInv * c2)) * (T * bernsteinTheta qHalf H (coweightPermAct s ϖ) * T) := by
        rw [hcancel_l, one_mul]
    _ = cScaleInv * ((crInv * c2) * (T * bernsteinTheta qHalf H (coweightPermAct s ϖ) * T)) := by
        rw [mul_assoc]
    _ = (cScaleInv * cr) * bernsteinTheta qHalf H ϖ := by
        rw [hmain_scaled, mul_assoc]
    _ = algebraMap R A ((qHalf : R) ^ 2) * bernsteinTheta qHalf H ϖ := by
        rw [hcancel_r]

/-- Commutation relation `T_{s_i} Θ_{s_i(ϖ_{i+1})} = Θ_{ϖ_{i+1}} T_{s_i} - (q - 1) Θ_{ϖ_{i+1}}`. -/
theorem bernsteinTheta_mul_simpleFiniteRefl_perm_fundamental (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A)
    (i : Fin n) (hi : i.val + 1 < n) :
    let ϖ := bernsteinFundamentalCoweight n (i.val + 1)
    let s := Equiv.swap i ⟨i.val + 1, hi⟩
    H.basis (simpleFiniteRefl i hi) * bernsteinTheta qHalf H (coweightPermAct s ϖ) =
      bernsteinTheta qHalf H ϖ * H.basis (simpleFiniteRefl i hi) -
        algebraMap R A ((qHalf : R) ^ 2 - 1) * bernsteinTheta qHalf H ϖ := by
  intro ϖ s
  let T : A := H.basis (simpleFiniteRefl i hi)
  let c : A := algebraMap R A ((qHalf : R) ^ 2)
  let qInv : A := algebraMap R A (↑(qHalf ^ (-2 : ℤ)) : R)
  have hconj := bernsteinTheta_conj_simpleFiniteRefl_fundamental qHalf H i hi
  have hsq := bernsteinSimpleFiniteRefl_sq_eq qHalf H i hi
  rw [map_sub, map_one] at hsq ⊢
  change T * bernsteinTheta qHalf H (coweightPermAct s ϖ) * T =
    c * bernsteinTheta qHalf H ϖ at hconj
  change T * T = (c - 1) * T + c at hsq
  have hq_inv : c * qInv = 1 := by
    dsimp [c, qInv]
    rw [← map_mul]
    have hm : ((qHalf : R) ^ 2) * (↑(qHalf ^ (-2 : ℤ)) : R) = 1 := by
      change (↑(qHalf ^ (2 : ℤ)) : R) * (↑(qHalf ^ (-2 : ℤ)) : R) = 1
      rw [← Units.val_mul, ← zpow_add]
      simp
    rw [hm, map_one]
  have hT_inv : T * (qInv * (T - (c - 1))) = 1 := by
    have hc1 : T * qInv = qInv * T := (Algebra.commutes _ T).symm
    have hc2 : T * c = c * T := (Algebra.commutes _ T).symm
    have hc3 : T * (c - 1) = (c - 1) * T := by
      rw [mul_sub, sub_mul, mul_one, one_mul, hc2]
    have hinv_q : qInv * c = 1 := by
      dsimp [c, qInv]
      rw [← map_mul, mul_comm, map_mul]
      exact hq_inv
    calc
      T * (qInv * (T - (c - 1))) = (T * qInv) * (T - (c - 1)) := by rw [mul_assoc]
      _ = qInv * (T * T - T * (c - 1)) := by rw [hc1, mul_assoc, mul_sub]
      _ = qInv * (((c - 1) * T + c) - (c - 1) * T) := by rw [hsq, hc3]
      _ = qInv * c := by
          congr 1
          abel
      _ = 1 := hinv_q
  have hcomm_qInv : bernsteinTheta qHalf H ϖ * qInv = qInv * bernsteinTheta qHalf H ϖ :=
    (Algebra.commutes _ _).symm
  have hcomm_c : bernsteinTheta qHalf H ϖ * c = c * bernsteinTheta qHalf H ϖ :=
    (Algebra.commutes _ _).symm
  calc
    T * bernsteinTheta qHalf H (coweightPermAct s ϖ)
      = T * bernsteinTheta qHalf H (coweightPermAct s ϖ) * (T * (qInv * (T - (c - 1)))) := by
        rw [hT_inv, mul_one]
    _ = (T * bernsteinTheta qHalf H (coweightPermAct s ϖ) * T) * (qInv * (T - (c - 1))) := by
        simp only [mul_assoc]
    _ = c * (bernsteinTheta qHalf H ϖ * qInv) * (T - (c - 1)) := by
        rw [hconj]
        simp [mul_assoc]
    _ = (c * qInv) * bernsteinTheta qHalf H ϖ * (T - (c - 1)) := by
        rw [hcomm_qInv]
        simp [mul_assoc]
    _ = bernsteinTheta qHalf H ϖ * T - bernsteinTheta qHalf H ϖ * (c - 1) := by
        rw [hq_inv, one_mul, mul_sub]
    _ = bernsteinTheta qHalf H ϖ * T - (c - 1) * bernsteinTheta qHalf H ϖ := by
        rw [mul_sub, sub_mul, mul_one, one_mul, hcomm_c]

/-- Commutation relation `T_{s_i} Θ_{ϖ_{i+1}} = Θ_{s_i(ϖ_{i+1})} T_{s_i} + (q - 1) Θ_{ϖ_{i+1}}`. -/
theorem bernsteinTheta_mul_simpleFiniteRefl_fundamental (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A)
    (i : Fin n) (hi : i.val + 1 < n) :
    let ϖ := bernsteinFundamentalCoweight n (i.val + 1)
    let s := Equiv.swap i ⟨i.val + 1, hi⟩
    H.basis (simpleFiniteRefl i hi) * bernsteinTheta qHalf H ϖ =
      bernsteinTheta qHalf H (coweightPermAct s ϖ) * H.basis (simpleFiniteRefl i hi) +
        algebraMap R A ((qHalf : R) ^ 2 - 1) * bernsteinTheta qHalf H ϖ := by
  intro ϖ s
  let T : A := H.basis (simpleFiniteRefl i hi)
  let c : A := algebraMap R A ((qHalf : R) ^ 2)
  let qInv : A := algebraMap R A (↑(qHalf ^ (-2 : ℤ)) : R)
  have hconj := bernsteinTheta_conj_simpleFiniteRefl_fundamental qHalf H i hi
  have hsq := bernsteinSimpleFiniteRefl_sq_eq qHalf H i hi
  change T * bernsteinTheta qHalf H (coweightPermAct s ϖ) * T =
    c * bernsteinTheta qHalf H ϖ at hconj
  have hq_inv : qInv * c = 1 := by
    dsimp [c, qInv]
    rw [← map_mul]
    have hm : (↑(qHalf ^ (-2 : ℤ)) : R) * ((qHalf : R) ^ 2) = 1 := by
      change (↑(qHalf ^ (-2 : ℤ)) : R) * (↑(qHalf ^ (2 : ℤ)) : R) = 1
      rw [← Units.val_mul, ← zpow_add]
      simp
    rw [hm, map_one]
  have hc_T : T * c = c * T := (Algebra.commutes _ T).symm
  let c1 : A := algebraMap R A ((qHalf : R) ^ 2 - 1)
  have hc_c1 : c1 * c = c * c1 := Algebra.commutes _ c
  have hscaled :
      c * (T * bernsteinTheta qHalf H ϖ) =
        c * (bernsteinTheta qHalf H (coweightPermAct s ϖ) * T +
          c1 * bernsteinTheta qHalf H ϖ) := by
    calc
      c * (T * bernsteinTheta qHalf H ϖ)
        = (T * c) * bernsteinTheta qHalf H ϖ := by rw [hc_T, mul_assoc]
      _ = T * (c * bernsteinTheta qHalf H ϖ) := by rw [mul_assoc]
      _ = (T * T) * bernsteinTheta qHalf H (coweightPermAct s ϖ) * T := by
          rw [← hconj]
          simp [mul_assoc]
      _ = (c1 * T + c) * bernsteinTheta qHalf H (coweightPermAct s ϖ) * T := by
          rw [hsq]
      _ = c1 * (T * bernsteinTheta qHalf H (coweightPermAct s ϖ) * T) +
            c * (bernsteinTheta qHalf H (coweightPermAct s ϖ) * T) := by
          rw [add_mul, add_mul]
          simp [mul_assoc]
      _ = (c1 * c) * bernsteinTheta qHalf H ϖ +
            c * (bernsteinTheta qHalf H (coweightPermAct s ϖ) * T) := by
          rw [hconj, mul_assoc]
      _ = c * (bernsteinTheta qHalf H (coweightPermAct s ϖ) * T +
            c1 * bernsteinTheta qHalf H ϖ) := by
          rw [hc_c1, mul_assoc, mul_add, add_comm]
  calc
    T * bernsteinTheta qHalf H ϖ
      = (qInv * c) * (T * bernsteinTheta qHalf H ϖ) := by rw [hq_inv, one_mul]
    _ = qInv * (c * (T * bernsteinTheta qHalf H ϖ)) := by rw [mul_assoc]
    _ = (qInv * c) * (bernsteinTheta qHalf H (coweightPermAct s ϖ) * T +
          c1 * bernsteinTheta qHalf H ϖ) := by
        rw [hscaled, ← mul_assoc]
    _ = bernsteinTheta qHalf H (coweightPermAct s ϖ) * T + c1 * bernsteinTheta qHalf H ϖ := by
        rw [hq_inv, one_mul]

end CommutationBase

/-! ### 3. Demazure–Lusztig Divided-Difference Operators and Bernstein–Lusztig Commutation -/

/-- Multiplicative monoid endomorphism of `Multiplicative (CoweightLattice n)` induced by `σ`. -/
def bernsteinPermMulHom {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Multiplicative (CoweightLattice n) →* Multiplicative (CoweightLattice n) where
  toFun x := Multiplicative.ofAdd (coweightPermAct σ (Multiplicative.toAdd x))
  map_one' := by simp
  map_mul' x y := by
    change Multiplicative.ofAdd
        (coweightPermAct σ (Multiplicative.toAdd x + Multiplicative.toAdd y)) =
      Multiplicative.ofAdd (coweightPermAct σ (Multiplicative.toAdd x) +
        coweightPermAct σ (Multiplicative.toAdd y))
    rw [coweightPermAct_add]

/-- Weyl permutation `R`-algebra endomorphism on
`MonoidAlgebra R (Multiplicative (CoweightLattice n))`. -/
noncomputable def bernsteinPermAlgHom (R : Type*) [CommRing R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    MonoidAlgebra R (Multiplicative (CoweightLattice n)) →ₐ[R]
      MonoidAlgebra R (Multiplicative (CoweightLattice n)) :=
  MonoidAlgebra.mapDomainAlgHom R R (bernsteinPermMulHom σ)

@[simp]
theorem bernsteinPermAlgHom_single (R : Type*) [CommRing R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (lam : CoweightLattice n) (r : R) :
    bernsteinPermAlgHom R σ (MonoidAlgebra.single (Multiplicative.ofAdd lam) r) =
      MonoidAlgebra.single (Multiplicative.ofAdd (coweightPermAct σ lam)) r := by
  unfold bernsteinPermAlgHom
  rw [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]
  rfl

@[simp]
theorem bernsteinPermAlgHom_one (R : Type*) [CommRing R] {n : ℕ}
    (f : MonoidAlgebra R (Multiplicative (CoweightLattice n))) :
    bernsteinPermAlgHom R (1 : Equiv.Perm (Fin n)) f = f := by
  have heq : bernsteinPermAlgHom R (1 : Equiv.Perm (Fin n)) = AlgHom.id R _ := by
    apply AlgHom.toLinearMap_injective
    refine (MonoidAlgebra.basis (Multiplicative (CoweightLattice n)) R).ext fun x ↦ ?_
    change bernsteinPermAlgHom R 1
        (MonoidAlgebra.single (Multiplicative.ofAdd (Multiplicative.toAdd x)) 1) =
      MonoidAlgebra.single x 1
    rw [bernsteinPermAlgHom_single, coweightPermAct_one, ofAdd_toAdd]
  rw [heq]
  rfl

/-- Explicit polynomial divided-difference image of `e^lam` along the simple coroot `α_i^∨`. -/
noncomputable def demazureCoweight (R : Type*) [CommRing R] {n : ℕ}
    (i : Fin n) (hi : i.val + 1 < n) (lam : CoweightLattice n) :
    MonoidAlgebra R (Multiplicative (CoweightLattice n)) :=
  let α := bernsteinCoroot i hi
  let k := lam i - lam ⟨i.val + 1, hi⟩
  if 0 ≤ k then
    ∑ t ∈ Finset.range k.natAbs,
      MonoidAlgebra.single (Multiplicative.ofAdd (lam - (t : ℤ) • α)) (1 : R)
  else
    -∑ t ∈ Finset.range k.natAbs,
      MonoidAlgebra.single (Multiplicative.ofAdd (lam + ((t + 1 : ℕ) : ℤ) • α)) (1 : R)

/-- The polynomial Demazure–Lusztig operator `(f - s_i f) / (1 - e^{-α_i^∨})` on
`MonoidAlgebra R (Multiplicative (CoweightLattice n))`. -/
noncomputable def bernsteinDemazure (R : Type*) [CommRing R] {n : ℕ}
    (i : Fin n) (hi : i.val + 1 < n) :
    MonoidAlgebra R (Multiplicative (CoweightLattice n)) →ₗ[R]
      MonoidAlgebra R (Multiplicative (CoweightLattice n)) :=
  (MonoidAlgebra.basis (Multiplicative (CoweightLattice n)) R).constr R
    (fun x ↦ demazureCoweight R i hi (Multiplicative.toAdd x))

@[simp]
theorem bernsteinDemazure_single (R : Type*) [CommRing R] {n : ℕ}
    (i : Fin n) (hi : i.val + 1 < n) (lam : CoweightLattice n) (r : R) :
    bernsteinDemazure R i hi (MonoidAlgebra.single (Multiplicative.ofAdd lam) r) =
      r • demazureCoweight R i hi lam := by
  have h1 : MonoidAlgebra.single (Multiplicative.ofAdd lam) r =
      r • (MonoidAlgebra.basis (Multiplicative (CoweightLattice n)) R)
        (Multiplicative.ofAdd lam) := by
    rw [MonoidAlgebra.basis_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [h1, map_smul]
  unfold bernsteinDemazure
  rw [Module.Basis.constr_basis, toAdd_ofAdd]

/-- Exact polynomial division identity `(1 - e^{-α_i^∨}) * bernsteinDemazure f = f - s_i(f)`. -/
theorem bernsteinDemazure_mul_one_sub_coroot (R : Type*) [CommRing R] {n : ℕ}
    (i : Fin n) (hi : i.val + 1 < n)
    (f : MonoidAlgebra R (Multiplicative (CoweightLattice n))) :
    (1 - MonoidAlgebra.single (Multiplicative.ofAdd (-bernsteinCoroot i hi)) (1 : R)) *
        bernsteinDemazure R i hi f =
      f - bernsteinPermAlgHom R (Equiv.swap i ⟨i.val + 1, hi⟩) f := by
  let α := bernsteinCoroot i hi
  let s := Equiv.swap i ⟨i.val + 1, hi⟩
  let factor : MonoidAlgebra R (Multiplicative (CoweightLattice n)) :=
    1 - MonoidAlgebra.single (Multiplicative.ofAdd (-α)) (1 : R)
  let lhsMap : MonoidAlgebra R (Multiplicative (CoweightLattice n)) →ₗ[R]
      MonoidAlgebra R (Multiplicative (CoweightLattice n)) :=
    (LinearMap.mulLeft R factor).comp (bernsteinDemazure R i hi)
  let rhsMap : MonoidAlgebra R (Multiplicative (CoweightLattice n)) →ₗ[R]
      MonoidAlgebra R (Multiplicative (CoweightLattice n)) :=
    LinearMap.id - (bernsteinPermAlgHom R s).toLinearMap
  change lhsMap f = rhsMap f
  have heq : lhsMap = rhsMap := by
    refine (MonoidAlgebra.basis (Multiplicative (CoweightLattice n)) R).ext fun x ↦ ?_
    let lam : CoweightLattice n := Multiplicative.toAdd x
    have hx : x = Multiplicative.ofAdd lam := (ofAdd_toAdd x).symm
    rw [hx, MonoidAlgebra.basis_apply]
    dsimp [lhsMap, rhsMap]
    rw [bernsteinDemazure_single, one_smul, bernsteinPermAlgHom_single,
      coroot_coweightPermAct_swap i hi lam]
    let e : CoweightLattice n → MonoidAlgebra R (Multiplicative (CoweightLattice n)) :=
      fun μ ↦ MonoidAlgebra.single (Multiplicative.ofAdd μ) (1 : R)
    have he_mul : ∀ μ ν : CoweightLattice n, e μ * e ν = e (μ + ν) := by
      intro μ ν
      dsimp [e]
      rw [MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add]
    unfold demazureCoweight
    dsimp [factor]
    by_cases hk : 0 ≤ lam i - lam ⟨i.val + 1, hi⟩
    · simp only [hk, ↓reduceIte]
      have hpos_tel : ∀ m : ℕ,
          (1 - e (-α)) * ∑ t ∈ Finset.range m, e (lam - (t : ℤ) • α) =
            e lam - e (lam - (m : ℤ) • α) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
            rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, he_mul]
            have hidx : -α + (lam - (m : ℤ) • α) = lam - ((m + 1 : ℕ) : ℤ) • α := by
              push_cast
              module
            rw [hidx]
            abel
      have hm_eq : ((lam i - lam ⟨i.val + 1, hi⟩).natAbs : ℤ) =
          lam i - lam ⟨i.val + 1, hi⟩ := Int.natAbs_of_nonneg hk
      have htel := hpos_tel (lam i - lam ⟨i.val + 1, hi⟩).natAbs
      rw [hm_eq] at htel
      exact htel
    · simp only [hk, ↓reduceIte]
      have hneg_tel : ∀ m : ℕ,
          (1 - e (-α)) * (-∑ t ∈ Finset.range m, e (lam + ((t + 1 : ℕ) : ℤ) • α)) =
            e lam - e (lam + (m : ℤ) • α) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
            rw [Finset.sum_range_succ, neg_add, mul_add, ih, mul_neg, sub_mul, one_mul, he_mul]
            have hidx : -α + (lam + ((m + 1 : ℕ) : ℤ) • α) = lam + (m : ℤ) • α := by
              push_cast
              module
            rw [hidx]
            push_cast
            abel
      have hm_eq : -((lam i - lam ⟨i.val + 1, hi⟩).natAbs : ℤ) =
          lam i - lam ⟨i.val + 1, hi⟩ := by omega
      have htel := hneg_tel (lam i - lam ⟨i.val + 1, hi⟩).natAbs
      have hsub_eq : lam + ((lam i - lam ⟨i.val + 1, hi⟩).natAbs : ℤ) • α =
          lam - (lam i - lam ⟨i.val + 1, hi⟩) • α := by
        conv_rhs => rw [← hm_eq]
        rw [neg_smul, sub_neg_eq_add]
      rw [hsub_eq] at htel
      exact htel
  rw [heq]

private lemma mul_one_sub_coroot_eq_zero (R : Type*) [CommRing R] {n : ℕ}
    (i : Fin n) (hi : i.val + 1 < n)
    {h : MonoidAlgebra R (Multiplicative (CoweightLattice n))}
    (hz : (1 - MonoidAlgebra.single (Multiplicative.ofAdd (-bernsteinCoroot i hi)) (1 : R)) *
      h = 0) :
    h = 0 := by
  by_contra hne
  have hcoeff_ne : h.coeff ≠ 0 := fun hc ↦ hne (MonoidAlgebra.ext hc)
  have hsupp_ne : h.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr hcoeff_ne
  let S : Finset ℤ := h.coeff.support.image (fun x ↦ (Multiplicative.toAdd x) i)
  have hS : S.Nonempty := hsupp_ne.image _
  let m₀ : ℤ := S.min' hS
  rcases Finset.mem_image.mp (Finset.min'_mem S hS) with ⟨x₀, hx₀_mem, hx₀_val⟩
  have heq :
      h = MonoidAlgebra.single (Multiplicative.ofAdd (-bernsteinCoroot i hi)) (1 : R) * h := by
    rw [sub_mul, one_mul] at hz
    exact sub_eq_zero.mp hz
  let a : Multiplicative (CoweightLattice n) := Multiplicative.ofAdd (-bernsteinCoroot i hi)
  let y₀ : Multiplicative (CoweightLattice n) := a * x₀
  have hy₀_coeff : h.coeff y₀ = h.coeff x₀ := by
    conv_lhs => rw [heq]
    rw [MonoidAlgebra.coeff_single_mul_eq_mul_coeff x₀ (fun _ _ ↦ mul_right_inj a), one_mul]
  have hy₀_mem : y₀ ∈ h.coeff.support := by
    rw [Finsupp.mem_support_iff, hy₀_coeff]
    exact Finsupp.mem_support_iff.mp hx₀_mem
  have hy₀_in_S : (Multiplicative.toAdd y₀) i ∈ S :=
    Finset.mem_image.mpr ⟨y₀, hy₀_mem, rfl⟩
  have hmin_le : m₀ ≤ (Multiplicative.toAdd y₀) i := Finset.min'_le S _ hy₀_in_S
  have hy₀_val : (Multiplicative.toAdd y₀) i = m₀ - 1 := by
    dsimp [y₀, a]
    rw [coroot_apply_self, hx₀_val]
    ring
  omega

/-- Twisted Leibniz rule for the Demazure–Lusztig operator `bernsteinDemazure`. -/
theorem bernsteinDemazure_mul (R : Type*) [CommRing R] {n : ℕ}
    (i : Fin n) (hi : i.val + 1 < n)
    (f g : MonoidAlgebra R (Multiplicative (CoweightLattice n))) :
    bernsteinDemazure R i hi (f * g) =
      bernsteinDemazure R i hi f * g +
        bernsteinPermAlgHom R (Equiv.swap i ⟨i.val + 1, hi⟩) f * bernsteinDemazure R i hi g := by
  let s := Equiv.swap i ⟨i.val + 1, hi⟩
  let factor : MonoidAlgebra R (Multiplicative (CoweightLattice n)) :=
    1 - MonoidAlgebra.single (Multiplicative.ofAdd (-bernsteinCoroot i hi)) (1 : R)
  apply sub_eq_zero.mp
  refine mul_one_sub_coroot_eq_zero R i hi ?_
  rw [mul_sub, bernsteinDemazure_mul_one_sub_coroot, mul_add]
  have h1 : factor * (bernsteinDemazure R i hi f * g) =
      (f - bernsteinPermAlgHom R s f) * g := by
    rw [← mul_assoc, bernsteinDemazure_mul_one_sub_coroot]
  have h2 : factor * (bernsteinPermAlgHom R s f * bernsteinDemazure R i hi g) =
      bernsteinPermAlgHom R s f * (g - bernsteinPermAlgHom R s g) := by
    calc
      factor * (bernsteinPermAlgHom R s f * bernsteinDemazure R i hi g)
        = bernsteinPermAlgHom R s f * (factor * bernsteinDemazure R i hi g) := by
          rw [← mul_assoc, mul_comm factor (bernsteinPermAlgHom R s f), mul_assoc]
      _ = bernsteinPermAlgHom R s f * (g - bernsteinPermAlgHom R s g) := by
          rw [bernsteinDemazure_mul_one_sub_coroot]
  rw [h1, h2, map_mul]
  ring

section BernsteinLusztigCommutation

variable {R : Type*} [CommRing R] {n : ℕ} {A : Type*} [Ring A] [Algebra R A]

/-- **Bernstein–Lusztig Commutation Relation**: for every `f ∈ R[X_*(T_n)]`,
`T_{s_i} Θ(f) - Θ(s_i f) T_{s_i} = (q - 1) Θ(bernsteinDemazure R i hi f)`. -/
theorem bernsteinLusztig_commutation (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A)
    (i : Fin n) (hi : i.val + 1 < n)
    (f : MonoidAlgebra R (Multiplicative (CoweightLattice n))) :
    H.basis (simpleFiniteRefl i hi) * bernsteinSubalgHom qHalf H f -
        bernsteinSubalgHom qHalf H (bernsteinPermAlgHom R (Equiv.swap i ⟨i.val + 1, hi⟩) f) *
          H.basis (simpleFiniteRefl i hi) =
      algebraMap R A ((qHalf : R) ^ 2 - 1) *
        bernsteinSubalgHom qHalf H (bernsteinDemazure R i hi f) := by
  let j : Fin n := ⟨i.val + 1, hi⟩
  let s : Equiv.Perm (Fin n) := Equiv.swap i j
  let T : A := H.basis (simpleFiniteRefl i hi)
  let c1 : A := algebraMap R A ((qHalf : R) ^ 2 - 1)
  let φ := bernsteinSubalgHom qHalf H
  let σHom := bernsteinPermAlgHom R s
  let D := bernsteinDemazure R i hi
  let L : MonoidAlgebra R (Multiplicative (CoweightLattice n)) →ₗ[R] A :=
    (LinearMap.mulLeft R T).comp φ.toLinearMap -
      (LinearMap.mulRight R T).comp (φ.comp σHom).toLinearMap
  let M : MonoidAlgebra R (Multiplicative (CoweightLattice n)) →ₗ[R] A :=
    (LinearMap.mulLeft R c1).comp (φ.toLinearMap.comp D)
  change L f = M f
  have hL_leibniz : ∀ x y, L (x * y) = L x * φ y + φ (σHom x) * L y := by
    intro x y
    dsimp [L]
    rw [map_mul, map_mul, map_mul]
    noncomm_ring
  have hM_leibniz : ∀ x y, M (x * y) = M x * φ y + φ (σHom x) * M y := by
    intro x y
    dsimp [M]
    rw [bernsteinDemazure_mul R i hi x y, map_add, map_mul, map_mul, mul_add]
    have hc1_comm : φ (σHom x) * c1 = c1 * φ (σHom x) := (Algebra.commutes _ _).symm
    calc
      c1 * (φ (D x) * φ y) + c1 * (φ (σHom x) * φ (D y))
        = (c1 * φ (D x)) * φ y + (c1 * φ (σHom x)) * φ (D y) := by simp [mul_assoc]
      _ = (c1 * φ (D x)) * φ y + φ (σHom x) * (c1 * φ (D y)) := by
          rw [← hc1_comm]
          simp [mul_assoc]
  have hLM_one : L 1 = M 1 := by
    have hL1 : L 1 = 0 := by
      dsimp [L]
      rw [map_one, map_one, map_one, mul_one, one_mul, sub_self]
    have hD1 : D 1 = 0 := by
      change D (MonoidAlgebra.single (Multiplicative.ofAdd 0) (1 : R)) = 0
      rw [bernsteinDemazure_single, one_smul]
      unfold demazureCoweight
      simp
    have hM1 : M 1 = 0 := by
      dsimp [M]
      rw [hD1, map_zero, mul_zero]
    rw [hL1, hM1]
  have hLM_mul : ∀ {x y}, L x = M x → L y = M y → L (x * y) = M (x * y) := by
    intro x y hx hy
    rw [hL_leibniz, hM_leibniz, hx, hy]
  let e : CoweightLattice n → MonoidAlgebra R (Multiplicative (CoweightLattice n)) :=
    fun μ ↦ MonoidAlgebra.single (Multiplicative.ofAdd μ) (1 : R)
  have he_mul : ∀ μ ν, e μ * e ν = e (μ + ν) := by
    intro μ ν
    dsimp [e]
    rw [MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add]
  have hLM_eq_coord : ∀ ν : CoweightLattice n, ν i = ν j → L (e ν) = M (e ν) := by
    intro ν hν
    have hsν : coweightPermAct s ν = ν := by
      rw [coroot_coweightPermAct_swap i hi ν, hν, sub_self, zero_smul, sub_zero]
    have hLν : L (e ν) = 0 := by
      dsimp [L, φ, σHom, e]
      rw [bernsteinPermAlgHom_single, hsν, bernsteinSubalgHom_single, map_one, one_mul]
      exact sub_eq_zero.mpr (bernsteinTheta_comm_simpleFiniteRefl_of_eq qHalf H i hi hν)
    have hDν : D (e ν) = 0 := by
      dsimp [D, e]
      rw [bernsteinDemazure_single, one_smul]
      unfold demazureCoweight
      have hdiff : ν i - ν ⟨i.val + 1, hi⟩ = 0 := sub_eq_zero.mpr hν
      simp [hdiff]
    have hMν : M (e ν) = 0 := by
      dsimp [M]
      rw [hDν, map_zero, mul_zero]
    rw [hLν, hMν]
  let ϖ : CoweightLattice n := bernsteinFundamentalCoweight n (i.val + 1)
  have hLM_ϖ : L (e ϖ) = M (e ϖ) := by
    have h1 : ϖ i = 1 := by
      dsimp [ϖ, bernsteinFundamentalCoweight]
      simp [Nat.lt_succ_self i.val]
    have h2 : ϖ j = 0 := by
      dsimp [ϖ, j, bernsteinFundamentalCoweight]
      simp
    have hDϖ : D (e ϖ) = e ϖ := by
      dsimp [D, e]
      rw [bernsteinDemazure_single, one_smul]
      unfold demazureCoweight
      have hdiff : ϖ i - ϖ ⟨i.val + 1, hi⟩ = 1 := by
        change ϖ i - ϖ j = 1
        omega
      rw [hdiff]
      simp
    dsimp [L, M, φ, σHom]
    rw [hDϖ, bernsteinPermAlgHom_single]
    dsimp [e]
    rw [bernsteinSubalgHom_single, bernsteinSubalgHom_single, map_one, one_mul, one_mul]
    exact sub_eq_iff_eq_add'.mpr (bernsteinTheta_mul_simpleFiniteRefl_fundamental qHalf H i hi)
  have hLM_neg_ϖ : L (e (-ϖ)) = M (e (-ϖ)) := by
    have hprod : e ϖ * e (-ϖ) = 1 := by
      rw [he_mul, add_neg_cancel]
      rfl
    have hl := hL_leibniz (e ϖ) (e (-ϖ))
    have hm := hM_leibniz (e ϖ) (e (-ϖ))
    rw [hprod, hLM_one, hLM_ϖ] at hl
    rw [hprod] at hm
    have heq_r : φ (σHom (e ϖ)) * L (e (-ϖ)) = φ (σHom (e ϖ)) * M (e (-ϖ)) :=
      add_left_cancel (hl.symm.trans hm)
    have hinv_l : φ (σHom (e (-ϖ))) * φ (σHom (e ϖ)) = 1 := by
      rw [← map_mul, ← map_mul, he_mul, neg_add_cancel]
      exact map_one (φ.comp σHom)
    calc
      L (e (-ϖ)) = (φ (σHom (e (-ϖ))) * φ (σHom (e ϖ))) * L (e (-ϖ)) := by rw [hinv_l, one_mul]
      _ = φ (σHom (e (-ϖ))) * (φ (σHom (e ϖ)) * L (e (-ϖ))) := by rw [mul_assoc]
      _ = φ (σHom (e (-ϖ))) * (φ (σHom (e ϖ)) * M (e (-ϖ))) := by rw [heq_r]
      _ = (φ (σHom (e (-ϖ))) * φ (σHom (e ϖ))) * M (e (-ϖ)) := by rw [← mul_assoc]
      _ = M (e (-ϖ)) := by rw [hinv_l, one_mul]
  have hLM_zsmul_ϖ : ∀ k : ℤ, L (e (k • ϖ)) = M (e (k • ϖ)) := by
    intro k
    induction k using Int.induction_on with
    | zero =>
        rw [zero_smul]
        exact hLM_one
    | succ m ih =>
        rw [add_one_zsmul, ← he_mul]
        exact hLM_mul ih hLM_ϖ
    | pred m ih =>
        have hsub : (-(m : ℤ) - 1) • ϖ = (-(m : ℤ)) • ϖ + (-ϖ) := by module
        rw [hsub, ← he_mul]
        exact hLM_mul ih hLM_neg_ϖ
  have heq_maps : L = M := by
    refine (MonoidAlgebra.basis (Multiplicative (CoweightLattice n)) R).ext fun x ↦ ?_
    let lam : CoweightLattice n := Multiplicative.toAdd x
    have hx : (MonoidAlgebra.basis (Multiplicative (CoweightLattice n)) R) x = e lam :=
      MonoidAlgebra.basis_apply _ _
    rw [hx]
    let k : ℤ := lam i - lam j
    let ν : CoweightLattice n := lam - k • ϖ
    have hν_eq : ν i = ν j := by
      have h1 : ϖ i = 1 := by
        dsimp [ϖ, bernsteinFundamentalCoweight]
        simp [Nat.lt_succ_self i.val]
      have h2 : ϖ j = 0 := by
        dsimp [ϖ, j, bernsteinFundamentalCoweight]
        simp
      dsimp [ν, k]
      simp only [h1, h2]
      ring
    have hlam_decomp : e lam = e ν * e (k • ϖ) := by
      rw [he_mul]
      congr 1
      dsimp [ν]
      abel
    rw [hlam_decomp]
    exact hLM_mul (hLM_eq_coord ν hν_eq) (hLM_zsmul_ϖ k)
  rw [heq_maps]

/-- Single-coweight specialization of `bernsteinLusztig_commutation` on `Θ_lam`. -/
theorem bernsteinTheta_commutation_single (qHalf : Rˣ)
    (H : IwahoriMatsumotoBasis R ((qHalf : R) ^ 2) n A)
    (i : Fin n) (hi : i.val + 1 < n) (lam : CoweightLattice n) :
    H.basis (simpleFiniteRefl i hi) * bernsteinTheta qHalf H lam -
        bernsteinTheta qHalf H (coweightPermAct (Equiv.swap i ⟨i.val + 1, hi⟩) lam) *
          H.basis (simpleFiniteRefl i hi) =
      algebraMap R A ((qHalf : R) ^ 2 - 1) *
        bernsteinSubalgHom qHalf H (demazureCoweight R i hi lam) := by
  have h := bernsteinLusztig_commutation qHalf H i hi
    (MonoidAlgebra.single (Multiplicative.ofAdd lam) (1 : R))
  rw [bernsteinPermAlgHom_single, bernsteinDemazure_single, one_smul,
    bernsteinSubalgHom_single, bernsteinSubalgHom_single, map_one, one_mul, one_mul] at h
  exact h

end BernsteinLusztigCommutation

end PadicGroups
