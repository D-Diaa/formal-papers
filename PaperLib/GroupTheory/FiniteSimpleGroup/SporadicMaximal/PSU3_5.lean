module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IndexNormal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Non-Existence of Order-$15$ Elements in $\mathrm{PSU}_3(5)$ and Its Index-$2$ Extensions

This module constructs the concrete special unitary group $\mathrm{SU}_3(5)$ and projective
special unitary group $\mathrm{PSU}_3(5) = \mathrm{SU}_3(5) / Z(\mathrm{SU}_3(5))$ over
`GaloisField 5 2`, and proves under standard Lean axioms that neither $\mathrm{PSU}_3(5)$ nor
any finite group containing $\mathrm{PSU}_3(5)$ as an index-$2$ subgroup possesses an element of
order $15$.

## Main definitions

- `PaperLib.SporadicMaximal.frob5`: the involutive Frobenius automorphism $x \mapsto x^5$ of
  `GaloisField 5 2`.
- `PaperLib.SporadicMaximal.SU3Five`: the $3 \times 3$ special unitary group over `GaloisField 5 2`.
- `PaperLib.SporadicMaximal.PSU3Five`: the projective special unitary group $\mathrm{PSU}_3(5)$.

## Main results

- `PaperLib.SporadicMaximal.orderOf_ne_fifteen_PSU3_5`: no element of $\mathrm{PSU}_3(5)$ has
  order $15$.
- `PaperLib.SporadicMaximal.orderOf_ne_fifteen_of_index_two_psu3_5`: no finite group with an
  index-$2$ subgroup isomorphic to $\mathrm{PSU}_3(5)$ contains an element of order $15$.

## References

- J. H. Conway, R. T. Curtis, S. P. Norton, R. A. Parker, and R. A. Wilson,
  *ATLAS of Finite Groups*, Oxford University Press, Oxford, 1985, ISBN 0-19-853199-0, p. 34.
- S. S. Magliveras, *The subgroup structure of the Higman–Sims simple group*,
  *Bull. Amer. Math. Soc.* **77** (1971), 535–539,
  DOI: `10.1090/S0002-9904-1971-12743-X`.
- R. A. Wilson, *The Finite Simple Groups*, Graduate Texts in Mathematics **251**,
  Springer-Verlag London, 2009, ISBN 978-1-84800-987-5,
  DOI: `10.1007/978-1-84800-988-2`.
-/

public section

namespace PaperLib.SporadicMaximal

open Matrix

section PSU3Five

/-- Primality witness for `5`, used to synthesize the field structure on `GaloisField 5 2`. -/
local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private noncomputable local instance instFintypeGF25 : Fintype (GaloisField 5 2) :=
  Fintype.ofFinite _

private lemma galoisField_5_2_card : Fintype.card (GaloisField 5 2) = 25 := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 5 2 (by decide)]
  norm_num

private lemma galoisField_5_2_pow_25 (x : GaloisField 5 2) : x ^ 25 = x := by
  have h := FiniteField.pow_card x
  rwa [galoisField_5_2_card] at h

/-- The involutive Frobenius automorphism $x \mapsto x^5$ of `GaloisField 5 2`. -/
noncomputable def frob5 : GaloisField 5 2 ≃+* GaloisField 5 2 :=
  RingEquiv.ofBijective (frobenius (GaloisField 5 2) 5) <| by
    refine ⟨(frobenius (GaloisField 5 2) 5).injective, fun y ↦ ⟨y ^ 5, ?_⟩⟩
    change (y ^ 5) ^ 5 = y
    rw [← pow_mul]
    exact galoisField_5_2_pow_25 y

private lemma frob5_apply (x : GaloisField 5 2) : frob5 x = x ^ 5 := rfl

/-- Applying `PaperLib.SporadicMaximal.frob5` twice is the identity on `GaloisField 5 2`. -/
@[simp]
theorem frob5_frob5 (x : GaloisField 5 2) : frob5 (frob5 x) = x := by
  simp only [frob5_apply, ← pow_mul]
  exact galoisField_5_2_pow_25 x

private lemma frob5_involutive (x : GaloisField 5 2) : frob5 (frob5 x) = x :=
  frob5_frob5 x

private lemma frob5_symm_eq : frob5.symm = frob5 := by
  ext x
  exact frob5.injective (by rw [RingEquiv.apply_symm_apply, frob5_involutive])

/-- The special unitary group $\mathrm{SU}_3(5)$ of $3 \times 3$ determinant-$1$ matrices over
`GaloisField 5 2` preserving the standard Hermitian form $\sum_i x_i^5 y_i$. -/
def SU3Five : Subgroup (Matrix.SpecialLinearGroup (Fin 3) (GaloisField 5 2)) where
  carrier := {A | (A.1ᵀ.map frob5) * A.1 = 1}
  one_mem' := by
    change ((1 : Matrix (Fin 3) (Fin 3) (GaloisField 5 2))ᵀ.map frob5) * 1 = 1
    ext i j
    by_cases h : i = j <;> simp [h, Matrix.one_apply]
  mul_mem' {A B} hA hB := by
    change ((A.1 * B.1)ᵀ.map frob5) * (A.1 * B.1) = 1
    rw [Matrix.transpose_mul, Matrix.map_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ A.1,
      hA, Matrix.one_mul, hB]
  inv_mem' {A} hA := by
    change (((A⁻¹ : Matrix.SpecialLinearGroup (Fin 3) (GaloisField 5 2)).1)ᵀ.map frob5) *
      (A⁻¹ : Matrix.SpecialLinearGroup (Fin 3) (GaloisField 5 2)).1 = 1
    have hinv : (A⁻¹ : Matrix.SpecialLinearGroup (Fin 3) (GaloisField 5 2)).1 =
        A.1ᵀ.map frob5 := by
      have hmul : (A.1ᵀ.map frob5) * A.1 = 1 := hA
      have hmul' : (A⁻¹ : Matrix.SpecialLinearGroup (Fin 3) (GaloisField 5 2)).1 * A.1 = 1 := by
        exact_mod_cast congrArg Subtype.val (inv_mul_cancel A)
      have hright : A.1 * (A⁻¹ : Matrix.SpecialLinearGroup (Fin 3) (GaloisField 5 2)).1 = 1 := by
        exact_mod_cast congrArg Subtype.val (mul_inv_cancel A)
      calc
        (A⁻¹ : Matrix.SpecialLinearGroup (Fin 3) (GaloisField 5 2)).1
            = ((A.1ᵀ.map frob5) * A.1) *
                (A⁻¹ : Matrix.SpecialLinearGroup (Fin 3) (GaloisField 5 2)).1 := by
              rw [hmul, Matrix.one_mul]
        _ = (A.1ᵀ.map frob5) *
              (A.1 * (A⁻¹ : Matrix.SpecialLinearGroup (Fin 3) (GaloisField 5 2)).1) := by
              rw [Matrix.mul_assoc]
        _ = A.1ᵀ.map frob5 := by rw [hright, Matrix.mul_one]
    rw [hinv]
    have hmap : ((A.1ᵀ.map frob5)ᵀ.map frob5) = A.1 := by
      ext i j
      simp
    rw [hmap]
    have hright : A.1 * (A⁻¹ : Matrix.SpecialLinearGroup (Fin 3) (GaloisField 5 2)).1 = 1 := by
      exact_mod_cast congrArg Subtype.val (mul_inv_cancel A)
    rwa [hinv] at hright

/-- Membership characterization for `PaperLib.SporadicMaximal.SU3Five`. -/
@[simp]
theorem mem_SU3Five_iff (A : Matrix.SpecialLinearGroup (Fin 3) (GaloisField 5 2)) :
    A ∈ SU3Five ↔ (A.1ᵀ.map frob5) * A.1 = 1 :=
  Iff.rfl

/-- The projective special unitary group
$\mathrm{PSU}_3(5) = \mathrm{SU}_3(5) / Z(\mathrm{SU}_3(5))$. -/
abbrev PSU3Five : Type := SU3Five ⧸ Subgroup.center SU3Five

private noncomputable def su3Diag1 : SU3Five :=
  ⟨⟨Matrix.diagonal ![-1, -1, 1], by simp [Matrix.det_diagonal, Fin.prod_univ_three]⟩, by
    change ((Matrix.diagonal ![-1, -1, 1] : Matrix (Fin 3) (Fin 3) (GaloisField 5 2))ᵀ.map
      frob5) * Matrix.diagonal ![-1, -1, 1] = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]⟩

private noncomputable def su3Diag2 : SU3Five :=
  ⟨⟨Matrix.diagonal ![1, -1, -1], by simp [Matrix.det_diagonal, Fin.prod_univ_three]⟩, by
    change ((Matrix.diagonal ![1, -1, -1] : Matrix (Fin 3) (Fin 3) (GaloisField 5 2))ᵀ.map
      frob5) * Matrix.diagonal ![1, -1, -1] = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]⟩

private noncomputable def su3CycleMat : Matrix (Fin 3) (Fin 3) (GaloisField 5 2) :=
  Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]

private noncomputable def su3Cycle : SU3Five :=
  ⟨⟨su3CycleMat, by simp [su3CycleMat, Matrix.det_fin_three]⟩, by
    change (su3CycleMatᵀ.map frob5) * su3CycleMat = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [su3CycleMat, Matrix.mul_apply, Fin.sum_univ_three]⟩

private lemma two_ne_zero_F25 : (2 : GaloisField 5 2) ≠ 0 := by
  have h5 : (5 : GaloisField 5 2) = 0 := CharP.cast_eq_zero (GaloisField 5 2) 5
  intro h2
  have h1 : (1 : GaloisField 5 2) = 0 := by
    calc
      (1 : GaloisField 5 2) = 5 - 2 * 2 := by ring
      _ = 0 := by rw [h5, h2]; ring
  exact one_ne_zero h1

private lemma three_ne_zero_F25 : (3 : GaloisField 5 2) ≠ 0 := by
  have h5 : (5 : GaloisField 5 2) = 0 := CharP.cast_eq_zero (GaloisField 5 2) 5
  intro h3
  have h1 : (1 : GaloisField 5 2) = 0 := by
    calc
      (1 : GaloisField 5 2) = 2 * 3 - 5 := by ring
      _ = 0 := by rw [h5, h3]; ring
  exact one_ne_zero h1

private lemma neg_one_ne_one_F25 : (-1 : GaloisField 5 2) ≠ 1 := by
  intro h
  have h2 : (2 : GaloisField 5 2) = 0 := by
    calc
      (2 : GaloisField 5 2) = 1 - (-1) := by ring
      _ = 0 := by rw [h, sub_self]
  exact two_ne_zero_F25 h2

private lemma mem_center_SU3_5_iff (Z : SU3Five) :
    Z ∈ Subgroup.center SU3Five ↔
      ∃ c : GaloisField 5 2, Z.1.1 = c • (1 : Matrix (Fin 3) (Fin 3) _) ∧ c ^ 3 = 1 := by
  constructor
  · intro hZ
    have h1 := congrArg (fun M : SU3Five ↦ M.1.1) (Subgroup.mem_center_iff.mp hZ su3Diag1)
    have h2 := congrArg (fun M : SU3Five ↦ M.1.1) (Subgroup.mem_center_iff.mp hZ su3Diag2)
    have h3 := congrArg (fun M : SU3Five ↦ M.1.1) (Subgroup.mem_center_iff.mp hZ su3Cycle)
    have hEntry1 : ∀ i j : Fin 3, (su3Diag1.1.1 * Z.1.1) i j = (Z.1.1 * su3Diag1.1.1) i j :=
      fun i j ↦ congrArg (fun M : Matrix (Fin 3) (Fin 3) (GaloisField 5 2) ↦ M i j) h1
    have hEntry2 : ∀ i j : Fin 3, (su3Diag2.1.1 * Z.1.1) i j = (Z.1.1 * su3Diag2.1.1) i j :=
      fun i j ↦ congrArg (fun M : Matrix (Fin 3) (Fin 3) (GaloisField 5 2) ↦ M i j) h2
    have hEntry3 : ∀ i j : Fin 3, (su3Cycle.1.1 * Z.1.1) i j = (Z.1.1 * su3Cycle.1.1) i j :=
      fun i j ↦ congrArg (fun M : Matrix (Fin 3) (Fin 3) (GaloisField 5 2) ↦ M i j) h3
    have hzero_of_neg : ∀ x : GaloisField 5 2, -x = x → x = 0 := fun x hx ↦ by
      have h2x : (2 : GaloisField 5 2) * x = 0 := by
        calc
          (2 : GaloisField 5 2) * x = x - (-x) := by ring
          _ = 0 := by rw [hx, sub_self]
      exact (mul_eq_zero.mp h2x).resolve_left two_ne_zero_F25
    have h02 : Z.1.1 0 2 = 0 := hzero_of_neg _ (by
      simpa [su3Diag1, Matrix.mul_apply, Fin.sum_univ_three] using hEntry1 0 2)
    have h12 : Z.1.1 1 2 = 0 := hzero_of_neg _ (by
      simpa [su3Diag1, Matrix.mul_apply, Fin.sum_univ_three] using hEntry1 1 2)
    have h20 : Z.1.1 2 0 = 0 := hzero_of_neg _ (by
      simpa [su3Diag1, Matrix.mul_apply, Fin.sum_univ_three] using (hEntry1 2 0).symm)
    have h21 : Z.1.1 2 1 = 0 := hzero_of_neg _ (by
      simpa [su3Diag1, Matrix.mul_apply, Fin.sum_univ_three] using (hEntry1 2 1).symm)
    have h01 : Z.1.1 0 1 = 0 := hzero_of_neg _ (by
      simpa [su3Diag2, Matrix.mul_apply, Fin.sum_univ_three] using (hEntry2 0 1).symm)
    have h10 : Z.1.1 1 0 = 0 := hzero_of_neg _ (by
      simpa [su3Diag2, Matrix.mul_apply, Fin.sum_univ_three] using hEntry2 1 0)
    have hd01 : Z.1.1 1 1 = Z.1.1 0 0 := by
      simpa [su3Cycle, su3CycleMat, Matrix.mul_apply, Fin.sum_univ_three, h01, h02, h10, h12, h20,
        h21] using hEntry3 0 1
    have hd12 : Z.1.1 2 2 = Z.1.1 1 1 := by
      simpa [su3Cycle, su3CycleMat, Matrix.mul_apply, Fin.sum_univ_three, h01, h02, h10, h12, h20,
        h21] using hEntry3 1 2
    refine ⟨Z.1.1 0 0, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [h01, h02, h10, h12, h20, h21, hd01, hd12]
    · have hdet : Matrix.det Z.1.1 = 1 := Z.1.2
      have hsc : Z.1.1 = Z.1.1 0 0 • (1 : Matrix (Fin 3) (Fin 3) (GaloisField 5 2)) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h01, h02, h10, h12, h20, h21, hd01, hd12]
      rw [hsc, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one] at hdet
      exact hdet
  · rintro ⟨c, hc, _⟩
    rw [Subgroup.mem_center_iff]
    intro Y
    apply Subtype.ext
    apply Subtype.ext
    change Y.1.1 * Z.1.1 = Z.1.1 * Y.1.1
    rw [hc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

private lemma cube_eq_zero_of_pow_five_eq_zero {K : Type*} [Field K]
    (N : Matrix (Fin 3) (Fin 3) K) (hN : N ^ 5 = 0) : N ^ 3 = 0 := by
  let f : Module.End K (Fin 3 → K) := Matrix.toLinAlgEquiv' N
  have hf5 : f ^ 5 = 0 := by
    rw [← map_pow, hN, map_zero]
  have hmono : ∀ k : ℕ, LinearMap.ker (f ^ k) ≤ LinearMap.ker (f ^ (k + 1)) :=
    fun k v hv ↦ by
      rw [LinearMap.mem_ker] at hv ⊢
      rw [pow_succ']
      change f ((f ^ k) v) = 0
      rw [hv, map_zero]
  have hstep : ∀ k : ℕ, Module.finrank K (LinearMap.ker (f ^ k)) =
      Module.finrank K (LinearMap.ker (f ^ (k + 1))) →
      LinearMap.ker (f ^ k) = LinearMap.ker (f ^ (k + 1)) := fun k hk ↦
    Submodule.eq_of_le_of_finrank_eq (hmono k) hk
  have hstab : ∀ k : ℕ, LinearMap.ker (f ^ k) = LinearMap.ker (f ^ (k + 1)) →
      ∀ m : ℕ, LinearMap.ker (f ^ k) = LinearMap.ker (f ^ (k + m)) := by
    intro k hk m
    induction m with
    | zero => simp
    | succ m ih =>
      refine le_antisymm ?_ ?_
      · exact (ih ▸ hmono (k + m))
      · intro v hv
        rw [LinearMap.mem_ker] at hv
        have hfv : f v ∈ LinearMap.ker (f ^ (k + m)) := by
          rw [LinearMap.mem_ker]
          have h1 : (f ^ (k + m)) (f v) = (f ^ (k + m + 1)) v := by
            rw [pow_succ]; rfl
          rw [h1]
          rwa [Nat.add_assoc]
        rw [← ih] at hfv
        have hfv' : v ∈ LinearMap.ker (f ^ (k + 1)) := by
          rw [LinearMap.mem_ker, pow_succ]
          exact hfv
        rwa [← hk] at hfv'
  have htop : LinearMap.ker (f ^ 3) = ⊤ := by
    have h01 : Module.finrank K (LinearMap.ker (f ^ 0)) ≤
        Module.finrank K (LinearMap.ker (f ^ 1)) := Submodule.finrank_mono (hmono 0)
    have h12 : Module.finrank K (LinearMap.ker (f ^ 1)) ≤
        Module.finrank K (LinearMap.ker (f ^ 2)) := Submodule.finrank_mono (hmono 1)
    have h23 : Module.finrank K (LinearMap.ker (f ^ 2)) ≤
        Module.finrank K (LinearMap.ker (f ^ 3)) := Submodule.finrank_mono (hmono 2)
    have hle3 : Module.finrank K (LinearMap.ker (f ^ 3)) ≤ 3 := by
      have h := Submodule.finrank_le (LinearMap.ker (f ^ 3))
      simpa [Module.finrank_pi] using h
    have hker5 : LinearMap.ker (f ^ 5) = ⊤ := by rw [hf5]; simp
    by_cases heq0 : Module.finrank K (LinearMap.ker (f ^ 0)) =
        Module.finrank K (LinearMap.ker (f ^ 1))
    · have h05 := hstab 0 (hstep 0 heq0) 5
      have h03 := hstab 0 (hstep 0 heq0) 3
      rw [← h03, h05, Nat.zero_add, hker5]
    · by_cases heq1 : Module.finrank K (LinearMap.ker (f ^ 1)) =
          Module.finrank K (LinearMap.ker (f ^ 2))
      · have h15 := hstab 1 (hstep 1 heq1) 4
        have h13 := hstab 1 (hstep 1 heq1) 2
        rw [← h13, h15, hker5]
      · by_cases heq2 : Module.finrank K (LinearMap.ker (f ^ 2)) =
            Module.finrank K (LinearMap.ker (f ^ 3))
        · have h25 := hstab 2 (hstep 2 heq2) 3
          have h23' := hstab 2 (hstep 2 heq2) 1
          rw [← h23', h25, hker5]
        · have h3 : Module.finrank K (LinearMap.ker (f ^ 3)) = 3 := by omega
          exact Submodule.eq_top_of_finrank_eq (by simpa [Module.finrank_pi] using h3)
  have hf3 : f ^ 3 = 0 := LinearMap.ker_eq_top.mp htop
  rw [← map_pow] at hf3
  exact Matrix.toLinAlgEquiv'.injective (by simpa using hf3)

private lemma eq_smul_one_of_sub_cube_zero {S : Matrix (Fin 3) (Fin 3) (GaloisField 5 2)}
    {α : GaloisField 5 2} (hα : α ≠ 0)
    (hS3 : S ^ 3 = α ^ 3 • (1 : Matrix (Fin 3) (Fin 3) _))
    (hT3 : (S - α • 1) ^ 3 = 0) : S = α • 1 := by
  let T := S - α • (1 : Matrix (Fin 3) (Fin 3) (GaloisField 5 2))
  have hS : S = T + α • 1 := by simp [T]
  have hexp : S ^ 3 = T ^ 3 + (3 * α) • T ^ 2 + (3 * α ^ 2) • T + α ^ 3 • 1 := by
    rw [hS, pow_three, pow_three, pow_two]
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul,
      smul_smul]
    have h3a : (3 : GaloisField 5 2) * α = α + α + α := by ring
    have h3a2 : (3 : GaloisField 5 2) * α ^ 2 = α * α + α * α + α * α := by ring
    have ha3 : α ^ 3 = α * α * α := by ring
    rw [h3a, h3a2, ha3]
    simp only [add_smul]
    abel
  rw [hS3, hT3, zero_add] at hexp
  have hrel : (3 * α) • T ^ 2 + (3 * α ^ 2) • T = 0 := by
    have h := congrArg (· - α ^ 3 • (1 : Matrix (Fin 3) (Fin 3) (GaloisField 5 2))) hexp
    simpa [add_sub_cancel_right] using h.symm
  have h3a : (3 : GaloisField 5 2) * α ≠ 0 := mul_ne_zero three_ne_zero_F25 hα
  have hrel' : T ^ 2 + α • T = 0 := by
    have h := congrArg ((3 * α)⁻¹ • ·) hrel
    rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ h3a, one_smul, smul_zero] at h
    have hcoeff : (3 * α)⁻¹ * (3 * α ^ 2) = α := by
      field_simp [three_ne_zero_F25, hα]
    rwa [hcoeff] at h
  have hT2 : T ^ 2 = 0 := by
    have h := congrArg (· * T) hrel'
    rw [add_mul, Matrix.smul_mul, ← pow_succ, ← pow_two, hT3, zero_add, zero_mul] at h
    exact (smul_eq_zero.mp h).resolve_left hα
  have hT : T = 0 := by
    rw [hT2, zero_add] at hrel'
    exact (smul_eq_zero.mp hrel').resolve_left hα
  exact sub_eq_zero.mp hT

private lemma exists_eigen_of_nilp_sq_ne_zero (S : SU3Five)
    (N : Matrix (Fin 3) (Fin 3) (GaloisField 5 2)) (c : GaloisField 5 2)
    (hc3 : c ^ 3 = 1) (hN3 : N ^ 3 = 0) (hN2 : N ^ 2 ≠ 0)
    (hSN : S.1.1 * N = N * S.1.1) (hS3m : S.1.1 ^ 3 = c • 1) :
    ∃ α : GaloisField 5 2, α ≠ 0 ∧ α ^ 3 = c ∧ (S.1.1 - α • 1) ^ 3 = 0 := by
  obtain ⟨u, hu⟩ : ∃ u : Fin 3 → GaloisField 5 2, (N ^ 2) *ᵥ u ≠ 0 := by
    by_contra h
    push Not at h
    apply hN2
    ext i j
    have := congrFun (h (Pi.single j 1)) i
    simpa [Matrix.mulVec_single] using this
  let b0 : Fin 3 → GaloisField 5 2 := (N ^ 2) *ᵥ u
  let b1 : Fin 3 → GaloisField 5 2 := N *ᵥ u
  let b2 : Fin 3 → GaloisField 5 2 := u
  have hli : LinearIndependent (GaloisField 5 2) ![b0, b1, b2] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : g 0 • b0 + g 1 • b1 + g 2 • b2 = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hg
    have hN3v : ∀ v, (N ^ 3) *ᵥ v = 0 := fun v ↦ by rw [hN3, Matrix.zero_mulVec]
    have hN4v : ∀ v, (N ^ 4) *ᵥ v = 0 := fun v ↦ by
      rw [show N ^ 4 = N * N ^ 3 by rw [pow_succ'], hN3, mul_zero, Matrix.zero_mulVec]
    have hg2 : g 2 = 0 := by
      have h := congrArg ((N ^ 2) *ᵥ ·) hsum
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero, b0, b1, b2,
        Matrix.mulVec_mulVec] at h
      rw [show N ^ 2 * N ^ 2 = N ^ 4 by rw [← pow_add],
        show N ^ 2 * N = N ^ 3 by rw [← pow_succ], hN4v, hN3v, smul_zero, smul_zero,
        zero_add, zero_add] at h
      exact (smul_eq_zero.mp h).resolve_right hu
    have hg1 : g 1 = 0 := by
      have h := congrArg (N *ᵥ ·) hsum
      simp only [hg2, zero_smul, add_zero, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_zero, b0, b1, Matrix.mulVec_mulVec] at h
      rw [show N * N ^ 2 = N ^ 3 by rw [← pow_succ'],
        show N * N = N ^ 2 by rw [← pow_two], hN3v, smul_zero, zero_add] at h
      exact (smul_eq_zero.mp h).resolve_right hu
    have hg0 : g 0 = 0 := by
      simp only [hg1, hg2, zero_smul, add_zero] at hsum
      exact (smul_eq_zero.mp hsum).resolve_right hu
    intro i
    fin_cases i <;> assumption
  let B : Module.Basis (Fin 3) (GaloisField 5 2) (Fin 3 → GaloisField 5 2) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hB0 : B 0 = b0 := by simp [B]
  have hB1 : B 1 = b1 := by simp [B]
  have hB2 : B 2 = u := by simp [B, b2]
  let coords := B.repr (S.1.1 *ᵥ u)
  let α : GaloisField 5 2 := coords 2
  have hSu : S.1.1 *ᵥ u = coords 0 • b0 + coords 1 • b1 + α • u := by
    have h := (B.sum_repr (S.1.1 *ᵥ u)).symm
    rw [Fin.sum_univ_three, hB0, hB1, hB2] at h
    exact h
  have hSN2 : S.1.1 * N ^ 2 = N ^ 2 * S.1.1 := by
    rw [pow_two, ← Matrix.mul_assoc, hSN, Matrix.mul_assoc, hSN, ← Matrix.mul_assoc]
  have hT_b0 : (S.1.1 - α • 1) *ᵥ b0 = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    change S.1.1 *ᵥ ((N ^ 2) *ᵥ u) - α • ((N ^ 2) *ᵥ u) = 0
    rw [Matrix.mulVec_mulVec, hSN2, ← Matrix.mulVec_mulVec, hSu,
      Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul]
    dsimp only [b0, b1]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      show N ^ 2 * N ^ 2 = N * N ^ 3 by rw [← pow_add, ← pow_succ'],
      show N ^ 2 * N = N ^ 3 by rw [← pow_succ], hN3, mul_zero, Matrix.zero_mulVec,
      smul_zero, smul_zero, zero_add, zero_add, sub_self]
  have hT_b1 : (S.1.1 - α • 1) *ᵥ b1 = coords 1 • b0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    change S.1.1 *ᵥ (N *ᵥ u) - α • (N *ᵥ u) = coords 1 • ((N ^ 2) *ᵥ u)
    rw [Matrix.mulVec_mulVec, hSN, ← Matrix.mulVec_mulVec, hSu,
      Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul]
    dsimp only [b0, b1]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      show N * N ^ 2 = N ^ 3 by rw [← pow_succ'], hN3, Matrix.zero_mulVec, smul_zero,
      zero_add, ← pow_two, add_sub_cancel_right]
  have hT_b2 : (S.1.1 - α • 1) *ᵥ b2 = coords 0 • b0 + coords 1 • b1 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    change S.1.1 *ᵥ u - α • u = _
    rw [hSu, add_sub_cancel_right]
  have hT3_eq : (S.1.1 - α • 1) ^ 3 = 0 := by
    apply Matrix.toLin'.injective
    rw [map_zero]
    apply B.ext
    intro i
    have hstep3 : ∀ v, (Matrix.toLin' ((S.1.1 - α • 1) ^ 3)) v =
        (S.1.1 - α • 1) *ᵥ ((S.1.1 - α • 1) *ᵥ ((S.1.1 - α • 1) *ᵥ v)) :=
      fun v ↦ by
        rw [Matrix.toLin'_apply, pow_three, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [hstep3, LinearMap.zero_apply]
    fin_cases i
    · rw [show B ⟨0, by decide⟩ = b0 from hB0, hT_b0, Matrix.mulVec_zero, Matrix.mulVec_zero]
    · rw [show B ⟨1, by decide⟩ = b1 from hB1, hT_b1, Matrix.mulVec_smul, hT_b0, smul_zero,
        Matrix.mulVec_zero]
    · rw [show B ⟨2, by decide⟩ = b2 from hB2, hT_b2, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_smul, hT_b0, hT_b1, smul_zero, zero_add, Matrix.mulVec_smul,
        Matrix.mulVec_smul, hT_b0, smul_zero, smul_zero]
  have hSb0 : S.1.1 *ᵥ b0 = α • b0 := sub_eq_zero.mp (by
    simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hT_b0)
  have hα3 : α ^ 3 = c := by
    have h := congrArg (· *ᵥ b0) hS3m
    have hlhs : (S.1.1 ^ 3) *ᵥ b0 = (α ^ 3) • b0 := by
      calc
        (S.1.1 ^ 3) *ᵥ b0 = S.1.1 *ᵥ (S.1.1 *ᵥ (S.1.1 *ᵥ b0)) := by
          rw [pow_three, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = S.1.1 *ᵥ (S.1.1 *ᵥ (α • b0)) := by rw [hSb0]
        _ = S.1.1 *ᵥ (α • (α • b0)) := by rw [Matrix.mulVec_smul, hSb0]
        _ = α • (α • (α • b0)) := by rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hSb0]
        _ = (α ^ 3) • b0 := by rw [smul_smul, smul_smul, pow_three, mul_assoc]
    rw [hlhs, Matrix.smul_mulVec, Matrix.one_mulVec] at h
    have hsub : (α ^ 3 - c) • b0 = 0 := by rw [sub_smul, h, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hu)
  have hα_ne : α ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hα3
    have : (0 : GaloisField 5 2) ^ 3 = 1 := hα3.symm ▸ hc3
    norm_num at this
  exact ⟨α, hα_ne, hα3, hT3_eq⟩

private lemma exists_eigen_of_nilp_sq_eq_zero (U S : SU3Five)
    (N : Matrix (Fin 3) (Fin 3) (GaloisField 5 2)) (c : GaloisField 5 2)
    (hc3 : c ^ 3 = 1) (hN_eq : N = U.1.1 - 1) (hN_ne : N ≠ 0) (hN2 : N ^ 2 = 0)
    (hSN : S.1.1 * N = N * S.1.1) (hS3m : S.1.1 ^ 3 = c • 1) :
    ∃ α : GaloisField 5 2, α ≠ 0 ∧ α ^ 3 = c ∧ (S.1.1 - α • 1) ^ 3 = 0 := by
      let fN : (Fin 3 → GaloisField 5 2) →ₗ[GaloisField 5 2] (Fin 3 → GaloisField 5 2) :=
        Matrix.toLin' N
      have hle_ker : LinearMap.range fN ≤ LinearMap.ker fN := by
        rintro _ ⟨x, rfl⟩
        rw [LinearMap.mem_ker]
        change N *ᵥ (N *ᵥ x) = 0
        rw [Matrix.mulVec_mulVec, ← pow_two, hN2, Matrix.zero_mulVec]
      have hpos : 0 < Module.finrank (GaloisField 5 2) (LinearMap.range fN) := by
        by_contra h0
        push Not at h0
        have hr0 : LinearMap.range fN = ⊥ :=
          Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
        apply hN_ne
        exact Matrix.toLin'.injective (by
          rw [map_zero]
          exact LinearMap.range_eq_bot.mp hr0)
      have hsum := LinearMap.finrank_range_add_finrank_ker fN
      have hdim3 : Module.finrank (GaloisField 5 2) (Fin 3 → GaloisField 5 2) = 3 := by simp
      rw [hdim3] at hsum
      have hle_fr := Submodule.finrank_mono hle_ker
      have hfr1 : Module.finrank (GaloisField 5 2) (LinearMap.range fN) = 1 := by omega
      have hfk2 : Module.finrank (GaloisField 5 2) (LinearMap.ker fN) = 2 := by omega
      obtain ⟨u, hu⟩ : ∃ u : Fin 3 → GaloisField 5 2, N *ᵥ u ≠ 0 := by
        by_contra h
        push Not at h
        apply hN_ne
        ext i j
        have := congrFun (h (Pi.single j 1)) i
        simpa [Matrix.mulVec_single] using this
      let v : Fin 3 → GaloisField 5 2 := N *ᵥ u
      have hv_ne : v ≠ 0 := hu
      have hv_range : v ∈ LinearMap.range fN := ⟨u, rfl⟩
      have hrange_eq : LinearMap.range fN = Submodule.span (GaloisField 5 2) {v} := by
        refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
        · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_range)
        · rw [finrank_span_singleton hv_ne, hfr1]
      have hSv_range : S.1.1 *ᵥ v ∈ LinearMap.range fN := by
        refine ⟨S.1.1 *ᵥ u, ?_⟩
        change N *ᵥ (S.1.1 *ᵥ u) = S.1.1 *ᵥ (N *ᵥ u)
        rw [Matrix.mulVec_mulVec, ← hSN, ← Matrix.mulVec_mulVec]
      rw [hrange_eq, Submodule.mem_span_singleton] at hSv_range
      obtain ⟨l₀, hS_v⟩ := hSv_range
      have hS_v' : S.1.1 *ᵥ v = l₀ • v := hS_v.symm
      have hl_ne : l₀ ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at hS_v'
        have hinv : S⁻¹.1.1 * S.1.1 = 1 :=
          congrArg (fun M : SU3Five ↦ M.1.1) (inv_mul_cancel S)
        have : v = 0 := by
          calc
            v = (1 : Matrix (Fin 3) (Fin 3) (GaloisField 5 2)) *ᵥ v := (Matrix.one_mulVec v).symm
            _ = (S⁻¹.1.1 * S.1.1) *ᵥ v := by rw [hinv]
            _ = S⁻¹.1.1 *ᵥ (S.1.1 *ᵥ v) := by
              rw [← Matrix.mulVec_mulVec v S⁻¹.1.1 S.1.1]
            _ = 0 := by rw [hS_v', Matrix.mulVec_zero]
        exact hv_ne this
      let H : (Fin 3 → GaloisField 5 2) → (Fin 3 → GaloisField 5 2) → GaloisField 5 2 :=
        fun x y ↦ (frob5 ∘ x) ⬝ᵥ y
      have hH_unit : ∀ (M : SU3Five) (x y : Fin 3 → GaloisField 5 2),
          H (M.1.1 *ᵥ x) (M.1.1 *ᵥ y) = H x y := fun M x y ↦ by
        have hM : (M.1.1ᵀ.map frob5) * M.1.1 = 1 := M.2
        have hf : frob5 ∘ (M.1.1 *ᵥ x) = (M.1.1.map frob5) *ᵥ (frob5 ∘ x) := by
          ext i
          simp [Function.comp, Matrix.mulVec, dotProduct, map_sum, map_mul]
        calc
          H (M.1.1 *ᵥ x) (M.1.1 *ᵥ y)
              = ((M.1.1.map frob5) *ᵥ (frob5 ∘ x)) ⬝ᵥ (M.1.1 *ᵥ y) := by simp [H, hf]
          _ = (frob5 ∘ x) ⬝ᵥ (((M.1.1.map frob5)ᵀ * M.1.1) *ᵥ y) := by
                rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
          _ = H x y := by
                have ht : (M.1.1.map frob5)ᵀ = M.1.1ᵀ.map frob5 := by ext i j; simp
                rw [ht, hM, Matrix.one_mulVec]
      let vDual : (Fin 3 → GaloisField 5 2) →ₗ[GaloisField 5 2] GaloisField 5 2 :=
        { toFun := fun x ↦ (frob5 ∘ v) ⬝ᵥ x
          map_add' := fun _ _ ↦ dotProduct_add _ _ _
          map_smul' := fun _ _ ↦ by simp [dotProduct_smul] }
      let vPerp : Submodule (GaloisField 5 2) (Fin 3 → GaloisField 5 2) :=
        LinearMap.ker vDual
      have hker_le_perp : LinearMap.ker fN ≤ vPerp := by
        intro x hx
        rw [LinearMap.mem_ker] at hx
        have hUx : U.1.1 *ᵥ x = x := by
          have : (U.1.1 - 1) *ᵥ x = 0 := hN_eq ▸ hx
          rw [Matrix.sub_mulVec, Matrix.one_mulVec] at this
          exact sub_eq_zero.mp this
        change (frob5 ∘ v) ⬝ᵥ x = 0
        have hv_eq : v = U.1.1 *ᵥ u - u := by
          simp [v, hN_eq, Matrix.sub_mulVec, Matrix.one_mulVec]
        have hlin : H (U.1.1 *ᵥ u - u) x = H (U.1.1 *ᵥ u) x - H u x := by
          have hsub :
              frob5 ∘ (U.1.1 *ᵥ u - u) = (frob5 ∘ (U.1.1 *ᵥ u)) - (frob5 ∘ u) := by
            ext i; simp [map_sub]
          simp only [H, hsub, sub_dotProduct]
        calc
          H v x = H (U.1.1 *ᵥ u - u) x := by rw [hv_eq]
          _ = H (U.1.1 *ᵥ u) x - H u x := hlin
          _ = H (U.1.1 *ᵥ u) (U.1.1 *ᵥ x) - H u x := by rw [hUx]
          _ = 0 := by rw [hH_unit U u x, sub_self]
      have hvPerp_ne_top : vPerp ≠ ⊤ := by
        intro htop
        have hdot : ∀ y : Fin 3 → GaloisField 5 2, (frob5 ∘ v) ⬝ᵥ y = 0 := fun y ↦ by
          have hy : y ∈ vPerp := by rw [htop]; trivial
          exact hy
        apply hv_ne
        ext i
        have hi := hdot (Pi.single i 1)
        simp only [dotProduct_single, mul_one, Function.comp_apply] at hi
        exact frob5.injective (by simpa using hi)
      have hvPerp_dim : Module.finrank (GaloisField 5 2) vPerp = 2 := by
        have hle := Submodule.finrank_mono hker_le_perp
        have hle3 : Module.finrank (GaloisField 5 2) vPerp ≤ 3 := by
          have := Submodule.finrank_le vPerp
          simpa using this
        have hlt : Module.finrank (GaloisField 5 2) vPerp < 3 := by
          by_contra hge
          push Not at hge
          exact hvPerp_ne_top (Submodule.eq_top_of_finrank_eq (by omega))
        omega
      have hker_eq_perp : LinearMap.ker fN = vPerp :=
        Submodule.eq_of_le_of_finrank_eq hker_le_perp (by omega)
      have hHvu_ne : H v u ≠ 0 := by
        intro h0
        have hu_mem : u ∈ LinearMap.ker fN := by rw [hker_eq_perp]; exact h0
        exact hv_ne hu_mem
      have hSu_sub : S.1.1 *ᵥ u - l₀ • u ∈ LinearMap.ker fN := by
        rw [LinearMap.mem_ker]
        change N *ᵥ (S.1.1 *ᵥ u - l₀ • u) = 0
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← hSN,
          ← Matrix.mulVec_mulVec]
        change S.1.1 *ᵥ v - l₀ • v = 0
        rw [hS_v', sub_self]
      rw [hker_eq_perp] at hSu_sub
      have hH_Su : H v (S.1.1 *ᵥ u) = l₀ * H v u := by
        have h0 : H v (S.1.1 *ᵥ u - l₀ • u) = 0 := hSu_sub
        have hsub : H v (S.1.1 *ᵥ u - l₀ • u) = H v (S.1.1 *ᵥ u) - l₀ * H v u := by
          simp [H, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        exact sub_eq_zero.mp (hsub ▸ h0)
      have hH_Su' : H v (S.1.1 *ᵥ u) = frob5 l₀⁻¹ * H v u := by
        have hinv : S⁻¹.1.1 * S.1.1 = 1 :=
          congrArg (fun M : SU3Five ↦ M.1.1) (inv_mul_cancel S)
        have hSinv_v : S⁻¹.1.1 *ᵥ v = l₀⁻¹ • v := by
          calc
            S⁻¹.1.1 *ᵥ v = S⁻¹.1.1 *ᵥ (l₀⁻¹ • (l₀ • v)) := by
              rw [inv_smul_smul₀ hl_ne]
            _ = l₀⁻¹ • (S⁻¹.1.1 *ᵥ (S.1.1 *ᵥ v)) := by
              rw [← hS_v', Matrix.mulVec_smul]
            _ = l₀⁻¹ • ((S⁻¹.1.1 * S.1.1) *ᵥ v) := by
              rw [Matrix.mulVec_mulVec v S⁻¹.1.1 S.1.1]
            _ = l₀⁻¹ • v := by rw [hinv, Matrix.one_mulVec]
        have h1 : H (S⁻¹.1.1 *ᵥ v) (S⁻¹.1.1 *ᵥ (S.1.1 *ᵥ u)) = H v (S.1.1 *ᵥ u) :=
          hH_unit S⁻¹ v (S.1.1 *ᵥ u)
        rw [Matrix.mulVec_mulVec u S⁻¹.1.1 S.1.1, hinv, Matrix.one_mulVec, hSinv_v] at h1
        rw [← h1]
        have hsmul : frob5 ∘ (l₀⁻¹ • v) = (frob5 l₀⁻¹) • (frob5 ∘ v) := by
          ext i
          simp [Function.comp, map_mul]
        simp [H, hsmul, smul_dotProduct, smul_eq_mul]
      have hl_frob : frob5 l₀⁻¹ = l₀ := mul_right_cancel₀ hHvu_ne (hH_Su'.symm.trans hH_Su)
      have hl6 : l₀ ^ 6 = 1 := by
        rw [frob5_apply, inv_pow] at hl_frob
        have h := congrArg (· * l₀ ^ 5) hl_frob
        rw [inv_mul_cancel₀ (pow_ne_zero 5 hl_ne)] at h
        rw [← pow_succ'] at h
        exact h.symm
      have hl3c : l₀ ^ 3 = c := by
        have h := congrArg (· *ᵥ v) hS3m
        have hlhs : (S.1.1 ^ 3) *ᵥ v = (l₀ ^ 3) • v := by
          calc
            (S.1.1 ^ 3) *ᵥ v = S.1.1 *ᵥ (S.1.1 *ᵥ (S.1.1 *ᵥ v)) := by
              rw [pow_three, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
            _ = S.1.1 *ᵥ (S.1.1 *ᵥ (l₀ • v)) := by rw [hS_v']
            _ = S.1.1 *ᵥ (l₀ • (l₀ • v)) := by rw [Matrix.mulVec_smul, hS_v']
            _ = l₀ • (l₀ • (l₀ • v)) := by
              rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hS_v']
            _ = (l₀ ^ 3) • v := by rw [smul_smul, smul_smul, pow_three, mul_assoc]
        rw [hlhs, Matrix.smul_mulVec, Matrix.one_mulVec] at h
        have hsub : (l₀ ^ 3 - c) • v = 0 := by rw [sub_smul, h, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv_ne)
      have hl9 : l₀ ^ 9 = 1 := by
        calc
          l₀ ^ 9 = (l₀ ^ 3) ^ 3 := by ring
          _ = c ^ 3 := by rw [hl3c]
          _ = 1 := hc3
      have hl3 : l₀ ^ 3 = 1 := by
        have h : l₀ ^ 9 = l₀ ^ 6 * l₀ ^ 3 := by ring
        rw [hl9, hl6, one_mul] at h
        exact h.symm
      obtain ⟨w, hw_ker, hw_nspan⟩ :
          ∃ w : Fin 3 → GaloisField 5 2, w ∈ LinearMap.ker fN ∧
            w ∉ Submodule.span (GaloisField 5 2) {v} := by
        by_contra h
        push Not at h
        have hle : LinearMap.ker fN ≤ Submodule.span (GaloisField 5 2) {v} := h
        have hfr := Submodule.finrank_mono hle
        rw [hfk2, finrank_span_singleton hv_ne] at hfr
        omega
      have hv_ker : v ∈ LinearMap.ker fN := hle_ker hv_range
      have hli : LinearIndependent (GaloisField 5 2) ![v, w, u] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hsum : g 0 • v + g 1 • w + g 2 • u = 0 := by
          simpa [Fin.sum_univ_three, add_assoc] using hg
        have hg2 : g 2 = 0 := by
          have h := congrArg (N *ᵥ ·) hsum
          have hNv : N *ᵥ v = 0 := hv_ker
          have hNw : N *ᵥ w = 0 := hw_ker
          simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero, hNv, hNw,
            smul_zero, zero_add] at h
          exact (smul_eq_zero.mp h).resolve_right hv_ne
        have hg1 : g 1 = 0 := by
          simp only [hg2, zero_smul, add_zero] at hsum
          by_contra hg1_ne
          apply hw_nspan
          rw [Submodule.mem_span_singleton]
          refine ⟨-(g 1)⁻¹ * g 0, ?_⟩
          have hw_eq : g 1 • w = -(g 0 • v) := eq_neg_of_add_eq_zero_right hsum
          calc
            (-(g 1)⁻¹ * g 0) • v = (g 1)⁻¹ • (-(g 0 • v)) := by
              rw [neg_mul, neg_smul, smul_neg, mul_smul]
            _ = (g 1)⁻¹ • (g 1 • w) := by rw [hw_eq]
            _ = w := inv_smul_smul₀ hg1_ne w
        have hg0 : g 0 = 0 := by
          simp only [hg1, hg2, zero_smul, add_zero] at hsum
          exact (smul_eq_zero.mp hsum).resolve_right hv_ne
        intro i
        fin_cases i <;> assumption
      let B : Module.Basis (Fin 3) (GaloisField 5 2) (Fin 3 → GaloisField 5 2) :=
        basisOfLinearIndependentOfCardEqFinrank hli (by simp)
      have hSw_ker : S.1.1 *ᵥ w ∈ LinearMap.ker fN := by
        rw [LinearMap.mem_ker]
        change N *ᵥ (S.1.1 *ᵥ w) = 0
        rw [Matrix.mulVec_mulVec, ← hSN, ← Matrix.mulVec_mulVec]
        have hNw : N *ᵥ w = 0 := hw_ker
        rw [hNw, Matrix.mulVec_zero]
      have hker_span : LinearMap.ker fN = Submodule.span (GaloisField 5 2) {v, w} := by
        refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
        · exact Submodule.span_le.mpr (Set.pair_subset hv_ker hw_ker)
        · have hli2 : LinearIndependent (GaloisField 5 2) ![v, w] := by
            have := hli.comp (fun i : Fin 2 ↦ (⟨i.1, by omega⟩ : Fin 3))
              (fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val h))
            convert this using 1
            ext i
            fin_cases i <;> rfl
          have hspan2 : Submodule.span (GaloisField 5 2) {v, w} =
              Submodule.span (GaloisField 5 2) (Set.range ![v, w]) := by
            congr 1
            ext x
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range,
              Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, eq_comm]
          rw [hspan2, finrank_span_eq_card hli2, Fintype.card_fin, hfk2]
      have hmem_vw : ∀ z ∈ LinearMap.ker fN,
          ∃ a b : GaloisField 5 2, z = a • v + b • w := by
        intro z hz
        rw [hker_span, Submodule.mem_span_pair] at hz
        obtain ⟨a, b, rfl⟩ := hz
        exact ⟨a, b, rfl⟩
      obtain ⟨a₁, μ, hSw⟩ := hmem_vw (S.1.1 *ᵥ w) hSw_ker
      obtain ⟨a₂, b₂, hSu_diff⟩ :=
        hmem_vw (S.1.1 *ᵥ u - l₀ • u) (by rwa [hker_eq_perp])
      have hSu : S.1.1 *ᵥ u = a₂ • v + b₂ • w + l₀ • u := eq_add_of_sub_eq hSu_diff
      let M := LinearMap.toMatrix B B (Matrix.toLin' S.1.1)
      have hM_cols :
          M = Matrix.of ![![l₀, a₁, a₂], ![0, μ, b₂], ![0, 0, l₀]] := by
        have hB0 : B 0 = v := by simp [B]
        have hB1 : B 1 = w := by simp [B]
        have hB2 : B 2 = u := by simp [B]
        ext i j
        dsimp only [M]
        rw [LinearMap.toMatrix_apply, Matrix.toLin'_apply]
        fin_cases j
        · rw [show B ⟨0, by decide⟩ = v from hB0, hS_v', map_smul, ← hB0, B.repr_self]
          fin_cases i <;> simp
        · rw [show B ⟨1, by decide⟩ = w from hB1, hSw, map_add, map_smul, map_smul,
            ← hB0, ← hB1, B.repr_self, B.repr_self]
          fin_cases i <;> simp
        · rw [show B ⟨2, by decide⟩ = u from hB2, hSu, map_add, map_add, map_smul, map_smul,
            map_smul, ← hB0, ← hB1, ← hB2, B.repr_self, B.repr_self, B.repr_self]
          fin_cases i <;> simp
      have hdetM : M.det = 1 := by
        have h1 : M.det = LinearMap.det (Matrix.toLin' S.1.1) :=
          LinearMap.det_toMatrix B (Matrix.toLin' S.1.1)
        rw [h1, LinearMap.det_toLin']
        exact S.1.2
      have hμ : μ = l₀ := by
        rw [hM_cols, Matrix.det_fin_three] at hdetM
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, mul_zero, zero_mul, sub_zero, add_zero] at hdetM
        have hmul : l₀ * μ * l₀ = 1 := by simpa [mul_assoc] using hdetM
        calc
          μ = μ * l₀ ^ 3 := by rw [hl3, mul_one]
          _ = l₀ * (l₀ * μ * l₀) := by ring
          _ = l₀ := by rw [hmul, mul_one]
      have hT3_eq : (S.1.1 - l₀ • 1) ^ 3 = 0 := by
        have hTv : (S.1.1 - l₀ • 1) *ᵥ v = 0 := by
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hS_v', sub_self]
        have hTw : (S.1.1 - l₀ • 1) *ᵥ w = a₁ • v := by
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hSw, hμ,
            add_sub_cancel_right]
        have hTu : (S.1.1 - l₀ • 1) *ᵥ u = a₂ • v + b₂ • w := by
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hSu, add_sub_cancel_right]
        apply Matrix.toLin'.injective
        rw [map_zero]
        apply B.ext
        intro i
        have hB0 : B 0 = v := by simp [B]
        have hB1 : B 1 = w := by simp [B]
        have hB2 : B 2 = u := by simp [B]
        have hstep3 : ∀ x, (Matrix.toLin' ((S.1.1 - l₀ • 1) ^ 3)) x =
            (S.1.1 - l₀ • 1) *ᵥ ((S.1.1 - l₀ • 1) *ᵥ ((S.1.1 - l₀ • 1) *ᵥ x)) :=
          fun x ↦ by
            rw [Matrix.toLin'_apply, pow_three, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        rw [hstep3, LinearMap.zero_apply]
        fin_cases i
        · rw [show B ⟨0, by decide⟩ = v from hB0, hTv, Matrix.mulVec_zero, Matrix.mulVec_zero]
        · rw [show B ⟨1, by decide⟩ = w from hB1, hTw, Matrix.mulVec_smul, hTv, smul_zero,
            Matrix.mulVec_zero]
        · rw [show B ⟨2, by decide⟩ = u from hB2, hTu, Matrix.mulVec_add, Matrix.mulVec_smul,
            Matrix.mulVec_smul, hTv, hTw, smul_zero, zero_add, Matrix.mulVec_smul,
            Matrix.mulVec_smul, hTv, smul_zero, smul_zero]
      exact ⟨l₀, hl_ne, hl3c, hT3_eq⟩

/-- Under standard Lean axioms: $\mathrm{PSU}_3(5)$ contains no element of order $15$. -/
theorem orderOf_ne_fifteen_PSU3_5 (g : PSU3Five) : orderOf g ≠ 15 := by
  intro hg
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
  have hA15_mem : A ^ 15 ∈ Subgroup.center SU3Five := by
    rw [← QuotientGroup.eq_one_iff]
    change (QuotientGroup.mk A : PSU3Five) ^ 15 = 1
    rw [← hg, pow_orderOf_eq_one]
  obtain ⟨c, hcMat, hc3⟩ := (mem_center_SU3_5_iff (A ^ 15)).mp hA15_mem
  have hA45 : A ^ 45 = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    change (A ^ 45).1.1 = 1
    have hpow : (A ^ 45).1.1 = ((A ^ 15).1.1) ^ 3 := by
      change (A.1.1) ^ 45 = ((A.1.1) ^ 15) ^ 3
      rw [← pow_mul]
    rw [hpow, hcMat, smul_pow, one_pow, hc3, one_smul]
  let U : SU3Five := A ^ 9
  let S : SU3Five := A ^ 5
  have hU5 : U ^ 5 = 1 := by
    change (A ^ 9) ^ 5 = 1
    rw [← pow_mul]
    exact hA45
  have hS3_eq : S ^ 3 = A ^ 15 := by
    change (A ^ 5) ^ 3 = A ^ 15
    rw [← pow_mul]
  have hSU : S * U = U * S := by
    change A ^ 5 * A ^ 9 = A ^ 9 * A ^ 5
    rw [← pow_add, ← pow_add, add_comm]
  have hU_not_center : U ∉ Subgroup.center SU3Five := by
    intro hUc
    have h9 : (QuotientGroup.mk A : PSU3Five) ^ 9 = 1 := by
      change (QuotientGroup.mk (A ^ 9) : PSU3Five) = 1
      rwa [QuotientGroup.eq_one_iff]
    have hdvd : 15 ∣ 9 := hg ▸ orderOf_dvd_of_pow_eq_one h9
    omega
  have hS_not_center : S ∉ Subgroup.center SU3Five := by
    intro hSc
    have h5 : (QuotientGroup.mk A : PSU3Five) ^ 5 = 1 := by
      change (QuotientGroup.mk (A ^ 5) : PSU3Five) = 1
      rwa [QuotientGroup.eq_one_iff]
    have hdvd : 15 ∣ 5 := hg ▸ orderOf_dvd_of_pow_eq_one h5
    omega
  let N : Matrix (Fin 3) (Fin 3) (GaloisField 5 2) := U.1.1 - 1
  have hN_ne : N ≠ 0 := by
    intro h0
    apply hU_not_center
    rw [mem_center_SU3_5_iff]
    exact ⟨1, by rw [one_smul]; exact sub_eq_zero.mp h0, one_pow 3⟩
  have hN5 : N ^ 5 = 0 := by
    have hU5m : U.1.1 ^ 5 = 1 := by
      have := congrArg (fun M : SU3Five ↦ M.1.1) hU5
      simpa using this
    have h5zero : (5 : GaloisField 5 2) = 0 := CharP.cast_eq_zero (GaloisField 5 2) 5
    have h10zero : (10 : GaloisField 5 2) = 0 := by
      calc
        (10 : GaloisField 5 2) = 2 * 5 := by ring
        _ = 0 := by rw [h5zero, mul_zero]
    have h5m : (5 : Matrix (Fin 3) (Fin 3) (GaloisField 5 2)) = 0 := by
      ext i j; by_cases h : i = j <;> simp [h, Matrix.ofNat_apply, h5zero]
    have h10m : (10 : Matrix (Fin 3) (Fin 3) (GaloisField 5 2)) = 0 := by
      ext i j; by_cases h : i = j <;> simp [h, Matrix.ofNat_apply, h10zero]
    calc
      N ^ 5 = U.1.1 ^ 5 - 5 * U.1.1 ^ 4 + 10 * U.1.1 ^ 3 - 10 * U.1.1 ^ 2 + 5 * U.1.1 - 1 := by
        dsimp only [N]
        noncomm_ring
      _ = 1 - 0 + 0 - 0 + 0 - 1 := by rw [hU5m, h5m, h10m]; simp
      _ = 0 := by simp
  have hN3 : N ^ 3 = 0 := cube_eq_zero_of_pow_five_eq_zero N hN5
  have hSN : S.1.1 * N = N * S.1.1 := by
    have hSUm : S.1.1 * U.1.1 = U.1.1 * S.1.1 := by
      have := congrArg (fun M : SU3Five ↦ M.1.1) hSU
      simpa using this
    simp [N, mul_sub, sub_mul, hSUm]
  have hS3m : S.1.1 ^ 3 = c • 1 := by
    calc
      S.1.1 ^ 3 = (S ^ 3).1.1 := by simp
      _ = (A ^ 15).1.1 := congrArg (fun M : SU3Five ↦ M.1.1) hS3_eq
      _ = c • 1 := hcMat
  have hgoal :
      ∃ α : GaloisField 5 2, α ≠ 0 ∧ α ^ 3 = c ∧ (S.1.1 - α • 1) ^ 3 = 0 := by
    by_cases hN2 : N ^ 2 ≠ 0
    · exact exists_eigen_of_nilp_sq_ne_zero S N c hc3 hN3 hN2 hSN hS3m
    · exact exists_eigen_of_nilp_sq_eq_zero U S N c hc3 rfl hN_ne (not_not.mp hN2) hSN hS3m
  obtain ⟨α, hα_ne, hα3, hT3⟩ := hgoal
  have hS_eq : S.1.1 = α • 1 := eq_smul_one_of_sub_cube_zero hα_ne (hα3.symm ▸ hS3m) hT3
  apply hS_not_center
  rw [mem_center_SU3_5_iff]
  have hα3_one : α ^ 3 = 1 := by
    have hdet : S.1.1.det = 1 := S.1.2
    rw [hS_eq, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one] at hdet
    exact hdet
  exact ⟨α, hS_eq, hα3_one⟩

/-- Under standard Lean axioms: if a finite group $K$ has an index-$2$ subgroup isomorphic to
$\mathrm{PSU}_3(5)$, then $K$ contains no element of order $15$. -/
theorem orderOf_ne_fifteen_of_index_two_psu3_5 {K : Type*} [Group K] [Finite K]
    (N : Subgroup K) (hidx : N.index = 2) (e : N ≃* PSU3Five) (x : K) :
    orderOf x ≠ 15 := by
  intro hx
  have hnorm : N.Normal := Subgroup.normal_of_index_eq_two hidx
  have hcardQ : Nat.card (K ⧸ N) = 2 := by
    rw [Subgroup.index_eq_card] at hidx
    exact hidx
  have hx2 : x ^ 2 ∈ N := by
    have : Fintype (K ⧸ N) := Fintype.ofFinite _
    rw [← QuotientGroup.eq_one_iff]
    change (QuotientGroup.mk x : K ⧸ N) ^ 2 = 1
    have hpow := pow_card_eq_one (x := (QuotientGroup.mk x : K ⧸ N))
    rwa [← Nat.card_eq_fintype_card, hcardQ] at hpow
  have hx_mem : x ∈ N := by
    have h16 : x ^ 16 = x := by
      rw [show (16 : ℕ) = 15 + 1 by rfl, pow_succ, ← hx, pow_orderOf_eq_one, one_mul]
    have hpow2 : (x ^ 2) ^ 8 = x := by
      rw [← pow_mul]
      exact h16
    rw [← hpow2]
    exact N.pow_mem hx2 8
  have hordN : orderOf (⟨x, hx_mem⟩ : N) = 15 := by
    rwa [Subgroup.orderOf_mk]
  have hordP : orderOf (e ⟨x, hx_mem⟩) = 15 := by
    rw [MulEquiv.orderOf_eq, hordN]
  exact orderOf_ne_fifteen_PSU3_5 (e ⟨x, hx_mem⟩) hordP

end PSU3Five

end PaperLib.SporadicMaximal
