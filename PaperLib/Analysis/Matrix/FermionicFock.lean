module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Finset.Sort

/-!
# Finite-Mode Fermionic Fock Space and Bogoliubov–de Gennes Operators

This module constructs the finite-mode fermionic Fock space operator algebra on
`Matrix (Finset ι) (Finset ι) ℂ` for a finite linearly ordered mode type `(ι : Type*)` under
standard Lean axioms: Jordan–Wigner signs, site and linear-combination ladder and occupation-number
operators, canonical anticommutation relations (CAR), diagonal field layers, Majorana and parity
operators, quadratic Bogoliubov–de Gennes (BdG) Hamiltonians and Nambu spinors, and subset
particle-hole unitary reflections.

## Main definitions

- `PaperLib.FermionicFock.jwSign`, `PaperLib.FermionicFock.annihilationOp`,
  `PaperLib.FermionicFock.creationOp`, `PaperLib.FermionicFock.numberOp`,
  `PaperLib.FermionicFock.totalNumberOp`: Jordan–Wigner signs and site ladder/number operators.
- `PaperLib.FermionicFock.modeCreationOp`, `PaperLib.FermionicFock.modeAnnihilationOp`,
  `PaperLib.FermionicFock.modeNumberOp`: linear-combination mode creation, annihilation, and number
  operators $a^\dagger(v)$, $a(v)$, and $n(v)$ for arbitrary $v : \iota \to \mathbb{C}$.
- `PaperLib.FermionicFock.fieldFactor` and `PaperLib.FermionicFock.fieldLayer`: single-mode and
  multi-mode diagonal external-field operators.
- `PaperLib.FermionicFock.majoranaOp` and `PaperLib.FermionicFock.fermionicParity`: Majorana
  generators and the fermionic parity involution.
- `PaperLib.FermionicFock.hoppingHam`, `PaperLib.FermionicFock.pairingHam`,
  `PaperLib.FermionicFock.quadHam`, `PaperLib.FermionicFock.nambuOp`,
  `PaperLib.FermionicFock.nambuAdjOp`, `PaperLib.FermionicFock.bdgMatrix`,
  `PaperLib.FermionicFock.bdgGamma`: quadratic BdG Hamiltonians, Nambu spinors, and grading
  matrices.
- `PaperLib.FermionicFock.particleHoleSingle` and `PaperLib.FermionicFock.particleHoleUnitary`:
  single-site and subset particle-hole unitary transformations.

## Main results

- `PaperLib.FermionicFock.annihilationOp_creationOp_anticomm` and
  `PaperLib.FermionicFock.modeAnnihilationOp_modeCreationOp_anticomm`: site and mode-vector
  canonical anticommutation relations.
- `PaperLib.FermionicFock.majoranaOp_anticomm`: Clifford anticommutation relations for Majorana
  operators.
- `PaperLib.FermionicFock.quadHam_eq_nambu` and
  `PaperLib.FermionicFock.bdgGamma_anticomm_bdgMatrix_posSemidef`: Nambu spinor expansion and BdG
  grading positivity.
- `PaperLib.FermionicFock.particleHoleUnitary_conj_annihilationOp`,
  `PaperLib.FermionicFock.particleHoleUnitary_conj_creationOp`, and
  `PaperLib.FermionicFock.particleHoleUnitary_univ_conj_modeCreationOp`: subset and global
  particle-hole conjugation laws.

## References

- P. Jordan and E. Wigner, *Über das Paulische Äquivalenzverbot*, Z. Phys. **47** (1928), 631–651,
  `doi:10.1007/BF01331938`.
- S. B. Bravyi and A. Yu. Kitaev, *Fermionic quantum computation*, Ann. Physics **298** (2002),
  210–226, `doi:10.1006/aphy.2002.6254`.
-/

public section

noncomputable section

namespace PaperLib.FermionicFock

open scoped ComplexOrder Matrix

/-! ### 1. Jordan–Wigner Signs -/

section JWSign
variable {ι : Type*} [LinearOrder ι]

/-- Jordan–Wigner sign `(-1)^|{x ∈ S : x < i}|` for inserting or removing mode `i` in `S`. -/
def jwSign (S : Finset ι) (i : ι) : ℂ := (-1 : ℂ) ^ (S.filter (· < i)).card

@[simp] theorem jwSign_empty (i : ι) : jwSign (∅ : Finset ι) i = 1 := by
  simp [jwSign]

/-- When `{x ∈ S : x < i}` has even cardinality, `PaperLib.FermionicFock.jwSign S i = 1`. -/
theorem jwSign_eq_one_of_even {S : Finset ι} {i : ι}
    (heven : Even (S.filter (· < i)).card) : jwSign S i = 1 := by
  rcases heven with ⟨k, hk⟩
  rw [jwSign, hk, ← two_mul, pow_mul]; norm_num

@[simp] theorem jwSign_sq (S : Finset ι) (i : ι) : jwSign S i ^ 2 = 1 := by
  rw [jwSign, ← pow_mul, mul_comm, pow_mul]; norm_num

@[simp] theorem jwSign_mul_jwSign (S : Finset ι) (i : ι) : jwSign S i * jwSign S i = 1 := by
  rw [← sq, jwSign_sq]

@[simp] theorem star_jwSign (S : Finset ι) (i : ι) : star (jwSign S i) = jwSign S i := by
  rw [jwSign, star_pow]; simp

@[simp] theorem jwSign_erase (S : Finset ι) (i j : ι) :
    jwSign (S.erase j) i = if j ∈ S ∧ j < i then -jwSign S i else jwSign S i := by
  rw [jwSign, jwSign]; split_ifs with h
  · have hf : (S.erase j).filter (· < i) = (S.filter (· < i)).erase j := by
      ext x; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
    rw [show (S.filter (· < i)).card = ((S.erase j).filter (· < i)).card + 1 by
      rw [hf, Finset.card_erase_add_one (Finset.mem_filter.mpr h)], pow_succ]; ring
  · rw [show (S.erase j).filter (· < i) = S.filter (· < i) by
      ext x; simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, hx⟩, hxi⟩ ↦ ⟨hx, hxi⟩,
        fun ⟨hx, hxi⟩ ↦ ⟨⟨by rintro rfl; exact h ⟨hx, hxi⟩, hx⟩, hxi⟩⟩]

@[simp] theorem jwSign_insert (S : Finset ι) (i j : ι) :
    jwSign (insert j S) i = if j ∉ S ∧ j < i then -jwSign S i else jwSign S i := by
  rw [jwSign, jwSign]; split_ifs with h
  · have hf : (insert j S).filter (· < i) = insert j (S.filter (· < i)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨hx, hxi⟩ ↦ hx.elim Or.inl (fun hs ↦ Or.inr ⟨hs, hxi⟩),
        fun hx ↦ hx.elim (fun he ↦ ⟨Or.inl he, he ▸ h.2⟩) (fun ⟨hs, hxi⟩ ↦ ⟨Or.inr hs, hxi⟩)⟩
    rw [hf, Finset.card_insert_of_notMem (by simp [Finset.mem_filter, h.1]), pow_succ]; ring
  · rw [show (insert j S).filter (· < i) = S.filter (· < i) by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨hx, hxi⟩ ↦ ⟨hx.elim (fun he ↦ by subst he; by_contra h'; exact h ⟨h', hxi⟩)
        id, hxi⟩, fun ⟨hx, hxi⟩ ↦ ⟨Or.inr hx, hxi⟩⟩]

end JWSign

/-! ### 2. Ladder Operators, Number Operators, CAR, and Field Layers -/

section LadderDefs
variable {ι : Type*} [LinearOrder ι]

/-- Fermionic annihilation operator `a_i` on the occupation-subset Fock basis `Finset ι`. -/
def annihilationOp (i : ι) : Matrix (Finset ι) (Finset ι) ℂ :=
  Matrix.of fun S T ↦ if i ∈ T ∧ S = T.erase i then jwSign T i else 0

/-- Matrix entry of `PaperLib.FermionicFock.annihilationOp i` at `(S, T)`. -/
theorem annihilationOp_apply (i : ι) (S T : Finset ι) :
    annihilationOp i S T = if i ∈ T ∧ S = T.erase i then jwSign T i else 0 := by
  rw [annihilationOp, Matrix.of_apply]

/-- Fermionic creation operator `a_i† = (a_i)ᴴ` on the occupation-subset Fock basis. -/
def creationOp (i : ι) : Matrix (Finset ι) (Finset ι) ℂ := (annihilationOp i)ᴴ

@[simp] theorem conjTranspose_annihilationOp (i : ι) : (annihilationOp i)ᴴ = creationOp i := by
  rfl

@[simp] theorem conjTranspose_creationOp (i : ι) : (creationOp i)ᴴ = annihilationOp i := by
  rw [creationOp, Matrix.conjTranspose_conjTranspose]

/-- Matrix entry of `PaperLib.FermionicFock.creationOp i` at `(S, T)`. -/
theorem creationOp_apply (i : ι) (S T : Finset ι) :
    creationOp i S T = if i ∉ T ∧ S = insert i T then jwSign T i else 0 := by
  rw [creationOp, Matrix.conjTranspose_apply, annihilationOp_apply]
  have hiff : (i ∈ S ∧ T = S.erase i) ↔ (i ∉ T ∧ S = insert i T) :=
    ⟨fun ⟨hiS, hT⟩ ↦ ⟨hT ▸ Finset.notMem_erase i S, (hT ▸ Finset.insert_erase hiS).symm⟩,
     fun ⟨hiT, hS⟩ ↦ ⟨hS ▸ Finset.mem_insert_self i T, (hS ▸ Finset.erase_insert hiT).symm⟩⟩
  by_cases h : i ∉ T ∧ S = insert i T
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (hiff.mpr h) hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), h.2, jwSign_insert]; simp [star_jwSign]
  · rw [ite_eq_right_iff.mpr (fun hn ↦ absurd (hiff.mp hn) h),
      ite_eq_right_iff.mpr (fun hn ↦ absurd hn h)]; simp

private lemma mul_annihilationOp_apply [Fintype ι] (M : Matrix (Finset ι) (Finset ι) ℂ) (j : ι)
    (S T : Finset ι) :
    (M * annihilationOp j) S T = if j ∈ T then M S (T.erase j) * jwSign T j else 0 := by
  rw [Matrix.mul_apply]; by_cases hj : j ∈ T
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h), Finset.sum_eq_single (T.erase j)]
    · simp [annihilationOp_apply, hj]
    · exact fun R _ hR ↦ by simp [annihilationOp_apply, hR]
    · exact fun hm ↦ (hm (Finset.mem_univ _)).elim
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
    exact Finset.sum_eq_zero fun R _ ↦ by simp [annihilationOp_apply, hj]

private lemma mul_creationOp_apply [Fintype ι] (M : Matrix (Finset ι) (Finset ι) ℂ) (j : ι)
    (S T : Finset ι) :
    (M * creationOp j) S T = if j ∉ T then M S (insert j T) * jwSign T j else 0 := by
  rw [Matrix.mul_apply]; by_cases hj : j ∉ T
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h), Finset.sum_eq_single (insert j T)]
    · simp [creationOp_apply, hj]
    · exact fun R _ hR ↦ by simp [creationOp_apply, hR]
    · exact fun hm ↦ (hm (Finset.mem_univ _)).elim
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
    exact Finset.sum_eq_zero fun R _ ↦ by simp [creationOp_apply, hj]

end LadderDefs

section NumberOps
variable {ι : Type*} [DecidableEq ι]

/-- Fermionic mode occupation number operator `n_i` diagonal in the occupation basis. -/
def numberOp (i : ι) : Matrix (Finset ι) (Finset ι) ℂ :=
  Matrix.diagonal fun S ↦ if i ∈ S then 1 else 0

/-- Diagonal representation of `PaperLib.FermionicFock.numberOp`. -/
theorem numberOp_eq_diagonal (i : ι) :
    numberOp i = Matrix.diagonal fun S ↦ if i ∈ S then 1 else 0 := by rfl

/-- Matrix entry of `PaperLib.FermionicFock.numberOp i` at `(S, T)`. -/
theorem numberOp_apply (i : ι) (S T : Finset ι) :
    numberOp i S T = if S = T ∧ i ∈ S then 1 else 0 := by
  rw [numberOp, Matrix.diagonal_apply]
  by_cases hST : S = T <;> by_cases hi : i ∈ S <;> simp [hST, hi]

@[simp] theorem numberOp_isHermitian (i : ι) : (numberOp i).IsHermitian := by
  rw [numberOp]
  exact Matrix.isHermitian_diagonal_of_self_adjoint _
    (funext fun _ ↦ by simp only [Pi.star_apply]; split_ifs <;> simp)

@[simp] theorem numberOp_posSemidef (i : ι) : (numberOp i).PosSemidef := by
  rw [numberOp, Matrix.posSemidef_diagonal_iff]; intro S; split_ifs <;> norm_num

@[simp] theorem numberOp_mul_self [Fintype ι] (i : ι) : numberOp i * numberOp i = numberOp i := by
  rw [numberOp, Matrix.diagonal_mul_diagonal]; congr 1; ext S; split_ifs <;> simp

/-- Occupation number operators on any two modes commute. -/
theorem numberOp_comm [Fintype ι] (i j : ι) :
    numberOp i * numberOp j = numberOp j * numberOp i := by
  rw [numberOp, numberOp, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; ext S; ring

end NumberOps

/-- Total fermionic particle number operator `N = ∑ i, n_i`. -/
def totalNumberOp (ι : Type*) [Fintype ι] [DecidableEq ι] : Matrix (Finset ι) (Finset ι) ℂ :=
  ∑ i : ι, numberOp i

/-- Explicit sum representation of `PaperLib.FermionicFock.totalNumberOp`. -/
theorem totalNumberOp_eq_sum (ι : Type*) [Fintype ι] [DecidableEq ι] :
    totalNumberOp ι = ∑ i : ι, numberOp i := by rfl

/-- Diagonal representation of `PaperLib.FermionicFock.totalNumberOp`. -/
theorem totalNumberOp_eq_diagonal (ι : Type*) [Fintype ι] [DecidableEq ι] :
    totalNumberOp ι = Matrix.diagonal fun S : Finset ι ↦ (S.card : ℂ) := by
  rw [totalNumberOp]; simp_rw [numberOp]; ext S T
  simp only [Matrix.sum_apply, Matrix.diagonal_apply]; split_ifs with h <;> [subst h; skip] <;> simp

@[simp] theorem totalNumberOp_isHermitian (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (totalNumberOp ι).IsHermitian := by
  rw [totalNumberOp_eq_diagonal]
  exact Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ by simp)

@[simp] theorem totalNumberOp_posSemidef (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (totalNumberOp ι).PosSemidef := by
  rw [totalNumberOp_eq_diagonal, Matrix.posSemidef_diagonal_iff]; exact fun _ ↦ Nat.cast_nonneg _

section FieldLayer
variable {ι : Type*} [DecidableEq ι]

/-- Single-mode diagonal field factor `1 - n_i + u_i n_i = diag(S ↦ if i ∈ S then u i else 1)`. -/
def fieldFactor (u : ι → ℂ) (i : ι) : Matrix (Finset ι) (Finset ι) ℂ :=
  1 - numberOp i + u i • numberOp i

/-- Unfolding formula `1 - n_i + u_i n_i` for `PaperLib.FermionicFock.fieldFactor`. -/
theorem fieldFactor_eq (u : ι → ℂ) (i : ι) :
    fieldFactor u i = 1 - numberOp i + u i • numberOp i := by rfl

/-- Diagonal representation of `PaperLib.FermionicFock.fieldFactor`. -/
theorem fieldFactor_eq_diagonal (u : ι → ℂ) (i : ι) :
    fieldFactor u i = Matrix.diagonal fun S ↦ if i ∈ S then u i else 1 := by
  rw [fieldFactor, numberOp]; ext S T
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.diagonal_apply, smul_eq_mul]; split_ifs <;> ring

/-- Single-mode field factors commute pairwise. -/
theorem fieldFactor_comm [Fintype ι] (u : ι → ℂ) (i j : ι) :
    fieldFactor u i * fieldFactor u j = fieldFactor u j * fieldFactor u i := by
  rw [fieldFactor_eq_diagonal, fieldFactor_eq_diagonal,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]; congr 1; ext S; ring

/-- Multi-mode diagonal field-layer operator `diag(S ↦ ∏ i ∈ S, u i)`. -/
def fieldLayer (u : ι → ℂ) : Matrix (Finset ι) (Finset ι) ℂ :=
  Matrix.diagonal fun S ↦ ∏ i ∈ S, u i

/-- Diagonal representation of `PaperLib.FermionicFock.fieldLayer`. -/
theorem fieldLayer_eq_diagonal (u : ι → ℂ) :
    fieldLayer u = Matrix.diagonal fun S ↦ ∏ i ∈ S, u i := by rfl

private lemma noncommProd_fieldFactor [Fintype ι] (u : ι → ℂ) (s : Finset ι)
    (hc : (s : Set ι).Pairwise (Function.onFun Commute (fieldFactor u))) :
    s.noncommProd (fieldFactor u) hc = Matrix.diagonal fun S ↦ ∏ i ∈ S ∩ s, u i := by
  induction s using Finset.cons_induction_on with
  | empty =>
    rw [Finset.noncommProd_empty]; ext S T; simp [Matrix.one_apply, Matrix.diagonal_apply]
  | cons a s ha ih =>
    rw [Finset.noncommProd_cons, ih _, fieldFactor_eq_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext S; by_cases hSa : a ∈ S
    · have hi : S ∩ Finset.cons a s ha = insert a (S ∩ s) := by
        ext x; simp only [Finset.mem_inter, Finset.mem_cons, Finset.mem_insert]
        exact ⟨fun ⟨hx, h⟩ ↦ h.elim Or.inl (fun hs ↦ Or.inr ⟨hx, hs⟩),
          fun h ↦ h.elim (fun he ↦ ⟨he ▸ hSa, Or.inl he⟩) (fun ⟨hx, hs⟩ ↦ ⟨hx, Or.inr hs⟩)⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hSa).elim), hi,
        Finset.prod_insert (fun h ↦ ha (Finset.mem_inter.mp h).2)]
    · have hi : S ∩ Finset.cons a s ha = S ∩ s := by
        ext x; simp only [Finset.mem_inter, Finset.mem_cons]
        exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, h.elim (fun he ↦ absurd (he ▸ hx) hSa) id⟩,
          fun ⟨hx, hs⟩ ↦ ⟨hx, Or.inr hs⟩⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hSa), hi, one_mul]

/-- `fieldLayer u` equals the `Finset.noncommProd` of `fieldFactor u` over `Finset.univ`. -/
theorem fieldLayer_eq_noncommProd [Fintype ι] (u : ι → ℂ) :
    fieldLayer u =
      Finset.univ.noncommProd (fieldFactor u) (fun _ _ _ _ _ ↦ fieldFactor_comm u _ _) := by
  have h := (noncommProd_fieldFactor u Finset.univ (fun _ _ _ _ _ ↦ fieldFactor_comm u _ _)).symm
  simp only [Finset.inter_univ] at h; rw [fieldLayer, ← h]

/-- `fieldLayer u` equals the ordered list product of `fieldFactor u` over `Fintype.equivFin ι`. -/
theorem fieldLayer_eq_prod_fieldFactor [Fintype ι] (u : ι → ℂ) :
    fieldLayer u = (List.ofFn fun k : Fin (Fintype.card ι) ↦
      fieldFactor u ((Fintype.equivFin ι).symm k)).prod := by
  let l : List ι := List.ofFn (Fintype.equivFin ι).symm
  have hnodup : l.Nodup := by
    simpa [l, List.ofFn_eq_map] using
      (List.nodup_finRange (Fintype.card ι)).map (Fintype.equivFin ι).symm.injective
  have hfin : l.toFinset = Finset.univ := by
    ext x; simp only [List.mem_toFinset, Finset.mem_univ, iff_true, l, List.mem_ofFn]
    exact ⟨Fintype.equivFin ι x, by simp⟩
  rw [show (List.ofFn fun k : Fin (Fintype.card ι) ↦
      fieldFactor u ((Fintype.equivFin ι).symm k)) = l.map (fieldFactor u) by
      simp [l, List.map_ofFn, Function.comp_def],
    ← Finset.noncommProd_toFinset l (fieldFactor u)
      (fun _ _ _ _ _ ↦ fieldFactor_comm u _ _) hnodup, fieldLayer_eq_noncommProd]
  exact Finset.noncommProd_congr hfin.symm (fun _ _ ↦ rfl) _

/-- Exponential representation `fieldFactor u i = exp(log(u i) • n_i)` when `u i ≠ 0`. -/
theorem fieldFactor_eq_exp_log [Fintype ι] {u : ι → ℂ} {i : ι} (hu : u i ≠ 0) :
    fieldFactor u i = NormedSpace.exp (Complex.log (u i) • numberOp i) := by
  rw [fieldFactor_eq_diagonal, numberOp, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1; ext S; simp only [Pi.smul_apply, smul_eq_mul, Pi.exp_def, ← Complex.exp_eq_exp_ℂ]
  split_ifs <;> simp [Complex.exp_log hu]

/-- Matrix exponential of `∑ i, c i • numberOp i` equals `fieldLayer (fun i ↦ exp(c i))`. -/
theorem exp_sum_smul_numberOp [Fintype ι] (c : ι → ℂ) :
    NormedSpace.exp (∑ i : ι, c i • numberOp i) = fieldLayer (fun i ↦ Complex.exp (c i)) := by
  have hsum : (∑ i : ι, c i • numberOp i) = Matrix.diagonal fun S : Finset ι ↦ ∑ i ∈ S, c i := by
    simp_rw [numberOp, ← Matrix.diagonal_smul]; ext S T
    simp only [Matrix.sum_apply, Matrix.diagonal_apply]
    split_ifs with h <;> [subst h; skip] <;> simp [Finset.sum_ite_mem]
  rw [hsum, Matrix.exp_diagonal, fieldLayer]
  congr 1; ext S; simp only [Pi.exp_def, ← Complex.exp_eq_exp_ℂ, Complex.exp_sum]

end FieldLayer

section CAR
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

@[simp] theorem creationOp_mul_annihilationOp (i : ι) :
    creationOp i * annihilationOp i = numberOp i := by
  ext S T; rw [mul_annihilationOp_apply, creationOp_apply, numberOp_apply]
  by_cases hT : i ∈ T
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hT h), Finset.insert_erase hT]
    by_cases hS : S = T <;> [subst hS; skip] <;> simp [*]
  · simp [hT, show ¬(S = T ∧ i ∈ S) from fun ⟨h, hi⟩ ↦ hT (h ▸ hi)]

@[simp] theorem annihilationOp_mul_creationOp (i : ι) :
    annihilationOp i * creationOp i = 1 - numberOp i := by
  ext S T; rw [mul_creationOp_apply, annihilationOp_apply, Matrix.sub_apply,
    Matrix.one_apply, numberOp_apply]
  by_cases hT : i ∉ T
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hT h), Finset.erase_insert hT]
    by_cases hS : S = T <;> [subst hS; skip] <;> simp [*]
  · have hT' : i ∈ T := not_not.mp hT
    by_cases hS : S = T
    · subst hS; simp [hT']
    · simp [hT, hS]

@[simp] theorem annihilationOp_mul_self (i : ι) : annihilationOp i * annihilationOp i = 0 := by
  ext S T; rw [mul_annihilationOp_apply, annihilationOp_apply]; by_cases hT : i ∈ T <;> simp [hT]

@[simp] theorem creationOp_mul_self (i : ι) : creationOp i * creationOp i = 0 := by
  rw [← Matrix.conjTranspose_inj, Matrix.conjTranspose_mul, Matrix.conjTranspose_zero,
    conjTranspose_creationOp, annihilationOp_mul_self]

private lemma annihilationOp_anticomm_of_lt {i j : ι} (hij : i < j) :
    annihilationOp i * annihilationOp j + annihilationOp j * annihilationOp i = 0 := by
  ext S T; rw [Matrix.add_apply, mul_annihilationOp_apply, mul_annihilationOp_apply,
    annihilationOp_apply, annihilationOp_apply, Matrix.zero_apply]
  have hne : i ≠ j := ne_of_lt hij
  by_cases hi : i ∈ T <;> by_cases hj : j ∈ T
  · have hrc : (T.erase i).erase j = (T.erase j).erase i := Finset.erase_right_comm
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h), ite_eq_left_iff.mpr (fun h ↦ absurd hi h), hrc]
    by_cases hS : S = (T.erase j).erase i
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨Finset.mem_erase.mpr ⟨hne, hi⟩, hS⟩ h),
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨Finset.mem_erase.mpr ⟨hne.symm, hj⟩, hS⟩ h),
        jwSign_erase, jwSign_erase, ite_eq_right_iff.mpr (fun h ↦ absurd h.2 (not_lt_of_gt hij)),
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hi, hij⟩ h)]; ring
    · simp [hS]
  · simp [hj, Finset.mem_erase]
  · simp [hi, Finset.mem_erase]
  · simp [hi, hj]

/-- Anticommutation relation `{a_i, a_j} = 0` for annihilation operators. -/
theorem annihilationOp_anticomm (i j : ι) :
    annihilationOp i * annihilationOp j + annihilationOp j * annihilationOp i = 0 := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact annihilationOp_anticomm_of_lt hij
  · simp [annihilationOp_mul_self]
  · rw [add_comm]; exact annihilationOp_anticomm_of_lt hij

/-- Anticommutation relation `{a_i†, a_j†} = 0` for creation operators. -/
theorem creationOp_anticomm (i j : ι) :
    creationOp i * creationOp j + creationOp j * creationOp i = 0 := by
  rw [← Matrix.conjTranspose_inj, Matrix.conjTranspose_add, Matrix.conjTranspose_zero]
  simp only [Matrix.conjTranspose_mul, conjTranspose_creationOp]
  rw [add_comm]; exact annihilationOp_anticomm i j

private lemma annihilationOp_creationOp_anticomm_of_lt {i j : ι} (hij : i < j) :
    annihilationOp i * creationOp j + creationOp j * annihilationOp i = 0 := by
  ext S T; rw [Matrix.add_apply, mul_creationOp_apply, mul_annihilationOp_apply,
    annihilationOp_apply, creationOp_apply, Matrix.zero_apply]
  have hne : i ≠ j := ne_of_lt hij
  by_cases hi : i ∈ T <;> by_cases hj : j ∉ T
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h), ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
      Finset.erase_insert_of_ne hne.symm]
    by_cases hS : S = insert j (T.erase i)
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨Finset.mem_insert_of_mem hi, hS⟩ h),
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨fun h' ↦ hj (Finset.mem_of_mem_erase h'), hS⟩ h),
        jwSign_insert, jwSign_erase, ite_eq_right_iff.mpr (fun h ↦ absurd h.2 (not_lt_of_gt hij)),
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hi, hij⟩ h)]; ring
    · simp [hS]
  · simp [hj, Finset.mem_erase, hne.symm]
  · simp [hi, Finset.mem_insert, hne]
  · simp [hi, hj]

/-- Canonical anticommutation relation `{a_i, a_j†} = δ_{i,j} 1`. -/
theorem annihilationOp_creationOp_anticomm (i j : ι) :
    annihilationOp i * creationOp j + creationOp j * annihilationOp i =
      if i = j then 1 else 0 := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_of_lt hij))]
    exact annihilationOp_creationOp_anticomm_of_lt hij
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), annihilationOp_mul_creationOp,
      creationOp_mul_annihilationOp]; abel
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_of_gt hij)), ← Matrix.conjTranspose_inj,
      Matrix.conjTranspose_add, Matrix.conjTranspose_zero]
    simp only [Matrix.conjTranspose_mul, conjTranspose_creationOp, conjTranspose_annihilationOp]
    exact annihilationOp_creationOp_anticomm_of_lt hij

@[simp] private lemma numberOp_mul_annihilationOp_self (i : ι) :
    numberOp i * annihilationOp i = 0 := by
  rw [← creationOp_mul_annihilationOp, Matrix.mul_assoc, annihilationOp_mul_self, Matrix.mul_zero]

@[simp] private lemma annihilationOp_mul_numberOp_self (i : ι) :
    annihilationOp i * numberOp i = annihilationOp i := by
  rw [← creationOp_mul_annihilationOp, ← Matrix.mul_assoc, annihilationOp_mul_creationOp,
    sub_mul, Matrix.one_mul, numberOp_mul_annihilationOp_self, sub_zero]

@[simp] private lemma numberOp_mul_creationOp_self (i : ι) :
    numberOp i * creationOp i = creationOp i := by
  rw [← Matrix.conjTranspose_inj, Matrix.conjTranspose_mul, (numberOp_isHermitian i).eq,
    conjTranspose_creationOp, annihilationOp_mul_numberOp_self]

@[simp] private lemma creationOp_mul_numberOp_self (i : ι) :
    creationOp i * numberOp i = 0 := by
  rw [← Matrix.conjTranspose_inj, Matrix.conjTranspose_mul, (numberOp_isHermitian i).eq,
    conjTranspose_creationOp, numberOp_mul_annihilationOp_self, Matrix.conjTranspose_zero]

end CAR

/-! ### 3. Linear-Combination Mode Ladder and Number Operators -/

section ModeOps
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Linear-combination creation operator $a^\dagger(v) = \sum_i v_i a_i^\dagger$ for
`v : ι → ℂ`. -/
def modeCreationOp (v : ι → ℂ) : Matrix (Finset ι) (Finset ι) ℂ :=
  ∑ i : ι, v i • creationOp i

/-- Explicit sum representation of `PaperLib.FermionicFock.modeCreationOp`. -/
theorem modeCreationOp_eq_sum (v : ι → ℂ) :
    modeCreationOp v = ∑ i : ι, v i • creationOp i := by rfl

/-- Linear-combination annihilation operator $a(v) = \sum_i \overline{v_i} a_i$ for
`v : ι → ℂ`. -/
def modeAnnihilationOp (v : ι → ℂ) : Matrix (Finset ι) (Finset ι) ℂ :=
  ∑ i : ι, star (v i) • annihilationOp i

/-- Explicit sum representation of `PaperLib.FermionicFock.modeAnnihilationOp`. -/
theorem modeAnnihilationOp_eq_sum (v : ι → ℂ) :
    modeAnnihilationOp v = ∑ i : ι, star (v i) • annihilationOp i := by rfl

/-- Linear-combination mode number operator $n(v) = a^\dagger(v) a(v)$ for `v : ι → ℂ`. -/
def modeNumberOp (v : ι → ℂ) : Matrix (Finset ι) (Finset ι) ℂ :=
  modeCreationOp v * modeAnnihilationOp v

/-- Unfolding formula `modeCreationOp v * modeAnnihilationOp v` for `modeNumberOp v`. -/
theorem modeNumberOp_eq_mul (v : ι → ℂ) :
    modeNumberOp v = modeCreationOp v * modeAnnihilationOp v := by rfl

@[simp] theorem modeCreationOp_zero :
    modeCreationOp (0 : ι → ℂ) = 0 := by simp [modeCreationOp]

@[simp] theorem modeAnnihilationOp_zero :
    modeAnnihilationOp (0 : ι → ℂ) = 0 := by simp [modeAnnihilationOp]

@[simp] theorem modeNumberOp_zero :
    modeNumberOp (0 : ι → ℂ) = 0 := by simp [modeNumberOp]

/-- `modeCreationOp` is additive in the mode vector. -/
theorem modeCreationOp_add (v w : ι → ℂ) :
    modeCreationOp (v + w) = modeCreationOp v + modeCreationOp w := by
  simp [modeCreationOp, add_smul, Finset.sum_add_distrib]

/-- `modeCreationOp` is `ℂ`-homogeneous in the mode vector. -/
theorem modeCreationOp_smul (c : ℂ) (v : ι → ℂ) :
    modeCreationOp (c • v) = c • modeCreationOp v := by
  simp [modeCreationOp, mul_smul, Finset.smul_sum]

/-- `modeAnnihilationOp` is additive in the mode vector. -/
theorem modeAnnihilationOp_add (v w : ι → ℂ) :
    modeAnnihilationOp (v + w) = modeAnnihilationOp v + modeAnnihilationOp w := by
  simp [modeAnnihilationOp, add_smul, Finset.sum_add_distrib]

/-- `modeAnnihilationOp` is conjugate-homogeneous (`star c`) in the mode vector. -/
theorem modeAnnihilationOp_smul (c : ℂ) (v : ι → ℂ) :
    modeAnnihilationOp (c • v) = star c • modeAnnihilationOp v := by
  simp [modeAnnihilationOp, mul_smul, Finset.smul_sum]

@[simp] theorem conjTranspose_modeCreationOp (v : ι → ℂ) :
    (modeCreationOp v)ᴴ = modeAnnihilationOp v := by
  simp [modeCreationOp, modeAnnihilationOp, Matrix.conjTranspose_sum]

@[simp] theorem conjTranspose_modeAnnihilationOp (v : ι → ℂ) :
    (modeAnnihilationOp v)ᴴ = modeCreationOp v := by
  rw [← conjTranspose_modeCreationOp, Matrix.conjTranspose_conjTranspose]

@[simp] theorem modeNumberOp_isHermitian (v : ι → ℂ) : (modeNumberOp v).IsHermitian := by
  rw [modeNumberOp, Matrix.IsHermitian, Matrix.conjTranspose_mul,
    conjTranspose_modeAnnihilationOp, conjTranspose_modeCreationOp]

/-- `modeNumberOp v` is positive semidefinite as `Aᴴ * A` for `A = modeAnnihilationOp v`. -/
theorem modeNumberOp_posSemidef (v : ι → ℂ) : (modeNumberOp v).PosSemidef := by
  rw [modeNumberOp, ← conjTranspose_modeAnnihilationOp]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- On a standard basis vector `Pi.single i 1`, `modeCreationOp` recovers `creationOp i`. -/
@[simp] theorem modeCreationOp_single (i : ι) :
    modeCreationOp (Pi.single i (1 : ℂ)) = creationOp i := by
  simp [modeCreationOp, Pi.single_apply]

/-- On a standard basis vector `Pi.single i 1`, `modeAnnihilationOp` recovers `annihilationOp i`. -/
@[simp] theorem modeAnnihilationOp_single (i : ι) :
    modeAnnihilationOp (Pi.single i (1 : ℂ)) = annihilationOp i := by
  simp [modeAnnihilationOp, Pi.single_apply]

/-- On a standard basis vector `Pi.single i 1`, `modeNumberOp` recovers `numberOp i`. -/
@[simp] theorem modeNumberOp_single (i : ι) :
    modeNumberOp (Pi.single i (1 : ℂ)) = numberOp i := by
  simp [modeNumberOp]

private lemma sum_smul_anticomm (c d : ι → ℂ)
    (X Y : ι → Matrix (Finset ι) (Finset ι) ℂ) :
    (∑ i, c i • X i) * (∑ j, d j • Y j) + (∑ j, d j • Y j) * (∑ i, c i • X i) =
      ∑ i, ∑ j, (c i * d j) • (X i * Y j + Y j * X i) := by
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Finset.smul_sum,
    smul_smul]
  conv_lhs => arg 1; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm (d j) (c i), smul_add]

/-- Anticommutation relation `{a(v), a(w)} = 0` for mode annihilation operators. -/
theorem modeAnnihilationOp_anticomm (v w : ι → ℂ) :
    modeAnnihilationOp v * modeAnnihilationOp w +
      modeAnnihilationOp w * modeAnnihilationOp v = 0 := by
  rw [modeAnnihilationOp, modeAnnihilationOp, sum_smul_anticomm]
  simp [annihilationOp_anticomm]

/-- Anticommutation relation `{a†(v), a†(w)} = 0` for mode creation operators. -/
theorem modeCreationOp_anticomm (v w : ι → ℂ) :
    modeCreationOp v * modeCreationOp w + modeCreationOp w * modeCreationOp v = 0 := by
  rw [modeCreationOp, modeCreationOp, sum_smul_anticomm]
  simp [creationOp_anticomm]

/-- Canonical anticommutation relation `{a(v), a†(w)} = (star v ⬝ᵥ w) • 1` for mode operators. -/
theorem modeAnnihilationOp_modeCreationOp_anticomm (v w : ι → ℂ) :
    modeAnnihilationOp v * modeCreationOp w +
      modeCreationOp w * modeAnnihilationOp v = (star v ⬝ᵥ w) • 1 := by
  rw [modeAnnihilationOp, modeCreationOp, sum_smul_anticomm]
  simp [annihilationOp_creationOp_anticomm, dotProduct, Finset.sum_smul]

@[simp] theorem modeCreationOp_mul_self (v : ι → ℂ) :
    modeCreationOp v * modeCreationOp v = 0 := by
  have h := modeCreationOp_anticomm v v
  rw [← two_smul ℂ] at h
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

@[simp] theorem modeAnnihilationOp_mul_self (v : ι → ℂ) :
    modeAnnihilationOp v * modeAnnihilationOp v = 0 := by
  have h := modeAnnihilationOp_anticomm v v
  rw [← two_smul ℂ] at h
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

/-- Reordering `a(v) * a†(w)` via the inner product `star v ⬝ᵥ w`. -/
theorem modeAnnihilationOp_mul_modeCreationOp (v w : ι → ℂ) :
    modeAnnihilationOp v * modeCreationOp w =
      (star v ⬝ᵥ w) • 1 - modeCreationOp w * modeAnnihilationOp v :=
  eq_sub_of_add_eq (modeAnnihilationOp_modeCreationOp_anticomm v w)

/-- Projector relation `n(v)^2 = (star v ⬝ᵥ v) • n(v)` for mode number operators. -/
theorem modeNumberOp_mul_self (v : ι → ℂ) :
    modeNumberOp v * modeNumberOp v = (star v ⬝ᵥ v) • modeNumberOp v := by
  calc modeNumberOp v * modeNumberOp v
      = modeCreationOp v * (modeAnnihilationOp v * modeCreationOp v) * modeAnnihilationOp v := by
        simp [modeNumberOp, mul_assoc]
    _ = modeCreationOp v * ((star v ⬝ᵥ v) • 1 - modeCreationOp v * modeAnnihilationOp v) *
          modeAnnihilationOp v := by rw [modeAnnihilationOp_mul_modeCreationOp]
    _ = (star v ⬝ᵥ v) • modeNumberOp v := by
        simp [modeNumberOp, mul_sub, ← mul_assoc]

/-- Orthogonal mode number operators commute (`star v ⬝ᵥ w = 0 → n(v) n(w) = n(w) n(v)`). -/
theorem modeNumberOp_comm_of_ortho {v w : ι → ℂ} (hvw : star v ⬝ᵥ w = 0) :
    modeNumberOp v * modeNumberOp w = modeNumberOp w * modeNumberOp v := by
  have hwv : star w ⬝ᵥ v = 0 := by
    have h := congrArg star hvw
    simpa [dotProduct, mul_comm] using h
  have hav_cw : modeAnnihilationOp v * modeCreationOp w =
      -(modeCreationOp w * modeAnnihilationOp v) := by
    simpa [hvw] using modeAnnihilationOp_mul_modeCreationOp v w
  have hcv_aw : modeCreationOp v * modeAnnihilationOp w =
      -(modeAnnihilationOp w * modeCreationOp v) := by
    have h := modeAnnihilationOp_mul_modeCreationOp w v
    rw [hwv, zero_smul, zero_sub] at h
    exact neg_eq_iff_eq_neg.mp h.symm
  have hav_aw : modeAnnihilationOp v * modeAnnihilationOp w =
      -(modeAnnihilationOp w * modeAnnihilationOp v) :=
    eq_neg_of_add_eq_zero_left (modeAnnihilationOp_anticomm v w)
  have hcv_cw : modeCreationOp v * modeCreationOp w =
      -(modeCreationOp w * modeCreationOp v) :=
    eq_neg_of_add_eq_zero_left (modeCreationOp_anticomm v w)
  calc modeNumberOp v * modeNumberOp w
      = modeCreationOp v * (modeAnnihilationOp v * modeCreationOp w) * modeAnnihilationOp w := by
        simp [modeNumberOp, mul_assoc]
    _ = -((modeCreationOp v * modeCreationOp w) *
          (modeAnnihilationOp v * modeAnnihilationOp w)) := by
        rw [hav_cw]; simp [mul_assoc]
    _ = -((modeCreationOp w * modeCreationOp v) *
          (modeAnnihilationOp w * modeAnnihilationOp v)) := by
        rw [hcv_cw, hav_aw]; simp
    _ = -(modeCreationOp w * (modeCreationOp v * modeAnnihilationOp w) *
          modeAnnihilationOp v) := by
        simp [mul_assoc]
    _ = modeNumberOp w * modeNumberOp v := by
        rw [hcv_aw]; simp [modeNumberOp, mul_assoc]

end ModeOps

/-! ### 4. Majorana Operators and Fermionic Parity -/

section MajoranaAndParity
variable {ι : Type*} [LinearOrder ι]

/-- Majorana operator `γ_{i,0} = a_i† + a_i` (`false`) and `γ_{i,1} = i(a_i† - a_i)` (`true`). -/
def majoranaOp (a : ι × Bool) : Matrix (Finset ι) (Finset ι) ℂ :=
  match a.2 with
  | false => creationOp a.1 + annihilationOp a.1
  | true => Complex.I • (creationOp a.1 - annihilationOp a.1)

@[simp] theorem majoranaOp_false (i : ι) :
    majoranaOp (i, false) = creationOp i + annihilationOp i := by rfl

@[simp] theorem majoranaOp_true (i : ι) :
    majoranaOp (i, true) = Complex.I • (creationOp i - annihilationOp i) := by rfl

@[simp] theorem majoranaOp_isHermitian (a : ι × Bool) : (majoranaOp a).IsHermitian := by
  rcases a with ⟨i, b⟩; cases b
  · rw [majoranaOp_false, Matrix.IsHermitian, Matrix.conjTranspose_add, conjTranspose_creationOp,
      conjTranspose_annihilationOp, add_comm]
  · rw [majoranaOp_true, Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_I, Matrix.conjTranspose_sub, conjTranspose_creationOp,
      conjTranspose_annihilationOp, neg_smul, ← smul_neg, neg_sub]

@[simp] theorem majoranaOp_mul_self [Fintype ι] (a : ι × Bool) :
    majoranaOp a * majoranaOp a = 1 := by
  rcases a with ⟨i, b⟩; cases b
  · rw [majoranaOp_false, show (creationOp i + annihilationOp i) *
      (creationOp i + annihilationOp i) = creationOp i * creationOp i +
      (creationOp i * annihilationOp i + annihilationOp i * creationOp i) +
      annihilationOp i * annihilationOp i by noncomm_ring, creationOp_mul_self,
      annihilationOp_mul_self, creationOp_mul_annihilationOp, annihilationOp_mul_creationOp]; abel
  · rw [majoranaOp_true, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I,
      show (creationOp i - annihilationOp i) * (creationOp i - annihilationOp i) =
      creationOp i * creationOp i - (creationOp i * annihilationOp i +
      annihilationOp i * creationOp i) + annihilationOp i * annihilationOp i by noncomm_ring,
      creationOp_mul_self, annihilationOp_mul_self, creationOp_mul_annihilationOp,
      annihilationOp_mul_creationOp]; simp

private lemma ladder_pm_anticomm [Fintype ι] {i j : ι} (hij : i ≠ j) (s₁ s₂ : ℂ) :
    (creationOp i + s₁ • annihilationOp i) * (creationOp j + s₂ • annihilationOp j) +
      (creationOp j + s₂ • annihilationOp j) * (creationOp i + s₁ • annihilationOp i) = 0 := by
  have hac : annihilationOp i * creationOp j + creationOp j * annihilationOp i = 0 := by
    simpa [hij] using annihilationOp_creationOp_anticomm i j
  have hca : creationOp i * annihilationOp j + annihilationOp j * creationOp i = 0 := by
    simpa [hij.symm, add_comm] using annihilationOp_creationOp_anticomm j i
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  calc _ = (creationOp i * creationOp j + creationOp j * creationOp i) +
          s₂ • (creationOp i * annihilationOp j + annihilationOp j * creationOp i) +
          s₁ • (annihilationOp i * creationOp j + creationOp j * annihilationOp i) +
          (s₁ * s₂) •
            (annihilationOp i * annihilationOp j + annihilationOp j * annihilationOp i) :=
        by simp only [smul_add, mul_comm s₂ s₁]; abel
    _ = 0 := by rw [creationOp_anticomm, hca, hac, annihilationOp_anticomm]; simp

/-- Distinct Majorana operators anticommute (`a ≠ b → γ_a γ_b + γ_b γ_a = 0`). -/
theorem majoranaOp_anticomm [Fintype ι] {a b : ι × Bool} (hab : a ≠ b) :
    majoranaOp a * majoranaOp b + majoranaOp b * majoranaOp a = 0 := by
  rcases a with ⟨i, ba⟩; rcases b with ⟨j, bb⟩; by_cases hij : i = j
  · subst hij
    have hsub : (creationOp i + annihilationOp i) * (creationOp i - annihilationOp i) +
        (creationOp i - annihilationOp i) * (creationOp i + annihilationOp i) = 0 := by
      rw [show (creationOp i + annihilationOp i) * (creationOp i - annihilationOp i) +
        (creationOp i - annihilationOp i) * (creationOp i + annihilationOp i) =
        2 * (creationOp i * creationOp i - annihilationOp i * annihilationOp i) by noncomm_ring,
        creationOp_mul_self, annihilationOp_mul_self, sub_self, mul_zero]
    cases ba <;> cases bb
    · exact absurd rfl hab
    · simp only [majoranaOp_false, majoranaOp_true, Matrix.mul_smul, Matrix.smul_mul,
        ← smul_add, hsub, smul_zero]
    · simp only [majoranaOp_true, majoranaOp_false, Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
      rw [add_comm ((creationOp i - annihilationOp i) * _), hsub, smul_zero]
    · exact absurd rfl hab
  · cases ba <;> cases bb
    · simpa [majoranaOp_false] using ladder_pm_anticomm hij 1 1
    · simpa [majoranaOp_false, majoranaOp_true, sub_eq_add_neg, neg_one_smul,
        Matrix.mul_smul, Matrix.smul_mul, ← smul_add] using ladder_pm_anticomm hij 1 (-1)
    · simpa [majoranaOp_true, majoranaOp_false, sub_eq_add_neg, neg_one_smul,
        Matrix.mul_smul, Matrix.smul_mul, ← smul_add] using ladder_pm_anticomm hij (-1) 1
    · simpa [majoranaOp_true, sub_eq_add_neg, neg_one_smul,
        Matrix.mul_smul, Matrix.smul_mul, ← smul_add] using ladder_pm_anticomm hij (-1) (-1)

end MajoranaAndParity

section FermionicParity

/-- Fermionic parity operator `P = diag(S ↦ (-1)^|S|)` on the occupation-subset Fock space. -/
def fermionicParity (ι : Type*) [DecidableEq ι] : Matrix (Finset ι) (Finset ι) ℂ :=
  Matrix.diagonal fun S ↦ (-1 : ℂ) ^ S.card

/-- Matrix entry of `PaperLib.FermionicFock.fermionicParity ι` at `(S, T)`. -/
theorem fermionicParity_apply {ι : Type*} [DecidableEq ι] (S T : Finset ι) :
    fermionicParity ι S T = if S = T then (-1 : ℂ) ^ S.card else 0 := by
  rw [fermionicParity, Matrix.diagonal_apply]

@[simp] theorem fermionicParity_isHermitian (ι : Type*) [DecidableEq ι] :
    (fermionicParity ι).IsHermitian := by
  rw [fermionicParity]
  exact Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ by simp)

@[simp] theorem fermionicParity_mul_self (ι : Type*) [Fintype ι] [DecidableEq ι] :
    fermionicParity ι * fermionicParity ι = 1 := by
  rw [fermionicParity, Matrix.diagonal_mul_diagonal]
  ext S T; simp only [Matrix.diagonal_apply, Matrix.one_apply]; split_ifs
  · rw [← sq, ← pow_mul, mul_comm, pow_mul]; norm_num
  · rfl

@[simp] theorem fermionicParity_sq (ι : Type*) [Fintype ι] [DecidableEq ι] :
    fermionicParity ι ^ 2 = 1 := by rw [sq, fermionicParity_mul_self]

/-- `fermionicParity` anticommutes with `annihilationOp i` (`P * a_i = -a_i * P`). -/
theorem fermionicParity_mul_annihilationOp {ι : Type*} [Fintype ι] [LinearOrder ι] (i : ι) :
    fermionicParity ι * annihilationOp i = -(annihilationOp i * fermionicParity ι) := by
  ext S T; rw [Matrix.neg_apply, fermionicParity, Matrix.diagonal_mul, Matrix.mul_diagonal,
    annihilationOp_apply]
  split_ifs with h
  · rw [show T.card = S.card + 1 by rw [h.2, Finset.card_erase_add_one h.1], pow_succ]; ring
  · simp

/-- `annihilationOp i` anticommutes with `fermionicParity` (`a_i * P = -P * a_i`). -/
theorem annihilationOp_mul_fermionicParity {ι : Type*} [Fintype ι] [LinearOrder ι] (i : ι) :
    annihilationOp i * fermionicParity ι = -(fermionicParity ι * annihilationOp i) :=
  neg_eq_iff_eq_neg.mp (fermionicParity_mul_annihilationOp i).symm

/-- `fermionicParity` anticommutes with `creationOp i` (`P * a_i† = -a_i† * P`). -/
theorem fermionicParity_mul_creationOp {ι : Type*} [Fintype ι] [LinearOrder ι] (i : ι) :
    fermionicParity ι * creationOp i = -(creationOp i * fermionicParity ι) := by
  rw [← Matrix.conjTranspose_inj, Matrix.conjTranspose_mul, Matrix.conjTranspose_neg,
    Matrix.conjTranspose_mul, (fermionicParity_isHermitian ι).eq, conjTranspose_creationOp,
    annihilationOp_mul_fermionicParity]

/-- `creationOp i` anticommutes with `fermionicParity` (`a_i† * P = -P * a_i†`). -/
theorem creationOp_mul_fermionicParity {ι : Type*} [Fintype ι] [LinearOrder ι] (i : ι) :
    creationOp i * fermionicParity ι = -(fermionicParity ι * creationOp i) :=
  neg_eq_iff_eq_neg.mp (fermionicParity_mul_creationOp i).symm

private lemma fermionicParity_mul_numberOp {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    fermionicParity ι * numberOp i = numberOp i * fermionicParity ι := by
  rw [fermionicParity, numberOp, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; ext S; ring

end FermionicParity

/-! ### 5. Quadratic Hamiltonians, BdG Matrix, and Nambu Spinors -/

section HamiltoniansAndBdG
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Quadratic fermionic hopping Hamiltonian `∑ i j, A i j • (a_i† a_j)`. -/
def hoppingHam (A : Matrix ι ι ℂ) : Matrix (Finset ι) (Finset ι) ℂ :=
  ∑ i, ∑ j, A i j • (creationOp i * annihilationOp j)

/-- Explicit sum representation of `PaperLib.FermionicFock.hoppingHam`. -/
theorem hoppingHam_eq_sum (A : Matrix ι ι ℂ) :
    hoppingHam A = ∑ i, ∑ j, A i j • (creationOp i * annihilationOp j) := by rfl

/-- Quadratic pairing Hamiltonian `(1/2) ∑ i j, (B i j • a_i† a_j† + star (B i j) • a_j a_i)`. -/
def pairingHam (B : Matrix ι ι ℂ) : Matrix (Finset ι) (Finset ι) ℂ :=
  (1 / 2 : ℂ) • ∑ i, ∑ j,
    (B i j • (creationOp i * creationOp j) + star (B i j) • (annihilationOp j * annihilationOp i))

/-- Explicit sum representation of `PaperLib.FermionicFock.pairingHam`. -/
theorem pairingHam_eq_sum (B : Matrix ι ι ℂ) :
    pairingHam B = (1 / 2 : ℂ) • ∑ i, ∑ j, (B i j • (creationOp i * creationOp j) +
      star (B i j) • (annihilationOp j * annihilationOp i)) := by rfl

/-- Total quadratic fermionic Hamiltonian `hoppingHam A + pairingHam B`. -/
def quadHam (A B : Matrix ι ι ℂ) : Matrix (Finset ι) (Finset ι) ℂ := hoppingHam A + pairingHam B

/-- Decomposition `quadHam A B = hoppingHam A + pairingHam B`. -/
theorem quadHam_eq_add (A B : Matrix ι ι ℂ) :
    quadHam A B = hoppingHam A + pairingHam B := by rfl

/-- `hoppingHam A` is Hermitian whenever `A` is Hermitian. -/
theorem hoppingHam_isHermitian {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (hoppingHam A).IsHermitian := by
  rw [hoppingHam, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  simp_rw [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    conjTranspose_annihilationOp, conjTranspose_creationOp]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hA.apply j i]

@[simp] theorem pairingHam_isHermitian (B : Matrix ι ι ℂ) : (pairingHam B).IsHermitian := by
  rw [pairingHam, Matrix.IsHermitian, Matrix.conjTranspose_smul,
    show star (1 / 2 : ℂ) = (1 / 2 : ℂ) by norm_num]
  congr 1; rw [Matrix.conjTranspose_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.conjTranspose_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    conjTranspose_creationOp, conjTranspose_annihilationOp, star_star, add_comm]

/-- `quadHam A B` is Hermitian whenever `A` is Hermitian. -/
theorem quadHam_isHermitian {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (B : Matrix ι ι ℂ) :
    (quadHam A B).IsHermitian := (hoppingHam_isHermitian hA).add (pairingHam_isHermitian B)

end HamiltoniansAndBdG

section Nambu
variable {ι : Type*} [LinearOrder ι]

/-- Nambu spinor annihilation/creation operator `Ψ_μ`: `a_i` on `inl i` and `a_i†` on `inr i`. -/
def nambuOp (a : ι ⊕ ι) : Matrix (Finset ι) (Finset ι) ℂ := Sum.elim annihilationOp creationOp a

@[simp] theorem nambuOp_inl (i : ι) : nambuOp (Sum.inl i) = annihilationOp i := by rfl

@[simp] theorem nambuOp_inr (i : ι) : nambuOp (Sum.inr i) = creationOp i := by rfl

/-- Adjoint Nambu spinor operator `Ψ_μ† = (Ψ_μ)ᴴ`: `a_i†` on `inl i` and `a_i` on `inr i`. -/
def nambuAdjOp (a : ι ⊕ ι) : Matrix (Finset ι) (Finset ι) ℂ := (nambuOp a)ᴴ

@[simp] theorem nambuAdjOp_inl (i : ι) : nambuAdjOp (Sum.inl i) = creationOp i := by rfl

@[simp] theorem nambuAdjOp_inr (i : ι) : nambuAdjOp (Sum.inr i) = annihilationOp i := by
  rw [nambuAdjOp, nambuOp_inr, conjTranspose_creationOp]

/-- `nambuAdjOp` equals `Sum.elim creationOp annihilationOp`. -/
theorem nambuAdjOp_eq_elim : (nambuAdjOp (ι := ι)) = Sum.elim creationOp annihilationOp := by
  ext (i | i) S T <;> simp

end Nambu

section BdGMatrix
variable {ι : Type*}

/-- Bogoliubov–de Gennes single-particle matrix `fromBlocks A B Bᴴ (-A.map star)`. -/
def bdgMatrix (A B : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  Matrix.fromBlocks A B Bᴴ (-A.map star)

/-- Block-matrix decomposition of `PaperLib.FermionicFock.bdgMatrix`. -/
theorem bdgMatrix_eq_fromBlocks (A B : Matrix ι ι ℂ) :
    bdgMatrix A B = Matrix.fromBlocks A B Bᴴ (-A.map star) := by rfl

@[simp] theorem bdgMatrix_apply_inl_inl (A B : Matrix ι ι ℂ) (i j : ι) :
    bdgMatrix A B (Sum.inl i) (Sum.inl j) = A i j := by rfl

@[simp] theorem bdgMatrix_apply_inl_inr (A B : Matrix ι ι ℂ) (i j : ι) :
    bdgMatrix A B (Sum.inl i) (Sum.inr j) = B i j := by rfl

@[simp] theorem bdgMatrix_apply_inr_inl (A B : Matrix ι ι ℂ) (i j : ι) :
    bdgMatrix A B (Sum.inr i) (Sum.inl j) = star (B j i) := by rfl

@[simp] theorem bdgMatrix_apply_inr_inr (A B : Matrix ι ι ℂ) (i j : ι) :
    bdgMatrix A B (Sum.inr i) (Sum.inr j) = -star (A i j) := by rfl

/-- `bdgMatrix A B` is Hermitian whenever `A` is Hermitian. -/
theorem bdgMatrix_isHermitian {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (B : Matrix ι ι ℂ) :
    (bdgMatrix A B).IsHermitian := by
  rw [bdgMatrix, Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_conjTranspose, hA.eq, Matrix.conjTranspose_neg,
    show (A.map star)ᴴ = A.map star by
      ext i j; simp only [Matrix.conjTranspose_apply, Matrix.map_apply, star_star]
      exact (hA.apply j i).symm]

/-- `bdgMatrix A B` is Hermitian if and only if `A` is Hermitian. -/
theorem bdgMatrix_isHermitian_iff (A B : Matrix ι ι ℂ) :
    (bdgMatrix A B).IsHermitian ↔ A.IsHermitian := by
  refine ⟨fun h ↦ ?_, fun h ↦ bdgMatrix_isHermitian h B⟩
  ext i j; simpa using congr_fun (congr_fun h (Sum.inl i)) (Sum.inl j)

/-- BdG particle-hole grading involution `Γ = fromBlocks 1 0 0 (-1)` on `ι ⊕ ι`. -/
def bdgGamma (ι : Type*) [DecidableEq ι] : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  Matrix.fromBlocks (1 : Matrix ι ι ℂ) 0 0 (-1 : Matrix ι ι ℂ)

/-- Block-matrix decomposition of `PaperLib.FermionicFock.bdgGamma`. -/
theorem bdgGamma_eq_fromBlocks (ι : Type*) [DecidableEq ι] :
    bdgGamma ι = Matrix.fromBlocks (1 : Matrix ι ι ℂ) 0 0 (-1 : Matrix ι ι ℂ) := by rfl

@[simp] theorem bdgGamma_isHermitian (ι : Type*) [DecidableEq ι] : (bdgGamma ι).IsHermitian := by
  rw [bdgGamma, Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one,
    Matrix.conjTranspose_zero, Matrix.conjTranspose_neg, Matrix.conjTranspose_one]

@[simp] theorem bdgGamma_mul_self_eq_one (ι : Type*) [Fintype ι] [DecidableEq ι] :
    bdgGamma ι * bdgGamma ι = 1 := by rw [bdgGamma, Matrix.fromBlocks_multiply]; simp

/-- Anticommutator `Γ * bdgMatrix A B + bdgMatrix A B * Γ = 2 • diag(A, A.map star)`. -/
theorem bdgGamma_anticomm_bdgMatrix [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    bdgGamma ι * bdgMatrix A B + bdgMatrix A B * bdgGamma ι =
      (2 : ℂ) • Matrix.fromBlocks A 0 0 (A.map star) := by
  rw [bdgGamma, bdgMatrix, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_add, Matrix.fromBlocks_smul]; simp [← two_smul ℂ]

/-- When `A` is positive semidefinite, `Γ * bdgMatrix A B + bdgMatrix A B * Γ` is positive
semidefinite. -/
theorem bdgGamma_anticomm_bdgMatrix_posSemidef [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (B : Matrix ι ι ℂ) :
    (bdgGamma ι * bdgMatrix A B + bdgMatrix A B * bdgGamma ι).PosSemidef := by
  rw [bdgGamma_anticomm_bdgMatrix]
  have hAt : (A.map star).PosSemidef := by
    rw [show A.map star = Aᵀ by ext i j; exact hA.isHermitian.apply j i]; exact hA.transpose
  refine (Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_).smul
    (by norm_num : (0 : ℂ) ≤ 2)
  · rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      hA.isHermitian.eq, hAt.isHermitian.eq]
  · rw [Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
    simp only [Matrix.zero_mulVec, add_zero, zero_add]
    exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hAt.dotProduct_mulVec_nonneg _)

/-- Nambu spinor expansion of `quadHam A B` when `A` is Hermitian. -/
theorem quadHam_eq_nambu [Fintype ι] [LinearOrder ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (B : Matrix ι ι ℂ) :
    quadHam A B = (1 / 2 : ℂ) • (∑ μ : ι ⊕ ι, ∑ ν : ι ⊕ ι,
      bdgMatrix A B μ ν • (nambuAdjOp μ * nambuOp ν)) + ((1 / 2 : ℂ) * A.trace) • 1 := by
  have h22 : (∑ i : ι, ∑ j : ι, (-star (A i j)) • (annihilationOp i * creationOp j)) =
      hoppingHam A - A.trace • (1 : Matrix (Finset ι) (Finset ι) ℂ) := by
    have hterm (i j : ι) : (-star (A i j)) • (annihilationOp i * creationOp j) =
        A j i • (creationOp j * annihilationOp i) -
          (if i = j then A j i • (1 : Matrix (Finset ι) (Finset ι) ℂ) else 0) := by
      have hac : annihilationOp i * creationOp j = (if i = j then (1 : Matrix _ _ ℂ) else 0) -
          creationOp j * annihilationOp i :=
        eq_sub_of_add_eq (annihilationOp_creationOp_anticomm i j)
      rw [hA.apply j i, hac, neg_smul, smul_sub, neg_sub]; split_ifs <;> simp
    simp_rw [hterm, Finset.sum_sub_distrib]; congr 1
    · rw [Finset.sum_comm, hoppingHam]
    · simp [Matrix.trace, Finset.sum_smul]
  have hsum : (∑ μ : ι ⊕ ι, ∑ ν : ι ⊕ ι, bdgMatrix A B μ ν • (nambuAdjOp μ * nambuOp ν)) =
      (2 : ℂ) • hoppingHam A + (∑ i : ι, ∑ j : ι, (B i j • (creationOp i * creationOp j) +
        star (B i j) • (annihilationOp j * annihilationOp i))) - A.trace • (1 : Matrix _ _ ℂ) := by
    simp_rw [Fintype.sum_sum_type, bdgMatrix_apply_inl_inl, bdgMatrix_apply_inl_inr,
      bdgMatrix_apply_inr_inl, bdgMatrix_apply_inr_inr, nambuAdjOp_inl, nambuAdjOp_inr,
      nambuOp_inl, nambuOp_inr, Finset.sum_add_distrib]
    have h21 : (∑ i : ι, ∑ j : ι, star (B j i) • (annihilationOp i * annihilationOp j)) =
        ∑ i : ι, ∑ j : ι, star (B i j) • (annihilationOp j * annihilationOp i) := Finset.sum_comm
    rw [← hoppingHam, h21, h22, two_smul]; abel
  rw [hsum, smul_sub, smul_add, smul_smul, smul_smul,
    show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul, ← pairingHam, ← quadHam]; abel

end BdGMatrix

/-! ### 6. Particle-Hole Unitary Transformations -/

section ParticleHole
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Single-mode particle-hole unitary reflection `U_k = P (a_k - a_k†)`. -/
def particleHoleSingle (k : ι) : Matrix (Finset ι) (Finset ι) ℂ :=
  fermionicParity ι * (annihilationOp k - creationOp k)

private lemma sub_ladder_mul_fermionicParity (k : ι) :
    (annihilationOp k - creationOp k) * fermionicParity ι =
      -(fermionicParity ι * (annihilationOp k - creationOp k)) := by
  rw [sub_mul, annihilationOp_mul_fermionicParity, creationOp_mul_fermionicParity, mul_sub]; abel

@[simp] theorem particleHoleSingle_isHermitian (k : ι) : (particleHoleSingle k).IsHermitian := by
  rw [particleHoleSingle, Matrix.IsHermitian, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_sub, conjTranspose_creationOp, conjTranspose_annihilationOp,
    (fermionicParity_isHermitian ι).eq, sub_mul, creationOp_mul_fermionicParity,
    annihilationOp_mul_fermionicParity, mul_sub]; abel

@[simp] theorem particleHoleSingle_mul_self (k : ι) :
    particleHoleSingle k * particleHoleSingle k = 1 := by
  have hsq : (annihilationOp k - creationOp k) * (annihilationOp k - creationOp k) = -1 := by
    rw [show (annihilationOp k - creationOp k) * (annihilationOp k - creationOp k) =
      annihilationOp k * annihilationOp k - (annihilationOp k * creationOp k +
      creationOp k * annihilationOp k) + creationOp k * creationOp k by noncomm_ring,
      annihilationOp_mul_self, creationOp_mul_self, creationOp_mul_annihilationOp,
      annihilationOp_mul_creationOp]; abel
  rw [particleHoleSingle, Matrix.mul_assoc,
    ← Matrix.mul_assoc (annihilationOp k - creationOp k) (fermionicParity ι),
    sub_ladder_mul_fermionicParity, neg_mul, Matrix.mul_neg,
    Matrix.mul_assoc (fermionicParity ι) _ (annihilationOp k - creationOp k),
    hsq, Matrix.mul_neg, Matrix.mul_neg, neg_neg, Matrix.mul_one, fermionicParity_mul_self]

@[simp] theorem particleHoleSingle_conjTranspose_mul_self (k : ι) :
    (particleHoleSingle k)ᴴ * particleHoleSingle k = 1 := by
  rw [(particleHoleSingle_isHermitian k).eq, particleHoleSingle_mul_self]

@[simp] theorem particleHoleSingle_mul_conjTranspose_self (k : ι) :
    particleHoleSingle k * (particleHoleSingle k)ᴴ = 1 := by
  rw [(particleHoleSingle_isHermitian k).eq, particleHoleSingle_mul_self]

/-- Every single-mode particle-hole reflection lies in `Matrix.unitaryGroup`. -/
theorem particleHoleSingle_mem_unitaryGroup (k : ι) :
    particleHoleSingle k ∈ Matrix.unitaryGroup (Finset ι) ℂ :=
  ⟨particleHoleSingle_conjTranspose_mul_self k, particleHoleSingle_mul_conjTranspose_self k⟩

/-- Distinct single-mode particle-hole reflections anticommute. -/
theorem particleHoleSingle_anticomm {k l : ι} (hkl : k ≠ l) :
    particleHoleSingle k * particleHoleSingle l +
      particleHoleSingle l * particleHoleSingle k = 0 := by
  have h3 : annihilationOp k * creationOp l + creationOp l * annihilationOp k = 0 := by
    simpa [hkl] using annihilationOp_creationOp_anticomm k l
  have h4 : creationOp k * annihilationOp l + annihilationOp l * creationOp k = 0 := by
    simpa [hkl.symm, add_comm] using annihilationOp_creationOp_anticomm l k
  have hA : (annihilationOp k - creationOp k) * (annihilationOp l - creationOp l) +
      (annihilationOp l - creationOp l) * (annihilationOp k - creationOp k) = 0 := by
    rw [show (annihilationOp k - creationOp k) * (annihilationOp l - creationOp l) +
      (annihilationOp l - creationOp l) * (annihilationOp k - creationOp k) =
      (annihilationOp k * annihilationOp l + annihilationOp l * annihilationOp k) -
      (annihilationOp k * creationOp l + creationOp l * annihilationOp k) -
      (creationOp k * annihilationOp l + annihilationOp l * creationOp k) +
      (creationOp k * creationOp l + creationOp l * creationOp k) by noncomm_ring,
      annihilationOp_anticomm, creationOp_anticomm, h3, h4]; abel
  have hmul (x y : ι) : particleHoleSingle x * particleHoleSingle y =
      -((annihilationOp x - creationOp x) * (annihilationOp y - creationOp y)) := by
    rw [particleHoleSingle, particleHoleSingle, Matrix.mul_assoc,
      ← Matrix.mul_assoc (annihilationOp x - creationOp x) (fermionicParity ι),
      sub_ladder_mul_fermionicParity]
    simp only [Matrix.mul_neg, neg_mul, ← Matrix.mul_assoc,
      fermionicParity_mul_self, Matrix.one_mul]
  rw [hmul k l, hmul l k, ← neg_add, hA, neg_zero]

/-- Conjugating `annihilationOp i` by `particleHoleSingle k` swaps `a_k ↔ a_k†`. -/
theorem particleHoleSingle_conj_annihilationOp (k i : ι) :
    (particleHoleSingle k)ᴴ * annihilationOp i * particleHoleSingle k =
      if i = k then creationOp i else annihilationOp i := by
  rw [(particleHoleSingle_isHermitian k).eq]; by_cases hik : i = k
  · subst hik; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have h1 : (annihilationOp i - creationOp i) * annihilationOp i = -numberOp i := by
      rw [sub_mul, annihilationOp_mul_self, creationOp_mul_annihilationOp, zero_sub]
    rw [particleHoleSingle,
      Matrix.mul_assoc (fermionicParity ι) (annihilationOp i - creationOp i) (annihilationOp i),
      h1, Matrix.mul_neg, neg_mul, fermionicParity_mul_numberOp,
      Matrix.mul_assoc (numberOp i) (fermionicParity ι),
      ← Matrix.mul_assoc (fermionicParity ι) (fermionicParity ι),
      fermionicParity_mul_self, Matrix.one_mul, mul_sub, numberOp_mul_annihilationOp_self,
      numberOp_mul_creationOp_self, zero_sub, neg_neg]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hik)]
    have h1 := eq_neg_of_add_eq_zero_left (annihilationOp_anticomm k i)
    have h2 := eq_neg_of_add_eq_zero_left
      (by simpa [hik, add_comm] using annihilationOp_creationOp_anticomm i k)
    have haa : (annihilationOp k - creationOp k) * annihilationOp i =
        -(annihilationOp i * (annihilationOp k - creationOp k)) := by
      rw [sub_mul, mul_sub, h1, h2]; abel
    rw [particleHoleSingle,
      Matrix.mul_assoc (fermionicParity ι) (annihilationOp k - creationOp k) (annihilationOp i),
      haa, Matrix.mul_neg, ← Matrix.mul_assoc (fermionicParity ι) (annihilationOp i),
      neg_mul,
      ← neg_mul (fermionicParity ι * annihilationOp i * (annihilationOp k - creationOp k)),
      ← neg_mul (fermionicParity ι * annihilationOp i), ← annihilationOp_mul_fermionicParity,
      Matrix.mul_assoc (annihilationOp i) (fermionicParity ι), ← particleHoleSingle,
      Matrix.mul_assoc, particleHoleSingle_mul_self, Matrix.mul_one]

/-- Conjugating `creationOp i` by `particleHoleSingle k` swaps `a_k† ↔ a_k`. -/
theorem particleHoleSingle_conj_creationOp (k i : ι) :
    (particleHoleSingle k)ᴴ * creationOp i * particleHoleSingle k =
      if i = k then annihilationOp i else creationOp i := by
  rw [← Matrix.conjTranspose_inj, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, conjTranspose_creationOp, ← Matrix.mul_assoc,
    particleHoleSingle_conj_annihilationOp]; split_ifs <;> simp

/-- Conjugating `numberOp i` by `particleHoleSingle k` maps `n_k ↦ 1 - n_k`. -/
theorem particleHoleSingle_conj_numberOp (k i : ι) :
    (particleHoleSingle k)ᴴ * numberOp i * particleHoleSingle k =
      if i = k then 1 - numberOp i else numberOp i := by
  rw [← creationOp_mul_annihilationOp]
  have hmul : (particleHoleSingle k)ᴴ * (creationOp i * annihilationOp i) * particleHoleSingle k =
      ((particleHoleSingle k)ᴴ * creationOp i * particleHoleSingle k) *
        ((particleHoleSingle k)ᴴ * annihilationOp i * particleHoleSingle k) := by
    simp only [Matrix.mul_assoc,
      ← Matrix.mul_assoc (particleHoleSingle k) (particleHoleSingle k)ᴴ,
      particleHoleSingle_mul_conjTranspose_self, Matrix.one_mul]
  rw [hmul, particleHoleSingle_conj_creationOp, particleHoleSingle_conj_annihilationOp]
  split_ifs <;> simp

/-- Subset particle-hole unitary `∏_{k ∈ K} U_k` ordered along `[LinearOrder ι]`. -/
def particleHoleUnitary (K : Finset ι) : Matrix (Finset ι) (Finset ι) ℂ :=
  ((K.sort (· ≤ ·)).map particleHoleSingle).prod

@[simp] theorem particleHoleUnitary_empty : particleHoleUnitary (∅ : Finset ι) = 1 := by
  rw [particleHoleUnitary, Finset.sort_empty]; rfl

@[simp] theorem particleHoleUnitary_singleton (k : ι) :
    particleHoleUnitary ({k} : Finset ι) = particleHoleSingle k := by
  rw [particleHoleUnitary, Finset.sort_singleton]; simp

private lemma list_particleHole_unitary (L : List ι) :
    ((L.map particleHoleSingle).prod)ᴴ * (L.map particleHoleSingle).prod = 1 ∧
      (L.map particleHoleSingle).prod * ((L.map particleHoleSingle).prod)ᴴ = 1 := by
  induction L with
  | nil => simp
  | cons k L ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.conjTranspose_mul]
    exact ⟨by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (particleHoleSingle k)ᴴ,
        particleHoleSingle_conjTranspose_mul_self, Matrix.one_mul, ih.1],
      by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (L.map particleHoleSingle).prod, ih.2,
        Matrix.one_mul, particleHoleSingle_mul_conjTranspose_self]⟩

@[simp] theorem particleHoleUnitary_conjTranspose_mul_self (K : Finset ι) :
    (particleHoleUnitary K)ᴴ * particleHoleUnitary K = 1 :=
  (list_particleHole_unitary (K.sort (· ≤ ·))).1

@[simp] theorem particleHoleUnitary_mul_conjTranspose_self (K : Finset ι) :
    particleHoleUnitary K * (particleHoleUnitary K)ᴴ = 1 :=
  (list_particleHole_unitary (K.sort (· ≤ ·))).2

/-- Every subset particle-hole operator `particleHoleUnitary K` lies in `Matrix.unitaryGroup`. -/
theorem particleHoleUnitary_mem_unitaryGroup (K : Finset ι) :
    particleHoleUnitary K ∈ Matrix.unitaryGroup (Finset ι) ℂ :=
  ⟨particleHoleUnitary_conjTranspose_mul_self K, particleHoleUnitary_mul_conjTranspose_self K⟩

private lemma list_particleHole_conj_ladder {L : List ι} (hL : L.Nodup) (i : ι) :
    (((L.map particleHoleSingle).prod)ᴴ * annihilationOp i * (L.map particleHoleSingle).prod =
        if i ∈ L then creationOp i else annihilationOp i) ∧
      (((L.map particleHoleSingle).prod)ᴴ * creationOp i * (L.map particleHoleSingle).prod =
        if i ∈ L then annihilationOp i else creationOp i) := by
  induction L with
  | nil => simp
  | cons k L ih =>
    obtain ⟨hkL, hL'⟩ := List.nodup_cons.mp hL; obtain ⟨ih1, ih2⟩ := ih hL'
    have hstep (X : Matrix (Finset ι) (Finset ι) ℂ) :
        ((List.map particleHoleSingle (k :: L)).prod)ᴴ * X *
            (List.map particleHoleSingle (k :: L)).prod =
          ((L.map particleHoleSingle).prod)ᴴ * ((particleHoleSingle k)ᴴ * X *
            particleHoleSingle k) * (L.map particleHoleSingle).prod := by
      simp only [List.map_cons, List.prod_cons, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    by_cases hik : i = k
    · subst hik
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd List.mem_cons_self h),
        ite_eq_left_iff.mpr (fun h ↦ absurd List.mem_cons_self h)]
      exact ⟨by rw [hstep, particleHoleSingle_conj_annihilationOp]; simp [ih2, hkL],
        by rw [hstep, particleHoleSingle_conj_creationOp]; simp [ih1, hkL]⟩
    · simp_rw [show (i ∈ k :: L) ↔ i ∈ L by simp [hik]]
      exact ⟨by rw [hstep, particleHoleSingle_conj_annihilationOp]; simp [hik, ih1],
        by rw [hstep, particleHoleSingle_conj_creationOp]; simp [hik, ih2]⟩

/-- Subset particle-hole conjugation of `annihilationOp i`. -/
theorem particleHoleUnitary_conj_annihilationOp (K : Finset ι) (i : ι) :
    (particleHoleUnitary K)ᴴ * annihilationOp i * particleHoleUnitary K =
      if i ∈ K then creationOp i else annihilationOp i := by
  rw [particleHoleUnitary, (list_particleHole_conj_ladder (K.sort_nodup (· ≤ ·)) i).1]
  simp [Finset.mem_sort]

/-- Subset particle-hole conjugation of `creationOp i`. -/
theorem particleHoleUnitary_conj_creationOp (K : Finset ι) (i : ι) :
    (particleHoleUnitary K)ᴴ * creationOp i * particleHoleUnitary K =
      if i ∈ K then annihilationOp i else creationOp i := by
  rw [particleHoleUnitary, (list_particleHole_conj_ladder (K.sort_nodup (· ≤ ·)) i).2]
  simp [Finset.mem_sort]

/-- Subset particle-hole conjugation of `numberOp i`. -/
theorem particleHoleUnitary_conj_numberOp (K : Finset ι) (i : ι) :
    (particleHoleUnitary K)ᴴ * numberOp i * particleHoleUnitary K =
      if i ∈ K then 1 - numberOp i else numberOp i := by
  rw [← creationOp_mul_annihilationOp]
  have hmul :
      (particleHoleUnitary K)ᴴ * (creationOp i * annihilationOp i) * particleHoleUnitary K =
      ((particleHoleUnitary K)ᴴ * creationOp i * particleHoleUnitary K) *
        ((particleHoleUnitary K)ᴴ * annihilationOp i * particleHoleUnitary K) := by
    simp only [Matrix.mul_assoc,
      ← Matrix.mul_assoc (particleHoleUnitary K) (particleHoleUnitary K)ᴴ,
      particleHoleUnitary_mul_conjTranspose_self, Matrix.one_mul]
  rw [hmul, particleHoleUnitary_conj_creationOp, particleHoleUnitary_conj_annihilationOp]
  split_ifs <;> simp

/-- Global particle-hole conjugation maps `modeCreationOp v` to `modeAnnihilationOp (star v)`. -/
theorem particleHoleUnitary_univ_conj_modeCreationOp (v : ι → ℂ) :
    (particleHoleUnitary (Finset.univ : Finset ι))ᴴ * modeCreationOp v *
        particleHoleUnitary (Finset.univ : Finset ι) =
      modeAnnihilationOp (star v) := by
  simp only [modeCreationOp, modeAnnihilationOp, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc, particleHoleUnitary_conj_creationOp, Finset.mem_univ, ↓reduceIte,
    Pi.star_apply, star_star]

/-- Global particle-hole conjugation maps `modeAnnihilationOp v` to `modeCreationOp (star v)`. -/
theorem particleHoleUnitary_univ_conj_modeAnnihilationOp (v : ι → ℂ) :
    (particleHoleUnitary (Finset.univ : Finset ι))ᴴ * modeAnnihilationOp v *
        particleHoleUnitary (Finset.univ : Finset ι) =
      modeCreationOp (star v) := by
  simp only [modeCreationOp, modeAnnihilationOp, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc, particleHoleUnitary_conj_annihilationOp, Finset.mem_univ, ↓reduceIte,
    Pi.star_apply]

/-- Global particle-hole conjugation maps `modeNumberOp v` to
`(star v ⬝ᵥ v) • 1 - modeNumberOp (star v)`. -/
theorem particleHoleUnitary_univ_conj_modeNumberOp (v : ι → ℂ) :
    (particleHoleUnitary (Finset.univ : Finset ι))ᴴ * modeNumberOp v *
        particleHoleUnitary (Finset.univ : Finset ι) =
      (star v ⬝ᵥ v) • 1 - modeNumberOp (star v) := by
  let U := particleHoleUnitary (Finset.univ : Finset ι)
  have hmul : Uᴴ * modeNumberOp v * U =
      (Uᴴ * modeCreationOp v * U) * (Uᴴ * modeAnnihilationOp v * U) := by
    simp only [U, modeNumberOp, Matrix.mul_assoc,
      ← Matrix.mul_assoc (particleHoleUnitary Finset.univ) (particleHoleUnitary Finset.univ)ᴴ,
      particleHoleUnitary_mul_conjTranspose_self, Matrix.one_mul]
  rw [hmul, particleHoleUnitary_univ_conj_modeCreationOp,
    particleHoleUnitary_univ_conj_modeAnnihilationOp, modeAnnihilationOp_mul_modeCreationOp,
    modeNumberOp]
  have hdot : star (star v) ⬝ᵥ star v = star v ⬝ᵥ v := by
    simp [dotProduct, mul_comm]
  rw [hdot]

end ParticleHole

end PaperLib.FermionicFock

end
