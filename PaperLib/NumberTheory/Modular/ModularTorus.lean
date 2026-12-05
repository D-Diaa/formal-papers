module

public import PaperLib.NumberTheory.Modular.Abelianization
public import PaperLib.NumberTheory.Modular.FordCircle
public import Mathlib.NumberTheory.Modular
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.NumberTheory.Modular

/-!
# The Modular Torus, Commutator Generators, Hyperelliptic Involution, and Cusp Structure

This module develops the group-theoretic and cusp-geometric foundations of the once-punctured
modular torus $M = \mathbb{H} / [\mathrm{PSL}_2(\mathbb{Z}), \mathrm{PSL}_2(\mathbb{Z})]$:
* Generators $A = \begin{psmallmatrix} 1 & -1 \\ -1 & 2 \end{psmallmatrix} = [S, T]$ and
  $B = \begin{psmallmatrix} 1 & 1 \\ 1 & 2 \end{psmallmatrix} = [S, T^{-1}]$, commutator identity
  $[A^{-1}, B^{-1}] = -(T^6)$, and subgroup identifications
  $\langle [A], [B] \rangle = [\mathrm{PSL}_2(\mathbb{Z}), \mathrm{PSL}_2(\mathbb{Z})]$ and
  $\langle A, B \rangle = [\mathrm{SL}_2(\mathbb{Z}), \mathrm{SL}_2(\mathbb{Z})]$;
* The index-$2$ normal extension $\widehat{G} = \langle G, [T]^3 \rangle \le
  \mathrm{PSL}_2(\mathbb{Z})$ of index $3$, characterized by $\bar{\phi}_6(g) \in \{0, 3\}$;
* `ModularTorus`, $6$-periodicity, the hyperelliptic involution $z \mapsto z + 3$ matching every
  $\sigma \in \widehat{G} \setminus G$, single-cusp transitivity on $\mathbb{Q} \cup \{\infty\}$,
  and the Ford-horoball cusp neighborhood and boundary horocycle.

The ideal-polygon fundamental quadrilateral, covolume criterion, side gluings, and geodesic theory
on `ModularTorus` are developed in `PaperLib.NumberTheory.Modular.ModularTorusDomain`.

## Main declarations

- `ModularGroup.torusGenA`, `ModularGroup.torusGenB`,
  `ModularGroup.closure_coe_torusGenA_coe_torusGenB`, `ModularGroup.closure_torusGenA_torusGenB`:
  explicit commutator generators of $[\mathrm{PSL}_2(\mathbb{Z}), \mathrm{PSL}_2(\mathbb{Z})]$ and
  $[\mathrm{SL}_2(\mathbb{Z}), \mathrm{SL}_2(\mathbb{Z})]$.
- `ModularGroup.modularTorusExtGroup`, `ModularGroup.mem_modularTorusExtGroup_iff`,
  `ModularGroup.relIndex_commutator_psl2z_modularTorusExtGroup`,
  `ModularGroup.index_modularTorusExtGroup`: the extended group $\widehat{G}$ of index $3$.
- `ModularGroup.ModularTorus`, `ModularGroup.modularTorusProj`,
  `ModularGroup.modularTorusInvolution`, `ModularGroup.modularTorusInvolution_eq_proj_smul`:
  the quotient modular torus and its hyperelliptic involution.
- `ModularGroup.isCusp`, `ModularGroup.isCusp_iff_exists_commutator_psl2z_smul_infty`,
  `ModularGroup.exists_commutator_psl2z_smul_eq_of_isCusp`, `ModularGroup.modularTorusCusp`,
  `ModularGroup.modularTorusCuspBoundary`, `ModularGroup.mem_modularTorusCusp_iff`,
  `ModularGroup.mem_modularTorusCuspBoundary_iff`: rational cusps, single-cusp transitivity,
  and the Ford-horoball cusp neighborhood.
-/

public section

open UpperHalfPlane
open Matrix hiding mul_inv_rev zpow_neg zpow_neg_one zpow_add zpow_mul
open Matrix.ProjectiveSpecialLinearGroup (upperRightHom upperRightHom_smul_infty)
open scoped MatrixGroups Modular OnePoint Pointwise commutatorElement

namespace ModularGroup

/-! ### Generators `A`, `B`, Commutator Identification, and Extended Group `modularTorusExtGroup` -/

/-- The first standard generator $A = \begin{psmallmatrix} 1 & -1 \\ -1 & 2 \end{psmallmatrix} \in
\mathrm{SL}_2(\mathbb{Z})$ of the commutator subgroup, equal to $[S, T]$. -/
def torusGenA : SL(2, ℤ) :=
  ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => (1 : ℤ) | 0, 1 => -1 | 1, 0 => -1 | 1, 1 => 2,
    by rw [Matrix.det_fin_two]; norm_num⟩

theorem torusGenA_def (i j : Fin 2) :
    torusGenA i j = match i, j with
      | 0, 0 => (1 : ℤ) | 0, 1 => -1 | 1, 0 => -1 | 1, 1 => 2 := by rfl

@[simp, grind =] theorem torusGenA_zero_zero : torusGenA 0 0 = 1 := by rfl

@[simp, grind =] theorem torusGenA_zero_one : torusGenA 0 1 = -1 := by rfl

@[simp, grind =] theorem torusGenA_one_zero : torusGenA 1 0 = -1 := by rfl

@[simp, grind =] theorem torusGenA_one_one : torusGenA 1 1 = 2 := by rfl

/-- The second standard generator $B = \begin{psmallmatrix} 1 & 1 \\ 1 & 2 \end{psmallmatrix} \in
\mathrm{SL}_2(\mathbb{Z})$ of the commutator subgroup, equal to $[S, T^{-1}]$. -/
def torusGenB : SL(2, ℤ) :=
  ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => (1 : ℤ) | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 2,
    by rw [Matrix.det_fin_two]; norm_num⟩

theorem torusGenB_def (i j : Fin 2) :
    torusGenB i j = match i, j with
      | 0, 0 => (1 : ℤ) | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 2 := by rfl

@[simp, grind =] theorem torusGenB_zero_zero : torusGenB 0 0 = 1 := by rfl

@[simp, grind =] theorem torusGenB_zero_one : torusGenB 0 1 = 1 := by rfl

@[simp, grind =] theorem torusGenB_one_zero : torusGenB 1 0 = 1 := by rfl

@[simp, grind =] theorem torusGenB_one_one : torusGenB 1 1 = 2 := by rfl

@[simp] theorem trace_torusGenA : (torusGenA : Matrix (Fin 2) (Fin 2) ℤ).trace = 3 := by
  rw [Matrix.trace_fin_two, torusGenA_zero_zero, torusGenA_one_one]; norm_num

@[simp] theorem trace_torusGenB : (torusGenB : Matrix (Fin 2) (Fin 2) ℤ).trace = 3 := by
  rw [Matrix.trace_fin_two, torusGenB_zero_zero, torusGenB_one_one]; norm_num

/-- Explicit matrix entries of `torusGenA⁻¹`. -/
theorem torusGenA_inv_entries :
    torusGenA⁻¹ 0 0 = 2 ∧ torusGenA⁻¹ 0 1 = 1 ∧ torusGenA⁻¹ 1 0 = 1 ∧ torusGenA⁻¹ 1 1 = 1 := by simp

/-- Explicit matrix entries of `torusGenB⁻¹`. -/
theorem torusGenB_inv_entries :
    torusGenB⁻¹ 0 0 = 2 ∧ torusGenB⁻¹ 0 1 = -1 ∧ torusGenB⁻¹ 1 0 = -1 ∧ torusGenB⁻¹ 1 1 = 1 := by
  simp

/-- The projective class `[torusGenA]` is nontrivial in `PSL(2, ℤ)`. -/
theorem coe_torusGenA_ne_one : (torusGenA : PSL(2, ℤ)) ≠ 1 := by
  rw [ne_eq, QuotientGroup.eq_one_iff,
    Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one]
  rintro (h | h) <;> simpa using congrArg (fun M : SL(2, ℤ) ↦ M 0 1) h

/-- The projective class `[torusGenB]` is nontrivial in `PSL(2, ℤ)`. -/
theorem coe_torusGenB_ne_one : (torusGenB : PSL(2, ℤ)) ≠ 1 := by
  rw [ne_eq, QuotientGroup.eq_one_iff,
    Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one]
  rintro (h | h) <;> simpa using congrArg (fun M : SL(2, ℤ) ↦ M 0 1) h

/-- `torusGenA` is not the identity matrix in `SL(2, ℤ)`. -/
theorem torusGenA_ne_one : torusGenA ≠ 1 := fun h ↦
  coe_torusGenA_ne_one (by rw [h, QuotientGroup.mk_one])

/-- `torusGenB` is not the identity matrix in `SL(2, ℤ)`. -/
theorem torusGenB_ne_one : torusGenB ≠ 1 := fun h ↦
  coe_torusGenB_ne_one (by rw [h, QuotientGroup.mk_one])

/-- `torusGenA` equals the generator commutator `⁅S, T⁆ = S * T * S⁻¹ * T⁻¹`. -/
theorem torusGenA_eq_commutator_S_T : torusGenA = ⁅S, T⁆ := by rw [commutatorElement_def]; decide

/-- `torusGenB` equals the generator commutator `⁅S, T⁻¹⁆ = S * T⁻¹ * S⁻¹ * T`. -/
theorem torusGenB_eq_commutator_S_T_inv : torusGenB = ⁅S, T⁻¹⁆ := by
  rw [commutatorElement_def, inv_inv]; decide

/-- Boundary action of `torusGenA` at `∞`: `A • ∞ = -1`. -/
theorem sl2zToPSL2R_torusGenA_smul_infty :
    sl2zToPSL2R torusGenA • (∞ : OnePoint ℝ) = ((-1 : ℝ) : OnePoint ℝ) := by
  rw [sl2zToPSL2R_apply, Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_coe_iff]; simp

/-- Boundary action of `torusGenA` at `1`: `A • 1 = 0`. -/
theorem sl2zToPSL2R_torusGenA_smul_one :
    sl2zToPSL2R torusGenA • ((1 : ℝ) : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) := by
  rw [sl2zToPSL2R_apply, OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]
  simp [Matrix.SpecialLinearGroup.coe_GL_coe_matrix]; norm_num

/-- Boundary action of `torusGenA` at `0`: `A • 0 = -1 / 2`. -/
theorem sl2zToPSL2R_torusGenA_smul_zero :
    sl2zToPSL2R torusGenA • ((0 : ℝ) : OnePoint ℝ) = ((-1 / 2 : ℝ) : OnePoint ℝ) := by
  rw [sl2zToPSL2R_apply, Matrix.ProjectiveSpecialLinearGroup.mk_smul_zero_eq_coe_iff]; simp

/-- Boundary action of `torusGenB` at `∞`: `B • ∞ = 1`. -/
theorem sl2zToPSL2R_torusGenB_smul_infty :
    sl2zToPSL2R torusGenB • (∞ : OnePoint ℝ) = ((1 : ℝ) : OnePoint ℝ) := by
  rw [sl2zToPSL2R_apply, Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_coe_iff]; simp

/-- Boundary action of `torusGenB` at `-1`: `B • (-1) = 0`. -/
theorem sl2zToPSL2R_torusGenB_smul_neg_one :
    sl2zToPSL2R torusGenB • ((-1 : ℝ) : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) := by
  rw [sl2zToPSL2R_apply, OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]
  simp [Matrix.SpecialLinearGroup.coe_GL_coe_matrix]; norm_num

/-- Boundary action of `torusGenB` at `0`: `B • 0 = 1 / 2`. -/
theorem sl2zToPSL2R_torusGenB_smul_zero :
    sl2zToPSL2R torusGenB • ((0 : ℝ) : OnePoint ℝ) = ((1 / 2 : ℝ) : OnePoint ℝ) := by
  rw [sl2zToPSL2R_apply, Matrix.ProjectiveSpecialLinearGroup.mk_smul_zero_eq_coe_iff]; simp

/-- The peripheral commutator relation `A⁻¹ * B⁻¹ * A * B = -(T ^ 6)` in `SL(2, ℤ)`. -/
theorem torusGenA_inv_mul_torusGenB_inv_mul :
    torusGenA⁻¹ * torusGenB⁻¹ * torusGenA * torusGenB = -(T ^ 6) := by decide

/-- The commutator relation `⁅A, B⁆ = -(S * T ^ 6 * S⁻¹)` in `SL(2, ℤ)`. -/
theorem commutatorElement_torusGenA_torusGenB :
    ⁅torusGenA, torusGenB⁆ = -(S * T ^ 6 * S⁻¹) := by rw [commutatorElement_def]; decide

/-- Projective form of the peripheral relation `[A⁻¹ * B⁻¹ * A * B] = [T] ^ 6` in `PSL(2, ℤ)`. -/
theorem coe_torusGenA_inv_mul_torusGenB_inv_mul :
    ((torusGenA⁻¹ * torusGenB⁻¹ * torusGenA * torusGenB : SL(2, ℤ)) : PSL(2, ℤ)) =
      (T : PSL(2, ℤ)) ^ 6 := by
  rw [torusGenA_inv_mul_torusGenB_inv_mul, Matrix.ProjectiveSpecialLinearGroup.mk_neg,
    QuotientGroup.mk_pow]

/-- In `PSL(2, ℤ)`, the commutator `⁅[A]⁻¹, [B]⁻¹⁆` equals `[T] ^ 6`. -/
theorem coe_commutatorElement_torusGenA_inv_torusGenB_inv :
    ⁅(torusGenA : PSL(2, ℤ))⁻¹, (torusGenB : PSL(2, ℤ))⁻¹⁆ = (T : PSL(2, ℤ)) ^ 6 := by
  rw [commutatorElement_def, inv_inv, inv_inv, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_inv,
    ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
    coe_torusGenA_inv_mul_torusGenB_inv_mul]

/-- In `PSL(2, ℤ)`, the commutator `⁅[B]⁻¹, [A]⁻¹⁆` equals `[T] ^ (-6)`. -/
theorem coe_commutatorElement_torusGenB_inv_torusGenA_inv :
    ⁅(torusGenB : PSL(2, ℤ))⁻¹, (torusGenA : PSL(2, ℤ))⁻¹⁆ = (T : PSL(2, ℤ)) ^ (-6 : ℤ) := by
  rw [← commutatorElement_inv, coe_commutatorElement_torusGenA_inv_torusGenB_inv,
    show (-6 : ℤ) = -((6 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]

/-- In `PSL(2, ℤ)`, the commutator `⁅[A], [B]⁆` equals `[S] * [T] ^ 6 * [S]⁻¹`. -/
theorem coe_commutatorElement_torusGenA_torusGenB :
    ⁅(torusGenA : PSL(2, ℤ)), (torusGenB : PSL(2, ℤ))⁆ =
      (S : PSL(2, ℤ)) * (T : PSL(2, ℤ)) ^ 6 * (S : PSL(2, ℤ))⁻¹ := by
  rw [commutatorElement_def, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_inv,
    ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
    ← commutatorElement_def, commutatorElement_torusGenA_torusGenB,
    Matrix.ProjectiveSpecialLinearGroup.mk_neg, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
    QuotientGroup.mk_pow, QuotientGroup.mk_inv]

@[simp, grind =] theorem charMod12Fun_torusGenA : charMod12Fun torusGenA = 0 := by
  rw [torusGenA_eq_commutator_S_T, commutatorElement_def, charMod12Fun_mul, charMod12Fun_mul,
    charMod12Fun_mul, charMod12Fun_inv, charMod12Fun_inv]; abel

@[simp, grind =] theorem charMod12Fun_torusGenB : charMod12Fun torusGenB = 0 := by
  rw [torusGenB_eq_commutator_S_T_inv, commutatorElement_def, charMod12Fun_mul, charMod12Fun_mul,
    charMod12Fun_mul, charMod12Fun_inv, charMod12Fun_inv, inv_inv]; abel

/-- `torusGenA` lies in the commutator subgroup of `SL(2, ℤ)`. -/
theorem torusGenA_mem_commutator_sl2z : torusGenA ∈ commutator SL(2, ℤ) :=
  mem_commutator_sl2z_iff.mpr charMod12Fun_torusGenA

/-- `torusGenB` lies in the commutator subgroup of `SL(2, ℤ)`. -/
theorem torusGenB_mem_commutator_sl2z : torusGenB ∈ commutator SL(2, ℤ) :=
  mem_commutator_sl2z_iff.mpr charMod12Fun_torusGenB

/-- `[torusGenA]` lies in the commutator subgroup of `PSL(2, ℤ)`. -/
theorem coe_torusGenA_mem_commutator_psl2z : (torusGenA : PSL(2, ℤ)) ∈ commutator PSL(2, ℤ) := by
  rw [mem_commutator_psl2z_iff, pslCharMod6Fun_coe, charMod12Fun_torusGenA, map_zero]

/-- `[torusGenB]` lies in the commutator subgroup of `PSL(2, ℤ)`. -/
theorem coe_torusGenB_mem_commutator_psl2z : (torusGenB : PSL(2, ℤ)) ∈ commutator PSL(2, ℤ) := by
  rw [mem_commutator_psl2z_iff, pslCharMod6Fun_coe, charMod12Fun_torusGenB, map_zero]

private lemma closure_torusGen_T_pow_six_mem :
    (T : PSL(2, ℤ)) ^ 6 ∈ Subgroup.closure {(torusGenA : PSL(2, ℤ)), (torusGenB : PSL(2, ℤ))} := by
  set H := Subgroup.closure {(torusGenA : PSL(2, ℤ)), (torusGenB : PSL(2, ℤ))}
  have hA : (torusGenA : PSL(2, ℤ)) ∈ H := Subgroup.subset_closure (by simp)
  have hB : (torusGenB : PSL(2, ℤ)) ∈ H := Subgroup.subset_closure (by simp)
  rw [← coe_commutatorElement_torusGenA_inv_torusGenB_inv, commutatorElement_def]
  exact H.mul_mem (H.mul_mem (H.mul_mem (H.inv_mem hA) (H.inv_mem hB))
    (by simpa using hA)) (by simpa using hB)

private lemma closure_torusGen_coset_S_mem (k : Fin 6) :
    (T : PSL(2, ℤ)) ^ (k : ℕ) * (S : PSL(2, ℤ)) * ((T : PSL(2, ℤ)) ^ (((k : ℕ) + 3) % 6))⁻¹ ∈
      Subgroup.closure {(torusGenA : PSL(2, ℤ)), (torusGenB : PSL(2, ℤ))} := by
  set H := Subgroup.closure {(torusGenA : PSL(2, ℤ)), (torusGenB : PSL(2, ℤ))}
  have hA : (torusGenA : PSL(2, ℤ)) ∈ H := Subgroup.subset_closure (by simp)
  have hB : (torusGenB : PSL(2, ℤ)) ∈ H := Subgroup.subset_closure (by simp)
  have of_eq {X Y : SL(2, ℤ)} (h : X = Y ∨ X = -Y) (hX : (X : PSL(2, ℤ)) ∈ H) :
      (Y : PSL(2, ℤ)) ∈ H := by
    rcases h with rfl | rfl; · exact hX
    rwa [Matrix.ProjectiveSpecialLinearGroup.mk_neg] at hX
  fin_cases k
  · simpa [QuotientGroup.mk_mul, QuotientGroup.mk_pow, QuotientGroup.mk_inv, inv_pow] using
      of_eq (Or.inr (by decide : torusGenB * torusGenA = -(S * (T⁻¹) ^ 3))) (H.mul_mem hB hA)
  · simpa [QuotientGroup.mk_mul, QuotientGroup.mk_pow, QuotientGroup.mk_inv, inv_pow] using
      of_eq (Or.inr (by decide : torusGenA⁻¹ * torusGenB * torusGenA = -(T * S * (T⁻¹) ^ 4)))
        (H.mul_mem (H.mul_mem (H.inv_mem hA) hB) hA)
  · simpa [QuotientGroup.mk_mul, QuotientGroup.mk_pow, QuotientGroup.mk_inv, inv_pow] using
      of_eq (Or.inr (by decide : torusGenA⁻¹ * torusGenB⁻¹ * torusGenA⁻¹ * torusGenB * torusGenA =
        -(T ^ 2 * S * (T⁻¹) ^ 5)))
        (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (H.inv_mem hA) (H.inv_mem hB))
          (H.inv_mem hA)) hB) hA)
  · simpa [QuotientGroup.mk_mul, QuotientGroup.mk_pow, QuotientGroup.mk_inv] using
      of_eq (Or.inl (by decide : torusGenA⁻¹ * torusGenB⁻¹ = T ^ 3 * S))
        (H.mul_mem (H.inv_mem hA) (H.inv_mem hB))
  · simpa [QuotientGroup.mk_mul, QuotientGroup.mk_pow, QuotientGroup.mk_inv] using
      of_eq (Or.inl (by decide : torusGenA⁻¹ * torusGenB⁻¹ * torusGenA = T ^ 4 * S * T⁻¹))
        (H.mul_mem (H.mul_mem (H.inv_mem hA) (H.inv_mem hB)) hA)
  · simpa [QuotientGroup.mk_mul, QuotientGroup.mk_pow, QuotientGroup.mk_inv, inv_pow] using
      of_eq (Or.inl (by decide :
        torusGenA⁻¹ * torusGenB⁻¹ * torusGenA * torusGenB * torusGenA = T ^ 5 * S * (T⁻¹) ^ 2))
        (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (H.inv_mem hA) (H.inv_mem hB)) hA) hB) hA)

/-- The commutator subgroup $[\mathrm{PSL}_2(\mathbb{Z}), \mathrm{PSL}_2(\mathbb{Z})]$ is
generated by `[torusGenA]` and `[torusGenB]`. -/
theorem closure_coe_torusGenA_coe_torusGenB :
    Subgroup.closure {(torusGenA : PSL(2, ℤ)), (torusGenB : PSL(2, ℤ))} =
      commutator PSL(2, ℤ) := by
  set H := Subgroup.closure {(torusGenA : PSL(2, ℤ)), (torusGenB : PSL(2, ℤ))}
  have hle : H ≤ commutator PSL(2, ℤ) := (Subgroup.closure_le _).mpr
    (Set.pair_subset coe_torusGenA_mem_commutator_psl2z coe_torusGenB_mem_commutator_psl2z)
  refine le_antisymm hle ?_
  let U : Set PSL(2, ℤ) := {g | ∃ h ∈ H, ∃ k : Fin 6, g = h * (T : PSL(2, ℤ)) ^ (k : ℕ)}
  have hT6 : (T : PSL(2, ℤ)) ^ 6 ∈ H := closure_torusGen_T_pow_six_mem
  have hmul_T : ∀ g ∈ U, g * (T : PSL(2, ℤ)) ∈ U := by
    rintro g ⟨h, hh, k, rfl⟩
    by_cases hk : (k : ℕ) + 1 < 6
    · exact ⟨h, hh, ⟨(k : ℕ) + 1, hk⟩, by simp [mul_assoc, pow_succ]⟩
    · exact ⟨h * (T : PSL(2, ℤ)) ^ 6, H.mul_mem hh hT6, 0,
        by simp [show (k : ℕ) = 5 by omega, mul_assoc, ← pow_succ]⟩
  have hmul_T_inv : ∀ g ∈ U, g * (T : PSL(2, ℤ))⁻¹ ∈ U := by
    rintro g ⟨h, hh, k, rfl⟩
    rcases Nat.eq_zero_or_pos (k : ℕ) with hk0 | hkpos
    · refine ⟨h * ((T : PSL(2, ℤ)) ^ 6)⁻¹, H.mul_mem hh (H.inv_mem hT6), ⟨5, by omega⟩, ?_⟩
      have hpow : ((T : PSL(2, ℤ)) ^ 6)⁻¹ * (T : PSL(2, ℤ)) ^ 5 = (T : PSL(2, ℤ))⁻¹ := by group
      simp [hk0, mul_assoc, hpow]
    · obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
      exact ⟨h, hh, ⟨k', by omega⟩, by simp [hk', mul_assoc, pow_succ]⟩
  have hmul_S : ∀ g ∈ U, g * (S : PSL(2, ℤ)) ∈ U := by
    rintro g ⟨h, hh, k, rfl⟩
    exact ⟨h * ((T : PSL(2, ℤ)) ^ (k : ℕ) * (S : PSL(2, ℤ)) *
        ((T : PSL(2, ℤ)) ^ (((k : ℕ) + 3) % 6))⁻¹),
      H.mul_mem hh (closure_torusGen_coset_S_mem k), ⟨((k : ℕ) + 3) % 6, Nat.mod_lt _ (by omega)⟩,
      by simp only [mul_assoc, inv_mul_cancel, mul_one]⟩
  have h_all : ∀ x : PSL(2, ℤ), x ∈ U := fun x ↦ by
    have hx : x ∈ Subgroup.closure {(S : PSL(2, ℤ)), (T : PSL(2, ℤ))} :=
      TauCeti.ModularGroup.closure_coe_S_coe_T.symm ▸ Subgroup.mem_top x
    induction hx using Subgroup.closure_induction_right with
    | one => exact ⟨1, H.one_mem, 0, by simp⟩
    | mul_right y _ s hs hy => rcases hs with rfl | rfl <;> [exact hmul_S y hy; exact hmul_T y hy]
    | mul_inv_cancel y _ s hs hy =>
      rcases hs with rfl | rfl
      · rw [TauCeti.ModularGroup.coe_S_inv]; exact hmul_S y hy
      · exact hmul_T_inv y hy
  intro x hx
  obtain ⟨h, hh, k, rfl⟩ := h_all x
  have hTk : (T : PSL(2, ℤ)) ^ (k : ℕ) ∈ commutator PSL(2, ℤ) := by
    simpa [mul_assoc] using
      (commutator PSL(2, ℤ)).mul_mem ((commutator PSL(2, ℤ)).inv_mem (hle hh)) hx
  rw [mem_commutator_psl2z_iff, pslCharMod6Fun_def, map_pow, pslCharMod6_coe_T,
    ← ofAdd_nsmul, toAdd_ofAdd, nsmul_one, ZMod.natCast_eq_zero_iff] at hTk
  simpa [Nat.eq_zero_of_dvd_of_lt hTk k.2] using hh

/-- The commutator subgroup $[\mathrm{SL}_2(\mathbb{Z}), \mathrm{SL}_2(\mathbb{Z})]$ is
generated by `torusGenA` and `torusGenB`. -/
theorem closure_torusGenA_torusGenB :
    Subgroup.closure {torusGenA, torusGenB} = commutator SL(2, ℤ) := by
  set H := Subgroup.closure {torusGenA, torusGenB}
  have hle : H ≤ commutator SL(2, ℤ) := (Subgroup.closure_le _).mpr
    (Set.pair_subset torusGenA_mem_commutator_sl2z torusGenB_mem_commutator_sl2z)
  refine le_antisymm hle fun γ hγ ↦ ?_
  let π : SL(2, ℤ) →* PSL(2, ℤ) := QuotientGroup.mk' (Subgroup.center SL(2, ℤ))
  have hmap : H.map π = commutator PSL(2, ℤ) := by
    rw [MonoidHom.map_closure, Set.image_pair]; exact closure_coe_torusGenA_coe_torusGenB
  have hπγ : π γ ∈ commutator PSL(2, ℤ) := by
    change (γ : PSL(2, ℤ)) ∈ commutator PSL(2, ℤ)
    rw [mem_commutator_psl2z_iff, pslCharMod6Fun_coe, mem_commutator_sl2z_iff.mp hγ, map_zero]
  rw [← hmap, Subgroup.mem_map] at hπγ
  obtain ⟨h, hh, hπeq⟩ := hπγ
  have hcenter : h⁻¹ * γ ∈ commutator SL(2, ℤ) ⊓ Subgroup.center SL(2, ℤ) :=
    ⟨(commutator SL(2, ℤ)).mul_mem ((commutator SL(2, ℤ)).inv_mem (hle hh)) hγ,
      QuotientGroup.eq.mp hπeq⟩
  rw [commutator_sl2z_inf_center, Subgroup.mem_bot, inv_mul_eq_one] at hcenter
  rwa [← hcenter]

/-- The index-$2$ normal extension $\widehat{G} = \langle [\mathrm{PSL}_2(\mathbb{Z}),
\mathrm{PSL}_2(\mathbb{Z})], [T]^3 \rangle \le \mathrm{PSL}_2(\mathbb{Z})$. -/
def modularTorusExtGroup : Subgroup PSL(2, ℤ) :=
  Subgroup.closure ((commutator PSL(2, ℤ) : Set PSL(2, ℤ)) ∪ {(T : PSL(2, ℤ)) ^ 3})

theorem modularTorusExtGroup_def :
    modularTorusExtGroup =
      Subgroup.closure ((commutator PSL(2, ℤ) : Set PSL(2, ℤ)) ∪ {(T : PSL(2, ℤ)) ^ 3}) := by rfl

private lemma zmod6_two_mul_eq_zero_iff (x : ZMod 6) : 2 * x = 0 ↔ x = 0 ∨ x = 3 := by
  revert x; decide

private lemma pslCharMod6Fun_inv (g : PSL(2, ℤ)) : pslCharMod6Fun g⁻¹ = -pslCharMod6Fun g := by
  simp [pslCharMod6Fun_def]

private lemma pslCharMod6Fun_T_pow_three : pslCharMod6Fun ((T : PSL(2, ℤ)) ^ 3) = 3 := by
  rw [pslCharMod6Fun_def, map_pow, pslCharMod6_coe_T, ← ofAdd_nsmul, toAdd_ofAdd]; decide

theorem mem_modularTorusExtGroup_iff_two_mul {g : PSL(2, ℤ)} :
    g ∈ modularTorusExtGroup ↔ 2 * pslCharMod6Fun g = 0 := by
  constructor
  · intro hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with hx | rfl
      · rw [mem_commutator_psl2z_iff.mp hx, mul_zero]
      · rw [pslCharMod6Fun_T_pow_three]; decide
    | one => simp
    | mul x y _ _ hx hy => rw [pslCharMod6Fun_mul, mul_add, hx, hy, add_zero]
    | inv x _ hx => rw [pslCharMod6Fun_inv, mul_neg, hx, neg_zero]
  · intro h2
    rcases (zmod6_two_mul_eq_zero_iff (pslCharMod6Fun g)).mp h2 with h0 | h3
    · exact Subgroup.subset_closure (Or.inl (mem_commutator_psl2z_iff.mpr h0))
    · have hmem : (T : PSL(2, ℤ)) ^ (-3 : ℤ) * g ∈ commutator PSL(2, ℤ) := by
        rw [mem_commutator_psl2z_iff, pslCharMod6Fun_mul, zpow_neg, pslCharMod6Fun_inv,
          show ((T : PSL(2, ℤ)) ^ (3 : ℤ)) = (T : PSL(2, ℤ)) ^ 3 from rfl,
          pslCharMod6Fun_T_pow_three, h3]
        decide
      have hdecomp : g = (T : PSL(2, ℤ)) ^ 3 * ((T : PSL(2, ℤ)) ^ (-3 : ℤ) * g) := by
        rw [← mul_assoc, ← zpow_natCast, ← zpow_add]; simp
      rw [hdecomp]
      exact modularTorusExtGroup.mul_mem (Subgroup.subset_closure (Or.inr (Set.mem_singleton _)))
        (Subgroup.subset_closure (Or.inl hmem))

@[simp, grind =] theorem mem_modularTorusExtGroup_iff {g : PSL(2, ℤ)} :
    g ∈ modularTorusExtGroup ↔ pslCharMod6Fun g = 0 ∨ pslCharMod6Fun g = 3 :=
  mem_modularTorusExtGroup_iff_two_mul.trans (zmod6_two_mul_eq_zero_iff _)

/-- The commutator subgroup `[PSL(2, ℤ), PSL(2, ℤ)]` is contained in `modularTorusExtGroup`. -/
theorem commutator_psl2z_le_modularTorusExtGroup :
    commutator PSL(2, ℤ) ≤ modularTorusExtGroup := fun _ hg ↦
  mem_modularTorusExtGroup_iff.mpr (Or.inl (mem_commutator_psl2z_iff.mp hg))

/-- Positive witness: `[T] ^ 3` belongs to `modularTorusExtGroup`. -/
theorem coe_T_pow_three_mem_modularTorusExtGroup : (T : PSL(2, ℤ)) ^ 3 ∈ modularTorusExtGroup :=
  mem_modularTorusExtGroup_iff.mpr (Or.inr pslCharMod6Fun_T_pow_three)

/-- Positive witness: `[S]` belongs to `modularTorusExtGroup`. -/
theorem coe_S_mem_modularTorusExtGroup : (S : PSL(2, ℤ)) ∈ modularTorusExtGroup :=
  mem_modularTorusExtGroup_iff.mpr (Or.inr pslCharMod6Fun_coe_S)

/-- Negative witness: `[T]` does not belong to `modularTorusExtGroup`. -/
theorem coe_T_notMem_modularTorusExtGroup : (T : PSL(2, ℤ)) ∉ modularTorusExtGroup := by
  rw [mem_modularTorusExtGroup_iff, pslCharMod6Fun_coe_T]; decide

/-- `modularTorusExtGroup` is a normal subgroup of `PSL(2, ℤ)`. -/
instance instNormalModularTorusExtGroup : modularTorusExtGroup.Normal where
  conj_mem g hg h := by
    rw [mem_modularTorusExtGroup_iff_two_mul] at hg ⊢
    rw [pslCharMod6Fun_mul, pslCharMod6Fun_mul, pslCharMod6Fun_inv]
    simpa [add_assoc, add_comm, add_left_comm] using hg

/-- Every element of `modularTorusExtGroup` has square in `[PSL(2, ℤ), PSL(2, ℤ)]`. -/
theorem sq_mem_commutator_psl2z_of_mem_modularTorusExtGroup {g : PSL(2, ℤ)}
    (hg : g ∈ modularTorusExtGroup) : g ^ 2 ∈ commutator PSL(2, ℤ) := by
  rw [mem_commutator_psl2z_iff, sq, pslCharMod6Fun_mul, ← two_mul]
  exact mem_modularTorusExtGroup_iff_two_mul.mp hg

theorem mem_modularTorusExtGroup_iff_coset {g : PSL(2, ℤ)} :
    g ∈ modularTorusExtGroup ↔
      g ∈ commutator PSL(2, ℤ) ∨ (T : PSL(2, ℤ)) ^ (-3 : ℤ) * g ∈ commutator PSL(2, ℤ) := by
  rw [mem_modularTorusExtGroup_iff, mem_commutator_psl2z_iff, mem_commutator_psl2z_iff,
    pslCharMod6Fun_mul, zpow_neg, pslCharMod6Fun_inv,
    show ((T : PSL(2, ℤ)) ^ (3 : ℤ)) = (T : PSL(2, ℤ)) ^ 3 from rfl, pslCharMod6Fun_T_pow_three]
  refine ⟨?_, ?_⟩
  · rintro (h0 | h3); · exact Or.inl h0
    exact Or.inr (by rw [h3]; decide)
  · rintro (h0 | h3); · exact Or.inl h0
    exact Or.inr (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using h3))

private noncomputable def commutatorInExtGroupEquivFinTwo :
    modularTorusExtGroup ⧸ (commutator PSL(2, ℤ)).subgroupOf modularTorusExtGroup ≃ Fin 2 :=
  let rep : Fin 2 → modularTorusExtGroup :=
    fun | 0 => 1 | 1 => ⟨(T : PSL(2, ℤ)) ^ 3, coe_T_pow_three_mem_modularTorusExtGroup⟩
  (Equiv.ofBijective (fun i : Fin 2 ↦ (rep i :
      modularTorusExtGroup ⧸ (commutator PSL(2, ℤ)).subgroupOf modularTorusExtGroup)) ⟨by
    intro i j hij; rw [QuotientGroup.eq] at hij
    fin_cases i <;> fin_cases j <;> try rfl
    · simp only [rep, Subgroup.mem_subgroupOf, inv_one, one_mul,
        mem_commutator_psl2z_iff, pslCharMod6Fun_T_pow_three] at hij
      exact absurd hij (by decide)
    · simp only [rep, Subgroup.mem_subgroupOf, Subgroup.coe_inv, mul_one,
        mem_commutator_psl2z_iff, pslCharMod6Fun_inv, pslCharMod6Fun_T_pow_three] at hij
      exact absurd hij (by decide),
  fun q ↦ Quotient.inductionOn' q fun g ↦ by
    rcases mem_modularTorusExtGroup_iff_coset.mp g.2 with h | h
    · exact ⟨0, QuotientGroup.eq.mpr (by simpa [rep, Subgroup.mem_subgroupOf] using h)⟩
    · exact ⟨1, QuotientGroup.eq.mpr (by simpa [rep, Subgroup.mem_subgroupOf, zpow_neg] using h)⟩⟩
  ).symm

/-- The commutator subgroup `[PSL(2, ℤ), PSL(2, ℤ)]` has relative index `2` in
`modularTorusExtGroup`. -/
@[simp] theorem relIndex_commutator_psl2z_modularTorusExtGroup :
    (commutator PSL(2, ℤ)).relIndex modularTorusExtGroup = 2 := by
  rw [Subgroup.relIndex, Subgroup.index, Nat.card_congr commutatorInExtGroupEquivFinTwo,
    Nat.card_fin]

/-- The extended group `modularTorusExtGroup` has index `3` in `PSL(2, ℤ)`. -/
@[simp] theorem index_modularTorusExtGroup : modularTorusExtGroup.index = 3 := by
  have hmul := Subgroup.relIndex_mul_index commutator_psl2z_le_modularTorusExtGroup
  rw [relIndex_commutator_psl2z_modularTorusExtGroup, index_commutator_psl2z] at hmul; omega

noncomputable section

/-! ### The Modular Torus Quotient, Single-Cusp Transitivity, and Hyperelliptic Involution -/

/-- The once-punctured modular torus $M = \mathbb{H} / [\mathrm{PSL}_2(\mathbb{Z}),
\mathrm{PSL}_2(\mathbb{Z})]$. -/
abbrev ModularTorus : Type := MulAction.orbitRel.Quotient (commutator PSL(2, ℤ)) ℍ

/-- The canonical quotient projection $\pi : \mathbb{H} \to M$ onto the modular torus. -/
def modularTorusProj (z : ℍ) : ModularTorus := Quotient.mk'' z

theorem modularTorusProj_def (z : ℍ) :
    modularTorusProj z = (Quotient.mk'' z : ModularTorus) := by rfl

/-- The quotient projection `modularTorusProj : ℍ → ModularTorus` is surjective. -/
theorem modularTorusProj_surjective : Function.Surjective modularTorusProj :=
  Quotient.mk''_surjective

theorem modularTorusProj_eq_iff {z w : ℍ} :
    modularTorusProj z = modularTorusProj w ↔ ∃ γ ∈ commutator PSL(2, ℤ), γ • z = w := by
  rw [modularTorusProj_def, modularTorusProj_def, Quotient.eq'', MulAction.orbitRel_apply,
    MulAction.mem_orbit_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨γ, hγ⟩, h⟩; rw [MulAction.subgroup_smul_def] at h
    exact ⟨γ⁻¹, (commutator PSL(2, ℤ)).inv_mem hγ, by rw [← h, inv_smul_smul]⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨⟨γ⁻¹, (commutator PSL(2, ℤ)).inv_mem hγ⟩,
      by rw [MulAction.subgroup_smul_def, inv_smul_smul]⟩

theorem modularTorusProj_eq_iff_sl2z {z w : ℍ} :
    modularTorusProj z = modularTorusProj w ↔ ∃ γ ∈ commutator SL(2, ℤ), γ • z = w := by
  rw [modularTorusProj_eq_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨γ, hγ, rfl⟩
    let γ₀ := commutatorSL2ZEquivPSL2Z.symm ⟨γ, hγ⟩
    exact ⟨γ₀.1, γ₀.2, by rw [← UpperHalfPlane.pslMk_smul, coe_commutatorSL2ZEquivPSL2Z_symm_coe]⟩
  · rintro ⟨γ, hγ, rfl⟩
    refine ⟨(γ : PSL(2, ℤ)), ?_, UpperHalfPlane.pslMk_smul γ z⟩
    rw [← coe_commutatorSL2ZEquivPSL2Z_apply ⟨γ, hγ⟩]; exact (commutatorSL2ZEquivPSL2Z ⟨γ, hγ⟩).2

@[simp] theorem modularTorusProj_smul_of_mem_commutator_psl2z {γ : PSL(2, ℤ)}
    (hγ : γ ∈ commutator PSL(2, ℤ)) (z : ℍ) : modularTorusProj (γ • z) = modularTorusProj z :=
  (modularTorusProj_eq_iff.mpr ⟨γ, hγ, rfl⟩).symm

/-- The projection `modularTorusProj` is invariant under the action of `[SL(2, ℤ), SL(2, ℤ)]`. -/
theorem modularTorusProj_smul_of_mem_commutator_sl2z {γ : SL(2, ℤ)}
    (hγ : γ ∈ commutator SL(2, ℤ)) (z : ℍ) : modularTorusProj (γ • z) = modularTorusProj z :=
  (modularTorusProj_eq_iff_sl2z.mpr ⟨γ, hγ, rfl⟩).symm

private lemma coe_T_zpow_smul (n : ℤ) (z : ℍ) : ((T : PSL(2, ℤ)) ^ n) • z = (n : ℝ) +ᵥ z := by
  rw [← QuotientGroup.mk_zpow, UpperHalfPlane.pslMk_smul, UpperHalfPlane.modular_T_zpow_smul]

/-- The projection `modularTorusProj` is invariant under horizontal translation by `6 * n`. -/
theorem modularTorusProj_six_mul_int_vadd (n : ℤ) (z : ℍ) :
    modularTorusProj (((6 * n : ℤ) : ℝ) +ᵥ z) = modularTorusProj z := by
  have hmem : (T : PSL(2, ℤ)) ^ (6 * n : ℤ) ∈ commutator PSL(2, ℤ) := by
    rw [_root_.zpow_mul]; refine (commutator PSL(2, ℤ)).zpow_mem ?_ n
    rw [mem_commutator_psl2z_iff, show (T : PSL(2, ℤ)) ^ (6 : ℤ) = (T : PSL(2, ℤ)) ^ 6 from
      zpow_natCast _ 6, pslCharMod6Fun_def, map_pow, pslCharMod6_coe_T, ← ofAdd_nsmul, toAdd_ofAdd]
    decide
  simpa only [coe_T_zpow_smul] using modularTorusProj_smul_of_mem_commutator_psl2z hmem z

/-- The projection `modularTorusProj` is `6`-periodic under horizontal translation. -/
theorem modularTorusProj_six_vadd (z : ℍ) :
    modularTorusProj ((6 : ℝ) +ᵥ z) = modularTorusProj z := by
  simpa using modularTorusProj_six_mul_int_vadd 1 z

private def modularTorusInvolutionFun : ModularTorus → ModularTorus :=
  Quotient.lift (fun z : ℍ ↦ modularTorusProj ((3 : ℝ) +ᵥ z)) fun z w h ↦ by
    obtain ⟨⟨γ, hγ⟩, hγw⟩ := MulAction.orbitRel_apply.mp h
    dsimp only at hγw; rw [MulAction.subgroup_smul_def] at hγw
    have hconj : ((T : PSL(2, ℤ)) ^ (3 : ℤ)) * γ * ((T : PSL(2, ℤ)) ^ (3 : ℤ))⁻¹ ∈
        commutator PSL(2, ℤ) :=
      (Subgroup.commutator_normal (⊤ : Subgroup PSL(2, ℤ)) ⊤).conj_mem γ hγ _
    have hact : (((T : PSL(2, ℤ)) ^ (3 : ℤ)) * γ * ((T : PSL(2, ℤ)) ^ (3 : ℤ))⁻¹) •
        ((3 : ℝ) +ᵥ w) = (3 : ℝ) +ᵥ z := by
      rw [mul_smul, mul_smul, show (3 : ℝ) = ((3 : ℤ) : ℝ) by norm_num, ← coe_T_zpow_smul 3 w,
        inv_smul_smul, hγw, coe_T_zpow_smul]
    exact (modularTorusProj_eq_iff.mpr ⟨_, hconj, hact⟩).symm

private lemma modularTorusInvolutionFun_involutive :
    Function.Involutive modularTorusInvolutionFun :=
  fun q ↦ Quotient.inductionOn' q fun z ↦ by
    change modularTorusProj ((3 : ℝ) +ᵥ ((3 : ℝ) +ᵥ z)) = modularTorusProj z
    rw [vadd_vadd, show (3 : ℝ) + 3 = 6 by norm_num, modularTorusProj_six_vadd]

/-- The hyperelliptic involution on `ModularTorus`, induced by $z \mapsto z + 3$ on $\mathbb{H}$. -/
def modularTorusInvolution : ModularTorus ≃ ModularTorus where
  toFun := modularTorusInvolutionFun
  invFun := modularTorusInvolutionFun
  left_inv := modularTorusInvolutionFun_involutive
  right_inv := modularTorusInvolutionFun_involutive

@[simp, grind =] theorem modularTorusInvolution_apply (z : ℍ) :
    modularTorusInvolution (modularTorusProj z) = modularTorusProj ((3 : ℝ) +ᵥ z) := by rfl

@[simp] theorem modularTorusInvolution_symm :
    modularTorusInvolution.symm = modularTorusInvolution := by rfl

/-- The hyperelliptic involution `modularTorusInvolution` is an involution. -/
theorem modularTorusInvolution_involutive : Function.Involutive modularTorusInvolution :=
  modularTorusInvolution.left_inv

@[simp] theorem modularTorusInvolution_self (q : ModularTorus) :
    modularTorusInvolution (modularTorusInvolution q) = q := modularTorusInvolution.left_inv q

/-- Every coset representative $\sigma \in \widehat{G} \setminus G$ acts on `ModularTorus` as the
hyperelliptic involution. -/
theorem modularTorusInvolution_eq_proj_smul {σ : PSL(2, ℤ)} (hσ : σ ∈ modularTorusExtGroup)
    (hnot : σ ∉ commutator PSL(2, ℤ)) (z : ℍ) :
    modularTorusInvolution (modularTorusProj z) = modularTorusProj (σ • z) := by
  have hchar : pslCharMod6Fun σ = 3 :=
    (mem_modularTorusExtGroup_iff.mp hσ).resolve_left (hnot ∘ mem_commutator_psl2z_iff.mpr)
  have hmem : σ * ((T : PSL(2, ℤ)) ^ (3 : ℤ))⁻¹ ∈ commutator PSL(2, ℤ) := by
    rw [mem_commutator_psl2z_iff, pslCharMod6Fun_mul, pslCharMod6Fun_inv,
      show ((T : PSL(2, ℤ)) ^ (3 : ℤ)) = (T : PSL(2, ℤ)) ^ 3 from rfl,
      pslCharMod6Fun_T_pow_three, hchar]
    decide
  rw [modularTorusInvolution_apply, show (3 : ℝ) = ((3 : ℤ) : ℝ) by norm_num, ← coe_T_zpow_smul 3 z]
  simpa only [← mul_smul, inv_mul_cancel_right] using
    (modularTorusProj_smul_of_mem_commutator_psl2z hmem ((T : PSL(2, ℤ)) ^ (3 : ℤ) • z)).symm

/-- The modular inversion `S : z ↦ -1/z` descends to the hyperelliptic involution on
`ModularTorus`. -/
theorem modularTorusInvolution_eq_proj_S_smul (z : ℍ) :
    modularTorusInvolution (modularTorusProj z) = modularTorusProj (S • z) := by
  have hS_not : (S : PSL(2, ℤ)) ∉ commutator PSL(2, ℤ) := by
    rw [mem_commutator_psl2z_iff, pslCharMod6Fun_coe_S]; decide
  simpa only [UpperHalfPlane.pslMk_smul] using
    modularTorusInvolution_eq_proj_smul coe_S_mem_modularTorusExtGroup hS_not z

/-- The modular torus `ModularTorus` is nontrivial (distinct points `2i` and `3i` in `𝒟ᵒ` have
distinct projections). -/
instance instNontrivialModularTorus : Nontrivial ModularTorus := by
  let w₁ : ℍ := ⟨2 * Complex.I, by simp⟩
  let w₂ : ℍ := ⟨3 * Complex.I, by simp⟩
  have hw₁ : w₁ ∈ 𝒟ᵒ := by simp [ModularGroup.fdo, w₁, Complex.normSq_apply]; norm_num
  have hw₂ : w₂ ∈ 𝒟ᵒ := by simp [ModularGroup.fdo, w₂, Complex.normSq_apply]; norm_num
  refine ⟨⟨modularTorusProj w₁, modularTorusProj w₂, fun h ↦ ?_⟩⟩
  obtain ⟨γ, hγ, hsmul⟩ := modularTorusProj_eq_iff_sl2z.mp h
  rcases ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fd hw₁
      (hsmul ▸ ModularGroup.fdo_subset_fd hw₂) with rfl | rfl
  · simp [UpperHalfPlane.ext_iff, w₁, w₂] at hsmul
  · exact neg_one_notMem_commutator_sl2z hγ

/-- Every element of `PSL(2, ℤ)` factors as `g * [T] ^ k` with `g ∈ [PSL(2, ℤ), PSL(2, ℤ)]` and
`k : Fin 6`. -/
theorem exists_commutator_psl2z_mul_T_pow (γ : PSL(2, ℤ)) :
    ∃ g ∈ commutator PSL(2, ℤ), ∃ k : Fin 6, γ = g * (T : PSL(2, ℤ)) ^ (k : ℕ) := by
  let k : Fin 6 := ⟨(pslCharMod6Fun γ).val, ZMod.val_lt _⟩
  have hTk : pslCharMod6Fun ((T : PSL(2, ℤ)) ^ (k : ℕ)) = pslCharMod6Fun γ := by
    rw [pslCharMod6Fun_def, map_pow, pslCharMod6_coe_T, ← ofAdd_nsmul, toAdd_ofAdd, nsmul_one]
    exact ZMod.natCast_zmod_val (pslCharMod6Fun γ)
  refine ⟨γ * ((T : PSL(2, ℤ)) ^ (k : ℕ))⁻¹, ?_, k, by simp⟩
  rw [mem_commutator_psl2z_iff, pslCharMod6Fun_mul, pslCharMod6Fun_inv, hTk, add_neg_cancel]

/-- Every element of `SL(2, ℤ)` factors as `g * T ^ k` with `g ∈ [SL(2, ℤ), SL(2, ℤ)]` and
`k : Fin 12`. -/
theorem exists_commutator_sl2z_mul_T_pow (γ : SL(2, ℤ)) :
    ∃ g ∈ commutator SL(2, ℤ), ∃ k : Fin 12, γ = g * T ^ (k : ℕ) := by
  let k : Fin 12 := ⟨(charMod12Fun γ).val, ZMod.val_lt _⟩
  refine ⟨γ * (T ^ (k : ℕ))⁻¹, ?_, k, by simp⟩
  rw [mem_commutator_sl2z_iff, charMod12Fun_mul, charMod12Fun_inv, charMod12Fun_pow,
    charMod12Fun_T, nsmul_one, ZMod.natCast_zmod_val (charMod12Fun γ), add_neg_cancel]

/-- A boundary point `ξ : OnePoint ℝ` is a rational cusp if `ξ = ∞` or `ξ = (r : ℝ)` for some
`r : ℚ`. -/
def isCusp (ξ : OnePoint ℝ) : Prop := ξ = (∞ : OnePoint ℝ) ∨ ∃ r : ℚ, ξ = (r : ℝ)

theorem isCusp_def (ξ : OnePoint ℝ) :
    isCusp ξ ↔ ξ = (∞ : OnePoint ℝ) ∨ ∃ r : ℚ, ξ = (r : ℝ) := Iff.rfl

@[simp] theorem isCusp_infty : isCusp (∞ : OnePoint ℝ) := Or.inl rfl

@[simp] theorem isCusp_ratCast (r : ℚ) : isCusp ((r : ℝ) : OnePoint ℝ) := Or.inr ⟨r, rfl⟩

/-- Negative witness: `√2` is not a rational cusp. -/
theorem not_isCusp_sqrt_two : ¬ isCusp ((Real.sqrt 2 : ℝ) : OnePoint ℝ) := by
  rintro (h | ⟨r, h⟩)
  · exact OnePoint.coe_ne_infty _ h
  · exact irrational_sqrt_two.ne_rat r (OnePoint.coe_injective h)

theorem isCusp_sl2z_smul_iff (γ : SL(2, ℤ)) (ξ : OnePoint ℝ) :
    isCusp (sl2zToPSL2R γ • ξ) ↔ isCusp ξ := by
  suffices ∀ (A : SL(2, ℤ)) (η : OnePoint ℝ), isCusp η → isCusp (sl2zToPSL2R A • η) from
    ⟨fun h ↦ by
      simpa only [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] using
        this γ⁻¹ (sl2zToPSL2R γ • ξ) h, this γ ξ⟩
  intro A η hη; rw [sl2zToPSL2R_apply, OnePoint.pslMk_smul]
  rcases hη with rfl | ⟨r, rfl⟩
  · rw [OnePoint.smul_infty_eq_ite]; split_ifs
    · exact isCusp_infty
    · simpa [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, Rat.cast_div] using
        isCusp_ratCast ((A 0 0 : ℚ) / (A 1 0 : ℚ))
  · rw [OnePoint.smul_some_eq_ite]; split_ifs
    · exact isCusp_infty
    · simpa [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, Rat.cast_div, Rat.cast_add,
        Rat.cast_mul] using
        isCusp_ratCast (((A 0 0 : ℚ) * r + (A 0 1 : ℚ)) / ((A 1 0 : ℚ) * r + (A 1 1 : ℚ)))

theorem isCusp_psl2z_smul_iff (γ : PSL(2, ℤ)) (ξ : OnePoint ℝ) :
    isCusp (psl2zToPSL2R γ • ξ) ↔ isCusp ξ := by
  induction γ using QuotientGroup.induction_on with | H A =>
  simpa only [psl2zToPSL2R_mk] using isCusp_sl2z_smul_iff A ξ

private lemma sl2z_matrix_of_isCoprime {p q : ℤ} (hcop : IsCoprime p q) :
    ∃ γ : SL(2, ℤ), γ 0 0 = p ∧ γ 1 0 = q := by
  obtain ⟨d, b, hbez⟩ := hcop
  exact ⟨⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => p | 0, 1 => -b | 1, 0 => q | 1, 1 => d,
    by rw [Matrix.det_fin_two]; simp; linear_combination hbez⟩, rfl, rfl⟩

private lemma isCoprime_sl2z_col0 (γ : SL(2, ℤ)) : IsCoprime (γ 0 0) (γ 1 0) :=
  ⟨γ 1 1, -γ 0 1, by have h := γ.det_coe; rw [Matrix.det_fin_two] at h; linear_combination h⟩

theorem isCusp_iff_exists_sl2z_smul_infty {ξ : OnePoint ℝ} :
    isCusp ξ ↔ ∃ γ : SL(2, ℤ), sl2zToPSL2R γ • (∞ : OnePoint ℝ) = ξ := by
  refine ⟨?_, fun ⟨γ, h⟩ ↦ h ▸ (isCusp_sl2z_smul_iff γ ∞).mpr isCusp_infty⟩
  rintro (rfl | ⟨r, rfl⟩); · exact ⟨1, by simp⟩
  have hcop : IsCoprime r.num (r.den : ℤ) := by
    have hnat : IsCoprime (r.num.natAbs : ℤ) (r.den : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr r.reduced
    rcases Int.natAbs_eq r.num with h | h; · exact h ▸ hnat
    exact (show r.num = -(r.num.natAbs : ℤ) by omega) ▸ hnat.neg_left
  obtain ⟨γ, h00, h10⟩ := sl2z_matrix_of_isCoprime hcop
  refine ⟨γ, ?_⟩
  rw [sl2zToPSL2R_apply, Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_coe_iff]
  have hq0 : ((r.den : ℤ) : ℝ) ≠ 0 := mod_cast r.den_nz
  refine ⟨by simp [h10], ?_⟩
  simp only [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply, eq_intCast, h00, h10]
  rw [show (r : ℝ) = ((r.num : ℤ) : ℝ) / ((r.den : ℤ) : ℝ) by simpa using Rat.cast_def r,
    div_mul_cancel₀ _ hq0]

theorem isCusp_iff_exists_psl2z_smul_infty {ξ : OnePoint ℝ} :
    isCusp ξ ↔ ∃ γ : PSL(2, ℤ), psl2zToPSL2R γ • (∞ : OnePoint ℝ) = ξ := by
  rw [isCusp_iff_exists_sl2z_smul_infty]
  refine ⟨fun ⟨γ, hγ⟩ ↦ ⟨(γ : PSL(2, ℤ)), by rwa [psl2zToPSL2R_mk]⟩, fun ⟨γ, hγ⟩ ↦ ?_⟩
  induction γ using QuotientGroup.induction_on with | H A => exact ⟨A, by rwa [← psl2zToPSL2R_mk]⟩

/-- Single-cusp orbit theorem: every rational cusp lies in the `[PSL(2, ℤ), PSL(2, ℤ)]`-orbit
of `∞`. -/
theorem isCusp_iff_exists_commutator_psl2z_smul_infty {ξ : OnePoint ℝ} :
    isCusp ξ ↔ ∃ γ ∈ commutator PSL(2, ℤ), psl2zToPSL2R γ • (∞ : OnePoint ℝ) = ξ := by
  rw [isCusp_iff_exists_psl2z_smul_infty]
  refine ⟨?_, fun ⟨γ, _, hγ⟩ ↦ ⟨γ, hγ⟩⟩
  rintro ⟨γ, rfl⟩
  obtain ⟨g, hg, k, rfl⟩ := exists_commutator_psl2z_mul_T_pow γ
  refine ⟨g, hg, ?_⟩
  rw [map_mul, map_pow, TauCeti.UpperHalfPlane.psl2zToPSL2R_T, mul_smul]
  have hTk : (upperRightHom (1 : ℝ) ^ (k : ℕ)) • (∞ : OnePoint ℝ) = (∞ : OnePoint ℝ) := by
    induction (k : ℕ) with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_smul, upperRightHom_smul_infty, ih]
  rw [hTk]

/-- Transitivity of `[PSL(2, ℤ), PSL(2, ℤ)]` on rational cusps. -/
theorem exists_commutator_psl2z_smul_eq_of_isCusp {ξ η : OnePoint ℝ}
    (hξ : isCusp ξ) (hη : isCusp η) :
    ∃ γ ∈ commutator PSL(2, ℤ), psl2zToPSL2R γ • ξ = η := by
  obtain ⟨g₁, hg₁, rfl⟩ := isCusp_iff_exists_commutator_psl2z_smul_infty.mp hξ
  obtain ⟨g₂, hg₂, rfl⟩ := isCusp_iff_exists_commutator_psl2z_smul_infty.mp hη
  refine ⟨g₂ * g₁⁻¹, (commutator PSL(2, ℤ)).mul_mem hg₂ ((commutator PSL(2, ℤ)).inv_mem hg₁), ?_⟩
  rw [map_mul, map_inv, mul_smul, inv_smul_smul]

/-- Every coprime Ford horoball `fordHoroball p q` is a `[SL(2, ℤ), SL(2, ℤ)]`-translate of
`inftyHoroball 1`. -/
theorem exists_commutator_sl2z_smul_inftyHoroball_one {p q : ℤ} (hcop : IsCoprime p q) :
    ∃ γ ∈ commutator SL(2, ℤ), γ • inftyHoroball 1 = fordHoroball p q := by
  obtain ⟨γ₀, h00, h10⟩ := sl2z_matrix_of_isCoprime hcop
  obtain ⟨γ, hγ, k, rfl⟩ := exists_commutator_sl2z_mul_T_pow γ₀
  have hcT : (T ^ (k : ℕ) : SL(2, ℤ)) 1 0 = 0 := by
    rw [show (T ^ (k : ℕ) : SL(2, ℤ)) = T ^ ((k : ℕ) : ℤ) from (zpow_natCast T k).symm, coe_T_zpow]
    simp
  exact ⟨γ, hγ, by rw [← h00, ← h10, ← smul_inftyHoroball_one (γ * T ^ (k : ℕ)), mul_smul,
    smul_inftyHoroball_one_of_c_eq_zero hcT]⟩

/-- Every coprime Ford horocycle `fordHorocycle p q` is a `[SL(2, ℤ), SL(2, ℤ)]`-translate of
`fordHorocycle 1 0`. -/
theorem exists_commutator_sl2z_smul_fordHorocycle_one_zero {p q : ℤ} (hcop : IsCoprime p q) :
    ∃ γ ∈ commutator SL(2, ℤ), γ • fordHorocycle 1 0 = fordHorocycle p q := by
  obtain ⟨γ₀, h00, h10⟩ := sl2z_matrix_of_isCoprime hcop
  obtain ⟨γ, hγ, k, rfl⟩ := exists_commutator_sl2z_mul_T_pow γ₀
  have hT_fix : (T ^ (k : ℕ) : SL(2, ℤ)) • fordHorocycle 1 0 = fordHorocycle 1 0 := by
    rw [fordHorocycle_one_zero]; ext τ
    rw [Set.mem_smul_set_iff_inv_smul_mem, mem_inftyHorocycle_iff, mem_inftyHorocycle_iff,
      ← zpow_natCast, ← zpow_neg, ModularGroup.im_T_zpow_smul]
  refine ⟨γ, hγ, ?_⟩
  rw [← h00, ← h10, ← show (γ * T ^ (k : ℕ)) • fordHorocycle 1 0 = γ • fordHorocycle 1 0 from
    by rw [mul_smul, hT_fix], smul_fordHorocycle]; simp

/-- The `[SL(2, ℤ), SL(2, ℤ)]`-orbit of `inftyHoroball 1` is the union of all coprime Ford
horoballs. -/
theorem iUnion_commutator_sl2z_smul_inftyHoroball_one :
    (⋃ γ ∈ commutator SL(2, ℤ), γ • inftyHoroball 1) =
      ⋃ (p : ℤ) (q : ℤ) (_ : IsCoprime p q), fordHoroball p q := by
  ext z; simp only [Set.mem_iUnion, exists_prop]
  refine ⟨?_, ?_⟩
  · rintro ⟨γ, -, hz⟩
    exact ⟨γ 0 0, γ 1 0, isCoprime_sl2z_col0 γ, smul_inftyHoroball_one γ ▸ hz⟩
  · rintro ⟨p, q, hcop, hz⟩
    obtain ⟨γ, hγ, hsmul⟩ := exists_commutator_sl2z_smul_inftyHoroball_one hcop
    exact ⟨γ, hγ, hsmul.symm ▸ hz⟩

/-- The `[SL(2, ℤ), SL(2, ℤ)]`-orbit of `fordHorocycle 1 0` is the union of all coprime Ford
horocycles. -/
theorem iUnion_commutator_sl2z_smul_fordHorocycle_one_zero :
    (⋃ γ ∈ commutator SL(2, ℤ), γ • fordHorocycle 1 0) =
      ⋃ (p : ℤ) (q : ℤ) (_ : IsCoprime p q), fordHorocycle p q := by
  ext z; simp only [Set.mem_iUnion, exists_prop]
  refine ⟨?_, ?_⟩
  · rintro ⟨γ, -, hz⟩
    rw [smul_fordHorocycle] at hz
    exact ⟨γ 0 0, γ 1 0, isCoprime_sl2z_col0 γ, by simpa using hz⟩
  · rintro ⟨p, q, hcop, hz⟩
    obtain ⟨γ, hγ, hsmul⟩ := exists_commutator_sl2z_smul_fordHorocycle_one_zero hcop
    exact ⟨γ, hγ, hsmul.symm ▸ hz⟩

/-- The maximal embedded cusp neighborhood in `ModularTorus`, image of `inftyHoroball 1`. -/
def modularTorusCusp : Set ModularTorus := modularTorusProj '' inftyHoroball 1

theorem modularTorusCusp_def : modularTorusCusp = modularTorusProj '' inftyHoroball 1 := by rfl

/-- The boundary horocycle of the maximal embedded cusp neighborhood in `ModularTorus`. -/
def modularTorusCuspBoundary : Set ModularTorus := modularTorusProj '' inftyHorocycle 1

theorem modularTorusCuspBoundary_def :
    modularTorusCuspBoundary = modularTorusProj '' inftyHorocycle 1 := by rfl

theorem mem_modularTorusCusp_iff {z : ℍ} :
    modularTorusProj z ∈ modularTorusCusp ↔ ∃ p q : ℤ, IsCoprime p q ∧ z ∈ fordHoroball p q := by
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw, hproj⟩; obtain ⟨γ, _, hγw⟩ := modularTorusProj_eq_iff_sl2z.mp hproj
    exact ⟨γ 0 0, γ 1 0, isCoprime_sl2z_col0 γ,
      smul_inftyHoroball_one γ ▸ Set.mem_smul_set.mpr ⟨w, hw, hγw⟩⟩
  · rintro ⟨p, q, hcop, hz⟩
    obtain ⟨γ, hγ, hsmul⟩ := exists_commutator_sl2z_smul_inftyHoroball_one hcop
    exact ⟨γ⁻¹ • z, (Set.mem_smul_set_iff_inv_smul_mem.mp (hsmul.symm ▸ hz) :),
      modularTorusProj_smul_of_mem_commutator_sl2z ((commutator SL(2, ℤ)).inv_mem hγ) z⟩

theorem mem_modularTorusCuspBoundary_iff {z : ℍ} :
    modularTorusProj z ∈ modularTorusCuspBoundary ↔
      ∃ p q : ℤ, IsCoprime p q ∧ z ∈ fordHorocycle p q := by
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw, hproj⟩; obtain ⟨γ, _, hγw⟩ := modularTorusProj_eq_iff_sl2z.mp hproj
    have hz : z ∈ γ • fordHorocycle 1 0 :=
      fordHorocycle_one_zero.symm ▸ Set.mem_smul_set.mpr ⟨w, hw, hγw⟩
    rw [smul_fordHorocycle] at hz
    exact ⟨γ 0 0, γ 1 0, isCoprime_sl2z_col0 γ, by simpa using hz⟩
  · rintro ⟨p, q, hcop, hz⟩
    obtain ⟨γ, hγ, hsmul⟩ := exists_commutator_sl2z_smul_fordHorocycle_one_zero hcop
    refine ⟨γ⁻¹ • z, ?_,
      modularTorusProj_smul_of_mem_commutator_sl2z ((commutator SL(2, ℤ)).inv_mem hγ) z⟩
    rw [← fordHorocycle_one_zero, ← Set.mem_smul_set_iff_inv_smul_mem, hsmul]; exact hz

end

end ModularGroup
