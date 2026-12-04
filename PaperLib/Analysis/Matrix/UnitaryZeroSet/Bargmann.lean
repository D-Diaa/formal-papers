module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.UnitaryGroup

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Real.Sqrt
import PaperLib.Analysis.Matrix.UnitaryZeroSet.Unitary
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# Entry Non-Vanishing and Generic Bargmann Phases on Complex Unitary Groups

This module applies the real-analytic zero-set theorems on $U(n)$ from
`PaperLib.Analysis.Matrix.UnitaryZeroSet.Unitary` to establish two generic properties needed in
quantum probability and Kirkwood--Dirac analysis:

1. Complex unitary matrices with no zero entries form an open, dense subset of $U(n)$ of
   normalized Haar probability $1$.
2. Complex unitary matrices whose Bargmann invariants
   $\Delta_{k,k';j,j'}(U) = U_{kj} \overline{U_{k'j}} \overline{U_{kj'}} U_{k'j'}$ avoid the
   positive real half-line for all distinct indices $k \ne k'$ and $j \ne j'$ (in particular, all
   phase differences $\phi_{kj} - \phi_{k'j} \not\equiv \phi_{kj'} - \phi_{k'j'} \pmod{2\pi}$)
   likewise form an open, dense subset of $U(n)$ of normalized Haar probability $1$.

For $d = 2$, unitarity forces every Bargmann quartet to be negative real as soon as all entries
are nonzero, whereas for $d \ge 3$ an explicit block-embedded $3 \times 3$ unitary matrix realizes
$\mathrm{Im}\,\Delta = 1/12 \ne 0$.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Matrix.UnitaryGroup.bargmannQuartet`,
  `PaperLib.Matrix.UnitaryGroup.genericBargmann`: four-entry Bargmann quartet invariant and the
  generic Bargmann subset of $U(n)$.

## Main results

* `PaperLib.Matrix.UnitaryGroup.isOpen_forall_entry_ne_zero`,
  `PaperLib.Matrix.UnitaryGroup.dense_forall_entry_ne_zero`,
  `PaperLib.Matrix.UnitaryGroup.haarProb_exists_entry_eq_zero`: openness, density, and
  Haar-fullness of nowhere-vanishing unitary matrices.
* `PaperLib.Matrix.UnitaryGroup.bargmannQuartet_def`,
  `PaperLib.Matrix.UnitaryGroup.mem_genericBargmann_iff`,
  `PaperLib.Matrix.UnitaryGroup.isOpen_genericBargmann`,
  `PaperLib.Matrix.UnitaryGroup.dense_genericBargmann`,
  `PaperLib.Matrix.UnitaryGroup.haarProb_compl_genericBargmann`: definitional characterization,
  openness, density, and full normalized Haar probability of `genericBargmann n` for every finite
  dimension $n$.
* `PaperLib.Matrix.UnitaryGroup.finTwo_bargmannQuartet_eq_neg`: exact negative real identity on
  $U(n)$ when `Fintype.card n = 2`.
* `PaperLib.Matrix.UnitaryGroup.finTwo_offDiag_zero_small`,
  `PaperLib.Matrix.UnitaryGroup.finTwo_bargmannQuartet_im_eq_zero`: concrete $U(2)$ exclusion
  and negative-real witnesses.

## References

* J. E. Humphreys, *Linear Algebraic Groups*, Graduate Texts in Mathematics **21**, Springer, 1975.
* R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press, 1991.
* A. Horn, *Doubly stochastic matrices and the diagonal of a rotation matrix*, Amer. J. Math. **76**
  (1954), no. 3, 620–630.
* C. A. Berger and L. A. Coburn, *Toeplitz operators on the Segal–Bargmann space*, Trans. Amer.
  Math. Soc. **301** (1987), no. 2, 813–829.
* B. C. Hall, *The Segal–Bargmann "coherent state" transform for compact Lie groups*, J. Funct.
  Anal. **122** (1994), no. 1, 103–151.
-/

public section

open Filter MeasureTheory Set Topology
open _root_.Matrix
open scoped _root_.Matrix

namespace PaperLib.Matrix.UnitaryGroup

/-! ### 1. Generic Entry Non-Vanishing on $U(n)$ -/

section EntryNonVanishing

private lemma analyticOnNhd_entry {n : Type*} [Fintype n] (i j : n) :
    AnalyticOnNhd ℝ (fun A : n → n → ℂ ↦ A i j) Set.univ := fun A₀ _ ↦
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℂ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ n → ℂ) i)).analyticAt A₀

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma exists_entry_ne_zero (i j : n) :
    ∃ U₀ : Matrix.unitaryGroup n ℂ, (U₀ : Matrix n n ℂ) i j ≠ 0 := by
  refine ⟨⟨(Equiv.swap i j).permMatrix ℂ, Matrix.permMatrix_mem_unitary _⟩, ?_⟩
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

/-- Unitary matrices with all entries nonzero form an open subset of `Matrix.unitaryGroup n ℂ`. -/
theorem isOpen_forall_entry_ne_zero :
    IsOpen {U : Matrix.unitaryGroup n ℂ | ∀ i j, (U : Matrix n n ℂ) i j ≠ 0} := by
  have h := isOpen_setOf_forall_ne_zero (n := n) (ι := n × n)
    (f := fun p (A : n → n → ℂ) ↦ A p.1 p.2)
    fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1)
  simpa [Prod.forall] using h

/-- Unitary matrices with all entries nonzero form a dense subset of `Matrix.unitaryGroup n ℂ`. -/
theorem dense_forall_entry_ne_zero :
    Dense {U : Matrix.unitaryGroup n ℂ | ∀ i j, (U : Matrix n n ℂ) i j ≠ 0} := by
  have h := dense_setOf_forall_ne_zero (n := n) (ι := n × n)
    (f := fun p (A : n → n → ℂ) ↦ A p.1 p.2)
    (fun p ↦ analyticOnNhd_entry p.1 p.2)
    (fun p ↦ exists_entry_ne_zero p.1 p.2)
  simpa [Prod.forall] using h

/-- The set of unitary matrices having at least one zero entry has normalized Haar measure zero. -/
theorem haarProb_exists_entry_eq_zero :
    TauCeti.haarProb (Matrix.unitaryGroup n ℂ)
        {U : Matrix.unitaryGroup n ℂ | ∃ i j, (U : Matrix n n ℂ) i j = 0} = 0 := by
  have h := haarProb_setOf_exists_eq_zero (n := n) (ι := n × n)
    (f := fun p (A : n → n → ℂ) ↦ A p.1 p.2)
    (fun p ↦ analyticOnNhd_entry p.1 p.2)
    (fun p ↦ exists_entry_ne_zero p.1 p.2)
  simpa [Prod.exists] using h

end EntryNonVanishing

/-! ### 2. Bargmann Quartet Genericity on $U(n)$ -/

section BargmannGenericity

/-- Four-entry Bargmann invariant $U_{kj} \overline{U_{k'j}} \overline{U_{kj'}} U_{k'j'}$
associated with row indices `k, k'` and column indices `j, j'`. -/
@[expose] def bargmannQuartet {n : Type*} (U : Matrix n n ℂ) (k k' j j' : n) : ℂ :=
  U k j * star (U k' j) * star (U k j') * U k' j'

/-- Definitional unfolding of `PaperLib.Matrix.UnitaryGroup.bargmannQuartet`. -/
theorem bargmannQuartet_def {n : Type*} (U : Matrix n n ℂ) (k k' j j' : n) :
    bargmannQuartet U k k' j j' = U k j * star (U k' j) * star (U k j') * U k' j' :=
  rfl

private lemma analyticOnNhd_bargmannQuartet {n : Type*} [Fintype n] (k k' j j' : n) :
    AnalyticOnNhd ℝ (fun A : n → n → ℂ ↦ bargmannQuartet (Matrix.of A) k k' j j') Set.univ := by
  intro A₀ _
  have hkj : AnalyticAt ℝ (fun A : n → n → ℂ ↦ A k j) A₀ :=
    analyticOnNhd_entry k j A₀ (Set.mem_univ _)
  have hk'j : AnalyticAt ℝ (fun A : n → n → ℂ ↦ star (A k' j)) A₀ :=
    (Complex.conjCLE.analyticAt _).comp (analyticOnNhd_entry k' j A₀ (Set.mem_univ _))
  have hkj' : AnalyticAt ℝ (fun A : n → n → ℂ ↦ star (A k j')) A₀ :=
    (Complex.conjCLE.analyticAt _).comp (analyticOnNhd_entry k j' A₀ (Set.mem_univ _))
  have hk'j' : AnalyticAt ℝ (fun A : n → n → ℂ ↦ A k' j') A₀ :=
    analyticOnNhd_entry k' j' A₀ (Set.mem_univ _)
  refine (((hkj.mul hk'j).mul hkj').mul hk'j').congr ?_
  filter_upwards with A
  simp [bargmannQuartet_def]

private lemma continuous_bargmannQuartet {n : Type*} (k k' j j' : n) :
    Continuous fun M : Matrix n n ℂ ↦ bargmannQuartet M k k' j j' := by
  have hk1 : Continuous fun M : Matrix n n ℂ ↦ M k j :=
    Continuous.matrix_elem continuous_id k j
  have hk2 : Continuous fun M : Matrix n n ℂ ↦ star (M k' j) :=
    continuous_star.comp (Continuous.matrix_elem continuous_id k' j)
  have hk3 : Continuous fun M : Matrix n n ℂ ↦ star (M k j') :=
    continuous_star.comp (Continuous.matrix_elem continuous_id k j')
  have hk4 : Continuous fun M : Matrix n n ℂ ↦ M k' j' :=
    Continuous.matrix_elem continuous_id k' j'
  exact (((hk1.mul hk2).mul hk3).mul hk4).congr fun M ↦ (bargmannQuartet_def M k k' j j').symm

/-- Subset of `Matrix.unitaryGroup n ℂ` consisting of matrices with all entries nonzero whose
Bargmann quartet `bargmannQuartet (U : Matrix n n ℂ) k k' j j'` avoids the non-negative real axis
(so $\phi_{k,j} - \phi_{k',j} \not\equiv \phi_{k,j'} - \phi_{k',j'} \pmod{2\pi}$) for all
distinct `k ≠ k'` and `j ≠ j'`. -/
def genericBargmann (n : Type*) [Fintype n] [DecidableEq n] :
    Set (Matrix.unitaryGroup n ℂ) :=
  {U | (∀ k j, U k j ≠ 0) ∧
    ∀ k k' j j', k ≠ k' → j ≠ j' →
      (bargmannQuartet (U : Matrix n n ℂ) k k' j j').im ≠ 0 ∨
        (bargmannQuartet (U : Matrix n n ℂ) k k' j j').re < 0}

/-- Membership characterization for `PaperLib.Matrix.UnitaryGroup.genericBargmann`. -/
@[grind =]
theorem mem_genericBargmann_iff {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix.unitaryGroup n ℂ} :
    U ∈ genericBargmann n ↔
      (∀ k j, U k j ≠ 0) ∧
        ∀ k k' j j', k ≠ k' → j ≠ j' →
          (bargmannQuartet (U : Matrix n n ℂ) k k' j j').im ≠ 0 ∨
            (bargmannQuartet (U : Matrix n n ℂ) k k' j j').re < 0 :=
  Iff.rfl

/-- In dimension `Fintype.card n = 2`, column orthogonality forces every Bargmann quartet on `U(n)`
to be non-positive real:
$\Delta_{k,k';j,j'}(U) = -\|U_{k'j}\|^2 \|U_{k'j'}\|^2$. -/
theorem finTwo_bargmannQuartet_eq_neg {n : Type*} [Fintype n] [DecidableEq n]
    (hcard : Fintype.card n = 2) (U : Matrix.unitaryGroup n ℂ) {k k' j j' : n}
    (hk : k ≠ k') (hj : j ≠ j') :
    bargmannQuartet (U : Matrix n n ℂ) k k' j j' =
      -((‖U k' j‖ ^ 2 * ‖U k' j'‖ ^ 2 : ℝ) : ℂ) := by
  have huniv : ({k, k'} : Finset n) = Finset.univ := by
    refine Finset.eq_univ_of_card {k, k'} ?_
    rw [Finset.card_pair hk, hcard]
  have hcol : ∑ r : n, star ((U : Matrix n n ℂ) r j') * (U : Matrix n n ℂ) r j = 0 := by
    have hUU := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp U.2) j') j
    simpa [Matrix.mul_apply, Matrix.one_apply, hj.symm] using hUU
  have hpair : star ((U : Matrix n n ℂ) k j') * (U : Matrix n n ℂ) k j +
      star ((U : Matrix n n ℂ) k' j') * (U : Matrix n n ℂ) k' j = 0 := by
    simpa [← huniv, Finset.sum_pair hk] using hcol
  have hsub : star ((U : Matrix n n ℂ) k j') * (U : Matrix n n ℂ) k j =
      -(star ((U : Matrix n n ℂ) k' j') * (U : Matrix n n ℂ) k' j) :=
    eq_neg_of_add_eq_zero_left hpair
  have hmul : bargmannQuartet (U : Matrix n n ℂ) k k' j j' =
      (star ((U : Matrix n n ℂ) k j') * (U : Matrix n n ℂ) k j) *
        (star ((U : Matrix n n ℂ) k' j) * (U : Matrix n n ℂ) k' j') := by
    rw [bargmannQuartet_def]
    ring
  rw [hmul, hsub]
  have hnorm1 : (U : Matrix n n ℂ) k' j * star ((U : Matrix n n ℂ) k' j) =
      ((‖U k' j‖ ^ 2 : ℝ) : ℂ) := by
    simpa [RCLike.star_def] using
      (Complex.mul_conj ((U : Matrix n n ℂ) k' j)).trans (by simp [Complex.normSq_eq_norm_sq])
  have hnorm2 : (U : Matrix n n ℂ) k' j' * star ((U : Matrix n n ℂ) k' j') =
      ((‖U k' j'‖ ^ 2 : ℝ) : ℂ) := by
    simpa [RCLike.star_def] using
      (Complex.mul_conj ((U : Matrix n n ℂ) k' j')).trans (by simp [Complex.normSq_eq_norm_sq])
  calc -(star ((U : Matrix n n ℂ) k' j') * (U : Matrix n n ℂ) k' j) *
        (star ((U : Matrix n n ℂ) k' j) * (U : Matrix n n ℂ) k' j')
      = -(((U : Matrix n n ℂ) k' j * star ((U : Matrix n n ℂ) k' j)) *
          ((U : Matrix n n ℂ) k' j' * star ((U : Matrix n n ℂ) k' j'))) := by ring
    _ = -((‖U k' j‖ ^ 2 * ‖U k' j'‖ ^ 2 : ℝ) : ℂ) := by
        rw [hnorm1, hnorm2, Complex.ofReal_mul]

private noncomputable def u3WitnessMat : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (Real.sqrt 3 : ℂ)⁻¹
    | 0, 1 => (2 : ℂ)⁻¹
    | 0, 2 => (-1 + 2 * Complex.I) / (2 * (Real.sqrt 3 : ℂ))
    | 1, 0 => (Real.sqrt 3 : ℂ)⁻¹
    | 1, 1 => Complex.I / 2
    | 1, 2 => (2 - Complex.I) / (2 * (Real.sqrt 3 : ℂ))
    | 2, 0 => (Real.sqrt 3 : ℂ)⁻¹
    | 2, 1 => (-1 - Complex.I) / 2
    | 2, 2 => (-1 - Complex.I) / (2 * (Real.sqrt 3 : ℂ))

private lemma u3WitnessMat_mem_unitaryGroup : u3WitnessMat ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  have hs3 : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, u3WitnessMat,
      Complex.conj_ofReal, Complex.conj_I, map_div₀, map_inv₀, map_mul, map_add,
      map_sub, map_neg, map_ofNat] <;>
    field_simp [hs3] <;>
    ring_nf <;>
    simp only [Complex.I_sq, hsq3] <;>
    norm_num

private noncomputable def u3Witness : Matrix.unitaryGroup (Fin 3) ℂ :=
  ⟨u3WitnessMat, u3WitnessMat_mem_unitaryGroup⟩

private lemma u3Witness_bargmannQuartet_im :
    (bargmannQuartet (u3Witness : Matrix (Fin 3) (Fin 3) ℂ) 0 1 0 1).im = 1 / 12 := by
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hinv3 : (Real.sqrt 3 : ℂ)⁻¹ * (Real.sqrt 3 : ℂ)⁻¹ = (3 : ℂ)⁻¹ := by
    rw [← mul_inv, ← sq, hsq3]
  have hval : bargmannQuartet (u3Witness : Matrix (Fin 3) (Fin 3) ℂ) 0 1 0 1 = Complex.I / 12 := by
    rw [bargmannQuartet_def]
    have hmul : (u3Witness : Matrix (Fin 3) (Fin 3) ℂ) 0 0 *
        star ((u3Witness : Matrix (Fin 3) (Fin 3) ℂ) 1 0) *
        star ((u3Witness : Matrix (Fin 3) (Fin 3) ℂ) 0 1) *
        (u3Witness : Matrix (Fin 3) (Fin 3) ℂ) 1 1 =
        (Real.sqrt 3 : ℂ)⁻¹ * (Real.sqrt 3 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * (Complex.I / 2) := by
      change u3WitnessMat 0 0 * star (u3WitnessMat 1 0) * star (u3WitnessMat 0 1) *
        u3WitnessMat 1 1 = _
      simp [u3WitnessMat, Complex.conj_ofReal]
    rw [hmul]
    calc (Real.sqrt 3 : ℂ)⁻¹ * (Real.sqrt 3 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * (Complex.I / 2)
        = (3 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * (Complex.I / 2) := by rw [hinv3]
      _ = Complex.I / 12 := by ring
  rw [hval]
  simp

private lemma exists_bargmannQuartet_im_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    (hcard : 3 ≤ Fintype.card n) {k k' j j' : n} (hk : k ≠ k') (hj : j ≠ j') :
    ∃ U₀ : Matrix.unitaryGroup n ℂ,
      (bargmannQuartet (U₀ : Matrix n n ℂ) k k' j j').im ≠ 0 := by
  classical
  have hne_row : (Finset.univ \ ({k, k'} : Finset n)).Nonempty := by
    rw [← Finset.card_pos]
    have hle := Finset.card_sdiff_add_card_inter (Finset.univ : Finset n) {k, k'}
    have hcard_univ : (Finset.univ : Finset n).card = Fintype.card n := Finset.card_univ
    have hcard_pair : ({k, k'} : Finset n).card = 2 := Finset.card_pair hk
    have hinter : ((Finset.univ : Finset n) ∩ {k, k'}).card ≤ 2 := by
      simpa [Finset.univ_inter] using hcard_pair.le
    omega
  obtain ⟨k'', hk''_mem⟩ := hne_row
  have hk'' : k'' ≠ k ∧ k'' ≠ k' := by
    simpa [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] using hk''_mem
  have hne_col : (Finset.univ \ ({j, j'} : Finset n)).Nonempty := by
    rw [← Finset.card_pos]
    have hle := Finset.card_sdiff_add_card_inter (Finset.univ : Finset n) {j, j'}
    have hcard_univ : (Finset.univ : Finset n).card = Fintype.card n := Finset.card_univ
    have hcard_pair : ({j, j'} : Finset n).card = 2 := Finset.card_pair hj
    have hinter : ((Finset.univ : Finset n) ∩ {j, j'}).card ≤ 2 := by
      simpa [Finset.univ_inter] using hcard_pair.le
    omega
  obtain ⟨j'', hj''_mem⟩ := hne_col
  have hj'' : j'' ≠ j ∧ j'' ≠ j' := by
    simpa [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] using hj''_mem
  let rMap : Fin 3 → n := ![k, k', k'']
  let cMap : Fin 3 → n := ![j, j', j'']
  have hr_inj : Function.Injective rMap := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [rMap]
  have hc_inj : Function.Injective cMap := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [cMap]
  let S : Finset n := {k, k', k''}
  let T : Finset n := {j, j', j''}
  have hS_mem : ∀ a : Fin 3, rMap a ∈ S := by
    intro a; fin_cases a <;> simp [rMap, S]
  have hT_mem : ∀ a : Fin 3, cMap a ∈ T := by
    intro a; fin_cases a <;> simp [cMap, T]
  have hS_sub : ∀ x ∈ S, ∃ a : Fin 3, rMap a = x := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  have hT_sub : ∀ y ∈ T, ∃ a : Fin 3, cMap a = y := by
    intro y hy
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  have hS_card : S.card = 3 := by
    have : S = Finset.univ.image rMap := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨hS_sub x, fun ⟨a, ha⟩ ↦ ha ▸ hS_mem a⟩
    rw [this, Finset.card_image_of_injective _ hr_inj, Finset.card_fin]
  have hT_card : T.card = 3 := by
    have : T = Finset.univ.image cMap := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨hT_sub y, fun ⟨a, ha⟩ ↦ ha ▸ hT_mem a⟩
    rw [this, Finset.card_image_of_injective _ hc_inj, Finset.card_fin]
  have hcomp_card : Fintype.card {x : n // x ∉ S} = Fintype.card {y : n // y ∉ T} := by
    simp [Fintype.card_subtype_compl, hS_card, hT_card]
  let eComp : {x : n // x ∉ S} ≃ {y : n // y ∉ T} := Fintype.equivOfCardEq hcomp_card
  let eR3 : Fin 3 ≃ {x : n // x ∈ S} :=
    { toFun := fun a ↦ ⟨rMap a, hS_mem a⟩
      invFun := fun x ↦ Classical.choose (hS_sub x.1 x.2)
      left_inv := fun a ↦ hr_inj (Classical.choose_spec (hS_sub (rMap a) (hS_mem a)))
      right_inv := fun x ↦ Subtype.ext (Classical.choose_spec (hS_sub x.1 x.2)) }
  let eC3 : Fin 3 ≃ {y : n // y ∈ T} :=
    { toFun := fun a ↦ ⟨cMap a, hT_mem a⟩
      invFun := fun y ↦ Classical.choose (hT_sub y.1 y.2)
      left_inv := fun a ↦ hc_inj (Classical.choose_spec (hT_sub (cMap a) (hT_mem a)))
      right_inv := fun y ↦ Subtype.ext (Classical.choose_spec (hT_sub y.1 y.2)) }
  let eRow : Fin 3 ⊕ {x : n // x ∉ S} ≃ n :=
    (Equiv.sumCongr eR3 (Equiv.refl {x : n // x ∉ S})).trans (Equiv.Set.sumCompl (S : Set n))
  let eCol : Fin 3 ⊕ {x : n // x ∉ S} ≃ n :=
    (Equiv.sumCongr eC3 eComp).trans (Equiv.Set.sumCompl (T : Set n))
  let B : Matrix (Fin 3 ⊕ {x : n // x ∉ S}) (Fin 3 ⊕ {x : n // x ∉ S}) ℂ :=
    Matrix.fromBlocks u3WitnessMat 0 0 1
  have hB_unit : B ∈ Matrix.unitaryGroup (Fin 3 ⊕ {x : n // x ∉ S}) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    have hU : u3WitnessMatᴴ * u3WitnessMat = 1 := by
      simpa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] using
        u3WitnessMat_mem_unitaryGroup
    simp only [B, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.conjTranspose_one, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, Matrix.mul_one, hU, Matrix.fromBlocks_one]
  let U₀Mat : Matrix n n ℂ := Matrix.of fun x y ↦ B (eRow.symm x) (eCol.symm y)
  have hU₀_unit : U₀Mat ∈ Matrix.unitaryGroup n ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext x y
    have hmul : (U₀Matᴴ * U₀Mat) x y =
        ∑ z : n, star (B (eRow.symm z) (eCol.symm x)) * B (eRow.symm z) (eCol.symm y) := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, U₀Mat]
    rw [hmul, Equiv.sum_comp eRow.symm fun a ↦ star (B a (eCol.symm x)) * B a (eCol.symm y)]
    have hB_eq : Bᴴ * B = 1 := by
      simpa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] using hB_unit
    have hB_entry := congrFun (congrFun hB_eq (eCol.symm x)) (eCol.symm y)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hB_entry
  let U₀ : Matrix.unitaryGroup n ℂ := ⟨U₀Mat, hU₀_unit⟩
  have heRow_k : eRow.symm k = Sum.inl 0 := eRow.symm_apply_eq.mpr rfl
  have heRow_k' : eRow.symm k' = Sum.inl 1 := eRow.symm_apply_eq.mpr rfl
  have heCol_j : eCol.symm j = Sum.inl 0 := eCol.symm_apply_eq.mpr rfl
  have heCol_j' : eCol.symm j' = Sum.inl 1 := eCol.symm_apply_eq.mpr rfl
  refine ⟨U₀, ?_⟩
  have hq : bargmannQuartet (U₀ : Matrix n n ℂ) k k' j j' =
      bargmannQuartet (u3Witness : Matrix (Fin 3) (Fin 3) ℂ) 0 1 0 1 := by
    rw [bargmannQuartet_def, bargmannQuartet_def]
    simp [U₀, U₀Mat, heRow_k, heRow_k', heCol_j, heCol_j', B, u3Witness]
  rw [hq, u3Witness_bargmannQuartet_im]
  norm_num

/-- `PaperLib.Matrix.UnitaryGroup.genericBargmann n` is an open subset of
`Matrix.unitaryGroup n ℂ`. -/
theorem isOpen_genericBargmann {n : Type*} [Fintype n] [DecidableEq n] :
    IsOpen (genericBargmann n) := by
  have heq : genericBargmann n =
      {U : Matrix.unitaryGroup n ℂ | ∀ k j, U k j ≠ 0} ∩
        ⋂ p : {p : (n × n) × (n × n) // p.1.1 ≠ p.1.2 ∧ p.2.1 ≠ p.2.2},
          {U : Matrix.unitaryGroup n ℂ |
            (bargmannQuartet (U : Matrix n n ℂ) p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2).im ≠ 0 ∨
              (bargmannQuartet (U : Matrix n n ℂ) p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2).re < 0} := by
    ext U
    simp [mem_genericBargmann_iff]
  rw [heq]
  refine isOpen_forall_entry_ne_zero.inter (isOpen_iInter_of_finite fun p ↦ ?_)
  have hcont : Continuous fun U : Matrix.unitaryGroup n ℂ ↦
      bargmannQuartet (U : Matrix n n ℂ) p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 :=
    (continuous_bargmannQuartet p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2).comp continuous_subtype_val
  exact (isOpen_ne_fun (Complex.continuous_im.comp hcont) continuous_const).union
    (isOpen_lt (Complex.continuous_re.comp hcont) continuous_const)

/-- `PaperLib.Matrix.UnitaryGroup.genericBargmann n` is dense in `Matrix.unitaryGroup n ℂ`. -/
theorem dense_genericBargmann {n : Type*} [Fintype n] [DecidableEq n] :
    Dense (genericBargmann n) := by
  by_cases hcard : Fintype.card n ≤ 2
  · have hsub : {U : Matrix.unitaryGroup n ℂ | ∀ k j, U k j ≠ 0} ⊆ genericBargmann n := by
      intro U hU
      rw [mem_genericBargmann_iff]
      refine ⟨hU, fun k k' j j' hk hj ↦ ?_⟩
      rcases eq_or_lt_of_le hcard with h2 | hlt2
      · right
        have hq := finTwo_bargmannQuartet_eq_neg h2 U hk hj
        rw [hq]
        simp only [Complex.neg_re, Complex.ofReal_re, Left.neg_neg_iff]
        exact mul_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hU k' j)))
          (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hU k' j')))
      · exfalso
        have hle1 : Fintype.card n ≤ 1 := by omega
        exact hk (Fintype.card_le_one_iff.mp hle1 k k')
    exact dense_forall_entry_ne_zero.mono hsub
  · have hcard3 : 3 ≤ Fintype.card n := by omega
    let f : ((n × n) ⊕ {p : (n × n) × (n × n) // p.1.1 ≠ p.1.2 ∧ p.2.1 ≠ p.2.2}) →
        (n → n → ℂ) → ℝ :=
      Sum.elim (fun p A ↦ Complex.normSq (A p.1 p.2))
        (fun p A ↦ (bargmannQuartet (Matrix.of A) p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2).im)
    have hf : ∀ a, AnalyticOnNhd ℝ (f a) Set.univ := by
      rintro (p | p)
      · intro A₀ _
        have hre : AnalyticAt ℝ (fun A : n → n → ℂ ↦ (A p.1 p.2).re) A₀ :=
          (Complex.reCLM.analyticAt _).comp (analyticOnNhd_entry p.1 p.2 A₀ (Set.mem_univ _))
        have him : AnalyticAt ℝ (fun A : n → n → ℂ ↦ (A p.1 p.2).im) A₀ :=
          (Complex.imCLM.analyticAt _).comp (analyticOnNhd_entry p.1 p.2 A₀ (Set.mem_univ _))
        exact ((hre.mul hre).add (him.mul him)).congr (Filter.Eventually.of_forall fun A ↦ by
          simp [f, Complex.normSq_apply])
      · intro A₀ _
        exact (Complex.imCLM.analyticAt _).comp
          (analyticOnNhd_bargmannQuartet p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 A₀ (Set.mem_univ _))
    have hne : ∀ a, ∃ U₀ : Matrix.unitaryGroup n ℂ, f a ⇑U₀ ≠ 0 := by
      rintro (p | p)
      · obtain ⟨U₀, hU₀⟩ := exists_entry_ne_zero p.1 p.2
        exact ⟨U₀, by simpa [f, Complex.normSq_eq_zero] using hU₀⟩
      · exact exists_bargmannQuartet_im_ne_zero hcard3 p.2.1 p.2.2
    have hsub : {U : Matrix.unitaryGroup n ℂ | ∀ a, f a ⇑U ≠ 0} ⊆ genericBargmann n := by
      intro U hU
      rw [mem_genericBargmann_iff]
      refine ⟨fun k j ↦ ?_, fun k k' j j' hk hj ↦ ?_⟩
      · simpa [f, Complex.normSq_eq_zero] using hU (Sum.inl (k, j))
      · left
        exact hU (Sum.inr ⟨((k, k'), (j, j')), hk, hj⟩)
    exact (dense_setOf_forall_ne_zero hf hne).mono hsub

/-- The complement of `PaperLib.Matrix.UnitaryGroup.genericBargmann n` in
`Matrix.unitaryGroup n ℂ` has normalized Haar probability measure zero. -/
theorem haarProb_compl_genericBargmann {n : Type*} [Fintype n] [DecidableEq n] :
    TauCeti.haarProb (Matrix.unitaryGroup n ℂ) (genericBargmann n)ᶜ = 0 := by
  by_cases hcard : Fintype.card n ≤ 2
  · have hsub : (genericBargmann n)ᶜ ⊆
        {U : Matrix.unitaryGroup n ℂ | ∃ i j, U i j = 0} := by
      intro U hU
      by_contra hnone
      simp only [Set.mem_ofPred_eq, not_exists] at hnone
      apply hU
      rw [mem_genericBargmann_iff]
      refine ⟨hnone, fun k k' j j' hk hj ↦ ?_⟩
      rcases eq_or_lt_of_le hcard with h2 | hlt2
      · right
        rw [finTwo_bargmannQuartet_eq_neg h2 U hk hj]
        simp only [Complex.neg_re, Complex.ofReal_re, Left.neg_neg_iff]
        exact mul_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hnone k' j)))
          (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hnone k' j')))
      · exfalso
        have hle1 : Fintype.card n ≤ 1 := by omega
        exact hk (Fintype.card_le_one_iff.mp hle1 k k')
    exact measure_mono_null hsub haarProb_exists_entry_eq_zero
  · have hcard3 : 3 ≤ Fintype.card n := by omega
    let f : ((n × n) ⊕ {p : (n × n) × (n × n) // p.1.1 ≠ p.1.2 ∧ p.2.1 ≠ p.2.2}) →
        (n → n → ℂ) → ℝ :=
      Sum.elim (fun p A ↦ Complex.normSq (A p.1 p.2))
        (fun p A ↦ (bargmannQuartet (Matrix.of A) p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2).im)
    have hf : ∀ a, AnalyticOnNhd ℝ (f a) Set.univ := by
      rintro (p | p)
      · intro A₀ _
        have hre : AnalyticAt ℝ (fun A : n → n → ℂ ↦ (A p.1 p.2).re) A₀ :=
          (Complex.reCLM.analyticAt _).comp (analyticOnNhd_entry p.1 p.2 A₀ (Set.mem_univ _))
        have him : AnalyticAt ℝ (fun A : n → n → ℂ ↦ (A p.1 p.2).im) A₀ :=
          (Complex.imCLM.analyticAt _).comp (analyticOnNhd_entry p.1 p.2 A₀ (Set.mem_univ _))
        exact ((hre.mul hre).add (him.mul him)).congr (Filter.Eventually.of_forall fun A ↦ by
          simp [f, Complex.normSq_apply])
      · intro A₀ _
        exact (Complex.imCLM.analyticAt _).comp
          (analyticOnNhd_bargmannQuartet p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 A₀ (Set.mem_univ _))
    have hne : ∀ a, ∃ U₀ : Matrix.unitaryGroup n ℂ, f a ⇑U₀ ≠ 0 := by
      rintro (p | p)
      · obtain ⟨U₀, hU₀⟩ := exists_entry_ne_zero p.1 p.2
        exact ⟨U₀, by simpa [f, Complex.normSq_eq_zero] using hU₀⟩
      · exact exists_bargmannQuartet_im_ne_zero hcard3 p.2.1 p.2.2
    have hsub : (genericBargmann n)ᶜ ⊆ {U : Matrix.unitaryGroup n ℂ | ∃ a, f a ⇑U = 0} := by
      intro U hU
      by_contra hnone
      simp only [Set.mem_ofPred_eq, not_exists] at hnone
      apply hU
      rw [mem_genericBargmann_iff]
      refine ⟨fun k j ↦ ?_, fun k k' j j' hk hj ↦ ?_⟩
      · simpa [f, Complex.normSq_eq_zero] using hnone (Sum.inl (k, j))
      · left
        exact hnone (Sum.inr ⟨((k, k'), (j, j')), hk, hj⟩)
    exact measure_mono_null hsub (haarProb_setOf_exists_eq_zero hf hne)

end BargmannGenericity

/-! ### 3. Concrete $U(2)$ Witnesses -/

section Witnesses

/-- Negative witness: the identity matrix $1 \in U(2)$ has vanishing off-diagonal entries and
hence does not lie in `genericBargmann (Fin 2)`. -/
theorem finTwo_offDiag_zero_small :
    (1 : Matrix.unitaryGroup (Fin 2) ℂ) ∉ genericBargmann (Fin 2) := by
  intro h
  rw [mem_genericBargmann_iff] at h
  exact h.1 0 1 (by simp)

private noncomputable def hadamard2Mat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (Real.sqrt 2 : ℂ)⁻¹
    | 0, 1 => (Real.sqrt 2 : ℂ)⁻¹
    | 1, 0 => (Real.sqrt 2 : ℂ)⁻¹
    | 1, 1 => -((Real.sqrt 2 : ℂ)⁻¹)

private lemma hadamard2Mat_mem_unitaryGroup : hadamard2Mat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hinv2 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← sq, hsq2]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hadamard2Mat,
      Complex.conj_ofReal, mul_neg, neg_mul, hinv2] <;>
    norm_num

/-- Positive/structural $U(2)$ witness: the $2 \times 2$ Hadamard unitary lies in
`genericBargmann (Fin 2)` with nonzero entries and strictly negative real Bargmann quartet
$\Delta_{0,1;0,1} = -1/4$ (showing `im = 0` is automatic in $U(2)$ and must be handled via
`re < 0`). -/
theorem finTwo_bargmannQuartet_im_eq_zero :
    ∃ U : Matrix.unitaryGroup (Fin 2) ℂ,
      U ∈ genericBargmann (Fin 2) ∧
        (bargmannQuartet (U : Matrix (Fin 2) (Fin 2) ℂ) 0 1 0 1).im = 0 ∧
        bargmannQuartet (U : Matrix (Fin 2) (Fin 2) ℂ) 0 1 0 1 = -(1 / 4 : ℂ) := by
  let U : Matrix.unitaryGroup (Fin 2) ℂ := ⟨hadamard2Mat, hadamard2Mat_mem_unitaryGroup⟩
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hentry : ∀ k j : Fin 2, U k j ≠ 0 := by
    intro k j
    fin_cases k <;> fin_cases j <;> simp [U, hadamard2Mat, hs2]
  have hq : bargmannQuartet (U : Matrix (Fin 2) (Fin 2) ℂ) 0 1 0 1 = -(1 / 4 : ℂ) := by
    rw [bargmannQuartet_def]
    simp [U, hadamard2Mat, Complex.conj_ofReal]
    field_simp [hs2]
    rw [show (Real.sqrt 2 : ℂ) ^ 4 = ((Real.sqrt 2 : ℂ) ^ 2) ^ 2 by ring, hsq2]
    norm_num
  have hgen : U ∈ genericBargmann (Fin 2) := by
    rw [mem_genericBargmann_iff]
    refine ⟨hentry, fun k k' j j' hk hj ↦ ?_⟩
    right
    rw [finTwo_bargmannQuartet_eq_neg (Fintype.card_fin 2) U hk hj]
    simp only [Complex.neg_re, Complex.ofReal_re, Left.neg_neg_iff]
    exact mul_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hentry k' j)))
      (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hentry k' j')))
  have him : (bargmannQuartet (U : Matrix (Fin 2) (Fin 2) ℂ) 0 1 0 1).im = 0 := by
    rw [hq]
    simp
  exact ⟨U, hgen, him, hq⟩

end Witnesses

end PaperLib.Matrix.UnitaryGroup
