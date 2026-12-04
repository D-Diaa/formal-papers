module

public import PaperLib.LinearAlgebra.Matrix.SignPattern.Orbits

import PaperLib.LinearAlgebra.Matrix.SignPattern.Spectrum
import PaperLib.LinearAlgebra.Submodule.WeightedCycle.Spectrum
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Polynomial.RealRoots.Product
import TauCeti.GroupTheory.Perm.Cycle.Enumeration
import TauCeti.LinearAlgebra.Matrix.Charpoly.DetSign

/-!
# Cycle Perturbations, Matching Obstructions, and Spectral Sign Lemmas

This module develops weighted cycle perturbations (`cyclePerturbMatrix`) and block-embedding
perturbations (`blockPerturbMatrix`), exact root-count and simplicity theorems for unperturbed
cycle matrices, persistence of simple real and nonreal eigenvalues under small off-cycle
perturbations, the `2`-cycle matching obstructions to spectral consistency, and principal minor
and determinant sign lemmas.

## Main declarations

- `PaperLib.Matrix.SignPattern.defaultCycleScales`,
  `PaperLib.Matrix.SignPattern.blockPerturbMatrix`,
  `PaperLib.Matrix.SignPattern.cyclePerturbMatrix`,
  `PaperLib.Matrix.SignPattern.charpoly_blockPerturbMatrix_zero`,
  `PaperLib.Matrix.SignPattern.charpoly_cyclePerturbMatrix_zero`: weighted cycle and
  block-embedding perturbation matrices and their unperturbed characteristic polynomials.
- `PaperLib.Matrix.SignPattern.complexRoots_cyclePerturbMatrix_zero`,
  `PaperLib.Matrix.SignPattern.exists_cyclePerturbMatrix_counts`,
  `PaperLib.Matrix.SignPattern.exists_cyclePerturbMatrix_counts_of_maxCompositeCycleLength`,
  `PaperLib.Matrix.SignPattern.exists_mem_qualitativeClass_counts`,
  `PaperLib.Matrix.SignPattern.exists_blockPerturbMatrix_counts`,
  `PaperLib.Matrix.SignPattern.exists_mem_qualitativeClass_block_embedding`: root-count and
  simplicity analysis of `cyclePerturbMatrix P Γ r 0` and persistence under small off-cycle
  perturbations.
- `PaperLib.Matrix.SignPattern.not_isConsistent_of_twoCycleCover_ne_negTwoCycleCount`,
  `PaperLib.Matrix.SignPattern.not_isConsistent_of_twoCycleCover_add_length_ge`: `2`-cycle matching
  obstructions to consistency.
- `PaperLib.Matrix.SignPattern.exists_mem_qualitativeClass_sign_principalMinorSum_eq`,
  `PaperLib.Matrix.SignPattern.sign_principalMinorSum_eq_of_forall_cycleSign_eq`,
  `PaperLib.Matrix.SignPattern.exists_mem_qualitativeClass_principalMinorSum_eq_zero`,
  `PaperLib.Matrix.sign_det_eq_mul_of_realEigCount_eq_two`,
  `PaperLib.Matrix.sign_principalMinorSum_pred_eq_of_realEigCount_eq_two`: principal minor and
  determinant sign lemmas.

## References

- Thomas Britz, Judith J. McDonald, Dale D. Olesky, and Pauline van den Driessche, *Minimal
  Spectrally Arbitrary Sign Patterns*, SIAM J. Matrix Anal. Appl. (2004),
  `doi:10.1137/s0895479803432514`.
- Carolyn A. Eschenbach and Charles R. Johnson, *Sign patterns that require real, nonreal or pure
  imaginary eigenvalues*, Linear Multilinear Algebra (1991), `doi:10.1080/03081089108818079`.
- Carolyn A. Eschenbach, Frank J. Hall, and Zhongshan Li, *Eigenvalue frequency and consistent sign
  pattern matrices*, Czechoslovak Math. J. (1994), `doi:10.21136/cmj.1994.128471`.
- Frank J. Hall and Zhongshan Li, *Sign Pattern Matrices*, in *Handbook of Linear Algebra*,
  Chapman & Hall/CRC, 2006, `doi:10.1201/9781420010572.ch33`.
-/

public section

open Polynomial Filter Metric
open scoped Topology

namespace PaperLib.Matrix

open _root_.Matrix

namespace SignPattern

/-! ### Weighted cycle and block-embedding perturbation matrices -/

section PerturbMatrices

variable {ι : Type*}

/-- Default strictly positive, pairwise distinct scale factors exceeding a lower bound `M`
on the cycle orbits of `Γ`. -/
noncomputable def defaultCycleScales {P : SignPattern ι} (Γ : CompositeCycle P) (M : ℝ) :
    Quotient (Equiv.Perm.SameCycle.setoid Γ.perm) → ℝ :=
  fun q ↦ max M 0 + ((@Fintype.equivFin _ (Fintype.ofFinite _) q).1 : ℝ) + 1

theorem defaultCycleScales_def {P : SignPattern ι} (Γ : CompositeCycle P) (M : ℝ)
    (q : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) :
    defaultCycleScales Γ M q =
      max M 0 + ((@Fintype.equivFin _ (Fintype.ofFinite _) q).1 : ℝ) + 1 := by rfl

/-- Every default cycle scale exceeds both `M` and `0`. -/
theorem defaultCycleScales_gt {P : SignPattern ι} (Γ : CompositeCycle P) (M : ℝ)
    (q : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) :
    M < defaultCycleScales Γ M q ∧ 0 < defaultCycleScales Γ M q := by
  rw [defaultCycleScales]
  exact ⟨by linarith [le_max_left M 0], by linarith [le_max_right M 0]⟩

/-- The default cycle scale assignment is injective across distinct orbits. -/
theorem defaultCycleScales_injective {P : SignPattern ι} (Γ : CompositeCycle P) (M : ℝ) :
    Function.Injective (defaultCycleScales Γ M) := by
  intro q₁ q₂ h
  rw [defaultCycleScales, defaultCycleScales] at h
  have hnat : ((@Fintype.equivFin _ (Fintype.ofFinite _) q₁).1 : ℝ) =
      ((@Fintype.equivFin _ (Fintype.ofFinite _) q₂).1 : ℝ) := by linarith
  exact (@Fintype.equivFin _ (Fintype.ofFinite _)).injective (Fin.ext (Nat.cast_injective hnat))

/-- Block-embedding perturbation matrix `B(ε)` placing `A₀` on `β × β`, scaling the edges of
`Γ` (disjoint from `β`) by `r`, and scaling all remaining nonzero entries of `P` by `ε`. -/
noncomputable def blockPerturbMatrix [DecidableEq ι] (P : SignPattern ι) (β : Finset ι)
    (A₀ : Matrix β β ℝ) (Γ : CompositeCycle P)
    (r : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm) → ℝ) (ε : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun u v ↦
    if hu : u ∈ β then
      if hv : v ∈ β then A₀ ⟨u, hu⟩ ⟨v, hv⟩ else ε * (P u v : ℝ)
    else if huΓ : u ∈ Γ.support then
      if v = (Γ.perm ⟨u, huΓ⟩).1 then
        r ⟦⟨u, huΓ⟩⟧ * (P u v : ℝ)
      else ε * (P u v : ℝ)
    else ε * (P u v : ℝ)

@[simp]
theorem blockPerturbMatrix_apply [DecidableEq ι] (P : SignPattern ι) (β : Finset ι)
    (A₀ : Matrix β β ℝ) (Γ : CompositeCycle P)
    (r : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm) → ℝ) (ε : ℝ) (u v : ι) :
    blockPerturbMatrix P β A₀ Γ r ε u v =
      if hu : u ∈ β then
        if hv : v ∈ β then A₀ ⟨u, hu⟩ ⟨v, hv⟩ else ε * (P u v : ℝ)
      else if huΓ : u ∈ Γ.support then
        if v = (Γ.perm ⟨u, huΓ⟩).1 then
          r ⟦⟨u, huΓ⟩⟧ * (P u v : ℝ)
        else ε * (P u v : ℝ)
      else ε * (P u v : ℝ) := by rfl

/-- Weighted cycle perturbation matrix `B_Γ(ε)` without an embedded base block (`β = ∅`). -/
noncomputable def cyclePerturbMatrix [DecidableEq ι] (P : SignPattern ι) (Γ : CompositeCycle P)
    (r : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm) → ℝ) (ε : ℝ) : Matrix ι ι ℝ :=
  blockPerturbMatrix P ∅ (0 : Matrix (↥(∅ : Finset ι)) (↥(∅ : Finset ι)) ℝ) Γ r ε

theorem cyclePerturbMatrix_def [DecidableEq ι] (P : SignPattern ι) (Γ : CompositeCycle P)
    (r : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm) → ℝ) (ε : ℝ) :
    cyclePerturbMatrix P Γ r ε =
      blockPerturbMatrix P ∅ (0 : Matrix (↥(∅ : Finset ι)) (↥(∅ : Finset ι)) ℝ) Γ r ε := by rfl

@[simp]
theorem cyclePerturbMatrix_apply [DecidableEq ι] (P : SignPattern ι) (Γ : CompositeCycle P)
    (r : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm) → ℝ) (ε : ℝ) (u v : ι) :
    cyclePerturbMatrix P Γ r ε u v =
      if huΓ : u ∈ Γ.support then
        if v = (Γ.perm ⟨u, huΓ⟩).1 then
          r ⟦⟨u, huΓ⟩⟧ * (P u v : ℝ)
        else ε * (P u v : ℝ)
      else ε * (P u v : ℝ) := by
  simp [cyclePerturbMatrix_def, Finset.notMem_empty]

/-- For `ε > 0` and positive cycle scales, `blockPerturbMatrix P β A₀ Γ r ε` lies in
`P.qualitativeClass`. -/
theorem mem_qualitativeClass_blockPerturbMatrix [DecidableEq ι] {P : SignPattern ι} {β : Finset ι}
    {A₀ : Matrix β β ℝ}
    (hA₀ : A₀ ∈ SignPattern.qualitativeClass (P.submatrix (Subtype.val : β → ι) Subtype.val))
    {Γ : CompositeCycle P}
    {r : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm) → ℝ} (hr : ∀ q, 0 < r q)
    {ε : ℝ} (hε : 0 < ε) :
    blockPerturbMatrix P β A₀ Γ r ε ∈ P.qualitativeClass := by
  intro u v
  rw [blockPerturbMatrix_apply]
  split_ifs with hu hv huΓ hnext
  · exact hA₀ ⟨u, hu⟩ ⟨v, hv⟩
  · rw [sign_mul, sign_pos hε, one_mul]; cases P u v <;> simp
  · rw [sign_mul, sign_pos (hr _), one_mul]; cases P u v <;> simp
  all_goals rw [sign_mul, sign_pos hε, one_mul]; cases P u v <;> simp

/-- For `ε > 0` and positive cycle scales, `cyclePerturbMatrix P Γ r ε` lies in
`P.qualitativeClass`. -/
theorem mem_qualitativeClass_cyclePerturbMatrix [DecidableEq ι] {P : SignPattern ι}
    {Γ : CompositeCycle P} {r : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm) → ℝ}
    (hr : ∀ q, 0 < r q) {ε : ℝ} (hε : 0 < ε) :
    cyclePerturbMatrix P Γ r ε ∈ P.qualitativeClass :=
  mem_qualitativeClass_blockPerturbMatrix (fun i _ ↦ (Finset.notMem_empty i.1 i.2).elim) hr hε

/-- The perturbation curve `ε ↦ blockPerturbMatrix P β A₀ Γ r ε` is continuous. -/
theorem continuous_blockPerturbMatrix [DecidableEq ι] (P : SignPattern ι)
    (β : Finset ι) (A₀ : Matrix β β ℝ) (Γ : CompositeCycle P)
    (r : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm) → ℝ) :
    Continuous (fun ε ↦ blockPerturbMatrix P β A₀ Γ r ε) := by
  refine continuous_matrix fun u v ↦ ?_
  simp only [blockPerturbMatrix_apply]
  split_ifs <;> fun_prop

/-- The perturbation curve `ε ↦ cyclePerturbMatrix P Γ r ε` is continuous. -/
theorem continuous_cyclePerturbMatrix [DecidableEq ι] (P : SignPattern ι)
    (Γ : CompositeCycle P) (r : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm) → ℝ) :
    Continuous (fun ε ↦ cyclePerturbMatrix P Γ r ε) :=
  continuous_blockPerturbMatrix P ∅ 0 Γ r

private def blockCycleSplitEquiv [DecidableEq ι] (β Γsupp : Finset ι)
    (hdisj : Disjoint Γsupp β) :
    ↥β ⊕ (↥Γsupp ⊕ {x : ι // x ∉ β ∧ x ∉ Γsupp}) ≃ ι where
  toFun
    | .inl x => x.1
    | .inr (.inl y) => y.1
    | .inr (.inr z) => z.1
  invFun x :=
    if hx : x ∈ β then .inl ⟨x, hx⟩
    else if hy : x ∈ Γsupp then .inr (.inl ⟨x, hy⟩)
    else .inr (.inr ⟨x, hx, hy⟩)
  left_inv
    | .inl x => by simp [x.2]
    | .inr (.inl y) => by simp [Finset.disjoint_left.mp hdisj y.2, y.2]
    | .inr (.inr z) => by simp [z.2.1, z.2.2]
  right_inv x := by by_cases hx : x ∈ β <;> by_cases hy : x ∈ Γsupp <;> simp [hx, hy]

/-- Exact characteristic polynomial of the unperturbed block-embedding matrix
`blockPerturbMatrix P β A₀ Γ r 0`. -/
theorem charpoly_blockPerturbMatrix_zero [Fintype ι] [DecidableEq ι] {P : SignPattern ι}
    {β : Finset ι} (A₀ : Matrix β β ℝ) {Γ : CompositeCycle P}
    (hdisj : Disjoint Γ.support β)
    (r : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm) → ℝ) :
    (blockPerturbMatrix P β A₀ Γ r 0).charpoly =
      A₀.charpoly * Polynomial.X ^ (Fintype.card ι - β.card - Γ.length) *
        ∏ q ∈ Γ.orbitFinset,
          (Polynomial.X ^ Γ.orbitLen q -
            Polynomial.C ((Γ.orbitEntryProdSign q : ℝ) * r q ^ Γ.orbitLen q)) := by
  classical
  let _ : Fintype (Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) := Fintype.ofFinite _
  let W : Matrix Γ.support Γ.support ℝ := Matrix.of fun u v ↦
    if v = Γ.perm u then r ⟦u⟧ * (P u.1 v.1 : ℝ) else 0
  let e := blockCycleSplitEquiv β Γ.support hdisj
  have hblocks :
      (blockPerturbMatrix P β A₀ Γ r 0).submatrix e e =
        Matrix.fromBlocks A₀ 0 0
          (Matrix.fromBlocks W 0 0 (0 : Matrix {x : ι // x ∉ β ∧ x ∉ Γ.support} _ ℝ)) := by
    ext (r1 | (r2 | r3)) (c1 | (c2 | c3))
    · simp [e, blockCycleSplitEquiv, blockPerturbMatrix, r1.2, c1.2]
    · simp [e, blockCycleSplitEquiv, blockPerturbMatrix, r1.2, Finset.disjoint_left.mp hdisj c2.2]
    · simp [e, blockCycleSplitEquiv, blockPerturbMatrix, r1.2, c3.2.1]
    · have hr2β : r2.1 ∉ β := Finset.disjoint_left.mp hdisj r2.2
      have hne : c1.1 ≠ (Γ.perm r2).1 := fun h ↦
        Finset.disjoint_left.mp hdisj (Γ.perm r2).2 (h ▸ c1.2)
      simp [e, blockCycleSplitEquiv, blockPerturbMatrix, hr2β, r2.2, hne]
    · have hr2β : r2.1 ∉ β := Finset.disjoint_left.mp hdisj r2.2
      change blockPerturbMatrix P β A₀ Γ r 0 r2.1 c2.1 = W r2 c2
      simp only [blockPerturbMatrix_apply, W, Matrix.of_apply, hr2β, ↓reduceDIte, r2.2, zero_mul,
        Subtype.ext_iff]
    · have hr2β : r2.1 ∉ β := Finset.disjoint_left.mp hdisj r2.2
      have hne : c3.1 ≠ (Γ.perm r2).1 := fun h ↦ c3.2.2 (h ▸ (Γ.perm r2).2)
      simp [e, blockCycleSplitEquiv, blockPerturbMatrix, hr2β, r2.2, hne]
    all_goals simp [e, blockCycleSplitEquiv, blockPerturbMatrix, r3.2.1, r3.2.2]
  have hcard_rem :
      Fintype.card {x : ι // x ∉ β ∧ x ∉ Γ.support} = Fintype.card ι - β.card - Γ.length := by
    have hcard := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_coe, ← Γ.length_def] at hcard; omega
  have hW : W.charpoly =
      ∏ q ∈ Γ.orbitFinset,
        (Polynomial.X ^ Γ.orbitLen q -
          Polynomial.C ((Γ.orbitEntryProdSign q : ℝ) * r q ^ Γ.orbitLen q)) := by
    let cyc := Γ.perm.sigmaCycleEquiv Quotient.out Γ.perm.existsUnique_sameCycle_out
    let b := Pi.basisFun ℝ Γ.support
    let f : (Γ.support → ℝ) →ₗ[ℝ] (Γ.support → ℝ) := Matrix.toLin' Wᵀ
    let a : ∀ q : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm),
        Fin (Function.minimalPeriod Γ.perm q.out - 1 + 1) → ℝ :=
      fun q i ↦ r q * (P (cyc ⟨q, i⟩).1 (Γ.perm (cyc ⟨q, i⟩)).1 : ℝ)
    have hf : ∀ q i, f (b (cyc ⟨q, i⟩)) = a q i • b (cyc ⟨q, finRotate _ i⟩) := by
      intro q i
      rw [Equiv.Perm.sigmaCycleEquiv_finRotate]
      have hq : ⟦cyc ⟨q, i⟩⟧ = q :=
        Γ.perm.sameCycle_out_iff.mp (Equiv.Perm.sameCycle_sigmaCycleEquiv Γ.perm Quotient.out
          Γ.perm.existsUnique_sameCycle_out q i)
      ext v
      dsimp only [f, b, a, W]
      rw [Matrix.toLin'_apply, Pi.basisFun_apply, Matrix.mulVec_single, MulOpposite.op_one,
        one_smul, Pi.smul_apply, smul_eq_mul, Pi.basisFun_apply, Pi.single_apply,
        Matrix.col_apply, Matrix.transpose_apply, Matrix.of_apply]
      dsimp only [cyc] at hq ⊢
      by_cases h1 : v = Γ.perm (Γ.perm.sigmaCycleEquiv Quotient.out
          Γ.perm.existsUnique_sameCycle_out ⟨q, i⟩)
      · simp only [h1, ↓reduceIte, hq, mul_one]
      · simp only [h1, ↓reduceIte, mul_zero]
    rw [← Matrix.charpoly_transpose, ← Matrix.charpoly_toLin' Wᵀ,
      PaperLib.Module.Basis.charpoly_of_weightedCycleFamily b cyc a f hf, Γ.orbitFinset_eq_univ]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    have hper : Function.minimalPeriod Γ.perm q.out - 1 + 1 = Γ.orbitLen q := by
      rw [Γ.perm.minimalPeriod_sub_one_add_one q.out, ← Γ.orbitLen_def q]
    have hprod_r :
        (∏ _ : Fin (Function.minimalPeriod Γ.perm q.out - 1 + 1), r q) = r q ^ Γ.orbitLen q := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hper]
    have hprod_p :
        (∏ i : Fin (Function.minimalPeriod Γ.perm q.out - 1 + 1),
            (P (cyc ⟨q, i⟩).1 (Γ.perm (cyc ⟨q, i⟩)).1 : ℝ)) =
          (Γ.orbitEntryProdSign q : ℝ) := by
      have hsig := Equiv.Perm.prod_sigmaCycleEquiv_eq_prod_range Γ.perm Quotient.out
        Γ.perm.existsUnique_sameCycle_out (fun x : Γ.support ↦ (P x.1 (Γ.perm x).1 : ℝ)) q
      change (∏ i, (fun x : Γ.support ↦ (P x.1 (Γ.perm x).1 : ℝ)) (cyc ⟨q, i⟩)) = _
      rw [hsig, ← Γ.orbitLen_def q, Γ.orbitEntryProdSign_eq_prod_range,
        ← SignType.castHom_apply (α := ℝ), map_prod (SignType.castHom (α := ℝ))]
      rfl
    have hprod_a : ∏ i : Fin (Function.minimalPeriod Γ.perm q.out - 1 + 1), a q i =
        (Γ.orbitEntryProdSign q : ℝ) * r q ^ Γ.orbitLen q := by
      rw [show (∏ i, a q i) = (∏ _ : Fin _, r q) * ∏ i, _ from Finset.prod_mul_distrib,
        hprod_r, hprod_p, mul_comm]
    rw [hprod_a]; congr 2
  rw [← Matrix.charpoly_reindex e.symm]
  change ((blockPerturbMatrix P β A₀ Γ r 0).submatrix e e).charpoly = _
  rw [hblocks, Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_fromBlocks_zero₁₂,
    Matrix.charpoly_zero, hcard_rem, hW]
  ring

/-- Exact characteristic polynomial of the unperturbed cycle perturbation matrix
`cyclePerturbMatrix P Γ r 0`. -/
theorem charpoly_cyclePerturbMatrix_zero [Fintype ι] [DecidableEq ι] {P : SignPattern ι}
    (Γ : CompositeCycle P) (r : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm) → ℝ) :
    (cyclePerturbMatrix P Γ r 0).charpoly =
      Polynomial.X ^ (Fintype.card ι - Γ.length) *
        ∏ q ∈ Γ.orbitFinset,
          (Polynomial.X ^ Γ.orbitLen q -
            Polynomial.C ((Γ.orbitEntryProdSign q : ℝ) * r q ^ Γ.orbitLen q)) := by
  have h := charpoly_blockPerturbMatrix_zero (0 : Matrix (↥(∅ : Finset ι)) (↥(∅ : Finset ι)) ℝ)
    (Finset.disjoint_empty_right Γ.support) r
  have hA : (0 : Matrix (↥(∅ : Finset ι)) (↥(∅ : Finset ι)) ℝ).charpoly = 1 :=
    Matrix.charpoly_isEmpty
  rw [cyclePerturbMatrix_def, h, hA, Finset.card_empty, Nat.sub_zero, one_mul]

end PerturbMatrices

/-! ### Cycle root counts, simplicity, and perturbation persistence -/

section CycleRootsAndPerturbations

variable {ι : Type*}

private lemma abs_signType_ne_zero {s : SignType} (hs : s ≠ 0) : |(s : ℝ)| = 1 := by
  cases s with
  | zero => exact (hs rfl).elim
  | pos => simp
  | neg => simp

private lemma complexRoots_orbitFactor_nodup {k : ℕ} (hk : 0 < k) {π : SignType} (hπ : π ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    ((Polynomial.X ^ k - Polynomial.C ((π : ℝ) * r ^ k)).map (algebraMap ℝ ℂ)).roots.Nodup := by
  have hsep : (Polynomial.X ^ k - Polynomial.C ((π : ℝ) * r ^ k)).Separable := by
    refine Polynomial.separable_X_pow_sub_C ((π : ℝ) * r ^ k) (by exact_mod_cast hk.ne') ?_
    exact mul_ne_zero (by cases π <;> simp_all) (pow_ne_zero k hr.ne')
  exact Polynomial.nodup_roots (hsep.map)

private lemma norm_eq_of_mem_roots_orbitFactor {k : ℕ} (hk : 0 < k) {π : SignType} (hπ : π ≠ 0)
    {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : z ∈
      ((Polynomial.X ^ k - Polynomial.C ((π : ℝ) * r ^ k)).map (algebraMap ℝ ℂ)).roots) :
    ‖z‖ = r := by
  have hne :
      ((Polynomial.X ^ k - Polynomial.C ((π : ℝ) * r ^ k) : ℝ[X]).map (algebraMap ℝ ℂ)) ≠ 0 :=
    ((Polynomial.monic_X_pow_sub_C _ hk.ne').map (algebraMap ℝ ℂ)).ne_zero
  rw [Polynomial.mem_roots hne, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_sub,
    Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero] at hz
  have hnorm : ‖z‖ ^ k = r ^ k := by
    calc ‖z‖ ^ k = ‖z ^ k‖ := (Complex.norm_pow z k).symm
      _ = ‖(((π : ℝ) * r ^ k : ℝ) : ℂ)‖ := by rw [hz]; rfl
      _ = |(π : ℝ) * r ^ k| := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ = |(π : ℝ)| * |r ^ k| := abs_mul _ _
      _ = r ^ k := by rw [abs_signType_ne_zero hπ, one_mul, abs_of_pos (pow_pos hr k)]
  exact (pow_left_inj₀ (norm_nonneg z) hr.le hk.ne').mp hnorm

private lemma eq_pos_or_neg_of_mem_roots_orbitFactor_im_eq_zero {k : ℕ} (hk : 0 < k)
    {π : SignType} (hπ : π ≠ 0) {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : z ∈
      ((Polynomial.X ^ k - Polynomial.C ((π : ℝ) * r ^ k)).map (algebraMap ℝ ℂ)).roots)
    (him : z.im = 0) : z = (r : ℂ) ∨ z = (-r : ℂ) := by
  have hnorm := norm_eq_of_mem_roots_orbitFactor hk hπ hr hz
  have hzre : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
  rw [hzre, Complex.norm_real, Real.norm_eq_abs] at hnorm
  rcases abs_eq hr.le |>.mp hnorm with h | h
  · exact Or.inl (by rw [hzre, h])
  · exact Or.inr (by rw [hzre, h, Complex.ofReal_neg])

private lemma pos_mem_roots_orbitFactor_iff {k : ℕ} (hk : 0 < k) {π : SignType} {r : ℝ}
    (hr : 0 < r) :
    (r : ℂ) ∈
      ((Polynomial.X ^ k - Polynomial.C ((π : ℝ) * r ^ k)).map (algebraMap ℝ ℂ)).roots ↔
      π = 1 := by
  have hne :
      ((Polynomial.X ^ k - Polynomial.C ((π : ℝ) * r ^ k) : ℝ[X]).map (algebraMap ℝ ℂ)) ≠ 0 :=
    ((Polynomial.monic_X_pow_sub_C _ hk.ne').map (algebraMap ℝ ℂ)).ne_zero
  rw [Polynomial.mem_roots hne, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_sub,
    Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero, Complex.coe_algebraMap,
    ← Complex.ofReal_pow, Complex.ofReal_inj]
  have hrk : r ^ k ≠ 0 := pow_ne_zero k hr.ne'
  nth_rw 1 [← one_mul (r ^ k)]
  rw [mul_left_inj' hrk]
  cases π with
  | zero => simp
  | pos => simp
  | neg => simp; norm_num

private lemma neg_mem_roots_orbitFactor_iff {k : ℕ} (hk : 0 < k) {π : SignType} {r : ℝ}
    (hr : 0 < r) :
    (-r : ℂ) ∈
      ((Polynomial.X ^ k - Polynomial.C ((π : ℝ) * r ^ k)).map (algebraMap ℝ ℂ)).roots ↔
      (-1 : SignType) ^ (k - 1) * π = -1 := by
  have hne :
      ((Polynomial.X ^ k - Polynomial.C ((π : ℝ) * r ^ k) : ℝ[X]).map (algebraMap ℝ ℂ)) ≠ 0 :=
    ((Polynomial.monic_X_pow_sub_C _ hk.ne').map (algebraMap ℝ ℂ)).ne_zero
  rw [Polynomial.mem_roots hne, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_sub,
    Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero, Complex.coe_algebraMap,
    ← Complex.ofReal_neg, ← Complex.ofReal_pow, Complex.ofReal_inj]
  have hrk : r ^ k ≠ 0 := pow_ne_zero k hr.ne'
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  rw [Nat.add_sub_cancel, neg_pow, pow_succ (-1 : ℝ) m, mul_left_inj' hrk]
  rcases Nat.even_or_odd m with hm | hm
  · rw [hm.neg_one_pow, one_mul, hm.neg_one_pow, one_mul]
    cases π with | zero => simp | pos => simp; norm_num | neg => simp
  · rw [hm.neg_one_pow, neg_one_mul, neg_neg, hm.neg_one_pow, neg_one_mul]
    cases π with | zero => simp | pos => simp | neg => simp; norm_num

private lemma countP_eq_of_iff_mem {α : Type*} {p q : α → Prop}
    (dp : DecidablePred p) (dq : DecidablePred q) (s : Multiset α)
    (h : ∀ x ∈ s, p x ↔ q x) :
    @Multiset.countP α p dp s = @Multiset.countP α q dq s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : p a ↔ q a := h a (Multiset.mem_cons_self a s)
    rw [@Multiset.countP_cons _ _ dp, @Multiset.countP_cons _ _ dq,
      ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx)]
    by_cases hqa : q a
    · rw [ite_eq_left (ha.mpr hqa), ite_eq_left hqa]
    · rw [ite_eq_right (mt ha.mp hqa), ite_eq_right hqa]

private lemma countP_le_of_imp_mem {α : Type*} {p q : α → Prop}
    (dp : DecidablePred p) (dq : DecidablePred q) (s : Multiset α)
    (h : ∀ x ∈ s, p x → q x) :
    @Multiset.countP α p dp s ≤ @Multiset.countP α q dq s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : p a → q a := h a (Multiset.mem_cons_self a s)
    rw [@Multiset.countP_cons _ _ dp, @Multiset.countP_cons _ _ dq]
    have ih' := ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx)
    by_cases hpa : p a
    · rw [ite_eq_left hpa, ite_eq_left (ha hpa)]; omega
    · rw [ite_eq_right hpa]; split_ifs <;> omega

private lemma countP_orbitFactor_target {k : ℕ} (hk : 0 < k) {π : SignType} (hπ : π ≠ 0)
    {r : ℝ} (hr : 0 < r) {p : ℂ → Prop} {target : ℂ} {cond : Prop}
    [Decidable cond]
    (hmem_iff : target ∈
      ((Polynomial.X ^ k - Polynomial.C ((π : ℝ) * r ^ k)).map (algebraMap ℝ ℂ)).roots ↔ cond)
    (hiff : ∀ z ∈
      ((Polynomial.X ^ k - Polynomial.C ((π : ℝ) * r ^ k)).map (algebraMap ℝ ℂ)).roots,
      p z ↔ z = target) :
    @Multiset.countP ℂ p (Classical.decPred _)
        ((Polynomial.X ^ k - Polynomial.C ((π : ℝ) * r ^ k)).map (algebraMap ℝ ℂ)).roots =
      if cond then 1 else 0 := by
  classical
  set R := ((Polynomial.X ^ k - Polynomial.C ((π : ℝ) * r ^ k)).map (algebraMap ℝ ℂ)).roots
  have hnodup : R.Nodup := complexRoots_orbitFactor_nodup hk hπ hr
  rw [countP_eq_of_iff_mem (Classical.decPred p) (Classical.decPred (· = target)) R hiff]
  have hcnt_eq :
      @Multiset.countP ℂ (· = target) (Classical.decPred _) R = Multiset.count target R := by
    rw [Multiset.count]; exact countP_eq_of_iff_mem _ _ _ fun _ _ ↦ eq_comm
  rw [hcnt_eq]
  by_cases hc : cond
  · rw [ite_eq_left hc]
    exact Multiset.count_eq_one_of_mem hnodup (hmem_iff.mpr hc)
  · rw [ite_eq_right hc]
    exact Multiset.count_eq_zero.mpr (fun h ↦ hc (hmem_iff.mp h))

private lemma countP_orbitFactor_posReal {k : ℕ} (hk : 0 < k) {π : SignType} (hπ : π ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    @Multiset.countP ℂ (fun z ↦ z.im = 0 ∧ 0 < z.re) (Classical.decPred _)
        ((Polynomial.X ^ k - Polynomial.C ((π : ℝ) * r ^ k)).map (algebraMap ℝ ℂ)).roots =
      if π = 1 then 1 else 0 := by
  refine countP_orbitFactor_target hk hπ hr (pos_mem_roots_orbitFactor_iff hk hr) fun z hz ↦ ?_
  refine ⟨fun ⟨him, hre⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases eq_pos_or_neg_of_mem_roots_orbitFactor_im_eq_zero hk hπ hr hz him with rfl | rfl
    · rfl
    · simp at hre; linarith
  · subst h; simp [hr]

private lemma countP_orbitFactor_negReal {k : ℕ} (hk : 0 < k) {π : SignType} (hπ : π ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    @Multiset.countP ℂ (fun z ↦ z.im = 0 ∧ z.re < 0) (Classical.decPred _)
        ((Polynomial.X ^ k - Polynomial.C ((π : ℝ) * r ^ k)).map (algebraMap ℝ ℂ)).roots =
      if (-1 : SignType) ^ (k - 1) * π = -1 then 1 else 0 := by
  refine countP_orbitFactor_target hk hπ hr (neg_mem_roots_orbitFactor_iff hk hr) fun z hz ↦ ?_
  refine ⟨fun ⟨him, hre⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases eq_pos_or_neg_of_mem_roots_orbitFactor_im_eq_zero hk hπ hr hz him with rfl | rfl
    · simp at hre; linarith
    · rfl
  · subst h; simp [hr]

private lemma countP_im_zero_ne_zero_eq (s : Multiset ℂ) :
    @Multiset.countP ℂ (fun z ↦ z.im = 0 ∧ z ≠ 0) (Classical.decPred _) s =
      @Multiset.countP ℂ (fun z ↦ z.im = 0 ∧ 0 < z.re) (Classical.decPred _) s +
        @Multiset.countP ℂ (fun z ↦ z.im = 0 ∧ z.re < 0) (Classical.decPred _) s := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [@Multiset.countP_cons _ _ (Classical.decPred _), ih]
    by_cases him : a.im = 0
    · rcases lt_trichotomy a.re 0 with hlt | heq | hgt
      · have hne : a ≠ 0 := fun h ↦ hlt.ne (congrArg Complex.re h)
        simp [him, hne, hlt, not_lt_of_gt hlt]; omega
      · have ha0 : a = 0 := Complex.ext heq him; simp [ha0]
      · have hne : a ≠ 0 := fun h ↦ hgt.ne' (congrArg Complex.re h)
        simp [him, hne, hgt, not_lt_of_gt hgt]; omega
    · simp [him]

private lemma card_eq_countP_im_zero_add_ne (s : Multiset ℂ) :
    s.card = @Multiset.countP ℂ (fun z ↦ z.im = 0) (Classical.decPred _) s +
      @Multiset.countP ℂ (fun z ↦ z.im ≠ 0) (Classical.decPred _) s := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.card_cons, @Multiset.countP_cons _ _ (Classical.decPred _), ih]
    by_cases h : a.im = 0 <;> simp [h] <;> omega

private lemma countP_multiset_sum {α β : Type*} (s : Finset α) (f : α → Multiset β)
    (p : β → Prop) (dp : DecidablePred p) :
    @Multiset.countP β p dp (∑ a ∈ s, f a) = ∑ a ∈ s, @Multiset.countP β p dp (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.countP_add, ih]

private lemma mem_sum_multiset_iff {α β : Type*} {s : Finset α} {f : α → Multiset β} {x : β} :
    x ∈ ∑ a ∈ s, f a ↔ ∃ a ∈ s, x ∈ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Multiset.mem_add, ih]; simp [Finset.mem_insert]

private lemma countP_replicate {α : Type*} (p : α → Prop) (dp : DecidablePred p)
    (n : ℕ) (a : α) :
    @Multiset.countP α p dp (Multiset.replicate n a) = if p a then n else 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Multiset.replicate_succ, @Multiset.countP_cons _ _ dp, ih]; split_ifs <;> omega

private lemma roots_prod_eq_sum {α R : Type*} [CommRing R] [IsDomain R]
    (s : Finset α) (f : α → R[X]) (hf : ∀ a ∈ s, f a ≠ 0) :
    (∏ a ∈ s, f a).roots = ∑ a ∈ s, (f a).roots := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∏ b ∈ s, f b ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      Polynomial.roots_mul (mul_ne_zero hfa hfs),
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

private lemma complexRoots_blockPerturbMatrix_zero_sum [Fintype ι] [DecidableEq ι]
    {P : SignPattern ι} {β : Finset ι} (A₀ : Matrix β β ℝ) {Γ : CompositeCycle P}
    (hdisj : Disjoint Γ.support β) (r : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm) → ℝ) :
    complexRoots (blockPerturbMatrix P β A₀ Γ r 0) =
      complexRoots A₀ + Multiset.replicate (Fintype.card ι - β.card - Γ.length) 0 +
        ∑ q ∈ Γ.orbitFinset,
          ((Polynomial.X ^ Γ.orbitLen q -
            Polynomial.C ((Γ.orbitEntryProdSign q : ℝ) * r q ^ Γ.orbitLen q)).map
              (algebraMap ℝ ℂ)).roots := by
  classical
  have hne : ∀ q, ((Polynomial.X ^ Γ.orbitLen q -
      Polynomial.C ((Γ.orbitEntryProdSign q : ℝ) * r q ^ Γ.orbitLen q)).map
        (algebraMap ℝ ℂ)) ≠ 0 := fun q ↦
    ((Polynomial.monic_X_pow_sub_C _ (Γ.orbitLen_pos q).ne').map (algebraMap ℝ ℂ)).ne_zero
  have hA₀ : A₀.charpoly.map (algebraMap ℝ ℂ) ≠ 0 :=
    (A₀.charpoly_monic.map (algebraMap ℝ ℂ)).ne_zero
  have hpow : (Polynomial.X ^ (Fintype.card ι - β.card - Γ.length) : ℂ[X]) ≠ 0 :=
    pow_ne_zero _ Polynomial.X_ne_zero
  rw [complexRoots_def, charpoly_blockPerturbMatrix_zero A₀ hdisj r]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_prod]
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hA₀ hpow)
        (Finset.prod_ne_zero_iff.mpr fun q _ ↦ hne q)),
      Polynomial.roots_mul (mul_ne_zero hA₀ hpow), Polynomial.roots_X_pow,
      Multiset.nsmul_singleton, ← complexRoots_def,
      roots_prod_eq_sum _ _ fun q _ ↦ hne q]

private lemma complexRoots_cyclePerturbMatrix_zero_sum [Fintype ι] [DecidableEq ι]
    {P : SignPattern ι} (Γ : CompositeCycle P)
    (r : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm) → ℝ) :
    complexRoots (cyclePerturbMatrix P Γ r 0) =
      Multiset.replicate (Fintype.card ι - Γ.length) 0 +
        ∑ q ∈ Γ.orbitFinset,
          ((Polynomial.X ^ Γ.orbitLen q -
            Polynomial.C ((Γ.orbitEntryProdSign q : ℝ) * r q ^ Γ.orbitLen q)).map
              (algebraMap ℝ ℂ)).roots := by
  have h := complexRoots_blockPerturbMatrix_zero_sum
    (0 : Matrix (↥(∅ : Finset ι)) (↥(∅ : Finset ι)) ℝ)
    (Finset.disjoint_empty_right Γ.support) r
  have hA : complexRoots (0 : Matrix (↥(∅ : Finset ι)) (↥(∅ : Finset ι)) ℝ) = 0 := by
    rw [complexRoots_def, Matrix.charpoly_isEmpty, Polynomial.map_one, Polynomial.roots_one,
      Multiset.empty_eq_zero]
  rw [cyclePerturbMatrix_def, h, hA, Finset.card_empty, Nat.sub_zero, zero_add]

/-- **Theorem (`thm:la-sp-pert-cycle-perturbation`(2))**: Exact nonzero eigenvalue multiplicities,
simplicity, and signed real / nonreal root counts of `cyclePerturbMatrix P Γ r 0` when the
scale assignment `r` is strictly positive and injective across orbits. -/
theorem complexRoots_cyclePerturbMatrix_zero [Fintype ι] [DecidableEq ι] {P : SignPattern ι}
    (Γ : CompositeCycle P) {r : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm) → ℝ}
    (hr : ∀ q, 0 < r q) (hinj : Function.Injective r) :
    (∀ z ∈ complexRoots (cyclePerturbMatrix P Γ r 0), z ≠ 0 →
      Multiset.count z (complexRoots (cyclePerturbMatrix P Γ r 0)) = 1) ∧
      @Multiset.countP ℂ (fun z ↦ z.im = 0 ∧ 0 < z.re) (Classical.decPred _)
          (complexRoots (cyclePerturbMatrix P Γ r 0)) = Γ.posRealCount ∧
      @Multiset.countP ℂ (fun z ↦ z.im = 0 ∧ z.re < 0) (Classical.decPred _)
          (complexRoots (cyclePerturbMatrix P Γ r 0)) = Γ.negRealCount ∧
      nonrealEigCount (cyclePerturbMatrix P Γ r 0) = Γ.nonrealCount ∧
      realEigCount (cyclePerturbMatrix P Γ r 0) = Γ.realCount + (Fintype.card ι - Γ.length) := by
  classical
  have hroots := complexRoots_cyclePerturbMatrix_zero_sum Γ r
  let F : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm) → Multiset ℂ := fun q ↦
    ((Polynomial.X ^ Γ.orbitLen q -
      Polynomial.C ((Γ.orbitEntryProdSign q : ℝ) * r q ^ Γ.orbitLen q)).map
        (algebraMap ℝ ℂ)).roots
  have hzero_not_F : ∀ q, (0 : ℂ) ∉ F q := fun q h0 ↦ by
    have hn := norm_eq_of_mem_roots_orbitFactor (Γ.orbitLen_pos q)
      (Γ.orbitEntryProdSign_ne_zero q) (hr q) h0
    simp at hn; exact (hr q).ne' hn.symm
  have hsimp : ∀ z ∈ complexRoots (cyclePerturbMatrix P Γ r 0), z ≠ 0 →
      Multiset.count z (complexRoots (cyclePerturbMatrix P Γ r 0)) = 1 := by
    intro z hz hzne
    rw [hroots, Multiset.count_add, Multiset.count_replicate, ite_eq_right (Ne.symm hzne), zero_add]
    have hz_in_sum : z ∈ ∑ q ∈ Γ.orbitFinset, F q := by
      rw [hroots, Multiset.mem_add] at hz
      exact hz.resolve_left fun h0 ↦ hzne (Multiset.eq_of_mem_replicate h0)
    obtain ⟨q₀, hq₀, hzq₀⟩ := mem_sum_multiset_iff.mp hz_in_sum
    have hnorm0 := norm_eq_of_mem_roots_orbitFactor (Γ.orbitLen_pos q₀)
      (Γ.orbitEntryProdSign_ne_zero q₀) (hr q₀) hzq₀
    have hnodup0 := complexRoots_orbitFactor_nodup (Γ.orbitLen_pos q₀)
      (Γ.orbitEntryProdSign_ne_zero q₀) (hr q₀)
    rw [show Multiset.count z (∑ q ∈ Γ.orbitFinset, F q) =
        ∑ q ∈ Γ.orbitFinset, Multiset.count z (F q) from
          map_sum (Multiset.countAddMonoidHom z) _ _, Finset.sum_eq_single q₀]
    · exact Multiset.count_eq_one_of_mem hnodup0 hzq₀
    · intro q _ hne
      refine Multiset.count_eq_zero.mpr fun hzq ↦ hne (hinj ?_)
      exact (norm_eq_of_mem_roots_orbitFactor (Γ.orbitLen_pos q)
        (Γ.orbitEntryProdSign_ne_zero q) (hr q) hzq).symm.trans hnorm0
    · intro habs; exact (habs hq₀).elim
  have hpos :
      @Multiset.countP ℂ (fun z ↦ z.im = 0 ∧ 0 < z.re) (Classical.decPred _)
          (complexRoots (cyclePerturbMatrix P Γ r 0)) = Γ.posRealCount := by
    rw [hroots, Multiset.countP_add, countP_replicate]
    simp only [Complex.zero_im, Complex.zero_re, lt_irrefl, and_false, ↓reduceIte, zero_add,
      countP_multiset_sum]
    rw [CompositeCycle.posRealCount_def]
    exact Finset.sum_congr rfl fun q _ ↦
      (countP_orbitFactor_posReal (Γ.orbitLen_pos q) (Γ.orbitEntryProdSign_ne_zero q) (hr q)).trans
        (CompositeCycle.orbitPosRealCount_def Γ q).symm
  have hneg :
      @Multiset.countP ℂ (fun z ↦ z.im = 0 ∧ z.re < 0) (Classical.decPred _)
          (complexRoots (cyclePerturbMatrix P Γ r 0)) = Γ.negRealCount := by
    rw [hroots, Multiset.countP_add, countP_replicate]
    simp only [Complex.zero_im, Complex.zero_re, lt_irrefl, and_false, ↓reduceIte, zero_add,
      countP_multiset_sum]
    rw [CompositeCycle.negRealCount_def]
    exact Finset.sum_congr rfl fun q _ ↦
      (countP_orbitFactor_negReal (Γ.orbitLen_pos q) (Γ.orbitEntryProdSign_ne_zero q) (hr q)).trans
        (by rw [CompositeCycle.orbitNegRealCount_def, CompositeCycle.orbitCycleSign_def])
  have hreal :
      realEigCount (cyclePerturbMatrix P Γ r 0) = Γ.realCount + (Fintype.card ι - Γ.length) := by
    rw [realEigCount_eq_countP_nonzero_add_rootMultiplicity_zero, countP_im_zero_ne_zero_eq,
      hpos, hneg, CompositeCycle.realCount_def, rootMultiplicity_eq_count_complexRoots,
      Complex.ofReal_zero, hroots, Multiset.count_add, Multiset.count_replicate, ite_eq_left rfl,
      Multiset.count_eq_zero.mpr
        (fun h ↦ let ⟨q, _, h0⟩ := mem_sum_multiset_iff.mp h; hzero_not_F q h0), add_zero]
  have hnonreal : nonrealEigCount (cyclePerturbMatrix P Γ r 0) = Γ.nonrealCount := by
    have hsum := realEigCount_add_nonrealEigCount (cyclePerturbMatrix P Γ r 0)
    have hle := Γ.length_le_card; have hadd := Γ.realCount_add_nonrealCount; omega
  exact ⟨hsimp, hpos, hneg, hnonreal, hreal⟩

private lemma countP_eq_sum_filter_count {α : Type*} [DecidableEq α] (s : Multiset α)
    (p : α → Prop) (dp : DecidablePred p) :
    @Multiset.countP α p dp s = ∑ z ∈ s.toFinset.filter p, Multiset.count z s := by
  classical
  have hcard : @Multiset.countP α p dp s =
      ∑ z ∈ s.toFinset, Multiset.count z (@Multiset.filter α p dp s) := by
    rw [Multiset.countP_eq_card_filter]
    exact (Multiset.sum_count_eq_card fun z hz ↦
      Multiset.mem_toFinset.mpr (Multiset.mem_filter.mp hz).1).symm
  rw [hcard, Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hpz : p z
  · rw [ite_eq_left hpz]; convert Multiset.count_filter (p := p) (s := s) (a := z) using 1
    rw [ite_eq_left hpz]
  · rw [ite_eq_right hpz]; convert Multiset.count_filter (p := p) (s := s) (a := z) using 1
    rw [ite_eq_right hpz]

private lemma le_countP_of_complexRoots_ball [Fintype ι] [DecidableEq ι]
    {A M : Matrix ι ι ℝ} {δ : ℝ} {p q : ℂ → Prop}
    (hsep : ∀ z ∈ complexRoots A, ∀ w ∈ complexRoots A, z ≠ w → 2 * δ ≤ ‖z - w‖)
    (hMball : ∀ z ∈ complexRoots A,
      @Multiset.countP ℂ (· ∈ Metric.ball z δ) (Classical.decPred _) (complexRoots M) =
        Multiset.count z (complexRoots A))
    (hpq : ∀ z ∈ complexRoots A, p z → ∀ w ∈ complexRoots M, w ∈ Metric.ball z δ → q w) :
    @Multiset.countP ℂ p (Classical.decPred _) (complexRoots A) ≤
      @Multiset.countP ℂ q (Classical.decPred _) (complexRoots M) := by
  classical
  rw [countP_eq_sum_filter_count]
  calc
    ∑ z ∈ (complexRoots A).toFinset.filter p, Multiset.count z (complexRoots A) =
        ∑ z ∈ (complexRoots A).toFinset.filter p,
          @Multiset.countP ℂ (· ∈ Metric.ball z δ) (Classical.decPred _) (complexRoots M) :=
      Finset.sum_congr rfl fun z hz ↦
        (hMball z (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hz).1)).symm
    _ ≤ @Multiset.countP ℂ q (Classical.decPred _) (complexRoots M) :=
      le_countP_complexRoots_of_ball_count M
        (fun z hz w hw hzw ↦ hsep z (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hz).1)
          w (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hw).1) hzw)
        fun z hz w hw_mem hw_ball ↦ by
          have hz' := Finset.mem_filter.mp hz
          exact hpq z (Multiset.mem_toFinset.mp hz'.1) hz'.2 w hw_mem hw_ball

private lemma countP_simpleReal_of_nhds [Fintype ι] [DecidableEq ι]
    (A M : Matrix ι ι ℝ) {δ : ℝ} (q : ℂ → Prop)
    (hsep : ∀ z ∈ complexRoots A, ∀ w ∈ complexRoots A, z ≠ w → 2 * δ ≤ ‖z - w‖)
    (hre : ∀ z ∈ complexRoots A, z.re ≠ 0 → δ < |z.re|)
    (hMball : ∀ z ∈ complexRoots A,
      @Multiset.countP ℂ (· ∈ Metric.ball z δ) (Classical.decPred _) (complexRoots M) =
        Multiset.count z (complexRoots A))
    (hq_ne : ∀ z, z.im = 0 → q z → z.re ≠ 0)
    (hq_ball : ∀ z, z.im = 0 → q z → δ < |z.re| → ∀ ζ : ℝ, |ζ - z.re| < δ → q (ζ : ℂ)) :
    @Multiset.countP ℂ (fun z ↦ z.im = 0 ∧ q z ∧ Multiset.count z (complexRoots A) = 1)
        (Classical.decPred _) (complexRoots A) ≤
      @Multiset.countP ℂ (fun z ↦ z.im = 0 ∧ q z ∧ Multiset.count z (complexRoots M) = 1)
        (Classical.decPred _) (complexRoots M) := by
  classical
  refine le_countP_of_complexRoots_ball hsep hMball ?_
  intro z hz ⟨hzim, hqz, hzsimp⟩ w hw hwb
  have hz_real : (z.re : ℂ) = z := Complex.ext rfl (by simp [hzim])
  have hcnt : @Multiset.countP ℂ (· ∈ Metric.ball (z.re : ℂ) δ) (Classical.decPred _)
      (complexRoots M) = 1 := by
    rw [hz_real, hMball z hz, hzsimp]
  obtain ⟨ζ, hζ_mem, _, hmult, huniq⟩ := exists_real_root_in_ball_of_count_eq_one M hcnt
  have hdist : |ζ - z.re| < δ := by
    simpa [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] using hζ_mem
  have hw_eq : w = (ζ : ℂ) := huniq w hw (hz_real.symm ▸ hwb)
  have hw_cnt : Multiset.count w (complexRoots M) = 1 := by
    rw [hw_eq, ← rootMultiplicity_eq_count_complexRoots M ζ, hmult]
  refine ⟨by simp [hw_eq], ?_, hw_cnt⟩
  rw [hw_eq]
  exact hq_ball z hzim hqz (hre z hz (hq_ne z hzim hqz)) ζ hdist

private lemma countP_simpleReal_and_nonreal_ge_of_nhds [Fintype ι] [DecidableEq ι]
    (A M : Matrix ι ι ℝ) {δ : ℝ}
    (hsep : ∀ z ∈ complexRoots A, ∀ w ∈ complexRoots A, z ≠ w → 2 * δ ≤ ‖z - w‖)
    (hre : ∀ z ∈ complexRoots A, z.re ≠ 0 → δ < |z.re|)
    (him : ∀ z ∈ complexRoots A, z.im ≠ 0 → δ < |z.im|)
    (hMball : ∀ z ∈ complexRoots A,
      @Multiset.countP ℂ (· ∈ Metric.ball z δ) (Classical.decPred _) (complexRoots M) =
        Multiset.count z (complexRoots A)) :
    @Multiset.countP ℂ
        (fun z ↦ z.im = 0 ∧ 0 < z.re ∧ Multiset.count z (complexRoots A) = 1)
        (Classical.decPred _) (complexRoots A) ≤
      @Multiset.countP ℂ
        (fun z ↦ z.im = 0 ∧ 0 < z.re ∧ Multiset.count z (complexRoots M) = 1)
        (Classical.decPred _) (complexRoots M) ∧
    @Multiset.countP ℂ
        (fun z ↦ z.im = 0 ∧ z.re < 0 ∧ Multiset.count z (complexRoots A) = 1)
        (Classical.decPred _) (complexRoots A) ≤
      @Multiset.countP ℂ
        (fun z ↦ z.im = 0 ∧ z.re < 0 ∧ Multiset.count z (complexRoots M) = 1)
        (Classical.decPred _) (complexRoots M) ∧
    @Multiset.countP ℂ
        (fun z ↦ z.im = 0 ∧ z ≠ 0 ∧ Multiset.count z (complexRoots A) = 1)
        (Classical.decPred _) (complexRoots A) ≤
      @Multiset.countP ℂ
        (fun z ↦ z.im = 0 ∧ z ≠ 0 ∧ Multiset.count z (complexRoots M) = 1)
        (Classical.decPred _) (complexRoots M) ∧
    nonrealEigCount A ≤ nonrealEigCount M := by
  classical
  have hpos_le := countP_simpleReal_of_nhds A M (fun z ↦ 0 < z.re) hsep hre hMball
    (fun _ _ h ↦ h.ne') fun z _ hzre hlt ζ hdist ↦ by
      rw [Complex.ofReal_re]
      rw [abs_of_pos hzre] at hlt
      linarith [(abs_sub_lt_iff.mp hdist).2]
  have hneg_le := countP_simpleReal_of_nhds A M (fun z ↦ z.re < 0) hsep hre hMball
    (fun _ _ h ↦ h.ne) fun z _ hzre hlt ζ hdist ↦ by
      rw [Complex.ofReal_re]
      rw [abs_of_neg hzre] at hlt
      linarith [(abs_sub_lt_iff.mp hdist).1]
  have hnz_le := countP_simpleReal_of_nhds A M (fun z ↦ z ≠ 0) hsep hre hMball
    (fun z hzim hzne h0 ↦ hzne (Complex.ext h0 hzim)) fun z _ _ hlt ζ hdist h0 ↦ by
      have hζ0 : ζ = 0 := Complex.ofReal_eq_zero.mp h0
      rw [hζ0, zero_sub, abs_neg] at hdist
      linarith
  have hnonreal_le : nonrealEigCount A ≤ nonrealEigCount M := by
    rw [nonrealEigCount_def, nonrealEigCount_def]
    refine le_countP_of_complexRoots_ball hsep hMball ?_
    intro z hz hzim w _ hwb him0
    rw [Metric.mem_ball, Complex.dist_eq] at hwb
    have him_abs : |z.im| ≤ ‖w - z‖ := by
      simpa [him0, Complex.sub_im] using Complex.abs_im_le_norm (w - z)
    linarith [him z hz hzim]
  exact ⟨hpos_le, hneg_le, hnz_le, hnonreal_le⟩

private lemma countP_and_count_eq_one {s : Multiset ℂ}
    (hsimp : ∀ z ∈ s, z ≠ 0 → Multiset.count z s = 1) (P₁ P₂ : ℂ → Prop)
    (hP : ∀ z, P₁ z → P₂ z → z ≠ 0) :
    @Multiset.countP ℂ (fun z ↦ P₁ z ∧ P₂ z ∧ Multiset.count z s = 1)
        (Classical.decPred _) s =
      @Multiset.countP ℂ (fun z ↦ P₁ z ∧ P₂ z) (Classical.decPred _) s :=
  countP_eq_of_iff_mem _ _ s fun z hz ↦
    ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, hsimp z hz (hP z h1 h2)⟩⟩

private lemma le_realEigCount_of_simpleReal_le [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {c : ℕ}
    (h : c ≤ @Multiset.countP ℂ
        (fun z ↦ z.im = 0 ∧ z ≠ 0 ∧ Multiset.count z (complexRoots M) = 1)
        (Classical.decPred _) (complexRoots M)) :
    c ≤ realEigCount M := by
  have h1 : c ≤ @Multiset.countP ℂ (fun z ↦ z.im = 0 ∧ z ≠ 0) (Classical.decPred _)
      (complexRoots M) :=
    h.trans (countP_le_of_imp_mem _ _ _ fun _ _ hw ↦ ⟨hw.1, hw.2.1⟩)
  have hrm := realEigCount_eq_countP_nonzero_add_rootMultiplicity_zero M
  omega

/-- **Theorem (`thm:la-sp-pert-cycle-perturbation`(3), lower bounds)**: For sufficiently small
`ε > 0`, `cyclePerturbMatrix P Γ r ε` lies in `P.qualitativeClass` and preserves the positive real,
negative real, and nonzero real root counts (as simple roots), total real count, and nonreal count
of `Γ` as lower bounds. -/
theorem exists_cyclePerturbMatrix_counts [Fintype ι] [DecidableEq ι] {P : SignPattern ι}
    (Γ : CompositeCycle P) {r : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm) → ℝ}
    (hr : ∀ q, 0 < r q) (hinj : Function.Injective r) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      cyclePerturbMatrix P Γ r ε ∈ P.qualitativeClass ∧
      Γ.posRealCount ≤
        @Multiset.countP ℂ
          (fun z ↦ z.im = 0 ∧ 0 < z.re ∧
            Multiset.count z (complexRoots (cyclePerturbMatrix P Γ r ε)) = 1)
          (Classical.decPred _) (complexRoots (cyclePerturbMatrix P Γ r ε)) ∧
      Γ.negRealCount ≤
        @Multiset.countP ℂ
          (fun z ↦ z.im = 0 ∧ z.re < 0 ∧
            Multiset.count z (complexRoots (cyclePerturbMatrix P Γ r ε)) = 1)
          (Classical.decPred _) (complexRoots (cyclePerturbMatrix P Γ r ε)) ∧
      Γ.realCount ≤
        @Multiset.countP ℂ
          (fun z ↦ z.im = 0 ∧ z ≠ 0 ∧
            Multiset.count z (complexRoots (cyclePerturbMatrix P Γ r ε)) = 1)
          (Classical.decPred _) (complexRoots (cyclePerturbMatrix P Γ r ε)) ∧
      Γ.realCount ≤ realEigCount (cyclePerturbMatrix P Γ r ε) ∧
      Γ.nonrealCount ≤ nonrealEigCount (cyclePerturbMatrix P Γ r ε) := by
  classical
  let A := cyclePerturbMatrix P Γ r 0
  obtain ⟨δ, hδ, hsep, hre, him⟩ := exists_pos_radius_separating_complexRoots A
  obtain ⟨U, hU, hball⟩ := exists_nhds_countP_complexRoots_mem_ball A hδ hsep
  have hcont : ContinuousAt (fun ε ↦ cyclePerturbMatrix P Γ r ε) 0 :=
    (continuous_cyclePerturbMatrix P Γ r).continuousAt
  obtain ⟨ε₀, hε₀, hε_mem⟩ := Metric.mem_nhds_iff.mp (hcont.preimage_mem_nhds hU)
  obtain ⟨hsimp, hpos, hneg, hnonreal, _⟩ :=
    complexRoots_cyclePerturbMatrix_zero Γ hr hinj
  refine ⟨ε₀, hε₀, fun ε hε_pos hε_lt ↦ ?_⟩
  have hmemU : cyclePerturbMatrix P Γ r ε ∈ U := hε_mem (by
    simpa [Real.dist_eq, abs_of_pos hε_pos] using hε_lt)
  have hMball := (hball _ hmemU).1
  obtain ⟨hpos_le, hneg_le, hnz_le, hnonreal_le⟩ :=
    countP_simpleReal_and_nonreal_ge_of_nhds A (cyclePerturbMatrix P Γ r ε) hsep hre him hMball
  have hposA :
      @Multiset.countP ℂ (fun z ↦ z.im = 0 ∧ 0 < z.re ∧ Multiset.count z (complexRoots A) = 1)
          (Classical.decPred _) (complexRoots A) = Γ.posRealCount := by
    rw [countP_and_count_eq_one hsimp (fun z ↦ z.im = 0) (fun z ↦ 0 < z.re)
      fun _ _ hr0 h0 ↦ by simp [h0] at hr0, hpos]
  have hnegA :
      @Multiset.countP ℂ (fun z ↦ z.im = 0 ∧ z.re < 0 ∧ Multiset.count z (complexRoots A) = 1)
          (Classical.decPred _) (complexRoots A) = Γ.negRealCount := by
    rw [countP_and_count_eq_one hsimp (fun z ↦ z.im = 0) (fun z ↦ z.re < 0)
      fun _ _ hr0 h0 ↦ by simp [h0] at hr0, hneg]
  have hnzA :
      @Multiset.countP ℂ (fun z ↦ z.im = 0 ∧ z ≠ 0 ∧ Multiset.count z (complexRoots A) = 1)
          (Classical.decPred _) (complexRoots A) = Γ.realCount := by
    rw [countP_and_count_eq_one hsimp (fun z ↦ z.im = 0) (fun z ↦ z ≠ 0) fun _ _ h ↦ h,
      countP_im_zero_ne_zero_eq, hpos, hneg, CompositeCycle.realCount_def]
  exact ⟨mem_qualitativeClass_cyclePerturbMatrix hr hε_pos,
    hposA ▸ hpos_le, hnegA ▸ hneg_le, hnzA ▸ hnz_le,
    le_realEigCount_of_simpleReal_le (hnzA ▸ hnz_le), hnonreal ▸ hnonreal_le⟩

/-- **Theorem (`thm:la-sp-pert-cycle-perturbation`(3), maximal-length equality)**: When `Γ`
attains `P.maxCompositeCycleLength`, for sufficiently small `ε > 0`, `cyclePerturbMatrix P Γ r ε`
lies in `P.qualitativeClass` and has exact real and nonreal eigenvalue counts
`Γ.realCount + (n - m)` and `Γ.nonrealCount`. -/
theorem exists_cyclePerturbMatrix_counts_of_maxCompositeCycleLength [Fintype ι] [DecidableEq ι]
    {P : SignPattern ι} (Γ : CompositeCycle P) (hmax : Γ.length = P.maxCompositeCycleLength)
    {r : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm) → ℝ} (hr : ∀ q, 0 < r q)
    (hinj : Function.Injective r) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      cyclePerturbMatrix P Γ r ε ∈ P.qualitativeClass ∧
      realEigCount (cyclePerturbMatrix P Γ r ε) = Γ.realCount + (Fintype.card ι - Γ.length) ∧
      nonrealEigCount (cyclePerturbMatrix P Γ r ε) = Γ.nonrealCount := by
  classical
  obtain ⟨ε₀, hε₀, h⟩ := exists_cyclePerturbMatrix_counts Γ hr hinj
  refine ⟨ε₀, hε₀, fun ε hε_pos hε_lt ↦ ?_⟩
  obtain ⟨hmem, _, _, hnz_simple_ge, _, hnonreal_ge⟩ := h ε hε_pos hε_lt
  have hnz_ge :
      Γ.realCount ≤ @Multiset.countP ℂ (fun z ↦ z.im = 0 ∧ z ≠ 0) (Classical.decPred _)
        (complexRoots (cyclePerturbMatrix P Γ r ε)) :=
    hnz_simple_ge.trans (countP_le_of_imp_mem _ _ _ fun _ _ hw ↦ ⟨hw.1, hw.2.1⟩)
  have hzero_mult :
      Fintype.card ι - Γ.length ≤ (cyclePerturbMatrix P Γ r ε).charpoly.rootMultiplicity 0 := by
    rw [hmax]
    exact sub_maxCompositeCycleLength_le_zero_rootMultiplicity hmem
  have hrm := realEigCount_eq_countP_nonzero_add_rootMultiplicity_zero (cyclePerturbMatrix P Γ r ε)
  have hsum := realEigCount_add_nonrealEigCount (cyclePerturbMatrix P Γ r ε)
  have hadd := Γ.realCount_add_nonrealCount
  have hle := Γ.length_le_card
  exact ⟨hmem, by omega, by omega⟩

/-- Convenience wrapper for `exists_cyclePerturbMatrix_counts` using `defaultCycleScales Γ 0`. -/
theorem exists_mem_qualitativeClass_counts [Fintype ι] [DecidableEq ι] {P : SignPattern ι}
    (Γ : CompositeCycle P) :
    ∃ B ∈ P.qualitativeClass,
      Γ.posRealCount ≤
        @Multiset.countP ℂ (fun z ↦ z.im = 0 ∧ 0 < z.re ∧ Multiset.count z (complexRoots B) = 1)
          (Classical.decPred _) (complexRoots B) ∧
      Γ.negRealCount ≤
        @Multiset.countP ℂ (fun z ↦ z.im = 0 ∧ z.re < 0 ∧ Multiset.count z (complexRoots B) = 1)
          (Classical.decPred _) (complexRoots B) ∧
      Γ.realCount ≤
        @Multiset.countP ℂ (fun z ↦ z.im = 0 ∧ z ≠ 0 ∧ Multiset.count z (complexRoots B) = 1)
          (Classical.decPred _) (complexRoots B) ∧
      Γ.realCount ≤ realEigCount B ∧
      Γ.nonrealCount ≤ nonrealEigCount B := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_cyclePerturbMatrix_counts Γ
    (fun q ↦ (defaultCycleScales_gt Γ 0 q).2) (defaultCycleScales_injective Γ 0)
  exact ⟨cyclePerturbMatrix P Γ (defaultCycleScales Γ 0) (ε₀ / 2),
    h (ε₀ / 2) (half_pos hε₀) (half_lt_self hε₀)⟩

/-- **Theorem (`thm:la-sp-pert-cycle-perturbation`(4))**: Block-embedding perturbation persistence.
Given a realization `A₀` on `β × β` and a disjoint composite cycle `Γ` whose scales `r q` exceed
all eigenvalue moduli of `A₀` and are pairwise distinct, for all sufficiently small `ε > 0`,
`blockPerturbMatrix P β A₀ Γ r ε` lies in `P.qualitativeClass` and preserves all simple positive,
negative, and nonzero real eigenvalues of `A₀` together with `Γ`'s real eigenvalues, as well as all
nonreal eigenvalues of `A₀` and `Γ`. -/
theorem exists_blockPerturbMatrix_counts [Fintype ι] [DecidableEq ι] {P : SignPattern ι}
    {β : Finset ι} (A₀ : Matrix β β ℝ)
    (hA₀ : A₀ ∈ SignPattern.qualitativeClass (P.submatrix (Subtype.val : β → ι) Subtype.val))
    {Γ : CompositeCycle P} (hdisj : Disjoint Γ.support β)
    {r : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm) → ℝ} (hr : ∀ q, 0 < r q)
    (hinj : Function.Injective r) (hlarge : ∀ q, ∀ z ∈ complexRoots A₀, ‖z‖ < r q) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      blockPerturbMatrix P β A₀ Γ r ε ∈ P.qualitativeClass ∧
      @Multiset.countP ℂ (fun z ↦ z.im = 0 ∧ 0 < z.re ∧ Multiset.count z (complexRoots A₀) = 1)
          (Classical.decPred _) (complexRoots A₀) + Γ.posRealCount ≤
        @Multiset.countP ℂ
          (fun z ↦ z.im = 0 ∧ 0 < z.re ∧
            Multiset.count z (complexRoots (blockPerturbMatrix P β A₀ Γ r ε)) = 1)
          (Classical.decPred _) (complexRoots (blockPerturbMatrix P β A₀ Γ r ε)) ∧
      @Multiset.countP ℂ (fun z ↦ z.im = 0 ∧ z.re < 0 ∧ Multiset.count z (complexRoots A₀) = 1)
          (Classical.decPred _) (complexRoots A₀) + Γ.negRealCount ≤
        @Multiset.countP ℂ
          (fun z ↦ z.im = 0 ∧ z.re < 0 ∧
            Multiset.count z (complexRoots (blockPerturbMatrix P β A₀ Γ r ε)) = 1)
          (Classical.decPred _) (complexRoots (blockPerturbMatrix P β A₀ Γ r ε)) ∧
      @Multiset.countP ℂ (fun z ↦ z.im = 0 ∧ z ≠ 0 ∧ Multiset.count z (complexRoots A₀) = 1)
          (Classical.decPred _) (complexRoots A₀) + Γ.realCount ≤
        @Multiset.countP ℂ
          (fun z ↦ z.im = 0 ∧ z ≠ 0 ∧
            Multiset.count z (complexRoots (blockPerturbMatrix P β A₀ Γ r ε)) = 1)
          (Classical.decPred _) (complexRoots (blockPerturbMatrix P β A₀ Γ r ε)) ∧
      @Multiset.countP ℂ (fun z ↦ z.im = 0 ∧ z ≠ 0 ∧ Multiset.count z (complexRoots A₀) = 1)
          (Classical.decPred _) (complexRoots A₀) + Γ.realCount ≤
        realEigCount (blockPerturbMatrix P β A₀ Γ r ε) ∧
      nonrealEigCount A₀ + Γ.nonrealCount ≤
        nonrealEigCount (blockPerturbMatrix P β A₀ Γ r ε) := by
  classical
  let B := blockPerturbMatrix P β A₀ Γ r 0
  have hroots := complexRoots_blockPerturbMatrix_zero_sum A₀ hdisj r
  let F : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm) → Multiset ℂ := fun q ↦
    ((Polynomial.X ^ Γ.orbitLen q -
      Polynomial.C ((Γ.orbitEntryProdSign q : ℝ) * r q ^ Γ.orbitLen q)).map
        (algebraMap ℝ ℂ)).roots
  have hcount_A₀ : ∀ z ∈ complexRoots A₀, z ≠ 0 →
      Multiset.count z (complexRoots B) = Multiset.count z (complexRoots A₀) := by
    intro z hz hzne
    change Multiset.count z (complexRoots (blockPerturbMatrix P β A₀ Γ r 0)) = _
    rw [hroots, Multiset.count_add, Multiset.count_add, Multiset.count_replicate,
      ite_eq_right (Ne.symm hzne), add_zero]
    have hsum0 : Multiset.count z (∑ q ∈ Γ.orbitFinset, F q) = 0 := by
      rw [Multiset.count_eq_zero, mem_sum_multiset_iff]
      rintro ⟨q, _, hzq⟩
      have hnorm := norm_eq_of_mem_roots_orbitFactor (Γ.orbitLen_pos q)
        (Γ.orbitEntryProdSign_ne_zero q) (hr q) hzq
      exact (hlarge q z hz).ne hnorm
    rw [hsum0, add_zero]
  have hcount_F : ∀ q₀, ∀ z ∈ F q₀, z ≠ 0 ∧ Multiset.count z (complexRoots B) = 1 := by
    intro q₀ z hzq₀
    have hnorm0 := norm_eq_of_mem_roots_orbitFactor (Γ.orbitLen_pos q₀)
      (Γ.orbitEntryProdSign_ne_zero q₀) (hr q₀) hzq₀
    have hzne : z ≠ 0 := fun h0 ↦ by simp [h0] at hnorm0; exact (hr q₀).ne' hnorm0.symm
    have hnotA₀ : z ∉ complexRoots A₀ := fun hzA ↦ (hlarge q₀ z hzA).ne hnorm0
    have hnodup0 : (F q₀).Nodup :=
      complexRoots_orbitFactor_nodup (Γ.orbitLen_pos q₀) (Γ.orbitEntryProdSign_ne_zero q₀)
        (hr q₀)
    refine ⟨hzne, ?_⟩
    change Multiset.count z (complexRoots (blockPerturbMatrix P β A₀ Γ r 0)) = 1
    rw [hroots, Multiset.count_add, Multiset.count_add, Multiset.count_eq_zero.mpr hnotA₀,
      Multiset.count_replicate, ite_eq_right (Ne.symm hzne), zero_add, zero_add,
      show Multiset.count z (∑ q ∈ Γ.orbitFinset, F q) =
        ∑ q ∈ Γ.orbitFinset, Multiset.count z (F q) from
          map_sum (Multiset.countAddMonoidHom z) _ _,
      Finset.sum_eq_single q₀]
    · exact Multiset.count_eq_one_of_mem hnodup0 hzq₀
    · intro q _ hne
      rw [Multiset.count_eq_zero]
      intro hzq
      have hnormq := norm_eq_of_mem_roots_orbitFactor (Γ.orbitLen_pos q)
        (Γ.orbitEntryProdSign_ne_zero q) (hr q) hzq
      exact hne (hinj (hnormq.symm.trans hnorm0))
    · intro habs; exact (habs (Γ.mem_orbitFinset q₀)).elim
  have hsplit_simple (P₁ P₂ : ℂ → Prop) (hP₀ : ∀ z, P₁ z → P₂ z → z ≠ 0) :
      @Multiset.countP ℂ (fun z ↦ P₁ z ∧ P₂ z ∧ Multiset.count z (complexRoots B) = 1)
          (Classical.decPred _) (complexRoots B) =
        @Multiset.countP ℂ (fun z ↦ P₁ z ∧ P₂ z ∧ Multiset.count z (complexRoots A₀) = 1)
            (Classical.decPred _) (complexRoots A₀) +
          ∑ q ∈ Γ.orbitFinset,
            @Multiset.countP ℂ (fun z ↦ P₁ z ∧ P₂ z) (Classical.decPred _) (F q) := by
    have hB_eq :
        @Multiset.countP ℂ (fun z ↦ P₁ z ∧ P₂ z ∧ Multiset.count z (complexRoots B) = 1)
            (Classical.decPred _) (complexRoots B) =
          @Multiset.countP ℂ (fun z ↦ P₁ z ∧ P₂ z ∧ Multiset.count z (complexRoots B) = 1)
              (Classical.decPred _)
              (complexRoots A₀ + Multiset.replicate (Fintype.card ι - β.card - Γ.length) 0 +
                ∑ q ∈ Γ.orbitFinset, F q) :=
      congrArg (@Multiset.countP ℂ _ (Classical.decPred _)) hroots
    have h0 : ¬ (P₁ 0 ∧ P₂ 0 ∧ Multiset.count (0 : ℂ) (complexRoots B) = 1) :=
      fun h ↦ hP₀ 0 h.1 h.2.1 rfl
    rw [hB_eq, Multiset.countP_add, Multiset.countP_add, countP_replicate, ite_eq_right h0,
      add_zero, countP_multiset_sum]
    congr 1
    · refine countP_eq_of_iff_mem _ _ (complexRoots A₀) fun z hz ↦ ?_
      exact ⟨fun h ↦ ⟨h.1, h.2.1, (hcount_A₀ z hz (hP₀ z h.1 h.2.1)).symm.trans h.2.2⟩,
        fun h ↦ ⟨h.1, h.2.1, (hcount_A₀ z hz (hP₀ z h.1 h.2.1)).trans h.2.2⟩⟩
    · refine Finset.sum_congr rfl fun q _ ↦ countP_eq_of_iff_mem _ _ (F q) fun z hz ↦ ?_
      exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, (hcount_F q z hz).2⟩⟩
  have hB_pos :
      @Multiset.countP ℂ (fun z ↦ z.im = 0 ∧ 0 < z.re ∧ Multiset.count z (complexRoots B) = 1)
          (Classical.decPred _) (complexRoots B) =
        @Multiset.countP ℂ (fun z ↦ z.im = 0 ∧ 0 < z.re ∧ Multiset.count z (complexRoots A₀) = 1)
            (Classical.decPred _) (complexRoots A₀) + Γ.posRealCount := by
    rw [hsplit_simple (fun z ↦ z.im = 0) (fun z ↦ 0 < z.re) fun _ _ hr0 h0 ↦ by simp [h0] at hr0,
      CompositeCycle.posRealCount_def]
    exact congrArg _ (Finset.sum_congr rfl fun q _ ↦
      (countP_orbitFactor_posReal (Γ.orbitLen_pos q) (Γ.orbitEntryProdSign_ne_zero q) (hr q)).trans
        (CompositeCycle.orbitPosRealCount_def Γ q).symm)
  have hB_neg :
      @Multiset.countP ℂ (fun z ↦ z.im = 0 ∧ z.re < 0 ∧ Multiset.count z (complexRoots B) = 1)
          (Classical.decPred _) (complexRoots B) =
        @Multiset.countP ℂ (fun z ↦ z.im = 0 ∧ z.re < 0 ∧ Multiset.count z (complexRoots A₀) = 1)
            (Classical.decPred _) (complexRoots A₀) + Γ.negRealCount := by
    rw [hsplit_simple (fun z ↦ z.im = 0) (fun z ↦ z.re < 0) fun _ _ hr0 h0 ↦ by simp [h0] at hr0,
      CompositeCycle.negRealCount_def]
    exact congrArg _ (Finset.sum_congr rfl fun q _ ↦
      (countP_orbitFactor_negReal (Γ.orbitLen_pos q) (Γ.orbitEntryProdSign_ne_zero q) (hr q)).trans
        (by rw [CompositeCycle.orbitNegRealCount_def, CompositeCycle.orbitCycleSign_def]))
  have hF_nz (q : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) :
      @Multiset.countP ℂ (fun z ↦ z.im = 0 ∧ z ≠ 0) (Classical.decPred _) (F q) =
        Γ.orbitRealCount q := by
    rw [countP_im_zero_ne_zero_eq,
      countP_orbitFactor_posReal (Γ.orbitLen_pos q) (Γ.orbitEntryProdSign_ne_zero q) (hr q),
      countP_orbitFactor_negReal (Γ.orbitLen_pos q) (Γ.orbitEntryProdSign_ne_zero q) (hr q),
      CompositeCycle.orbitRealCount_def, CompositeCycle.orbitPosRealCount_def,
      CompositeCycle.orbitNegRealCount_def, CompositeCycle.orbitCycleSign_def]
  have hB_nz :
      @Multiset.countP ℂ (fun z ↦ z.im = 0 ∧ z ≠ 0 ∧ Multiset.count z (complexRoots B) = 1)
          (Classical.decPred _) (complexRoots B) =
        @Multiset.countP ℂ (fun z ↦ z.im = 0 ∧ z ≠ 0 ∧ Multiset.count z (complexRoots A₀) = 1)
            (Classical.decPred _) (complexRoots A₀) + Γ.realCount := by
    rw [hsplit_simple (fun z ↦ z.im = 0) (fun z ↦ z ≠ 0) fun _ _ h ↦ h,
      CompositeCycle.realCount_eq_sum]
    exact congrArg _ (Finset.sum_congr rfl fun q _ ↦ hF_nz q)
  have hB_nonreal : nonrealEigCount B = nonrealEigCount A₀ + Γ.nonrealCount := by
    have hF_nonreal (q : Quotient (Equiv.Perm.SameCycle.setoid Γ.perm)) :
        @Multiset.countP ℂ (fun z ↦ z.im ≠ 0) (Classical.decPred _) (F q) =
          Γ.orbitNonrealCount q := by
      have hcardF : (F q).card = Γ.orbitLen q := by
        rw [(IsAlgClosed.splits _).natDegree_eq_card_roots.symm,
          Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
          Polynomial.natDegree_X_pow_sub_C]
      have h0F : (0 : ℂ) ∉ F q := fun h0 ↦ by
        have hn := norm_eq_of_mem_roots_orbitFactor (Γ.orbitLen_pos q)
          (Γ.orbitEntryProdSign_ne_zero q) (hr q) h0
        simp at hn; exact (hr q).ne' hn.symm
      have hrealF : @Multiset.countP ℂ (fun z ↦ z.im = 0) (Classical.decPred _) (F q) =
          Γ.orbitRealCount q :=
        (countP_eq_of_iff_mem _ (Classical.decPred (fun z : ℂ ↦ z.im = 0 ∧ z ≠ 0)) (F q)
          fun z hz ↦ ⟨fun hi ↦ ⟨hi, fun h0 ↦ h0F (h0 ▸ hz)⟩, fun h ↦ h.1⟩).trans (hF_nz q)
      have hsplitF := card_eq_countP_im_zero_add_ne (F q)
      have haddF := Γ.orbitRealCount_add_orbitNonrealCount q
      omega
    have hB_nr : nonrealEigCount B =
        @Multiset.countP ℂ (fun z ↦ z.im ≠ 0) (Classical.decPred _)
          (complexRoots A₀ + Multiset.replicate (Fintype.card ι - β.card - Γ.length) 0 +
            ∑ q ∈ Γ.orbitFinset, F q) := by
      rw [nonrealEigCount_def]
      exact congrArg (@Multiset.countP ℂ (fun z ↦ z.im ≠ 0) (Classical.decPred _)) hroots
    have h0nr : ¬ ((0 : ℂ).im ≠ 0) := by simp
    rw [hB_nr, Multiset.countP_add, Multiset.countP_add, countP_replicate, ite_eq_right h0nr,
      add_zero, countP_multiset_sum, ← nonrealEigCount_def,
      CompositeCycle.nonrealCount_eq_sum]
    exact congrArg _ (Finset.sum_congr rfl fun q _ ↦ hF_nonreal q)
  obtain ⟨δ, hδ, hsep, hre, him⟩ := exists_pos_radius_separating_complexRoots B
  obtain ⟨U, hU, hball⟩ := exists_nhds_countP_complexRoots_mem_ball B hδ hsep
  have hcont : ContinuousAt (fun ε ↦ blockPerturbMatrix P β A₀ Γ r ε) 0 :=
    (continuous_blockPerturbMatrix P β A₀ Γ r).continuousAt
  obtain ⟨ε₀, hε₀, hε_mem⟩ := Metric.mem_nhds_iff.mp (hcont.preimage_mem_nhds hU)
  refine ⟨ε₀, hε₀, fun ε hε_pos hε_lt ↦ ?_⟩
  have hmemU : blockPerturbMatrix P β A₀ Γ r ε ∈ U := hε_mem (by
    simpa [Real.dist_eq, abs_of_pos hε_pos] using hε_lt)
  have hMball := (hball _ hmemU).1
  obtain ⟨hpos_le, hneg_le, hnz_le, hnonreal_le⟩ :=
    countP_simpleReal_and_nonreal_ge_of_nhds B (blockPerturbMatrix P β A₀ Γ r ε)
      hsep hre him hMball
  exact ⟨mem_qualitativeClass_blockPerturbMatrix hA₀ hr hε_pos,
    hB_pos ▸ hpos_le, hB_neg ▸ hneg_le, hB_nz ▸ hnz_le,
    le_realEigCount_of_simpleReal_le (hB_nz ▸ hnz_le), hB_nonreal ▸ hnonreal_le⟩

/-- Convenience wrapper for `exists_blockPerturbMatrix_counts` using
`defaultCycleScales Γ (∑ z ∈ (complexRoots A₀).toFinset, ‖z‖)`. -/
theorem exists_mem_qualitativeClass_block_embedding [Fintype ι] [DecidableEq ι]
    {P : SignPattern ι} {β : Finset ι} (A₀ : Matrix β β ℝ)
    (hA₀ : A₀ ∈ SignPattern.qualitativeClass (P.submatrix (Subtype.val : β → ι) Subtype.val))
    {Γ : CompositeCycle P} (hdisj : Disjoint Γ.support β) :
    ∃ B ∈ P.qualitativeClass,
      @Multiset.countP ℂ (fun z ↦ z.im = 0 ∧ 0 < z.re ∧ Multiset.count z (complexRoots A₀) = 1)
          (Classical.decPred _) (complexRoots A₀) + Γ.posRealCount ≤
        @Multiset.countP ℂ
          (fun z ↦ z.im = 0 ∧ 0 < z.re ∧ Multiset.count z (complexRoots B) = 1)
          (Classical.decPred _) (complexRoots B) ∧
      @Multiset.countP ℂ (fun z ↦ z.im = 0 ∧ z.re < 0 ∧ Multiset.count z (complexRoots A₀) = 1)
          (Classical.decPred _) (complexRoots A₀) + Γ.negRealCount ≤
        @Multiset.countP ℂ
          (fun z ↦ z.im = 0 ∧ z.re < 0 ∧ Multiset.count z (complexRoots B) = 1)
          (Classical.decPred _) (complexRoots B) ∧
      @Multiset.countP ℂ (fun z ↦ z.im = 0 ∧ z ≠ 0 ∧ Multiset.count z (complexRoots A₀) = 1)
          (Classical.decPred _) (complexRoots A₀) + Γ.realCount ≤
        @Multiset.countP ℂ
          (fun z ↦ z.im = 0 ∧ z ≠ 0 ∧ Multiset.count z (complexRoots B) = 1)
          (Classical.decPred _) (complexRoots B) ∧
      @Multiset.countP ℂ (fun z ↦ z.im = 0 ∧ z ≠ 0 ∧ Multiset.count z (complexRoots A₀) = 1)
          (Classical.decPred _) (complexRoots A₀) + Γ.realCount ≤ realEigCount B ∧
      nonrealEigCount A₀ + Γ.nonrealCount ≤ nonrealEigCount B := by
  classical
  let M : ℝ := ∑ z ∈ (complexRoots A₀).toFinset, ‖z‖
  have hlarge : ∀ q, ∀ z ∈ complexRoots A₀, ‖z‖ < defaultCycleScales Γ M q := fun q z hz ↦ by
    have hle : ‖z‖ ≤ M :=
      Finset.single_le_sum (fun w _ ↦ norm_nonneg w) (Multiset.mem_toFinset.mpr hz)
    exact lt_of_le_of_lt hle (defaultCycleScales_gt Γ M q).1
  obtain ⟨ε₀, hε₀, h⟩ := exists_blockPerturbMatrix_counts A₀ hA₀ hdisj
    (fun q ↦ (defaultCycleScales_gt Γ M q).2) (defaultCycleScales_injective Γ M) hlarge
  exact ⟨blockPerturbMatrix P β A₀ Γ (defaultCycleScales Γ M) (ε₀ / 2),
    h (ε₀ / 2) (half_pos hε₀) (half_lt_self hε₀)⟩

end CycleRootsAndPerturbations

/-! ### Two-cycle matching obstructions to spectral consistency -/

section MatchingObstructions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Corollary (`cor:la-sp-pert-matching-obstructions`(1))**: If `P` has two maximum-length
composite cycles decomposing into `2`-cycles with different numbers of negative `2`-cycles, then
`P` is not consistent. -/
theorem not_isConsistent_of_twoCycleCover_ne_negTwoCycleCount {P : SignPattern ι}
    {Γ₁ Γ₂ : CompositeCycle P} (h1max : Γ₁.length = P.maxCompositeCycleLength)
    (h2max : Γ₂.length = P.maxCompositeCycleLength)
    (hc1 : Γ₁.IsTwoCycleCover) (hc2 : Γ₂.IsTwoCycleCover)
    (hne : Γ₁.negTwoCycleCount ≠ Γ₂.negTwoCycleCount) : ¬ P.IsConsistent := by
  intro h
  rw [SignPattern.isConsistent_iff] at h
  obtain ⟨k, hk⟩ := h
  rw [SignPattern.isKConsistent_iff] at hk
  obtain ⟨ε₁, hε₁, h1⟩ := exists_cyclePerturbMatrix_counts_of_maxCompositeCycleLength Γ₁ h1max
    (fun q ↦ (defaultCycleScales_gt Γ₁ 0 q).2) (defaultCycleScales_injective Γ₁ 0)
  obtain ⟨ε₂, hε₂, h2⟩ := exists_cyclePerturbMatrix_counts_of_maxCompositeCycleLength Γ₂ h2max
    (fun q ↦ (defaultCycleScales_gt Γ₂ 0 q).2) (defaultCycleScales_injective Γ₂ 0)
  obtain ⟨hmem1, hr1, _⟩ := h1 (ε₁ / 2) (half_pos hε₁) (half_lt_self hε₁)
  obtain ⟨hmem2, hr2, _⟩ := h2 (ε₂ / 2) (half_pos hε₂) (half_lt_self hε₂)
  have hk1 := hk _ hmem1
  have hk2 := hk _ hmem2
  rw [hr1, CompositeCycle.realCount_of_isTwoCycleCover hc1, h1max] at hk1
  rw [hr2, CompositeCycle.realCount_of_isTwoCycleCover hc2, h2max] at hk2
  omega

/-- **Corollary (`cor:la-sp-pert-matching-obstructions`(2))**: If `P` contains a negative `2`-cycle
cover `Γ₁` and a positive `2`-cycle cover `Γ₂` satisfying
`P.maxCompositeCycleLength + 2 ≤ Γ₁.length + Γ₂.length`, then `P` is not consistent. -/
theorem not_isConsistent_of_twoCycleCover_add_length_ge {P : SignPattern ι}
    {Γ₁ Γ₂ : CompositeCycle P}
    (h1neg : ∀ q, Γ₁.orbitLen q = 2 ∧ Γ₁.orbitCycleSign q = -1)
    (h2pos : ∀ q, Γ₂.orbitLen q = 2 ∧ Γ₂.orbitCycleSign q = 1)
    (hlen : P.maxCompositeCycleLength + 2 ≤ Γ₁.length + Γ₂.length) :
    ¬ P.IsConsistent := by
  obtain ⟨B₁, hB₁, _, _, hnz1, _, _⟩ := exists_mem_qualitativeClass_counts Γ₁
  obtain ⟨B₂, hB₂, _, _, _, _, hnr2⟩ := exists_mem_qualitativeClass_counts Γ₂
  have hnz1' : Γ₁.realCount ≤ @Multiset.countP ℂ (fun z ↦ z.im = 0 ∧ z ≠ 0)
      (Classical.decPred _) (complexRoots B₁) :=
    hnz1.trans (countP_le_of_imp_mem _ _ _ fun _ _ hw ↦ ⟨hw.1, hw.2.1⟩)
  have hzero1 := sub_maxCompositeCycleLength_le_zero_rootMultiplicity hB₁
  have hrm1 := realEigCount_eq_countP_nonzero_add_rootMultiplicity_zero B₁
  have hr1 : Γ₁.length + (Fintype.card ι - P.maxCompositeCycleLength) ≤ P.maxRealEig := by
    rw [← CompositeCycle.realCount_of_isTwoCycleCover_neg h1neg]
    exact le_trans (Nat.add_le_add hnz1' hzero1) (hrm1 ▸ P.realEigCount_le_maxRealEig hB₁)
  have hnr2' : Γ₂.length ≤ P.maxNonrealEig := by
    rw [← CompositeCycle.nonrealCount_of_isTwoCycleCover_pos h2pos]
    exact hnr2.trans (P.nonrealEigCount_le_maxNonrealEig hB₂)
  have hm := P.maxCompositeCycleLength_le_card
  exact not_isConsistent_of_card_lt_add (by omega)

end MatchingObstructions

/-! ### Principal minor sign and determinant lemmas -/

section PrincipalMinorSigns

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Given a composite cycle `Γ₀` of length `k` in `P`, there exists `B ∈ P.qualitativeClass`
whose order-`k` principal minor sum has strict sign `Γ₀.cycleSign`. -/
theorem exists_mem_qualitativeClass_sign_principalMinorSum_eq {P : SignPattern ι} {k : ℕ}
    (Γ₀ : CompositeCycle P) (hΓ₀ : Γ₀.length = k) :
    ∃ B ∈ P.qualitativeClass, SignType.sign (B.principalMinorSum k) = Γ₀.cycleSign := by
  by_cases hk0 : k = 0
  · subst hk0
    obtain ⟨B, hB⟩ := P.qualitativeClass_nonempty
    have hΓ_eq : Γ₀ = CompositeCycle.empty P := CompositeCycle.length_eq_zero_iff.mp hΓ₀
    refine ⟨B, hB, ?_⟩
    rw [B.principalMinorSum_zero, hΓ_eq, CompositeCycle.cycleSign_empty, sign_one]
  · have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
    let t : ℝ := (Fintype.card (CompositeCycle P) + 2 : ℝ)
    have ht_pos : 0 < t := by positivity
    have ht_one : 1 ≤ t := by simp [t]; linarith
    let B : Matrix ι ι ℝ := Matrix.of fun u v ↦
      if hu : u ∈ Γ₀.support then
        if v = (Γ₀.perm ⟨u, hu⟩).1 then t * (P u v : ℝ) else (P u v : ℝ)
      else (P u v : ℝ)
    have hB : B ∈ P.qualitativeClass := fun u v ↦ by
      dsimp [B]; split_ifs
      · rw [sign_mul, sign_pos ht_pos, one_mul]; cases P u v <;> simp
      all_goals cases P u v <;> simp
    refine ⟨B, hB, ?_⟩
    have hterm₀ :
        (Γ₀.cycleSign : ℝ) * ∏ v : Γ₀.support, |B v.1 (Γ₀.perm v).1| =
          (Γ₀.cycleSign : ℝ) * t ^ k := by
      congr 1
      have hfac (v : Γ₀.support) : |B v.1 (Γ₀.perm v).1| = t := by
        dsimp [B]
        rw [dite_eq_left v.2, ite_eq_left rfl, abs_mul, abs_of_pos ht_pos,
          abs_signType_ne_zero (Γ₀.nonzero v), mul_one]
      simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
        ← CompositeCycle.length_def, hΓ₀]
    let S := (Finset.univ : Finset (CompositeCycle P)).filter fun Γ ↦ Γ.length = k
    have hmem₀ : Γ₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΓ₀⟩
    have hsum : B.principalMinorSum k = (Γ₀.cycleSign : ℝ) * t ^ k +
        ∑ Γ ∈ S.erase Γ₀, (Γ.cycleSign : ℝ) * ∏ v : Γ.support, |B v.1 (Γ.perm v).1| := by
      rw [principalMinorSum_eq_sum_compositeCycle hB k]
      change ∑ Γ ∈ S, _ = _
      rw [← Finset.add_sum_erase S _ hmem₀, hterm₀]
    have hbound :
        abs (∑ Γ ∈ S.erase Γ₀, (Γ.cycleSign : ℝ) * ∏ v : Γ.support, |B v.1 (Γ.perm v).1|) <
          t ^ k := by
      by_cases hS : (S.erase Γ₀).Nonempty
      · have hterm_bound : ∀ Γ ∈ S.erase Γ₀,
            abs ((Γ.cycleSign : ℝ) * ∏ v : Γ.support, |B v.1 (Γ.perm v).1|) ≤ t ^ (k - 1) := by
          intro Γ hΓ
          have hΓ_ne : Γ ≠ Γ₀ := (Finset.mem_erase.mp hΓ).1
          have hΓ_len : Γ.length = k := (Finset.mem_filter.mp (Finset.mem_erase.mp hΓ).2).2
          have hdiff : ∃ v₀ : Γ.support,
              ¬ ∃ h : v₀.1 ∈ Γ₀.support, (Γ.perm v₀).1 = (Γ₀.perm ⟨v₀.1, h⟩).1 := by
            by_cases hsupp : Γ.support = Γ₀.support
            · by_contra hsame; push Not at hsame
              exact hΓ_ne (CompositeCycle.ext_val hsupp fun u hu ↦ (hsame ⟨u, hu⟩).choose_spec)
            · have hex : ∃ v₀ ∈ Γ.support, v₀ ∉ Γ₀.support := by
                by_contra hsub; push Not at hsub
                exact hsupp (Finset.eq_of_subset_of_card_le hsub
                  (by rw [← CompositeCycle.length_def, ← CompositeCycle.length_def, hΓ₀, hΓ_len]))
              obtain ⟨v₀, hv₀, hv₀_not⟩ := hex
              exact ⟨⟨v₀, hv₀⟩, fun ⟨h, _⟩ ↦ hv₀_not h⟩
          obtain ⟨v₀, hv₀⟩ := hdiff
          rw [abs_mul, abs_signType_ne_zero Γ.cycleSign_ne_zero, one_mul,
            abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀)]
          have hv₀_val : |B v₀.1 (Γ.perm v₀).1| = 1 := by
            dsimp [B]
            by_cases hmem : v₀.1 ∈ Γ₀.support
            · have hne : (Γ.perm v₀).1 ≠ (Γ₀.perm ⟨v₀.1, hmem⟩).1 := fun heq ↦ hv₀ ⟨hmem, heq⟩
              rw [dite_eq_left hmem, ite_eq_right hne, abs_signType_ne_zero (Γ.nonzero v₀)]
            · rw [dite_eq_right hmem, abs_signType_ne_zero (Γ.nonzero v₀)]
          rw [hv₀_val, one_mul]
          have hle_t : ∀ v : Γ.support, |B v.1 (Γ.perm v).1| ≤ t := fun v ↦ by
            dsimp [B]; split_ifs
            · rw [abs_mul, abs_of_pos ht_pos, abs_signType_ne_zero (Γ.nonzero v), mul_one]
            all_goals (rw [abs_signType_ne_zero (Γ.nonzero v)]; exact ht_one)
          calc ∏ v ∈ Finset.univ.erase v₀, |B v.1 (Γ.perm v).1|
              ≤ ∏ _ ∈ Finset.univ.erase v₀, t :=
                Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun v _ ↦ hle_t v)
            _ = t ^ (k - 1) := by
                rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ v₀),
                  Finset.card_univ, Fintype.card_coe, ← CompositeCycle.length_def, hΓ_len]
        have hcard : ((S.erase Γ₀).card : ℝ) ≤ Fintype.card (CompositeCycle P) := by
          exact_mod_cast Finset.card_le_univ (S.erase Γ₀)
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hk_pos
        calc abs (∑ Γ ∈ S.erase Γ₀, (Γ.cycleSign : ℝ) * ∏ v : Γ.support, |B v.1 (Γ.perm v).1|)
            ≤ ∑ Γ ∈ S.erase Γ₀,
                abs ((Γ.cycleSign : ℝ) * ∏ v : Γ.support, |B v.1 (Γ.perm v).1|) :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ ∈ S.erase Γ₀, t ^ (k - 1) := Finset.sum_le_sum hterm_bound
          _ = ((S.erase Γ₀).card : ℝ) * t ^ (k - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ < t * t ^ (k - 1) := mul_lt_mul_of_pos_right (by linarith) (pow_pos ht_pos _)
          _ = t ^ k := by rw [hm, Nat.add_sub_cancel, pow_succ']
      · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty, abs_zero]
        exact pow_pos ht_pos k
    rcases abs_lt.mp hbound with ⟨hlo, hhi⟩
    rcases Γ₀.cycleSign_eq_one_or_neg_one with hsign | hsign
    · rw [hsign]; refine sign_pos ?_; rw [hsum, hsign, SignType.coe_one, one_mul]; linarith
    · rw [hsign]; refine sign_neg ?_; rw [hsum, hsign, SignType.coe_neg_one, neg_one_mul]; linarith

/-- If all composite cycles of length `k` in `P` share the same cycle sign `Γ₀.cycleSign`, then
every matrix `B ∈ P.qualitativeClass` has `SignType.sign (B.principalMinorSum k) = Γ₀.cycleSign`.
-/
theorem sign_principalMinorSum_eq_of_forall_cycleSign_eq {P : SignPattern ι} {k : ℕ}
    {Γ₀ : CompositeCycle P} (hΓ₀ : Γ₀.length = k)
    (hsame : ∀ Γ : CompositeCycle P, Γ.length = k → Γ.cycleSign = Γ₀.cycleSign)
    {B : Matrix ι ι ℝ} (hB : B ∈ P.qualitativeClass) :
    SignType.sign (B.principalMinorSum k) = Γ₀.cycleSign := by
  rw [principalMinorSum_eq_sum_compositeCycle hB k]
  let S := (Finset.univ : Finset (CompositeCycle P)).filter fun Γ ↦ Γ.length = k
  have hSne : S.Nonempty := ⟨Γ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΓ₀⟩⟩
  refine sign_sum hSne Γ₀.cycleSign fun Γ hΓ ↦ ?_
  rw [sign_mul, sign_pos (Γ.prod_abs_pos_of_mem_qualitativeClass hB), mul_one,
    hsame Γ (Finset.mem_filter.mp hΓ).2]
  cases Γ₀.cycleSign <;> simp

/-- If `P` admits two composite cycles of length `k` with opposite signs `1` and `-1`, then some
`B ∈ P.qualitativeClass` satisfies `B.principalMinorSum k = 0`. -/
theorem exists_mem_qualitativeClass_principalMinorSum_eq_zero {P : SignPattern ι} {k : ℕ}
    {Γ₁ Γ₂ : CompositeCycle P} (h₁ : Γ₁.length = k) (h₂ : Γ₂.length = k)
    (hs₁ : Γ₁.cycleSign = 1) (hs₂ : Γ₂.cycleSign = -1) :
    ∃ B ∈ P.qualitativeClass, B.principalMinorSum k = 0 := by
  obtain ⟨B₁, hB₁, hd₁⟩ := exists_mem_qualitativeClass_sign_principalMinorSum_eq Γ₁ h₁
  obtain ⟨B₂, hB₂, hd₂⟩ := exists_mem_qualitativeClass_sign_principalMinorSum_eq Γ₂ h₂
  let f : ℝ → ℝ := fun t ↦ ((1 - t) • B₁ + t • B₂).principalMinorSum k
  have hcont : Continuous f := by
    have hcurve : Continuous (fun t : ℝ ↦ (1 - t) • B₁ + t • B₂) :=
      (Continuous.smul (continuous_const.sub continuous_id) continuous_const).add
        (Continuous.smul continuous_id continuous_const)
    simp only [f, Matrix.principalMinorSum_def, Matrix.principalMinor_def]
    refine continuous_finsetSum _ fun x _ ↦
      Continuous.matrix_det (continuous_matrix fun i j ↦
        (continuous_apply_apply (i : ι) (j : ι)).comp hcurve)
  have hf0 : 0 < f 0 := by
    dsimp [f]; simp only [sub_zero, one_smul, zero_smul, add_zero]
    exact sign_eq_one_iff.mp (hd₁.trans hs₁)
  have hf1 : f 1 < 0 := by
    dsimp [f]; simp only [sub_self, zero_smul, one_smul, zero_add]
    exact sign_eq_neg_one_iff.mp (hd₂.trans hs₂)
  obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc' zero_le_one hcont.continuousOn ⟨hf1.le, hf0.le⟩
  exact ⟨(1 - t) • B₁ + t • B₂, P.convex_qualitativeClass hB₁ hB₂ (sub_nonneg.mpr ht.2) ht.1
    (sub_add_cancel 1 t), hzero⟩

end PrincipalMinorSigns

end SignPattern

section RealEigCountTwoSigns

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma charpoly_roots_eq_pair_of_two {A : Matrix ι ι ℝ} (h2 : realEigCount A = 2)
    {r₁ r₂ : ℝ} (hne : r₁ ≠ r₂) (hr₁ : A.charpoly.IsRoot r₁) (hr₂ : A.charpoly.IsRoot r₂) :
    A.charpoly.roots = {r₁, r₂} := by
  have hp : A.charpoly ≠ 0 := A.charpoly_monic.ne_zero
  have hm₁ : r₁ ∈ A.charpoly.roots := (Polynomial.mem_roots hp).mpr hr₁
  have hm₂ : r₂ ∈ A.charpoly.roots := (Polynomial.mem_roots hp).mpr hr₂
  have hcard : A.charpoly.roots.card = 2 := by rw [← realEigCount_eq_card_roots, h2]
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hm₁
  have hscard : s.card = 1 := by
    have := congrArg Multiset.card hs; rw [Multiset.card_cons, hcard] at this; omega
  obtain ⟨x, rfl⟩ := Multiset.card_eq_one.mp hscard
  rcases Multiset.mem_cons.mp (hs ▸ hm₂) with rfl | hx'
  · exact (hne rfl).elim
  · obtain rfl := Multiset.mem_singleton.mp hx'; exact hs

/-- If a nonsingular real square matrix `A` has exactly `2` real eigenvalues `r₁ ≠ r₂`, then
`SignType.sign A.det = SignType.sign r₁ * SignType.sign r₂`. -/
theorem sign_det_eq_mul_of_realEigCount_eq_two (A : Matrix ι ι ℝ) (hdet : A.det ≠ 0)
    (h2 : realEigCount A = 2) {r₁ r₂ : ℝ} (hne : r₁ ≠ r₂)
    (hr₁ : A.charpoly.IsRoot r₁) (hr₂ : A.charpoly.IsRoot r₂) :
    SignType.sign A.det = SignType.sign r₁ * SignType.sign r₂ := by
  have hroots := charpoly_roots_eq_pair_of_two h2 hne hr₁ hr₂
  have haeval : Polynomial.aeval A (Polynomial.X : ℝ[X]) = A := by simp
  have hsig := A.sign_det_aeval (Polynomial.X : ℝ[X]) (by rwa [haeval])
  rw [haeval, hroots] at hsig
  simpa using hsig

/-- If a singular real square matrix `A` has `realEigCount = 2` and a nonzero real eigenvalue
`r ≠ 0`, then `SignType.sign (A.principalMinorSum (Fintype.card ι - 1)) = SignType.sign r`. -/
theorem sign_principalMinorSum_pred_eq_of_realEigCount_eq_two (A : Matrix ι ι ℝ)
    (hdet : A.det = 0) (h2 : realEigCount A = 2) {r : ℝ} (hr0 : r ≠ 0)
    (hr : A.charpoly.IsRoot r) :
    SignType.sign (A.principalMinorSum (Fintype.card ι - 1)) = SignType.sign r := by
  have hr0_root : A.charpoly.IsRoot 0 := by
    rw [Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero]
    have hc := A.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum (le_refl (Fintype.card ι))
    rw [Nat.sub_self, Matrix.principalMinorSum_card, hdet, mul_zero] at hc
    exact hc
  have hroots := charpoly_roots_eq_pair_of_two h2 hr0.symm hr0_root hr
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hr0_root
  rw [Polynomial.C_0, sub_zero] at hq
  have hq_ne : q ≠ 0 := by
    rintro rfl; rw [mul_zero] at hq; exact A.charpoly_monic.ne_zero hq
  have hq_monic : q.Monic := Polynomial.monic_X.of_mul_monic_left (hq ▸ A.charpoly_monic)
  have hq_deg : q.natDegree = Fintype.card ι - 1 := by
    have h := A.charpoly_natDegree_eq_dim
    rw [hq, Polynomial.natDegree_X_mul hq_ne] at h; omega
  have hq_roots : q.roots = {r} := by
    have hmul := Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero hq_ne)
    rw [← hq, hroots, Polynomial.roots_X] at hmul
    have hadd : ({0} : Multiset ℝ) + {r} = {0} + q.roots := by
      rw [Multiset.singleton_add, Multiset.singleton_add]; exact hmul
    exact (add_left_cancel hadd).symm
  have hpm : A.principalMinorSum (Fintype.card ι - 1) =
      (-1 : ℝ) ^ (Fintype.card ι - 1) * q.coeff 0 := by
    have hc := A.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum
      (Nat.sub_le (Fintype.card ι) 1)
    have hpos_card : 1 ≤ Fintype.card ι := by have := realEigCount_add_nonrealEigCount A; omega
    have hsub : Fintype.card ι - (Fintype.card ι - 1) = 1 := by omega
    rw [hsub, hq, Polynomial.coeff_X_mul] at hc
    calc A.principalMinorSum (Fintype.card ι - 1)
        = (-1 : ℝ) ^ (Fintype.card ι - 1) *
            ((-1 : ℝ) ^ (Fintype.card ι - 1) * A.principalMinorSum (Fintype.card ι - 1)) := by
          rw [← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
      _ = (-1 : ℝ) ^ (Fintype.card ι - 1) * q.coeff 0 := by rw [← hc]
  have hcoeff0C : ((q.coeff 0 : ℝ) : ℂ) =
      (-1 : ℂ) ^ (Fintype.card ι - 1) * (q.aroots ℂ).prod := by
    have h0 := (IsAlgClosed.splits (q.map (algebraMap ℝ ℂ))).coeff_zero_eq_prod_roots_of_monic
      (hq_monic.map (algebraMap ℝ ℂ))
    rwa [Polynomial.coeff_map, Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
      hq_deg, ← Polynomial.aroots_def] at h0
  obtain ⟨c, hc_nonneg, hc_prod⟩ := Polynomial.exists_prod_aroots_eq_mul_prod_roots q Polynomial.X
  have hprod_aroot : (q.aroots ℂ).prod = ((c * r : ℝ) : ℂ) := by
    have hs : (q.aroots ℂ |>.map fun z ↦ Polynomial.aeval z (Polynomial.X : ℝ[X])).prod =
        (q.aroots ℂ).prod := by simp
    rw [← hs, hc_prod, hq_roots]; simp
  have hpm_eq : A.principalMinorSum (Fintype.card ι - 1) = c * r := by
    apply Complex.ofReal_injective
    rw [hpm, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
      hcoeff0C, hprod_aroot, ← mul_assoc, ← mul_pow]; simp
  have hc_pos : 0 < c := by
    refine hc_nonneg.lt_of_ne' fun hc0 ↦ ?_
    have hq0 : q.coeff 0 = 0 := by
      have hp0 : A.principalMinorSum (Fintype.card ι - 1) = 0 := by rw [hpm_eq, hc0, zero_mul]
      rw [hp0] at hpm
      exact (mul_eq_zero.mp hpm.symm).resolve_left (pow_ne_zero _ (by norm_num))
    have h0r : (0 : ℝ) ∈ q.roots :=
      (Polynomial.mem_roots hq_ne).mpr
        (by rw [Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero, hq0])
    rw [hq_roots, Multiset.mem_singleton] at h0r
    exact hr0 h0r.symm
  rw [hpm_eq, sign_mul, sign_pos hc_pos, one_mul]

end RealEigCountTwoSigns

end PaperLib.Matrix
