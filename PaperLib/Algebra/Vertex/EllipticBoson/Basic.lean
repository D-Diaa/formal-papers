module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.PNat.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Algebra.MonoidAlgebra.Twisted.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Tactic.Ring

/-!
# Multi-Species Bosonic Fock Space, Normal-Ordered Exponentials, and Twisted Lattice Algebras

This module constructs the multi-species polynomial and completed bosonic Fock spaces over
commutative semirings, commutative `ℚ`-algebras `[CommRing 𝕜] [Algebra ℚ 𝕜]`, and fields
`[Field 𝕜] [Algebra ℚ 𝕜]`, canonical creation and annihilation operators satisfying the Heisenberg
canonical commutation relations, homogeneous weighted degree grading with finite-dimensional weight
spaces, algebraic divided-power Baker--Campbell--Hausdorff identities, formal creation,
annihilation, and normal-ordered bosonic exponentials with explicit matrix entries, and
Frenkel--Kac twisted lattice group algebras built on `TauCeti.twistedMonoidAlgebra`, proved
unconditionally under standard Lean axioms.

## Main declarations

- `PaperLib.EllipticBoson.subMultiIndices`, `PaperLib.EllipticBoson.sum_subMultiIndices_prod`.
- `PaperLib.EllipticBoson.MultiFock`, `PaperLib.EllipticBoson.CompletedFock`,
  `PaperLib.EllipticBoson.vacuum`, `PaperLib.EllipticBoson.toCompleted`,
  `PaperLib.EllipticBoson.createOp`, `PaperLib.EllipticBoson.annihilOp`,
  `PaperLib.EllipticBoson.createOp_commutator`, `PaperLib.EllipticBoson.annihilOp_commutator`,
  `PaperLib.EllipticBoson.annihilOp_createOp_commutator`.
- `PaperLib.EllipticBoson.fockDeg`, `PaperLib.EllipticBoson.degOp`,
  `PaperLib.EllipticBoson.degOp_createOp_commutator`,
  `PaperLib.EllipticBoson.degOp_annihilOp_commutator`, `PaperLib.EllipticBoson.multiFockDeg`,
  `PaperLib.EllipticBoson.multiFockDegRepr`, `PaperLib.EllipticBoson.multiFockDegBasis`,
  `PaperLib.EllipticBoson.finiteDimensional_multiFockDeg`.
- `PaperLib.EllipticBoson.createSum`, `PaperLib.EllipticBoson.annihilSum`,
  `PaperLib.EllipticBoson.annihilSum_createSum_commutator`,
  `PaperLib.EllipticBoson.divPow_comm_of_commutator_eq_smul`,
  `PaperLib.EllipticBoson.divPow_annihilSum_mul_createSum`.
- `PaperLib.EllipticBoson.annihilCoeff`, `PaperLib.EllipticBoson.expAnnihil`,
  `PaperLib.EllipticBoson.expAnnihil_add`, `PaperLib.EllipticBoson.createCoeff`,
  `PaperLib.EllipticBoson.createCoeff_eq_prod_div`, `PaperLib.EllipticBoson.expCreate`,
  `PaperLib.EllipticBoson.expCreate_add`, `PaperLib.EllipticBoson.normalOrderedExp`,
  `PaperLib.EllipticBoson.normalOrderedExp_single_diag`,
  `PaperLib.EllipticBoson.normalOrderedExp_single_diag_div`,
  `PaperLib.EllipticBoson.normalOrderedExp_single_apply`,
  `PaperLib.EllipticBoson.normalOrderedExp_single_apply_div`.
- `PaperLib.EllipticBoson.IsLatticeCocycle`,
  `PaperLib.EllipticBoson.latticeCocycleToFactorSet`,
  `PaperLib.EllipticBoson.TwistedLatticeAlg`, `PaperLib.EllipticBoson.latticeGen`,
  `PaperLib.EllipticBoson.latticeGen_mul`, `PaperLib.EllipticBoson.commutatorFactor`,
  `PaperLib.EllipticBoson.latticeGen_braiding`, `PaperLib.EllipticBoson.signCocycle`.

## Implementation notes

In positive characteristic, factorial division `1 / (k! : 𝕜)` in a field `𝕜` is totalized to `0`
once `k ≥ char 𝕜`, which degenerates divided powers and breaks the creation exponential group law.
Defining `PaperLib.EllipticBoson.createCoeff` using `algebraMap ℚ 𝕜 (((γ p).factorial : ℚ)⁻¹)`
avoids field division altogether: `expCreate`, `expCreate_add`, `normalOrderedExp`, and the
`algebraMap ℚ 𝕜` matrix-entry formulas hold over arbitrary commutative `ℚ`-algebras
`[CommRing 𝕜] [Algebra ℚ 𝕜]` by lifting the rational binomial-factorial identity along
`algebraMap ℚ 𝕜`. Over `[Field 𝕜] [CharZero 𝕜]` (including `𝕜 = ℚ` and `𝕜 = ℂ`), the `[Algebra ℚ 𝕜]`
hypothesis is synthesized automatically by `DivisionRing.toRatAlgebra`, and the quotient-form
lemmas `createCoeff_eq_prod_div`, `normalOrderedExp_single_diag_div`, and
`normalOrderedExp_single_apply_div` recover the standard `A p ^ (γ p) / (γ p)!` formulas.

## References

* V. G. Kac, *Vertex Algebras for Beginners*, 2nd ed., University Lecture Series 10, American
  Mathematical Society, 1998, Ch. 3--5, ISBN 978-0-8218-1396-6.
* E. Frenkel and D. Ben-Zvi, *Vertex Algebras and Algebraic Curves*, 2nd ed., Mathematical Surveys
  and Monographs 88, American Mathematical Society, 2004, Ch. 2 and 5, ISBN 978-0-8218-3674-3.
* I. Frenkel, J. Lepowsky, and A. Meurman, *Vertex Operator Algebras and the Monster*, Pure and
  Applied Mathematics 134, Academic Press, 1988.
* V. G. Kac, *Infinite Dimensional Lie Algebras*, Progress in Mathematics 44, Birkhäuser, 1983.
* S. Bloch and A. Okounkov, *The character of the infinite wedge representation*, Adv. Math. 149
  (2000), 1--60.

## Tags

vertex algebra, bosonic Fock space, normal ordering, divided powers, Baker-Campbell-Hausdorff,
twisted lattice algebra
-/

public section

namespace PaperLib.EllipticBoson

section MultiIndexHelpers

/-- The finite set of all finitely supported multi-indices `γ : κ →₀ ℕ` satisfying `γ ≤ α`. -/
noncomputable def subMultiIndices {κ : Type*} (α : κ →₀ ℕ) : Finset (κ →₀ ℕ) :=
  let _ := Classical.decEq κ
  (Fintype.piFinset fun p : α.support ↦ Finset.range (α p + 1)).image
    fun f ↦ ∑ p ∈ α.support.attach, Finsupp.single p.1 (f p)

/-- Definitional equality for `PaperLib.EllipticBoson.subMultiIndices`. -/
theorem subMultiIndices_def {κ : Type*} (α : κ →₀ ℕ) :
    subMultiIndices α =
      let _ := Classical.decEq κ
      (Fintype.piFinset fun p : α.support ↦ Finset.range (α p + 1)).image
        fun f ↦ ∑ p ∈ α.support.attach, Finsupp.single p.1 (f p) := by rfl

private theorem finsupp_sum_attach_apply {κ : Type*} [DecidableEq κ]
    (s : Finset κ) (f : s → ℕ) (q : κ) :
    (∑ p ∈ s.attach, Finsupp.single p.1 (f p)) q = if hq : q ∈ s then f ⟨q, hq⟩ else 0 := by
  rw [Finset.sum_apply']
  split_ifs with hq
  · rw [Finset.sum_eq_single ⟨q, hq⟩]
    · simp
    · intro p _ hp; exact Finsupp.single_eq_of_ne fun h ↦ hp (Subtype.ext h.symm)
    · intro h; exact absurd (Finset.mem_attach s ⟨q, hq⟩) h
  · exact Finset.sum_eq_zero fun p _ ↦ Finsupp.single_eq_of_ne fun h ↦ hq (h ▸ p.2)

/-- Membership in `PaperLib.EllipticBoson.subMultiIndices α` is equivalent to `γ ≤ α`. -/
@[simp, grind =] theorem mem_subMultiIndices_iff {κ : Type*} {α γ : κ →₀ ℕ} :
    γ ∈ subMultiIndices α ↔ γ ≤ α := by
  classical
  simp only [subMultiIndices_def, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨?_, fun hle ↦
    ⟨fun p ↦ γ p.1, fun p ↦ Nat.lt_succ_of_le (hle p.1), Finsupp.ext fun q ↦ ?_⟩⟩
  · rintro ⟨f, hf, rfl⟩ q
    rw [finsupp_sum_attach_apply]; split_ifs with hq
    · exact Nat.lt_succ_iff.mp (hf ⟨q, hq⟩)
    · exact Nat.zero_le _
  · rw [finsupp_sum_attach_apply]; split_ifs with hq
    · rfl
    · exact (Nat.le_zero.mp ((Finsupp.notMem_support_iff.mp hq) ▸ hle q)).symm

/-- `0` always belongs to `PaperLib.EllipticBoson.subMultiIndices α`. -/
theorem zero_mem_subMultiIndices {κ : Type*} (α : κ →₀ ℕ) :
    (0 : κ →₀ ℕ) ∈ subMultiIndices α :=
  mem_subMultiIndices_iff.mpr fun _ ↦ Nat.zero_le _

/-- `subMultiIndices 0` is the singleton `{0}`. -/
@[simp, grind =] theorem subMultiIndices_zero {κ : Type*} :
    subMultiIndices (0 : κ →₀ ℕ) = {0} := by ext γ; simp

private theorem sum_subMultiIndices_prod_on {κ R : Type*} [DecidableEq κ] [CommSemiring R]
    (α : κ →₀ ℕ) (S : Finset κ) (hS : α.support ⊆ S) (F : κ → ℕ → R) :
    (∑ γ ∈ subMultiIndices α, ∏ p ∈ S, F p (γ p)) =
      (∏ p ∈ S \ α.support, F p 0) *
        ∏ p ∈ α.support, ∑ j ∈ Finset.range (α p + 1), F p j := by
  have hinj : Function.Injective
      (fun g : α.support → ℕ ↦ ∑ p ∈ α.support.attach, Finsupp.single p.1 (g p)) := by
    intro g₁ g₂ h; ext p
    have h1 := DFunLike.congr_fun h p.1
    rw [finsupp_sum_attach_apply, finsupp_sum_attach_apply] at h1
    simpa [p.2] using h1
  have himg : subMultiIndices α =
      (Fintype.piFinset fun p : α.support ↦ Finset.range (α p + 1)).image
        fun f ↦ ∑ p ∈ α.support.attach, Finsupp.single p.1 (f p) := by
    ext γ; rw [mem_subMultiIndices_iff, Finset.mem_image]
    refine ⟨fun hle ↦ ⟨fun p ↦ γ p.1, Fintype.mem_piFinset.mpr fun p ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (hle p.1)), Finsupp.ext fun q ↦ ?_⟩, ?_⟩
    · rw [finsupp_sum_attach_apply]; split_ifs with hq
      · rfl
      · exact (Nat.le_zero.mp ((Finsupp.notMem_support_iff.mp hq) ▸ hle q)).symm
    · rintro ⟨f, hf, rfl⟩ q
      rw [finsupp_sum_attach_apply]; split_ifs with hq
      · exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hf ⟨q, hq⟩))
      · exact Nat.zero_le _
  rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
  have hcongr : ∀ g ∈ Fintype.piFinset (fun p : α.support ↦ Finset.range (α p + 1)),
      (∏ p ∈ S, F p ((∑ q ∈ α.support.attach, Finsupp.single q.1 (g q)) p)) =
      (∏ p ∈ S \ α.support, F p 0) * ∏ p : α.support, F p.1 (g p) := fun g _ ↦ by
    rw [← Finset.prod_sdiff hS]; congr 1
    · refine Finset.prod_congr rfl fun p hp ↦ ?_
      rw [finsupp_sum_attach_apply]
      have hnot : p ∉ α.support := (Finset.mem_sdiff.mp hp).2
      simp [hnot]
    · rw [← Finset.prod_attach α.support]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [finsupp_sum_attach_apply]; simp [p.2]
  rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, ← Finset.prod_univ_sum,
    ← Finset.prod_attach α.support]; rfl

/-- Factorization of a sum over all sub-multi-indices `γ ≤ α` of a coordinatewise product. -/
theorem sum_subMultiIndices_prod {κ R : Type*} [CommSemiring R] (α : κ →₀ ℕ)
    (F : κ → ℕ → R) (hF0 : ∀ p, F p 0 = 1) :
    (∑ γ ∈ subMultiIndices α, ∏ p ∈ γ.support, F p (γ p)) =
      ∏ p ∈ α.support, ∑ j ∈ Finset.range (α p + 1), F p j := by
  classical
  have hcongr : ∀ γ ∈ subMultiIndices α,
      (∏ p ∈ γ.support, F p (γ p)) = ∏ p ∈ α.support, F p (γ p) := fun γ hγ ↦
    Finset.prod_subset (Finsupp.support_mono (mem_subMultiIndices_iff.mp hγ))
      fun p _ hp ↦ by rw [Finsupp.notMem_support_iff.mp hp, hF0]
  rw [Finset.sum_congr rfl hcongr, sum_subMultiIndices_prod_on α α.support subset_rfl F,
    Finset.sdiff_self, Finset.prod_empty, one_mul]

end MultiIndexHelpers

section BosonicFockSpace

/-- The polynomial multi-species bosonic Fock space over species `ι` and scalar ring `𝕜`. -/
abbrev MultiFock (ι : Type*) (𝕜 : Type*) [Zero 𝕜] : Type _ := (ι × ℕ+ →₀ ℕ) →₀ 𝕜

/-- The formally completed multi-species bosonic Fock space `(ι × ℕ+ →₀ ℕ) → 𝕜`. -/
abbrev CompletedFock (ι : Type*) (𝕜 : Type*) : Type _ := (ι × ℕ+ →₀ ℕ) → 𝕜

/-- The Fock vacuum vector `|0⟩`, supported at the zero occupation multi-index with value `1`. -/
@[expose] noncomputable def vacuum (ι : Type*) (𝕜 : Type*) [Semiring 𝕜] : MultiFock ι 𝕜 :=
  Finsupp.single 0 1

/-- Definitional equality for `PaperLib.EllipticBoson.vacuum`. -/
theorem vacuum_def (ι : Type*) (𝕜 : Type*) [Semiring 𝕜] : vacuum ι 𝕜 = Finsupp.single 0 1 := rfl

/-- Evaluation of the Fock vacuum vector at the zero multi-index. -/
@[simp, grind =] theorem vacuum_apply_zero {ι 𝕜 : Type*} [Semiring 𝕜] : vacuum ι 𝕜 0 = 1 :=
  Finsupp.single_eq_same

/-- Evaluation of the Fock vacuum vector at any nonzero multi-index. -/
@[simp] theorem vacuum_apply_of_ne {ι 𝕜 : Type*} [Semiring 𝕜] {α : ι × ℕ+ →₀ ℕ} (h : α ≠ 0) :
    vacuum ι 𝕜 α = 0 :=
  Finsupp.single_eq_of_ne h

/-- On any nontrivial semiring `𝕜`, the Fock vacuum vector is nonzero. -/
theorem vacuum_ne_zero (ι 𝕜 : Type*) [Semiring 𝕜] [Nontrivial 𝕜] : vacuum ι 𝕜 ≠ 0 := fun h ↦ by
  have h0 := DFunLike.congr_fun h 0; simp at h0

/-- The canonical `𝕜`-linear embedding of `MultiFock ι 𝕜` into `CompletedFock ι 𝕜`. -/
@[expose] noncomputable def toCompleted (ι : Type*) (𝕜 : Type*) [Semiring 𝕜] :
    MultiFock ι 𝕜 →ₗ[𝕜] CompletedFock ι 𝕜 where
  toFun v := v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional equality for `PaperLib.EllipticBoson.toCompleted`. -/
theorem toCompleted_def (ι 𝕜 : Type*) [Semiring 𝕜] (v : MultiFock ι 𝕜) :
    toCompleted ι 𝕜 v = (v : (ι × ℕ+ →₀ ℕ) → 𝕜) := rfl

/-- Pointwise evaluation of `PaperLib.EllipticBoson.toCompleted`. -/
@[simp, grind =] theorem toCompleted_apply {ι 𝕜 : Type*} [Semiring 𝕜]
    (v : MultiFock ι 𝕜) (α : ι × ℕ+ →₀ ℕ) : toCompleted ι 𝕜 v α = v α := rfl

/-- The inclusion `PaperLib.EllipticBoson.toCompleted` is injective. -/
theorem toCompleted_injective (ι 𝕜 : Type*) [Semiring 𝕜] :
    Function.Injective (toCompleted ι 𝕜) := fun _ _ h ↦ Finsupp.ext (congrFun h)

section Operators

variable {ι 𝕜 : Type*} [CommSemiring 𝕜]

/-- The bosonic creation operator `a†_{i, m}` on `MultiFock ι 𝕜`. -/
noncomputable def createOp (i : ι) (m : ℕ+) : Module.End 𝕜 (MultiFock ι 𝕜) :=
  Finsupp.lsum 𝕜 fun α ↦ Finsupp.lsingle (α + Finsupp.single (i, m) 1)

/-- Definitional equality for `PaperLib.EllipticBoson.createOp`. -/
theorem createOp_def (i : ι) (m : ℕ+) :
    createOp (𝕜 := 𝕜) i m =
      Finsupp.lsum 𝕜 fun α ↦ Finsupp.lsingle (α + Finsupp.single (i, m) 1) := by rfl

/-- Action of `PaperLib.EllipticBoson.createOp` on a basis state `Finsupp.single α c`. -/
@[simp, grind =] theorem createOp_single (i : ι) (m : ℕ+) (α : ι × ℕ+ →₀ ℕ) (c : 𝕜) :
    createOp i m (Finsupp.single α c) = Finsupp.single (α + Finsupp.single (i, m) 1) c := by
  simp [createOp_def]

/-- Iterated action of `PaperLib.EllipticBoson.createOp` on a basis state. -/
theorem createOp_pow_single (i : ι) (m : ℕ+) (r : ℕ) (α : ι × ℕ+ →₀ ℕ) (c : 𝕜) :
    (createOp i m ^ r) (Finsupp.single α c) = Finsupp.single (α + Finsupp.single (i, m) r) c := by
  induction r generalizing α with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, createOp_single, add_assoc, ← Finsupp.single_add]

/-- The bosonic annihilation operator `a_{i, m}` on `MultiFock ι 𝕜`. -/
noncomputable def annihilOp (i : ι) (m : ℕ+) : Module.End 𝕜 (MultiFock ι 𝕜) :=
  Finsupp.lsum 𝕜 fun α ↦ (α (i, m) : 𝕜) • Finsupp.lsingle (α - Finsupp.single (i, m) 1)

/-- Definitional equality for `PaperLib.EllipticBoson.annihilOp`. -/
theorem annihilOp_def (i : ι) (m : ℕ+) :
    annihilOp (𝕜 := 𝕜) i m =
      Finsupp.lsum 𝕜 fun α ↦ (α (i, m) : 𝕜) • Finsupp.lsingle (α - Finsupp.single (i, m) 1) := by
  rfl

/-- Action of `PaperLib.EllipticBoson.annihilOp` on a basis state `Finsupp.single α c`. -/
@[simp, grind =] theorem annihilOp_single (i : ι) (m : ℕ+) (α : ι × ℕ+ →₀ ℕ) (c : 𝕜) :
    annihilOp i m (Finsupp.single α c) =
      Finsupp.single (α - Finsupp.single (i, m) 1) ((α (i, m) : 𝕜) * c) := by
  simp [annihilOp_def, Finsupp.smul_single]

/-- Every annihilation operator annihilates the Fock vacuum. -/
@[simp, grind =] theorem annihilOp_vacuum (i : ι) (m : ℕ+) :
    annihilOp (𝕜 := 𝕜) i m (vacuum ι 𝕜) = 0 := by simp [vacuum_def]

/-- Creation operators commute pairwise across all species and positive modes. -/
theorem createOp_comm (i j : ι) (m n : ℕ+) :
    createOp (𝕜 := 𝕜) i m * createOp j n = createOp j n * createOp i m :=
  Finsupp.lhom_ext fun _ _ ↦ by simp only [mul_apply_eq_comp, createOp_single, add_right_comm]

/-- Annihilation operators commute pairwise across all species and positive modes. -/
theorem annihilOp_comm (i j : ι) (m n : ℕ+) :
    annihilOp (𝕜 := 𝕜) i m * annihilOp j n = annihilOp j n * annihilOp i m := by
  classical
  refine Finsupp.lhom_ext fun α c ↦ ?_
  simp only [mul_apply_eq_comp, annihilOp_single]
  by_cases h : (i, m) = (j, n)
  · cases h; rfl
  · have h1 : (α - Finsupp.single (j, n) 1 : ι × ℕ+ →₀ ℕ) (i, m) = α (i, m) := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne h, Nat.sub_zero]
    have h2 : (α - Finsupp.single (i, m) 1 : ι × ℕ+ →₀ ℕ) (j, n) = α (j, n) := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Ne.symm h), Nat.sub_zero]
    have hsub : α - Finsupp.single (j, n) 1 - Finsupp.single (i, m) 1 =
        α - Finsupp.single (i, m) 1 - Finsupp.single (j, n) 1 := by
      ext p; simp [Nat.sub_right_comm]
    rw [h1, h2, hsub, mul_left_comm]

end Operators

section CCR

variable {ι 𝕜 : Type*} [CommRing 𝕜]

/-- Creation operators have zero commutator. -/
theorem createOp_commutator (i j : ι) (m n : ℕ+) :
    createOp (𝕜 := 𝕜) i m * createOp j n - createOp j n * createOp i m = 0 := by
  refine LinearMap.ext fun v ↦ ?_
  rw [LinearMap.sub_apply, createOp_comm, LinearMap.zero_apply, sub_self]

/-- Annihilation operators have zero commutator. -/
theorem annihilOp_commutator (i j : ι) (m n : ℕ+) :
    annihilOp (𝕜 := 𝕜) i m * annihilOp j n - annihilOp j n * annihilOp i m = 0 := by
  refine LinearMap.ext fun v ↦ ?_
  rw [LinearMap.sub_apply, annihilOp_comm, LinearMap.zero_apply, sub_self]

/-- Canonical commutation relation for matching species and mode: `[a_{i, m}, a†_{i, m}] = 1`. -/
theorem annihilOp_createOp_commutator_same (i : ι) (m : ℕ+) :
    annihilOp (𝕜 := 𝕜) i m * createOp i m - createOp i m * annihilOp i m = 1 := by
  classical
  refine Finsupp.lhom_ext fun α c ↦ ?_
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, one_apply_eq_self,
    createOp_single, annihilOp_single]
  have haddsub : α + Finsupp.single (i, m) 1 - Finsupp.single (i, m) 1 = α := by ext p; simp
  rw [haddsub, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
  by_cases h0 : α (i, m) = 0
  · simp [h0]
  · have hsubadd : α - Finsupp.single (i, m) 1 + Finsupp.single (i, m) 1 = α := by
      ext p; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply]; split_ifs with hp
      · subst hp; omega
      · simp
    rw [hsubadd, ← Finsupp.single_sub]; congr 1; push_cast; ring

/-- Canonical commutation relation for distinct species or modes: `[a_{i, m}, a†_{j, n}] = 0`. -/
theorem annihilOp_createOp_commutator_of_ne {i j : ι} {m n : ℕ+} (hne : (i, m) ≠ (j, n)) :
    annihilOp (𝕜 := 𝕜) i m * createOp j n - createOp j n * annihilOp i m = 0 := by
  classical
  refine Finsupp.lhom_ext fun α c ↦ ?_
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.zero_apply,
    createOp_single, annihilOp_single]
  have hval : (α + Finsupp.single (j, n) 1 : ι × ℕ+ →₀ ℕ) (i, m) = α (i, m) := by
    rw [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne hne, add_zero]
  rw [hval]
  by_cases h0 : α (i, m) = 0
  · simp [h0]
  · have heq : α + Finsupp.single (j, n) 1 - Finsupp.single (i, m) 1 =
        α - Finsupp.single (i, m) 1 + Finsupp.single (j, n) 1 := by
      ext p; simp only [Finsupp.coe_tsub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
        Finsupp.single_apply]
      split_ifs with hp1 hp2
      · exfalso; exact hne (hp2.trans hp1.symm)
      · omega
      · omega
      · omega
    rw [heq, sub_self]

/-- Unified canonical commutation relation `[a_{i, m}, a†_{j, n}] = δ_{i, j} δ_{m, n} id`. -/
theorem annihilOp_createOp_commutator [DecidableEq ι] (i j : ι) (m n : ℕ+) :
    annihilOp (𝕜 := 𝕜) i m * createOp j n - createOp j n * annihilOp i m =
      if i = j ∧ m = n then 1 else 0 := by
  by_cases h : i = j ∧ m = n
  · rcases h with ⟨rfl, rfl⟩; simp [annihilOp_createOp_commutator_same]
  · simp [h, annihilOp_createOp_commutator_of_ne fun heq ↦ h (Prod.mk.inj heq)]

end CCR

end BosonicFockSpace

section DegreeGrading

/-- The weighted homogeneous degree $\sum_{i, m} m \cdot \alpha(i, m)$ of `α : ι × ℕ+ →₀ ℕ`. -/
def fockDeg {ι : Type*} (α : ι × ℕ+ →₀ ℕ) : ℕ := α.sum fun p c ↦ (p.2 : ℕ) * c

/-- Definitional equality for `PaperLib.EllipticBoson.fockDeg`. -/
theorem fockDeg_def {ι : Type*} (α : ι × ℕ+ →₀ ℕ) :
    fockDeg α = α.sum fun p c ↦ (p.2 : ℕ) * c := by rfl

/-- The zero multi-index has degree `0`. -/
@[simp, grind =] theorem fockDeg_zero {ι : Type*} : fockDeg (0 : ι × ℕ+ →₀ ℕ) = 0 := by rfl

/-- The single multi-index `c • e_{i, m}` has degree `m * c`. -/
@[simp, grind =] theorem fockDeg_single {ι : Type*} (i : ι) (m : ℕ+) (c : ℕ) :
    fockDeg (Finsupp.single (i, m) c) = (m : ℕ) * c :=
  Finsupp.sum_single_index (Nat.mul_zero _)

/-- Additivity of `PaperLib.EllipticBoson.fockDeg` on multi-indices. -/
@[simp, grind =] theorem fockDeg_add {ι : Type*} (α β : ι × ℕ+ →₀ ℕ) :
    fockDeg (α + β) = fockDeg α + fockDeg β :=
  Finsupp.sum_add_index' (fun _ ↦ Nat.mul_zero _) (fun _ _ _ ↦ Nat.mul_add _ _ _)

/-- Because every mode `m : ℕ+` is strictly positive, `fockDeg α = 0` iff `α = 0`. -/
@[simp, grind =] theorem fockDeg_eq_zero_iff {ι : Type*} {α : ι × ℕ+ →₀ ℕ} :
    fockDeg α = 0 ↔ α = 0 := by
  refine ⟨fun h ↦ Finsupp.ext fun p ↦ ?_, fun h ↦ h ▸ rfl⟩
  by_contra hne
  have hle : (p.2 : ℕ) * α p ≤ fockDeg α :=
    Finset.single_le_sum (f := fun q ↦ (q.2 : ℕ) * α q) (fun _ _ ↦ Nat.zero_le _)
      (Finsupp.mem_support_iff.mpr hne)
  have hpos : 0 < (p.2 : ℕ) * α p := Nat.mul_pos p.2.pos (Nat.pos_of_ne_zero hne)
  omega

/-- The homogeneous degree endomorphism `degOp` on `MultiFock ι 𝕜`. -/
noncomputable def degOp {ι 𝕜 : Type*} [CommSemiring 𝕜] : Module.End 𝕜 (MultiFock ι 𝕜) :=
  Finsupp.lsum 𝕜 fun α ↦ (fockDeg α : 𝕜) • Finsupp.lsingle α

/-- Definitional equality for `PaperLib.EllipticBoson.degOp`. -/
theorem degOp_def {ι 𝕜 : Type*} [CommSemiring 𝕜] :
    degOp (ι := ι) (𝕜 := 𝕜) = Finsupp.lsum 𝕜 fun α ↦ (fockDeg α : 𝕜) • Finsupp.lsingle α := by
  rfl

/-- Action of `PaperLib.EllipticBoson.degOp` on a basis state. -/
@[simp, grind =] theorem degOp_single {ι 𝕜 : Type*} [CommSemiring 𝕜]
    (α : ι × ℕ+ →₀ ℕ) (c : 𝕜) :
    degOp (Finsupp.single α c) = Finsupp.single α ((fockDeg α : 𝕜) * c) := by
  simp [degOp_def, Finsupp.smul_single]

/-- The Fock vacuum has degree `0`. -/
@[simp, grind =] theorem degOp_vacuum {ι 𝕜 : Type*} [CommSemiring 𝕜] :
    degOp (vacuum ι 𝕜) = 0 := by simp [vacuum_def]

/-- Commutation relation `[degOp, a†_{i, m}] = m • a†_{i, m}`. -/
theorem degOp_createOp_commutator {ι 𝕜 : Type*} [CommRing 𝕜] (i : ι) (m : ℕ+) :
    degOp (ι := ι) (𝕜 := 𝕜) * createOp i m - createOp i m * degOp =
      ((m : ℕ) : 𝕜) • createOp i m := by
  refine Finsupp.lhom_ext fun α c ↦ ?_
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
    createOp_single, degOp_single, Finsupp.smul_single, ← Finsupp.single_sub,
    fockDeg_add, fockDeg_single, mul_one]
  congr 1; push_cast; ring

/-- Commutation relation `[degOp, a_{i, m}] = -m • a_{i, m}`. -/
theorem degOp_annihilOp_commutator {ι 𝕜 : Type*} [CommRing 𝕜] (i : ι) (m : ℕ+) :
    degOp (ι := ι) (𝕜 := 𝕜) * annihilOp i m - annihilOp i m * degOp =
      -(((m : ℕ) : 𝕜) • annihilOp i m) := by
  classical
  refine Finsupp.lhom_ext fun α c ↦ ?_
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.neg_apply,
    LinearMap.smul_apply, annihilOp_single, degOp_single, Finsupp.smul_single]
  by_cases h0 : α (i, m) = 0
  · simp [h0]
  · have hsubadd : α - Finsupp.single (i, m) 1 + Finsupp.single (i, m) 1 = α := by
      ext p; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply]; split_ifs with hp
      · subst hp; omega
      · simp
    have hdeg : fockDeg (α - Finsupp.single (i, m) 1) + (m : ℕ) = fockDeg α := by
      simpa [fockDeg_add, fockDeg_single] using congrArg fockDeg hsubadd
    rw [← Finsupp.single_sub, ← Finsupp.single_neg]; congr 1
    have hcast : (fockDeg (α - Finsupp.single (i, m) 1) : 𝕜) + ((m : ℕ) : 𝕜) = (fockDeg α : 𝕜) := by
      rw [← Nat.cast_add, hdeg]
    rw [← hcast]; ring

/-- The homogeneous subspace `multiFockDeg ι 𝕜 d` of `MultiFock ι 𝕜` of weighted degree `d`. -/
def multiFockDeg (ι : Type*) (𝕜 : Type*) [Semiring 𝕜] (d : ℕ) : Submodule 𝕜 (MultiFock ι 𝕜) where
  carrier := {v | ∀ α, v α ≠ 0 → fockDeg α = d}
  add_mem' {u v} hu hv α hα := by
    by_cases hu0 : u α = 0
    · exact hv α (by simpa [hu0] using hα)
    · exact hu α hu0
  zero_mem' _ h := absurd rfl h
  smul_mem' _ {v} hv α hα := hv α fun h0 ↦ hα (by simp [h0])

/-- Definitional equality for the carrier of `PaperLib.EllipticBoson.multiFockDeg`. -/
theorem multiFockDeg_def (ι 𝕜 : Type*) [Semiring 𝕜] (d : ℕ) :
    (multiFockDeg ι 𝕜 d : Set (MultiFock ι 𝕜)) = {v | ∀ α, v α ≠ 0 → fockDeg α = d} := by rfl

/-- Membership criterion for `PaperLib.EllipticBoson.multiFockDeg`. -/
theorem mem_multiFockDeg_iff {ι 𝕜 : Type*} [Semiring 𝕜] {d : ℕ}
    {v : MultiFock ι 𝕜} :
    v ∈ multiFockDeg ι 𝕜 d ↔ ∀ α, v α ≠ 0 → fockDeg α = d := Iff.rfl

/-- A basis state `Finsupp.single α c` lies in `multiFockDeg ι 𝕜 d` whenever `fockDeg α = d`. -/
theorem single_mem_multiFockDeg {ι 𝕜 : Type*} [Semiring 𝕜] {d : ℕ}
    {α : ι × ℕ+ →₀ ℕ} (hα : fockDeg α = d) (c : 𝕜) :
    Finsupp.single α c ∈ multiFockDeg ι 𝕜 d := by
  classical
  intro β hβ
  have hβα : β = α := by by_contra hne; exact hβ (Finsupp.single_eq_of_ne hne)
  exact hβα ▸ hα

/-- On `multiFockDeg ι 𝕜 d`, the degree operator acts as scalar multiplication by `d`. -/
theorem degOp_apply_of_mem_multiFockDeg {ι 𝕜 : Type*} [CommSemiring 𝕜] {d : ℕ}
    {v : MultiFock ι 𝕜} (hv : v ∈ multiFockDeg ι 𝕜 d) : degOp v = (d : 𝕜) • v := by
  have h1 : v = ∑ α ∈ v.support, Finsupp.single α (v α) := (Finsupp.sum_single v).symm
  conv_lhs => rw [h1]
  conv_rhs => rw [h1]
  rw [map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun α hα ↦ by
    rw [degOp_single, hv α (Finsupp.mem_support_iff.mp hα), Finsupp.smul_single, smul_eq_mul]

/-- The set of multi-indices of fixed weighted degree `d` is finite whenever `ι` is finite. -/
theorem finite_fockDeg_eq {ι : Type*} [Finite ι] (d : ℕ) :
    Set.Finite {α : ι × ℕ+ →₀ ℕ | fockDeg α = d} := by
  have : Finite (ι × Fin d → Fin (d + 1)) := inferInstance
  refine Set.Finite.of_finite_image (f := fun α : ι × ℕ+ →₀ ℕ ↦
      fun p : ι × Fin d ↦ (⟨min (α (p.1, ⟨p.2.1 + 1, Nat.succ_pos _⟩)) d,
        Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (d + 1))) (Set.toFinite _) ?_
  intro α hα β hβ heq
  change fockDeg α = d at hα; change fockDeg β = d at hβ
  have hbound : ∀ γ : ι × ℕ+ →₀ ℕ, fockDeg γ = d → ∀ q : ι × ℕ+, γ q ≠ 0 →
      (q.2 : ℕ) ≤ d ∧ γ q ≤ d := fun γ hγ q hq ↦ by
    have hle : (q.2 : ℕ) * γ q ≤ d := by
      rw [← hγ]
      exact Finset.single_le_sum (f := fun r ↦ (r.2 : ℕ) * γ r) (fun _ _ ↦ Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr hq)
    exact ⟨le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hq)) hle,
      le_trans (Nat.le_mul_of_pos_left _ q.2.pos) hle⟩
  ext ⟨i, m⟩
  by_cases hm : (m : ℕ) ≤ d
  · have hmpos : 1 ≤ (m : ℕ) := m.pos
    let k : ℕ := (m : ℕ) - 1
    have hkd : k < d := by dsimp [k]; omega
    have hm_eq : (⟨k + 1, Nat.succ_pos _⟩ : ℕ+) = m := Subtype.ext (Nat.sub_add_cancel hmpos)
    have hval := congrArg Fin.val (congrFun heq (i, ⟨k, hkd⟩))
    dsimp only at hval; rw [hm_eq] at hval
    have ha_le : α (i, m) ≤ d :=
      if h0 : α (i, m) = 0 then by omega else (hbound α hα (i, m) h0).2
    have hb_le : β (i, m) ≤ d :=
      if h0 : β (i, m) = 0 then by omega else (hbound β hβ (i, m) h0).2
    rwa [min_eq_left ha_le, min_eq_left hb_le] at hval
  · have ha0 : α (i, m) = 0 := by by_contra h0; exact hm (hbound α hα (i, m) h0).1
    have hb0 : β (i, m) = 0 := by by_contra h0; exact hm (hbound β hβ (i, m) h0).1
    rw [ha0, hb0]

/-- Canonical `𝕜`-linear representation of `multiFockDeg ι 𝕜 d` as finitely supported functions on
degree-`d` multi-indices. -/
noncomputable def multiFockDegRepr (ι 𝕜 : Type*) [Semiring 𝕜] (d : ℕ) :
    multiFockDeg ι 𝕜 d ≃ₗ[𝕜] ({α : ι × ℕ+ →₀ ℕ // fockDeg α = d} →₀ 𝕜) :=
  let toF : multiFockDeg ι 𝕜 d → ({α : ι × ℕ+ →₀ ℕ // fockDeg α = d} →₀ 𝕜) := fun v ↦
    Finsupp.onFinset
      (v.1.support.attach.map
        ⟨fun x : v.1.support ↦
            (⟨x.1, v.2 x.1 (Finsupp.mem_support_iff.mp x.2)⟩ : {α : ι × ℕ+ →₀ ℕ // fockDeg α = d}),
          fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩)
      (fun α ↦ v.1 α.1)
      (fun α hα ↦ Finset.mem_map.mpr
        ⟨⟨α.1, Finsupp.mem_support_iff.mpr hα⟩, Finset.mem_attach _ _, rfl⟩)
  let invF : ({α : ι × ℕ+ →₀ ℕ // fockDeg α = d} →₀ 𝕜) → multiFockDeg ι 𝕜 d := fun f ↦
    ⟨Finsupp.mapDomain Subtype.val f, by
      classical
      intro β hβ
      rcases Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hβ))
        with ⟨α, _, rfl⟩
      exact α.2⟩
  { toFun := toF
    invFun := invF
    left_inv := fun v ↦ Subtype.ext <| Finsupp.ext fun β ↦ by
      classical
      by_cases hβ : fockDeg β = d
      · let α₀ : {α : ι × ℕ+ →₀ ℕ // fockDeg α = d} := ⟨β, hβ⟩
        change (Finsupp.mapDomain Subtype.val (toF v)) α₀.1 = v.1 β
        rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]; rfl
      · have hv0 : v.1 β = 0 := by by_contra hne; exact hβ (v.2 β hne)
        change (Finsupp.mapDomain Subtype.val (toF v)) β = v.1 β
        rw [hv0]
        refine Finsupp.notMem_support_iff.mp fun hmem ↦ ?_
        rcases Finset.mem_image.mp (Finsupp.mapDomain_support hmem) with ⟨α, _, hαβ⟩
        exact hβ (hαβ ▸ α.2)
    right_inv := fun f ↦ Finsupp.ext fun α ↦
      Finsupp.mapDomain_apply_of_injective Subtype.val_injective f α
    map_add' := fun _ _ ↦ Finsupp.ext fun _ ↦ rfl
    map_smul' := fun _ _ ↦ Finsupp.ext fun _ ↦ rfl }

/-- Canonical `𝕜`-basis of `multiFockDeg ι 𝕜 d`, indexed by multi-indices of degree `d`. -/
noncomputable def multiFockDegBasis (ι : Type*) (𝕜 : Type*) [Semiring 𝕜] (d : ℕ) :
    Module.Basis {α : ι × ℕ+ →₀ ℕ // fockDeg α = d} 𝕜 (multiFockDeg ι 𝕜 d) :=
  Module.Basis.ofRepr (multiFockDegRepr ι 𝕜 d)

/-- Evaluation of `PaperLib.EllipticBoson.multiFockDegBasis` at a degree-`d` multi-index. -/
@[simp, grind =] theorem multiFockDegBasis_apply {ι 𝕜 : Type*} [Semiring 𝕜] (d : ℕ)
    (α : {α : ι × ℕ+ →₀ ℕ // fockDeg α = d}) :
    (multiFockDegBasis ι 𝕜 d α : MultiFock ι 𝕜) = Finsupp.single α.1 1 := by
  change ((multiFockDegRepr ι 𝕜 d).symm (Finsupp.single α (1 : 𝕜)) : MultiFock ι 𝕜) =
    Finsupp.single α.1 (1 : 𝕜)
  exact Finsupp.mapDomain_single (f := Subtype.val) (a := α) (b := (1 : 𝕜))

/-- For every finite species type `ι` and degree `d`, `multiFockDeg ι 𝕜 d` is a finite module. -/
instance instModuleFiniteMultiFockDeg {ι 𝕜 : Type*} [Finite ι] [Semiring 𝕜] (d : ℕ) :
    Module.Finite 𝕜 (multiFockDeg ι 𝕜 d) := by
  have : Finite {α : ι × ℕ+ →₀ ℕ // fockDeg α = d} := Set.finite_coe_iff.mpr (finite_fockDeg_eq d)
  exact Module.Finite.of_basis (multiFockDegBasis ι 𝕜 d)

/-- Finite-dimensionality of `multiFockDeg ι 𝕜 d` over any field `𝕜` when `[Finite ι]`. -/
theorem finiteDimensional_multiFockDeg (ι 𝕜 : Type*) [Finite ι] [Field 𝕜] (d : ℕ) :
    FiniteDimensional 𝕜 (multiFockDeg ι 𝕜 d) := inferInstance

end DegreeGrading

section AlgebraicBCH

section FiniteSums

variable {𝕜 : Type*} [CommRing 𝕜]

/-- Finite-mode linear combination of creation operators `∑ p ∈ S, A p • a†_p`. -/
noncomputable def createSum {ι : Type*} (S : Finset (ι × ℕ+)) (A : ι × ℕ+ → 𝕜) :
    Module.End 𝕜 (MultiFock ι 𝕜) := ∑ p ∈ S, A p • createOp p.1 p.2

/-- Definitional equality for `PaperLib.EllipticBoson.createSum`. -/
theorem createSum_def {ι : Type*} (S : Finset (ι × ℕ+)) (A : ι × ℕ+ → 𝕜) :
    createSum S A = ∑ p ∈ S, A p • createOp p.1 p.2 := by rfl

/-- Finite-mode linear combination of annihilation operators `∑ p ∈ S, B p • a_p`. -/
noncomputable def annihilSum {ι : Type*} (S : Finset (ι × ℕ+)) (B : ι × ℕ+ → 𝕜) :
    Module.End 𝕜 (MultiFock ι 𝕜) := ∑ p ∈ S, B p • annihilOp p.1 p.2

/-- Definitional equality for `PaperLib.EllipticBoson.annihilSum`. -/
theorem annihilSum_def {ι : Type*} (S : Finset (ι × ℕ+)) (B : ι × ℕ+ → 𝕜) :
    annihilSum S B = ∑ p ∈ S, B p • annihilOp p.1 p.2 := by rfl

/-- Commutator of finite-mode bosonic annihilation and creation sums. -/
theorem annihilSum_createSum_commutator {ι : Type*} (S : Finset (ι × ℕ+))
    (A B : ι × ℕ+ → 𝕜) :
    annihilSum S B * createSum S A - createSum S A * annihilSum S B =
      (∑ p ∈ S, B p * A p) • (1 : Module.End 𝕜 (MultiFock ι 𝕜)) := by
  classical
  refine LinearMap.ext fun v ↦ ?_
  simp only [annihilSum_def, createSum_def, LinearMap.sub_apply, LinearMap.smul_apply,
    one_apply_eq_self, Finset.sum_mul, Finset.mul_sum, Finset.sum_smul, LinearMap.sum_apply]
  rw [Finset.sum_comm (s := S) (t := S), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single p]
  · have hc := DFunLike.congr_fun
      (annihilOp_createOp_commutator_same (ι := ι) (𝕜 := 𝕜) p.1 p.2) v
    simp only [LinearMap.sub_apply, one_apply_eq_self] at hc
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, LinearMap.smul_apply]
    rw [mul_comm (A p) (B p), ← smul_sub, hc]
  · intro q _ hqp
    have hc := DFunLike.congr_fun
      (annihilOp_createOp_commutator_of_ne (𝕜 := 𝕜) (Ne.symm hqp)) v
    simp only [LinearMap.sub_apply, LinearMap.zero_apply] at hc
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, LinearMap.smul_apply]
    rw [mul_comm (A q) (B p), ← smul_sub, hc, smul_zero]
  · intro h; exact absurd hp h

private theorem commutator_pow_of_commutator_eq_smul {E : Type*} [Ring E] [Algebra 𝕜 E]
    {X Y : E} {c : 𝕜} (hYX : Y * X - X * Y = c • 1) :
    ∀ e : ℕ, Y * X ^ e = X ^ e * Y + ((e : 𝕜) * c) • X ^ (e - 1)
  | 0 => by simp
  | e + 1 => by
    have ih := commutator_pow_of_commutator_eq_smul hYX e
    rw [pow_succ', ← mul_assoc, eq_add_of_sub_eq' hYX, add_mul, smul_mul_assoc, one_mul, mul_assoc,
      ih, mul_add, ← mul_assoc, mul_smul_comm]
    rcases e with _ | e
    · simp
    · simp only [Nat.add_sub_cancel, ← pow_succ', add_assoc, ← add_smul]
      congr 2; push_cast; ring

end FiniteSums

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

private theorem mul_divPow_of_commutator_eq_smul {E : Type*} [Ring E] [Algebra 𝕜 E]
    {X Y : E} {c : 𝕜} (hYX : Y * X - X * Y = c • 1) (e : ℕ) :
    Y * ((e.factorial : 𝕜)⁻¹ • X ^ e) =
      ((e.factorial : 𝕜)⁻¹ • X ^ e) * Y +
        if 1 ≤ e then c • (((e - 1).factorial : 𝕜)⁻¹ • X ^ (e - 1)) else 0 := by
  rw [mul_smul_comm, commutator_pow_of_commutator_eq_smul hYX e, smul_add, smul_mul_assoc]
  congr 1
  rcases e with _ | e
  · simp
  · simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.le_add_left, ↓reduceIte,
      smul_smul, Nat.factorial_succ, Nat.cast_mul]
    congr 1
    have he1 : ((e + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero e)
    have hef : (e.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero e)
    push_cast at he1 ⊢; field_simp [he1, hef]

/-- **Algebraic divided-power Baker--Campbell--Hausdorff identity** over
`[Field 𝕜] [CharZero 𝕜]`. -/
theorem divPow_comm_of_commutator_eq_smul {E : Type*} [Ring E] [Algebra 𝕜 E]
    {X Y : E} {c : 𝕜} (hYX : Y * X - X * Y = c • 1) (d e : ℕ) :
    ((d.factorial : 𝕜)⁻¹ • Y ^ d) * ((e.factorial : 𝕜)⁻¹ • X ^ e) =
      ∑ r ∈ Finset.range (min d e + 1),
        (c ^ r / (r.factorial : 𝕜)) •
          ((((e - r).factorial : 𝕜)⁻¹ • X ^ (e - r)) *
            (((d - r).factorial : 𝕜)⁻¹ • Y ^ (d - r))) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hd1 : ((d + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
    set F : ℕ → E := fun r ↦
      (c ^ r / (r.factorial : 𝕜)) •
        ((((e - r).factorial : 𝕜)⁻¹ • X ^ (e - r)) *
          (((d + 1 - r).factorial : 𝕜)⁻¹ • Y ^ (d + 1 - r)))
    set LHS := (((d + 1).factorial : 𝕜)⁻¹ • Y ^ (d + 1)) * ((e.factorial : 𝕜)⁻¹ • X ^ e)
    suffices hmul : ((d + 1 : ℕ) : 𝕜) • LHS =
        ((d + 1 : ℕ) : 𝕜) • ∑ r ∈ Finset.range (min (d + 1) e + 1), F r by
      rw [← inv_smul_smul₀ hd1 LHS, hmul, inv_smul_smul₀ hd1]
    have hlhs : ((d + 1 : ℕ) : 𝕜) • LHS =
        Y * (((d.factorial : 𝕜)⁻¹ • Y ^ d) * ((e.factorial : 𝕜)⁻¹ • X ^ e)) := by
      dsimp only [LHS]
      have hfac : ((d + 1 : ℕ) : 𝕜) * (((d + 1).factorial : 𝕜)⁻¹) = (d.factorial : 𝕜)⁻¹ := by
        rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_inv_cancel_left₀ hd1]
      rw [smul_mul_assoc, smul_smul, hfac, pow_succ', mul_assoc Y, ← mul_smul_comm,
        ← smul_mul_assoc]
    rw [hlhs, ih, Finset.mul_sum]
    have hexpand : ∀ r ∈ Finset.range (min d e + 1),
        Y * ((c ^ r / (r.factorial : 𝕜)) •
          ((((e - r).factorial : 𝕜)⁻¹ • X ^ (e - r)) *
            (((d - r).factorial : 𝕜)⁻¹ • Y ^ (d - r)))) =
        ((d + 1 - r : ℕ) : 𝕜) • F r +
        if r < e then ((r + 1 : ℕ) : 𝕜) • F (r + 1) else 0 := fun r hr ↦ by
      rw [Finset.mem_range] at hr
      rw [mul_smul_comm, ← mul_assoc, mul_divPow_of_commutator_eq_smul hYX (e - r), add_mul,
        smul_add]
      congr 1
      · have hstep : d + 1 - r = (d - r) + 1 := by omega
        have hYpow : Y * (((d - r).factorial : 𝕜)⁻¹ • Y ^ (d - r)) =
            ((d + 1 - r : ℕ) : 𝕜) • (((d + 1 - r).factorial : 𝕜)⁻¹ • Y ^ (d + 1 - r)) := by
          rw [mul_smul_comm, ← pow_succ', hstep, smul_smul, Nat.factorial_succ, Nat.cast_mul,
            mul_inv, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))]
        rw [mul_assoc, hYpow, mul_smul_comm]; dsimp only [F]; rw [smul_comm]
      · split_ifs with h1 h2
        · simp only [F, smul_mul_assoc, smul_smul, show e - r - 1 = e - (r + 1) by omega,
            Nat.succ_sub_succ_eq_sub]
          congr 1
          have hr1 : ((r + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
          have hrf : (r.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
          rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]; push_cast at hr1 ⊢; field_simp [hr1, hrf]
        · omega
        · omega
        · simp
    rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib]
    have hsum1 : (∑ r ∈ Finset.range (min d e + 1), ((d + 1 - r : ℕ) : 𝕜) • F r) =
        ∑ r ∈ Finset.range (min (d + 1) e + 1), ((d + 1 - r : ℕ) : 𝕜) • F r := by
      by_cases hde : d < e
      · rw [show min d e = d by omega, show min (d + 1) e = d + 1 by omega,
          Finset.sum_range_succ (fun r ↦ ((d + 1 - r : ℕ) : 𝕜) • F r) (d + 1)]; simp
      · rw [show min d e = e by omega, show min (d + 1) e = e by omega]
    have hsum2 : (∑ r ∈ Finset.range (min d e + 1),
        if r < e then ((r + 1 : ℕ) : 𝕜) • F (r + 1) else 0) =
        ∑ r ∈ Finset.range (min (d + 1) e + 1), (r : 𝕜) • F r := by
      rw [Finset.sum_range_succ' (fun r ↦ (r : 𝕜) • F r) (min (d + 1) e)]
      simp only [Nat.cast_zero, zero_smul, add_zero]
      by_cases hde : d < e
      · rw [show min d e = d by omega, show min (d + 1) e = d + 1 by omega]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_range] at hr; simp [show r < e by omega]
      · rcases e with _ | e
        · simp
        · rw [show min d (e + 1) = e + 1 by omega, show min (d + 1) (e + 1) = e + 1 by omega,
            Finset.sum_range_succ]
          simp only [lt_self_iff_false, ↓reduceIte, add_zero]
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [Finset.mem_range] at hr; simp [show r < e + 1 by omega]
    rw [hsum1, hsum2, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr; rw [← add_smul]
    congr 1; exact_mod_cast Nat.sub_add_cancel (show r ≤ d + 1 by omega)

/-- Finite-mode algebraic Wick / BCH commutation identity on `MultiFock ι 𝕜`. -/
theorem divPow_annihilSum_mul_createSum {ι : Type*} (S : Finset (ι × ℕ+))
    (A B : ι × ℕ+ → 𝕜) (d e : ℕ) :
    ((d.factorial : 𝕜)⁻¹ • annihilSum S B ^ d) * ((e.factorial : 𝕜)⁻¹ • createSum S A ^ e) =
      ∑ r ∈ Finset.range (min d e + 1),
        ((∑ p ∈ S, B p * A p) ^ r / (r.factorial : 𝕜)) •
          ((((e - r).factorial : 𝕜)⁻¹ • createSum S A ^ (e - r)) *
            (((d - r).factorial : 𝕜)⁻¹ • annihilSum S B ^ (d - r))) := by
  exact divPow_comm_of_commutator_eq_smul (E := Module.End 𝕜 (MultiFock ι 𝕜))
    (annihilSum_createSum_commutator S A B) d e

end AlgebraicBCH

section BosonicExponentials

section AnnihilationExp

variable {ι 𝕜 : Type*} [CommSemiring 𝕜]

/-- The multi-index annihilation binomial coefficient. -/
noncomputable def annihilCoeff (B : ι × ℕ+ → 𝕜) (α γ : ι × ℕ+ →₀ ℕ) : 𝕜 :=
  ∏ p ∈ γ.support, ((α p).choose (γ p) : 𝕜) * B p ^ (γ p)

/-- Definitional equality for `PaperLib.EllipticBoson.annihilCoeff`. -/
theorem annihilCoeff_def (B : ι × ℕ+ → 𝕜) (α γ : ι × ℕ+ →₀ ℕ) :
    annihilCoeff B α γ = ∏ p ∈ γ.support, ((α p).choose (γ p) : 𝕜) * B p ^ (γ p) := by rfl

/-- At the zero shift `γ = 0`, `PaperLib.EllipticBoson.annihilCoeff` equals `1`. -/
@[simp, grind =] theorem annihilCoeff_zero (B : ι × ℕ+ → 𝕜) (α : ι × ℕ+ →₀ ℕ) :
    annihilCoeff B α 0 = 1 := by simp [annihilCoeff_def]

/-- For the zero sequence, `annihilCoeff 0 α γ` vanishes whenever `γ ≠ 0`. -/
theorem annihilCoeff_zero_fun_of_ne (α : ι × ℕ+ →₀ ℕ) {γ : ι × ℕ+ →₀ ℕ} (hγ : γ ≠ 0) :
    annihilCoeff (0 : ι × ℕ+ → 𝕜) α γ = 0 := by
  obtain ⟨p, hp⟩ : γ.support.Nonempty := Finsupp.support_nonempty_iff.mpr hγ
  exact Finset.prod_eq_zero hp (by simp [zero_pow (Finsupp.mem_support_iff.mp hp)])

/-- The annihilation exponential `exp(∑_{i, m} B(i, m) a_{i, m})` acting on `MultiFock ι 𝕜`. -/
noncomputable def expAnnihil (B : ι × ℕ+ → 𝕜) : Module.End 𝕜 (MultiFock ι 𝕜) :=
  Finsupp.lsum 𝕜 fun α ↦
    ∑ γ ∈ subMultiIndices α, annihilCoeff B α γ • Finsupp.lsingle (α - γ)

/-- Definitional equality for `PaperLib.EllipticBoson.expAnnihil`. -/
theorem expAnnihil_def (B : ι × ℕ+ → 𝕜) :
    expAnnihil B = Finsupp.lsum 𝕜 fun α ↦
      ∑ γ ∈ subMultiIndices α, annihilCoeff B α γ • Finsupp.lsingle (α - γ) := by rfl

/-- Action of `PaperLib.EllipticBoson.expAnnihil` on a basis state `Finsupp.single α c`. -/
@[grind =] theorem expAnnihil_single (B : ι × ℕ+ → 𝕜) (α : ι × ℕ+ →₀ ℕ) (c : 𝕜) :
    expAnnihil B (Finsupp.single α c) =
      ∑ γ ∈ subMultiIndices α, Finsupp.single (α - γ) (annihilCoeff B α γ * c) := by
  simp only [expAnnihil_def, Finsupp.lsum_single, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.smul_apply, Finsupp.lsingle_apply, Finsupp.smul_single, smul_eq_mul]

/-- The annihilation exponential fixes the Fock vacuum. -/
@[simp, grind =] theorem expAnnihil_vacuum (B : ι × ℕ+ → 𝕜) :
    expAnnihil B (vacuum ι 𝕜) = vacuum ι 𝕜 := by
  rw [vacuum_def, expAnnihil_single]; simp

/-- The annihilation exponential of the zero sequence is the identity. -/
@[simp, grind =] theorem expAnnihil_zero : expAnnihil (0 : ι × ℕ+ → 𝕜) = 1 := by
  refine Finsupp.lhom_ext fun α c ↦ ?_
  rw [expAnnihil_single, one_apply_eq_self, Finset.sum_eq_single 0]
  · simp
  · intro γ _ hγ; simp [annihilCoeff_zero_fun_of_ne α hγ]
  · intro h; exact absurd (zero_mem_subMultiIndices α) h

/-- Evaluation of `expAnnihil B` on a basis state `|β⟩` at multi-index `γ`. -/
theorem expAnnihil_single_apply (B : ι × ℕ+ → 𝕜) (β γ : ι × ℕ+ →₀ ℕ) :
    expAnnihil B (Finsupp.single β 1) γ =
      if γ ≤ β then annihilCoeff B β (β - γ) else 0 := by
  classical
  rw [expAnnihil_single, Finset.sum_apply']
  by_cases hγβ : γ ≤ β
  · simp only [hγβ, ↓reduceIte]
    rw [Finset.sum_eq_single (β - γ)]
    · have hsub : β - (β - γ) = γ := by
        ext p; simp only [Finsupp.coe_tsub, Pi.sub_apply]; have := hγβ p; omega
      simp [hsub]
    · intro δ hδ hne
      have hle : δ ≤ β := mem_subMultiIndices_iff.mp hδ
      have hne' : γ ≠ β - δ := fun heq ↦ hne (by
        ext p; have h1 := hle p; have h2 := DFunLike.congr_fun heq p
        simp only [Finsupp.coe_tsub, Pi.sub_apply] at h2 ⊢; omega)
      exact Finsupp.single_eq_of_ne hne'
    · intro h; exact absurd (mem_subMultiIndices_iff.mpr tsub_le_self) h
  · simp only [hγβ, ↓reduceIte]
    exact Finset.sum_eq_zero fun δ _ ↦
      Finsupp.single_eq_of_ne (show γ ≠ β - δ from fun h ↦ hγβ (h ▸ tsub_le_self))

/-- Group law for annihilation exponentials:
`expAnnihil (B₁ + B₂) = expAnnihil B₁ * expAnnihil B₂`. -/
theorem expAnnihil_add (B₁ B₂ : ι × ℕ+ → 𝕜) :
    expAnnihil (B₁ + B₂) = expAnnihil B₁ * expAnnihil B₂ := by
  classical
  refine Finsupp.lhom_ext fun α c ↦ ?_
  have hsingle : Finsupp.single α c = c • Finsupp.single α (1 : 𝕜) := by simp [Finsupp.smul_single]
  rw [hsingle, map_smul, map_smul]; congr 1; ext β
  rw [mul_apply_eq_comp, expAnnihil_single_apply, expAnnihil_single, map_sum, Finset.sum_apply']
  have hinner : ∀ γ ∈ subMultiIndices α,
      expAnnihil B₁ (Finsupp.single (α - γ) (annihilCoeff B₂ α γ * 1)) β =
      if β ≤ α - γ then annihilCoeff B₁ (α - γ) (α - γ - β) * annihilCoeff B₂ α γ
      else 0 := fun γ _ ↦ by
    have hsc : Finsupp.single (α - γ) (annihilCoeff B₂ α γ * 1) =
        annihilCoeff B₂ α γ • Finsupp.single (α - γ) (1 : 𝕜) := by simp [Finsupp.smul_single]
    rw [hsc, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, expAnnihil_single_apply]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hinner]
  by_cases hβα : β ≤ α
  · simp only [hβα, ↓reduceIte]
    set μ := α - β
    have hμle : μ ≤ α := tsub_le_self
    have hsub_sum : (∑ γ ∈ subMultiIndices α,
        if β ≤ α - γ then annihilCoeff B₁ (α - γ) (α - γ - β) * annihilCoeff B₂ α γ else 0) =
        ∑ δ ∈ subMultiIndices μ, annihilCoeff B₁ (α - (μ - δ)) δ * annihilCoeff B₂ α (μ - δ) := by
      have h1 : (∑ γ ∈ subMultiIndices α,
          if β ≤ α - γ then annihilCoeff B₁ (α - γ) (α - γ - β) * annihilCoeff B₂ α γ else 0) =
          ∑ γ ∈ subMultiIndices μ, annihilCoeff B₁ (α - γ) (α - γ - β) * annihilCoeff B₂ α γ := by
        rw [← Finset.sum_subset (fun γ hγ ↦ mem_subMultiIndices_iff.mpr
          ((mem_subMultiIndices_iff.mp hγ).trans hμle))]
        · refine Finset.sum_congr rfl fun γ hγ ↦ ?_
          have hβle : β ≤ α - γ := fun p ↦ by
            have := mem_subMultiIndices_iff.mp hγ p; have := hβα p
            simp only [μ, Finsupp.coe_tsub, Pi.sub_apply] at *; omega
          simp [hβle]
        · intro γ hγ hnot
          have hβnle : ¬ β ≤ α - γ := fun hle ↦ hnot (mem_subMultiIndices_iff.mpr fun p ↦ by
            have := mem_subMultiIndices_iff.mp hγ p; have := hle p
            simp only [μ, Finsupp.coe_tsub, Pi.sub_apply] at *; omega)
          simp [hβnle]
      rw [h1]
      refine Finset.sum_bij (fun γ _ ↦ μ - γ) (fun _ _ ↦ mem_subMultiIndices_iff.mpr tsub_le_self)
        (fun γ₁ h₁ γ₂ h₂ heq ↦ Finsupp.ext fun p ↦ by
          have := mem_subMultiIndices_iff.mp h₁ p; have := mem_subMultiIndices_iff.mp h₂ p
          have h3 := DFunLike.congr_fun heq p
          simp only [Finsupp.coe_tsub, Pi.sub_apply] at h3; omega)
        (fun δ hδ ↦ ⟨μ - δ, mem_subMultiIndices_iff.mpr tsub_le_self, Finsupp.ext fun p ↦ by
          have := mem_subMultiIndices_iff.mp hδ p
          simp only [Finsupp.coe_tsub, Pi.sub_apply]; omega⟩)
        (fun γ hγ ↦ by
          have hsub1 : μ - (μ - γ) = γ := Finsupp.ext fun p ↦ by
            have := mem_subMultiIndices_iff.mp hγ p
            simp only [Finsupp.coe_tsub, Pi.sub_apply]; omega
          have hsub2 : α - γ - β = μ - γ := Finsupp.ext fun p ↦ by
            simp only [μ, Finsupp.coe_tsub, Pi.sub_apply]; omega
          rw [hsub1, hsub2])
    rw [hsub_sum]
    have hfact : ∀ δ ∈ subMultiIndices μ,
        annihilCoeff B₁ (α - (μ - δ)) δ * annihilCoeff B₂ α (μ - δ) =
        ∏ p ∈ μ.support,
          (((α p - (μ p - δ p)).choose (δ p) : 𝕜) * B₁ p ^ (δ p)) *
          (((α p).choose (μ p - δ p) : 𝕜) * B₂ p ^ (μ p - δ p)) := fun δ hδ ↦ by
      have hle : δ ≤ μ := mem_subMultiIndices_iff.mp hδ
      have hsub2 : (μ - δ).support ⊆ μ.support := Finsupp.support_tsub
      rw [annihilCoeff_def, annihilCoeff_def,
        Finset.prod_subset (s₁ := δ.support) (s₂ := μ.support) (Finsupp.support_mono hle)
          (fun p _ hp ↦ by rw [Finsupp.notMem_support_iff.mp hp]; simp),
        Finset.prod_subset (s₁ := (μ - δ).support) (s₂ := μ.support) hsub2
          (fun p _ hp ↦ by rw [Finsupp.notMem_support_iff.mp hp]; simp),
        ← Finset.prod_mul_distrib]
      rfl
    rw [Finset.sum_congr rfl hfact,
      sum_subMultiIndices_prod_on μ μ.support subset_rfl
        (fun p j ↦ (((α p - (μ p - j)).choose j : 𝕜) * B₁ p ^ j) *
          (((α p).choose (μ p - j) : 𝕜) * B₂ p ^ (μ p - j))),
      Finset.sdiff_self, Finset.prod_empty, one_mul, annihilCoeff_def]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [Pi.add_apply, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ μ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hbinom : (α p).choose (μ p) * (μ p).choose j =
        (α p).choose (μ p - j) * (α p - (μ p - j)).choose j := by
      have h1 := Nat.choose_mul (n := α p) (k := μ p) (s := μ p - j) (Nat.sub_le _ _)
      rwa [Nat.sub_sub_self hjle, Nat.choose_symm hjle] at h1
    have hcast : ((α p).choose (μ p) : 𝕜) * ((μ p).choose j : 𝕜) =
        ((α p).choose (μ p - j) : 𝕜) * ((α p - (μ p - j)).choose j : 𝕜) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, hbinom]
    calc
      ((α p).choose (μ p) : 𝕜) * (B₁ p ^ j * B₂ p ^ (μ p - j) * ((μ p).choose j : 𝕜))
          = (((α p).choose (μ p) : 𝕜) * ((μ p).choose j : 𝕜)) *
              (B₁ p ^ j * B₂ p ^ (μ p - j)) := by ring
      _ = (((α p).choose (μ p - j) : 𝕜) * ((α p - (μ p - j)).choose j : 𝕜)) *
            (B₁ p ^ j * B₂ p ^ (μ p - j)) := by rw [hcast]
      _ = (((α p - (μ p - j)).choose j : 𝕜) * B₁ p ^ j) *
            (((α p).choose (μ p - j) : 𝕜) * B₂ p ^ (μ p - j)) := by ring
  · simp only [hβα, ↓reduceIte]; symm
    exact Finset.sum_eq_zero fun γ _ ↦ by
      simp [show ¬ β ≤ α - γ from fun h ↦ hβα (h.trans tsub_le_self)]

end AnnihilationExp

section CreationAndNormalOrdered

variable {ι 𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜]

/-- The divided-power multi-index creation coefficient
`∏_{p ∈ γ.support} (γ(p)!)⁻¹ · A(p)^{γ(p)}` over a commutative `ℚ`-algebra `𝕜`. -/
@[expose] noncomputable def createCoeff (A : ι × ℕ+ → 𝕜) (γ : ι × ℕ+ →₀ ℕ) : 𝕜 :=
  ∏ p ∈ γ.support, algebraMap ℚ 𝕜 (((γ p).factorial : ℚ)⁻¹) * A p ^ (γ p)

/-- Definitional equality for `PaperLib.EllipticBoson.createCoeff`. -/
theorem createCoeff_def (A : ι × ℕ+ → 𝕜) (γ : ι × ℕ+ →₀ ℕ) :
    createCoeff A γ =
      ∏ p ∈ γ.support, algebraMap ℚ 𝕜 (((γ p).factorial : ℚ)⁻¹) * A p ^ (γ p) := rfl

/-- At the zero multi-index, `PaperLib.EllipticBoson.createCoeff` equals `1`. -/
@[simp, grind =] theorem createCoeff_zero (A : ι × ℕ+ → 𝕜) : createCoeff A 0 = 1 := by
  simp only [createCoeff_def, Finsupp.support_zero, Finset.prod_empty]

/-- For the zero sequence, `createCoeff 0 γ` vanishes whenever `γ ≠ 0`. -/
theorem createCoeff_zero_fun_of_ne {γ : ι × ℕ+ →₀ ℕ} (hγ : γ ≠ 0) :
    createCoeff (0 : ι × ℕ+ → 𝕜) γ = 0 := by
  rw [createCoeff_def]
  obtain ⟨p, hp⟩ : γ.support.Nonempty := Finsupp.support_nonempty_iff.mpr hγ
  exact Finset.prod_eq_zero hp
    (by rw [Pi.zero_apply, zero_pow (Finsupp.mem_support_iff.mp hp), mul_zero])

/-- The creation exponential `exp(∑_{i, m} A(i, m) a†_{i, m})` acting on
`PaperLib.EllipticBoson.CompletedFock ι 𝕜` over any commutative `ℚ`-algebra `𝕜`. -/
@[expose] noncomputable def expCreate (A : ι × ℕ+ → 𝕜) : Module.End 𝕜 (CompletedFock ι 𝕜) where
  toFun f α := ∑ γ ∈ subMultiIndices α, createCoeff A γ * f (α - γ)
  map_add' _ _ := funext fun _ ↦ by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Definitional equality for `PaperLib.EllipticBoson.expCreate`. -/
theorem expCreate_def (A : ι × ℕ+ → 𝕜) :
    (expCreate A : CompletedFock ι 𝕜 → CompletedFock ι 𝕜) =
      fun f α ↦ ∑ γ ∈ subMultiIndices α, createCoeff A γ * f (α - γ) := rfl

/-- Pointwise evaluation of `PaperLib.EllipticBoson.expCreate`. -/
@[grind =] theorem expCreate_apply (A : ι × ℕ+ → 𝕜) (f : CompletedFock ι 𝕜)
    (α : ι × ℕ+ →₀ ℕ) :
    expCreate A f α = ∑ γ ∈ subMultiIndices α, createCoeff A γ * f (α - γ) := rfl

/-- The creation exponential of the zero sequence is the identity. -/
@[simp, grind =] theorem expCreate_zero : expCreate (0 : ι × ℕ+ → 𝕜) = 1 := by
  ext f α
  rw [expCreate_apply, one_apply_eq_self, Finset.sum_eq_single 0]
  · simp only [createCoeff_zero, one_mul, tsub_zero]
  · intro γ _ hγ; rw [createCoeff_zero_fun_of_ne hγ, zero_mul]
  · intro h; exact absurd (zero_mem_subMultiIndices α) h

/-- Evaluation of `PaperLib.EllipticBoson.expCreate A` on an embedded basis state `|β⟩`. -/
theorem expCreate_toCompleted_single (A : ι × ℕ+ → 𝕜) (β α : ι × ℕ+ →₀ ℕ) :
    expCreate A (toCompleted ι 𝕜 (Finsupp.single β 1)) α =
      if β ≤ α then createCoeff A (α - β) else 0 := by
  classical
  simp only [expCreate_apply, toCompleted_apply, Finsupp.single_apply]
  by_cases hβα : β ≤ α
  · simp only [hβα, ↓reduceIte]
    rw [Finset.sum_eq_single (α - β)]
    · have hsub : α - (α - β) = β := by
        ext p; simp only [Finsupp.coe_tsub, Pi.sub_apply]; have hp := hβα p; omega
      simp only [hsub, ↓reduceIte, mul_one]
    · intro γ hγ hne
      have hle : γ ≤ α := mem_subMultiIndices_iff.mp hγ
      have hβne : β ≠ α - γ := fun heq ↦ hne (by
        ext p; have h1 := hle p; have h2 := DFunLike.congr_fun heq p
        simp only [Finsupp.coe_tsub, Pi.sub_apply] at h2 ⊢; omega)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hβne), mul_zero]
    · intro h; exact absurd (mem_subMultiIndices_iff.mpr tsub_le_self) h
  · simp only [hβα, ↓reduceIte]
    exact Finset.sum_eq_zero fun γ _ ↦ by
      have hβne : β ≠ α - γ := fun h ↦ hβα (h ▸ tsub_le_self)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hβne), mul_zero]

/-- Group law for creation exponentials over any commutative `ℚ`-algebra `𝕜`:
`expCreate (A₁ + A₂) = expCreate A₁ * expCreate A₂`. -/
theorem expCreate_add (A₁ A₂ : ι × ℕ+ → 𝕜) :
    expCreate (A₁ + A₂) = expCreate A₁ * expCreate A₂ := by
  classical
  ext f α
  simp only [mul_apply_eq_comp, expCreate_apply]
  trans ∑ γ ∈ subMultiIndices α,
      (∑ δ ∈ subMultiIndices γ, createCoeff A₁ δ * createCoeff A₂ (γ - δ)) * f (α - γ)
  · refine Finset.sum_congr rfl fun γ _ ↦ congrArg (· * f (α - γ)) ?_
    have hfact : ∀ δ ∈ subMultiIndices γ,
        createCoeff A₁ δ * createCoeff A₂ (γ - δ) =
        ∏ p ∈ γ.support,
          (algebraMap ℚ 𝕜 (((δ p).factorial : ℚ)⁻¹) * A₁ p ^ (δ p)) *
            (algebraMap ℚ 𝕜 ((((γ p - δ p).factorial : ℚ)⁻¹)) * A₂ p ^ (γ p - δ p)) :=
      fun δ hδ ↦ by
        have hle : δ ≤ γ := mem_subMultiIndices_iff.mp hδ
        rw [createCoeff_def, createCoeff_def,
          Finset.prod_subset (Finsupp.support_mono hle) (fun p _ hp ↦ by
            rw [Finsupp.notMem_support_iff.mp hp, Nat.factorial_zero, Nat.cast_one, inv_one,
              map_one, one_mul, pow_zero]),
          Finset.prod_subset Finsupp.support_tsub (fun p _ hp ↦ by
            rw [Finsupp.notMem_support_iff.mp hp, Nat.factorial_zero, Nat.cast_one, inv_one,
              map_one, one_mul, pow_zero]),
          ← Finset.prod_mul_distrib]
        rfl
    rw [Finset.sum_congr rfl hfact,
      sum_subMultiIndices_prod_on γ γ.support subset_rfl
        (fun p j ↦ (algebraMap ℚ 𝕜 ((j.factorial : ℚ)⁻¹) * A₁ p ^ j) *
          (algebraMap ℚ 𝕜 (((γ p - j).factorial : ℚ)⁻¹) * A₂ p ^ (γ p - j))),
      Finset.sdiff_self, Finset.prod_empty, one_mul, createCoeff_def]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [Pi.add_apply, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ γ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hch : ((γ p).choose j : ℚ) * (j.factorial : ℚ) * (((γ p - j).factorial : ℚ)) =
        ((γ p).factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjle
    have hq : ((γ p).choose j : ℚ) * (((γ p).factorial : ℚ)⁻¹) =
        ((j.factorial : ℚ)⁻¹) * (((γ p - j).factorial : ℚ)⁻¹) := by
      have hjf : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hkjf : (((γ p - j).factorial : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hgf : ((γ p).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [← mul_left_inj' hgf, mul_assoc, inv_mul_cancel₀ hgf, mul_one, ← hch]
      calc
        ((γ p).choose j : ℚ) =
            ((γ p).choose j : ℚ) * ((j.factorial : ℚ)⁻¹ * (j.factorial : ℚ)) *
              (((γ p - j).factorial : ℚ)⁻¹ * ((γ p - j).factorial : ℚ)) := by
          rw [inv_mul_cancel₀ hjf, inv_mul_cancel₀ hkjf, mul_one, mul_one]
        _ = (j.factorial : ℚ)⁻¹ * ((γ p - j).factorial : ℚ)⁻¹ *
              (((γ p).choose j : ℚ) * (j.factorial : ℚ) * ((γ p - j).factorial : ℚ)) := by
          ring
    have hmap : ((γ p).choose j : 𝕜) * algebraMap ℚ 𝕜 (((γ p).factorial : ℚ)⁻¹) =
        algebraMap ℚ 𝕜 ((j.factorial : ℚ)⁻¹) *
          algebraMap ℚ 𝕜 (((γ p - j).factorial : ℚ)⁻¹) := by
      have hq' := congrArg (algebraMap ℚ 𝕜) hq
      rwa [map_mul, map_mul, map_natCast] at hq'
    calc
      algebraMap ℚ 𝕜 (((γ p).factorial : ℚ)⁻¹) *
          (A₁ p ^ j * A₂ p ^ (γ p - j) * ((γ p).choose j : 𝕜))
          = (((γ p).choose j : 𝕜) * algebraMap ℚ 𝕜 (((γ p).factorial : ℚ)⁻¹)) *
              (A₁ p ^ j * A₂ p ^ (γ p - j)) := by ring
      _ = (algebraMap ℚ 𝕜 ((j.factorial : ℚ)⁻¹) *
              algebraMap ℚ 𝕜 (((γ p - j).factorial : ℚ)⁻¹)) *
            (A₁ p ^ j * A₂ p ^ (γ p - j)) := by rw [hmap]
      _ = (algebraMap ℚ 𝕜 ((j.factorial : ℚ)⁻¹) * A₁ p ^ j) *
            (algebraMap ℚ 𝕜 (((γ p - j).factorial : ℚ)⁻¹) * A₂ p ^ (γ p - j)) := by ring
  · simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [← Finset.sum_sigma
        (f := fun p : Σ _ : ι × ℕ+ →₀ ℕ, ι × ℕ+ →₀ ℕ ↦
          createCoeff A₁ p.2 * createCoeff A₂ (p.1 - p.2) * f (α - p.1)),
      ← Finset.sum_sigma
        (f := fun p : Σ _ : ι × ℕ+ →₀ ℕ, ι × ℕ+ →₀ ℕ ↦
          createCoeff A₁ p.1 * (createCoeff A₂ p.2 * f (α - p.1 - p.2)))]
    refine Finset.sum_bij' (fun p _ ↦ ⟨p.2, p.1 - p.2⟩) (fun q _ ↦ ⟨q.1 + q.2, q.1⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨γ, δ⟩ h
      simp only [Finset.mem_sigma, mem_subMultiIndices_iff] at h ⊢
      exact ⟨h.2.trans h.1, fun p ↦ by
        have h1p := h.1 p; have h2p := h.2 p
        simp only [Finsupp.coe_tsub, Pi.sub_apply]; omega⟩
    · rintro ⟨δ, η⟩ h
      simp only [Finset.mem_sigma, mem_subMultiIndices_iff] at h ⊢
      refine ⟨fun p ↦ ?_, le_self_add⟩
      have h1p := h.1 p; have h2p := h.2 p
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_tsub, Pi.sub_apply] at *; omega
    · rintro ⟨γ, δ⟩ h
      simp only [Finset.mem_sigma, mem_subMultiIndices_iff] at h
      refine Sigma.ext (Finsupp.ext fun p ↦ ?_) (heq_of_eq rfl)
      have h2p := h.2 p
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]; omega
    · rintro ⟨δ, η⟩ _
      refine Sigma.ext rfl (heq_of_eq (Finsupp.ext fun p ↦ ?_))
      simp only [Finsupp.coe_tsub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply]; omega
    · rintro ⟨γ, δ⟩ h
      simp only [Finset.mem_sigma, mem_subMultiIndices_iff] at h
      dsimp only
      rw [mul_assoc]; congr 2; congr 1
      refine Finsupp.ext fun p ↦ ?_
      have h2p := h.2 p; simp only [Finsupp.coe_tsub, Pi.sub_apply]; omega

/-- The normal-ordered bosonic vertex exponential `:exp(∑_p (A_p a†_p + B_p a_p)):` over any
commutative `ℚ`-algebra `𝕜`. -/
@[expose] noncomputable def normalOrderedExp (A B : ι × ℕ+ → 𝕜) :
    MultiFock ι 𝕜 →ₗ[𝕜] CompletedFock ι 𝕜 :=
  (expCreate A).comp ((toCompleted ι 𝕜).comp (expAnnihil B))

/-- Definitional equality for `PaperLib.EllipticBoson.normalOrderedExp`. -/
theorem normalOrderedExp_def (A B : ι × ℕ+ → 𝕜) :
    normalOrderedExp A B = (expCreate A).comp ((toCompleted ι 𝕜).comp (expAnnihil B)) := rfl

/-- Pointwise evaluation of `PaperLib.EllipticBoson.normalOrderedExp`. -/
@[grind =] theorem normalOrderedExp_apply (A B : ι × ℕ+ → 𝕜)
    (v : MultiFock ι 𝕜) (α : ι × ℕ+ →₀ ℕ) :
    normalOrderedExp A B v α = expCreate A (toCompleted ι 𝕜 (expAnnihil B v)) α := rfl

/-- The normal-ordered exponential of the zero sequences is
`PaperLib.EllipticBoson.toCompleted ι 𝕜`. -/
@[simp, grind =] theorem normalOrderedExp_zero :
    normalOrderedExp (0 : ι × ℕ+ → 𝕜) 0 = toCompleted ι 𝕜 := by
  rw [normalOrderedExp_def, expCreate_zero, expAnnihil_zero]
  ext v α; rfl

/-- Explicit diagonal matrix entry of `normalOrderedExp A B` on a basis state `|α⟩`, expressed via
`algebraMap ℚ 𝕜`. -/
theorem normalOrderedExp_single_diag (A B : ι × ℕ+ → 𝕜) (α : ι × ℕ+ →₀ ℕ) :
    normalOrderedExp A B (Finsupp.single α 1) α =
      ∏ p ∈ α.support, ∑ j ∈ Finset.range (α p + 1),
        algebraMap ℚ 𝕜 ((j.factorial : ℚ)⁻¹) * (((α p).choose j : 𝕜) * (A p * B p) ^ j) := by
  classical
  simp only [normalOrderedExp_apply, expCreate_apply, toCompleted_apply]
  have hterm : ∀ γ ∈ subMultiIndices α,
      createCoeff A γ * expAnnihil B (Finsupp.single α 1) (α - γ) =
      ∏ p ∈ γ.support,
        algebraMap ℚ 𝕜 (((γ p).factorial : ℚ)⁻¹) *
          (((α p).choose (γ p) : 𝕜) * (A p * B p) ^ (γ p)) := fun γ hγ ↦ by
    have hle : γ ≤ α := mem_subMultiIndices_iff.mp hγ
    rw [expAnnihil_single_apply, ite_eq_left_iff.mpr (fun h ↦ absurd tsub_le_self h)]
    have hsub : α - (α - γ) = γ := by
      ext p; simp only [Finsupp.coe_tsub, Pi.sub_apply]; have hp := hle p; omega
    rw [hsub, createCoeff_def, annihilCoeff_def, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ ↦ by rw [mul_pow]; ring
  rw [Finset.sum_congr rfl hterm]
  exact sum_subMultiIndices_prod α
    (fun p j ↦ algebraMap ℚ 𝕜 ((j.factorial : ℚ)⁻¹) * (((α p).choose j : 𝕜) * (A p * B p) ^ j))
    (fun _ ↦ by simp only [Nat.factorial_zero, Nat.cast_one, inv_one, map_one,
      Nat.choose_zero_right, pow_zero, mul_one])

/-- Off-diagonal matrix entry of `normalOrderedExp A B` between basis states `|β⟩` and `|α⟩`,
expressed via `algebraMap ℚ 𝕜`. -/
theorem normalOrderedExp_single_apply [DecidableEq ι] (A B : ι × ℕ+ → 𝕜) (β α : ι × ℕ+ →₀ ℕ) :
    normalOrderedExp A B (Finsupp.single β 1) α =
      ∏ p ∈ α.support ∪ β.support,
        ∑ c ∈ Finset.range (min (α p) (β p) + 1),
          (algebraMap ℚ 𝕜 (((α p - c).factorial : ℚ)⁻¹) * A p ^ (α p - c)) *
            (((β p).choose c : 𝕜) * B p ^ (β p - c)) := by
  simp only [normalOrderedExp_apply, expCreate_apply, toCompleted_apply]
  have hterm : ∀ γ ∈ subMultiIndices α,
      createCoeff A γ * expAnnihil B (Finsupp.single β 1) (α - γ) =
      if α - γ ≤ β then createCoeff A γ * annihilCoeff B β (β - (α - γ)) else 0 :=
    fun γ _ ↦ by
      rw [expAnnihil_single_apply]
      split_ifs
      · rfl
      · rw [mul_zero]
  rw [Finset.sum_congr rfl hterm]
  set μ : ι × ℕ+ →₀ ℕ := α ⊓ β
  have hbij : (∑ γ ∈ subMultiIndices α,
      if α - γ ≤ β then createCoeff A γ * annihilCoeff B β (β - (α - γ)) else 0) =
      ∑ η ∈ subMultiIndices μ, createCoeff A (α - η) * annihilCoeff B β (β - η) := by
    classical
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun γ _ ↦ α - γ)
      (fun γ hγ ↦ by
        rw [Finset.mem_filter, mem_subMultiIndices_iff] at hγ
        exact mem_subMultiIndices_iff.mpr (le_inf tsub_le_self hγ.2))
      (fun γ₁ h₁ γ₂ h₂ heq ↦ Finsupp.ext fun p ↦ by
        rw [Finset.mem_filter, mem_subMultiIndices_iff] at h₁ h₂
        have hp1 := h₁.1 p; have hp2 := h₂.1 p; have h3 := DFunLike.congr_fun heq p
        simp only [Finsupp.coe_tsub, Pi.sub_apply] at h3; omega)
      (fun η hη ↦ by
        rw [mem_subMultiIndices_iff, le_inf_iff] at hη
        refine ⟨α - η, Finset.mem_filter.mpr ⟨mem_subMultiIndices_iff.mpr tsub_le_self, fun p ↦ ?_⟩,
          Finsupp.ext fun p ↦ ?_⟩
        · have hp1 := hη.1 p; have hp2 := hη.2 p
          simp only [Finsupp.coe_tsub, Pi.sub_apply]; omega
        · have hp1 := hη.1 p; simp only [Finsupp.coe_tsub, Pi.sub_apply]; omega)
      (fun γ hγ ↦ by
        rw [Finset.mem_filter, mem_subMultiIndices_iff] at hγ
        have hsub : α - (α - γ) = γ := Finsupp.ext fun p ↦ by
          have hp := hγ.1 p; simp only [Finsupp.coe_tsub, Pi.sub_apply]; omega
        rw [hsub])
  rw [hbij]
  set S := α.support ∪ β.support
  have hμsub : μ.support ⊆ S :=
    (Finsupp.support_mono (@inf_le_left (ι × ℕ+ →₀ ℕ) _ α β)).trans Finset.subset_union_left
  have hprod_each : ∀ η ∈ subMultiIndices μ,
      createCoeff A (α - η) * annihilCoeff B β (β - η) =
      ∏ p ∈ S, (algebraMap ℚ 𝕜 (((α p - η p).factorial : ℚ)⁻¹) * A p ^ (α p - η p)) *
        (((β p).choose (η p) : 𝕜) * B p ^ (β p - η p)) := fun η hη ↦ by
    have hle := mem_subMultiIndices_iff.mp hη
    rw [createCoeff_def, annihilCoeff_def,
      Finset.prod_subset (Finsupp.support_tsub.trans Finset.subset_union_left) (fun p _ hp ↦ by
        rw [Finsupp.notMem_support_iff.mp hp, Nat.factorial_zero, Nat.cast_one, inv_one,
          map_one, one_mul, pow_zero]),
      Finset.prod_subset (Finsupp.support_tsub.trans Finset.subset_union_right) (fun p _ hp ↦ by
        rw [Finsupp.notMem_support_iff.mp hp, Nat.choose_zero_right, Nat.cast_one, pow_zero,
          mul_one]),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    have hηβ : η p ≤ β p := (hle.trans (@inf_le_right (ι × ℕ+ →₀ ℕ) _ α β)) p
    simp only [Finsupp.coe_tsub, Pi.sub_apply, Nat.choose_symm hηβ]
  rw [Finset.sum_congr rfl hprod_each,
    sum_subMultiIndices_prod_on μ S hμsub
      (fun p c ↦ (algebraMap ℚ 𝕜 (((α p - c).factorial : ℚ)⁻¹) * A p ^ (α p - c)) *
        (((β p).choose c : 𝕜) * B p ^ (β p - c))),
    ← Finset.prod_sdiff hμsub]
  congr 1
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have h0 : min (α p) (β p) = 0 := Finsupp.notMem_support_iff.mp (Finset.mem_sdiff.mp hp).2
  rw [h0, zero_add, Finset.sum_range_one]

end CreationAndNormalOrdered

section FieldQuotients

variable {ι 𝕜 : Type*} [Field 𝕜] [Algebra ℚ 𝕜]

/-- Over any field `𝕜` equipped with `[Algebra ℚ 𝕜]`, `PaperLib.EllipticBoson.createCoeff` agrees
with the field quotient product `∏_{p ∈ γ.support} A(p)^{γ(p)} / γ(p)!`. -/
theorem createCoeff_eq_prod_div (A : ι × ℕ+ → 𝕜) (γ : ι × ℕ+ →₀ ℕ) :
    createCoeff A γ = ∏ p ∈ γ.support, A p ^ (γ p) / ((γ p).factorial : 𝕜) := by
  rw [createCoeff_def]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [map_inv₀, map_natCast, mul_comm, ← div_eq_mul_inv]

/-- Explicit diagonal matrix entry of `normalOrderedExp A B` on a basis state `|α⟩` in quotient
form. -/
theorem normalOrderedExp_single_diag_div (A B : ι × ℕ+ → 𝕜) (α : ι × ℕ+ →₀ ℕ) :
    normalOrderedExp A B (Finsupp.single α 1) α =
      ∏ p ∈ α.support, ∑ j ∈ Finset.range (α p + 1),
        ((α p).choose j : 𝕜) * (A p * B p) ^ j / (j.factorial : 𝕜) := by
  rw [normalOrderedExp_single_diag]
  refine Finset.prod_congr rfl fun p _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_inv₀, map_natCast, mul_comm, ← div_eq_mul_inv]

/-- Off-diagonal matrix entry of `normalOrderedExp A B` between basis states `|β⟩` and `|α⟩`
in quotient form. -/
theorem normalOrderedExp_single_apply_div [DecidableEq ι] (A B : ι × ℕ+ → 𝕜)
    (β α : ι × ℕ+ →₀ ℕ) :
    normalOrderedExp A B (Finsupp.single β 1) α =
      ∏ p ∈ α.support ∪ β.support,
        ∑ c ∈ Finset.range (min (α p) (β p) + 1),
          (A p ^ (α p - c) / (((α p - c).factorial : 𝕜))) *
            (((β p).choose c : 𝕜) * B p ^ (β p - c)) := by
  rw [normalOrderedExp_single_apply]
  refine Finset.prod_congr rfl fun p _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  congr 1
  rw [map_inv₀, map_natCast, mul_comm, ← div_eq_mul_inv]

end FieldQuotients

end BosonicExponentials

section TwistedLattice

/-- A normalized additive `2`-cocycle on an additive monoid `L` with values in `𝕜ˣ`. -/
class IsLatticeCocycle {𝕜 L : Type*} [CommSemiring 𝕜] [AddMonoid L]
    (ε : L → L → 𝕜ˣ) : Prop where
  /-- The additive `2`-cocycle identity ensuring associativity of the twisted lattice product. -/
  cocycle (α β γ : L) : ε (α + β) γ * ε α β = ε β γ * ε α (β + γ)
  /-- Left normalization at `0 : L`. -/
  zero_left (α : L) : ε 0 α = 1

/-- Right normalization `ε α 0 = 1` of a lattice `2`-cocycle. -/
theorem IsLatticeCocycle.zero_right {𝕜 L : Type*} [CommSemiring 𝕜] [AddMonoid L]
    {ε : L → L → 𝕜ˣ} [IsLatticeCocycle ε] (α : L) : ε α 0 = 1 := by
  have h := IsLatticeCocycle.cocycle (ε := ε) α 0 0
  rwa [add_zero, add_zero, IsLatticeCocycle.zero_left (ε := ε), one_mul, mul_eq_right] at h

/-- Bridge from an additive lattice `2`-cocycle on `L` to a factor set on `Multiplicative L`. -/
def latticeCocycleToFactorSet {𝕜 L : Type*} [Monoid 𝕜] (ε : L → L → 𝕜ˣ) :
    Multiplicative L → Multiplicative L → 𝕜ˣ :=
  fun a b ↦ ε (Multiplicative.toAdd a) (Multiplicative.toAdd b)

/-- Definitional equality for `PaperLib.EllipticBoson.latticeCocycleToFactorSet`. -/
theorem latticeCocycleToFactorSet_def {𝕜 L : Type*} [Monoid 𝕜] (ε : L → L → 𝕜ˣ)
    (a b : Multiplicative L) :
    latticeCocycleToFactorSet ε a b = ε (Multiplicative.toAdd a) (Multiplicative.toAdd b) := by rfl

/-- Evaluation of `PaperLib.EllipticBoson.latticeCocycleToFactorSet` on
`Multiplicative.ofAdd`. -/
@[simp, grind =] theorem latticeCocycleToFactorSet_ofAdd {𝕜 L : Type*} [Monoid 𝕜] (ε : L → L → 𝕜ˣ)
    (α β : L) :
    latticeCocycleToFactorSet ε (Multiplicative.ofAdd α) (Multiplicative.ofAdd β) = ε α β := by
  rfl

instance instIsFactorSetLatticeCocycle {𝕜 L : Type*} [CommSemiring 𝕜] [AddMonoid L]
    (ε : L → L → 𝕜ˣ) [IsLatticeCocycle ε] :
    TauCeti.IsFactorSet (latticeCocycleToFactorSet ε) where
  cocycle a b c := IsLatticeCocycle.cocycle (ε := ε)
    (Multiplicative.toAdd a) (Multiplicative.toAdd b) (Multiplicative.toAdd c)
  one_left a := IsLatticeCocycle.zero_left (ε := ε) (Multiplicative.toAdd a)

/-- The Frenkel--Kac twisted lattice group algebra `𝕜_ε[L]` built on
`TauCeti.twistedMonoidAlgebra`. -/
abbrev TwistedLatticeAlg (𝕜 L : Type*) [CommSemiring 𝕜] [AddMonoid L]
    (ε : L → L → 𝕜ˣ) [IsLatticeCocycle ε] : Type _ :=
  ↥(TauCeti.twistedMonoidAlgebra 𝕜 (Multiplicative L) (latticeCocycleToFactorSet ε))

/-- The basis generator `e^α` of `TwistedLatticeAlg 𝕜 L ε` associated to `α : L`. -/
noncomputable def latticeGen {𝕜 L : Type*} [CommSemiring 𝕜] [AddMonoid L]
    (ε : L → L → 𝕜ˣ) [IsLatticeCocycle ε] (α : L) : TwistedLatticeAlg 𝕜 L ε :=
  TauCeti.TwistedMonoidAlgebra.of (Multiplicative.ofAdd α)

/-- Definitional equality for `PaperLib.EllipticBoson.latticeGen`. -/
theorem latticeGen_def {𝕜 L : Type*} [CommSemiring 𝕜] [AddMonoid L]
    (ε : L → L → 𝕜ˣ) [IsLatticeCocycle ε] (α : L) :
    latticeGen (𝕜 := 𝕜) ε α = TauCeti.TwistedMonoidAlgebra.of (Multiplicative.ofAdd α) := by rfl

/-- The generator at `0 : L` is the multiplicative unit `1`. -/
@[simp, grind =] theorem latticeGen_zero {𝕜 L : Type*} [CommSemiring 𝕜] [AddMonoid L]
    (ε : L → L → 𝕜ˣ) [IsLatticeCocycle ε] : latticeGen (𝕜 := 𝕜) ε 0 = 1 :=
  TauCeti.TwistedMonoidAlgebra.of_one

/-- Multiplication law in the twisted lattice algebra: `e^α * e^β = ε(α, β) • e^{α + β}`. -/
@[simp, grind =] theorem latticeGen_mul {𝕜 L : Type*} [CommSemiring 𝕜] [AddMonoid L]
    (ε : L → L → 𝕜ˣ) [IsLatticeCocycle ε] (α β : L) :
    latticeGen (𝕜 := 𝕜) ε α * latticeGen ε β = (ε α β : 𝕜) • latticeGen ε (α + β) :=
  TauCeti.TwistedMonoidAlgebra.of_mul_of (Multiplicative.ofAdd α) (Multiplicative.ofAdd β)

/-- Every generator `e^α` is a unit when `L` is an additive group. -/
theorem isUnit_latticeGen {𝕜 L : Type*} [CommSemiring 𝕜] [AddGroup L]
    (ε : L → L → 𝕜ˣ) [IsLatticeCocycle ε] (α : L) : IsUnit (latticeGen (𝕜 := 𝕜) ε α) :=
  TauCeti.TwistedMonoidAlgebra.isUnit_of (Multiplicative.ofAdd α)

/-- The commutator bicharacter `c(α, β) = ε(α, β) * ε(β, α)⁻¹` of a lattice `2`-cocycle `ε`. -/
def commutatorFactor {𝕜 L : Type*} [Monoid 𝕜] (ε : L → L → 𝕜ˣ) (α β : L) : 𝕜ˣ :=
  ε α β * (ε β α)⁻¹

/-- Definitional equality for `PaperLib.EllipticBoson.commutatorFactor`. -/
theorem commutatorFactor_def {𝕜 L : Type*} [Monoid 𝕜] (ε : L → L → 𝕜ˣ) (α β : L) :
    commutatorFactor ε α β = ε α β * (ε β α)⁻¹ := by rfl

/-- Skew-symmetry `c(α, β) * c(β, α) = 1` of the commutator factor. -/
@[simp, grind =] theorem commutatorFactor_mul_swap {𝕜 L : Type*} [CommMonoid 𝕜]
    (ε : L → L → 𝕜ˣ) (α β : L) : commutatorFactor ε α β * commutatorFactor ε β α = 1 := by
  simp [commutatorFactor_def, mul_comm, mul_left_comm]

/-- On the diagonal, `c(α, α) = 1`. -/
@[simp, grind =] theorem commutatorFactor_self {𝕜 L : Type*} [Monoid 𝕜]
    (ε : L → L → 𝕜ˣ) (α : L) : commutatorFactor ε α α = 1 := by simp [commutatorFactor_def]

/-- **Braiding relation in the twisted lattice group algebra** of an abelian lattice `L`:
`e^α * e^β = (ε(α, β) * ε(β, α)⁻¹) • (e^β * e^α)`. -/
theorem latticeGen_braiding {𝕜 L : Type*} [CommSemiring 𝕜] [AddCommGroup L]
    (ε : L → L → 𝕜ˣ) [IsLatticeCocycle ε] (α β : L) :
    latticeGen (𝕜 := 𝕜) ε α * latticeGen ε β =
      ((commutatorFactor ε α β : 𝕜ˣ) : 𝕜) • (latticeGen ε β * latticeGen ε α) := by
  rw [latticeGen_mul, latticeGen_mul, add_comm β α, smul_smul, ← Units.val_mul,
    commutatorFactor_def, mul_assoc, inv_mul_cancel, mul_one]

/-- Explicit Frenkel--Kac sign `2`-cocycle `ε(α, β) = (-1)^{B(α, β)}` from `B : L →+ L →+ ℤ`. -/
def signCocycle {𝕜 L : Type*} [CommRing 𝕜] [AddCommGroup L]
    (B : L →+ L →+ ℤ) (α β : L) : 𝕜ˣ := (-1 : 𝕜ˣ) ^ (B α β)

/-- Definitional equality for `PaperLib.EllipticBoson.signCocycle`. -/
theorem signCocycle_def {𝕜 L : Type*} [CommRing 𝕜] [AddCommGroup L]
    (B : L →+ L →+ ℤ) (α β : L) : signCocycle (𝕜 := 𝕜) B α β = (-1 : 𝕜ˣ) ^ (B α β) := by rfl

instance instIsLatticeCocycleSignCocycle {𝕜 L : Type*} [CommRing 𝕜] [AddCommGroup L]
    (B : L →+ L →+ ℤ) : IsLatticeCocycle (signCocycle (𝕜 := 𝕜) B) where
  cocycle α β γ := by
    simp only [signCocycle_def, map_add, AddMonoidHom.add_apply, ← zpow_add]; congr 1; ring
  zero_left _ := by simp [signCocycle_def]

/-- Commutator factor of `PaperLib.EllipticBoson.signCocycle`: `(-1)^{B(α, β) - B(β, α)}`. -/
theorem commutatorFactor_signCocycle {𝕜 L : Type*} [CommRing 𝕜] [AddCommGroup L]
    (B : L →+ L →+ ℤ) (α β : L) :
    commutatorFactor (signCocycle (𝕜 := 𝕜) B) α β = (-1 : 𝕜ˣ) ^ (B α β - B β α) := by
  rw [commutatorFactor_def, signCocycle_def, signCocycle_def, ← zpow_neg, ← zpow_add,
    sub_eq_add_neg]

end TwistedLattice

section Examples

-- Non-degenerate evaluations over `ℚ` and `[Field 𝕜] [CharZero 𝕜]`.
example :
    normalOrderedExp (fun _ : Unit × ℕ+ ↦ (1 : ℚ)) (fun _ ↦ 1)
      (vacuum Unit ℚ) (Finsupp.single ((), 1) 2) = 1 / 2 := by
  rw [vacuum_def, normalOrderedExp_single_apply_div]
  have hsupp : (Finsupp.single ((), (1 : ℕ+)) 2).support = {((), (1 : ℕ+))} :=
    Finsupp.support_single _ (Nat.succ_ne_zero 1)
  rw [hsupp, Finsupp.support_zero, Finset.union_empty, Finset.prod_singleton,
    Finsupp.single_eq_same, Finsupp.zero_apply, min_eq_right (Nat.zero_le 2), zero_add,
    Finset.sum_range_one]
  simp only [Nat.sub_zero, one_pow, Nat.factorial_two, Nat.cast_ofNat, Nat.choose_zero_right,
    Nat.cast_one, pow_zero, mul_one]

example (A B : Unit × ℕ+ → ℚ) :
    normalOrderedExp A B
        (Finsupp.single (Finsupp.single ((), (1 : ℕ+)) 1 : Unit × ℕ+ →₀ ℕ) (1 : ℚ))
        (Finsupp.single ((), (1 : ℕ+)) 1) =
      1 + A ((), 1) * B ((), 1) := by
  rw [normalOrderedExp_single_diag_div]
  have hsupp : (Finsupp.single ((), (1 : ℕ+)) 1).support = {((), (1 : ℕ+))} :=
    Finsupp.support_single _ Nat.one_ne_zero
  rw [hsupp, Finset.prod_singleton, Finsupp.single_eq_same, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.factorial_zero,
    div_one, Nat.choose_self, pow_one, one_mul, Nat.factorial_one]

example {ι 𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (A B : ι × ℕ+ → 𝕜) :
    normalOrderedExp (0 : ι × ℕ+ → 𝕜) 0 = toCompleted ι 𝕜 ∧
      expCreate (A + B) = expCreate A * expCreate B :=
  ⟨normalOrderedExp_zero, expCreate_add A B⟩

end Examples

end PaperLib.EllipticBoson
