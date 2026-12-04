module

public import PaperLib.InformationTheory.Cryptography.ConditionalDisclosure.Basic
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Linear Conditional Disclosure of Secrets, Overlap Projections, and Capacity

Foundational formalization of vector-linear Conditional Disclosure of Secrets (CDS) schemes over
fields, noise-overlap projections, subspace-invariant signal alignment, linear CDS capacity, and
the bridge to entropic CDS capacity in Lean under standard Lean axioms:

1. **Linear CDS schemes and overlap projections** (`PaperLib.InformationTheory.LinearCDSScheme`,
   `PaperLib.InformationTheory.LinearCDSScheme.noiseRowSpan`,
   `PaperLib.InformationTheory.LinearCDSScheme.noiseOverlapDim`,
   `PaperLib.InformationTheory.LinearCDSScheme.IsOverlapProjection`,
   `PaperLib.InformationTheory.LinearCDSScheme.exists_isOverlapProjection`,
   `PaperLib.InformationTheory.LinearCDSScheme.mul_eq_comp_of_mul_noise_mem`,
   `PaperLib.InformationTheory.LinearCDSScheme.rank_secret_diff_eq_of_isOverlapProjection`,
   `PaperLib.InformationTheory.LinearCDSScheme.secret_proj_eq_iff_of_isOverlapProjection`):
   `LinearCDSScheme` models linear CDS schemes with full-row-rank shared-noise precoders
   `(noiseMatrix v).rank = N` (with `0 < N`), which rules out unmasked secret coordinates on
   vertices without unqualified neighbors and is essential for basis-invariance of
   `IsOverlapProjection` and the `1 / 2` linear capacity upper bound on arbitrary qualified graphs;
   intersection subspaces `noiseRowSpan u ⊓ noiseRowSpan v` of dimension `noiseOverlapDim u v`;
   existence of overlap projection pairs `(Pu, Pv)`; unique factorization of row-aligned matrices
   through `Pu`; and basis-invariance of both the qualified secret-difference rank and the
   unqualified secret-projection equality.
2. **Linear feasibility, alignment laws, and capacity**
   (`PaperLib.InformationTheory.LinearCDSScheme.IsFeasible`,
   `PaperLib.InformationTheory.LinearCDSScheme.isFeasible_iff_forall`,
   `PaperLib.InformationTheory.LinearCDSScheme.IsFeasible.noiseAlignment`,
   `PaperLib.InformationTheory.LinearCDSScheme.IsFeasible.signalAlignment`,
   `PaperLib.InformationTheory.LinearCDSScheme.IsFeasible.mul_secret_eq_of_mul_noise_eq`,
   `PaperLib.InformationTheory.LinearCDSScheme.rate`,
   `PaperLib.InformationTheory.CDSInstance.AchievableLinearRate`,
   `PaperLib.InformationTheory.CDSInstance.linearCapacity`,
   `PaperLib.InformationTheory.CDSInstance.le_linearCapacity_of_isFeasible`,
   `PaperLib.InformationTheory.CDSInstance.linearCapacity_le_half_of_qualified_adj`):
   equivalence of existential and universal overlap-projection feasibility, qualified noise
   alignment `S.L ≤ S.noiseOverlapDim u v`, unqualified signal alignment, subspace-invariant signal
   alignment for arbitrary noise-aligned matrices, and the `1 / 2` capacity upper bound on
   arbitrary qualified graphs.
3. **Entropic embedding and non-vacuity witnesses**
   (`PaperLib.InformationTheory.LinearCDSScheme.toEntropicCDSScheme`,
   `PaperLib.InformationTheory.LinearCDSScheme.toEntropicCDSScheme_isCDSScheme`,
   `PaperLib.InformationTheory.CDSInstance.linearCapacity_le_entropicCapacity`,
   `PaperLib.InformationTheory.LinearCDSScheme.eqTwoBitScheme`,
   `PaperLib.InformationTheory.LinearCDSScheme.eqTwoBitScheme_isFeasible`,
   `PaperLib.InformationTheory.CDSInstance.eqTwoBitWitness_linearCapacity`):
   every feasible finite-field linear CDS scheme induces an entropic CDS scheme of identical rate
   (via linear decoding on qualified pairs and affine translation invariance of uniform shared
   randomness on unqualified pairs), yielding `G.linearCapacity ≤ G.entropicCapacity`, together
   with a concrete `ZMod 2` non-vacuity witness achieving rate `1 / 2`.

## Main definitions

- `PaperLib.InformationTheory.LinearCDSScheme`,
  `PaperLib.InformationTheory.LinearCDSScheme.noiseRowSpan`,
  `PaperLib.InformationTheory.LinearCDSScheme.noiseOverlapDim`,
  `PaperLib.InformationTheory.LinearCDSScheme.IsOverlapProjection`,
  `PaperLib.InformationTheory.LinearCDSScheme.IsFeasible`,
  `PaperLib.InformationTheory.LinearCDSScheme.rate`,
  `PaperLib.InformationTheory.CDSInstance.AchievableLinearRate`,
  `PaperLib.InformationTheory.CDSInstance.linearCapacity`,
  `PaperLib.InformationTheory.LinearCDSScheme.toEntropicCDSScheme`,
  `PaperLib.InformationTheory.LinearCDSScheme.eqTwoBitScheme`.

## Main results

- `PaperLib.InformationTheory.LinearCDSScheme.exists_isOverlapProjection`,
  `PaperLib.InformationTheory.LinearCDSScheme.mul_eq_comp_of_mul_noise_mem`,
  `PaperLib.InformationTheory.LinearCDSScheme.rank_secret_diff_eq_of_isOverlapProjection`,
  `PaperLib.InformationTheory.LinearCDSScheme.secret_proj_eq_iff_of_isOverlapProjection`,
  `PaperLib.InformationTheory.LinearCDSScheme.isFeasible_iff_forall`,
  `PaperLib.InformationTheory.LinearCDSScheme.IsFeasible.noiseAlignment`,
  `PaperLib.InformationTheory.LinearCDSScheme.IsFeasible.signalAlignment`,
  `PaperLib.InformationTheory.LinearCDSScheme.IsFeasible.mul_secret_eq_of_mul_noise_eq`,
  `PaperLib.InformationTheory.CDSInstance.linearCapacity_le_half_of_qualified_adj`,
  `PaperLib.InformationTheory.LinearCDSScheme.toEntropicCDSScheme_isCDSScheme`,
  `PaperLib.InformationTheory.CDSInstance.linearCapacity_le_entropicCapacity`,
  `PaperLib.InformationTheory.LinearCDSScheme.eqTwoBitScheme_isFeasible`,
  `PaperLib.InformationTheory.CDSInstance.eqTwoBitWitness_linearCapacity`.

## References

- Y. Gertner, Y. Ishai, E. Kushilevitz, and T. Malkin, *Protecting data privacy in private
  information retrieval schemes*, Journal of Computer and System Sciences (2000),
  doi:10.1006/jcss.1999.1689.
- R. Cramer, I. B. Damgård, and J. B. Nielsen, *Secure Multiparty Computation and Secret Sharing*,
  Cambridge University Press (2015), doi:10.1017/CBO9781107337756.
-/

public section

noncomputable section

open scoped BigOperators Matrix ProbabilityTheory

/-! ### 1. Linear CDS Schemes, Overlap Projections, Feasibility, and Capacity -/

open InformationTheory

namespace PaperLib.InformationTheory

section LinearHelpers

private lemma range_eq_range_row {m n K : Type*} (M : Matrix m n K) :
    Set.range M = Set.range M.row := rfl

private lemma vecMul_injective_of_rank_eq {K : Type*} [Field K] {r c : ℕ}
    {M : Matrix (Fin r) (Fin c) K} (hrank : M.rank = r) : Function.Injective M.vecMul := by
  rw [← Matrix.coe_vecMulLinear, ← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  have h := M.vecMulLinear.finrank_range_add_finrank_ker
  rw [range_vecMulLinear, ← Matrix.rank_eq_finrank_span_row, hrank,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  omega

private lemma eq_of_mul_eq_of_rank_eq {K : Type*} [Field K] {m n c : ℕ}
    {M : Matrix (Fin n) (Fin c) K} (hrank : M.rank = n) {A B : Matrix (Fin m) (Fin n) K}
    (h : A * M = B * M) : A = B := by
  have hinj := vecMul_injective_of_rank_eq hrank
  ext i j
  have hi : (A i) ᵥ* M = (B i) ᵥ* M := by
    ext k
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using congr_fun (congr_fun h i) k
  exact congr_fun (hinj hi) j

private lemma exists_left_inv_of_rank_eq {K : Type*} [Field K] {r c : ℕ}
    {C : Matrix (Fin r) (Fin c) K} (hrank : C.rank = c) :
    ∃ R : Matrix (Fin c) (Fin r) K, R * C = 1 := by
  have hsurj : Cᵀ.mulVec.Surjective := by
    rw [Matrix.mulVec_surjective_iff_rank_eq_card, Matrix.rank_transpose, hrank, Fintype.card_fin]
  choose row hrow using fun i : Fin c ↦ hsurj (Pi.single i (1 : K))
  refine ⟨Matrix.of row, ?_⟩
  ext i j
  have hij := congr_fun (hrow i) j
  rw [Matrix.mulVec, dotProduct] at hij
  rw [Matrix.mul_apply]
  have hsum : (∑ j_1, Matrix.of row i j_1 * C j_1 j) = ∑ i_1, Cᵀ j i_1 * row i i_1 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.of_apply, Matrix.transpose_apply, mul_comm]
  rw [hsum, hij]
  by_cases hij_eq : i = j
  · subst hij_eq
    simp
  · simp [Matrix.one_apply_ne hij_eq, Ne.symm hij_eq]

end LinearHelpers

/-- A vector-linear Conditional Disclosure of Secrets (CDS) scheme over a field `K` for Alice's
input type `α` and Bob's input type `β`: each party input `v : α ⊕ β` is assigned a secret
precoding matrix `secretMatrix v : Matrix (Fin N) (Fin L) K` and a full-row-rank shared-noise
precoding matrix `noiseMatrix v : Matrix (Fin N) (Fin LZ) K` (`(noiseMatrix v).rank = N`, with
`0 < N`). Requiring full row rank on every shared-noise precoder rules out unmasked secret
coordinates on vertices without unqualified neighbors and is essential for basis-invariance of
`IsOverlapProjection` and the `1 / 2` linear capacity upper bound on arbitrary qualified
graphs (including instances with no unqualified edges, such as `CDSInstance.trivialSingleEdge`). -/
structure LinearCDSScheme (α β K : Type*) [Field K] where
  /-- Length of the secret vector over `K`. -/
  L : ℕ
  /-- Length of the shared random noise vector over `K`. -/
  LZ : ℕ
  /-- Per-party message length over `K`. -/
  N : ℕ
  /-- Positivity of the per-party message length `N`. -/
  N_pos : 0 < N
  /-- Secret encoding matrix assigned to each vertex `v : α ⊕ β`. -/
  secretMatrix : α ⊕ β → Matrix (Fin N) (Fin L) K
  /-- Shared-noise encoding matrix assigned to each vertex `v : α ⊕ β`. -/
  noiseMatrix : α ⊕ β → Matrix (Fin N) (Fin LZ) K
  /-- Every party's noise encoding matrix has full row rank `N`. -/
  noiseMatrix_rank : ∀ v, (noiseMatrix v).rank = N

namespace LinearCDSScheme

section OverlapAndFeasibility

variable {α β K : Type*} [Field K]

/-- The row space of `S.noiseMatrix v` inside `Fin S.LZ → K`. -/
def noiseRowSpan (S : LinearCDSScheme α β K) (v : α ⊕ β) : Submodule K (Fin S.LZ → K) :=
  Submodule.span K (Set.range (S.noiseMatrix v))

/-- Definitional unfolding of `LinearCDSScheme.noiseRowSpan`. -/
theorem noiseRowSpan_def (S : LinearCDSScheme α β K) (v : α ⊕ β) :
    S.noiseRowSpan v = Submodule.span K (Set.range (S.noiseMatrix v)) := by rfl

/-- Because `S.noiseMatrix v` has full row rank `S.N`, its row space has dimension `S.N`. -/
theorem finrank_noiseRowSpan (S : LinearCDSScheme α β K) (v : α ⊕ β) :
    Module.finrank K (S.noiseRowSpan v) = S.N := by
  rw [noiseRowSpan_def, range_eq_range_row, ← Matrix.rank_eq_finrank_span_row,
    S.noiseMatrix_rank v]

/-- The dimension `Module.finrank K ↥(S.noiseRowSpan u ⊓ S.noiseRowSpan v)` of the common noise
subspace shared by vertices `u` and `v`. -/
def noiseOverlapDim (S : LinearCDSScheme α β K) (u v : α ⊕ β) : ℕ :=
  Module.finrank K ↥(S.noiseRowSpan u ⊓ S.noiseRowSpan v)

/-- Definitional unfolding of `LinearCDSScheme.noiseOverlapDim`. -/
theorem noiseOverlapDim_def (S : LinearCDSScheme α β K) (u v : α ⊕ β) :
    S.noiseOverlapDim u v = Module.finrank K ↥(S.noiseRowSpan u ⊓ S.noiseRowSpan v) := by rfl

/-- Symmetry of `LinearCDSScheme.noiseOverlapDim` in its two vertex arguments. -/
theorem noiseOverlapDim_comm (S : LinearCDSScheme α β K) (u v : α ⊕ β) :
    S.noiseOverlapDim u v = S.noiseOverlapDim v u := by
  rw [noiseOverlapDim_def, noiseOverlapDim_def, inf_comm]

/-- The noise overlap dimension between `u` and `v` is at most `S.N`. -/
theorem noiseOverlapDim_le_left (S : LinearCDSScheme α β K) (u v : α ⊕ β) :
    S.noiseOverlapDim u v ≤ S.N := by
  rw [noiseOverlapDim_def, ← S.finrank_noiseRowSpan u]
  exact Submodule.finrank_mono inf_le_left

/-- The noise overlap dimension between `u` and `v` is at most `S.N` (right bound). -/
theorem noiseOverlapDim_le_right (S : LinearCDSScheme α β K) (u v : α ⊕ β) :
    S.noiseOverlapDim u v ≤ S.N := by
  rw [noiseOverlapDim_comm]
  exact S.noiseOverlapDim_le_left v u

/-- A pair `(Pu, Pv)` of `S.noiseOverlapDim u v × S.N` matrices over `K` is an *overlap
projection* for `(u, v)` if `Pu * S.noiseMatrix u = Pv * S.noiseMatrix v` and both `Pu` and `Pv`
have full row rank `S.noiseOverlapDim u v`. -/
def IsOverlapProjection (S : LinearCDSScheme α β K) (u v : α ⊕ β)
    (Pu Pv : Matrix (Fin (S.noiseOverlapDim u v)) (Fin S.N) K) : Prop :=
  Pu * S.noiseMatrix u = Pv * S.noiseMatrix v ∧
    Pu.rank = S.noiseOverlapDim u v ∧ Pv.rank = S.noiseOverlapDim u v

/-- Definitional unfolding of `LinearCDSScheme.IsOverlapProjection`. -/
theorem isOverlapProjection_def (S : LinearCDSScheme α β K) (u v : α ⊕ β)
    (Pu Pv : Matrix (Fin (S.noiseOverlapDim u v)) (Fin S.N) K) :
    S.IsOverlapProjection u v Pu Pv =
      (Pu * S.noiseMatrix u = Pv * S.noiseMatrix v ∧
        Pu.rank = S.noiseOverlapDim u v ∧ Pv.rank = S.noiseOverlapDim u v) := by rfl

private lemma span_range_mul_noise_eq (S : LinearCDSScheme α β K) {u v : α ⊕ β}
    {Pu Pv : Matrix (Fin (S.noiseOverlapDim u v)) (Fin S.N) K}
    (hP : S.IsOverlapProjection u v Pu Pv) :
    Submodule.span K (Set.range (Pu * S.noiseMatrix u)) = S.noiseRowSpan u ⊓ S.noiseRowSpan v := by
  have hle :
      Submodule.span K (Set.range (Pu * S.noiseMatrix u)) ≤
        S.noiseRowSpan u ⊓ S.noiseRowSpan v := by
    rw [Submodule.span_le]
    rintro w ⟨i, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [noiseRowSpan_def, range_eq_range_row, ← range_vecMulLinear]
      refine ⟨Pu i, ?_⟩
      ext k
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
    · rw [hP.1, noiseRowSpan_def, range_eq_range_row, ← range_vecMulLinear]
      refine ⟨Pv i, ?_⟩
      ext k
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
  have hPu_inj : Function.Injective Pu.vecMul := vecMul_injective_of_rank_eq hP.2.1
  have hMu_inj : Function.Injective (S.noiseMatrix u).vecMul :=
    vecMul_injective_of_rank_eq (S.noiseMatrix_rank u)
  have hprod_inj : Function.Injective (Pu * S.noiseMatrix u).vecMul := by
    have hcomp : (Pu * S.noiseMatrix u).vecMul = (S.noiseMatrix u).vecMul ∘ Pu.vecMul := by
      ext a j
      exact (Matrix.vecMul_vecMul a Pu (S.noiseMatrix u) ▸ rfl)
    rw [hcomp]
    exact hMu_inj.comp hPu_inj
  have hli : LinearIndependent K (Pu * S.noiseMatrix u).row :=
    Matrix.vecMul_injective_iff.1 hprod_inj
  have hfin :
      Module.finrank K ↥(Submodule.span K (Set.range (Pu * S.noiseMatrix u))) =
        Module.finrank K ↥(S.noiseRowSpan u ⊓ S.noiseRowSpan v) := by
    rw [range_eq_range_row, ← Matrix.rank_eq_finrank_span_row, hli.rank_matrix, Fintype.card_fin,
      noiseOverlapDim_def]
  exact Submodule.eq_of_le_of_finrank_eq hle hfin

private lemma linearIndependent_row_of_mul_noise_eq {d N LZ : ℕ}
    {P : Matrix (Fin d) (Fin N) K} {M : Matrix (Fin N) (Fin LZ) K}
    {v : Fin d → (Fin LZ → K)} (hv_li : LinearIndependent K v)
    (hPM : ∀ i, (P * M) i = v i) :
    LinearIndependent K P.row := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : (∑ i, c i • v i) = 0 := by
    have hrow : (∑ i, c i • P i) = ∑ i, c i • P.row i := rfl
    have hmul : (∑ i, c i • P i) ᵥ* M = 0 := by
      rw [hrow, hc, Matrix.zero_vecMul]
    ext k
    have hk := congr_fun hmul k
    simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at hk ⊢
    calc
      (∑ i, c i * v i k)
          = ∑ i, c i * ((P * M) i k) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hPM i]
      _ = ∑ i, ∑ j, c i * P i j * M j k := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc]
      _ = ∑ j, (∑ i, c i * P i j) * M j k := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul]
      _ = 0 := hk
  exact Fintype.linearIndependent_iff.1 hv_li c hsum

/-- Every pair of vertices `(u, v)` admits at least one overlap projection `(Pu, Pv)`. -/
theorem exists_isOverlapProjection (S : LinearCDSScheme α β K) (u v : α ⊕ β) :
    ∃ Pu Pv, S.IsOverlapProjection u v Pu Pv := by
  classical
  let W := S.noiseRowSpan u ⊓ S.noiseRowSpan v
  let b₀ := Module.Free.chooseBasis K ↥W
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex K ↥W) = S.noiseOverlapDim u v :=
    (Module.finrank_eq_card_chooseBasisIndex K ↥W).symm.trans (S.noiseOverlapDim_def u v).symm
  let b : Module.Basis (Fin (S.noiseOverlapDim u v)) K ↥W :=
    b₀.reindex (Fintype.equivFinOfCardEq hcard)
  have hmem_u : ∀ i, (b i).1 ∈ LinearMap.range (S.noiseMatrix u).vecMulLinear := fun i ↦ by
    rw [range_vecMulLinear, ← range_eq_range_row, ← noiseRowSpan_def]
    exact (b i).2.1
  have hmem_v : ∀ i, (b i).1 ∈ LinearMap.range (S.noiseMatrix v).vecMulLinear := fun i ↦ by
    rw [range_vecMulLinear, ← range_eq_range_row, ← noiseRowSpan_def]
    exact (b i).2.2
  choose pu hpu using hmem_u
  choose pv hpv using hmem_v
  let Pu : Matrix (Fin (S.noiseOverlapDim u v)) (Fin S.N) K := Matrix.of pu
  let Pv : Matrix (Fin (S.noiseOverlapDim u v)) (Fin S.N) K := Matrix.of pv
  have hPu_mul : ∀ i, (Pu * S.noiseMatrix u) i = (b i).1 := fun i ↦ by
    ext k
    simpa [Pu, Matrix.mul_apply, Matrix.vecMul, dotProduct] using congr_fun (hpu i) k
  have hPv_mul : ∀ i, (Pv * S.noiseMatrix v) i = (b i).1 := fun i ↦ by
    ext k
    simpa [Pv, Matrix.mul_apply, Matrix.vecMul, dotProduct] using congr_fun (hpv i) k
  have heq : Pu * S.noiseMatrix u = Pv * S.noiseMatrix v := by
    ext i k
    rw [congr_fun (hPu_mul i) k, congr_fun (hPv_mul i) k]
  have hb_li : LinearIndependent K (fun i ↦ (b i).1) :=
    b.linearIndependent.map' W.subtype W.ker_subtype
  have hPu_li : LinearIndependent K Pu.row :=
    linearIndependent_row_of_mul_noise_eq hb_li hPu_mul
  have hPv_li : LinearIndependent K Pv.row :=
    linearIndependent_row_of_mul_noise_eq hb_li hPv_mul
  refine ⟨Pu, Pv, heq, ?_, ?_⟩
  · simpa using hPu_li.rank_matrix
  · simpa using hPv_li.rank_matrix

/-- Any matrix `Q : Matrix (Fin m) (Fin S.N) K` whose image under right multiplication by
`S.noiseMatrix u` has every row inside `S.noiseRowSpan u ⊓ S.noiseRowSpan v` factors uniquely as
`Q = A * Pu` for any overlap projection `(Pu, Pv)` of `(u, v)`. -/
theorem mul_eq_comp_of_mul_noise_mem (S : LinearCDSScheme α β K) {m : ℕ} {u v : α ⊕ β}
    {Pu Pv : Matrix (Fin (S.noiseOverlapDim u v)) (Fin S.N) K}
    (hP : S.IsOverlapProjection u v Pu Pv) (Q : Matrix (Fin m) (Fin S.N) K)
    (hQ : ∀ i, (Q * S.noiseMatrix u) i ∈ S.noiseRowSpan u ⊓ S.noiseRowSpan v) :
    ∃! A : Matrix (Fin m) (Fin (S.noiseOverlapDim u v)) K, Q = A * Pu := by
  have hspan :
      LinearMap.range (Pu * S.noiseMatrix u).vecMulLinear =
        S.noiseRowSpan u ⊓ S.noiseRowSpan v := by
    rw [range_vecMulLinear, ← range_eq_range_row]
    exact S.span_range_mul_noise_eq hP
  have hex : ∀ i, ∃ a : Fin (S.noiseOverlapDim u v) → K,
      a ᵥ* (Pu * S.noiseMatrix u) = (Q * S.noiseMatrix u) i := fun i ↦ by
    have hi : (Q * S.noiseMatrix u) i ∈ LinearMap.range (Pu * S.noiseMatrix u).vecMulLinear :=
      hspan ▸ hQ i
    exact hi
  choose row hrow using hex
  let A : Matrix (Fin m) (Fin (S.noiseOverlapDim u v)) K := Matrix.of row
  have hQ_eq : Q = A * Pu := by
    refine eq_of_mul_eq_of_rank_eq (S.noiseMatrix_rank u) ?_
    rw [Matrix.mul_assoc]
    ext i k
    have hik := (congr_fun (hrow i) k).symm
    simpa [A, Matrix.mul_apply, Matrix.vecMul, dotProduct] using hik
  refine ⟨A, hQ_eq, fun A' hQ' ↦ ?_⟩
  exact eq_of_mul_eq_of_rank_eq hP.2.1 (hQ'.symm.trans hQ_eq)

private lemma exists_inv_change_of_isOverlapProjection (S : LinearCDSScheme α β K)
    {u v : α ⊕ β} {Pu Pv Pu' Pv' : Matrix (Fin (S.noiseOverlapDim u v)) (Fin S.N) K}
    (hP : S.IsOverlapProjection u v Pu Pv) (hP' : S.IsOverlapProjection u v Pu' Pv') :
    ∃ A B : Matrix (Fin (S.noiseOverlapDim u v)) (Fin (S.noiseOverlapDim u v)) K,
      A * B = 1 ∧ B * A = 1 ∧ Pu' = A * Pu ∧ Pv' = A * Pv := by
  have hmem' : ∀ i, (Pu' * S.noiseMatrix u) i ∈ S.noiseRowSpan u ⊓ S.noiseRowSpan v := fun i ↦ by
    rw [← S.span_range_mul_noise_eq hP']
    exact Submodule.subset_span ⟨i, rfl⟩
  have hmem : ∀ i, (Pu * S.noiseMatrix u) i ∈ S.noiseRowSpan u ⊓ S.noiseRowSpan v := fun i ↦ by
    rw [← S.span_range_mul_noise_eq hP]
    exact Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨A, hA, _⟩ := S.mul_eq_comp_of_mul_noise_mem hP Pu' hmem'
  obtain ⟨B, hB, _⟩ := S.mul_eq_comp_of_mul_noise_mem hP' Pu hmem
  have hBA : B * A = 1 := by
    refine eq_of_mul_eq_of_rank_eq hP.2.1 ?_
    rw [Matrix.mul_assoc, ← hA, ← hB, Matrix.one_mul]
  have hAB : A * B = 1 := by
    refine eq_of_mul_eq_of_rank_eq hP'.2.1 ?_
    rw [Matrix.mul_assoc, ← hB, ← hA, Matrix.one_mul]
  have hPv' : Pv' = A * Pv := by
    refine eq_of_mul_eq_of_rank_eq (S.noiseMatrix_rank v) ?_
    rw [← hP'.1, hA, Matrix.mul_assoc, hP.1, Matrix.mul_assoc]
  exact ⟨A, B, hAB, hBA, hA, hPv'⟩

/-- The rank of `Pu * S.secretMatrix u - Pv * S.secretMatrix v` is independent of the choice of
overlap projection `(Pu, Pv)` for `(u, v)`. -/
theorem rank_secret_diff_eq_of_isOverlapProjection (S : LinearCDSScheme α β K) {u v : α ⊕ β}
    {Pu Pv Pu' Pv' : Matrix (Fin (S.noiseOverlapDim u v)) (Fin S.N) K}
    (hP : S.IsOverlapProjection u v Pu Pv) (hP' : S.IsOverlapProjection u v Pu' Pv') :
    (Pu * S.secretMatrix u - Pv * S.secretMatrix v).rank =
      (Pu' * S.secretMatrix u - Pv' * S.secretMatrix v).rank := by
  obtain ⟨A, B, hAB, hBA, hPu', hPv'⟩ := S.exists_inv_change_of_isOverlapProjection hP hP'
  have hA_unit : IsUnit A := ⟨⟨A, B, hAB, hBA⟩, rfl⟩
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hA_unit
  rw [hPu', hPv', Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_sub]
  exact (Matrix.rank_mul_eq_right_of_isUnit_det A _ hA_det).symm

/-- The secret-projection equality `Pu * S.secretMatrix u = Pv * S.secretMatrix v` is independent
of the choice of overlap projection `(Pu, Pv)` for `(u, v)`. -/
theorem secret_proj_eq_iff_of_isOverlapProjection (S : LinearCDSScheme α β K) {u v : α ⊕ β}
    {Pu Pv Pu' Pv' : Matrix (Fin (S.noiseOverlapDim u v)) (Fin S.N) K}
    (hP : S.IsOverlapProjection u v Pu Pv) (hP' : S.IsOverlapProjection u v Pu' Pv') :
    Pu * S.secretMatrix u = Pv * S.secretMatrix v ↔
      Pu' * S.secretMatrix u = Pv' * S.secretMatrix v := by
  obtain ⟨A, B, _, hBA, hPu', hPv'⟩ := S.exists_inv_change_of_isOverlapProjection hP hP'
  rw [hPu', hPv', Matrix.mul_assoc, Matrix.mul_assoc]
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  calc
    Pu * S.secretMatrix u = 1 * (Pu * S.secretMatrix u) := (Matrix.one_mul _).symm
    _ = (B * A) * (Pu * S.secretMatrix u) := by rw [hBA]
    _ = B * (A * (Pu * S.secretMatrix u)) := Matrix.mul_assoc _ _ _
    _ = B * (A * (Pv * S.secretMatrix v)) := by rw [h]
    _ = (B * A) * (Pv * S.secretMatrix v) := (Matrix.mul_assoc _ _ _).symm
    _ = Pv * S.secretMatrix v := by rw [hBA, Matrix.one_mul]

/-- Feasibility of a linear CDS scheme `S` for a characteristic graph instance `G`:
(1) for every qualified edge `(u, v)`, some (equivalently, every) overlap projection `(Pu, Pv)`
    satisfies `(Pu * S.secretMatrix u - Pv * S.secretMatrix v).rank = S.L` (correctness), and
(2) for every unqualified edge `(u, v)`, some (equivalently, every) overlap projection `(Pu, Pv)`
    satisfies `Pu * S.secretMatrix u = Pv * S.secretMatrix v` (security). -/
def IsFeasible (S : LinearCDSScheme α β K) (G : CDSInstance α β) : Prop :=
  (∀ u v, G.qualifiedGraph.Adj u v →
    ∃ Pu Pv, S.IsOverlapProjection u v Pu Pv ∧
      (Pu * S.secretMatrix u - Pv * S.secretMatrix v).rank = S.L) ∧
  (∀ u v, G.unqualifiedGraph.Adj u v →
    ∃ Pu Pv, S.IsOverlapProjection u v Pu Pv ∧
      Pu * S.secretMatrix u = Pv * S.secretMatrix v)

/-- Definitional unfolding of `LinearCDSScheme.IsFeasible`. -/
theorem isFeasible_def (S : LinearCDSScheme α β K) (G : CDSInstance α β) :
    S.IsFeasible G =
      ((∀ u v, G.qualifiedGraph.Adj u v →
        ∃ Pu Pv, S.IsOverlapProjection u v Pu Pv ∧
          (Pu * S.secretMatrix u - Pv * S.secretMatrix v).rank = S.L) ∧
      (∀ u v, G.unqualifiedGraph.Adj u v →
        ∃ Pu Pv, S.IsOverlapProjection u v Pu Pv ∧
          Pu * S.secretMatrix u = Pv * S.secretMatrix v)) := by rfl

/-- Universal-quantifier characterization of `LinearCDSScheme.IsFeasible`: feasibility holds if
and only if the correctness and security conditions hold for *every* overlap projection
`(Pu, Pv)`. -/
theorem isFeasible_iff_forall (S : LinearCDSScheme α β K) (G : CDSInstance α β) :
    S.IsFeasible G ↔
      (∀ u v Pu Pv, G.qualifiedGraph.Adj u v → S.IsOverlapProjection u v Pu Pv →
        (Pu * S.secretMatrix u - Pv * S.secretMatrix v).rank = S.L) ∧
      (∀ u v Pu Pv, G.unqualifiedGraph.Adj u v → S.IsOverlapProjection u v Pu Pv →
        Pu * S.secretMatrix u = Pv * S.secretMatrix v) := by
  refine ⟨fun hS ↦ ⟨fun u v Pu Pv hadj hP ↦ ?_, fun u v Pu Pv hadj hP ↦ ?_⟩,
    fun h ↦ ⟨fun u v hadj ↦ ?_, fun u v hadj ↦ ?_⟩⟩
  · obtain ⟨Pu₀, Pv₀, hP₀, hrank⟩ := hS.1 u v hadj
    rwa [S.rank_secret_diff_eq_of_isOverlapProjection hP hP₀]
  · obtain ⟨Pu₀, Pv₀, hP₀, heq⟩ := hS.2 u v hadj
    rwa [S.secret_proj_eq_iff_of_isOverlapProjection hP hP₀]
  · obtain ⟨Pu, Pv, hP⟩ := S.exists_isOverlapProjection u v
    exact ⟨Pu, Pv, hP, h.1 u v Pu Pv hadj hP⟩
  · obtain ⟨Pu, Pv, hP⟩ := S.exists_isOverlapProjection u v
    exact ⟨Pu, Pv, hP, h.2 u v Pu Pv hadj hP⟩

/-- **Noise alignment**: on any qualified edge `(u, v)` of a feasible linear CDS scheme `S`, the
noise overlap dimension `S.noiseOverlapDim u v` is at least the secret length `S.L`. -/
theorem IsFeasible.noiseAlignment {S : LinearCDSScheme α β K} {G : CDSInstance α β}
    (hS : S.IsFeasible G) {u v : α ⊕ β} (hadj : G.qualifiedGraph.Adj u v) :
    S.L ≤ S.noiseOverlapDim u v := by
  obtain ⟨Pu, Pv, _, hrank⟩ := hS.1 u v hadj
  exact hrank ▸ Matrix.rank_le_height _

/-- **Signal alignment**: on any unqualified edge `(u, v)` of a feasible linear CDS scheme `S`, any
overlap projection `(Pu, Pv)` satisfies `Pu * S.secretMatrix u = Pv * S.secretMatrix v`. -/
theorem IsFeasible.signalAlignment {S : LinearCDSScheme α β K} {G : CDSInstance α β}
    (hS : S.IsFeasible G) {u v : α ⊕ β} (hadj : G.unqualifiedGraph.Adj u v)
    {Pu Pv : Matrix (Fin (S.noiseOverlapDim u v)) (Fin S.N) K}
    (hP : S.IsOverlapProjection u v Pu Pv) :
    Pu * S.secretMatrix u = Pv * S.secretMatrix v :=
  (S.isFeasible_iff_forall G).1 hS |>.2 u v Pu Pv hadj hP

/-- **Subspace-invariant signal alignment**: on any unqualified edge `(u, v)` of a feasible linear
CDS scheme `S`, for any `m : ℕ` and any matrices `Qu Qv : Matrix (Fin m) (Fin S.N) K`,
`Qu * S.noiseMatrix u = Qv * S.noiseMatrix v` implies
`Qu * S.secretMatrix u = Qv * S.secretMatrix v`. -/
theorem IsFeasible.mul_secret_eq_of_mul_noise_eq {S : LinearCDSScheme α β K}
    {G : CDSInstance α β} (hS : S.IsFeasible G) {m : ℕ} {u v : α ⊕ β}
    (hadj : G.unqualifiedGraph.Adj u v) {Qu Qv : Matrix (Fin m) (Fin S.N) K}
    (hnoise : Qu * S.noiseMatrix u = Qv * S.noiseMatrix v) :
    Qu * S.secretMatrix u = Qv * S.secretMatrix v := by
  obtain ⟨Pu, Pv, hP⟩ := S.exists_isOverlapProjection u v
  have hmem : ∀ i, (Qu * S.noiseMatrix u) i ∈ S.noiseRowSpan u ⊓ S.noiseRowSpan v := fun i ↦ by
    refine ⟨?_, ?_⟩
    · rw [noiseRowSpan_def, range_eq_range_row, ← range_vecMulLinear]
      exact ⟨Qu i, by ext k; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]⟩
    · rw [hnoise, noiseRowSpan_def, range_eq_range_row, ← range_vecMulLinear]
      exact ⟨Qv i, by ext k; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]⟩
  obtain ⟨A, hQu, _⟩ := S.mul_eq_comp_of_mul_noise_mem hP Qu hmem
  have hQv : Qv = A * Pv := by
    refine eq_of_mul_eq_of_rank_eq (S.noiseMatrix_rank v) ?_
    rw [← hnoise, hQu, Matrix.mul_assoc, hP.1, Matrix.mul_assoc]
  rw [hQu, hQv, Matrix.mul_assoc, Matrix.mul_assoc, hS.signalAlignment hadj hP]

/-- The communication rate `S.L / (2 * S.N)` of a linear CDS scheme `S`. -/
def rate (S : LinearCDSScheme α β K) : ℝ := (S.L : ℝ) / (2 * S.N)

/-- Definitional unfolding of `LinearCDSScheme.rate`. -/
theorem rate_def (S : LinearCDSScheme α β K) : S.rate = (S.L : ℝ) / (2 * S.N) := by rfl

/-- The communication rate `S.rate` of any linear CDS scheme is nonnegative. -/
theorem rate_nonneg (S : LinearCDSScheme α β K) : 0 ≤ S.rate := by
  rw [rate_def]
  positivity

/-- Whenever `G.qualifiedGraph` has at least one edge, every feasible linear CDS scheme `S` for `G`
satisfies `S.rate ≤ 1 / 2`. -/
theorem IsFeasible.rate_le_half {S : LinearCDSScheme α β K} {G : CDSInstance α β}
    (hS : S.IsFeasible G) {u v : α ⊕ β} (hadj : G.qualifiedGraph.Adj u v) :
    S.rate ≤ 1 / 2 := by
  have hL : S.L ≤ S.N := (hS.noiseAlignment hadj).trans (S.noiseOverlapDim_le_left u v)
  have hN_pos : (0 : ℝ) < S.N := Nat.cast_pos.2 S.N_pos
  have hL_real : (S.L : ℝ) ≤ S.N := Nat.cast_le.2 hL
  rw [S.rate_def]
  calc
    (S.L : ℝ) / (2 * S.N) ≤ (S.N : ℝ) / (2 * S.N) :=
      div_le_div_of_nonneg_right hL_real (by positivity)
    _ = 1 / 2 := by field_simp

end OverlapAndFeasibility

end LinearCDSScheme

namespace CDSInstance

section LinearCapacity

variable {α β : Type*} (G : CDSInstance α β)

/-- A nonnegative real rate `R` is *linearly achievable* for `G` if there exist a finite field
`F` and a feasible linear CDS scheme `S : LinearCDSScheme α β F` for `G` with `R ≤ S.rate`. -/
def AchievableLinearRate (R : ℝ) : Prop :=
  0 ≤ R ∧ ∃ (F : Type) (_ : Field F) (_ : Fintype F)
    (S : LinearCDSScheme α β F), S.IsFeasible G ∧ R ≤ S.rate

/-- Definitional unfolding of `CDSInstance.AchievableLinearRate`. -/
theorem achievableLinearRate_def (R : ℝ) :
    G.AchievableLinearRate R =
      (0 ≤ R ∧ ∃ (F : Type) (_ : Field F) (_ : Fintype F)
        (S : LinearCDSScheme α β F), S.IsFeasible G ∧ R ≤ S.rate) := by rfl

/-- Downward closure of `CDSInstance.AchievableLinearRate` on `[0, ∞)`. -/
theorem achievableLinearRate_of_le {G : CDSInstance α β} {R₁ R₂ : ℝ} (h0 : 0 ≤ R₁)
    (h12 : R₁ ≤ R₂) (h2 : G.AchievableLinearRate R₂) : G.AchievableLinearRate R₁ := by
  obtain ⟨_, F, _, _, S, hS, hR₂⟩ := h2
  exact ⟨h0, F, inferInstance, inferInstance, S, hS, h12.trans hR₂⟩

/-- The *linear CDS capacity* of `G`, defined as the supremum of all linearly achievable CDS
rates for `G`. -/
def linearCapacity : ℝ := sSup {R : ℝ | G.AchievableLinearRate R}

/-- Definitional unfolding of `CDSInstance.linearCapacity`. -/
theorem linearCapacity_def :
    G.linearCapacity = sSup {R : ℝ | G.AchievableLinearRate R} := by rfl

/-- The linear CDS capacity of any characteristic graph instance `G` is nonnegative. -/
theorem linearCapacity_nonneg : 0 ≤ G.linearCapacity :=
  Real.sSup_nonneg fun _ hR ↦ hR.1

/-- Whenever `G.qualifiedGraph` has at least one edge, `G.linearCapacity ≤ 1 / 2`. -/
theorem linearCapacity_le_half_of_qualified_adj {G : CDSInstance α β} {u v : α ⊕ β}
    (hadj : G.qualifiedGraph.Adj u v) :
    G.linearCapacity ≤ 1 / 2 := by
  rw [linearCapacity_def]
  by_cases hne : {R : ℝ | G.AchievableLinearRate R}.Nonempty
  · refine csSup_le hne ?_
    rintro R ⟨_, F, _, _, S, hS, hR⟩
    exact hR.trans (hS.rate_le_half hadj)
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]
    norm_num

/-- Whenever `G.qualifiedGraph` has an edge and `S.IsFeasible G`, `S.rate ≤ G.linearCapacity`. -/
theorem le_linearCapacity_of_isFeasible {F : Type} [Field F] [Finite F]
    {G : CDSInstance α β} {S : LinearCDSScheme α β F}
    (hS : S.IsFeasible G) {u v : α ⊕ β} (hadj : G.qualifiedGraph.Adj u v) :
    S.rate ≤ G.linearCapacity := by
  let _ := Fintype.ofFinite F
  exact le_csSup
    ⟨1 / 2, fun _ ⟨_, _, _, _, S', hS', hR⟩ ↦ hR.trans (hS'.rate_le_half hadj)⟩
    ⟨S.rate_nonneg, F, inferInstance, inferInstance, S, hS, le_rfl⟩

end LinearCapacity

end CDSInstance

/-! ### 2. Bridge from Linear CDS Schemes to Entropic CDS Schemes -/

namespace LinearCDSScheme

section EntropicBridge

variable {α β K : Type*} [Field K]

/-- The entropic CDS scheme over `K` induced by a linear CDS scheme `S : LinearCDSScheme α β K`,
with encoding maps `encodeA x s z = (S.secretMatrix (Sum.inl x)).mulVec s +`
`(S.noiseMatrix (Sum.inl x)).mulVec z` and `encodeB y s z = (S.secretMatrix (Sum.inr y)).mulVec s +`
`(S.noiseMatrix (Sum.inr y)).mulVec z`. -/
def toEntropicCDSScheme (S : LinearCDSScheme α β K) : EntropicCDSScheme α β K where
  L := S.L
  LZ := S.LZ
  N := S.N
  N_pos := S.N_pos
  encodeA := fun x s z ↦
    (S.secretMatrix (Sum.inl x)).mulVec s + (S.noiseMatrix (Sum.inl x)).mulVec z
  encodeB := fun y s z ↦
    (S.secretMatrix (Sum.inr y)).mulVec s + (S.noiseMatrix (Sum.inr y)).mulVec z

/-- Definitional unfolding of `LinearCDSScheme.toEntropicCDSScheme`. -/
theorem toEntropicCDSScheme_def (S : LinearCDSScheme α β K) :
    S.toEntropicCDSScheme =
      { L := S.L
        LZ := S.LZ
        N := S.N
        N_pos := S.N_pos
        encodeA := fun x s z ↦
          (S.secretMatrix (Sum.inl x)).mulVec s + (S.noiseMatrix (Sum.inl x)).mulVec z
        encodeB := fun y s z ↦
          (S.secretMatrix (Sum.inr y)).mulVec s + (S.noiseMatrix (Sum.inr y)).mulVec z } := by
  rfl

/-- The induced entropic CDS scheme `S.toEntropicCDSScheme` has the exact same communication rate
as `S`. -/
@[simp]
theorem toEntropicCDSScheme_rate (S : LinearCDSScheme α β K) :
    S.toEntropicCDSScheme.rate = S.rate := by
  rw [EntropicCDSScheme.rate_def, rate_def]
  rfl

private lemma measurable_of_finite_singleton' {A B : Type*} [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace B] (f : A → B) : Measurable f :=
  fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet

private lemma map_equiv_uniformFintype' {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (e : Ω ≃ Ω) :
    (PMF.uniformFintype Ω).toMeasure.map e = (PMF.uniformFintype Ω).toMeasure := by
  refine MeasureTheory.Measure.ext_of_singleton fun y ↦ ?_
  rw [MeasureTheory.Measure.map_apply
      (measurable_of_finite_singleton' e) (measurableSet_singleton y),
    show (e ⁻¹' {y} : Set Ω) = {e.symm y} by ext x; simp [Equiv.eq_symm_apply],
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformFintype_apply, PMF.uniformFintype_apply]

private lemma exists_noise_witness_of_unqualified {S : LinearCDSScheme α β K}
    {G : CDSInstance α β} (hS : S.IsFeasible G) {u v : α ⊕ β}
    (hadj : G.unqualifiedGraph.Adj u v) (s : Fin S.L → K) :
    ∃ z₀ : Fin S.LZ → K,
      (S.noiseMatrix u).mulVec z₀ = (S.secretMatrix u).mulVec s ∧
      (S.noiseMatrix v).mulVec z₀ = (S.secretMatrix v).mulVec s := by
  let Nu := S.noiseMatrix u
  let Nv := S.noiseMatrix v
  let Mu := S.secretMatrix u
  let Mv := S.secretMatrix v
  let d := S.noiseOverlapDim u v
  obtain ⟨Pu, Pv, hP⟩ := S.exists_isOverlapProjection u v
  let B : Matrix (Fin S.N ⊕ Fin S.N) (Fin S.LZ) K := Matrix.of (Sum.elim Nu Nv)
  have hB_span :
      Submodule.span K (Set.range B.row) = S.noiseRowSpan u ⊔ S.noiseRowSpan v := by
    have hrange : Set.range B.row = Set.range Nu.row ∪ Set.range Nv.row := by
      ext w
      simp only [Set.mem_range, Set.mem_union, Sum.exists]
      rfl
    rw [hrange, Submodule.span_union, ← range_eq_range_row, ← range_eq_range_row,
      noiseRowSpan_def, noiseRowSpan_def]
  have hB_rank : B.rank + d = S.N + S.N := by
    dsimp only [d]
    rw [Matrix.rank_eq_finrank_span_row, hB_span, noiseOverlapDim_def,
      Submodule.finrank_sup_add_finrank_inf_eq, S.finrank_noiseRowSpan u, S.finrank_noiseRowSpan v]
  let e : (Fin S.N ⊕ Fin S.N → K) ≃ₗ[K] ((Fin S.N → K) × (Fin S.N → K)) :=
    { toFun := fun w ↦ (w ∘ Sum.inl, w ∘ Sum.inr)
      invFun := fun p ↦ Sum.elim p.1 p.2
      left_inv := fun w ↦ by ext (i | i) <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let φ : (Fin S.LZ → K) →ₗ[K] ((Fin S.N → K) × (Fin S.N → K)) :=
    e.toLinearMap.comp B.mulVecLin
  have hφ_apply : ∀ z : Fin S.LZ → K, φ z = (Nu *ᵥ z, Nv *ᵥ z) := fun z ↦ by
    ext i <;> rfl
  have hφ_range_dim : Module.finrank K (LinearMap.range φ) = B.rank := by
    rw [LinearMap.range_comp]
    exact (e.submoduleMap B.mulVecLin.range).finrank_eq.symm
  let Ψ : ((Fin S.N → K) × (Fin S.N → K)) →ₗ[K] (Fin d → K) :=
    { toFun := fun p ↦ Pu *ᵥ p.1 - Pv *ᵥ p.2
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Matrix.mulVec_add]
        abel
      map_smul' := fun c p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_smul, smul_sub, RingHom.id_apply] }
  have hrange_le_ker : LinearMap.range φ ≤ LinearMap.ker Ψ := by
    rintro _ ⟨z, rfl⟩
    rw [LinearMap.mem_ker, hφ_apply]
    change Pu *ᵥ (Nu *ᵥ z) - Pv *ᵥ (Nv *ᵥ z) = 0
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hP.1, sub_self]
  have hΨ_surj : LinearMap.range Ψ = ⊤ := by
    rw [LinearMap.range_eq_top]
    have hPu_surj : Pu.mulVec.Surjective := by
      rw [Matrix.mulVec_surjective_iff_rank_eq_card, hP.2.1, Fintype.card_fin]
    intro c
    obtain ⟨w₁, hw₁⟩ := hPu_surj c
    refine ⟨(w₁, 0), ?_⟩
    simp [Ψ, hw₁]
  have hΨ_ker_dim : d + Module.finrank K (LinearMap.ker Ψ) = S.N + S.N := by
    have hrn := Ψ.finrank_range_add_finrank_ker
    rw [hΨ_surj, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
    exact hrn
  have hdim_eq :
      Module.finrank K (LinearMap.range φ) = Module.finrank K (LinearMap.ker Ψ) := by
    omega
  have hrange_eq_ker : LinearMap.range φ = LinearMap.ker Ψ :=
    Submodule.eq_of_le_of_finrank_eq hrange_le_ker hdim_eq
  have hmem_ker : (Mu *ᵥ s, Mv *ᵥ s) ∈ LinearMap.ker Ψ := by
    rw [LinearMap.mem_ker]
    change Pu *ᵥ (Mu *ᵥ s) - Pv *ᵥ (Mv *ᵥ s) = 0
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hS.signalAlignment hadj hP, sub_self]
  have hmem_range : (Mu *ᵥ s, Mv *ᵥ s) ∈ LinearMap.range φ := hrange_eq_ker ▸ hmem_ker
  obtain ⟨z₀, hz₀⟩ := hmem_range
  rw [hφ_apply] at hz₀
  exact ⟨z₀, congrArg Prod.fst hz₀, congrArg Prod.snd hz₀⟩

/-- Every feasible linear CDS scheme `S` over a finite field `K` induces a valid entropic CDS
scheme `S.toEntropicCDSScheme` for the same characteristic graph instance `G`. -/
theorem toEntropicCDSScheme_isCDSScheme [Fintype K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    {S : LinearCDSScheme α β K} {G : CDSInstance α β} (hS : S.IsFeasible G) :
    S.toEntropicCDSScheme.IsCDSScheme G := by
  classical
  rw [EntropicCDSScheme.isCDSScheme_def]
  refine ⟨fun x y hadj ↦ ?_, fun x y hadj ↦ ?_⟩
  · obtain ⟨Pu, Pv, hP, hrank⟩ := hS.1 (Sum.inl x) (Sum.inr y) hadj
    let C := Pu * S.secretMatrix (Sum.inl x) - Pv * S.secretMatrix (Sum.inr y)
    obtain ⟨R, hRC⟩ := exists_left_inv_of_rank_eq (C := C) hrank
    let g : (Fin S.N → K) × (Fin S.N → K) → (Fin S.L → K) :=
      fun p ↦ R *ᵥ (Pu *ᵥ p.1 - Pv *ᵥ p.2)
    have hsec : S.toEntropicCDSScheme.secretRV = g ∘ S.toEntropicCDSScheme.jointSignalRV x y := by
      dsimp only [toEntropicCDSScheme]
      rw [EntropicCDSScheme.secretRV_def, EntropicCDSScheme.jointSignalRV_def]
      funext ⟨s, z⟩
      dsimp only [Function.comp_apply, g]
      have hdiff :
          Pu *ᵥ ((S.secretMatrix (Sum.inl x)).mulVec s + (S.noiseMatrix (Sum.inl x)).mulVec z) -
            Pv *ᵥ ((S.secretMatrix (Sum.inr y)).mulVec s + (S.noiseMatrix (Sum.inr y)).mulVec z) =
            C *ᵥ s := by
        rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hP.1]
        dsimp only [C]
        rw [Matrix.sub_mulVec]
        abel
      rw [hdiff, Matrix.mulVec_mulVec, hRC, Matrix.one_mulVec]
    rw [hsec]
    exact condEntropyRVReal_comp_self (measurable_of_finite_singleton' g)
      (measurable_of_finite_singleton' _).aemeasurable
  · rw [EntropicCDSScheme.secretRV_def,
      condEntropyRVReal_eq_shannonEntropyRVReal_iff measurable_fst.aemeasurable
        (measurable_of_finite_singleton' _).aemeasurable]
    choose z₀ hz₀A hz₀B using fun s : Fin S.L → K ↦
      exists_noise_witness_of_unqualified hS hadj s
    let Φ : ((Fin S.L → K) × (Fin S.LZ → K)) ≃ ((Fin S.L → K) × (Fin S.LZ → K)) :=
      { toFun := fun ω ↦ (ω.1, ω.2 + z₀ ω.1)
        invFun := fun ω ↦ (ω.1, ω.2 - z₀ ω.1)
        left_inv := fun ⟨s, z⟩ ↦ Prod.ext rfl (add_sub_cancel_right z (z₀ s))
        right_inv := fun ⟨s, z'⟩ ↦ Prod.ext rfl (sub_add_cancel z' (z₀ s)) }
    have hindep_add :
        (Prod.fst : (Fin S.L → K) × (Fin S.LZ → K) → Fin S.L → K)
          ⟂ᵢ[(PMF.uniformFintype ((Fin S.L → K) × (Fin S.LZ → K))).toMeasure]
          (fun ω : (Fin S.L → K) × (Fin S.LZ → K) ↦ ω.2 + z₀ ω.1) := by
      rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        (measurable_of_finite_singleton' _).aemeasurable]
      change (PMF.uniformFintype ((Fin S.L → K) × (Fin S.LZ → K))).toMeasure.map Φ =
        ((PMF.uniformFintype ((Fin S.L → K) × (Fin S.LZ → K))).toMeasure.map Prod.fst).prod
          ((PMF.uniformFintype ((Fin S.L → K) × (Fin S.LZ → K))).toMeasure.map (Prod.snd ∘ Φ))
      rw [← MeasureTheory.Measure.map_map measurable_snd (measurable_of_finite_singleton' Φ),
        map_equiv_uniformFintype' Φ]
      have hind :
          (Prod.fst : (Fin S.L → K) × (Fin S.LZ → K) → Fin S.L → K)
            ⟂ᵢ[(PMF.uniformFintype ((Fin S.L → K) × (Fin S.LZ → K))).toMeasure] Prod.snd := by
        have h0 := S.toEntropicCDSScheme.secretRV_indepFun_noiseRV
        rw [EntropicCDSScheme.secretRV_def, EntropicCDSScheme.noiseRV_def,
          EntropicCDSScheme.probMeasure_def] at h0
        exact h0
      rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        measurable_snd.aemeasurable] at hind
      rwa [show (fun ω : (Fin S.L → K) × (Fin S.LZ → K) ↦ (ω.1, ω.2)) = id from rfl,
        MeasureTheory.Measure.map_id] at hind
    let noisePair : (Fin S.LZ → K) → (Fin S.N → K) × (Fin S.N → K) :=
      fun z ↦ ((S.noiseMatrix (Sum.inl x)).mulVec z, (S.noiseMatrix (Sum.inr y)).mulVec z)
    have hsig :
        S.toEntropicCDSScheme.jointSignalRV x y =
          noisePair ∘ (fun ω : (Fin S.L → K) × (Fin S.LZ → K) ↦ ω.2 + z₀ ω.1) := by
      dsimp only [toEntropicCDSScheme]
      rw [EntropicCDSScheme.jointSignalRV_def]
      funext ⟨s, z⟩
      ext1
      · dsimp only [Function.comp_apply, noisePair]
        rw [Matrix.mulVec_add, hz₀A s, add_comm]
      · dsimp only [Function.comp_apply, noisePair]
        rw [Matrix.mulVec_add, hz₀B s, add_comm]
    rw [EntropicCDSScheme.probMeasure_def, hsig]
    exact hindep_add.comp measurable_id (measurable_of_finite_singleton' noisePair)

end EntropicBridge

end LinearCDSScheme

namespace CDSInstance

/-- The linear CDS capacity of any characteristic graph instance `G` is at most its entropic CDS
capacity: `G.linearCapacity ≤ G.entropicCapacity`. -/
theorem linearCapacity_le_entropicCapacity {α β : Type*} (G : CDSInstance α β) :
    G.linearCapacity ≤ G.entropicCapacity := by
  by_cases hq : ∃ x y, G.qualifiedGraph.Adj (Sum.inl x) (Sum.inr y)
  · obtain ⟨x, y, hadj⟩ := hq
    let S₀ : LinearCDSScheme α β (ZMod 2) :=
      { L := 0
        LZ := 1
        N := 1
        N_pos := Nat.one_pos
        secretMatrix := fun _ ↦ 0
        noiseMatrix := fun _ ↦ 1
        noiseMatrix_rank := fun _ ↦ by simp }
    have hS₀ : S₀.IsFeasible G := by
      refine ⟨fun u v _ ↦ ?_, fun u v _ ↦ ?_⟩
      · obtain ⟨Pu, Pv, hP⟩ := S₀.exists_isOverlapProjection u v
        refine ⟨Pu, Pv, hP, ?_⟩
        simp [S₀]
      · obtain ⟨Pu, Pv, hP⟩ := S₀.exists_isOverlapProjection u v
        refine ⟨Pu, Pv, hP, ?_⟩
        simp [S₀]
    have hne : {R : ℝ | G.AchievableLinearRate R}.Nonempty :=
      ⟨0, le_rfl, ZMod 2, inferInstance, inferInstance, S₀, hS₀, S₀.rate_nonneg⟩
    have hbdd : BddAbove {R : ℝ | G.AchievableEntropicRate R} := by
      refine ⟨1, fun R hR' ↦ ?_⟩
      rw [Set.mem_ofPred_eq, achievableEntropicRate_def] at hR'
      obtain ⟨_, _, _, _, _, _, _, hS', hR⟩ := hR'
      exact hR.trans (rate_le_one_of_isCDSScheme hS' hadj)
    rw [linearCapacity_def, entropicCapacity_def]
    refine csSup_le_csSup hbdd hne ?_
    rintro R ⟨h0, F, _, _, S, hS, hR⟩
    rw [Set.mem_ofPred_eq, achievableEntropicRate_def]
    let mF : MeasurableSpace F := ⊤
    have hMSC : MeasurableSingletonClass F := ⟨fun _ ↦ trivial⟩
    have hrate_eq : S.toEntropicCDSScheme.rate = S.rate := S.toEntropicCDSScheme_rate
    exact ⟨h0, F, inferInstance, inferInstance, mF, hMSC,
      S.toEntropicCDSScheme, S.toEntropicCDSScheme_isCDSScheme hS, hrate_eq ▸ hR⟩
  · have hnot_bdd : ¬ BddAbove {R : ℝ | G.AchievableLinearRate R} := by
      rintro ⟨B, hB⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (2 * B)
      let S : LinearCDSScheme α β (ZMod 2) :=
        { L := n
          LZ := 1
          N := 1
          N_pos := Nat.one_pos
          secretMatrix := fun _ ↦ 0
          noiseMatrix := fun _ ↦ 1
          noiseMatrix_rank := fun _ ↦ by simp }
      have hS : S.IsFeasible G := by
        refine ⟨fun u v huv ↦ False.elim ?_, fun u v _ ↦ ?_⟩
        · rcases u with x | y <;> rcases v with x' | y'
          · exact G.not_qualified_adj_inl_inl x x' huv
          · exact hq ⟨x, y', huv⟩
          · exact hq ⟨x', y, G.qualified_adj_comm.1 huv⟩
          · exact G.not_qualified_adj_inr_inr y y' huv
        · obtain ⟨Pu, Pv, hP⟩ := S.exists_isOverlapProjection u v
          refine ⟨Pu, Pv, hP, ?_⟩
          simp [S]
      have hrate_le : S.rate ≤ B :=
        hB ⟨S.rate_nonneg, ZMod 2, inferInstance, inferInstance, S, hS, le_rfl⟩
      have hrate_eq : S.rate = (n : ℝ) / 2 := by
        rw [LinearCDSScheme.rate_def]
        simp [S]
      linarith
    rw [linearCapacity_def, Real.sSup_of_not_bddAbove hnot_bdd]
    exact G.entropicCapacity_nonneg

end CDSInstance

/-! ### 3. Concrete Non-Vacuity Witnesses -/

namespace LinearCDSScheme

/-- Concrete `1`-bit secret, `1`-bit noise, `1`-bit per-party message linear CDS scheme over
`ZMod 2` for `CDSInstance.eqTwoBitWitness` (which has both qualified and unqualified pairs),
achieving communication rate `1 / 2`. -/
def eqTwoBitScheme : LinearCDSScheme Bool Bool (ZMod 2) where
  L := 1
  LZ := 1
  N := 1
  N_pos := Nat.one_pos
  secretMatrix := Sum.elim (fun x ↦ if x then 1 else 0) (fun y ↦ if y then 0 else 1)
  noiseMatrix := fun _ ↦ 1
  noiseMatrix_rank := fun _ ↦ by simp

/-- Definitional unfolding of `LinearCDSScheme.eqTwoBitScheme`. -/
theorem eqTwoBitScheme_def :
    eqTwoBitScheme =
      { L := 1
        LZ := 1
        N := 1
        N_pos := Nat.one_pos
        secretMatrix := Sum.elim (fun x ↦ if x then 1 else 0) (fun y ↦ if y then 0 else 1)
        noiseMatrix := fun _ ↦ 1
        noiseMatrix_rank := fun _ ↦ Matrix.rank_one.trans (Fintype.card_fin 1) } := by
  rfl

/-- The communication rate of `LinearCDSScheme.eqTwoBitScheme` is `1 / 2`. -/
theorem eqTwoBitScheme_rate : eqTwoBitScheme.rate = 1 / 2 := by
  rw [rate_def]
  norm_num [eqTwoBitScheme]

private lemma eqTwoBitScheme_noiseOverlapDim (u v : Bool ⊕ Bool) :
    eqTwoBitScheme.noiseOverlapDim u v = 1 := by
  have hspan : ∀ w0 : Bool ⊕ Bool, eqTwoBitScheme.noiseRowSpan w0 = ⊤ := fun w0 ↦ by
    rw [noiseRowSpan_def, eq_top_iff]
    intro w _
    rw [range_eq_range_row, Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun _ ↦ w ⟨0, Nat.one_pos⟩, ?_⟩
    ext j
    have hj : j = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 j.isLt)
    subst hj
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (⟨0, Nat.one_pos⟩ : Fin eqTwoBitScheme.N)]
    · simp [eqTwoBitScheme, Matrix.row]
    · intro k _ hk
      exact False.elim (hk (Fin.ext (Nat.lt_one_iff.1 k.isLt)))
    · intro h0
      exact False.elim (h0 (Finset.mem_univ _))
  rw [noiseOverlapDim_def, hspan u, hspan v, inf_top_eq, finrank_top,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  rfl

private lemma eqTwoBitScheme_overlapProj (u v : Bool ⊕ Bool) :
    ∃ P : Matrix (Fin (eqTwoBitScheme.noiseOverlapDim u v)) (Fin eqTwoBitScheme.N) (ZMod 2),
      eqTwoBitScheme.IsOverlapProjection u v P P ∧
        ∀ M : Matrix (Fin eqTwoBitScheme.N) (Fin eqTwoBitScheme.L) (ZMod 2),
          (P * M).rank = M.rank := by
  let e : Fin (eqTwoBitScheme.noiseOverlapDim u v) ≃ Fin 1 :=
    (Fin.castOrderIso (eqTwoBitScheme_noiseOverlapDim u v)).toEquiv
  let eN : Fin eqTwoBitScheme.N ≃ Fin 1 := (Fin.castOrderIso rfl).toEquiv
  let P : Matrix (Fin (eqTwoBitScheme.noiseOverlapDim u v)) (Fin eqTwoBitScheme.N) (ZMod 2) :=
    (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)).submatrix e eN
  have hP_rank : P.rank = eqTwoBitScheme.noiseOverlapDim u v := by
    dsimp only [P]
    rw [Matrix.rank_submatrix (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) e eN,
      Matrix.rank_one, Fintype.card_fin, eqTwoBitScheme_noiseOverlapDim]
  refine ⟨P, ⟨rfl, hP_rank, hP_rank⟩, fun M ↦ ?_⟩
  have heq : P * M = M.submatrix (e.trans eN.symm) (Equiv.refl (Fin eqTwoBitScheme.L)) := by
    ext i j
    have hj : j = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 j.isLt)
    subst hj
    rw [Matrix.mul_apply, Finset.sum_eq_single (⟨0, Nat.one_pos⟩ : Fin eqTwoBitScheme.N)]
    · have hei : e i = 0 := Fin.eq_zero (e i)
      have heN : eN ⟨0, Nat.one_pos⟩ = 0 := Fin.eq_zero _
      have hidx : (⟨0, Nat.one_pos⟩ : Fin eqTwoBitScheme.N) = eN.symm (e i) :=
        Fin.ext (Nat.lt_one_iff.1 (eN.symm (e i)).isLt).symm
      dsimp only [P]
      rw [Matrix.submatrix_apply, Matrix.submatrix_apply, Equiv.refl_apply, hei, heN,
        Matrix.one_apply_eq, one_mul, Equiv.trans_apply, hidx]
    · intro k _ hk
      exact False.elim (hk (Fin.ext (Nat.lt_one_iff.1 k.isLt)))
    · intro h0
      exact False.elim (h0 (Finset.mem_univ _))
  rw [heq]
  exact Matrix.rank_submatrix M (e.trans eN.symm) (Equiv.refl (Fin eqTwoBitScheme.L))

/-- `LinearCDSScheme.eqTwoBitScheme` is feasible for `CDSInstance.eqTwoBitWitness`, witnessing
joint non-vacuity of qualified correctness and unqualified security for linear CDS schemes. -/
theorem eqTwoBitScheme_isFeasible :
    eqTwoBitScheme.IsFeasible CDSInstance.eqTwoBitWitness := by
  let eL : Fin eqTwoBitScheme.L ≃ Fin eqTwoBitScheme.LZ := (Fin.castOrderIso rfl).toEquiv
  have hpos :
      (eqTwoBitScheme.secretMatrix (Sum.inl true) -
        eqTwoBitScheme.secretMatrix (Sum.inr true)).rank = eqTwoBitScheme.L := by
    have heq :
        eqTwoBitScheme.secretMatrix (Sum.inl true) -
          eqTwoBitScheme.secretMatrix (Sum.inr true) =
        (eqTwoBitScheme.noiseMatrix (Sum.inl true)).submatrix
          (Equiv.refl (Fin eqTwoBitScheme.N)) eL := by
      ext i j
      have hi : i = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 i.isLt)
      have hj : j = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 j.isLt)
      subst hi hj
      rfl
    rw [heq, Matrix.rank_submatrix, eqTwoBitScheme.noiseMatrix_rank]
    rfl
  have hneg :
      (eqTwoBitScheme.secretMatrix (Sum.inl false) -
        eqTwoBitScheme.secretMatrix (Sum.inr false)).rank = eqTwoBitScheme.L := by
    have heq :
        eqTwoBitScheme.secretMatrix (Sum.inl false) -
          eqTwoBitScheme.secretMatrix (Sum.inr false) =
        (eqTwoBitScheme.noiseMatrix (Sum.inl true)).submatrix
          (Equiv.refl (Fin eqTwoBitScheme.N)) eL := by
      ext i j
      have hi : i = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 i.isLt)
      have hj : j = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 j.isLt)
      subst hi hj
      decide
    rw [heq, Matrix.rank_submatrix, eqTwoBitScheme.noiseMatrix_rank]
    rfl
  have hwitness :
      CDSInstance.eqTwoBitWitness = CDSInstance.ofFunction Set.univ fun x y ↦ x == y := rfl
  refine ⟨fun u v hadj ↦ ?_, fun u v hadj ↦ ?_⟩
  · obtain ⟨P, hP, hrank_mul⟩ := eqTwoBitScheme_overlapProj u v
    refine ⟨P, P, hP, ?_⟩
    rw [← Matrix.mul_sub, hrank_mul]
    rcases u with x | y <;> rcases v with x' | y'
    · exact False.elim (CDSInstance.eqTwoBitWitness.not_qualified_adj_inl_inl x x' hadj)
    · rw [hwitness, CDSInstance.ofFunction_qualifiedGraph_adj_inl_inr] at hadj
      have hxy : x = y' := beq_iff_eq.1 hadj.2
      subst hxy
      rcases x with _ | _
      · exact hneg
      · exact hpos
    · rw [hwitness, CDSInstance.ofFunction_qualifiedGraph_adj_inr_inl] at hadj
      have hyx : x' = y := beq_iff_eq.1 hadj.2
      subst hyx
      rcases x' with _ | _
      · exact hpos
      · exact hneg
    · exact False.elim (CDSInstance.eqTwoBitWitness.not_qualified_adj_inr_inr y y' hadj)
  · obtain ⟨P, hP, _⟩ := eqTwoBitScheme_overlapProj u v
    refine ⟨P, P, hP, ?_⟩
    rcases u with x | y <;> rcases v with x' | y'
    · exact False.elim (CDSInstance.eqTwoBitWitness.not_unqualified_adj_inl_inl x x' hadj)
    · rw [hwitness, CDSInstance.ofFunction_unqualifiedGraph_adj_inl_inr] at hadj
      have hne : x ≠ y' := beq_eq_false_iff_ne.1 hadj.2
      rcases x with _ | _ <;> rcases y' with _ | _
      · exact False.elim (hne rfl)
      · rfl
      · rfl
      · exact False.elim (hne rfl)
    · rw [hwitness, CDSInstance.ofFunction_unqualifiedGraph_adj_inr_inl] at hadj
      have hne : x' ≠ y := beq_eq_false_iff_ne.1 hadj.2
      rcases y with _ | _ <;> rcases x' with _ | _
      · exact False.elim (hne rfl)
      · rfl
      · rfl
      · exact False.elim (hne rfl)
    · exact False.elim (CDSInstance.eqTwoBitWitness.not_unqualified_adj_inr_inr y y' hadj)

end LinearCDSScheme

namespace CDSInstance

/-- Concrete capacity evaluation `CDSInstance.eqTwoBitWitness.linearCapacity = 1 / 2`. -/
theorem eqTwoBitWitness_linearCapacity : eqTwoBitWitness.linearCapacity = 1 / 2 := by
  have hadj : eqTwoBitWitness.qualifiedGraph.Adj (Sum.inl true) (Sum.inr true) := by
    change (ofFunction Set.univ fun x y ↦ x == y).qualifiedGraph.Adj (Sum.inl true) (Sum.inr true)
    simp
  exact le_antisymm
    (linearCapacity_le_half_of_qualified_adj hadj)
    (LinearCDSScheme.eqTwoBitScheme_rate ▸
      le_linearCapacity_of_isFeasible LinearCDSScheme.eqTwoBitScheme_isFeasible hadj)

end CDSInstance

end PaperLib.InformationTheory

end
