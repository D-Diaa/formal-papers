module

public import PaperLib.InformationTheory.Coding.RankMetric
public import PaperLib.InformationTheory.Coding.SubspaceCode
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Trace.Basic

/-!
# Rank-Metric Codes, the Singleton Bound, Graph Lifting, and Delsarte Duality

This module develops the general theory of minimum-distance rank-metric codes, maximum rank
distance (MRD) codes, Koetter--Kschischang rectangular graph subspace lifting, semilinear
rank-metric equivalence and automorphism groups, and Delsarte's trace-duality theorem over fields:

1. **Rank-metric $d$-codes and MRD codes**:
   - `PaperLib.RankMetric.IsCode d C`: every pair of distinct matrices $A, B \in C$ satisfies
     $d \le \mathrm{rank}(A - B)$, with additive-subgroup and $F_0$-submodule collapse to nonzero
     elements.
   - `PaperLib.RankMetric.ncard_le_singletonBound`: Delsarte's Singleton-like upper bound
     $|C| \le |F|^{|n|(|m| - d + 1)}$ for $1 \le d \le |m|$.
   - `PaperLib.RankMetric.IsMRDCode d C`: rank-metric $d$-codes ($1 \le d \le |m| \le |n|$)
     achieving $|C| = |F|^{|n|(|m| - d + 1)}$, together with $F_0$-linear dimension characterization
     and row-puncturing permanence `PaperLib.RankMetric.isMRDCode_submatrix_rows`.
2. **Rectangular graph lifting to subspace codes**:
   - `PaperLib.RankMetric.rectGraphSubspace X`: $S_X = \{(u, X u) \mid u \in F^n\} \le F^n \times
     F^m$ has $\dim_F S_X = |n|$ and satisfies
     `SubspaceCode.subspaceDist (rectGraphSubspace X) (rectGraphSubspace Y) = 2 * (X - Y).rank`.
3. **Semilinear equivalence and automorphism groups**:
   - `PaperLib.RankMetric.semilinearAct P Q ρ`,
     `PaperLib.RankMetric.semilinearIsometrySubgroup`, `PaperLib.RankMetric.AreEquivalent`, and
     `PaperLib.RankMetric.codeAutSubgroup`, preserving rank, `IsCode`, cardinality, and `IsMRDCode`.
4. **Matrix trace pairing and Delsarte's duality theorem**:
   - `PaperLib.RankMetric.tracePairing F₀` ($b_{F/F_0}(X, Y) = \mathrm{Tr}_{F/F_0}(\mathrm{tr}(X
     Y^T))$) and `PaperLib.RankMetric.delsarteDual F₀ C`.
   - Non-degeneracy over finite separable extensions, double-dual involution, complementary
     dimensions and cardinalities, Delsarte's duality theorem
     `PaperLib.RankMetric.isMRDCode_delsarteDual`, and contragredient equivalence invariance
     `PaperLib.RankMetric.areEquivalent_delsarteDual_iff`.

## Main definitions

* `PaperLib.RankMetric.IsCode`, `PaperLib.RankMetric.IsMRDCode`: minimum-distance rank-metric
  $d$-codes and MRD codes.
* `PaperLib.RankMetric.rectGraphLinearMap`, `PaperLib.RankMetric.rectGraphSubspace`: rectangular
  graph lifting to Grassmannian subspace codes.
* `PaperLib.RankMetric.semilinearAct`, `PaperLib.RankMetric.semilinearIsometrySubgroup`,
  `PaperLib.RankMetric.AreEquivalent`, `PaperLib.RankMetric.codeAutSubgroup`: semilinear
  rank-metric equivalence and automorphism groups.
* `PaperLib.RankMetric.tracePairing`, `PaperLib.RankMetric.delsarteDual`,
  `PaperLib.RankMetric.contragredientUnits`: matrix trace pairing, Delsarte dual, and
  contragredient units.

## Main results

* `PaperLib.RankMetric.ncard_le_singletonBound`, `PaperLib.RankMetric.isMRDCode_submodule_iff`,
  `PaperLib.RankMetric.isMRDCode_submatrix_rows`: Delsarte Singleton-like bound, linear MRD
  dimension characterization, and row puncturing.
* `PaperLib.RankMetric.subspaceDist_rectGraphSubspace`,
  `PaperLib.RankMetric.isConstantDimCode_rectGraphImage`: Koetter--Kschischang graph distance
  identity and constant-dimension subspace lifting.
* `PaperLib.RankMetric.rank_semilinearAct`, `PaperLib.RankMetric.AreEquivalent.isMRDCode_iff`,
  `PaperLib.RankMetric.AreEquivalent.codeAutMulEquiv`: rank preservation, MRD invariance, and
  automorphism-group isomorphism under semilinear equivalence.
* `PaperLib.RankMetric.finrank_add_finrank_delsarteDual`,
  `PaperLib.RankMetric.delsarteDual_delsarteDual`, `PaperLib.RankMetric.isMRDCode_delsarteDual`,
  `PaperLib.RankMetric.areEquivalent_delsarteDual_iff`: complementary dimension, double duality,
  Delsarte's duality theorem, and contragredient equivalence invariance.

## References

* P. Delsarte, "Bilinear forms over a finite field, with applications to coding theory",
  *J. Combin. Theory Ser. A* 25 (1978), 226--241, DOI: `10.1016/0097-3165(78)90015-8`.
* T. P. Berger, "Isometries for rank distance and permutation group of Gabidulin codes",
  *IEEE Trans. Inform. Theory* 49 (2003), 3016--3019, DOI: `10.1109/tit.2003.819322`.
* K. Morrison, "Equivalence for Rank-Metric and Matrix Codes and Automorphism Groups of Gabidulin
  Codes", *IEEE Trans. Inform. Theory* 60 (2014), 7035--7046, DOI: `10.1109/tit.2014.2359198`.
* A. Ravagnani, "Rank-metric codes and their duality theory", *Des. Codes Cryptogr.* 80 (2015),
  197--216, DOI: `10.1007/s10623-015-0077-3`.
-/

public section

open scoped Matrix

namespace PaperLib.RankMetric

/-! ### 1. Rank-Metric $d$-Codes, Singleton Bound, and MRD Codes -/

section CodesAndSingleton

variable {F : Type*} [Field F] {m n : Type*} [Fintype n]

/-- A subset $C \subseteq M_{m \times n}(F)$ is a *rank-metric $d$-code* if every pair of distinct
matrices $A, B \in C$ satisfies $d \le \mathrm{rank}(A - B)$. -/
def IsCode (d : ℕ) (C : Set (Matrix m n F)) : Prop :=
  ∀ A ∈ C, ∀ B ∈ C, A ≠ B → d ≤ (A - B).rank

/-- Definitional unfolding of `PaperLib.RankMetric.IsCode`. -/
lemma isCode_def {d : ℕ} {C : Set (Matrix m n F)} :
    IsCode d C ↔ ∀ A ∈ C, ∀ B ∈ C, A ≠ B → d ≤ (A - B).rank := Iff.rfl

/-- Unfolding characterization of `PaperLib.RankMetric.IsCode`. -/
@[grind =] lemma isCode_iff {d : ℕ} {C : Set (Matrix m n F)} :
    IsCode d C ↔ ∀ A ∈ C, ∀ B ∈ C, A ≠ B → d ≤ (A - B).rank := Iff.rfl

/-- Every constant rank-distance $k$ difference set is a rank-metric $k$-code. -/
lemma IsConstantRankDistDiffSet.isCode {k : ℕ} {C : Set (Matrix m n F)}
    (hC : _root_.RankMetric.IsConstantRankDistDiffSet k C) : IsCode k C :=
  fun A hA B hB hne ↦ (hC A hA B hB hne).ge

/-- Monotonicity of `IsCode` under taking subsets. -/
lemma IsCode.subset {d : ℕ} {C C' : Set (Matrix m n F)} (hC : IsCode d C) (hsub : C' ⊆ C) :
    IsCode d C' :=
  fun A hA B hB hne ↦ hC A (hsub hA) B (hsub hB) hne

/-- Antitonicity of `IsCode` in the minimum rank distance parameter $d$. -/
lemma IsCode.anti {d₁ d₂ : ℕ} {C : Set (Matrix m n F)} (hd : d₁ ≤ d₂) (hC : IsCode d₂ C) :
    IsCode d₁ C :=
  fun A hA B hB hne ↦ hd.trans (hC A hA B hB hne)

/-- Any subsingleton set of matrices is vacuously a rank-metric $d$-code for every $d$. -/
lemma isCode_of_subsingleton (d : ℕ) {C : Set (Matrix m n F)} (hC : C.Subsingleton) :
    IsCode d C :=
  fun _ hA _ hB hne ↦ (hne (hC hA hB)).elim

/-- An additive subgroup $C \le M_{m \times n}(F)$ is a rank-metric $d$-code iff every nonzero
matrix in $C$ has rank at least $d$. -/
theorem isCode_addSubgroup_iff {d : ℕ} (C : AddSubgroup (Matrix m n F)) :
    IsCode d (C : Set (Matrix m n F)) ↔ ∀ A ∈ C, A ≠ 0 → d ≤ A.rank := by
  constructor
  · intro hC A hA hne
    simpa only [sub_zero] using hC A hA 0 C.zero_mem hne
  · intro hC A hA B hB hne
    exact hC (A - B) (C.sub_mem hA hB) (sub_ne_zero.mpr hne)

/-- An $F_0$-submodule $C \le M_{m \times n}(F)$ is a rank-metric $d$-code iff every nonzero
matrix in $C$ has rank at least $d$. -/
theorem isCode_submodule_iff {F₀ : Type*} [Ring F₀] [Module F₀ (Matrix m n F)] {d : ℕ}
    (C : Submodule F₀ (Matrix m n F)) :
    IsCode d (C : Set (Matrix m n F)) ↔ ∀ A ∈ C, A ≠ 0 → d ≤ A.rank :=
  isCode_addSubgroup_iff C.toAddSubgroup

/-- Subadditivity of matrix rank over a field: $\mathrm{rank}(A + B) \le \mathrm{rank}(A) +
\mathrm{rank}(B)$. -/
theorem rank_add_le [Finite m] (A B : Matrix m n F) : (A + B).rank ≤ A.rank + B.rank := by
  let := Fintype.ofFinite m
  have hle : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    have hadd : (A + B).mulVecLin v = A.mulVecLin v + B.mulVecLin v := Matrix.add_mulVec A B v
    rw [hadd]
    exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  have hmono := Submodule.finrank_mono hle
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  change (A + B).rank ≤ _ at hmono
  change _ = A.rank + B.rank at hsup
  omega

/-- If all rows of $A \in M_{m \times n}(F)$ outside $S \subseteq m$ vanish, then
$\mathrm{rank}(A) \le |S|$. -/
theorem rank_le_ncard_of_rows_eq_zero [Finite m] (A : Matrix m n F) (S : Set m)
    (hS : ∀ i : m, i ∉ S → ∀ j : n, A i j = 0) : A.rank ≤ S.ncard := by
  classical
  let := Fintype.ofFinite m
  let := Fintype.ofFinite S
  let g : (S → F) →ₗ[F] (m → F) :=
    { toFun := fun w i ↦ if hi : i ∈ S then w ⟨i, hi⟩ else 0
      map_add' := fun w₁ w₂ ↦ funext fun i ↦ by
        simp only [Pi.add_apply]
        split_ifs with hi <;> simp
      map_smul' := fun c w ↦ funext fun i ↦ by
        simp only [Pi.smul_apply, RingHom.id_apply]
        split_ifs with hi <;> simp }
  have hfac : A.mulVecLin = g.comp (A.submatrix (Subtype.val : S → m) id).mulVecLin := by
    ext v i
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Matrix.submatrix_apply, id_eq, g, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with hi
    · rfl
    · exact Finset.sum_eq_zero fun j _ ↦ by simp [hS i hi j]
  have hrange : LinearMap.range A.mulVecLin ≤ LinearMap.range g := by
    rw [hfac]
    exact LinearMap.range_comp_le_range _ _
  have hcard : Fintype.card S = S.ncard := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  calc A.rank = Module.finrank F (LinearMap.range A.mulVecLin) := rfl
    _ ≤ Module.finrank F (LinearMap.range g) := Submodule.finrank_mono hrange
    _ ≤ Module.finrank F (S → F) := g.finrank_range_le
    _ = Fintype.card S := Module.finrank_pi F
    _ = S.ncard := hcard

/-- Deleting rows from a matrix drops its rank by at most the number of omitted rows. -/
theorem rank_le_rank_submatrix_add_compl [Finite m] {m' : Type*} [Finite m'] (e : m' ↪ m)
    (A : Matrix m n F) :
    A.rank ≤ (A.submatrix e id).rank + (Nat.card m - Nat.card m') := by
  classical
  let := Fintype.ofFinite m
  let := Fintype.ofFinite m'
  let A₁ : Matrix m n F := Matrix.of fun i j ↦ if i ∈ Set.range e then A i j else 0
  let A₂ : Matrix m n F := Matrix.of fun i j ↦ if i ∈ Set.range e then 0 else A i j
  have hsum : A = A₁ + A₂ := by
    ext i j
    simp only [Matrix.add_apply, A₁, A₂, Matrix.of_apply]
    split_ifs <;> simp
  have hA₁ : A₁.rank ≤ (A.submatrix e id).rank := by
    let g : (m' → F) →ₗ[F] (m → F) :=
      { toFun := fun w i ↦ if hi : i ∈ Set.range e then w hi.choose else 0
        map_add' := fun w₁ w₂ ↦ funext fun i ↦ by
          simp only [Pi.add_apply]
          split_ifs <;> simp
        map_smul' := fun c w ↦ funext fun i ↦ by
          simp only [Pi.smul_apply, RingHom.id_apply]
          split_ifs <;> simp }
    have hfac : A₁.mulVecLin = g.comp (A.submatrix e id).mulVecLin := by
      ext v i
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        Matrix.submatrix_apply, id_eq, g, LinearMap.coe_mk, AddHom.coe_mk, A₁, Matrix.of_apply]
      split_ifs with hi
      · exact Finset.sum_congr rfl fun j _ ↦ by rw [hi.choose_spec]
      · simp
    calc A₁.rank = Module.finrank F (LinearMap.range A₁.mulVecLin) := rfl
      _ = Module.finrank F (Submodule.map g (LinearMap.range (A.submatrix e id).mulVecLin)) := by
          rw [hfac, LinearMap.range_comp]
      _ ≤ Module.finrank F (LinearMap.range (A.submatrix e id).mulVecLin) :=
          Submodule.finrank_map_le _ _
  have hA₂ : A₂.rank ≤ Nat.card m - Nat.card m' := by
    have hr := rank_le_ncard_of_rows_eq_zero A₂ (Set.range e)ᶜ fun i hi j ↦ by
      simp only [Set.mem_compl_iff, not_not] at hi
      simp only [A₂, Matrix.of_apply, ite_eq_left_iff]
      exact fun h ↦ (h hi).elim
    have hncard : ((Set.range e)ᶜ : Set m).ncard = Nat.card m - Nat.card m' := by
      rw [Set.ncard_compl, Set.ncard_range_of_injective e.injective]
    exact hr.trans_eq hncard
  calc A.rank = (A₁ + A₂).rank := by rw [← hsum]
    _ ≤ A₁.rank + A₂.rank := rank_add_le A₁ A₂
    _ ≤ (A.submatrix e id).rank + (Nat.card m - Nat.card m') := Nat.add_le_add hA₁ hA₂

/-- **Delsarte Singleton-like bound**: for a finite field $F$ and $1 \le d \le |m|$, every
rank-metric $d$-code $C \subseteq M_{m \times n}(F)$ satisfies
$|C| \le |F|^{|n|(|m| - d + 1)}$. -/
theorem ncard_le_singletonBound [Finite F] [Finite m] {d : ℕ} (hd₁ : 1 ≤ d)
    (hdm : d ≤ Nat.card m) {C : Set (Matrix m n F)} (hC : IsCode d C) :
    C.ncard ≤ Nat.card F ^ (Nat.card n * (Nat.card m - d + 1)) := by
  classical
  let := Fintype.ofFinite F
  let := Fintype.ofFinite m
  have hle : Nat.card m - d + 1 ≤ (Finset.univ : Finset m).card := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    omega
  obtain ⟨I, _, hIcard⟩ := Finset.exists_subset_card_eq (n := Nat.card m - d + 1) hle
  let proj : Matrix m n F → Matrix I n F := fun X ↦ X.submatrix Subtype.val id
  have hinj : Set.InjOn proj C := by
    intro A hA B hB hEq
    by_contra hne
    have hzero : ∀ i : m, i ∉ (I : Set m)ᶜ → ∀ j : n, (A - B) i j = 0 := by
      intro i hi j
      simp only [Set.mem_compl_iff, not_not, Finset.mem_coe] at hi
      have hij := congr_fun (congr_fun hEq ⟨i, hi⟩) j
      simpa [proj, sub_eq_zero] using hij
    have hr := rank_le_ncard_of_rows_eq_zero (A - B) (I : Set m)ᶜ hzero
    have hcompl : ((I : Set m)ᶜ).ncard = d - 1 := by
      rw [Set.ncard_compl, Set.ncard_coe_finset, hIcard]
      omega
    have hd_le := hC A hA B hB hne
    omega
  have hcard_proj : (proj '' C).ncard ≤ Nat.card (Matrix I n F) := by
    simpa using Set.ncard_le_ncard (Set.subset_univ (proj '' C))
  have hinj_ncard : (proj '' C).ncard = C.ncard := by
    simp only [Set.ncard_def, hinj.encard_image]
  rw [hinj_ncard] at hcard_proj
  have hmat_card : Nat.card (Matrix I n F) =
      Nat.card F ^ (Nat.card n * (Nat.card m - d + 1)) := by
    simp only [Matrix, Nat.card_pi, Finset.prod_const, Finset.card_univ, ← pow_mul]
    rw [← Nat.card_eq_fintype_card, Fintype.card_coe, hIcard, mul_comm]
  exact hcard_proj.trans_eq hmat_card

/-- A subset $C \subseteq M_{m \times n}(F)$ over a finite field $F$ is a *maximum rank distance
(MRD) code* of minimum distance $d$ if $1 \le d \le |m| \le |n|$, $C$ is a rank-metric $d$-code,
and $C$ achieves equality in the Delsarte Singleton-like bound
$|C| = |F|^{|n|(|m| - d + 1)}$. -/
def IsMRDCode (d : ℕ) (C : Set (Matrix m n F)) : Prop :=
  Finite F ∧ Finite m ∧ 1 ≤ d ∧ d ≤ Nat.card m ∧ Nat.card m ≤ Nat.card n ∧ IsCode d C ∧
    C.ncard = Nat.card F ^ (Nat.card n * (Nat.card m - d + 1))

/-- Unfolding characterization of `PaperLib.RankMetric.IsMRDCode` over finite types. -/
lemma isMRDCode_def [Finite F] [Finite m] {d : ℕ} {C : Set (Matrix m n F)} :
    IsMRDCode d C ↔
      1 ≤ d ∧ d ≤ Nat.card m ∧ Nat.card m ≤ Nat.card n ∧ IsCode d C ∧
        C.ncard = Nat.card F ^ (Nat.card n * (Nat.card m - d + 1)) :=
  ⟨fun h ↦ h.2.2, fun h ↦ ⟨inferInstance, inferInstance, h⟩⟩

/-- Unfolding characterization of `PaperLib.RankMetric.IsMRDCode` over finite types. -/
@[grind =] lemma isMRDCode_iff [Finite F] [Finite m] {d : ℕ} {C : Set (Matrix m n F)} :
    IsMRDCode d C ↔
      1 ≤ d ∧ d ≤ Nat.card m ∧ Nat.card m ≤ Nat.card n ∧ IsCode d C ∧
        C.ncard = Nat.card F ^ (Nat.card n * (Nat.card m - d + 1)) :=
  isMRDCode_def

/-- An $F_0$-linear subspace $C \le M_{m \times n}(F)$ over a finite field $F$ is an MRD code of
minimum distance $d$ iff $1 \le d \le |m| \le |n|$, every nonzero matrix in $C$ has rank at least
$d$, and $\dim_{F_0} C = [F : F_0] \cdot |n|(|m| - d + 1)$. -/
theorem isMRDCode_submodule_iff [Finite F] [Finite m] {F₀ : Type*} [Field F₀] [Algebra F₀ F]
    {d : ℕ} (C : Submodule F₀ (Matrix m n F)) :
    IsMRDCode d (C : Set (Matrix m n F)) ↔
      1 ≤ d ∧ d ≤ Nat.card m ∧ Nat.card m ≤ Nat.card n ∧
        (∀ A ∈ C, A ≠ 0 → d ≤ A.rank) ∧
        Module.finrank F₀ C =
          Module.finrank F₀ F * (Nat.card n * (Nat.card m - d + 1)) := by
  classical
  have : Finite F₀ := Finite.of_injective _ (algebraMap F₀ F).injective
  let := Fintype.ofFinite F
  let := Fintype.ofFinite m
  have : FiniteDimensional F₀ F := (Module.Basis.ofVectorSpace F₀ F).finiteDimensional_of_finite
  have : FiniteDimensional F₀ C := (Module.Basis.ofVectorSpace F₀ C).finiteDimensional_of_finite
  rw [isMRDCode_iff, isCode_submodule_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  have hcardF : Nat.card F = Nat.card F₀ ^ Module.finrank F₀ F :=
    Module.natCard_eq_pow_finrank (K := F₀) (V := F)
  have hcardC : (C : Set (Matrix m n F)).ncard = Nat.card F₀ ^ Module.finrank F₀ C := by
    have hnc : (C : Set (Matrix m n F)).ncard = Nat.card C := Nat.card_coe_set_eq _ |>.symm
    rw [hnc]
    exact Module.natCard_eq_pow_finrank (K := F₀) (V := C)
  rw [hcardC, hcardF, ← pow_mul]
  exact (Nat.pow_right_injective Finite.one_lt_card).eq_iff

/-- **Row puncturing of MRD codes**: if $C \subseteq M_{m \times n}(F)$ is an MRD code of minimum
distance $|m| - k + 1$ and $e : m' \hookrightarrow m$ embeds a subset of rows of size $k < |m'|$,
then restricting rows along $e$ produces an MRD code in $M_{m' \times n}(F)$ of minimum distance
$|m'| - k + 1$. -/
theorem isMRDCode_submatrix_rows [Finite F] [Finite m] {m' : Type*} [Finite m'] (e : m' ↪ m)
    {k : ℕ} (hk : k < Nat.card m') {C : Set (Matrix m n F)}
    (hC : IsMRDCode (Nat.card m - k + 1) C) :
    IsMRDCode (Nat.card m' - k + 1) ((fun X : Matrix m n F ↦ X.submatrix e id) '' C) := by
  have hm'_le_m : Nat.card m' ≤ Nat.card m := Nat.card_le_card_of_injective e e.injective
  rw [isMRDCode_iff] at hC ⊢
  rcases hC with ⟨_, _, hmn, hcode, hcard⟩
  let proj : Matrix m n F → Matrix m' n F := fun X ↦ X.submatrix e id
  have hcode' : IsCode (Nat.card m' - k + 1) (proj '' C) := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hne
    have hAB : A ≠ B := fun h ↦ hne (congrArg proj h)
    have hge := hcode A hA B hB hAB
    have hdrop := rank_le_rank_submatrix_add_compl e (A - B)
    have hsub : proj A - proj B = (A - B).submatrix e id := by
      ext i j; simp [proj]
    rw [hsub]
    omega
  have hinj : Set.InjOn proj C := by
    intro A hA B hB hEq
    by_contra hne
    have hge := hcode A hA B hB hne
    have hdrop := rank_le_rank_submatrix_add_compl e (A - B)
    have hzero : (A - B).submatrix e id = 0 := by
      ext i j
      have hij := congr_fun (congr_fun hEq i) j
      simpa [proj, sub_eq_zero] using hij
    rw [hzero, Matrix.rank_zero] at hdrop
    omega
  refine ⟨by omega, by omega, hm'_le_m.trans hmn, hcode', ?_⟩
  have hinj_ncard : (proj '' C).ncard = C.ncard := by
    simp only [Set.ncard_def, hinj.encard_image]
  rw [hinj_ncard, hcard]
  congr 2
  omega

end CodesAndSingleton

/-! ### 2. Koetter--Kschischang Rectangular Graph Subspace Lifting -/

section GraphLifting

variable {F : Type*} [Field F] {m n : Type*} [Fintype n]

/-- The injective $F$-linear graph map $u \mapsto (u, X u)$ from $F^n$ to $F^n \times F^m$. -/
def rectGraphLinearMap (X : Matrix m n F) : (n → F) →ₗ[F] (n → F) × (m → F) :=
  LinearMap.prod LinearMap.id X.mulVecLin

/-- The rectangular graph subspace $S_X = \{(u, X u) \mid u \in F^n\} \le F^n \times F^m$. -/
def rectGraphSubspace (X : Matrix m n F) : Submodule F ((n → F) × (m → F)) :=
  LinearMap.range (rectGraphLinearMap X)

/-- Membership in `rectGraphSubspace X` holds iff $p_2 = X p_1$. -/
@[simp, grind =] lemma mem_rectGraphSubspace_iff {X : Matrix m n F} {p : (n → F) × (m → F)} :
    p ∈ rectGraphSubspace X ↔ X.mulVecLin p.1 = p.2 := by
  constructor
  · rintro ⟨u, hu⟩
    have h1 : u = p.1 := congrArg Prod.fst hu
    have h2 : X.mulVecLin u = p.2 := congrArg Prod.snd hu
    exact h1 ▸ h2
  · intro hp
    exact ⟨p.1, Prod.ext rfl hp⟩

/-- The graph map $u \mapsto (u, X u)$ is injective, so `rectGraphSubspace` is injective on
matrices. -/
theorem rectGraphSubspace_injective :
    Function.Injective (rectGraphSubspace : Matrix m n F → Submodule F ((n → F) × (m → F))) := by
  classical
  intro X Y hXY
  apply Matrix.ext_of_mulVec_single
  intro j
  have hmem : (Pi.single j 1, X.mulVecLin (Pi.single j 1)) ∈ rectGraphSubspace Y := by
    rw [← hXY, mem_rectGraphSubspace_iff]
  rw [mem_rectGraphSubspace_iff] at hmem
  simpa using hmem.symm

/-- Every rectangular graph subspace $S_X$ has $F$-dimension $|n|$. -/
@[simp] theorem finrank_rectGraphSubspace (X : Matrix m n F) :
    Module.finrank F (rectGraphSubspace X) = Fintype.card n := by
  have hinj : Function.Injective (rectGraphLinearMap X) := fun u v huv ↦ congrArg Prod.fst huv
  rw [rectGraphSubspace, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi]

/-- Intersection dimension formula $\dim_F(S_X \cap S_Y) = |n| - \mathrm{rank}(X - Y)$. -/
theorem finrank_rectGraphSubspace_inf (X Y : Matrix m n F) :
    Module.finrank F ↥(rectGraphSubspace X ⊓ rectGraphSubspace Y) =
      Fintype.card n - (X - Y).rank := by
  let f : LinearMap.ker (X - Y).mulVecLin →ₗ[F] ↥(rectGraphSubspace X ⊓ rectGraphSubspace Y) :=
    { toFun := fun ⟨u, hu⟩ ↦ ⟨(u, X.mulVecLin u), by
        rw [Submodule.mem_inf, mem_rectGraphSubspace_iff, mem_rectGraphSubspace_iff]
        refine ⟨rfl, ?_⟩
        have hsub : (X - Y).mulVecLin u = 0 := hu
        have hlin : (X - Y).mulVecLin u = X.mulVecLin u - Y.mulVecLin u := Matrix.sub_mulVec X Y u
        rw [hlin, sub_eq_zero] at hsub
        exact hsub.symm⟩
      map_add' := fun a b ↦ Subtype.ext (Prod.ext rfl (map_add X.mulVecLin a.1 b.1))
      map_smul' := fun c a ↦ Subtype.ext (Prod.ext rfl (map_smul X.mulVecLin c a.1)) }
  have hbij : Function.Bijective f := by
    refine ⟨fun ⟨u, _⟩ ⟨v, _⟩ h ↦ Subtype.ext (congrArg (Prod.fst ∘ Subtype.val) h), ?_⟩
    rintro ⟨⟨u, w⟩, hmem⟩
    rw [Submodule.mem_inf, mem_rectGraphSubspace_iff, mem_rectGraphSubspace_iff] at hmem
    refine ⟨⟨u, ?_⟩, Subtype.ext (Prod.ext rfl hmem.1)⟩
    rw [LinearMap.mem_ker]
    have hlin : (X - Y).mulVecLin u = X.mulVecLin u - Y.mulVecLin u := Matrix.sub_mulVec X Y u
    rw [hlin, hmem.1, hmem.2, sub_self]
  have heq : Module.finrank F (LinearMap.ker (X - Y).mulVecLin) =
      Module.finrank F ↥(rectGraphSubspace X ⊓ rectGraphSubspace Y) :=
    (LinearEquiv.ofBijective f hbij).finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker (X - Y).mulVecLin
  rw [Module.finrank_pi] at hrn
  change (X - Y).rank + Module.finrank F (LinearMap.ker (X - Y).mulVecLin) = Fintype.card n at hrn
  omega

/-- **Koetter--Kschischang graph distance identity**:
$d_{\mathrm{S}}(S_X, S_Y) = 2\,\mathrm{rank}(X - Y)$. -/
theorem subspaceDist_rectGraphSubspace [Finite m] (X Y : Matrix m n F) :
    _root_.SubspaceCode.subspaceDist (rectGraphSubspace X) (rectGraphSubspace Y) =
      2 * (X - Y).rank := by
  rw [_root_.SubspaceCode.subspaceDist_eq_add_sub_two_mul, finrank_rectGraphSubspace,
    finrank_rectGraphSubspace, finrank_rectGraphSubspace_inf]
  have hrle : (X - Y).rank ≤ Fintype.card n := Matrix.rank_le_card_width (X - Y)
  omega

/-- Lifting a rank-metric $d$-code along `rectGraphSubspace` produces a constant-dimension $|n|$
subspace code of cardinality $|C|$ and pairwise subspace distance at least $2 d$. -/
theorem isConstantDimCode_rectGraphImage [Finite m] {d : ℕ} {C : Set (Matrix m n F)}
    (hC : IsCode d C) :
    _root_.SubspaceCode.IsConstantDimCode (Fintype.card n) (rectGraphSubspace '' C) ∧
      (rectGraphSubspace '' C).ncard = C.ncard ∧
      ∀ U ∈ rectGraphSubspace '' C, ∀ W ∈ rectGraphSubspace '' C, U ≠ W →
        2 * d ≤ _root_.SubspaceCode.subspaceDist U W := by
  refine ⟨?_, Set.ncard_image_of_injective C rectGraphSubspace_injective, ?_⟩
  · rintro _ ⟨X, _, rfl⟩
    exact finrank_rectGraphSubspace X
  · rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩ hne
    rw [subspaceDist_rectGraphSubspace]
    exact Nat.mul_le_mul_left 2 (hC X hX Y hY fun h ↦ hne (congrArg rectGraphSubspace h))

end GraphLifting

/-! ### 3. Semilinear Rank-Metric Equivalence and Automorphism Groups -/

section SemilinearEquivalence

variable {F : Type*} [Field F] {m n : Type*}

/-- Additive equivalence $X \mapsto P X^\rho Q$ of $M_{m \times n}(F)$ induced by
$P \in \mathrm{GL}_m(F)$, $Q \in \mathrm{GL}_n(F)$, and $\rho \in \mathrm{Aut}(F)$. -/
@[expose] def semilinearAct [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (P : (Matrix m m F)ˣ) (Q : (Matrix n n F)ˣ) (ρ : F ≃+* F) :
    Matrix m n F ≃+ Matrix m n F where
  toFun X := (P : Matrix m m F) * X.map ρ * (Q : Matrix n n F)
  invFun Y := ((↑P⁻¹ : Matrix m m F) * Y * (↑Q⁻¹ : Matrix n n F)).map ρ.symm
  left_inv X := by
    dsimp only
    have hmul : (↑P⁻¹ : Matrix m m F) * ((P : Matrix m m F) * X.map ρ * (Q : Matrix n n F)) *
        (↑Q⁻¹ : Matrix n n F) = X.map ρ := by
      calc (↑P⁻¹ : Matrix m m F) * ((P : Matrix m m F) * X.map ρ * (Q : Matrix n n F)) *
            (↑Q⁻¹ : Matrix n n F)
          = ((↑P⁻¹ : Matrix m m F) * (P : Matrix m m F)) * X.map ρ *
              ((Q : Matrix n n F) * (↑Q⁻¹ : Matrix n n F)) := by simp [Matrix.mul_assoc]
        _ = X.map ρ := by rw [P.inv_mul, Q.mul_inv, Matrix.one_mul, Matrix.mul_one]
    rw [hmul]
    ext i j
    exact ρ.symm_apply_apply (X i j)
  right_inv Y := by
    dsimp only
    have hmap : (((↑P⁻¹ : Matrix m m F) * Y * (↑Q⁻¹ : Matrix n n F)).map ρ.symm).map ρ =
        (↑P⁻¹ : Matrix m m F) * Y * (↑Q⁻¹ : Matrix n n F) := by
      ext i j
      exact ρ.apply_symm_apply (((↑P⁻¹ : Matrix m m F) * Y * (↑Q⁻¹ : Matrix n n F)) i j)
    rw [hmap]
    calc (P : Matrix m m F) * ((↑P⁻¹ : Matrix m m F) * Y * (↑Q⁻¹ : Matrix n n F)) *
          (Q : Matrix n n F)
        = ((P : Matrix m m F) * (↑P⁻¹ : Matrix m m F)) * Y *
            ((↑Q⁻¹ : Matrix n n F) * (Q : Matrix n n F)) := by simp [Matrix.mul_assoc]
      _ = Y := by rw [P.mul_inv, Q.inv_mul, Matrix.one_mul, Matrix.mul_one]
  map_add' X₁ X₂ := by
    have hmap : (X₁ + X₂).map ρ = X₁.map ρ + X₂.map ρ := by ext i j; simp
    rw [hmap, Matrix.mul_add, Matrix.add_mul]

/-- Explicit evaluation of `PaperLib.RankMetric.semilinearAct`. -/
@[simp, grind =] lemma semilinearAct_apply [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (P : (Matrix m m F)ˣ) (Q : (Matrix n n F)ˣ) (ρ : F ≃+* F) (X : Matrix m n F) :
    semilinearAct P Q ρ X = (P : Matrix m m F) * X.map ρ * (Q : Matrix n n F) := rfl

/-- Semilinear matrix transformations $X \mapsto P X^\rho Q$ preserve matrix rank. -/
theorem rank_semilinearAct [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (P : (Matrix m m F)ˣ) (Q : (Matrix n n F)ˣ) (ρ : F ≃+* F) (X : Matrix m n F) :
    (semilinearAct P Q ρ X).rank = X.rank := by
  rw [semilinearAct_apply]
  have hQ : (((P : Matrix m m F) * X.map ρ) * (Q : Matrix n n F)).rank =
      ((P : Matrix m m F) * X.map ρ).rank :=
    Matrix.rank_mul_eq_left_of_isUnit_det (Q : Matrix n n F) _
      ((Matrix.isUnit_iff_isUnit_det _).mp Q.isUnit)
  have hP : ((P : Matrix m m F) * X.map ρ).rank = (X.map ρ).rank :=
    Matrix.rank_mul_eq_right_of_isUnit_det (P : Matrix m m F) _
      ((Matrix.isUnit_iff_isUnit_det _).mp P.isUnit)
  rw [hQ, hP]
  exact _root_.RankMetric.rank_map_ringHom (ρ : F →+* F) X

/-- Helper lifting entrywise application of $\rho \in \mathrm{Aut}(F)$ to matrix units. -/
@[expose] def mapMatrixUnits [Fintype m] [DecidableEq m] (ρ : F ≃+* F) (P : (Matrix m m F)ˣ) :
    (Matrix m m F)ˣ where
  val := (P : Matrix m m F).map ρ
  inv := (↑P⁻¹ : Matrix m m F).map ρ
  val_inv := by
    rw [← Matrix.map_mul, P.mul_inv, Matrix.map_one ρ (map_zero ρ) (map_one ρ)]
  inv_val := by
    rw [← Matrix.map_mul, P.inv_mul, Matrix.map_one ρ (map_zero ρ) (map_one ρ)]

/-- Coercion of `mapMatrixUnits ρ P` applies $\rho$ entrywise. -/
@[simp] lemma coe_mapMatrixUnits [Fintype m] [DecidableEq m] (ρ : F ≃+* F) (P : (Matrix m m F)ˣ) :
    (mapMatrixUnits ρ P : Matrix m m F) = (P : Matrix m m F).map ρ := rfl

end SemilinearEquivalence

section SemilinearIsometrySubgroup

/-- The group of semilinear rank-metric isometries $X \mapsto P X^\rho Q$ inside
$\mathrm{Perm}(M_{m \times n}(F))$. -/
def semilinearIsometrySubgroup (m n F : Type*) [Field F] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] : Subgroup (Equiv.Perm (Matrix m n F)) where
  carrier := {e | ∃ (P : (Matrix m m F)ˣ) (Q : (Matrix n n F)ˣ) (ρ : F ≃+* F),
    e = (semilinearAct P Q ρ).toEquiv}
  one_mem' := by
    refine ⟨1, 1, RingEquiv.refl F, ?_⟩
    apply Equiv.ext
    intro X
    change X = (1 : Matrix m m F) * X.map (RingEquiv.refl F) * (1 : Matrix n n F)
    have hmap : X.map (RingEquiv.refl F) = X := by ext r s; rfl
    rw [hmap, Matrix.one_mul, Matrix.mul_one]
  mul_mem' := by
    rintro _ _ ⟨P₁, Q₁, ρ₁, rfl⟩ ⟨P₂, Q₂, ρ₂, rfl⟩
    refine ⟨P₁ * mapMatrixUnits ρ₁ P₂, mapMatrixUnits ρ₁ Q₂ * Q₁, ρ₂.trans ρ₁, ?_⟩
    apply Equiv.ext
    intro X
    change (P₁ : Matrix m m F) * (((P₂ : Matrix m m F) * X.map ρ₂ * (Q₂ : Matrix n n F)).map ρ₁) *
        (Q₁ : Matrix n n F) =
      ((P₁ : Matrix m m F) * (P₂ : Matrix m m F).map ρ₁) * X.map (ρ₂.trans ρ₁) *
        ((Q₂ : Matrix n n F).map ρ₁ * (Q₁ : Matrix n n F))
    have hcomp : (X.map ρ₂).map ρ₁ = X.map (ρ₂.trans ρ₁) := by ext r s; rfl
    rw [Matrix.map_mul, Matrix.map_mul, hcomp]
    simp [Matrix.mul_assoc]
  inv_mem' := by
    rintro _ ⟨P, Q, ρ, rfl⟩
    refine ⟨mapMatrixUnits ρ.symm P⁻¹, mapMatrixUnits ρ.symm Q⁻¹, ρ.symm, ?_⟩
    apply Equiv.ext
    intro Y
    change ((↑P⁻¹ : Matrix m m F) * Y * (↑Q⁻¹ : Matrix n n F)).map ρ.symm =
      (↑P⁻¹ : Matrix m m F).map ρ.symm * Y.map ρ.symm * (↑Q⁻¹ : Matrix n n F).map ρ.symm
    rw [Matrix.map_mul, Matrix.map_mul]

end SemilinearIsometrySubgroup

section SemilinearEquivalence

variable {F : Type*} [Field F] {m n : Type*}

/-- Two rank-metric codes $C, C' \subseteq M_{m \times n}(F)$ are *semilinearly equivalent* if
$C' = \{P X^\rho Q \mid X \in C\}$ for some $P \in \mathrm{GL}_m(F)$, $Q \in \mathrm{GL}_n(F)$,
and $\rho \in \mathrm{Aut}(F)$. -/
def AreEquivalent [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (C C' : Set (Matrix m n F)) : Prop :=
  ∃ e ∈ semilinearIsometrySubgroup m n F, (e : Matrix m n F → Matrix m n F) '' C = C'

/-- Explicit triple characterization of `PaperLib.RankMetric.AreEquivalent`. -/
theorem areEquivalent_iff [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {C C' : Set (Matrix m n F)} :
    AreEquivalent C C' ↔
      ∃ (P : (Matrix m m F)ˣ) (Q : (Matrix n n F)ˣ) (ρ : F ≃+* F),
        C' = (fun X : Matrix m n F ↦ (P : Matrix m m F) * X.map ρ * (Q : Matrix n n F)) '' C := by
  constructor
  · rintro ⟨_, ⟨P, Q, ρ, rfl⟩, hC⟩
    exact ⟨P, Q, ρ, hC.symm⟩
  · rintro ⟨P, Q, ρ, rfl⟩
    exact ⟨(semilinearAct P Q ρ).toEquiv, ⟨P, Q, ρ, rfl⟩, rfl⟩

/-- Reflexivity of `PaperLib.RankMetric.AreEquivalent`. -/
@[refl] theorem AreEquivalent.refl [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (C : Set (Matrix m n F)) : AreEquivalent C C :=
  ⟨1, (semilinearIsometrySubgroup m n F).one_mem, Set.image_id C⟩

/-- Symmetry of `PaperLib.RankMetric.AreEquivalent`. -/
@[symm] theorem AreEquivalent.symm [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {C C' : Set (Matrix m n F)} (h : AreEquivalent C C') : AreEquivalent C' C := by
  rcases h with ⟨e, he, rfl⟩
  refine ⟨e⁻¹, (semilinearIsometrySubgroup m n F).inv_mem he, ?_⟩
  rw [← Set.image_comp]
  have hid : ((e⁻¹ : Equiv.Perm (Matrix m n F)) : Matrix m n F → Matrix m n F) ∘ e = id := by
    exact funext e.symm_apply_apply
  rw [hid, Set.image_id]

/-- Transitivity of `PaperLib.RankMetric.AreEquivalent`. -/
@[trans] theorem AreEquivalent.trans [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {C₁ C₂ C₃ : Set (Matrix m n F)} (h₁₂ : AreEquivalent C₁ C₂) (h₂₃ : AreEquivalent C₂ C₃) :
    AreEquivalent C₁ C₃ := by
  rcases h₁₂ with ⟨e₁, he₁, rfl⟩
  rcases h₂₃ with ⟨e₂, he₂, rfl⟩
  exact ⟨e₂ * e₁, (semilinearIsometrySubgroup m n F).mul_mem he₂ he₁,
    (Set.image_image e₂ e₁ C₁).symm⟩

/-- Semilinearly equivalent codes have the same cardinality. -/
theorem AreEquivalent.ncard_eq [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {C C' : Set (Matrix m n F)} (h : AreEquivalent C C') : C.ncard = C'.ncard := by
  rcases h with ⟨e, _, rfl⟩
  exact (Set.ncard_image_of_injective C e.injective).symm

/-- Semilinear equivalence preserves `PaperLib.RankMetric.IsCode d`. -/
theorem AreEquivalent.isCode_iff [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {d : ℕ}
    {C C' : Set (Matrix m n F)} (h : AreEquivalent C C') :
    IsCode d C ↔ IsCode d C' := by
  suffices ∀ {D D' : Set (Matrix m n F)}, AreEquivalent D D' → IsCode d D → IsCode d D' from
    ⟨this h, this h.symm⟩
  rintro D D' ⟨_, ⟨P, Q, ρ, rfl⟩, rfl⟩ hD _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hne
  have hAB : A ≠ B := fun heq ↦ hne (congrArg (semilinearAct P Q ρ) heq)
  change d ≤ (semilinearAct P Q ρ A - semilinearAct P Q ρ B).rank
  rw [← map_sub (semilinearAct P Q ρ) A B, rank_semilinearAct]
  exact hD A hA B hB hAB

/-- Semilinear equivalence preserves `PaperLib.RankMetric.IsMRDCode d`. -/
theorem AreEquivalent.isMRDCode_iff [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {d : ℕ} {C C' : Set (Matrix m n F)} (h : AreEquivalent C C') :
    IsMRDCode d C ↔ IsMRDCode d C' := by
  unfold IsMRDCode; rw [h.isCode_iff, h.ncard_eq]

/-- The automorphism group $\mathrm{Aut}(C)$ of a rank-metric code $C \subseteq M_{m \times n}(F)$,
realized as the stabilizer subgroup of $C$ inside `semilinearIsometrySubgroup m n F`. -/
def codeAutSubgroup [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (C : Set (Matrix m n F)) : Subgroup (Equiv.Perm (Matrix m n F)) where
  carrier := {e ∈ semilinearIsometrySubgroup m n F |
    (e : Matrix m n F → Matrix m n F) '' C = C}
  one_mem' := ⟨(semilinearIsometrySubgroup m n F).one_mem, Set.image_id C⟩
  mul_mem' := by
    rintro e₁ e₂ ⟨he₁, hC₁⟩ ⟨he₂, hC₂⟩
    refine ⟨(semilinearIsometrySubgroup m n F).mul_mem he₁ he₂, ?_⟩
    change (e₁ ∘ e₂) '' C = C
    rw [Set.image_comp, hC₂, hC₁]
  inv_mem' := by
    rintro e ⟨he, hC⟩
    refine ⟨(semilinearIsometrySubgroup m n F).inv_mem he, ?_⟩
    nth_rw 1 [← hC]
    rw [← Set.image_comp]
    have hid : ((e⁻¹ : Equiv.Perm (Matrix m n F)) : Matrix m n F → Matrix m n F) ∘ e = id := by
      exact funext e.symm_apply_apply
    rw [hid, Set.image_id]

/-- Membership characterization for `PaperLib.RankMetric.codeAutSubgroup`. -/
@[simp, grind =] lemma mem_codeAutSubgroup_iff [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {C : Set (Matrix m n F)} {e : Equiv.Perm (Matrix m n F)} :
    e ∈ codeAutSubgroup C ↔
      e ∈ semilinearIsometrySubgroup m n F ∧
        (e : Matrix m n F → Matrix m n F) '' C = C := Iff.rfl

/-- Semilinearly equivalent codes have isomorphic automorphism groups. -/
noncomputable def AreEquivalent.codeAutMulEquiv [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {C C' : Set (Matrix m n F)} (h : AreEquivalent C C') :
    codeAutSubgroup C ≃* codeAutSubgroup C' := by
  classical
  let g : Equiv.Perm (Matrix m n F) := h.choose
  have hg_mem : g ∈ semilinearIsometrySubgroup m n F := h.choose_spec.1
  have hg_img : (g : Matrix m n F → Matrix m n F) '' C = C' := h.choose_spec.2
  refine
    { toFun := fun x ↦ ⟨g * x.1 * g⁻¹,
        (semilinearIsometrySubgroup m n F).mul_mem
          ((semilinearIsometrySubgroup m n F).mul_mem hg_mem x.2.1)
          ((semilinearIsometrySubgroup m n F).inv_mem hg_mem), by
        rw [← hg_img, Equiv.Perm.coe_mul, Equiv.Perm.coe_mul, Set.image_comp, Set.image_comp]
        have hinv : ((g⁻¹ : Equiv.Perm (Matrix m n F)) : Matrix m n F → Matrix m n F) ''
            ((g : Matrix m n F → Matrix m n F) '' C) = C := by
          rw [← Set.image_comp]
          have hid : ((g⁻¹ : Equiv.Perm (Matrix m n F)) : Matrix m n F → Matrix m n F) ∘ g = id :=
            funext g.symm_apply_apply
          rw [hid, Set.image_id]
        rw [hinv, x.2.2]⟩
      invFun := fun y ↦ ⟨g⁻¹ * y.1 * g,
        (semilinearIsometrySubgroup m n F).mul_mem
          ((semilinearIsometrySubgroup m n F).mul_mem
            ((semilinearIsometrySubgroup m n F).inv_mem hg_mem) y.2.1) hg_mem, by
        rw [Equiv.Perm.coe_mul, Equiv.Perm.coe_mul, Set.image_comp, Set.image_comp, hg_img, y.2.2,
          ← hg_img, ← Set.image_comp]
        have hid : ((g⁻¹ : Equiv.Perm (Matrix m n F)) : Matrix m n F → Matrix m n F) ∘ g = id :=
          funext g.symm_apply_apply
        rw [hid, Set.image_id]⟩
      left_inv := fun x ↦ Subtype.ext (by simp [mul_assoc])
      right_inv := fun y ↦ Subtype.ext (by simp [mul_assoc])
      map_mul' := fun x₁ x₂ ↦ Subtype.ext (by simp [mul_assoc]) }

end SemilinearEquivalence

/-! ### 4. Trace Pairing and Delsarte's Duality Theorem -/

section DelsarteDuality

variable {F : Type*} [Field F] {m n : Type*} [Fintype m] [Fintype n]

/-- The symmetric $F_0$-bilinear matrix trace pairing
$b_{F/F_0}(X, Y) = \mathrm{Tr}_{F/F_0}(\mathrm{tr}(X Y^T))$ on $M_{m \times n}(F)$. -/
noncomputable def tracePairing (F₀ : Type*) [Field F₀] [Algebra F₀ F] :
    LinearMap.BilinForm F₀ (Matrix m n F) :=
  LinearMap.mk₂ F₀ (fun X Y ↦ Algebra.trace F₀ F (Matrix.trace (X * Y.transpose)))
    (fun X₁ X₂ Y ↦ by rw [Matrix.add_mul, Matrix.trace_add, map_add])
    (fun c X Y ↦ by rw [Matrix.smul_mul, Matrix.trace_smul, map_smul])
    (fun X Y₁ Y₂ ↦ by rw [Matrix.transpose_add, Matrix.mul_add, Matrix.trace_add, map_add])
    (fun c X Y ↦ by
      rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.trace_smul, map_smul])

/-- Entrywise expansion $b_{F/F_0}(X, Y) = \mathrm{Tr}_{F/F_0}(\sum_{i, j} X_{i,j} Y_{i,j})$. -/
lemma tracePairing_apply (F₀ : Type*) [Field F₀] [Algebra F₀ F] (X Y : Matrix m n F) :
    tracePairing F₀ X Y = Algebra.trace F₀ F (∑ i : m, ∑ j : n, X i j * Y i j) := by
  simp [tracePairing, Matrix.trace, Matrix.diag, Matrix.mul_apply]

/-- The matrix trace pairing $b_{F/F_0}$ is symmetric. -/
theorem tracePairing_isSymm (F₀ : Type*) [Field F₀] [Algebra F₀ F] :
    (tracePairing F₀ : LinearMap.BilinForm F₀ (Matrix m n F)).IsSymm := by
  rw [LinearMap.BilinForm.isSymm_def]
  intro X Y
  simp only [tracePairing_apply, mul_comm]

/-- Over any finite separable field extension $F / F_0$, the matrix trace pairing $b_{F/F_0}$ is
non-degenerate. -/
theorem tracePairing_nondegenerate (F₀ : Type*) [Field F₀] [Algebra F₀ F]
    [FiniteDimensional F₀ F] [Algebra.IsSeparable F₀ F] :
    (tracePairing F₀ : LinearMap.BilinForm F₀ (Matrix m n F)).Nondegenerate := by
  classical
  have hleft : ∀ X : Matrix m n F,
      (∀ Y : Matrix m n F, tracePairing F₀ X Y = 0) → X = 0 := by
    intro X hX
    ext i₀ j₀
    by_contra hne
    obtain ⟨u, hu⟩ := Algebra.trace_surjective F₀ F (1 : F₀)
    have hzero := hX (Matrix.single i₀ j₀ ((X i₀ j₀)⁻¹ * u))
    rw [tracePairing_apply] at hzero
    have hsum :
        (∑ i : m, ∑ j : n, X i j * Matrix.single i₀ j₀ ((X i₀ j₀)⁻¹ * u) i j) = u := by
      rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single j₀]
        · simp [mul_inv_cancel_left₀ hne]
        · intro j _ hj
          simp [Ne.symm hj]
        · intro hj
          exact (hj (Finset.mem_univ j₀)).elim
      · intro i _ hi
        exact Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hi]
      · intro hi
        exact (hi (Finset.mem_univ i₀)).elim
    rw [hsum, hu] at hzero
    exact one_ne_zero hzero
  exact ⟨hleft, fun Y hY ↦ hleft Y fun X ↦ by
    rw [(tracePairing_isSymm F₀).eq Y X]
    exact hY X⟩

/-- The *Delsarte dual* $C^\perp$ of an $F_0$-linear matrix code $C \le M_{m \times n}(F)$ with
respect to `PaperLib.RankMetric.tracePairing F₀`. -/
noncomputable def delsarteDual (F₀ : Type*) [Field F₀] [Algebra F₀ F]
    (C : Submodule F₀ (Matrix m n F)) : Submodule F₀ (Matrix m n F) :=
  (tracePairing F₀).orthogonal C

/-- Membership characterization for `PaperLib.RankMetric.delsarteDual`:
$Y \in C^\perp \iff \forall X \in C,\; b_{F/F_0}(X, Y) = 0$. -/
@[grind =] lemma mem_delsarteDual_iff {F₀ : Type*} [Field F₀] [Algebra F₀ F]
    {C : Submodule F₀ (Matrix m n F)} {Y : Matrix m n F} :
    Y ∈ delsarteDual F₀ C ↔ ∀ X ∈ C, tracePairing F₀ X Y = 0 :=
  LinearMap.BilinForm.mem_orthogonal_iff

/-- Complementary $F_0$-dimension formula
$\dim_{F_0} C + \dim_{F_0} C^\perp = [F : F_0]\,|m|\,|n|$. -/
theorem finrank_add_finrank_delsarteDual (F₀ : Type*) [Field F₀] [Algebra F₀ F]
    [FiniteDimensional F₀ F] [Algebra.IsSeparable F₀ F] (C : Submodule F₀ (Matrix m n F)) :
    Module.finrank F₀ C + Module.finrank F₀ (delsarteDual F₀ C) =
      Module.finrank F₀ F * (Fintype.card m * Fintype.card n) := by
  have hnd := tracePairing_nondegenerate (m := m) (n := n) F₀ (F := F)
  rw [delsarteDual, LinearMap.BilinForm.finrank_orthogonal hnd C]
  have hdim : Module.finrank F₀ (Matrix m n F) =
      Module.finrank F₀ F * (Fintype.card m * Fintype.card n) := by
    rw [← Module.finrank_mul_finrank F₀ F (Matrix m n F), Module.finrank_matrix,
      Module.finrank_self, mul_one]
  have hle : Module.finrank F₀ C ≤ Module.finrank F₀ (Matrix m n F) := Submodule.finrank_le C
  omega

/-- Double-dual involution $(C^\perp)^\perp = C$ over any finite separable field extension
$F / F_0$. -/
@[simp] theorem delsarteDual_delsarteDual (F₀ : Type*) [Field F₀] [Algebra F₀ F]
    [FiniteDimensional F₀ F] [Algebra.IsSeparable F₀ F] (C : Submodule F₀ (Matrix m n F)) :
    delsarteDual F₀ (delsarteDual F₀ C) = C :=
  LinearMap.BilinForm.orthogonal_orthogonal (tracePairing_nondegenerate F₀)
    (tracePairing_isSymm F₀).isRefl C

/-- Helper lemma: if $\mathrm{rank}(Y) \le k \le |m|$, there exist $Q \in \mathrm{GL}_m(F)$ and a
$k$-element row subset $J \subseteq m$ outside which all rows of $Q Y$ vanish. -/
private lemma exists_unit_mul_rows_eq_zero_of_rank_le [DecidableEq m] {k : ℕ}
    (hk : k ≤ Fintype.card m) {Y : Matrix m n F} (hr : Y.rank ≤ k) :
    ∃ (Q : (Matrix m m F)ˣ) (J : Finset m),
      J.card = k ∧ ∀ i : m, i ∉ J → ∀ j : n, ((Q : Matrix m m F) * Y) i j = 0 := by
  classical
  let W : Submodule F (m → F) := LinearMap.range Y.mulVecLin
  obtain ⟨W_compl, hcompl⟩ := W.exists_isCompl
  have hW_dim : Module.finrank F W = Y.rank := rfl
  have hcompl_dim : Y.rank + Module.finrank F W_compl = Fintype.card m := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq W W_compl
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, Module.finrank_pi,
      add_zero, hW_dim] at h
    exact h.symm
  have hk_sub : k - Y.rank ≤ Module.finrank F W_compl := by omega
  let bWc : Module.Basis (Fin (Module.finrank F W_compl)) F W_compl := Module.finBasis F W_compl
  let S_extra : Finset (Fin (Module.finrank F W_compl)) :=
    Finset.univ.filter fun t ↦ t.1 < k - Y.rank
  have hS_card : S_extra.card = k - Y.rank := by
    have hmap : S_extra = (Finset.range (k - Y.rank)).attach.map
        ⟨fun x ↦ ⟨x.1, (Finset.mem_range.mp x.2).trans_le hk_sub⟩,
          fun x y h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
      ext t
      simp only [S_extra, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach]
      exact ⟨fun ht ↦ ⟨⟨t.1, Finset.mem_range.mpr ht⟩, rfl⟩,
        fun ⟨x, hx⟩ ↦ hx ▸ Finset.mem_range.mp x.2⟩
    rw [hmap, Finset.card_map, Finset.card_attach, Finset.card_range]
  let W_extra : Submodule F (m → F) :=
    Submodule.span F ((fun t ↦ (bWc t : m → F)) '' (S_extra : Set _))
  let W₁ : Submodule F (m → F) := W ⊔ W_extra
  have hW_le : W ≤ W₁ := le_sup_left
  have hdisj : Disjoint W W_extra := by
    refine hcompl.disjoint.mono_right ?_
    rw [Submodule.span_le]
    rintro _ ⟨t, _, rfl⟩
    exact (bWc t).2
  have hli_extra : LinearIndependent F (fun t : S_extra ↦ (bWc t.1 : m → F)) := by
    have h1 := bWc.linearIndependent.comp (Subtype.val : S_extra → _) Subtype.val_injective
    exact (LinearMap.linearIndependent_iff W_compl.subtype W_compl.ker_subtype).mpr h1
  have hdim_extra : Module.finrank F W_extra = k - Y.rank := by
    have hspan : W_extra = Submodule.span F (Set.range fun t : S_extra ↦ (bWc t.1 : m → F)) := by
      dsimp only [W_extra]
      congr 1
      ext y
      simp
    rw [hspan, finrank_span_eq_card hli_extra, Fintype.card_coe, hS_card]
  have hdim_W₁ : Module.finrank F W₁ = k := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq W W_extra
    rw [hdisj.eq_bot, finrank_bot, add_zero, hW_dim, hdim_extra] at h
    dsimp [W₁]; omega
  obtain ⟨W₂, hcompl₁⟩ := W₁.exists_isCompl
  have hdim_W₂ : Module.finrank F W₂ = Fintype.card m - k := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
    rw [hcompl₁.sup_eq_top, hcompl₁.inf_eq_bot, finrank_top, finrank_bot, Module.finrank_pi,
      add_zero, hdim_W₁] at h
    omega
  obtain ⟨J, _, hJcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset m)) (n := k)
    (by rw [Finset.card_univ]; exact hk)
  let V₁ : Submodule F (m → F) := { carrier := {v | ∀ i ∉ J, v i = 0}
                                    zero_mem' := fun _ _ ↦ rfl
                                    add_mem' := fun ha hb i hi ↦ by simp [ha i hi, hb i hi]
                                    smul_mem' := fun c _ ha i hi ↦ by simp [ha i hi] }
  let V₂ : Submodule F (m → F) := { carrier := {v | ∀ i ∈ J, v i = 0}
                                    zero_mem' := fun _ _ ↦ rfl
                                    add_mem' := fun ha hb i hi ↦ by simp [ha i hi, hb i hi]
                                    smul_mem' := fun c _ ha i hi ↦ by simp [ha i hi] }
  have hV_compl : IsCompl V₁ V₂ := by
    rw [isCompl_iff]
    refine ⟨Submodule.disjoint_def.mpr fun v hv₁ hv₂ ↦ funext fun i ↦ ?_,
      codisjoint_iff.mpr (top_unique fun v _ ↦ ?_)⟩
    · by_cases hi : i ∈ J
      · exact hv₂ i hi
      · exact hv₁ i hi
    · let v₁ : m → F := fun i ↦ if i ∈ J then v i else 0
      let v₂ : m → F := fun i ↦ if i ∈ J then 0 else v i
      have hv₁ : v₁ ∈ V₁ := fun i hi ↦ by simp [v₁, hi]
      have hv₂ : v₂ ∈ V₂ := fun i hi ↦ by simp [v₂, hi]
      have hv_eq : v = v₁ + v₂ := by
        ext i; simp only [Pi.add_apply, v₁, v₂]; split_ifs <;> simp
      rw [hv_eq]
      exact Submodule.add_mem_sup hv₁ hv₂
  let eV₁ : (J → F) ≃ₗ[F] V₁ :=
    { toFun := fun w ↦ ⟨fun i ↦ if hi : i ∈ J then w ⟨i, hi⟩ else 0,
        fun i hi ↦ by simp [hi]⟩
      invFun := fun v i ↦ v.1 i.1
      left_inv := fun w ↦ funext fun ⟨i, hi⟩ ↦ by simp [hi]
      right_inv := fun ⟨v, hv⟩ ↦ Subtype.ext (funext fun i ↦ by
        dsimp only
        split_ifs with hi
        · rfl
        · exact (hv i hi).symm)
      map_add' := fun w₁ w₂ ↦ Subtype.ext (funext fun i ↦ by
        simp only [Submodule.coe_add, Pi.add_apply]
        split_ifs <;> simp)
      map_smul' := fun c w ↦ Subtype.ext (funext fun i ↦ by
        simp only [SetLike.val_smul, Pi.smul_apply, RingHom.id_apply]
        split_ifs <;> simp) }
  have hdim_V₁ : Module.finrank F V₁ = k := by
    rw [← eV₁.finrank_eq, Module.finrank_pi, Fintype.card_coe, hJcard]
  have hdim_V₂ : Module.finrank F V₂ = Fintype.card m - k := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq V₁ V₂
    rw [hV_compl.sup_eq_top, hV_compl.inf_eq_bot, finrank_top, finrank_bot, Module.finrank_pi,
      add_zero, hdim_V₁] at h
    omega
  let e₁ : W₁ ≃ₗ[F] V₁ := LinearEquiv.ofFinrankEq W₁ V₁ (hdim_W₁.trans hdim_V₁.symm)
  let e₂ : W₂ ≃ₗ[F] V₂ := LinearEquiv.ofFinrankEq W₂ V₂ (hdim_W₂.trans hdim_V₂.symm)
  let φ : (m → F) ≃ₗ[F] (m → F) :=
    (Submodule.prodEquivOfIsCompl W₁ W₂ hcompl₁).symm.trans
      ((e₁.prodCongr e₂).trans (Submodule.prodEquivOfIsCompl V₁ V₂ hV_compl))
  let Q : (Matrix m m F)ˣ :=
    { val := LinearMap.toMatrix' φ.toLinearMap
      inv := LinearMap.toMatrix' φ.symm.toLinearMap
      val_inv := by
        have hcomp : φ.toLinearMap.comp φ.symm.toLinearMap = LinearMap.id :=
          LinearMap.ext φ.apply_symm_apply
        rw [← LinearMap.toMatrix'_comp, hcomp, LinearMap.toMatrix'_id]
      inv_val := by
        have hcomp : φ.symm.toLinearMap.comp φ.toLinearMap = LinearMap.id :=
          LinearMap.ext φ.symm_apply_apply
        rw [← LinearMap.toMatrix'_comp, hcomp, LinearMap.toMatrix'_id] }
  refine ⟨Q, J, hJcard, fun i hi j ↦ ?_⟩
  have hcol_mem : Y.mulVecLin (Pi.single j 1) ∈ W₁ :=
    hW_le ⟨Pi.single j 1, rfl⟩
  have hφ_mem : φ (Y.mulVecLin (Pi.single j 1)) ∈ V₁ := by
    let p : W₁ × W₂ := (⟨Y.mulVecLin (Pi.single j 1), hcol_mem⟩, 0)
    have hp : Submodule.prodEquivOfIsCompl W₁ W₂ hcompl₁ p = Y.mulVecLin (Pi.single j 1) := by
      change (Y.mulVecLin (Pi.single j 1)) + (0 : m → F) = _
      exact add_zero _
    rw [← hp]
    have heq : φ (Submodule.prodEquivOfIsCompl W₁ W₂ hcompl₁ p) =
        (e₁ ⟨Y.mulVecLin (Pi.single j 1), hcol_mem⟩ : m → F) := by
      simp only [φ, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
        LinearEquiv.prodCongr_apply, p, map_zero]
      exact add_zero _
    rw [heq]
    exact (e₁ ⟨Y.mulVecLin (Pi.single j 1), hcol_mem⟩).2
  have hmul : ((Q : Matrix m m F) * Y) i j = φ (Y.mulVecLin (Pi.single j 1)) i := by
    have htoLin : Matrix.toLin' (LinearMap.toMatrix' φ.toLinearMap) = φ.toLinearMap :=
      Matrix.toLin'_toMatrix' φ.toLinearMap
    have h1 : ((LinearMap.toMatrix' φ.toLinearMap).mulVec (Y.mulVec (Pi.single j 1))) i =
        φ (Y.mulVecLin (Pi.single j 1)) i := by
      change (Matrix.toLin' (LinearMap.toMatrix' φ.toLinearMap) (Y.mulVecLin (Pi.single j 1))) i = _
      rw [htoLin]
      rfl
    rw [← h1, Matrix.mulVec_mulVec]
    exact (congr_fun (Matrix.mulVec_single_one ((Q : Matrix m m F) * Y) j) i).symm
  rw [hmul]
  exact hφ_mem i hi

/-- **Delsarte's duality theorem**: for a subfield $F_0 \le F$ of a finite field $F$ and
$1 \le k < |m| \le |n|$, if $C \le M_{m \times n}(F)$ is an $F_0$-linear MRD code of minimum
distance $|m| - k + 1$, then its Delsarte dual $C^\perp$ is an $F_0$-linear MRD code of minimum
distance $k + 1$. -/
theorem isMRDCode_delsarteDual [Finite F] {F₀ : Type*} [Field F₀] [Algebra F₀ F] {k : ℕ}
    (hk₁ : 1 ≤ k) (hkm : k < Fintype.card m) (hmn : Fintype.card m ≤ Fintype.card n)
    (C : Submodule F₀ (Matrix m n F))
    (hC : IsMRDCode (Fintype.card m - k + 1) (C : Set (Matrix m n F))) :
    IsMRDCode (k + 1) (delsarteDual F₀ C : Set (Matrix m n F)) := by
  classical
  have : Finite F₀ := Finite.of_injective _ (algebraMap F₀ F).injective
  have : FiniteDimensional F₀ F := (Module.Basis.ofVectorSpace F₀ F).finiteDimensional_of_finite
  have hm_eq : Nat.card m = Fintype.card m := Nat.card_eq_fintype_card
  have hn_eq : Nat.card n = Fintype.card n := Nat.card_eq_fintype_card
  rw [isMRDCode_submodule_iff] at hC ⊢
  rcases hC with ⟨_, _, _, hC_rank, hC_dim⟩
  have hdim_sum := finrank_add_finrank_delsarteDual F₀ C
  have hdual_dim : Module.finrank F₀ (delsarteDual F₀ C) =
      Module.finrank F₀ F * (Nat.card n * (Nat.card m - (k + 1) + 1)) := by
    rw [hm_eq, hn_eq] at hC_dim ⊢
    have hsub1 : Fintype.card m - (Fintype.card m - k + 1) + 1 = k := by omega
    have hsub2 : Fintype.card m - (k + 1) + 1 = Fintype.card m - k := by omega
    rw [hsub1] at hC_dim
    rw [hsub2]
    have hmul_eq : Module.finrank F₀ F * (Fintype.card m * Fintype.card n) =
        Module.finrank F₀ F * (Fintype.card n * k) +
          Module.finrank F₀ F * (Fintype.card n * (Fintype.card m - k)) := by
      rw [← mul_add, ← mul_add, Nat.add_sub_of_le hkm.le, mul_comm (Fintype.card m)]
    omega
  refine ⟨by omega, by rw [hm_eq]; omega, by rwa [hm_eq, hn_eq], ?_, hdual_dim⟩
  intro Y hY hY_ne
  by_contra! hr_lt
  have hr_le : Y.rank ≤ k := Nat.lt_succ_iff.mp hr_lt
  obtain ⟨Q, J, hJcard, hQY⟩ := exists_unit_mul_rows_eq_zero_of_rank_le hkm.le hr_le
  let P : (Matrix m m F)ˣ :=
    { val := (↑Q⁻¹ : Matrix m m F).transpose
      inv := (Q : Matrix m m F).transpose
      val_inv := by rw [← Matrix.transpose_mul, Q.mul_inv, Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, Q.inv_mul, Matrix.transpose_one] }
  let Y' : Matrix m n F := (Q : Matrix m m F) * Y
  let mulP : Matrix m n F →ₗ[F₀] Matrix m n F :=
    { toFun := fun X ↦ (P : Matrix m m F) * X
      map_add' := fun X₁ X₂ ↦ Matrix.mul_add _ X₁ X₂
      map_smul' := fun c X ↦ Matrix.mul_smul _ c X }
  have hmulP_inj : Function.Injective mulP := fun X₁ X₂ h ↦ by
    have h1 := congrArg (fun Z ↦ (↑P⁻¹ : Matrix m m F) * Z) h
    simpa [mulP, ← Matrix.mul_assoc, P.inv_mul] using h1
  let C' : Submodule F₀ (Matrix m n F) := C.map mulP
  let U : Submodule F₀ (Matrix m n F) :=
    { carrier := {Z | ∀ i ∈ J, ∀ j : n, Z i j = 0}
      zero_mem' := fun _ _ _ ↦ rfl
      add_mem' := fun ha hb i hi j ↦ by simp [ha i hi j, hb i hi j]
      smul_mem' := fun c _ ha i hi j ↦ by simp [ha i hi j] }
  have hdisj : Disjoint C' U := by
    rw [Submodule.disjoint_def]
    rintro Z ⟨X, hX, rfl⟩ hZU
    by_cases hX0 : X = 0
    · simp [hX0]
    · exfalso
      have hrank_Z : Fintype.card m - k + 1 ≤ (mulP X).rank := by
        have hPZ : (mulP X).rank = X.rank :=
          Matrix.rank_mul_eq_right_of_isUnit_det (P : Matrix m m F) X
            ((Matrix.isUnit_iff_isUnit_det _).mp P.isUnit)
        rw [hPZ]
        exact hC_rank X hX hX0
      have hrank_le : (mulP X).rank ≤ Fintype.card m - k := by
        have hr := rank_le_ncard_of_rows_eq_zero (mulP X) (J : Set m)ᶜ fun i hi j ↦ by
          simp only [Set.mem_compl_iff, not_not, Finset.mem_coe] at hi
          exact hZU i hi j
        have hnc : ((J : Set m)ᶜ : Set m).ncard = Fintype.card m - k := by
          rw [Set.ncard_compl, Set.ncard_coe_finset, hJcard, hm_eq]
        exact hr.trans_eq hnc
      omega
  let eU : (({i : m // i ∉ J} × n) → F) ≃ₗ[F₀] U :=
    { toFun := fun w ↦ ⟨Matrix.of fun i j ↦ if hi : i ∉ J then w (⟨i, hi⟩, j) else 0,
        fun i hi j ↦ by simp [hi]⟩
      invFun := fun Z p ↦ Z.1 p.1.1 p.2
      left_inv := fun w ↦ funext fun ⟨⟨i, hi⟩, j⟩ ↦ by simp [hi]
      right_inv := fun ⟨Z, hZ⟩ ↦ Subtype.ext (Matrix.ext fun i j ↦ by
        by_cases hi : i ∈ J
        · simp [hi, hZ i hi j]
        · simp [hi])
      map_add' := fun w₁ w₂ ↦ Subtype.ext (Matrix.ext fun i j ↦ by
        simp only [Submodule.coe_add, Matrix.add_apply, Matrix.of_apply]
        split_ifs <;> simp)
      map_smul' := fun c w ↦ Subtype.ext (Matrix.ext fun i j ↦ by
        simp only [SetLike.val_smul, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply]
        split_ifs <;> simp) }
  have hdim_U : Module.finrank F₀ U =
      Module.finrank F₀ F * (Fintype.card n * (Fintype.card m - k)) := by
    have hfinU := eU.finrank_eq
    rw [← hfinU, ← Module.finrank_mul_finrank F₀ F, Module.finrank_pi, Fintype.card_prod]
    have hcompl_card : Fintype.card {i : m // i ∉ J} = Fintype.card m - k := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hJcard]
    rw [hcompl_card, mul_comm (Fintype.card m - k)]
  have hdim_C' : Module.finrank F₀ C' = Module.finrank F₀ F * (Fintype.card n * k) := by
    have heqC : Module.finrank F₀ C' = Module.finrank F₀ C :=
      (Submodule.equivMapOfInjective mulP hmulP_inj C).finrank_eq.symm
    rw [heqC, hC_dim, hm_eq, hn_eq]
    congr 2
    omega
  have hsup_top : C' ⊔ U = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h := Submodule.finrank_sup_add_finrank_inf_eq C' U
    rw [hdisj.eq_bot, finrank_bot, add_zero, hdim_C', hdim_U, ← mul_add, ← mul_add,
      Nat.add_sub_of_le hkm.le] at h
    have hmat_dim : Module.finrank F₀ (Matrix m n F) =
        Module.finrank F₀ F * (Fintype.card n * Fintype.card m) := by
      rw [← Module.finrank_mul_finrank F₀ F (Matrix m n F), Module.finrank_matrix,
        Module.finrank_self, mul_one, mul_comm (Fintype.card m)]
    exact h.trans hmat_dim.symm
  have horth : ∀ M : Matrix m n F, tracePairing F₀ Y' M = 0 := by
    intro M
    rw [(tracePairing_isSymm F₀).eq Y' M]
    have hM : M ∈ C' ⊔ U := hsup_top ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hM with ⟨Z₁, ⟨X, hX, rfl⟩, Z₂, hZ₂, rfl⟩
    rw [map_add, LinearMap.add_apply]
    have h₁ : tracePairing F₀ (mulP X) Y' = 0 := by
      have hprod : (mulP X) * Y'.transpose =
          (↑Q⁻¹ : Matrix m m F).transpose *
            ((X * Y.transpose) * (Q : Matrix m m F).transpose) := by
        dsimp [mulP, P, Y']
        rw [Matrix.transpose_mul]
        simp [Matrix.mul_assoc]
      have htr : Matrix.trace ((mulP X) * Y'.transpose) = Matrix.trace (X * Y.transpose) := by
        rw [hprod, Matrix.trace_mul_comm]
        have hcancel : (X * Y.transpose) * (Q : Matrix m m F).transpose *
            (↑Q⁻¹ : Matrix m m F).transpose = X * Y.transpose := by
          rw [Matrix.mul_assoc, ← Matrix.transpose_mul, Q.inv_mul, Matrix.transpose_one,
            Matrix.mul_one]
        rw [hcancel]
      change Algebra.trace F₀ F (Matrix.trace ((mulP X) * Y'.transpose)) = 0
      rw [htr]
      exact mem_delsarteDual_iff.mp hY X hX
    have h₂ : tracePairing F₀ Z₂ Y' = 0 := by
      rw [tracePairing_apply]
      have hsum : (∑ i : m, ∑ j : n, Z₂ i j * Y' i j) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
          by_cases hi : i ∈ J
          · simp [hZ₂ i hi j]
          · simp [Y', hQY i hi j]
      rw [hsum, map_zero]
    rw [h₁, h₂, add_zero]
  have hY'0 : Y' = 0 := (tracePairing_nondegenerate F₀).1 Y' horth
  apply hY_ne
  calc Y = 1 * Y := (Matrix.one_mul Y).symm
    _ = ((↑Q⁻¹ : Matrix m m F) * (Q : Matrix m m F)) * Y := by rw [Q.inv_mul]
    _ = (↑Q⁻¹ : Matrix m m F) * Y' := Matrix.mul_assoc _ _ _
    _ = 0 := by rw [hY'0, Matrix.mul_zero]

/-- Transpose-inverse unit `(P⁻¹)^T` for contragredient action on Delsarte duals. -/
def contragredientUnits [DecidableEq m] (P : (Matrix m m F)ˣ) : (Matrix m m F)ˣ where
  val := (↑P⁻¹ : Matrix m m F).transpose
  inv := (P : Matrix m m F).transpose
  val_inv := by rw [← Matrix.transpose_mul, P.mul_inv, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, P.inv_mul, Matrix.transpose_one]

/-- Over a prime field $\mathbb{F}_p$, every field automorphism $\rho \in \mathrm{Aut}(F)$ commutes
with $\mathrm{Tr}_{F/\mathbb{F}_p}$, so two $\mathbb{F}_p$-linear codes
$C, C' \le M_{m \times n}(F)$
are semilinearly equivalent if and only if their Delsarte duals $C^\perp, (C')^\perp$ are
semilinearly equivalent. -/
theorem areEquivalent_delsarteDual_iff [Finite F] [DecidableEq m] [DecidableEq n] {p : ℕ}
    [Fact (Nat.Prime p)] [Algebra (ZMod p) F]
    (C C' : Submodule (ZMod p) (Matrix m n F)) :
    AreEquivalent (C : Set (Matrix m n F)) (C' : Set (Matrix m n F)) ↔
      AreEquivalent (delsarteDual (ZMod p) C : Set (Matrix m n F))
        (delsarteDual (ZMod p) C' : Set (Matrix m n F)) := by
  have : FiniteDimensional (ZMod p) F :=
    (Module.Basis.ofVectorSpace (ZMod p) F).finiteDimensional_of_finite
  suffices ∀ (D D' : Submodule (ZMod p) (Matrix m n F)),
      AreEquivalent (D : Set (Matrix m n F)) (D' : Set (Matrix m n F)) →
        AreEquivalent (delsarteDual (ZMod p) D : Set (Matrix m n F))
          (delsarteDual (ZMod p) D' : Set (Matrix m n F)) by
    refine ⟨this C C', fun h ↦ ?_⟩
    have hdd := this (delsarteDual (ZMod p) C) (delsarteDual (ZMod p) C') h
    rwa [delsarteDual_delsarteDual, delsarteDual_delsarteDual] at hdd
  intro D D' h
  rw [areEquivalent_iff] at h ⊢
  rcases h with ⟨P, Q, ρ, hD'⟩
  let ρA : F ≃ₐ[ZMod p] F :=
    { ρ with
      commutes' := fun r ↦ by
        have hsub : ((ρ : F →+* F).comp (algebraMap (ZMod p) F)) = algebraMap (ZMod p) F :=
          Subsingleton.elim _ _
        exact RingHom.congr_fun hsub r }
  have htrace_ρ : ∀ x : F, Algebra.trace (ZMod p) F (ρ x) = Algebra.trace (ZMod p) F x := by
    intro x
    have hconj : Algebra.lmul (ZMod p) F (ρ x) =
        ρA.toLinearEquiv.conj (Algebra.lmul (ZMod p) F x) := by
      ext y
      change ρ x * y = ρ (x * ρ.symm y)
      rw [map_mul, RingEquiv.apply_symm_apply]
    rw [Algebra.trace_apply, Algebra.trace_apply, hconj]
    exact LinearMap.trace_conj' (Algebra.lmul (ZMod p) F x) ρA.toLinearEquiv
  refine ⟨contragredientUnits P, contragredientUnits Q, ρ, ?_⟩
  ext W
  simp only [Set.mem_image, SetLike.mem_coe, mem_delsarteDual_iff]
  constructor
  · intro hW
    let Y : Matrix m n F :=
      ((P : Matrix m m F).transpose * W * (Q : Matrix n n F).transpose).map ρ.symm
    have hmapY : Y.map ρ = (P : Matrix m m F).transpose * W * (Q : Matrix n n F).transpose := by
      ext i j
      change ρ (ρ.symm (((P : Matrix m m F).transpose * W *
        (Q : Matrix n n F).transpose) i j)) = _
      exact ρ.apply_symm_apply _
    refine ⟨Y, fun X hX ↦ ?_, ?_⟩
    · have hPXQ : (P : Matrix m m F) * X.map ρ * (Q : Matrix n n F) ∈ D' := by
        have hm : (P : Matrix m m F) * X.map ρ * (Q : Matrix n n F) ∈
            (D' : Set (Matrix m n F)) := by
          rw [hD']
          exact ⟨X, hX, rfl⟩
        exact hm
      have h0 := hW _ hPXQ
      have htr_eq : Matrix.trace (((P : Matrix m m F) * X.map ρ * (Q : Matrix n n F)) *
          W.transpose) = ρ (Matrix.trace (X * Y.transpose)) := by
        have hYT : (Y.transpose).map ρ =
            (Q : Matrix n n F) * W.transpose * (P : Matrix m m F) := by
          have ht : (Y.map ρ).transpose = (Y.transpose).map ρ := by ext i j; rfl
          rw [← ht, hmapY, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
            Matrix.transpose_transpose, Matrix.mul_assoc]
        have hmap_tr : ρ (Matrix.trace (X * Y.transpose)) =
            Matrix.trace (X.map ρ * (Y.transpose).map ρ) := by
          simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        rw [hmap_tr, hYT]
        calc Matrix.trace ((P : Matrix m m F) * X.map ρ * (Q : Matrix n n F) * W.transpose)
            = Matrix.trace ((P : Matrix m m F) * (X.map ρ * (Q : Matrix n n F) * W.transpose)) := by
                simp [Matrix.mul_assoc]
          _ = Matrix.trace ((X.map ρ * (Q : Matrix n n F) * W.transpose) * (P : Matrix m m F)) :=
                Matrix.trace_mul_comm _ _
          _ = Matrix.trace (X.map ρ * ((Q : Matrix n n F) * W.transpose * (P : Matrix m m F))) := by
                simp [Matrix.mul_assoc]
      change Algebra.trace (ZMod p) F (Matrix.trace (X * Y.transpose)) = 0
      rw [← htrace_ρ, ← htr_eq]
      exact h0
    · dsimp [contragredientUnits]
      rw [hmapY]
      have hassoc : (↑P⁻¹ : Matrix m m F).transpose *
          ((P : Matrix m m F).transpose * W * (Q : Matrix n n F).transpose) *
          (↑Q⁻¹ : Matrix n n F).transpose =
          ((P : Matrix m m F) * (↑P⁻¹ : Matrix m m F)).transpose * W *
            ((↑Q⁻¹ : Matrix n n F) * (Q : Matrix n n F)).transpose := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul]
        simp [Matrix.mul_assoc]
      rw [hassoc, P.mul_inv, Q.inv_mul]
      simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  · rintro ⟨Y, hYD, rfl⟩ Z hZ
    have hZ_mem : Z ∈ (D' : Set (Matrix m n F)) := hZ
    rw [hD'] at hZ_mem
    rcases hZ_mem with ⟨X, hX, rfl⟩
    dsimp [contragredientUnits]
    have hYT : ((↑P⁻¹ : Matrix m m F).transpose * Y.map ρ *
        (↑Q⁻¹ : Matrix n n F).transpose).transpose =
        (↑Q⁻¹ : Matrix n n F) * (Y.transpose).map ρ * (↑P⁻¹ : Matrix m m F) := by
      have ht : (Y.map ρ).transpose = (Y.transpose).map ρ := by ext i j; rfl
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_transpose, ht, Matrix.mul_assoc]
    have htr_eq : Matrix.trace (((P : Matrix m m F) * X.map ρ * (Q : Matrix n n F)) *
        ((↑P⁻¹ : Matrix m m F).transpose * Y.map ρ *
          (↑Q⁻¹ : Matrix n n F).transpose).transpose) =
        ρ (Matrix.trace (X * Y.transpose)) := by
      rw [hYT]
      have hcancel : (P : Matrix m m F) * X.map ρ * (Q : Matrix n n F) *
          ((↑Q⁻¹ : Matrix n n F) * (Y.transpose).map ρ * (↑P⁻¹ : Matrix m m F)) =
          (P : Matrix m m F) * (X.map ρ * (Y.transpose).map ρ) * (↑P⁻¹ : Matrix m m F) := by
        calc (P : Matrix m m F) * X.map ρ * (Q : Matrix n n F) *
              ((↑Q⁻¹ : Matrix n n F) * (Y.transpose).map ρ * (↑P⁻¹ : Matrix m m F))
            = (P : Matrix m m F) * X.map ρ * ((Q : Matrix n n F) * (↑Q⁻¹ : Matrix n n F)) *
                (Y.transpose).map ρ * (↑P⁻¹ : Matrix m m F) := by simp [Matrix.mul_assoc]
          _ = (P : Matrix m m F) * (X.map ρ * (Y.transpose).map ρ) * (↑P⁻¹ : Matrix m m F) := by
                rw [Q.mul_inv, Matrix.mul_one]; simp [Matrix.mul_assoc]
      rw [hcancel, Matrix.trace_mul_comm, ← Matrix.mul_assoc, P.inv_mul, Matrix.one_mul]
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    change Algebra.trace (ZMod p) F _ = 0
    rw [htr_eq, htrace_ρ]
    exact hYD X hX

end DelsarteDuality

/-! ### 5. Concrete Witnesses -/

section ConcreteWitnesses

/-- Positive witness: over any finite field $F$, the ambient matrix space $M_{m \times n}(F)$
($1 \le |m| \le |n|$) is an MRD code of minimum distance $1$. -/
theorem isMRDCode_univ {F : Type*} [Field F] [Finite F] {m n : Type*} [Finite m] [Fintype n]
    (hm : 1 ≤ Nat.card m) (hmn : Nat.card m ≤ Nat.card n) :
    IsMRDCode 1 (Set.univ : Set (Matrix m n F)) := by
  classical
  let := Fintype.ofFinite F
  let := Fintype.ofFinite m
  rw [isMRDCode_iff]
  refine ⟨le_rfl, hm, hmn, ?_, ?_⟩
  · rw [← AddSubgroup.coe_top, isCode_addSubgroup_iff]
    intro A _ hne
    by_contra! hr0
    have h0 : A.rank = 0 := Nat.lt_one_iff.mp hr0
    obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
      by_contra! hall
      exact hne (Matrix.ext hall)
    have hcol : A.mulVecLin (Pi.single j 1) ≠ 0 := by
      intro hc
      have h1 := congr_fun hc i
      have hsingle := congr_fun (Matrix.mulVec_single_one A j) i
      rw [Matrix.mulVecLin_apply, hsingle] at h1
      exact hij h1
    have hbot : LinearMap.range A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h0
    have hmem : A.mulVecLin (Pi.single j 1) ∈ (⊥ : Submodule F (m → F)) :=
      hbot ▸ ⟨Pi.single j 1, rfl⟩
    exact hcol ((Submodule.mem_bot F).mp hmem)
  · rw [Set.ncard_univ]
    simp only [Matrix, Nat.card_pi, Finset.prod_const, Finset.card_univ, ← pow_mul]
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card (α := m)]
    congr 2
    omega

/-- Negative witness: `{0, Matrix.single 0 0 1}` in $M_2(F)$ has minimum rank distance $1$, so it is
not a rank-metric $2$-code. -/
theorem not_isCode_two_pair_single (F : Type*) [Field F] :
    ¬ IsCode 2 ({0, Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : F)} :
      Set (Matrix (Fin 2) (Fin 2) F)) := by
  intro h
  have hne : Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : F) ≠ 0 := by
    intro hz
    have h00 := congr_fun (congr_fun hz 0) 0
    simp at h00
  have hr := h _ (by simp) 0 (by simp) hne
  rw [sub_zero] at hr
  have hle : (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : F)).rank ≤ ({0} : Set (Fin 2)).ncard :=
    rank_le_ncard_of_rows_eq_zero _ {0} fun i hi j ↦ by
      simp only [Set.mem_singleton_iff] at hi
      simp [Ne.symm hi]
  rw [Set.ncard_singleton] at hle
  omega

end ConcreteWitnesses

end PaperLib.RankMetric
