module

public import PaperLib.Combinatorics.AssociationScheme.Krein
public import Mathlib.Algebra.Star.Subalgebra

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Terwilliger Subalgebra, Dual Bose--Mesner Algebra, and Triple-Product Vanishing

This module develops the dual Bose--Mesner algebra $\mathcal{A}^*(v_0)$, the Terwilliger
subalgebra $T(v_0)$ relative to a base vertex $v_0 \in X$, and Terwilliger's primal and dual
triple-product vanishing theorems on top of `PaperLib.Combinatorics.AssociationScheme.Krein`:

1. **Dual primitive idempotents and dual adjacency matrices**: `AssociationScheme.dualIdempotent`
   ($E_i^*(v_0) = \mathrm{diag}(A_i(v_0, -))$) and `AssociationScheme.dualAdj`
   ($A_j^*(v_0) = |X|\,\mathrm{diag}(E_j(v_0, -))$) with full `_def` and `@[simp, grind =] _apply`
   APIs.
2. **Dual Bose--Mesner algebra**: orthogonal idempotence $E_i^* E_j^* = \delta_{i, j} E_i^*$,
   resolution of the identity $\sum_i E_i^* = 1$, $E_{i_0}^*$ as the rank-one vertex projector
   at $v_0$, nonzeroness, trace $\mathrm{tr}(E_i^*) = k_i$, Hermiticity and positive
   semidefiniteness of $E_i^*$, linear independence, the commutative subalgebra
   `IsAssociationScheme.dualBoseMesnerSubalgebra` of dimension $|I|$, dual multiplication
   $A_i^* A_j^* = \sum_\ell q_{ij}^\ell A_\ell^*$, mixed action $E_i^* A_j^* = Q_{i, j} E_i^*$,
   basis change via $P$ and $Q$, and Hermiticity of $A_j^*$ for symmetric schemes.
3. **The Terwilliger subalgebra $T(v_0)$**: `AssociationScheme.terwilligerSubalgebra` and
   `AssociationScheme.terwilligerStarSubalgebra`, containment of $\mathcal{A}$ and
   $\mathcal{A}^*(v_0)$, join identity $\mathcal{A} \vee \mathcal{A}^*(v_0) = T(v_0)$, generator
   equivalence between $(A_i, A_j^*)$ and $(E_j, E_i^*)$, and coincidence of the underlying
   subalgebra of `terwilligerStarSubalgebra` with `terwilligerSubalgebra`.
4. **Triple-product vanishing**: primal Frobenius norm identity
   $\sum_{x, y} \|(E_i^* A_r E_k^*)_{x, y}\|^2 = k_k p_{ir}^k$ and vanishing criterion
   $E_i^* A_r E_k^* = 0 \iff p_{ir}^k = 0$ (and $\iff p_{rk}^i = 0$ in symmetric schemes); dual
   Frobenius norm identity $\sum_{x, y} \|(E_j A_s^* E_\ell)_{x, y}\|^2 = m_s q_{j\ell}^s$ and
   vanishing criteria $E_j A_s^* E_\ell = 0 \iff q_{j\ell}^s = 0 \iff q_{js}^\ell = 0 \iff
   q_{\ell s}^j = 0$ for symmetric schemes.
5. **Concrete witnesses**: evaluations and triple-product separations on `completeSchemeAdj`
   (including `Fin 2` vs `Fin 3`), `cycleFourSchemeAdj` ($H(2, 2)$), and the non-symmetric
   scheme `directedThreeCycleAdj`.

## Main declarations

* `AssociationScheme.dualIdempotent`, `AssociationScheme.dualAdj`: dual idempotents and dual
  adjacency matrices relative to $v_0 \in X$.
* `IsAssociationScheme.dualIdempotent_mul_eq`, `IsAssociationScheme.sum_dualIdempotent_eq_one`,
  `IsAssociationScheme.dualIdempotent_i₀`, `IsAssociationScheme.dualIdempotent_ne_zero`,
  `IsAssociationScheme.isHermitian_dualIdempotent`,
  `IsAssociationScheme.posSemidef_dualIdempotent`, `IsAssociationScheme.dualBoseMesnerSubalgebra`,
  `IsAssociationScheme.dualBoseMesnerSubalgebra_comm`,
  `IsAssociationScheme.finrank_dualBoseMesnerSubalgebra`: dual Bose--Mesner algebra structure.
* `IsAssociationScheme.IsPrimitiveIdempotentBasis.dualAdj_j₀_eq_one`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.dualAdj_mul_eq_sum_kreinParam`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.dualIdempotent_mul_dualAdj`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.dualAdj_eq_sum_secondEigenmatrix`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.dualIdempotent_eq_sum_firstEigenmatrix`,
  `IsSymmAssociationScheme.isHermitian_dualAdj`: dual Krein and eigenmatrix transition laws.
* `AssociationScheme.terwilligerSubalgebra`, `AssociationScheme.terwilligerStarSubalgebra`,
  `IsAssociationScheme.boseMesnerSubalgebra_le_terwilligerSubalgebra`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis`
  (`dualBoseMesnerSubalgebra_le_terwilligerSubalgebra`,
   `terwilligerSubalgebra_eq_adjoin_idempotent`, `terwilligerStarSubalgebra_toSubalgebra`):
  Terwilliger subalgebra and generator equivalences.
* `IsAssociationScheme.dualIdempotent_mul_adj_mul_dualIdempotent_eq_zero_iff`,
  `IsSymmAssociationScheme.dualIdempotent_mul_adj_mul_dualIdempotent_eq_zero_iff`,
  `IsSymmAssociationScheme.sum_norm_sq_idempotent_mul_dualAdj_mul_idempotent`,
  `IsSymmAssociationScheme.idempotent_mul_dualAdj_mul_idempotent_eq_zero_iff`: primal and dual
  triple-product vanishing theorems.
-/

public section

open scoped Matrix ComplexOrder
open AssociationScheme

section DualMatrices
namespace AssociationScheme

/-- The $i$-th dual primitive idempotent $E_i^*(v_0) = \mathrm{diag}(A_i(v_0, -))$
relative to a base vertex $v_0 \in X$. -/
def dualIdempotent {X I : Type*} [DecidableEq X]
    (A : I → Matrix X X ℂ) (v₀ : X) (i : I) : Matrix X X ℂ :=
  Matrix.diagonal fun v ↦ A i v₀ v

/-- Definitional unfolding of `AssociationScheme.dualIdempotent`. -/
lemma dualIdempotent_def {X I : Type*} [DecidableEq X]
    (A : I → Matrix X X ℂ) (v₀ : X) (i : I) :
    dualIdempotent A v₀ i = Matrix.diagonal fun v ↦ A i v₀ v := by rfl

/-- Entrywise evaluation of `AssociationScheme.dualIdempotent`. -/
@[simp, grind =] lemma dualIdempotent_apply {X I : Type*} [DecidableEq X]
    (A : I → Matrix X X ℂ) (v₀ : X) (i : I) (x y : X) :
    dualIdempotent A v₀ i x y = if x = y then A i v₀ x else 0 := by rfl

/-- The $j$-th dual adjacency matrix $A_j^*(v_0) = |X|\,\mathrm{diag}(E_j(v_0, -))$
relative to a base vertex $v_0 \in X$. -/
def dualAdj {X J : Type*} [Fintype X] [DecidableEq X]
    (E : J → Matrix X X ℂ) (v₀ : X) (j : J) : Matrix X X ℂ :=
  Matrix.diagonal fun v ↦ (Fintype.card X : ℂ) * E j v₀ v

/-- Definitional unfolding of `AssociationScheme.dualAdj`. -/
lemma dualAdj_def {X J : Type*} [Fintype X] [DecidableEq X]
    (E : J → Matrix X X ℂ) (v₀ : X) (j : J) :
    dualAdj E v₀ j = Matrix.diagonal fun v ↦ (Fintype.card X : ℂ) * E j v₀ v := by rfl

/-- Entrywise evaluation of `AssociationScheme.dualAdj`. -/
@[simp, grind =] lemma dualAdj_apply {X J : Type*} [Fintype X] [DecidableEq X]
    (E : J → Matrix X X ℂ) (v₀ : X) (j : J) (x y : X) :
    dualAdj E v₀ j x y = if x = y then (Fintype.card X : ℂ) * E j v₀ x else 0 := by rfl

end AssociationScheme
end DualMatrices

section DualBoseMesner
variable {X I J : Type*} [Fintype X] [DecidableEq X] [Fintype I] [Fintype J]
  {i₀ : I} {A : I → Matrix X X ℂ}

namespace IsAssociationScheme

/-- Every row $v_0$ of an adjacency matrix $A_i$ contains at least one entry equal to `1`. -/
lemma exists_apply_eq_one_row (hA : IsAssociationScheme i₀ A) (v₀ : X) (i : I) :
    ∃ v : X, A i v₀ v = 1 := by
  classical
  have hcard : 0 < (Finset.univ.filter fun v : X ↦ A i v₀ v = 1).card := by
    rw [hA.card_row_eq_valency i v₀]; exact hA.valency_pos i
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hcard
  exact ⟨v, (Finset.mem_filter.mp hv).2⟩

/-- Pairwise orthogonal idempotence of dual primitive idempotents:
$E_i^*(v_0) E_j^*(v_0) = \delta_{i, j} E_i^*(v_0)$. -/
theorem dualIdempotent_mul_eq [DecidableEq I] (hA : IsAssociationScheme i₀ A)
    (v₀ : X) (i j : I) :
    dualIdempotent A v₀ i * dualIdempotent A v₀ j =
      if i = j then dualIdempotent A v₀ i else 0 := by
  rw [dualIdempotent_def, dualIdempotent_def, Matrix.diagonal_mul_diagonal]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    congr 1; funext v
    exact (hA.isZeroOneMatrix i).mul_self_entry v₀ v
  · simp only [hij, ↓reduceIte]
    rw [← Matrix.diagonal_zero]
    congr 1; funext v
    have h := congr_fun (congr_fun (hA.hadamard_eq i j) v₀) v
    simpa [hij, Matrix.hadamard_apply] using h

/-- Idempotence of dual primitive idempotents: $E_i^*(v_0)^2 = E_i^*(v_0)$. -/
lemma dualIdempotent_mul_self (hA : IsAssociationScheme i₀ A) (v₀ : X) (i : I) :
    dualIdempotent A v₀ i * dualIdempotent A v₀ i = dualIdempotent A v₀ i := by
  classical
  simpa using hA.dualIdempotent_mul_eq v₀ i i

/-- Orthogonality of distinct dual primitive idempotents: $E_i^*(v_0) E_j^*(v_0) = 0$
for $i \ne j$. -/
lemma dualIdempotent_mul_eq_zero (hA : IsAssociationScheme i₀ A) (v₀ : X) {i j : I}
    (hij : i ≠ j) :
    dualIdempotent A v₀ i * dualIdempotent A v₀ j = 0 := by
  classical
  simpa [hij] using hA.dualIdempotent_mul_eq v₀ i j

/-- Dual resolution of the identity: $\sum_{i \in I} E_i^*(v_0) = I_X$. -/
theorem sum_dualIdempotent_eq_one (hA : IsAssociationScheme i₀ A) (v₀ : X) :
    ∑ i, dualIdempotent A v₀ i = 1 := by
  ext x y
  rw [Matrix.sum_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [dualIdempotent_apply, ↓reduceIte, Matrix.one_apply_eq]
    have hsum := congr_fun (congr_fun hA.sum_eq_allOnes v₀) x
    simpa [Matrix.sum_apply] using hsum
  · simp [dualIdempotent_apply, hxy, Matrix.one_apply_ne hxy]

/-- The diagonal dual idempotent $E_{i_0}^*(v_0)$ is the diagonal projection onto $\{v_0\}$. -/
lemma dualIdempotent_i₀ (hA : IsAssociationScheme i₀ A) (v₀ : X) :
    dualIdempotent A v₀ i₀ = Matrix.diagonal fun v ↦ if v₀ = v then (1 : ℂ) else 0 := by
  rw [dualIdempotent_def]
  congr 1; funext v
  rw [hA.apply_i₀, Matrix.one_apply]

/-- Entrywise characterization of $E_{i_0}^*(v_0)$ as the $(v_0, v_0)$-matrix unit. -/
@[grind =] lemma dualIdempotent_i₀_apply (hA : IsAssociationScheme i₀ A) (v₀ x y : X) :
    dualIdempotent A v₀ i₀ x y = if x = v₀ ∧ y = v₀ then 1 else 0 := by
  rw [hA.dualIdempotent_i₀ v₀, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    by_cases hxv : x = v₀
    · subst hxv; simp
    · simp [hxv, Ne.symm hxv]
  · have hne : ¬(x = v₀ ∧ y = v₀) := fun ⟨hx, hy⟩ ↦ hxy (hx.trans hy.symm)
    simp [hxy, hne]

/-- Every dual primitive idempotent $E_i^*(v_0)$ is nonzero. -/
lemma dualIdempotent_ne_zero (hA : IsAssociationScheme i₀ A) (v₀ : X) (i : I) :
    dualIdempotent A v₀ i ≠ 0 := fun h0 ↦ by
  obtain ⟨v, hv⟩ := hA.exists_apply_eq_one_row v₀ i
  have hev := congr_fun (congr_fun h0 v) v
  simp [dualIdempotent_apply, hv] at hev

/-- The trace of $E_i^*(v_0)$ equals the valency $k_i$. -/
lemma trace_dualIdempotent (hA : IsAssociationScheme i₀ A) (v₀ : X) (i : I) :
    (dualIdempotent A v₀ i).trace = (valency A i : ℂ) := by
  classical
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, dualIdempotent_apply, ↓reduceIte]
  have hrow := congr_fun (hA.mulVec_ones i) v₀
  simpa [Matrix.mulVec, dotProduct] using hrow

/-- Every dual primitive idempotent $E_i^*(v_0)$ is Hermitian. -/
lemma isHermitian_dualIdempotent (hA : IsAssociationScheme i₀ A) (v₀ : X) (i : I) :
    (dualIdempotent A v₀ i).IsHermitian := by
  rw [dualIdempotent_def, Matrix.isHermitian_diagonal_iff]
  intro v
  rcases hA.isZeroOneMatrix i v₀ v with h0 | h1 <;> simp [*]

/-- Every dual primitive idempotent $E_i^*(v_0)$ is positive semidefinite. -/
lemma posSemidef_dualIdempotent (hA : IsAssociationScheme i₀ A) (v₀ : X) (i : I) :
    (dualIdempotent A v₀ i).PosSemidef := by
  rw [dualIdempotent_def, Matrix.posSemidef_diagonal_iff]
  intro v
  rcases hA.isZeroOneMatrix i v₀ v with h0 | h1
  · simp [h0]
  · simp [h1]

/-- The dual primitive idempotents $(E_i^*(v_0))_{i \in I}$ are $\mathbb{C}$-linearly
independent. -/
lemma linearIndependent_dualIdempotent (hA : IsAssociationScheme i₀ A) (v₀ : X) :
    LinearIndependent ℂ (dualIdempotent A v₀) := by
  classical
  exact linearIndependent_of_orthogonal_idempotents
    (hA.dualIdempotent_ne_zero v₀) (hA.dualIdempotent_mul_eq v₀)

/-- The dual Bose--Mesner unital $\mathbb{C}$-subalgebra
$\mathcal{A}^*(v_0) = \mathrm{span}_{\mathbb{C}}\{E_i^*(v_0) \mid i \in I\}$. -/
def dualBoseMesnerSubalgebra (hA : IsAssociationScheme i₀ A) (v₀ : X) :
    Subalgebra ℂ (Matrix X X ℂ) where
  __ := Submodule.span ℂ (Set.range (dualIdempotent A v₀))
  one_mem' := by
    rw [← hA.sum_dualIdempotent_eq_one v₀]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨i, rfl⟩
  mul_mem' {M N} hM hN := by
    classical
    change M ∈ Submodule.span ℂ (Set.range (dualIdempotent A v₀)) at hM
    change N ∈ Submodule.span ℂ (Set.range (dualIdempotent A v₀)) at hN
    change M * N ∈ Submodule.span ℂ (Set.range (dualIdempotent A v₀))
    rw [Submodule.mem_span_range_iff_exists_fun] at hM hN ⊢
    obtain ⟨c, rfl⟩ := hM
    obtain ⟨d, rfl⟩ := hN
    refine ⟨fun i ↦ c i * d i, ?_⟩
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hA.dualIdempotent_mul_eq v₀]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji]) (by simp)]
    simp
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one, ← hA.sum_dualIdempotent_eq_one v₀]
    exact Submodule.smul_mem _ r (Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨i, rfl⟩)

/-- Definitional unfolding of `IsAssociationScheme.dualBoseMesnerSubalgebra`. -/
lemma dualBoseMesnerSubalgebra_def (hA : IsAssociationScheme i₀ A) (v₀ : X) :
    (hA.dualBoseMesnerSubalgebra v₀).toSubmodule =
      Submodule.span ℂ (Set.range (dualIdempotent A v₀)) := by rfl

/-- Membership characterization of `IsAssociationScheme.dualBoseMesnerSubalgebra` in terms of
dual primitive idempotents. -/
@[simp, grind =] lemma mem_dualBoseMesnerSubalgebra_iff (hA : IsAssociationScheme i₀ A)
    (v₀ : X) {M : Matrix X X ℂ} :
    M ∈ hA.dualBoseMesnerSubalgebra v₀ ↔ ∃ c : I → ℂ, M = ∑ i, c i • dualIdempotent A v₀ i := by
  change M ∈ (hA.dualBoseMesnerSubalgebra v₀).toSubmodule ↔ _
  rw [dualBoseMesnerSubalgebra_def, Submodule.mem_span_range_iff_exists_fun]
  exact exists_congr fun _ ↦ eq_comm

/-- Each dual primitive idempotent $E_i^*(v_0)$ belongs to $\mathcal{A}^*(v_0)$. -/
lemma dualIdempotent_mem_dualBoseMesnerSubalgebra (hA : IsAssociationScheme i₀ A)
    (v₀ : X) (i : I) :
    dualIdempotent A v₀ i ∈ hA.dualBoseMesnerSubalgebra v₀ := by
  change dualIdempotent A v₀ i ∈ (hA.dualBoseMesnerSubalgebra v₀).toSubmodule
  rw [dualBoseMesnerSubalgebra_def]
  exact Submodule.subset_span ⟨i, rfl⟩

/-- The dual Bose--Mesner algebra $\mathcal{A}^*(v_0)$ is closed under conjugate transpose. -/
lemma conjTranspose_mem_dualBoseMesnerSubalgebra (hA : IsAssociationScheme i₀ A) (v₀ : X)
    {M : Matrix X X ℂ} (hM : M ∈ hA.dualBoseMesnerSubalgebra v₀) :
    Mᴴ ∈ hA.dualBoseMesnerSubalgebra v₀ := by
  obtain ⟨c, rfl⟩ := (hA.mem_dualBoseMesnerSubalgebra_iff v₀).mp hM
  refine (hA.mem_dualBoseMesnerSubalgebra_iff v₀).mpr ⟨fun i ↦ star (c i), ?_⟩
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Matrix.conjTranspose_smul, (hA.isHermitian_dualIdempotent v₀ i).eq]

/-- $\mathcal{A}^*(v_0)$ coincides with the unital subalgebra generated by
$(E_i^*(v_0))_{i \in I}$. -/
theorem dualBoseMesnerSubalgebra_eq_adjoin (hA : IsAssociationScheme i₀ A) (v₀ : X) :
    hA.dualBoseMesnerSubalgebra v₀ = Algebra.adjoin ℂ (Set.range (dualIdempotent A v₀)) := by
  refine le_antisymm ?_ (Algebra.adjoin_le (Set.range_subset_iff.mpr fun i ↦
      hA.dualIdempotent_mem_dualBoseMesnerSubalgebra v₀ i))
  intro M hM
  obtain ⟨c, rfl⟩ := (hA.mem_dualBoseMesnerSubalgebra_iff v₀).mp hM
  exact Subalgebra.sum_mem _ fun i _ ↦
    Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self i)) _

/-- The dual Bose--Mesner algebra $\mathcal{A}^*(v_0)$ is commutative. -/
theorem dualBoseMesnerSubalgebra_comm (hA : IsAssociationScheme i₀ A) (v₀ : X)
    {M N : Matrix X X ℂ} (hM : M ∈ hA.dualBoseMesnerSubalgebra v₀)
    (hN : N ∈ hA.dualBoseMesnerSubalgebra v₀) : M * N = N * M := by
  classical
  obtain ⟨c, rfl⟩ := (hA.mem_dualBoseMesnerSubalgebra_iff v₀).mp hM
  obtain ⟨d, rfl⟩ := (hA.mem_dualBoseMesnerSubalgebra_iff v₀).mp hN
  rw [Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    hA.dualIdempotent_mul_eq v₀]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
    by_cases hij : i = j
    · subst hij; simp [mul_comm]
    · simp [hij, Ne.symm hij]

/-- The dual Bose--Mesner algebra $\mathcal{A}^*(v_0)$ has complex dimension $|I|$. -/
theorem finrank_dualBoseMesnerSubalgebra (hA : IsAssociationScheme i₀ A) (v₀ : X) :
    Module.finrank ℂ (hA.dualBoseMesnerSubalgebra v₀).toSubmodule = Fintype.card I := by
  rw [dualBoseMesnerSubalgebra_def]
  exact finrank_span_eq_card (hA.linearIndependent_dualIdempotent v₀)

end IsAssociationScheme

namespace IsAssociationScheme.IsPrimitiveIdempotentBasis
variable {hA : IsAssociationScheme i₀ A} [DecidableEq J] {j₀ : J} {E : J → Matrix X X ℂ}

/-- Every primitive idempotent has constant diagonal $E_j(x, x) = |X|^{-1} m_j$. -/
lemma apply_diag_eq (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (j : J) (x : X) :
    E j x x = ((Fintype.card X : ℂ)⁻¹) * (AssociationScheme.multiplicity (E j) : ℂ) := by
  classical
  have hE_sum := congr_fun (congr_fun (hE.idempotent_eq_sum_secondEigenmatrix j) x) x
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] at hE_sum
  rw [Finset.sum_eq_single i₀ (fun r _ hr ↦ by simp [hA.diag_apply_eq r x, hr]) (by simp)]
    at hE_sum
  rw [hA.diag_apply_eq i₀ x, hE.secondEigenmatrix_i₀ j] at hE_sum
  simpa using hE_sum

/-- The trivial dual adjacency matrix is the identity: $A_{j_0}^*(v_0) = I_X$. -/
lemma dualAdj_j₀_eq_one (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (v₀ : X) :
    dualAdj E v₀ j₀ = 1 := by
  have hcard_ne : (Fintype.card X : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hA.nonempty_vertex).ne'
  rw [dualAdj_def, hE.apply_j₀]
  ext x y
  by_cases hxy : x = y
  · subst hxy; simp [mul_inv_cancel₀ hcard_ne]
  · simp [Matrix.diagonal_apply_ne _ hxy, Matrix.one_apply_ne hxy]

/-- Dual Bose--Mesner multiplication law in terms of Krein parameters:
$A_i^*(v_0) A_j^*(v_0) = \sum_{\ell \in J} q_{ij}^\ell A_\ell^*(v_0)$. -/
theorem dualAdj_mul_eq_sum_kreinParam (hE : hA.IsPrimitiveIdempotentBasis j₀ E)
    (v₀ : X) (i j : J) :
    dualAdj E v₀ i * dualAdj E v₀ j = ∑ l, kreinParam E i j l • dualAdj E v₀ l := by
  have hcard_ne : (Fintype.card X : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hA.nonempty_vertex).ne'
  rw [dualAdj_def, dualAdj_def, Matrix.diagonal_mul_diagonal]
  ext x y
  by_cases hxy : x = y
  · subst hxy
    have hhad := congr_fun (congr_fun (hE.hadamard_eq_smul_sum_kreinParam i j) v₀) x
    simp only [Matrix.hadamard_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] at hhad
    simp only [Matrix.diagonal_apply_eq, Matrix.sum_apply, Matrix.smul_apply, dualAdj_apply,
      ↓reduceIte, smul_eq_mul]
    calc ((Fintype.card X : ℂ) * E i v₀ x) * ((Fintype.card X : ℂ) * E j v₀ x)
        = (Fintype.card X : ℂ) * (Fintype.card X : ℂ) * (E i v₀ x * E j v₀ x) := by ring
      _ = (Fintype.card X : ℂ) * (Fintype.card X : ℂ) *
            (((Fintype.card X : ℂ)⁻¹) * ∑ l, kreinParam E i j l * E l v₀ x) := by rw [hhad]
      _ = (Fintype.card X : ℂ) * ((Fintype.card X : ℂ) * (Fintype.card X : ℂ)⁻¹) *
            ∑ l, kreinParam E i j l * E l v₀ x := by ring
      _ = (Fintype.card X : ℂ) * ∑ l, kreinParam E i j l * E l v₀ x := by
            rw [mul_inv_cancel₀ hcard_ne, mul_one]
      _ = ∑ l, kreinParam E i j l * ((Fintype.card X : ℂ) * E l v₀ x) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  · simp [Matrix.sum_apply, Matrix.smul_apply, dualAdj_apply, hxy]

/-- Mixed action of $A_j^*(v_0)$ on $E_i^*(v_0)$:
$E_i^*(v_0) A_j^*(v_0) = Q_{i, j} E_i^*(v_0)$. -/
theorem dualIdempotent_mul_dualAdj (hE : hA.IsPrimitiveIdempotentBasis j₀ E)
    (v₀ : X) (i : I) (j : J) :
    dualIdempotent A v₀ i * dualAdj E v₀ j =
      secondEigenmatrix A E i j • dualIdempotent A v₀ i := by
  have hE_sum := hE.idempotent_eq_sum_secondEigenmatrix j
  have hcard_ne : (Fintype.card X : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hA.nonempty_vertex).ne'
  rw [dualIdempotent_def, dualAdj_def, Matrix.diagonal_mul_diagonal]
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
    rcases hA.isZeroOneMatrix i v₀ x with h0 | h1
    · simp [h0]
    · have hEj := congr_fun (congr_fun hE_sum v₀) x
      simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] at hEj
      rw [Finset.sum_eq_single i
        (fun r _ hr ↦ by simp [apply_eq_zero_of_ne_of_sum_allOnes hA.isZeroOneMatrix
          hA.sum_eq_allOnes h1 hr])
        (by simp)] at hEj
      rw [h1, one_mul, mul_one, hEj, h1]
      field_simp [hcard_ne]
  · simp [Matrix.diagonal_apply_ne _ hxy]

/-- Commuted mixed action: $A_j^*(v_0) E_i^*(v_0) = Q_{i, j} E_i^*(v_0)$. -/
theorem dualAdj_mul_dualIdempotent (hE : hA.IsPrimitiveIdempotentBasis j₀ E)
    (v₀ : X) (j : J) (i : I) :
    dualAdj E v₀ j * dualIdempotent A v₀ i =
      secondEigenmatrix A E i j • dualIdempotent A v₀ i := by
  have hcomm : dualAdj E v₀ j * dualIdempotent A v₀ i =
      dualIdempotent A v₀ i * dualAdj E v₀ j := by
    rw [dualAdj_def, dualIdempotent_def, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1; funext v; ring
  exact hcomm.trans (hE.dualIdempotent_mul_dualAdj v₀ i j)

/-- Dual basis expansion: $A_j^*(v_0) = \sum_{i \in I} Q_{i, j} E_i^*(v_0)$. -/
theorem dualAdj_eq_sum_secondEigenmatrix (hE : hA.IsPrimitiveIdempotentBasis j₀ E)
    (v₀ : X) (j : J) :
    dualAdj E v₀ j = ∑ i, secondEigenmatrix A E i j • dualIdempotent A v₀ i := by
  calc dualAdj E v₀ j = 1 * dualAdj E v₀ j := (Matrix.one_mul _).symm
    _ = (∑ i, dualIdempotent A v₀ i) * dualAdj E v₀ j := by rw [hA.sum_dualIdempotent_eq_one]
    _ = ∑ i, dualIdempotent A v₀ i * dualAdj E v₀ j := Finset.sum_mul _ _ _
    _ = ∑ i, secondEigenmatrix A E i j • dualIdempotent A v₀ i :=
          Finset.sum_congr rfl fun i _ ↦ hE.dualIdempotent_mul_dualAdj v₀ i j

/-- Dual first-eigenmatrix expansion:
$|X| E_i^*(v_0) = \sum_{j \in J} P_{j, i} A_j^*(v_0)$. -/
theorem dualIdempotent_eq_sum_firstEigenmatrix (hE : hA.IsPrimitiveIdempotentBasis j₀ E)
    (v₀ : X) (i : I) :
    (Fintype.card X : ℂ) • dualIdempotent A v₀ i =
      ∑ j, firstEigenmatrix A E j i • dualAdj E v₀ j := by
  have hAi := hE.adj_eq_sum_firstEigenmatrix i
  ext x y
  by_cases hxy : x = y
  · subst hxy
    have heval := congr_fun (congr_fun hAi v₀) x
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at heval
    simp only [Matrix.smul_apply, Matrix.sum_apply, dualIdempotent_apply, dualAdj_apply,
      ↓reduceIte, smul_eq_mul]
    calc (Fintype.card X : ℂ) * A i v₀ x
        = (Fintype.card X : ℂ) * ∑ j, firstEigenmatrix A E j i * E j v₀ x := by rw [heval]
      _ = ∑ j, firstEigenmatrix A E j i * ((Fintype.card X : ℂ) * E j v₀ x) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
  · simp [Matrix.sum_apply, Matrix.smul_apply, dualIdempotent_apply, dualAdj_apply, hxy]

/-- Every dual adjacency matrix $A_j^*(v_0)$ lies in $\mathcal{A}^*(v_0)$. -/
lemma dualAdj_mem_dualBoseMesnerSubalgebra (hE : hA.IsPrimitiveIdempotentBasis j₀ E)
    (v₀ : X) (j : J) :
    dualAdj E v₀ j ∈ hA.dualBoseMesnerSubalgebra v₀ := by
  rw [hE.dualAdj_eq_sum_secondEigenmatrix v₀ j]
  exact (hA.mem_dualBoseMesnerSubalgebra_iff v₀).mpr ⟨fun i ↦ secondEigenmatrix A E i j, rfl⟩

/-- Membership characterization of $\mathcal{A}^*(v_0)$ in terms of dual adjacency matrices. -/
theorem mem_dualBoseMesnerSubalgebra_iff_dualAdj (hE : hA.IsPrimitiveIdempotentBasis j₀ E)
    (v₀ : X) {M : Matrix X X ℂ} :
    M ∈ hA.dualBoseMesnerSubalgebra v₀ ↔ ∃ d : J → ℂ, M = ∑ j, d j • dualAdj E v₀ j := by
  refine ⟨fun hM ↦ ?_, fun ⟨d, hd⟩ ↦ hd ▸ Subalgebra.sum_mem _ fun j _ ↦
    Subalgebra.smul_mem _ (hE.dualAdj_mem_dualBoseMesnerSubalgebra v₀ j) _⟩
  have hcard_ne : (Fintype.card X : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hA.nonempty_vertex).ne'
  obtain ⟨c, rfl⟩ := (hA.mem_dualBoseMesnerSubalgebra_iff v₀).mp hM
  refine ⟨fun j ↦ ((Fintype.card X : ℂ)⁻¹) * ∑ i, c i * firstEigenmatrix A E j i, ?_⟩
  have hEstar : ∀ i : I, dualIdempotent A v₀ i =
      ((Fintype.card X : ℂ)⁻¹) • ∑ j, firstEigenmatrix A E j i • dualAdj E v₀ j := fun i ↦ by
    rw [← hE.dualIdempotent_eq_sum_firstEigenmatrix v₀ i, smul_smul, inv_mul_cancel₀ hcard_ne,
      one_smul]
  simp_rw [hEstar, smul_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- $\mathcal{A}^*(v_0)$ is generated as a unital $\mathbb{C}$-subalgebra by
$(A_j^*(v_0))_{j \in J}$. -/
theorem dualBoseMesnerSubalgebra_eq_adjoin_dualAdj (hE : hA.IsPrimitiveIdempotentBasis j₀ E)
    (v₀ : X) :
    hA.dualBoseMesnerSubalgebra v₀ = Algebra.adjoin ℂ (Set.range (dualAdj E v₀)) := by
  refine le_antisymm ?_ (Algebra.adjoin_le (Set.range_subset_iff.mpr fun j ↦
      hE.dualAdj_mem_dualBoseMesnerSubalgebra v₀ j))
  intro M hM
  obtain ⟨d, rfl⟩ := (hE.mem_dualBoseMesnerSubalgebra_iff_dualAdj v₀).mp hM
  exact Subalgebra.sum_mem _ fun j _ ↦
    Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self j)) _

end IsAssociationScheme.IsPrimitiveIdempotentBasis

namespace IsSymmAssociationScheme

/-- Every adjacency matrix $A_i$ of a symmetric association scheme is Hermitian. -/
lemma isHermitian_adj (hsym : IsSymmAssociationScheme i₀ A) (i : I) :
    (A i).IsHermitian := by
  rw [Matrix.IsHermitian, hsym.1.conjTranspose_eq,
    hsym.1.transposeIndex_eq_self_of_isSymm (hsym.isSymm i)]

/-- In a symmetric association scheme, every dual adjacency matrix $A_j^*(v_0)$ is Hermitian. -/
theorem isHermitian_dualAdj (hsym : IsSymmAssociationScheme i₀ A) [DecidableEq J] {j₀ : J}
    {E : J → Matrix X X ℂ} (hE : hsym.1.IsPrimitiveIdempotentBasis j₀ E) (v₀ : X) (j : J) :
    (dualAdj E v₀ j).IsHermitian := by
  rw [dualAdj_def, Matrix.isHermitian_diagonal_iff]
  intro v
  have him := hsym.im_apply_eq_zero_of_isIdempotentElem (hE.mem_boseMesner j) (hE.mul_self j) v₀ v
  have hreal : E j v₀ v = ((E j v₀ v).re : ℂ) := Complex.ext rfl him
  rw [hreal]
  simp [IsSelfAdjoint, Complex.conj_ofReal]

end IsSymmAssociationScheme
end DualBoseMesner

section TerwilligerSubalgebraDefs
variable {X I J : Type*} [Fintype X] [DecidableEq X]

namespace AssociationScheme

/-- The Terwilliger subalgebra $T(v_0) \le \mathrm{Mat}_{X \times X}(\mathbb{C})$ generated by
$(A_i)_{i \in I}$ and $(A_j^*(v_0))_{j \in J}$. -/
noncomputable def terwilligerSubalgebra (A : I → Matrix X X ℂ) (E : J → Matrix X X ℂ)
    (v₀ : X) : Subalgebra ℂ (Matrix X X ℂ) :=
  Algebra.adjoin ℂ (Set.range A ∪ Set.range (dualAdj E v₀))

/-- Definitional unfolding of `AssociationScheme.terwilligerSubalgebra`. -/
lemma terwilligerSubalgebra_def (A : I → Matrix X X ℂ) (E : J → Matrix X X ℂ) (v₀ : X) :
    terwilligerSubalgebra A E v₀ =
      Algebra.adjoin ℂ (Set.range A ∪ Set.range (dualAdj E v₀)) := by rfl

/-- Each adjacency matrix $A_i$ lies in `terwilligerSubalgebra A E v₀`. -/
lemma adj_mem_terwilligerSubalgebra (A : I → Matrix X X ℂ) (E : J → Matrix X X ℂ)
    (v₀ : X) (i : I) : A i ∈ terwilligerSubalgebra A E v₀ :=
  Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)

/-- Each dual adjacency matrix $A_j^*(v_0)$ lies in `terwilligerSubalgebra A E v₀`. -/
lemma dualAdj_mem_terwilligerSubalgebra (A : I → Matrix X X ℂ) (E : J → Matrix X X ℂ)
    (v₀ : X) (j : J) : dualAdj E v₀ j ∈ terwilligerSubalgebra A E v₀ :=
  Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)

/-- The Terwilliger $*$-subalgebra $T^*(v_0) \le \mathrm{Mat}_{X \times X}(\mathbb{C})$
generated by $(A_i)_{i \in I}$ and $(A_j^*(v_0))_{j \in J}$. -/
noncomputable def terwilligerStarSubalgebra (A : I → Matrix X X ℂ) (E : J → Matrix X X ℂ)
    (v₀ : X) : StarSubalgebra ℂ (Matrix X X ℂ) :=
  StarAlgebra.adjoin ℂ (Set.range A ∪ Set.range (dualAdj E v₀))

/-- Definitional unfolding of `AssociationScheme.terwilligerStarSubalgebra`. -/
lemma terwilligerStarSubalgebra_def (A : I → Matrix X X ℂ) (E : J → Matrix X X ℂ) (v₀ : X) :
    terwilligerStarSubalgebra A E v₀ =
      StarAlgebra.adjoin ℂ (Set.range A ∪ Set.range (dualAdj E v₀)) := by rfl

/-- Each adjacency matrix $A_i$ lies in `terwilligerStarSubalgebra A E v₀`. -/
lemma adj_mem_terwilligerStarSubalgebra (A : I → Matrix X X ℂ) (E : J → Matrix X X ℂ)
    (v₀ : X) (i : I) : A i ∈ terwilligerStarSubalgebra A E v₀ :=
  StarAlgebra.subset_adjoin ℂ _ (Or.inl ⟨i, rfl⟩)

/-- Each dual adjacency matrix $A_j^*(v_0)$ lies in `terwilligerStarSubalgebra A E v₀`. -/
lemma dualAdj_mem_terwilligerStarSubalgebra (A : I → Matrix X X ℂ) (E : J → Matrix X X ℂ)
    (v₀ : X) (j : J) : dualAdj E v₀ j ∈ terwilligerStarSubalgebra A E v₀ :=
  StarAlgebra.subset_adjoin ℂ _ (Or.inr ⟨j, rfl⟩)

end AssociationScheme
end TerwilligerSubalgebraDefs

section TerwilligerSubalgebraInclusions
variable {X I J : Type*} [Fintype X] [DecidableEq X] [Fintype I]
  {i₀ : I} {A : I → Matrix X X ℂ}

namespace IsAssociationScheme

/-- The Bose--Mesner algebra $\mathcal{A}$ is contained in $T(v_0)$. -/
theorem boseMesnerSubalgebra_le_terwilligerSubalgebra (hA : IsAssociationScheme i₀ A)
    (E : J → Matrix X X ℂ) (v₀ : X) :
    hA.boseMesnerSubalgebra ≤ terwilligerSubalgebra A E v₀ := fun M hM ↦ by
  obtain ⟨c, rfl⟩ := hA.mem_boseMesnerSubalgebra_iff.mp hM
  exact Subalgebra.sum_mem _ fun i _ ↦
    Subalgebra.smul_mem _ (adj_mem_terwilligerSubalgebra A E v₀ i) _

/-- The Bose--Mesner $*$-algebra $\mathcal{A}$ is contained in $T^*(v_0)$. -/
theorem boseMesnerStarSubalgebra_le_terwilligerStarSubalgebra (hA : IsAssociationScheme i₀ A)
    (E : J → Matrix X X ℂ) (v₀ : X) :
    hA.boseMesnerStarSubalgebra ≤ terwilligerStarSubalgebra A E v₀ := fun M hM ↦ by
  obtain ⟨c, rfl⟩ := hA.mem_boseMesnerStarSubalgebra_iff.mp hM
  change (∑ i, c i • A i) ∈ (terwilligerStarSubalgebra A E v₀).toSubalgebra
  exact Subalgebra.sum_mem _ fun i _ ↦
    Subalgebra.smul_mem _ (adj_mem_terwilligerStarSubalgebra A E v₀ i) _

end IsAssociationScheme

namespace IsAssociationScheme.IsPrimitiveIdempotentBasis
variable [Fintype J] {hA : IsAssociationScheme i₀ A} [DecidableEq J] {j₀ : J}
  {E : J → Matrix X X ℂ}

/-- The dual Bose--Mesner algebra $\mathcal{A}^*(v_0)$ is contained in $T(v_0)$. -/
theorem dualBoseMesnerSubalgebra_le_terwilligerSubalgebra
    (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (v₀ : X) :
    hA.dualBoseMesnerSubalgebra v₀ ≤ terwilligerSubalgebra A E v₀ := by
  rw [hE.dualBoseMesnerSubalgebra_eq_adjoin_dualAdj v₀]
  exact Algebra.adjoin_le (Set.range_subset_iff.mpr fun j ↦
    dualAdj_mem_terwilligerSubalgebra A E v₀ j)

/-- Every primitive idempotent $E_j$ belongs to $T(v_0)$. -/
lemma idempotent_mem_terwilligerSubalgebra (hE : hA.IsPrimitiveIdempotentBasis j₀ E)
    (v₀ : X) (j : J) :
    E j ∈ terwilligerSubalgebra A E v₀ :=
  hA.boseMesnerSubalgebra_le_terwilligerSubalgebra E v₀
    ((hA.mem_boseMesnerSubalgebra_iff).mpr
      ((hA.mem_boseMesnerSubmodule_iff).mp (hE.mem_boseMesner j)))

/-- Every dual primitive idempotent $E_i^*(v_0)$ belongs to $T(v_0)$. -/
lemma dualIdempotent_mem_terwilligerSubalgebra (hE : hA.IsPrimitiveIdempotentBasis j₀ E)
    (v₀ : X) (i : I) :
    dualIdempotent A v₀ i ∈ terwilligerSubalgebra A E v₀ :=
  hE.dualBoseMesnerSubalgebra_le_terwilligerSubalgebra v₀
    (hA.dualIdempotent_mem_dualBoseMesnerSubalgebra v₀ i)

/-- The Terwilliger subalgebra $T(v_0)$ equals the subalgebra join
$\mathcal{A} \vee \mathcal{A}^*(v_0)$. -/
theorem boseMesnerSubalgebra_sup_dualBoseMesnerSubalgebra_eq
    (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (v₀ : X) :
    hA.boseMesnerSubalgebra ⊔ hA.dualBoseMesnerSubalgebra v₀ = terwilligerSubalgebra A E v₀ := by
  classical
  refine le_antisymm (sup_le (hA.boseMesnerSubalgebra_le_terwilligerSubalgebra E v₀)
      (hE.dualBoseMesnerSubalgebra_le_terwilligerSubalgebra v₀)) (Algebra.adjoin_le ?_)
  rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
  · have hi : A i ∈ hA.boseMesnerSubalgebra :=
      (hA.mem_boseMesnerSubalgebra_iff).mpr ⟨fun r ↦ if r = i then 1 else 0, by simp⟩
    exact (le_sup_left : hA.boseMesnerSubalgebra ≤ _) hi
  · exact (le_sup_right : hA.dualBoseMesnerSubalgebra v₀ ≤ _)
      (hE.dualAdj_mem_dualBoseMesnerSubalgebra v₀ j)

/-- **Generator equivalence**: $T(v_0)$ is equally generated by the primitive idempotents
$(E_j)_{j \in J}$ and the dual primitive idempotents $(E_i^*(v_0))_{i \in I}$. -/
theorem terwilligerSubalgebra_eq_adjoin_idempotent
    (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (v₀ : X) :
    terwilligerSubalgebra A E v₀ =
      Algebra.adjoin ℂ (Set.range E ∪ Set.range (dualIdempotent A v₀)) := by
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
  · rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · rw [hE.adj_eq_sum_firstEigenmatrix i]
      exact Subalgebra.sum_mem _ fun j _ ↦
        Subalgebra.smul_mem _ (Algebra.subset_adjoin (Or.inl ⟨j, rfl⟩)) _
    · rw [hE.dualAdj_eq_sum_secondEigenmatrix v₀ j]
      exact Subalgebra.sum_mem _ fun i _ ↦
        Subalgebra.smul_mem _ (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)) _
  · rintro _ (⟨j, rfl⟩ | ⟨i, rfl⟩)
    · exact hE.idempotent_mem_terwilligerSubalgebra v₀ j
    · exact hE.dualIdempotent_mem_terwilligerSubalgebra v₀ i

/-- The underlying subalgebra of `terwilligerStarSubalgebra A E v₀` coincides with
`terwilligerSubalgebra A E v₀`. -/
theorem terwilligerStarSubalgebra_toSubalgebra (hE : hA.IsPrimitiveIdempotentBasis j₀ E)
    (v₀ : X) :
    (terwilligerStarSubalgebra A E v₀).toSubalgebra = terwilligerSubalgebra A E v₀ := by
  rw [terwilligerStarSubalgebra_def, StarAlgebra.adjoin_toSubalgebra, terwilligerSubalgebra_def]
  refine le_antisymm (Algebra.adjoin_le (Set.union_subset Algebra.subset_adjoin ?_))
    (Algebra.adjoin_mono Set.subset_union_left)
  intro x hx
  change star x ∈ Set.range A ∪ Set.range (dualAdj E v₀) at hx
  rcases hx with ⟨i, hi⟩ | ⟨j, hj⟩
  · have hxi : x = (A i)ᴴ := by rw [← star_star x, ← hi]; rfl
    rw [hxi, hA.conjTranspose_eq i]
    exact Algebra.subset_adjoin (Or.inl ⟨_, rfl⟩)
  · have hxj : x = (dualAdj E v₀ j)ᴴ := by rw [← star_star x, ← hj]; rfl
    have hM' : (dualAdj E v₀ j)ᴴ ∈ hA.dualBoseMesnerSubalgebra v₀ :=
      hA.conjTranspose_mem_dualBoseMesnerSubalgebra v₀
        (hE.dualAdj_mem_dualBoseMesnerSubalgebra v₀ j)
    rw [hxj, ← terwilligerSubalgebra_def]
    exact hE.dualBoseMesnerSubalgebra_le_terwilligerSubalgebra v₀ hM'

end IsAssociationScheme.IsPrimitiveIdempotentBasis
end TerwilligerSubalgebraInclusions

section TripleProductVanishing
variable {X I J : Type*} [Fintype X] [DecidableEq X] [Fintype I] [Fintype J]
  {i₀ : I} {A : I → Matrix X X ℂ}

namespace IsAssociationScheme

/-- Primal Frobenius norm identity:
$\sum_{x, y \in X} \|(E_i^*(v_0) A_r E_k^*(v_0))_{x, y}\|^2 = k_k p_{ir}^k$. -/
theorem sum_norm_sq_dualIdempotent_mul_adj_mul_dualIdempotent (hA : IsAssociationScheme i₀ A)
    (v₀ : X) (i r k : I) :
    ∑ x : X, ∑ y : X, ‖(dualIdempotent A v₀ i * A r * dualIdempotent A v₀ k) x y‖ ^ 2 =
      ((valency A k * intersectionNumber A i r k : ℕ) : ℝ) := by
  classical
  have hentry : ∀ x y : X,
      ‖(dualIdempotent A v₀ i * A r * dualIdempotent A v₀ k) x y‖ ^ 2 =
        if A i v₀ x = 1 ∧ A r x y = 1 ∧ A k v₀ y = 1 then (1 : ℝ) else 0 := fun x y ↦ by
    rw [Matrix.mul_assoc, dualIdempotent_def, dualIdempotent_def, Matrix.diagonal_mul,
      Matrix.mul_diagonal]
    rcases hA.isZeroOneMatrix i v₀ x with hi0 | hi1 <;>
      rcases hA.isZeroOneMatrix r x y with hr0 | hr1 <;>
      rcases hA.isZeroOneMatrix k v₀ y with hk0 | hk1 <;>
      simp [*]
  simp_rw [hentry]
  rw [Finset.sum_comm]
  have hcol : ∀ y : X,
      (∑ x : X, if A i v₀ x = 1 ∧ A r x y = 1 ∧ A k v₀ y = 1 then (1 : ℝ) else 0) =
        if A k v₀ y = 1 then (intersectionNumber A i r k : ℝ) else 0 := fun y ↦ by
    by_cases hk : A k v₀ y = 1
    · simp only [hk, and_true, ↓reduceIte, Finset.sum_boole]
      rw [hA.card_filter_eq_intersectionNumber hk]
    · simp [hk]
  simp_rw [hcol]
  have hmul : ∀ y : X,
      (if A k v₀ y = 1 then (intersectionNumber A i r k : ℝ) else 0) =
        (if A k v₀ y = 1 then (1 : ℝ) else 0) * (intersectionNumber A i r k : ℝ) := fun y ↦ by
    by_cases hk : A k v₀ y = 1 <;> simp [hk]
  simp_rw [hmul, ← Finset.sum_mul, Finset.sum_boole]
  have hcard : (Finset.univ.filter fun y : X ↦ A k v₀ y = 1).card = valency A k := by
    convert hA.card_row_eq_valency k v₀
  rw [hcard, Nat.cast_mul]

/-- **Primal triple-product vanishing theorem**:
$E_i^*(v_0) A_r E_k^*(v_0) = 0 \iff p_{ir}^k = 0$. -/
theorem dualIdempotent_mul_adj_mul_dualIdempotent_eq_zero_iff (hA : IsAssociationScheme i₀ A)
    (v₀ : X) (i r k : I) :
    dualIdempotent A v₀ i * A r * dualIdempotent A v₀ k = 0 ↔
      intersectionNumber A i r k = 0 := by
  have hk_ne : (valency A k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hA.valency_pos k).ne'
  constructor
  · intro h0
    have hsum := hA.sum_norm_sq_dualIdempotent_mul_adj_mul_dualIdempotent v₀ i r k
    simp only [h0, Matrix.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, Nat.cast_mul] at hsum
    have hmul0 : (valency A k : ℝ) * (intersectionNumber A i r k : ℝ) = 0 := hsum.symm
    exact Nat.cast_eq_zero.mp ((_root_.mul_eq_zero.mp hmul0).resolve_left hk_ne)
  · intro hp0
    have hsum := hA.sum_norm_sq_dualIdempotent_mul_adj_mul_dualIdempotent v₀ i r k
    rw [hp0, mul_zero, Nat.cast_zero] at hsum
    ext x y
    have hx : ∑ y' : X, ‖(dualIdempotent A v₀ i * A r * dualIdempotent A v₀ k) x y'‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x' _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hsum x (Finset.mem_univ x)
    have hxy : ‖(dualIdempotent A v₀ i * A r * dualIdempotent A v₀ k) x y‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hx y (Finset.mem_univ y)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hxy)

end IsAssociationScheme

namespace IsCommAssociationScheme

/-- In a commutative association scheme, $E_i^*(v_0) A_r E_k^*(v_0) = 0 \iff p_{ri}^k = 0$. -/
theorem dualIdempotent_mul_adj_mul_dualIdempotent_eq_zero_iff_comm
    (hcomm : IsCommAssociationScheme i₀ A) (v₀ : X) (i r k : I) :
    dualIdempotent A v₀ i * A r * dualIdempotent A v₀ k = 0 ↔
      intersectionNumber A r i k = 0 := by
  rw [hcomm.1.dualIdempotent_mul_adj_mul_dualIdempotent_eq_zero_iff,
    hcomm.intersectionNumber_comm i r k]

end IsCommAssociationScheme

namespace IsSymmAssociationScheme

/-- Cyclic symmetry of vanishing intersection numbers in a symmetric association scheme:
$p_{ir}^k = 0 \iff p_{rk}^i = 0$. -/
lemma intersectionNumber_eq_zero_iff_cycle (hsym : IsSymmAssociationScheme i₀ A) (i r k : I) :
    intersectionNumber A i r k = 0 ↔ intersectionNumber A r k i = 0 := by
  have hrec := hsym.1.valency_mul_intersectionNumber_left i r k
  rw [hsym.1.transposeIndex_eq_self_of_isSymm (hsym.isSymm r),
    hsym.isCommAssociationScheme.intersectionNumber_comm k r i] at hrec
  have hki := (hsym.1.valency_pos k).ne'
  have hii := (hsym.1.valency_pos i).ne'
  constructor
  · intro h0
    rw [h0, mul_zero] at hrec
    exact (_root_.mul_eq_zero.mp hrec.symm).resolve_left hii
  · intro h0
    rw [h0, mul_zero] at hrec
    exact (_root_.mul_eq_zero.mp hrec).resolve_left hki

/-- In a symmetric association scheme, $E_i^*(v_0) A_r E_k^*(v_0) = 0 \iff p_{rk}^i = 0$. -/
theorem dualIdempotent_mul_adj_mul_dualIdempotent_eq_zero_iff
    (hsym : IsSymmAssociationScheme i₀ A) (v₀ : X) (i r k : I) :
    dualIdempotent A v₀ i * A r * dualIdempotent A v₀ k = 0 ↔
      intersectionNumber A r k i = 0 :=
  (hsym.1.dualIdempotent_mul_adj_mul_dualIdempotent_eq_zero_iff v₀ i r k).trans
    (hsym.intersectionNumber_eq_zero_iff_cycle i r k)

/-- **Dual Frobenius norm identity** in a symmetric association scheme:
$\sum_{x, y \in X} \|(E_j A_s^*(v_0) E_\ell)_{x, y}\|^2 = m_s \mathrm{Re}(q_{j\ell}^s)$. -/
theorem sum_norm_sq_idempotent_mul_dualAdj_mul_idempotent (hsym : IsSymmAssociationScheme i₀ A)
    [DecidableEq J] {j₀ : J} {E : J → Matrix X X ℂ}
    (hE : hsym.1.IsPrimitiveIdempotentBasis j₀ E) (v₀ : X) (j s l : J) :
    ∑ x : X, ∑ y : X, ‖(E j * dualAdj E v₀ s * E l) x y‖ ^ 2 =
      (AssociationScheme.multiplicity (E s) : ℝ) * (kreinParam E j l s).re := by
  let M : Matrix X X ℂ := E j * dualAdj E v₀ s * E l
  have hM_star : Mᴴ = E l * dualAdj E v₀ s * E j := by
    simp only [M, Matrix.conjTranspose_mul, (hE.isHermitian j).eq, (hE.isHermitian l).eq,
      (hsym.isHermitian_dualAdj hE v₀ s).eq, Matrix.mul_assoc]
  have htr_norm : ((∑ x : X, ∑ y : X, ‖M x y‖ ^ 2 : ℝ) : ℂ) = (Mᴴ * M).trace := by
    simp only [Complex.ofReal_sum]
    rw [Finset.sum_comm, Matrix.trace]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simpa [Matrix.conjTranspose_apply] using (Complex.conj_mul' (M x y)).symm
  have htr_red : (Mᴴ * M).trace =
      (E l * dualAdj E v₀ s * E j * dualAdj E v₀ s).trace := by
    calc (Mᴴ * M).trace
        = ((E l * dualAdj E v₀ s * E j) * (E j * dualAdj E v₀ s * E l)).trace := by
          rw [hM_star]
      _ = ((E l * dualAdj E v₀ s * E j * dualAdj E v₀ s) * E l).trace := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (E j), hE.mul_self j]
      _ = (E l * (E l * dualAdj E v₀ s * E j * dualAdj E v₀ s)).trace :=
          Matrix.trace_mul_comm _ _
      _ = (E l * dualAdj E v₀ s * E j * dualAdj E v₀ s).trace := by
          simp only [← Matrix.mul_assoc, hE.mul_self l]
  have hEl_symm : (E l).IsSymm := hsym.isSymm_of_mem_boseMesnerSubmodule (hE.mem_boseMesner l)
  have hEs_symm : (E s).IsSymm := hsym.isSymm_of_mem_boseMesnerSubmodule (hE.mem_boseMesner s)
  have hdiag0 : ∀ (N : Matrix X X ℂ) (a b : X), (N * dualAdj E v₀ s) a b =
      N a b * ((Fintype.card X : ℂ) * E s v₀ b) := fun N a b ↦ by
    rw [dualAdj_def, Matrix.mul_diagonal]
  have hdiag2 : ∀ y : X, (E l * dualAdj E v₀ s * E j * dualAdj E v₀ s) y y =
      ∑ x : X, E l y x * ((Fintype.card X : ℂ) * E s v₀ x) * E j x y *
        ((Fintype.card X : ℂ) * E s v₀ y) := fun y ↦ by
    rw [hdiag0 (E l * dualAdj E v₀ s * E j) y y, Matrix.mul_apply]
    simp_rw [hdiag0 (E l)]
    rw [Finset.sum_mul]
  have htr_eval : (E l * dualAdj E v₀ s * E j * dualAdj E v₀ s).trace =
      (Fintype.card X : ℂ) ^ 2 *
        ∑ x : X, ∑ y : X, E s v₀ x * (E j ⊙ E l) x y * E s y v₀ := by
    rw [Matrix.trace]
    simp_rw [Matrix.diag_apply, hdiag2]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hlyx : E l y x = E l x y := (hEl_symm.apply y x).symm
    have hsyv : E s v₀ y = E s y v₀ := hEs_symm.apply y v₀
    rw [Matrix.hadamard_apply, hlyx, hsyv]
    ring
  have hswap : ∀ y : X,
      (∑ x : X, E s v₀ x * (((Fintype.card X : ℂ)⁻¹) * ∑ u, kreinParam E j l u * E u x y) *
        E s y v₀) =
        ∑ u : J, ∑ x : X,
          E s v₀ x * (((Fintype.card X : ℂ)⁻¹) * (kreinParam E j l u * E u x y)) * E s y v₀ :=
    fun y ↦ by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_comm
  have hsum_krein :
      ∑ x : X, ∑ y : X, E s v₀ x * (E j ⊙ E l) x y * E s y v₀ =
        ((Fintype.card X : ℂ)⁻¹) * (kreinParam E j l s * E s v₀ v₀) := by
    simp only [hE.hadamard_eq_smul_sum_kreinParam j l, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul]
    rw [Finset.sum_comm]
    simp_rw [hswap]
    rw [Finset.sum_comm]
    have hmul3 : ∀ u : J, (E s * E u * E s) v₀ v₀ =
        ∑ y : X, ∑ x : X, E s v₀ x * E u x y * E s y v₀ := fun u ↦ by
      rw [Matrix.mul_apply]
      have h1 : ∀ y : X, (E s * E u) v₀ y * E s y v₀ =
          (∑ x : X, E s v₀ x * E u x y) * E s y v₀ := fun y ↦ by rw [Matrix.mul_apply]
      simp_rw [h1, Finset.sum_mul]
    have hterm : ∀ u : J,
        (∑ y : X, ∑ x : X,
          E s v₀ x * (((Fintype.card X : ℂ)⁻¹) * (kreinParam E j l u * E u x y)) * E s y v₀) =
          ((Fintype.card X : ℂ)⁻¹) * kreinParam E j l u * (E s * E u * E s) v₀ v₀ := fun u ↦ by
      rw [hmul3 u, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    simp_rw [hterm]
    rw [Finset.sum_eq_single s]
    · rw [hE.mul_self s, hE.mul_self s, mul_assoc]
    · intro u _ hus
      rw [hE.mul_eq_zero (Ne.symm hus), Matrix.zero_mul, Matrix.zero_apply, mul_zero]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  have hcard_ne : (Fintype.card X : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hsym.1.nonempty_vertex).ne'
  have hC : ((∑ x : X, ∑ y : X, ‖M x y‖ ^ 2 : ℝ) : ℂ) =
      (AssociationScheme.multiplicity (E s) : ℂ) * kreinParam E j l s := by
    rw [htr_norm, htr_red, htr_eval, hsum_krein, hE.apply_diag_eq s v₀]
    field_simp [hcard_ne]
  rw [hE.kreinParam_eq_ofReal_re j l s] at hC
  have hre := congr_arg Complex.re hC
  rw [Complex.ofReal_re, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
  exact hre

/-- **Dual triple-product vanishing theorem**: in a symmetric association scheme,
$E_j A_s^*(v_0) E_\ell = 0 \iff q_{j\ell}^s = 0$. -/
theorem idempotent_mul_dualAdj_mul_idempotent_eq_zero_iff (hsym : IsSymmAssociationScheme i₀ A)
    [DecidableEq J] {j₀ : J} {E : J → Matrix X X ℂ}
    (hE : hsym.1.IsPrimitiveIdempotentBasis j₀ E) (v₀ : X) (j s l : J) :
    E j * dualAdj E v₀ s * E l = 0 ↔ kreinParam E j l s = 0 := by
  have hm_ne : (AssociationScheme.multiplicity (E s) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (hE.multiplicity_pos s).ne'
  constructor
  · intro h0
    have hsum := hsym.sum_norm_sq_idempotent_mul_dualAdj_mul_idempotent hE v₀ j s l
    simp only [h0, Matrix.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero] at hsum
    have hre0 : (kreinParam E j l s).re = 0 :=
      (_root_.mul_eq_zero.mp hsum.symm).resolve_left hm_ne
    rw [hE.kreinParam_eq_ofReal_re j l s, hre0, Complex.ofReal_zero]
  · intro hq0
    have hsum := hsym.sum_norm_sq_idempotent_mul_dualAdj_mul_idempotent hE v₀ j s l
    rw [hq0, Complex.zero_re, mul_zero] at hsum
    ext x y
    have hx : ∑ y' : X, ‖(E j * dualAdj E v₀ s * E l) x y'‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x' _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hsum x (Finset.mem_univ x)
    have hxy : ‖(E j * dualAdj E v₀ s * E l) x y‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hx y (Finset.mem_univ y)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hxy)

/-- Reciprocity invariance of vanishing Krein parameters in a symmetric association scheme:
$q_{j\ell}^s = 0 \iff q_{js}^\ell = 0$. -/
lemma kreinParam_eq_zero_iff_swap_right (hsym : IsSymmAssociationScheme i₀ A) [DecidableEq J]
    {j₀ : J} {E : J → Matrix X X ℂ} (hE : hsym.1.IsPrimitiveIdempotentBasis j₀ E)
    (j l s : J) :
    kreinParam E j l s = 0 ↔ kreinParam E j s l = 0 := by
  have hrec := hE.multiplicity_mul_kreinParam_of_isSymm hsym j l s
  have hms : (AssociationScheme.multiplicity (E s) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (hE.multiplicity_pos s).ne'
  have hml : (AssociationScheme.multiplicity (E l) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (hE.multiplicity_pos l).ne'
  constructor
  · intro h0
    rw [h0, mul_zero] at hrec
    exact (_root_.mul_eq_zero.mp hrec.symm).resolve_left hml
  · intro h0
    rw [h0, mul_zero] at hrec
    exact (_root_.mul_eq_zero.mp hrec).resolve_left hms

/-- Cyclic symmetry of vanishing Krein parameters in a symmetric association scheme:
$q_{j\ell}^s = 0 \iff q_{\ell s}^j = 0$. -/
lemma kreinParam_eq_zero_iff_cycle (hsym : IsSymmAssociationScheme i₀ A) [DecidableEq J]
    {j₀ : J} {E : J → Matrix X X ℂ} (hE : hsym.1.IsPrimitiveIdempotentBasis j₀ E)
    (j l s : J) :
    kreinParam E j l s = 0 ↔ kreinParam E l s j = 0 := by
  rw [kreinParam_comm E j l s, hsym.kreinParam_eq_zero_iff_swap_right hE l j s]

/-- Dual triple-product vanishing in terms of $q_{js}^\ell$:
$E_j A_s^*(v_0) E_\ell = 0 \iff q_{js}^\ell = 0$. -/
theorem idempotent_mul_dualAdj_mul_idempotent_eq_zero_iff_swap
    (hsym : IsSymmAssociationScheme i₀ A) [DecidableEq J] {j₀ : J} {E : J → Matrix X X ℂ}
    (hE : hsym.1.IsPrimitiveIdempotentBasis j₀ E) (v₀ : X) (j s l : J) :
    E j * dualAdj E v₀ s * E l = 0 ↔ kreinParam E j s l = 0 :=
  (hsym.idempotent_mul_dualAdj_mul_idempotent_eq_zero_iff hE v₀ j s l).trans
    (hsym.kreinParam_eq_zero_iff_swap_right hE j l s)

/-- Dual triple-product vanishing in terms of $q_{\ell s}^j$:
$E_j A_s^*(v_0) E_\ell = 0 \iff q_{\ell s}^j = 0$. -/
theorem idempotent_mul_dualAdj_mul_idempotent_eq_zero_iff_cycle
    (hsym : IsSymmAssociationScheme i₀ A) [DecidableEq J] {j₀ : J} {E : J → Matrix X X ℂ}
    (hE : hsym.1.IsPrimitiveIdempotentBasis j₀ E) (v₀ : X) (j s l : J) :
    E j * dualAdj E v₀ s * E l = 0 ↔ kreinParam E l s j = 0 :=
  (hsym.idempotent_mul_dualAdj_mul_idempotent_eq_zero_iff hE v₀ j s l).trans
    (hsym.kreinParam_eq_zero_iff_cycle hE j l s)

end IsSymmAssociationScheme
end TripleProductVanishing

section ConcreteWitnesses
namespace AssociationScheme

/-- Dual adjacency multiplication on the $1$-class complete scheme:
$(A_1^*(v_0))^2 = (|X| - 1) I_X + (|X| - 2) A_1^*(v_0)$. -/
theorem dualAdj_mul_completeScheme (X : Type*) [Fintype X] [DecidableEq X] [Nontrivial X]
    (v₀ : X) :
    dualAdj (completeSchemeIdempotent X) v₀ 1 * dualAdj (completeSchemeIdempotent X) v₀ 1 =
      ((Fintype.card X : ℂ) - 1) • (1 : Matrix X X ℂ) +
        ((Fintype.card X : ℂ) - 2) • dualAdj (completeSchemeIdempotent X) v₀ 1 := by
  have hE := isPrimitiveIdempotentBasis_completeSchemeIdempotent X
  have hmul := hE.dualAdj_mul_eq_sum_kreinParam v₀ 1 1
  rw [Fin.sum_univ_two, hE.dualAdj_j₀_eq_one v₀] at hmul
  have hq0 : kreinParam (completeSchemeIdempotent X) 1 1 0 = (Fintype.card X : ℂ) - 1 := by
    have hnsd := (isNumericallySelfDual_completeScheme X) 0 1 1
    have hsym := isSymmAssociationScheme_completeSchemeAdj X
    have hv := hsym.1.valency_eq_intersectionNumber 1
    rw [hsym.1.transposeIndex_eq_self_of_isSymm (hsym.isSymm 1)] at hv
    have hk1 : (valency (completeSchemeAdj X) 1 : ℂ) = (Fintype.card X : ℂ) - 1 := by
      rw [← hE.firstEigenmatrix_j₀ 1, (firstEigenmatrix_completeScheme X).2.1]
    rw [← hnsd, ← hv, hk1]
  rw [hq0, kreinParam_completeScheme] at hmul
  exact hmul

/-- Primal and dual triple-product vanishing vs non-vanishing on `completeSchemeAdj X`
for any nontrivial finite set $X$. -/
theorem triple_completeScheme_witness (X : Type*) [Fintype X] [DecidableEq X] [Nontrivial X]
    (v₀ : X) :
    dualIdempotent (completeSchemeAdj X) v₀ 0 * completeSchemeAdj X 0 *
        dualIdempotent (completeSchemeAdj X) v₀ 1 = 0 ∧
    dualIdempotent (completeSchemeAdj X) v₀ 0 * completeSchemeAdj X 1 *
        dualIdempotent (completeSchemeAdj X) v₀ 1 ≠ 0 ∧
    completeSchemeIdempotent X 0 * dualAdj (completeSchemeIdempotent X) v₀ 1 *
        completeSchemeIdempotent X 0 = 0 := by
  have hsym := isSymmAssociationScheme_completeSchemeAdj X
  have hE := isPrimitiveIdempotentBasis_completeSchemeIdempotent X
  refine ⟨?_, ?_, ?_⟩
  · rw [hsym.1.dualIdempotent_mul_adj_mul_dualIdempotent_eq_zero_iff,
      hsym.1.intersectionNumber_i₀_left]
    simp
  · rw [ne_eq, hsym.1.dualIdempotent_mul_adj_mul_dualIdempotent_eq_zero_iff,
      hsym.1.intersectionNumber_i₀_left]
    simp
  · rw [hsym.idempotent_mul_dualAdj_mul_idempotent_eq_zero_iff hE, hE.kreinParam_j₀_left]
    simp

/-- Sharpness witness for `completeSchemeIdempotent` at $|X| = 2$ vs $|X| = 3$:
$E_1 A_1^*(0) E_1$ vanishes on `Fin 2` ($q_{1, 1}^1 = 0$) and is nonzero on `Fin 3`
($q_{1, 1}^1 = 1$). -/
theorem dual_triple_completeScheme_fin_two_and_three :
    completeSchemeIdempotent (Fin 2) 1 * dualAdj (completeSchemeIdempotent (Fin 2)) 0 1 *
        completeSchemeIdempotent (Fin 2) 1 = 0 ∧
    completeSchemeIdempotent (Fin 3) 1 * dualAdj (completeSchemeIdempotent (Fin 3)) 0 1 *
        completeSchemeIdempotent (Fin 3) 1 ≠ 0 := by
  have h2 := isSymmAssociationScheme_completeSchemeAdj (Fin 2)
  have hE2 := isPrimitiveIdempotentBasis_completeSchemeIdempotent (Fin 2)
  have h3 := isSymmAssociationScheme_completeSchemeAdj (Fin 3)
  have hE3 := isPrimitiveIdempotentBasis_completeSchemeIdempotent (Fin 3)
  refine ⟨?_, ?_⟩
  · rw [h2.idempotent_mul_dualAdj_mul_idempotent_eq_zero_iff hE2, kreinParam_completeScheme]
    norm_num
  · rw [ne_eq, h3.idempotent_mul_dualAdj_mul_idempotent_eq_zero_iff hE3,
      kreinParam_completeScheme]
    norm_num

/-- Dual Bose--Mesner multiplication on the $2$-class Hamming scheme $H(2, 2)$
(`cycleFourSchemeIdempotent`): $(A_1^*(v_0))^2 = 2 I + 2 A_2^*(v_0)$. -/
theorem dualAdj_mul_cycleFourScheme (v₀ : Bool × Bool) :
    dualAdj cycleFourSchemeIdempotent v₀ 1 * dualAdj cycleFourSchemeIdempotent v₀ 1 =
      (2 : ℂ) • (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) +
        (2 : ℂ) • dualAdj cycleFourSchemeIdempotent v₀ 2 := by
  have hA := isSymmAssociationScheme_cycleFourSchemeAdj.1
  have hE := isPrimitiveIdempotentBasis_cycleFourSchemeIdempotent
  have hmul := hE.dualAdj_mul_eq_sum_kreinParam v₀ 1 1
  rw [Fin.sum_univ_three, hE.dualAdj_j₀_eq_one v₀] at hmul
  have hiff : ∀ i x y, cycleFourSchemeAdj i x y = 1 ↔ cycleFourClass x y = i := fun i x y ↦ by
    rw [cycleFourSchemeAdj_def, relAdjMatrix_apply]
    by_cases h : cycleFourClass x y = i
    · simp [h]
    · simp [h]
  have hcard_eq : ∀ i j x y,
      (Finset.univ.filter fun z : Bool × Bool ↦
        cycleFourSchemeAdj i x z = 1 ∧ cycleFourSchemeAdj j z y = 1).card =
      (Finset.univ.filter fun z : Bool × Bool ↦
        cycleFourClass x z = i ∧ cycleFourClass z y = j).card := fun i j x y ↦ by
    congr 1; ext z; simp [hiff]
  have hp0 : intersectionNumber cycleFourSchemeAdj 1 1 0 = 2 := by
    have h00 : cycleFourSchemeAdj 0 (false, false) (false, false) = 1 :=
      (hiff 0 _ _).mpr (by decide)
    rw [← hA.card_filter_eq_intersectionNumber h00, hcard_eq]
    decide
  have hp1 : intersectionNumber cycleFourSchemeAdj 1 1 1 = 0 := by
    have h01 : cycleFourSchemeAdj 1 (false, false) (false, true) = 1 :=
      (hiff 1 _ _).mpr (by decide)
    rw [← hA.card_filter_eq_intersectionNumber h01, hcard_eq]
    decide
  have hp2 : intersectionNumber cycleFourSchemeAdj 1 1 2 = 2 := by
    have h02 : cycleFourSchemeAdj 2 (false, false) (true, true) = 1 :=
      (hiff 2 _ _).mpr (by decide)
    rw [← hA.card_filter_eq_intersectionNumber h02, hcard_eq]
    decide
  have hq0 : kreinParam cycleFourSchemeIdempotent 1 1 0 = 2 := by
    rw [← isNumericallySelfDual_cycleFourScheme 0 1 1, hp0]; norm_num
  have hq1 : kreinParam cycleFourSchemeIdempotent 1 1 1 = 0 := by
    rw [← isNumericallySelfDual_cycleFourScheme 1 1 1, hp1]; norm_num
  have hq2 : kreinParam cycleFourSchemeIdempotent 1 1 2 = 2 := by
    rw [← isNumericallySelfDual_cycleFourScheme 2 1 1, hp2]; norm_num
  rw [hq0, hq1, hq2, zero_smul, add_zero] at hmul
  exact hmul

/-- Concrete primal and dual triple-product vanishing and non-vanishing witnesses on the
$2$-class Hamming scheme $H(2, 2)$ (`cycleFourSchemeAdj`):
$E_0^* A_2 E_1^* = 0$, $E_0^* A_1 E_1^* \ne 0$, $E_1 A_1^* E_0 \ne 0$, and $E_0 A_1^* E_2 = 0$. -/
theorem triple_cycleFourScheme_witness (v₀ : Bool × Bool) :
    dualIdempotent cycleFourSchemeAdj v₀ 0 * cycleFourSchemeAdj 2 *
        dualIdempotent cycleFourSchemeAdj v₀ 1 = 0 ∧
    dualIdempotent cycleFourSchemeAdj v₀ 0 * cycleFourSchemeAdj 1 *
        dualIdempotent cycleFourSchemeAdj v₀ 1 ≠ 0 ∧
    cycleFourSchemeIdempotent 1 * dualAdj cycleFourSchemeIdempotent v₀ 1 *
        cycleFourSchemeIdempotent 0 ≠ 0 ∧
    cycleFourSchemeIdempotent 0 * dualAdj cycleFourSchemeIdempotent v₀ 1 *
        cycleFourSchemeIdempotent 2 = 0 := by
  have hsym := isSymmAssociationScheme_cycleFourSchemeAdj
  have hE := isPrimitiveIdempotentBasis_cycleFourSchemeIdempotent
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsym.1.dualIdempotent_mul_adj_mul_dualIdempotent_eq_zero_iff,
      hsym.1.intersectionNumber_i₀_left]
    simp
  · rw [ne_eq, hsym.1.dualIdempotent_mul_adj_mul_dualIdempotent_eq_zero_iff,
      hsym.1.intersectionNumber_i₀_left]
    simp
  · rw [ne_eq, hsym.idempotent_mul_dualAdj_mul_idempotent_eq_zero_iff hE,
      ← isNumericallySelfDual_cycleFourScheme 1 1 0, hsym.1.intersectionNumber_i₀_right]
    simp
  · rw [hsym.idempotent_mul_dualAdj_mul_idempotent_eq_zero_iff hE,
      ← isNumericallySelfDual_cycleFourScheme 1 0 2, hsym.1.intersectionNumber_i₀_left]
    simp

/-- Non-symmetric sharpness witness on `directedThreeCycleAdj`: $E_1^* A_1 E_2^* \ne 0$
($p_{1, 1}^2 = 1$) whereas the cyclic permutation $E_1^* A_2 E_1^* = 0$ ($p_{1, 2}^1 = 0$),
showing that `IsSymmAssociationScheme.intersectionNumber_eq_zero_iff_cycle` can fail in a
non-symmetric commutative scheme. -/
theorem triple_directedThreeCycle_asymmetry :
    dualIdempotent directedThreeCycleAdj (0 : ZMod 3) 1 * directedThreeCycleAdj 1 *
        dualIdempotent directedThreeCycleAdj 0 2 ≠ 0 ∧
    dualIdempotent directedThreeCycleAdj (0 : ZMod 3) 1 * directedThreeCycleAdj 2 *
        dualIdempotent directedThreeCycleAdj 0 1 = 0 := by
  have hA := isCommAssociationScheme_directedThreeCycleAdj.1
  have hiff : ∀ i x y, directedThreeCycleAdj i x y = 1 ↔ directedThreeCycleClass x y = i :=
    fun i x y ↦ by
      rw [directedThreeCycleAdj_def, relAdjMatrix_apply]
      by_cases h : directedThreeCycleClass x y = i
      · simp [h]
      · simp [h]
  have hcard_eq : ∀ i j x y,
      (Finset.univ.filter fun z : ZMod 3 ↦
        directedThreeCycleAdj i x z = 1 ∧ directedThreeCycleAdj j z y = 1).card =
      (Finset.univ.filter fun z : ZMod 3 ↦
        directedThreeCycleClass x z = i ∧ directedThreeCycleClass z y = j).card :=
      fun i j x y ↦ by
    congr 1; ext z; simp [hiff]
  refine ⟨?_, ?_⟩
  · rw [ne_eq, hA.dualIdempotent_mul_adj_mul_dualIdempotent_eq_zero_iff]
    have h2 : directedThreeCycleAdj 2 0 2 = 1 := (hiff 2 _ _).mpr (by decide)
    rw [← hA.card_filter_eq_intersectionNumber h2, hcard_eq]
    decide
  · rw [hA.dualIdempotent_mul_adj_mul_dualIdempotent_eq_zero_iff]
    have h1 : directedThreeCycleAdj 1 0 1 = 1 := (hiff 1 _ _).mpr (by decide)
    rw [← hA.card_filter_eq_intersectionNumber h1, hcard_eq]
    decide

end AssociationScheme
end ConcreteWitnesses
