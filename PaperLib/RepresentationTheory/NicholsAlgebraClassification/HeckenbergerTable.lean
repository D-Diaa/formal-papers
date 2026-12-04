module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.NicholsQuotient
public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.RackModule

import PaperLib.RepresentationTheory.NicholsAlgebraClassification.BraidedSpace.DiagonalBridge
import PaperLib.RepresentationTheory.NicholsAlgebraClassification.RankTwoBidegree
import PaperLib.RepresentationTheory.NicholsAlgebraClassification.RankTwoClassification
import PaperLib.RepresentationTheory.NicholsAlgebraClassification.RankTwoHilbert
import PaperLib.RepresentationTheory.NicholsAlgebraClassification.RankThreeTable
import PaperLib.RepresentationTheory.NicholsAlgebraClassification.SimpleSupport
import Mathlib.Tactic.ComputeDegree

/-!
# Heckenberger's Cube-Root Diagonal Classification and Heckenberger–Schneider Simplicity

Canonical megatheorem pillars, (under standard Lean axioms) diagonal/support foundations, standard
`@[megatheorem_corollary]` consequences, and (under standard Lean axioms) base-case and
hypothesis-sharpness witnesses
for Heckenberger's rank-$2$ and rank-$3$ cube-root diagonal Nichols algebra classification and the
Heckenberger–Schneider Weyl groupoid simplicity theorem.

## Main declarations

- **Generalized Dynkin connectivity & Heckenberger cube-root tables**: `DynkinAdj`,
  `IsConnectedDynkinDiagram`, `IsHeckenbergerRankTwoCubeRootRow`, `IsHeckenbergerRankTwoCubeRoot`,
  `HasPermutedCartanA3Chain`, `IsHeckenbergerRankThreeCubeRoot`, and `HasGeneratingSimplicityFor`.
- **Canonical megatheorems**:
  - `heckenberger_rankTwo_cubeRoot_table` (Heckenberger 2007/2009, Table 1),
  - `heckenberger_rankThree_cubeRoot_table` (Heckenberger 2007/2009, Table 2),
  - `heckenberger_schneider_simplicity` (Heckenberger–Schneider 2010, Cor. 8.3).
- **Standard `@[megatheorem_corollary]` consequences**: rank-$2$ cube-root exclusion, rank-$3$
  uniform off-diagonal disconnectedness deduction $\zeta_1 = \zeta_0^2$, $4$-generator diagonal
  elimination, and simplicity / induced-module realization of finite-dimensional nontrivial
  Yetter–Drinfeld modules over finite nonabelian simple groups.
- **Base cases (under standard Lean axioms) & sharpness witnesses**: unconditional rank-$2$ affine
  exclusion,
  disconnected rank-$2$ cube-root finite-dimensional Nichols algebra sharpness witness,
  subsingleton/reducible/abelian sharpness counterexamples for Heckenberger–Schneider simplicity,
  and positive/negative witnesses for every predicate.
-/

@[expose] public section

open scoped Matrix TensorProduct
open Polynomial

namespace NicholsAlgebra

/-! ### 1. standard Lean axioms Definitions: Generalized Dynkin Diagrams and Heckenberger
Cube-Root Tables -/

section HeckenbergerDiagonalDefs

/-- Generalized Dynkin diagram adjacency attached to a matrix $q$:
vertices $i, j$ are adjacent iff $i \neq j$ and $q_{i, j}\,q_{j, i} \neq 1$. -/
def DynkinAdj {K ι : Type*} [MulOneClass K] (q : Matrix ι ι K) (i j : ι) : Prop :=
  i ≠ j ∧ q i j * q j i ≠ 1

lemma dynkinAdj_def {K ι : Type*} [MulOneClass K] (q : Matrix ι ι K) (i j : ι) :
    DynkinAdj q i j = (i ≠ j ∧ q i j * q j i ≠ 1) := rfl

@[simp, grind =]
lemma dynkinAdj_iff {K ι : Type*} [MulOneClass K] (q : Matrix ι ι K) (i j : ι) :
    DynkinAdj q i j ↔ i ≠ j ∧ q i j * q j i ≠ 1 := Iff.rfl

/-- A braiding matrix $q$ has a connected generalized Dynkin diagram if every pair of vertices is
joined by a finite path in `DynkinAdj q`. -/
def IsConnectedDynkinDiagram {K ι : Type*} [MulOneClass K] (q : Matrix ι ι K) : Prop :=
  ∀ i j : ι, Relation.ReflTransGen (DynkinAdj q) i j

lemma isConnectedDynkinDiagram_def {K ι : Type*} [MulOneClass K] (q : Matrix ι ι K) :
    IsConnectedDynkinDiagram q = ∀ i j : ι, Relation.ReflTransGen (DynkinAdj q) i j := rfl

@[simp, grind =]
lemma isConnectedDynkinDiagram_iff {K ι : Type*} [MulOneClass K] (q : Matrix ι ι K) :
    IsConnectedDynkinDiagram q ↔ ∀ i j : ι, Relation.ReflTransGen (DynkinAdj q) i j := Iff.rfl

/-- Row condition for Heckenberger's rank-$2$ Table~$1$ at primitive cube-root diagonal: either
$q_{0, 0} = q_{1, 1}$ with $q_{0, 1}\,q_{1, 0} = q_{0, 0}^2$ (Cartan $A_2$) or
$(q_{0, 1}\,q_{1, 0})^2 = -q_{0, 0}$ (Row~$11$), or $q_{1, 1} = q_{0, 0}^2$ with
$q_{0, 1}\,q_{1, 0} \in \{q_{0, 0}, q_{0, 0}^2\}$ (Cartan $B_2$) or
$(q_{0, 1}\,q_{1, 0})^2 = -1$ (Rows~$9$–$10$). -/
def IsHeckenbergerRankTwoCubeRootRow {K : Type*} [CommRing K]
    (q : Matrix (Fin 2) (Fin 2) K) : Prop :=
  (q 0 0 = q 1 1 ∧ (q 0 1 * q 1 0 = q 0 0 ^ 2 ∨ (q 0 1 * q 1 0) ^ 2 = -q 0 0)) ∨
    (q 1 1 = q 0 0 ^ 2 ∧
      (q 0 1 * q 1 0 = q 0 0 ∨ q 0 1 * q 1 0 = q 0 0 ^ 2 ∨ (q 0 1 * q 1 0) ^ 2 = -1))

lemma isHeckenbergerRankTwoCubeRootRow_def {K : Type*} [CommRing K]
    (q : Matrix (Fin 2) (Fin 2) K) :
    IsHeckenbergerRankTwoCubeRootRow q =
      ((q 0 0 = q 1 1 ∧ (q 0 1 * q 1 0 = q 0 0 ^ 2 ∨ (q 0 1 * q 1 0) ^ 2 = -q 0 0)) ∨
        (q 1 1 = q 0 0 ^ 2 ∧
          (q 0 1 * q 1 0 = q 0 0 ∨ q 0 1 * q 1 0 = q 0 0 ^ 2 ∨ (q 0 1 * q 1 0) ^ 2 = -1))) := rfl

@[grind =]
lemma isHeckenbergerRankTwoCubeRootRow_iff {K : Type*} [CommRing K]
    (q : Matrix (Fin 2) (Fin 2) K) :
    IsHeckenbergerRankTwoCubeRootRow q ↔
      (q 0 0 = q 1 1 ∧ (q 0 1 * q 1 0 = q 0 0 ^ 2 ∨ (q 0 1 * q 1 0) ^ 2 = -q 0 0)) ∨
        (q 1 1 = q 0 0 ^ 2 ∧
          (q 0 1 * q 1 0 = q 0 0 ∨ q 0 1 * q 1 0 = q 0 0 ^ 2 ∨ (q 0 1 * q 1 0) ^ 2 = -1)) := Iff.rfl

/-- Predicate asserting that $q : \mathrm{Matrix}\,(\mathrm{Fin}\,2)\,(\mathrm{Fin}\,2)\,K$ occurs
in Heckenberger's rank-$2$ Table~$1$ at primitive cube-root diagonal. -/
def IsHeckenbergerRankTwoCubeRoot {K : Type*} [CommRing K]
    (q : Matrix (Fin 2) (Fin 2) K) : Prop :=
  q 0 0 ^ 3 = 1 ∧ q 0 0 ≠ 1 ∧ q 1 1 ^ 3 = 1 ∧ q 1 1 ≠ 1 ∧ q 0 1 * q 1 0 ≠ 1 ∧
    IsHeckenbergerRankTwoCubeRootRow q

lemma isHeckenbergerRankTwoCubeRoot_def {K : Type*} [CommRing K]
    (q : Matrix (Fin 2) (Fin 2) K) :
    IsHeckenbergerRankTwoCubeRoot q =
      (q 0 0 ^ 3 = 1 ∧ q 0 0 ≠ 1 ∧ q 1 1 ^ 3 = 1 ∧ q 1 1 ≠ 1 ∧ q 0 1 * q 1 0 ≠ 1 ∧
        IsHeckenbergerRankTwoCubeRootRow q) := rfl

@[simp, grind =]
lemma isHeckenbergerRankTwoCubeRoot_iff {K : Type*} [CommRing K]
    (q : Matrix (Fin 2) (Fin 2) K) :
    IsHeckenbergerRankTwoCubeRoot q ↔
      q 0 0 ^ 3 = 1 ∧ q 0 0 ≠ 1 ∧ q 1 1 ^ 3 = 1 ∧ q 1 1 ≠ 1 ∧ q 0 1 * q 1 0 ≠ 1 ∧
        IsHeckenbergerRankTwoCubeRootRow q := Iff.rfl

/-- Permuted Cartan-$A_3$ chain condition for Heckenberger's rank-$3$ Table~$2$ at uniform
primitive cube-root diagonal $\zeta$. -/
def HasPermutedCartanA3Chain {K : Type*} [CommMonoid K] (q : Matrix (Fin 3) (Fin 3) K)
    (ζ : K) : Prop :=
  ∃ σ : Equiv.Perm (Fin 3),
    q (σ 0) (σ 1) * q (σ 1) (σ 0) = ζ ^ 2 ∧
      q (σ 1) (σ 2) * q (σ 2) (σ 1) = ζ ^ 2 ∧
      q (σ 0) (σ 2) * q (σ 2) (σ 0) = 1

lemma hasPermutedCartanA3Chain_def {K : Type*} [CommMonoid K] (q : Matrix (Fin 3) (Fin 3) K)
    (ζ : K) :
    HasPermutedCartanA3Chain q ζ =
      ∃ σ : Equiv.Perm (Fin 3),
        q (σ 0) (σ 1) * q (σ 1) (σ 0) = ζ ^ 2 ∧
          q (σ 1) (σ 2) * q (σ 2) (σ 1) = ζ ^ 2 ∧
          q (σ 0) (σ 2) * q (σ 2) (σ 0) = 1 := rfl

@[grind =]
lemma hasPermutedCartanA3Chain_iff {K : Type*} [CommMonoid K] (q : Matrix (Fin 3) (Fin 3) K)
    (ζ : K) :
    HasPermutedCartanA3Chain q ζ ↔
      ∃ σ : Equiv.Perm (Fin 3),
        q (σ 0) (σ 1) * q (σ 1) (σ 0) = ζ ^ 2 ∧
          q (σ 1) (σ 2) * q (σ 2) (σ 1) = ζ ^ 2 ∧
          q (σ 0) (σ 2) * q (σ 2) (σ 0) = 1 := Iff.rfl

/-- Predicate asserting that $q : \mathrm{Matrix}\,(\mathrm{Fin}\,3)\,(\mathrm{Fin}\,3)\,K$ occurs
in Heckenberger's rank-$3$ Table~$2$ at uniform primitive cube-root diagonal. -/
def IsHeckenbergerRankThreeCubeRoot {K : Type*} [CommMonoid K]
    (q : Matrix (Fin 3) (Fin 3) K) : Prop :=
  IsConnectedDynkinDiagram q ∧
    ∃ ζ : K, ζ ^ 3 = 1 ∧ ζ ≠ 1 ∧ (∀ i : Fin 3, q i i = ζ) ∧ HasPermutedCartanA3Chain q ζ

lemma isHeckenbergerRankThreeCubeRoot_def {K : Type*} [CommMonoid K]
    (q : Matrix (Fin 3) (Fin 3) K) :
    IsHeckenbergerRankThreeCubeRoot q =
      (IsConnectedDynkinDiagram q ∧
        ∃ ζ : K, ζ ^ 3 = 1 ∧ ζ ≠ 1 ∧ (∀ i : Fin 3, q i i = ζ) ∧ HasPermutedCartanA3Chain q ζ) :=
  rfl

@[simp, grind =]
lemma isHeckenbergerRankThreeCubeRoot_iff {K : Type*} [CommMonoid K]
    (q : Matrix (Fin 3) (Fin 3) K) :
    IsHeckenbergerRankThreeCubeRoot q ↔
      IsConnectedDynkinDiagram q ∧
        ∃ ζ : K, ζ ^ 3 = 1 ∧ ζ ≠ 1 ∧ (∀ i : Fin 3, q i i = ζ) ∧ HasPermutedCartanA3Chain q ζ :=
  Iff.rfl

/-- Group-level Heckenberger–Schneider generating-support simplicity property over a field $K$:
every finite-dimensional nontrivial Yetter–Drinfeld module $V \in {}^{K[G]}_{K[G]}\mathcal{YD}$
whose support generates $G$ and whose Nichols algebra $\mathfrak{B}(V)$ is finite-dimensional is
simple. -/
def HasGeneratingSimplicityFor.{u, v, w} (K : Type u) (G : Type v) [Field K] [Group G] : Prop :=
  ∀ (V : Type w) [AddCommGroup V] [Module K V] [Module.Finite K V] [Nontrivial V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V]
    [TauCeti.Comodule K (MonoidAlgebra K G) V] [YetterDrinfeldModule K G V],
    HasGeneratingYDSupport K G V →
    Module.Finite K (YDNicholsAlgebra K G V) →
    IsSimpleYDModule K G V

lemma hasGeneratingSimplicityFor_def.{u, v, w} (K : Type u) (G : Type v) [Field K] [Group G] :
    HasGeneratingSimplicityFor.{u, v, w} K G =
      ∀ (V : Type w) [AddCommGroup V] [Module K V] [Module.Finite K V] [Nontrivial V]
        [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V]
        [TauCeti.Comodule K (MonoidAlgebra K G) V] [YetterDrinfeldModule K G V],
        HasGeneratingYDSupport K G V →
        Module.Finite K (YDNicholsAlgebra K G V) →
        IsSimpleYDModule K G V := rfl

@[simp, grind =]
lemma hasGeneratingSimplicityFor_iff.{u, v, w} (K : Type u) (G : Type v) [Field K] [Group G] :
    HasGeneratingSimplicityFor.{u, v, w} K G ↔
      ∀ (V : Type w) [AddCommGroup V] [Module K V] [Module.Finite K V] [Nontrivial V]
        [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V]
        [TauCeti.Comodule K (MonoidAlgebra K G) V] [YetterDrinfeldModule K G V],
        HasGeneratingYDSupport K G V →
        Module.Finite K (YDNicholsAlgebra K G V) →
        IsSimpleYDModule K G V := Iff.rfl

end HeckenbergerDiagonalDefs

/-! ### 2. standard Lean axioms Connectivity, Unconditional Exclusions, and Base-Case/Sharpness
Witnesses -/

section StandardAxiomsTheoryAndWitnesses

universe u v

/-- Two-vertex generalized Dynkin connectivity criterion: a $2 \times 2$ matrix $q$ has connected
generalized Dynkin diagram iff $q_{0, 1}\,q_{1, 0} \neq 1$. -/
theorem isConnectedDynkinDiagram_fin_two_iff {K : Type*} [CommMonoid K]
    (q : Matrix (Fin 2) (Fin 2) K) :
    IsConnectedDynkinDiagram q ↔ q 0 1 * q 1 0 ≠ 1 := by
  constructor
  · intro hconn h1
    have hinv : ∀ i j : Fin 2, Relation.ReflTransGen (DynkinAdj q) i j → i = 0 → i = j := by
      intro i j hrel
      induction hrel with
      | refl => intro _; rfl
      | @tail b c _ hbc ih =>
        intro hi0; have hb0 : b = 0 := (ih hi0).symm.trans hi0; subst hb0
        fin_cases c
        · exact absurd rfl hbc.1
        · exact absurd h1 hbc.2
    exact Fin.zero_ne_one (hinv 0 1 (hconn 0 1) rfl)
  · intro hne i j
    fin_cases i <;> fin_cases j
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨Fin.zero_ne_one, hne⟩
    · exact Relation.ReflTransGen.single ⟨Fin.zero_ne_one.symm, by rwa [mul_comm]⟩
    · exact Relation.ReflTransGen.refl

private lemma sq_ne_one_of_cube_eq_one {K : Type*} [Field K] {ζ : K}
    (hζ : ζ ^ 3 = 1) (hζ_ne : ζ ≠ 1) : ζ ^ 2 ≠ 1 := fun hsq ↦ hζ_ne <| by
  have h0 : ζ ≠ 0 := fun hz ↦ by rw [hz] at hζ; norm_num at hζ
  calc ζ = ζ ^ 3 * (ζ ^ 2)⁻¹ := by field_simp [h0]
    _ = 1 := by rw [hζ, hsq, inv_one, mul_one]

/-- Rank-$2$ Table~$1$ exclusion: if $q_{0, 0} = q_{1, 1} = q_{0, 1}\,q_{1, 0} = \zeta_0$ where
$\zeta_0$ is a primitive third root of unity in a char-`0` domain, then $q$ fails
`IsHeckenbergerRankTwoCubeRoot`. -/
theorem not_isHeckenbergerRankTwoCubeRoot_of_same_diag_prod_eq_diag {K : Type*} [CommRing K]
    [IsDomain K] [CharZero K] {q : Matrix (Fin 2) (Fin 2) K} {ζ₀ : K}
    (hζ₀ : ζ₀ ^ 3 = 1) (hζ₀_ne : ζ₀ ≠ 1)
    (hq00 : q 0 0 = ζ₀) (hq11 : q 1 1 = ζ₀) (hprod : q 0 1 * q 1 0 = ζ₀) :
    ¬ IsHeckenbergerRankTwoCubeRoot q := by
  rw [isHeckenbergerRankTwoCubeRoot_iff, isHeckenbergerRankTwoCubeRootRow_iff]
  rintro ⟨_, _, _, _, _, hrow⟩
  have hζ₀_zero : ζ₀ ≠ 0 := fun h0 ↦ by rw [h0] at hζ₀; norm_num at hζ₀
  have hsq_ne : ζ₀ ^ 2 ≠ ζ₀ := fun hsq ↦
    hζ₀_ne (mul_left_cancel₀ hζ₀_zero (by linear_combination hsq))
  rcases hrow with ⟨_, h1 | h11⟩ | ⟨h2, _⟩
  · rw [hprod, hq00] at h1; exact hsq_ne h1.symm
  · rw [hprod, hq00] at h11
    have hneg : ζ₀ = -1 := mul_left_cancel₀ hζ₀_zero (by linear_combination h11)
    rw [hneg] at hζ₀; exact (two_ne_zero : (2 : K) ≠ 0) (by linear_combination -hζ₀)
  · rw [hq11, hq00] at h2; exact hsq_ne h2.symm

/-- Base case (under standard Lean axioms): over a char-`0` field, if $v_0, v_1 \in V$ are linearly
independent with
diagonal braiding $q_{0, 0} = q_{1, 1} = q_{0, 1}\,q_{1, 0} = \zeta_0$ ($\zeta_0^3 = 1$,
$\zeta_0 \neq 1$), then `BraidedNicholsAlgebra K V` is infinite-dimensional. -/
theorem not_finite_of_rankTwo_same_cubeRoot_prod_eq_diag {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [BraidedVectorSpace K V] {v₀ v₁ : V}
    (hli : LinearIndependent K ![v₀, v₁]) {q₀₁ q₁₀ ζ₀ : K}
    (hζ₀ : ζ₀ ^ 3 = 1) (hζ₀_ne : ζ₀ ≠ 1) (hprod : q₀₁ * q₁₀ = ζ₀)
    (hc00 : BraidedVectorSpace.braid (v₀ ⊗ₜ[K] v₀) = ζ₀ • (v₀ ⊗ₜ[K] v₀))
    (hc11 : BraidedVectorSpace.braid (v₁ ⊗ₜ[K] v₁) = ζ₀ • (v₁ ⊗ₜ[K] v₁))
    (hc01 : BraidedVectorSpace.braid (v₀ ⊗ₜ[K] v₁) = q₀₁ • (v₁ ⊗ₜ[K] v₀))
    (hc10 : BraidedVectorSpace.braid (v₁ ⊗ₜ[K] v₀) = q₁₀ • (v₀ ⊗ₜ[K] v₁)) :
    ¬ Module.Finite K (BraidedNicholsAlgebra K V) :=
  not_finite_braidedNicholsAlgebra_of_cartanA11_ne_sq_one hli (sq_ne_one_of_cube_eq_one hζ₀ hζ₀_ne)
    (by rw [hprod]; linear_combination hζ₀) hc00 hc11 hc01 hc10

/-- Rank-$3$ Table~$2$ exclusion for constant off-diagonal symmetrized scalars: if all off-diagonal
products $q_{i, j}\,q_{j, i}$ ($i \neq j$) equal a common scalar $\alpha$, then $q$ fails
`IsHeckenbergerRankThreeCubeRoot`. -/
theorem not_isHeckenbergerRankThreeCubeRoot_of_const_offDiag {K : Type*} [CommMonoid K]
    {q : Matrix (Fin 3) (Fin 3) K} {α : K}
    (hoff : ∀ i j : Fin 3, i ≠ j → q i j * q j i = α) :
    ¬ IsHeckenbergerRankThreeCubeRoot q := by
  rw [isHeckenbergerRankThreeCubeRoot_iff]
  rintro ⟨hconn, ζ, _, _, _, σ, _, _, h02⟩
  have hα1 : α = 1 := (hoff (σ 0) (σ 2) (σ.injective.ne (by decide))).symm.trans h02
  have hinv : ∀ i j : Fin 3, Relation.ReflTransGen (DynkinAdj q) i j → i = 0 → i = j := by
    intro i j hrel
    induction hrel with
    | refl => intro _; rfl
    | @tail b c _ hbc _ => exact absurd ((hoff b c hbc.1).trans hα1) hbc.2
  exact (by decide : (0 : Fin 3) ≠ 1) (hinv 0 1 (hconn 0 1) rfl)

/-- Any braiding scalar $q_{i, j}$ on linearly independent vectors $w : \mathrm{Fin}\,n \to V$ in a
braided vector space over a field $K$ is nonzero. -/
theorem braidScalar_ne_zero_of_linearIndependent {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [BraidedVectorSpace K V] {n : ℕ} {w : Fin n → V}
    (hli : LinearIndependent K w) {q : Matrix (Fin n) (Fin n) K} (i j : Fin n)
    (hc : BraidedVectorSpace.braid (w i ⊗ₜ[K] w j) = q i j • (w j ⊗ₜ[K] w i)) :
    q i j ≠ 0 := by
  intro h0; rw [h0, zero_smul] at hc
  have htmul : w i ⊗ₜ[K] w j = 0 :=
    (BraidedVectorSpace.braid (K := K) (V := V)).injective (hc.trans (map_zero _).symm)
  let S := Submodule.span K (Set.range w)
  let b : Module.Basis (Fin n) K S := Module.Basis.span hli
  obtain ⟨r, hr⟩ := S.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr S.subtype_injective)
  let φ : Fin n → Module.Dual K V := fun k ↦ (b.coord k).comp r
  have hφ : ∀ k, φ k (w k) = 1 := fun k ↦ by
    have hbk : (b k : V) = w k := congrArg Subtype.val (Module.Basis.span_apply hli k)
    have hrw : r (w k) = b k := by
      have h1 := LinearMap.congr_fun hr (b k)
      simpa only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.coe_subtype, hbk] using h1
    simp [φ, hrw]
  have hev := congrArg ((TensorProduct.lid K K).toLinearMap ∘ₗ TensorProduct.map (φ i) (φ j)) htmul
  simp [hφ i, hφ j] at hev

/-- Sharpness (under standard Lean axioms) witness for `IsConnectedDynkinDiagram` in
`heckenberger_rankTwo_cubeRoot_table`: for any third root of unity $\zeta \neq 1$ over any field
$K$, the disconnected diagonal braiding $q = \mathrm{diag}(\zeta, \zeta)$ (with
$q_{0, 1} = q_{1, 0} = 1$) has a finite-dimensional Nichols algebra yet fails
`IsHeckenbergerRankTwoCubeRoot`. -/
theorem exists_disconnected_rankTwo_cubeRoot_finite_nichols {K : Type u} [Field K]
    {ζ : K} (hζ : ζ ^ 3 = 1) (hζ_ne : ζ ≠ 1) :
    let q : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j ↦ if i = j then ζ else 1
    (∀ i, q i i = ζ) ∧ ¬ IsConnectedDynkinDiagram q ∧ ¬ IsHeckenbergerRankTwoCubeRoot q ∧
      Module.Finite K (NicholsAlgebra q) := by
  classical
  let q : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j ↦ if i = j then ζ else 1
  refine ⟨fun i ↦ by simp, fun hconn ↦ (isConnectedDynkinDiagram_fin_two_iff q).mp hconn
    (by simp [q]), fun h ↦ h.2.2.2.2.1 (by simp), ?_⟩
  have hcub : ∀ i : Fin 2, NicholsAlgebra.ι q i ^ 3 = 0 := fun i ↦ by
    rw [NicholsAlgebra.ι_pow_eq_zero_iff]
    have hqii : q i i = ζ := by simp [q]
    have h3 : QAnalogue.qInt (q i i) 3 = 0 := by
      rw [hqii, QAnalogue.qInt_succ, QAnalogue.qInt_succ, QAnalogue.qInt_succ, QAnalogue.qInt_zero]
      have hfac : (ζ - 1) * (0 + ζ ^ 0 + ζ ^ 1 + ζ ^ 2) = 0 := by linear_combination hζ
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hζ_ne)
    simp [QAnalogue.qFactorial_succ, h3]
  have hcomm : NicholsAlgebra.ι q 1 * NicholsAlgebra.ι q 0 =
      NicholsAlgebra.ι q 0 * NicholsAlgebra.ι q 1 := by
    have h := (mul_ι_eq_smul_comm_iff_not_adj q (show (1 : Fin 2) ≠ 0 by decide)).mpr
      (by simp [q, mutualBraiding_def])
    simpa [q] using h
  let G : Set (NicholsAlgebra q) :=
    Set.range fun p : Fin 3 × Fin 3 ↦ NicholsAlgebra.ι q 0 ^ p.1.1 * NicholsAlgebra.ι q 1 ^ p.2.1
  let S : Submodule K (NicholsAlgebra q) := Submodule.span K G
  have hmem : ∀ a b : ℕ, NicholsAlgebra.ι q 0 ^ a * NicholsAlgebra.ι q 1 ^ b ∈ S := fun a b ↦ by
    by_cases ha : a < 3
    · by_cases hb : b < 3
      · exact Submodule.subset_span ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
      · obtain ⟨k, rfl⟩ : ∃ k, b = 3 + k := ⟨b - 3, by omega⟩
        rw [pow_add, hcub 1, zero_mul, mul_zero]; exact S.zero_mem
    · obtain ⟨k, rfl⟩ : ∃ k, a = 3 + k := ⟨a - 3, by omega⟩
      rw [pow_add, hcub 0, zero_mul, zero_mul]; exact S.zero_mem
  have hmul : ∀ (i : Fin 2) (y : NicholsAlgebra q), y ∈ S → NicholsAlgebra.ι q i * y ∈ S := by
    intro i y hy
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [mul_add]; exact S.add_mem ha hb)
      (fun r _ _ ha ↦ by rw [Algebra.mul_smul_comm]; exact S.smul_mem r ha) hy
    rintro _ ⟨⟨a, b⟩, rfl⟩
    fin_cases i
    · change NicholsAlgebra.ι q 0 * (NicholsAlgebra.ι q 0 ^ a.1 * NicholsAlgebra.ι q 1 ^ b.1) ∈ S
      rw [← mul_assoc, ← pow_succ']; exact hmem (a.1 + 1) b.1
    · change NicholsAlgebra.ι q 1 * (NicholsAlgebra.ι q 0 ^ a.1 * NicholsAlgebra.ι q 1 ^ b.1) ∈ S
      have hcomm_pow : ∀ k : ℕ, NicholsAlgebra.ι q 1 * NicholsAlgebra.ι q 0 ^ k =
          NicholsAlgebra.ι q 0 ^ k * NicholsAlgebra.ι q 1 := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ', ← mul_assoc, hcomm, mul_assoc, ih, ← mul_assoc]
      rw [← mul_assoc, hcomm_pow, mul_assoc, ← pow_succ']; exact hmem a.1 (b.1 + 1)
  have htop : S = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    obtain ⟨w, rfl⟩ := NicholsAlgebra.mk_surjective q x
    have hact : ∀ (a : FreeAlgebra K (Fin 2)) (y : NicholsAlgebra q),
        y ∈ S → NicholsAlgebra.mk q a * y ∈ S := fun a ↦ by
      induction a using FreeAlgebra.induction with
      | grade0 r =>
        intro y hy; rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        exact S.smul_mem r hy
      | grade1 i => exact hmul i
      | mul _ _ ih₁ ih₂ => intro y hy; rw [map_mul, mul_assoc]; exact ih₁ _ (ih₂ y hy)
      | add _ _ ih₁ ih₂ => intro y hy; rw [map_add, add_mul]; exact S.add_mem (ih₁ y hy) (ih₂ y hy)
    simpa using hact w 1 (by simpa using hmem 0 0)
  have _ : Module.Finite K S := Module.Finite.span_of_finite K (Set.finite_range _)
  exact Module.Finite.equiv (LinearEquiv.ofTop S htop)

/-- Positive witness for `DynkinAdj` on distinct vertices `0 ≠ 1`. -/
theorem dynkinAdj_witness (K : Type u) [Field K] [CharZero K] :
    DynkinAdj (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (2 : K) else 1) 0 1 := by
  rw [dynkinAdj_iff]; exact ⟨Fin.zero_ne_one, by simp⟩

/-- Negative witness for `DynkinAdj`: the constant `1` matrix has no Dynkin edges. -/
theorem not_dynkinAdj_const_one (K : Type u) [CommMonoid K] :
    ¬ DynkinAdj (Matrix.of fun _ _ : Fin 2 ↦ (1 : K)) 0 1 := by
  rw [dynkinAdj_iff]; simp

/-- Positive witness for `IsConnectedDynkinDiagram`. -/
theorem isConnectedDynkinDiagram_witness (K : Type u) [Field K] [CharZero K] :
    IsConnectedDynkinDiagram
      (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (2 : K) else 1) := by
  rw [isConnectedDynkinDiagram_fin_two_iff]; simp

/-- Negative witness for `IsConnectedDynkinDiagram`: the constant `1` matrix is disconnected. -/
theorem not_isConnectedDynkinDiagram_const_one (K : Type u) [CommMonoid K] :
    ¬ IsConnectedDynkinDiagram (Matrix.of fun _ _ : Fin 2 ↦ (1 : K)) := by
  rw [isConnectedDynkinDiagram_fin_two_iff]; simp

/-- Every algebraically closed field of characteristic zero contains a primitive third root of
unity. -/
theorem exists_cubeRoot_ne_one (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] :
    ∃ ζ : K, ζ ^ 3 = 1 ∧ ζ ≠ 1 := by
  have hdeg2 : (X ^ 2 + X + 1 : K[X]).degree = 2 := by compute_degree!
  obtain ⟨ζ, hroot⟩ := IsAlgClosed.exists_root (X ^ 2 + X + 1 : K[X]) (by rw [hdeg2]; decide)
  have hcyclo : ζ ^ 2 + ζ + 1 = 0 := by simpa using hroot
  refine ⟨ζ, by linear_combination (ζ - 1) * hcyclo, fun h1 ↦ ?_⟩
  rw [h1] at hcyclo; norm_num at hcyclo

/-- Positive witness for `IsHeckenbergerRankTwoCubeRootRow`. -/
theorem isHeckenbergerRankTwoCubeRootRow_const_one (K : Type u) [CommRing K] :
    IsHeckenbergerRankTwoCubeRootRow (Matrix.of fun _ _ : Fin 2 ↦ (1 : K)) :=
  Or.inl ⟨rfl, Or.inl (by simp)⟩

/-- Negative witness for `IsHeckenbergerRankTwoCubeRootRow`. -/
theorem not_isHeckenbergerRankTwoCubeRootRow_two_one (K : Type u) [Field K] [CharZero K] :
    ¬ IsHeckenbergerRankTwoCubeRootRow
      (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (2 : K) else 1) := by
  rw [isHeckenbergerRankTwoCubeRootRow_iff]
  rintro (⟨h01, _⟩ | ⟨h12, _⟩)
  · norm_num at h01
  · norm_num at h12

/-- Positive witness for `IsHeckenbergerRankTwoCubeRoot`: Cartan $A_2$ at a primitive cube root. -/
theorem isHeckenbergerRankTwoCubeRoot_cartanA2 {K : Type u} [Field K] {ζ : K}
    (hζ : ζ ^ 3 = 1) (hζ_ne : ζ ≠ 1) :
    IsHeckenbergerRankTwoCubeRoot
      (Matrix.of fun i j : Fin 2 ↦ if i = j then ζ else if i = 0 ∧ j = 1 then ζ ^ 2 else 1) := by
  rw [isHeckenbergerRankTwoCubeRoot_iff, isHeckenbergerRankTwoCubeRootRow_iff]
  refine ⟨by simpa using hζ, by simpa using hζ_ne, by simpa using hζ, by simpa using hζ_ne,
    by simpa using sq_ne_one_of_cube_eq_one hζ hζ_ne, Or.inl ⟨by simp, Or.inl (by simp)⟩⟩

/-- Inhabited positive witness for `IsHeckenbergerRankTwoCubeRoot` over algebraically closed
characteristic-zero fields. -/
theorem exists_isHeckenbergerRankTwoCubeRoot (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] :
    ∃ q : Matrix (Fin 2) (Fin 2) K, IsHeckenbergerRankTwoCubeRoot q := by
  obtain ⟨ζ, hζ, hζ_ne⟩ := exists_cubeRoot_ne_one K
  exact ⟨_, isHeckenbergerRankTwoCubeRoot_cartanA2 hζ hζ_ne⟩

/-- Negative witness for `IsHeckenbergerRankTwoCubeRoot`. -/
theorem not_isHeckenbergerRankTwoCubeRoot_const_one (K : Type u) [CommRing K] :
    ¬ IsHeckenbergerRankTwoCubeRoot (Matrix.of fun _ _ : Fin 2 ↦ (1 : K)) :=
  fun ⟨_, hne, _⟩ ↦ hne rfl

/-- Positive witness for `HasPermutedCartanA3Chain`. -/
theorem hasPermutedCartanA3Chain_const_one (K : Type u) [CommMonoid K] :
    HasPermutedCartanA3Chain (Matrix.of fun _ _ : Fin 3 ↦ (1 : K)) 1 :=
  ⟨Equiv.refl (Fin 3), by simp, by simp, by simp⟩

/-- Negative witness for `HasPermutedCartanA3Chain`. -/
theorem not_hasPermutedCartanA3Chain_const_two (K : Type u) [Field K] [CharZero K] :
    ¬ HasPermutedCartanA3Chain (Matrix.of fun _ _ : Fin 3 ↦ (2 : K)) 2 := by
  rintro ⟨_, _, _, h02⟩; norm_num at h02

/-- Positive witness for `IsHeckenbergerRankThreeCubeRoot`: Cartan $A_3$ at a primitive cube root.
-/
theorem isHeckenbergerRankThreeCubeRoot_cartanA3 {K : Type u} [Field K] {ζ : K}
    (hζ : ζ ^ 3 = 1) (hζ_ne : ζ ≠ 1) :
    IsHeckenbergerRankThreeCubeRoot
      (Matrix.of fun i j : Fin 3 ↦
        if i = j then ζ else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then ζ ^ 2 else 1) := by
  let q : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i j ↦
    if i = j then ζ else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then ζ ^ 2 else 1
  have hζ_sq_ne : ζ ^ 2 ≠ 1 := sq_ne_one_of_cube_eq_one hζ hζ_ne
  have hadj01 : DynkinAdj q 0 1 := ⟨by decide, by simpa [q] using hζ_sq_ne⟩
  have hadj10 : DynkinAdj q 1 0 := ⟨by decide, by simpa [q] using hζ_sq_ne⟩
  have hadj12 : DynkinAdj q 1 2 := ⟨by decide, by simpa [q] using hζ_sq_ne⟩
  have hadj21 : DynkinAdj q 2 1 := ⟨by decide, by simpa [q] using hζ_sq_ne⟩
  rw [isHeckenbergerRankThreeCubeRoot_iff]
  refine ⟨fun i j ↦ ?_, ζ, hζ, hζ_ne, fun i ↦ by simp,
    ⟨Equiv.refl (Fin 3), by simp, by simp, by simp⟩⟩
  fin_cases i <;> fin_cases j
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single hadj01
  · exact (Relation.ReflTransGen.single hadj01).tail hadj12
  · exact Relation.ReflTransGen.single hadj10
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single hadj12
  · exact (Relation.ReflTransGen.single hadj21).tail hadj10
  · exact Relation.ReflTransGen.single hadj21
  · exact Relation.ReflTransGen.refl

/-- Inhabited positive witness for `IsHeckenbergerRankThreeCubeRoot` over algebraically closed
characteristic-zero fields. -/
theorem exists_isHeckenbergerRankThreeCubeRoot (K : Type u) [Field K] [CharZero K]
    [IsAlgClosed K] :
    ∃ q : Matrix (Fin 3) (Fin 3) K, IsHeckenbergerRankThreeCubeRoot q := by
  obtain ⟨ζ, hζ, hζ_ne⟩ := exists_cubeRoot_ne_one K
  exact ⟨_, isHeckenbergerRankThreeCubeRoot_cartanA3 hζ hζ_ne⟩

/-- Negative witness for `IsHeckenbergerRankThreeCubeRoot`. -/
theorem not_isHeckenbergerRankThreeCubeRoot_const_one (K : Type u) [CommMonoid K] :
    ¬ IsHeckenbergerRankThreeCubeRoot (Matrix.of fun _ _ : Fin 3 ↦ (1 : K)) :=
  not_isHeckenbergerRankThreeCubeRoot_of_const_offDiag (α := 1) fun _ _ _ ↦ mul_one 1

/-- Negative witness for `IsIrreducibleCentralizerRep`: the $2$-dimensional trivial representation
on `K × K` is reducible. -/
theorem not_isIrreducibleCentralizerRep_trivialProd (K : Type u) (G : Type v) [Field K] [Group G]
    (g : G) :
    ¬ IsIrreducibleCentralizerRep
      (1 : Subgroup.centralizer ({g} : Set G) →* ((K × K) ≃ₗ[K] (K × K))) := by
  rintro ⟨-, hmin⟩
  let S : Submodule K (K × K) := LinearMap.ker (LinearMap.snd K K K)
  rcases hmin S (fun _ _ hw ↦ hw) with hbot | htop
  · have hm : ((1 : K), (0 : K)) ∈ S := by simp [S]
    rw [hbot, Submodule.mem_bot] at hm; exact one_ne_zero (congrArg Prod.fst hm)
  · have hm : ((0 : K), (1 : K)) ∈ S := htop ▸ Submodule.mem_top
    exact one_ne_zero hm

/-- Positive witness for `HasGeneratingYDSupport`: $M_{\mathfrak{S}_3}((0\;1), \mathbf{1})$ has
generating support in $\mathfrak{S}_3$. -/
theorem hasGeneratingYDSupport_inducedYDModule_swap_perm_fin_three (K : Type u) [Field K] :
    HasGeneratingYDSupport K (Equiv.Perm (Fin 3))
      (InducedYDModule K (Equiv.Perm (Fin 3)) (Equiv.swap 0 1)
        (trivialCentralizerRep K (Equiv.Perm (Fin 3)) (Equiv.swap 0 1))) := by
  let G := Equiv.Perm (Fin 3); let σ : G := Equiv.swap 0 1
  let ρ := trivialCentralizerRep K G σ; let M := InducedYDModule K G σ ρ
  let x₀ : conjClass G σ := ⟨σ, self_mem_conjClass σ⟩
  have hσ_supp : σ ∈ ydSupport K G M := fun hbot ↦ by
    have hm := InducedYDModule.single_mem_weightSpace (ρ := ρ) x₀ (1 : K)
    rw [hbot, Submodule.mem_bot] at hm
    have h0 : InducedYDModule.lsingle ρ x₀ (1 : K) = InducedYDModule.lsingle ρ x₀ 0 := by
      rw [map_zero]; exact hm
    exact one_ne_zero (RackModuleBraidedSpace.lsingle_injective x₀ h0)
  have hs02 : Equiv.swap (0 : Fin 3) 2 ∈ ydSupport K G M := by
    have heq : conjAct (Equiv.swap (1 : Fin 3) 2) σ = Equiv.swap 0 2 := by
      simp only [conjAct_apply, σ]; decide
    exact heq ▸ conjAct_mem_ydSupport (Equiv.swap 1 2) hσ_supp
  rw [hasGeneratingYDSupport_iff, eq_top_iff]; intro g _
  have h01 : σ ∈ Subgroup.closure (ydSupport K G M) := Subgroup.subset_closure hσ_supp
  have h02 : Equiv.swap (0 : Fin 3) 2 ∈ Subgroup.closure (ydSupport K G M) :=
    Subgroup.subset_closure hs02
  have h12 : Equiv.swap (1 : Fin 3) 2 ∈ Subgroup.closure (ydSupport K G M) := by
    have heq : σ * Equiv.swap 0 2 * σ = Equiv.swap 1 2 := by decide
    exact heq ▸ mul_mem (mul_mem h01 h02) h01
  have hcases : ∀ x : G, x = 1 ∨ x = σ ∨ x = Equiv.swap 0 2 ∨ x = Equiv.swap 1 2 ∨
      x = σ * Equiv.swap 1 2 ∨ x = Equiv.swap 1 2 * σ := by decide
  rcases hcases g with rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_mem _
  · exact h01
  · exact h02
  · exact h12
  · exact mul_mem h01 h12
  · exact mul_mem h12 h01

/-- Negative witness for `HasGeneratingYDSupport`: $M_G(1, \mathbf{1})$ fails generating support
for every nontrivial group $G$. -/
theorem not_hasGeneratingYDSupport_inducedYDModule_one (K : Type u) (G : Type v) [Field K]
    [Group G] [Nontrivial G] :
    ¬ HasGeneratingYDSupport K G
      (InducedYDModule K G (1 : G) (trivialCentralizerRep K G 1)) := by
  let M := InducedYDModule K G (1 : G) (trivialCentralizerRep K G 1)
  rw [hasGeneratingYDSupport_iff]; intro htop
  have hsupp_sub : ydSupport K G M ⊆ {1} := fun x hx ↦ by
    rw [Set.mem_singleton_iff]; by_contra hne
    apply hx; rw [eq_bot_iff]; intro m hm
    rw [Submodule.mem_bot, ← TauCeti.Comodule.weightProj_of_mem hm]
    exact InducedYDModule.weightProj_apply_of_notMem (by simp [hne]) m
  have hbot : Subgroup.closure (ydSupport K G M) = ⊥ :=
    eq_bot_iff.mpr ((Subgroup.closure_le _).mpr (hsupp_sub.trans fun _ h ↦ Subgroup.mem_bot.mpr h))
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg (Subgroup.mem_bot.mp (hbot ▸ htop ▸ Subgroup.mem_top g))

/-- Any subsingleton group Yetter–Drinfeld module has finite-dimensional Nichols algebra. -/
theorem finite_nichols_of_subsingleton_yd (K : Type u) (G : Type v) [Field K] [Group G]
    (V : Type*) [AddCommGroup V] [Module K V] [Subsingleton V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V]
    [TauCeti.Comodule K (MonoidAlgebra K G) V] [YetterDrinfeldModule K G V] :
    Module.Finite K (YDNicholsAlgebra K G V) :=
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
  finite_braidedNicholsAlgebra_of_subsingleton

/-- Sharpness witness for `Nontrivial V` in `heckenberger_schneider_simplicity`: every subsingleton
YD module has finite-dimensional Nichols algebra yet is not simple. -/
theorem not_isSimpleYDModule_zero_of_finite_nichols (K : Type u) (G : Type v) [Field K] [Group G]
    (V : Type*) [AddCommGroup V] [Module K V] [Subsingleton V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V]
    [TauCeti.Comodule K (MonoidAlgebra K G) V] [YetterDrinfeldModule K G V] :
    Module.Finite K (YDNicholsAlgebra K G V) ∧ ¬ IsSimpleYDModule K G V :=
  ⟨finite_nichols_of_subsingleton_yd K G V, fun ⟨_, _⟩ ↦ not_subsingleton V ‹Subsingleton V›⟩

private def centralInvolutiveProdRep (K : Type u) {G : Type*} [CommRing K] [Group G]
    (g₀ : G) (π : G →* ℤˣ) :
    Subgroup.centralizer ({g₀} : Set G) →* ((K × K) ≃ₗ[K] (K × K)) where
  toFun c := if π c.1 = 1 then LinearEquiv.refl K (K × K) else LinearEquiv.neg K
  map_one' := by simp; rfl
  map_mul' a b := by
    rcases Int.units_eq_one_or (π a.1) with ha | ha <;>
      rcases Int.units_eq_one_or (π b.1) with hb | hb <;>
      { ext x <;> simp [Subgroup.coe_mul, map_mul, ha, hb] }

private lemma centralInvolutiveProd_properties (K : Type u) {G : Type*} [Field K] [Group G]
    (g₀ : G) (π : G →* ℤˣ) (hg₀_cent : ∀ x : G, x * g₀ = g₀ * x) (hπ_g₀ : π g₀ = -1) :
    let ρ := centralInvolutiveProdRep K g₀ π
    let V := InducedYDModule K G g₀ ρ
    Nontrivial V ∧ Module.Finite K V ∧ g₀ ∈ ydSupport K G V ∧ ydSupport K G V ⊆ {g₀} ∧
      Module.Finite K (YDNicholsAlgebra K G V) ∧ ¬ IsSimpleYDModule K G V := by
  intro ρ V
  have hclass : conjClass G g₀ = {g₀} := by
    ext x; simp only [mem_conjClass_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ (conjAct_eq_self_iff_commute a g₀).mpr (hg₀_cent a),
      fun h ↦ ⟨1, by rw [conjAct_one_left, h]⟩⟩
  let x₀ : conjClass G g₀ := ⟨g₀, self_mem_conjClass g₀⟩
  have hx₀ : ∀ x : conjClass G g₀, x = x₀ := fun x ↦ Subtype.ext (by
    rcases x.2 with ⟨a, ha⟩
    rw [← ha, (conjAct_eq_self_iff_commute a g₀).mpr (hg₀_cent a)])
  have _ : Unique (conjClass G g₀) := ⟨⟨x₀⟩, hx₀⟩
  let eV : (K × K) ≃ₗ[K] V := LinearEquiv.ofLinearMap (InducedYDModule.lsingle ρ x₀)
    ((Finsupp.lapply x₀).comp (RackModuleBraidedSpace.equivFinsupp _).toLinearMap)
    (RackModuleBraidedSpace.linearMap_ext fun x _ ↦ by
      rw [hx₀ x]
      change InducedYDModule.lsingle ρ x₀ (Finsupp.single x₀ _ x₀) = _
      rw [Finsupp.single_eq_same]; rfl)
    (LinearMap.ext fun _ ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lapply_apply,
        LinearEquiv.coe_coe]
      exact Finsupp.single_eq_same)
  refine ⟨eV.symm.toEquiv.nontrivial, Module.Finite.equiv eV, ?_, ?_, ?_, ?_⟩
  · intro hbot
    have hm := InducedYDModule.single_mem_weightSpace (ρ := ρ) x₀ ((1 : K), (0 : K))
    rw [hbot, Submodule.mem_bot] at hm
    have h1 := RackModuleBraidedSpace.lsingle_injective x₀ (hm.trans (map_zero _).symm)
    exact one_ne_zero (congrArg Prod.fst h1)
  · intro x hx; rw [Set.mem_singleton_iff]; by_contra hne
    apply hx; rw [eq_bot_iff]; intro m hm
    rw [Submodule.mem_bot, ← TauCeti.Comodule.weightProj_of_mem hm]
    exact InducedYDModule.weightProj_apply_of_notMem (by rwa [hclass, Set.mem_singleton_iff]) m
  · let b : Module.Basis (Fin 2) K V := (Module.Basis.finTwoProd K).map eV
    have hbr_eq : ∀ u v : V,
        let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
        BraidedVectorSpace.braid (u ⊗ₜ[K] v) = -(v ⊗ₜ[K] u) := fun u v ↦ by
      obtain ⟨w₁, rfl⟩ := eV.surjective u; obtain ⟨w₂, rfl⟩ := eV.surjective v
      change ydBraid K G V (InducedYDModule.single ρ x₀ w₁ ⊗ₜ[K]
        InducedYDModule.single ρ x₀ w₂) = _
      rw [ydBraid_tmul_of_mem_weightSpace (InducedYDModule.single_mem_weightSpace x₀ w₁),
        InducedYDModule.single_one_smul_single]
      have hact : (⟨conjAct x₀.1 x₀.1, conjAct_mem_conjClass x₀.1 x₀.2⟩ : conjClass G g₀) = x₀ :=
        hx₀ _
      have hcoc : (conjActionCocycle g₀ x₀.1 x₀ : G) = g₀ := by simp [x₀]
      have hρ : ρ (conjActionCocycle g₀ x₀.1 x₀) w₂ = -w₂ := by
        change (if π (conjActionCocycle g₀ x₀.1 x₀).1 = 1 then LinearEquiv.refl K (K × K)
          else LinearEquiv.neg K) w₂ = -w₂
        rw [hcoc, hπ_g₀]; simp
      rw [hact, hρ]
      change InducedYDModule.lsingle ρ x₀ (-w₂) ⊗ₜ[K] InducedYDModule.single ρ x₀ w₁ = _
      rw [map_neg, TensorProduct.neg_tmul]; rfl
    let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
    exact finite_braidedNicholsAlgebra_of_rankTwo_neg_swap b fun i j ↦ hbr_eq (b i) (b j)
  · rintro ⟨-, hmin⟩
    let φ : V →ₗ[K] K := (LinearMap.snd K K K).comp eV.symm.toLinearMap
    let U : Submodule K V := LinearMap.ker φ
    have hU : IsYDSubmodule K G U := by
      refine ⟨fun a u hu ↦ ?_, fun x u hu ↦ ?_⟩
      · rw [LinearMap.mem_ker] at hu ⊢
        obtain ⟨w, rfl⟩ := eV.surjective u
        have hw2 : w.2 = 0 := by simpa [φ] using hu
        change φ (MonoidAlgebra.single a (1 : K) • InducedYDModule.single ρ x₀ w) = 0
        rw [InducedYDModule.single_one_smul_single,
          hx₀ ⟨conjAct a x₀.1, conjAct_mem_conjClass a x₀.2⟩]
        have hφs : ∀ z : K × K, φ (InducedYDModule.single ρ x₀ z) = z.2 := fun z ↦ by
          change (eV.symm (eV z)).2 = z.2; simp
        rw [hφs]
        change ((if π (conjActionCocycle g₀ a x₀).1 = 1 then LinearEquiv.refl K (K × K)
          else LinearEquiv.neg K) w).2 = 0
        split_ifs <;> simp [hw2]
      · rw [LinearMap.mem_ker] at hu ⊢
        by_cases hxg₀ : x = g₀
        · subst hxg₀
          obtain ⟨w, rfl⟩ := eV.surjective u
          have hw_mem : eV w ∈ TauCeti.Comodule.weightSpace K G V x :=
            InducedYDModule.single_mem_weightSpace x₀ w
          rwa [TauCeti.Comodule.weightProj_of_mem hw_mem]
        · rw [InducedYDModule.weightProj_apply_of_notMem (by rwa [hclass, Set.mem_singleton_iff]),
            map_zero]
    rcases hmin U hU with hbot | htop
    · have hm : eV (1, 0) ∈ U := by simp [U, φ]
      rw [hbot, Submodule.mem_bot] at hm
      have h0 := congrArg (Prod.fst ∘ eV.symm) hm
      simp at h0
    · have hm : eV (0, 1) ∈ U := htop ▸ Submodule.mem_top
      have h1 : φ (eV (0, 1)) = 1 := by simp [φ]
      exact one_ne_zero (h1.symm.trans hm)

/-- Sharpness witness for `HasGeneratingYDSupport` in `heckenberger_schneider_simplicity`: over the
finite nonabelian group $\mathbb{Z}^\times \times \mathfrak{S}_3$, there is a finite-dimensional
nontrivial reducible Yetter–Drinfeld module with finite-dimensional Nichols algebra whose support
fails to generate the group. -/
theorem exists_reducible_finite_nichols_without_generatingSupport (K : Type u) [Field K] :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (_ : Nontrivial G)
      (V : Type u) (_ : AddCommGroup V) (_ : Module K V) (_ : Module.Finite K V)
      (_ : Nontrivial V) (_ : Module (MonoidAlgebra K G) V)
      (_ : IsScalarTower K (MonoidAlgebra K G) V)
      (_ : TauCeti.Comodule K (MonoidAlgebra K G) V)
      (_ : YetterDrinfeldModule K G V),
      ¬ IsMulCommutative G ∧ ¬ HasGeneratingYDSupport K G V ∧
        Module.Finite K (YDNicholsAlgebra K G V) ∧ ¬ IsSimpleYDModule K G V := by
  obtain ⟨hntV, hfinV, _, hsupp_sub, hfinB, hnot_simp⟩ :=
    centralInvolutiveProd_properties K ((-1 : ℤˣ), (1 : Equiv.Perm (Fin 3)))
      (MonoidHom.fst ℤˣ (Equiv.Perm (Fin 3)))
      (fun x ↦ Prod.ext (mul_comm x.1 (-1)) ((mul_one x.2).trans (one_mul x.2).symm)) rfl
  refine ⟨ℤˣ × Equiv.Perm (Fin 3), inferInstance, inferInstance, inferInstance, _,
    inferInstance, inferInstance, hfinV, hntV, inferInstance, inferInstance,
    inferInstance, inferInstance, ?_, ?_, hfinB, hnot_simp⟩
  · intro hc
    have h := hc.is_comm.comm ((1 : ℤˣ), Equiv.swap (0 : Fin 3) 1) (1, Equiv.swap 1 2)
    exact absurd (congrArg Prod.snd h) (by decide)
  · rw [hasGeneratingYDSupport_iff]; intro htop
    have hle : Subgroup.closure (ydSupport K _ _) ≤ (MonoidHom.snd ℤˣ (Equiv.Perm (Fin 3))).ker :=
      (Subgroup.closure_le _).mpr (hsupp_sub.trans fun _ h ↦ by subst h; rfl)
    rw [htop] at hle
    exact absurd (MonoidHom.mem_ker.mp (hle (Subgroup.mem_top (1, Equiv.swap 0 1)))) (by decide)

/-- Sharpness witness for `¬ IsMulCommutative G` in `heckenberger_schneider_simplicity`: the finite
abelian simple group $\mathbb{Z}^\times$ of order $2$ fails `HasGeneratingSimplicityFor`. -/
theorem not_hasGeneratingSimplicityFor_units_int (K : Type u) [Field K] :
    ¬ HasGeneratingSimplicityFor.{u, 0, u} K ℤˣ := by
  rw [hasGeneratingSimplicityFor_iff]; intro hall
  let V := InducedYDModule K ℤˣ (-1 : ℤˣ) (centralInvolutiveProdRep K (-1 : ℤˣ) (MonoidHom.id ℤˣ))
  obtain ⟨hntV, hfinV, hmem, _, hfinB, hnot_simp⟩ :=
    centralInvolutiveProd_properties K (-1 : ℤˣ) (MonoidHom.id ℤˣ) (fun x ↦ mul_comm x (-1)) rfl
  have hgen : HasGeneratingYDSupport K ℤˣ V := by
    rw [hasGeneratingYDSupport_iff, eq_top_iff]; intro u _
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact one_mem _
    · exact Subgroup.subset_closure hmem
  exact hnot_simp (@hall V _ _ hfinV hntV _ _ _ _ hgen hfinB)

end StandardAxiomsTheoryAndWitnesses

/-! ### 3. Canonical Megatheorems: Heckenberger Tables 1–2 and Heckenberger–Schneider Simplicity -/

section Megatheorems

/-- **Heckenberger's rank-$2$ Table~$1$ classification at cube-root diagonal** (Heckenberger,
*Adv. Math.* 220 (2009), 1004–1038; *Actas XVI Coloquio Latinoamericano de Álgebra*, 2007,
Table 1): over any characteristic-zero field $K$, every $2$-dimensional diagonal braided vector
space with primitive third-root diagonal entries, connected generalized Dynkin diagram, and
finite-dimensional Nichols algebra occurs in Heckenberger's Table~$1$ cube-root slice. -/
theorem heckenberger_rankTwo_cubeRoot_table.{u, v}
    {K : Type u} [Field K] [CharZero K] {V : Type v} [AddCommGroup V] [Module K V]
    [BraidedVectorSpace K V] (b : Module.Basis (Fin 2) K V) (q : Matrix (Fin 2) (Fin 2) K)
    (hdiag : IsDiagonalBraiding b q)
    (h00 : q 0 0 ^ 3 = 1) (h00_ne : q 0 0 ≠ 1)
    (h11 : q 1 1 ^ 3 = 1) (h11_ne : q 1 1 ≠ 1)
    (hconn : IsConnectedDynkinDiagram q)
    (hfin : Module.Finite K (BraidedNicholsAlgebra K V)) :
    IsHeckenbergerRankTwoCubeRoot q := by
  have hr_ne : q 0 1 * q 1 0 ≠ 1 := (isConnectedDynkinDiagram_fin_two_iff q).mp hconn
  refine ⟨h00, h00_ne, h11, h11_ne, hr_ne, ?_⟩
  have hq_ne : ∀ i j : Fin 2, q i j ≠ 0 := fun i j ↦
    braidScalar_ne_zero_of_linearIndependent b.linearIndependent i j (hdiag i j)
  let qU : Matrix (Fin 2) (Fin 2) Kˣ := Matrix.of fun i j ↦ Units.mk0 (q i j) (hq_ne i j)
  have hval : valMatrix qU = q := by
    ext i j; simp [valMatrix_apply, qU]
  have hfin_diag : Module.Finite K (NicholsAlgebra (valMatrix qU)) := by
    rw [hval]
    exact (finite_braidedNicholsAlgebra_iff_finite_diagonal b q hdiag).mp hfin
  have hle5 : Module.finrank K (nicholsBidegSubmodule q (2, 2)) ≤ 5 := by
    rw [← hval]
    exact @finrank_nicholsBidegSubmodule_two_two_le_five K _ qU hfin_diag
  by_contra hnot
  have hq11_cases : q 0 0 = q 1 1 ∨ q 1 1 = q 0 0 ^ 2 := by
    have hcyc : q 0 0 ^ 2 + q 0 0 + 1 = 0 :=
      (mul_eq_zero.mp (show (q 0 0 - 1) * (q 0 0 ^ 2 + q 0 0 + 1) = 0 by
        linear_combination h00)).resolve_left (sub_ne_zero.mpr h00_ne)
    have hfac : (q 1 1 - 1) * ((q 1 1 - q 0 0) * (q 1 1 - q 0 0 ^ 2)) = 0 := by
      linear_combination h11 - h00 - q 1 1 ^ 2 * hcyc + q 1 1 * hcyc + q 1 1 * h00
    have h2 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr h11_ne)
    rcases mul_eq_zero.mp h2 with h | h
    · exact Or.inl (sub_eq_zero.mp h).symm
    · exact Or.inr (sub_eq_zero.mp h)
  have h1 : 1 - q 0 1 * q 1 0 ≠ 0 := sub_ne_zero.mpr hr_ne.symm
  have h2 : 1 + q 0 0 ≠ 0 := fun h ↦ by
    have h20 : (2 : K) = 0 := by linear_combination (q 0 0 ^ 2 - q 0 0 + 1) * h - h00
    exact two_ne_zero h20
  have h3 : 1 + q 1 1 ≠ 0 := fun h ↦ by
    have h20 : (2 : K) = 0 := by linear_combination (q 1 1 ^ 2 - q 1 1 + 1) * h - h11
    exact two_ne_zero h20
  have h4 : 1 - q 0 0 * (q 0 1 * q 1 0) ≠ 0 := fun h ↦ by
    have hr : q 0 1 * q 1 0 = q 0 0 ^ 2 := by
      linear_combination -q 0 0 ^ 2 * h - (q 0 1 * q 1 0) * h00
    rcases hq11_cases with hq | hq
    · exact hnot (Or.inl ⟨hq, Or.inl hr⟩)
    · exact hnot (Or.inr ⟨hq, Or.inr (Or.inl hr)⟩)
  have h5 : 1 - q 1 1 * (q 0 1 * q 1 0) ≠ 0 := fun h ↦ by
    rcases hq11_cases with hq | hq
    · have hr : q 0 1 * q 1 0 = q 0 0 ^ 2 := by
        rw [← hq] at h
        linear_combination -q 0 0 ^ 2 * h - (q 0 1 * q 1 0) * h00
      exact hnot (Or.inl ⟨hq, Or.inl hr⟩)
    · have hr : q 0 1 * q 1 0 = q 0 0 := by
        rw [hq] at h
        linear_combination -q 0 0 * h - (q 0 1 * q 1 0) * h00
      exact hnot (Or.inr ⟨hq, Or.inl hr⟩)
  have h6 : 1 + q 0 0 * q 1 1 * (q 0 1 * q 1 0) ^ 2 ≠ 0 := fun h ↦ by
    rcases hq11_cases with hq | hq
    · have hr : (q 0 1 * q 1 0) ^ 2 = -q 0 0 := by
        rw [← hq] at h
        linear_combination q 0 0 * h - (q 0 1 * q 1 0) ^ 2 * h00
      exact hnot (Or.inl ⟨hq, Or.inr hr⟩)
    · have hr : (q 0 1 * q 1 0) ^ 2 = -1 := by
        rw [hq] at h
        linear_combination h - (q 0 1 * q 1 0) ^ 2 * h00
      exact hnot (Or.inr ⟨hq, Or.inr (Or.inr hr)⟩)
  have heq6 := finrank_nicholsBidegSubmodule_two_two h1 h2 h3 h4 h5 h6
  omega

private lemma exists_dynkinAdj_of_connected {K : Type*} [MulOneClass K]
    {q : Matrix (Fin 3) (Fin 3) K} (hconn : IsConnectedDynkinDiagram q) (i : Fin 3) :
    ∃ x : Fin 3, x ≠ i ∧ q i x * q x i ≠ 1 := by
  let j : Fin 3 := if i = 0 then 1 else 0
  have hij : i ≠ j := by fin_cases i <;> decide
  cases Relation.ReflTransGen.cases_head (hconn i j) with
  | inl h => exact absurd h hij
  | inr h =>
    rcases h with ⟨x, hix, _⟩
    exact ⟨x, hix.1.symm, hix.2⟩

/-- **Heckenberger's rank-$3$ Table~$2$ classification at uniform cube-root diagonal**
(Heckenberger, *Adv. Math.* 220 (2009), 1004–1038; *Actas XVI Coloquio Latinoamericano de
Álgebra*, 2007, Table 2): over any characteristic-zero field $K$, every $3$-dimensional diagonal
braided vector space with uniform primitive third-root diagonal $\zeta$, connected generalized
Dynkin diagram, and finite-dimensional Nichols algebra is of Cartan type $A_3$ at $\zeta$. -/
theorem heckenberger_rankThree_cubeRoot_table.{u, v}
    {K : Type u} [Field K] [CharZero K] {V : Type v} [AddCommGroup V] [Module K V]
    [BraidedVectorSpace K V] (b : Module.Basis (Fin 3) K V) (q : Matrix (Fin 3) (Fin 3) K)
    {ζ : K} (hdiag : IsDiagonalBraiding b q)
    (hζ : ζ ^ 3 = 1) (hζ_ne : ζ ≠ 1) (hii : ∀ i : Fin 3, q i i = ζ)
    (hconn : IsConnectedDynkinDiagram q)
    (hfin : Module.Finite K (BraidedNicholsAlgebra K V)) :
    IsHeckenbergerRankThreeCubeRoot q := by
  have hq_ne : ∀ i j : Fin 3, q i j ≠ 0 :=
    fun i j ↦ braidScalar_ne_zero_of_linearIndependent b.linearIndependent i j (hdiag i j)
  let qU : Matrix (Fin 3) (Fin 3) Kˣ := Matrix.of fun i j ↦ Units.mk0 (q i j) (hq_ne i j)
  have hval : valMatrix qU = q := by ext i j; rfl
  have hfinU : Module.Finite K (NicholsAlgebra (valMatrix qU)) := by
    rw [hval]
    exact (finite_braidedNicholsAlgebra_iff_finite_diagonal b q hdiag).mp hfin
  have hno0 : ¬ ((qU 0 1 : K) * (qU 1 0 : K) = 1 ∧ (qU 0 2 : K) * (qU 2 0 : K) = 1) := by
    rintro ⟨h01, h02⟩
    rcases exists_dynkinAdj_of_connected hconn 0 with ⟨x, hx0, hprod⟩
    fin_cases x
    · exact hx0 rfl
    · exact hprod h01
    · exact hprod h02
  have hno1 : ¬ ((qU 0 1 : K) * (qU 1 0 : K) = 1 ∧ (qU 1 2 : K) * (qU 2 1 : K) = 1) := by
    rintro ⟨h01, h12⟩
    rcases exists_dynkinAdj_of_connected hconn 1 with ⟨x, hx1, hprod⟩
    fin_cases x
    · exact hprod ((mul_comm _ _).trans h01)
    · exact hx1 rfl
    · exact hprod h12
  have hno2 : ¬ ((qU 0 2 : K) * (qU 2 0 : K) = 1 ∧ (qU 1 2 : K) * (qU 2 1 : K) = 1) := by
    rintro ⟨h02, h12⟩
    rcases exists_dynkinAdj_of_connected hconn 2 with ⟨x, hx2, hprod⟩
    fin_cases x
    · exact hprod ((mul_comm _ _).trans h02)
    · exact hprod ((mul_comm _ _).trans h12)
    · exact hx2 rfl
  have hchain := rankThree_uniform_cubeRoot_classification hζ hζ_ne (fun i ↦ hii i)
    hno0 hno1 hno2 hfinU
  exact ⟨hconn, ζ, hζ, hζ_ne, hii, hchain⟩

/-- **Heckenberger–Schneider Weyl groupoid simplicity theorem** (Heckenberger–Schneider,
*Proc. London Math. Soc.* (3) 101 (2010), 623–654, Corollary 8.3): over any algebraically closed
field $K$ of characteristic zero, every finite nonabelian simple group $G$ satisfies the
generating-support simplicity property `HasGeneratingSimplicityFor K G`. -/
@[nolint unusedArguments]
theorem heckenberger_schneider_simplicity.{u, v, w}
    (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
    (G : Type v) [Group G] [Finite G] [IsSimpleGroup G] (hnonab : ¬ IsMulCommutative G) :
    HasGeneratingSimplicityFor.{u, v, w} K G :=
  fun V _ _ _ _ _ _ _ _ _ hfin ↦
    isSimpleYDModule_of_finite_nichols_of_isSimpleGroup hnonab V hfin

end Megatheorems

/-! ### 4. Standard `@[megatheorem_corollary]` Consequences -/

section Corollaries

universe u v w

/-- Rank-$2$ cube-root Nichols exclusion from `heckenberger_rankTwo_cubeRoot_table`. -/
theorem not_finite_of_rankTwo_cubeRoot_of_heckenberger
    {K : Type u} [Field K] [CharZero K] {V : Type v} [AddCommGroup V] [Module K V]
    [BraidedVectorSpace K V] (b : Module.Basis (Fin 2) K V) (q : Matrix (Fin 2) (Fin 2) K)
    {ζ₀ : K} (hζ₀ : ζ₀ ^ 3 = 1) (hζ₀_ne : ζ₀ ≠ 1) (hdiag : IsDiagonalBraiding b q)
    (hq00 : q 0 0 = ζ₀) (hq11 : q 1 1 = ζ₀) (hprod : q 0 1 * q 1 0 = ζ₀) :
    ¬ Module.Finite K (BraidedNicholsAlgebra K V) := fun hfin ↦
  not_isHeckenbergerRankTwoCubeRoot_of_same_diag_prod_eq_diag hζ₀ hζ₀_ne hq00 hq11 hprod
    (heckenberger_rankTwo_cubeRoot_table b q hdiag (hq00 ▸ hζ₀) (hq00 ▸ hζ₀_ne) (hq11 ▸ hζ₀)
      (hq11 ▸ hζ₀_ne) ((isConnectedDynkinDiagram_fin_two_iff q).mpr (hprod ▸ hζ₀_ne)) hfin)

/-- Under `heckenberger_rankThree_cubeRoot_table`, a $3$-dimensional diagonal braided space with
uniform primitive cube-root diagonal $\zeta_0$, constant off-diagonal symmetrized products
$\zeta_0^2\,\zeta_1^2$ ($\zeta_1^3 = 1$), and finite-dimensional Nichols algebra forces
$\zeta_1 = \zeta_0^2$. -/
theorem eq_sq_of_const_offDiag_of_heckenbergerRankThree
    {K : Type u} [Field K] [CharZero K] {V : Type v} [AddCommGroup V] [Module K V]
    [BraidedVectorSpace K V] (b : Module.Basis (Fin 3) K V) (q : Matrix (Fin 3) (Fin 3) K)
    {ζ₀ ζ₁ : K} (hζ₀ : ζ₀ ^ 3 = 1) (hζ₀_ne : ζ₀ ≠ 1) (hζ₁ : ζ₁ ^ 3 = 1)
    (hdiag : IsDiagonalBraiding b q) (hii : ∀ i : Fin 3, q i i = ζ₀)
    (hoff : ∀ i j : Fin 3, i ≠ j → q i j * q j i = ζ₀ ^ 2 * ζ₁ ^ 2)
    (hfin : Module.Finite K (BraidedNicholsAlgebra K V)) :
    ζ₁ = ζ₀ ^ 2 := by
  have hnot_conn : ¬ IsConnectedDynkinDiagram q := fun hconn ↦
    not_isHeckenbergerRankThreeCubeRoot_of_const_offDiag hoff
      (heckenberger_rankThree_cubeRoot_table b q hdiag hζ₀ hζ₀_ne hii hconn hfin)
  have hprod_one : ζ₀ ^ 2 * ζ₁ ^ 2 = 1 := by
    by_contra hne; apply hnot_conn; intro i j
    by_cases hij : i = j
    · subst hij; exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨hij, by rwa [hoff i j hij]⟩
  have hfac : (ζ₁ - ζ₀ ^ 2) * (ζ₁ + ζ₀ ^ 2) = 0 := by
    linear_combination ζ₀ * hprod_one - (ζ₁ ^ 2 + ζ₀) * hζ₀
  rcases mul_eq_zero.mp hfac with hpos | hneg
  · exact sub_eq_zero.mp hpos
  · exfalso
    have hcub : (-ζ₀ ^ 2) ^ 3 = 1 := eq_neg_of_add_eq_zero_left hneg ▸ hζ₁
    exact two_ne_zero (by linear_combination -hcub - (ζ₀ ^ 3 + 1) * hζ₀ : (2 : K) = 0)

private lemma finite_subbasis_of_finite {K : Type u} [Field K] {V : Type v} [AddCommGroup V]
    [Module K V] [BraidedVectorSpace K V] {n r : ℕ} {w : Fin n → V}
    (hli : LinearIndependent K w) {q : Matrix (Fin n) (Fin n) K} (hq_ne : ∀ i j, q i j ≠ 0)
    (hbraid : ∀ i j, BraidedVectorSpace.braid (w i ⊗ₜ[K] w j) = q i j • (w j ⊗ₜ[K] w i))
    {emb : Fin r → Fin n} (hemb : Function.Injective emb)
    (hfinV : Module.Finite K (BraidedNicholsAlgebra K V)) :
    let qU : Matrix (Fin r) (Fin r) Kˣ :=
      Matrix.of fun i j ↦ Units.mk0 (q (emb i) (emb j)) (hq_ne _ _)
    let _ := BraidedVectorSpace.ofDiagonalMatrix (Pi.basisFun K (Fin r)) qU
    Module.Finite K (BraidedNicholsAlgebra K (Fin r → K)) := by
  let b := Pi.basisFun K (Fin r)
  let qU : Matrix (Fin r) (Fin r) Kˣ :=
    Matrix.of fun i j ↦ Units.mk0 (q (emb i) (emb j)) (hq_ne _ _)
  let _ := BraidedVectorSpace.ofDiagonalMatrix b qU
  let f : (Fin r → K) →ₗ[K] V := b.constr K (w ∘ emb)
  have hf_inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro c hc
    have hsum : ∑ i : Fin r, c i • w (emb i) = 0 := by
      have h1 := LinearMap.mem_ker.mp hc; rw [← b.sum_repr c, map_sum] at h1
      simpa [f, b, Pi.basisFun_repr] using h1
    ext i; exact Fintype.linearIndependent_iff.mp (hli.comp emb hemb) c hsum i
  have hf_braid : IsBraidedLinearMap K f := by
    rw [isBraidedLinearMap_iff]
    exact TensorProduct.ext <| b.ext fun i ↦ b.ext fun j ↦ by
      change BraidedVectorSpace.braid (f (b i) ⊗ₜ[K] f (b j)) =
        TensorProduct.map f f ((BraidedVectorSpace.ofDiagonalMatrix b qU).braid (b i ⊗ₜ[K] b j))
      rw [BraidedVectorSpace.ofDiagonalMatrix_braid_tmul, map_smul, TensorProduct.map_tmul]
      have hfb : ∀ k, f (b k) = w (emb k) := fun k ↦ by simp [f]
      rw [hfb i, hfb j, hbraid]; rfl
  by_contra hinf
  exact not_finite_of_injective_braided hf_braid hf_inj hinf hfinV

/-- Four-generator cube-root diagonal elimination from `heckenberger_rankThree_cubeRoot_table` and
the (under standard Lean axioms) rank-$2$ affine exclusion. -/
theorem not_finite_of_rankFour_of_heckenbergerRankThree
    {K : Type u} [Field K] [CharZero K] {V : Type v} [AddCommGroup V] [Module K V]
    [BraidedVectorSpace K V] {w : Fin 4 → V} (hli : LinearIndependent K w)
    {q : Matrix (Fin 4) (Fin 4) K} {ζ₀ ζ₁ : K} (hζ₀ : ζ₀ ^ 3 = 1) (hζ₁ : ζ₁ ^ 3 = 1)
    (hbraid : ∀ i j : Fin 4, BraidedVectorSpace.braid (w i ⊗ₜ[K] w j) = q i j • (w j ⊗ₜ[K] w i))
    (hdiag : ∀ i : Fin 4, q i i = ζ₀) (h01 : q 0 1 * q 1 0 = ζ₁ ^ 2)
    (h12 : q 1 2 * q 2 1 = ζ₀ ^ 2 * ζ₁ ^ 2) (h13 : q 1 3 * q 3 1 = ζ₀ ^ 2 * ζ₁ ^ 2)
    (h23 : q 2 3 * q 3 2 = ζ₀ ^ 2 * ζ₁ ^ 2) :
    ¬ Module.Finite K (BraidedNicholsAlgebra K V) := by
  by_cases hζ₀_one : ζ₀ = 1
  · exact not_finite_braidedNicholsAlgebra_of_braid_self_eq_self (hli.ne_zero 0)
      (by rw [hbraid 0 0, hdiag 0, hζ₀_one, one_smul])
  · intro hfinV
    have hq_ne : ∀ i j, q i j ≠ 0 :=
      fun i j ↦ braidScalar_ne_zero_of_linearIndependent hli i j (hbraid i j)
    let emb3 : Fin 3 → Fin 4 := ![1, 2, 3]; let b3 := Pi.basisFun K (Fin 3)
    let q3U : Matrix (Fin 3) (Fin 3) Kˣ :=
      Matrix.of fun i j ↦ Units.mk0 (q (emb3 i) (emb3 j)) (hq_ne _ _)
    have hfin3 := finite_subbasis_of_finite hli hq_ne hbraid (emb := emb3) (by decide) hfinV
    have hζ₁_eq : ζ₁ = ζ₀ ^ 2 := by
      let _ := BraidedVectorSpace.ofDiagonalMatrix b3 q3U
      refine eq_sq_of_const_offDiag_of_heckenbergerRankThree b3 (valMatrix q3U) hζ₀ hζ₀_one hζ₁
        (isDiagonalBraiding_ofDiagonalMatrix b3 q3U) (fun i ↦ hdiag (emb3 i)) (fun i j hij ↦ ?_)
        hfin3
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact h12
      · exact h13
      · simpa [q3U, emb3, valMatrix_apply, mul_comm] using h12
      · exact absurd rfl hij
      · exact h23
      · simpa [q3U, emb3, valMatrix_apply, mul_comm] using h13
      · simpa [q3U, emb3, valMatrix_apply, mul_comm] using h23
      · exact absurd rfl hij
    have hli01 : LinearIndependent K ![w 0, w 1] := by
      have heq : (w ∘ (![0, 1] : Fin 2 → Fin 4)) = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
      exact heq ▸ hli.comp (![0, 1] : Fin 2 → Fin 4) (by decide)
    exact not_finite_of_rankTwo_same_cubeRoot_prod_eq_diag hli01 hζ₀ hζ₀_one
      (by rw [h01, hζ₁_eq]; linear_combination ζ₀ * hζ₀)
      (hdiag 0 ▸ hbraid 0 0) (hdiag 1 ▸ hbraid 1 1) (hbraid 0 1) (hbraid 1 0) hfinV

/-- Over a finite nonabelian simple group $G$ and an algebraically closed char-`0` field $K$, every
finite-dimensional nontrivial Yetter–Drinfeld module with finite-dimensional Nichols algebra is
simple. -/
theorem isSimpleYDModule_of_isSimpleGroup_of_finite_nichols
    {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {G : Type v} [Group G] [Finite G] [IsSimpleGroup G] (hnonab : ¬ IsMulCommutative G)
    (V : Type w) [AddCommGroup V] [Module K V] [Module.Finite K V] [Nontrivial V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V]
    [TauCeti.Comodule K (MonoidAlgebra K G) V] [YetterDrinfeldModule K G V]
    (hfin : Module.Finite K (YDNicholsAlgebra K G V)) :
    IsSimpleYDModule K G V :=
  heckenberger_schneider_simplicity K G hnonab V
    (hasGeneratingYDSupport_of_isSimpleGroup_of_finite_nichols hfin) hfin

/-- Over a finite nonabelian simple group $G$ and an algebraically closed char-`0` field $K$, every
finite-dimensional nontrivial Yetter–Drinfeld module with finite-dimensional Nichols algebra is
isomorphic via `inducedEmbed` to $M_G(g, \rho_{V, g})$ for some $g \neq 1$ with irreducible
centralizer representation. -/
theorem exists_inducedYD_of_isSimpleGroup_of_finite_nichols
    {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {G : Type v} [Group G] [Finite G] [IsSimpleGroup G] (hnonab : ¬ IsMulCommutative G)
    (V : Type w) [AddCommGroup V] [Module K V] [Module.Finite K V] [Nontrivial V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V]
    [TauCeti.Comodule K (MonoidAlgebra K G) V] [YetterDrinfeldModule K G V]
    (hfin : Module.Finite K (YDNicholsAlgebra K G V)) :
    ∃ g : G, g ≠ 1 ∧ IsIrreducibleCentralizerRep (centralizerRep K G V g) ∧
      Function.Bijective (inducedEmbed K G V g) := by
  have hsimp := isSimpleYDModule_of_isSimpleGroup_of_finite_nichols hnonab V hfin
  obtain ⟨g, hg_supp, hirr, hbij⟩ := exists_inducedYDModule_equiv_of_isSimpleYDModule hsimp
  exact ⟨g, fun h1 ↦ one_notMem_ydSupport_of_finite_nichols hfin (h1 ▸ hg_supp), hirr, hbij⟩

end Corollaries

end NicholsAlgebra
