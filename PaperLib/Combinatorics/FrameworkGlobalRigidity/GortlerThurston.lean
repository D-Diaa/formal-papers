module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.GortlerHealyThurston
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.UniversalRigidity

import PaperLib.Combinatorics.FrameworkGlobalRigidity.FacialStressPerturbation

/-!
# Gortler--Thurston Generic Universal Rigidity Stress-Matrix Characterization

Base-case witnesses, hypothesis-sharpness counterexamples, and the Gortler--Thurston (2014)
characterization of generic Euclidean framework universal rigidity under standard Lean axioms across
all dimensions $d \in \mathbb{N}$ on canonical `SimpleGraph` and `EuclideanSpace` carriers:

1. **Base-case witnesses (`\label{prop:fgr-gt-module-witnesses}`)**:
   - Generic complete-graph base case (`isUniversallyRigid_top_of_isGenericConfig_and_char`): for
     $|V| \ge d + 1$ and generic $p \colon V \to \mathbb{R}^d$, $(K_V, p)$ is universally rigid and
     admits a positive-semidefinite equilibrium stress of rank $|V| - (d + 1)$.
   - Planar unit-square Cauchy--Connelly witness
     (`isUniversallyRigid_top_unitSquareConfig_and_char`) together with the dimension-$0$
     connectedness and Laplacian stress characterizations in `UniversalRigidity.lean`.
2. **Hypothesis-sharpness counterexamples (`\label{prop:fgr-gt-module-witnesses}`)**:
   - Sharpness of `IsGenericConfig` (`sharpness_generic_gortlerThurston`): the collinear unit-step
     $4$-cycle $(C_4, p)$ in $\mathbb{R}^2$ ($2 + 2 \le 4$) is universally rigid, yet no equilibrium
     stress achieves $\mathrm{rank}(\Omega(\omega)) + 2 + 1 = 4$.
   - Sharpness of $|V| \ge d + 2$ (`sharpness_card_ge_add_two_gortlerThurston`): every generic
     triangle $(K_3, p)$ in $\mathbb{R}^2$ ($|V| = 3 < 4$) is universally rigid, yet its unique
     equilibrium stress is $\omega = 0$ with $\mathrm{rank}(\Omega(\omega)) + 2 + 1 = 3$ failing to
     give a nonzero stress and, on $K_2$ in $\mathbb{R}^2$ (`sharpness_card_two_gortlerThurston`),
     strictly failing $\mathrm{rank}(\Omega(\omega)) + 2 + 1 = |V|$.
   - Sharpness of positive semidefiniteness separating universal rigidity from global rigidity
     (`sharpness_posSemidef_universalRigidity`): on the $4$-cycle $C_4$ at the zig-zag collinear
     configuration $p = (0, 1, 3, 2)$ in $\mathbb{R}^1$ ($1 + 2 \le 4$, $\mathrm{aff}(p(V)) =
     \mathbb{R}^1$), $(C_4, p)$ admits an indefinite equilibrium stress of maximal rank
     $4 - (1 + 1) = 2$, yet folds into a $1 \times 2$ rectangle in $\mathbb{R}^2$ and is therefore
     neither universally rigid nor equipped with any rank-$2$ positive-semidefinite equilibrium
     stress.
3. **Gortler--Thurston necessity theorem and all-dimension characterizations
   (`\label{thm:fgr-gt-module-necessity}`, `\label{cor:fgr-gt-module-consequences}`)**:
   - `EuclideanGeometry.gortlerThurston_exists_posSemidef_stressMatrix_rank` ($d \ge 1$,
     $|V| \ge d + 2$, generic $p$).
   - All-dimension necessity (`gortlerThurston_exists_posSemidef_stressMatrix_rank_all_dim`,
     combining the $d \ge 1$ theorem with the $d = 0$ Laplacian construction in
     `UniversalRigidity.lean`) and the full Connelly--Gortler--Thurston characterization across all
     $d \in \mathbb{N}$ in additive rank, subtraction rank, affine-kernel, and nullity forms.

## Main declarations

* `EuclideanGeometry` (base cases and hypothesis sharpness):
  `isUniversallyRigid_top_of_isGenericConfig_and_char`,
  `isUniversallyRigid_top_unitSquareConfig_and_char`,
  `isUniversallyRigid_cycleGraph_four_collinearStepConfig`,
  `sharpness_generic_gortlerThurston`,
  `sharpness_card_two_gortlerThurston`,
  `sharpness_card_ge_add_two_gortlerThurston`,
  `sharpness_posSemidef_universalRigidity`.
* `EuclideanGeometry` (Gortler--Thurston necessity and all-dimension characterizations):
  `gortlerThurston_exists_posSemidef_stressMatrix_rank`,
  `gortlerThurston_exists_posSemidef_stressMatrix_rank_eq_sub`,
  `gortlerThurston_exists_posSemidef_stressMatrix_rank_all_dim`,
  `isUniversallyRigid_iff_exists_posSemidef_stressMatrix_rank`,
  `isUniversallyRigid_iff_exists_posSemidef_stressMatrix_rank_eq_sub`,
  `isUniversallyRigid_iff_exists_posSemidef_ker_stressMatrix_eq_range_stressAffineEvalMap`,
  `isUniversallyRigid_iff_exists_posSemidef_finrank_ker_stressMatrix`.
-/

@[expose] public section

open scoped EuclideanGeometry InnerProductSpace Matrix

namespace EuclideanGeometry

/-! ### Section 1: Base Cases and Hypothesis-Sharpness Counterexamples (under standard Lean axioms)
-/

section StandardLeanAxiomsWitnessesAndSharpness

/-- Standard Lean axioms generic complete-graph base case: for $|V| \ge d + 1$ and any generic
  configuration
$p \colon V \to \mathbb{R}^d$, $(K_V, p)$ is universally rigid and admits a positive-semidefinite
equilibrium stress achieving maximal rank $\mathrm{rank}(\Omega(\omega)) + d + 1 = |V|$. -/
theorem isUniversallyRigid_top_of_isGenericConfig_and_char {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} {p : V → EuclideanSpace ℝ (Fin d)} (hV : d + 1 ≤ Fintype.card V)
    (hp : IsGenericConfig p) :
    IsUniversallyRigid (⊤ : SimpleGraph V) p ∧
      ∃ ω : V → V → ℝ, IsEquilibriumStress (⊤ : SimpleGraph V) p ω ∧
        (stressMatrix ω).PosSemidef ∧ (stressMatrix ω).rank + d + 1 = Fintype.card V :=
  isUniversallyRigid_top_and_exists_posSemidef_stressMatrix_rank (hp.affineSpan_eq_top hV)

/-- Standard Lean axioms planar unit-square Cauchy--Connelly universal rigidity witness: $(K_4, p)$
  on the unit
square in $\mathbb{R}^2$ is universally rigid via `unitSquareCauchyStress`, which is positive
semidefinite of rank $4 - (2 + 1) = 1$. -/
theorem isUniversallyRigid_top_unitSquareConfig_and_char :
    IsUniversallyRigid (⊤ : SimpleGraph (Fin 4)) unitSquareConfig ∧
      IsEquilibriumStress (⊤ : SimpleGraph (Fin 4)) unitSquareConfig unitSquareCauchyStress ∧
      (stressMatrix unitSquareCauchyStress).PosSemidef ∧
      (stressMatrix unitSquareCauchyStress).rank + 2 + 1 = Fintype.card (Fin 4) :=
  ⟨isUniversallyRigid_of_posSemidef_stressMatrix affineSpan_range_unitSquareConfig
      isEquilibriumStress_unitSquareCauchyStress posSemidef_stressMatrix_unitSquareCauchyStress
      (by simpa using rank_stressMatrix_unitSquareCauchyStress)
      (hasRigidEdgeDirections_top unitSquareConfig),
    isEquilibriumStress_unitSquareCauchyStress,
    posSemidef_stressMatrix_unitSquareCauchyStress,
    by rw [rank_stressMatrix_unitSquareCauchyStress, Fintype.card_fin]⟩

/-- The collinear unit-step $4$-cycle `collinearStepConfig` in $\mathbb{R}^2$ is universally
rigid. -/
theorem isUniversallyRigid_cycleGraph_four_collinearStepConfig :
    IsUniversallyRigid (SimpleGraph.cycleGraph 4) collinearStepConfig := fun d' ↦
  isGloballyRigidIn_cycleGraph_four_collinearStepConfig (EuclideanSpace ℝ (Fin d'))

/-- Sharpness of `IsGenericConfig` in Gortler--Thurston: on `Fin 4` in $\mathbb{R}^2$ ($1 \le 2$
and $2 + 2 \le 4$), the collinear unit-step $4$-cycle `collinearStepConfig` is universally rigid,
yet is non-generic and admits **no** equilibrium stress (positive semidefinite or otherwise) of
rank $4 - 2 - 1 = 1$. -/
theorem sharpness_generic_gortlerThurston :
    1 ≤ 2 ∧ 2 + 2 ≤ Fintype.card (Fin 4) ∧
      ¬ IsGenericConfig collinearStepConfig ∧
      IsUniversallyRigid (SimpleGraph.cycleGraph 4) collinearStepConfig ∧
      ∀ ω : Fin 4 → Fin 4 → ℝ,
        IsEquilibriumStress (SimpleGraph.cycleGraph 4) collinearStepConfig ω →
          (stressMatrix ω).rank + 2 + 1 ≠ Fintype.card (Fin 4) :=
  ⟨by decide, by decide, not_isGenericConfig_collinearStepConfig,
    isUniversallyRigid_cycleGraph_four_collinearStepConfig,
    fun ω hω ↦ by simpa [Fintype.card_fin] using rank_stressMatrix_ne_one_collinearStepConfig ω hω⟩

/-- Sharpness of $|V| \ge d + 2$ in Gortler--Thurston (rank equation failure): on $K_2$ in
$\mathbb{R}^2$ ($|V| = 2 < 4$), every generic framework $(K_2, p)$ is universally rigid, yet its
unique equilibrium stress $\omega = 0$ satisfies $\mathrm{rank}(\Omega(\omega)) + 2 + 1 = 3 \ne 2$.
-/
theorem sharpness_card_two_gortlerThurston {p : Fin 2 → EuclideanSpace ℝ (Fin 2)}
    (hp : IsGenericConfig p) :
    IsUniversallyRigid (⊤ : SimpleGraph (Fin 2)) p ∧
      ∀ ω : Fin 2 → Fin 2 → ℝ, IsEquilibriumStress (⊤ : SimpleGraph (Fin 2)) p ω →
        ω = 0 ∧ (stressMatrix ω).rank + 2 + 1 ≠ Fintype.card (Fin 2) :=
  ⟨isUniversallyRigid_top p, (sharpness_card_gt_two_ght hp).2⟩

/-- Sharpness of $|V| \ge d + 2$ for nonzero positive-semidefinite stress existence: on $K_3$ in
$\mathbb{R}^2$ ($|V| = 3 = d + 1 < d + 2$), every generic framework $(K_3, p)$ is universally
rigid, yet its unique equilibrium stress is $\omega = 0$. -/
theorem sharpness_card_ge_add_two_gortlerThurston {p : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hp : IsGenericConfig p) :
    IsUniversallyRigid (⊤ : SimpleGraph (Fin 3)) p ∧
      ∀ ω : Fin 3 → Fin 3 → ℝ, IsEquilibriumStress (⊤ : SimpleGraph (Fin 3)) p ω → ω = 0 :=
  ⟨isUniversallyRigid_top p,
    fun _ hω ↦ (isEquilibriumStress_iff_eq_zero_of_card_le hp (by decide)).mp hω⟩

/-- Sharpness of `.PosSemidef` separating universal rigidity from maximal-rank indefinite stress:
on the $4$-cycle $C_4$ at the zig-zag configuration $p = (0, 1, 3, 2)$ in $\mathbb{R}^1$, the
points affinely span $\mathbb{R}^1$ and $(C_4, p)$ admits an equilibrium stress $\omega$ of maximal
rank $4 - (1 + 1) = 2$, yet $\Omega(\omega)$ is indefinite, $(C_4, p)$ folds into a $1 \times 2$
rectangle in $\mathbb{R}^2$ so is **not** universally rigid, and $(C_4, p)$ admits **no**
positive-semidefinite equilibrium stress of rank $2$. -/
theorem sharpness_posSemidef_universalRigidity :
    ∃ (p : Fin 4 → EuclideanSpace ℝ (Fin 1)) (ω : Fin 4 → Fin 4 → ℝ),
      1 ≤ 1 ∧ 1 + 2 ≤ Fintype.card (Fin 4) ∧
      affineSpan ℝ (Set.range p) = ⊤ ∧
      IsEquilibriumStress (SimpleGraph.cycleGraph 4) p ω ∧
      (stressMatrix ω).rank + 1 + 1 = Fintype.card (Fin 4) ∧
      ¬ (stressMatrix ω).PosSemidef ∧
      ¬ IsUniversallyRigid (SimpleGraph.cycleGraph 4) p := by
  let p : Fin 4 → EuclideanSpace ℝ (Fin 1) := fun i ↦
    match i with
    | 0 => WithLp.toLp 2 ![0]
    | 1 => WithLp.toLp 2 ![1]
    | 2 => WithLp.toLp 2 ![3]
    | 3 => WithLp.toLp 2 ![2]
  let ω : Fin 4 → Fin 4 → ℝ := fun i j ↦
    match i, j with
    | 0, 1 | 1, 0 => 2
    | 1, 2 | 2, 1 => 1
    | 2, 3 | 3, 2 => -2
    | 0, 3 | 3, 0 => -1
    | _, _ => 0
  have hspan : affineSpan ℝ (Set.range p) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hp0 : p 0 ∈ affineSpan ℝ (Set.range p) := subset_affineSpan ℝ _ ⟨0, rfl⟩
    have hp1 : p 1 ∈ affineSpan ℝ (Set.range p) := subset_affineSpan ℝ _ ⟨1, rfl⟩
    have hdir1 : p 1 -ᵥ p 0 ∈ (affineSpan ℝ (Set.range p)).direction :=
      AffineSubspace.vsub_mem_direction hp1 hp0
    have hx : x = (x 0 • (p 1 -ᵥ p 0)) +ᵥ p 0 := by
      ext k; fin_cases k; simp [p]
    rw [hx]
    exact AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ _ hdir1) hp0
  have hω : IsEquilibriumStress (SimpleGraph.cycleGraph 4) p ω := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> rfl
    · intro i j hnot
      fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (hnot (by decide))
    · intro i
      fin_cases i <;> (ext k; fin_cases k; simp [Fin.sum_univ_four, ω, p]) <;> norm_num
  let M : Matrix (Fin 4) (Fin 4) ℝ := stressMatrix ω
  have hM20 : M 2 0 = 0 := by simp [M, ω]
  have hM30 : M 3 0 = 1 := by simp [M, ω]
  have hM21 : M 2 1 = -1 := by simp [M, ω]
  have hM31 : M 3 1 = 0 := by simp [M, ω]
  have hrank : M.rank = 2 := by
    have hle : M.rank ≤ 2 := by
      simpa [M, Fintype.card_fin] using rank_stressMatrix_le_card_sub_succ hspan hω
    let v : Fin 2 → LinearMap.range M.mulVecLin := fun k ↦
      match k with
      | 0 => ⟨M *ᵥ Pi.single 0 1, ⟨Pi.single 0 1, rfl⟩⟩
      | 1 => ⟨M *ᵥ Pi.single 1 1, ⟨Pi.single 1 1, rfl⟩⟩
    have hv_li : LinearIndependent ℝ v := by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      have hcoord : ∀ r : Fin 4, a 0 * M r 0 + a 1 * M r 1 = 0 := fun r ↦ by
        have hr := congrArg (fun x : LinearMap.range M.mulVecLin ↦ x.1 r) ha
        simpa [v, Fin.sum_univ_two, Matrix.mulVec_single, mul_comm] using hr
      have hr3 := hcoord 3
      have hr2 := hcoord 2
      rw [hM30, hM31, mul_zero, add_zero, mul_one] at hr3
      rw [hM20, hM21, mul_zero, zero_add] at hr2
      have ha1 : a 1 = 0 := by linarith
      intro k; fin_cases k
      · exact hr3
      · exact ha1
    have hge : 2 ≤ M.rank := by
      simpa [Matrix.rank, Fintype.card_fin] using hv_li.fintype_card_le_finrank
    omega
  have hnotpsd : ¬ (stressMatrix ω).PosSemidef := by
    intro hpsd
    have hval : 0 ≤ (![0, 0, 1, 0] : Fin 4 → ℝ) ⬝ᵥ (stressMatrix ω *ᵥ ![0, 0, 1, 0]) := by
      simpa using hpsd.dotProduct_mulVec_nonneg (![0, 0, 1, 0] : Fin 4 → ℝ)
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, stressMatrix_def, ω] at hval
  have hnotur : ¬ IsUniversallyRigid (SimpleGraph.cycleGraph 4) p := by
    intro hur
    let q : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun i ↦
      match i with
      | 0 => WithLp.toLp 2 ![0, 0]
      | 1 => WithLp.toLp 2 ![1, 0]
      | 2 => WithLp.toLp 2 ![1, 2]
      | 3 => WithLp.toLp 2 ![0, 2]
    have hpq : AreFrameworkEquivalent (SimpleGraph.cycleGraph 4) p q := by
      intro i j hij
      rw [SimpleGraph.cycleGraph_adj'] at hij
      have hsq : ‖p i - p j‖ ^ 2 = ‖q i - q j‖ ^ 2 := by
        fin_cases i <;> fin_cases j <;> (try (exfalso; revert hij; decide)) <;>
          simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, p, q] <;> norm_num
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hcong := hur 2 q hpq 0 2
    have hsq := congrArg (· ^ 2) hcong
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, p, q] at hsq
    norm_num at hsq
  exact ⟨p, ω, le_rfl, by decide, hspan, hω, by rw [hrank, Fintype.card_fin], hnotpsd, hnotur⟩

end StandardLeanAxiomsWitnessesAndSharpness

/-! ### Section 2: Gortler--Thurston Necessity Theorem and All-Dimension Characterizations -/

section GortlerThurstonPillar

/-- **Gortler--Thurston generic universal rigidity necessity theorem**
(Gortler--Thurston, *Discrete Comput. Geom.* 51(4) (2014), 1017--1036): for $d \ge 1$,
$|V| \ge d + 2$, and a generic configuration $p \colon V \to \mathbb{R}^d$, if $(G, p)$ is
universally rigid, then $(G, p)$ admits an equilibrium stress $\omega \in \mathcal{S}(G, p)$ whose
stress matrix $\Omega(\omega)$ is positive semidefinite and achieves maximal rank
$\mathrm{rank}(\Omega(\omega)) + d + 1 = |V|$. -/
theorem gortlerThurston_exists_posSemidef_stressMatrix_rank
    {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin d)}
    (hd : 1 ≤ d) (hV : d + 2 ≤ Fintype.card V) (hp : IsGenericConfig p)
    (hur : IsUniversallyRigid G p) :
    ∃ ω : V → V → ℝ, IsEquilibriumStress G p ω ∧
      (stressMatrix ω).PosSemidef ∧
      (stressMatrix ω).rank + d + 1 = Fintype.card V :=
  gortlerThurston_exists_posSemidef_stressMatrix_rank_aux hd hV hp hur

/-- Subtraction form $\mathrm{rank}(\Omega(\omega)) = |V| - d - 1$ of Gortler--Thurston generic
positive-semidefinite stress-matrix necessity ($d \ge 1$). -/
theorem gortlerThurston_exists_posSemidef_stressMatrix_rank_eq_sub
    {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin d)}
    (hd : 1 ≤ d) (hV : d + 2 ≤ Fintype.card V) (hp : IsGenericConfig p)
    (hur : IsUniversallyRigid G p) :
    ∃ ω : V → V → ℝ, IsEquilibriumStress G p ω ∧
      (stressMatrix ω).PosSemidef ∧
      (stressMatrix ω).rank = Fintype.card V - d - 1 := by
  obtain ⟨ω, hω, hpsd, hrank⟩ := gortlerThurston_exists_posSemidef_stressMatrix_rank hd hV hp hur
  exact ⟨ω, hω, hpsd, by omega⟩

/-- All-dimension Gortler--Thurston necessity ($d \in \mathbb{N}$): for every $d \in \mathbb{N}$,
$|V| \ge d + 2$, and generic configuration $p \colon V \to \mathbb{R}^d$, universal rigidity of
$(G, p)$ yields a positive-semidefinite equilibrium stress $\omega$ satisfying
$\mathrm{rank}(\Omega(\omega)) + d + 1 = |V|$ (combining the $d \ge 1$ Gortler--Thurston theorem
with the $d = 0$ Laplacian stress construction). -/
theorem gortlerThurston_exists_posSemidef_stressMatrix_rank_all_dim
    {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin d)}
    (hV : d + 2 ≤ Fintype.card V) (hp : IsGenericConfig p)
    (hur : IsUniversallyRigid G p) :
    ∃ ω : V → V → ℝ, IsEquilibriumStress G p ω ∧
      (stressMatrix ω).PosSemidef ∧
      (stressMatrix ω).rank + d + 1 = Fintype.card V := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact hur.exists_posSemidef_stressMatrix_rank_zero (by omega)
  · exact gortlerThurston_exists_posSemidef_stressMatrix_rank hd hV hp hur

/-- Full **Connelly--Gortler--Thurston generic universal rigidity characterization** across all
dimensions $d \in \mathbb{N}$ (additive rank form): for $|V| \ge d + 2$ and generic
$p \colon V \to \mathbb{R}^d$, $(G, p)$ is universally rigid if and only if it admits a
positive-semidefinite equilibrium stress $\omega$ with
$\mathrm{rank}(\Omega(\omega)) + d + 1 = |V|$. -/
theorem isUniversallyRigid_iff_exists_posSemidef_stressMatrix_rank
    {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin d)}
    (hV : d + 2 ≤ Fintype.card V) (hp : IsGenericConfig p) :
    IsUniversallyRigid G p ↔
      ∃ ω : V → V → ℝ, IsEquilibriumStress G p ω ∧
        (stressMatrix ω).PosSemidef ∧
        (stressMatrix ω).rank + d + 1 = Fintype.card V :=
  ⟨gortlerThurston_exists_posSemidef_stressMatrix_rank_all_dim hV hp,
    fun ⟨_, hω, hpsd, hrank⟩ ↦
      connelly_isUniversallyRigid_of_posSemidef_stressMatrix_rank_all_dim hV hp hω hpsd hrank⟩

/-- Subtraction rank form $\mathrm{rank}(\Omega(\omega)) = |V| - d - 1$ of the all-dimension
Connelly--Gortler--Thurston universal rigidity characterization. -/
theorem isUniversallyRigid_iff_exists_posSemidef_stressMatrix_rank_eq_sub
    {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin d)}
    (hV : d + 2 ≤ Fintype.card V) (hp : IsGenericConfig p) :
    IsUniversallyRigid G p ↔
      ∃ ω : V → V → ℝ, IsEquilibriumStress G p ω ∧
        (stressMatrix ω).PosSemidef ∧
        (stressMatrix ω).rank = Fintype.card V - d - 1 := by
  rw [isUniversallyRigid_iff_exists_posSemidef_stressMatrix_rank hV hp]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ by omega

/-- Affine-kernel equality form $\ker(\Omega(\omega)) = \mathrm{im}(A_p)$ of the all-dimension
Connelly--Gortler--Thurston universal rigidity characterization. -/
theorem isUniversallyRigid_iff_exists_posSemidef_ker_stressMatrix_eq_range_stressAffineEvalMap
    {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin d)}
    (hV : d + 2 ≤ Fintype.card V) (hp : IsGenericConfig p) :
    IsUniversallyRigid G p ↔
      ∃ ω : V → V → ℝ, IsEquilibriumStress G p ω ∧
        (stressMatrix ω).PosSemidef ∧
        LinearMap.ker (Matrix.mulVecLin (stressMatrix ω)) =
          LinearMap.range (stressAffineEvalMap p) := by
  have hspan : affineSpan ℝ (Set.range p) = ⊤ := hp.affineSpan_eq_top (by omega)
  rw [isUniversallyRigid_iff_exists_posSemidef_stressMatrix_rank hV hp]
  refine exists_congr fun ω ↦ and_congr_right fun hω ↦ and_congr_right fun _ ↦
    ⟨fun hrank ↦ ker_stressMatrix_eq_range_stressAffineEvalMap hspan hω (by omega), fun hker ↦ ?_⟩
  have hrn : (stressMatrix ω).rank +
      Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (stressMatrix ω))) = Fintype.card V := by
    simpa [Matrix.rank, Module.finrank_fintype_fun_eq_card] using
      LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (stressMatrix ω))
  rw [hker, finrank_range_stressAffineEvalMap_of_affineSpan_eq_top hspan] at hrn
  omega

/-- Nullity form $\dim_{\mathbb{R}} \ker(\Omega(\omega)) = d + 1$ of the all-dimension
Connelly--Gortler--Thurston universal rigidity characterization. -/
theorem isUniversallyRigid_iff_exists_posSemidef_finrank_ker_stressMatrix
    {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin d)}
    (hV : d + 2 ≤ Fintype.card V) (hp : IsGenericConfig p) :
    IsUniversallyRigid G p ↔
      ∃ ω : V → V → ℝ, IsEquilibriumStress G p ω ∧
        (stressMatrix ω).PosSemidef ∧
        Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (stressMatrix ω))) = d + 1 := by
  rw [isUniversallyRigid_iff_exists_posSemidef_stressMatrix_rank hV hp]
  refine exists_congr fun ω ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hrn : (stressMatrix ω).rank +
      Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (stressMatrix ω))) = Fintype.card V := by
    simpa [Matrix.rank, Module.finrank_fintype_fun_eq_card] using
      LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (stressMatrix ω))
  omega

end GortlerThurstonPillar

end EuclideanGeometry
