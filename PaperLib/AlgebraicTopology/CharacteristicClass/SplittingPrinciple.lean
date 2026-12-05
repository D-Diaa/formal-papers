module

public import PaperLib.AlgebraicTopology.CharacteristicClass.ChernPolynomial
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Topology.VectorBundle.Basic

import Mathlib.RingTheory.Polynomial.Vieta

/-!
# The Splitting Principle and Mod-$2$ Chern Reduction

This module develops scalar and diagonal transition cocycles and finite direct sums of topological
vector bundle cores, the Grothendieck–Borel–Hirzebruch algebraic splitting principle, and mod-$2$
Chern reduction together with characteristic-$2$ Frobenius polynomial squaring identities.

## Main declarations

- `IsScalarTransitionCocycle`, `IsLinearTransitionCocycle`, `diagTransition`,
  `IsDiagonalTransition`, `VectorBundleCore.pi`: scalar and linear Čech transition cocycles,
  coordinatewise diagonal transitions, and finite direct sums of `VectorBundleCore`s.
- `borelHirzebruchEval`, `formalChernPoly`, `reciprocalChernPoly`, `IsChernSplittingExtension`,
  `ChernSplitAlgebra`, `chernSplitRoots`, `borelHirzebruchEval_eq_of_aeval_chernSplitRoots_eq`:
  Borel–Hirzebruch symmetric evaluation, iterated `AdjoinRoot` projective-bundle splitting algebra,
  and universal splitting-principle identity reduction.
- `modTwoChernRoots`, `modTwo_chernClass`, `coeff_sq_two_mul_of_charTwo`,
  `coeff_sq_two_mul_add_one_of_charTwo`, `chernClass_sumElim_self_even`,
  `chernClass_sumElim_self_odd`: mod-$2$ Chern reduction and Frobenius squaring identities.
-/

public section

namespace AlgebraicTopology

section TransitionCocycles

variable {I B B' M : Type*} [Monoid M]

/-- Multiplicative Čech $1$-cocycle predicate for scalar transition families $\mu_{ij}(x) \in M$
over an indexed cover $U : I \to \mathcal{P}(B)$. -/
class IsScalarTransitionCocycle (U : I → Set B) (μ : I → I → B → M) : Prop where
  /-- Self-overlap normalization $\mu_{ii}(x) = 1$ on $U_i$. -/
  self : ∀ i, ∀ x ∈ U i, μ i i x = 1
  /-- Triple-overlap law $\mu_{ij}(x)\mu_{jk}(x) = \mu_{ik}(x)$ on $U_i \cap U_j \cap U_k$. -/
  comp : ∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, μ i j x * μ j k x = μ i k x

/-- Characterization of `IsScalarTransitionCocycle` by its self-overlap and triple-overlap
laws. -/
@[simp, grind =] lemma isScalarTransitionCocycle_iff (U : I → Set B) (μ : I → I → B → M) :
    IsScalarTransitionCocycle U μ ↔
      (∀ i, ∀ x ∈ U i, μ i i x = 1) ∧
        (∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, μ i j x * μ j k x = μ i k x) :=
  ⟨fun h ↦ ⟨h.self, h.comp⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

namespace IsScalarTransitionCocycle

variable {U : I → Set B} {μ : I → I → B → M}

/-- Right-inverse identity $\mu_{ij}(x)\mu_{ji}(x) = 1$ on $U_i \cap U_j$. -/
theorem mul_symm (hμ : IsScalarTransitionCocycle U μ) (i j : I) {x : B} (hx : x ∈ U i ∩ U j) :
    μ i j x * μ j i x = 1 := (hμ.comp i j i x ⟨hx, hx.1⟩).trans (hμ.self i x hx.1)

/-- Left-inverse identity $\mu_{ji}(x)\mu_{ij}(x) = 1$ on $U_i \cap U_j$. -/
theorem symm_mul (hμ : IsScalarTransitionCocycle U μ) (i j : I) {x : B} (hx : x ∈ U i ∩ U j) :
    μ j i x * μ i j x = 1 := hμ.mul_symm j i hx.symm

/-- Overlap unit in $M^\times$ induced by a scalar transition cocycle on $U_i \cap U_j$. -/
def units (hμ : IsScalarTransitionCocycle U μ) (i j : I) {x : B} (hx : x ∈ U i ∩ U j) : Mˣ where
  val := μ i j x
  inv := μ j i x
  val_inv := hμ.mul_symm i j hx
  inv_val := hμ.symm_mul i j hx

/-- Underlying monoid value of the overlap unit `hμ.units i j hx`. -/
@[simp, grind =] lemma units_val (hμ : IsScalarTransitionCocycle U μ) (i j : I) {x : B}
    (hx : x ∈ U i ∩ U j) : (hμ.units i j hx).val = μ i j x := (rfl)

/-- On a self-overlap $U_i$, the overlap unit `hμ.units i i` equals $1$. -/
@[simp, grind =] theorem units_self (hμ : IsScalarTransitionCocycle U μ) (i : I) {x : B}
    (hx : x ∈ U i) : hμ.units i i ⟨hx, hx⟩ = 1 := Units.ext (hμ.self i x hx)

/-- Triple-overlap multiplication law in $M^\times$. -/
theorem units_mul (hμ : IsScalarTransitionCocycle U μ) (i j k : I) {x : B}
    (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
    hμ.units i j ⟨hi, hj⟩ * hμ.units j k ⟨hj, hk⟩ = hμ.units i k ⟨hi, hk⟩ :=
  Units.ext (hμ.comp i j k x ⟨⟨hi, hj⟩, hk⟩)

/-- Pullback of a scalar transition cocycle along $f : B' \to B$. -/
theorem pullback (hμ : IsScalarTransitionCocycle U μ) (f : B' → B) :
    IsScalarTransitionCocycle (fun i ↦ f ⁻¹' U i) (fun i j x' ↦ μ i j (f x')) :=
  ⟨fun i x' hx' ↦ hμ.self i (f x') hx', fun i j k x' hx' ↦ hμ.comp i j k (f x') hx'⟩

end IsScalarTransitionCocycle

/-- The constant unit family satisfies `IsScalarTransitionCocycle` over any cover $U$. -/
theorem isScalarTransitionCocycle_one (U : I → Set B) :
    IsScalarTransitionCocycle U (fun _ _ _ ↦ (1 : M)) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ mul_one 1⟩

/-- Every rank-$1$ `VectorBundleCore` over $\mathbb{k}$ induces a scalar transition cocycle. -/
theorem _root_.VectorBundleCore.isScalarTransitionCocycle_coordChange {𝕜 B ι : Type*}
    [NontriviallyNormedField 𝕜] [TopologicalSpace B] (Z : VectorBundleCore 𝕜 B 𝕜 ι) :
    IsScalarTransitionCocycle Z.baseSet (fun i j x ↦ Z.coordChange j i x 1) := by
  refine ⟨fun i x hx ↦ Z.coordChange_self i x hx 1, fun i j k x hx ↦ ?_⟩
  have hlin : Z.coordChange j i x (Z.coordChange k j x 1) =
      Z.coordChange j i x 1 * Z.coordChange k j x 1 := by
    simpa [mul_comm] using (Z.coordChange j i x).map_smul (Z.coordChange k j x 1) (1 : 𝕜)
  exact hlin.symm.trans (Z.coordChange_comp k j i x ⟨⟨hx.2, hx.1.2⟩, hx.1.1⟩ 1)

/-- Čech $1$-cocycle predicate for linear transition families $g_{ij}(x) \in \mathrm{End}_K(V)$. -/
class IsLinearTransitionCocycle {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    (U : I → Set B) (g : I → I → B → (V →ₗ[K] V)) : Prop where
  /-- Self-overlap identity $g_{ii}(x) = \mathrm{id}_V$ on $U_i$. -/
  self : ∀ i, ∀ x ∈ U i, g i i x = LinearMap.id
  /-- Triple-overlap composition $g_{ij}(x) \circ g_{jk}(x) = g_{ik}(x)$ on $U_i \cap U_j \cap
  U_k$. -/
  comp : ∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, (g i j x).comp (g j k x) = g i k x

/-- Characterization of `IsLinearTransitionCocycle` by its self-overlap and triple-overlap
laws. -/
@[simp, grind =] lemma isLinearTransitionCocycle_iff {K V : Type*} [Semiring K] [AddCommMonoid V]
    [Module K V] (U : I → Set B) (g : I → I → B → (V →ₗ[K] V)) :
    IsLinearTransitionCocycle U g ↔
      (∀ i, ∀ x ∈ U i, g i i x = LinearMap.id) ∧
        (∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, (g i j x).comp (g j k x) = g i k x) :=
  ⟨fun h ↦ ⟨h.self, h.comp⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- The constant identity linear transition family satisfies `IsLinearTransitionCocycle`. -/
theorem isLinearTransitionCocycle_id {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    (U : I → Set B) : IsLinearTransitionCocycle U (fun _ _ _ ↦ (LinearMap.id : V →ₗ[K] V)) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ LinearMap.id_comp LinearMap.id⟩

/-- Every `VectorBundleCore` induces an `IsLinearTransitionCocycle` via `(coordChange j i x)`. -/
theorem _root_.VectorBundleCore.isLinearTransitionCocycle_coordChange {𝕜 B F ι : Type*}
    [NontriviallyNormedField 𝕜] [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (Z : VectorBundleCore 𝕜 B F ι) :
    IsLinearTransitionCocycle Z.baseSet (fun i j x ↦ (Z.coordChange j i x).toLinearMap) :=
  ⟨fun i x hx ↦ LinearMap.ext fun v ↦ Z.coordChange_self i x hx v,
   fun i j k x hx ↦ LinearMap.ext fun v ↦ Z.coordChange_comp k j i x ⟨⟨hx.2, hx.1.2⟩, hx.1.1⟩ v⟩

/-- Coordinatewise diagonal linear transition family $\mathrm{diag}(\mu)_{ij}(x)(v)_a =
\mu_a(i, j, x) v_a$ on $\alpha \to K$. -/
def diagTransition {K α : Type*} [CommSemiring K] (μ : α → I → I → B → K) :
    I → I → B → ((α → K) →ₗ[K] (α → K)) :=
  fun i j x ↦ LinearMap.piMap fun a ↦ LinearMap.mulLeft K (μ a i j x)

/-- Definitional unfolding of `diagTransition`. -/
lemma diagTransition_def {K α : Type*} [CommSemiring K] (μ : α → I → I → B → K) :
    diagTransition μ = fun i j x ↦ LinearMap.piMap fun a ↦ LinearMap.mulLeft K (μ a i j x) := (rfl)

/-- Coordinatewise evaluation of `diagTransition μ`. -/
@[simp, grind =] lemma diagTransition_apply {K α : Type*} [CommSemiring K]
    (μ : α → I → I → B → K) (i j : I) (x : B) (v : α → K) (a : α) :
    diagTransition μ i j x v a = μ a i j x * v a := (rfl)

/-- The diagonal transition associated to the constant $1$ scalar family is the identity. -/
@[simp, grind =] theorem diagTransition_one {K α : Type*} [CommSemiring K] :
    diagTransition (fun (_ : α) (_ _ : I) (_ : B) ↦ (1 : K)) = fun _ _ _ ↦ LinearMap.id := by
  ext i j x v a; simp

/-- Predicate asserting that a linear transition family on $\alpha \to K$ agrees on all binary
overlaps with `diagTransition μ` for some scalar family $\mu$. -/
def IsDiagonalTransition {K α : Type*} [CommSemiring K] (U : I → Set B)
    (g : I → I → B → ((α → K) →ₗ[K] (α → K))) : Prop :=
  ∃ μ : α → I → I → B → K, ∀ i j, ∀ x ∈ U i ∩ U j, g i j x = diagTransition μ i j x

/-- Definitional characterization of `IsDiagonalTransition`. -/
@[simp, grind =] lemma isDiagonalTransition_iff {K α : Type*} [CommSemiring K] (U : I → Set B)
    (g : I → I → B → ((α → K) →ₗ[K] (α → K))) :
    IsDiagonalTransition U g ↔
      ∃ μ : α → I → I → B → K, ∀ i j, ∀ x ∈ U i ∩ U j, g i j x = diagTransition μ i j x := Iff.rfl

/-- Every `diagTransition μ` satisfies `IsDiagonalTransition` over any cover $U$. -/
theorem isDiagonalTransition_diagTransition {K α : Type*} [CommSemiring K] (U : I → Set B)
    (μ : α → I → I → B → K) : IsDiagonalTransition U (diagTransition μ) :=
  ⟨μ, fun _ _ _ _ ↦ rfl⟩

/-- Factorwise characterization: `diagTransition μ` is a linear transition cocycle over $U$ if and
only if every scalar factor $\mu_a$ is a scalar transition cocycle over $U$. -/
theorem isLinearTransitionCocycle_diagTransition_iff {K α : Type*} [CommSemiring K]
    {U : I → Set B} {μ : α → I → I → B → K} :
    IsLinearTransitionCocycle U (diagTransition μ) ↔
      ∀ a : α, IsScalarTransitionCocycle U (μ a) := by
  classical
  rw [isLinearTransitionCocycle_iff]
  refine ⟨fun ⟨hself, hcomp⟩ a ↦ ⟨fun i x hx ↦ ?_, fun i j k x hx ↦ ?_⟩,
    fun h ↦ ⟨fun i x hx ↦ ?_, fun i j k x hx ↦ ?_⟩⟩
  · simpa using congrFun (DFunLike.congr_fun (hself i x hx) (Pi.single a 1)) a
  · simpa [mul_assoc] using congrFun (DFunLike.congr_fun (hcomp i j k x hx) (Pi.single a 1)) a
  · ext v a; simp [(h a).self i x hx]
  · ext v a; simp [← mul_assoc, (h a).comp i j k x hx]

end TransitionCocycles

end AlgebraicTopology

namespace VectorBundleCore

section DirectSumCore

variable {𝕜 B α : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B] [Fintype α]

/-- Finite direct sum $\bigoplus_{a \in \alpha} Z_a$ of a family of `VectorBundleCore`s over $B$
with intersection charts $\bigcap_{a \in \alpha} U_{a, i_a}$ and block-diagonal coordinate changes
`ContinuousLinearMap.piMap`. -/
def pi {E : α → Type*} {ι : α → Type*} [∀ a, NormedAddCommGroup (E a)] [∀ a, NormedSpace 𝕜 (E a)]
    (Z : ∀ a : α, VectorBundleCore 𝕜 B (E a) (ι a)) :
    VectorBundleCore 𝕜 B (∀ a : α, E a) (∀ a : α, ι a) where
  baseSet idx := ⋂ a : α, (Z a).baseSet (idx a)
  isOpen_baseSet idx := isOpen_iInter_of_finite fun a ↦ (Z a).isOpen_baseSet (idx a)
  indexAt x a := (Z a).indexAt x
  mem_baseSet_at x := Set.mem_iInter.mpr fun a ↦ (Z a).mem_baseSet_at x
  coordChange idx₁ idx₂ x :=
    ContinuousLinearMap.piMap fun a ↦ (Z a).coordChange (idx₁ a) (idx₂ a) x
  coordChange_self idx x hx v := funext fun a ↦
    (Z a).coordChange_self (idx a) x (Set.mem_iInter.mp hx a) (v a)
  continuousOn_coordChange idx₁ idx₂ := by
    refine (ContinuousLinearMap.piEquivL 𝕜 (∀ a, E a) E).continuous.comp_continuousOn ?_
    refine continuousOn_pi.mpr fun a ↦ ?_
    refine (((Z a).continuousOn_coordChange (idx₁ a) (idx₂ a)).mono ?_).clm_comp continuousOn_const
    exact fun x (hx : x ∈ (⋂ b, (Z b).baseSet (idx₁ b)) ∩ ⋂ b, (Z b).baseSet (idx₂ b)) ↦
      ⟨Set.mem_iInter.mp hx.1 a, Set.mem_iInter.mp hx.2 a⟩
  coordChange_comp idx₁ idx₂ idx₃ x hx v := funext fun a ↦
    (Z a).coordChange_comp (idx₁ a) (idx₂ a) (idx₃ a) x
      ⟨⟨Set.mem_iInter.mp hx.1.1 a, Set.mem_iInter.mp hx.1.2 a⟩, Set.mem_iInter.mp hx.2 a⟩ (v a)

/-- The chart base set of `VectorBundleCore.pi Z` at `idx` is the intersection of component base
sets. -/
@[grind =] lemma pi_baseSet {E : α → Type*} {ι : α → Type*} [∀ a, NormedAddCommGroup (E a)]
    [∀ a, NormedSpace 𝕜 (E a)] (Z : ∀ a : α, VectorBundleCore 𝕜 B (E a) (ι a))
    (idx : ∀ a : α, ι a) : (VectorBundleCore.pi Z).baseSet idx = ⋂ a : α, (Z a).baseSet (idx a) :=
  (rfl)

/-- The preferred chart index of `VectorBundleCore.pi Z` at `x` is given componentwise by
`(Z a).indexAt x`. -/
@[simp, grind =] lemma pi_indexAt {E : α → Type*} {ι : α → Type*} [∀ a, NormedAddCommGroup (E a)]
    [∀ a, NormedSpace 𝕜 (E a)] (Z : ∀ a : α, VectorBundleCore 𝕜 B (E a) (ι a)) (x : B) (a : α) :
    (VectorBundleCore.pi Z).indexAt x a = (Z a).indexAt x := (rfl)

/-- Coordinate change of `VectorBundleCore.pi Z` acts componentwise on fibers. -/
@[simp, grind =] lemma pi_coordChange_apply {E : α → Type*} {ι : α → Type*}
    [∀ a, NormedAddCommGroup (E a)] [∀ a, NormedSpace 𝕜 (E a)]
    (Z : ∀ a : α, VectorBundleCore 𝕜 B (E a) (ι a)) (idx₁ idx₂ : ∀ a : α, ι a) (x : B)
    (v : ∀ a : α, E a) (a : α) :
    (VectorBundleCore.pi Z).coordChange idx₁ idx₂ x v a =
      (Z a).coordChange (idx₁ a) (idx₂ a) x (v a) := (rfl)

/-- The direct sum of finitely many rank-$1$ `VectorBundleCore`s has coordinatewise diagonal
linear transition cocycle. -/
theorem pi_line_coordChange_eq_diagTransition {ι : Type*} (L : α → VectorBundleCore 𝕜 B 𝕜 ι) :
    (fun idx₁ idx₂ x ↦ ((VectorBundleCore.pi L).coordChange idx₂ idx₁ x).toLinearMap) =
      AlgebraicTopology.diagTransition
        (fun a idx₁ idx₂ x ↦ (L a).coordChange (idx₂ a) (idx₁ a) x 1) := by
  ext idx₁ idx₂ x v a
  simp only [ContinuousLinearMap.coe_coe, pi_coordChange_apply,
    AlgebraicTopology.diagTransition_apply]
  simpa [mul_comm] using ((L a).coordChange (idx₂ a) (idx₁ a) x).map_smul (v a) (1 : 𝕜)

/-- Every finite direct sum of rank-$1$ `VectorBundleCore`s satisfies `IsDiagonalTransition`. -/
theorem isDiagonalTransition_pi_line {ι : Type*} (L : α → VectorBundleCore 𝕜 B 𝕜 ι) :
    AlgebraicTopology.IsDiagonalTransition (VectorBundleCore.pi L).baseSet
      (fun idx₁ idx₂ x ↦ ((VectorBundleCore.pi L).coordChange idx₂ idx₁ x).toLinearMap) := by
  rw [pi_line_coordChange_eq_diagTransition]
  exact AlgebraicTopology.isDiagonalTransition_diagTransition _ _

end DirectSumCore

end VectorBundleCore

namespace AlgebraicTopology

section MobiusAndShearWitnesses

/-- Trivial `VectorBundleCore` with universal open charts and identity transitions. -/
def trivialVectorBundleCore (𝕜 B F ι : Type*) [NontriviallyNormedField 𝕜] [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [Inhabited ι] : VectorBundleCore 𝕜 B F ι where
  baseSet _ := Set.univ
  isOpen_baseSet _ := isOpen_univ
  indexAt _ := default
  mem_baseSet_at _ := Set.mem_univ _
  coordChange _ _ _ := ContinuousLinearMap.id 𝕜 F
  coordChange_self _ _ _ _ := rfl
  continuousOn_coordChange _ _ := continuousOn_const
  coordChange_comp _ _ _ _ _ _ := rfl

/-- Two-chart punctured open cover of `Circle` ($S^1$): $U_0 = S^1 \setminus \{1\}$ and
$U_1 = S^1 \setminus \{-1\}$. -/
def circlePuncturedSet (i : Fin 2) : Set Circle :=
  if i = 0 then {z : Circle | (z : ℂ) ≠ 1} else {z : Circle | (z : ℂ) ≠ -1}

private lemma circle_im_ne_zero_of_mem_inter {i j : Fin 2} (hij : i ≠ j) {z : Circle}
    (hz : z ∈ circlePuncturedSet i ∩ circlePuncturedSet j) : (z : ℂ).im ≠ 0 := by
  have hz01 : z ∈ circlePuncturedSet 0 ∩ circlePuncturedSet 1 := by
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | exact hz | exact hz.symm
  intro him
  have hsq : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := Circle.normSq_coe z
  rw [him, mul_zero, add_zero, ← sq] at hsq
  rcases sq_eq_one_iff.mp hsq with hre | hre
  · exact hz01.1 (Complex.ext hre him)
  · exact hz01.2 (Complex.ext hre (by simpa using him))

/-- Real rank-$1$ Möbius `VectorBundleCore` over `Circle` ($S^1$), twisting by $-1$ on the lower
open semicircle $\mathrm{Im}(z) < 0$. -/
noncomputable def mobiusCircleCore : VectorBundleCore ℝ Circle ℝ (Fin 2) where
  baseSet := circlePuncturedSet
  isOpen_baseSet i := by
    fin_cases i <;> exact isOpen_compl_singleton.preimage continuous_subtype_val
  indexAt z := if (z : ℂ) = 1 then 1 else 0
  mem_baseSet_at z := by
    by_cases h : (z : ℂ) = 1
    · simp [circlePuncturedSet, h]; norm_num
    · simp [circlePuncturedSet, h]
  coordChange i j z :=
    if i ≠ j ∧ (z : ℂ).im < 0 then -ContinuousLinearMap.id ℝ ℝ else ContinuousLinearMap.id ℝ ℝ
  coordChange_self i z _ v := by simp
  continuousOn_coordChange i j := by
    by_cases hij : i = j
    · subst hij; simp [continuousOn_const]
    · refine continuousOn_of_locally_continuousOn fun z hz ↦ ?_
      rcases lt_or_gt_of_ne (circle_im_ne_zero_of_mem_inter hij hz) with hlt | hgt
      · refine ⟨{w : Circle | (w : ℂ).im < 0},
          isOpen_lt (Complex.continuous_im.comp continuous_subtype_val) continuous_const, hlt,
          (continuousOn_const (c := -ContinuousLinearMap.id ℝ ℝ)).congr fun w hw ↦ ?_⟩
        simp [hij, show (w : ℂ).im < 0 from hw.2]
      · refine ⟨{w : Circle | 0 < (w : ℂ).im},
          isOpen_lt continuous_const (Complex.continuous_im.comp continuous_subtype_val), hgt,
          (continuousOn_const (c := ContinuousLinearMap.id ℝ ℝ)).congr fun w hw ↦ ?_⟩
        simp [hij, not_lt_of_gt (show 0 < (w : ℂ).im from hw.2)]
  coordChange_comp i j k z _ v := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> by_cases h : (z : ℂ).im < 0 <;> simp [h]

/-- Scalar transition cocycle on `Circle` extracted from `mobiusCircleCore`. -/
noncomputable def mobiusScalarCocycle (i j : Fin 2) (z : Circle) : ℝ :=
  mobiusCircleCore.coordChange j i z 1

/-- `mobiusScalarCocycle` satisfies `IsScalarTransitionCocycle` over `circlePuncturedSet`. -/
theorem isScalarTransitionCocycle_mobiusScalarCocycle :
    IsScalarTransitionCocycle circlePuncturedSet mobiusScalarCocycle :=
  mobiusCircleCore.isScalarTransitionCocycle_coordChange

private noncomputable def circleSouthPoint : Circle := Circle.exp (-Real.pi / 2)

private lemma mobiusCircleCore_coordChange_south :
    mobiusCircleCore.coordChange 1 0 circleSouthPoint = -ContinuousLinearMap.id ℝ ℝ := by
  have him : (circleSouthPoint : ℂ).im < 0 := by
    rw [circleSouthPoint, Circle.coe_exp, show ((-Real.pi / 2 : ℝ) : ℂ) * Complex.I =
      (-(Real.pi / 2) : ℝ) * Complex.I by push_cast; ring, Complex.exp_mul_I]; simp
  simp [mobiusCircleCore, him]

/-- `mobiusScalarCocycle` evaluates to $-1$ at `(0, 1, circleSouthPoint)` and is non-unit. -/
theorem mobiusScalarCocycle_ne_one : mobiusScalarCocycle ≠ fun _ _ _ ↦ (1 : ℝ) := by
  intro h
  have heq := congrArg (fun f : Fin 2 → Fin 2 → Circle → ℝ ↦ f 0 1 circleSouthPoint) h
  dsimp [mobiusScalarCocycle] at heq
  rw [mobiusCircleCore_coordChange_south] at heq; norm_num at heq

/-- Non-vacuity witness: non-unit scalar transition cocycle on `Circle`. -/
theorem exists_isScalarTransitionCocycle : ∃ μ : Fin 2 → Fin 2 → Circle → ℝ,
      μ ≠ (fun _ _ _ ↦ 1) ∧ IsScalarTransitionCocycle circlePuncturedSet μ :=
  ⟨mobiusScalarCocycle, mobiusScalarCocycle_ne_one, isScalarTransitionCocycle_mobiusScalarCocycle⟩

/-- Non-tautology witness: the identically zero family on `Circle` fails
`IsScalarTransitionCocycle`. -/
theorem exists_not_isScalarTransitionCocycle :
    ∃ μ : Fin 2 → Fin 2 → Circle → ℝ, ¬ IsScalarTransitionCocycle circlePuncturedSet μ := by
  refine ⟨fun _ _ _ ↦ 0, fun h ↦ zero_ne_one (h.self 0 (-1 : Circle) ?_)⟩
  simp [circlePuncturedSet]; norm_num

/-- Split rank-$2$ Möbius-plus-trivial `VectorBundleCore` over `Circle`. -/
noncomputable def mobiusSplitCore : VectorBundleCore ℝ Circle (Fin 2 → ℝ) (Fin 2 → Fin 2) :=
  VectorBundleCore.pi fun a : Fin 2 ↦
    if a = 0 then mobiusCircleCore else trivialVectorBundleCore ℝ Circle ℝ (Fin 2)

/-- `mobiusSplitCore` acts nontrivially at `circleSouthPoint`. -/
theorem mobiusSplitCore_ne_trivial :
    mobiusSplitCore ≠ trivialVectorBundleCore ℝ Circle (Fin 2 → ℝ) (Fin 2 → Fin 2) := by
  intro h
  have heq : mobiusSplitCore.coordChange (fun _ ↦ 1) (fun _ ↦ 0) circleSouthPoint (fun _ ↦ 1) 0 =
      (trivialVectorBundleCore ℝ Circle (Fin 2 → ℝ) (Fin 2 → Fin 2)).coordChange
        (fun _ ↦ 1) (fun _ ↦ 0) circleSouthPoint (fun _ ↦ 1) 0 := by rw [h]
  dsimp [mobiusSplitCore, trivialVectorBundleCore] at heq
  rw [VectorBundleCore.pi_coordChange_apply] at heq
  dsimp at heq; rw [mobiusCircleCore_coordChange_south] at heq; norm_num at heq

/-- Positive witness: `mobiusSplitCore` induces a non-identity diagonal `IsLinearTransitionCocycle`
over `Circle`. -/
theorem exists_isDiagonalTransition_cocycle :
    ∃ g : (Fin 2 → Fin 2) → (Fin 2 → Fin 2) → Circle → ((Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)),
      g ≠ (fun _ _ _ ↦ LinearMap.id) ∧
        IsLinearTransitionCocycle mobiusSplitCore.baseSet g ∧
        IsDiagonalTransition mobiusSplitCore.baseSet g := by
  refine ⟨fun idx₁ idx₂ z ↦ (mobiusSplitCore.coordChange idx₂ idx₁ z).toLinearMap, fun h ↦ ?_,
    mobiusSplitCore.isLinearTransitionCocycle_coordChange,
    VectorBundleCore.isDiagonalTransition_pi_line _⟩
  have heq := congrFun (DFunLike.congr_fun
    (congrArg (fun f : (Fin 2 → Fin 2) → (Fin 2 → Fin 2) → Circle →
      ((Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) ↦ f (fun _ ↦ 0) (fun _ ↦ 1) circleSouthPoint) h)
      (fun _ ↦ 1)) 0
  dsimp [mobiusSplitCore] at heq
  rw [VectorBundleCore.pi_coordChange_apply] at heq
  dsimp at heq; rw [mobiusCircleCore_coordChange_south] at heq; norm_num at heq

/-- Off-diagonal integer shear transition $(v_0, v_1) \mapsto (v_0 + (i - j)v_1, v_1)$ on
$\mathrm{Fin}\,2 \to \mathbb{Z}$. -/
def intShearTransition (i j _ : ℤ) : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) :=
  LinearMap.pi fun k : Fin 2 ↦
    if k = 0 then LinearMap.proj 0 + (i - j) • LinearMap.proj 1 else LinearMap.proj 1

/-- Coordinatewise evaluation of `intShearTransition`. -/
@[simp, grind =] lemma intShearTransition_apply (i j x : ℤ) (v : Fin 2 → ℤ) (k : Fin 2) :
    intShearTransition i j x v k = if k = 0 then v 0 + (i - j) * v 1 else v 1 := by
  by_cases hk : k = 0 <;> simp [intShearTransition, hk]

/-- `intShearTransition` is a linear transition cocycle on $\mathrm{Fin}\,2 \to \mathbb{Z}$. -/
theorem isLinearTransitionCocycle_intShearTransition :
    IsLinearTransitionCocycle (fun _ : ℤ ↦ (Set.univ : Set ℤ)) intShearTransition := by
  refine ⟨fun i x _ ↦ ?_, fun i j k x _ ↦ ?_⟩
  · ext v a; fin_cases a <;> simp
  · ext v a; fin_cases a
    · simp; ring
    · simp

/-- `intShearTransition` mixes coordinates and fails `IsDiagonalTransition`. -/
theorem not_isDiagonalTransition_intShearTransition :
    ¬ IsDiagonalTransition (fun _ : ℤ ↦ (Set.univ : Set ℤ)) intShearTransition := by
  rintro ⟨μ, hμ⟩
  have heval := congrFun (DFunLike.congr_fun
    (hμ 1 0 0 ⟨Set.mem_univ 0, Set.mem_univ 0⟩) ![0, 1]) 0
  simp at heval

/-- Negative witness: a genuine `IsLinearTransitionCocycle` failing `IsDiagonalTransition`. -/
theorem exists_not_isDiagonalTransition_cocycle : ∃ g : ℤ → ℤ → ℤ → ((Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ)),
      IsLinearTransitionCocycle (fun _ : ℤ ↦ (Set.univ : Set ℤ)) g ∧
        ¬ IsDiagonalTransition (fun _ : ℤ ↦ (Set.univ : Set ℤ)) g :=
  ⟨intShearTransition, isLinearTransitionCocycle_intShearTransition,
    not_isDiagonalTransition_intShearTransition⟩

/-- Non-tautology witness: on the nontrivial $\mathbb{Z}$-module $\mathrm{Fin}\,2 \to \mathbb{Z}$,
the family $g_{ij} = \mathrm{id}$ for $i = j$ and $g_{ij} = 2\,\mathrm{id}$ for $i \neq j$
satisfies self-overlap normalization but fails cocycle composition, hence fails
`IsLinearTransitionCocycle`. -/
theorem not_isLinearTransitionCocycle_two_smul :
    ¬ IsLinearTransitionCocycle (fun _ : Fin 2 ↦ (Set.univ : Set ℤ))
      (fun i j _ ↦ if i = j then (LinearMap.id : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ))
        else (2 : ℤ) • LinearMap.id) := by
  intro h
  have hcomp := h.comp 0 1 0 0 ⟨⟨Set.mem_univ 0, Set.mem_univ 0⟩, Set.mem_univ 0⟩
  have heval := congrFun (DFunLike.congr_fun hcomp (fun _ ↦ 1)) 0
  simp at heval

end MobiusAndShearWitnesses

section GrothendieckSplittingPrinciple

open Polynomial

universe u

/-- Universal Borel–Hirzebruch $R$-algebra evaluation of symmetric polynomials in $n$ variables on
formal Chern classes $c : \mathrm{Fin}\,n \to A$ via `(MvPolynomial.esymmAlgEquiv ...).symm`. -/
noncomputable def borelHirzebruchEval {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {n : ℕ} (c : Fin n → A) : MvPolynomial.symmetricSubalgebra (Fin n) R →ₐ[R] A :=
  (MvPolynomial.aeval c).comp (MvPolynomial.esymmAlgEquiv (Fin n) R (Fintype.card_fin n)).symm

/-- Definitional unfolding of `borelHirzebruchEval`. -/
lemma borelHirzebruchEval_def {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {n : ℕ} (c : Fin n → A) :
    borelHirzebruchEval (R := R) c =
      (MvPolynomial.aeval c).comp
        (MvPolynomial.esymmAlgEquiv (Fin n) R (Fintype.card_fin n)).symm := (rfl)

/-- `borelHirzebruchEval c` sends $e_{k+1}$ to $c_k$ ($0 \le k < n$). -/
@[simp, grind =] theorem borelHirzebruchEval_esymm {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {n : ℕ} (c : Fin n → A) (k : Fin n) :
    borelHirzebruchEval (R := R) c
      ⟨MvPolynomial.esymm (Fin n) R (k.val + 1),
        MvPolynomial.esymm_isSymmetric (Fin n) R (k.val + 1)⟩ = c k := by
  simp [borelHirzebruchEval_def, MvPolynomial.esymmAlgEquiv_symm_apply]

/-- When $c_k = c_{k+1}(x)$ arises from splitting roots $x : \mathrm{Fin}\,n \to A$,
`borelHirzebruchEval` coincides with `MvPolynomial.aeval x`. -/
theorem borelHirzebruchEval_chernClass {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {n : ℕ} (x : Fin n → A) (Φ : MvPolynomial.symmetricSubalgebra (Fin n) R) :
    borelHirzebruchEval (R := R) (fun k : Fin n ↦ chernClass x (k.val + 1)) Φ =
      MvPolynomial.aeval x Φ.val := by
  rw [borelHirzebruchEval_def, AlgHom.comp_apply]
  conv_rhs =>
    rw [← (MvPolynomial.esymmAlgEquiv (Fin n) R (Fintype.card_fin n)).apply_symm_apply Φ]
  rw [MvPolynomial.esymmAlgEquiv_apply, MvPolynomial.esymmAlgHom_apply]
  have hhom : MvPolynomial.aeval (fun k : Fin n ↦ chernClass x (k.val + 1)) =
      (MvPolynomial.aeval x).comp
        (MvPolynomial.aeval fun i : Fin n ↦ MvPolynomial.esymm (Fin n) R (i.val + 1)) := by
    ext k; simp [chernClass_eq_aeval_esymm (R₀ := R)]
  exact DFunLike.congr_fun hhom
    ((MvPolynomial.esymmAlgEquiv (Fin n) R (Fintype.card_fin n)).symm Φ)

/-- Naturality of `borelHirzebruchEval` along any $R$-algebra homomorphism $f : A \toₐ[R] B$. -/
theorem algHom_borelHirzebruchEval {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] {n : ℕ} (f : A →ₐ[R] B) (c : Fin n → A)
    (Φ : MvPolynomial.symmetricSubalgebra (Fin n) R) :
    f (borelHirzebruchEval (R := R) c Φ) = borelHirzebruchEval (R := R) (f ∘ c) Φ := by
  rw [borelHirzebruchEval_def, borelHirzebruchEval_def, AlgHom.comp_apply, AlgHom.comp_apply,
    ← AlgHom.comp_apply f]
  congr 1; ext k; simp

/-- Naturality of `borelHirzebruchEval` over $\mathbb{Z}$ along any ring homomorphism. -/
theorem ringHom_borelHirzebruchEval {A B : Type*} [CommRing A] [CommRing B] {n : ℕ}
    (f : A →+* B) (c : Fin n → A) (Φ : MvPolynomial.symmetricSubalgebra (Fin n) ℤ) :
    f (borelHirzebruchEval (R := ℤ) c Φ) = borelHirzebruchEval (R := ℤ) (f ∘ c) Φ :=
  algHom_borelHirzebruchEval f.toIntAlgHom c Φ

/-- Formal total Chern polynomial $C_c(t) = 1 + \sum_{k=0}^{n-1} c_k t^{k+1} \in A[t]$. -/
noncomputable def formalChernPoly {A : Type*} [CommSemiring A] {n : ℕ} (c : Fin n → A) :
    Polynomial A := 1 + ∑ k : Fin n, C (c k) * X ^ (k.val + 1)

/-- Definitional unfolding of `formalChernPoly`. -/
lemma formalChernPoly_def {A : Type*} [CommSemiring A] {n : ℕ} (c : Fin n → A) :
    formalChernPoly c = 1 + ∑ k : Fin n, C (c k) * X ^ (k.val + 1) := (rfl)

/-- The constant term of `formalChernPoly c` is $1$. -/
@[simp, grind =] lemma formalChernPoly_coeff_zero {A : Type*} [CommSemiring A] {n : ℕ}
    (c : Fin n → A) : (formalChernPoly c).coeff 0 = 1 := by simp [formalChernPoly_def]

/-- The degree-$(k + 1)$ coefficient of `formalChernPoly c` is $c_k$. -/
@[simp, grind =] lemma formalChernPoly_coeff_succ {A : Type*} [CommSemiring A] {n : ℕ}
    (c : Fin n → A) (k : Fin n) : (formalChernPoly c).coeff (k.val + 1) = c k := by
  rw [formalChernPoly_def, coeff_add, coeff_one, ite_eq_right_iff.mpr (by omega), zero_add,
    finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single k]
  · simp
  · exact fun m _ hmk ↦ ite_eq_right_iff.mpr fun hval ↦ (hmk (Fin.ext (by omega))).elim
  · exact fun hk ↦ (hk (Finset.mem_univ k)).elim

/-- Coefficients of `formalChernPoly c` vanish in degrees strictly exceeding $n$. -/
lemma formalChernPoly_coeff_of_gt {A : Type*} [CommSemiring A] {n : ℕ} (c : Fin n → A)
    {m : ℕ} (hm : n < m) : (formalChernPoly c).coeff m = 0 := by
  rw [formalChernPoly_def, coeff_add, coeff_one, ite_eq_right_iff.mpr (by omega), zero_add,
    finsetSum_coeff]
  exact Finset.sum_eq_zero fun k _ ↦ by
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr (by omega), mul_zero]

/-- On Chern classes of splitting roots $x$, `formalChernPoly` recovers `totalChernPoly x`. -/
theorem formalChernPoly_chernClass {A : Type*} [CommSemiring A] {n : ℕ} (x : Fin n → A) :
    formalChernPoly (fun k : Fin n ↦ chernClass x (k.val + 1)) = totalChernPoly x := by
  ext m
  cases m with
  | zero => rw [formalChernPoly_coeff_zero, ← chernClass_def, chernClass_zero]
  | succ d =>
    by_cases hd : d < n
    · exact (formalChernPoly_coeff_succ _ ⟨d, hd⟩).trans (chernClass_def x (d + 1))
    · have hgt : n < d + 1 := by omega
      rw [formalChernPoly_coeff_of_gt _ hgt, ← chernClass_def,
        chernClass_eq_zero_of_card_lt x (by simpa using hgt)]

/-- Reciprocal monic polynomial $Q_c(u) = u^n + \sum_{k=0}^{n-1} c_k u^{n-1-k} \in A[u]$. -/
noncomputable def reciprocalChernPoly {A : Type*} [CommRing A] {n : ℕ} (c : Fin n → A) :
    Polynomial A := X ^ n + ∑ k : Fin n, C (c k) * X ^ (n - 1 - k.val)

/-- Definitional unfolding of `reciprocalChernPoly`. -/
lemma reciprocalChernPoly_def {A : Type*} [CommRing A] {n : ℕ} (c : Fin n → A) :
    reciprocalChernPoly c = X ^ n + ∑ k : Fin n, C (c k) * X ^ (n - 1 - k.val) := (rfl)

private lemma coeff_reciprocalChernPoly_sub {A : Type*} [CommRing A] {n : ℕ} (c : Fin n → A)
    (k : Fin n) : (reciprocalChernPoly c).coeff (n - 1 - k.val) = c k := by
  rw [reciprocalChernPoly_def, coeff_add, coeff_X_pow, ite_eq_right_iff.mpr (by omega), zero_add,
    finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single k]
  · simp
  · exact fun m _ hmk ↦ ite_eq_right_iff.mpr fun hsub ↦ (hmk (Fin.ext (by omega))).elim
  · exact fun hk ↦ (hk (Finset.mem_univ k)).elim

private lemma degree_sum_reciprocalChernPoly_lt {A : Type*} [CommRing A] {n : ℕ}
    (c : Fin n → A) : (∑ k : Fin n, C (c k) * X ^ (n - 1 - k.val)).degree < (n : WithBot ℕ) := by
  have hlt : ∀ s : Finset (Fin n),
      (∑ k ∈ s, C (c k) * X ^ (n - 1 - k.val)).degree < (n : WithBot ℕ) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp only [Finset.sum_empty, degree_zero]; exact WithBot.bot_lt_coe n
    | insert k s hk ih =>
      rw [Finset.sum_insert hk]
      have hkn : n - 1 - k.val < n := by have := k.isLt; omega
      exact (degree_add_le _ _).trans_lt (max_lt
        ((degree_C_mul_X_pow_le (n - 1 - k.val) (c k)).trans_lt (Nat.cast_lt.mpr hkn)) ih)
  exact hlt Finset.univ

/-- `reciprocalChernPoly c` is monic for every $c : \mathrm{Fin}\,n \to A$. -/
theorem monic_reciprocalChernPoly {A : Type*} [CommRing A] {n : ℕ} (c : Fin n → A) :
    (reciprocalChernPoly c).Monic := by
  cases subsingleton_or_nontrivial A with
  | inl _ => exact Subsingleton.elim _ 1
  | inr _ => exact monic_X_pow_add (degree_sum_reciprocalChernPoly_lt c)

private lemma natDegree_reciprocalChernPoly {A : Type*} [CommRing A] [Nontrivial A] {n : ℕ}
    (c : Fin n → A) : (reciprocalChernPoly c).natDegree = n := by
  apply natDegree_eq_of_degree_eq_some
  rw [reciprocalChernPoly_def, degree_add_eq_left_of_degree_lt]
  · exact degree_X_pow n
  · rw [degree_X_pow]; exact degree_sum_reciprocalChernPoly_lt c

/-- Typeclass asserting that a commutative $A$-algebra $S$ with roots $x : \mathrm{Fin}\,n \to S$
is a Chern splitting extension of $(A, c)$: `algebraMap A S` is injective and `totalChernPoly x`
equals `(formalChernPoly c).map (algebraMap A S)`. -/
class IsChernSplittingExtension {A : Type*} [CommRing A] {n : ℕ} (c : Fin n → A)
    (S : Type*) [CommRing S] [Algebra A S] (x : Fin n → S) : Prop where
  /-- Injectivity of `algebraMap A S`. -/
  algebraMap_injective : Function.Injective (algebraMap A S)
  /-- Complete linear factorization $\prod_i (1 + x_i t) = C_{\iota(c)}(t)$ in $S[t]$. -/
  totalChernPoly_eq : totalChernPoly x = (formalChernPoly c).map (algebraMap A S)

/-- Characterization of `IsChernSplittingExtension` by injectivity of `algebraMap A S` and the
linear factorization of `formalChernPoly c`. -/
@[simp, grind =] lemma isChernSplittingExtension_iff {A : Type*} [CommRing A] {n : ℕ}
    (c : Fin n → A) (S : Type*) [CommRing S] [Algebra A S] (x : Fin n → S) :
    IsChernSplittingExtension c S x ↔
      Function.Injective (algebraMap A S) ∧
        totalChernPoly x = (formalChernPoly c).map (algebraMap A S) :=
  ⟨fun h ↦ ⟨h.algebraMap_injective, h.totalChernPoly_eq⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

namespace IsChernSplittingExtension

variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S] {n : ℕ}
  {c : Fin n → A} {x : Fin n → S}

/-- In a Chern splitting extension, $c_{k+1}(x) = \iota_{A,S}(c_k)$. -/
theorem chernClass_eq_algebraMap [IsChernSplittingExtension c S x] (k : Fin n) :
    chernClass x (k.val + 1) = algebraMap A S (c k) := by
  rw [chernClass_def, IsChernSplittingExtension.totalChernPoly_eq (c := c),
    coeff_map, formalChernPoly_coeff_succ]

/-- Pulling back `borelHirzebruchEval c Φ` into $S$ evaluates $\Phi$ at the splitting roots $x$. -/
theorem algebraMap_borelHirzebruchEval {R : Type*} [CommRing R] [Algebra R A] [Algebra R S]
    [IsScalarTower R A S] [IsChernSplittingExtension c S x]
    (Φ : MvPolynomial.symmetricSubalgebra (Fin n) R) :
    algebraMap A S (borelHirzebruchEval (R := R) c Φ) = MvPolynomial.aeval x Φ.val := by
  have hcomp : (IsScalarTower.toAlgHom R A S ∘ c) =
      fun k : Fin n ↦ chernClass x (k.val + 1) := by
    ext k; exact (chernClass_eq_algebraMap (c := c) (S := S) (x := x) k).symm
  calc algebraMap A S (borelHirzebruchEval (R := R) c Φ)
    _ = IsScalarTower.toAlgHom R A S (borelHirzebruchEval (R := R) c Φ) := (rfl)
    _ = borelHirzebruchEval (R := R) (IsScalarTower.toAlgHom R A S ∘ c) Φ :=
        algHom_borelHirzebruchEval (IsScalarTower.toAlgHom R A S) c Φ
    _ = borelHirzebruchEval (R := R) (fun k : Fin n ↦ chernClass x (k.val + 1)) Φ := by rw [hcomp]
    _ = MvPolynomial.aeval x Φ.val := borelHirzebruchEval_chernClass x Φ

/-- **Splitting Principle Identity Reduction**: if $\Phi(x) = \Psi(x)$ in any Chern splitting
extension $(S, x)$ of $(A, c)$, then $\mathrm{ev}_c(\Phi) = \mathrm{ev}_c(\Psi)$ in $A$. -/
theorem borelHirzebruchEval_eq_of_aeval_eq {R : Type*} [CommRing R] [Algebra R A] [Algebra R S]
    [IsScalarTower R A S] [IsChernSplittingExtension c S x]
    {Φ Ψ : MvPolynomial.symmetricSubalgebra (Fin n) R}
    (h : MvPolynomial.aeval x Φ.val = MvPolynomial.aeval x Ψ.val) :
    borelHirzebruchEval (R := R) c Φ = borelHirzebruchEval (R := R) c Ψ :=
  IsChernSplittingExtension.algebraMap_injective (c := c) (S := S) (x := x)
    ((algebraMap_borelHirzebruchEval (c := c) (x := x) Φ).trans
      (h.trans (algebraMap_borelHirzebruchEval (c := c) (x := x) Ψ).symm))

end IsChernSplittingExtension

/-- Single monic division step dividing $p$ by $X + C(-\mathrm{root}\,p)$ in
$(\mathrm{AdjoinRoot}\,p)[X]$. -/
noncomputable def stepSplitPoly {A : Type u} [CommRing A] (p : Polynomial A) :
    Polynomial (AdjoinRoot p) :=
  p.map (AdjoinRoot.of p) /ₘ (X + C (-AdjoinRoot.root p))

/-- Iterated $n$-step `AdjoinRoot` quotient ring splitting a degree-$n$ monic polynomial. -/
@[expose] def MonicSplitRing : ∀ (_ : ℕ) (A : Type u) [CommRing A], Polynomial A → Type u
  | 0, A, _, _ => A
  | n + 1, _, _, p => MonicSplitRing n (AdjoinRoot p) (stepSplitPoly p)

/-- Canonical `CommRing` structure on `MonicSplitRing n A p`. -/
noncomputable instance instCommRingMonicSplitRing :
    ∀ (n : ℕ) (A : Type u) [CommRing A] (p : Polynomial A), CommRing (MonicSplitRing n A p)
  | 0, _, inst, _ => inst
  | n + 1, _, _, p => instCommRingMonicSplitRing n (AdjoinRoot p) (stepSplitPoly p)

private noncomputable def monicSplitRingHom :
    ∀ (n : ℕ) (A : Type u) [CommRing A] (p : Polynomial A), A →+* MonicSplitRing n A p
  | 0, A, _, _ => RingHom.id A
  | n + 1, _, _, p =>
    (monicSplitRingHom n (AdjoinRoot p) (stepSplitPoly p)).comp (AdjoinRoot.of p)

private noncomputable def monicSplitRoots :
    ∀ (n : ℕ) (A : Type u) [CommRing A] (p : Polynomial A), Fin n → MonicSplitRing n A p
  | 0, _, _, _ => Fin.elim0
  | n + 1, _, _, p =>
    Fin.cons (monicSplitRingHom n (AdjoinRoot p) (stepSplitPoly p) (-AdjoinRoot.root p))
      (monicSplitRoots n (AdjoinRoot p) (stepSplitPoly p))

private lemma map_eq_mul_stepSplitPoly {A : Type u} [CommRing A] (p : Polynomial A) :
    p.map (AdjoinRoot.of p) = (X + C (-AdjoinRoot.root p)) * stepSplitPoly p := by
  have hdvd : (X + C (-AdjoinRoot.root p)) ∣ p.map (AdjoinRoot.of p) := by
    rw [show (X + C (-AdjoinRoot.root p) : Polynomial (AdjoinRoot p)) = X - C (AdjoinRoot.root p)
      by rw [map_neg, sub_eq_add_neg], dvd_iff_isRoot]
    exact AdjoinRoot.isRoot_root p
  have hmod : p.map (AdjoinRoot.of p) %ₘ (X + C (-AdjoinRoot.root p)) = 0 :=
    (modByMonic_eq_zero_iff_dvd (monic_X_add_C _)).mpr hdvd
  have hdiv := modByMonic_add_div (p.map (AdjoinRoot.of p)) (X + C (-AdjoinRoot.root p))
  rw [hmod, zero_add] at hdiv
  exact hdiv.symm

private lemma monic_stepSplitPoly {A : Type u} [CommRing A] {p : Polynomial A} (hp : p.Monic) :
    (stepSplitPoly p).Monic := by
  cases subsingleton_or_nontrivial (AdjoinRoot p) with
  | inl _ => exact Subsingleton.elim _ 1
  | inr _ =>
    have hlc : ((X + C (-AdjoinRoot.root p)) * stepSplitPoly p).leadingCoeff =
        (stepSplitPoly p).leadingCoeff :=
      leadingCoeff_monic_mul (monic_X_add_C (-AdjoinRoot.root p))
    rw [← map_eq_mul_stepSplitPoly p, (hp.map (AdjoinRoot.of p)).leadingCoeff] at hlc
    exact hlc.symm

private lemma natDegree_stepSplitPoly {A : Type u} [CommRing A] {n : ℕ} {p : Polynomial A}
    (hp : p.Monic) (hdeg : Nontrivial A → p.natDegree = n + 1) (hnt : Nontrivial (AdjoinRoot p)) :
    (stepSplitPoly p).natDegree = n := by
  have hA : Nontrivial A := @RingHom.domain_nontrivial _ _ _ _ (AdjoinRoot.of p) hnt
  rw [stepSplitPoly, natDegree_divByMonic _ (monic_X_add_C _),
    hp.natDegree_map (AdjoinRoot.of p), hdeg hA, natDegree_X_add_C]
  omega

private lemma monicSplitRingHom_injective_and_splits :
    ∀ (n : ℕ) {A : Type u} [CommRing A] {p : Polynomial A},
      p.Monic → (Nontrivial A → p.natDegree = n) →
      Function.Injective (monicSplitRingHom n A p) ∧
        p.map (monicSplitRingHom n A p) = ∏ i : Fin n, (X + C (monicSplitRoots n A p i))
  | 0, A, _, p, hp, hdeg => by
    refine ⟨Function.injective_id, ?_⟩
    change p.map (RingHom.id A) = ∏ i : Fin 0, (X + C (Fin.elim0 i))
    rw [Polynomial.map_id, Finset.univ_eq_empty, Finset.prod_empty]
    cases subsingleton_or_nontrivial A with
    | inl _ => exact Subsingleton.elim p 1
    | inr hA => exact eq_one_of_monic_natDegree_zero hp (hdeg hA)
  | n + 1, A, _, p, hp, hdeg => by
    obtain ⟨hinj_rec, hfac_rec⟩ := monicSplitRingHom_injective_and_splits n
      (monic_stepSplitPoly hp) (natDegree_stepSplitPoly hp hdeg)
    have hinj_step : Function.Injective (AdjoinRoot.of p) := by
      cases subsingleton_or_nontrivial A with
      | inl _ => exact fun a b _ ↦ Subsingleton.elim a b
      | inr hA =>
        refine AdjoinRoot.of.injective_of_monic_of_degree_pos hp ?_
        rw [degree_eq_natDegree hp.ne_zero, hdeg hA]
        exact WithBot.coe_pos.mpr (Nat.succ_pos n)
    refine ⟨hinj_rec.comp hinj_step, ?_⟩
    change p.map ((monicSplitRingHom n (AdjoinRoot p) (stepSplitPoly p)).comp (AdjoinRoot.of p)) =
      ∏ i : Fin (n + 1),
        (X + C (Fin.cons (monicSplitRingHom n (AdjoinRoot p) (stepSplitPoly p) (-AdjoinRoot.root p))
          (monicSplitRoots n (AdjoinRoot p) (stepSplitPoly p)) i) :
          Polynomial (MonicSplitRing n (AdjoinRoot p) (stepSplitPoly p)))
    rw [← Polynomial.map_map, map_eq_mul_stepSplitPoly p, Polynomial.map_mul,
      Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, hfac_rec, Fin.prod_univ_succ]
    rfl

/-- Canonical Grothendieck–Borel–Hirzebruch splitting algebra $\mathrm{Split}_A(c)$ constructed by
iterated `AdjoinRoot` quotients along `reciprocalChernPoly c`. -/
@[ext]
structure ChernSplitAlgebra {A : Type u} [CommRing A] {n : ℕ} (c : Fin n → A) : Type u where
  /-- Underlying element of the $n$-step monic quotient tower. -/
  raw : MonicSplitRing n A (reciprocalChernPoly c)

namespace ChernSplitAlgebra

variable {A : Type u} [CommRing A] {n : ℕ} {c : Fin n → A}

/-- Canonical commutative ring structure on `ChernSplitAlgebra c`. -/
noncomputable instance instCommRing : CommRing (ChernSplitAlgebra c) :=
  @Function.Injective.commRing _ _ raw (fun _ _ ↦ ChernSplitAlgebra.ext)
    ⟨fun a b ↦ ⟨a.raw + b.raw⟩⟩ ⟨fun a b ↦ ⟨a.raw * b.raw⟩⟩ ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ⟨fun a ↦ ⟨-a.raw⟩⟩
    ⟨fun a b ↦ ⟨a.raw - b.raw⟩⟩ ⟨fun m a ↦ ⟨m • a.raw⟩⟩ ⟨fun m a ↦ ⟨m • a.raw⟩⟩
    ⟨fun a m ↦ ⟨a.raw ^ m⟩⟩ ⟨fun m ↦ ⟨m⟩⟩ ⟨fun m ↦ ⟨m⟩⟩ _
    rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Ring equivalence between `ChernSplitAlgebra c` and the underlying `MonicSplitRing`. -/
noncomputable def rawRingEquiv (c : Fin n → A) :
    ChernSplitAlgebra c ≃+* MonicSplitRing n A (reciprocalChernPoly c) where
  toFun s := s.raw; invFun r := ⟨r⟩
  left_inv s := by cases s; rfl
  right_inv _ := rfl; map_mul' _ _ := rfl; map_add' _ _ := rfl

/-- Evaluation of `(rawRingEquiv c).symm` wraps an element of `MonicSplitRing` into
`ChernSplitAlgebra c`. -/
@[simp, grind =] lemma rawRingEquiv_symm_apply (r : MonicSplitRing n A (reciprocalChernPoly c)) :
    (rawRingEquiv c).symm r = ⟨r⟩ := (rfl)

/-- Canonical structure ring homomorphism $A \to+* \mathrm{ChernSplitAlgebra}\,c$. -/
noncomputable def baseRingHom (c : Fin n → A) : A →+* ChernSplitAlgebra c :=
  (rawRingEquiv c).symm.toRingHom.comp (monicSplitRingHom n A (reciprocalChernPoly c))

/-- Canonical $R$-algebra structure on `ChernSplitAlgebra c` for any `[Algebra R A]`. -/
noncomputable instance instAlgebra {R : Type*} [CommSemiring R] [Algebra R A] :
    Algebra R (ChernSplitAlgebra c) :=
  RingHom.toAlgebra ((baseRingHom c).comp (algebraMap R A))

/-- Scalar tower compatibility $R \to A \to \mathrm{ChernSplitAlgebra}\,c$. -/
instance instIsScalarTower {R : Type*} [CommSemiring R] [Algebra R A] :
    IsScalarTower R A (ChernSplitAlgebra c) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

end ChernSplitAlgebra

/-- Canonical tuple $\xi(c) : \mathrm{Fin}\,n \to \mathrm{ChernSplitAlgebra}\,c$ of formal
splitting roots. -/
noncomputable def chernSplitRoots {A : Type u} [CommRing A] {n : ℕ} (c : Fin n → A) :
    Fin n → ChernSplitAlgebra c :=
  fun i ↦ (ChernSplitAlgebra.rawRingEquiv c).symm (monicSplitRoots n A (reciprocalChernPoly c) i)

/-- Unconditional Grothendieck splitting extension instance for `(ChernSplitAlgebra c,
chernSplitRoots c)`. -/
instance instIsChernSplittingExtensionChernSplitAlgebra {A : Type u} [CommRing A] {n : ℕ}
    (c : Fin n → A) :
    IsChernSplittingExtension c (ChernSplitAlgebra c) (chernSplitRoots c) where
  algebraMap_injective := by
    obtain ⟨hinj, _⟩ := monicSplitRingHom_injective_and_splits n (monic_reciprocalChernPoly c)
      fun _ ↦ natDegree_reciprocalChernPoly c
    exact (ChernSplitAlgebra.rawRingEquiv c).symm.injective.comp hinj
  totalChernPoly_eq := by
    obtain ⟨_, hsplits⟩ := monicSplitRingHom_injective_and_splits n (monic_reciprocalChernPoly c)
      fun _ ↦ natDegree_reciprocalChernPoly c
    have halg : algebraMap A (ChernSplitAlgebra c) = ChernSplitAlgebra.baseRingHom c :=
      RingHom.ext fun _ ↦ rfl
    have hmap : (reciprocalChernPoly c).map (algebraMap A (ChernSplitAlgebra c)) =
        ∏ i : Fin n, (X + C (chernSplitRoots c i)) := by
      have heq := congrArg (Polynomial.map (ChernSplitAlgebra.rawRingEquiv c).symm.toRingHom)
        hsplits
      rw [Polynomial.map_map, Polynomial.map_prod] at heq
      exact heq.trans (Finset.prod_congr rfl fun _ _ ↦ by simp [chernSplitRoots])
    ext m
    cases m with
    | zero =>
      rw [← chernClass_def, chernClass_zero, coeff_map, formalChernPoly_coeff_zero, map_one]
    | succ d =>
      by_cases hd : d < n
      · let k : Fin n := ⟨d, hd⟩
        have hle : n - 1 - d ≤ (Finset.univ : Finset (Fin n)).card := by simp; omega
        have hvieta := Finset.prod_X_add_C_coeff (Finset.univ : Finset (Fin n))
          (chernSplitRoots c) hle
        rw [show (Finset.univ : Finset (Fin n)).card - (n - 1 - d) = d + 1 by simp; omega,
          ← chernClass_eq_sum_powersetCard, chernClass_def] at hvieta
        rw [← hvieta, ← hmap, coeff_map, coeff_reciprocalChernPoly_sub c k,
          coeff_map, formalChernPoly_coeff_succ c k]
      · have hgt : n < d + 1 := by omega
        rw [← chernClass_def,
          chernClass_eq_zero_of_card_lt (chernSplitRoots c) (by simpa using hgt),
          coeff_map, formalChernPoly_coeff_of_gt c hgt, map_zero]

/-- Whenever $A$ is nontrivial, `ChernSplitAlgebra c` is nontrivial. -/
instance instNontrivialChernSplitAlgebra {A : Type u} [CommRing A] [Nontrivial A] {n : ℕ}
    (c : Fin n → A) : Nontrivial (ChernSplitAlgebra c) :=
  (IsChernSplittingExtension.algebraMap_injective
    (c := c) (S := ChernSplitAlgebra c) (x := chernSplitRoots c)).nontrivial

/-- **Unconditional Algebraic Splitting Principle**: if symmetric polynomials $\Phi, \Psi$ agree at
`chernSplitRoots c` in `ChernSplitAlgebra c`, then $\mathrm{ev}_c(\Phi) = \mathrm{ev}_c(\Psi)$ in
$A$. -/
theorem borelHirzebruchEval_eq_of_aeval_chernSplitRoots_eq {R : Type*} {A : Type u}
    [CommRing R] [CommRing A] [Algebra R A] {n : ℕ} (c : Fin n → A)
    {Φ Ψ : MvPolynomial.symmetricSubalgebra (Fin n) R}
    (h : MvPolynomial.aeval (chernSplitRoots c) Φ.val =
      MvPolynomial.aeval (chernSplitRoots c) Ψ.val) :
    borelHirzebruchEval (R := R) c Φ = borelHirzebruchEval (R := R) c Ψ :=
  IsChernSplittingExtension.borelHirzebruchEval_eq_of_aeval_eq (c := c)
    (S := ChernSplitAlgebra c) (x := chernSplitRoots c) h

/-- Positive witness: `![1, 1] : Fin 2 → ℤ` splits in a nontrivial $\mathbb{Z}$-algebra. -/
theorem exists_isChernSplittingExtension_int :
    ∃ (S : Type) (instR : CommRing S) (instA : Algebra ℤ S) (_ : Nontrivial S) (x : Fin 2 → S),
      @IsChernSplittingExtension ℤ _ 2 ![1, 1] S instR instA x :=
  ⟨ChernSplitAlgebra (![1, 1] : Fin 2 → ℤ), inferInstance, inferInstance, inferInstance,
    chernSplitRoots (![1, 1] : Fin 2 → ℤ), inferInstance⟩

/-- Over $\mathbb{Z}$, no pair $x : \mathrm{Fin}\,2 \to \mathbb{Z}$ splits $c = (1, 1)$ ($1 + t +
t^2$). -/
theorem not_isChernSplittingExtension_int_ones (x : Fin 2 → ℤ) :
    ¬ IsChernSplittingExtension (![1, 1] : Fin 2 → ℤ) ℤ x := by
  intro h
  have hc1 : chernClass x 1 = 1 := by
    simpa using IsChernSplittingExtension.chernClass_eq_algebraMap
      (c := (![1, 1] : Fin 2 → ℤ)) (S := ℤ) (x := x) ⟨0, by decide⟩
  have hc2 : chernClass x 2 = 1 := by
    simpa using IsChernSplittingExtension.chernClass_eq_algebraMap
      (c := (![1, 1] : Fin 2 → ℤ)) (S := ℤ) (x := x) ⟨1, by decide⟩
  rw [chernClass_one, firstChernClass_def, Fin.sum_univ_two] at hc1
  have htop := chernClass_card x
  simp only [Fintype.card_fin] at htop
  rw [htop, topChernClass_def, Fin.prod_univ_two] at hc2
  have hdisc : (x 0 - x 1) ^ 2 = (x 0 + x 1) ^ 2 - 4 * (x 0 * x 1) := by ring
  rw [hc1, hc2] at hdisc
  have hnn : 0 ≤ (x 0 - x 1) ^ 2 := sq_nonneg (x 0 - x 1)
  omega

/-- Negative witness for `IsChernSplittingExtension` over $\mathbb{Z}$. -/
theorem exists_not_isChernSplittingExtension_int :
    ∃ x : Fin 2 → ℤ, ¬ IsChernSplittingExtension (![1, 1] : Fin 2 → ℤ) ℤ x :=
  ⟨0, not_isChernSplittingExtension_int_ones 0⟩

end GrothendieckSplittingPrinciple

section ModTwoChernAndFrobeniusSquares

open Polynomial

variable {ι R : Type*} [CommSemiring R]

/-- Mod-$2$ reduced Chern roots $\rho_2 \circ x : \iota \to \mathbb{Z}/2\mathbb{Z}$. -/
def modTwoChernRoots (ρ₂ : R →+* ZMod 2) (x : ι → R) : ι → ZMod 2 := ρ₂ ∘ x

/-- Definitional unfolding of `modTwoChernRoots`. -/
lemma modTwoChernRoots_def (ρ₂ : R →+* ZMod 2) (x : ι → R) :
    modTwoChernRoots ρ₂ x = ρ₂ ∘ x := (rfl)

/-- Pointwise evaluation of `modTwoChernRoots`. -/
@[simp, grind =] lemma modTwoChernRoots_apply (ρ₂ : R →+* ZMod 2) (x : ι → R) (i : ι) :
    modTwoChernRoots ρ₂ x i = ρ₂ (x i) := (rfl)

variable [Fintype ι]

/-- Mapping `totalChernPoly x` along $\rho_2 : R \to+* \mathbb{Z}/2\mathbb{Z}$ yields
`totalChernPoly (modTwoChernRoots ρ₂ x)`. -/
theorem map_totalChernPoly_modTwo (ρ₂ : R →+* ZMod 2) (x : ι → R) :
    (totalChernPoly x).map ρ₂ = totalChernPoly (modTwoChernRoots ρ₂ x) :=
  map_totalChernPoly ρ₂ x

/-- Mod-$2$ reduction identity $\rho_2(c_k(x)) = c_k(\rho_2 \circ x)$. -/
theorem modTwo_chernClass (ρ₂ : R →+* ZMod 2) (x : ι → R) (k : ℕ) :
    ρ₂ (chernClass x k) = chernClass (ρ₂ ∘ x) k :=
  map_chernClass ρ₂ x k

/-- Integer mod-$2$ Chern class reduction $(c_k(x) : \mathbb{Z}/2\mathbb{Z}) = c_k(\bar{x})$. -/
theorem intCast_chernClass_modTwo (x : ι → ℤ) (k : ℕ) :
    ((chernClass x k : ℤ) : ZMod 2) = chernClass (fun i ↦ (x i : ZMod 2)) k :=
  modTwo_chernClass (Int.castRingHom (ZMod 2)) x k

/-- Characteristic-$2$ Frobenius even-degree polynomial squaring:
$\mathrm{coeff}(P^2, 2i) = \mathrm{coeff}(P, i)^2$. -/
theorem coeff_sq_two_mul_of_charTwo {A : Type*} [CommSemiring A] [CharP A 2]
    (P : Polynomial A) (i : ℕ) : (P ^ 2).coeff (2 * i) = P.coeff i ^ 2 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [CharTwo.add_sq, coeff_add, coeff_add, hp, hq, ← CharTwo.add_sq]
  | monomial n a =>
    rw [monomial_pow, coeff_monomial, coeff_monomial, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h1 h2 h2 <;> first | rfl | omega | simp

/-- Characteristic-$2$ Frobenius odd-degree vanishing: $\mathrm{coeff}(P^2, 2i + 1) = 0$. -/
theorem coeff_sq_two_mul_add_one_of_charTwo {A : Type*} [CommSemiring A] [CharP A 2]
    (P : Polynomial A) (i : ℕ) : (P ^ 2).coeff (2 * i + 1) = 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [CharTwo.add_sq, coeff_add, hp, hq, add_zero]
  | monomial n a =>
    rw [monomial_pow, coeff_monomial, Finsupp.single_apply]
    split_ifs with h <;> first | omega | rfl

/-- Complexified real Stiefel–Whitney even-degree square formula
$c_{2i}(\alpha \oplus \alpha) = c_i(\alpha)^2$ on $\alpha : \iota \to \mathbb{Z}/2\mathbb{Z}$. -/
theorem chernClass_sumElim_self_even (α : ι → ZMod 2) (i : ℕ) :
    chernClass (Sum.elim α α) (2 * i) = chernClass α i ^ 2 := by
  rw [chernClass_def, totalChernPoly_sumElim, ← sq, coeff_sq_two_mul_of_charTwo, ← chernClass_def]

/-- Boolean idempotence $c_i(\alpha)^2 = c_i(\alpha)$ in $\mathbb{Z}/2\mathbb{Z}$. -/
theorem chernClass_sq_zmodTwo (α : ι → ZMod 2) (i : ℕ) : chernClass α i ^ 2 = chernClass α i := by
  have hsq : ∀ u : ZMod 2, u ^ 2 = u := by decide
  exact hsq (chernClass α i)

/-- In $\mathbb{Z}/2\mathbb{Z}$, $c_{2i}(\alpha \oplus \alpha) = c_i(\alpha)$. -/
theorem chernClass_sumElim_self_even_eq_self (α : ι → ZMod 2) (i : ℕ) :
    chernClass (Sum.elim α α) (2 * i) = chernClass α i :=
  (chernClass_sumElim_self_even α i).trans (chernClass_sq_zmodTwo α i)

/-- Odd-degree vanishing $c_{2i+1}(\alpha \oplus \alpha) = 0$ on
$\alpha : \iota \to \mathbb{Z}/2\mathbb{Z}$. -/
@[simp, grind =] theorem chernClass_sumElim_self_odd (α : ι → ZMod 2) (i : ℕ) :
    chernClass (Sum.elim α α) (2 * i + 1) = 0 := by
  rw [chernClass_def, totalChernPoly_sumElim, ← sq, coeff_sq_two_mul_add_one_of_charTwo]

end ModTwoChernAndFrobeniusSquares

end AlgebraicTopology
