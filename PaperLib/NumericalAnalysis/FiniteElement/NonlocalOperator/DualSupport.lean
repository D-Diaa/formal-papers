module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Dual-Support Theory, Integration by Parts, and Vector Variational Lemma

This module develops the set-theoretic, finite-discrete, and continuum measure-theoretic
dual-support calculus for asymmetric directed interaction neighborhoods, together with the
vector-valued Du Bois–Reymond fundamental lemma of the calculus of variations:

1. **Set-theoretic dual support**: `dualSupport S i = {j | i ∈ S j}`, involution
   `dualSupport_dualSupport`, symmetry characterization `dualSupport_eq_self_iff`, monotonicity,
   and symmetric metric-ball / variable-horizon radius formulas (`dualSupport_ball`,
   `mem_dualSupport_ball_radius`).
2. **Finite discrete dual support**: `dualFinsetSupport Ω S i = Ω.filter (fun j ↦ i ∈ S j)`,
   involution and symmetry criteria (`dualFinsetSupport_dualFinsetSupport`,
   `dualFinsetSupport_eq_self_iff`), and discrete double-sum swap `sum_sum_dualFinsetSupport`.
3. **Work-conjugate discrete IBP and scatter-add equivalence**: bilinear work-conjugate identities
   (`sum_sum_sub_eq_dualFinsetSupport`, `sum_sum_sub_eq_dualFinsetSupport_bilin`,
   `sum_sum_sub_eq_dualFinsetSupport_inner`, `sum_sum_sub_eq_dualFinsetSupport_mul`), the strong
   nodal residual `dualSupportStrongResidual`, per-bond particle assembly `scatterAddForce`,
   exact equivalence `scatterAddForce_eq_dualSupportStrongResidual`, and total-force conservation
   `sum_scatterAddForce_eq_zero`.
4. **Continuum measure-theoretic dual-support IBP**: Fubini double-integral swap
   `integral_integral_dualSupport`, set-integral variants on measurable domains `Ω`, and
   continuous-bilinear work-conjugate IBP `integral_integral_sub_eq_dualSupport` (plus symmetric-
   support, inner-product, and scalar `ℝ` specializations).
5. **Vector-valued and scalar fundamental lemma of the calculus of variations**:
   `ae_eq_zero_of_integral_inner_contDiff_eq_zero`,
   `eqOn_zero_of_continuousOn_integral_inner_contDiff_eq_zero`, and their set-integral and scalar
   multiplication counterparts.
6. **Non-vacuity and separation witnesses**: explicit asymmetric 4-particle discrete witness
   (`asymmetricFourSupport`, `dualFinsetSupport_asymmetricFourSupport_ne`), symmetric
   constant-radius and asymmetric variable-radius Euclidean witnesses, and a 1D asymmetric interval
   continuum dual-support witness.

## Main definitions

* `PaperLib.NumericalAnalysis.NonlocalOperator.dualSupport`,
  `PaperLib.NumericalAnalysis.NonlocalOperator.dualFinsetSupport`,
  `PaperLib.NumericalAnalysis.NonlocalOperator.dualSupportStrongResidual`,
  `PaperLib.NumericalAnalysis.NonlocalOperator.scatterAddForce`,
  `PaperLib.NumericalAnalysis.NonlocalOperator.asymmetricFourSupport`.

## Main results

* `PaperLib.NumericalAnalysis.NonlocalOperator.dualSupport_dualSupport`,
  `PaperLib.NumericalAnalysis.NonlocalOperator.dualSupport_eq_self_iff`,
  `PaperLib.NumericalAnalysis.NonlocalOperator.dualSupport_ball`.
* `PaperLib.NumericalAnalysis.NonlocalOperator.dualFinsetSupport_dualFinsetSupport`,
  `PaperLib.NumericalAnalysis.NonlocalOperator.sum_sum_dualFinsetSupport`,
  `PaperLib.NumericalAnalysis.NonlocalOperator.sum_sum_sub_eq_dualFinsetSupport`.
* `PaperLib.NumericalAnalysis.NonlocalOperator.scatterAddForce_eq_dualSupportStrongResidual`,
  `PaperLib.NumericalAnalysis.NonlocalOperator.sum_scatterAddForce_eq_zero`.
* `PaperLib.NumericalAnalysis.NonlocalOperator.integral_integral_dualSupport`,
  `PaperLib.NumericalAnalysis.NonlocalOperator.setIntegral_setIntegral_dualSupport`,
  `PaperLib.NumericalAnalysis.NonlocalOperator.integral_integral_sub_eq_dualSupport`,
  `PaperLib.NumericalAnalysis.NonlocalOperator.setIntegral_setIntegral_sub_eq_dualSupport`.
* `PaperLib.NumericalAnalysis.NonlocalOperator.ae_eq_zero_of_integral_inner_contDiff_eq_zero`,
  `eqOn_zero_of_continuousOn_integral_inner_contDiff_eq_zero`,
  `ae_eq_zero_of_integral_mul_contDiff_eq_zero`,
  `eqOn_zero_of_continuousOn_integral_mul_contDiff_eq_zero`.

## References

* Huilong Ren, Xiaoying Zhuang, and Timon Rabczuk, *A nonlocal operator method for solving partial
  differential equations*, Comput. Methods Appl. Mech. Engrg. 358 (2020), 112621.
  DOI `10.1016/j.cma.2019.112621`.
* Qiang Du, Max Gunzburger, R. B. Lehoucq, and Kun Zhou, *A nonlocal vector calculus, nonlocal
  volume-constrained problems, and nonlocal balance laws*, Math. Models Methods Appl. Sci. 23
  (2013), no. 3, 493–540. DOI `10.1142/s0218202512500546`.
* Qiang Du, Max Gunzburger, R. B. Lehoucq, and Kun Zhou, *Analysis and approximation of nonlocal
  diffusion problems with volume constraints*, SIAM Rev. 54 (2012), no. 4, 667–696.
  DOI `10.1137/110833294`.
* Randall J. LeVeque, *Finite Difference Methods for Ordinary and Partial Differential Equations*,
  SIAM, 2007. DOI `10.1137/1.9780898717839`.
-/

public section

namespace PaperLib.NumericalAnalysis.NonlocalOperator

/-! ### Set-theoretic dual support -/

section SetDualSupport

variable {α : Type*}

/-- Dual support $S'(i) = \{j \mid i \in S(j)\}$ of $S : \alpha \to \mathcal{P}(\alpha)$. -/
def dualSupport (S : α → Set α) (i : α) : Set α := {j | i ∈ S j}

/-- Definitional expansion of `dualSupport`. -/
theorem dualSupport_def (S : α → Set α) (i : α) : dualSupport S i = {j | i ∈ S j} := by rfl

/-- Membership characterization $j \in S'(i) \iff i \in S(j)$ for `dualSupport`. -/
@[simp, grind =]
theorem mem_dualSupport {S : α → Set α} {i j : α} : j ∈ dualSupport S i ↔ i ∈ S j := Iff.rfl

/-- Involution $(S')' = S$ for set-theoretic dual supports. -/
@[simp, grind =]
theorem dualSupport_dualSupport (S : α → Set α) : dualSupport (dualSupport S) = S := by
  ext i j; simp

/-- A neighborhood family equals its dual support iff its membership relation is symmetric. -/
theorem dualSupport_eq_self_iff {S : α → Set α} :
    dualSupport S = S ↔ ∀ i j, i ∈ S j ↔ j ∈ S i := by
  refine ⟨fun h i j ↦ ?_, fun h ↦ by ext i j; exact h i j⟩
  have hij : j ∈ dualSupport S i ↔ j ∈ S i := by rw [h]
  simpa [mem_dualSupport] using hij

/-- If $i \in S(j) \implies j \in S(i)$ for all $i, j$, then $S' = S$. -/
theorem dualSupport_eq_self_of_symm {S : α → Set α} (hS : ∀ i j, i ∈ S j → j ∈ S i) :
    dualSupport S = S :=
  dualSupport_eq_self_iff.mpr fun i j ↦ ⟨hS i j, hS j i⟩

/-- Pointwise monotonicity: if $S(k) \subseteq T(k)$ for all $k$, then $S'(i) \subseteq T'(i)$. -/
theorem dualSupport_mono {S T : α → Set α} (hST : ∀ k, S k ⊆ T k) (i : α) :
    dualSupport S i ⊆ dualSupport T i := fun j hj ↦ hST j hj

/-- The dual support of the empty neighborhood family is everywhere empty. -/
@[simp, grind =]
theorem dualSupport_empty : dualSupport (fun _ : α ↦ (∅ : Set α)) = fun _ ↦ ∅ := by
  ext i j; simp

/-- The dual support of the universal neighborhood family is everywhere universal. -/
@[simp, grind =]
theorem dualSupport_univ : dualSupport (fun _ : α ↦ (Set.univ : Set α)) = fun _ ↦ Set.univ := by
  ext i j; simp

/-- Constant-radius open metric balls are self-dual on any pseudometric space. -/
@[simp]
theorem dualSupport_ball [PseudoMetricSpace α] (r : ℝ) :
    dualSupport (fun i : α ↦ Metric.ball i r) = fun i ↦ Metric.ball i r := by
  ext i j; simp [dist_comm]

/-- Constant-radius closed metric balls are self-dual on any pseudometric space. -/
@[simp]
theorem dualSupport_closedBall [PseudoMetricSpace α] (r : ℝ) :
    dualSupport (fun i : α ↦ Metric.closedBall i r) = fun i ↦ Metric.closedBall i r := by
  ext i j; simp [dist_comm]

/-- Membership characterization for variable-radius open metric balls $S(x) = B(x, \delta(x))$. -/
theorem mem_dualSupport_ball_radius [PseudoMetricSpace α] (δ : α → ℝ) (i j : α) :
    j ∈ dualSupport (fun x ↦ Metric.ball x (δ x)) i ↔ dist i j < δ j := by
  simp [Metric.mem_ball]

end SetDualSupport

/-! ### Finite discrete dual support -/

section FinsetDualSupport

variable {ι : Type*} [DecidableEq ι]

/-- Finite discrete dual support $S'_{\Omega}(i) = \{j \in \Omega \mid i \in S(j)\}$. -/
def dualFinsetSupport (Ω : Finset ι) (S : ι → Finset ι) (i : ι) : Finset ι :=
  Ω.filter fun j ↦ i ∈ S j

/-- Definitional expansion of `dualFinsetSupport`. -/
theorem dualFinsetSupport_def (Ω : Finset ι) (S : ι → Finset ι) (i : ι) :
    dualFinsetSupport Ω S i = Ω.filter (fun j ↦ i ∈ S j) := by rfl

/-- Membership characterization $j \in S'_{\Omega}(i) \iff j \in \Omega \land i \in S(j)$. -/
@[simp, grind =]
theorem mem_dualFinsetSupport {Ω : Finset ι} {S : ι → Finset ι} {i j : ι} :
    j ∈ dualFinsetSupport Ω S i ↔ j ∈ Ω ∧ i ∈ S j := by
  simp [dualFinsetSupport_def]

/-- Every finite discrete dual support is contained in the ambient domain $\Omega$. -/
theorem dualFinsetSupport_subset (Ω : Finset ι) (S : ι → Finset ι) (i : ι) :
    dualFinsetSupport Ω S i ⊆ Ω := Finset.filter_subset _ Ω

/-- Coercion to `Set ι` connects `dualFinsetSupport` directly to `dualSupport`. -/
theorem coe_dualFinsetSupport (Ω : Finset ι) (S : ι → Finset ι) (i : ι) :
    (dualFinsetSupport Ω S i : Set ι) =
      (Ω : Set ι) ∩ dualSupport (fun k ↦ (S k : Set ι)) i := by
  ext j; simp

/-- Involution $(S'_{\Omega})'_{\Omega}(i) = S(i)$ for $i \in \Omega$ when
$\forall i \in \Omega, S(i) \subseteq \Omega$. -/
theorem dualFinsetSupport_dualFinsetSupport {Ω : Finset ι} {S : ι → Finset ι}
    (hS : ∀ i ∈ Ω, S i ⊆ Ω) {i : ι} (hi : i ∈ Ω) :
    dualFinsetSupport Ω (dualFinsetSupport Ω S) i = S i := by
  ext j; simp only [mem_dualFinsetSupport]
  exact ⟨fun ⟨_, _, hji⟩ ↦ hji, fun hj ↦ ⟨hS i hi hj, hi, hj⟩⟩

/-- On a closed finite domain ($\forall i \in \Omega, S(i) \subseteq \Omega$), `dualFinsetSupport`
agrees with $S$ on $\Omega$ iff the directed membership relation on $\Omega$ is symmetric. -/
theorem dualFinsetSupport_eq_self_iff {Ω : Finset ι} {S : ι → Finset ι}
    (hS : ∀ i ∈ Ω, S i ⊆ Ω) :
    (∀ i ∈ Ω, dualFinsetSupport Ω S i = S i) ↔
      ∀ i ∈ Ω, ∀ j ∈ Ω, i ∈ S j ↔ j ∈ S i := by
  refine ⟨fun h i hi j hj ↦ ?_, fun h i hi ↦ ?_⟩
  · have hmem : j ∈ dualFinsetSupport Ω S i ↔ j ∈ S i := by rw [h i hi]
    simpa [mem_dualFinsetSupport, hj] using hmem
  · ext j; simp only [mem_dualFinsetSupport]
    exact ⟨fun ⟨hj, hij⟩ ↦ (h i hi j hj).mp hij,
      fun hj ↦ ⟨hS i hi hj, (h i hi j (hS i hi hj)).mpr hj⟩⟩

/-- Symmetry on $\Omega$ implies `dualFinsetSupport Ω S i = S i` for every $i \in \Omega$. -/
theorem dualFinsetSupport_eq_self_of_symm {Ω : Finset ι} {S : ι → Finset ι}
    (hS : ∀ i ∈ Ω, S i ⊆ Ω) (hSymm : ∀ i ∈ Ω, ∀ j ∈ Ω, i ∈ S j → j ∈ S i)
    {i : ι} (hi : i ∈ Ω) :
    dualFinsetSupport Ω S i = S i :=
  (dualFinsetSupport_eq_self_iff hS).mpr
    (fun a ha b hb ↦ ⟨hSymm a ha b hb, hSymm b hb a ha⟩) i hi

/-- Monotonicity of finite discrete dual supports in both the domain and support family. -/
theorem dualFinsetSupport_mono {Ω₁ Ω₂ : Finset ι} {S₁ S₂ : ι → Finset ι}
    (hΩ : Ω₁ ⊆ Ω₂) (hS : ∀ j ∈ Ω₁, S₁ j ⊆ S₂ j) (i : ι) :
    dualFinsetSupport Ω₁ S₁ i ⊆ dualFinsetSupport Ω₂ S₂ i := by
  intro j hj; rw [mem_dualFinsetSupport] at hj ⊢; exact ⟨hΩ hj.1, hS j hj.1 hj.2⟩

/-- The finite discrete dual support over the empty domain is empty. -/
@[simp, grind =]
theorem dualFinsetSupport_empty (S : ι → Finset ι) (i : ι) :
    dualFinsetSupport ∅ S i = ∅ := by
  ext j; simp

end FinsetDualSupport

/-! ### Discrete dual-support integration by parts and scatter-add equivalence -/

section DiscreteIBP

open scoped InnerProductSpace

/-- **Discrete dual-support sum swap.** When $S(i) \subseteq \Omega$ for all $i \in \Omega$,
summing $F(i, j)$ over $i \in \Omega, j \in S(i)$ equals summing $F(j, i)$ over
$i \in \Omega, j \in S'_{\Omega}(i)$. -/
theorem sum_sum_dualFinsetSupport {ι M : Type*} [DecidableEq ι] [AddCommMonoid M]
    {Ω : Finset ι} {S : ι → Finset ι} (hS : ∀ i ∈ Ω, S i ⊆ Ω) (F : ι → ι → M) :
    ∑ i ∈ Ω, ∑ j ∈ S i, F i j = ∑ i ∈ Ω, ∑ j ∈ dualFinsetSupport Ω S i, F j i := by
  refine Finset.sum_comm' fun x y ↦ ?_
  simp only [mem_dualFinsetSupport]
  exact ⟨fun ⟨hx, hy⟩ ↦ ⟨⟨hx, hy⟩, hS x hx hy⟩, fun ⟨hxy, _⟩ ↦ hxy⟩

/-- Full-universe discrete dual-support sum swap over a `Fintype` index set. -/
theorem sum_sum_dualFinsetSupport_univ {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid M] (S : ι → Finset ι) (F : ι → ι → M) :
    ∑ i : ι, ∑ j ∈ S i, F i j =
      ∑ i : ι, ∑ j ∈ dualFinsetSupport Finset.univ S i, F j i :=
  sum_sum_dualFinsetSupport (fun _ _ ↦ Finset.subset_univ _) F

/-- **Discrete work-conjugate dual-support integration by parts** for an arbitrary biadditive
pairing $B : V \to+ W \to+ U$. -/
theorem sum_sum_sub_eq_dualFinsetSupport {ι V W U : Type*} [DecidableEq ι]
    [AddCommGroup V] [AddCommGroup W] [AddCommGroup U]
    {Ω : Finset ι} {S : ι → Finset ι} (hS : ∀ i ∈ Ω, S i ⊆ Ω)
    (B : V →+ W →+ U) (f : ι → ι → V) (v : ι → W) :
    ∑ i ∈ Ω, ∑ j ∈ S i, B (f i j) (v j - v i) =
      ∑ i ∈ Ω, B (∑ j ∈ dualFinsetSupport Ω S i, f j i - ∑ j ∈ S i, f i j) (v i) := by
  have hsub : ∑ i ∈ Ω, ∑ j ∈ S i, B (f i j) (v j - v i) =
      (∑ i ∈ Ω, ∑ j ∈ S i, B (f i j) (v j)) - ∑ i ∈ Ω, ∑ j ∈ S i, B (f i j) (v i) := by
    simp_rw [map_sub, Finset.sum_sub_distrib]
  rw [hsub, sum_sum_dualFinsetSupport hS (fun i j ↦ B (f i j) (v j)), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hL : ∑ j ∈ dualFinsetSupport Ω S i, B (f j i) (v i) =
      B (∑ j ∈ dualFinsetSupport Ω S i, f j i) (v i) := by
    rw [map_sum, AddMonoidHom.finsetSum_apply]
  have hR : ∑ j ∈ S i, B (f i j) (v i) = B (∑ j ∈ S i, f i j) (v i) := by
    rw [map_sum, AddMonoidHom.finsetSum_apply]
  rw [hL, hR, ← AddMonoidHom.sub_apply, ← map_sub]

/-- Symmetric-support collapse of discrete work-conjugate dual-support integration by parts. -/
theorem sum_sum_sub_eq_of_symm {ι V W U : Type*}
    [AddCommGroup V] [AddCommGroup W] [AddCommGroup U]
    {Ω : Finset ι} {S : ι → Finset ι} (hS : ∀ i ∈ Ω, S i ⊆ Ω)
    (hSymm : ∀ i ∈ Ω, ∀ j ∈ Ω, i ∈ S j → j ∈ S i)
    (B : V →+ W →+ U) (f : ι → ι → V) (v : ι → W) :
    ∑ i ∈ Ω, ∑ j ∈ S i, B (f i j) (v j - v i) =
      ∑ i ∈ Ω, B (∑ j ∈ S i, (f j i - f i j)) (v i) := by
  classical
  rw [sum_sum_sub_eq_dualFinsetSupport hS B f v]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [dualFinsetSupport_eq_self_of_symm hS hSymm hi, ← Finset.sum_sub_distrib]

/-- Bilinear `LinearMap` version of discrete work-conjugate dual-support integration by parts. -/
theorem sum_sum_sub_eq_dualFinsetSupport_bilin {ι R V W U : Type*} [DecidableEq ι]
    [CommSemiring R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    [AddCommGroup U] [Module R U] {Ω : Finset ι} {S : ι → Finset ι}
    (hS : ∀ i ∈ Ω, S i ⊆ Ω) (B : V →ₗ[R] W →ₗ[R] U) (f : ι → ι → V) (v : ι → W) :
    ∑ i ∈ Ω, ∑ j ∈ S i, B (f i j) (v j - v i) =
      ∑ i ∈ Ω, B (∑ j ∈ dualFinsetSupport Ω S i, f j i - ∑ j ∈ S i, f i j) (v i) := by
  let Badd : V →+ W →+ U :=
    { toFun := fun x ↦ (B x).toAddMonoidHom
      map_zero' := by ext y; simp
      map_add' := fun x₁ x₂ ↦ by ext y; simp }
  exact sum_sum_sub_eq_dualFinsetSupport hS Badd f v

/-- Real inner-product specialization of discrete dual-support integration by parts. -/
theorem sum_sum_sub_eq_dualFinsetSupport_inner {ι E : Type*} [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Finset ι} {S : ι → Finset ι} (hS : ∀ i ∈ Ω, S i ⊆ Ω)
    (f : ι → ι → E) (v : ι → E) :
    ∑ i ∈ Ω, ∑ j ∈ S i, ⟪f i j, v j - v i⟫_ℝ =
      ∑ i ∈ Ω, ⟪∑ j ∈ dualFinsetSupport Ω S i, f j i - ∑ j ∈ S i, f i j, v i⟫_ℝ :=
  sum_sum_sub_eq_dualFinsetSupport_bilin hS (innerₛₗ ℝ) f v

/-- Ring multiplication specialization of discrete dual-support integration by parts. -/
theorem sum_sum_sub_eq_dualFinsetSupport_mul {ι R : Type*} [DecidableEq ι] [Ring R]
    {Ω : Finset ι} {S : ι → Finset ι} (hS : ∀ i ∈ Ω, S i ⊆ Ω)
    (f : ι → ι → R) (v : ι → R) :
    ∑ i ∈ Ω, ∑ j ∈ S i, f i j * (v j - v i) =
      ∑ i ∈ Ω, (∑ j ∈ dualFinsetSupport Ω S i, f j i - ∑ j ∈ S i, f i j) * v i :=
  sum_sum_sub_eq_dualFinsetSupport hS AddMonoidHom.mul f v

section ResidualAndScatterAdd

variable {ι V : Type*} [DecidableEq ι] [AddCommGroup V]

/-- Strong dual-support residual operator
$\mathcal{L}^*_{\Omega, S}(f)(i)
  = \sum_{j \in S(i)} f(i, j) - \sum_{j \in S'_{\Omega}(i)} f(j, i)$. -/
def dualSupportStrongResidual (Ω : Finset ι) (S : ι → Finset ι)
    (f : ι → ι → V) (i : ι) : V :=
  ∑ j ∈ S i, f i j - ∑ j ∈ dualFinsetSupport Ω S i, f j i

/-- Definitional expansion of `dualSupportStrongResidual`. -/
theorem dualSupportStrongResidual_def (Ω : Finset ι) (S : ι → Finset ι)
    (f : ι → ι → V) (i : ι) :
    dualSupportStrongResidual Ω S f i =
      ∑ j ∈ S i, f i j - ∑ j ∈ dualFinsetSupport Ω S i, f j i := by rfl

/-- Zero bond force produces zero strong residual. -/
@[simp, grind =]
theorem dualSupportStrongResidual_zero (Ω : Finset ι) (S : ι → Finset ι) (i : ι) :
    dualSupportStrongResidual Ω S (0 : ι → ι → V) i = 0 := by
  simp [dualSupportStrongResidual_def]

/-- Additivity of `dualSupportStrongResidual` in the bond force field. -/
@[simp, grind =]
theorem dualSupportStrongResidual_add (Ω : Finset ι) (S : ι → Finset ι)
    (f g : ι → ι → V) (i : ι) :
    dualSupportStrongResidual Ω S (f + g) i =
      dualSupportStrongResidual Ω S f i + dualSupportStrongResidual Ω S g i := by
  simp only [dualSupportStrongResidual_def, Pi.add_apply, Finset.sum_add_distrib]; abel

/-- Negation of `dualSupportStrongResidual` in the bond force field. -/
@[simp, grind =]
theorem dualSupportStrongResidual_neg (Ω : Finset ι) (S : ι → Finset ι)
    (f : ι → ι → V) (i : ι) :
    dualSupportStrongResidual Ω S (-f) i = -dualSupportStrongResidual Ω S f i := by
  simp only [dualSupportStrongResidual_def, Pi.neg_apply, Finset.sum_neg_distrib]; abel

/-- Scatter-add nodal assembly force at node $k$: each bond $(i, j)$ with $i \in \Omega$ and
$j \in S(i)$ scatters $+f(i, j)$ to $i$ and $-f(i, j)$ to $j$. -/
def scatterAddForce (Ω : Finset ι) (S : ι → Finset ι) (f : ι → ι → V) (k : ι) : V :=
  ∑ i ∈ Ω, ((if k = i then ∑ j ∈ S i, f i j else 0) - ∑ j ∈ S i, if k = j then f i j else 0)

/-- Definitional expansion of `scatterAddForce`. -/
theorem scatterAddForce_def (Ω : Finset ι) (S : ι → Finset ι) (f : ι → ι → V) (k : ι) :
    scatterAddForce Ω S f k =
      ∑ i ∈ Ω,
        ((if k = i then ∑ j ∈ S i, f i j else 0) - ∑ j ∈ S i, if k = j then f i j else 0) := by rfl

/-- Zero bond force produces zero scatter-add nodal force. -/
@[simp, grind =]
theorem scatterAddForce_zero (Ω : Finset ι) (S : ι → Finset ι) (k : ι) :
    scatterAddForce Ω S (0 : ι → ι → V) k = 0 := by
  simp [scatterAddForce_def]

/-- Per-bond scatter-add decomposition of `scatterAddForce`. -/
theorem scatterAddForce_eq_perBond (Ω : Finset ι) (S : ι → Finset ι)
    (f : ι → ι → V) (k : ι) :
    scatterAddForce Ω S f k =
      ∑ i ∈ Ω, ∑ j ∈ S i, ((if k = i then f i j else 0) - (if k = j then f i j else 0)) := by
  rw [scatterAddForce_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_sub_distrib]; congr 1
  by_cases hki : k = i <;> simp [hki]

/-- Additivity of `scatterAddForce` in the bond force field. -/
@[simp, grind =]
theorem scatterAddForce_add (Ω : Finset ι) (S : ι → Finset ι)
    (f g : ι → ι → V) (k : ι) :
    scatterAddForce Ω S (f + g) k = scatterAddForce Ω S f k + scatterAddForce Ω S g k := by
  simp only [scatterAddForce_eq_perBond, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> abel

/-- Negation of `scatterAddForce` in the bond force field. -/
@[simp, grind =]
theorem scatterAddForce_neg (Ω : Finset ι) (S : ι → Finset ι)
    (f : ι → ι → V) (k : ι) :
    scatterAddForce Ω S (-f) k = -scatterAddForce Ω S f k := by
  simp only [scatterAddForce_eq_perBond, Pi.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> abel

/-- **Scatter-Add Equivalence Theorem.** When $S(i) \subseteq \Omega$ for all $i \in \Omega$,
`scatterAddForce Ω S f k` coincides with `dualSupportStrongResidual Ω S f k` for $k \in \Omega$. -/
theorem scatterAddForce_eq_dualSupportStrongResidual {Ω : Finset ι} {S : ι → Finset ι}
    (hS : ∀ i ∈ Ω, S i ⊆ Ω) (f : ι → ι → V) {k : ι} (hk : k ∈ Ω) :
    scatterAddForce Ω S f k = dualSupportStrongResidual Ω S f k := by
  rw [scatterAddForce_def, dualSupportStrongResidual_def, Finset.sum_sub_distrib]
  have h1 : ∑ i ∈ Ω, (if k = i then ∑ j ∈ S i, f i j else 0) = ∑ j ∈ S k, f k j := by
    rw [Finset.sum_ite_eq Ω k (fun i ↦ ∑ j ∈ S i, f i j)]; simp [hk]
  have h2 : ∑ i ∈ Ω, ∑ j ∈ S i, (if k = j then f i j else 0) =
      ∑ j ∈ dualFinsetSupport Ω S k, f j k := by
    rw [sum_sum_dualFinsetSupport hS (fun i j ↦ if k = j then f i j else 0)]
    have hite : ∀ j ∈ Ω, ∑ i ∈ dualFinsetSupport Ω S j, (if k = j then f i j else 0) =
        if k = j then ∑ i ∈ dualFinsetSupport Ω S j, f i j else 0 := fun j _ ↦ by
      by_cases hkj : k = j <;> simp [hkj]
    rw [Finset.sum_congr rfl hite,
      Finset.sum_ite_eq Ω k (fun j ↦ ∑ i ∈ dualFinsetSupport Ω S j, f i j)]
    simp [hk]
  rw [h1, h2]

/-- **Total-force conservation for scatter-add assembly.** When $S(i) \subseteq \Omega$ for all
$i \in \Omega$, $\sum_{k \in \Omega} F^{\mathrm{scat}}_{\Omega, S}(f)(k) = 0$. -/
theorem sum_scatterAddForce_eq_zero {Ω : Finset ι} {S : ι → Finset ι}
    (hS : ∀ i ∈ Ω, S i ⊆ Ω) (f : ι → ι → V) :
    ∑ k ∈ Ω, scatterAddForce Ω S f k = 0 := by
  simp_rw [scatterAddForce_def]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Ω i (fun _ ↦ ∑ j ∈ S i, f i j), Finset.sum_comm]
  have hinner : ∑ j ∈ S i, ∑ k ∈ Ω, (if k = j then f i j else 0) = ∑ j ∈ S i, f i j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.sum_ite_eq' Ω j (fun _ ↦ f i j)]
    simp [hS i hi hj]
  rw [hinner]
  simp [hi]

/-- **Total-force conservation for the strong dual-support residual.** When
$S(i) \subseteq \Omega$ for all $i \in \Omega$,
$\sum_{i \in \Omega} \mathcal{L}^*_{\Omega, S}(f)(i) = 0$. -/
theorem sum_dualSupportStrongResidual_eq_zero {Ω : Finset ι} {S : ι → Finset ι}
    (hS : ∀ i ∈ Ω, S i ⊆ Ω) (f : ι → ι → V) :
    ∑ i ∈ Ω, dualSupportStrongResidual Ω S f i = 0 := by
  calc ∑ i ∈ Ω, dualSupportStrongResidual Ω S f i
      = ∑ i ∈ Ω, scatterAddForce Ω S f i :=
        Finset.sum_congr rfl fun i hi ↦ (scatterAddForce_eq_dualSupportStrongResidual hS f hi).symm
    _ = 0 := sum_scatterAddForce_eq_zero hS f

end ResidualAndScatterAdd

/-- Work-conjugate virtual work identity for the strong dual-support residual. -/
theorem sum_bilin_dualSupportStrongResidual_eq {ι V W U : Type*} [DecidableEq ι]
    [AddCommGroup V] [AddCommGroup W] [AddCommGroup U]
    {Ω : Finset ι} {S : ι → Finset ι} (hS : ∀ i ∈ Ω, S i ⊆ Ω)
    (B : V →+ W →+ U) (f : ι → ι → V) (v : ι → W) :
    ∑ i ∈ Ω, B (dualSupportStrongResidual Ω S f i) (v i) =
      ∑ i ∈ Ω, ∑ j ∈ S i, B (f i j) (v i - v j) := by
  have h1 := sum_sum_sub_eq_dualFinsetSupport hS B f v
  have hneg : ∑ i ∈ Ω, B (dualSupportStrongResidual Ω S f i) (v i) =
      -(∑ i ∈ Ω, B (∑ j ∈ dualFinsetSupport Ω S i, f j i - ∑ j ∈ S i, f i j) (v i)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dualSupportStrongResidual_def, ← neg_sub, map_neg, AddMonoidHom.neg_apply]
  rw [hneg, ← h1, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← map_neg (B (f i j)), neg_sub]

/-- Work-conjugate virtual work identity for `scatterAddForce`. -/
theorem sum_bilin_scatterAddForce_eq {ι V W U : Type*} [DecidableEq ι]
    [AddCommGroup V] [AddCommGroup W] [AddCommGroup U]
    {Ω : Finset ι} {S : ι → Finset ι} (hS : ∀ i ∈ Ω, S i ⊆ Ω)
    (B : V →+ W →+ U) (f : ι → ι → V) (v : ι → W) :
    ∑ k ∈ Ω, B (scatterAddForce Ω S f k) (v k) =
      ∑ i ∈ Ω, ∑ j ∈ S i, B (f i j) (v i - v j) := by
  rw [← sum_bilin_dualSupportStrongResidual_eq hS B f v]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [scatterAddForce_eq_dualSupportStrongResidual hS f hk]

end DiscreteIBP

/-! ### Continuum measure-theoretic dual-support integration by parts -/

section ContinuumIBP

open MeasureTheory Set

open scoped InnerProductSpace

private theorem indicator_uncurry_eq_fst {α E : Type*} [Zero E]
    (S : α → Set α) (F : α → α → E) (i j : α) :
    ({p : α × α | p.2 ∈ S p.1}.indicator (Function.uncurry F)) (i, j) =
      (S i).indicator (F i) j := by
  by_cases hj : j ∈ S i <;> simp [Set.indicator, hj]

private theorem indicator_uncurry_eq_snd {α E : Type*} [Zero E]
    (S : α → Set α) (F : α → α → E) (i j : α) :
    ({p : α × α | p.2 ∈ S p.1}.indicator (Function.uncurry F)) (j, i) =
      (dualSupport S i).indicator (fun x ↦ F x i) j := by
  by_cases hj : i ∈ S j <;> simp [Set.indicator, mem_dualSupport, hj]

private theorem measurableSet_slice_fst {α : Type*} [MeasurableSpace α] {S : α → Set α}
    (hS : MeasurableSet {p : α × α | p.2 ∈ S p.1}) (i : α) : MeasurableSet (S i) :=
  measurable_prodMk_left hS

private theorem measurableSet_slice_snd {α : Type*} [MeasurableSpace α] {S : α → Set α}
    (hS : MeasurableSet {p : α × α | p.2 ∈ S p.1}) (i : α) :
    MeasurableSet (dualSupport S i) :=
  measurable_prodMk_right hS

private theorem setIntegral_indicator_fst {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : α → Set α}
    (hS : MeasurableSet {p : α × α | p.2 ∈ S p.1}) (F : α → α → E) (i : α) :
    ∫ j in S i, F i j ∂μ =
      ∫ j, ({p : α × α | p.2 ∈ S p.1}.indicator (Function.uncurry F)) (i, j) ∂μ := by
  rw [← integral_indicator (measurableSet_slice_fst hS i)]
  simp_rw [indicator_uncurry_eq_fst]

private theorem setIntegral_indicator_snd {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : α → Set α}
    (hS : MeasurableSet {p : α × α | p.2 ∈ S p.1}) (F : α → α → E) (i : α) :
    ∫ j in dualSupport S i, F j i ∂μ =
      ∫ j, ({p : α × α | p.2 ∈ S p.1}.indicator (Function.uncurry F)) (j, i) ∂μ := by
  rw [← integral_indicator (measurableSet_slice_snd hS i)]
  simp_rw [indicator_uncurry_eq_snd]

private theorem integrableOn_prod_restrict {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [SigmaFinite μ] [NormedAddCommGroup E] {Ω : Set α} {S : α → Set α}
    (hS : MeasurableSet {p : α × α | p.2 ∈ S p.1}) {g : α × α → E}
    (hg : IntegrableOn g ({p : α × α | p.2 ∈ S p.1} ∩ Ω ×ˢ Ω) (μ.prod μ)) :
    IntegrableOn g {p : α × α | p.2 ∈ S p.1} ((μ.restrict Ω).prod (μ.restrict Ω)) := by
  rw [IntegrableOn, Measure.prod_restrict, Measure.restrict_restrict hS]
  exact hg

private theorem slice_integrableOn_fst {α V : Type*} [MeasurableSpace α] {μ : Measure α}
    [SigmaFinite μ] [NormedAddCommGroup V] {S : α → Set α}
    (hS : MeasurableSet {p : α × α | p.2 ∈ S p.1}) {f : α → α → V}
    (hF : Integrable ({p : α × α | p.2 ∈ S p.1}.indicator fun p ↦ f p.1 p.2) (μ.prod μ)) :
    ∀ᵐ i ∂μ, IntegrableOn (f i) (S i) μ := by
  filter_upwards [hF.prod_right_ae] with i hi
  exact (integrable_indicator_iff (measurableSet_slice_fst hS i)).mp
    (hi.congr (Filter.Eventually.of_forall fun j ↦ (indicator_uncurry_eq_fst S f i j).symm))

private theorem slice_integrableOn_snd {α V : Type*} [MeasurableSpace α] {μ : Measure α}
    [SigmaFinite μ] [NormedAddCommGroup V] {S : α → Set α}
    (hS : MeasurableSet {p : α × α | p.2 ∈ S p.1}) {f : α → α → V}
    (hF : Integrable ({p : α × α | p.2 ∈ S p.1}.indicator fun p ↦ f p.1 p.2) (μ.prod μ)) :
    ∀ᵐ i ∂μ, IntegrableOn (fun j ↦ f j i) (dualSupport S i) μ := by
  filter_upwards [hF.swap.prod_right_ae] with i hi
  exact (integrable_indicator_iff (measurableSet_slice_snd hS i)).mp
    (hi.congr (Filter.Eventually.of_forall fun j ↦ (indicator_uncurry_eq_snd S f i j).symm))

section FubiniSwap

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Continuum dual-support Fubini swap.** On a $\sigma$-finite measure space $(\alpha, \mu)$,
for measurable $R_S = \{(i, j) \mid j \in S(i)\}$ and $F$ integrable on $R_S$,
$\int_\alpha \int_{S(i)} F(i, j)\, d\mu(j)\, d\mu(i)
  = \int_\alpha \int_{S'(i)} F(j, i)\, d\mu(j)\, d\mu(i)$. -/
theorem integral_integral_dualSupport {S : α → Set α}
    (hS : MeasurableSet {p : α × α | p.2 ∈ S p.1}) {F : α → α → E}
    (hF : IntegrableOn (Function.uncurry F) {p : α × α | p.2 ∈ S p.1} (μ.prod μ)) :
    ∫ i, ∫ j in S i, F i j ∂μ ∂μ = ∫ i, ∫ j in dualSupport S i, F j i ∂μ ∂μ := by
  let R : Set (α × α) := {p : α × α | p.2 ∈ S p.1}
  have hFR : Integrable (R.indicator (Function.uncurry F)) (μ.prod μ) :=
    (integrable_indicator_iff hS).mpr hF
  simp_rw [setIntegral_indicator_fst hS F, setIntegral_indicator_snd hS F]
  exact integral_integral_swap (f := fun i j ↦ R.indicator (Function.uncurry F) (i, j)) hFR

/-- **Set-integral continuum dual-support Fubini swap** on measurable $\Omega \subseteq \alpha$. -/
theorem setIntegral_setIntegral_dualSupport {Ω : Set α} (hΩ : MeasurableSet Ω)
    {S : α → Set α} (hS : MeasurableSet {p : α × α | p.2 ∈ S p.1}) {F : α → α → E}
    (hF : IntegrableOn (Function.uncurry F)
      ({p : α × α | p.2 ∈ S p.1} ∩ Ω ×ˢ Ω) (μ.prod μ)) :
    ∫ i in Ω, ∫ j in S i ∩ Ω, F i j ∂μ ∂μ =
      ∫ i in Ω, ∫ j in dualSupport S i ∩ Ω, F j i ∂μ ∂μ := by
  have hswap := integral_integral_dualSupport (μ := μ.restrict Ω) hS
    (integrableOn_prod_restrict hS hF)
  have hLHS : ∫ i in Ω, ∫ j in S i ∩ Ω, F i j ∂μ ∂μ =
      ∫ i, (∫ j in S i, F i j ∂(μ.restrict Ω)) ∂(μ.restrict Ω) :=
    setIntegral_congr_fun hΩ fun i _ ↦ by
      rw [Measure.restrict_restrict (measurableSet_slice_fst hS i)]
  have hRHS : ∫ i in Ω, ∫ j in dualSupport S i ∩ Ω, F j i ∂μ ∂μ =
      ∫ i, (∫ j in dualSupport S i, F j i ∂(μ.restrict Ω)) ∂(μ.restrict Ω) :=
    setIntegral_congr_fun hΩ fun i _ ↦ by
      rw [Measure.restrict_restrict (measurableSet_slice_snd hS i)]
  rw [hLHS, hRHS, hswap]

/-- Closed-domain set-integral continuum dual-support Fubini swap when
$\forall i \in \Omega, S(i) \subseteq \Omega$. -/
theorem setIntegral_setIntegral_dualSupport_of_subset {Ω : Set α} (hΩ : MeasurableSet Ω)
    {S : α → Set α} (hS : MeasurableSet {p : α × α | p.2 ∈ S p.1})
    (hSΩ : ∀ i ∈ Ω, S i ⊆ Ω) {F : α → α → E}
    (hF : IntegrableOn (Function.uncurry F)
      ({p : α × α | p.2 ∈ S p.1} ∩ Ω ×ˢ Ω) (μ.prod μ)) :
    ∫ i in Ω, ∫ j in S i, F i j ∂μ ∂μ =
      ∫ i in Ω, ∫ j in dualSupport S i ∩ Ω, F j i ∂μ ∂μ := by
  rw [← setIntegral_setIntegral_dualSupport hΩ hS hF]
  exact setIntegral_congr_fun hΩ fun i hi ↦ by rw [Set.inter_eq_left.mpr (hSΩ i hi)]

end FubiniSwap

section BilinearContinuumIBP

variable {α V W U : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]

/-- **Continuum work-conjugate dual-support integration by parts** for a continuous bilinear
pairing $B : V \to_L W \to_L U$ under product integrability on
$R_S = \{(i, j) \mid j \in S(i)\}$. -/
theorem integral_integral_sub_eq_dualSupport (B : V →L[ℝ] W →L[ℝ] U)
    {S : α → Set α} (hS : MeasurableSet {p : α × α | p.2 ∈ S p.1})
    {f : α → α → V} {v : α → W}
    (hf : IntegrableOn (fun p : α × α ↦ f p.1 p.2) {p : α × α | p.2 ∈ S p.1} (μ.prod μ))
    (hleft : IntegrableOn (fun p : α × α ↦ B (f p.1 p.2) (v p.2))
      {p : α × α | p.2 ∈ S p.1} (μ.prod μ))
    (hright : IntegrableOn (fun p : α × α ↦ B (f p.1 p.2) (v p.1))
      {p : α × α | p.2 ∈ S p.1} (μ.prod μ)) :
    ∫ i, ∫ j in S i, B (f i j) (v j - v i) ∂μ ∂μ =
      ∫ i, B (∫ j in dualSupport S i, f j i ∂μ - ∫ j in S i, f i j ∂μ) (v i) ∂μ := by
  let R : Set (α × α) := {p : α × α | p.2 ∈ S p.1}
  let G₁ : α × α → U := R.indicator fun p ↦ B (f p.1 p.2) (v p.2)
  let G₂ : α × α → U := R.indicator fun p ↦ B (f p.1 p.2) (v p.1)
  let F₀ : α × α → V := R.indicator fun p ↦ f p.1 p.2
  have hG₁ : Integrable G₁ (μ.prod μ) := (integrable_indicator_iff hS).mpr hleft
  have hG₂ : Integrable G₂ (μ.prod μ) := (integrable_indicator_iff hS).mpr hright
  have hF₀ : Integrable F₀ (μ.prod μ) := (integrable_indicator_iff hS).mpr hf
  have h_sub_ind : ∀ i j,
      (S i).indicator (fun y ↦ B (f i y) (v y - v i)) j = G₁ (i, j) - G₂ (i, j) := by
    intro i j
    by_cases hj : j ∈ S i
    · have hmem : (i, j) ∈ R := hj
      simp [G₁, G₂, Set.indicator_of_mem, hj, hmem, map_sub]
    · have hmem : (i, j) ∉ R := hj
      simp [G₁, G₂, Set.indicator_of_notMem, hj, hmem]
  have hLHS : ∫ i, ∫ j in S i, B (f i j) (v j - v i) ∂μ ∂μ =
      (∫ i, ∫ j, G₁ (j, i) ∂μ ∂μ) - ∫ i, ∫ j, G₂ (i, j) ∂μ ∂μ := by
    have hsplit : ∫ i, ∫ j in S i, B (f i j) (v j - v i) ∂μ ∂μ =
        ∫ i, ∫ j, (G₁ (i, j) - G₂ (i, j)) ∂μ ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun i ↦ ?_)
      dsimp only
      rw [← integral_indicator (measurableSet_slice_fst hS i)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun j ↦ h_sub_ind i j)
    rw [hsplit, integral_integral_sub hG₁ hG₂,
      integral_integral_swap (f := fun i j ↦ G₁ (i, j)) hG₁]
  have hG₁_ae : (fun i ↦ ∫ j, G₁ (j, i) ∂μ) =ᵐ[μ]
      fun i ↦ B (∫ j in dualSupport S i, f j i ∂μ) (v i) := by
    filter_upwards [slice_integrableOn_snd hS hF₀] with i hi
    have h_eq : (fun j ↦ G₁ (j, i)) =
        (dualSupport S i).indicator (fun j ↦ B (f j i) (v i)) := by
      ext j; exact indicator_uncurry_eq_snd S (fun x y ↦ B (f x y) (v y)) i j
    rw [h_eq, integral_indicator (measurableSet_slice_snd hS i)]
    exact (B.flip (v i)).integral_comp_comm hi
  have hG₂_ae : (fun i ↦ ∫ j, G₂ (i, j) ∂μ) =ᵐ[μ]
      fun i ↦ B (∫ j in S i, f i j ∂μ) (v i) := by
    filter_upwards [slice_integrableOn_fst hS hF₀] with i hi
    have h_eq : (fun j ↦ G₂ (i, j)) = (S i).indicator (fun j ↦ B (f i j) (v i)) := by
      ext j; exact indicator_uncurry_eq_fst S (fun x y ↦ B (f x y) (v x)) i j
    rw [h_eq, integral_indicator (measurableSet_slice_fst hS i)]
    exact (B.flip (v i)).integral_comp_comm hi
  have hInt₁ : Integrable (fun i ↦ B (∫ j in dualSupport S i, f j i ∂μ) (v i)) μ :=
    hG₁.integral_prod_right.congr hG₁_ae
  have hInt₂ : Integrable (fun i ↦ B (∫ j in S i, f i j ∂μ) (v i)) μ :=
    hG₂.integral_prod_left.congr hG₂_ae
  rw [hLHS, integral_congr_ae hG₁_ae, integral_congr_ae hG₂_ae, ← integral_sub hInt₁ hInt₂]
  refine integral_congr_ae (Filter.Eventually.of_forall fun i ↦ ?_)
  dsimp only
  rw [← sub_apply, ← map_sub]

/-- **Set-integral continuum work-conjugate dual-support integration by parts** on measurable
$\Omega \subseteq \alpha$. -/
theorem setIntegral_setIntegral_sub_eq_dualSupport (B : V →L[ℝ] W →L[ℝ] U)
    {Ω : Set α} (hΩ : MeasurableSet Ω)
    {S : α → Set α} (hS : MeasurableSet {p : α × α | p.2 ∈ S p.1})
    {f : α → α → V} {v : α → W}
    (hf : IntegrableOn (fun p : α × α ↦ f p.1 p.2)
      ({p : α × α | p.2 ∈ S p.1} ∩ Ω ×ˢ Ω) (μ.prod μ))
    (hleft : IntegrableOn (fun p : α × α ↦ B (f p.1 p.2) (v p.2))
      ({p : α × α | p.2 ∈ S p.1} ∩ Ω ×ˢ Ω) (μ.prod μ))
    (hright : IntegrableOn (fun p : α × α ↦ B (f p.1 p.2) (v p.1))
      ({p : α × α | p.2 ∈ S p.1} ∩ Ω ×ˢ Ω) (μ.prod μ)) :
    ∫ i in Ω, ∫ j in S i ∩ Ω, B (f i j) (v j - v i) ∂μ ∂μ =
      ∫ i in Ω, B (∫ j in dualSupport S i ∩ Ω, f j i ∂μ -
        ∫ j in S i ∩ Ω, f i j ∂μ) (v i) ∂μ := by
  have hibp := integral_integral_sub_eq_dualSupport (μ := μ.restrict Ω) B hS
    (integrableOn_prod_restrict hS hf) (integrableOn_prod_restrict hS hleft)
    (integrableOn_prod_restrict hS hright)
  have hLHS : ∫ i in Ω, ∫ j in S i ∩ Ω, B (f i j) (v j - v i) ∂μ ∂μ =
      ∫ i, (∫ j in S i, B (f i j) (v j - v i) ∂(μ.restrict Ω)) ∂(μ.restrict Ω) :=
    setIntegral_congr_fun hΩ fun i _ ↦ by
      rw [Measure.restrict_restrict (measurableSet_slice_fst hS i)]
  have hRHS : ∫ i in Ω, B (∫ j in dualSupport S i ∩ Ω, f j i ∂μ -
        ∫ j in S i ∩ Ω, f i j ∂μ) (v i) ∂μ =
      ∫ i, (B (∫ j in dualSupport S i, f j i ∂(μ.restrict Ω) -
        ∫ j in S i, f i j ∂(μ.restrict Ω)) (v i)) ∂(μ.restrict Ω) :=
    setIntegral_congr_fun hΩ fun i _ ↦ by
      rw [Measure.restrict_restrict (measurableSet_slice_snd hS i),
        Measure.restrict_restrict (measurableSet_slice_fst hS i)]
  rw [hLHS, hRHS, hibp]

/-- Closed-domain set-integral work-conjugate IBP when
$\forall i \in \Omega, S(i) \subseteq \Omega$. -/
theorem setIntegral_setIntegral_sub_eq_dualSupport_of_subset (B : V →L[ℝ] W →L[ℝ] U)
    {Ω : Set α} (hΩ : MeasurableSet Ω)
    {S : α → Set α} (hS : MeasurableSet {p : α × α | p.2 ∈ S p.1})
    (hSΩ : ∀ i ∈ Ω, S i ⊆ Ω) {f : α → α → V} {v : α → W}
    (hf : IntegrableOn (fun p : α × α ↦ f p.1 p.2)
      ({p : α × α | p.2 ∈ S p.1} ∩ Ω ×ˢ Ω) (μ.prod μ))
    (hleft : IntegrableOn (fun p : α × α ↦ B (f p.1 p.2) (v p.2))
      ({p : α × α | p.2 ∈ S p.1} ∩ Ω ×ˢ Ω) (μ.prod μ))
    (hright : IntegrableOn (fun p : α × α ↦ B (f p.1 p.2) (v p.1))
      ({p : α × α | p.2 ∈ S p.1} ∩ Ω ×ˢ Ω) (μ.prod μ)) :
    ∫ i in Ω, ∫ j in S i, B (f i j) (v j - v i) ∂μ ∂μ =
      ∫ i in Ω, B (∫ j in dualSupport S i ∩ Ω, f j i ∂μ -
        ∫ j in S i, f i j ∂μ) (v i) ∂μ := by
  have hibp := setIntegral_setIntegral_sub_eq_dualSupport B hΩ hS hf hleft hright
  have hLHS : ∫ i in Ω, ∫ j in S i, B (f i j) (v j - v i) ∂μ ∂μ =
      ∫ i in Ω, ∫ j in S i ∩ Ω, B (f i j) (v j - v i) ∂μ ∂μ :=
    setIntegral_congr_fun hΩ fun i hi ↦ by rw [Set.inter_eq_left.mpr (hSΩ i hi)]
  have hRHS : ∫ i in Ω, B (∫ j in dualSupport S i ∩ Ω, f j i ∂μ -
        ∫ j in S i, f i j ∂μ) (v i) ∂μ =
      ∫ i in Ω, B (∫ j in dualSupport S i ∩ Ω, f j i ∂μ -
        ∫ j in S i ∩ Ω, f i j ∂μ) (v i) ∂μ :=
    setIntegral_congr_fun hΩ fun i hi ↦ by rw [Set.inter_eq_left.mpr (hSΩ i hi)]
  rw [hLHS, hRHS, hibp]

/-- Closed-support set-integral work-conjugate IBP when
$\forall i \in \Omega, S(i) \subseteq \Omega$ and $\forall i \notin \Omega, S(i) = \emptyset$. -/
theorem setIntegral_setIntegral_sub_eq_dualSupport_of_closed (B : V →L[ℝ] W →L[ℝ] U)
    {Ω : Set α} (hΩ : MeasurableSet Ω)
    {S : α → Set α} (hS : MeasurableSet {p : α × α | p.2 ∈ S p.1})
    (hSΩ : ∀ i ∈ Ω, S i ⊆ Ω) (hS_out : ∀ i, i ∉ Ω → S i = ∅)
    {f : α → α → V} {v : α → W}
    (hf : IntegrableOn (fun p : α × α ↦ f p.1 p.2)
      ({p : α × α | p.2 ∈ S p.1} ∩ Ω ×ˢ Ω) (μ.prod μ))
    (hleft : IntegrableOn (fun p : α × α ↦ B (f p.1 p.2) (v p.2))
      ({p : α × α | p.2 ∈ S p.1} ∩ Ω ×ˢ Ω) (μ.prod μ))
    (hright : IntegrableOn (fun p : α × α ↦ B (f p.1 p.2) (v p.1))
      ({p : α × α | p.2 ∈ S p.1} ∩ Ω ×ˢ Ω) (μ.prod μ)) :
    ∫ i in Ω, ∫ j in S i, B (f i j) (v j - v i) ∂μ ∂μ =
      ∫ i in Ω, B (∫ j in dualSupport S i, f j i ∂μ -
        ∫ j in S i, f i j ∂μ) (v i) ∂μ := by
  have hibp := setIntegral_setIntegral_sub_eq_dualSupport_of_subset B hΩ hS hSΩ hf hleft hright
  have hdual : ∀ i, dualSupport S i ⊆ Ω := fun i j hj ↦ by
    by_contra hjΩ
    have hmem : i ∈ S j := hj
    rw [hS_out j hjΩ] at hmem
    exact hmem
  rw [hibp]
  exact setIntegral_congr_fun hΩ fun i _ ↦ by rw [Set.inter_eq_left.mpr (hdual i)]

/-- Symmetric-support collapse of continuum work-conjugate integration by parts when
$i \in S(j) \implies j \in S(i)$. -/
theorem integral_integral_sub_eq_of_symm (B : V →L[ℝ] W →L[ℝ] U)
    {S : α → Set α} (hS : MeasurableSet {p : α × α | p.2 ∈ S p.1})
    (hSymm : ∀ i j, i ∈ S j → j ∈ S i)
    {f : α → α → V} {v : α → W}
    (hf : IntegrableOn (fun p : α × α ↦ f p.1 p.2) {p : α × α | p.2 ∈ S p.1} (μ.prod μ))
    (hleft : IntegrableOn (fun p : α × α ↦ B (f p.1 p.2) (v p.2))
      {p : α × α | p.2 ∈ S p.1} (μ.prod μ))
    (hright : IntegrableOn (fun p : α × α ↦ B (f p.1 p.2) (v p.1))
      {p : α × α | p.2 ∈ S p.1} (μ.prod μ)) :
    ∫ i, ∫ j in S i, B (f i j) (v j - v i) ∂μ ∂μ =
      ∫ i, B (∫ j in S i, (f j i - f i j) ∂μ) (v i) ∂μ := by
  have hibp := integral_integral_sub_eq_dualSupport B hS hf hleft hright
  have hF : Integrable ({p : α × α | p.2 ∈ S p.1}.indicator fun p ↦ f p.1 p.2) (μ.prod μ) :=
    (integrable_indicator_iff hS).mpr hf
  have hsymm_set : dualSupport S = S := dualSupport_eq_self_of_symm hSymm
  have h_ae_eq : (fun i ↦ B (∫ j in dualSupport S i, f j i ∂μ - ∫ j in S i, f i j ∂μ) (v i))
      =ᵐ[μ] fun i ↦ B (∫ j in S i, (f j i - f i j) ∂μ) (v i) := by
    filter_upwards [slice_integrableOn_fst hS hF, slice_integrableOn_snd hS hF] with i h1 h2
    rw [hsymm_set] at h2 ⊢
    rw [integral_sub h2 h1]
  rw [hibp, integral_congr_ae h_ae_eq]

end BilinearContinuumIBP

/-- Real inner-product specialization of continuum dual-support integration by parts. -/
theorem integral_integral_inner_sub_eq_dualSupport {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {S : α → Set α} (hS : MeasurableSet {p : α × α | p.2 ∈ S p.1})
    {f : α → α → E} {v : α → E}
    (hf : IntegrableOn (fun p : α × α ↦ f p.1 p.2) {p : α × α | p.2 ∈ S p.1} (μ.prod μ))
    (hleft : IntegrableOn (fun p : α × α ↦ ⟪f p.1 p.2, v p.2⟫_ℝ)
      {p : α × α | p.2 ∈ S p.1} (μ.prod μ))
    (hright : IntegrableOn (fun p : α × α ↦ ⟪f p.1 p.2, v p.1⟫_ℝ)
      {p : α × α | p.2 ∈ S p.1} (μ.prod μ)) :
    ∫ i, ∫ j in S i, ⟪f i j, v j - v i⟫_ℝ ∂μ ∂μ =
      ∫ i, ⟪∫ j in dualSupport S i, f j i ∂μ - ∫ j in S i, f i j ∂μ, v i⟫_ℝ ∂μ :=
  integral_integral_sub_eq_dualSupport (innerSL ℝ) hS hf hleft hright

/-- Scalar `ℝ` specialization of continuum dual-support integration by parts. -/
theorem integral_integral_mul_sub_eq_dualSupport {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ]
    {S : α → Set α} (hS : MeasurableSet {p : α × α | p.2 ∈ S p.1})
    {f : α → α → ℝ} {v : α → ℝ}
    (hf : IntegrableOn (fun p : α × α ↦ f p.1 p.2) {p : α × α | p.2 ∈ S p.1} (μ.prod μ))
    (hleft : IntegrableOn (fun p : α × α ↦ f p.1 p.2 * v p.2)
      {p : α × α | p.2 ∈ S p.1} (μ.prod μ))
    (hright : IntegrableOn (fun p : α × α ↦ f p.1 p.2 * v p.1)
      {p : α × α | p.2 ∈ S p.1} (μ.prod μ)) :
    ∫ i, ∫ j in S i, f i j * (v j - v i) ∂μ ∂μ =
      ∫ i, (∫ j in dualSupport S i, f j i ∂μ - ∫ j in S i, f i j ∂μ) * v i ∂μ :=
  integral_integral_sub_eq_dualSupport (ContinuousLinearMap.mul ℝ ℝ) hS hf hleft hright

end ContinuumIBP

/-! ### Vector-valued and scalar fundamental lemma of the calculus of variations -/

section FundamentalLemma

open MeasureTheory Filter

open scoped ContDiff InnerProductSpace

private theorem integrable_smul_of_locallyIntegrableOn {E F : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {μ : Measure E} {g : E → F}
    (hg : LocallyIntegrableOn g U μ) {ψ : E → ℝ} (hψ_cont : Continuous ψ)
    (hψ_supp : HasCompactSupport ψ) (hψ_tsupp : tsupport ψ ⊆ U) :
    Integrable (fun x ↦ ψ x • g x) μ := by
  let K : Set E := tsupport ψ
  have hK : IsCompact K := hψ_supp
  have hind : K.indicator (fun x ↦ ψ x • g x) = fun x ↦ ψ x • g x := by
    refine Set.indicator_eq_self.mpr (Function.support_subset_iff'.mpr fun x hx ↦ ?_)
    simp [image_eq_zero_of_notMem_tsupport hx]
  rw [← hind, Set.indicator_smul]
  refine Integrable.smul_of_top_right ?_ (hψ_cont.memLp_top_of_hasCompactSupport hψ_supp μ)
  rw [integrable_indicator_iff hK.measurableSet]
  exact hg.integrableOn_compact_subset hψ_tsupp hK

section VectorFundamentalLemma

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Vector-valued Du Bois–Reymond fundamental lemma** (almost-everywhere vanishing). If $g$ is
locally integrable on an open subset $U$ of $E$ and
$\int_E \langle g(x), \varphi(x) \rangle\, d\mu(x) = 0$
for all $\varphi \in C_c^\infty(E; F)$ with $\mathrm{supp}(\varphi) \subseteq U$, then $g = 0$
$\mu$-a.e. on $U$. -/
theorem ae_eq_zero_of_integral_inner_contDiff_eq_zero {U : Set E} (hU : IsOpen U)
    {μ : Measure E} {g : E → F} (hg : LocallyIntegrableOn g U μ)
    (h : ∀ φ : E → F, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, ⟪g x, φ x⟫_ℝ ∂μ = 0) :
    ∀ᵐ x ∂μ, x ∈ U → g x = 0 := by
  refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hg
    fun ψ hψ_diff hψ_supp hψ_tsupp ↦ ?_
  have hint : Integrable (fun x ↦ ψ x • g x) μ :=
    integrable_smul_of_locallyIntegrableOn hg hψ_diff.continuous hψ_supp hψ_tsupp
  let b := stdOrthonormalBasis ℝ F
  rw [← b.sum_repr' (∫ x, ψ x • g x ∂μ)]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hcomp : ⟪b j, ∫ x, ψ x • g x ∂μ⟫_ℝ = 0 := by
    rw [← innerSL_apply_apply ℝ (b j), ← (innerSL ℝ (b j)).integral_comp_comm hint]
    have htest : ∫ x, ⟪g x, ψ x • b j⟫_ℝ ∂μ = 0 :=
      h (fun x ↦ ψ x • b j) (hψ_diff.smul contDiff_const) hψ_supp.smul_right
        ((tsupport_smul_subset_left ψ fun _ ↦ b j).trans hψ_tsupp)
    have heq : (fun x ↦ (innerSL ℝ (b j)) (ψ x • g x)) = fun x ↦ ⟪g x, ψ x • b j⟫_ℝ := by
      ext x; rw [innerSL_apply_apply, real_inner_comm, inner_smul_left, inner_smul_right]; simp
    rw [heq, htest]
  simp [hcomp]

/-- Set-integral version of the vector-valued Du Bois–Reymond fundamental lemma over $U$. -/
theorem ae_eq_zero_of_setIntegral_inner_contDiff_eq_zero {U : Set E} (hU : IsOpen U)
    {μ : Measure E} {g : E → F} (hg : LocallyIntegrableOn g U μ)
    (h : ∀ φ : E → F, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x in U, ⟪g x, φ x⟫_ℝ ∂μ = 0) :
    ∀ᵐ x ∂μ, x ∈ U → g x = 0 := by
  refine ae_eq_zero_of_integral_inner_contDiff_eq_zero hU hg
    fun φ hφ_diff hφ_supp hφ_tsupp ↦ ?_
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)]
  · exact h φ hφ_diff hφ_supp hφ_tsupp
  · intro x hx
    have hφx : φ x = 0 := image_eq_zero_of_notMem_tsupport fun htx ↦ hx (hφ_tsupp htx)
    simp [hφx]

/-- **Vector-valued Du Bois–Reymond fundamental lemma for continuous fields**: if $\mu$ is
strictly positive on nonempty open sets and $g$ is continuous on $U$, then $g = 0$ everywhere on
$U$. -/
theorem eqOn_zero_of_continuousOn_integral_inner_contDiff_eq_zero {U : Set E} (hU : IsOpen U)
    {μ : Measure E} [μ.IsOpenPosMeasure] {g : E → F}
    (hg : LocallyIntegrableOn g U μ) (hg_cont : ContinuousOn g U)
    (h : ∀ φ : E → F, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, ⟪g x, φ x⟫_ℝ ∂μ = 0) :
    ∀ x ∈ U, g x = 0 := by
  have hae : g =ᵐ[μ.restrict U] 0 :=
    (ae_restrict_iff' hU.measurableSet).mpr
      (ae_eq_zero_of_integral_inner_contDiff_eq_zero hU hg h)
  exact Measure.eqOn_open_of_ae_eq hae hU hg_cont continuousOn_const

/-- Set-integral pointwise vanishing version of the vector-valued Du Bois–Reymond fundamental
lemma for continuous fields. -/
theorem eqOn_zero_of_continuousOn_setIntegral_inner_contDiff_eq_zero {U : Set E} (hU : IsOpen U)
    {μ : Measure E} [μ.IsOpenPosMeasure] {g : E → F}
    (hg : LocallyIntegrableOn g U μ) (hg_cont : ContinuousOn g U)
    (h : ∀ φ : E → F, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x in U, ⟪g x, φ x⟫_ℝ ∂μ = 0) :
    ∀ x ∈ U, g x = 0 := by
  have hae : g =ᵐ[μ.restrict U] 0 :=
    (ae_restrict_iff' hU.measurableSet).mpr
      (ae_eq_zero_of_setIntegral_inner_contDiff_eq_zero hU hg h)
  exact Measure.eqOn_open_of_ae_eq hae hU hg_cont continuousOn_const

end VectorFundamentalLemma

section ScalarFundamentalLemma

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Scalar (`ℝ`) specialization of the Du Bois–Reymond fundamental lemma (a.e. vanishing). -/
theorem ae_eq_zero_of_integral_mul_contDiff_eq_zero {U : Set E} (hU : IsOpen U)
    {μ : Measure E} {g : E → ℝ} (hg : LocallyIntegrableOn g U μ)
    (h : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, g x * φ x ∂μ = 0) :
    ∀ᵐ x ∂μ, x ∈ U → g x = 0 :=
  ae_eq_zero_of_integral_inner_contDiff_eq_zero hU hg fun φ h1 h2 h3 ↦ by
    simpa [RCLike.inner_apply, mul_comm] using h φ h1 h2 h3

/-- Scalar (`ℝ`) set-integral specialization of the Du Bois–Reymond fundamental lemma. -/
theorem ae_eq_zero_of_setIntegral_mul_contDiff_eq_zero {U : Set E} (hU : IsOpen U)
    {μ : Measure E} {g : E → ℝ} (hg : LocallyIntegrableOn g U μ)
    (h : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x in U, g x * φ x ∂μ = 0) :
    ∀ᵐ x ∂μ, x ∈ U → g x = 0 :=
  ae_eq_zero_of_setIntegral_inner_contDiff_eq_zero hU hg fun φ h1 h2 h3 ↦ by
    simpa [RCLike.inner_apply, mul_comm] using h φ h1 h2 h3

/-- Scalar (`ℝ`) pointwise vanishing fundamental lemma for continuous functions on an open set. -/
theorem eqOn_zero_of_continuousOn_integral_mul_contDiff_eq_zero {U : Set E} (hU : IsOpen U)
    {μ : Measure E} [μ.IsOpenPosMeasure] {g : E → ℝ}
    (hg : LocallyIntegrableOn g U μ) (hg_cont : ContinuousOn g U)
    (h : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, g x * φ x ∂μ = 0) :
    ∀ x ∈ U, g x = 0 :=
  eqOn_zero_of_continuousOn_integral_inner_contDiff_eq_zero hU hg hg_cont fun φ h1 h2 h3 ↦ by
    simpa [RCLike.inner_apply, mul_comm] using h φ h1 h2 h3

/-- Scalar (`ℝ`) set-integral pointwise vanishing fundamental lemma for continuous functions. -/
theorem eqOn_zero_of_continuousOn_setIntegral_mul_contDiff_eq_zero {U : Set E} (hU : IsOpen U)
    {μ : Measure E} [μ.IsOpenPosMeasure] {g : E → ℝ}
    (hg : LocallyIntegrableOn g U μ) (hg_cont : ContinuousOn g U)
    (h : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x in U, g x * φ x ∂μ = 0) :
    ∀ x ∈ U, g x = 0 :=
  eqOn_zero_of_continuousOn_setIntegral_inner_contDiff_eq_zero hU hg hg_cont fun φ h1 h2 h3 ↦ by
    simpa [RCLike.inner_apply, mul_comm] using h φ h1 h2 h3

end ScalarFundamentalLemma

end FundamentalLemma

/-! ### Non-vacuity and asymmetric support witnesses -/

section Witnesses

/-- Concrete 4-particle asymmetric directed interaction support:
$S(0) = \{1, 2, 3\}$, $S(1) = \{2\}$, $S(2) = \{0, 1\}$, $S(3) = \{0, 2\}$. -/
def asymmetricFourSupport : Fin 4 → Finset (Fin 4)
  | 0 => {1, 2, 3}
  | 1 => {2}
  | 2 => {0, 1}
  | 3 => {0, 2}

/-- Explicit dual-support profile of `asymmetricFourSupport` ($S'(0) = \{2, 3\}$,
$S'(1) = \{0, 2\}$, $S'(2) = \{0, 1, 3\}$, $S'(3) = \{0\}$), proving $S' \ne S$. -/
theorem dualFinsetSupport_asymmetricFourSupport_ne :
    dualFinsetSupport Finset.univ asymmetricFourSupport 0 = {2, 3} ∧
    dualFinsetSupport Finset.univ asymmetricFourSupport 1 = {0, 2} ∧
    dualFinsetSupport Finset.univ asymmetricFourSupport 2 = {0, 1, 3} ∧
    dualFinsetSupport Finset.univ asymmetricFourSupport 3 = {0} ∧
    dualFinsetSupport Finset.univ asymmetricFourSupport ≠ asymmetricFourSupport := by
  have h0 : dualFinsetSupport Finset.univ asymmetricFourSupport 0 = {2, 3} := by decide
  have h1 : dualFinsetSupport Finset.univ asymmetricFourSupport 1 = {0, 2} := by decide
  have h2 : dualFinsetSupport Finset.univ asymmetricFourSupport 2 = {0, 1, 3} := by decide
  have h3 : dualFinsetSupport Finset.univ asymmetricFourSupport 3 = {0} := by decide
  refine ⟨h0, h1, h2, h3, fun heq ↦ ?_⟩
  have h0' := congrFun heq 0
  rw [h0] at h0'
  have hmem : (1 : Fin 4) ∈ ({2, 3} : Finset (Fin 4)) := by rw [h0']; decide
  revert hmem; decide

/-- Concrete 4-particle asymmetric scatter-add and dual-support integration-by-parts witness with
non-zero asymmetric bond forces and nodal displacements. -/
private theorem asymmetricFour_scatterAdd_ibp_witness :
    let f : Fin 4 → Fin 4 → ℝ := fun i j ↦ (i.1 : ℝ) + 2 * (j.1 : ℝ) + 1
    let v : Fin 4 → ℝ := fun i ↦ (i.1 : ℝ) ^ 2 + 1
    (∀ k : Fin 4, scatterAddForce Finset.univ asymmetricFourSupport f k =
      dualSupportStrongResidual Finset.univ asymmetricFourSupport f k) ∧
    (∑ k : Fin 4, scatterAddForce Finset.univ asymmetricFourSupport f k = 0) ∧
    (∑ i : Fin 4, ∑ j ∈ asymmetricFourSupport i, f i j * (v j - v i) =
      ∑ i : Fin 4,
        (∑ j ∈ dualFinsetSupport Finset.univ asymmetricFourSupport i, f j i -
          ∑ j ∈ asymmetricFourSupport i, f i j) * v i) ∧
    (∑ i : Fin 4, ∑ j ∈ asymmetricFourSupport i, f i j * (v j - v i) ≠ 0) := by
  intro f v
  have hS : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
      asymmetricFourSupport i ⊆ Finset.univ := fun _ _ ↦ Finset.subset_univ _
  refine ⟨fun k ↦ scatterAddForce_eq_dualSupportStrongResidual hS f (Finset.mem_univ k),
    sum_scatterAddForce_eq_zero hS f,
    sum_sum_sub_eq_dualFinsetSupport_mul hS f v, ?_⟩
  simp [f, v, asymmetricFourSupport, Fin.sum_univ_four]
  norm_num

/-- Constant-radius Euclidean balls on $\mathbb{R}^2$ satisfy $S' = S$. -/
theorem dualSupport_euclideanBall_eq_self (r : ℝ) :
    dualSupport (fun x : EuclideanSpace ℝ (Fin 2) ↦ Metric.ball x r) =
      fun x ↦ Metric.ball x r :=
  dualSupport_ball r

/-- Spatially varying interaction horizons $\delta(x) = \|x\| + 1$ on $\mathbb{R}^2$ yield
asymmetric dual supports ($S' \ne S$), witnessed at $x = 0$ and $y = \tfrac{3}{2} e_0$. -/
theorem dualSupport_variableHorizon_ne_self :
    let S : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
      fun x ↦ Metric.ball x (‖x‖ + 1)
    let y : EuclideanSpace ℝ (Fin 2) := (3 / 2 : ℝ) • EuclideanSpace.basisFun (Fin 2) ℝ 0
    y ∉ S 0 ∧ y ∈ dualSupport S 0 ∧ dualSupport S ≠ S := by
  intro S y
  have hy_norm : ‖y‖ = 3 / 2 := by
    simp [y, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  have hnot : y ∉ S 0 := by
    simp only [S, Metric.mem_ball, dist_zero_right, norm_zero, zero_add, hy_norm]
    norm_num
  have hmem : y ∈ dualSupport S 0 := by
    rw [mem_dualSupport_ball_radius, dist_zero_left, hy_norm]
    norm_num
  refine ⟨hnot, hmem, fun heq ↦ hnot ?_⟩
  rw [← heq]; exact hmem

/-- Continuum asymmetric interval witness on $\mathbb{R}$: the forward-looking stencil
$S(x) = (x, x + 1)$ has dual support $S'(x) = (x - 1, x)$. -/
theorem continuum_asymmetricInterval_dualSupport (x : ℝ) :
    dualSupport (fun y : ℝ ↦ Set.Ioo y (y + 1)) x = Set.Ioo (x - 1) x := by
  ext y
  rw [mem_dualSupport, Set.mem_Ioo, Set.mem_Ioo]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

end Witnesses

end PaperLib.NumericalAnalysis.NonlocalOperator
