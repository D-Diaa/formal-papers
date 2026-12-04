module

public import PaperLib.Analysis.PDE.HyperbolicGTV.EvolutionSystem
public import PaperLib.Analysis.PDE.HyperbolicGTV.RegularVariation
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Bressan–Marson Admissibility, Majda–Lopatinskii Stability, and Linear-Transport GTV Existence

This module develops the admissibility and interface-solvability infrastructure for
one-dimensional strictly hyperbolic systems of conservation laws with $N$ non-interacting simple
Lax-shock discontinuities, proves pointwise off-shock and two-sided shock-trace uniqueness from
spatial almost-everywhere equality, and establishes Majda–Lopatinskii interface solvability and
global linear-transport generalized tangent vector (GTV) existence strictly under standard Lean
axioms.

## Main definitions

- `shockLopatinskiiBasis`, `shockLopatinskiiFluxBasis`: Majda–Lopatinskii shock-transverse and
  flux-weighted vector families across a simple $k_\alpha$-shock.
- `IsBressanMarsonHyperbolicSystem`, `IsAdmissibleSimpleDiscontinuity`,
  `IsAdmissiblePiecewiseLipschitzShockSolution`, `IsShockCompatibleInitialRV`,
  `IsClassicalBressanMarsonGTVSolution`, `IsPiecewiseC2ShockCompatible`: Bressan–Marson system,
  simple-shock, initial regular-variation, classical GTV solution, and piecewise-$C^2$
  compatibility predicates.

## Main results

- `linearIndependent_shockLopatinskiiBasis_fin_one`,
  `linearIndependent_shockLopatinskiiBasis_fin_two_one`,
  `linearIndependent_shockLopatinskiiBasis_fin_two_zero`,
  `existsUnique_outgoing_of_shockLopatinskiiBasis`: low-dimensional Majda–Lopatinskii linear
  independence criteria and unique outgoing-wave / shift-rate solvability.
- `eq_on_shockComplement_of_ae_eq`, `trace_right_eq_on_shockCurve_of_ae_eq`,
  `trace_left_eq_on_shockCurve_of_ae_eq`: off-shock pointwise uniqueness and two-sided shock-trace
  uniqueness from spatial almost-everywhere equality.
- `linearTransport_gtv_global_existence_baseCase`, `exists_not_isBressanMarsonHyperbolicSystem`,
  `exists_not_isAdmissibleSimpleDiscontinuity`, `exists_not_isClassicalBressanMarsonGTVSolution`:
  global linear-transport GTV existence base case and admissibility non-tautology witnesses.

## References

- A. Bressan and A. Marson, *A variational calculus for discontinuous solutions of systems of
  conservation laws*, Comm. Partial Differential Equations 20 (1995), no. 9–10, 1491–1552.
  DOI: `10.1080/03605309508821142`.
- A. Bressan, *Hyperbolic Systems of Conservation Laws*, Oxford University Press, 2000.
  DOI: `10.1093/oso/9780198507000.001.0001`.
- P. D. Lax, *Hyperbolic Systems of Conservation Laws and the Mathematical Theory of Shock Waves*,
  SIAM, 1973. DOI: `10.1137/1.9781611970562`.
-/

public section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Interval
open PaperLib.Analysis.PDE.HyperbolicGTV

namespace PaperLib.PDE.HyperbolicGTV

/-! ### Section 1: Majda–Lopatinskii Shock-Transverse Basis and Standard Lean axioms Solvability -/

section LopatinskiiBasis

variable {n : ℕ}

/-- One-dimensional Majda–Lopatinskii shock-transverse vector family across a $k_\alpha$-shock
connecting left state $u^-$ to right state $u^+$: maps $i < k_\alpha$ to the outgoing left-side
right eigenvector $r_i(u^-, u^-)$, maps $k_\alpha$ to the shock jump $u^+ - u^-$, and maps
$i > k_\alpha$ to the outgoing right-side right eigenvector $r_i(u^+, u^+)$. -/
noncomputable def shockLopatinskiiBasis
    (r : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ)
    (kα : Fin n) (uPlus uMinus : Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun i ↦
    if i < kα then r i (uMinus, uMinus)
    else if i = kα then uPlus - uMinus
    else r i (uPlus, uPlus)

lemma shockLopatinskiiBasis_def
    (r : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ)
    (kα : Fin n) (uPlus uMinus : Fin n → ℝ) :
    shockLopatinskiiBasis r kα uPlus uMinus =
      fun i ↦
        if i < kα then r i (uMinus, uMinus)
        else if i = kα then uPlus - uMinus
        else r i (uPlus, uPlus) := by
  ext i
  simp [shockLopatinskiiBasis]

@[simp, grind =]
lemma shockLopatinskiiBasis_self
    (r : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ)
    (kα : Fin n) (uPlus uMinus : Fin n → ℝ) :
    shockLopatinskiiBasis r kα uPlus uMinus kα = uPlus - uMinus := by
  simp [shockLopatinskiiBasis]

lemma shockLopatinskiiBasis_of_lt
    (r : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ)
    {kα i : Fin n} (uPlus uMinus : Fin n → ℝ) (hi : i < kα) :
    shockLopatinskiiBasis r kα uPlus uMinus i = r i (uMinus, uMinus) := by
  simp [shockLopatinskiiBasis, hi]

lemma shockLopatinskiiBasis_of_gt
    (r : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ)
    {kα i : Fin n} (uPlus uMinus : Fin n → ℝ) (hi : kα < i) :
    shockLopatinskiiBasis r kα uPlus uMinus i = r i (uPlus, uPlus) := by
  simp [shockLopatinskiiBasis, lt_asymm hi, hi.ne']

/-- Flux-weighted Majda–Lopatinskii vector family appearing on the left-hand side of the linearized
Rankine–Hugoniot jump equation $(A(u^+) - s I) w^+ - (A(u^-) - s I) w^- = \xi'(u^+ - u^-)$ when
outgoing characteristic amplitudes and shock shift rate are collected:
$(s - \lambda_i(u^-, u^-)) r_i(u^-, u^-)$ for $i < k_\alpha$, $u^+ - u^-$ for $i = k_\alpha$, and
$(\lambda_i(u^+, u^+) - s) r_i(u^+, u^+)$ for $i > k_\alpha$. -/
noncomputable def shockLopatinskiiFluxBasis
    (lam : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (r : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ)
    (kα : Fin n) (s : ℝ) (uPlus uMinus : Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun i ↦
    if i < kα then (s - lam i (uMinus, uMinus)) • r i (uMinus, uMinus)
    else if i = kα then uPlus - uMinus
    else (lam i (uPlus, uPlus) - s) • r i (uPlus, uPlus)

lemma shockLopatinskiiFluxBasis_def
    (lam : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (r : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ)
    (kα : Fin n) (s : ℝ) (uPlus uMinus : Fin n → ℝ) :
    shockLopatinskiiFluxBasis lam r kα s uPlus uMinus =
      fun i ↦
        if i < kα then (s - lam i (uMinus, uMinus)) • r i (uMinus, uMinus)
        else if i = kα then uPlus - uMinus
        else (lam i (uPlus, uPlus) - s) • r i (uPlus, uPlus) := by
  ext i
  simp [shockLopatinskiiFluxBasis]

/-- For scalar conservation laws ($n = 1$), any non-trivial jump $u^+ \neq u^-$ makes
`shockLopatinskiiBasis` linearly independent over $\mathbb{R}$. -/
theorem linearIndependent_shockLopatinskiiBasis_fin_one
    (r : Fin 1 → (Fin 1 → ℝ) × (Fin 1 → ℝ) → Fin 1 → ℝ)
    (kα : Fin 1) {uPlus uMinus : Fin 1 → ℝ} (hne : uPlus ≠ uMinus) :
    LinearIndependent ℝ (shockLopatinskiiBasis r kα uPlus uMinus) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
  have hk : kα = 0 := Subsingleton.elim kα 0
  have hi : i = 0 := Subsingleton.elim i 0
  subst hk; subst hi
  have h0 : c 0 • (uPlus - uMinus) = 0 := by
    simpa [Fin.sum_univ_one, shockLopatinskiiBasis] using hc
  exact (smul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hne)

/-- For $2 \times 2$ hyperbolic systems ($n = 2$), across a 2-shock ($k_\alpha = 1$),
`shockLopatinskiiBasis` is linearly independent whenever $r_0(u^-, u^-) \neq 0$ is orthogonal to a
vector $l_1$ that pairs non-trivially with the shock jump $u^+ - u^-$. -/
theorem linearIndependent_shockLopatinskiiBasis_fin_two_one
    {r : Fin 2 → (Fin 2 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ}
    {uPlus uMinus l₁ : Fin 2 → ℝ}
    (hr₀ : r 0 (uMinus, uMinus) ≠ 0)
    (horth : l₁ ⬝ᵥ r 0 (uMinus, uMinus) = 0)
    (hjump : l₁ ⬝ᵥ (uPlus - uMinus) ≠ 0) :
    LinearIndependent ℝ (shockLopatinskiiBasis r 1 uPlus uMinus) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
  have hsum : c 0 • r 0 (uMinus, uMinus) + c 1 • (uPlus - uMinus) = 0 := by
    simpa [Fin.sum_univ_two, shockLopatinskiiBasis] using hc
  have hdot : l₁ ⬝ᵥ (c 0 • r 0 (uMinus, uMinus) + c 1 • (uPlus - uMinus)) = 0 := by
    rw [hsum, dotProduct_zero]
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, horth, smul_eq_mul, mul_zero, zero_add,
    smul_eq_mul] at hdot
  have hc1 : c 1 = 0 := (mul_eq_zero.mp hdot).resolve_right hjump
  have hc0_smul : c 0 • r 0 (uMinus, uMinus) = 0 := by simpa [hc1] using hsum
  have hc0 : c 0 = 0 := (smul_eq_zero.mp hc0_smul).resolve_right hr₀
  fin_cases i
  · exact hc0
  · exact hc1

/-- For $2 \times 2$ hyperbolic systems ($n = 2$), across a 1-shock ($k_\alpha = 0$),
`shockLopatinskiiBasis` is linearly independent whenever $r_1(u^+, u^+) \neq 0$ is orthogonal to a
vector $l_0$ that pairs non-trivially with the shock jump $u^+ - u^-$. -/
theorem linearIndependent_shockLopatinskiiBasis_fin_two_zero
    {r : Fin 2 → (Fin 2 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ}
    {uPlus uMinus l₀ : Fin 2 → ℝ}
    (hr₁ : r 1 (uPlus, uPlus) ≠ 0)
    (horth : l₀ ⬝ᵥ r 1 (uPlus, uPlus) = 0)
    (hjump : l₀ ⬝ᵥ (uPlus - uMinus) ≠ 0) :
    LinearIndependent ℝ (shockLopatinskiiBasis r 0 uPlus uMinus) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
  have hsum : c 0 • (uPlus - uMinus) + c 1 • r 1 (uPlus, uPlus) = 0 := by
    simpa [Fin.sum_univ_two, shockLopatinskiiBasis] using hc
  have hdot : l₀ ⬝ᵥ (c 0 • (uPlus - uMinus) + c 1 • r 1 (uPlus, uPlus)) = 0 := by
    rw [hsum, dotProduct_zero]
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, horth, smul_zero, add_zero,
    smul_eq_mul] at hdot
  have hc0 : c 0 = 0 := (mul_eq_zero.mp hdot).resolve_right hjump
  have hc1_smul : c 1 • r 1 (uPlus, uPlus) = 0 := by simpa [hc0] using hsum
  have hc1 : c 1 = 0 := (smul_eq_zero.mp hc1_smul).resolve_right hr₁
  fin_cases i
  · exact hc0
  · exact hc1

/-- Standard Lean axioms Majda–Lopatinskii interface solvability: when `shockLopatinskiiBasis` is
  linearly
independent and outgoing characteristic speeds are strictly separated from the shock speed $s$,
every incoming right-hand side $g \in \mathbb{R}^n$ admits a unique outgoing amplitude and
shift-rate vector $c \in \mathbb{R}^n$ expanding $g$ in `shockLopatinskiiFluxBasis`. -/
theorem existsUnique_outgoing_of_shockLopatinskiiBasis
    {lam : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → ℝ}
    {r : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ}
    {kα : Fin n} {s : ℝ} {uPlus uMinus : Fin n → ℝ}
    (hli : LinearIndependent ℝ (shockLopatinskiiBasis r kα uPlus uMinus))
    (hout_left : ∀ i : Fin n, i < kα → lam i (uMinus, uMinus) < s)
    (hout_right : ∀ i : Fin n, kα < i → s < lam i (uPlus, uPlus))
    (g : Fin n → ℝ) :
    ∃! c : Fin n → ℝ,
      ∑ i : Fin n, c i • shockLopatinskiiFluxBasis lam r kα s uPlus uMinus i = g := by
  classical
  let μ : Fin n → ℝ := fun i ↦
    if i < kα then s - lam i (uMinus, uMinus)
    else if i = kα then 1
    else lam i (uPlus, uPlus) - s
  have hμ_ne : ∀ i : Fin n, μ i ≠ 0 := fun i ↦ by
    dsimp only [μ]
    split_ifs with hlt heq
    · exact sub_ne_zero.mpr (hout_left i hlt).ne'
    · exact one_ne_zero
    · have hgt : kα < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      exact sub_ne_zero.mpr (hout_right i hgt).ne'
  have hflux_eq : ∀ i : Fin n,
      shockLopatinskiiFluxBasis lam r kα s uPlus uMinus i =
        μ i • shockLopatinskiiBasis r kα uPlus uMinus i := fun i ↦ by
    dsimp only [shockLopatinskiiFluxBasis, shockLopatinskiiBasis, μ]
    split_ifs <;> simp
  have hli_flux : LinearIndependent ℝ (shockLopatinskiiFluxBasis lam r kα s uPlus uMinus) := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    have hc' : ∑ j : Fin n, (c j * μ j) • shockLopatinskiiBasis r kα uPlus uMinus j = 0 := by
      simpa [hflux_eq, mul_smul] using hc
    have hci := Fintype.linearIndependent_iff.mp hli (fun j ↦ c j * μ j) hc' i
    exact (mul_eq_zero.mp hci).resolve_right (hμ_ne i)
  let B : Module.Basis (Fin n) ℝ (Fin n → ℝ) := basisOfPiSpaceOfLinearIndependent hli_flux
  have hB_coe : ⇑B = shockLopatinskiiFluxBasis lam r kα s uPlus uMinus :=
    coe_basisOfPiSpaceOfLinearIndependent hli_flux
  refine ⟨B.repr g, ?_, fun c hc ↦ ?_⟩
  · simpa [hB_coe] using B.sum_repr g
  · ext i
    rw [← sub_eq_zero]
    refine Fintype.linearIndependent_iff.mp hli_flux (c - B.repr g) ?_ i
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hc]
    have hsum : ∑ x : Fin n, B.repr g x • shockLopatinskiiFluxBasis lam r kα s uPlus uMinus x = g :=
      by simpa [hB_coe] using B.sum_repr g
    rw [hsum, sub_self]

end LopatinskiiBasis

/-! ### Section 2: Bressan–Marson Admissibility and Compatibility Predicates -/

section AdmissibilityPredicates

variable {n N : ℕ}

/-- Complete Bressan–Marson strictly hyperbolic conservation-law hypotheses on an open state domain
$G \subseteq \mathbb{R}^n$: positive dimension $1 \le n$, convex open core $U_K \subseteq G$ and
compact convex state region $K \subseteq U_K$, $C^3$ flux $f$ on $G$, strict hyperbolicity of the
averaged Jacobian $\bar{A}(u^+, u^-)$ on $U_K \times U_K$ with $C^2$ biorthogonal eigenpairs
`lamAvg`, `lAvg`, `rAvg`, non-overlapping characteristic speed ranges across $U_K \times U_K$, and
the Lax dichotomy (each characteristic family is genuinely nonlinear or linearly degenerate on
$U_K$). -/
def IsBressanMarsonHyperbolicSystem (n : ℕ) (f : (Fin n → ℝ) → (Fin n → ℝ))
    (G U_K K : Set (Fin n → ℝ))
    (lamAvg : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (lAvg rAvg : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ) : Prop :=
  1 ≤ n ∧ IsOpen G ∧ IsOpen U_K ∧ Convex ℝ U_K ∧ U_K ⊆ G ∧ IsCompact K ∧ Convex ℝ K ∧ K ⊆ U_K ∧
  ContDiffOn ℝ 3 f G ∧
  (∀ p ∈ U_K ×ˢ U_K,
    IsStrictlyHyperbolicAt (averagedJacobian (jacobianMatrix f) p.1 p.2)
      (fun i ↦ lamAvg i p) (fun i ↦ lAvg i p) (fun i ↦ rAvg i p)) ∧
  (∀ i : Fin n,
    ContDiffOn ℝ 2 (lamAvg i) (U_K ×ˢ U_K) ∧
    ContDiffOn ℝ 2 (lAvg i) (U_K ×ˢ U_K) ∧
    ContDiffOn ℝ 2 (rAvg i) (U_K ×ˢ U_K)) ∧
  (∀ i j : Fin n, i < j → ∀ p ∈ U_K ×ˢ U_K, ∀ q ∈ U_K ×ˢ U_K, lamAvg i p < lamAvg j q) ∧
  (∀ i : Fin n,
    IsGenuinelyNonlinearField (fun u ↦ lamAvg i (u, u)) (fun u ↦ rAvg i (u, u)) U_K ∨
    IsLinearlyDegenerateField (fun u ↦ lamAvg i (u, u)) (fun u ↦ rAvg i (u, u)) U_K)

@[grind =]
lemma isBressanMarsonHyperbolicSystem_iff {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {G U_K K : Set (Fin n → ℝ)}
    {lamAvg : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → ℝ}
    {lAvg rAvg : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ} :
    IsBressanMarsonHyperbolicSystem n f G U_K K lamAvg lAvg rAvg ↔
      1 ≤ n ∧ IsOpen G ∧ IsOpen U_K ∧ Convex ℝ U_K ∧ U_K ⊆ G ∧ IsCompact K ∧ Convex ℝ K ∧
      K ⊆ U_K ∧ ContDiffOn ℝ 3 f G ∧
      (∀ p ∈ U_K ×ˢ U_K,
        IsStrictlyHyperbolicAt (averagedJacobian (jacobianMatrix f) p.1 p.2)
          (fun i ↦ lamAvg i p) (fun i ↦ lAvg i p) (fun i ↦ rAvg i p)) ∧
      (∀ i : Fin n,
        ContDiffOn ℝ 2 (lamAvg i) (U_K ×ˢ U_K) ∧
        ContDiffOn ℝ 2 (lAvg i) (U_K ×ˢ U_K) ∧
        ContDiffOn ℝ 2 (rAvg i) (U_K ×ˢ U_K)) ∧
      (∀ i j : Fin n, i < j → ∀ p ∈ U_K ×ˢ U_K, ∀ q ∈ U_K ×ˢ U_K, lamAvg i p < lamAvg j q) ∧
      (∀ i : Fin n,
        IsGenuinelyNonlinearField (fun u ↦ lamAvg i (u, u)) (fun u ↦ rAvg i (u, u)) U_K ∨
        IsLinearlyDegenerateField (fun u ↦ lamAvg i (u, u)) (fun u ↦ rAvg i (u, u)) U_K) := Iff.rfl

/-- Admissibility of a single simple $k$-shock between left state $u^-$ and right state $u^+$ with
speed $s$: averaged Rankine–Hugoniot jump balance at $s = \lambda_k(u^+, u^-)$, non-zero $k$-shock
amplitude $\langle l_k(u^+, u^-), u^+ - u^- \rangle \neq 0$, strict Lax shock entropy inequalities
$\lambda_k(u^+, u^+) < s < \lambda_k(u^-, u^-)$, and Majda–Lopatinskii linear independence of
`shockLopatinskiiBasis rAvg k uPlus uMinus`. -/
def IsAdmissibleSimpleDiscontinuity
    (f : (Fin n → ℝ) → (Fin n → ℝ))
    (lamAvg : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (lAvg rAvg : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ)
    (k : Fin n) (s : ℝ) (uPlus uMinus : Fin n → ℝ) : Prop :=
  s = lamAvg k (uPlus, uMinus) ∧
  SatisfiesAveragedRankineHugoniot (jacobianMatrix f) s uPlus uMinus ∧
  lAvg k (uPlus, uMinus) ⬝ᵥ (uPlus - uMinus) ≠ 0 ∧
  lamAvg k (uPlus, uPlus) < s ∧
  s < lamAvg k (uMinus, uMinus) ∧
  LinearIndependent ℝ (shockLopatinskiiBasis rAvg k uPlus uMinus)

@[grind =]
lemma isAdmissibleSimpleDiscontinuity_iff
    {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {lamAvg : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → ℝ}
    {lAvg rAvg : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ}
    {k : Fin n} {s : ℝ} {uPlus uMinus : Fin n → ℝ} :
    IsAdmissibleSimpleDiscontinuity f lamAvg lAvg rAvg k s uPlus uMinus ↔
      s = lamAvg k (uPlus, uMinus) ∧
      SatisfiesAveragedRankineHugoniot (jacobianMatrix f) s uPlus uMinus ∧
      lAvg k (uPlus, uMinus) ⬝ᵥ (uPlus - uMinus) ≠ 0 ∧
      lamAvg k (uPlus, uPlus) < s ∧
      s < lamAvg k (uMinus, uMinus) ∧
      LinearIndependent ℝ (shockLopatinskiiBasis rAvg k uPlus uMinus) := Iff.rfl

/-- Admissibility predicate for a piecewise Lipschitz entropy solution $u$ on $[0, T]$ ($T > 0$)
taking values in $K$ with initial datum $\bar{u}$ and $N$ strictly ordered $C^1$ compressive
Lax-shock curves $x_0(t) < \dots < x_{N-1}(t)$: uniform spatial piecewise Lipschitz bound,
continuity and local spacetime Lipschitz continuity away from the shock graphs, almost-everywhere
conservation $\partial_t u + \partial_x f(u) = 0$ on $(0, T) \times \mathbb{R}$, and spatial
one-sided limits $u^\pm_\alpha(t)$ satisfying `IsAdmissibleSimpleDiscontinuity` at speed
$x_\alpha'(t)$. -/
def IsAdmissiblePiecewiseLipschitzShockSolution
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (K : Set (Fin n → ℝ))
    (lamAvg : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (lAvg rAvg : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ)
    (kJ : Fin N → Fin n) (T : ℝ)
    (u : ℝ → ℝ → Fin n → ℝ) (uBar : ℝ → Fin n → ℝ)
    (xJ : ℝ → Fin N → ℝ) (uPlus uMinus : ℝ → Fin N → Fin n → ℝ) : Prop :=
  0 < T ∧ SatisfiesInitialCondition u uBar ∧ (∀ t ∈ Icc 0 T, ∀ x : ℝ, u t x ∈ K) ∧
  (∃ L : ℝ≥0, ∀ t ∈ Icc 0 T, IsPiecewiseLipschitzWithJumps L (xJ t) (u t)) ∧
  ContinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2)
    {q : ℝ × ℝ | q.1 ∈ Icc 0 T ∧ ∀ α : Fin N, q.2 ≠ xJ q.1 α} ∧
  (∀ K_st ⊆ {q : ℝ × ℝ | q.1 ∈ Icc 0 T ∧ ∀ α : Fin N, q.2 ≠ xJ q.1 α}, IsCompact K_st →
    ∃ C : ℝ≥0, LipschitzOnWith C (fun q : ℝ × ℝ ↦ u q.1 q.2) K_st) ∧
  (∀ᵐ q : ℝ × ℝ ∂volume.restrict (Ioo 0 T ×ˢ univ),
    ∀ i : Fin n,
      DifferentiableAt ℝ (fun t ↦ u t q.2 i) q.1 ∧
      DifferentiableAt ℝ (fun x ↦ f (u q.1 x) i) q.2 ∧
      deriv (fun t ↦ u t q.2 i) q.1 + deriv (fun x ↦ f (u q.1 x) i) q.2 = 0) ∧
  (∀ α : Fin N, ContDiffOn ℝ 1 (fun t ↦ xJ t α) (Icc 0 T)) ∧
  (∀ t ∈ Icc 0 T, ∀ α : Fin N,
    Tendsto (fun x ↦ u t x) (𝓝[>] xJ t α) (𝓝 (uPlus t α)) ∧
    Tendsto (fun x ↦ u t x) (𝓝[<] xJ t α) (𝓝 (uMinus t α)) ∧
    IsAdmissibleSimpleDiscontinuity f lamAvg lAvg rAvg (kJ α)
      (derivWithin (fun s ↦ xJ s α) (Icc 0 T) t) (uPlus t α) (uMinus t α))

@[grind =]
lemma isAdmissiblePiecewiseLipschitzShockSolution_iff
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {K : Set (Fin n → ℝ)}
    {lamAvg : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → ℝ}
    {lAvg rAvg : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ}
    {kJ : Fin N → Fin n} {T : ℝ}
    {u : ℝ → ℝ → Fin n → ℝ} {uBar : ℝ → Fin n → ℝ}
    {xJ : ℝ → Fin N → ℝ} {uPlus uMinus : ℝ → Fin N → Fin n → ℝ} :
    IsAdmissiblePiecewiseLipschitzShockSolution f K lamAvg lAvg rAvg kJ T u uBar xJ uPlus uMinus ↔
      0 < T ∧ SatisfiesInitialCondition u uBar ∧ (∀ t ∈ Icc 0 T, ∀ x : ℝ, u t x ∈ K) ∧
      (∃ L : ℝ≥0, ∀ t ∈ Icc 0 T, IsPiecewiseLipschitzWithJumps L (xJ t) (u t)) ∧
      ContinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2)
        {q : ℝ × ℝ | q.1 ∈ Icc 0 T ∧ ∀ α : Fin N, q.2 ≠ xJ q.1 α} ∧
      (∀ K_st ⊆ {q : ℝ × ℝ | q.1 ∈ Icc 0 T ∧ ∀ α : Fin N, q.2 ≠ xJ q.1 α}, IsCompact K_st →
        ∃ C : ℝ≥0, LipschitzOnWith C (fun q : ℝ × ℝ ↦ u q.1 q.2) K_st) ∧
      (∀ᵐ q : ℝ × ℝ ∂volume.restrict (Ioo 0 T ×ˢ univ),
        ∀ i : Fin n,
          DifferentiableAt ℝ (fun t ↦ u t q.2 i) q.1 ∧
          DifferentiableAt ℝ (fun x ↦ f (u q.1 x) i) q.2 ∧
          deriv (fun t ↦ u t q.2 i) q.1 + deriv (fun x ↦ f (u q.1 x) i) q.2 = 0) ∧
      (∀ α : Fin N, ContDiffOn ℝ 1 (fun t ↦ xJ t α) (Icc 0 T)) ∧
      (∀ t ∈ Icc 0 T, ∀ α : Fin N,
        Tendsto (fun x ↦ u t x) (𝓝[>] xJ t α) (𝓝 (uPlus t α)) ∧
        Tendsto (fun x ↦ u t x) (𝓝[<] xJ t α) (𝓝 (uMinus t α)) ∧
        IsAdmissibleSimpleDiscontinuity f lamAvg lAvg rAvg (kJ α)
          (derivWithin (fun s ↦ xJ s α) (Icc 0 T) t) (uPlus t α) (uMinus t α)) := Iff.rfl

/-- Shock-compatible initial Regular Variation on $[0, \varepsilon_0]$: values lie in a compact
subset $K_0 \subseteq \mathrm{interior}(K)$, $(\bar{u}^\varepsilon, \bar{x}^\varepsilon)$ generates
$(\bar{v}, \bar{\xi}) \in L^1(\mathbb{R}; \mathbb{R}^n) \times \mathbb{R}^N$, and each initial jump
$\bar{x}^\varepsilon_\alpha$ satisfies `IsAdmissibleSimpleDiscontinuity` in characteristic family
$k_\alpha$ (preventing multi-family wave splitting at $t = 0^+$). -/
def IsShockCompatibleInitialRV
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (K K₀ : Set (Fin n → ℝ))
    (lamAvg : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (lAvg rAvg : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ)
    (kJ : Fin N → Fin n) (ε₀ : ℝ)
    (uBar : ℝ → Fin n → ℝ) (x₀ : Fin N → ℝ)
    (uBarMinus₀ uBarPlus₀ : Fin N → Fin n → ℝ)
    (uBarEps : ℝ → ℝ → Fin n → ℝ) (xBarEps : ℝ → Fin N → ℝ)
    (uBarPlus uBarMinus : ℝ → Fin N → Fin n → ℝ)
    (vBar : ℝ → Fin n → ℝ) (ξBar : Fin N → ℝ) : Prop :=
  IsCompact K₀ ∧ K₀ ⊆ interior K ∧ IsRegularVariation ε₀ uBar x₀ uBarEps xBarEps ∧
  (∀ ε ∈ Icc 0 ε₀, ∀ x : ℝ, uBarEps ε x ∈ K₀) ∧
  GeneratesGTV uBar x₀ uBarMinus₀ uBarPlus₀ uBarEps xBarEps vBar ξBar ∧
  Integrable vBar ∧ uBarPlus 0 = uBarPlus₀ ∧ uBarMinus 0 = uBarMinus₀ ∧
  (∀ ε ∈ Icc 0 ε₀, ∀ α : Fin N,
    Tendsto (fun x ↦ uBarEps ε x) (𝓝[>] xBarEps ε α) (𝓝 (uBarPlus ε α)) ∧
    Tendsto (fun x ↦ uBarEps ε x) (𝓝[<] xBarEps ε α) (𝓝 (uBarMinus ε α)) ∧
    IsAdmissibleSimpleDiscontinuity f lamAvg lAvg rAvg (kJ α)
      (lamAvg (kJ α) (uBarPlus ε α, uBarMinus ε α)) (uBarPlus ε α) (uBarMinus ε α))

@[grind =]
lemma isShockCompatibleInitialRV_iff
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {K K₀ : Set (Fin n → ℝ)}
    {lamAvg : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → ℝ}
    {lAvg rAvg : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ}
    {kJ : Fin N → Fin n} {ε₀ : ℝ}
    {uBar : ℝ → Fin n → ℝ} {x₀ : Fin N → ℝ}
    {uBarMinus₀ uBarPlus₀ : Fin N → Fin n → ℝ}
    {uBarEps : ℝ → ℝ → Fin n → ℝ} {xBarEps : ℝ → Fin N → ℝ}
    {uBarPlus uBarMinus : ℝ → Fin N → Fin n → ℝ}
    {vBar : ℝ → Fin n → ℝ} {ξBar : Fin N → ℝ} :
    IsShockCompatibleInitialRV f K K₀ lamAvg lAvg rAvg kJ ε₀ uBar x₀
      uBarMinus₀ uBarPlus₀ uBarEps xBarEps uBarPlus uBarMinus vBar ξBar ↔
      IsCompact K₀ ∧ K₀ ⊆ interior K ∧ IsRegularVariation ε₀ uBar x₀ uBarEps xBarEps ∧
      (∀ ε ∈ Icc 0 ε₀, ∀ x : ℝ, uBarEps ε x ∈ K₀) ∧
      GeneratesGTV uBar x₀ uBarMinus₀ uBarPlus₀ uBarEps xBarEps vBar ξBar ∧
      Integrable vBar ∧ uBarPlus 0 = uBarPlus₀ ∧ uBarMinus 0 = uBarMinus₀ ∧
      (∀ ε ∈ Icc 0 ε₀, ∀ α : Fin N,
        Tendsto (fun x ↦ uBarEps ε x) (𝓝[>] xBarEps ε α) (𝓝 (uBarPlus ε α)) ∧
        Tendsto (fun x ↦ uBarEps ε x) (𝓝[<] xBarEps ε α) (𝓝 (uBarMinus ε α)) ∧
        IsAdmissibleSimpleDiscontinuity f lamAvg lAvg rAvg (kJ α)
          (lamAvg (kJ α) (uBarPlus ε α, uBarMinus ε α))
          (uBarPlus ε α) (uBarMinus ε α)) := Iff.rfl

/-- Classical Bressan–Marson GTV solution predicate strengthening `SatisfiesBressanMarsonGTVSystem`
with $C^1$ regularity of $v$ on the open shock complement, continuity of $\xi_\alpha$ on $[0, T]$,
$L^1$ integrability and continuity $\int \|v(t) - v(t_0)\| \to 0$ across $[0, T]$, and genuine
two-sided spacetime boundary traces for both $\partial_x u$ (`u_xPlus`, `u_xMinus`) and $v$
(`vPlus`, `vMinus`) along each shock curve. -/
def IsClassicalBressanMarsonGTVSolution
    (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (l : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ)
    (kJ : Fin N → Fin n) (T : ℝ)
    (u v : ℝ → ℝ → Fin n → ℝ) (xJ ξ : ℝ → Fin N → ℝ)
    (uPlus uMinus u_xPlus u_xMinus vPlus vMinus : ℝ → Fin N → Fin n → ℝ)
    (v₀ : ℝ → Fin n → ℝ) (ξ₀ : Fin N → ℝ) : Prop :=
  SatisfiesBressanMarsonGTVSystem A lam l kJ T u v xJ ξ
    uPlus uMinus u_xPlus u_xMinus vPlus vMinus v₀ ξ₀ ∧
  ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ v q.1 q.2)
    {q : ℝ × ℝ | q.1 ∈ Ioo 0 T ∧ ∀ α : Fin N, q.2 ≠ xJ q.1 α} ∧
  (∀ α : Fin N, ContinuousOn (fun t ↦ ξ t α) (Icc 0 T)) ∧
  (∀ t ∈ Icc 0 T, Integrable (v t)) ∧
  (∀ t₀ ∈ Icc 0 T, Tendsto (fun t ↦ ∫ x : ℝ, ‖v t x - v t₀ x‖) (𝓝[Icc 0 T] t₀) (𝓝 0)) ∧
  (∀ t ∈ Ioo 0 T, ∀ α : Fin N,
    Tendsto (fun q : ℝ × ℝ ↦ deriv (fun z ↦ u q.1 z) q.2)
      (𝓝[{q : ℝ × ℝ | q.1 ∈ Ioo 0 T ∧ xJ q.1 α < q.2}] (t, xJ t α)) (𝓝 (u_xPlus t α)) ∧
    Tendsto (fun q : ℝ × ℝ ↦ deriv (fun z ↦ u q.1 z) q.2)
      (𝓝[{q : ℝ × ℝ | q.1 ∈ Ioo 0 T ∧ q.2 < xJ q.1 α}] (t, xJ t α)) (𝓝 (u_xMinus t α)) ∧
    Tendsto (fun q : ℝ × ℝ ↦ v q.1 q.2)
      (𝓝[{q : ℝ × ℝ | q.1 ∈ Ioo 0 T ∧ xJ q.1 α < q.2}] (t, xJ t α)) (𝓝 (vPlus t α)) ∧
    Tendsto (fun q : ℝ × ℝ ↦ v q.1 q.2)
      (𝓝[{q : ℝ × ℝ | q.1 ∈ Ioo 0 T ∧ q.2 < xJ q.1 α}] (t, xJ t α)) (𝓝 (vMinus t α)))

@[grind =]
lemma isClassicalBressanMarsonGTVSolution_iff
    {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → ℝ}
    {l : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ}
    {kJ : Fin N → Fin n} {T : ℝ}
    {u v : ℝ → ℝ → Fin n → ℝ} {xJ ξ : ℝ → Fin N → ℝ}
    {uPlus uMinus u_xPlus u_xMinus vPlus vMinus : ℝ → Fin N → Fin n → ℝ}
    {v₀ : ℝ → Fin n → ℝ} {ξ₀ : Fin N → ℝ} :
    IsClassicalBressanMarsonGTVSolution A lam l kJ T u v xJ ξ
      uPlus uMinus u_xPlus u_xMinus vPlus vMinus v₀ ξ₀ ↔
      SatisfiesBressanMarsonGTVSystem A lam l kJ T u v xJ ξ
        uPlus uMinus u_xPlus u_xMinus vPlus vMinus v₀ ξ₀ ∧
      ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ v q.1 q.2)
        {q : ℝ × ℝ | q.1 ∈ Ioo 0 T ∧ ∀ α : Fin N, q.2 ≠ xJ q.1 α} ∧
      (∀ α : Fin N, ContinuousOn (fun t ↦ ξ t α) (Icc 0 T)) ∧
      (∀ t ∈ Icc 0 T, Integrable (v t)) ∧
      (∀ t₀ ∈ Icc 0 T, Tendsto (fun t ↦ ∫ x : ℝ, ‖v t x - v t₀ x‖) (𝓝[Icc 0 T] t₀) (𝓝 0)) ∧
      (∀ t ∈ Ioo 0 T, ∀ α : Fin N,
        Tendsto (fun q : ℝ × ℝ ↦ deriv (fun z ↦ u q.1 z) q.2)
          (𝓝[{q : ℝ × ℝ | q.1 ∈ Ioo 0 T ∧ xJ q.1 α < q.2}] (t, xJ t α)) (𝓝 (u_xPlus t α)) ∧
        Tendsto (fun q : ℝ × ℝ ↦ deriv (fun z ↦ u q.1 z) q.2)
          (𝓝[{q : ℝ × ℝ | q.1 ∈ Ioo 0 T ∧ q.2 < xJ q.1 α}] (t, xJ t α)) (𝓝 (u_xMinus t α)) ∧
        Tendsto (fun q : ℝ × ℝ ↦ v q.1 q.2)
          (𝓝[{q : ℝ × ℝ | q.1 ∈ Ioo 0 T ∧ xJ q.1 α < q.2}] (t, xJ t α)) (𝓝 (vPlus t α)) ∧
        Tendsto (fun q : ℝ × ℝ ↦ v q.1 q.2)
          (𝓝[{q : ℝ × ℝ | q.1 ∈ Ioo 0 T ∧ q.2 < xJ q.1 α}] (t, xJ t α))
          (𝓝 (vMinus t α))) := Iff.rfl

/-- Piecewise-$C^2$ background and collar-compatibility hypotheses ensuring that the generalized
tangent vector $(v, \xi)$ produced by Bressan–Marson short-time existence is $C^1$ off the shock
curves with Lipschitz/$C^1$ shift curves and satisfies `IsClassicalBressanMarsonGTVSolution`:
$x_\alpha \in C^2([0, T_0])$, $u \in C^2$ off the shocks with bounded first/second spatial
derivatives and $C^1$ one-sided traces $(u^\pm_\alpha, u_{x,\alpha}^\pm)$, $\bar{v} \in C^1$ off
initial shocks, $C^2$ one-sided collar extensions $g_\alpha^\pm$ of
$(\varepsilon, y) \mapsto \bar{u}^\varepsilon(\bar{x}_\alpha^\varepsilon \pm y)$ on
$[0, \varepsilon_0] \times [0, \delta]$, and (when $\exists i \neq k_\alpha$, i.e. $n \ge 2$) local
constancy on an initial shock collar guaranteeing corner compatibility along outgoing rays. -/
def IsPiecewiseC2ShockCompatible
    (kJ : Fin N → Fin n) (T₀ ε₀ : ℝ)
    (u : ℝ → ℝ → Fin n → ℝ) (xJ : ℝ → Fin N → ℝ)
    (uPlus uMinus u_xPlus u_xMinus : ℝ → Fin N → Fin n → ℝ)
    (uBarEps : ℝ → ℝ → Fin n → ℝ) (xBarEps : ℝ → Fin N → ℝ)
    (uBarPlus uBarMinus : ℝ → Fin N → Fin n → ℝ)
    (vBar : ℝ → Fin n → ℝ) : Prop :=
  (∀ α : Fin N, ContDiffOn ℝ 2 (fun t ↦ xJ t α) (Icc 0 T₀)) ∧
  ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ u q.1 q.2)
    {q : ℝ × ℝ | q.1 ∈ Icc 0 T₀ ∧ ∀ α : Fin N, q.2 ≠ xJ q.1 α} ∧
  (∀ t ∈ Icc 0 T₀, ∀ x : ℝ, (∀ α : Fin N, x ≠ xJ t α) →
    DifferentiableAt ℝ (fun y ↦ u t y) x ∧
    DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ u t z) y) x) ∧
  (∀ α : Fin N,
    ContDiffOn ℝ 1 (fun t ↦ uPlus t α) (Icc 0 T₀) ∧
    ContDiffOn ℝ 1 (fun t ↦ uMinus t α) (Icc 0 T₀) ∧
    ContDiffOn ℝ 1 (fun t ↦ u_xPlus t α) (Icc 0 T₀) ∧
    ContDiffOn ℝ 1 (fun t ↦ u_xMinus t α) (Icc 0 T₀)) ∧
  (∀ t ∈ Icc 0 T₀, ∀ α : Fin N,
    Tendsto (fun q : ℝ × ℝ ↦ u q.1 q.2)
      (𝓝[{q : ℝ × ℝ | q.1 ∈ Icc 0 T₀ ∧ xJ q.1 α < q.2}] (t, xJ t α)) (𝓝 (uPlus t α)) ∧
    Tendsto (fun q : ℝ × ℝ ↦ u q.1 q.2)
      (𝓝[{q : ℝ × ℝ | q.1 ∈ Icc 0 T₀ ∧ q.2 < xJ q.1 α}] (t, xJ t α)) (𝓝 (uMinus t α)) ∧
    Tendsto (fun q : ℝ × ℝ ↦ deriv (fun z ↦ u q.1 z) q.2)
      (𝓝[{q : ℝ × ℝ | q.1 ∈ Icc 0 T₀ ∧ xJ q.1 α < q.2}] (t, xJ t α)) (𝓝 (u_xPlus t α)) ∧
    Tendsto (fun q : ℝ × ℝ ↦ deriv (fun z ↦ u q.1 z) q.2)
      (𝓝[{q : ℝ × ℝ | q.1 ∈ Icc 0 T₀ ∧ q.2 < xJ q.1 α}] (t, xJ t α)) (𝓝 (u_xMinus t α))) ∧
  (∃ M : ℝ, ∀ t ∈ Icc 0 T₀, ∀ x : ℝ, (∀ α : Fin N, x ≠ xJ t α) →
    ‖deriv (fun z ↦ u t z) x‖ ≤ M ∧ ‖deriv (fun y ↦ deriv (fun z ↦ u t z) y) x‖ ≤ M) ∧
  ContDiffOn ℝ 1 vBar {x : ℝ | ∀ α : Fin N, x ≠ xJ 0 α} ∧
  (∀ α : Fin N, ∃ δ > 0,
    (∃ gPlus gMinus : ℝ × ℝ → Fin n → ℝ,
      ContDiffOn ℝ 2 gPlus (Icc 0 ε₀ ×ˢ Icc 0 δ) ∧
      ContDiffOn ℝ 2 gMinus (Icc 0 ε₀ ×ˢ Icc 0 δ) ∧
      ∀ ε ∈ Icc 0 ε₀, ∀ y ∈ Ioo 0 δ,
        uBarEps ε (xBarEps ε α + y) = gPlus (ε, y) ∧
        uBarEps ε (xBarEps ε α - y) = gMinus (ε, y)) ∧
    ((∃ i : Fin n, i ≠ kJ α) →
      (∀ ε ∈ Icc 0 ε₀, ∀ y ∈ Ioo 0 δ,
        uBarEps ε (xBarEps ε α + y) = uBarPlus ε α ∧
        uBarEps ε (xBarEps ε α - y) = uBarMinus ε α) ∧
      (∃ vBarPlus vBarMinus : Fin n → ℝ, ∀ y ∈ Ioo 0 δ,
        vBar (xJ 0 α + y) = vBarPlus ∧
        vBar (xJ 0 α - y) = vBarMinus)))

@[grind =]
lemma isPiecewiseC2ShockCompatible_iff
    {kJ : Fin N → Fin n} {T₀ ε₀ : ℝ}
    {u : ℝ → ℝ → Fin n → ℝ} {xJ : ℝ → Fin N → ℝ}
    {uPlus uMinus u_xPlus u_xMinus : ℝ → Fin N → Fin n → ℝ}
    {uBarEps : ℝ → ℝ → Fin n → ℝ} {xBarEps : ℝ → Fin N → ℝ}
    {uBarPlus uBarMinus : ℝ → Fin N → Fin n → ℝ}
    {vBar : ℝ → Fin n → ℝ} :
    IsPiecewiseC2ShockCompatible kJ T₀ ε₀ u xJ uPlus uMinus u_xPlus u_xMinus
      uBarEps xBarEps uBarPlus uBarMinus vBar ↔
      (∀ α : Fin N, ContDiffOn ℝ 2 (fun t ↦ xJ t α) (Icc 0 T₀)) ∧
      ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ u q.1 q.2)
        {q : ℝ × ℝ | q.1 ∈ Icc 0 T₀ ∧ ∀ α : Fin N, q.2 ≠ xJ q.1 α} ∧
      (∀ t ∈ Icc 0 T₀, ∀ x : ℝ, (∀ α : Fin N, x ≠ xJ t α) →
        DifferentiableAt ℝ (fun y ↦ u t y) x ∧
        DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ u t z) y) x) ∧
      (∀ α : Fin N,
        ContDiffOn ℝ 1 (fun t ↦ uPlus t α) (Icc 0 T₀) ∧
        ContDiffOn ℝ 1 (fun t ↦ uMinus t α) (Icc 0 T₀) ∧
        ContDiffOn ℝ 1 (fun t ↦ u_xPlus t α) (Icc 0 T₀) ∧
        ContDiffOn ℝ 1 (fun t ↦ u_xMinus t α) (Icc 0 T₀)) ∧
      (∀ t ∈ Icc 0 T₀, ∀ α : Fin N,
        Tendsto (fun q : ℝ × ℝ ↦ u q.1 q.2)
          (𝓝[{q : ℝ × ℝ | q.1 ∈ Icc 0 T₀ ∧ xJ q.1 α < q.2}] (t, xJ t α)) (𝓝 (uPlus t α)) ∧
        Tendsto (fun q : ℝ × ℝ ↦ u q.1 q.2)
          (𝓝[{q : ℝ × ℝ | q.1 ∈ Icc 0 T₀ ∧ q.2 < xJ q.1 α}] (t, xJ t α)) (𝓝 (uMinus t α)) ∧
        Tendsto (fun q : ℝ × ℝ ↦ deriv (fun z ↦ u q.1 z) q.2)
          (𝓝[{q : ℝ × ℝ | q.1 ∈ Icc 0 T₀ ∧ xJ q.1 α < q.2}] (t, xJ t α)) (𝓝 (u_xPlus t α)) ∧
        Tendsto (fun q : ℝ × ℝ ↦ deriv (fun z ↦ u q.1 z) q.2)
          (𝓝[{q : ℝ × ℝ | q.1 ∈ Icc 0 T₀ ∧ q.2 < xJ q.1 α}] (t, xJ t α)) (𝓝 (u_xMinus t α))) ∧
      (∃ M : ℝ, ∀ t ∈ Icc 0 T₀, ∀ x : ℝ, (∀ α : Fin N, x ≠ xJ t α) →
        ‖deriv (fun z ↦ u t z) x‖ ≤ M ∧ ‖deriv (fun y ↦ deriv (fun z ↦ u t z) y) x‖ ≤ M) ∧
      ContDiffOn ℝ 1 vBar {x : ℝ | ∀ α : Fin N, x ≠ xJ 0 α} ∧
      (∀ α : Fin N, ∃ δ > 0,
        (∃ gPlus gMinus : ℝ × ℝ → Fin n → ℝ,
          ContDiffOn ℝ 2 gPlus (Icc 0 ε₀ ×ˢ Icc 0 δ) ∧
          ContDiffOn ℝ 2 gMinus (Icc 0 ε₀ ×ˢ Icc 0 δ) ∧
          ∀ ε ∈ Icc 0 ε₀, ∀ y ∈ Ioo 0 δ,
            uBarEps ε (xBarEps ε α + y) = gPlus (ε, y) ∧
            uBarEps ε (xBarEps ε α - y) = gMinus (ε, y)) ∧
        ((∃ i : Fin n, i ≠ kJ α) →
          (∀ ε ∈ Icc 0 ε₀, ∀ y ∈ Ioo 0 δ,
            uBarEps ε (xBarEps ε α + y) = uBarPlus ε α ∧
            uBarEps ε (xBarEps ε α - y) = uBarMinus ε α) ∧
          (∃ vBarPlus vBarMinus : Fin n → ℝ, ∀ y ∈ Ioo 0 δ,
            vBar (xJ 0 α + y) = vBarPlus ∧
            vBar (xJ 0 α - y) = vBarMinus))) := Iff.rfl

end AdmissibilityPredicates

/-! ### Section 3: Off-Shock and Shock-Trace Uniqueness -/

section ShockComplementUniqueness

variable {n N : ℕ}

private lemma isOpen_shockComplement {T : ℝ} {xJ : ℝ → Fin N → ℝ}
    (hxCont : ∀ α : Fin N, ContinuousOn (fun t ↦ xJ t α) (Icc 0 T)) :
    IsOpen {q : ℝ × ℝ | q.1 ∈ Ioo 0 T ∧ ∀ α : Fin N, q.2 ≠ xJ q.1 α} := by
  have h1 : IsOpen {q : ℝ × ℝ | q.1 ∈ Ioo 0 T} := isOpen_Ioo.preimage continuous_fst
  have h2 : ∀ α : Fin N, IsOpen {q : ℝ × ℝ | q.1 ∈ Ioo 0 T ∧ q.2 ≠ xJ q.1 α} := fun α ↦ by
    have hcont : ContinuousOn (fun q : ℝ × ℝ ↦ q.2 - xJ q.1 α) (Ioo 0 T ×ˢ univ) :=
      continuous_snd.continuousOn.sub
        ((hxCont α).mono Ioo_subset_Icc_self |>.comp continuous_fst.continuousOn fun _ hq ↦ hq.1)
    have hopen := hcont.isOpen_inter_preimage (isOpen_Ioo.prod isOpen_univ)
      (isOpen_ne (x := (0 : ℝ)))
    convert hopen using 1
    ext q; simp [sub_ne_zero, and_comm]
  convert h1.inter (isOpen_iInter_of_finite h2) using 1
  ext ⟨t, x⟩; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  exact ⟨fun ⟨ht, hx⟩ ↦ ⟨ht, fun α ↦ ⟨ht, hx α⟩⟩, fun ⟨ht, hx⟩ ↦ ⟨ht, fun α ↦ (hx α).2⟩⟩

/-- Pointwise off-shock equality of continuous fields on the open shock complement from spatial
almost-everywhere equality: if $v_1, v_2$ are continuous on
`{ (t, x) | t ∈ (0, T) ∧ ∀ α, x ≠ xJ t α }` and agree a.e. at time $t \in (0, T)$, then
$v_1(t, x) = v_2(t, x)$ at every $x$ off the shocks. -/
theorem eq_on_shockComplement_of_ae_eq {T : ℝ} {xJ : ℝ → Fin N → ℝ}
    {v₁ v₂ : ℝ → ℝ → Fin n → ℝ}
    (hxCont : ∀ α : Fin N, ContinuousOn (fun t ↦ xJ t α) (Icc 0 T))
    (hv₁ : ContinuousOn (fun q : ℝ × ℝ ↦ v₁ q.1 q.2)
      {q : ℝ × ℝ | q.1 ∈ Ioo 0 T ∧ ∀ α : Fin N, q.2 ≠ xJ q.1 α})
    (hv₂ : ContinuousOn (fun q : ℝ × ℝ ↦ v₂ q.1 q.2)
      {q : ℝ × ℝ | q.1 ∈ Ioo 0 T ∧ ∀ α : Fin N, q.2 ≠ xJ q.1 α})
    {t : ℝ} (ht : t ∈ Ioo 0 T) (hae : v₁ t =ᵐ[volume] v₂ t)
    {x : ℝ} (hx : ∀ α : Fin N, x ≠ xJ t α) :
    v₁ t x = v₂ t x := by
  have hΩ_open := isOpen_shockComplement hxCont
  have hmem : (t, x) ∈ {q : ℝ × ℝ | q.1 ∈ Ioo 0 T ∧ ∀ α : Fin N, q.2 ≠ xJ q.1 α} := ⟨ht, hx⟩
  have hc₁ : ContinuousAt (v₁ t) x :=
    (hv₁.continuousAt (hΩ_open.mem_nhds hmem)).comp (continuousAt_const.prodMk continuousAt_id)
  have hc₂ : ContinuousAt (v₂ t) x :=
    (hv₂.continuousAt (hΩ_open.mem_nhds hmem)).comp (continuousAt_const.prodMk continuousAt_id)
  by_contra hne
  have hpre : (fun y : ℝ ↦ v₁ t y - v₂ t y) ⁻¹' {w : Fin n → ℝ | w ≠ 0} ∈ 𝓝 x :=
    (hc₁.sub hc₂).preimage_mem_nhds (isOpen_ne.mem_nhds (sub_ne_zero.mpr hne))
  have hmem_ne : {y : ℝ | v₁ t y ≠ v₂ t y} ∈ 𝓝 x :=
    Filter.mem_of_superset hpre fun y hy ↦ sub_ne_zero.mp hy
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hmem_ne
  exact (Metric.measure_ball_pos volume x hr).ne' (measure_mono_null hball (ae_iff.mp hae))

private lemma eventually_other_shocks_ne {T : ℝ} {xJ : ℝ → Fin N → ℝ}
    {t : ℝ} (ht : t ∈ Ioo 0 T) (α : Fin N)
    (hxCont : ∀ β : Fin N, ContinuousOn (fun s ↦ xJ s β) (Icc 0 T))
    (hxMono : ∀ s ∈ Icc 0 T, StrictMono (xJ s)) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (t, xJ t α),
      q.2 ≠ xJ q.1 α → ∀ β : Fin N, q.2 ≠ xJ q.1 β := by
  obtain ⟨δ₁, hδ₁, hsep⟩ := exists_disjoint_jump_neighborhoods (hxMono t (Ioo_subset_Icc_self ht))
  have hU_t : {s : ℝ | s ∈ Ioo 0 T ∧ ∀ β : Fin N, |xJ s β - xJ t β| < δ₁ / 2} ∈ 𝓝 t :=
    Filter.inter_mem (isOpen_Ioo.mem_nhds ht)
      (Filter.eventually_all.mpr fun β ↦
        ((hxCont β).continuousAt (Icc_mem_nhds ht.1 ht.2)).eventually
          (Metric.ball_mem_nhds _ (half_pos hδ₁)))
  filter_upwards [prod_mem_nhds hU_t (Metric.ball_mem_nhds _ (half_pos hδ₁))] with q
    ⟨⟨_, hq_β⟩, hq_ball⟩ hne_α β hEq
  by_cases hβα : β = α
  · exact hne_α (hβα ▸ hEq)
  · have hd1 : |q.2 - xJ t α| < δ₁ / 2 := by simpa [Real.dist_eq] using hq_ball
    have hd2 : |xJ q.1 β - xJ t β| < δ₁ / 2 := hq_β β
    have hmid_α : q.2 ∈ Icc (xJ t α - δ₁) (xJ t α + δ₁) := by
      rcases abs_lt.mp hd1 with ⟨hl, hr'⟩; exact ⟨by linarith, by linarith⟩
    have hmid_β : q.2 ∈ Icc (xJ t β - δ₁) (xJ t β + δ₁) := by
      rw [hEq]; rcases abs_lt.mp hd2 with ⟨hl, hr'⟩; exact ⟨by linarith, by linarith⟩
    exact Set.disjoint_left.mp (hsep α β (Ne.symm hβα)) hmid_α hmid_β

/-- Uniqueness of right-sided continuous boundary traces along a shock curve $x_\alpha(t)$ when two
fields $v_1, v_2$ agree almost everywhere on spatial slices. -/
theorem trace_right_eq_on_shockCurve_of_ae_eq {T : ℝ} {xJ : ℝ → Fin N → ℝ}
    {v₁ v₂ : ℝ → ℝ → Fin n → ℝ} {vPlus₁ vPlus₂ : ℝ → Fin N → Fin n → ℝ}
    {t : ℝ} (ht : t ∈ Ioo 0 T) (α : Fin N)
    (hxCont : ∀ β : Fin N, ContinuousOn (fun s ↦ xJ s β) (Icc 0 T))
    (hxMono : ∀ s ∈ Icc 0 T, StrictMono (xJ s))
    (hv₁ : ContinuousOn (fun q : ℝ × ℝ ↦ v₁ q.1 q.2)
      {q : ℝ × ℝ | q.1 ∈ Ioo 0 T ∧ ∀ β : Fin N, q.2 ≠ xJ q.1 β})
    (hv₂ : ContinuousOn (fun q : ℝ × ℝ ↦ v₂ q.1 q.2)
      {q : ℝ × ℝ | q.1 ∈ Ioo 0 T ∧ ∀ β : Fin N, q.2 ≠ xJ q.1 β})
    (htrace₁ : Tendsto (fun q : ℝ × ℝ ↦ v₁ q.1 q.2)
      (𝓝[{q : ℝ × ℝ | q.1 ∈ Ioo 0 T ∧ xJ q.1 α < q.2}] (t, xJ t α)) (𝓝 (vPlus₁ t α)))
    (htrace₂ : Tendsto (fun q : ℝ × ℝ ↦ v₂ q.1 q.2)
      (𝓝[{q : ℝ × ℝ | q.1 ∈ Ioo 0 T ∧ xJ q.1 α < q.2}] (t, xJ t α)) (𝓝 (vPlus₂ t α)))
    (hae : ∀ s ∈ Ioo 0 T, v₁ s =ᵐ[volume] v₂ s) :
    vPlus₁ t α = vPlus₂ t α := by
  have : (𝓝[{q : ℝ × ℝ | q.1 ∈ Ioo 0 T ∧ xJ q.1 α < q.2}] (t, xJ t α)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp <| Metric.mem_closure_iff.mpr fun δ hδ ↦ by
      refine ⟨(t, xJ t α + δ / 2), ⟨ht, by linarith⟩, ?_⟩
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      dsimp only
      rw [sub_self, abs_zero, show xJ t α - (xJ t α + δ / 2) = -(δ / 2) by ring,
        abs_neg, abs_of_pos (half_pos hδ)]
      exact ⟨hδ, half_lt_self hδ⟩
  refine tendsto_nhds_unique htrace₁ (htrace₂.congr' ?_)
  rw [EventuallyEq, eventually_nhdsWithin_iff]
  filter_upwards [eventually_other_shocks_ne ht α hxCont hxMono] with q hsep ⟨hq_Ioo, hq_gt⟩
  exact eq_on_shockComplement_of_ae_eq hxCont hv₂ hv₁ hq_Ioo (hae q.1 hq_Ioo).symm (hsep hq_gt.ne')

/-- Uniqueness of left-sided continuous boundary traces along a shock curve $x_\alpha(t)$ when two
fields $v_1, v_2$ agree almost everywhere on spatial slices. -/
theorem trace_left_eq_on_shockCurve_of_ae_eq {T : ℝ} {xJ : ℝ → Fin N → ℝ}
    {v₁ v₂ : ℝ → ℝ → Fin n → ℝ} {vMinus₁ vMinus₂ : ℝ → Fin N → Fin n → ℝ}
    {t : ℝ} (ht : t ∈ Ioo 0 T) (α : Fin N)
    (hxCont : ∀ β : Fin N, ContinuousOn (fun s ↦ xJ s β) (Icc 0 T))
    (hxMono : ∀ s ∈ Icc 0 T, StrictMono (xJ s))
    (hv₁ : ContinuousOn (fun q : ℝ × ℝ ↦ v₁ q.1 q.2)
      {q : ℝ × ℝ | q.1 ∈ Ioo 0 T ∧ ∀ β : Fin N, q.2 ≠ xJ q.1 β})
    (hv₂ : ContinuousOn (fun q : ℝ × ℝ ↦ v₂ q.1 q.2)
      {q : ℝ × ℝ | q.1 ∈ Ioo 0 T ∧ ∀ β : Fin N, q.2 ≠ xJ q.1 β})
    (htrace₁ : Tendsto (fun q : ℝ × ℝ ↦ v₁ q.1 q.2)
      (𝓝[{q : ℝ × ℝ | q.1 ∈ Ioo 0 T ∧ q.2 < xJ q.1 α}] (t, xJ t α)) (𝓝 (vMinus₁ t α)))
    (htrace₂ : Tendsto (fun q : ℝ × ℝ ↦ v₂ q.1 q.2)
      (𝓝[{q : ℝ × ℝ | q.1 ∈ Ioo 0 T ∧ q.2 < xJ q.1 α}] (t, xJ t α)) (𝓝 (vMinus₂ t α)))
    (hae : ∀ s ∈ Ioo 0 T, v₁ s =ᵐ[volume] v₂ s) :
    vMinus₁ t α = vMinus₂ t α := by
  have : (𝓝[{q : ℝ × ℝ | q.1 ∈ Ioo 0 T ∧ q.2 < xJ q.1 α}] (t, xJ t α)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp <| Metric.mem_closure_iff.mpr fun δ hδ ↦ by
      refine ⟨(t, xJ t α - δ / 2), ⟨ht, by linarith⟩, ?_⟩
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      dsimp only
      rw [sub_self, abs_zero, show xJ t α - (xJ t α - δ / 2) = δ / 2 by ring,
        abs_of_pos (half_pos hδ)]
      exact ⟨hδ, half_lt_self hδ⟩
  refine tendsto_nhds_unique htrace₁ (htrace₂.congr' ?_)
  rw [EventuallyEq, eventually_nhdsWithin_iff]
  filter_upwards [eventually_other_shocks_ne ht α hxCont hxMono] with q hsep ⟨hq_Ioo, hq_lt⟩
  exact eq_on_shockComplement_of_ae_eq hxCont hv₂ hv₁ hq_Ioo (hae q.1 hq_Ioo).symm (hsep hq_lt.ne)

end ShockComplementUniqueness

/-! ### Section 4: Global Linear-Transport Base Case and Non-Tautology Witnesses -/

section StandardLeanAxiomsBaseAndSharpness

private lemma jacobianMatrix_smul (c : ℝ) (z : Fin 1 → ℝ) :
    jacobianMatrix (fun w : Fin 1 → ℝ ↦ c • w) z = Matrix.of fun _ _ ↦ c := by
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  have hclm : HasFDerivAt (fun w : Fin 1 → ℝ ↦ (c • w) 0)
      (c • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)) z :=
    ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).hasFDerivAt (x := z)).const_smul c
  rw [jacobianMatrix_apply, hclm.fderiv]; simp

/-- Unconditional global existence of a generalized tangent vector on an isolated linear
front (proved under standard Lean axioms): for $\partial_t u + c\,\partial_x u = 0$ with
$f(u) = c\,u$, a translating step jump, and any $C^1$ globally Lipschitz $L^1(\mathbb{R})$
perturbation $\bar{v}$, the explicit family
$u^\varepsilon(t, x) = \varepsilon \bar{v}(x - c t) + \text{step}(x - c t - \varepsilon \bar{\xi})$,
$x^\varepsilon(t) = c t + \varepsilon \bar{\xi}$ is a Regular Variation for $u(t, \cdot)$ at every
$t \ge 0$, generates $(v(t), \xi(t)) = (\bar{v}(\cdot - c t), \bar{\xi})$, and satisfies
`IsClassicalBressanMarsonGTVSolution` on every horizon $T > 0$. -/
theorem linearTransport_gtv_global_existence_baseCase
    {c : ℝ} (uMinus uPlus : Fin 1 → ℝ) (ξBar : ℝ) (vBar : ℝ → Fin 1 → ℝ) {L_v : ℝ≥0}
    (hv_lip : LipschitzWith L_v vBar) (hv_int : Integrable vBar)
    (hv_c1 : ContDiff ℝ 1 vBar) (T : ℝ) (hT : 0 < T) :
    let u : ℝ → ℝ → Fin 1 → ℝ := fun t x ↦ translatingJumpProfile uMinus uPlus (c * t) x
    let uEps : ℝ → ℝ → ℝ → Fin 1 → ℝ :=
      fun ε t x ↦ translatingJumpVariation uMinus uPlus (c * t) (fun y ↦ vBar (y - c * t)) ξBar ε x
    let xJ : ℝ → Fin 1 → ℝ := fun t _ ↦ c * t
    let xEps : ℝ → ℝ → Fin 1 → ℝ := fun ε t _ ↦ c * t + ε * ξBar
    let v : ℝ → ℝ → Fin 1 → ℝ := fun t x ↦ vBar (x - c * t)
    let ξ : ℝ → Fin 1 → ℝ := fun _ _ ↦ ξBar
    (∀ t ≥ 0,
      IsRegularVariation 1 (u t) (xJ t) (fun ε ↦ uEps ε t) (fun ε ↦ xEps ε t) ∧
      GeneratesGTV (u t) (xJ t) (fun _ ↦ uMinus) (fun _ ↦ uPlus)
        (fun ε ↦ uEps ε t) (fun ε ↦ xEps ε t) (v t) (ξ t)) ∧
    IsClassicalBressanMarsonGTVSolution
      (jacobianMatrix fun z : Fin 1 → ℝ ↦ c • z)
      (fun _ _ ↦ c) (fun _ _ ↦ fun _ ↦ 1) (fun _ ↦ 0) T u v xJ ξ
      (fun _ _ ↦ uPlus) (fun _ _ ↦ uMinus) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun _ _ ↦ vBar 0) (fun _ _ ↦ vBar 0) vBar (fun _ ↦ ξBar) := by
  intro u uEps xJ xEps v ξ
  have hmem : MemLp vBar 1 volume := memLp_one_iff_integrable.mpr hv_int
  have hv_shift : ∀ t : ℝ, Integrable (v t) := fun t ↦ by
    simpa [Function.comp_def, v, sub_eq_add_neg] using memLp_one_iff_integrable.mp
      (hmem.comp_measurePreserving (measurePreserving_add_right volume (-(c * t))))
  refine ⟨fun t _ ↦ ?_, ?_⟩
  · have hlip_shift : LipschitzWith L_v (fun y : ℝ ↦ vBar (y - c * t)) := fun y₁ y₂ ↦ by
      simpa [edist_sub_right] using hv_lip (y₁ - c * t) (y₂ - c * t)
    exact ⟨isRegularVariation_translatingJumpVariation hlip_shift (hv_shift t) uMinus uPlus (c * t)
        ξBar,
      generatesGTV_translatingJumpVariation uMinus uPlus (c * t) (fun y ↦ vBar (y - c * t)) ξBar⟩
  · refine ⟨⟨hT, ?_, ?_, ?_, ?_, rfl⟩, ?_, fun _ ↦ continuousOn_const,
      fun t _ ↦ hv_shift t, ?_, ?_⟩
    · intro t _ x hx
      have hne : x ≠ c * t := hx 0
      have hv_coord : ∀ i : Fin 1, DifferentiableAt ℝ (fun z ↦ vBar z i) (x - c * t) := fun i ↦ by
        simpa [Function.comp_def] using
          (((ContinuousLinearMap.proj (R := ℝ) i).contDiff.comp hv_c1).contDiffAt
            (x := x - c * t)).differentiableAt one_ne_zero
      have hvt : HasDerivAt (fun s ↦ v s x) (fun i ↦ deriv (fun z ↦ vBar z i) (x - c * t) * (-c))
          t := by
        rw [hasDerivAt_pi]
        intro i
        have hlin : HasDerivAt (fun s : ℝ ↦ x - c * s) (-c) t := by
          simpa using (hasDerivAt_const t x).fun_sub ((hasDerivAt_id t).const_mul c)
        simpa [Function.comp_def, v] using (hv_coord i).hasDerivAt.comp t hlin
      have hvx :
          HasDerivAt (fun y ↦ v t y) (fun i ↦ deriv (fun z ↦ vBar z i) (x - c * t) * 1) x := by
        rw [hasDerivAt_pi]
        intro i
        have hlin : HasDerivAt (fun y : ℝ ↦ y - c * t) 1 x := by
          simpa using (hasDerivAt_id x).fun_sub (hasDerivAt_const x (c * t))
        simpa [Function.comp_def, v] using (hv_coord i).hasDerivAt.comp x hlin
      have hux_const : (fun y : ℝ ↦ u t y) =ᶠ[𝓝 x] fun _ ↦ u t x := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · filter_upwards [Iio_mem_nhds hlt] with y hy
          simp [u, translatingJumpProfile_of_lt hy, translatingJumpProfile_of_lt hlt]
        · filter_upwards [Ioi_mem_nhds hgt] with y hy
          simp [u, translatingJumpProfile_of_ge hy.le, translatingJumpProfile_of_ge hgt.le]
      have hux : HasDerivAt (fun y ↦ u t y) 0 x :=
        (hasDerivAt_const x (u t x)).congr_of_eventuallyEq hux_const
      refine ⟨hvt.differentiableAt, hvx.differentiableAt, hux.differentiableAt,
        fun _ _ ↦ by simp_rw [jacobianMatrix_smul]; exact differentiableAt_const c, ?_⟩
      rw [hvt.deriv, hvx.deriv, hux.deriv]
      ext i; rw [Subsingleton.elim i 0]
      simp [jacobianMatrix_smul, Matrix.mulVec, dotProduct]; ring
    · intro t _ α
      rw [satisfiesGTVShiftODE_iff]
      exact ⟨differentiableAt_const _, differentiableAt_const _, by simp [ξ]⟩
    · exact fun _ _ _ i hik ↦ absurd (Subsingleton.elim i 0) hik
    · ext x i; simp [v]
    · have haff : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ q.2 - c * q.1) :=
        contDiff_snd.sub (contDiff_const.mul contDiff_fst)
      exact (hv_c1.comp haff).contDiffOn
    · intro t₀ _
      have hmem_t₀ : MemLp (v t₀) 1 volume := memLp_one_iff_integrable.mpr (hv_shift t₀)
      have heLp := hmem_t₀.tendsto_eLpNorm_comp_add_sub (p := 1) le_rfl ENNReal.one_ne_top
      have hneg : Tendsto (fun t : ℝ ↦ -(c * (t - t₀))) (𝓝[Icc 0 T] t₀) (𝓝 0) := by
        have hc0 : Tendsto (fun t : ℝ ↦ -(c * (t - t₀))) (𝓝 t₀) (𝓝 (-(c * (t₀ - t₀)))) :=
          ((continuous_const.mul (continuous_id.sub continuous_const)).neg).tendsto t₀
        rw [sub_self, mul_zero, neg_zero] at hc0
        exact hc0.mono_left nhdsWithin_le_nhds
      have hcomp := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp (heLp.comp hneg)
      simp only [ENNReal.toReal_zero] at hcomp
      refine hcomp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      have hint_diff : Integrable (fun x : ℝ ↦ v t x - v t₀ x) := (hv_shift t).sub (hv_shift t₀)
      have h_eq :
          (fun x : ℝ ↦ v t₀ (x + -(c * (t - t₀))) - v t₀ x) = fun x : ℝ ↦ v t x - v t₀ x := by
        ext x; dsimp only [v]; rw [show x + -(c * (t - t₀)) - c * t₀ = x - c * t by ring]
      simp only [Function.comp_apply]
      rw [h_eq, eLpNorm_one_eq_lintegral_eNorm hint_diff.aestronglyMeasurable]
      exact (integral_norm_eq_lintegral_eNorm hint_diff.aestronglyMeasurable).symm
    · intro t _ α
      have hcont : ContinuousAt (fun q : ℝ × ℝ ↦ v q.1 q.2) (t, c * t) :=
        ((hv_c1.continuous).comp
          (continuous_snd.sub (continuous_const.mul continuous_fst))).continuousAt
      rw [show xJ t α = c * t from rfl]
      have htend_v : Tendsto (fun q : ℝ × ℝ ↦ v q.1 q.2) (𝓝 (t, c * t)) (𝓝 (vBar 0)) := by
        simpa [v] using hcont.tendsto
      have hdu_pos : (fun q : ℝ × ℝ ↦ deriv (fun z ↦ u q.1 z) q.2) =ᶠ[
          𝓝[{q : ℝ × ℝ | q.1 ∈ Ioo 0 T ∧ c * q.1 < q.2}] (t, c * t)] fun _ ↦ 0 := by
        rw [EventuallyEq, eventually_nhdsWithin_iff]
        filter_upwards with q ⟨_, hgt⟩
        have hev : (fun z : ℝ ↦ u q.1 z) =ᶠ[𝓝 q.2] fun _ ↦ uPlus := by
          filter_upwards [Ioi_mem_nhds hgt] with z hz
          exact translatingJumpProfile_of_ge hz.le
        exact ((hasDerivAt_const q.2 uPlus).congr_of_eventuallyEq hev).deriv
      have hdu_neg : (fun q : ℝ × ℝ ↦ deriv (fun z ↦ u q.1 z) q.2) =ᶠ[
          𝓝[{q : ℝ × ℝ | q.1 ∈ Ioo 0 T ∧ q.2 < c * q.1}] (t, c * t)] fun _ ↦ 0 := by
        rw [EventuallyEq, eventually_nhdsWithin_iff]
        filter_upwards with q ⟨_, hlt⟩
        have hev : (fun z : ℝ ↦ u q.1 z) =ᶠ[𝓝 q.2] fun _ ↦ uMinus := by
          filter_upwards [Iio_mem_nhds hlt] with z hz
          exact translatingJumpProfile_of_lt hz
        exact ((hasDerivAt_const q.2 uMinus).congr_of_eventuallyEq hev).deriv
      exact ⟨tendsto_const_nhds.congr' hdu_pos.symm,
        tendsto_const_nhds.congr' hdu_neg.symm,
        htend_v.mono_left nhdsWithin_le_nhds,
        htend_v.mono_left nhdsWithin_le_nhds⟩

/-- Non-tautology negative witness for `IsBressanMarsonHyperbolicSystem`. -/
theorem exists_not_isBressanMarsonHyperbolicSystem :
    ∃ (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (G U_K K : Set (Fin 2 → ℝ))
      (lamAvg : Fin 2 → (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ)
      (lAvg rAvg : Fin 2 → (Fin 2 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ),
      ¬ IsBressanMarsonHyperbolicSystem 2 f G U_K K lamAvg lAvg rAvg :=
  ⟨fun _ ↦ 0, univ, univ, {0}, fun _ _ ↦ 0, fun i _ ↦ Pi.single i 1, fun i _ ↦ Pi.single i 1,
    fun h ↦ lt_irrefl 0 (h.2.2.2.2.2.2.2.2.2.2.2.1 0 1 (by decide) (0, 0) ⟨trivial, trivial⟩
      (0, 0) ⟨trivial, trivial⟩)⟩

/-- Non-tautology negative witness for `IsAdmissibleSimpleDiscontinuity`. -/
theorem exists_not_isAdmissibleSimpleDiscontinuity :
    ∃ (f : (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (lamAvg : Fin 1 → (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ)
      (lAvg rAvg : Fin 1 → (Fin 1 → ℝ) × (Fin 1 → ℝ) → Fin 1 → ℝ)
      (k : Fin 1) (s : ℝ) (uPlus uMinus : Fin 1 → ℝ),
      ¬ IsAdmissibleSimpleDiscontinuity f lamAvg lAvg rAvg k s uPlus uMinus :=
  ⟨fun x ↦ x, fun _ _ ↦ 0, fun _ _ ↦ fun _ ↦ 1, fun _ _ ↦ fun _ ↦ 1, 0, 0, 0, 0,
    fun h ↦ lt_irrefl 0 h.2.2.2.1⟩

/-- Non-tautology negative witness for `IsClassicalBressanMarsonGTVSolution`. -/
theorem exists_not_isClassicalBressanMarsonGTVSolution :
    ∃ (A : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ)
      (lam : Fin 1 → (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ)
      (l : Fin 1 → (Fin 1 → ℝ) × (Fin 1 → ℝ) → Fin 1 → ℝ)
      (kJ : Fin 1 → Fin 1) (T : ℝ)
      (u v : ℝ → ℝ → Fin 1 → ℝ) (xJ ξ : ℝ → Fin 1 → ℝ)
      (uPlus uMinus u_xPlus u_xMinus vPlus vMinus : ℝ → Fin 1 → Fin 1 → ℝ)
      (v₀ : ℝ → Fin 1 → ℝ) (ξ₀ : Fin 1 → ℝ),
      ¬ IsClassicalBressanMarsonGTVSolution A lam l kJ T u v xJ ξ
        uPlus uMinus u_xPlus u_xMinus vPlus vMinus v₀ ξ₀ :=
  ⟨fun _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ 0, 0,
    fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0,
    fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0,
    fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0,
    fun h ↦ lt_irrefl 0 h.1.1⟩

end StandardLeanAxiomsBaseAndSharpness

end PaperLib.PDE.HyperbolicGTV
