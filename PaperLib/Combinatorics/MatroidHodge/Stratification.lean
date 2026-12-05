module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Compactification.OnePoint.Basic

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Field.ProperSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Multiprojective Zariski Topology and Algebraic Affine Stratifications

Multiprojective Zariski topology on $(\mathbb{P}^1(\mathbb{C}))^E =
(E \to \mathrm{OnePoint}\, \mathbb{C})$ and complex affine / algebraic affine stratifications.

## Main declarations

- `onePointHomogCoord`, `onePointToComplex`, `continuousAt_onePointToComplex`, `onePointInvChart`,
  `continuousAt_onePointInvChart`, `IsMultihomogOnePoint`, `evalOnePointPi`,
  `IsMultihomogOnePoint.isClosed_zeroLocus`, `IsMultiprojZariskiClosed`,
  `IsMultiprojZariskiClosed.isClosed`, Zariski closure rules, `IsIrreducibleMultiprojSubvariety`,
  `isIrreducibleMultiprojSubvariety_univ`, and nontrivial positive/negative witnesses.
- `AffineStratification`, `strataOfDim`, `strataCount`, `StrataSpace`, `finrank_strataSpace`,
  `strataCount_eq_zero_of_gt`, `isLocallyClosed_strata`, `eq_of_closure_eq_univ`,
  `frontier_closure_subset`, `isClosed_biUnion_stratDim_le`,
  `exists_stratDim_eq_zero_of_compact`, `one_le_strataCount_zero_of_compact`,
  `IsAlgebraicAffineStratification`, `IsAlgebraicAffineStratification.isIrreducible`,
  `IsAlgebraicAffineStratification.exists_unique_top_stratum`, `p1AffineStratification`,
  `p1AffineStratification_strataCount`, `isAlgebraicAffineStratification_p1`, and nontrivial
  positive/negative witnesses for `IsAlgebraicAffineStratification`.
-/

@[expose] public section

open Set Topology Filter

/-! ### 1. Multiprojective Zariski Topology on `E → OnePoint ℂ` -/

section MultiprojectiveZariski

/-- Canonical homogeneous coordinates on $\mathrm{OnePoint}\, \mathbb{C}$:
$\infty \mapsto (1, 0)$ and $(z : \mathbb{C}) \mapsto (z, 1)$. -/
def onePointHomogCoord : OnePoint ℂ → Fin 2 → ℂ
  | OnePoint.infty => ![1, 0]
  | (z : ℂ) => ![z, 1]

/-- Homogeneous coordinates of $\infty \in \mathrm{OnePoint}\, \mathbb{C}$ are $(1, 0)$. -/
@[simp, grind =] theorem onePointHomogCoord_infty :
    onePointHomogCoord OnePoint.infty = ![1, 0] := rfl

/-- Homogeneous coordinates of a finite point $(z : \mathbb{C})$ are $(z, 1)$. -/
@[simp, grind =] theorem onePointHomogCoord_coe (z : ℂ) :
    onePointHomogCoord (z : OnePoint ℂ) = ![z, 1] := rfl

/-- The second homogeneous coordinate of $p \in \mathrm{OnePoint}\, \mathbb{C}$ vanishes iff
$p = \infty$. -/
theorem onePointHomogCoord_one_eq_zero_iff (p : OnePoint ℂ) :
    onePointHomogCoord p 1 = 0 ↔ p = OnePoint.infty := by cases p <;> simp

variable {E : Type*}

/-- Multihomogeneity of multidegree $d : E \to \mathbb{N}$ for
$f \in \mathbb{C}[x_{i, 0}, x_{i, 1}]_{i \in E}$. -/
def IsMultihomogOnePoint (d : E → ℕ) (f : MvPolynomial (E × Fin 2) ℂ) : Prop :=
  ∀ m ∈ f.support, ∀ i : E, m (i, 0) + m (i, 1) = d i

/-- Definitional unfolding of `IsMultihomogOnePoint`. -/
theorem isMultihomogOnePoint_def (d : E → ℕ) (f : MvPolynomial (E × Fin 2) ℂ) :
    IsMultihomogOnePoint d f = (∀ m ∈ f.support, ∀ i : E, m (i, 0) + m (i, 1) = d i) := rfl

/-- Logical characterization of `IsMultihomogOnePoint`. -/
@[simp, grind =] theorem isMultihomogOnePoint_iff (d : E → ℕ) (f : MvPolynomial (E × Fin 2) ℂ) :
    IsMultihomogOnePoint d f ↔ ∀ m ∈ f.support, ∀ i : E, m (i, 0) + m (i, 1) = d i := Iff.rfl

/-- Every indeterminate $x_{i, k}$ is multihomogeneous of multidegree $\delta_i$. -/
theorem isMultihomogOnePoint_X [DecidableEq E] (i : E) (k : Fin 2) :
    IsMultihomogOnePoint (Pi.single i 1) (MvPolynomial.X (i, k)) := fun m hm j ↦ by
  rw [MvPolynomial.X] at hm
  obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
  by_cases hji : j = i
  · subst hji; fin_cases k <;> simp
  · simp [hji, Pi.single_eq_of_ne]

/-- Positive nontrivial witness for `IsMultihomogOnePoint` on $E = \mathrm{Fin}\, 2$. -/
theorem exists_nontrivial_isMultihomogOnePoint :
    ∃ (E : Type) (_ : Fintype E) (_ : Nontrivial E) (d : E → ℕ)
      (f : MvPolynomial (E × Fin 2) ℂ), f ≠ 0 ∧ IsMultihomogOnePoint d f :=
  ⟨Fin 2, inferInstance, inferInstance, Pi.single (0 : Fin 2) 1,
    MvPolynomial.X ((0 : Fin 2), (0 : Fin 2)), MvPolynomial.X_ne_zero _,
    isMultihomogOnePoint_X (0 : Fin 2) (0 : Fin 2)⟩

/-- Negative nontrivial witness for `IsMultihomogOnePoint` on $E = \mathrm{Fin}\, 2$:
the inhomogeneous polynomial $x_{0, 0} + 1$ fails `IsMultihomogOnePoint d` for every $d$. -/
theorem exists_nontrivial_not_isMultihomogOnePoint :
    ∃ (E : Type) (_ : Fintype E) (_ : Nontrivial E) (f : MvPolynomial (E × Fin 2) ℂ),
      f ≠ 0 ∧ ∀ d : E → ℕ, ¬ IsMultihomogOnePoint d f := by
  let f : MvPolynomial (Fin 2 × Fin 2) ℂ := MvPolynomial.X ((0 : Fin 2), (0 : Fin 2)) + 1
  have h0 : (0 : Fin 2 × Fin 2 →₀ ℕ) ∈ f.support := by
    simp [f, MvPolynomial.mem_support_iff, MvPolynomial.coeff_zero_X]
  have h1 : Finsupp.single ((0 : Fin 2), (0 : Fin 2)) 1 ∈ f.support := by
    simp [f, MvPolynomial.mem_support_iff, MvPolynomial.coeff_X, MvPolynomial.coeff_one,
      Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)]
  refine ⟨Fin 2, inferInstance, inferInstance, f, fun hf ↦ by simp [hf] at h0, fun d hd ↦ ?_⟩
  have heq0 := hd 0 h0 0
  have heq1 := hd (Finsupp.single ((0 : Fin 2), (0 : Fin 2)) 1) h1 0
  simp at heq0 heq1
  omega

namespace IsMultihomogOnePoint
variable {d d₁ d₂ : E → ℕ} {f g : MvPolynomial (E × Fin 2) ℂ}
/-- Sum of two multihomogeneous polynomials of multidegree $d$. -/
theorem add (hf : IsMultihomogOnePoint d f) (hg : IsMultihomogOnePoint d g) :
    IsMultihomogOnePoint d (f + g) := by
  classical
  exact fun m hm i ↦ (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim
    (fun h ↦ hf m h i) (fun h ↦ hg m h i)

/-- Product of multihomogeneous polynomials of multidegrees $d_1, d_2$. -/
theorem mul (hf : IsMultihomogOnePoint d₁ f) (hg : IsMultihomogOnePoint d₂ g) :
    IsMultihomogOnePoint (d₁ + d₂) (f * g) := by
  classical
  intro m hm i
  rcases Finset.mem_add.mp (MvPolynomial.support_mul f g hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  simp only [Finsupp.add_apply, Pi.add_apply]
  have := hf m₁ hm₁ i; have := hg m₂ hm₂ i; omega

/-- Scaling coordinate pair $i$ by $c_i$ multiplies a multidegree-$d$ polynomial by
$\prod_i c_i^{d_i}$. -/
theorem eval_scale [Fintype E] (hf : IsMultihomogOnePoint d f) (c : E → ℂ) (τ : E × Fin 2 → ℂ) :
    MvPolynomial.eval (fun iv ↦ c iv.1 * τ iv) f =
      (∏ i : E, c i ^ d i) * MvPolynomial.eval τ f := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hsup : ∀ g : E × Fin 2 → ℂ, ∏ iv ∈ m.support, g iv ^ m iv = ∏ iv, g iv ^ m iv := fun g ↦
    Finset.prod_subset (Finset.subset_univ _) fun _ _ h ↦ by
      rw [Finsupp.notMem_support_iff.mp h, pow_zero]
  have hprod : (∏ iv ∈ m.support, (c iv.1 * τ iv) ^ m iv) =
      (∏ i : E, c i ^ d i) * ∏ iv ∈ m.support, τ iv ^ m iv := by
    rw [hsup, hsup]; simp only [mul_pow, Finset.prod_mul_distrib]
    congr 1; rw [Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [Fin.prod_univ_two, ← pow_add, hf m hm i]
  rw [hprod]; ring
end IsMultihomogOnePoint

/-- Evaluation of $f \in \mathbb{C}[x_{i, 0}, x_{i, 1}]_{i \in E}$ at `onePointHomogCoord`. -/
noncomputable def evalOnePointPi (f : MvPolynomial (E × Fin 2) ℂ) (y : E → OnePoint ℂ) : ℂ :=
  MvPolynomial.eval (fun iv : E × Fin 2 ↦ onePointHomogCoord (y iv.1) iv.2) f

/-- Definitional unfolding of `evalOnePointPi`. -/
theorem evalOnePointPi_def (f : MvPolynomial (E × Fin 2) ℂ) (y : E → OnePoint ℂ) :
    evalOnePointPi f y =
      MvPolynomial.eval (fun iv : E × Fin 2 ↦ onePointHomogCoord (y iv.1) iv.2) f := rfl

/-- Evaluating the zero polynomial with `evalOnePointPi` gives `0`. -/
@[simp, grind =] theorem evalOnePointPi_zero (y : E → OnePoint ℂ) :
    evalOnePointPi (0 : MvPolynomial (E × Fin 2) ℂ) y = 0 := map_zero _

/-- Evaluating a constant polynomial `MvPolynomial.C c` with `evalOnePointPi` gives `c`. -/
@[simp, grind =] theorem evalOnePointPi_C (c : ℂ) (y : E → OnePoint ℂ) :
    evalOnePointPi (MvPolynomial.C c) y = c := MvPolynomial.eval_C c

/-- Evaluating an indeterminate `MvPolynomial.X (i, k)` with `evalOnePointPi` gives the
`k`-th homogeneous coordinate of `y i`. -/
@[simp, grind =] theorem evalOnePointPi_X (i : E) (k : Fin 2) (y : E → OnePoint ℂ) :
    evalOnePointPi (MvPolynomial.X (i, k)) y = onePointHomogCoord (y i) k :=
  MvPolynomial.eval_X (i, k)

/-- `evalOnePointPi` is additive in the polynomial argument. -/
@[simp, grind =] theorem evalOnePointPi_add (f g : MvPolynomial (E × Fin 2) ℂ)
    (y : E → OnePoint ℂ) : evalOnePointPi (f + g) y = evalOnePointPi f y + evalOnePointPi g y :=
  map_add _ f g

/-- `evalOnePointPi` is multiplicative in the polynomial argument. -/
@[simp, grind =] theorem evalOnePointPi_mul (f g : MvPolynomial (E × Fin 2) ℂ)
    (y : E → OnePoint ℂ) : evalOnePointPi (f * g) y = evalOnePointPi f y * evalOnePointPi g y :=
  map_mul _ f g

/-- Standard affine chart on $\mathrm{OnePoint}\, \mathbb{C}$, sending $\infty \mapsto 0$ and
$(z : \mathbb{C}) \mapsto z$. -/
def onePointToComplex : OnePoint ℂ → ℂ | OnePoint.infty => 0 | (z : ℂ) => z

/-- `onePointToComplex` sends $\infty$ to `0`. -/
@[simp, grind =] theorem onePointToComplex_infty : onePointToComplex OnePoint.infty = 0 := rfl

/-- `onePointToComplex` acts as the identity on finite points $(z : \mathbb{C})$. -/
@[simp, grind =] theorem onePointToComplex_coe (z : ℂ) : onePointToComplex (z : OnePoint ℂ) = z :=
  rfl

/-- Inverse affine chart on $\mathrm{OnePoint}\, \mathbb{C}$, sending $\infty \mapsto 0$ and
$(z : \mathbb{C}) \mapsto z^{-1}$. -/
noncomputable def onePointInvChart : OnePoint ℂ → ℂ | OnePoint.infty => 0 | (z : ℂ) => z⁻¹

/-- `onePointInvChart` sends $\infty$ to `0`. -/
@[simp, grind =] theorem onePointInvChart_infty : onePointInvChart OnePoint.infty = 0 := rfl

/-- `onePointInvChart` sends a finite point $(z : \mathbb{C})$ to $z^{-1}$. -/
@[simp, grind =] theorem onePointInvChart_coe (z : ℂ) : onePointInvChart (z : OnePoint ℂ) = z⁻¹ :=
  rfl

/-- The finite affine chart `onePointToComplex` is continuous at every finite point of
$\mathrm{OnePoint}\, \mathbb{C}$. -/
theorem continuousAt_onePointToComplex {p : OnePoint ℂ} (hp : p ≠ OnePoint.infty) :
    ContinuousAt onePointToComplex p := by
  cases p with
  | infty => exact absurd rfl hp
  | coe z =>
    rw [ContinuousAt, ← OnePoint.isOpenEmbedding_coe.map_nhds_eq z, Filter.tendsto_map'_iff]
    exact continuousAt_id

/-- The inverse affine chart `onePointInvChart` is continuous at every nonzero point of
$\mathrm{OnePoint}\, \mathbb{C}$ (including $\infty$). -/
theorem continuousAt_onePointInvChart {p : OnePoint ℂ}
    (hp : p ≠ ((0 : ℂ) : OnePoint ℂ)) : ContinuousAt onePointInvChart p := by
  cases p with
  | infty =>
    rw [ContinuousAt, show onePointInvChart OnePoint.infty = 0 from rfl, Metric.tendsto_nhds]
    intro ε hε
    refine Filter.mem_of_superset (OnePoint.le_nhds_infty.mp le_rfl (Metric.closedBall (0 : ℂ) ε⁻¹)
      Metric.isClosed_closedBall (isCompact_closedBall (0 : ℂ) ε⁻¹)) ?_
    rintro (rfl | z) hz
    · change dist (0 : ℂ) 0 < ε; simpa using hε
    · rcases hz with ⟨w, hw, hwz⟩ | hinf
      · obtain rfl := OnePoint.coe_injective hwz
        have hlt : ε⁻¹ < ‖w‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
        change dist w⁻¹ 0 < ε; rw [dist_zero_right, norm_inv]; exact inv_lt_of_inv_lt₀ hε hlt
      · exact absurd hinf (OnePoint.coe_ne_infty z)
  | coe z =>
    rw [ContinuousAt, ← OnePoint.isOpenEmbedding_coe.map_nhds_eq z, Filter.tendsto_map'_iff]
    exact continuousAt_inv₀ fun h0 ↦ hp (h0 ▸ rfl)

/-- The zero locus of any multihomogeneous polynomial on $(\mathbb{P}^1(\mathbb{C}))^E$ (finite
$E$) is closed in the product Alexandroff topology. -/
theorem IsMultihomogOnePoint.isClosed_zeroLocus [Finite E] {d : E → ℕ}
    {f : MvPolynomial (E × Fin 2) ℂ} (hf : IsMultihomogOnePoint d f) :
    IsClosed {y : E → OnePoint ℂ | evalOnePointPi f y = 0} := by
  classical
  cases nonempty_fintype E
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro y₀ hy₀
  let Iinf : Set E := {i : E | y₀ i = OnePoint.infty}
  let U : Set (E → OnePoint ℂ) :=
    (⋂ i ∈ Iinfᶜ, (fun y : E → OnePoint ℂ ↦ y i) ⁻¹' {OnePoint.infty}ᶜ) ∩
    (⋂ i ∈ Iinf, (fun y : E → OnePoint ℂ ↦ y i) ⁻¹' {((0 : ℂ) : OnePoint ℂ)}ᶜ)
  have hU : IsOpen U :=
    ((Set.toFinite Iinfᶜ).isOpen_biInter fun i _ ↦
      OnePoint.isClosed_infty.isOpen_compl.preimage (continuous_apply i)).inter
    ((Set.toFinite Iinf).isOpen_biInter fun i _ ↦
      (isClosed_singleton (x := ((0 : ℂ) : OnePoint ℂ))).isOpen_compl.preimage
        (continuous_apply i))
  have hy₀U : y₀ ∈ U := ⟨mem_iInter₂.mpr fun _ hi ↦ hi,
    mem_iInter₂.mpr fun _ hi h0 ↦ OnePoint.coe_ne_infty 0 (h0.symm.trans hi)⟩
  let τ : (E → OnePoint ℂ) → (E × Fin 2 → ℂ) := fun y iv ↦
    if iv.1 ∈ Iinf then ![1, onePointInvChart (y iv.1)] iv.2
    else ![onePointToComplex (y iv.1), 1] iv.2
  have hτ_cont : ContinuousAt (fun y ↦ MvPolynomial.eval (τ y) f) y₀ := by
    have hcoord : ContinuousAt τ y₀ := continuousAt_pi.mpr fun ⟨i, k⟩ ↦ by
      have ha : ContinuousAt (fun y : E → OnePoint ℂ ↦ y i) y₀ := (continuous_apply i).continuousAt
      by_cases hi : i ∈ Iinf <;> fin_cases k <;> dsimp only [τ] <;> simp only [hi, ↓reduceIte]
      · exact continuousAt_const
      · exact (continuousAt_onePointInvChart (by rw [hi]; exact OnePoint.infty_ne_coe 0)).comp ha
      · exact ContinuousAt.comp (g := onePointToComplex) (f := fun y : E → OnePoint ℂ ↦ y i)
          (continuousAt_onePointToComplex hi) ha
      · exact continuousAt_const
    have hpoly : Continuous (fun v : E × Fin 2 → ℂ ↦ MvPolynomial.eval v f) := by
      rw [funext fun v ↦ MvPolynomial.eval_eq v f]
      exact continuous_finsetSum _ fun _ _ ↦ continuous_const.mul
        (continuous_finsetProd _ fun iv _ ↦ (continuous_apply iv).pow _)
    exact hpoly.continuousAt.comp hcoord
  have heval_iff : ∀ y ∈ U, evalOnePointPi f y ≠ 0 ↔ MvPolynomial.eval (τ y) f ≠ 0 := by
    intro y ⟨hy1, hy2⟩
    let c : E → ℂ := fun i ↦
      if i ∈ Iinf then (if y i = OnePoint.infty then 1 else onePointToComplex (y i)) else 1
    have hc : ∀ i : E, c i ≠ 0 := fun i ↦ by
      by_cases hi : i ∈ Iinf
      · cases hval : y i with
        | infty => simp [c, hi, hval]
        | coe z => simpa [c, hi, hval, onePointToComplex] using
            show z ≠ 0 from fun h0 ↦ mem_iInter₂.mp hy2 i hi (hval.trans (h0 ▸ rfl))
      · simp [c, hi]
    have hscale : (fun iv : E × Fin 2 ↦ onePointHomogCoord (y iv.1) iv.2) =
        fun iv ↦ c iv.1 * τ y iv := by
      ext ⟨i, k⟩; by_cases hi : i ∈ Iinf
      · cases hval : y i with
        | infty => fin_cases k <;> simp [c, τ, hi, hval, onePointInvChart]
        | coe z =>
          have hz : z ≠ 0 := fun h0 ↦ mem_iInter₂.mp hy2 i hi (hval.trans (h0 ▸ rfl))
          fin_cases k <;> simp [c, τ, hi, hval, onePointToComplex, onePointInvChart,
            mul_inv_cancel₀ hz]
      · cases hval : y i with
        | infty => exact absurd hval (mem_iInter₂.mp hy1 i hi)
        | coe z => fin_cases k <;> simp [c, τ, hi, hval, onePointToComplex]
    rw [evalOnePointPi_def, hscale, hf.eval_scale c (τ y)]
    exact mul_ne_zero_iff.trans
      ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hc i), h⟩⟩
  filter_upwards [hU.mem_nhds hy₀U,
    hτ_cont.eventually (isOpen_compl_singleton.mem_nhds ((heval_iff y₀ hy₀U).mp hy₀))] with y hyU hτ
  exact (heval_iff y hyU).mpr hτ

/-- Multiprojective Zariski-closed subset of $(\mathbb{P}^1(\mathbb{C}))^E$, cut out by a family
of multihomogeneous polynomials. -/
def IsMultiprojZariskiClosed (Z : Set (E → OnePoint ℂ)) : Prop :=
  ∃ S : Set ((E → ℕ) × MvPolynomial (E × Fin 2) ℂ),
    (∀ p ∈ S, IsMultihomogOnePoint p.1 p.2) ∧
    Z = {y : E → OnePoint ℂ | ∀ p ∈ S, evalOnePointPi p.2 y = 0}

/-- Definitional unfolding of `IsMultiprojZariskiClosed`. -/
theorem isMultiprojZariskiClosed_def (Z : Set (E → OnePoint ℂ)) :
    IsMultiprojZariskiClosed Z = (∃ S : Set ((E → ℕ) × MvPolynomial (E × Fin 2) ℂ),
      (∀ p ∈ S, IsMultihomogOnePoint p.1 p.2) ∧
      Z = {y : E → OnePoint ℂ | ∀ p ∈ S, evalOnePointPi p.2 y = 0}) := rfl

/-- Logical characterization of `IsMultiprojZariskiClosed`. -/
@[simp, grind =] theorem isMultiprojZariskiClosed_iff (Z : Set (E → OnePoint ℂ)) :
    IsMultiprojZariskiClosed Z ↔ ∃ S : Set ((E → ℕ) × MvPolynomial (E × Fin 2) ℂ),
      (∀ p ∈ S, IsMultihomogOnePoint p.1 p.2) ∧
      Z = {y : E → OnePoint ℂ | ∀ p ∈ S, evalOnePointPi p.2 y = 0} := Iff.rfl

/-- Every `IsMultiprojZariskiClosed` subset (finite $E$) is closed in the product topology. -/
theorem IsMultiprojZariskiClosed.isClosed [Finite E] {Z : Set (E → OnePoint ℂ)}
    (hZ : IsMultiprojZariskiClosed Z) : IsClosed Z := by
  obtain ⟨S, hS, rfl⟩ := hZ
  convert isClosed_biInter fun p hp ↦ (hS p hp).isClosed_zeroLocus using 1; ext; simp

/-- $(\mathbb{P}^1(\mathbb{C}))^E$ is multiprojective Zariski-closed. -/
theorem isMultiprojZariskiClosed_univ :
    IsMultiprojZariskiClosed (Set.univ : Set (E → OnePoint ℂ)) :=
  ⟨∅, fun _ h ↦ False.elim h, by ext; simp⟩

/-- The zero locus of a multihomogeneous polynomial is multiprojective Zariski-closed. -/
theorem isMultiprojZariskiClosed_zeroLocus {d : E → ℕ} {f : MvPolynomial (E × Fin 2) ℂ}
    (hf : IsMultihomogOnePoint d f) :
    IsMultiprojZariskiClosed {y : E → OnePoint ℂ | evalOnePointPi f y = 0} :=
  ⟨{(d, f)}, by rintro _ rfl; exact hf, by ext; simp⟩

/-- Arbitrary intersections of multiprojective Zariski-closed sets are Zariski-closed. -/
theorem isMultiprojZariskiClosed_sInter {𝒞 : Set (Set (E → OnePoint ℂ))}
    (h𝒞 : ∀ Z ∈ 𝒞, IsMultiprojZariskiClosed Z) : IsMultiprojZariskiClosed (⋂₀ 𝒞) := by
  choose S hShom hSeq using fun (Z : 𝒞) ↦ h𝒞 Z.1 Z.2
  refine ⟨⋃ Z : 𝒞, S Z, fun p hp ↦ by rcases mem_iUnion.mp hp with ⟨Z, h⟩; exact hShom Z p h, ?_⟩
  ext y; simp only [mem_sInter, mem_ofPred_eq, mem_iUnion, forall_exists_index]
  exact ⟨fun hy p Z hp ↦ (hSeq Z ▸ hy Z.1 Z.2) p hp,
    fun hy Z hZ ↦ by rw [show Z = _ from hSeq ⟨Z, hZ⟩]; exact fun p hp ↦ hy p ⟨Z, hZ⟩ hp⟩

/-- Indexed intersections of multiprojective Zariski-closed sets are Zariski-closed. -/
theorem isMultiprojZariskiClosed_iInter {ι : Sort*} {Z : ι → Set (E → OnePoint ℂ)}
    (hZ : ∀ i, IsMultiprojZariskiClosed (Z i)) : IsMultiprojZariskiClosed (⋂ i, Z i) := by
  rw [← sInter_range]; exact isMultiprojZariskiClosed_sInter fun _ ⟨i, hi⟩ ↦ hi ▸ hZ i

/-- Binary intersection of multiprojective Zariski-closed sets is Zariski-closed. -/
theorem isMultiprojZariskiClosed_inter {Z₁ Z₂ : Set (E → OnePoint ℂ)}
    (h₁ : IsMultiprojZariskiClosed Z₁) (h₂ : IsMultiprojZariskiClosed Z₂) :
    IsMultiprojZariskiClosed (Z₁ ∩ Z₂) := by
  rw [← sInter_pair]
  exact isMultiprojZariskiClosed_sInter fun _ h ↦ h.elim (fun h ↦ h ▸ h₁) (fun h ↦ h ▸ h₂)

/-- Binary union of multiprojective Zariski-closed sets is Zariski-closed. -/
theorem isMultiprojZariskiClosed_union {Z₁ Z₂ : Set (E → OnePoint ℂ)}
    (h₁ : IsMultiprojZariskiClosed Z₁) (h₂ : IsMultiprojZariskiClosed Z₂) :
    IsMultiprojZariskiClosed (Z₁ ∪ Z₂) := by
  obtain ⟨S₁, hS₁, rfl⟩ := h₁; obtain ⟨S₂, hS₂, rfl⟩ := h₂
  refine ⟨{q | ∃ p₁ ∈ S₁, ∃ p₂ ∈ S₂, q = (p₁.1 + p₂.1, p₁.2 * p₂.2)},
    by rintro _ ⟨p₁, hp₁, p₂, hp₂, rfl⟩; exact (hS₁ p₁ hp₁).mul (hS₂ p₂ hp₂), ?_⟩
  ext y; simp only [mem_union, mem_ofPred_eq]; constructor
  · rintro (hy₁ | hy₂) _ ⟨p₁, hp₁, p₂, hp₂, rfl⟩
    · rw [evalOnePointPi_mul, hy₁ p₁ hp₁, zero_mul]
    · rw [evalOnePointPi_mul, hy₂ p₂ hp₂, mul_zero]
  · intro hy; by_cases hy₁ : ∀ p₁ ∈ S₁, evalOnePointPi p₁.2 y = 0
    · exact Or.inl hy₁
    · push Not at hy₁; obtain ⟨p₁, hp₁, hne⟩ := hy₁
      refine Or.inr fun p₂ hp₂ ↦ ?_
      have hm := hy _ ⟨p₁, hp₁, p₂, hp₂, rfl⟩; rw [evalOnePointPi_mul] at hm
      exact (mul_eq_zero.mp hm).resolve_left hne

/-- The coordinate hyperplane $\{y \mid y_i = \infty\}$ is multiprojective Zariski-closed. -/
theorem isMultiprojZariskiClosed_coord_eq_infty (i : E) :
    IsMultiprojZariskiClosed {y : E → OnePoint ℂ | y i = OnePoint.infty} := by
  classical
  convert isMultiprojZariskiClosed_zeroLocus (isMultihomogOnePoint_X i 1) using 1
  ext y; simp [onePointHomogCoord_one_eq_zero_iff]

/-- For any $F \subseteq E$, $\{y \mid \forall j \notin F,\, y_j = \infty\}$ is Zariski-closed. -/
theorem isMultiprojZariskiClosed_coord_infty_set (F : Set E) :
    IsMultiprojZariskiClosed {y : E → OnePoint ℂ | ∀ j ∉ F, y j = OnePoint.infty} := by
  convert isMultiprojZariskiClosed_iInter
    fun j : {j : E // j ∉ F} ↦ isMultiprojZariskiClosed_coord_eq_infty j.1 using 1
  ext; simp

private lemma denseRange_coe_onePointPi :
    DenseRange (fun x : E → ℂ ↦ fun i : E ↦ (x i : OnePoint ℂ)) :=
  DenseRange.piMap (ι := E) (X := fun _ ↦ ℂ) (Y := fun _ ↦ OnePoint ℂ)
    fun _ ↦ OnePoint.denseRange_coe

/-- Positive nontrivial witness for `IsMultiprojZariskiClosed` on $E = \mathrm{Fin}\, 2$: the
proper coordinate hyperplane $\{y \mid y_0 = \infty\}$. -/
theorem exists_nontrivial_isMultiprojZariskiClosed :
    ∃ (E : Type) (_ : Fintype E) (_ : Nontrivial E) (Z : Set (E → OnePoint ℂ))
      (_ : Nontrivial Z), Z ≠ Set.univ ∧ IsMultiprojZariskiClosed Z := by
  let Z : Set (Fin 2 → OnePoint ℂ) := {y | y 0 = OnePoint.infty}
  refine ⟨Fin 2, inferInstance, inferInstance, Z,
    ⟨⟨![OnePoint.infty, ((0 : ℂ) : OnePoint ℂ)], rfl⟩,
      ⟨![OnePoint.infty, OnePoint.infty], rfl⟩,
      fun h ↦ OnePoint.coe_ne_infty 0 (congr_fun (congrArg Subtype.val h) 1)⟩,
    fun h ↦ OnePoint.coe_ne_infty 0
      (show (fun _ : Fin 2 ↦ ((0 : ℂ) : OnePoint ℂ)) ∈ Z from h.symm ▸ mem_univ _),
    isMultiprojZariskiClosed_coord_eq_infty 0⟩

/-- Negative nontrivial witness for `IsMultiprojZariskiClosed` on $E = \mathrm{Fin}\, 2$: the
dense affine chart $\mathbb{C}^2 \subsetneq (\mathbb{P}^1(\mathbb{C}))^2$ is not Zariski-closed. -/
theorem exists_nontrivial_not_isMultiprojZariskiClosed :
    ∃ (E : Type) (_ : Fintype E) (_ : Nontrivial E) (U : Set (E → OnePoint ℂ))
      (_ : Nontrivial U), ¬ IsMultiprojZariskiClosed U := by
  let U : Set (Fin 2 → OnePoint ℂ) := Set.range fun x : Fin 2 → ℂ ↦ fun i ↦ (x i : OnePoint ℂ)
  refine ⟨Fin 2, inferInstance, inferInstance, U,
    ⟨⟨fun _ ↦ ((0 : ℂ) : OnePoint ℂ), ⟨0, rfl⟩⟩,
      ⟨fun _ ↦ ((1 : ℂ) : OnePoint ℂ), ⟨fun _ ↦ 1, rfl⟩⟩,
      fun h ↦ zero_ne_one (OnePoint.coe_injective (congr_fun (congrArg Subtype.val h) 0))⟩,
    fun hU ↦ ?_⟩
  have huniv : U = Set.univ :=
    hU.isClosed.closure_eq.symm.trans denseRange_coe_onePointPi.closure_eq
  obtain ⟨x, hx⟩ : (fun _ : Fin 2 ↦ OnePoint.infty) ∈ U := huniv.symm ▸ mem_univ _
  exact OnePoint.coe_ne_infty (x 0) (congr_fun hx 0)

/-- An irreducible multiprojective subvariety $X \subseteq (\mathbb{P}^1(\mathbb{C}))^E$ is
nonempty, `IsMultiprojZariskiClosed`, and not covered by two proper Zariski-closed subsets. -/
def IsIrreducibleMultiprojSubvariety (X : Set (E → OnePoint ℂ)) : Prop :=
  X.Nonempty ∧ IsMultiprojZariskiClosed X ∧ ∀ Z₁ Z₂,
    IsMultiprojZariskiClosed Z₁ → IsMultiprojZariskiClosed Z₂ → X ⊆ Z₁ ∪ Z₂ → X ⊆ Z₁ ∨ X ⊆ Z₂

/-- Definitional unfolding of `IsIrreducibleMultiprojSubvariety`. -/
theorem isIrreducibleMultiprojSubvariety_def (X : Set (E → OnePoint ℂ)) :
    IsIrreducibleMultiprojSubvariety X = (X.Nonempty ∧ IsMultiprojZariskiClosed X ∧ ∀ Z₁ Z₂,
      IsMultiprojZariskiClosed Z₁ → IsMultiprojZariskiClosed Z₂ →
      X ⊆ Z₁ ∪ Z₂ → X ⊆ Z₁ ∨ X ⊆ Z₂) := rfl

/-- Logical characterization of `IsIrreducibleMultiprojSubvariety`. -/
@[simp, grind =] theorem isIrreducibleMultiprojSubvariety_iff (X : Set (E → OnePoint ℂ)) :
    IsIrreducibleMultiprojSubvariety X ↔ X.Nonempty ∧ IsMultiprojZariskiClosed X ∧ ∀ Z₁ Z₂,
      IsMultiprojZariskiClosed Z₁ → IsMultiprojZariskiClosed Z₂ →
      X ⊆ Z₁ ∪ Z₂ → X ⊆ Z₁ ∨ X ⊆ Z₂ := Iff.rfl

namespace IsIrreducibleMultiprojSubvariety
variable {X Z₁ Z₂ : Set (E → OnePoint ℂ)}
/-- Nonemptiness of an `IsIrreducibleMultiprojSubvariety`. -/
theorem nonempty (h : IsIrreducibleMultiprojSubvariety X) : X.Nonempty := h.1

/-- Multiprojective Zariski-closedness of an `IsIrreducibleMultiprojSubvariety`. -/
theorem isMultiprojZariskiClosed (h : IsIrreducibleMultiprojSubvariety X) :
    IsMultiprojZariskiClosed X := h.2.1

/-- Zariski-irreducibility covering property of an `IsIrreducibleMultiprojSubvariety`. -/
theorem subset_or_subset (h : IsIrreducibleMultiprojSubvariety X)
    (hZ₁ : IsMultiprojZariskiClosed Z₁) (hZ₂ : IsMultiprojZariskiClosed Z₂)
    (hcov : X ⊆ Z₁ ∪ Z₂) : X ⊆ Z₁ ∨ X ⊆ Z₂ := h.2.2 Z₁ Z₂ hZ₁ hZ₂ hcov
end IsIrreducibleMultiprojSubvariety

/-- For any finite $E$, $(\mathbb{P}^1(\mathbb{C}))^E$ is an irreducible subvariety. -/
theorem isIrreducibleMultiprojSubvariety_univ [Finite E] :
    IsIrreducibleMultiprojSubvariety (Set.univ : Set (E → OnePoint ℂ)) := by
  refine ⟨⟨fun _ ↦ OnePoint.infty, mem_univ _⟩, isMultiprojZariskiClosed_univ, ?_⟩
  intro Z₁ Z₂ hZ₁ hZ₂ hcov; by_contra hnot; push Not at hnot; obtain ⟨hnot₁, hnot₂⟩ := hnot
  let φ : (E → ℂ) → (E → OnePoint ℂ) := fun x i ↦ (x i : OnePoint ℂ)
  have hcl : closure (Set.range φ) = Set.univ := denseRange_coe_onePointPi.closure_eq
  obtain ⟨_, ⟨x₁, rfl⟩, hx₁⟩ := Set.not_subset.mp fun h ↦
    hnot₁ (hcl ▸ closure_minimal h hZ₁.isClosed)
  obtain ⟨_, ⟨x₂, rfl⟩, hx₂⟩ := Set.not_subset.mp fun h ↦
    hnot₂ (hcl ▸ closure_minimal h hZ₂.isClosed)
  obtain ⟨S₁, _, hS₁⟩ := hZ₁; obtain ⟨S₂, _, hS₂⟩ := hZ₂
  rw [hS₁] at hx₁; simp only [mem_ofPred_eq, not_forall] at hx₁; obtain ⟨p₁, hp₁S, hp₁⟩ := hx₁
  rw [hS₂] at hx₂; simp only [mem_ofPred_eq, not_forall] at hx₂; obtain ⟨p₂, hp₂S, hp₂⟩ := hx₂
  let lm : E × Fin 2 → Polynomial ℂ := fun iv ↦
    if iv.2 = 0 then Polynomial.C (x₁ iv.1) + Polynomial.C (x₂ iv.1 - x₁ iv.1) * Polynomial.X else 1
  let P₁ := MvPolynomial.aeval lm p₁.2; let P₂ := MvPolynomial.aeval lm p₂.2
  have hev : ∀ (f : MvPolynomial (E × Fin 2) ℂ) (t : ℂ),
      (MvPolynomial.aeval lm f).eval t = evalOnePointPi f (φ (x₁ + t • (x₂ - x₁))) := by
    intro f t; let ev : Polynomial ℂ →ₐ[ℂ] ℂ := Polynomial.aeval t
    have hc : Polynomial.eval t (MvPolynomial.aeval lm f) = (ev.comp (MvPolynomial.aeval lm)) f :=
      (Polynomial.aeval_def t _).symm
    rw [hc, MvPolynomial.comp_aeval, evalOnePointPi_def, ← MvPolynomial.aeval_eq_eval]
    congr 1; ext ⟨i, k⟩; fin_cases k <;> simp [lm, ev, φ]; ring
  have hP₁ : P₁ ≠ 0 := fun h0 ↦ hp₁ (by
    have h := hev p₁.2 0; simp only [zero_smul, add_zero] at h
    rw [← h, show MvPolynomial.aeval lm p₁.2 = P₁ from rfl, h0, Polynomial.eval_zero])
  have hP₂ : P₂ ≠ 0 := fun h0 ↦ hp₂ (by
    have h := hev p₂.2 1; simp only [one_smul, add_sub_cancel] at h
    rw [← h, show MvPolynomial.aeval lm p₂.2 = P₂ from rfl, h0, Polynomial.eval_zero])
  obtain ⟨t₀, ht₀⟩ := Infinite.exists_notMem_finset (P₁ * P₂).roots.toFinset
  have hne : (P₁ * P₂).eval t₀ ≠ 0 := fun h0 ↦
    ht₀ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (mul_ne_zero hP₁ hP₂)).mpr h0))
  rw [Polynomial.eval_mul] at hne
  rcases hcov (mem_univ (φ (x₁ + t₀ • (x₂ - x₁)))) with hz₁ | hz₂
  · rw [hS₁] at hz₁; exact (mul_ne_zero_iff.mp hne).1 ((hev p₁.2 t₀).trans (hz₁ p₁ hp₁S))
  · rw [hS₂] at hz₂; exact (mul_ne_zero_iff.mp hne).2 ((hev p₂.2 t₀).trans (hz₂ p₂ hp₂S))

/-- Positive nontrivial witness for `IsIrreducibleMultiprojSubvariety` on $E = \mathrm{Fin}\, 2$. -/
theorem exists_nontrivial_isIrreducibleMultiprojSubvariety :
    ∃ (E : Type) (_ : Fintype E) (_ : Nontrivial E) (X : Set (E → OnePoint ℂ))
      (_ : Nontrivial X), IsIrreducibleMultiprojSubvariety X :=
  ⟨Fin 2, inferInstance, inferInstance, Set.univ,
    ⟨⟨fun _ ↦ ((0 : ℂ) : OnePoint ℂ), mem_univ _⟩, ⟨fun _ ↦ OnePoint.infty, mem_univ _⟩,
      fun h ↦ OnePoint.coe_ne_infty 0 (congr_fun (congrArg Subtype.val h) 0)⟩,
    isIrreducibleMultiprojSubvariety_univ⟩

/-- Negative nontrivial witness for `IsIrreducibleMultiprojSubvariety` on $E = \mathrm{Fin}\, 2$. -/
theorem exists_nontrivial_not_isIrreducibleMultiprojSubvariety :
    ∃ (E : Type) (_ : Fintype E) (_ : Nontrivial E) (X : Set (E → OnePoint ℂ))
      (_ : Nontrivial X), IsMultiprojZariskiClosed X ∧ ¬ IsIrreducibleMultiprojSubvariety X := by
  let Z₀ : Set (Fin 2 → OnePoint ℂ) := {y | y 0 = OnePoint.infty}
  let Z₁ : Set (Fin 2 → OnePoint ℂ) := {y | y 1 = OnePoint.infty}
  have hZ₀ := isMultiprojZariskiClosed_coord_eq_infty (E := Fin 2) 0
  have hZ₁ := isMultiprojZariskiClosed_coord_eq_infty (E := Fin 2) 1
  let y₀ : Fin 2 → OnePoint ℂ := ![OnePoint.infty, ((0 : ℂ) : OnePoint ℂ)]
  let y₁ : Fin 2 → OnePoint ℂ := ![((0 : ℂ) : OnePoint ℂ), OnePoint.infty]
  refine ⟨Fin 2, inferInstance, inferInstance, Z₀ ∪ Z₁,
    ⟨⟨y₀, Or.inl rfl⟩, ⟨y₁, Or.inr rfl⟩,
      fun h ↦ OnePoint.infty_ne_coe 0 (congr_fun (congrArg Subtype.val h) 0)⟩,
    isMultiprojZariskiClosed_union hZ₀ hZ₁, fun hirr ↦ ?_⟩
  rcases hirr.subset_or_subset hZ₀ hZ₁ subset_rfl with hsub₀ | hsub₁
  · exact OnePoint.coe_ne_infty 0 (hsub₀ (show y₁ ∈ Z₀ ∪ Z₁ from Or.inr rfl))
  · exact OnePoint.coe_ne_infty 0 (hsub₁ (show y₀ ∈ Z₀ ∪ Z₁ from Or.inl rfl))

end MultiprojectiveZariski

/-! ### 2. Affine Stratifications and Algebraic Affine Stratifications -/

section AffineStratifications

universe u v

/-- A finite complex **affine stratification** of a topological space $X$ of formal dimension
$d \in \mathbb{N}$: a finite partition into strata homeomorphic to $\mathbb{C}^{\dim S_\alpha}$
($\dim S_\alpha \le d$) whose boundaries $\overline{S_\alpha} \setminus S_\alpha$ lie in the union
of strata of strictly smaller dimension. -/
structure AffineStratification (X : Type u) [TopologicalSpace X] (d : ℕ) where
  /-- Index type for the strata. -/ Index : Type v
  /-- Finiteness of the stratum index type. -/ finiteIndex : Finite Index
  /-- Stratum family $\alpha \mapsto S_\alpha \subseteq X$. -/ strata : Index → Set X
  /-- Complex dimension $\dim_{\mathbb{C}} S_\alpha$ of each stratum. -/ stratDim : Index → ℕ
  /-- Every stratum has dimension at most $d$. -/ stratDim_le : ∀ α, stratDim α ≤ d
  /-- Distinct indices yield disjoint strata. -/
  pairwiseDisjoint : Pairwise (Function.onFun Disjoint strata)
  /-- The strata cover $X$. -/ iUnion_strata : ⋃ α, strata α = Set.univ
  /-- Each stratum is homeomorphic to $\mathbb{C}^{\mathrm{stratDim}\, \alpha}$. -/
  homeomorph_affine : ∀ α, Nonempty (strata α ≃ₜ (Fin (stratDim α) → ℂ))
  /-- Strict frontier condition: the boundary `closure (strata α) \ strata α` of each stratum
  lies in the union of strata of strictly smaller dimension. -/
  frontier : ∀ α, closure (strata α) \ strata α ⊆
    ⋃ (β : Index) (_ : stratDim β < stratDim α), strata β

attribute [instance] AffineStratification.finiteIndex

namespace AffineStratification

variable {X : Type u} [TopologicalSpace X] {d : ℕ} (S : AffineStratification.{u, v} X d)

/-- Set of stratum indices of complex dimension $k$. -/
def strataOfDim (k : ℕ) : Set S.Index := {α : S.Index | S.stratDim α = k}

/-- Definitional unfolding of `AffineStratification.strataOfDim`. -/
theorem strataOfDim_def (k : ℕ) : S.strataOfDim k = {α : S.Index | S.stratDim α = k} := rfl

/-- Membership characterization of `AffineStratification.strataOfDim`. -/
@[simp, grind =] theorem mem_strataOfDim {k : ℕ} {α : S.Index} :
    α ∈ S.strataOfDim k ↔ S.stratDim α = k := Iff.rfl

/-- Number of strata of complex dimension $k$. -/
noncomputable def strataCount (k : ℕ) : ℕ := (S.strataOfDim k).ncard

/-- Definitional unfolding of `AffineStratification.strataCount`. -/
theorem strataCount_def (k : ℕ) : S.strataCount k = (S.strataOfDim k).ncard := rfl

/-- Real vector space freely spanned by the $k$-dimensional strata of $S$. -/
abbrev StrataSpace (k : ℕ) : Type v := S.strataOfDim k → ℝ

/-- The real dimension of `S.StrataSpace k` equals `S.strataCount k`. -/
theorem finrank_strataSpace (k : ℕ) : Module.finrank ℝ (S.StrataSpace k) = S.strataCount k := by
  classical
  let _ : Fintype (S.strataOfDim k) := Fintype.ofFinite _
  rw [strataCount_def, ← Nat.card_coe_set_eq, Module.finrank_pi, Nat.card_eq_fintype_card]

/-- The stratum count vanishes above the formal dimension $d$. -/
theorem strataCount_eq_zero_of_gt {k : ℕ} (hk : d < k) : S.strataCount k = 0 := by
  have hemp : S.strataOfDim k = ∅ := by
    ext α; simp only [mem_strataOfDim, mem_empty_iff_false, iff_false]
    have := S.stratDim_le α; omega
  rw [strataCount_def, hemp, Set.ncard_empty]

/-- With `Fintype S.Index`, `S.strataCount k` equals the cardinality of the filtered finset. -/
theorem strataCount_eq_card_filter (k : ℕ) [Fintype S.Index]
    [DecidablePred fun α : S.Index ↦ S.stratDim α = k] :
    S.strataCount k = (Finset.univ.filter fun α : S.Index ↦ S.stratDim α = k).card := by
  let _ : Fintype (S.strataOfDim k) := Subtype.fintype fun α ↦ S.stratDim α = k
  rw [strataCount_def, Set.ncard_eq_toFinset_card']; congr 1; ext α; simp

/-- Every stratum of an `AffineStratification` is nonempty. -/
theorem strata_nonempty (α : S.Index) : (S.strata α).Nonempty := by
  obtain ⟨e⟩ := S.homeomorph_affine α; exact ⟨(e.symm 0).1, (e.symm 0).2⟩

/-- In a Hausdorff space, every stratum of an `AffineStratification` is locally closed. -/
theorem isLocallyClosed_strata [T2Space X] (α : S.Index) : IsLocallyClosed (S.strata α) := by
  obtain ⟨e⟩ := S.homeomorph_affine α
  have _ : LocallyCompactSpace (S.strata α) :=
    e.isInducing.locallyCompactSpace (by rw [e.range_coe]; exact isOpen_univ.isLocallyClosed)
  have hnbhd : ∀ x ∈ S.strata α, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      U ∩ closure (S.strata α) ⊆ S.strata α := fun x hx ↦ by
    obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds (⟨x, hx⟩ : S.strata α)
    obtain ⟨W, hWK, hW_open, hxW⟩ := mem_nhds_iff.mp hK_nhds
    obtain ⟨U, hU_open, rfl⟩ := isOpen_induced_iff.mp hW_open
    refine ⟨U, hU_open, hxW, fun y ⟨hyU, hycl⟩ ↦ ?_⟩
    obtain ⟨⟨z, hzS⟩, _, rfl⟩ : y ∈ (Subtype.val : S.strata α → X) '' K :=
      (hK_comp.image continuous_subtype_val).isClosed.closure_eq ▸
        closure_mono (s := U ∩ S.strata α) (t := (Subtype.val : S.strata α → X) '' K)
          (fun z hz ↦ ⟨⟨z, hz.2⟩, hWK hz.1, rfl⟩) (hU_open.inter_closure ⟨hyU, hycl⟩)
    exact hzS
  choose U hU_open hxU hU_sub using hnbhd
  refine ⟨⋃ (x : X) (hx : x ∈ S.strata α), U x hx, closure (S.strata α),
    isOpen_iUnion fun x ↦ isOpen_iUnion fun hx ↦ hU_open x hx, isClosed_closure, ?_⟩
  ext y; exact ⟨fun hy ↦ ⟨mem_iUnion₂.mpr ⟨y, hy, hxU y hy⟩, subset_closure hy⟩,
    fun ⟨hyU, hycl⟩ ↦ by obtain ⟨x, hx, hyUx⟩ := mem_iUnion₂.mp hyU; exact hU_sub x hx ⟨hyUx, hycl⟩⟩

/-- In a Hausdorff space, any dense stratum of an `AffineStratification` is open. -/
theorem isOpen_of_closure_eq_univ [T2Space X] {α : S.Index}
    (hα : closure (S.strata α) = Set.univ) : IsOpen (S.strata α) := by
  obtain ⟨U, V, hU, hV, hUV⟩ := S.isLocallyClosed_strata α
  have hVuniv : V = Set.univ :=
    subset_antisymm (subset_univ V) (hα ▸ closure_minimal (hUV ▸ inter_subset_right) hV)
  rw [hUV, hVuniv, inter_univ]; exact hU

/-- In a Hausdorff space, an `AffineStratification` has at most one dense stratum. -/
theorem eq_of_closure_eq_univ [T2Space X] {α β : S.Index}
    (hα : closure (S.strata α) = Set.univ) (hβ : closure (S.strata β) = Set.univ) : α = β := by
  by_contra hne
  obtain ⟨x, hxα, hxβ⟩ := (dense_iff_closure_eq.mpr hβ).inter_open_nonempty
    (S.strata α) (S.isOpen_of_closure_eq_univ hα) (S.strata_nonempty α)
  exact Set.disjoint_left.mp (S.pairwiseDisjoint hne) hxα hxβ

/-- Weak frontier inclusion: every stratum closure lies in the union of strata of at most its
dimension. -/
theorem frontier_closure_subset (α : S.Index) :
    closure (S.strata α) ⊆ ⋃ (β : S.Index) (_ : S.stratDim β ≤ S.stratDim α), S.strata β := by
  intro x hx
  by_cases hxa : x ∈ S.strata α
  · exact mem_iUnion₂.mpr ⟨α, le_rfl, hxa⟩
  · obtain ⟨β, hlt, hxβ⟩ := mem_iUnion₂.mp (S.frontier α ⟨hx, hxa⟩)
    exact mem_iUnion₂.mpr ⟨β, hlt.le, hxβ⟩

/-- Every `k`-skeleton `⋃_{dim α ≤ k} S_α` of an `AffineStratification` is closed. -/
theorem isClosed_biUnion_stratDim_le (k : ℕ) :
    IsClosed (⋃ (α : S.Index) (_ : S.stratDim α ≤ k), S.strata α) := by
  have heq : (⋃ (α : S.Index) (_ : S.stratDim α ≤ k), S.strata α) =
      ⋃ α : {α : S.Index // S.stratDim α ≤ k}, closure (S.strata α.1) := by
    refine subset_antisymm
      (iUnion₂_subset fun α hα ↦ subset_iUnion_of_subset ⟨α, hα⟩ subset_closure)
      (iUnion_subset fun ⟨α, hα⟩ x hx ↦ ?_)
    obtain ⟨β, hβα, hxβ⟩ := mem_iUnion₂.mp (S.frontier_closure_subset α hx)
    exact mem_iUnion₂.mpr ⟨β, hβα.trans hα, hxβ⟩
  rw [heq]
  exact isClosed_iUnion_of_finite fun _ ↦ isClosed_closure

/-- Every `AffineStratification` of a nonempty compact space has a `0`-dimensional stratum. -/
theorem exists_stratDim_eq_zero_of_compact [CompactSpace X] [Nonempty X] :
    ∃ α : S.Index, S.stratDim α = 0 := by
  classical
  cases nonempty_fintype S.Index
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨α₀, _⟩ := mem_iUnion.mp (S.iUnion_strata.symm ▸ mem_univ x₀)
  obtain ⟨α, _, hmin⟩ := Finset.exists_min_image Finset.univ S.stratDim ⟨α₀, Finset.mem_univ α₀⟩
  refine ⟨α, by_contra fun hne ↦ ?_⟩
  have hclosed : IsClosed (S.strata α) := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    by_contra hxa
    obtain ⟨β, hlt, _⟩ := mem_iUnion₂.mp (S.frontier α ⟨hx, hxa⟩)
    exact (hmin β (Finset.mem_univ β)).not_gt hlt
  obtain ⟨e⟩ := S.homeomorph_affine α
  have hcomp_α : IsCompact (Set.univ : Set (S.strata α)) :=
    isCompact_univ_iff.mpr (isCompact_iff_compactSpace.mp hclosed.isCompact)
  have hcomp_C : IsCompact (Set.univ : Set ℂ) := by
    let i₀ : Fin (S.stratDim α) := ⟨0, Nat.pos_of_ne_zero hne⟩
    let f : S.strata α → ℂ := (fun p : Fin (S.stratDim α) → ℂ ↦ p i₀) ∘ e
    have hf_cont : Continuous f := (continuous_apply i₀).comp e.continuous
    have hrange : f '' Set.univ = Set.univ := by
      ext z; simp only [mem_image, mem_univ, true_and, iff_true]
      exact ⟨e.symm (fun _ ↦ z), by simp [f]⟩
    rw [← hrange]
    exact hcomp_α.image hf_cont
  obtain ⟨R, hR⟩ := hcomp_C.isBounded.subset_closedBall (0 : ℂ)
  have hle : ‖((max R 0 + 1 : ℝ) : ℂ)‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR (mem_univ ((max R 0 + 1 : ℝ) : ℂ))
  have hpos : 0 ≤ max R 0 + 1 := add_nonneg (le_max_right R 0) zero_le_one
  rw [Complex.norm_real, Real.norm_of_nonneg hpos] at hle
  exact (lt_add_of_le_of_pos (le_max_left R 0) zero_lt_one).not_ge hle

/-- Every `AffineStratification` of a nonempty compact space has at least one `0`-dimensional
stratum (`1 ≤ S.strataCount 0`). -/
theorem one_le_strataCount_zero_of_compact [CompactSpace X] [Nonempty X] :
    1 ≤ S.strataCount 0 := by
  obtain ⟨α, hα⟩ := S.exists_stratDim_eq_zero_of_compact
  exact Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr ⟨α, hα⟩)

end AffineStratification

/-- An `AffineStratification` $S$ of $X \subseteq (\mathbb{P}^1(\mathbb{C}))^E$ of complex
dimension $d$ is **algebraic** if $X$ is an irreducible multiprojective subvariety, $S$ has a dense
$d$-dimensional stratum, and every stratum closure is Zariski-closed in $X$. -/
def IsAlgebraicAffineStratification {E : Type u} (X : Set (E → OnePoint ℂ)) (d : ℕ)
    (S : AffineStratification.{u, v} X d) : Prop :=
  IsIrreducibleMultiprojSubvariety X ∧
  (∃ α₀ : S.Index, S.stratDim α₀ = d ∧ closure (S.strata α₀) = Set.univ) ∧
  (∀ α : S.Index, ∃ Z : Set (E → OnePoint ℂ),
    IsMultiprojZariskiClosed Z ∧ Subtype.val '' closure (S.strata α) = X ∩ Z)

/-- Definitional unfolding of `IsAlgebraicAffineStratification`. -/
theorem isAlgebraicAffineStratification_def {E : Type u} (X : Set (E → OnePoint ℂ)) (d : ℕ)
    (S : AffineStratification.{u, v} X d) :
    IsAlgebraicAffineStratification X d S = (IsIrreducibleMultiprojSubvariety X ∧
      (∃ α₀ : S.Index, S.stratDim α₀ = d ∧ closure (S.strata α₀) = Set.univ) ∧
      (∀ α : S.Index, ∃ Z : Set (E → OnePoint ℂ),
        IsMultiprojZariskiClosed Z ∧ Subtype.val '' closure (S.strata α) = X ∩ Z)) := rfl

/-- Logical characterization of `IsAlgebraicAffineStratification`. -/
@[simp, grind =] theorem isAlgebraicAffineStratification_iff {E : Type u}
    (X : Set (E → OnePoint ℂ)) (d : ℕ) (S : AffineStratification.{u, v} X d) :
    IsAlgebraicAffineStratification X d S ↔ IsIrreducibleMultiprojSubvariety X ∧
      (∃ α₀ : S.Index, S.stratDim α₀ = d ∧ closure (S.strata α₀) = Set.univ) ∧
      (∀ α : S.Index, ∃ Z : Set (E → OnePoint ℂ),
        IsMultiprojZariskiClosed Z ∧ Subtype.val '' closure (S.strata α) = X ∩ Z) := Iff.rfl

namespace IsAlgebraicAffineStratification
variable {E : Type u} {X : Set (E → OnePoint ℂ)} {d : ℕ} {S : AffineStratification.{u, v} X d}
/-- Irreducibility of $X$ from `IsAlgebraicAffineStratification`. -/
theorem isIrreducible (h : IsAlgebraicAffineStratification X d S) :
    IsIrreducibleMultiprojSubvariety X := h.1

/-- Existence of a dense top-dimensional stratum from `IsAlgebraicAffineStratification`. -/
theorem exists_dense_top_stratum (h : IsAlgebraicAffineStratification X d S) :
    ∃ α₀ : S.Index, S.stratDim α₀ = d ∧ closure (S.strata α₀) = Set.univ := h.2.1

/-- Existence and uniqueness of the dense top-dimensional stratum. -/
theorem exists_unique_top_stratum (h : IsAlgebraicAffineStratification X d S) :
    ∃! α₀ : S.Index, S.stratDim α₀ = d ∧ closure (S.strata α₀) = Set.univ := by
  obtain ⟨α₀, hdim, hcl⟩ := h.2.1
  exact ⟨α₀, ⟨hdim, hcl⟩, fun β ⟨_, hβcl⟩ ↦ S.eq_of_closure_eq_univ hβcl hcl⟩

/-- Multiprojective Zariski-closedness in $X$ of each stratum closure. -/
theorem exists_zariskiClosed_closure (h : IsAlgebraicAffineStratification X d S) (α : S.Index) :
    ∃ Z : Set (E → OnePoint ℂ),
      IsMultiprojZariskiClosed Z ∧ Subtype.val '' closure (S.strata α) = X ∩ Z := h.2.2 α
end IsAlgebraicAffineStratification

/-! ### 3. Standard Stratification of $\mathbb{P}^1(\mathbb{C}) = \mathbb{C} \sqcup \{\infty\}$ -/

private lemma isClosed_p1StratumZero :
    IsClosed {x : (Set.univ : Set (Fin 1 → OnePoint ℂ)) | x.1 0 = OnePoint.infty} :=
  isClosed_eq ((continuous_apply 0).comp continuous_subtype_val) continuous_const

private noncomputable def p1StratumZeroHomeomorph :
    ({x : (Set.univ : Set (Fin 1 → OnePoint ℂ)) | x.1 0 = OnePoint.infty} :
        Set (Set.univ : Set (Fin 1 → OnePoint ℂ))) ≃ₜ (Fin 0 → ℂ) where
  toFun _ i := Fin.elim0 i
  invFun _ := ⟨⟨fun _ ↦ OnePoint.infty, mem_univ _⟩, rfl⟩
  left_inv x := (Subtype.ext <| Subtype.ext <| funext fun i ↦ by rw [Fin.eq_zero i]; exact x.2).symm
  right_inv _ := funext fun i ↦ Fin.elim0 i
  continuous_toFun := continuous_pi fun i ↦ Fin.elim0 i
  continuous_invFun := continuous_const

private noncomputable def p1StratumOneHomeomorph :
    ({x : (Set.univ : Set (Fin 1 → OnePoint ℂ)) | x.1 0 ≠ OnePoint.infty} :
        Set (Set.univ : Set (Fin 1 → OnePoint ℂ))) ≃ₜ (Fin 1 → ℂ) where
  toFun x _ := onePointToComplex (x.1.1 0)
  invFun z := ⟨⟨fun _ ↦ (z 0 : OnePoint ℂ), mem_univ _⟩, OnePoint.coe_ne_infty (z 0)⟩
  left_inv x := Subtype.ext <| Subtype.ext <| funext fun i ↦ by
    rw [Fin.eq_zero i]; cases h : x.1.1 0 with
    | infty => exact absurd h x.2 | coe z => dsimp only; rw [h]; rfl
  right_inv _ := funext fun i ↦ by rw [Fin.eq_zero i]; rfl
  continuous_toFun := continuous_pi fun _ ↦ continuous_iff_continuousAt.mpr fun x ↦
    ContinuousAt.comp (g := onePointToComplex)
      (f := fun y : {x : (Set.univ : Set (Fin 1 → OnePoint ℂ)) | x.1 0 ≠ OnePoint.infty} ↦
        y.1.1 0) (continuousAt_onePointToComplex x.2)
      (((continuous_apply (0 : Fin 1)).comp continuous_subtype_val).comp
        continuous_subtype_val).continuousAt
  continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk
    (continuous_pi fun _ ↦ OnePoint.continuous_coe.comp (continuous_apply 0)) _) _

/-- Standard $2$-cell algebraic affine stratification of $\mathbb{P}^1(\mathbb{C}) =
\mathbb{C} \sqcup \{\infty\}$: stratum `0` is $\{\infty\}$ (dim $0$), stratum `1` is $\mathbb{C}$
(dim $1$). -/
def p1AffineStratification :
    AffineStratification.{0, 0} (Set.univ : Set (Fin 1 → OnePoint ℂ)) 1 where
  Index := Fin 2; finiteIndex := inferInstance
  strata | 0 => {x | x.1 0 = OnePoint.infty} | 1 => {x | x.1 0 ≠ OnePoint.infty}
  stratDim α := α.val; stratDim_le α := Nat.le_of_lt_succ α.isLt
  pairwiseDisjoint α β hne := by
    fin_cases α <;> fin_cases β <;>
      first | exact absurd rfl hne | exact Set.disjoint_left.mpr fun _ h0 h1 ↦ by simp_all
  iUnion_strata := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true]
    exact (em (x.1 0 = OnePoint.infty)).elim (fun h ↦ ⟨0, h⟩) (fun h ↦ ⟨1, h⟩)
  homeomorph_affine α := by
    fin_cases α; exacts [⟨p1StratumZeroHomeomorph⟩, ⟨p1StratumOneHomeomorph⟩]
  frontier α := by
    fin_cases α
    · rw [isClosed_p1StratumZero.closure_eq, sdiff_self]; exact empty_subset _
    · rintro x ⟨_, hx⟩
      exact mem_iUnion₂.mpr ⟨(0 : Fin 2), Nat.zero_lt_one, not_ne_iff.mp hx⟩

/-- Complex dimension of each stratum of `p1AffineStratification`. -/
@[simp, grind =] theorem p1AffineStratification_stratDim (α : Fin 2) :
    p1AffineStratification.stratDim α = α.val := rfl

/-- Stratum counts of `p1AffineStratification`: $b_0 = b_1 = 1$ and $b_k = 0$ for $k > 1$. -/
theorem p1AffineStratification_strataCount (k : ℕ) :
    p1AffineStratification.strataCount k = if k ≤ 1 then 1 else 0 := by
  rcases Nat.lt_or_ge 1 k with hk | hk
  · simp only [not_le.mpr hk, ↓reduceIte]; exact p1AffineStratification.strataCount_eq_zero_of_gt hk
  · simp only [hk, ↓reduceIte]
    change ({α : Fin 2 | α.val = k}).ncard = 1
    rw [show ({α : Fin 2 | α.val = k} : Set (Fin 2)) = {⟨k, Nat.lt_succ_of_le hk⟩} from by
      ext α; simp [Fin.ext_iff], Set.ncard_singleton]

/-- `p1AffineStratification` of $\mathbb{P}^1(\mathbb{C})$ is an algebraic affine stratification
of complex dimension $1$. -/
theorem isAlgebraicAffineStratification_p1 :
    IsAlgebraicAffineStratification (Set.univ : Set (Fin 1 → OnePoint ℂ)) 1
      p1AffineStratification := by
  have hcl_one : closure (p1AffineStratification.strata (1 : Fin 2)) = Set.univ := by
    apply subset_antisymm (subset_univ _); intro x _; rw [mem_closure_iff]; intro U hU hxU
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨_, hzV, ⟨z, rfl⟩⟩ := denseRange_coe_onePointPi.inter_open_nonempty V hV ⟨x.1, hxU⟩
    exact ⟨⟨fun i ↦ (z i : OnePoint ℂ), mem_univ _⟩, hzV, OnePoint.coe_ne_infty (z 0)⟩
  refine ⟨isIrreducibleMultiprojSubvariety_univ, ⟨(1 : Fin 2), rfl, hcl_one⟩, ?_⟩
  rintro ⟨(_ | _ | n), hlt⟩
  · refine ⟨{y : Fin 1 → OnePoint ℂ | y 0 = OnePoint.infty},
      isMultiprojZariskiClosed_coord_eq_infty 0, ?_⟩
    change Subtype.val '' closure {x : (Set.univ : Set (Fin 1 → OnePoint ℂ)) |
      x.1 0 = OnePoint.infty} = _
    rw [isClosed_p1StratumZero.closure_eq, univ_inter]
    ext y; exact ⟨by rintro ⟨⟨y', _⟩, hy', rfl⟩; exact hy', fun hy ↦ ⟨⟨y, mem_univ _⟩, hy, rfl⟩⟩
  · refine ⟨Set.univ, isMultiprojZariskiClosed_univ, ?_⟩
    change Subtype.val '' closure (p1AffineStratification.strata (1 : Fin 2)) = _
    rw [hcl_one, inter_univ]
    ext y; exact ⟨fun _ ↦ mem_univ _, fun _ ↦ ⟨⟨y, mem_univ _⟩, mem_univ _, rfl⟩⟩
  · omega

private noncomputable def p1SqEquiv (s : Finset (Fin 2)) : {i : Fin 2 // i ∈ s} ≃ Fin s.card :=
  (Fintype.equivFin _).trans (finCongr (Fintype.card_coe s))

private noncomputable def p1SqStratumHomeomorph (s : Finset (Fin 2)) :
    ({x : (Set.univ : Set (Fin 2 → OnePoint ℂ)) |
        {i : Fin 2 | x.1 i ≠ OnePoint.infty} = (s : Set (Fin 2))} :
        Set (Set.univ : Set (Fin 2 → OnePoint ℂ))) ≃ₜ (Fin s.card → ℂ) where
  toFun x j := onePointToComplex (x.1.1 ((p1SqEquiv s).symm j).1)
  invFun z :=
    ⟨⟨fun i ↦ if h : i ∈ s then (z (p1SqEquiv s ⟨i, h⟩) : OnePoint ℂ) else OnePoint.infty,
        mem_univ _⟩,
      by ext i; by_cases h : i ∈ s <;> simp [h]⟩
  left_inv x := Subtype.ext <| Subtype.ext <| funext fun i ↦ by
    dsimp only
    split_ifs with hi
    · have hne : x.1.1 i ≠ OnePoint.infty := (Set.ext_iff.mp x.2 i).mpr hi
      have heq : ((p1SqEquiv s).symm (p1SqEquiv s ⟨i, hi⟩)).1 = i :=
        congrArg Subtype.val ((p1SqEquiv s).symm_apply_apply ⟨i, hi⟩)
      rw [heq]
      cases h : x.1.1 i with
      | infty => exact absurd h hne
      | coe w => rfl
    · exact (not_ne_iff.mp fun hne ↦ hi ((Set.ext_iff.mp x.2 i).mp hne)).symm
  right_inv z := funext fun j ↦ by
    dsimp only
    have hj : ((p1SqEquiv s).symm j).1 ∈ s := ((p1SqEquiv s).symm j).2
    simp only [hj, ↓reduceDIte, onePointToComplex_coe]
    exact congrArg z ((p1SqEquiv s).apply_symm_apply j)
  continuous_toFun := continuous_pi fun j ↦ continuous_iff_continuousAt.mpr fun x ↦ by
    have hne : x.1.1 ((p1SqEquiv s).symm j).1 ≠ OnePoint.infty :=
      (Set.ext_iff.mp x.2 ((p1SqEquiv s).symm j).1).mpr ((p1SqEquiv s).symm j).2
    exact ContinuousAt.comp (g := onePointToComplex)
      (f := fun y : {x : (Set.univ : Set (Fin 2 → OnePoint ℂ)) |
        {i : Fin 2 | x.1 i ≠ OnePoint.infty} = (s : Set (Fin 2))} ↦ y.1.1 ((p1SqEquiv s).symm j).1)
      (continuousAt_onePointToComplex hne)
      (((continuous_apply ((p1SqEquiv s).symm j).1).comp continuous_subtype_val).comp
        continuous_subtype_val).continuousAt
  continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i ↦ by
    by_cases h : i ∈ s
    · simp only [h, ↓reduceDIte]
      exact OnePoint.continuous_coe.comp (continuous_apply (p1SqEquiv s ⟨i, h⟩))
    · simp only [h, ↓reduceDIte]; exact continuous_const) _) _

private def p1SqStratification (d : ℕ) (hd : 2 ≤ d) :
    AffineStratification.{0, 0} (Set.univ : Set (Fin 2 → OnePoint ℂ)) d where
  Index := Finset (Fin 2)
  finiteIndex := inferInstance
  strata s := {x | {i : Fin 2 | x.1 i ≠ OnePoint.infty} = (s : Set (Fin 2))}
  stratDim s := s.card
  stratDim_le s := (by simpa using Finset.card_le_univ s : s.card ≤ 2).trans hd
  pairwiseDisjoint s₁ s₂ hne := Set.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne (Finset.coe_injective (h₁.symm.trans h₂))
  iUnion_strata := by
    classical
    ext x; simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨Finset.univ.filter fun i ↦ x.1 i ≠ OnePoint.infty, by ext i; simp⟩
  homeomorph_affine s := ⟨p1SqStratumHomeomorph s⟩
  frontier s := by
    classical
    let Z : Set (Fin 2 → OnePoint ℂ) := {y | ∀ i ∉ (s : Set (Fin 2)), y i = OnePoint.infty}
    have hZ : IsClosed Z := (isMultiprojZariskiClosed_coord_infty_set (s : Set (Fin 2))).isClosed
    have hsub : {x : (Set.univ : Set (Fin 2 → OnePoint ℂ)) |
        {i : Fin 2 | x.1 i ≠ OnePoint.infty} = (s : Set (Fin 2))} ⊆ Subtype.val ⁻¹' Z :=
      fun x hx i hi ↦ not_ne_iff.mp fun hne ↦ hi (hx ▸ hne)
    rintro x ⟨hxcl, hxs⟩
    have hxZ : x.1 ∈ Z := closure_minimal hsub (hZ.preimage continuous_subtype_val) hxcl
    let t : Finset (Fin 2) := Finset.univ.filter fun i ↦ x.1 i ≠ OnePoint.infty
    have hxt : {i : Fin 2 | x.1 i ≠ OnePoint.infty} = (t : Set (Fin 2)) := by ext i; simp [t]
    have hts : t ⊆ s := fun i hi ↦ by
      by_contra his; exact (Finset.mem_filter.mp hi).2 (hxZ i his)
    have hne : t ≠ s := fun h ↦ hxs (by simpa [h] using hxt)
    exact mem_iUnion₂.mpr ⟨t, Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hts, hne⟩),
      hxt⟩

/-- Positive nontrivial witness for `IsAlgebraicAffineStratification` on
$(\mathbb{P}^1(\mathbb{C}))^2$ ($E = \mathrm{Fin}\, 2$, $d = 2$, $4$ strata). -/
theorem exists_nontrivial_isAlgebraicAffineStratification :
    ∃ (E : Type) (_ : Fintype E) (_ : Nontrivial E) (X : Set (E → OnePoint ℂ))
      (_ : Nontrivial X) (d : ℕ) (S : AffineStratification.{0, 0} X d) (_ : Nontrivial S.Index),
      IsAlgebraicAffineStratification X d S := by
  have hcl : ∀ s : Finset (Fin 2), closure ((p1SqStratification 2 le_rfl).strata s) =
      Subtype.val ⁻¹' {y : Fin 2 → OnePoint ℂ | ∀ i ∉ (s : Set (Fin 2)), y i = OnePoint.infty} := by
    intro s
    have hZ : IsClosed {y : Fin 2 → OnePoint ℂ | ∀ i ∉ (s : Set (Fin 2)), y i = OnePoint.infty} :=
      (isMultiprojZariskiClosed_coord_infty_set (s : Set (Fin 2))).isClosed
    refine subset_antisymm (closure_minimal
        (fun x hx i hi ↦ not_ne_iff.mp fun hne ↦ hi (hx ▸ hne))
        (hZ.preimage continuous_subtype_val)) fun x hx ↦ ?_
    let f : ({i : Fin 2 // i ∈ s} → OnePoint ℂ) → (Set.univ : Set (Fin 2 → OnePoint ℂ)) :=
      fun w ↦ ⟨fun i ↦ if h : i ∈ s then w ⟨i, h⟩ else OnePoint.infty, mem_univ _⟩
    have hf_cont : Continuous f := Continuous.subtype_mk (continuous_pi fun i ↦ by
      by_cases h : i ∈ s
      · simp only [h, ↓reduceDIte]; exact continuous_apply (⟨i, h⟩ : {i : Fin 2 // i ∈ s})
      · simp only [h, ↓reduceDIte]; exact continuous_const) _
    have hfx : f (fun j ↦ x.1 j.1) = x := Subtype.ext <| funext fun i ↦ by
      dsimp only [f]; split_ifs with hi
      · rfl
      · exact (hx i hi).symm
    have himg : f '' Set.range (fun v : {i : Fin 2 // i ∈ s} → ℂ ↦ fun j ↦ (v j : OnePoint ℂ)) ⊆
        (p1SqStratification 2 le_rfl).strata s := by
      rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      ext i; by_cases hi : i ∈ s <;> simp [f, hi]
    rw [← hfx]
    exact closure_mono himg (image_closure_subset_closure_image hf_cont
      ⟨fun j ↦ x.1 j.1, denseRange_coe_onePointPi.closure_eq.symm ▸ mem_univ _, rfl⟩)
  refine ⟨Fin 2, inferInstance, inferInstance, Set.univ,
    ⟨⟨fun _ ↦ ((0 : ℂ) : OnePoint ℂ), mem_univ _⟩, ⟨fun _ ↦ OnePoint.infty, mem_univ _⟩,
      fun h ↦ OnePoint.coe_ne_infty 0 (congr_fun (congrArg Subtype.val h) 0)⟩,
    2, p1SqStratification 2 le_rfl,
    (⟨∅, Finset.univ, by decide⟩ : Nontrivial (Finset (Fin 2))),
    isIrreducibleMultiprojSubvariety_univ,
    ⟨(Finset.univ : Finset (Fin 2)), by simp [p1SqStratification],
      by rw [hcl Finset.univ]; ext x; simp⟩,
    fun (s : Finset (Fin 2)) ↦ ⟨{y | ∀ i ∉ (s : Set (Fin 2)), y i = OnePoint.infty},
      isMultiprojZariskiClosed_coord_infty_set (s : Set (Fin 2)), ?_⟩⟩
  rw [hcl s, univ_inter]
  ext y; exact ⟨by rintro ⟨⟨y', _⟩, hy', rfl⟩; exact hy', fun hy ↦ ⟨⟨y, mem_univ _⟩, hy, rfl⟩⟩

/-- Negative nontrivial witness for `IsAlgebraicAffineStratification` on
$(\mathbb{P}^1(\mathbb{C}))^2$ ($E = \mathrm{Fin}\, 2$): re-indexing the $4$-cell stratification to
formal dimension $d = 3$ leaves no $3$-dimensional stratum. -/
theorem exists_nontrivial_not_isAlgebraicAffineStratification :
    ∃ (E : Type) (_ : Fintype E) (_ : Nontrivial E) (X : Set (E → OnePoint ℂ))
      (_ : Nontrivial X) (d : ℕ) (S : AffineStratification.{0, 0} X d) (_ : Nontrivial S.Index),
      ¬ IsAlgebraicAffineStratification X d S := by
  refine ⟨Fin 2, inferInstance, inferInstance, Set.univ,
    ⟨⟨fun _ ↦ ((0 : ℂ) : OnePoint ℂ), mem_univ _⟩, ⟨fun _ ↦ OnePoint.infty, mem_univ _⟩,
      fun h ↦ OnePoint.coe_ne_infty 0 (congr_fun (congrArg Subtype.val h) 0)⟩,
    3, p1SqStratification 3 (by decide),
    (⟨∅, Finset.univ, by decide⟩ : Nontrivial (Finset (Fin 2))), fun halg ↦ ?_⟩
  obtain ⟨(s : Finset (Fin 2)), hs, _⟩ := halg.exists_dense_top_stratum
  have hle : s.card ≤ 2 := by simpa using Finset.card_le_univ s
  change s.card = 3 at hs
  omega

end AffineStratifications
