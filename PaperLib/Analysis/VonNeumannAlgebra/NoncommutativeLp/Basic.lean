module

public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Analysis.VonNeumannAlgebra.TracialMonotonicity
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import TauCeti.Analysis.CStarAlgebra.State.Space
public import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog
public import TauCeti.Analysis.StarAlgebra.GNS.Basic

/-!
# Noncommutative $L_p$ Gauges, Hölder–Minkowski Inequalities, and Ideal Bounds

Theory of noncommutative $L_r(\mathcal{M}, \tau)$ functionals associated with a finite positive
trace $\tau : \mathcal{M} \to \mathbb{C}$ on a concrete von Neumann algebra $\mathcal{M} \subseteq
\mathcal{B}(H)$: raw $L_r$-functionals for all $r > 0$, faithfulness, $*$-invariance, noncommutative
Hölder and Minkowski inequalities via Hadamard's three-lines principle, positive-cone monotonicity,
two-sided $\mathcal{M}$-ideal inequalities, exponent inclusions, the noncommutative $L_r$-seminorm
for $1 \le r < \infty$, and concrete matrix witnesses on $\mathcal{B}(\mathbb{C}^2)$.

## Main declarations

* `VonNeumannAlgebra.IsTracialMap`, `VonNeumannAlgebra.ncLpRaw`: finite positive traces and raw
  noncommutative $L_r$-functionals $\|x\|_{L_r(\tau)} = (\mathrm{Re}\,\tau(|x|^r))^{1/r}$.
* `VonNeumannAlgebra.ncLpRaw_smul`, `VonNeumannAlgebra.ncLpRaw_star`,
  `VonNeumannAlgebra.ncLpRaw_eq_zero_iff`, `VonNeumannAlgebra.ncLpRaw_le_rpow_trace_one_mul_norm`:
  scalar homogeneity, $*$-invariance, faithfulness, and operator-norm domination.
* `VonNeumannAlgebra.norm_trace_mul_le_norm_mul_ncLpRaw_one`,
  `VonNeumannAlgebra.norm_trace_mul_le_ncLpRaw`, `VonNeumannAlgebra.ncLpRaw_mono_of_nonneg`,
  `VonNeumannAlgebra.ncLpRaw_add_le`, `VonNeumannAlgebra.ncLpRaw_mul_le_left`,
  `VonNeumannAlgebra.ncLpRaw_mul_le_right`, `VonNeumannAlgebra.ncLpRaw_mul_mul_le`,
  `VonNeumannAlgebra.ncLpRaw_le_of_le_exponent`: noncommutative Hölder and Minkowski inequalities,
  positive-cone monotonicity, two-sided $\mathcal{M}$-ideal bounds, and exponent inclusions.
* `VonNeumannAlgebra.ncLpSeminorm`, `VonNeumannAlgebra.continuous_ncLpSeminorm`,
  `VonNeumannAlgebra.exists_ncLpRaw_fin_two`: continuous noncommutative $L_r$-seminorm ($1 \le r$)
  and explicit non-degenerate witness on $\mathcal{B}(\mathbb{C}^2)$.
-/

public section

noncomputable section

open Complex Filter Set Topology TauCeti
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace MatrixOrder NNReal Polynomial

namespace VonNeumannAlgebra

/-! ### Section 1: Finite positive traces and raw noncommutative $L_r$-functionals -/

section RawFunctional

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

instance instStarOrderedRingElem (M : VonNeumannAlgebra H) : StarOrderedRing M := by
  convert (inferInstance :
    @StarOrderedRing M (CStarAlgebra.toNonUnitalCStarAlgebra M).toNonUnitalSemiring _ _)

private lemma le_norm_smul_one {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {a : A} (ha : 0 ≤ a) : a ≤ ‖a‖ • (1 : A) := by
  simpa only [Algebra.algebraMap_eq_smul_one] using ha.isSelfAdjoint.le_algebraMap_norm_self

private lemma mul_star_self_nonneg {A : Type*} [Ring A] [PartialOrder A] [StarRing A]
    [StarOrderedRing A] (x : A) : 0 ≤ x * star x := by
  simpa only [mul_one] using star_right_conjugate_nonneg (zero_le_one : (0 : A) ≤ 1) x

private lemma le_norm_of_mem_spectrum {A : Type*} [CStarAlgebra A] {a : A} {t : ℝ}
    (ht : t ∈ spectrum ℝ a) : t ≤ ‖a‖ := by
  obtain _ | _ := subsingleton_or_nontrivial A
  · exact False.elim (spectrum.mem_iff.mp ht
      ⟨⟨1, 1, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩)
  · exact le_of_abs_le (by simpa [Real.norm_eq_abs] using spectrum.norm_le_norm_of_mem ht)

/-- A positive $\mathbb{C}$-linear functional $\tau : A \to \mathbb{C}$ is a **finite positive
trace** if $\tau(x y) = \tau(y x)$ for all $x, y \in A$. -/
def IsTracialMap {A : Type*} [Semiring A] [PartialOrder A] [Module ℂ A]
    (τ : A →ₚ[ℂ] ℂ) : Prop :=
  ∀ x y : A, τ (x * y) = τ (y * x)

/-- Definitional unfolding of `IsTracialMap`. -/
theorem isTracialMap_def {A : Type*} [Semiring A] [PartialOrder A] [Module ℂ A]
    (τ : A →ₚ[ℂ] ℂ) :
    IsTracialMap τ ↔ ∀ x y : A, τ (x * y) = τ (y * x) := by
  rw [IsTracialMap]

@[grind =]
theorem isTracialMap_iff {A : Type*} [Semiring A] [PartialOrder A] [Module ℂ A]
    {τ : A →ₚ[ℂ] ℂ} :
    IsTracialMap τ ↔ ∀ x y : A, τ (x * y) = τ (y * x) :=
  isTracialMap_def τ

/-- Every tracial state is a finite positive trace. -/
theorem _root_.PositiveLinearMap.IsTracialState.isTracialMap {A : Type*} [Semiring A]
    [PartialOrder A] [Module ℂ A] {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) :
    IsTracialMap τ :=
  hτ.2

theorem IsTracialMap.map_mul_comm {A : Type*} [Semiring A] [PartialOrder A] [Module ℂ A]
    {τ : A →ₚ[ℂ] ℂ} (hτ : IsTracialMap τ) (x y : A) :
    τ (x * y) = τ (y * x) :=
  hτ x y

/-- The continuous linear map underlying any positive linear functional on a $C^*$-algebra. -/
def positiveTraceCLM {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) : A →L[ℂ] ℂ :=
  (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)

@[simp, grind =]
theorem positiveTraceCLM_apply {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (x : A) :
    positiveTraceCLM τ x = τ x := by
  rw [positiveTraceCLM]; rfl

theorem continuous_positiveLinearMap {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (τ : A →ₚ[ℂ] ℂ) : Continuous τ :=
  (positiveTraceCLM τ).continuous.congr fun x ↦ positiveTraceCLM_apply τ x

/-- Raw **noncommutative $L_r$-functional** $\|x\|_{L_r(\tau)} := (\mathrm{Re}\,\tau(|x|^r))^{1/r}$
for $r > 0$ (`0` when $r \le 0$). -/
def ncLpRaw {M : VonNeumannAlgebra H} (τ : M →ₚ[ℂ] ℂ) (r : ℝ) (x : M) : ℝ :=
  if 0 < r then (τ ((CFC.abs x) ^ r)).re ^ (1 / r) else 0

/-- Definitional unfolding of `ncLpRaw`. -/
theorem ncLpRaw_def {M : VonNeumannAlgebra H} (τ : M →ₚ[ℂ] ℂ) (r : ℝ) (x : M) :
    ncLpRaw τ r x = if 0 < r then (τ ((CFC.abs x) ^ r)).re ^ (1 / r) else 0 := by
  rw [ncLpRaw]

theorem ncLpRaw_of_pos {M : VonNeumannAlgebra H} (τ : M →ₚ[ℂ] ℂ) {r : ℝ} (hr : 0 < r) (x : M) :
    ncLpRaw τ r x = (τ ((CFC.abs x) ^ r)).re ^ (1 / r) := by
  rw [ncLpRaw_def, ite_eq_left_iff.mpr fun h ↦ absurd hr h]

@[simp]
theorem ncLpRaw_of_nonpos {M : VonNeumannAlgebra H} (τ : M →ₚ[ℂ] ℂ) {r : ℝ} (hr : r ≤ 0) (x : M) :
    ncLpRaw τ r x = 0 := by
  rw [ncLpRaw_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hr)]

/-- For any `a ≥ 0` in `M` and `r : ℝ`, `a ^ r ≥ 0`, so `τ (a ^ r) ≥ 0` in `ℂ`. -/
theorem trace_rpow_nonneg {M : VonNeumannAlgebra H} (τ : M →ₚ[ℂ] ℂ) {a : M} (_ha : 0 ≤ a)
    (r : ℝ) : 0 ≤ τ (a ^ r) :=
  τ.map_nonneg (CFC.rpow_nonneg (a := a) (y := r))

theorem re_trace_rpow_nonneg {M : VonNeumannAlgebra H} (τ : M →ₚ[ℂ] ℂ) {a : M} (ha : 0 ≤ a)
    (r : ℝ) : 0 ≤ (τ (a ^ r)).re :=
  (Complex.le_def.mp (trace_rpow_nonneg τ ha r)).1

theorem im_trace_rpow_eq_zero {M : VonNeumannAlgebra H} (τ : M →ₚ[ℂ] ℂ) {a : M} (ha : 0 ≤ a)
    (r : ℝ) : (τ (a ^ r)).im = 0 :=
  ((Complex.le_def.mp (trace_rpow_nonneg τ ha r)).2).symm

theorem trace_abs_rpow_nonneg {M : VonNeumannAlgebra H} (τ : M →ₚ[ℂ] ℂ) (x : M) (r : ℝ) :
    0 ≤ τ ((CFC.abs x) ^ r) :=
  trace_rpow_nonneg τ (CFC.abs_nonneg x) r

theorem ncLpRaw_nonneg {M : VonNeumannAlgebra H} (τ : M →ₚ[ℂ] ℂ) (r : ℝ) (x : M) :
    0 ≤ ncLpRaw τ r x := by
  by_cases hr : 0 < r
  · rw [ncLpRaw_of_pos τ hr]
    exact Real.rpow_nonneg (re_trace_rpow_nonneg τ (CFC.abs_nonneg x) r) _
  · simp [not_lt.mp hr]

theorem ncLpRaw_rpow_eq_re_trace {M : VonNeumannAlgebra H} (τ : M →ₚ[ℂ] ℂ) {r : ℝ} (hr : 0 < r)
    (x : M) :
    (ncLpRaw τ r x) ^ r = (τ ((CFC.abs x) ^ r)).re := by
  rw [ncLpRaw_of_pos τ hr, ← Real.rpow_mul (re_trace_rpow_nonneg τ (CFC.abs_nonneg x) r),
    one_div_mul_cancel hr.ne', Real.rpow_one]

@[simp]
theorem ncLpRaw_abs {M : VonNeumannAlgebra H} (τ : M →ₚ[ℂ] ℂ) (r : ℝ) (x : M) :
    ncLpRaw τ r (CFC.abs x) = ncLpRaw τ r x := by
  by_cases hr : 0 < r
  · rw [ncLpRaw_of_pos τ hr, ncLpRaw_of_pos τ hr, CFC.abs_of_nonneg _ (CFC.abs_nonneg x)]
  · simp [not_lt.mp hr]

@[simp]
theorem ncLpRaw_one_eq {M : VonNeumannAlgebra H} (τ : M →ₚ[ℂ] ℂ) (x : M) :
    ncLpRaw τ 1 x = (τ (CFC.abs x)).re := by
  rw [ncLpRaw_of_pos τ zero_lt_one, div_one, Real.rpow_one,
    CFC.rpow_one (CFC.abs x)]

@[simp]
theorem ncLpRaw_zero {M : VonNeumannAlgebra H} (τ : M →ₚ[ℂ] ℂ) (r : ℝ) :
    ncLpRaw τ r (0 : M) = 0 := by
  by_cases hr : 0 < r
  · rw [ncLpRaw_of_pos τ hr, CFC.abs_zero, ← CFC.rpow_eq_pow, CFC.zero_rpow hr.ne', map_zero,
      zero_re, Real.zero_rpow (one_div_ne_zero hr.ne')]
  · simp [not_lt.mp hr]

theorem rpow_add_of_pos {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {a : A} (ha : 0 ≤ a) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    a ^ (s + t) = a ^ s * a ^ t := by
  rw [CFC.rpow_eq_cfc_real ha, CFC.rpow_eq_cfc_real ha, CFC.rpow_eq_cfc_real ha,
    ← cfc_mul (fun u : ℝ ↦ u ^ s) (fun u : ℝ ↦ u ^ t) a
      (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hs.le)
      (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr ht.le)]
  refine cfc_congr fun u hu ↦ ?_
  exact Real.rpow_add' (spectrum_nonneg_of_nonneg ha hu) (by positivity)

private lemma rpow_smul_of_nonneg {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {c : ℝ} (hc : 0 ≤ c) {a : A} (ha : 0 ≤ a) {r : ℝ} (hr : 0 < r) :
    (c • a) ^ r = (c ^ r) • (a ^ r) := by
  rw [CFC.rpow_eq_cfc_real (smul_nonneg hc ha), CFC.rpow_eq_cfc_real ha,
    ← cfc_const_mul (c ^ r) (fun t : ℝ ↦ t ^ r) a
      (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hr.le)]
  have hsmul : c • a = cfc (fun t : ℝ ↦ c * t) a := by
    rw [cfc_const_mul c (fun t : ℝ ↦ t) a continuousOn_id, cfc_id' ℝ a ha.isSelfAdjoint]
  have hcomp := cfc_comp (g := fun t : ℝ ↦ t ^ r) (f := fun t : ℝ ↦ c * t) a
    (hg := ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hr.le)
    (hf := (continuous_const.mul continuous_id).continuousOn) ha.isSelfAdjoint
  rw [hsmul, ← hcomp]
  exact cfc_congr fun t ht ↦ Real.mul_rpow hc (spectrum_nonneg_of_nonneg ha ht)

/-- Complex scalar homogeneity of `ncLpRaw`. -/
theorem ncLpRaw_smul {M : VonNeumannAlgebra H} (τ : M →ₚ[ℂ] ℂ) (r : ℝ) (c : ℂ) (x : M) :
    ncLpRaw τ r (c • x) = ‖c‖ * ncLpRaw τ r x := by
  by_cases hr : 0 < r; swap
  · simp [not_lt.mp hr]
  rw [ncLpRaw_of_pos τ hr, ncLpRaw_of_pos τ hr, CFC.abs_smul,
    rpow_smul_of_nonneg (norm_nonneg c) (CFC.abs_nonneg x) hr,
    show ((‖c‖ ^ r : ℝ) • (CFC.abs x) ^ r : M) = (((‖c‖ ^ r : ℝ) : ℂ) • (CFC.abs x) ^ r) by
      rw [Complex.coe_smul],
    map_smul, smul_eq_mul, re_ofReal_mul,
    Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) r)
      (re_trace_rpow_nonneg τ (CFC.abs_nonneg x) r),
    ← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel hr.ne', Real.rpow_one]

@[simp]
theorem ncLpRaw_neg {M : VonNeumannAlgebra H} (τ : M →ₚ[ℂ] ℂ) (r : ℝ) (x : M) :
    ncLpRaw τ r (-x) = ncLpRaw τ r x := by
  simpa using ncLpRaw_smul τ r (-1 : ℂ) x

/-- Value of `ncLpRaw τ r 1` for `r > 0`. -/
theorem ncLpRaw_unit {M : VonNeumannAlgebra H} (τ : M →ₚ[ℂ] ℂ) {r : ℝ} (hr : 0 < r) :
    ncLpRaw τ r (1 : M) = (τ 1).re ^ (1 / r) := by
  rw [ncLpRaw_of_pos τ hr, CFC.abs_one, CFC.one_rpow]

/-- Operator-norm upper bound `ncLpRaw τ r x ≤ (τ 1).re ^ (1 / r) * ‖x‖` for `r > 0`. -/
theorem ncLpRaw_le_rpow_trace_one_mul_norm {M : VonNeumannAlgebra H} (τ : M →ₚ[ℂ] ℂ) {r : ℝ}
    (hr : 0 < r) (x : M) :
    ncLpRaw τ r x ≤ (τ 1).re ^ (1 / r) * ‖x‖ := by
  have ha : 0 ≤ CFC.abs x := CFC.abs_nonneg x
  have hnorm_abs : ‖CFC.abs x‖ = ‖x‖ := by
    have hsq : ‖CFC.abs x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [sq, ← CStarRing.norm_star_mul_self, ha.isSelfAdjoint.star_eq,
        CFC.abs_mul_abs, CStarRing.norm_star_mul_self, sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hrpow_le : (CFC.abs x) ^ r ≤ (‖x‖ ^ r) • (1 : M) := by
    rw [CFC.rpow_eq_cfc_real ha,
      show ((‖x‖ ^ r) • (1 : M)) = cfc (fun _ : ℝ ↦ ‖x‖ ^ r) (CFC.abs x) by
        rw [cfc_const (‖x‖ ^ r) (CFC.abs x) ha.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]]
    refine (cfc_le_iff (fun t : ℝ ↦ t ^ r) (fun _ : ℝ ↦ ‖x‖ ^ r) (CFC.abs x)
      (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hr.le)
      continuousOn_const ha.isSelfAdjoint).mpr fun t ht ↦ ?_
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg ha ht
    have ht_le : t ≤ ‖x‖ := hnorm_abs ▸ le_norm_of_mem_spectrum ht
    exact Real.rpow_le_rpow ht0 ht_le hr.le
  have htr_le : (τ ((CFC.abs x) ^ r)).re ≤ ‖x‖ ^ r * (τ 1).re := by
    have hm := (Complex.le_def.mp (OrderHomClass.mono τ hrpow_le)).1
    rwa [show ((‖x‖ ^ r : ℝ) • (1 : M)) = (((‖x‖ ^ r : ℝ) : ℂ) • (1 : M)) by
      rw [Complex.coe_smul], map_smul, smul_eq_mul, re_ofReal_mul] at hm
  have htr1_nn : 0 ≤ (τ 1).re := (Complex.le_def.mp (τ.map_nonneg zero_le_one)).1
  rw [ncLpRaw_of_pos τ hr]
  calc (τ ((CFC.abs x) ^ r)).re ^ (1 / r)
      ≤ (‖x‖ ^ r * (τ 1).re) ^ (1 / r) :=
        Real.rpow_le_rpow (re_trace_rpow_nonneg τ ha r) htr_le (one_div_nonneg.mpr hr.le)
    _ = ‖x‖ * (τ 1).re ^ (1 / r) := by
        rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg x) r) htr1_nn,
          ← Real.rpow_mul (norm_nonneg x), mul_one_div_cancel hr.ne', Real.rpow_one]
    _ = (τ 1).re ^ (1 / r) * ‖x‖ := mul_comm _ _

/-- Under a faithful positive functional `τ`, `ncLpRaw τ r x = 0 ↔ x = 0` for every `r > 0`. -/
theorem ncLpRaw_eq_zero_iff {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsFaithful)
    {r : ℝ} (hr : 0 < r) (x : M) :
    ncLpRaw τ r x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [hx, ncLpRaw_zero]⟩
  have hpow := ncLpRaw_rpow_eq_re_trace τ hr x
  rw [hx, Real.zero_rpow hr.ne'] at hpow
  have htr_rpow : τ ((CFC.abs x) ^ r) = 0 :=
    Complex.ext hpow.symm (im_trace_rpow_eq_zero τ (CFC.abs_nonneg x) r)
  have ha : 0 ≤ CFC.abs x := CFC.abs_nonneg x
  have htr1_nn : 0 ≤ (τ 1).re := (Complex.le_def.mp (τ.map_nonneg zero_le_one)).1
  have hre_sq : (τ (star x * x)).re ≤ 0 := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    rw [zero_add]
    set ε : ℝ := Real.sqrt (δ / ((τ 1).re + 1))
    have hε : 0 < ε := Real.sqrt_pos.mpr (div_pos hδ (by positivity))
    set R : ℝ := max ‖CFC.abs x‖ 1
    have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    set C : ℝ := max (R ^ (2 - r)) (ε ^ (2 - r))
    have hC : 0 ≤ C := le_trans (Real.rpow_nonneg hR.le _) (le_max_left _ _)
    have hdom : star x * x ≤ (ε ^ 2) • (1 : M) + C • ((CFC.abs x) ^ r) := by
      rw [← CFC.abs_sq x, ← cfc_pow_id (R := ℝ) (CFC.abs x) 2 ha.isSelfAdjoint,
        CFC.rpow_eq_cfc_real ha,
        ← cfc_const_mul C (fun t : ℝ ↦ t ^ r) (CFC.abs x)
          (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hr.le),
        show ((ε ^ 2) • (1 : M)) = cfc (fun _ : ℝ ↦ ε ^ 2) (CFC.abs x) by
          rw [cfc_const (ε ^ 2) (CFC.abs x) ha.isSelfAdjoint, Algebra.algebraMap_eq_smul_one],
        ← cfc_add (f := fun _ : ℝ ↦ ε ^ 2) (g := fun t : ℝ ↦ C * t ^ r) (a := CFC.abs x)
          continuousOn_const
          (continuousOn_const.mul
            (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hr.le))]
      refine (cfc_le_iff (fun t : ℝ ↦ t ^ 2) (fun t : ℝ ↦ ε ^ 2 + C * t ^ r) (CFC.abs x)
        (continuous_pow 2).continuousOn
        (continuousOn_const.add (continuousOn_const.mul
          (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hr.le)))
        ha.isSelfAdjoint).mpr fun t ht ↦ ?_
      have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg ha ht
      have htR : t ≤ R := (le_norm_of_mem_spectrum ht).trans (le_max_left _ _)
      rcases le_or_gt t ε with htε | hεt
      · have h1 : t ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ ht0 htε 2
        have h2 : 0 ≤ C * t ^ r := mul_nonneg hC (Real.rpow_nonneg ht0 r)
        linarith
      · have ht_pos : 0 < t := hε.trans hεt
        have hcoeff : t ^ (2 - r) ≤ C := by
          rcases le_or_gt r 2 with hr2 | h2r
          · exact (Real.rpow_le_rpow ht0 htR (sub_nonneg.mpr hr2)).trans (le_max_left _ _)
          · exact (Real.rpow_le_rpow_of_nonpos hε hεt.le (sub_nonpos.mpr h2r.le)).trans
              (le_max_right _ _)
        have hprod : t ^ 2 ≤ C * t ^ r := by
          calc t ^ 2 = t ^ (2 - r) * t ^ r := by
                rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht_pos, sub_add_cancel]; norm_num
            _ ≤ C * t ^ r := mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg ht0 r)
        linarith [sq_nonneg ε]
    have hm := (Complex.le_def.mp (OrderHomClass.mono τ hdom)).1
    rw [map_add, show ((ε ^ 2 : ℝ) • (1 : M)) = (((ε ^ 2 : ℝ) : ℂ) • (1 : M)) by
        rw [Complex.coe_smul],
      show (C • ((CFC.abs x) ^ r)) = ((C : ℂ) • ((CFC.abs x) ^ r)) by rw [Complex.coe_smul],
      map_smul, map_smul, htr_rpow, smul_zero, add_zero, smul_eq_mul, re_ofReal_mul] at hm
    have hε_sq : ε ^ 2 = δ / ((τ 1).re + 1) :=
      Real.sq_sqrt (div_nonneg hδ.le (by positivity))
    rw [hε_sq] at hm
    calc (τ (star x * x)).re
        ≤ (δ / ((τ 1).re + 1)) * (τ 1).re := hm
      _ ≤ (δ / ((τ 1).re + 1)) * ((τ 1).re + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hδ.le (by positivity))
      _ = δ := div_mul_cancel₀ δ (by positivity)
  have hnn : 0 ≤ τ (star x * x) := τ.map_nonneg (star_mul_self_nonneg x)
  have hzero : τ (star x * x) = 0 :=
    Complex.ext (le_antisymm hre_sq (Complex.le_def.mp hnn).1) ((Complex.le_def.mp hnn).2).symm
  exact hτ x hzero

/-! ### Section 2: Tracial $*$-invariance via Weierstrass polynomial approximation -/

private lemma trace_pow_mul_star_eq {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : IsTracialMap τ) (x : M) (k : ℕ) :
    τ ((x * star x) ^ (k + 1)) = τ ((star x * x) ^ (k + 1)) := by
  have hshift : ∀ m : ℕ, x * (star x * x) ^ m * star x = (x * star x) ^ (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc x * (star x * x) ^ (m + 1) * star x
          = (x * (star x * x) ^ m * star x) * (x * star x) := by
            rw [pow_succ]; noncomm_ring
        _ = (x * star x) ^ (m + 2) := by rw [ih, ← pow_succ]
  rw [← hshift k, mul_assoc x ((star x * x) ^ k) (star x), hτ.map_mul_comm,
    mul_assoc ((star x * x) ^ k) (star x) x, ← pow_succ]

private lemma trace_cfc_mul_star_eq {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : IsTracialMap τ) (x : M) {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hf_cont : ContinuousOn f (Icc 0 (max ‖x‖ 1 ^ 2))) :
    τ (cfc f (x * star x)) = τ (cfc f (star x * x)) := by
  set a : M := x * star x
  set b : M := star x * x
  have ha : 0 ≤ a := mul_star_self_nonneg x
  have hb : 0 ≤ b := star_mul_self_nonneg x
  set R : ℝ := max ‖x‖ 1 ^ 2
  have hR_nn : 0 ≤ R := sq_nonneg _
  have hspec_sub {c : M} (hc : 0 ≤ c) (hcn : ‖c‖ ≤ R) : spectrum ℝ c ⊆ Icc 0 R := fun t ht ↦
    ⟨spectrum_nonneg_of_nonneg hc ht, (le_norm_of_mem_spectrum ht).trans hcn⟩
  have han : ‖a‖ ≤ R := by
    rw [CStarRing.norm_self_mul_star, ← sq]
    exact pow_le_pow_left₀ (norm_nonneg x) (le_max_left _ _) 2
  have hbn : ‖b‖ ≤ R := by
    rw [CStarRing.norm_star_mul_self, ← sq]
    exact pow_le_pow_left₀ (norm_nonneg x) (le_max_left _ _) 2
  have hspec_a := hspec_sub ha han
  have hspec_b := hspec_sub hb hbn
  refine dist_le_zero.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  rw [zero_add]
  set Cτ : ℝ := ‖positiveTraceCLM τ‖ + 1
  have hCτ : 0 < Cτ := by positivity
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 R f hf_cont (ε / (4 * Cτ))
    (div_pos hε (by positivity))
  set Q : ℝ[X] := P - Polynomial.C (P.eval 0)
  have hQ0 : Q.eval 0 = 0 := by simp [Q]
  have hP0_lt : |P.eval 0| < ε / (4 * Cτ) := by
    simpa [hf0] using hP 0 ⟨le_rfl, hR_nn⟩
  have hQ_near : ∀ t ∈ Icc 0 R, |Q.eval t - f t| ≤ ε / (2 * Cτ) := fun t ht ↦ by
    have h1 := (hP t ht).le
    have h2 : Q.eval t - f t = (P.eval t - f t) - P.eval 0 := by simp [Q]; ring
    rw [h2]
    calc |(P.eval t - f t) - P.eval 0|
        ≤ |P.eval t - f t| + |P.eval 0| := abs_sub _ _
      _ ≤ ε / (4 * Cτ) + ε / (4 * Cτ) := add_le_add h1 hP0_lt.le
      _ = ε / (2 * Cτ) := by simp only [div_eq_mul_inv, mul_inv]; ring
  have htr_poly : τ (cfc (fun t : ℝ ↦ Q.eval t) a) = τ (cfc (fun t : ℝ ↦ Q.eval t) b) := by
    have hcfc_eq (c : M) (hc : IsSelfAdjoint c) :
        cfc (fun t : ℝ ↦ Q.eval t) c =
          ∑ k ∈ Q.support, (Q.coeff k : ℂ) • c ^ k := by
      have hpoly_sum : (fun t : ℝ ↦ Q.eval t) =
          fun t : ℝ ↦ ∑ k ∈ Q.support, Q.coeff k * t ^ k := by
        ext t; exact Q.eval_eq_sum
      rw [hpoly_sum]
      classical
      have hsum_cfc : ∀ s : Finset ℕ,
          Continuous (fun t : ℝ ↦ ∑ k ∈ s, Q.coeff k * t ^ k) ∧
            cfc (fun t : ℝ ↦ ∑ k ∈ s, Q.coeff k * t ^ k) c =
              ∑ k ∈ s, (Q.coeff k : ℂ) • c ^ k := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [continuous_const]
        | @insert k s hks ih =>
          simp_rw [Finset.sum_insert hks]
          refine ⟨(continuous_const.mul (continuous_pow k)).add ih.1, ?_⟩
          rw [cfc_add (f := fun t : ℝ ↦ Q.coeff k * t ^ k)
              (g := fun t : ℝ ↦ ∑ j ∈ s, Q.coeff j * t ^ j) (a := c)
              (hf := (continuous_const.mul (continuous_pow k)).continuousOn)
              (hg := ih.1.continuousOn),
            cfc_const_mul (Q.coeff k) (fun t : ℝ ↦ t ^ k) c (continuous_pow k).continuousOn,
            cfc_pow_id (R := ℝ) c k hc, ih.2, Complex.coe_smul]
      exact (hsum_cfc Q.support).2
    rw [hcfc_eq a ha.isSelfAdjoint, hcfc_eq b hb.isSelfAdjoint, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases k with _ | k
    · exfalso
      have hc0 : Q.coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero, hQ0]
      exact (Polynomial.mem_support_iff.mp hk) hc0
    · rw [map_smul, map_smul, trace_pow_mul_star_eq hτ x k]
  have hnorm_diff {c : M} (_hc : 0 ≤ c) (hspec : spectrum ℝ c ⊆ Icc 0 R) :
      ‖cfc (fun t : ℝ ↦ Q.eval t) c - cfc f c‖ ≤ ε / (2 * Cτ) := by
    rw [← cfc_sub (hf := Q.continuous.continuousOn) (hg := hf_cont.mono hspec)]
    exact norm_cfc_le (by positivity) fun t ht ↦ by
      simpa [Real.norm_eq_abs] using hQ_near t (hspec ht)
  have hτ_le (z : M) : ‖τ z‖ ≤ Cτ * ‖z‖ := by
    calc ‖τ z‖ = ‖positiveTraceCLM τ z‖ := by rw [positiveTraceCLM_apply]
      _ ≤ ‖positiveTraceCLM τ‖ * ‖z‖ := (positiveTraceCLM τ).le_opNorm z
      _ ≤ Cτ * ‖z‖ := mul_le_mul_of_nonneg_right (by dsimp [Cτ]; linarith) (norm_nonneg z)
  rw [dist_eq_norm]
  calc ‖τ (cfc f a) - τ (cfc f b)‖
      = ‖(τ (cfc f a) - τ (cfc (fun t : ℝ ↦ Q.eval t) a)) +
          (τ (cfc (fun t : ℝ ↦ Q.eval t) b) - τ (cfc f b))‖ := by rw [htr_poly]; ring_nf
    _ ≤ ‖τ (cfc f a - cfc (fun t : ℝ ↦ Q.eval t) a)‖ +
          ‖τ (cfc (fun t : ℝ ↦ Q.eval t) b - cfc f b)‖ := by
        rw [map_sub, map_sub]; exact norm_add_le _ _
    _ ≤ Cτ * ‖cfc (fun t : ℝ ↦ Q.eval t) a - cfc f a‖ +
          Cτ * ‖cfc (fun t : ℝ ↦ Q.eval t) b - cfc f b‖ :=
        add_le_add ((hτ_le _).trans_eq (by rw [norm_sub_rev])) (hτ_le _)
    _ ≤ Cτ * (ε / (2 * Cτ)) + Cτ * (ε / (2 * Cτ)) :=
        add_le_add (mul_le_mul_of_nonneg_left (hnorm_diff ha hspec_a) hCτ.le)
          (mul_le_mul_of_nonneg_left (hnorm_diff hb hspec_b) hCτ.le)
    _ = ε := by field_simp [hCτ.ne']; ring

/-- For a finite positive trace `τ`, `τ (CFC.abs (star x) ^ r) = τ (CFC.abs x ^ r)` (`r > 0`). -/
theorem trace_abs_star_rpow {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ} (hτ : IsTracialMap τ)
    {r : ℝ} (hr : 0 < r) (x : M) :
    τ ((CFC.abs (star x)) ^ r) = τ ((CFC.abs x) ^ r) := by
  lift r to ℝ≥0 using hr.le
  have hr_nn : 0 < r := by exact_mod_cast hr
  have hr2_nn : 0 < r / 2 := by exact_mod_cast half_pos hr
  have hr0 : (r : ℝ) / 2 ≠ 0 := by positivity
  have habs1 : (CFC.abs (star x)) ^ (r : ℝ) =
      cfc (fun t : ℝ ↦ (max t 0) ^ ((r : ℝ) / 2)) (x * star x) := by
    rw [← CFC.nnrpow_eq_rpow hr_nn, CFC.abs_nnrpow (star x) r, star_star,
      CFC.nnrpow_eq_rpow hr2_nn, CFC.rpow_eq_cfc_real (mul_star_self_nonneg x)]
    refine cfc_congr fun t ht ↦ ?_
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg (mul_star_self_nonneg x) ht
    simp [max_eq_left ht0]
  have habs2 : (CFC.abs x) ^ (r : ℝ) =
      cfc (fun t : ℝ ↦ (max t 0) ^ ((r : ℝ) / 2)) (star x * x) := by
    rw [← CFC.nnrpow_eq_rpow hr_nn, CFC.abs_nnrpow x r, CFC.nnrpow_eq_rpow hr2_nn,
      CFC.rpow_eq_cfc_real (star_mul_self_nonneg x)]
    refine cfc_congr fun t ht ↦ ?_
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg (star_mul_self_nonneg x) ht
    simp [max_eq_left ht0]
  rw [habs1, habs2]
  exact trace_cfc_mul_star_eq hτ x (by simp [Real.zero_rpow hr0])
    ((Continuous.rpow_const (continuous_id.max continuous_const)
      fun _ ↦ Or.inr (by positivity)).continuousOn)

/-- Involution invariance `ncLpRaw τ r (star x) = ncLpRaw τ r x` for finite traces `τ`. -/
@[simp]
theorem ncLpRaw_star {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ} (hτ : IsTracialMap τ) (r : ℝ)
    (x : M) :
    ncLpRaw τ r (star x) = ncLpRaw τ r x := by
  by_cases hr : 0 < r
  · rw [ncLpRaw_of_pos τ hr, ncLpRaw_of_pos τ hr, trace_abs_star_rpow hτ hr x]
  · simp [not_lt.mp hr]

/-! ### Section 3: Polar factorization in `M`, $r = 1$ duality, and Hadamard three-lines Hölder -/

/-- Polar partial isometry of `x : M` as an element of `M`. -/
def polarElem {M : VonNeumannAlgebra H} (x : M) : M :=
  ⟨x.1.polarFactor, polarFactor_mem x.2⟩

theorem coe_polarElem {M : VonNeumannAlgebra H} (x : M) :
    (polarElem x : H →L[ℂ] H) = x.1.polarFactor := by
  rw [polarElem]

theorem norm_polarElem_le_one {M : VonNeumannAlgebra H} (x : M) :
    ‖polarElem x‖ ≤ 1 := by
  set U : M := polarElem x
  have hUUU : U * star U * U = U := by
    apply Subtype.ext
    simpa only [U, MulMemClass.coe_mul, StarMemClass.coe_star, coe_polarElem,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_assoc] using x.1.isPartialIsometry_polarFactor.comp_adjoint_comp
  set P : M := star U * U
  have hP_sa : star P = P := by simp [P, star_mul]
  have hP_idem : P * P = P := by
    dsimp [P]
    rw [mul_assoc (star U) U (star U * U), ← mul_assoc U (star U) U, hUUU]
  have hP_sq : ‖P‖ * ‖P‖ = ‖P‖ := by rw [← CStarRing.norm_star_mul_self, hP_sa, hP_idem]
  have hU_sq : ‖U‖ * ‖U‖ = ‖P‖ := by rw [← CStarRing.norm_star_mul_self]
  have hP1 : ‖P‖ ≤ 1 := le_of_not_gt fun h ↦ by
    linarith [lt_mul_of_one_lt_left (zero_lt_one.trans h) h]
  exact le_of_not_gt fun h ↦ by linarith [lt_mul_of_one_lt_left (zero_lt_one.trans h) h]

private lemma coe_abs_eq_modulus {M : VonNeumannAlgebra H} (x : M) :
    ((CFC.abs x : M) : H →L[ℂ] H) = x.1.modulus := by
  refine ContinuousLinearMap.eq_modulus_iff.mpr
    ⟨ContinuousLinearMap.nonneg_iff_isPositive.mp (Subtype.coe_le_coe.mpr (CFC.abs_nonneg x)), ?_⟩
  rw [← ContinuousLinearMap.mul_def, ← MulMemClass.coe_mul, CFC.abs_mul_abs, MulMemClass.coe_mul,
    StarMemClass.coe_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def]

theorem polarElem_mul_abs {M : VonNeumannAlgebra H} (x : M) :
    polarElem x * CFC.abs x = x := by
  apply Subtype.ext
  rw [MulMemClass.coe_mul, coe_polarElem, coe_abs_eq_modulus, ContinuousLinearMap.mul_def,
    x.1.polarFactor_comp_modulus]

theorem star_polarElem_mul_self {M : VonNeumannAlgebra H} (x : M) :
    star (polarElem x) * x = CFC.abs x := by
  apply Subtype.ext
  rw [MulMemClass.coe_mul, StarMemClass.coe_star, coe_polarElem, coe_abs_eq_modulus,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
    x.1.adjoint_polarFactor_comp]

theorem abs_star_mul_star_polarElem {M : VonNeumannAlgebra H} (y : M) :
    CFC.abs (star y) * star (polarElem (star y)) = y := by
  have h := congrArg star (polarElem_mul_abs (star y))
  rwa [star_mul, (CFC.abs_nonneg (star y)).isSelfAdjoint.star_eq, star_star] at h

/-- Cauchy--Schwarz inequality for any positive linear functional `τ : M →ₚ[ℂ] ℂ`. -/
theorem norm_trace_star_mul_le {M : VonNeumannAlgebra H} (τ : M →ₚ[ℂ] ℂ) (a b : M) :
    ‖τ (star a * b)‖ ≤ Real.sqrt (τ (star a * a)).re * Real.sqrt (τ (star b * b)).re := by
  let φ := StarPositiveFunctional.ofPositiveLinearMap τ
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (φ.toPreGNS a) (φ.toPreGNS b)
  have hnorm (c : M) : ‖φ.toPreGNS c‖ = Real.sqrt (τ (star c * c)).re := by
    rw [← Real.sqrt_sq (norm_nonneg (φ.toPreGNS c)), norm_sq_eq_re_inner (𝕜 := ℂ),
      φ.inner_toPreGNS, StarPositiveFunctional.ofPositiveLinearMap_apply]
    rfl
  rwa [φ.inner_toPreGNS, StarPositiveFunctional.ofPositiveLinearMap_apply, hnorm a, hnorm b]
    at hcs

/-- `L_∞`--`L_1` duality estimate: `‖τ (y * x)‖ ≤ ‖y‖ * ncLpRaw τ 1 x`. -/
theorem norm_trace_mul_le_norm_mul_ncLpRaw_one {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : IsTracialMap τ) (y x : M) :
    ‖τ (y * x)‖ ≤ ‖y‖ * ncLpRaw τ 1 x := by
  set s : M := CFC.sqrt (CFC.abs x)
  have hs_nn : 0 ≤ s := CFC.sqrt_nonneg (CFC.abs x)
  have hs_sa : IsSelfAdjoint s := hs_nn.isSelfAdjoint
  have hs_sq : s * s = CFC.abs x := CFC.sqrt_mul_sqrt_self (CFC.abs x) (CFC.abs_nonneg x)
  set w : M := y * polarElem x
  have hyx : y * x = star (s * star w) * s := by
    calc y * x = y * (polarElem x * CFC.abs x) := by rw [polarElem_mul_abs]
      _ = w * (s * s) := by dsimp [w]; rw [hs_sq]; noncomm_ring
      _ = (w * star s) * s := by rw [hs_sa.star_eq]; noncomm_ring
      _ = star (s * star w) * s := by rw [star_mul, star_star]
  rw [hyx, ncLpRaw_one_eq]
  have hcs := norm_trace_star_mul_le τ (s * star w) s
  have hw_norm : ‖w‖ ≤ ‖y‖ :=
    (norm_mul_le y (polarElem x)).trans
      (mul_le_of_le_one_right (norm_nonneg y) (norm_polarElem_le_one x))
  have hww : star w * w ≤ (‖y‖ ^ 2) • (1 : M) := by
    calc star w * w ≤ ‖star w * w‖ • (1 : M) := le_norm_smul_one (star_mul_self_nonneg w)
      _ = (‖w‖ ^ 2) • (1 : M) := by rw [CStarRing.norm_star_mul_self, sq]
      _ ≤ (‖y‖ ^ 2) • (1 : M) :=
          smul_le_smul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg w) hw_norm 2) zero_le_one
  have hconj : s * (star w * w) * s ≤ (‖y‖ ^ 2) • CFC.abs x := by
    simpa [hs_sa.star_eq, mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hs_sq]
      using star_left_conjugate_le_conjugate hww s
  have htr_eq : τ (star (s * star w) * (s * star w)) = τ (s * (star w * w) * s) := by
    have h1 : star (s * star w) = w * s := by rw [star_mul, star_star, hs_sa.star_eq]
    rw [h1, hτ.map_mul_comm (w * s) (s * star w)]
    exact congrArg τ (by noncomm_ring)
  have hre1 : (τ (star (s * star w) * (s * star w))).re ≤ ‖y‖ ^ 2 * (τ (CFC.abs x)).re := by
    rw [htr_eq]
    have hm := (Complex.le_def.mp (OrderHomClass.mono τ hconj)).1
    rwa [show ((‖y‖ ^ 2 : ℝ) • CFC.abs x) = (((‖y‖ ^ 2 : ℝ) : ℂ) • CFC.abs x) by
      rw [Complex.coe_smul], map_smul, smul_eq_mul, re_ofReal_mul] at hm
  have hre2 : (τ (star s * s)).re = (τ (CFC.abs x)).re := by rw [hs_sa.star_eq, hs_sq]
  have htr_nn : 0 ≤ (τ (CFC.abs x)).re :=
    (Complex.le_def.mp (τ.map_nonneg (CFC.abs_nonneg x))).1
  calc ‖τ (star (s * star w) * s)‖
      ≤ Real.sqrt (τ (star (s * star w) * (s * star w))).re *
          Real.sqrt (τ (star s * s)).re := hcs
    _ ≤ Real.sqrt (‖y‖ ^ 2 * (τ (CFC.abs x)).re) * Real.sqrt (τ (CFC.abs x)).re :=
        mul_le_mul (Real.sqrt_le_sqrt hre1) (by rw [hre2]) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
    _ = ‖y‖ * (τ (CFC.abs x)).re := by
        rw [Real.sqrt_mul (sq_nonneg ‖y‖), Real.sqrt_sq (norm_nonneg y), mul_assoc,
          Real.mul_self_sqrt htr_nn]

/-- Two-sided operator-norm trace bound against a positive element `P ≥ 0`:
`‖τ (a * P * b)‖ ≤ ‖a‖ * ‖b‖ * (τ P).re`. -/
theorem norm_trace_mul_pos_mul_le {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : IsTracialMap τ) (a : M) {P : M} (hP : 0 ≤ P) (b : M) :
    ‖τ (a * P * b)‖ ≤ ‖a‖ * ‖b‖ * (τ P).re := by
  rw [hτ.map_mul_comm (a * P) b, ← mul_assoc b a P]
  calc ‖τ ((b * a) * P)‖
      ≤ ‖b * a‖ * ncLpRaw τ 1 P := norm_trace_mul_le_norm_mul_ncLpRaw_one hτ (b * a) P
    _ = ‖b * a‖ * (τ P).re := by rw [ncLpRaw_one_eq, CFC.abs_of_nonneg P hP]
    _ ≤ (‖b‖ * ‖a‖) * (τ P).re :=
        mul_le_mul_of_nonneg_right (norm_mul_le b a)
          ((Complex.le_def.mp (τ.map_nonneg hP)).1)
    _ = ‖a‖ * ‖b‖ * (τ P).re := by ring

private lemma norm_exp_I_smul_eq_one {M : VonNeumannAlgebra H} {L : M} (hL : IsSelfAdjoint L)
    (t : ℝ) :
    ‖NormedSpace.exp (((t : ℂ) * I) • L)‖ ≤ 1 := by
  obtain _ | _ := subsingleton_or_nontrivial M
  · rw [Subsingleton.elim (NormedSpace.exp (((t : ℂ) * I) • L)) (0 : M), norm_zero]
    exact zero_le_one
  let u : ℝ → M := fun s ↦ NormedSpace.exp (((s : ℂ) * I) • L)
  have hu0 : u 0 = 1 := by simp [u, NormedSpace.exp_zero]
  have hu_add (s₁ s₂ : ℝ) : u (s₁ + s₂) = u s₁ * u s₂ := by
    dsimp [u]
    rw [Complex.ofReal_add, add_mul, add_smul]
    exact NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ)
      ((Commute.refl L).smul_left _ |>.smul_right _)
      ((NormedSpace.expSeries_radius_eq_top ℂ M).symm ▸ edist_lt_top _ _)
      ((NormedSpace.expSeries_radius_eq_top ℂ M).symm ▸ edist_lt_top _ _)
  have hu_star : star (u t) = u (-t) := by
    dsimp [u]
    rw [NormedSpace.star_exp, star_smul, star_mul', Complex.star_def, Complex.conj_I,
      Complex.conj_ofReal, hL.star_eq, Complex.ofReal_neg,
      show (t : ℂ) * (-I) = -(t : ℂ) * I by ring]
  have hmem : u t ∈ unitary M := by
    rw [Unitary.mem_iff, hu_star, ← hu_add, ← hu_add, neg_add_cancel, add_neg_cancel, hu0]
    exact ⟨rfl, rfl⟩
  exact (CStarRing.norm_of_mem_unitary hmem).le

private lemma norm_one_le_elem {M : VonNeumannAlgebra H} : ‖(1 : M)‖ ≤ 1 := by
  obtain _ | _ := subsingleton_or_nontrivial M
  · simp [Subsingleton.elim (1 : M) 0]
  · exact norm_one.le

private lemma exp_complex_smul_decomp {M : VonNeumannAlgebra H} {L : M} {z : ℂ} :
    NormedSpace.exp (z • L) =
      NormedSpace.exp ((z.re : ℝ) • L) * NormedSpace.exp (((z.im : ℂ) * I) • L) := by
  have hz : z • L = ((z.re : ℂ) • L) + (((z.im : ℂ) * I) • L) := by
    rw [← add_smul, re_add_im]
  rw [hz, ← Complex.coe_smul (z.re) L]
  exact NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ)
    ((Commute.refl L).smul_left (z.re : ℂ) |>.smul_right _)
    ((NormedSpace.expSeries_radius_eq_top ℂ M).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℂ M).symm ▸ edist_lt_top _ _)

private lemma rpow_shift_ge {M : VonNeumannAlgebra H} {c : M} (hc : 0 ≤ c) {ε s : ℝ}
    (hε : 0 < ε) (hs : 0 < s) :
    (ε ^ s) • (1 : M) ≤ (c + ε • (1 : M)) ^ s := by
  have hcε : 0 ≤ c + ε • (1 : M) := add_nonneg hc (smul_nonneg hε.le zero_le_one)
  have hcomp : c + ε • (1 : M) = cfc (fun t : ℝ ↦ t + ε) c := by
    rw [cfc_add_const (f := fun t : ℝ ↦ t) ε c continuousOn_id hc.isSelfAdjoint,
      cfc_id' ℝ c hc.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
  have hrhs : (c + ε • (1 : M)) ^ s = cfc (fun t : ℝ ↦ (t + ε) ^ s) c := by
    have hcc := cfc_comp (g := fun t : ℝ ↦ t ^ s) (f := fun t : ℝ ↦ t + ε) c
      (hg := ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hs.le)
      (hf := continuousOn_id.add continuousOn_const) hc.isSelfAdjoint
    rw [CFC.rpow_eq_cfc_real hcε, hcomp, ← hcc]; rfl
  rw [hrhs, show ((ε ^ s) • (1 : M)) = cfc (fun _ : ℝ ↦ ε ^ s) c by
    rw [cfc_const (ε ^ s) c hc.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]]
  refine (cfc_le_iff (fun _ : ℝ ↦ ε ^ s) (fun t : ℝ ↦ (t + ε) ^ s) c continuousOn_const
    (ContinuousOn.rpow_const (continuousOn_id.add continuousOn_const) fun _ _ ↦ Or.inr hs.le)
    hc.isSelfAdjoint).mpr fun t ht ↦ ?_
  exact Real.rpow_le_rpow hε.le (by linarith [spectrum_nonneg_of_nonneg hc ht]) hs.le

private lemma hadamard_three_lines_step {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : IsTracialMap τ) {r r' : ℝ} (hr : 1 < r) (hrr' : 1 / r + 1 / r' = 1)
    {A B W : M} (hW_norm : ‖W‖ ≤ 1) (hA_sp : IsStrictlyPositive A)
    (hB_sp : IsStrictlyPositive B) {LA LB : M} (hLA : CFC.log A = LA) (hLB : CFC.log B = LB)
    {M₀ M₁ : ℝ} (hM₀ : (τ (B ^ r)).re = M₀) (hM₁ : (τ (A ^ r')).re = M₁)
    (hM₀_pos : 0 < M₀) (hM₁_pos : 0 < M₁) :
    ‖τ (A * W * B)‖ ≤ M₁ ^ (1 / r') * M₀ ^ (1 / r) := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hinv_r' : 1 / r' = 1 - 1 / r := by linarith
  have hinv_r'_pos : 0 < 1 / r' := by
    rw [hinv_r', sub_pos]; exact div_lt_one hr_pos |>.mpr hr
  have hr'_pos : 0 < r' := one_div_pos.mp hinv_r'_pos
  have hLA_sa : IsSelfAdjoint LA := hLA ▸ IsSelfAdjoint.log
  have hLB_sa : IsSelfAdjoint LB := hLB ▸ IsSelfAdjoint.log
  let gA : ℂ → M := fun z ↦ NormedSpace.exp ((-I * z * (r' : ℂ)) • LA)
  let gB : ℂ → M := fun z ↦ NormedSpace.exp (((1 + I * z) * (r : ℂ)) • LB)
  let Φ : ℂ → ℂ := fun z ↦ positiveTraceCLM τ (gA z * W * gB z)
  let sc : ℂ → ℂ := fun z ↦
    Complex.exp (((-1 - I * z) * (Real.log M₀ : ℂ)) + (I * z * (Real.log M₁ : ℂ)))
  let Ψ : ℂ → ℂ := fun z ↦ sc z * Φ z
  have hgA_diff : Differentiable ℂ gA := fun z ↦
    (NormedSpace.exp_analytic (𝕂 := ℂ) _).differentiableAt.comp z
      (((differentiable_const (-I)).mul differentiable_id |>.mul
        (differentiable_const (r' : ℂ))).smul_const LA z)
  have hgB_diff : Differentiable ℂ gB := fun z ↦
    (NormedSpace.exp_analytic (𝕂 := ℂ) _).differentiableAt.comp z
      (((differentiable_const (1 : ℂ)).add
        ((differentiable_const I).mul differentiable_id) |>.mul
        (differentiable_const (r : ℂ))).smul_const LB z)
  have hΦ_diff : Differentiable ℂ Φ :=
    (positiveTraceCLM τ).differentiable.comp ((hgA_diff.mul_const W).mul hgB_diff)
  have hsc_diff : Differentiable ℂ sc :=
    Complex.differentiable_exp.comp
      ((((differentiable_const (-1 : ℂ)).sub
          ((differentiable_const I).mul differentiable_id)).mul
        (differentiable_const _)).add
        (((differentiable_const I).mul differentiable_id).mul (differentiable_const _)))
  have hΨ_diff : Differentiable ℂ Ψ := hsc_diff.mul hΦ_diff
  have hstrip_bdd : ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, z.im ∈ Icc (0 : ℝ) 1 → ‖Ψ z‖ ≤ K := by
    let K : ℝ :=
      Real.exp (|Real.log M₀| + |Real.log M₁|) *
        (‖positiveTraceCLM τ‖ * (Real.exp (r' * ‖LA‖) * Real.exp (r * ‖LB‖)))
    refine ⟨K, by positivity, fun z ⟨hz0, hz1⟩ ↦ ?_⟩
    have hsc_le : ‖sc z‖ ≤ Real.exp (|Real.log M₀| + |Real.log M₁|) := by
      change ‖Complex.exp _‖ ≤ _; rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
      have hre : (((-1 - I * z) * (Real.log M₀ : ℂ)) + (I * z * (Real.log M₁ : ℂ))).re =
          (z.im - 1) * Real.log M₀ - z.im * Real.log M₁ := by
        simp only [Complex.add_re, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
      rw [hre]
      have h1 : |(z.im - 1) * Real.log M₀| ≤ |Real.log M₀| := by
        rw [abs_mul, abs_of_nonpos (by linarith)]
        exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
      have h2 : |z.im * Real.log M₁| ≤ |Real.log M₁| := by
        rw [abs_mul, abs_of_nonneg hz0]; exact mul_le_of_le_one_left (abs_nonneg _) hz1
      linarith [le_abs_self ((z.im - 1) * Real.log M₀), neg_abs_le (z.im * Real.log M₁)]
    have hgA_le : ‖gA z‖ ≤ Real.exp (r' * ‖LA‖) := by
      change ‖NormedSpace.exp ((-I * z * (r' : ℂ)) • LA)‖ ≤ _; rw [exp_complex_smul_decomp]
      have hre_A : (-I * z * (r' : ℂ)).re = z.im * r' := by
        simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
      calc ‖NormedSpace.exp (((-I * z * (r' : ℂ)).re : ℝ) • LA) *
            NormedSpace.exp ((((-I * z * (r' : ℂ)).im : ℂ) * I) • LA)‖
          ≤ ‖NormedSpace.exp ((z.im * r' : ℝ) • LA)‖ * 1 := by
            rw [hre_A]; exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
              (norm_exp_I_smul_eq_one hLA_sa _) (norm_nonneg _))
        _ ≤ Real.exp (‖LA‖ * ‖(z.im * r' : ℝ)‖) := by
            rw [mul_one]; exact TauCeti.norm_exp_smul_le norm_one_le_elem LA (z.im * r' : ℝ)
        _ ≤ Real.exp (r' * ‖LA‖) := by
            apply Real.exp_le_exp.mpr
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hz0 hr'_pos.le),
              show ‖LA‖ * (z.im * r') = z.im * (r' * ‖LA‖) by ring]
            exact mul_le_of_le_one_left (mul_nonneg hr'_pos.le (norm_nonneg LA)) hz1
    have hgB_le : ‖gB z‖ ≤ Real.exp (r * ‖LB‖) := by
      change ‖NormedSpace.exp (((1 + I * z) * (r : ℂ)) • LB)‖ ≤ _; rw [exp_complex_smul_decomp]
      have hre_B : ((1 + I * z) * (r : ℂ)).re = (1 - z.im) * r := by
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im]; ring
      calc ‖NormedSpace.exp ((((1 + I * z) * (r : ℂ)).re : ℝ) • LB) *
            NormedSpace.exp (((((1 + I * z) * (r : ℂ)).im : ℂ) * I) • LB)‖
          ≤ ‖NormedSpace.exp (((1 - z.im) * r : ℝ) • LB)‖ * 1 := by
            rw [hre_B]; exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
              (norm_exp_I_smul_eq_one hLB_sa _) (norm_nonneg _))
        _ ≤ Real.exp (‖LB‖ * ‖((1 - z.im) * r : ℝ)‖) := by
            rw [mul_one]; exact TauCeti.norm_exp_smul_le norm_one_le_elem LB ((1 - z.im) * r : ℝ)
        _ ≤ Real.exp (r * ‖LB‖) := by
            apply Real.exp_le_exp.mpr
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hz1) hr_pos.le),
              show ‖LB‖ * ((1 - z.im) * r) = (1 - z.im) * (r * ‖LB‖) by ring]
            exact mul_le_of_le_one_left (mul_nonneg hr_pos.le (norm_nonneg LB)) (by linarith)
    have hΦ_le : ‖Φ z‖ ≤
        ‖positiveTraceCLM τ‖ * (Real.exp (r' * ‖LA‖) * Real.exp (r * ‖LB‖)) := by
      refine ((positiveTraceCLM τ).le_opNorm (gA z * W * gB z)).trans
        (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      calc ‖gA z * W * gB z‖
          ≤ ‖gA z‖ * ‖W‖ * ‖gB z‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ Real.exp (r' * ‖LA‖) * 1 * Real.exp (r * ‖LB‖) :=
            mul_le_mul (mul_le_mul hgA_le hW_norm (norm_nonneg _) (Real.exp_nonneg _))
              hgB_le (norm_nonneg _) (by positivity)
        _ = Real.exp (r' * ‖LA‖) * Real.exp (r * ‖LB‖) := by ring
    change ‖sc z * Φ z‖ ≤ K; rw [norm_mul]
    exact mul_le_mul hsc_le hΦ_le (norm_nonneg _) (Real.exp_nonneg _)
  obtain ⟨K, _, hK_strip⟩ := hstrip_bdd
  have hO : ∃ c < Real.pi / ((1 : ℝ) - 0), ∃ B₀ : ℝ,
      Ψ =O[comap (_root_.abs ∘ Complex.re) atTop ⊓ 𝓟 (Complex.im ⁻¹' Ioo 0 1)]
        fun z ↦ Real.exp (B₀ * Real.exp (c * |z.re|)) := by
    refine ⟨0, by rw [sub_zero]; exact div_pos Real.pi_pos zero_lt_one, 0,
      Asymptotics.IsBigO.of_bound ‖K‖ ?_⟩
    filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with z hz
    simp only [zero_mul, Real.exp_zero, norm_one, mul_one, Real.norm_eq_abs]
    exact (hK_strip z ⟨hz.1.le, hz.2.le⟩).trans (le_abs_self K)
  have hbd0 : ∀ z : ℂ, z.im = 0 → ‖Ψ z‖ ≤ 1 := fun z hz ↦ by
    have hsc0 : ‖sc z‖ = M₀⁻¹ := by
      change ‖Complex.exp _‖ = _; rw [Complex.norm_exp]
      have hre : (((-1 - I * z) * (Real.log M₀ : ℂ)) + (I * z * (Real.log M₁ : ℂ))).re =
          -Real.log M₀ := by
        simp only [Complex.add_re, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, hz]; ring
      rw [hre, Real.exp_neg, Real.exp_log hM₀_pos]
    have hgA0 : ‖gA z‖ ≤ 1 := by
      change ‖NormedSpace.exp ((-I * z * (r' : ℂ)) • LA)‖ ≤ 1; rw [exp_complex_smul_decomp]
      have hre : (-I * z * (r' : ℂ)).re = 0 := by
        simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, hz]; ring
      rw [hre, zero_smul, NormedSpace.exp_zero, one_mul]; exact norm_exp_I_smul_eq_one hLA_sa _
    have hgB0 : gB z =
        B ^ r * NormedSpace.exp (((((1 + I * z) * (r : ℂ)).im : ℂ) * I) • LB) := by
      change NormedSpace.exp (((1 + I * z) * (r : ℂ)) • LB) = _; rw [exp_complex_smul_decomp]
      have hre : ((1 + I * z) * (r : ℂ)).re = r := by
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.one_re,
          Complex.one_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, hz]
        ring
      rw [hre, ← hLB, ← CFC.rpow_eq_exp_smul_log B r hB_sp]
    have hΦ0 : ‖Φ z‖ ≤ M₀ := by
      change ‖positiveTraceCLM τ (gA z * W * gB z)‖ ≤ M₀
      rw [positiveTraceCLM_apply, hgB0, ← mul_assoc (gA z * W) (B ^ r)]
      calc ‖τ ((gA z * W) * B ^ r *
            NormedSpace.exp (((((1 + I * z) * (r : ℂ)).im : ℂ) * I) • LB))‖
          ≤ ‖gA z * W‖ *
              ‖NormedSpace.exp (((((1 + I * z) * (r : ℂ)).im : ℂ) * I) • LB)‖ * M₀ := by
            rw [← hM₀]
            exact norm_trace_mul_pos_mul_le hτ (gA z * W) (CFC.rpow_nonneg (a := B) (y := r)) _
        _ ≤ (1 * 1) * M₀ := by
            refine mul_le_mul_of_nonneg_right ?_ hM₀_pos.le
            refine mul_le_mul ?_ (norm_exp_I_smul_eq_one hLB_sa _) (norm_nonneg _) zero_le_one
            calc ‖gA z * W‖ ≤ ‖gA z‖ * ‖W‖ := norm_mul_le _ _
              _ ≤ 1 * 1 := mul_le_mul hgA0 hW_norm (norm_nonneg _) zero_le_one
              _ = 1 := one_mul 1
        _ = M₀ := by ring
    change ‖sc z * Φ z‖ ≤ 1; rw [norm_mul, hsc0]
    exact (mul_le_mul_of_nonneg_left hΦ0 (inv_nonneg.mpr hM₀_pos.le)).trans_eq
      (inv_mul_cancel₀ hM₀_pos.ne')
  have hbd1 : ∀ z : ℂ, z.im = 1 → ‖Ψ z‖ ≤ 1 := fun z hz ↦ by
    have hsc1 : ‖sc z‖ = M₁⁻¹ := by
      change ‖Complex.exp _‖ = _; rw [Complex.norm_exp]
      have hre : (((-1 - I * z) * (Real.log M₀ : ℂ)) + (I * z * (Real.log M₁ : ℂ))).re =
          -Real.log M₁ := by
        simp only [Complex.add_re, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, hz]; ring
      rw [hre, Real.exp_neg, Real.exp_log hM₁_pos]
    have hgA1 : gA z =
        A ^ r' * NormedSpace.exp ((((-I * z * (r' : ℂ)).im : ℂ) * I) • LA) := by
      change NormedSpace.exp ((-I * z * (r' : ℂ)) • LA) = _; rw [exp_complex_smul_decomp]
      have hre : (-I * z * (r' : ℂ)).re = r' := by
        simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, hz]; ring
      rw [hre, ← hLA, ← CFC.rpow_eq_exp_smul_log A r' hA_sp]
    have hgB1 : ‖gB z‖ ≤ 1 := by
      change ‖NormedSpace.exp (((1 + I * z) * (r : ℂ)) • LB)‖ ≤ 1; rw [exp_complex_smul_decomp]
      have hre : ((1 + I * z) * (r : ℂ)).re = 0 := by
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.one_re,
          Complex.one_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, hz]
        ring
      rw [hre, zero_smul, NormedSpace.exp_zero, one_mul]; exact norm_exp_I_smul_eq_one hLB_sa _
    have hΦ1 : ‖Φ z‖ ≤ M₁ := by
      change ‖positiveTraceCLM τ (gA z * W * gB z)‖ ≤ M₁
      rw [positiveTraceCLM_apply, hgA1]
      let U₁ := NormedSpace.exp ((((-I * z * (r' : ℂ)).im : ℂ) * I) • LA)
      have hmul_eq : (A ^ r' * U₁) * W * gB z = 1 * (A ^ r') * (U₁ * W * gB z) := by
        noncomm_ring
      rw [hmul_eq]
      calc ‖τ (1 * A ^ r' * (U₁ * W * gB z))‖
          ≤ ‖(1 : M)‖ * ‖U₁ * W * gB z‖ * M₁ := by
            rw [← hM₁]
            exact norm_trace_mul_pos_mul_le hτ 1 (CFC.rpow_nonneg (a := A) (y := r')) _
        _ ≤ (1 * 1) * M₁ := by
            refine mul_le_mul_of_nonneg_right ?_ hM₁_pos.le
            refine mul_le_mul norm_one_le_elem ?_ (norm_nonneg _) zero_le_one
            calc ‖U₁ * W * gB z‖
                ≤ ‖U₁‖ * ‖W‖ * ‖gB z‖ :=
                  (norm_mul_le _ _).trans
                    (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
              _ ≤ 1 * 1 * 1 :=
                  mul_le_mul (mul_le_mul (norm_exp_I_smul_eq_one hLA_sa _) hW_norm
                    (norm_nonneg _) zero_le_one) hgB1 (norm_nonneg _) (by positivity)
              _ = 1 := by ring
        _ = M₁ := by ring
    change ‖sc z * Φ z‖ ≤ 1
    rw [norm_mul, hsc1]
    exact (mul_le_mul_of_nonneg_left hΦ1 (inv_nonneg.mpr hM₁_pos.le)).trans_eq
      (inv_mul_cancel₀ hM₁_pos.ne')
  let z₀ : ℂ := I * ((1 / r' : ℝ) : ℂ)
  have hz₀_im : z₀.im = 1 / r' := by simp [z₀]
  have hz₀_0 : 0 ≤ z₀.im := by rw [hz₀_im]; exact hinv_r'_pos.le
  have hz₀_1 : z₀.im ≤ 1 := by rw [hz₀_im, hinv_r']; linarith [one_div_nonneg.mpr hr_pos.le]
  have hPL := PhragmenLindelof.horizontal_strip hΨ_diff.diffContOnCl hO hbd0 hbd1 hz₀_0 hz₀_1
  have hgA_z₀ : gA z₀ = A := by
    change NormedSpace.exp ((-I * (I * ((1 / r' : ℝ) : ℂ)) * (r' : ℂ)) • LA) = A
    have hexp1 : -I * (I * ((1 / r' : ℝ) : ℂ)) * (r' : ℂ) = 1 := by
      rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul, Complex.ofReal_div,
        Complex.ofReal_one, one_div_mul_cancel (Complex.ofReal_ne_zero.mpr hr'_pos.ne')]
    rw [hexp1, one_smul, ← hLA, CFC.exp_log A hA_sp]
  have hgB_z₀ : gB z₀ = B := by
    change NormedSpace.exp (((1 + I * (I * ((1 / r' : ℝ) : ℂ))) * (r : ℂ)) • LB) = B
    have hexp2 : (1 + I * (I * ((1 / r' : ℝ) : ℂ))) * (r : ℂ) = 1 := by
      have h1 : (1 : ℝ) - 1 / r' = 1 / r := by linarith
      calc (1 + I * (I * ((1 / r' : ℝ) : ℂ))) * (r : ℂ)
          = (((1 : ℝ) - 1 / r' : ℝ) : ℂ) * (r : ℂ) := by
            rw [← mul_assoc I I, I_mul_I]; push_cast; ring
        _ = ((1 / r : ℝ) : ℂ) * (r : ℂ) := by rw [h1]
        _ = 1 := by
            rw [Complex.ofReal_div, Complex.ofReal_one,
              one_div_mul_cancel (Complex.ofReal_ne_zero.mpr hr_pos.ne')]
    rw [hexp2, one_smul, ← hLB, CFC.exp_log B hB_sp]
  have hsc_z₀ : ‖sc z₀‖ = (M₁ ^ (1 / r') * M₀ ^ (1 / r))⁻¹ := by
    change ‖Complex.exp _‖ = _
    rw [Complex.norm_exp]
    have hre : (((-1 - I * z₀) * (Real.log M₀ : ℂ)) + (I * z₀ * (Real.log M₁ : ℂ))).re =
        -(1 / r) * Real.log M₀ - (1 / r') * Real.log M₁ := by
      have h1 : z₀.re = 0 := by simp [z₀]
      have h1r : 1 / r = 1 - 1 / r' := by linarith
      simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, h1, hz₀_im, h1r]
      ring
    rw [hre, show -(1 / r) * Real.log M₀ - (1 / r') * Real.log M₁ =
        -(Real.log M₀ * (1 / r) + Real.log M₁ * (1 / r')) by ring,
      Real.exp_neg, Real.exp_add, ← Real.rpow_def_of_pos hM₀_pos,
      ← Real.rpow_def_of_pos hM₁_pos, mul_comm (M₀ ^ (1 / r))]
  change ‖sc z₀ * positiveTraceCLM τ (gA z₀ * W * gB z₀)‖ ≤ 1 at hPL
  rw [norm_mul, hsc_z₀, positiveTraceCLM_apply, hgA_z₀, hgB_z₀] at hPL
  have hpos_prod : 0 < M₁ ^ (1 / r') * M₀ ^ (1 / r) :=
    mul_pos (Real.rpow_pos_of_pos hM₁_pos _) (Real.rpow_pos_of_pos hM₀_pos _)
  simpa only [mul_one] using (inv_mul_le_iff₀ hpos_prod).mp hPL

/-- **Noncommutative Hölder inequality** on `M` for `1 < r < ∞` and `1 / r + 1 / r' = 1`:
`‖τ (y * x)‖ ≤ ncLpRaw τ r' y * ncLpRaw τ r x`. -/
theorem norm_trace_mul_le_ncLpRaw {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : IsTracialMap τ) {r r' : ℝ} (hr : 1 < r) (hrr' : 1 / r + 1 / r' = 1) (y x : M) :
    ‖τ (y * x)‖ ≤ ncLpRaw τ r' y * ncLpRaw τ r x := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hinv_r' : 1 / r' = 1 - 1 / r := by linarith
  have hinv_r'_pos : 0 < 1 / r' := by
    rw [hinv_r', sub_pos]; exact div_lt_one hr_pos |>.mpr hr
  have hr'_pos : 0 < r' := one_div_pos.mp hinv_r'_pos
  by_cases hτ1 : (τ 1).re = 0
  · have hzero : τ (y * x) = 0 := by
      have h1 := norm_trace_mul_le_norm_mul_ncLpRaw_one hτ y x
      have h2 := ncLpRaw_le_rpow_trace_one_mul_norm τ zero_lt_one x
      rw [hτ1, div_one, Real.rpow_one, zero_mul] at h2
      have h3 : ncLpRaw τ 1 x = 0 := le_antisymm h2 (ncLpRaw_nonneg τ 1 x)
      rw [h3, mul_zero] at h1
      exact norm_le_zero_iff.mp h1
    rw [hzero, norm_zero]
    exact mul_nonneg (ncLpRaw_nonneg τ r' y) (ncLpRaw_nonneg τ r x)
  have hτ1_pos : 0 < (τ 1).re :=
    lt_of_le_of_ne ((Complex.le_def.mp (τ.map_nonneg zero_le_one)).1) (Ne.symm hτ1)
  set W : M := star (polarElem (star y)) * polarElem x
  have hW_norm : ‖W‖ ≤ 1 := by
    calc ‖W‖ ≤ ‖star (polarElem (star y))‖ * ‖polarElem x‖ := norm_mul_le _ _
      _ = ‖polarElem (star y)‖ * ‖polarElem x‖ := by rw [norm_star]
      _ ≤ 1 * 1 := mul_le_mul (norm_polarElem_le_one _) (norm_polarElem_le_one _)
          (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hyx : y * x = CFC.abs (star y) * W * CFC.abs x := by
    dsimp [W]
    calc y * x = (CFC.abs (star y) * star (polarElem (star y))) * (polarElem x * CFC.abs x) := by
          rw [abs_star_mul_star_polarElem, polarElem_mul_abs]
      _ = CFC.abs (star y) * (star (polarElem (star y)) * polarElem x) * CFC.abs x := by
          noncomm_ring
  have hstep : ∀ n : ℕ,
      let ε : ℝ := ((n : ℝ) + 1)⁻¹
      ‖τ ((CFC.abs (star y) + ε • 1) * W * (CFC.abs x + ε • 1))‖ ≤
        (τ ((CFC.abs (star y) + ε • 1) ^ r')).re ^ (1 / r') *
          (τ ((CFC.abs x + ε • 1) ^ r)).re ^ (1 / r) := by
    intro n
    set ε : ℝ := ((n : ℝ) + 1)⁻¹
    have hε : 0 < ε := by positivity
    have hε1_sp : IsStrictlyPositive (ε • (1 : M)) := by
      refine IsUnit.isStrictlyPositive ?_ (smul_nonneg hε.le zero_le_one)
      rw [← Complex.coe_smul, ← Algebra.algebraMap_eq_smul_one]
      exact (Ne.isUnit (Complex.ofReal_ne_zero.mpr hε.ne')).map (algebraMap ℂ M)
    have hA_sp : IsStrictlyPositive (CFC.abs (star y) + ε • (1 : M)) :=
      isStrictlyPositive_add (Or.inr ⟨CFC.abs_nonneg _, hε1_sp⟩)
    have hB_sp : IsStrictlyPositive (CFC.abs x + ε • (1 : M)) :=
      isStrictlyPositive_add (Or.inr ⟨CFC.abs_nonneg _, hε1_sp⟩)
    have hM₀_pos : 0 < (τ ((CFC.abs x + ε • (1 : M)) ^ r)).re := by
      have hm := (Complex.le_def.mp (OrderHomClass.mono τ
        (rpow_shift_ge (CFC.abs_nonneg x) hε hr_pos))).1
      rw [show ((ε ^ r : ℝ) • (1 : M)) = (((ε ^ r : ℝ) : ℂ) • (1 : M)) by
        rw [Complex.coe_smul], map_smul, smul_eq_mul, re_ofReal_mul] at hm
      exact lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hε r) hτ1_pos) hm
    have hM₁_pos : 0 < (τ ((CFC.abs (star y) + ε • (1 : M)) ^ r')).re := by
      have hm := (Complex.le_def.mp (OrderHomClass.mono τ
        (rpow_shift_ge (CFC.abs_nonneg (star y)) hε hr'_pos))).1
      rw [show ((ε ^ r' : ℝ) • (1 : M)) = (((ε ^ r' : ℝ) : ℂ) • (1 : M)) by
        rw [Complex.coe_smul], map_smul, smul_eq_mul, re_ofReal_mul] at hm
      exact lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hε r') hτ1_pos) hm
    exact hadamard_three_lines_step hτ hr hrr' hW_norm hA_sp hB_sp rfl rfl rfl rfl hM₀_pos hM₁_pos
  have hε_zero : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.congr fun _ ↦ one_div _
  have hshift_tendsto (c : M) :
      Tendsto (fun n : ℕ ↦ c + (((n : ℝ) + 1)⁻¹) • (1 : M)) atTop (𝓝 c) := by
    simpa using tendsto_const_nhds.add (hε_zero.smul_const (1 : M))
  have hrpow_shift_tendsto (c : M) (hc : 0 ≤ c) (s : ℝ) (hs : 0 < s) :
      Tendsto (fun n : ℕ ↦ (c + (((n : ℝ) + 1)⁻¹) • (1 : M)) ^ s) atTop (𝓝 (c ^ s)) := by
    refine Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_
    set R : ℝ := ‖c‖ + 1
    have huc : UniformContinuousOn (fun t : ℝ ↦ t ^ s) (Icc 0 R) :=
      isCompact_Icc.uniformContinuousOn_of_continuous
        (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hs.le)
    obtain ⟨η, hη, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (δ / 2) (half_pos hδ)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hε_zero (min η 1) (lt_min hη zero_lt_one)
    refine ⟨N, fun n hn ↦ ?_⟩
    set ε : ℝ := ((n : ℝ) + 1)⁻¹
    have hε_pos : 0 < ε := by positivity
    have hε_lt : ε < min η 1 := by
      have h1 := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_pos hε_pos] at h1
    have hdiff_eq : (c + ε • (1 : M)) ^ s - c ^ s =
        cfc (fun t : ℝ ↦ (t + ε) ^ s - t ^ s) c := by
      have hcε : 0 ≤ c + ε • (1 : M) := add_nonneg hc (smul_nonneg hε_pos.le zero_le_one)
      rw [CFC.rpow_eq_cfc_real hcε, CFC.rpow_eq_cfc_real hc]
      have h1 : cfc (fun t : ℝ ↦ t ^ s) (c + ε • (1 : M)) =
          cfc (fun t : ℝ ↦ (t + ε) ^ s) c := by
        have hcomp : c + ε • (1 : M) = cfc (fun t : ℝ ↦ t + ε) c := by
          rw [cfc_add_const (f := fun t : ℝ ↦ t) ε c continuousOn_id hc.isSelfAdjoint,
            cfc_id' ℝ c hc.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
        have hcc := cfc_comp (g := fun t : ℝ ↦ t ^ s) (f := fun t : ℝ ↦ t + ε) c
          (hg := ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hs.le)
          (hf := continuousOn_id.add continuousOn_const) hc.isSelfAdjoint
        rw [hcomp, ← hcc]; rfl
      rw [h1, ← cfc_sub (f := fun t : ℝ ↦ (t + ε) ^ s) (g := fun t : ℝ ↦ t ^ s) (a := c)
        (hf := ContinuousOn.rpow_const (continuousOn_id.add continuousOn_const)
          fun _ _ ↦ Or.inr hs.le)
        (hg := ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hs.le)]
    rw [dist_eq_norm, hdiff_eq]
    refine lt_of_le_of_lt (norm_cfc_le (half_pos hδ).le fun t ht ↦ ?_) (half_lt_self hδ)
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hc ht
    have ht_le : t ≤ ‖c‖ := le_norm_of_mem_spectrum ht
    have hR_def : R = ‖c‖ + 1 := rfl
    have ht_mem : t ∈ Icc 0 R := ⟨ht0, by linarith⟩
    have htε_mem : t + ε ∈ Icc 0 R :=
      ⟨by linarith, by linarith [(lt_min_iff.mp hε_lt).2]⟩
    have hdist : dist (t + ε) t < η := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε_pos]
      exact (lt_min_iff.mp hε_lt).1
    simpa [Real.norm_eq_abs, Real.dist_eq] using (hη_uc (t + ε) htε_mem t ht_mem hdist).le
  have hlhs : Tendsto
      (fun n : ℕ ↦ ‖τ ((CFC.abs (star y) + (((n : ℝ) + 1)⁻¹) • 1) * W *
        (CFC.abs x + (((n : ℝ) + 1)⁻¹) • 1))‖)
      atTop (𝓝 ‖τ (y * x)‖) := by
    rw [hyx]
    exact (((continuous_positiveLinearMap τ).tendsto _).comp
      (((hshift_tendsto (CFC.abs (star y))).mul tendsto_const_nhds).mul
        (hshift_tendsto (CFC.abs x)))).norm
  have hrhs1 : Tendsto
      (fun n : ℕ ↦ (τ ((CFC.abs (star y) + (((n : ℝ) + 1)⁻¹) • 1) ^ r')).re ^ (1 / r'))
      atTop (𝓝 (ncLpRaw τ r' y)) := by
    rw [← ncLpRaw_star hτ r' y, ncLpRaw_of_pos τ hr'_pos]
    exact ((Complex.continuous_re.comp (continuous_positiveLinearMap τ)).tendsto _ |>.comp
      (hrpow_shift_tendsto (CFC.abs (star y)) (CFC.abs_nonneg _) r' hr'_pos)).rpow_const
        (Or.inr hinv_r'_pos.le)
  have hrhs2 : Tendsto
      (fun n : ℕ ↦ (τ ((CFC.abs x + (((n : ℝ) + 1)⁻¹) • 1) ^ r)).re ^ (1 / r))
      atTop (𝓝 (ncLpRaw τ r x)) := by
    rw [ncLpRaw_of_pos τ hr_pos]
    exact ((Complex.continuous_re.comp (continuous_positiveLinearMap τ)).tendsto _ |>.comp
      (hrpow_shift_tendsto (CFC.abs x) (CFC.abs_nonneg _) r hr_pos)).rpow_const
        (Or.inr (one_div_nonneg.mpr hr_pos.le))
  exact le_of_tendsto_of_tendsto hlhs (hrhs1.mul hrhs2) (Eventually.of_forall hstep)

/-! ### Section 4: Positive-cone monotonicity, Minkowski's inequality, ideal bounds, inclusions -/

/-- Positive-cone monotonicity of `ncLpRaw` for `1 ≤ r`: if `0 ≤ x ≤ y`, then
`ncLpRaw τ r x ≤ ncLpRaw τ r y`. -/
theorem ncLpRaw_mono_of_nonneg {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : IsTracialMap τ) {r : ℝ} (hr : 1 ≤ r) {x y : M} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ncLpRaw τ r x ≤ ncLpRaw τ r y := by
  have hy : 0 ≤ y := hx.trans hxy
  rcases hr.eq_or_lt with rfl | hr_gt
  · rw [ncLpRaw_one_eq, ncLpRaw_one_eq, CFC.abs_of_nonneg x hx, CFC.abs_of_nonneg y hy]
    exact (Complex.le_def.mp (OrderHomClass.mono τ hxy)).1
  · have hr_pos : 0 < r := zero_lt_one.trans hr_gt
    set r' : ℝ := r / (r - 1)
    have hr1_pos : 0 < r - 1 := sub_pos.mpr hr_gt
    have hrr' : 1 / r + 1 / r' = 1 := by
      dsimp [r']; field_simp [hr_pos.ne', hr1_pos.ne']; ring
    set s : M := x ^ ((r - 1) / 2)
    have hs_nn : 0 ≤ s := CFC.rpow_nonneg (a := x)
    have hs_sa : IsSelfAdjoint s := hs_nn.isSelfAdjoint
    have hs_sq : s * s = x ^ (r - 1) := by
      dsimp [s]
      rw [← rpow_add_of_pos hx (half_pos hr1_pos) (half_pos hr1_pos), add_halves]
    have hconj : s * x * s ≤ s * y * s := by
      simpa only [hs_sa.star_eq] using star_right_conjugate_le_conjugate hxy s
    have htr_le : (τ (x ^ r)).re ≤ (τ (x ^ (r - 1) * y)).re := by
      have hx1 : x ^ (r - 1) * x = x ^ r := by
        calc x ^ (r - 1) * x = x ^ (r - 1) * x ^ (1 : ℝ) := by rw [CFC.rpow_one x hx]
          _ = x ^ r := by rw [← rpow_add_of_pos hx hr1_pos zero_lt_one, sub_add_cancel]
      have h1 : τ (s * x * s) = τ (x ^ r) := by
        rw [hτ.map_mul_comm (s * x) s, ← mul_assoc s s x, hs_sq, hx1]
      have h2 : τ (s * y * s) = τ (x ^ (r - 1) * y) := by
        rw [hτ.map_mul_comm (s * y) s, ← mul_assoc s s y, hs_sq]
      rw [← h1, ← h2]
      exact (Complex.le_def.mp (OrderHomClass.mono τ hconj)).1
    have hhold := norm_trace_mul_le_ncLpRaw hτ hr_gt hrr' (x ^ (r - 1)) y
    have hr'_pos : 0 < r' := div_pos hr_pos hr1_pos
    have hx_r' : ncLpRaw τ r' (x ^ (r - 1)) = (τ (x ^ r)).re ^ (1 - 1 / r) := by
      rw [ncLpRaw_of_pos τ hr'_pos, CFC.abs_of_nonneg _ (CFC.rpow_nonneg (a := x)),
        CFC.rpow_rpow_of_exponent_nonneg x (r - 1) r' hr1_pos.le hr'_pos.le hx]
      have hexp : (r - 1) * r' = r := by dsimp [r']; field_simp [hr1_pos.ne']
      have hinv : 1 / r' = 1 - 1 / r := by linarith
      rw [hexp, hinv]
    rw [hx_r'] at hhold
    have hineq : (τ (x ^ r)).re ≤ (τ (x ^ r)).re ^ (1 - 1 / r) * ncLpRaw τ r y :=
      htr_le.trans ((Complex.re_le_norm _).trans hhold)
    by_cases h0 : (τ (x ^ r)).re = 0
    · rw [ncLpRaw_of_pos τ hr_pos, CFC.abs_of_nonneg x hx, h0,
        Real.zero_rpow (one_div_ne_zero hr_pos.ne')]
      exact ncLpRaw_nonneg τ r y
    · have hpos : 0 < (τ (x ^ r)).re :=
        lt_of_le_of_ne (re_trace_rpow_nonneg τ hx r) (Ne.symm h0)
      have hpow_pos : 0 < (τ (x ^ r)).re ^ (1 - 1 / r) := Real.rpow_pos_of_pos hpos _
      have hdiv : (τ (x ^ r)).re / (τ (x ^ r)).re ^ (1 - 1 / r) ≤ ncLpRaw τ r y :=
        (div_le_iff₀' hpow_pos).mpr hineq
      have hlhs : (τ (x ^ r)).re / (τ (x ^ r)).re ^ (1 - 1 / r) = ncLpRaw τ r x := by
        have hsub : 1 - (1 - 1 / r) = 1 / r := by ring
        have hne : 1 - (1 - 1 / r) ≠ 0 := by rw [hsub]; exact one_div_ne_zero hr_pos.ne'
        rw [← Real.rpow_one_sub' hpos.le hne, hsub, ncLpRaw_of_pos τ hr_pos,
          CFC.abs_of_nonneg x hx]
      rwa [hlhs] at hdiv

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] in
private lemma conjugate_exponent_identities {r r' : ℝ} (hr : 1 < r)
    (hrr' : 1 / r + 1 / r' = 1) :
    r' = r / (r - 1) ∧ (r - 1) * r' = r ∧ (1 / r') = (r - 1) / r := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hr1_pos : 0 < r - 1 := sub_pos.mpr hr
  have h1 : 1 / r' = (r - 1) / r := by
    have : 1 / r' = 1 - 1 / r := by linarith
    rw [this]; field_simp [hr_pos.ne']
  have h2 : r' = r / (r - 1) := by
    have := congrArg Inv.inv h1
    simpa [inv_div] using this
  exact ⟨h2, by rw [h2]; field_simp [hr1_pos.ne'], h1⟩

private lemma ncLpRaw_rpow_mul_star_polar_le {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : IsTracialMap τ) {r r' : ℝ} (hr : 1 < r) (hrr' : 1 / r + 1 / r' = 1) (z u : M)
    (hu : ‖u‖ ≤ 1) :
    ncLpRaw τ r' (((CFC.abs z) ^ (r - 1)) * star u) ≤ (ncLpRaw τ r z) ^ (r - 1) := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hr1_pos : 0 < r - 1 := sub_pos.mpr hr
  obtain ⟨hr'_eq, hmul_eq, hinv_eq⟩ := conjugate_exponent_identities hr hrr'
  have hr'_pos : 0 < r' := by rw [hr'_eq]; exact div_pos hr_pos hr1_pos
  have hr'_ge1 : 1 ≤ r' := by
    rw [hr'_eq, le_div_iff₀ hr1_pos]; linarith
  set A : M := (CFC.abs z) ^ (r - 1)
  have hA_nn : 0 ≤ A := CFC.rpow_nonneg (a := CFC.abs z)
  have hA_sa : IsSelfAdjoint A := hA_nn.isSelfAdjoint
  have hstar_eq : star (A * star u) = u * A := by rw [star_mul, star_star, hA_sa.star_eq]
  rw [← ncLpRaw_star hτ r' (A * star u), hstar_eq]
  have habs_le : CFC.abs (u * A) ≤ A := by
    have huu : star u * u ≤ (1 : M) := by
      calc star u * u ≤ ‖star u * u‖ • (1 : M) := le_norm_smul_one (star_mul_self_nonneg u)
        _ = (‖u‖ ^ 2) • (1 : M) := by rw [CStarRing.norm_star_mul_self, sq]
        _ ≤ (1 : ℝ) • (1 : M) :=
            smul_le_smul_of_nonneg_right
              (by simpa using pow_le_pow_left₀ (norm_nonneg u) hu 2) zero_le_one
        _ = 1 := one_smul ℝ 1
    have hconj := star_right_conjugate_le_conjugate huu A
    rw [hA_sa.star_eq, mul_one] at hconj
    have hsq : star (u * A) * (u * A) ≤ A * A := by
      simpa [star_mul, hA_sa.star_eq, mul_assoc] using hconj
    have hsqrt := CFC.rpow_le_rpow (p := (1 / 2 : ℝ)) ⟨by positivity, by norm_num⟩ hsq
    have h1 : (star (u * A) * (u * A)) ^ (1 / 2 : ℝ) = CFC.abs (u * A) := by
      have hn : ((2 : ℕ) : ℝ) = 2 := by norm_num
      rw [← CFC.abs_mul_abs (u * A), ← sq, ← CFC.rpow_natCast (CFC.abs (u * A)) 2
          (CFC.abs_nonneg _), hn,
        CFC.rpow_rpow_of_exponent_nonneg _ 2 (1 / 2) zero_le_two (by positivity)
          (CFC.abs_nonneg _)]
      norm_num
      exact CFC.rpow_one _ (CFC.abs_nonneg _)
    have h2 : (A * A) ^ (1 / 2 : ℝ) = A := by
      have hn : ((2 : ℕ) : ℝ) = 2 := by norm_num
      rw [← sq, ← CFC.rpow_natCast A 2 hA_nn, hn,
        CFC.rpow_rpow_of_exponent_nonneg A 2 (1 / 2) zero_le_two (by positivity) hA_nn]
      norm_num
      exact CFC.rpow_one A hA_nn
    rwa [h1, h2] at hsqrt
  calc ncLpRaw τ r' (u * A)
      = ncLpRaw τ r' (CFC.abs (u * A)) := (ncLpRaw_abs τ r' _).symm
    _ ≤ ncLpRaw τ r' A := ncLpRaw_mono_of_nonneg hτ hr'_ge1 (CFC.abs_nonneg _) habs_le
    _ = (ncLpRaw τ r z) ^ (r - 1) := by
        dsimp [A]
        rw [ncLpRaw_of_pos τ hr'_pos, CFC.abs_of_nonneg _ hA_nn,
          CFC.rpow_rpow_of_exponent_nonneg (CFC.abs z) (r - 1) r' hr1_pos.le hr'_pos.le
            (CFC.abs_nonneg z),
          hmul_eq, hinv_eq, ncLpRaw_of_pos τ hr_pos,
          ← Real.rpow_mul (re_trace_rpow_nonneg τ (CFC.abs_nonneg z) r)]
        congr 1; ring

/-- **Minkowski's triangle inequality** on `M` for `1 ≤ r < ∞`:
`ncLpRaw τ r (x + y) ≤ ncLpRaw τ r x + ncLpRaw τ r y`. -/
theorem ncLpRaw_add_le {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ} (hτ : IsTracialMap τ)
    {r : ℝ} (hr : 1 ≤ r) (x y : M) :
    ncLpRaw τ r (x + y) ≤ ncLpRaw τ r x + ncLpRaw τ r y := by
  set z : M := x + y
  rcases hr.eq_or_lt with rfl | hr_gt
  · set u : M := star (polarElem z)
    have hu_norm : ‖u‖ ≤ 1 := by rw [norm_star]; exact norm_polarElem_le_one z
    have huz : u * z = CFC.abs z := star_polarElem_mul_self z
    calc ncLpRaw τ 1 z
        = (τ (u * (x + y))).re := by rw [ncLpRaw_one_eq, ← huz]
      _ = (τ (u * x)).re + (τ (u * y)).re := by rw [mul_add, map_add, add_re]
      _ ≤ ‖τ (u * x)‖ + ‖τ (u * y)‖ := add_le_add (Complex.re_le_norm _) (Complex.re_le_norm _)
      _ ≤ ‖u‖ * ncLpRaw τ 1 x + ‖u‖ * ncLpRaw τ 1 y :=
          add_le_add (norm_trace_mul_le_norm_mul_ncLpRaw_one hτ u x)
            (norm_trace_mul_le_norm_mul_ncLpRaw_one hτ u y)
      _ ≤ 1 * ncLpRaw τ 1 x + 1 * ncLpRaw τ 1 y :=
          add_le_add (mul_le_mul_of_nonneg_right hu_norm (ncLpRaw_nonneg τ 1 x))
            (mul_le_mul_of_nonneg_right hu_norm (ncLpRaw_nonneg τ 1 y))
      _ = ncLpRaw τ 1 x + ncLpRaw τ 1 y := by ring
  · have hr_pos : 0 < r := zero_lt_one.trans hr_gt
    have hr1_pos : 0 < r - 1 := sub_pos.mpr hr_gt
    set r' : ℝ := r / (r - 1)
    have hrr' : 1 / r + 1 / r' = 1 := by
      dsimp [r']; field_simp [hr_pos.ne', hr1_pos.ne']; ring
    set w : M := (CFC.abs z) ^ (r - 1) * star (polarElem z)
    have hwz : w * z = (CFC.abs z) ^ r := by
      dsimp [w]
      rw [mul_assoc, star_polarElem_mul_self z]
      calc (CFC.abs z) ^ (r - 1) * CFC.abs z
          = (CFC.abs z) ^ (r - 1) * (CFC.abs z) ^ (1 : ℝ) := by
            rw [CFC.rpow_one _ (CFC.abs_nonneg z)]
        _ = (CFC.abs z) ^ r := by
            rw [← rpow_add_of_pos (CFC.abs_nonneg z) hr1_pos zero_lt_one, sub_add_cancel]
    have hw_r' : ncLpRaw τ r' w ≤ (ncLpRaw τ r z) ^ (r - 1) :=
      ncLpRaw_rpow_mul_star_polar_le hτ hr_gt hrr' z (polarElem z) (norm_polarElem_le_one z)
    have hpow_le : (ncLpRaw τ r z) ^ r ≤
        (ncLpRaw τ r z) ^ (r - 1) * (ncLpRaw τ r x + ncLpRaw τ r y) := by
      calc (ncLpRaw τ r z) ^ r
          = (τ (w * (x + y))).re := by rw [ncLpRaw_rpow_eq_re_trace τ hr_pos z, ← hwz]
        _ = (τ (w * x)).re + (τ (w * y)).re := by rw [mul_add, map_add, add_re]
        _ ≤ ‖τ (w * x)‖ + ‖τ (w * y)‖ := add_le_add (Complex.re_le_norm _) (Complex.re_le_norm _)
        _ ≤ ncLpRaw τ r' w * ncLpRaw τ r x + ncLpRaw τ r' w * ncLpRaw τ r y :=
            add_le_add (norm_trace_mul_le_ncLpRaw hτ hr_gt hrr' w x)
              (norm_trace_mul_le_ncLpRaw hτ hr_gt hrr' w y)
        _ = ncLpRaw τ r' w * (ncLpRaw τ r x + ncLpRaw τ r y) := by ring
        _ ≤ (ncLpRaw τ r z) ^ (r - 1) * (ncLpRaw τ r x + ncLpRaw τ r y) :=
            mul_le_mul_of_nonneg_right hw_r'
              (add_nonneg (ncLpRaw_nonneg τ r x) (ncLpRaw_nonneg τ r y))
    by_cases hz0 : ncLpRaw τ r z = 0
    · rw [hz0]; exact add_nonneg (ncLpRaw_nonneg τ r x) (ncLpRaw_nonneg τ r y)
    · have hz_pos : 0 < ncLpRaw τ r z :=
        lt_of_le_of_ne (ncLpRaw_nonneg τ r z) (Ne.symm hz0)
      have hz_r1_pos : 0 < (ncLpRaw τ r z) ^ (r - 1) := Real.rpow_pos_of_pos hz_pos _
      have hlhs : (ncLpRaw τ r z) ^ r = (ncLpRaw τ r z) ^ (r - 1) * ncLpRaw τ r z := by
        rw [← Real.rpow_add_one hz_pos.ne', sub_add_cancel]
      rw [hlhs] at hpow_le
      exact le_of_mul_le_mul_left hpow_le hz_r1_pos

private lemma ncLpRaw_mul_le_left_of_le_two {M : VonNeumannAlgebra H} (τ : M →ₚ[ℂ] ℂ)
    {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 2) (a x : M) :
    ncLpRaw τ r (a * x) ≤ ‖a‖ * ncLpRaw τ r x := by
  have hax_sq : star (a * x) * (a * x) ≤ (‖a‖ ^ 2) • (star x * x) := by
    have haa : star a * a ≤ (‖a‖ ^ 2) • (1 : M) := by
      calc star a * a ≤ ‖star a * a‖ • (1 : M) := le_norm_smul_one (star_mul_self_nonneg a)
        _ = (‖a‖ ^ 2) • (1 : M) := by rw [CStarRing.norm_star_mul_self, sq]
    have hconj := star_left_conjugate_le_conjugate haa x
    simpa [star_mul, mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc] using hconj
  have hlh := CFC.rpow_le_rpow (p := r / 2) ⟨by positivity, by linarith⟩ hax_sq
  have habs_pow (c : M) : (star c * c) ^ (r / 2) = (CFC.abs c) ^ r := by
    lift r to ℝ≥0 using hr.le
    have hr_nn : 0 < r := by exact_mod_cast hr
    have hr2_nn : 0 < r / 2 := by exact_mod_cast half_pos hr
    rw [← CFC.nnrpow_eq_rpow hr_nn, ← show ((r / 2 : ℝ≥0) : ℝ) = (r : ℝ) / 2 by
      rw [NNReal.coe_div]; rfl, ← CFC.nnrpow_eq_rpow hr2_nn, ← CFC.abs_nnrpow]
  rw [habs_pow (a * x), rpow_smul_of_nonneg (sq_nonneg ‖a‖) (star_mul_self_nonneg x) (half_pos hr),
    habs_pow x, show (‖a‖ ^ 2) ^ (r / 2) = ‖a‖ ^ r by
      rw [← Real.rpow_natCast ‖a‖ 2, ← Real.rpow_mul (norm_nonneg a)]
      congr 1; ring] at hlh
  have hm := (Complex.le_def.mp (OrderHomClass.mono τ hlh)).1
  rw [show ((‖a‖ ^ r : ℝ) • (CFC.abs x) ^ r) = (((‖a‖ ^ r : ℝ) : ℂ) • (CFC.abs x) ^ r) by
    rw [Complex.coe_smul], map_smul, smul_eq_mul, re_ofReal_mul] at hm
  rw [ncLpRaw_of_pos τ hr, ncLpRaw_of_pos τ hr]
  calc (τ ((CFC.abs (a * x)) ^ r)).re ^ (1 / r)
      ≤ (‖a‖ ^ r * (τ ((CFC.abs x) ^ r)).re) ^ (1 / r) :=
        Real.rpow_le_rpow (re_trace_rpow_nonneg τ (CFC.abs_nonneg _) r) hm
          (one_div_nonneg.mpr hr.le)
    _ = ‖a‖ * (τ ((CFC.abs x) ^ r)).re ^ (1 / r) := by
        rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg a) r)
          (re_trace_rpow_nonneg τ (CFC.abs_nonneg x) r),
          ← Real.rpow_mul (norm_nonneg a), mul_one_div_cancel hr.ne', Real.rpow_one]

/-- Left ideal inequality `ncLpRaw τ r (a * x) ≤ ‖a‖ * ncLpRaw τ r x` for all `r > 0`. -/
theorem ncLpRaw_mul_le_left {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ} (hτ : IsTracialMap τ)
    (r : ℝ) (a x : M) :
    ncLpRaw τ r (a * x) ≤ ‖a‖ * ncLpRaw τ r x := by
  by_cases hr : 0 < r; swap
  · simp [not_lt.mp hr]
  rcases le_or_gt r 2 with hr2 | h2r
  · exact ncLpRaw_mul_le_left_of_le_two τ hr hr2 a x
  · have hr_gt : 1 < r := by linarith
    have hr1_pos : 0 < r - 1 := sub_pos.mpr hr_gt
    set z : M := a * x
    set r' : ℝ := r / (r - 1)
    have hrr' : 1 / r + 1 / r' = 1 := by
      dsimp [r']; field_simp [hr.ne', hr1_pos.ne']; ring
    set w : M := (CFC.abs z) ^ (r - 1) * star (polarElem z)
    have hwz : w * z = (CFC.abs z) ^ r := by
      dsimp [w]
      rw [mul_assoc, star_polarElem_mul_self z]
      calc (CFC.abs z) ^ (r - 1) * CFC.abs z
          = (CFC.abs z) ^ (r - 1) * (CFC.abs z) ^ (1 : ℝ) := by
            rw [CFC.rpow_one _ (CFC.abs_nonneg z)]
        _ = (CFC.abs z) ^ r := by
            rw [← rpow_add_of_pos (CFC.abs_nonneg z) hr1_pos zero_lt_one, sub_add_cancel]
    have hr'_pos : 0 < r' := div_pos hr hr1_pos
    have hr'_lt2 : r' ≤ 2 := by dsimp [r']; rw [div_le_iff₀ hr1_pos]; linarith
    have hw_r' : ncLpRaw τ r' w ≤ (ncLpRaw τ r z) ^ (r - 1) :=
      ncLpRaw_rpow_mul_star_polar_le hτ hr_gt hrr' z (polarElem z) (norm_polarElem_le_one z)
    have hwa_le : ncLpRaw τ r' (w * a) ≤ ‖a‖ * ncLpRaw τ r' w := by
      rw [← ncLpRaw_star hτ r' (w * a), star_mul]
      simpa [norm_star, ncLpRaw_star hτ r' w] using
        ncLpRaw_mul_le_left_of_le_two τ hr'_pos hr'_lt2 (star a) (star w)
    have hpow_le : (ncLpRaw τ r z) ^ r ≤ (ncLpRaw τ r z) ^ (r - 1) * (‖a‖ * ncLpRaw τ r x) := by
      have hwz' : (w * a) * x = (CFC.abs z) ^ r := by rw [mul_assoc]; exact hwz
      calc (ncLpRaw τ r z) ^ r
          = (τ ((w * a) * x)).re := by rw [ncLpRaw_rpow_eq_re_trace τ hr z, ← hwz']
        _ ≤ ‖τ ((w * a) * x)‖ := Complex.re_le_norm _
        _ ≤ ncLpRaw τ r' (w * a) * ncLpRaw τ r x :=
            norm_trace_mul_le_ncLpRaw hτ hr_gt hrr' (w * a) x
        _ ≤ (‖a‖ * ncLpRaw τ r' w) * ncLpRaw τ r x :=
            mul_le_mul_of_nonneg_right hwa_le (ncLpRaw_nonneg τ r x)
        _ ≤ (‖a‖ * (ncLpRaw τ r z) ^ (r - 1)) * ncLpRaw τ r x :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw_r' (norm_nonneg a))
              (ncLpRaw_nonneg τ r x)
        _ = (ncLpRaw τ r z) ^ (r - 1) * (‖a‖ * ncLpRaw τ r x) := by ring
    by_cases hz0 : ncLpRaw τ r z = 0
    · rw [hz0]; exact mul_nonneg (norm_nonneg a) (ncLpRaw_nonneg τ r x)
    · have hz_pos : 0 < ncLpRaw τ r z :=
        lt_of_le_of_ne (ncLpRaw_nonneg τ r z) (Ne.symm hz0)
      have hz_r1_pos : 0 < (ncLpRaw τ r z) ^ (r - 1) := Real.rpow_pos_of_pos hz_pos _
      have hlhs : (ncLpRaw τ r z) ^ r = (ncLpRaw τ r z) ^ (r - 1) * ncLpRaw τ r z := by
        rw [← Real.rpow_add_one hz_pos.ne', sub_add_cancel]
      rw [hlhs] at hpow_le
      exact le_of_mul_le_mul_left hpow_le hz_r1_pos

/-- Right ideal inequality `ncLpRaw τ r (x * b) ≤ ncLpRaw τ r x * ‖b‖` for all `r > 0`. -/
theorem ncLpRaw_mul_le_right {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ} (hτ : IsTracialMap τ)
    (r : ℝ) (x b : M) :
    ncLpRaw τ r (x * b) ≤ ncLpRaw τ r x * ‖b‖ := by
  calc ncLpRaw τ r (x * b)
      = ncLpRaw τ r (star b * star x) := by rw [← ncLpRaw_star hτ r (x * b), star_mul]
    _ ≤ ‖star b‖ * ncLpRaw τ r (star x) := ncLpRaw_mul_le_left hτ r (star b) (star x)
    _ = ncLpRaw τ r x * ‖b‖ := by rw [norm_star, ncLpRaw_star hτ r x, mul_comm]

/-- Two-sided ideal inequality `ncLpRaw τ r (a * x * b) ≤ ‖a‖ * ncLpRaw τ r x * ‖b‖`. -/
theorem ncLpRaw_mul_mul_le {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ} (hτ : IsTracialMap τ)
    (r : ℝ) (a x b : M) :
    ncLpRaw τ r (a * x * b) ≤ ‖a‖ * ncLpRaw τ r x * ‖b‖ :=
  (ncLpRaw_mul_le_right hτ r (a * x) b).trans
    (mul_le_mul_of_nonneg_right (ncLpRaw_mul_le_left hτ r a x) (norm_nonneg b))

/-- Exponent inclusion bound: for `0 < r₁ ≤ r₂`,
`ncLpRaw τ r₁ x ≤ (τ 1).re ^ (1 / r₁ - 1 / r₂) * ncLpRaw τ r₂ x`. -/
theorem ncLpRaw_le_of_le_exponent {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : IsTracialMap τ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (x : M) :
    ncLpRaw τ r₁ x ≤ (τ 1).re ^ (1 / r₁ - 1 / r₂) * ncLpRaw τ r₂ x := by
  rcases hr₁₂.eq_or_lt with rfl | hlt
  · simp
  · have hr₂ : 0 < r₂ := hr₁.trans hlt
    set p : ℝ := r₂ / r₁
    have hp_gt : 1 < p := (one_lt_div hr₁).mpr hlt
    have hp1_pos : 0 < p - 1 := sub_pos.mpr hp_gt
    set p' : ℝ := p / (p - 1)
    have hpp' : 1 / p + 1 / p' = 1 := by
      dsimp [p']; field_simp [(zero_lt_one.trans hp_gt).ne', hp1_pos.ne']; ring
    have hp'_pos : 0 < p' := div_pos (zero_lt_one.trans hp_gt) hp1_pos
    have hinv_p' : 1 / p' = 1 - r₁ / r₂ := by
      have : 1 / p' = 1 - 1 / p := by linarith
      rw [this]; dsimp [p]; rw [one_div_div]
    have hhold := norm_trace_mul_le_ncLpRaw hτ hp_gt hpp' 1 ((CFC.abs x) ^ r₁)
    rw [one_mul, ncLpRaw_unit τ hp'_pos, ncLpRaw_of_pos τ (zero_lt_one.trans hp_gt),
      CFC.abs_of_nonneg _ (CFC.rpow_nonneg (a := CFC.abs x)),
      CFC.rpow_rpow_of_exponent_nonneg (CFC.abs x) r₁ p hr₁.le (zero_lt_one.trans hp_gt).le
        (CFC.abs_nonneg x),
      show r₁ * p = r₂ by dsimp [p]; field_simp [hr₁.ne']] at hhold
    have hre_le : (τ ((CFC.abs x) ^ r₁)).re ≤
        (τ 1).re ^ (1 - r₁ / r₂) * (τ ((CFC.abs x) ^ r₂)).re ^ (r₁ / r₂) := by
      have h1 : 1 / p = r₁ / r₂ := by dsimp [p]; rw [one_div_div]
      rw [hinv_p', h1] at hhold
      exact (Complex.re_le_norm _).trans hhold
    have htr1_nn : 0 ≤ (τ 1).re := (Complex.le_def.mp (τ.map_nonneg zero_le_one)).1
    have hpow := Real.rpow_le_rpow (re_trace_rpow_nonneg τ (CFC.abs_nonneg x) r₁) hre_le
      (one_div_nonneg.mpr hr₁.le)
    rw [ncLpRaw_of_pos τ hr₁, ncLpRaw_of_pos τ hr₂]
    refine hpow.trans_eq ?_
    rw [Real.mul_rpow (Real.rpow_nonneg htr1_nn _)
        (Real.rpow_nonneg (re_trace_rpow_nonneg τ (CFC.abs_nonneg x) r₂) _),
      ← Real.rpow_mul htr1_nn,
      ← Real.rpow_mul (re_trace_rpow_nonneg τ (CFC.abs_nonneg x) r₂)]
    have he1 : (1 - r₁ / r₂) * (1 / r₁) = 1 / r₁ - 1 / r₂ := by
      field_simp [hr₁.ne', hr₂.ne']
    have he2 : r₁ / r₂ * (1 / r₁) = 1 / r₂ := by
      field_simp [hr₁.ne', hr₂.ne']
    rw [he1, he2]

end RawFunctional
/-! ### Section 5: Noncommutative $L_r$ seminorm, Banach completion, involution, and inclusions -/
section BanachCompletion
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
/-- The **noncommutative $L_r$-seminorm** on `M` associated with a finite positive trace `τ` for
`1 ≤ r < ∞`. -/
def ncLpSeminorm {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ} (hτ : IsTracialMap τ)
    (r : ℝ) (hr : 1 ≤ r) : Seminorm ℂ M where
  toFun := ncLpRaw τ r
  map_zero' := ncLpRaw_zero τ r
  add_le' := ncLpRaw_add_le hτ hr
  neg' := ncLpRaw_neg τ r
  smul' := ncLpRaw_smul τ r

@[simp, grind =]
theorem ncLpSeminorm_apply {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ} (hτ : IsTracialMap τ)
    (r : ℝ) (hr : 1 ≤ r) (x : M) :
    ncLpSeminorm hτ r hr x = ncLpRaw τ r x := by
  rw [ncLpSeminorm]; rfl

theorem continuous_ncLpSeminorm {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ} (hτ : IsTracialMap τ)
    (r : ℝ) (hr : 1 ≤ r) :
    Continuous (ncLpSeminorm hτ r hr) := by
  let C : ℝ≥0 := ⟨(τ 1).re ^ (1 / r),
    Real.rpow_nonneg ((Complex.le_def.mp (τ.map_nonneg zero_le_one)).1) _⟩
  have hq_eq : (⇑(C • normSeminorm ℂ M) : M → ℝ) = fun x : M ↦ (C : ℝ) * ‖x‖ := by
    ext x
    simp [NNReal.smul_def]
  have hq : Continuous ((C • normSeminorm ℂ M : Seminorm ℂ M)) := by
    rw [hq_eq]
    exact continuous_const.mul continuous_norm
  refine Seminorm.continuous_of_le hq fun x ↦ ?_
  change ncLpSeminorm hτ r hr x ≤ (C • normSeminorm ℂ M) x
  rw [ncLpSeminorm_apply, congrFun hq_eq x]
  exact ncLpRaw_le_rpow_trace_one_mul_norm τ (zero_lt_one.trans_le hr) x

/-- Non-degenerate witness on $\mathcal{B}(\mathbb{C}^2)$: there exist a faithful tracial state
`τ` on $\mathcal{B}(\mathbb{C}^2)$ and a nonzero positive operator `b` with
`ncLpRaw τ 2 b = (2⁻¹ : ℝ) ^ (1 / 2 : ℝ)` and `0 < ncLpRaw τ 1 b`. -/
theorem exists_ncLpRaw_fin_two :
    ∃ (τ : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) →ₚ[ℂ] ℂ)
      (b : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))),
      τ.IsTracialState ∧ τ.IsFaithful ∧ IsTracialMap τ ∧ b ≠ 0 ∧
        0 < ncLpRaw τ 1 b ∧ ncLpRaw τ 2 b = (2⁻¹ : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨⟨τ, _, b, hτ_tr, hτ_faith, hb_nn, _, _, _, _, _, hτb2, _⟩, -⟩ :=
    exists_nonneg_le_not_sq_le_and_trace_sq_le
  have hb_ne : b ≠ 0 := by
    intro hb0
    rw [hb0, zero_pow two_ne_zero, map_zero] at hτb2
    norm_num at hτb2
  have hb1_pos : 0 < ncLpRaw τ 1 b :=
    lt_of_le_of_ne (ncLpRaw_nonneg τ 1 b)
      (Ne.symm ((ncLpRaw_eq_zero_iff hτ_faith zero_lt_one b).not.mpr hb_ne))
  have hb2_eq : ncLpRaw τ 2 b = (2⁻¹ : ℝ) ^ (1 / 2 : ℝ) := by
    have hn : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [ncLpRaw_of_pos τ zero_lt_two, CFC.abs_of_nonneg b hb_nn, ← hn,
      CFC.rpow_natCast b 2 hb_nn, hn, hτb2]
    norm_num
  exact ⟨τ, b, hτ_tr, hτ_faith, hτ_tr.isTracialMap, hb_ne, hb1_pos, hb2_eq⟩

end BanachCompletion

end VonNeumannAlgebra

