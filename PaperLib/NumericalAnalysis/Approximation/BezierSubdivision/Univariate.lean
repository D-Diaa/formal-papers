module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.RingTheory.Polynomial.Bernstein
public import Mathlib.Topology.Algebra.Polynomial

import Mathlib.Order.Interval.Set.Infinite

/-!
# Univariate Bézier Curves, Polar Forms, and de Casteljau Restriction

Algebraic, geometric, and analytic foundations of univariate Bézier curves, symmetric multi-affine
polar forms (blossoms), affine interval restrictions, and de Casteljau evaluation over real vector
spaces:

- **Curves and polar weights**: `PaperLib.Bezier.curve`, `PaperLib.Bezier.polarPhi`,
  `PaperLib.Bezier.polarWeight`, `PaperLib.Bezier.polarForm`, linearity, continuity, partition of
  unity (`PaperLib.Bezier.sum_polarWeight_eq_one`), and `[0, 1]^m` nonnegativity
  (`PaperLib.Bezier.polarWeight_nonneg`).
- **Interval restriction and de Casteljau**: `PaperLib.Bezier.endpointPolarArg`,
  `PaperLib.Bezier.restrictInterval`, `PaperLib.Bezier.restrictIntervalLinearMap`,
  `PaperLib.Bezier.deCasteljauStep`, and `PaperLib.Bezier.deCasteljauEval`.
- **Bernstein uniqueness and structure theorem**:
  `PaperLib.Bezier.linearIndependent_bernsteinPolynomial`, `PaperLib.Bezier.curve_eqOn_Icc_iff`,
  `PaperLib.Bezier.matrixMap`, `PaperLib.Bezier.matrixMap_eq_of_eq`, symmetry, multi-affinity,
  diagonal and `[0, 1]` corner recovery, convex-hull and scalar extremum bounds, de Casteljau
  recurrence, and interval reparametrization and functoriality.

## Main definitions

- `PaperLib.Bezier.curve`, `PaperLib.Bezier.polarPhi`, `PaperLib.Bezier.polarWeight`,
  `PaperLib.Bezier.polarForm`
- `PaperLib.Bezier.endpointPolarArg`, `PaperLib.Bezier.restrictInterval`,
  `PaperLib.Bezier.restrictIntervalLinearMap`
- `PaperLib.Bezier.deCasteljauStep`, `PaperLib.Bezier.deCasteljauEval`,
  `PaperLib.Bezier.matrixMap`

## Main results

- `PaperLib.Bezier.curve_zero`, `PaperLib.Bezier.curve_one`, `PaperLib.Bezier.curve_const`,
  `PaperLib.Bezier.map_curve`, `PaperLib.Bezier.curve_add`, `PaperLib.Bezier.curve_smul`,
  `PaperLib.Bezier.continuous_curve`
- `PaperLib.Bezier.sum_polarWeight_eq_one`, `PaperLib.Bezier.polarWeight_nonneg`,
  `PaperLib.Bezier.map_polarForm`, `PaperLib.Bezier.continuous_polarForm`,
  `PaperLib.Bezier.map_restrictInterval`, `PaperLib.Bezier.restrictIntervalLinearMap_apply`
- `PaperLib.Bezier.deCasteljauEval_zero`, `PaperLib.Bezier.deCasteljauEval_succ`,
  `PaperLib.Bezier.linearIndependent_bernsteinPolynomial`, `PaperLib.Bezier.curve_eqOn_Icc_iff`,
  `PaperLib.Bezier.matrixMap_eq_of_eq`
- `PaperLib.Bezier.polarForm_comp_perm`, `PaperLib.Bezier.polarForm_update_affine`,
  `PaperLib.Bezier.polarForm_const_diag`, `PaperLib.Bezier.polarForm_endpointPolarArg_zero_one`,
  `PaperLib.Bezier.restrictInterval_zero_one`, `PaperLib.Bezier.polarForm_mem_convexHull`,
  `PaperLib.Bezier.min_le_polarForm`, `PaperLib.Bezier.polarForm_le_max`,
  `PaperLib.Bezier.polarForm_deCasteljauStep`, `PaperLib.Bezier.deCasteljauEval_eq_polarForm`,
  `PaperLib.Bezier.curve_restrictInterval`, `PaperLib.Bezier.restrictInterval_restrictInterval`

## References

- L. Ramshaw, *Blossoms are polar forms*, Computer Aided Geometric Design **6** (1989), 323–358.
  DOI: `10.1016/0167-8396(89)90032-0`.
- R. T. Farouki, *The Bernstein polynomial basis: A centennial retrospective*, Computer Aided
  Geometric Design **29** (2012), 379–419. DOI: `10.1016/j.cagd.2012.03.001`.
- C. de Boor, *A Practical Guide to Splines*, Applied Mathematical Sciences **27**, Springer,
  1978. DOI: `10.1007/978-1-4612-6333-3`.
- R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren der mathematischen
  Wissenschaften **303**, Springer, 1993. DOI: `10.1007/978-3-662-02888-9`.
-/

public section

namespace PaperLib.Bezier

section Curve

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Univariate Bézier curve $\mathcal{P}_c(t) = \sum_{r=0}^m B_r^m(t) c_r$ for a control tuple
`c : Fin (m + 1) → E`. -/
noncomputable def curve {m : ℕ} (c : Fin (m + 1) → E) (t : ℝ) : E :=
  ∑ r : Fin (m + 1), (bernsteinPolynomial ℝ m r.val).eval t • c r

/-- Definitional unfolding of `PaperLib.Bezier.curve`. -/
theorem curve_def {m : ℕ} (c : Fin (m + 1) → E) :
    curve c = fun t ↦ ∑ r : Fin (m + 1), (bernsteinPolynomial ℝ m r.val).eval t • c r := by rfl

@[simp, grind =]
theorem curve_apply {m : ℕ} (c : Fin (m + 1) → E) (t : ℝ) :
    curve c t = ∑ r : Fin (m + 1), (bernsteinPolynomial ℝ m r.val).eval t • c r := by rfl

/-- Left-endpoint interpolation $\mathcal{P}_c(0) = c_0$. -/
theorem curve_zero {m : ℕ} (c : Fin (m + 1) → E) : curve c 0 = c 0 := by
  rw [curve_apply]
  refine (Finset.sum_eq_single 0 (fun r _ hr ↦ ?_) (fun h ↦ absurd (Finset.mem_univ 0) h)).trans
    (by simp [bernsteinPolynomial.eval_at_0])
  have hne : r.val ≠ 0 := fun h ↦ hr (Fin.ext h)
  simp [bernsteinPolynomial.eval_at_0, hne]

/-- Right-endpoint interpolation $\mathcal{P}_c(1) = c_m$. -/
theorem curve_one {m : ℕ} (c : Fin (m + 1) → E) : curve c 1 = c (Fin.last m) := by
  rw [curve_apply]
  refine (Finset.sum_eq_single (Fin.last m) (fun r _ hr ↦ ?_)
    (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp [bernsteinPolynomial.eval_at_1])
  have hne : r.val ≠ m := fun h ↦ hr (Fin.ext (by simpa [Fin.val_last] using h))
  simp [bernsteinPolynomial.eval_at_1, hne]

/-- Constant control tuples produce constant Bézier curves. -/
theorem curve_const {m : ℕ} (x : E) (t : ℝ) : curve (fun _ : Fin (m + 1) ↦ x) t = x := by
  rw [curve_apply, ← Finset.sum_smul, ← Polynomial.eval_finsetSum,
    Fin.sum_univ_eq_sum_range (fun r ↦ bernsteinPolynomial ℝ m r),
    bernsteinPolynomial.sum, Polynomial.eval_one, one_smul]

/-- Linear maps commute with `PaperLib.Bezier.curve` via post-composition on control points. -/
theorem map_curve {F : Type*} [AddCommMonoid F] [Module ℝ F] (f : E →ₗ[ℝ] F) {m : ℕ}
    (c : Fin (m + 1) → E) (t : ℝ) :
    f (curve c t) = curve (f ∘ c) t := by
  simp only [curve_apply, map_sum, map_smul, Function.comp_apply]

/-- Pointwise addition of control tuples corresponds to pointwise addition of Bézier curves. -/
theorem curve_add {m : ℕ} (c₁ c₂ : Fin (m + 1) → E) (t : ℝ) :
    curve (c₁ + c₂) t = curve c₁ t + curve c₂ t := by
  simp only [curve_apply, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- Scalar multiplication of a control tuple scales the Bézier curve pointwise. -/
theorem curve_smul {m : ℕ} (a : ℝ) (c : Fin (m + 1) → E) (t : ℝ) :
    curve (a • c) t = a • curve c t := by
  simp only [curve_apply, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [smul_comm]

/-- Continuity of a univariate Bézier curve in any topological real vector space. -/
theorem continuous_curve [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {m : ℕ} (c : Fin (m + 1) → E) :
    Continuous (curve c) := by
  rw [curve_def]
  exact continuous_finsetSum Finset.univ fun r _ ↦
    (bernsteinPolynomial ℝ m r.val).continuous.smul continuous_const

end Curve

section PolarWeights

/-- Elementary affine coordinate factor $\phi_S(i, \tau)$ equal to $\tau$ if $i \in S$ and
$1 - \tau$ if $i \notin S$. -/
noncomputable def polarPhi {m : ℕ} (S : Finset (Fin m)) (i : Fin m) (τ : ℝ) : ℝ :=
  if i ∈ S then τ else 1 - τ

/-- Definitional unfolding of `PaperLib.Bezier.polarPhi`. -/
theorem polarPhi_def {m : ℕ} (S : Finset (Fin m)) (i : Fin m) :
    polarPhi S i = fun τ ↦ if i ∈ S then τ else 1 - τ := by rfl

@[simp, grind =]
theorem polarPhi_apply {m : ℕ} (S : Finset (Fin m)) (i : Fin m) (τ : ℝ) :
    polarPhi S i τ = if i ∈ S then τ else 1 - τ := by rfl

private lemma polarPhi_affine {m : ℕ} (S : Finset (Fin m)) (i : Fin m) (lam x y : ℝ) :
    polarPhi S i ((1 - lam) * x + lam * y) =
      (1 - lam) * polarPhi S i x + lam * polarPhi S i y := by
  by_cases hi : i ∈ S <;> simp [polarPhi_apply, hi]; ring

/-- Elementary multi-affine polar weight $\omega_S(u) = \prod_{i=0}^{m-1} \phi_S(i, u_i)$. -/
noncomputable def polarWeight {m : ℕ} (S : Finset (Fin m)) (u : Fin m → ℝ) : ℝ :=
  ∏ i : Fin m, polarPhi S i (u i)

/-- Definitional unfolding of `PaperLib.Bezier.polarWeight`. -/
theorem polarWeight_def {m : ℕ} (S : Finset (Fin m)) :
    polarWeight S = fun u ↦ ∏ i : Fin m, polarPhi S i (u i) := by rfl

@[simp, grind =]
theorem polarWeight_apply {m : ℕ} (S : Finset (Fin m)) (u : Fin m → ℝ) :
    polarWeight S u = ∏ i : Fin m, polarPhi S i (u i) := by rfl

/-- Partition of unity $\sum_{S \subseteq \{0, \dots, m - 1\}} \omega_S(u) = 1$ for all
$u \in \mathbb{R}^m$. -/
theorem sum_polarWeight_eq_one {m : ℕ} (u : Fin m → ℝ) :
    ∑ S : Finset (Fin m), polarWeight S u = 1 := by
  have hprod : ∏ i : Fin m, (u i + (1 - u i)) = 1 := by simp
  rw [← hprod, Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hs1 : Finset.univ.filter (fun i : Fin m ↦ i ∈ S) = S := by ext i; simp
  have hs2 : Finset.univ.filter (fun i : Fin m ↦ i ∉ S) = Finset.univ \ S := by
    ext i; simp [Finset.mem_sdiff]
  rw [polarWeight_apply, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S), hs1, hs2]
  congr 1
  · exact Finset.prod_congr rfl fun i hi ↦ by simp [polarPhi_apply, hi]
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hi
    simp [polarPhi_apply, hi]

/-- Nonnegativity of polar weights $\omega_S(u) \ge 0$ whenever $u \in [0, 1]^m$. -/
theorem polarWeight_nonneg {m : ℕ} (S : Finset (Fin m)) {u : Fin m → ℝ}
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ polarWeight S u := by
  rw [polarWeight_apply]
  refine Finset.prod_nonneg fun i _ ↦ ?_
  by_cases hi : i ∈ S
  · simp [polarPhi_apply, hi, (hu i).1]
  · simp [polarPhi_apply, hi, sub_nonneg.mpr (hu i).2]

end PolarWeights

section PolarForm

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Univariate polar form (blossom) $\mathcal{B}_c(u) = \sum_{S} \omega_S(u) c_{|S|}$. -/
noncomputable def polarForm {m : ℕ} (c : Fin (m + 1) → E) (u : Fin m → ℝ) : E :=
  ∑ S : Finset (Fin m), polarWeight S u •
    c ⟨S.card, Nat.lt_succ_of_le ((Finset.card_le_univ S).trans_eq (Fintype.card_fin m))⟩

/-- Definitional unfolding of `PaperLib.Bezier.polarForm`. -/
theorem polarForm_def {m : ℕ} (c : Fin (m + 1) → E) :
    polarForm c = fun u ↦ ∑ S : Finset (Fin m), polarWeight S u •
      c ⟨S.card, Nat.lt_succ_of_le ((Finset.card_le_univ S).trans_eq (Fintype.card_fin m))⟩ := by
  rfl

@[simp, grind =]
theorem polarForm_apply {m : ℕ} (c : Fin (m + 1) → E) (u : Fin m → ℝ) :
    polarForm c u = ∑ S : Finset (Fin m), polarWeight S u •
      c ⟨S.card, Nat.lt_succ_of_le ((Finset.card_le_univ S).trans_eq (Fintype.card_fin m))⟩ := by
  rfl

/-- Linear maps commute with `PaperLib.Bezier.polarForm` via post-composition on control points. -/
theorem map_polarForm {F : Type*} [AddCommMonoid F] [Module ℝ F] (f : E →ₗ[ℝ] F) {m : ℕ}
    (c : Fin (m + 1) → E) (u : Fin m → ℝ) :
    f (polarForm c u) = polarForm (f ∘ c) u := by
  simp only [polarForm_apply, map_sum, map_smul, Function.comp_apply]

/-- Continuity of the univariate polar form in any topological real vector space. -/
theorem continuous_polarForm [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {m : ℕ} (c : Fin (m + 1) → E) :
    Continuous (polarForm c) := by
  rw [polarForm_def]
  refine continuous_finsetSum Finset.univ fun S _ ↦ Continuous.smul ?_ continuous_const
  rw [polarWeight_def]
  refine continuous_finsetProd Finset.univ fun i _ ↦ ?_
  by_cases hi : i ∈ S
  · simp only [polarPhi_apply, hi, ↓reduceIte]
    exact continuous_apply i
  · simp only [polarPhi_apply, hi, ↓reduceIte]
    exact continuous_const.sub (continuous_apply i)

end PolarForm

section RestrictInterval

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Endpoint polar argument $\mathbf{u}^{[a,b]}_{m,r} \in \mathbb{R}^m$ placing $a$ in the first
$m - r$ coordinates and $b$ in the remaining $r$ coordinates. -/
noncomputable def endpointPolarArg (m : ℕ) (r : Fin (m + 1)) (a b : ℝ) (i : Fin m) : ℝ :=
  if i.val < m - r.val then a else b

/-- Definitional unfolding of `PaperLib.Bezier.endpointPolarArg`. -/
theorem endpointPolarArg_def (m : ℕ) (r : Fin (m + 1)) (a b : ℝ) :
    endpointPolarArg m r a b = fun i ↦ if i.val < m - r.val then a else b := by rfl

@[simp, grind =]
theorem endpointPolarArg_apply (m : ℕ) (r : Fin (m + 1)) (a b : ℝ) (i : Fin m) :
    endpointPolarArg m r a b i = if i.val < m - r.val then a else b := by rfl

/-- Affine interval restriction $c^{[a,b]}_r = \mathcal{B}_c(\mathbf{u}^{[a,b]}_{m,r})$. -/
noncomputable def restrictInterval {m : ℕ} (c : Fin (m + 1) → E) (a b : ℝ) (r : Fin (m + 1)) :
    E :=
  polarForm c (endpointPolarArg m r a b)

/-- Definitional unfolding of `PaperLib.Bezier.restrictInterval`. -/
theorem restrictInterval_def {m : ℕ} (c : Fin (m + 1) → E) (a b : ℝ) :
    restrictInterval c a b = fun r ↦ polarForm c (endpointPolarArg m r a b) := by rfl

@[simp, grind =]
theorem restrictInterval_apply {m : ℕ} (c : Fin (m + 1) → E) (a b : ℝ) (r : Fin (m + 1)) :
    restrictInterval c a b r = polarForm c (endpointPolarArg m r a b) := by rfl

/-- Linear maps commute with `PaperLib.Bezier.restrictInterval`. -/
theorem map_restrictInterval {F : Type*} [AddCommMonoid F] [Module ℝ F] (f : E →ₗ[ℝ] F) {m : ℕ}
    (c : Fin (m + 1) → E) (a b : ℝ) (r : Fin (m + 1)) :
    f (restrictInterval c a b r) = restrictInterval (f ∘ c) a b r := by
  rw [restrictInterval_apply, restrictInterval_apply, map_polarForm]

/-- Affine interval restriction bundled as an $\mathbb{R}$-linear endomorphism of
`Fin (m + 1) → E`. -/
noncomputable def restrictIntervalLinearMap {m : ℕ} (a b : ℝ) :
    (Fin (m + 1) → E) →ₗ[ℝ] (Fin (m + 1) → E) where
  toFun c := restrictInterval c a b
  map_add' c₁ c₂ := funext fun r ↦ by
    simp only [restrictInterval_apply, polarForm_apply, Pi.add_apply, smul_add,
      Finset.sum_add_distrib]
  map_smul' s c := funext fun r ↦ by
    simp only [restrictInterval_apply, polarForm_apply, Pi.smul_apply, Finset.smul_sum,
      RingHom.id_apply]
    exact Finset.sum_congr rfl fun S _ ↦ by rw [smul_comm]

@[simp, grind =]
theorem restrictIntervalLinearMap_apply {m : ℕ} (a b : ℝ) (c : Fin (m + 1) → E) :
    restrictIntervalLinearMap a b c = restrictInterval c a b := by rfl

end RestrictInterval

section DeCasteljau

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Elementary de Casteljau step $(\mathcal{C}_t(d))_r = (1 - t) d_r + t d_{r + 1}$. -/
noncomputable def deCasteljauStep {m : ℕ} (t : ℝ) (d : Fin (m + 2) → E) (r : Fin (m + 1)) : E :=
  (1 - t) • d r.castSucc + t • d r.succ

/-- Definitional unfolding of `PaperLib.Bezier.deCasteljauStep`. -/
theorem deCasteljauStep_def {m : ℕ} (t : ℝ) (d : Fin (m + 2) → E) :
    deCasteljauStep t d = fun r ↦ (1 - t) • d r.castSucc + t • d r.succ := by rfl

@[simp, grind =]
theorem deCasteljauStep_apply {m : ℕ} (t : ℝ) (d : Fin (m + 2) → E) (r : Fin (m + 1)) :
    deCasteljauStep t d r = (1 - t) • d r.castSucc + t • d r.succ := by rfl

/-- Iterated de Casteljau evaluation $\mathcal{C}^*_u(c) \in E$ for $u \in \mathbb{R}^m$ and
$c \in E^{m+1}$. -/
noncomputable def deCasteljauEval : ∀ {m : ℕ}, (Fin m → ℝ) → (Fin (m + 1) → E) → E
  | 0, _, c => c 0
  | _ + 1, u, d => deCasteljauEval (fun i ↦ u i.succ) (deCasteljauStep (u 0) d)

@[simp, grind =]
theorem deCasteljauEval_zero (u : Fin 0 → ℝ) (c : Fin 1 → E) :
    deCasteljauEval u c = c 0 := by rfl

@[simp, grind =]
theorem deCasteljauEval_succ {m : ℕ} (u : Fin (m + 1) → ℝ) (d : Fin (m + 2) → E) :
    deCasteljauEval u d =
      deCasteljauEval (fun i : Fin m ↦ u i.succ) (deCasteljauStep (u 0) d) := by rfl

end DeCasteljau

section Uniqueness

private theorem linearIndependent_bernsteinPolynomial_aux (m k : ℕ) (h : k ≤ m + 1) :
    LinearIndependent ℝ fun r : Fin k ↦ bernsteinPolynomial ℝ m r.val := by
  induction k with
  | zero => exact linearIndependent_empty_type
  | succ k ih =>
    apply linearIndependent_finSucc'.mpr
    refine ⟨ih (Nat.le_of_lt h), ?_⟩
    have hkm : k ≤ m := Nat.add_le_add_iff_right.mp h
    simp only [Fin.val_last, Fin.init_def]
    apply Submodule.notMem_span_of_apply_notMem_span_image
      (@Polynomial.derivative ℝ _ ^ (m - k))
    simp only [not_exists, not_and, Submodule.mem_map, Submodule.span_image _]
    intro p hp
    apply_fun Polynomial.eval (1 : ℝ)
    simp only [pow_apply_eq_iterate, ne_eq]
    suffices (Polynomial.derivative^[m - k] p).eval 1 = 0 by
      rw [this]
      exact (bernsteinPolynomial.iterate_derivative_at_1_ne_zero ℝ m k hkm).symm
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by simp [hx, hy])
      (fun a x _ hx ↦ by simp [hx]) hp
    rintro _ ⟨a, rfl⟩
    exact bernsteinPolynomial.iterate_derivative_at_1_eq_zero_of_lt ℝ m
      ((tsub_lt_tsub_iff_left_of_le hkm).mpr a.isLt)

/-- Real linear independence of the degree-$m$ Bernstein basis polynomials
$B_0^m, \dots, B_m^m \in \mathbb{R}[X]$. -/
theorem linearIndependent_bernsteinPolynomial (m : ℕ) :
    LinearIndependent ℝ (fun r : Fin (m + 1) ↦ bernsteinPolynomial ℝ m r.val) :=
  linearIndependent_bernsteinPolynomial_aux m (m + 1) le_rfl

/-- Two scalar Bézier curves of degree $m$ agree on $[0, 1]$ if and only if their control tuples
are equal. -/
theorem curve_eqOn_Icc_iff {m : ℕ} {c₁ c₂ : Fin (m + 1) → ℝ} :
    Set.EqOn (curve c₁) (curve c₂) (Set.Icc 0 1) ↔ c₁ = c₂ := by
  refine ⟨fun h ↦ funext fun r ↦ ?_, fun h ↦ by subst h; intro _ _; rfl⟩
  let P : Polynomial ℝ := ∑ j : Fin (m + 1), (c₁ j - c₂ j) • bernsteinPolynomial ℝ m j.val
  have hP0 : P = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot P ?_
    refine (Set.Icc_infinite zero_lt_one).mono fun t ht ↦ ?_
    change P.eval t = 0
    have hct := h ht
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul,
      sub_mul, Finset.sum_sub_distrib]
    simp only [curve_apply, smul_eq_mul] at hct
    rw [Finset.sum_congr rfl (fun j _ ↦ mul_comm (c₁ j) _),
      Finset.sum_congr rfl (fun j _ ↦ mul_comm (c₂ j) _), hct, sub_self]
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp (linearIndependent_bernsteinPolynomial m)
    (fun j ↦ c₁ j - c₂ j) hP0 r)

/-- Coefficientwise linear operator on $E$-valued control tuples induced by a scalar matrix
`M : Matrix ι κ ℝ`. -/
noncomputable def matrixMap {E : Type*} [AddCommMonoid E] [Module ℝ E] {ι κ : Type*} [Fintype κ]
    (M : Matrix ι κ ℝ) (c : κ → E) (i : ι) : E :=
  ∑ k : κ, M i k • c k

/-- Definitional unfolding of `PaperLib.Bezier.matrixMap`. -/
theorem matrixMap_def {E : Type*} [AddCommMonoid E] [Module ℝ E] {ι κ : Type*} [Fintype κ]
    (M : Matrix ι κ ℝ) (c : κ → E) :
    matrixMap M c = fun i ↦ ∑ k : κ, M i k • c k := by rfl

@[simp, grind =]
theorem matrixMap_apply {E : Type*} [AddCommMonoid E] [Module ℝ E] {ι κ : Type*} [Fintype κ]
    (M : Matrix ι κ ℝ) (c : κ → E) (i : ι) :
    matrixMap M c i = ∑ k : κ, M i k • c k := by rfl

/-- Equal scalar matrices induce identical coefficientwise operators on any real vector space
$E$. -/
theorem matrixMap_eq_of_eq {E : Type*} [AddCommMonoid E] [Module ℝ E] {ι κ : Type*} [Fintype κ]
    {M₁ M₂ : Matrix ι κ ℝ} (hM : M₁ = M₂) (c : κ → E) :
    matrixMap M₁ c = matrixMap M₂ c := by
  subst hM; rfl

end Uniqueness

section PolarFormProperties

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

private lemma card_finset_lt_succ {m : ℕ} (S : Finset (Fin m)) : S.card < m + 1 :=
  Nat.lt_succ_of_le ((Finset.card_le_univ S).trans_eq (Fintype.card_fin m))

private lemma sum_card_pow_smul_eq_curve {m : ℕ} (f : Fin (m + 1) → E) (t : ℝ) :
    ∑ S : Finset (Fin m),
      (t ^ S.card * (1 - t) ^ (m - S.card)) • f ⟨S.card, card_finset_lt_succ S⟩ =
      curve f t := by
  let cardFin : Finset (Fin m) → Fin (m + 1) := fun S ↦ ⟨S.card, card_finset_lt_succ S⟩
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (Finset (Fin m))) cardFin, curve_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hfib : (Finset.univ.filter fun S : Finset (Fin m) ↦ cardFin S = r) =
      (Finset.univ : Finset (Fin m)).powersetCard r.val := by
    ext S; simp [cardFin, Fin.ext_iff, Finset.mem_powersetCard]
  have hconst : ∀ S ∈ (Finset.univ : Finset (Fin m)).powersetCard r.val,
      (t ^ S.card * (1 - t) ^ (m - S.card)) • f (cardFin S) =
        (t ^ r.val * (1 - t) ^ (m - r.val)) • f r := fun S hS ↦ by
    have hcard : S.card = r.val := (Finset.mem_powersetCard.mp hS).2
    have hfin : cardFin S = r := Fin.ext hcard
    rw [hcard, hfin]
  rw [hfib, Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1; simp [bernsteinPolynomial, mul_assoc]

private def finsetMapPermEquiv {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    Finset (Fin m) ≃ Finset (Fin m) where
  toFun S := S.map σ.toEmbedding
  invFun S := S.map σ.symm.toEmbedding
  left_inv S := by ext x; simp
  right_inv S := by ext x; simp

/-- Symmetry of the univariate polar form under coordinate permutations $\sigma \in \mathfrak{S}_m$.
-/
theorem polarForm_comp_perm {m : ℕ} (c : Fin (m + 1) → E) (σ : Equiv.Perm (Fin m))
    (u : Fin m → ℝ) :
    polarForm c (u ∘ σ) = polarForm c u := by
  rw [polarForm_apply, polarForm_apply]
  refine Fintype.sum_equiv (finsetMapPermEquiv σ) _ _ fun S ↦ ?_
  have hfin : (⟨(finsetMapPermEquiv σ S).card,
      card_finset_lt_succ (finsetMapPermEquiv σ S)⟩ : Fin (m + 1)) =
      ⟨S.card, card_finset_lt_succ S⟩ := Fin.ext (Finset.card_map _)
  rw [hfin]
  congr 1
  rw [polarWeight_apply, polarWeight_apply]
  refine Fintype.prod_equiv σ _ _ fun i ↦ ?_
  have hmem : σ i ∈ finsetMapPermEquiv σ S ↔ i ∈ S := by simp [finsetMapPermEquiv]
  by_cases hi : i ∈ S
  · simp only [polarPhi_apply, hi, ↓reduceIte, hmem.mpr hi, Function.comp_apply]
  · simp only [polarPhi_apply, hi, ↓reduceIte, hmem, Function.comp_apply]

/-- Multi-affinity of the univariate polar form in each scalar coordinate $i_0$. -/
theorem polarForm_update_affine {m : ℕ} (c : Fin (m + 1) → E) (u : Fin m → ℝ)
    (i₀ : Fin m) (lam x y : ℝ) :
    polarForm c (Function.update u i₀ ((1 - lam) * x + lam * y)) =
      (1 - lam) • polarForm c (Function.update u i₀ x) +
        lam • polarForm c (Function.update u i₀ y) := by
  have hw (S : Finset (Fin m)) (z : ℝ) :
      polarWeight S (Function.update u i₀ z) =
        polarPhi S i₀ z * ∏ j ∈ Finset.univ.erase i₀, polarPhi S j (u j) := by
    rw [polarWeight_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      Function.update_self]
    exact congrArg _ (Finset.prod_congr rfl fun j hj ↦
      by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  simp only [polarForm_apply, hw, polarPhi_affine, Finset.smul_sum, smul_smul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← add_smul]
  congr 1; ring

private lemma polarWeight_const {m : ℕ} (S : Finset (Fin m)) (t : ℝ) :
    polarWeight S (fun _ ↦ t) = t ^ S.card * (1 - t) ^ (m - S.card) := by
  have hs1 : Finset.univ.filter (fun i : Fin m ↦ i ∈ S) = S := by ext i; simp
  have hs2 : Finset.univ.filter (fun i : Fin m ↦ i ∉ S) = Sᶜ := by ext i; simp
  have hp1 : ∏ i ∈ S, polarPhi S i t = ∏ _i ∈ S, t :=
    Finset.prod_congr rfl fun i hi ↦ by simp [polarPhi_apply, hi]
  have hp2 : ∏ i ∈ Sᶜ, polarPhi S i t = ∏ _i ∈ Sᶜ, (1 - t) :=
    Finset.prod_congr rfl fun i hi ↦ by simp [polarPhi_apply, Finset.mem_compl.mp hi]
  rw [polarWeight_apply, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S),
    hs1, hs2, hp1, hp2, Finset.prod_const, Finset.prod_const, Finset.card_compl, Fintype.card_fin]

/-- Diagonal recovery $\mathcal{B}_c(t, \dots, t) = \mathcal{P}_c(t)$. -/
theorem polarForm_const_diag {m : ℕ} (c : Fin (m + 1) → E) (t : ℝ) :
    polarForm c (fun _ : Fin m ↦ t) = curve c t := by
  rw [polarForm_apply]
  simp_rw [polarWeight_const]
  exact sum_card_pow_smul_eq_curve c t

private def tailFinset (m : ℕ) (r : Fin (m + 1)) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m ↦ m - r.val ≤ i.val

private lemma tailFinset_card (m : ℕ) (r : Fin (m + 1)) : (tailFinset m r).card = r.val := by
  have hr : r.val ≤ m := Nat.le_of_lt_succ r.isLt
  refine Finset.card_eq_of_bijective (f := fun j hj ↦ ⟨m - r.val + j, by omega⟩) ?_ ?_ ?_
  · intro i hi
    simp only [tailFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨i.val - (m - r.val), by omega, Fin.ext (by dsimp; omega)⟩
  · intro j hj
    simp only [tailFinset, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · intro j₁ j₂ _ _ heq
    exact Nat.add_left_cancel (congrArg Fin.val heq)

/-- Binary corner recovery $\mathcal{B}_c(\mathbf{u}^{[0,1]}_{m,r}) = c_r$. -/
theorem polarForm_endpointPolarArg_zero_one {m : ℕ} (c : Fin (m + 1) → E) (r : Fin (m + 1)) :
    polarForm c (endpointPolarArg m r 0 1) = c r := by
  rw [polarForm_apply]
  let Sr := tailFinset m r
  refine (Finset.sum_eq_single Sr (fun S _ hne ↦ ?_)
    (fun h ↦ absurd (Finset.mem_univ Sr) h)).trans ?_
  · have hzero : polarWeight S (endpointPolarArg m r 0 1) = 0 := by
      rw [polarWeight_apply]
      have hex : ∃ i : Fin m, (i ∈ S ∧ i ∉ Sr) ∨ (i ∉ S ∧ i ∈ Sr) := by
        by_contra hnone; push Not at hnone
        exact hne (Finset.ext fun i ↦ by have hi := hnone i; tauto)
      obtain ⟨i, ⟨hiS, hiSr⟩ | ⟨hiS, hiSr⟩⟩ := hex
      · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        have hlt : i.val < m - r.val :=
          Nat.lt_of_not_ge (by simpa [Sr, tailFinset] using hiSr)
        simp only [polarPhi_apply, hiS, ↓reduceIte, endpointPolarArg_apply, hlt]
      · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        have hnot : ¬(i.val < m - r.val) :=
          Nat.not_lt.mpr (by simpa [Sr, tailFinset] using hiSr)
        simp only [polarPhi_apply, hiS, ↓reduceIte, endpointPolarArg_apply, hnot, sub_self]
    rw [hzero, zero_smul]
  · have hone : polarWeight Sr (endpointPolarArg m r 0 1) = 1 := by
      rw [polarWeight_apply]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      by_cases hi : i ∈ Sr
      · have hnot : ¬(i.val < m - r.val) :=
          Nat.not_lt.mpr (by simpa [Sr, tailFinset] using hi)
        simp only [polarPhi_apply, hi, ↓reduceIte, endpointPolarArg_apply, hnot]
      · have hlt : i.val < m - r.val :=
          Nat.lt_of_not_ge (by simpa [Sr, tailFinset] using hi)
        simp only [polarPhi_apply, hi, ↓reduceIte, endpointPolarArg_apply, hlt, sub_zero]
    rw [hone, one_smul, show (⟨Sr.card, card_finset_lt_succ Sr⟩ : Fin (m + 1)) = r from
      Fin.ext (tailFinset_card m r)]

/-- Restricting a control tuple to $[0, 1]$ leaves it unchanged: $c^{[0,1]} = c$. -/
theorem restrictInterval_zero_one {m : ℕ} (c : Fin (m + 1) → E) :
    restrictInterval c 0 1 = c :=
  funext fun r ↦ by rw [restrictInterval_apply, polarForm_endpointPolarArg_zero_one]

private lemma convex_center_sum_mem {ι : Type*} {s : Set E} (hs : Convex ℝ s)
    {t : Finset ι} {w : ι → ℝ} {z : ι → E} (hw₀ : ∀ i ∈ t, 0 ≤ w i)
    (hwpos : 0 < ∑ i ∈ t, w i) (hz : ∀ i ∈ t, z i ∈ s) :
    ((∑ i ∈ t, w i)⁻¹ • ∑ i ∈ t, w i • z i) ∈ s := by
  classical
  induction t using Finset.induction with
  | empty => simp at hwpos
  | insert i t hi ih =>
    rw [Finset.sum_insert hi] at hwpos ⊢
    have hzi : z i ∈ s := hz i (Finset.mem_insert_self _ _)
    have hw0t : ∀ j ∈ t, 0 ≤ w j := fun j hj ↦ hw₀ j (Finset.mem_insert_of_mem hj)
    have hzt : ∀ j ∈ t, z j ∈ s := fun j hj ↦ hz j (Finset.mem_insert_of_mem hj)
    have hsumt : 0 ≤ ∑ j ∈ t, w j := Finset.sum_nonneg hw0t
    by_cases ht0 : ∑ j ∈ t, w j = 0
    · have hw_zero : ∀ j ∈ t, w j = 0 := (Finset.sum_eq_zero_iff_of_nonneg hw0t).1 ht0
      have hz_zero : ∑ j ∈ t, w j • z j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [hw_zero j hj]
      rw [ht0, add_zero] at hwpos ⊢
      rw [Finset.sum_insert hi, hz_zero, add_zero, smul_smul, inv_mul_cancel₀ hwpos.ne', one_smul]
      exact hzi
    · have htpos : 0 < ∑ j ∈ t, w j := lt_of_le_of_ne hsumt (Ne.symm ht0)
      let W : ℝ := w i + ∑ j ∈ t, w j
      have hab : w i / W + (∑ j ∈ t, w j) / W = 1 := by rw [← add_div, div_self hwpos.ne']
      have hcomb := hs hzi (ih hw0t htpos hzt)
        (div_nonneg (hw₀ i (Finset.mem_insert_self _ _)) hwpos.le)
        (div_nonneg hsumt hwpos.le) hab
      convert hcomb using 1
      rw [Finset.sum_insert hi, smul_add, smul_smul, smul_smul]
      congr 2
      · rw [div_eq_inv_mul]
      · rw [div_eq_inv_mul, mul_assoc, mul_inv_cancel₀ htpos.ne', mul_one]

/-- Convex-hull enclosure $\mathcal{B}_c(u) \in \mathrm{conv}\{c_0, \dots, c_m\}$ for
$u \in [0, 1]^m$. -/
theorem polarForm_mem_convexHull {m : ℕ} (c : Fin (m + 1) → E) {u : Fin m → ℝ}
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) :
    polarForm c u ∈ convexHull ℝ (Set.range c) := by
  rw [polarForm_apply]
  have hsum : ∑ S : Finset (Fin m), polarWeight S u = 1 := sum_polarWeight_eq_one u
  have hmem := convex_center_sum_mem (convex_convexHull ℝ (Set.range c))
    (t := Finset.univ) (w := fun S ↦ polarWeight S u)
    (z := fun S ↦ c ⟨S.card, card_finset_lt_succ S⟩)
    (fun S _ ↦ polarWeight_nonneg S hu) (by rw [hsum]; exact zero_lt_one)
    (fun S _ ↦ subset_convexHull ℝ (Set.range c) ⟨_, rfl⟩)
  rwa [hsum, inv_one, one_smul] at hmem

/-- Lower bound $\min_{0 \le r \le m} c_r \le \mathcal{B}_c(u)$ for scalar control tuples when
$u \in [0, 1]^m$. -/
theorem min_le_polarForm {m : ℕ} (c : Fin (m + 1) → ℝ) {u : Fin m → ℝ}
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) :
    Finset.univ.inf' Finset.univ_nonempty c ≤ polarForm c u := by
  rw [polarForm_apply]
  calc
    Finset.univ.inf' Finset.univ_nonempty c
      = ∑ S : Finset (Fin m), polarWeight S u * Finset.univ.inf' Finset.univ_nonempty c := by
        rw [← Finset.sum_mul, sum_polarWeight_eq_one, one_mul]
    _ ≤ ∑ S : Finset (Fin m), polarWeight S u • c ⟨S.card, card_finset_lt_succ S⟩ :=
        Finset.sum_le_sum fun S _ ↦ by
          rw [smul_eq_mul]
          exact mul_le_mul_of_nonneg_left (Finset.inf'_le c (Finset.mem_univ _))
            (polarWeight_nonneg S hu)

/-- Upper bound $\mathcal{B}_c(u) \le \max_{0 \le r \le m} c_r$ for scalar control tuples when
$u \in [0, 1]^m$. -/
theorem polarForm_le_max {m : ℕ} (c : Fin (m + 1) → ℝ) {u : Fin m → ℝ}
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) :
    polarForm c u ≤ Finset.univ.sup' Finset.univ_nonempty c := by
  rw [polarForm_apply]
  calc
    ∑ S : Finset (Fin m), polarWeight S u • c ⟨S.card, card_finset_lt_succ S⟩
      ≤ ∑ S : Finset (Fin m), polarWeight S u * Finset.univ.sup' Finset.univ_nonempty c :=
        Finset.sum_le_sum fun S _ ↦ by
          rw [smul_eq_mul]
          exact mul_le_mul_of_nonneg_left (Finset.le_sup' c (Finset.mem_univ _))
            (polarWeight_nonneg S hu)
    _ = Finset.univ.sup' Finset.univ_nonempty c := by
        rw [← Finset.sum_mul, sum_polarWeight_eq_one, one_mul]

private noncomputable def finsetSplitEquiv (m : ℕ) :
    Finset (Fin m) ⊕ Finset (Fin m) ≃ Finset (Fin (m + 1)) where
  toFun
    | Sum.inl S' => S'.map (Fin.succEmb m)
    | Sum.inr S' => insert 0 (S'.map (Fin.succEmb m))
  invFun S :=
    let S' := (S.erase 0).preimage Fin.succ (Function.Injective.injOn (Fin.succ_injective (n := m)))
    if (0 : Fin (m + 1)) ∈ S then Sum.inr S' else Sum.inl S'
  left_inv x := by
    cases x with
    | inl S' =>
      have h0 : (0 : Fin (m + 1)) ∉ S'.map (Fin.succEmb m) := by simp
      simp only [h0, ↓reduceIte]
      congr 1; ext y; simp
    | inr S' =>
      simp only [Finset.mem_insert, true_or, ↓reduceIte]
      congr 1; ext y; simp
  right_inv S := by
    by_cases h0 : (0 : Fin (m + 1)) ∈ S
    · simp only [h0, ↓reduceIte]
      have himg : ((S.erase 0).preimage Fin.succ
          (Function.Injective.injOn (Fin.succ_injective (n := m)))).map (Fin.succEmb m) =
          S.erase 0 := by
        ext x
        simp only [Finset.mem_map, Finset.mem_preimage, Finset.mem_erase, Fin.coe_succEmb]
        refine ⟨fun ⟨_, hj, hjeq⟩ ↦ hjeq ▸ hj, fun ⟨hx0, hxS⟩ ↦ ?_⟩
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hx0
        exact ⟨j, ⟨Fin.succ_ne_zero j, hxS⟩, rfl⟩
      rw [himg, Finset.insert_erase h0]
    · simp only [h0, ↓reduceIte]
      ext x
      simp only [Finset.mem_map, Finset.mem_preimage, Finset.mem_erase, Fin.coe_succEmb]
      refine ⟨fun ⟨_, hj, hjeq⟩ ↦ hjeq ▸ hj.2, fun hxS ↦ ?_⟩
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (fun h ↦ h0 (h ▸ hxS))
      exact ⟨j, ⟨Fin.succ_ne_zero j, hxS⟩, rfl⟩

/-- One-step de Casteljau recurrence
$\mathcal{B}_{\mathcal{C}_t(d)}(u_0, \dots, u_{m-1}) = \mathcal{B}_d(t, u_0, \dots, u_{m-1})$. -/
theorem polarForm_deCasteljauStep {m : ℕ} (t : ℝ) (d : Fin (m + 2) → E) (u : Fin m → ℝ) :
    polarForm (deCasteljauStep t d) u = polarForm d (Fin.cons t u) := by
  rw [polarForm_apply, polarForm_apply,
    ← Fintype.sum_equiv (finsetSplitEquiv m) _ _ (fun _ ↦ rfl), Fintype.sum_sum_type,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S' _ ↦ ?_
  have hw0 : polarWeight (S'.map (Fin.succEmb m)) (Fin.cons t u) = (1 - t) * polarWeight S' u := by
    have h0 : (0 : Fin (m + 1)) ∉ S'.map (Fin.succEmb m) := by simp
    rw [polarWeight_apply, Fin.prod_univ_succ, Fin.cons_zero]
    simp [polarPhi_apply, h0, polarWeight_apply]
  have hw1 : polarWeight (insert 0 (S'.map (Fin.succEmb m))) (Fin.cons t u) =
      t * polarWeight S' u := by
    rw [polarWeight_apply, Fin.prod_univ_succ, Fin.cons_zero]
    simp [polarPhi_apply, polarWeight_apply]
  have hc0 : (⟨(S'.map (Fin.succEmb m)).card,
      card_finset_lt_succ (S'.map (Fin.succEmb m))⟩ : Fin (m + 2)) =
      (⟨S'.card, card_finset_lt_succ S'⟩ : Fin (m + 1)).castSucc := Fin.ext (by simp)
  have hc1 : (⟨(insert 0 (S'.map (Fin.succEmb m))).card,
      card_finset_lt_succ (insert 0 (S'.map (Fin.succEmb m)))⟩ : Fin (m + 2)) =
      (⟨S'.card, card_finset_lt_succ S'⟩ : Fin (m + 1)).succ := by
    have h0 : (0 : Fin (m + 1)) ∉ S'.map (Fin.succEmb m) := by simp
    exact Fin.ext (by simp [Finset.card_insert_of_notMem h0])
  have hinl : polarWeight (finsetSplitEquiv m (Sum.inl S')) (Fin.cons t u) •
      d ⟨(finsetSplitEquiv m (Sum.inl S')).card,
        card_finset_lt_succ (finsetSplitEquiv m (Sum.inl S'))⟩ =
      ((1 - t) * polarWeight S' u) •
        d (⟨S'.card, card_finset_lt_succ S'⟩ : Fin (m + 1)).castSucc := by
    rw [show finsetSplitEquiv m (Sum.inl S') = S'.map (Fin.succEmb m) from rfl, hw0, hc0]
  have hinr : polarWeight (finsetSplitEquiv m (Sum.inr S')) (Fin.cons t u) •
      d ⟨(finsetSplitEquiv m (Sum.inr S')).card,
        card_finset_lt_succ (finsetSplitEquiv m (Sum.inr S'))⟩ =
      (t * polarWeight S' u) •
        d (⟨S'.card, card_finset_lt_succ S'⟩ : Fin (m + 1)).succ := by
    rw [show finsetSplitEquiv m (Sum.inr S') = insert 0 (S'.map (Fin.succEmb m)) from rfl,
      hw1, hc1]
  rw [hinl, hinr, deCasteljauStep_apply, smul_add, smul_smul, smul_smul,
    mul_comm (polarWeight S' u) (1 - t), mul_comm (polarWeight S' u) t]

/-- Iterated de Casteljau evaluation computes the univariate polar form identically:
$\mathcal{C}^*_u(c) = \mathcal{B}_c(u)$. -/
theorem deCasteljauEval_eq_polarForm {m : ℕ} (u : Fin m → ℝ) (c : Fin (m + 1) → E) :
    deCasteljauEval u c = polarForm c u := by
  induction m with
  | zero =>
    rw [deCasteljauEval_zero, polarForm_apply]
    symm
    refine (Finset.sum_eq_single (∅ : Finset (Fin 0))
      (fun S _ hS ↦ absurd (Finset.eq_empty_of_isEmpty S) hS)
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
    rw [polarWeight_apply, Fin.prod_univ_zero, one_smul]
    congr 1
  | succ m ih =>
    rw [deCasteljauEval_succ, ih, polarForm_deCasteljauStep]
    congr 1
    exact Fin.cons_self_tail u

private lemma polarForm_indicator_eq_restrictInterval {m : ℕ} (c : Fin (m + 1) → E)
    (T : Finset (Fin m)) (a b : ℝ) :
    polarForm c (fun i ↦ if i ∈ T then b else a) =
      restrictInterval c a b ⟨T.card, card_finset_lt_succ T⟩ := by
  let r : Fin (m + 1) := ⟨T.card, card_finset_lt_succ T⟩
  let Sr := tailFinset m r
  have hcard : Sr.card = T.card := tailFinset_card m r
  have hcard_c : Fintype.card {i : Fin m // i ∉ Sr} = Fintype.card {i : Fin m // i ∉ T} := by
    simp only [Fintype.card_subtype_compl, Fintype.card_coe, hcard]
  let e₁ : {i : Fin m // i ∈ Sr} ≃ {i : Fin m // i ∈ T} :=
    Fintype.equivOfCardEq (by simpa [Fintype.card_coe] using hcard)
  let e₂ : {i : Fin m // i ∉ Sr} ≃ {i : Fin m // i ∉ T} := Fintype.equivOfCardEq hcard_c
  let σ : Equiv.Perm (Fin m) :=
    (Equiv.Set.sumCompl (Sr : Set (Fin m))).symm.trans
      ((Equiv.sumCongr e₁ e₂).trans (Equiv.Set.sumCompl (T : Set (Fin m))))
  have hcomp : (fun i : Fin m ↦ if i ∈ T then b else a) ∘ σ = endpointPolarArg m r a b := by
    ext i
    rw [Function.comp_apply, endpointPolarArg_apply]
    by_cases hi : i ∈ Sr
    · have hσ : σ i ∈ T := by
        simp only [σ, Equiv.trans_apply,
          Equiv.Set.sumCompl_symm_apply_of_mem (s := (Sr : Set (Fin m))) hi,
          Equiv.sumCongr_apply, Sum.map_inl]
        exact (e₁ ⟨i, hi⟩).2
      have hnot : ¬(i.val < m - r.val) := Nat.not_lt.mpr (by simpa [Sr, tailFinset] using hi)
      simp only [hσ, ↓reduceIte, hnot]
    · have hσ : σ i ∉ T := by
        simp only [σ, Equiv.trans_apply,
          Equiv.Set.sumCompl_symm_apply_of_notMem (s := (Sr : Set (Fin m))) hi,
          Equiv.sumCongr_apply, Sum.map_inr]
        exact (e₂ ⟨i, hi⟩).2
      have hlt : i.val < m - r.val := Nat.lt_of_not_ge (by simpa [Sr, tailFinset] using hi)
      simp only [hσ, ↓reduceIte, hlt]
  rw [restrictInterval_apply, ← hcomp, polarForm_comp_perm]

/-- Affine interval reparametrization:
$\mathcal{P}_{c^{[a,b]}}(s) = \mathcal{P}_c((1 - s) a + s b)$. -/
theorem curve_restrictInterval {m : ℕ} (c : Fin (m + 1) → E) (a b s : ℝ) :
    curve (restrictInterval c a b) s = curve c ((1 - s) * a + s * b) := by
  rw [← polarForm_const_diag c ((1 - s) * a + s * b), polarForm_apply]
  have hwt (S : Finset (Fin m)) :
      polarWeight S (fun _ : Fin m ↦ (1 - s) * a + s * b) =
        ∑ T : Finset (Fin m), (s ^ T.card * (1 - s) ^ (m - T.card)) *
          polarWeight S (fun i ↦ if i ∈ T then b else a) := by
    rw [polarWeight_apply]
    simp_rw [polarPhi_affine S _ s a b, add_comm ((1 - s) * _)]
    rw [Finset.prod_add (fun i ↦ s * polarPhi S i b) (fun i ↦ (1 - s) * polarPhi S i a)
      Finset.univ, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      ← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin]
    rw [show (s ^ T.card * ∏ x ∈ T, polarPhi S x b) *
          ((1 - s) ^ (m - T.card) * ∏ x ∈ Tᶜ, polarPhi S x a) =
        (s ^ T.card * (1 - s) ^ (m - T.card)) *
          ((∏ x ∈ T, polarPhi S x b) * (∏ x ∈ Tᶜ, polarPhi S x a)) by ring]
    congr 1
    have ht1 : Finset.univ.filter (fun i : Fin m ↦ i ∈ T) = T := by ext i; simp
    have ht2 : Finset.univ.filter (fun i : Fin m ↦ i ∉ T) = Tᶜ := by ext i; simp
    rw [polarWeight_apply, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ T), ht1, ht2]
    exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi ↦ by simp [hi])
      (Finset.prod_congr rfl fun i hi ↦ by simp [Finset.mem_compl.mp hi])
  simp_rw [hwt, Finset.sum_smul]
  rw [Finset.sum_comm]
  symm
  calc
    ∑ T : Finset (Fin m), ∑ S : Finset (Fin m),
        ((s ^ T.card * (1 - s) ^ (m - T.card)) *
          polarWeight S (fun i ↦ if i ∈ T then b else a)) • c ⟨S.card, card_finset_lt_succ S⟩
      = ∑ T : Finset (Fin m), (s ^ T.card * (1 - s) ^ (m - T.card)) •
          polarForm c (fun i ↦ if i ∈ T then b else a) := by
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        rw [polarForm_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun S _ ↦ (smul_smul _ _ _).symm
    _ = ∑ T : Finset (Fin m), (s ^ T.card * (1 - s) ^ (m - T.card)) •
          restrictInterval c a b ⟨T.card, card_finset_lt_succ T⟩ :=
        Finset.sum_congr rfl fun T _ ↦ by rw [polarForm_indicator_eq_restrictInterval]
    _ = curve (restrictInterval c a b) s := sum_card_pow_smul_eq_curve (restrictInterval c a b) s

private lemma restrictInterval_eq_matrixMap {m : ℕ} (c : Fin (m + 1) → E) (a b : ℝ) :
    restrictInterval c a b =
      matrixMap (Matrix.of fun r k : Fin (m + 1) ↦
        restrictInterval (Pi.single k (1 : ℝ)) a b r) c := by
  classical
  ext r
  rw [restrictInterval_apply, polarForm_apply, matrixMap_apply]
  have hc (S : Finset (Fin m)) :
      c ⟨S.card, card_finset_lt_succ S⟩ =
        ∑ k : Fin (m + 1),
          ((Pi.single k (1 : ℝ) : Fin (m + 1) → ℝ) ⟨S.card, card_finset_lt_succ S⟩) • c k := by
    simp [Pi.single_apply]
  simp_rw [hc, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.of_apply, restrictInterval_apply, polarForm_apply, Finset.sum_smul]
  exact Finset.sum_congr rfl fun S _ ↦ by simp [smul_eq_mul]

/-- Functoriality of affine interval restriction:
$(c^{[a,b]})^{[\alpha,\beta]} = c^{[(1-\alpha)a+\alpha b,\, (1-\beta)a+\beta b]}$. -/
theorem restrictInterval_restrictInterval {m : ℕ} (c : Fin (m + 1) → E) (a b α β : ℝ) :
    restrictInterval (restrictInterval c a b) α β =
      restrictInterval c ((1 - α) * a + α * b) ((1 - β) * a + β * b) := by
  classical
  have hreal (f : Fin (m + 1) → ℝ) :
      restrictInterval (restrictInterval f a b) α β =
        restrictInterval f ((1 - α) * a + α * b) ((1 - β) * a + β * b) := by
    refine curve_eqOn_Icc_iff.mp fun s _ ↦ ?_
    rw [curve_restrictInterval, curve_restrictInterval, curve_restrictInterval]
    congr 1; ring
  let M₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun r k ↦
    restrictInterval (restrictInterval (Pi.single k (1 : ℝ)) a b) α β r
  let M₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun r k ↦
    restrictInterval (Pi.single k (1 : ℝ)) ((1 - α) * a + α * b) ((1 - β) * a + β * b) r
  have hM : M₁ = M₂ := by ext r k; exact congrFun (hreal (Pi.single k (1 : ℝ))) r
  have hcomp : restrictInterval (restrictInterval c a b) α β = matrixMap M₁ c := by
    ext r
    rw [restrictInterval_eq_matrixMap (restrictInterval c a b) α β, matrixMap_apply,
      matrixMap_apply]
    simp_rw [restrictInterval_eq_matrixMap c a b, matrixMap_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_smul]
    congr 1
    dsimp only [M₁, Matrix.of_apply]
    rw [restrictInterval_eq_matrixMap (restrictInterval (Pi.single k (1 : ℝ)) a b) α β,
      matrixMap_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.of_apply, smul_eq_mul]
  rw [hcomp, matrixMap_eq_of_eq hM c, ← restrictInterval_eq_matrixMap]

end PolarFormProperties

end PaperLib.Bezier
