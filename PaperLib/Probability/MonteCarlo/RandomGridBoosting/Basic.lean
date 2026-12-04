module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Alfonsi–Bally Random-Grid Boosting: Operators, Seminorms, and Witnesses

Foundational objects for Alfonsi and Bally's random-grid boosting of linear evolution semigroups
$(P_t)_{t \ge 0}$ approximated by one-step schemes across geometric time steps $h_l = T / n^l$:

1. Geometric time steps `ProbabilityTheory.gridTimeStep`, recursive boosted step operators
   `ProbabilityTheory.boostedStepOp`, horizon operators `ProbabilityTheory.randomGridBoostedOp`,
   low-order formulas ($\nu = 1, 2, 3$), and the uniform random-grid integral representation
   `ProbabilityTheory.eval_randomGridBoostedOp_two_eq_add_integral`.
2. Subspace seminorms (`ProbabilityTheory.IsSubspaceSeminorm`,
   `ProbabilityTheory.IsSubspaceSeminorm.toSeminorm`), local consistency
   (`ProbabilityTheory.HasRandomGridConsistency`), uniform stability
   (`ProbabilityTheory.HasRandomGridStability`), the two-scale error identity
   `ProbabilityTheory.sub_boostedStepOp_add_two_eq`, submodule invariance, and exponential–Euler
   (`ProbabilityTheory.expSemigroupOp`, `ProbabilityTheory.eulerStepOp`) positive and negative
   witnesses.

## Main declarations

* `ProbabilityTheory.gridTimeStep`, `ProbabilityTheory.boostedStepOp`,
  `ProbabilityTheory.randomGridBoostedOp`,
  `ProbabilityTheory.eval_randomGridBoostedOp_two_eq_add_integral`.
* `ProbabilityTheory.IsSubspaceSeminorm`, `ProbabilityTheory.IsSubspaceSeminorm.toSeminorm`,
  `ProbabilityTheory.HasRandomGridConsistency`, `ProbabilityTheory.HasRandomGridStability`.
* `ProbabilityTheory.sub_boostedStepOp_add_two_eq`,
  `ProbabilityTheory.boostedStepOp_mem_submodule`,
  `ProbabilityTheory.randomGridBoostedOp_mem_submodule`.
* `ProbabilityTheory.expSemigroupOp`, `ProbabilityTheory.eulerStepOp`,
  `ProbabilityTheory.hasRandomGridConsistency_expSemigroupOp_eulerStepOp`,
  `ProbabilityTheory.hasRandomGridStability_expSemigroupOp_eulerStepOp`.
-/

@[expose] public section

namespace ProbabilityTheory

/-! ### Geometric grid time steps and recursive boosted operators -/

section GridTimeStep

/-- Geometric grid time step $h_l(T, n) = T / n^l$ at refinement level $l \in \mathbb{N}$ on
horizon $T \in \mathbb{R}$ with refinement factor $n \in \mathbb{N}$. -/
noncomputable def gridTimeStep (T : ℝ) (n l : ℕ) : ℝ := T / (n : ℝ) ^ l

/-- Definitional evaluation formula for `ProbabilityTheory.gridTimeStep`. -/
@[simp, grind =]
lemma gridTimeStep_apply (T : ℝ) (n l : ℕ) : gridTimeStep T n l = T / (n : ℝ) ^ l := rfl

/-- At refinement level $l = 0$, the geometric time step equals the full horizon $T$. -/
lemma gridTimeStep_zero (T : ℝ) (n : ℕ) : gridTimeStep T n 0 = T := by simp

/-- At refinement level $l = 1$, the geometric time step equals $T / n$. -/
lemma gridTimeStep_one (T : ℝ) (n : ℕ) : gridTimeStep T n 1 = T / (n : ℝ) := by simp

/-- Adjacent-level scaling identity $n \, h_{l + 1}(T, n) = h_l(T, n)$ for $n \ge 1$. -/
lemma mul_gridTimeStep_succ (T : ℝ) {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    (n : ℝ) * gridTimeStep T n (l + 1) = gridTimeStep T n l := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [gridTimeStep_apply, gridTimeStep_apply, pow_succ']; field_simp [hn_ne]

/-- Horizon recovery identity $n^l \, h_l(T, n) = T$ for $n \ge 1$. -/
lemma pow_mul_gridTimeStep (T : ℝ) {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    (n : ℝ) ^ l * gridTimeStep T n l = T :=
  mul_div_cancel₀ T (pow_ne_zero l (Nat.cast_ne_zero.mpr (by omega)))

/-- Nonnegativity of `ProbabilityTheory.gridTimeStep` for nonnegative horizon $T \ge 0$. -/
lemma gridTimeStep_nonneg {T : ℝ} (hT : 0 ≤ T) (n l : ℕ) : 0 ≤ gridTimeStep T n l :=
  div_nonneg hT (pow_nonneg (Nat.cast_nonneg n) l)

/-- Strict positivity of `ProbabilityTheory.gridTimeStep` for $T > 0$ and $n \ge 1$. -/
lemma gridTimeStep_pos {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    0 < gridTimeStep T n l :=
  div_pos hT (pow_pos (Nat.cast_pos.mpr hn) l)

/-- Upper bound $h_l(T, n) \le T$ for $T \ge 0$ and $n \ge 1$. -/
lemma gridTimeStep_le_self {T : ℝ} (hT : 0 ≤ T) {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    gridTimeStep T n l ≤ T :=
  div_le_self hT (one_le_pow₀ (by exact_mod_cast hn))

/-- Partial-horizon bound $m \, h_l(T, n) \le T$ whenever $T \ge 0$, $n \ge 1$, and $m \le n^l$. -/
lemma nsmul_gridTimeStep_le {T : ℝ} (hT : 0 ≤ T) {n m : ℕ} (hn : 1 ≤ n) {l : ℕ}
    (hm : m ≤ n ^ l) : (m : ℝ) * gridTimeStep T n l ≤ T :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (gridTimeStep_nonneg hT n l)).trans_eq
    (by rw [Nat.cast_pow]; exact pow_mul_gridTimeStep T hn l)

end GridTimeStep

section BoostedOperators

open Finset

variable {R : Type*} [Ring R] {F : Type*} [AddCommGroup F] [Module R F]

/-- Recursive Alfonsi–Bally boosted step operator $\mathcal{B}_{\nu, l, m}(Q, n) \in
\mathrm{End}_R(F)$ of order $\nu \in \mathbb{N}$ at grid level $l \in \mathbb{N}$ across
$m \in \mathbb{N}$ steps of refinement factor $n \in \mathbb{N}$. -/
def boostedStepOp (Q : ℕ → Module.End R F) (n : ℕ) : ℕ → ℕ → ℕ → Module.End R F
  | 0, l, _ => Q (l - 1)
  | 1, l, m => Q l ^ m
  | ν + 2, l, m =>
      Q l ^ m + ∑ r : Fin (ν + 1), ∑ k ∈ range m, Q l ^ (m - 1 - k) *
        (boostedStepOp Q n ((r : ℕ) + 1) (l + 1) n - boostedStepOp Q n (r : ℕ) (l + 1) n) *
        boostedStepOp Q n (ν + 1 - (r : ℕ)) l k
termination_by ν _ _ => ν
decreasing_by
  · exact Nat.succ_lt_succ r.isLt
  · exact Nat.lt_succ_of_lt r.isLt
  · omega

/-- Zeroth-order base case $\mathcal{B}_{0, l, m}(Q, n) = Q_{l - 1}$. -/
@[simp, grind =]
lemma boostedStepOp_zero (Q : ℕ → Module.End R F) (n l m : ℕ) :
    boostedStepOp Q n 0 l m = Q (l - 1) := by rw [boostedStepOp]

/-- First-order base case $\mathcal{B}_{1, l, m}(Q, n) = Q_l^m$. -/
@[simp, grind =]
lemma boostedStepOp_one (Q : ℕ → Module.End R F) (n l m : ℕ) :
    boostedStepOp Q n 1 l m = Q l ^ m := by rw [boostedStepOp]

/-- Recursive expansion of $\mathcal{B}_{\nu + 2, l, m}(Q, n)$ indexed over `Finset.range`. -/
lemma boostedStepOp_add_two (Q : ℕ → Module.End R F) (n ν l m : ℕ) :
    boostedStepOp Q n (ν + 2) l m = Q l ^ m + ∑ r ∈ range (ν + 1), ∑ k ∈ range m,
      Q l ^ (m - 1 - k) * (boostedStepOp Q n (r + 1) (l + 1) n - boostedStepOp Q n r (l + 1) n) *
        boostedStepOp Q n (ν + 1 - r) l k := by
  rw [boostedStepOp, ← Fin.sum_univ_eq_sum_range]

/-- At $m = 0$ steps, every boosted step operator of order $\nu \ge 1$ equals the identity. -/
@[simp] lemma boostedStepOp_step_zero (Q : ℕ → Module.End R F) (n : ℕ) {ν : ℕ}
    (hν : 1 ≤ ν) (l : ℕ) : boostedStepOp Q n ν l 0 = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hν
  rcases k with _ | k'
  · simp
  · rw [show 1 + (k' + 1) = k' + 2 by omega, boostedStepOp_add_two]; simp

/-- Horizon-level Alfonsi–Bally random-grid boosted operator
$\widehat{\mathcal{P}}^{\nu, n}(Q) = \mathcal{B}_{\nu, 1, n}(Q, n) \in \mathrm{End}_R(F)$. -/
def randomGridBoostedOp (Q : ℕ → Module.End R F) (n ν : ℕ) : Module.End R F :=
  boostedStepOp Q n ν 1 n

/-- Definitional expansion of `ProbabilityTheory.randomGridBoostedOp`. -/
lemma randomGridBoostedOp_def (Q : ℕ → Module.End R F) (n ν : ℕ) :
    randomGridBoostedOp Q n ν = boostedStepOp Q n ν 1 n := rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.randomGridBoostedOp`. -/
@[simp, grind =]
lemma randomGridBoostedOp_apply (Q : ℕ → Module.End R F) (n ν : ℕ) (f : F) :
    randomGridBoostedOp Q n ν f = boostedStepOp Q n ν 1 n f := rfl

/-- First-order horizon boosted operator: $\widehat{\mathcal{P}}^{1, n}(Q) = Q_1^n$. -/
@[simp] theorem randomGridBoostedOp_one (Q : ℕ → Module.End R F) (n : ℕ) :
    randomGridBoostedOp Q n 1 = Q 1 ^ n := by rw [randomGridBoostedOp_def, boostedStepOp_one]

/-- Second-order horizon boosted operator:
$\widehat{\mathcal{P}}^{2, n}(Q) = Q_1^n + \sum_{k = 0}^{n - 1} Q_1^{n - 1 - k}(Q_2^n - Q_1)
Q_1^k$. -/
theorem randomGridBoostedOp_two (Q : ℕ → Module.End R F) (n : ℕ) :
    randomGridBoostedOp Q n 2 =
      Q 1 ^ n + ∑ k ∈ range n, Q 1 ^ (n - 1 - k) * (Q 2 ^ n - Q 1) * Q 1 ^ k := by
  rw [randomGridBoostedOp_def, show (2 : ℕ) = 0 + 2 from rfl, boostedStepOp_add_two]; simp

/-- Third-order horizon boosted operator decomposing $\widehat{\mathcal{P}}^{3, n}(Q)$ into
$\widehat{\mathcal{P}}^{2, n}(Q)$, iterated level-$2$ defects, and level-$3$ defects. -/
theorem randomGridBoostedOp_three (Q : ℕ → Module.End R F) (n : ℕ) :
    randomGridBoostedOp Q n 3 = randomGridBoostedOp Q n 2 +
      (∑ k₂ ∈ range n, ∑ k₁ ∈ range k₂,
        Q 1 ^ (n - 1 - k₂) * (Q 2 ^ n - Q 1) * Q 1 ^ (k₂ - 1 - k₁) * (Q 2 ^ n - Q 1) *
          Q 1 ^ k₁) +
      (∑ k₁ ∈ range n, ∑ k₂ ∈ range n,
        Q 1 ^ (n - 1 - k₁) * Q 2 ^ (n - 1 - k₂) * (Q 3 ^ n - Q 2) * Q 2 ^ k₂ *
          Q 1 ^ k₁) := by
  rw [randomGridBoostedOp_def, show (3 : ℕ) = 1 + 2 from rfl, boostedStepOp_add_two,
    sum_range_succ, sum_range_one, randomGridBoostedOp_two]
  simp only [Nat.reduceAdd, boostedStepOp_one, boostedStepOp_zero,
    show (1 + 1 - 1 : ℕ) = 1 from rfl]
  have hB2_1 : boostedStepOp Q n 2 1 = fun m ↦
      Q 1 ^ m + ∑ k₁ ∈ range m, Q 1 ^ (m - 1 - k₁) * (Q 2 ^ n - Q 1) * Q 1 ^ k₁ := by
    ext m f; rw [show (2 : ℕ) = 0 + 2 from rfl, boostedStepOp_add_two]; simp
  have hB2_2 : boostedStepOp Q n 2 2 n - Q 2 ^ n =
      ∑ k₂ ∈ range n, Q 2 ^ (n - 1 - k₂) * (Q 3 ^ n - Q 2) * Q 2 ^ k₂ := by
    rw [show (2 : ℕ) = 0 + 2 from rfl, boostedStepOp_add_two]; simp
  rw [hB2_1, hB2_2]
  have hsplit : (∑ k₂ ∈ range n, Q 1 ^ (n - 1 - k₂) * (Q 2 ^ n - Q 1) *
        (Q 1 ^ k₂ + ∑ k₁ ∈ range k₂,
          Q 1 ^ (k₂ - 1 - k₁) * (Q 2 ^ n - Q 1) * Q 1 ^ k₁)) =
      (∑ k₂ ∈ range n, Q 1 ^ (n - 1 - k₂) * (Q 2 ^ n - Q 1) * Q 1 ^ k₂) +
        ∑ k₂ ∈ range n, ∑ k₁ ∈ range k₂,
          Q 1 ^ (n - 1 - k₂) * (Q 2 ^ n - Q 1) * Q 1 ^ (k₂ - 1 - k₁) * (Q 2 ^ n - Q 1) *
            Q 1 ^ k₁ := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun k₂ _ ↦ by simp only [mul_add, mul_sum, mul_assoc]
  have hfine : (∑ k₁ ∈ range n, Q 1 ^ (n - 1 - k₁) *
        (∑ k₂ ∈ range n, Q 2 ^ (n - 1 - k₂) * (Q 3 ^ n - Q 2) * Q 2 ^ k₂) * Q 1 ^ k₁) =
      ∑ k₁ ∈ range n, ∑ k₂ ∈ range n,
        Q 1 ^ (n - 1 - k₁) * Q 2 ^ (n - 1 - k₂) * (Q 3 ^ n - Q 2) * Q 2 ^ k₂ *
          Q 1 ^ k₁ := by
    refine sum_congr rfl fun k₁ _ ↦ ?_
    rw [mul_sum, sum_mul]; exact sum_congr rfl fun k₂ _ ↦ by simp only [mul_assoc]
  rw [hsplit, hfine]; abel

end BoostedOperators

section UniformRandomGridExpectation

open Finset MeasureTheory
open scoped ENNReal

/-- Scalar uniform-average factorization of $\widehat{\mathcal{P}}^{2, n}(Q)$ over $\mathbb{R}$
for $n \ge 1$. -/
theorem randomGridBoostedOp_two_eq_add_nsmul_inv {F : Type*} [AddCommGroup F] [Module ℝ F]
    (Q : ℕ → Module.End ℝ F) {n : ℕ} (hn : 1 ≤ n) :
    randomGridBoostedOp Q n 2 =
      Q 1 ^ n + n • ((n : ℝ)⁻¹ •
        ∑ k ∈ range n, Q 1 ^ (n - 1 - k) * (Q 2 ^ n - Q 1) * Q 1 ^ k) := by
  rw [randomGridBoostedOp_two, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_smul]

/-- Uniform random-grid integral representation of $\widehat{\mathcal{P}}^{2, n}(Q)$: if $n \ge 1$
and $\kappa : \Omega \to \mathbb{N}$ is measurable with $\kappa(\omega) < n$ $\mu$-a.e. and
$\mu(\kappa^{-1}(\{k\})) = n^{-1}$ in $\mathbb{R}_{\ge 0}^\infty$ for all $k < n$, then
$\mathrm{ev}(\widehat{\mathcal{P}}^{2, n}(Q) f) = \mathrm{ev}(Q_1^n f) + n \int_\Omega
\mathrm{ev}(Q_1^{n - 1 - \kappa(\omega)} (Q_2^n - Q_1) Q_1^{\kappa(\omega)} f)\,d\mu(\omega)$. -/
theorem eval_randomGridBoostedOp_two_eq_add_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {F : Type*} [AddCommGroup F] [Module ℝ F] (Q : ℕ → Module.End ℝ F)
    {n : ℕ} (hn : 1 ≤ n) (ev : F →ₗ[ℝ] ℝ) (f : F) {κ : Ω → ℕ}
    (hκ_meas : Measurable κ) (hκ_lt : ∀ᵐ ω ∂μ, κ ω < n)
    (hκ_unif : ∀ k < n, μ (κ ⁻¹' {k}) = (n : ℝ≥0∞)⁻¹) :
    ev (randomGridBoostedOp Q n 2 f) = ev ((Q 1 ^ n) f) +
      (n : ℝ) * ∫ ω, ev ((Q 1 ^ (n - 1 - κ ω) * (Q 2 ^ n - Q 1) * Q 1 ^ κ ω) f) ∂μ := by
  let g : ℕ → ℝ := fun k ↦ ev ((Q 1 ^ (n - 1 - k) * (Q 2 ^ n - Q 1) * Q 1 ^ k) f)
  let h_ind : Ω → ℝ := ∑ k ∈ range n, (κ ⁻¹' {k}).indicator (fun _ ↦ g k)
  have hn_ne : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hae : (fun ω ↦ g (κ ω)) =ᵐ[μ] h_ind := by
    filter_upwards [hκ_lt] with ω hω
    simp only [h_ind, Finset.sum_apply]
    rw [sum_eq_single (κ ω)]
    · simp [Set.indicator_of_mem]
    · exact fun k _ hk_ne ↦ Set.indicator_of_notMem (by simpa using Ne.symm hk_ne) _
    · exact fun h_not ↦ absurd (mem_range.mpr hω) h_not
  have hint_each :
      ∀ k ∈ range n, Integrable ((κ ⁻¹' {k}).indicator (fun _ : Ω ↦ g k)) μ :=
    fun k hk ↦ (integrableOn_const (by
      rw [hκ_unif k (mem_range.mp hk)]; exact ENNReal.inv_ne_top.mpr hn_ne)).integrable_indicator
      (hκ_meas (measurableSet_singleton k))
  have hint_sum : ∫ ω, h_ind ω ∂μ = (n : ℝ)⁻¹ * ∑ k ∈ range n, g k := by
    have hfn : (fun ω ↦ h_ind ω) =
        fun ω ↦ ∑ k ∈ range n, (κ ⁻¹' {k}).indicator (fun _ : Ω ↦ g k) ω := by
      ext ω; simp [h_ind, Finset.sum_apply]
    rw [hfn, integral_finsetSum (range n) hint_each, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [integral_indicator_const _ (hκ_meas (measurableSet_singleton k)), smul_eq_mul,
      Measure.real, hκ_unif k (mem_range.mp hk), ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [integral_congr_ae hae, hint_sum, randomGridBoostedOp_two, LinearMap.add_apply, map_add,
    LinearMap.sum_apply, map_sum, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]

end UniformRandomGridExpectation

/-! ### Subspace seminorms, local consistency, and uniform stability -/

section SubspaceSeminorms

open Finset

/-- Mixin class asserting that $p : F \to \mathbb{R}$ restricts to a $\mathbb{K}$-seminorm on
$S \le F$. -/
class IsSubspaceSeminorm {𝕜 F : Type*} [SeminormedRing 𝕜] [AddCommGroup F] [Module 𝕜 F]
    (S : Submodule 𝕜 F) (p : F → ℝ) : Prop where
  /-- A subspace seminorm maps $0 \in F$ to $0$. -/
  map_zero : p 0 = 0
  /-- Subadditivity on $S$. -/
  add_le : ∀ ⦃f g : F⦄, f ∈ S → g ∈ S → p (f + g) ≤ p f + p g
  /-- Negation invariance on $S$. -/
  neg : ∀ ⦃f : F⦄, f ∈ S → p (-f) = p f
  /-- Scalar norm homogeneity on $S$. -/
  smul : ∀ (c : 𝕜) ⦃f : F⦄, f ∈ S → p (c • f) = ‖c‖ * p f

section SeminormedRing

variable {𝕜 F : Type*} [SeminormedRing 𝕜] [AddCommGroup F] [Module 𝕜 F]

/-- Fieldwise characterization of `ProbabilityTheory.IsSubspaceSeminorm`. -/
@[simp, grind =]
lemma isSubspaceSeminorm_iff {S : Submodule 𝕜 F} {p : F → ℝ} :
    IsSubspaceSeminorm S p ↔ p 0 = 0 ∧
      (∀ ⦃f g : F⦄, f ∈ S → g ∈ S → p (f + g) ≤ p f + p g) ∧
      (∀ ⦃f : F⦄, f ∈ S → p (-f) = p f) ∧
      (∀ (c : 𝕜) ⦃f : F⦄, f ∈ S → p (c • f) = ‖c‖ * p f) :=
  ⟨fun h ↦ ⟨h.map_zero, h.add_le, h.neg, h.smul⟩,
    fun ⟨h0, ha, hn, hs⟩ ↦ ⟨h0, ha, hn, hs⟩⟩

/-- Canonical `Seminorm` induced on $S \le F$ by a functional satisfying `IsSubspaceSeminorm`. -/
def IsSubspaceSeminorm.toSeminorm (S : Submodule 𝕜 F) (p : F → ℝ)
    [h : IsSubspaceSeminorm S p] : Seminorm 𝕜 S where
  toFun x := p x.1
  map_zero' := h.map_zero
  add_le' x y := h.add_le x.2 y.2
  neg' x := h.neg x.2
  smul' c x := h.smul c x.2

/-- Definitional expansion of `ProbabilityTheory.IsSubspaceSeminorm.toSeminorm`. -/
lemma IsSubspaceSeminorm.toSeminorm_def (S : Submodule 𝕜 F) (p : F → ℝ)
    [h : IsSubspaceSeminorm S p] : IsSubspaceSeminorm.toSeminorm S p =
      { toFun := fun x ↦ p x.1, map_zero' := h.map_zero,
        add_le' := fun x y ↦ h.add_le x.2 y.2, neg' := fun x ↦ h.neg x.2,
        smul' := fun c x ↦ h.smul c x.2 } := rfl

/-- Evaluation formula for `ProbabilityTheory.IsSubspaceSeminorm.toSeminorm`. -/
@[simp, grind =]
lemma IsSubspaceSeminorm.toSeminorm_apply (S : Submodule 𝕜 F) (p : F → ℝ)
    [IsSubspaceSeminorm S p] (x : S) : IsSubspaceSeminorm.toSeminorm S p x = p x.1 := rfl

/-- Nonnegativity $0 \le p(f)$ of a subspace seminorm on $S$. -/
lemma IsSubspaceSeminorm.norm_nonneg {S : Submodule 𝕜 F} (p : F → ℝ) [IsSubspaceSeminorm S p]
    {f : F} (hf : f ∈ S) : 0 ≤ p f :=
  apply_nonneg (IsSubspaceSeminorm.toSeminorm S p) ⟨f, hf⟩

/-- Triangle inequality for differences: $p(f - g) \le p(f) + p(g)$ for $f, g \in S$. -/
lemma IsSubspaceSeminorm.sub_le {S : Submodule 𝕜 F} (p : F → ℝ) [h : IsSubspaceSeminorm S p]
    {f g : F} (hf : f ∈ S) (hg : g ∈ S) : p (f - g) ≤ p f + p g := by
  rw [sub_eq_add_neg, ← h.neg hg]; exact h.add_le hf (S.neg_mem hg)

/-- Antisymmetry invariance of differences: $p(f - g) = p(g - f)$ for $f, g \in S$. -/
lemma IsSubspaceSeminorm.sub_rev {S : Submodule 𝕜 F} (p : F → ℝ) [h : IsSubspaceSeminorm S p]
    {f g : F} (hf : f ∈ S) (hg : g ∈ S) : p (f - g) = p (g - f) := by
  rw [← neg_sub g f]; exact h.neg (S.sub_mem hg hf)

/-- Finite-sum triangle inequality $p(\sum_{a \in s} v_a) \le \sum_{a \in s} p(v_a)$ when
$v_a \in S$ for all $a \in s$. -/
lemma IsSubspaceSeminorm.sum_le {ι : Type*} {S : Submodule 𝕜 F} (p : F → ℝ)
    [h : IsSubspaceSeminorm S p] (s : Finset ι) (v : ι → F) (hv : ∀ a ∈ s, v a ∈ S) :
    p (∑ a ∈ s, v a) ≤ ∑ a ∈ s, p (v a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [h.map_zero]
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h.add_le (hv a (mem_insert_self a s))
      (S.sum_mem fun b hb ↦ hv b (mem_insert_of_mem hb))).trans
      (add_le_add_right (ih fun b hb ↦ hv b (mem_insert_of_mem hb)) _)

/-- Every `Seminorm` on $F$ restricts to a subspace seminorm on any submodule $S \le F$. -/
instance instIsSubspaceSeminormSeminorm (S : Submodule 𝕜 F) (q : Seminorm 𝕜 F) :
    IsSubspaceSeminorm S q :=
  ⟨map_zero q, fun f g _ _ ↦ map_add_le_add q f g, fun f _ ↦ map_neg_eq_map q f,
    fun c f _ ↦ map_smul_eq_mul q c f⟩

end SeminormedRing

/-- The ambient norm on a seminormed space restricts to a subspace seminorm on any submodule. -/
instance instIsSubspaceSeminormNorm {𝕜 F : Type*} [SeminormedRing 𝕜]
    [SeminormedAddCommGroup F] [Module 𝕜 F] [NormSMulClass 𝕜 F] (S : Submodule 𝕜 F) :
    IsSubspaceSeminorm S (Norm.norm : F → ℝ) :=
  ⟨norm_zero, fun f g _ _ ↦ norm_add_le f g, fun f _ ↦ norm_neg f,
    fun c f _ ↦ norm_smul c f⟩

/-- Over $\mathbb{R}$, `IsSubspaceSeminorm S p` holds iff $p$ is nonnegative, subadditive, and
absolutely homogeneous on $S$. -/
theorem isSubspaceSeminorm_real_iff {F : Type*} [AddCommGroup F] [Module ℝ F]
    {S : Submodule ℝ F} {p : F → ℝ} :
    IsSubspaceSeminorm S p ↔ (∀ ⦃f : F⦄, f ∈ S → 0 ≤ p f) ∧
      (∀ ⦃f g : F⦄, f ∈ S → g ∈ S → p (f + g) ≤ p f + p g) ∧
      (∀ (c : ℝ) ⦃f : F⦄, f ∈ S → p (c • f) = |c| * p f) :=
  ⟨fun h ↦ ⟨fun _ hf ↦ IsSubspaceSeminorm.norm_nonneg p hf, h.add_le,
    fun c _ hf ↦ by simpa [Real.norm_eq_abs] using h.smul c hf⟩,
   fun ⟨_, hadd, hsmul⟩ ↦ ⟨by simpa using hsmul 0 S.zero_mem, hadd,
    fun _ hf ↦ by simpa using hsmul (-1) hf,
    fun c _ hf ↦ by simpa [Real.norm_eq_abs] using hsmul c hf⟩⟩

private def prefixZeroSubmodule (k : ℕ) : Submodule ℝ (ℕ → ℝ) where
  carrier := {f : ℕ → ℝ | ∀ m, k < m → f m = 0}
  zero_mem' _ _ := rfl
  add_mem' {f g} hf hg m hm := by simp [hf m hm, hg m hm]
  smul_mem' c {f} hf m hm := by simp [hf m hm]

private lemma prefixZeroSubmodule_lt_top (k : ℕ) : prefixZeroSubmodule k < ⊤ :=
  lt_top_iff_ne_top.mpr fun htop ↦
    one_ne_zero
      ((htop ▸ Submodule.mem_top : (fun _ : ℕ ↦ (1 : ℝ)) ∈ prefixZeroSubmodule k)
        (k + 1) (Nat.lt_succ_self k))

/-- Proper-subspace non-vacuity witness for `IsSubspaceSeminorm` on $\mathbb{N} \to \mathbb{R}$. -/
theorem exists_isSubspaceSeminorm_family :
    ∃ (S : ℕ → Submodule ℝ (ℕ → ℝ)) (p : ℕ → (ℕ → ℝ) → ℝ),
      (∀ k : ℕ, S k < ⊤) ∧ (∀ k : ℕ, ∃ f ∈ S k, 0 < p k f) ∧
        (∀ k : ℕ, IsSubspaceSeminorm (S k) (p k)) := by
  refine ⟨prefixZeroSubmodule, fun k f ↦ ∑ m ∈ range (k + 1), |f m|,
    prefixZeroSubmodule_lt_top, fun k ↦ ?_, fun k ↦ ?_⟩
  · refine ⟨fun m ↦ if m = 0 then 1 else 0,
      fun m hm ↦ by simp [Nat.ne_of_gt (Nat.zero_lt_of_lt hm)], ?_⟩
    have hsum : (∑ m ∈ range (k + 1), |if m = 0 then (1 : ℝ) else 0|) = 1 := by
      rw [sum_eq_single 0]
      · norm_num
      · exact fun m _ hm0 ↦ by simp [hm0]
      · exact fun h0 ↦ absurd (mem_range.mpr (Nat.succ_pos k)) h0
    dsimp only; linarith
  · rw [isSubspaceSeminorm_real_iff]
    refine ⟨fun f _ ↦ sum_nonneg fun m _ ↦ abs_nonneg (f m), fun f g _ _ ↦ ?_,
      fun c f _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, abs_mul, mul_sum]⟩
    simp only [Pi.add_apply, ← sum_add_distrib]
    exact sum_le_sum fun m _ ↦ abs_add_le (f m) (g m)

/-- Proper-subspace non-tautology witness for `IsSubspaceSeminorm` on $\mathbb{N} \to \mathbb{R}$:
$q_k(f) = f(0)^2$ fails subadditivity on every prefix subspace $S_k < \top$. -/
theorem exists_not_isSubspaceSeminorm :
    ∃ (S : ℕ → Submodule ℝ (ℕ → ℝ)) (p : ℕ → (ℕ → ℝ) → ℝ),
      (∀ k : ℕ, S k < ⊤) ∧ ∀ k : ℕ, ¬ IsSubspaceSeminorm (S k) (p k) := by
  refine ⟨prefixZeroSubmodule, fun _ f ↦ f 0 ^ 2, prefixZeroSubmodule_lt_top, fun k h ↦ ?_⟩
  let e₀ : ℕ → ℝ := fun m ↦ if m = 0 then 1 else 0
  have he₀ : e₀ ∈ prefixZeroSubmodule k :=
    fun m hm ↦ by simp [e₀, Nat.ne_of_gt (Nat.zero_lt_of_lt hm)]
  have hadd := h.add_le he₀ he₀
  simp only [e₀, Pi.add_apply, ↓reduceIte] at hadd; norm_num at hadd

end SubspaceSeminorms

section ConsistencyAndStability

variable {I F : Type*} [AddCommGroup F] [Module ℝ F]

/-- Random-grid local consistency ($\overline{H}_1$) of weak order $\alpha \in \mathbb{R}$ on
$(A, \psi, T)$: for every $i \in A$, there exists $C > 0$ such that for all $n, l \ge 1$ and
$f \in S_{\psi(i)}$, $(P_{h_l} - Q_{n, l}) f \in S_i$ and
$p_i((P_{h_l} - Q_{n, l}) f) \le C \, p_{\psi(i)}(f) \, h_l^{1 + \alpha}$. -/
def HasRandomGridConsistency (S : I → Submodule ℝ F) (p : I → F → ℝ) (A : Set I)
    (ψ : I → I) (T α : ℝ) (P : ℝ → Module.End ℝ F) (Q : ℕ → ℕ → Module.End ℝ F) : Prop :=
  ∀ i ∈ A, ∃ C > 0, ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ ⦃l : ℕ⦄, 1 ≤ l →
    ∀ f ∈ S (ψ i), (P (gridTimeStep T n l) - Q n l) f ∈ S i ∧
      p i ((P (gridTimeStep T n l) - Q n l) f) ≤ C * p (ψ i) f * (gridTimeStep T n l) ^ (1 + α)

/-- Definitional characterization of `ProbabilityTheory.HasRandomGridConsistency`. -/
@[simp, grind =]
lemma hasRandomGridConsistency_iff {S : I → Submodule ℝ F} {p : I → F → ℝ} {A : Set I}
    {ψ : I → I} {T α : ℝ} {P : ℝ → Module.End ℝ F}
    {Q : ℕ → ℕ → Module.End ℝ F} :
    HasRandomGridConsistency S p A ψ T α P Q ↔
      ∀ i ∈ A, ∃ C > 0, ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ ⦃l : ℕ⦄, 1 ≤ l →
        ∀ f ∈ S (ψ i), (P (gridTimeStep T n l) - Q n l) f ∈ S i ∧
          p i ((P (gridTimeStep T n l) - Q n l) f) ≤
            C * p (ψ i) f * (gridTimeStep T n l) ^ (1 + α) := Iff.rfl

/-- Random-grid uniform stability ($\overline{H}_2$) on $(A, T)$: each $S_i$ ($i \in A$) is
invariant under $P_t$ ($0 \le t \le T$) and $Q_{n, l}$ ($n, l \ge 1$), and there exists $C > 0$
with $p_i(Q_{n, l}^j f) + p_i(P_t f) \le C \, p_i(f)$ for $j \le n^l$, $0 \le t \le T$, and
$f \in S_i$. -/
def HasRandomGridStability (S : I → Submodule ℝ F) (p : I → F → ℝ) (A : Set I) (T : ℝ)
    (P : ℝ → Module.End ℝ F) (Q : ℕ → ℕ → Module.End ℝ F) : Prop :=
  ∀ i ∈ A, (∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ T → ∀ f ∈ S i, P t f ∈ S i) ∧
    (∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ ⦃l : ℕ⦄, 1 ≤ l →
      ∀ f ∈ S i, Q n l f ∈ S i) ∧
    ∃ C > 0, ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ ⦃l : ℕ⦄, 1 ≤ l →
      ∀ ⦃j : ℕ⦄, j ≤ n ^ l → ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ T →
        ∀ f ∈ S i, p i ((Q n l ^ j) f) + p i (P t f) ≤ C * p i f

/-- Definitional characterization of `ProbabilityTheory.HasRandomGridStability`. -/
@[simp, grind =]
lemma hasRandomGridStability_iff {S : I → Submodule ℝ F} {p : I → F → ℝ} {A : Set I}
    {T : ℝ} {P : ℝ → Module.End ℝ F} {Q : ℕ → ℕ → Module.End ℝ F} :
    HasRandomGridStability S p A T P Q ↔
      ∀ i ∈ A, (∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ T → ∀ f ∈ S i, P t f ∈ S i) ∧
        (∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ ⦃l : ℕ⦄, 1 ≤ l →
          ∀ f ∈ S i, Q n l f ∈ S i) ∧
        ∃ C > 0, ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ ⦃l : ℕ⦄, 1 ≤ l →
          ∀ ⦃j : ℕ⦄, j ≤ n ^ l → ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ T →
            ∀ f ∈ S i, p i ((Q n l ^ j) f) + p i (P t f) ≤ C * p i f := Iff.rfl

end ConsistencyAndStability

/-! ### Two-scale boosted error identity, submodule invariance, and Euler witnesses -/

section ErrorIdentityAndInvariance

open Finset

private lemma pow_sub_pow_eq_sum {R : Type*} [Ring R] (A B : R) :
    ∀ m : ℕ, A ^ m - B ^ m = ∑ k ∈ range m, B ^ (m - 1 - k) * (A - B) * A ^ k
  | 0 => by simp
  | m + 1 => by
    rw [sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    have hsplit : (∑ k ∈ range m, B ^ (m - k) * (A - B) * A ^ k) =
        B * ∑ k ∈ range m, B ^ (m - 1 - k) * (A - B) * A ^ k := by
      rw [mul_sum]; refine sum_congr rfl fun k hk ↦ ?_
      rw [mem_range] at hk
      rw [show m - k = (m - 1 - k) + 1 by omega, pow_succ']; simp only [mul_assoc]
    rw [hsplit, ← pow_sub_pow_eq_sum A B m, pow_succ', pow_succ', mul_sub, sub_mul]; abel

section Ring

variable {R : Type*} [Ring R] {F : Type*} [AddCommGroup F] [Module R F]

/-- Fundamental two-scale error identity for `boostedStepOp` when $P_{\mathrm{coarse}} =
P_{\mathrm{fine}}^n$. -/
theorem sub_boostedStepOp_add_two_eq (Q : ℕ → Module.End R F) (P_coarse P_fine : Module.End R F)
    (n ν l m : ℕ) (hP : P_coarse = P_fine ^ n) :
    P_coarse ^ m - boostedStepOp Q n (ν + 2) l m =
      (∑ k ∈ range m,
        Q l ^ (m - 1 - k) * (P_fine ^ n - boostedStepOp Q n (ν + 1) (l + 1) n) * P_coarse ^ k) +
      ∑ r ∈ range (ν + 1), ∑ k ∈ range m,
        Q l ^ (m - 1 - k) * (boostedStepOp Q n (r + 1) (l + 1) n - boostedStepOp Q n r (l + 1) n) *
          (P_coarse ^ k - boostedStepOp Q n (ν + 1 - r) l k) := by
  rw [boostedStepOp_add_two, sub_add_eq_sub_sub, pow_sub_pow_eq_sum P_coarse (Q l) m]
  have htel_r : ∑ r ∈ range (ν + 1),
      (boostedStepOp Q n (r + 1) (l + 1) n - boostedStepOp Q n r (l + 1) n) =
      boostedStepOp Q n (ν + 1) (l + 1) n - Q l := by
    simpa using sum_range_sub (fun r ↦ boostedStepOp Q n r (l + 1) n) (ν + 1)
  have hsum_r : (∑ r ∈ range (ν + 1), ∑ k ∈ range m,
        Q l ^ (m - 1 - k) * (boostedStepOp Q n (r + 1) (l + 1) n - boostedStepOp Q n r (l + 1) n) *
          boostedStepOp Q n (ν + 1 - r) l k) =
      (∑ k ∈ range m,
        Q l ^ (m - 1 - k) * (boostedStepOp Q n (ν + 1) (l + 1) n - Q l) * P_coarse ^ k) -
      ∑ r ∈ range (ν + 1), ∑ k ∈ range m,
        Q l ^ (m - 1 - k) * (boostedStepOp Q n (r + 1) (l + 1) n - boostedStepOp Q n r (l + 1) n) *
          (P_coarse ^ k - boostedStepOp Q n (ν + 1 - r) l k) := by
    have hinner : ∀ r ∈ range (ν + 1), (∑ k ∈ range m, Q l ^ (m - 1 - k) *
          (boostedStepOp Q n (r + 1) (l + 1) n - boostedStepOp Q n r (l + 1) n) *
          boostedStepOp Q n (ν + 1 - r) l k) =
        (∑ k ∈ range m, Q l ^ (m - 1 - k) *
          (boostedStepOp Q n (r + 1) (l + 1) n - boostedStepOp Q n r (l + 1) n) * P_coarse ^ k) -
        ∑ k ∈ range m, Q l ^ (m - 1 - k) *
          (boostedStepOp Q n (r + 1) (l + 1) n - boostedStepOp Q n r (l + 1) n) *
          (P_coarse ^ k - boostedStepOp Q n (ν + 1 - r) l k) := fun r _ ↦ by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun k _ ↦ by rw [← mul_sub, sub_sub_self]
    rw [sum_congr rfl hinner, sum_sub_distrib, sum_comm]; congr 1
    exact sum_congr rfl fun k _ ↦ by rw [← sum_mul, ← mul_sum, htel_r]
  have hfirst : (∑ k ∈ range m, Q l ^ (m - 1 - k) * (P_coarse - Q l) * P_coarse ^ k) -
      (∑ k ∈ range m,
        Q l ^ (m - 1 - k) * (boostedStepOp Q n (ν + 1) (l + 1) n - Q l) * P_coarse ^ k) =
      ∑ k ∈ range m,
        Q l ^ (m - 1 - k) * (P_fine ^ n - boostedStepOp Q n (ν + 1) (l + 1) n) * P_coarse ^ k := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun k _ ↦ by rw [hP, ← sub_mul, ← mul_sub, sub_sub_sub_cancel_right]
  rw [hsum_r, ← hfirst]; abel

/-- Submodule invariance of `boostedStepOp`: if $Q_l(S) \subseteq S$ for all $l \ge 1$, then
$\mathcal{B}_{\nu, l, m}(Q, n)(S) \subseteq S$ whenever $(\nu \ge 1 \wedge l \ge 1)$ or
$l \ge 2$. -/
theorem boostedStepOp_mem_submodule {S : Submodule R F} {Q : ℕ → Module.End R F}
    (hQ : ∀ ⦃l : ℕ⦄, 1 ≤ l → ∀ f ∈ S, Q l f ∈ S) (n : ℕ) :
    ∀ ν l m : ℕ, (1 ≤ ν ∧ 1 ≤ l ∨ 2 ≤ l) → ∀ f ∈ S,
      boostedStepOp Q n ν l m f ∈ S
  | 0, l, _, h, f, hf => by rw [boostedStepOp_zero]; exact hQ (by omega) f hf
  | 1, l, m, h, f, hf => by
    rw [boostedStepOp_one, pow_apply_eq_iterate]
    exact Set.MapsTo.iterate (fun _ ↦ hQ (by omega) _) m hf
  | ν + 2, l, m, h, f, hf => by
    have hl1 : 1 ≤ l := by omega
    rw [boostedStepOp, LinearMap.add_apply]
    refine S.add_mem
      (pow_apply_eq_iterate (Q l) m f ▸ Set.MapsTo.iterate (fun _ ↦ hQ hl1 _) m hf) ?_
    rw [LinearMap.sum_apply]; refine S.sum_mem fun r _ ↦ ?_
    rw [LinearMap.sum_apply]; refine S.sum_mem fun k _ ↦ ?_
    simp only [mul_apply_eq_comp, LinearMap.sub_apply]
    have h1 := boostedStepOp_mem_submodule hQ n (ν + 1 - (r : ℕ)) l k
      (Or.inl ⟨by omega, hl1⟩) f hf
    refine pow_apply_eq_iterate (Q l) (m - 1 - k) _ ▸
      Set.MapsTo.iterate (fun _ ↦ hQ hl1 _) (m - 1 - k) (S.sub_mem ?_ ?_)
    · exact boostedStepOp_mem_submodule hQ n ((r : ℕ) + 1) (l + 1) n
        (Or.inl ⟨by omega, by omega⟩) _ h1
    · exact boostedStepOp_mem_submodule hQ n (r : ℕ) (l + 1) n (Or.inr (by omega)) _ h1
termination_by ν _ _ _ _ _ => ν
decreasing_by
  · omega
  · exact Nat.succ_lt_succ r.isLt
  · exact Nat.lt_succ_of_lt r.isLt

/-- Submodule invariance of `randomGridBoostedOp` for all boosting orders $\nu \ge 1$. -/
theorem randomGridBoostedOp_mem_submodule {S : Submodule R F} {Q : ℕ → Module.End R F}
    (hQ : ∀ ⦃l : ℕ⦄, 1 ≤ l → ∀ f ∈ S, Q l f ∈ S) (n : ℕ) {ν : ℕ}
    (hν : 1 ≤ ν) {f : F} (hf : f ∈ S) : randomGridBoostedOp Q n ν f ∈ S :=
  boostedStepOp_mem_submodule hQ n ν 1 n (Or.inl ⟨hν, le_rfl⟩) f hf

end Ring

end ErrorIdentityAndInvariance

section ExponentialEulerWitnesses

section Module

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- Scalar exponential semigroup $P_t = e^{a t} \mathrm{id} \in \mathrm{End}_{\mathbb{R}}(F)$. -/
noncomputable def expSemigroupOp (a t : ℝ) : Module.End ℝ F :=
  Real.exp (a * t) • (1 : Module.End ℝ F)

/-- Definitional expansion of `ProbabilityTheory.expSemigroupOp`. -/
lemma expSemigroupOp_def (a t : ℝ) :
    (expSemigroupOp a t : Module.End ℝ F) = Real.exp (a * t) • (1 : Module.End ℝ F) := rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.expSemigroupOp`. -/
@[simp, grind =]
lemma expSemigroupOp_apply (a t : ℝ) (f : F) :
    expSemigroupOp a t f = Real.exp (a * t) • f := rfl

/-- At time $t = 0$, `ProbabilityTheory.expSemigroupOp` equals the identity endomorphism. -/
@[simp]
lemma expSemigroupOp_zero (a : ℝ) : (expSemigroupOp a 0 : Module.End ℝ F) = 1 := by
  ext f; simp

/-- Semigroup law $P_{s + t} = P_s P_t$ for `ProbabilityTheory.expSemigroupOp`. -/
lemma expSemigroupOp_add (a s t : ℝ) :
    (expSemigroupOp a (s + t) : Module.End ℝ F) = expSemigroupOp a s * expSemigroupOp a t := by
  ext f; simp [mul_add, Real.exp_add, smul_smul, mul_comm]

/-- One-step explicit Euler operator $Q_{n, l} = (1 + a h_l(T, n)) \mathrm{id} \in
\mathrm{End}_{\mathbb{R}}(F)$. -/
noncomputable def eulerStepOp (a T : ℝ) (n l : ℕ) : Module.End ℝ F :=
  (1 + a * gridTimeStep T n l) • (1 : Module.End ℝ F)

/-- Definitional expansion of `ProbabilityTheory.eulerStepOp`. -/
lemma eulerStepOp_def (a T : ℝ) (n l : ℕ) :
    (eulerStepOp a T n l : Module.End ℝ F) =
      (1 + a * gridTimeStep T n l) • (1 : Module.End ℝ F) := rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.eulerStepOp`. -/
@[simp, grind =]
lemma eulerStepOp_apply (a T : ℝ) (n l : ℕ) (f : F) :
    eulerStepOp a T n l f = (1 + a * gridTimeStep T n l) • f := rfl

/-- Pointwise evaluation of the $j$-th iterate $(Q_{n, l}^{\mathrm{Euler}})^j f =
(1 + a h_l(T, n))^j f$. -/
lemma eulerStepOp_pow_apply (a T : ℝ) (n l j : ℕ) (f : F) :
    (eulerStepOp a T n l ^ j) f = (1 + a * gridTimeStep T n l) ^ j • f := by
  rw [eulerStepOp_def, smul_pow, one_pow]; rfl

end Module

/-- Local consistency ($\overline{H}_1$) of weak order $\alpha = 1$ for `expSemigroupOp` and
`eulerStepOp` on any normed real space $E$ with horizon $T > 0$. -/
theorem hasRandomGridConsistency_expSemigroupOp_eulerStepOp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℝ) {T : ℝ} (hT : 0 < T) :
    HasRandomGridConsistency (fun _ : ℕ ↦ (⊤ : Submodule ℝ E))
      (fun _ : ℕ ↦ (Norm.norm : E → ℝ)) Set.univ (fun k ↦ k + 1) T 1
      (expSemigroupOp a) (eulerStepOp a T) := by
  intro _ _
  refine ⟨Real.exp (|a| * T) * (|a| ^ 2 + 1), by positivity,
    fun n hn l _ f _ ↦ ⟨trivial, ?_⟩⟩
  have hh_pos : 0 < gridTimeStep T n l := gridTimeStep_pos hT hn l
  have hh_le : gridTimeStep T n l ≤ T := gridTimeStep_le_self hT.le hn l
  simp only [LinearMap.sub_apply, expSemigroupOp_apply, eulerStepOp_apply, ← sub_smul, norm_smul,
    Real.norm_eq_abs]
  have hexp_le : Real.exp |a * gridTimeStep T n l| ≤ Real.exp (|a| * T) :=
    Real.exp_le_exp.mpr (by
      rw [abs_mul, abs_of_pos hh_pos]; exact mul_le_mul_of_nonneg_left hh_le (abs_nonneg a))
  have hrem : |Real.exp (a * gridTimeStep T n l) - (1 + a * gridTimeStep T n l)| ≤
      (a * gridTimeStep T n l) ^ 2 * Real.exp |a * gridTimeStep T n l| := by
    set x : ℝ := a * gridTimeStep T n l
    have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at h
    rwa [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at h
  rw [show (gridTimeStep T n l) ^ (1 + (1 : ℝ)) = (gridTimeStep T n l) ^ 2 by
    rw [show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
  have hsq : (a * gridTimeStep T n l) ^ 2 ≤ (|a| ^ 2 + 1) * (gridTimeStep T n l) ^ 2 := by
    rw [mul_pow, ← sq_abs a]; exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  calc |Real.exp (a * gridTimeStep T n l) - (1 + a * gridTimeStep T n l)| * ‖f‖
      ≤ ((a * gridTimeStep T n l) ^ 2 * Real.exp |a * gridTimeStep T n l|) * ‖f‖ :=
        mul_le_mul_of_nonneg_right hrem (norm_nonneg f)
    _ ≤ (((|a| ^ 2 + 1) * (gridTimeStep T n l) ^ 2) * Real.exp (|a| * T)) * ‖f‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hsq hexp_le (Real.exp_pos _).le (by positivity)) (norm_nonneg f)
    _ = Real.exp (|a| * T) * (|a| ^ 2 + 1) * ‖f‖ * (gridTimeStep T n l) ^ 2 := by ring

/-- Uniform stability ($\overline{H}_2$) on $[0, T]$ for `expSemigroupOp` and `eulerStepOp` on any
normed real space $E$ with horizon $T > 0$. -/
theorem hasRandomGridStability_expSemigroupOp_eulerStepOp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℝ) {T : ℝ} (hT : 0 < T) :
    HasRandomGridStability (fun _ : ℕ ↦ (⊤ : Submodule ℝ E))
      (fun _ : ℕ ↦ (Norm.norm : E → ℝ)) Set.univ T (expSemigroupOp a) (eulerStepOp a T) := by
  intro _ _
  refine ⟨fun _ _ _ _ _ ↦ trivial, fun _ _ _ _ _ _ ↦ trivial,
    2 * Real.exp (|a| * T), by positivity, fun n hn l _ j hj t ht0 htT f _ ↦ ?_⟩
  simp only [eulerStepOp_pow_apply, expSemigroupOp_apply, norm_smul, Real.norm_eq_abs]
  have hh_nn : 0 ≤ gridTimeStep T n l := gridTimeStep_nonneg hT.le n l
  have hQ_bound : |(1 + a * gridTimeStep T n l) ^ j| ≤ Real.exp (|a| * T) := by
    rw [abs_pow]
    have h1 : |1 + a * gridTimeStep T n l| ≤ 1 + |a| * gridTimeStep T n l :=
      (abs_add_le _ _).trans_eq (by rw [abs_one, abs_mul, abs_of_nonneg hh_nn])
    have hlin : 1 + |a| * gridTimeStep T n l ≤ Real.exp (|a| * gridTimeStep T n l) := by
      linarith [Real.add_one_le_exp (|a| * gridTimeStep T n l)]
    have h3 : (Real.exp (|a| * gridTimeStep T n l)) ^ j ≤ Real.exp (|a| * T) := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ((by ring : (j : ℝ) * (|a| * gridTimeStep T n l) =
        |a| * ((j : ℝ) * gridTimeStep T n l)).trans_le ?_)
      exact mul_le_mul_of_nonneg_left (nsmul_gridTimeStep_le hT.le hn hj) (abs_nonneg a)
    exact (pow_le_pow_left₀ (abs_nonneg _) h1 j).trans
      ((pow_le_pow_left₀ (by positivity) hlin j).trans h3)
  have hP_bound : |Real.exp (a * t)| ≤ Real.exp (|a| * T) := by
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul, abs_of_nonneg ht0]; exact mul_le_mul_of_nonneg_left htT (abs_nonneg a)
  exact (add_le_add (mul_le_mul_of_nonneg_right hQ_bound (norm_nonneg f))
    (mul_le_mul_of_nonneg_right hP_bound (norm_nonneg f))).trans_eq (by ring)

/-- Negative witness for `HasRandomGridConsistency`: $(P_t = \mathrm{id}_{\mathbb{R}}, Q_{n, l} =
0)$ fails local consistency at $T = 1, \alpha = 1$. -/
theorem not_hasRandomGridConsistency_id_zero :
    ¬ HasRandomGridConsistency (fun _ : ℕ ↦ (⊤ : Submodule ℝ ℝ))
        (fun _ : ℕ ↦ (Norm.norm : ℝ → ℝ)) Set.univ id 1 1 (fun _ ↦ 1) (fun _ _ ↦ 0) := by
  intro h
  obtain ⟨C, _, hbound⟩ := h 0 trivial
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hb := (hbound (by omega : 1 ≤ n + 1) le_rfl (1 : ℝ) trivial).2
  simp only [one_apply_eq_self, sub_zero, norm_one, mul_one, gridTimeStep_apply, pow_one,
    one_div] at hb
  rw [show (((n + 1 : ℕ) : ℝ)⁻¹) ^ (1 + (1 : ℝ)) = (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ by
    rw [show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]] at hb
  have h1 : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ C := by
    have := (le_mul_inv_iff₀ (sq_pos_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℕ)))).mp hb
    linarith
  push_cast at h1; nlinarith

/-- Negative witness for `HasRandomGridStability`: $(P_t = \mathrm{id}_{\mathbb{R}}, Q_{n, l} =
2\,\mathrm{id}_{\mathbb{R}})$ fails uniform stability on $[0, 1]$. -/
theorem not_hasRandomGridStability_id_two :
    ¬ HasRandomGridStability (fun _ : ℕ ↦ (⊤ : Submodule ℝ ℝ))
        (fun _ : ℕ ↦ (Norm.norm : ℝ → ℝ)) Set.univ 1 (fun _ ↦ 1)
        (fun _ _ ↦ (2 : ℝ) • (1 : Module.End ℝ ℝ)) := by
  intro h
  obtain ⟨_, _, C, _, hstab⟩ := h 0 trivial
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hb := hstab (by omega : 1 ≤ n + 1) le_rfl (by simp : n + 1 ≤ (n + 1) ^ 1) le_rfl
    zero_le_one (1 : ℝ) trivial
  simp only [smul_pow, one_pow, LinearMap.smul_apply, one_apply_eq_self, smul_eq_mul, mul_one,
    norm_one, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1))] at hb
  have h2pow : (n : ℝ) + 1 ≤ (2 : ℝ) ^ (n + 1) := by exact_mod_cast Nat.lt_two_pow_self.le
  linarith

private lemma expSemigroupOp_one_one_ne_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : (expSemigroupOp 1 1 : Module.End ℝ E) ≠ 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  intro h
  have hv1 := LinearMap.congr_fun h v
  simp only [expSemigroupOp_apply, mul_one, one_apply_eq_self] at hv1
  rcases smul_eq_zero.mp (by rw [sub_smul, one_smul, hv1, sub_self] :
      (Real.exp 1 - 1) • v = 0) with hexp | rfl
  · linarith [Real.one_lt_exp_iff.mpr zero_lt_one]
  · exact hv rfl

/-- Non-vacuity witness for `HasRandomGridConsistency` on any nontrivial normed space $E$. -/
theorem exists_hasRandomGridConsistency {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] :
    ∃ (P : ℝ → Module.End ℝ E) (Q : ℕ → ℕ → Module.End ℝ E),
      P 1 ≠ 1 ∧ HasRandomGridConsistency (fun _ : ℕ ↦ (⊤ : Submodule ℝ E))
        (fun _ : ℕ ↦ (Norm.norm : E → ℝ)) Set.univ (fun k ↦ k + 1) 1 1 P Q :=
  ⟨expSemigroupOp 1, eulerStepOp 1 1, expSemigroupOp_one_one_ne_one,
    hasRandomGridConsistency_expSemigroupOp_eulerStepOp 1 zero_lt_one⟩

/-- Non-vacuity witness for `HasRandomGridStability` on any nontrivial normed space $E$. -/
theorem exists_hasRandomGridStability {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] :
    ∃ (P : ℝ → Module.End ℝ E) (Q : ℕ → ℕ → Module.End ℝ E),
      P 1 ≠ 1 ∧ Q 1 1 ≠ 0 ∧ HasRandomGridStability (fun _ : ℕ ↦ (⊤ : Submodule ℝ E))
        (fun _ : ℕ ↦ (Norm.norm : E → ℝ)) Set.univ 1 P Q := by
  refine ⟨expSemigroupOp 1, eulerStepOp 1 1, expSemigroupOp_one_one_ne_one, ?_,
    hasRandomGridStability_expSemigroupOp_eulerStepOp 1 zero_lt_one⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  intro h
  have hv0 := LinearMap.congr_fun h v
  simp only [eulerStepOp_apply, gridTimeStep_apply, LinearMap.zero_apply] at hv0
  rcases smul_eq_zero.mp hv0 with hnum | rfl
  · norm_num at hnum
  · exact hv rfl

end ExponentialEulerWitnesses

end ProbabilityTheory
