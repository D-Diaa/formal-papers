module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Local Newvector Filtrations, Compact-Subgroup Averaging, and Exponential Laurent Algebras

Functional-analytic, representation-theoretic, and harmonic-analytic foundations for local
newvector filtrations, compact-subgroup averaging projections, multivariate exponential Laurent
polynomial subalgebras, and finite-product additive character orthogonality:

* **Unitary fixed submodules and compact-subgroup averaging**: for a unitary representation
  $\pi : K \to \mathcal{U}(H)$ on a complex Hilbert space $H$, the fixed-vector subspace
  $H^S = \{v \in H \mid \forall k \in S,\, \pi(k)v = v\}$ (`AutomorphicForm.fixedSubmodule`) is
  closed and antitone in $S$. Averaging over $S$ with respect to a left-$S$-invariant measure $\mu$
  (`AutomorphicForm.subgroupAvg`) lands in $H^S$, scales $H^S$ by $\mu(S)$, and annihilates
  $(H^S)^\perp$.
* **Adapted newvector filtrations**: along an antitone subgroup filtration $(K_f)_{f \ge 0}$ with
  conductor $n_0$ and an adapted Gram–Schmidt basis $(W_j)_{j \ge 0}$
  (`AutomorphicForm.IsAdaptedNewvectorBasis`), the averaging projection satisfies the sharp cutoff
  formula $\int_{K_f} \pi(k) W_j\, d\mu(k) = \mathbf{1}_{j + n_0 \le f}\, \mu(K_f)\, W_j$
  (`AutomorphicForm.subgroupAvg_adaptedNewvectorBasis`), together with combinatorial index
  vanishing, uniqueness at the conductor, and finiteness corollaries.
* **Right-$K$-invariant functional collapse**: via Fréchet–Riesz representation, every
  $\pi$-invariant continuous linear functional $L : H \to \mathbb{C}$
  (`AutomorphicForm.IsInvariantFunctional`) vanishes on $(H^K)^\perp$ and collapses orthonormal
  expansions over one-dimensional $K$-fixed lines to a single term
  (`AutomorphicForm.IsInvariantFunctional.tsum_mul_eq_single_of_span_eq`).
* **Exponential Laurent polynomial subalgebra**: $\mathbb{C}[q^{\pm z_1}, \dots, q^{\pm z_r}]$
  (`AutomorphicForm.expLaurentSubalgebra`) consists of entire holomorphic functions on
  $\mathbb{C}^r$ (`AutomorphicForm.differentiable_of_mem_expLaurentSubalgebra`), is closed under
  coordinate reindexing and finite bilinear sums, and excludes non-holomorphic maps such as
  $z \mapsto \mathrm{Re}(z_0)$.
* **Product additive character orthogonality**: finite-product character sums and normalized
  averages over $A^d$ evaluate to indicators of triviality
  (`AutomorphicForm.sum_prod_addChar_eq_ite`, `AutomorphicForm.avg_prod_addChar_eq_ite`).

## Main declarations

- **Fixed submodules & subgroup averaging**: `AutomorphicForm.fixedSubmodule`,
  `AutomorphicForm.isClosed_fixedSubmodule`, `AutomorphicForm.subgroupAvg`,
  `AutomorphicForm.subgroupAvg_eq_smul_of_mem_fixedSubmodule`,
  `AutomorphicForm.inv_measureReal_smul_subgroupAvg_of_mem_fixedSubmodule`,
  `AutomorphicForm.subgroupAvg_mem_fixedSubmodule`,
  `AutomorphicForm.subgroupAvg_eq_zero_of_mem_orthogonal`.
- **Adapted newvector filtrations**: `AutomorphicForm.IsAdaptedNewvectorBasis`,
  `AutomorphicForm.subgroupAvg_adaptedNewvectorBasis`,
  `AutomorphicForm.IsAdaptedNewvectorBasis.subgroupAvg_eq_zero_of_lt_conductor`,
  `AutomorphicForm.newvector_index_empty_of_gt`,
  `AutomorphicForm.newvector_index_unique_of_eq`, `AutomorphicForm.newvector_index_finite`.
- **Invariant functionals**: `AutomorphicForm.IsInvariantFunctional`,
  `AutomorphicForm.IsInvariantFunctional.rieszRep_mem_fixedSubmodule`,
  `AutomorphicForm.IsInvariantFunctional.eq_zero_of_mem_orthogonal`,
  `AutomorphicForm.IsInvariantFunctional.eq_zero_of_fixedSubmodule_eq_bot`,
  `AutomorphicForm.IsInvariantFunctional.tsum_mul_eq_single_of_orthonormal`,
  `AutomorphicForm.IsInvariantFunctional.tsum_mul_eq_single_of_span_eq`,
  `AutomorphicForm.IsInvariantFunctional.sum_mul_eq_single_of_span_eq`.
- **Exponential Laurent polynomials**: `AutomorphicForm.expCoord`, `AutomorphicForm.expCoordInv`,
  `AutomorphicForm.expLaurentSubalgebra`, `AutomorphicForm.differentiable_expCoord`,
  `AutomorphicForm.differentiable_expCoordInv`,
  `AutomorphicForm.differentiable_of_mem_expLaurentSubalgebra`,
  `AutomorphicForm.differentiable_coord_of_mem_expLaurentSubalgebra`,
  `AutomorphicForm.comp_reindex_mem_expLaurentSubalgebra`,
  `AutomorphicForm.sum_mul_mem_expLaurentSubalgebra`.
- **Product additive character orthogonality**:
  `AutomorphicForm.sum_fintype_prod_addChar_eq_ite`,
  `AutomorphicForm.sum_prod_addChar_eq_ite`, `AutomorphicForm.avg_prod_addChar_eq_ite`,
  `AutomorphicForm.sum_prod_addChar_mul_inv_eq_ite`.
-/

@[expose] public section

namespace AutomorphicForm

/-! ### 1. Nested Invariant Filtrations & Compact-Subgroup Averaging on Hilbert Spaces -/

section FixedSubmodule

open scoped InnerProductSpace

variable {K H : Type*} [Group K] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The $\mathbb{C}$-linear subspace $H^S = \{v \in H \mid \forall k \in S,\, \pi(k)v = v\}$ of
vectors fixed by every element of a subset $S \subseteq K$ under a unitary representation
$\pi : K \to \mathcal{U}(H)$. -/
def fixedSubmodule (π : K →* (H ≃ₗᵢ[ℂ] H)) (S : Set K) : Submodule ℂ H where
  carrier := {v : H | ∀ k ∈ S, π k v = v}
  add_mem' {u v} hu hv k hk := by simp [hu k hk, hv k hk]
  zero_mem' _ _ := by simp
  smul_mem' c {v} hv k hk := by simp [hv k hk]

/-- Definitional carrier equation for `AutomorphicForm.fixedSubmodule`. -/
lemma fixedSubmodule_def (π : K →* (H ≃ₗᵢ[ℂ] H)) (S : Set K) :
    (fixedSubmodule π S : Set H) = {v : H | ∀ k ∈ S, π k v = v} := rfl

@[simp, grind =]
lemma mem_fixedSubmodule_iff (π : K →* (H ≃ₗᵢ[ℂ] H)) (S : Set K) {v : H} :
    v ∈ fixedSubmodule π S ↔ ∀ k ∈ S, π k v = v := Iff.rfl

/-- Fixed submodules reverse inclusion of subsets:
$S_1 \subseteq S_2 \implies H^{S_2} \le H^{S_1}$. -/
theorem fixedSubmodule_antitone (π : K →* (H ≃ₗᵢ[ℂ] H)) :
    Antitone (fixedSubmodule π) :=
  fun _ _ hS _ hv k hk ↦ hv k (hS hk)

/-- An antitone subgroup filtration induces a monotone filtration of fixed submodules. -/
theorem monotone_fixedSubmodule_of_antitone (π : K →* (H ≃ₗᵢ[ℂ] H)) {Kfilt : ℕ → Subgroup K}
    (hK : Antitone Kfilt) :
    Monotone fun n ↦ fixedSubmodule π (Kfilt n : Set K) :=
  fun _ _ hmn ↦ fixedSubmodule_antitone π (hK hmn)

/-- For any unitary representation $\pi$ and subset $S \subseteq K$, the fixed submodule $H^S$ is
topologically closed in $H$. -/
theorem isClosed_fixedSubmodule (π : K →* (H ≃ₗᵢ[ℂ] H)) (S : Set K) :
    IsClosed (fixedSubmodule π S : Set H) := by
  have hEq : (fixedSubmodule π S : Set H) = ⋂ k ∈ S, {v : H | π k v = v} := by
    ext v
    simp [fixedSubmodule_def]
  rw [hEq]
  exact isClosed_biInter fun k _ ↦ isClosed_eq (π k).continuous continuous_id

/-- When $H$ is complete, the closed fixed submodule $H^S$ is complete. -/
theorem completeSpace_fixedSubmodule [CompleteSpace H] (π : K →* (H ≃ₗᵢ[ℂ] H)) (S : Set K) :
    CompleteSpace (fixedSubmodule π S) :=
  (isClosed_fixedSubmodule π S).completeSpace_coe

end FixedSubmodule

section SubgroupAveraging

open MeasureTheory
open scoped InnerProductSpace

variable {K H : Type*} [Group K] [MeasurableSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The unnormalized Bochner average $\int_S \pi(k) v \, d\mu(k)$ of a vector $v \in H$ over a
subset $S \subseteq K$ under a unitary representation $\pi : K \to \mathcal{U}(H)$. -/
noncomputable def subgroupAvg (π : K →* (H ≃ₗᵢ[ℂ] H)) (μ : Measure K) (S : Set K) (v : H) : H :=
  ∫ k in S, π k v ∂μ

/-- Definitional equation for `AutomorphicForm.subgroupAvg`. -/
lemma subgroupAvg_def (π : K →* (H ≃ₗᵢ[ℂ] H)) (μ : Measure K) (S : Set K) (v : H) :
    subgroupAvg π μ S v = ∫ k in S, π k v ∂μ := rfl

@[simp, grind =]
lemma subgroupAvg_zero (π : K →* (H ≃ₗᵢ[ℂ] H)) (μ : Measure K) (S : Set K) :
    subgroupAvg π μ S 0 = 0 := by
  simp [subgroupAvg]

/-- Additivity of `AutomorphicForm.subgroupAvg` on vectors whose orbits are Bochner integrable on
$S$. -/
theorem subgroupAvg_add (π : K →* (H ≃ₗᵢ[ℂ] H)) (μ : Measure K) (S : Set K) {u v : H}
    (hu : IntegrableOn (fun k ↦ π k u) S μ) (hv : IntegrableOn (fun k ↦ π k v) S μ) :
    subgroupAvg π μ S (u + v) = subgroupAvg π μ S u + subgroupAvg π μ S v := by
  simp only [subgroupAvg, map_add]
  exact integral_add hu hv

/-- $\mathbb{C}$-homogeneity of `AutomorphicForm.subgroupAvg`. -/
theorem subgroupAvg_smul (π : K →* (H ≃ₗᵢ[ℂ] H)) (μ : Measure K) (S : Set K) (c : ℂ) (v : H) :
    subgroupAvg π μ S (c • v) = c • subgroupAvg π μ S v := by
  simp only [subgroupAvg, map_smul, integral_smul]

/-- Every $S$-fixed vector has a Bochner integrable orbit on any null-measurable set $S$ of finite
measure. -/
theorem integrableOn_of_mem_fixedSubmodule (π : K →* (H ≃ₗᵢ[ℂ] H)) {μ : Measure K} {S : Set K}
    {v : H} (hS : NullMeasurableSet S μ) (hμS : μ S ≠ ⊤) (hv : v ∈ fixedSubmodule π S) :
    IntegrableOn (fun k ↦ π k v) S μ := by
  refine (integrableOn_const hμS).congr_fun_ae ?_
  filter_upwards [ae_restrict_mem₀ hS] with k hk
  exact (hv k hk).symm

/-- Averaging an $S$-fixed vector over a null-measurable set $S$ scales it by $\mu(S)$. -/
theorem subgroupAvg_eq_smul_of_mem_fixedSubmodule [CompleteSpace H] (π : K →* (H ≃ₗᵢ[ℂ] H))
    {μ : Measure K} {S : Set K} {v : H}
    (hS : NullMeasurableSet S μ) (hv : v ∈ fixedSubmodule π S) :
    subgroupAvg π μ S v = (μ.real S) • v := by
  rw [subgroupAvg, setIntegral_congr_fun₀ hS (fun k hk ↦ hv k hk), setIntegral_const]

/-- Normalized averaging over a null-measurable set $S$ of positive finite measure acts as the
identity on $H^S$. -/
theorem inv_measureReal_smul_subgroupAvg_of_mem_fixedSubmodule [CompleteSpace H]
    (π : K →* (H ≃ₗᵢ[ℂ] H)) {μ : Measure K} {S : Set K} {v : H}
    (hS : NullMeasurableSet S μ) (hμ0 : μ S ≠ 0) (hμtop : μ S ≠ ⊤)
    (hv : v ∈ fixedSubmodule π S) :
    (μ.real S)⁻¹ • subgroupAvg π μ S v = v := by
  rw [subgroupAvg_eq_smul_of_mem_fixedSubmodule π hS hv, smul_smul]
  have hne : μ.real S ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hμ0, hμtop⟩
  rw [inv_mul_cancel₀ hne, one_smul]

/-- Averaging over a subset $S$ whose restricted measure $\mu|_S$ is left-$S$-invariant produces a
vector in the fixed submodule $H^S$. -/
theorem subgroupAvg_mem_fixedSubmodule [MeasurableMul K] [CompleteSpace H]
    (π : K →* (H ≃ₗᵢ[ℂ] H)) {μ : Measure K} {S : Set K}
    (hinv : ∀ k ∈ S, Measure.map (k * ·) (μ.restrict S) = μ.restrict S) (v : H) :
    subgroupAvg π μ S v ∈ fixedSubmodule π S := by
  intro k hk
  calc π k (subgroupAvg π μ S v)
      = π k (∫ x in S, π x v ∂μ) := rfl
    _ = ∫ x in S, (π k).toLinearIsometry (π x v) ∂μ :=
        ((π k).toLinearIsometry.integral_comp_comm _).symm
    _ = ∫ x in S, π (k * x) v ∂μ := by
        simp [map_mul]
    _ = ∫ y, π y v ∂(Measure.map (MeasurableEquiv.mulLeft k) (μ.restrict S)) :=
        (integral_map_equiv (MeasurableEquiv.mulLeft k) (fun y ↦ π y v)).symm
    _ = ∫ y in S, π y v ∂μ := by
        rw [MeasurableEquiv.coe_mulLeft, hinv k hk]

/-- If the fixed submodule $H^S$ is trivial and $\mu|_S$ is left-$S$-invariant, then the averaging
operator over $S$ vanishes identically. -/
theorem subgroupAvg_eq_zero_of_fixedSubmodule_eq_bot [MeasurableMul K] [CompleteSpace H]
    (π : K →* (H ≃ₗᵢ[ℂ] H)) {μ : Measure K} {S : Set K}
    (hinv : ∀ k ∈ S, Measure.map (k * ·) (μ.restrict S) = μ.restrict S)
    (hbot : fixedSubmodule π S = ⊥) (v : H) :
    subgroupAvg π μ S v = 0 := by
  have hmem := subgroupAvg_mem_fixedSubmodule π hinv v
  rw [hbot] at hmem
  exact (Submodule.mem_bot ℂ).mp hmem

/-- Averaging any vector in $(H^S)^\perp$ with Bochner-integrable orbit over a null-measurable set
$S$ carrying a left-$S$-invariant restricted measure yields $0$. -/
theorem subgroupAvg_eq_zero_of_mem_orthogonal [MeasurableMul K] [CompleteSpace H]
    (π : K →* (H ≃ₗᵢ[ℂ] H)) {μ : Measure K} {S : Set K} {v : H}
    (hS : NullMeasurableSet S μ)
    (hinv : ∀ k ∈ S, Measure.map (k * ·) (μ.restrict S) = μ.restrict S)
    (hint : IntegrableOn (fun k ↦ π k v) S μ)
    (hv : v ∈ (fixedSubmodule π S)ᗮ) :
    subgroupAvg π μ S v = 0 := by
  set w : H := subgroupAvg π μ S v
  have hw : w ∈ fixedSubmodule π S := subgroupAvg_mem_fixedSubmodule π hinv v
  have hinner : ⟪w, w⟫_ℂ = 0 := by
    calc ⟪w, w⟫_ℂ
        = innerSL ℂ w (∫ k in S, π k v ∂μ) := rfl
      _ = ∫ k in S, ⟪w, π k v⟫_ℂ ∂μ :=
          ((innerSL ℂ w).integral_comp_comm hint).symm
      _ = ∫ _ in S, (0 : ℂ) ∂μ := by
          refine setIntegral_congr_fun₀ hS fun k hk ↦ ?_
          calc ⟪w, π k v⟫_ℂ = ⟪π k w, π k v⟫_ℂ := by rw [hw k hk]
            _ = ⟪w, v⟫_ℂ := (π k).inner_map_map w v
            _ = 0 := (Submodule.mem_orthogonal _ _).mp hv w hw
      _ = 0 := by simp
  exact inner_self_eq_zero.mp hinner

end SubgroupAveraging

section AdaptedNewvectorBasis

open MeasureTheory
open scoped InnerProductSpace

variable {K H : Type*} [Group K] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A sequence $W : \mathbb{N} \to H$ is an adapted newvector basis for a unitary representation
$\pi : K \to \mathcal{U}(H)$ with subgroup filtration $(K_f)_{f \ge 0}$ and conductor $n_0$ if:
1. $W_j \in H^{K_{n_0 + j}}$ for every $j \in \mathbb{N}$;
2. $H^{K_f} = \bot$ for every $f < n_0$; and
3. $W_j \in (H^{K_f})^\perp$ for every $j, f \in \mathbb{N}$ with $f < n_0 + j$. -/
def IsAdaptedNewvectorBasis (π : K →* (H ≃ₗᵢ[ℂ] H)) (Kfilt : ℕ → Subgroup K) (n₀ : ℕ)
    (W : ℕ → H) : Prop :=
  (∀ j, W j ∈ fixedSubmodule π (Kfilt (n₀ + j) : Set K)) ∧
  (∀ f < n₀, fixedSubmodule π (Kfilt f : Set K) = ⊥) ∧
  (∀ j f, f < n₀ + j → W j ∈ (fixedSubmodule π (Kfilt f : Set K))ᗮ)

/-- Definitional equation for `AutomorphicForm.IsAdaptedNewvectorBasis`. -/
lemma isAdaptedNewvectorBasis_def (π : K →* (H ≃ₗᵢ[ℂ] H)) (Kfilt : ℕ → Subgroup K) (n₀ : ℕ)
    (W : ℕ → H) :
    IsAdaptedNewvectorBasis π Kfilt n₀ W =
      ((∀ j, W j ∈ fixedSubmodule π (Kfilt (n₀ + j) : Set K)) ∧
       (∀ f < n₀, fixedSubmodule π (Kfilt f : Set K) = ⊥) ∧
       (∀ j f, f < n₀ + j → W j ∈ (fixedSubmodule π (Kfilt f : Set K))ᗮ)) := rfl

@[simp, grind =]
lemma isAdaptedNewvectorBasis_iff (π : K →* (H ≃ₗᵢ[ℂ] H)) (Kfilt : ℕ → Subgroup K) (n₀ : ℕ)
    (W : ℕ → H) :
    IsAdaptedNewvectorBasis π Kfilt n₀ W ↔
      (∀ j, W j ∈ fixedSubmodule π (Kfilt (n₀ + j) : Set K)) ∧
      (∀ f < n₀, fixedSubmodule π (Kfilt f : Set K) = ⊥) ∧
      (∀ j f, f < n₀ + j → W j ∈ (fixedSubmodule π (Kfilt f : Set K))ᗮ) := Iff.rfl

/-- **Adapted Gram–Schmidt newvector filtration projection formula**: along an antitone subgroup
filtration $(K_f)_{f \ge 0}$ with adapted basis $W$ at conductor $n_0$, averaging $W_j$ over $K_f$
with respect to a left-$K_f$-invariant measure equals $\mu(K_f) \cdot W_j$ when $j + n_0 \le f$ and
$0$ otherwise. -/
theorem subgroupAvg_adaptedNewvectorBasis [MeasurableSpace K] [MeasurableMul K] [CompleteSpace H]
    {π : K →* (H ≃ₗᵢ[ℂ] H)} {μ : Measure K} {Kfilt : ℕ → Subgroup K} {n₀ : ℕ} {W : ℕ → H}
    (hW : IsAdaptedNewvectorBasis π Kfilt n₀ W) (hK : Antitone Kfilt) {f j : ℕ}
    (hS : NullMeasurableSet (Kfilt f : Set K) μ)
    (hinv : ∀ k ∈ Kfilt f,
      Measure.map (k * ·) (μ.restrict (Kfilt f : Set K)) = μ.restrict (Kfilt f : Set K))
    (hint : IntegrableOn (fun k ↦ π k (W j)) (Kfilt f : Set K) μ) :
    subgroupAvg π μ (Kfilt f : Set K) (W j) =
      if j + n₀ ≤ f then (μ.real (Kfilt f : Set K)) • W j else 0 := by
  split_ifs with hle
  · have hmem : W j ∈ fixedSubmodule π (Kfilt f : Set K) :=
      monotone_fixedSubmodule_of_antitone π hK (by omega : n₀ + j ≤ f) (hW.1 j)
    exact subgroupAvg_eq_smul_of_mem_fixedSubmodule π hS hmem
  · have hlt : f < n₀ + j := by omega
    exact subgroupAvg_eq_zero_of_mem_orthogonal π hS hinv hint (hW.2.2 j f hlt)

/-- Below the conductor ($f < n_0$), averaging any vector over $K_f$ vanishes. -/
theorem IsAdaptedNewvectorBasis.subgroupAvg_eq_zero_of_lt_conductor [MeasurableSpace K]
    [MeasurableMul K] [CompleteSpace H]
    {π : K →* (H ≃ₗᵢ[ℂ] H)} {μ : Measure K} {Kfilt : ℕ → Subgroup K} {n₀ : ℕ} {W : ℕ → H}
    (hW : IsAdaptedNewvectorBasis π Kfilt n₀ W) {f : ℕ} (hf : f < n₀)
    (hinv : ∀ k ∈ Kfilt f,
      Measure.map (k * ·) (μ.restrict (Kfilt f : Set K)) = μ.restrict (Kfilt f : Set K))
    (v : H) :
    subgroupAvg π μ (Kfilt f : Set K) v = 0 :=
  subgroupAvg_eq_zero_of_fixedSubmodule_eq_bot π hinv (hW.2.1 f hf) v

/-- No adapted filtration index $(a_1, a_2, j)$ with $a_1 + a_2 = m$ satisfies $j + n_0 \le a_2$
when the total level $m$ is strictly below the conductor $n_0$. -/
theorem newvector_index_empty_of_gt {m n₀ : ℕ} (h : m < n₀) (a₁ a₂ j : ℕ)
    (hsum : a₁ + a₂ = m) : ¬ (j + n₀ ≤ a₂) := by
  omega

/-- At the conductor ($n_0 = m$), the unique adapted filtration index $(a_1, a_2, j)$ with
$a_1 + a_2 = m$ and $j + n_0 \le a_2$ is $(0, m, 0)$. -/
theorem newvector_index_unique_of_eq {m n₀ : ℕ} (h : n₀ = m) (a₁ a₂ j : ℕ) :
    (a₁ + a₂ = m ∧ j + n₀ ≤ a₂) ↔ a₁ = 0 ∧ a₂ = m ∧ j = 0 := by
  omega

/-- For fixed total level $m$ and conductor $n_0$, the set of admissible adapted filtration indices
$\{(a_1, a_2, j) \in \mathbb{N}^3 \mid a_1 + a_2 = m \text{ and } j + n_0 \le a_2\}$ is finite. -/
theorem newvector_index_finite (m n₀ : ℕ) :
    {p : ℕ × ℕ × ℕ | p.1 + p.2.1 = m ∧ p.2.2 + n₀ ≤ p.2.1}.Finite := by
  refine ((Set.finite_Iic m).prod ((Set.finite_Iic m).prod (Set.finite_Iic m))).subset ?_
  rintro ⟨a₁, a₂, j⟩ ⟨hsum, hle⟩
  simp only [Set.mem_prod, Set.mem_Iic]
  dsimp only at hsum hle
  exact ⟨by omega, by omega, by omega⟩

end AdaptedNewvectorBasis

section InvariantFunctional

open scoped InnerProductSpace

variable {K H : Type*} [Group K] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A continuous linear functional $L : H \to \mathbb{C}$ is $\pi$-invariant if
$L(\pi(k) v) = L(v)$ for all $k \in K$ and $v \in H$. -/
def IsInvariantFunctional (π : K →* (H ≃ₗᵢ[ℂ] H)) (L : H →L[ℂ] ℂ) : Prop :=
  ∀ k v, L (π k v) = L v

/-- Definitional equation for `AutomorphicForm.IsInvariantFunctional`. -/
lemma isInvariantFunctional_def (π : K →* (H ≃ₗᵢ[ℂ] H)) (L : H →L[ℂ] ℂ) :
    IsInvariantFunctional π L = (∀ k v, L (π k v) = L v) := rfl

@[simp, grind =]
lemma isInvariantFunctional_iff (π : K →* (H ≃ₗᵢ[ℂ] H)) (L : H →L[ℂ] ℂ) :
    IsInvariantFunctional π L ↔ ∀ k v, L (π k v) = L v := Iff.rfl

/-- The Fréchet–Riesz representing vector of a $\pi$-invariant continuous linear functional lies in
the globally fixed submodule $H^K$. -/
theorem IsInvariantFunctional.rieszRep_mem_fixedSubmodule [CompleteSpace H]
    {π : K →* (H ≃ₗᵢ[ℂ] H)} {L : H →L[ℂ] ℂ} (hL : IsInvariantFunctional π L) :
    (InnerProductSpace.toDual ℂ H).symm L ∈ fixedSubmodule π Set.univ := by
  set w : H := (InnerProductSpace.toDual ℂ H).symm L
  have hw : ∀ v : H, ⟪w, v⟫_ℂ = L v := fun v ↦ by
    simp [w]
  intro k _
  refine ext_inner_right ℂ fun v ↦ ?_
  calc ⟪π k w, v⟫_ℂ
      = ⟪π k w, π k (π k⁻¹ v)⟫_ℂ := by simp
    _ = ⟪w, π k⁻¹ v⟫_ℂ := (π k).inner_map_map w (π k⁻¹ v)
    _ = L (π k⁻¹ v) := hw (π k⁻¹ v)
    _ = L v := hL k⁻¹ v
    _ = ⟪w, v⟫_ℂ := (hw v).symm

/-- Every $\pi$-invariant continuous linear functional vanishes on $(H^K)^\perp$. -/
theorem IsInvariantFunctional.eq_zero_of_mem_orthogonal [CompleteSpace H]
    {π : K →* (H ≃ₗᵢ[ℂ] H)} {L : H →L[ℂ] ℂ} (hL : IsInvariantFunctional π L) {v : H}
    (hv : v ∈ (fixedSubmodule π Set.univ)ᗮ) :
    L v = 0 := by
  set w : H := (InnerProductSpace.toDual ℂ H).symm L
  have hw : w ∈ fixedSubmodule π Set.univ := hL.rieszRep_mem_fixedSubmodule
  have hLv : L v = ⟪w, v⟫_ℂ := by
    simp [w]
  rw [hLv]
  exact (Submodule.mem_orthogonal _ _).mp hv w hw

/-- If the globally fixed submodule $H^K$ is trivial, then every $\pi$-invariant continuous linear
functional vanishes identically. -/
theorem IsInvariantFunctional.eq_zero_of_fixedSubmodule_eq_bot [CompleteSpace H]
    {π : K →* (H ≃ₗᵢ[ℂ] H)} {L : H →L[ℂ] ℂ} (hL : IsInvariantFunctional π L)
    (hbot : fixedSubmodule π Set.univ = ⊥) :
    L = 0 := by
  ext v
  refine hL.eq_zero_of_mem_orthogonal ?_
  rw [hbot, Submodule.bot_orthogonal_eq_top]
  exact Submodule.mem_top

/-- When $H^K = \mathbb{C} \cdot b_{i_0}$ for an orthonormal family $b : \iota \to H$, every
weighted series $\sum_i L(b_i) M(b_i)$ of a $\pi$-invariant functional $L$ collapses to its single
$i_0$-term. -/
theorem IsInvariantFunctional.tsum_mul_eq_single_of_orthonormal [CompleteSpace H] {ι : Type*}
    {π : K →* (H ≃ₗᵢ[ℂ] H)} {L : H →L[ℂ] ℂ} (hL : IsInvariantFunctional π L)
    {b : ι → H} (hb : Orthonormal ℂ b) {i₀ : ι}
    (hspan : fixedSubmodule π Set.univ = ℂ ∙ b i₀) (M : H → ℂ) :
    ∑' i, L (b i) * M (b i) = L (b i₀) * M (b i₀) := by
  refine tsum_eq_single i₀ fun i hi ↦ ?_
  have horth : b i ∈ (fixedSubmodule π Set.univ)ᗮ := by
    rw [hspan, Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact hb.2 (Ne.symm hi)
  rw [hL.eq_zero_of_mem_orthogonal horth, zero_mul]

/-- Hilbert-basis specialization of
`AutomorphicForm.IsInvariantFunctional.tsum_mul_eq_single_of_orthonormal`. -/
theorem IsInvariantFunctional.tsum_mul_eq_single_of_span_eq [CompleteSpace H] {ι : Type*}
    {π : K →* (H ≃ₗᵢ[ℂ] H)} {L : H →L[ℂ] ℂ} (hL : IsInvariantFunctional π L)
    (b : HilbertBasis ι ℂ H) {i₀ : ι}
    (hspan : fixedSubmodule π Set.univ = ℂ ∙ b i₀) (M : H → ℂ) :
    ∑' i, L (b i) * M (b i) = L (b i₀) * M (b i₀) :=
  hL.tsum_mul_eq_single_of_orthonormal b.orthonormal hspan M

/-- Finite orthonormal-basis specialization of `AutomorphicForm.IsInvariantFunctional` collapse. -/
theorem IsInvariantFunctional.sum_mul_eq_single_of_span_eq [CompleteSpace H] {ι : Type*}
    [Fintype ι] {π : K →* (H ≃ₗᵢ[ℂ] H)} {L : H →L[ℂ] ℂ} (hL : IsInvariantFunctional π L)
    (b : OrthonormalBasis ι ℂ H) {i₀ : ι}
    (hspan : fixedSubmodule π Set.univ = ℂ ∙ b i₀) (M : H → ℂ) :
    ∑ i, L (b i) * M (b i) = L (b i₀) * M (b i₀) := by
  simpa [tsum_fintype] using
    hL.tsum_mul_eq_single_of_orthonormal b.orthonormal hspan M

end InvariantFunctional

section Witnesses

open scoped InnerProductSpace

private abbrev Fin2Hilbert := EuclideanSpace ℂ (Fin 2)

private noncomputable def signScaleAction : ℤˣ →* (Fin2Hilbert ≃ₗᵢ[ℂ] Fin2Hilbert) where
  toFun u :=
    { toFun := fun v ↦ ((u : ℤ) : ℂ) • v
      map_add' := fun x y ↦ smul_add _ x y
      map_smul' := fun c x ↦ smul_comm ((u : ℤ) : ℂ) c x
      invFun := fun v ↦ ((u : ℤ) : ℂ) • v
      left_inv := fun v ↦ by
        rcases Int.units_eq_one_or u with rfl | rfl <;> simp
      right_inv := fun v ↦ by
        rcases Int.units_eq_one_or u with rfl | rfl <;> simp
      norm_map' := fun v ↦ by
        rcases Int.units_eq_one_or u with rfl | rfl <;> simp }
  map_one' := by ext v i; simp
  map_mul' u₁ u₂ := by
    ext v i
    rcases Int.units_eq_one_or u₁ with rfl | rfl <;>
      rcases Int.units_eq_one_or u₂ with rfl | rfl <;> simp

private lemma fixedSubmodule_signScaleAction_top :
    fixedSubmodule signScaleAction ((⊤ : Subgroup ℤˣ) : Set ℤˣ) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  have hneg : signScaleAction (-1 : ℤˣ) v = v := hv (-1 : ℤˣ) (Subgroup.mem_top _)
  have hneg' : -v = v := by simpa [signScaleAction] using hneg
  have h2 : (2 : ℂ) • v = 0 := by
    rw [two_smul]
    exact neg_eq_iff_add_eq_zero.mp hneg'
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma fixedSubmodule_signScaleAction_bot :
    fixedSubmodule signScaleAction ((⊥ : Subgroup ℤˣ) : Set ℤˣ) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro v k hk
  rw [Subgroup.mem_bot.mp hk]
  simp

private def twoStepSubgroupFilt : ℕ → Subgroup ℤˣ
  | 0 => ⊤
  | _ + 1 => ⊥

private lemma antitone_twoStepSubgroupFilt : Antitone twoStepSubgroupFilt := by
  intro m n hmn
  cases m with
  | zero => exact le_top
  | succ m' =>
    cases n with
    | zero => omega
    | succ n' => exact le_rfl

private noncomputable def coordSignIso (u : ℤˣ) : Fin2Hilbert ≃ₗᵢ[ℂ] Fin2Hilbert where
  toFun v := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then v i else ((u : ℤ) : ℂ) * v i
  map_add' x y := by
    ext i; by_cases hi : i = 0 <;> simp [hi, mul_add]
  map_smul' c x := by
    ext i; by_cases hi : i = 0 <;> simp [hi, mul_left_comm]
  invFun v := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then v i else ((u : ℤ) : ℂ) * v i
  left_inv v := by
    ext i
    rcases Int.units_eq_one_or u with rfl | rfl <;> (by_cases hi : i = 0 <;> simp [hi])
  right_inv v := by
    ext i
    rcases Int.units_eq_one_or u with rfl | rfl <;> (by_cases hi : i = 0 <;> simp [hi])
  norm_map' v := by
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private noncomputable def coordSignAction : ℤˣ →* (Fin2Hilbert ≃ₗᵢ[ℂ] Fin2Hilbert) where
  toFun := coordSignIso
  map_one' := by
    refine LinearIsometryEquiv.ext fun v ↦ PiLp.ext fun i ↦ ?_
    by_cases hi : i = 0 <;> simp [coordSignIso, hi]
  map_mul' u₁ u₂ := by
    refine LinearIsometryEquiv.ext fun v ↦ PiLp.ext fun i ↦ ?_
    rcases Int.units_eq_one_or u₁ with rfl | rfl <;>
      rcases Int.units_eq_one_or u₂ with rfl | rfl <;>
      (by_cases hi : i = 0 <;> simp [coordSignIso, hi])

/-- Non-vacuity witness for `AutomorphicForm.IsAdaptedNewvectorBasis` on the nontrivial complex
Hilbert space $\mathbb{C}^2$ (`EuclideanSpace ℂ (Fin 2)`), with an antitone subgroup filtration
and nonzero newvector $W_0$. -/
theorem exists_isAdaptedNewvectorBasis :
    ∃ (K : Type) (_ : Group K)
      (π : K →* (EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2)))
      (Kfilt : ℕ → Subgroup K) (n₀ : ℕ) (W : ℕ → EuclideanSpace ℂ (Fin 2)),
      Antitone Kfilt ∧ W 0 ≠ 0 ∧ IsAdaptedNewvectorBasis π Kfilt n₀ W := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  refine ⟨ℤˣ, inferInstance, signScaleAction, twoStepSubgroupFilt, 1,
    fun j ↦ if j = 0 then e₀ else 0, antitone_twoStepSubgroupFilt, ?_, ?_⟩
  · simp [e₀]
  · refine ⟨fun j ↦ ?_, fun f hf ↦ ?_, fun j f hlt ↦ ?_⟩
    · simp only [twoStepSubgroupFilt, Nat.add_comm 1 j, fixedSubmodule_signScaleAction_bot]
      exact Submodule.mem_top
    · have hf0 : f = 0 := by omega
      subst hf0
      exact fixedSubmodule_signScaleAction_top
    · by_cases hj : j = 0
      · subst hj
        have hf0 : f = 0 := by omega
        subst hf0
        rw [twoStepSubgroupFilt, fixedSubmodule_signScaleAction_top,
          Submodule.bot_orthogonal_eq_top]
        exact Submodule.mem_top
      · simp [hj]

/-- Non-tautology witness for `AutomorphicForm.IsAdaptedNewvectorBasis` on $\mathbb{C}^2$
(`EuclideanSpace ℂ (Fin 2)`). -/
theorem exists_not_isAdaptedNewvectorBasis :
    ∃ (K : Type) (_ : Group K)
      (π : K →* (EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2)))
      (Kfilt : ℕ → Subgroup K) (n₀ : ℕ) (W : ℕ → EuclideanSpace ℂ (Fin 2)),
      Antitone Kfilt ∧ ¬ IsAdaptedNewvectorBasis π Kfilt n₀ W := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  refine ⟨ℤˣ, inferInstance, signScaleAction, twoStepSubgroupFilt, 1, fun _ ↦ e₀,
    antitone_twoStepSubgroupFilt, fun h ↦ ?_⟩
  have horth : e₀ ∈ (fixedSubmodule signScaleAction (twoStepSubgroupFilt 1 : Set ℤˣ))ᗮ :=
    h.2.2 1 1 (by omega)
  have htop : fixedSubmodule signScaleAction (twoStepSubgroupFilt 1 : Set ℤˣ) = ⊤ :=
    fixedSubmodule_signScaleAction_bot
  rw [htop, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at horth
  have hne : e₀ ≠ 0 := by simp [e₀]
  exact hne horth

/-- Non-vacuity witness for `AutomorphicForm.IsInvariantFunctional` exhibiting a nonzero invariant
continuous linear functional on $\mathbb{C}^2$ (`EuclideanSpace ℂ (Fin 2)`). -/
theorem exists_isInvariantFunctional :
    ∃ (K : Type) (_ : Group K)
      (π : K →* (EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2)))
      (L : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ),
      L ≠ 0 ∧ IsInvariantFunctional π L := by
  let L₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := EuclideanSpace.proj (0 : Fin 2)
  refine ⟨ℤˣ, inferInstance, coordSignAction, L₀, ?_, fun u v ↦ ?_⟩
  · intro h0
    have h1 := DFunLike.congr_fun h0 (EuclideanSpace.single 0 1)
    simp [L₀] at h1
  · simp [L₀, coordSignAction, coordSignIso]

/-- Non-tautology witness for `AutomorphicForm.IsInvariantFunctional` on $\mathbb{C}^2$
(`EuclideanSpace ℂ (Fin 2)`). -/
theorem exists_not_isInvariantFunctional :
    ∃ (K : Type) (_ : Group K)
      (π : K →* (EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2)))
      (L : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ),
      ¬ IsInvariantFunctional π L := by
  let L₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := EuclideanSpace.proj (1 : Fin 2)
  refine ⟨ℤˣ, inferInstance, coordSignAction, L₁, fun h ↦ ?_⟩
  have hneg := h (-1 : ℤˣ) (EuclideanSpace.single 1 1)
  simp [L₁, coordSignAction, coordSignIso] at hneg
  norm_num at hneg

end Witnesses

/-! ### 2. Exponential Laurent Polynomial Subalgebra -/

section ExpLaurentSubalgebra

/-- Positive exponential coordinate generator $z \mapsto q^{z_i}$ on $\mathbb{C}^r$. -/
noncomputable def expCoord (q : ℝ) (r : ℕ) (i : Fin r) : (Fin r → ℂ) → ℂ :=
  fun z ↦ (q : ℂ) ^ (z i)

/-- Definitional equation for `AutomorphicForm.expCoord`. -/
lemma expCoord_def (q : ℝ) (r : ℕ) (i : Fin r) :
    expCoord q r i = fun z ↦ (q : ℂ) ^ (z i) := rfl

@[simp, grind =]
lemma expCoord_apply (q : ℝ) (r : ℕ) (i : Fin r) (z : Fin r → ℂ) :
    expCoord q r i z = (q : ℂ) ^ (z i) := rfl

/-- Negative exponential coordinate generator $z \mapsto q^{-z_i}$ on $\mathbb{C}^r$. -/
noncomputable def expCoordInv (q : ℝ) (r : ℕ) (i : Fin r) : (Fin r → ℂ) → ℂ :=
  fun z ↦ (q : ℂ) ^ (-(z i))

/-- Definitional equation for `AutomorphicForm.expCoordInv`. -/
lemma expCoordInv_def (q : ℝ) (r : ℕ) (i : Fin r) :
    expCoordInv q r i = fun z ↦ (q : ℂ) ^ (-(z i)) := rfl

@[simp, grind =]
lemma expCoordInv_apply (q : ℝ) (r : ℕ) (i : Fin r) (z : Fin r → ℂ) :
    expCoordInv q r i z = (q : ℂ) ^ (-(z i)) := rfl

/-- For $q > 0$, the generators $q^{z_i}$ and $q^{-z_i}$ are pointwise multiplicative inverses. -/
theorem expCoord_mul_expCoordInv {q : ℝ} (hq : 0 < q) (r : ℕ) (i : Fin r) (z : Fin r → ℂ) :
    expCoord q r i z * expCoordInv q r i z = 1 := by
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [expCoord_apply, expCoordInv_apply, ← Complex.cpow_add _ _ hqC, add_neg_cancel,
    Complex.cpow_zero]

/-- The $\mathbb{C}$-subalgebra $\mathbb{C}[q^{\pm z_1}, \dots, q^{\pm z_r}]$ of complex-valued
functions on $\mathbb{C}^r$ generated by $z \mapsto q^{z_i}$ and $z \mapsto q^{-z_i}$. -/
noncomputable def expLaurentSubalgebra (q : ℝ) (r : ℕ) : Subalgebra ℂ ((Fin r → ℂ) → ℂ) :=
  Algebra.adjoin ℂ (Set.range (expCoord q r) ∪ Set.range (expCoordInv q r))

/-- Definitional equation for `AutomorphicForm.expLaurentSubalgebra`. -/
lemma expLaurentSubalgebra_def (q : ℝ) (r : ℕ) :
    expLaurentSubalgebra q r =
      Algebra.adjoin ℂ (Set.range (expCoord q r) ∪ Set.range (expCoordInv q r)) := rfl

/-- Every positive exponential coordinate generator belongs to $\mathbb{C}[q^{\pm z_1}, \dots,
q^{\pm z_r}]$. -/
theorem expCoord_mem_expLaurentSubalgebra (q : ℝ) (r : ℕ) (i : Fin r) :
    expCoord q r i ∈ expLaurentSubalgebra q r :=
  Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_range_self i))

/-- Every negative exponential coordinate generator belongs to $\mathbb{C}[q^{\pm z_1}, \dots,
q^{\pm z_r}]$. -/
theorem expCoordInv_mem_expLaurentSubalgebra (q : ℝ) (r : ℕ) (i : Fin r) :
    expCoordInv q r i ∈ expLaurentSubalgebra q r :=
  Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_range_self i))

/-- For $q > 0$, the positive exponential coordinate generator $z \mapsto q^{z_i}$ is entire on
$\mathbb{C}^r$. -/
theorem differentiable_expCoord {q : ℝ} (hq : 0 < q) (r : ℕ) (i : Fin r) :
    Differentiable ℂ (expCoord q r i) :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r ↦ ℂ) i).differentiable.const_cpow
    (.inl (Complex.ofReal_ne_zero.mpr hq.ne'))

/-- For $q > 0$, the negative exponential coordinate generator $z \mapsto q^{-z_i}$ is entire on
$\mathbb{C}^r$. -/
theorem differentiable_expCoordInv {q : ℝ} (hq : 0 < q) (r : ℕ) (i : Fin r) :
    Differentiable ℂ (expCoordInv q r i) :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r ↦ ℂ) i).differentiable.neg.const_cpow
    (.inl (Complex.ofReal_ne_zero.mpr hq.ne'))

/-- For $q > 0$, every element of $\mathbb{C}[q^{\pm z_1}, \dots, q^{\pm z_r}]$ is entire on
$\mathbb{C}^r$. -/
theorem differentiable_of_mem_expLaurentSubalgebra {q : ℝ} (hq : 0 < q) {r : ℕ}
    {f : (Fin r → ℂ) → ℂ} (hf : f ∈ expLaurentSubalgebra q r) :
    Differentiable ℂ f := by
  induction hf using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact differentiable_expCoord hq r i
    · exact differentiable_expCoordInv hq r i
  | algebraMap c =>
    exact differentiable_const c
  | add g₁ g₂ _ _ hg₁ hg₂ =>
    exact hg₁.add hg₂
  | mul g₁ g₂ _ _ hg₁ hg₂ =>
    exact hg₁.mul hg₂

/-- For $q > 0$, fixing all coordinates except $i$ in any element of
$\mathbb{C}[q^{\pm z_1}, \dots, q^{\pm z_r}]$ yields an entire function $\mathbb{C} \to \mathbb{C}$.
-/
theorem differentiable_coord_of_mem_expLaurentSubalgebra {q : ℝ} (hq : 0 < q) {r : ℕ}
    {f : (Fin r → ℂ) → ℂ} (hf : f ∈ expLaurentSubalgebra q r) (z : Fin r → ℂ) (i : Fin r) :
    Differentiable ℂ (fun w : ℂ ↦ f (Function.update z i w)) := by
  refine (differentiable_of_mem_expLaurentSubalgebra hq hf).comp (differentiable_pi.mpr fun j ↦ ?_)
  by_cases hj : j = i
  · subst hj
    simp
  · simp [Function.update_of_ne hj, differentiable_const]

/-- Precomposition along any index map $\sigma : \mathrm{Fin}\, r_1 \to \mathrm{Fin}\, r_2$ maps
$\mathbb{C}[q^{\pm z_1}, \dots, q^{\pm z_{r_1}}]$ into
$\mathbb{C}[q^{\pm z_1}, \dots, q^{\pm z_{r_2}}]$. -/
theorem comp_reindex_mem_expLaurentSubalgebra {q : ℝ} {r₁ r₂ : ℕ} (σ : Fin r₁ → Fin r₂)
    {f : (Fin r₁ → ℂ) → ℂ} (hf : f ∈ expLaurentSubalgebra q r₁) :
    (fun z : Fin r₂ → ℂ ↦ f (z ∘ σ)) ∈ expLaurentSubalgebra q r₂ := by
  induction hf using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact expCoord_mem_expLaurentSubalgebra q r₂ (σ i)
    · exact expCoordInv_mem_expLaurentSubalgebra q r₂ (σ i)
  | algebraMap c =>
    exact algebraMap_mem (expLaurentSubalgebra q r₂) c
  | add g₁ g₂ _ _ hg₁ hg₂ =>
    exact add_mem hg₁ hg₂
  | mul g₁ g₂ _ _ hg₁ hg₂ =>
    exact mul_mem hg₁ hg₂

/-- Finite sums of pointwise products of elements of $\mathbb{C}[q^{\pm z_1}, \dots, q^{\pm z_r}]$
remain in $\mathbb{C}[q^{\pm z_1}, \dots, q^{\pm z_r}]$. -/
theorem sum_mul_mem_expLaurentSubalgebra {ι : Type*} (s : Finset ι) {q : ℝ} {r : ℕ}
    {a b : ι → (Fin r → ℂ) → ℂ}
    (ha : ∀ i ∈ s, a i ∈ expLaurentSubalgebra q r)
    (hb : ∀ i ∈ s, b i ∈ expLaurentSubalgebra q r) :
    (fun z ↦ ∑ i ∈ s, a i z * b i z) ∈ expLaurentSubalgebra q r := by
  have hEq : (fun z ↦ ∑ i ∈ s, a i z * b i z) = ∑ i ∈ s, a i * b i := by
    ext z
    simp
  rw [hEq]
  exact Subalgebra.sum_mem _ fun i hi ↦ mul_mem (ha i hi) (hb i hi)

/-- Non-vacuity witness: $z \mapsto 2^{z_0}$ belongs to $\mathbb{C}[2^{\pm z_0}]$. -/
theorem expCoord_two_one_mem_expLaurentSubalgebra :
    expCoord 2 1 0 ∈ expLaurentSubalgebra 2 1 :=
  expCoord_mem_expLaurentSubalgebra 2 1 0

/-- Non-tautology witness: the non-holomorphic function $z \mapsto \mathrm{Re}(z_0)$ does not
belong to $\mathbb{C}[2^{\pm z_0}]$. -/
theorem not_mem_expLaurentSubalgebra_re :
    (fun z : Fin 1 → ℂ ↦ ((z 0).re : ℂ)) ∉ expLaurentSubalgebra 2 1 := by
  intro hmem
  have hdiff : Differentiable ℂ (fun w : ℂ ↦ (w.re : ℂ)) := by
    simpa using differentiable_coord_of_mem_expLaurentSubalgebra
      (by norm_num : (0 : ℝ) < 2) hmem 0 0
  have hL : HasFDerivAt (fun w : ℂ ↦ (w.re : ℂ)) (fderiv ℂ (fun w : ℂ ↦ (w.re : ℂ)) 0) 0 :=
    (hdiff 0).hasFDerivAt
  have hR1 : HasFDerivAt (fun w : ℂ ↦ (w.re : ℂ))
      ((fderiv ℂ (fun w : ℂ ↦ (w.re : ℂ)) 0).restrictScalars ℝ) 0 :=
    hL.restrictScalars ℝ
  have hR2 : HasFDerivAt (fun w : ℂ ↦ (w.re : ℂ))
      (Complex.ofRealCLM.comp Complex.reCLM) 0 :=
    (Complex.ofRealCLM.comp Complex.reCLM).hasFDerivAt
  have heq := hR1.unique hR2
  have h1 : fderiv ℂ (fun w : ℂ ↦ (w.re : ℂ)) 0 1 = 1 := by
    simpa using DFunLike.congr_fun heq 1
  have hI : fderiv ℂ (fun w : ℂ ↦ (w.re : ℂ)) 0 Complex.I = 0 := by
    simpa using DFunLike.congr_fun heq Complex.I
  have hsmul : fderiv ℂ (fun w : ℂ ↦ (w.re : ℂ)) 0 Complex.I =
      Complex.I * fderiv ℂ (fun w : ℂ ↦ (w.re : ℂ)) 0 1 := by
    simp
  exact Complex.I_ne_zero (by rw [← mul_one Complex.I, ← h1, ← hsmul, hI])

end ExpLaurentSubalgebra

/-! ### 3. Finite-Group & Product Additive Character Orthogonality -/

section ProductAddCharOrthogonality

/-- Product additive character orthogonality over an arbitrary finite index type $\iota$:
$\sum_{\beta : \iota \to A} \prod_{i \in \iota} \chi_i(\beta_i)$ equals $|A|^{|\iota|}$ if every
$\chi_i$ is trivial and $0$ otherwise. -/
theorem sum_fintype_prod_addChar_eq_ite {ι A R : Type*} [Fintype ι] [DecidableEq ι]
    [AddGroup A] [Fintype A] [CommSemiring R] [IsDomain R] (χ : ι → AddChar A R) :
    (∑ β : ι → A, ∏ i : ι, χ i (β i)) =
      if ∀ i, χ i = 1 then (Fintype.card A : R) ^ Fintype.card ι else 0 := by
  classical
  rw [← Fintype.prod_sum (fun i a ↦ χ i a)]
  split_ifs with hall
  · have hfac : ∀ i : ι, (∑ a : A, χ i a) = (Fintype.card A : R) := fun i ↦ by
      have h0 : χ i = 0 := AddChar.eq_zero_iff.mpr (AddChar.eq_one_iff.mp (hall i))
      simp [h0]
    simp [hfac]
  · push Not at hall
    rcases hall with ⟨i₀, hi₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    have hne : χ i₀ ≠ 0 := fun h0 ↦
      hi₀ (AddChar.eq_one_iff.mpr (AddChar.eq_zero_iff.mp h0))
    simp [AddChar.sum_eq_ite, hne]

/-- Product additive character orthogonality over $A^d$:
$\sum_{\beta : \mathrm{Fin}\, d \to A} \prod_{i} \chi_i(\beta_i)$ equals $|A|^d$ if every $\chi_i$
is trivial and $0$ otherwise. -/
theorem sum_prod_addChar_eq_ite {A R : Type*} [AddGroup A] [Fintype A]
    [CommSemiring R] [IsDomain R] {d : ℕ} (χ : Fin d → AddChar A R) :
    (∑ β : Fin d → A, ∏ i : Fin d, χ i (β i)) =
      if ∀ i, χ i = 1 then (Fintype.card A : R) ^ d else 0 := by
  simpa [Fintype.card_fin] using sum_fintype_prod_addChar_eq_ite χ

/-- Normalized product additive character orthogonality over $A^d$ in characteristic zero:
$|A|^{-d} \sum_{\beta : \mathrm{Fin}\, d \to A} \prod_{i} \chi_i(\beta_i) =
\mathbf{1}_{\forall i,\, \chi_i = 1}$. -/
theorem avg_prod_addChar_eq_ite {A R : Type*} [AddGroup A] [Fintype A]
    [Field R] [CharZero R] {d : ℕ} (χ : Fin d → AddChar A R) :
    ((Fintype.card A : R) ^ d)⁻¹ * (∑ β : Fin d → A, ∏ i : Fin d, χ i (β i)) =
      if ∀ i, χ i = 1 then 1 else 0 := by
  rw [sum_prod_addChar_eq_ite]
  split_ifs with hall
  · have hne : (Fintype.card A : R) ^ d ≠ 0 :=
      pow_ne_zero d (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    exact inv_mul_cancel₀ hne
  · simp

/-- Orthogonality of two tuples of additive characters $\chi_1, \chi_2 : \mathrm{Fin}\, d \to
\mathrm{AddChar}\, A\, R$ on a finite abelian group $A$. -/
theorem sum_prod_addChar_mul_inv_eq_ite {A R : Type*} [AddCommGroup A] [Fintype A]
    [CommRing R] [IsDomain R] {d : ℕ} (χ₁ χ₂ : Fin d → AddChar A R) :
    (∑ β : Fin d → A, ∏ i : Fin d, χ₁ i (β i) * (χ₂ i)⁻¹ (β i)) =
      if χ₁ = χ₂ then (Fintype.card A : R) ^ d else 0 := by
  have hsum :
      (∑ β : Fin d → A, ∏ i : Fin d, χ₁ i (β i) * (χ₂ i)⁻¹ (β i)) =
        ∑ β : Fin d → A, ∏ i : Fin d, (χ₁ i / χ₂ i) (β i) := by
    refine Finset.sum_congr rfl fun β _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    rfl
  rw [hsum, sum_prod_addChar_eq_ite]
  have hiff : (∀ i, χ₁ i / χ₂ i = 1) ↔ χ₁ = χ₂ := by
    simp [div_eq_one, funext_iff]
  simp [hiff]

end ProductAddCharOrthogonality

end AutomorphicForm
