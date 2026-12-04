module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.GibbsVariance
public import PaperLib.Probability.LargeDeviations.ModerateDeviation
public import Mathlib.Data.Fin.Tuple.Basic

import PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleOperator
import Mathlib.MeasureTheory.Measure.MeasuredSets

/-!
# Quasi-Bernoulli Bounds, Exponential Cylinder Mixing, Density Zero-One, and Bernoulli Gibbs

For a Ruelle–Gibbs equilibrium `(lam, h, m, ν, νHat)` of a one-sided $\rho$-Hölder potential `ψ`
on a finite-alphabet topological Markov shift `OneSidedMarkovSpace T`, this module establishes:

1. Finite word concatenation `concatWord`, admissibility characterization, prefix-cylinder
   splitting, and prefix-word additivity.
2. Bowen's quasi-Bernoulli cylinder comparability and a unified constant `C > 1` governing both
   Bowen's Gibbs cylinder bounds (with `sftTopologicalPressure T ψ`) and quasi-Bernoulli bounds.
3. Uniform $\rho$-Hölder norm bounds on `(normalizedTransferOp T ψ lam h)^[m] 1_{[u]}` by
   `M * ν.real (oneSidedCylinder T u)`, yielding Bowen's exponential decay of correlations for
   cylinders against arbitrary measurable sets (and cylinders).
4. A Beresnevich–Dickinson–Velani cylinder-density zero-one lemma on `OneSidedMarkovSpace T`.
5. Gibbs Kolmogorov–Sinai entropy identities, convergence of normalized cylinder Shannon entropy
   to `sftTopologicalPressure T ψ - ∫ x, ψ x ∂ν`, and positivity of entropy from positive
   asymptotic variance.
6. Construction under standard Lean axioms of the general finite-alphabet Bernoulli Ruelle–Gibbs
   equilibrium (`bernoulliOneSidedMeasure`, `bernoulliPotential`), exact evaluation of its
   pressure, entropy, and asymptotic variance, and concrete `[Nontrivial]` witnesses.

## Main declarations
- `Dynamics.concatWord`, `Dynamics.concatWord_def`, `Dynamics.concatWord_castAdd`,
  `Dynamics.concatWord_natAdd`, `Dynamics.isAdmissibleWord_concatWord_iff`,
  `Dynamics.oneSidedCylinder_concatWord`, `Dynamics.oneSidedPrefixWord_add`.
- `Dynamics.IsRuelleGibbsEquilibrium.exists_gibbs_and_quasiBernoulli_const`,
  `Dynamics.IsRuelleGibbsEquilibrium.exists_quasiBernoulli_bounds`.
- `IsRuelleGibbsEquilibrium.exists_oneSidedHolderNorm_normalizedTransferOp_indicator_cylinder_le`,
  `Dynamics.IsRuelleGibbsEquilibrium.exists_exp_cylinder_mixing`,
  `Dynamics.IsRuelleGibbsEquilibrium.exists_exp_cylinder_cylinder_mixing`.
- `Dynamics.measure_eq_one_of_cylinder_density`,
  `Dynamics.measureReal_eq_one_of_cylinder_density`,
  `Dynamics.measure_compl_eq_zero_of_cylinder_density`.
- `Dynamics.IsRuelleGibbsEquilibrium.kolmogorovSinaiEntropy_toReal_eq_pressure_sub_integral`,
  `Dynamics.IsRuelleGibbsEquilibrium.tendsto_cylinder_shannon_entropy`,
  `Dynamics.IsRuelleGibbsEquilibrium.entropy_pos_of_asymptoticVariance_pos`.
- `Dynamics.bernoulliOneSidedMeasure`, `Dynamics.bernoulliOneSidedMeasure_def`,
  `Dynamics.isProbabilityMeasure_bernoulliOneSidedMeasure`,
  `Dynamics.bernoulliOneSidedMeasure_cylinder_real`,
  `Dynamics.bernoulliPotential`, `Dynamics.bernoulliPotential_def`,
  `Dynamics.bernoulliPotential_apply`, `Dynamics.isOneSidedHolder_bernoulliPotential`,
  `Dynamics.exists_isRuelleGibbsEquilibrium_bernoulli`,
  `Dynamics.sftTopologicalPressure_bernoulliPotential`,
  `Dynamics.entropy_bernoulliOneSidedMeasure`,
  `Dynamics.asymptoticVariance_bernoulliPotential`,
  `Dynamics.asymptoticVariance_bernoulliPotential_pos_iff`,
  `Dynamics.not_isAdmissibleWord_concatWord_goldenMeanRel`,
  `Dynamics.bernoulli_fin_two_nonuniform_witness`,
  `Dynamics.bernoulli_fin_two_uniform_sharpness_witness`.
-/

@[expose] public section

open Filter Finset Function MeasureTheory Set Topology
open scoped ENNReal symmDiff

namespace Dynamics

private lemma abs_exp_sub_exp_le_max (a b : ℝ) :
    |Real.exp a - Real.exp b| ≤ max (Real.exp a) (Real.exp b) * |a - b| := by
  wlog hba : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b, max_comm]; exact this b a (le_of_not_ge hba)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)),
    abs_of_nonneg (sub_nonneg.mpr hba), max_eq_left (Real.exp_le_exp.mpr hba)]
  have h1 := Real.add_one_le_exp (b - a)
  have h2 := mul_le_mul_of_nonneg_left (show 1 - Real.exp (b - a) ≤ a - b by linarith)
    (Real.exp_pos a).le
  rwa [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel] at h2

/-! ### 1. Word Concatenation and Prefix Cylinders -/

section WordConcatenation

variable {ι : Type*}

/-- Concatenation of finite words `u : Fin m → ι` and `v : Fin n → ι` via `Fin.append`. -/
def concatWord {m n : ℕ} (u : Fin m → ι) (v : Fin n → ι) : Fin (m + n) → ι := Fin.append u v

/-- Definitional unfolding of `Dynamics.concatWord`. -/
lemma concatWord_def {m n : ℕ} (u : Fin m → ι) (v : Fin n → ι) :
    concatWord u v = Fin.append u v := rfl

/-- Left prefix evaluation of `Dynamics.concatWord`. -/
@[simp, grind =]
lemma concatWord_castAdd {m n : ℕ} (u : Fin m → ι) (v : Fin n → ι) (j : Fin m) :
    concatWord u v (Fin.castAdd n j) = u j := Fin.append_left u v j

/-- Right suffix evaluation of `Dynamics.concatWord`. -/
@[simp, grind =]
lemma concatWord_natAdd {m n : ℕ} (u : Fin m → ι) (v : Fin n → ι) (j : Fin n) :
    concatWord u v (Fin.natAdd m j) = v j := Fin.append_right u v j

private lemma concatWord_apply_lt {m n : ℕ} (u : Fin m → ι) (v : Fin n → ι) {k : ℕ}
    (hkm : k < m) : concatWord u v ⟨k, Nat.lt_add_right n hkm⟩ = u ⟨k, hkm⟩ :=
  concatWord_castAdd u v ⟨k, hkm⟩

private lemma concatWord_apply_ge {m n : ℕ} (u : Fin m → ι) (v : Fin n → ι) {k : ℕ}
    (hk : k < m + n) (hmk : m ≤ k) : concatWord u v ⟨k, hk⟩ = v ⟨k - m, by omega⟩ := by
  have heq : (⟨k, hk⟩ : Fin (m + n)) = Fin.natAdd m ⟨k - m, by omega⟩ :=
    Fin.ext (by dsimp [Fin.natAdd]; omega)
  rw [heq, concatWord_natAdd]

/-- `T`-admissibility of `concatWord u v` holds iff `u` and `v` are `T`-admissible and, when both
are nonempty, the boundary transition from the last letter of `u` to the first of `v` holds. -/
theorem isAdmissibleWord_concatWord_iff {T : ι → ι → Prop} {m n : ℕ} (u : Fin m → ι)
    (v : Fin n → ι) :
    IsAdmissibleWord T (concatWord u v) ↔
      IsAdmissibleWord T u ∧ IsAdmissibleWord T v ∧
        ∀ (hm : 0 < m) (hn : 0 < n), T (u ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) (v ⟨0, hn⟩) := by
  rw [isAdmissibleWord_iff, isAdmissibleWord_iff, isAdmissibleWord_iff]
  refine ⟨fun huv ↦ ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun hm hn ↦ ?_⟩, fun ⟨hu, hv, hbd⟩ k hk ↦ ?_⟩
  · have h := huv k (Nat.lt_add_right n hk)
    rwa [concatWord_apply_lt u v (Nat.lt_of_succ_lt hk), concatWord_apply_lt u v hk] at h
  · have h := huv (m + k) (by omega)
    rw [concatWord_apply_ge u v (by omega) (Nat.le_add_right m k),
      concatWord_apply_ge u v (by omega) (by omega)] at h
    exact (show (⟨m + k - m, by omega⟩ : Fin n) = ⟨k, Nat.lt_of_succ_lt hk⟩ from
      Fin.ext (by dsimp; omega)) ▸ (show (⟨m + k + 1 - m, by omega⟩ : Fin n) = ⟨k + 1, hk⟩ from
      Fin.ext (by dsimp; omega)) ▸ h
  · have h := huv (m - 1) (by omega)
    rw [concatWord_apply_lt u v (Nat.sub_lt hm zero_lt_one),
      concatWord_apply_ge u v (by omega) (by omega)] at h
    exact (show (⟨m - 1 + 1 - m, by omega⟩ : Fin n) = ⟨0, hn⟩ from Fin.ext (by dsimp; omega)) ▸ h
  · by_cases hkm : k + 1 < m
    · rw [concatWord_apply_lt u v (Nat.lt_of_succ_lt hkm), concatWord_apply_lt u v hkm]
      exact hu k hkm
    · by_cases hkeq : k + 1 = m
      · have hm : 0 < m := by omega
        have hn : 0 < n := by omega
        rw [concatWord_apply_lt u v (by omega), concatWord_apply_ge u v hk (by omega),
          show (⟨k, by omega⟩ : Fin m) = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ from
            Fin.ext (by dsimp; omega),
          show (⟨k + 1 - m, by omega⟩ : Fin n) = ⟨0, hn⟩ from Fin.ext (by dsimp; omega)]
        exact hbd hm hn
      · rw [concatWord_apply_ge u v (Nat.lt_of_succ_lt hk) (by omega),
          concatWord_apply_ge u v hk (by omega),
          show (⟨k + 1 - m, by omega⟩ : Fin n) = ⟨k - m + 1, by omega⟩ from
            Fin.ext (by dsimp; omega)]
        exact hv (k - m) (by omega)

/-- Splitting of a concatenated prefix cylinder into an intersection with a shifted cylinder. -/
theorem oneSidedCylinder_concatWord (T : ι → ι → Prop) {m n : ℕ} (u : Fin m → ι) (v : Fin n → ι) :
    oneSidedCylinder T (concatWord u v) =
      oneSidedCylinder T u ∩ (oneSidedMarkovShift T)^[m] ⁻¹' oneSidedCylinder T v := by
  ext x
  simp only [mem_oneSidedCylinder_iff, Set.mem_inter_iff, Set.mem_preimage,
    oneSidedMarkovShift_iterate_val_apply]
  constructor
  · intro hx
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · simpa only [Fin.val_castAdd, concatWord_castAdd] using hx (Fin.castAdd n j)
    · simpa only [Fin.val_natAdd, add_comm m j.1, concatWord_natAdd] using hx (Fin.natAdd m j)
  · rintro ⟨hu, hv⟩ k
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) k
    · simpa only [Fin.val_castAdd, concatWord_castAdd] using hu j
    · simpa only [Fin.val_natAdd, add_comm m j.1, concatWord_natAdd] using hv j

/-- Prefix-word additivity: the `(m + n)`-prefix of `x` is the concatenation of its `m`-prefix and
the `n`-prefix of `(oneSidedMarkovShift T)^[m] x`. -/
theorem oneSidedPrefixWord_add {T : ι → ι → Prop} (m n : ℕ) (x : OneSidedMarkovSpace T) :
    oneSidedPrefixWord (m + n) x =
      concatWord (oneSidedPrefixWord m x) (oneSidedPrefixWord n ((oneSidedMarkovShift T)^[m] x)) :=
  funext fun k ↦ Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp [add_comm]) k

end WordConcatenation

/-! ### 2. Quasi-Bernoulli Property and Unified Gibbs Constants -/

namespace IsRuelleGibbsEquilibrium

section NoSingletonHelpers

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [TopologicalSpace ι]
  {T : ι → ι → Prop} {ρ lam : ℝ} {ψ h : OneSidedMarkovSpace T → ℝ}
  {m ν : Measure (OneSidedMarkovSpace T)} {νHat : Measure (TwoSidedMarkovSpace T)}
  (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
include H

private lemma inv_eigval_pow_mul_exp_eq (n : ℕ) (x : OneSidedMarkovSpace T) :
    lam⁻¹ ^ n * Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ n x) =
      Real.exp (-(n : ℝ) * sftTopologicalPressure T ψ +
        birkhoffSum (oneSidedMarkovShift T) ψ n x) := by
  rw [H.sftTopologicalPressure_eq_log_eigval, Real.exp_add]
  congr 1
  rw [show -(n : ℝ) * Real.log lam = (n : ℝ) * (-Real.log lam) by ring,
    Real.exp_nat_mul, Real.exp_neg, Real.exp_log H.eigval_pos]

private lemma normalizedTransferOp_iterate_indicator_oneSidedCylinder {k : ℕ} (u : Fin k → ι)
    (x : OneSidedMarkovSpace T) :
    (normalizedTransferOp T ψ lam h)^[k] ((oneSidedCylinder T u).indicator (fun _ ↦ (1 : ℝ))) x =
      (by
        classical
        exact if hw : IsAdmissibleWord T (@Fin.snoc k (fun _ ↦ ι) u (x.1 0)) then
          lam⁻¹ ^ k * (h x)⁻¹ * h (oneSidedWordBranch u x hw) *
            Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ k (oneSidedWordBranch u x hw))
        else 0) := by
  classical
  rw [normalizedTransferOp_iterate_eq (fun y ↦ (H.eigenfunc_pos y).ne'),
    sftTransferOp_iterate_eq_sum_word,
    Finset.sum_eq_single u (fun w _ hwu ↦ ?_) (fun hmem ↦ absurd (Finset.mem_univ u) hmem)]
  · by_cases hw : IsAdmissibleWord T (@Fin.snoc k (fun _ ↦ ι) u (x.1 0))
    · rw [dite_eq_left hw, dite_eq_left hw,
        Set.indicator_of_mem (mem_oneSidedCylinder_oneSidedWordBranch u x hw), mul_one]; ring
    · rw [dite_eq_right hw, dite_eq_right hw, mul_zero]
  · by_cases hw : IsAdmissibleWord T (@Fin.snoc k (fun _ ↦ ι) w (x.1 0))
    · rw [dite_eq_left hw, Set.indicator_of_notMem (by
        rw [mem_oneSidedCylinder_iff_oneSidedPrefixWord_eq,
          oneSidedPrefixWord_oneSidedWordBranch]; exact hwu), mul_zero, mul_zero]
    · exact dite_eq_right hw

private lemma abs_birkhoffSum_sub_le_pow {k r : ℕ} {z z' : OneSidedMarkovSpace T}
    (hagr : OneSidedAgreesUpTo (k + r) z z') :
    |birkhoffSum (oneSidedMarkovShift T) ψ k z - birkhoffSum (oneSidedMarkovShift T) ψ k z'| ≤
      (oneSidedHolderSeminorm ρ ψ / (1 - ρ)) * ρ ^ r := by
  have hρ0 := H.rho_pos; have h1ρ : 0 < 1 - ρ := sub_pos.mpr H.rho_lt_one
  rw [birkhoffSum, birkhoffSum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ j ∈ Finset.range k,
      |ψ ((oneSidedMarkovShift T)^[j] z) - ψ ((oneSidedMarkovShift T)^[j] z')| ≤
        oneSidedHolderSeminorm ρ ψ * ρ ^ (k - 1 - j + r) := fun j hj ↦ by
    have hjk := Finset.mem_range.mp hj
    exact (abs_sub_le_oneSidedHolderSeminorm_mul_pow H.isOneSidedHolder_potential
      (fun t ht ↦ by rw [oneSidedMarkovShift_iterate_val_apply,
        oneSidedMarkovShift_iterate_val_apply]; exact hagr (t + j) (by omega) :
        OneSidedAgreesUpTo (k - j + r) _ _)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0.le H.rho_lt_one.le (by omega))
        (oneSidedHolderSeminorm_nonneg hρ0 ψ))
  have hgeom : ∑ j ∈ Finset.range k, ρ ^ j ≤ (1 - ρ)⁻¹ := by
    rw [geom_sum_eq H.rho_lt_one.ne, show (ρ ^ k - 1) / (ρ - 1) = (1 - ρ ^ k) / (1 - ρ) by
      have : ρ - 1 ≠ 0 := sub_ne_zero.mpr H.rho_lt_one.ne
      field_simp [this, h1ρ.ne']; ring, div_le_iff₀ h1ρ, inv_mul_cancel₀ h1ρ.ne']
    exact sub_le_self 1 (pow_nonneg hρ0.le k)
  calc ∑ j ∈ Finset.range k,
          |ψ ((oneSidedMarkovShift T)^[j] z) - ψ ((oneSidedMarkovShift T)^[j] z')|
      ≤ ∑ j ∈ Finset.range k, oneSidedHolderSeminorm ρ ψ * ρ ^ (k - 1 - j + r) :=
        Finset.sum_le_sum hterm
    _ = (oneSidedHolderSeminorm ρ ψ * ρ ^ r) * ∑ j ∈ Finset.range k, ρ ^ j := by
        rw [← Finset.sum_range_reflect (fun j ↦ ρ ^ j) k]
        simp_rw [pow_add, ← mul_assoc, mul_comm _ (ρ ^ r), mul_assoc, ← Finset.mul_sum]
    _ ≤ (oneSidedHolderSeminorm ρ ψ * ρ ^ r) * (1 - ρ)⁻¹ :=
        mul_le_mul_of_nonneg_left hgeom
          (mul_nonneg (oneSidedHolderSeminorm_nonneg hρ0 ψ) (pow_nonneg hρ0.le r))
    _ = (oneSidedHolderSeminorm ρ ψ / (1 - ρ)) * ρ ^ r := by ring

end NoSingletonHelpers

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [TopologicalSpace ι]
  [MeasurableSingletonClass ι]
  {T : ι → ι → Prop} {ρ lam : ℝ} {ψ h : OneSidedMarkovSpace T → ℝ}
  {m ν : Measure (OneSidedMarkovSpace T)} {νHat : Measure (TwoSidedMarkovSpace T)}
  (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
include H

/-- **Unified Bowen Gibbs and quasi-Bernoulli constant**: over a primitive transition relation,
there exists `C > 1` simultaneously satisfying Bowen's two-sided Gibbs cylinder bounds (written
with `sftTopologicalPressure T ψ`) and the two-sided quasi-Bernoulli comparability bounds on all
admissible word concatenations. -/
theorem exists_gibbs_and_quasiBernoulli_const [DecidableEq ι] [Nonempty ι]
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) :
    ∃ C : ℝ, 1 < C ∧
      (∀ (n : ℕ) (x : OneSidedMarkovSpace T),
        C⁻¹ * Real.exp (-(n : ℝ) * sftTopologicalPressure T ψ +
            birkhoffSum (oneSidedMarkovShift T) ψ n x) ≤
          ν.real (oneSidedCylinder T (oneSidedPrefixWord n x)) ∧
        ν.real (oneSidedCylinder T (oneSidedPrefixWord n x)) ≤
          C * Real.exp (-(n : ℝ) * sftTopologicalPressure T ψ +
            birkhoffSum (oneSidedMarkovShift T) ψ n x)) ∧
      (∀ (m n : ℕ) (u : Fin m → ι) (v : Fin n → ι),
        IsAdmissibleWord T (concatWord u v) →
          C⁻¹ * (ν.real (oneSidedCylinder T u) * ν.real (oneSidedCylinder T v)) ≤
            ν.real (oneSidedCylinder T (concatWord u v)) ∧
          ν.real (oneSidedCylinder T (concatWord u v)) ≤
            C * (ν.real (oneSidedCylinder T u) * ν.real (oneSidedCylinder T v))) := by
  obtain ⟨C₁, C₂, hC₁_pos, hC₁_le_C₂, hbds⟩ := H.gibbs_cylinder_bounds hprim
  have hC₂_pos : 0 < C₂ := hC₁_pos.trans_le hC₁_le_C₂
  let C : ℝ := max (max (C₂ / C₁ ^ 2) (C₂ ^ 2 / C₁)) (max (max C₂ C₁⁻¹) 2)
  have h1_lt_C : 1 < C := lt_of_lt_of_le one_lt_two ((le_max_right _ 2).trans (le_max_right _ _))
  have hC₂_le : C₂ ≤ C := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hCinv_le_C₁ : C⁻¹ ≤ C₁ := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hC₁_pos)
      (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
  refine ⟨C, h1_lt_C, fun n x ↦ ?_, fun k l u v huv ↦ ?_⟩
  · have hgx := hbds n (oneSidedPrefixWord n x) x (mem_oneSidedCylinder_oneSidedPrefixWord n x)
    rw [H.inv_eigval_pow_mul_exp_eq n x] at hgx
    exact ⟨(mul_le_mul_of_nonneg_right hCinv_le_C₁ (Real.exp_pos _).le).trans hgx.1,
      hgx.2.trans (mul_le_mul_of_nonneg_right hC₂_le (Real.exp_pos _).le)⟩
  · obtain ⟨y, hy⟩ := (nonempty_oneSidedCylinder_iff_isAdmissibleWord hprim.isIrreducible).mpr huv
    have hys : y ∈ oneSidedCylinder T u ∧ (oneSidedMarkovShift T)^[k] y ∈ oneSidedCylinder T v := by
      rwa [oneSidedCylinder_concatWord, Set.mem_inter_iff, Set.mem_preimage] at hy
    have hgu := hbds k u y hys.1
    have hgv := hbds l v ((oneSidedMarkovShift T)^[k] y) hys.2
    have hguv := hbds (k + l) (concatWord u v) y hy
    let Eu := lam⁻¹ ^ k * Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ k y)
    let Ev := lam⁻¹ ^ l * Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ l
      ((oneSidedMarkovShift T)^[k] y))
    have hEu_pos : 0 < Eu := mul_pos (pow_pos (inv_pos.mpr H.eigval_pos) k) (Real.exp_pos _)
    have hEv_pos : 0 < Ev := mul_pos (pow_pos (inv_pos.mpr H.eigval_pos) l) (Real.exp_pos _)
    have hEuv : lam⁻¹ ^ (k + l) * Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ (k + l) y) =
        Eu * Ev := by
      dsimp only [Eu, Ev]; rw [pow_add, birkhoffSum_add_right_apply, Real.exp_add]; ring
    rw [hEuv] at hguv
    have hinv_le {a b : ℝ} (h : C₁ * a ≤ b) : a ≤ C₁⁻¹ * b := by
      have h1 := mul_le_mul_of_nonneg_left h (inv_pos.mpr hC₁_pos).le
      rwa [inv_mul_cancel_left₀ hC₁_pos.ne'] at h1
    have hinv_ge {a b : ℝ} (h : b ≤ C₂ * a) : C₂⁻¹ * b ≤ a := by
      have h1 := mul_le_mul_of_nonneg_left h (inv_pos.mpr hC₂_pos).le
      rwa [inv_mul_cancel_left₀ hC₂_pos.ne'] at h1
    have hCinv_ratio : C⁻¹ ≤ C₁ / C₂ ^ 2 := by
      simpa only [inv_div] using inv_anti₀ (div_pos (sq_pos_of_pos hC₂_pos) hC₁_pos)
        ((le_max_right _ _).trans (le_max_left _ _))
    refine ⟨?_, ?_⟩
    · calc C⁻¹ * (ν.real (oneSidedCylinder T u) * ν.real (oneSidedCylinder T v))
          ≤ (C₁ / C₂ ^ 2) * (ν.real (oneSidedCylinder T u) * ν.real (oneSidedCylinder T v)) :=
            mul_le_mul_of_nonneg_right hCinv_ratio
              (mul_nonneg measureReal_nonneg measureReal_nonneg)
        _ = C₁ * ((C₂⁻¹ * ν.real (oneSidedCylinder T u)) *
              (C₂⁻¹ * ν.real (oneSidedCylinder T v))) := by field_simp [hC₂_pos.ne']
        _ ≤ C₁ * (Eu * Ev) := mul_le_mul_of_nonneg_left (mul_le_mul (hinv_ge hgu.2) (hinv_ge hgv.2)
            (mul_nonneg (inv_pos.mpr hC₂_pos).le measureReal_nonneg) hEu_pos.le) hC₁_pos.le
        _ ≤ ν.real (oneSidedCylinder T (concatWord u v)) := hguv.1
    · calc ν.real (oneSidedCylinder T (concatWord u v))
          ≤ C₂ * (Eu * Ev) := hguv.2
        _ ≤ C₂ * ((C₁⁻¹ * ν.real (oneSidedCylinder T u)) *
              (C₁⁻¹ * ν.real (oneSidedCylinder T v))) := mul_le_mul_of_nonneg_left (mul_le_mul
            (hinv_le hgu.1) (hinv_le hgv.1) hEv_pos.le
            (mul_nonneg (inv_pos.mpr hC₁_pos).le measureReal_nonneg)) hC₂_pos.le
        _ = (C₂ / C₁ ^ 2) * (ν.real (oneSidedCylinder T u) * ν.real (oneSidedCylinder T v)) := by
            field_simp [hC₁_pos.ne']
        _ ≤ C * (ν.real (oneSidedCylinder T u) * ν.real (oneSidedCylinder T v)) :=
            mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
              (mul_nonneg measureReal_nonneg measureReal_nonneg)

/-- **Quasi-Bernoulli property for Ruelle–Gibbs measures**: over a primitive transition relation,
there exists `C > 1` such that `ν.real (oneSidedCylinder T (concatWord u v))` is comparable up to
the multiplicative factor `C` to `ν.real (oneSidedCylinder T u) * ν.real (oneSidedCylinder T v)`
for every admissible concatenation `concatWord u v`. -/
theorem exists_quasiBernoulli_bounds [DecidableEq ι] [Nonempty ι]
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) :
    ∃ C : ℝ, 1 < C ∧ ∀ (m n : ℕ) (u : Fin m → ι) (v : Fin n → ι),
      IsAdmissibleWord T (concatWord u v) →
        C⁻¹ * (ν.real (oneSidedCylinder T u) * ν.real (oneSidedCylinder T v)) ≤
          ν.real (oneSidedCylinder T (concatWord u v)) ∧
        ν.real (oneSidedCylinder T (concatWord u v)) ≤
          C * (ν.real (oneSidedCylinder T u) * ν.real (oneSidedCylinder T v)) :=
  let ⟨C, hC, _, hqb⟩ := H.exists_gibbs_and_quasiBernoulli_const hprim
  ⟨C, hC, hqb⟩

/-! ### 3. Bowen's Exponential Decay of Correlations for Cylinders vs Measurable Sets -/

/-- **Uniform Hölder norm bound on pushed-forward cylinder indicators**: over a primitive
transition relation, there exists `M > 0` such that for every `k : ℕ` and every word
`u : Fin k → ι`, `(normalizedTransferOp T ψ lam h)^[k] 1_{[u]}` is `ρ`-Hölder with
`oneSidedHolderNorm ρ ≤ M * ν.real (oneSidedCylinder T u)`. -/
theorem exists_oneSidedHolderNorm_normalizedTransferOp_indicator_cylinder_le [DecidableEq ι]
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) :
    ∃ M : ℝ, 0 < M ∧ ∀ (k : ℕ) (u : Fin k → ι),
      IsOneSidedHolder ρ ((normalizedTransferOp T ψ lam h)^[k]
        ((oneSidedCylinder T u).indicator (fun _ ↦ (1 : ℝ)))) ∧
      oneSidedHolderNorm ρ ((normalizedTransferOp T ψ lam h)^[k]
        ((oneSidedCylinder T u).indicator (fun _ ↦ (1 : ℝ)))) ≤
        M * ν.real (oneSidedCylinder T u) := by
  classical
  have := H.isProbabilityMeasure_m
  obtain ⟨c₀, hc₀, hh_lo⟩ := exists_pos_le_of_isOneSidedHolder H.isOneSidedHolder_eigenfunc
    H.rho_lt_one H.eigenfunc_pos
  obtain ⟨x_any⟩ : Nonempty (OneSidedMarkovSpace T) := Measure.nonempty_of_neZero m
  let Mh := oneSidedSupNorm h
  have hh_hi : ∀ x, h x ≤ Mh := fun x ↦
    (le_abs_self _).trans (abs_apply_le_oneSidedSupNorm H.isOneSidedHolder_eigenfunc x)
  have hMh_pos : 0 < Mh := hc₀.trans_le ((hh_lo x_any).trans (hh_hi x_any))
  have hh_inv := H.isOneSidedHolder_inv_eigenfunc
  let Hinv := oneSidedHolderSeminorm ρ (fun x ↦ (h x)⁻¹)
  let Hh := oneSidedHolderSeminorm ρ h
  let Dψ := oneSidedHolderSeminorm ρ ψ / (1 - ρ)
  have hHinv_nn : 0 ≤ Hinv := oneSidedHolderSeminorm_nonneg H.rho_pos _
  have hHh_nn : 0 ≤ Hh := oneSidedHolderSeminorm_nonneg H.rho_pos h
  have hDψ_nn : 0 ≤ Dψ :=
    div_nonneg (oneSidedHolderSeminorm_nonneg H.rho_pos ψ) (sub_pos.mpr H.rho_lt_one).le
  have hlam_inv_pos : 0 < lam⁻¹ := inv_pos.mpr H.eigval_pos
  have hc₀_inv_pos : 0 < c₀⁻¹ := inv_pos.mpr hc₀
  obtain ⟨C₁, _, hC₁_pos, _, hbds⟩ := H.gibbs_cylinder_bounds hprim
  let Ksup : ℝ := c₀⁻¹ * Mh * C₁⁻¹
  have hKsup_pos : 0 < Ksup := by positivity
  let Klip : ℝ := max (2 * Ksup) (Hinv * Mh * C₁⁻¹ + c₀⁻¹ * Hh * C₁⁻¹ + c₀⁻¹ * Mh * C₁⁻¹ * Dψ)
  have hKlip_pos : 0 < Klip := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨Ksup + Klip, add_pos hKsup_pos hKlip_pos, fun k u ↦ ?_⟩
  let g_u := (normalizedTransferOp T ψ lam h)^[k]
    ((oneSidedCylinder T u).indicator (fun _ ↦ (1 : ℝ)))
  let μu := ν.real (oneSidedCylinder T u)
  have hμu_nn : 0 ≤ μu := measureReal_nonneg
  have hE_le : ∀ (x : OneSidedMarkovSpace T)
      (hw : IsAdmissibleWord T (@Fin.snoc k (fun _ ↦ ι) u (x.1 0))),
      lam⁻¹ ^ k * Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ k (oneSidedWordBranch u x hw)) ≤
        C₁⁻¹ * μu := fun x hw ↦ by
    have h1 := mul_le_mul_of_nonneg_left
      (hbds k u (oneSidedWordBranch u x hw) (mem_oneSidedCylinder_oneSidedWordBranch u x hw)).1
      (inv_pos.mpr hC₁_pos).le
    rwa [inv_mul_cancel_left₀ hC₁_pos.ne'] at h1
  have hsup : ∀ x : OneSidedMarkovSpace T, |g_u x| ≤ Ksup * μu := fun x ↦ by
    dsimp only [g_u]; rw [H.normalizedTransferOp_iterate_indicator_oneSidedCylinder u x]
    by_cases hw : IsAdmissibleWord T (@Fin.snoc k (fun _ ↦ ι) u (x.1 0))
    · rw [dite_eq_left hw, abs_of_pos (mul_pos (mul_pos (mul_pos (pow_pos hlam_inv_pos k)
        (inv_pos.mpr (H.eigenfunc_pos x))) (H.eigenfunc_pos _)) (Real.exp_pos _))]
      calc lam⁻¹ ^ k * (h x)⁻¹ * h (oneSidedWordBranch u x hw) *
              Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ k (oneSidedWordBranch u x hw))
          = (h x)⁻¹ * h (oneSidedWordBranch u x hw) *
              (lam⁻¹ ^ k * Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ k
                (oneSidedWordBranch u x hw))) := by ring
        _ ≤ (c₀⁻¹ * Mh) * (C₁⁻¹ * μu) := mul_le_mul
            (mul_le_mul (inv_anti₀ hc₀ (hh_lo x)) (hh_hi _) (H.eigenfunc_pos _).le hc₀_inv_pos.le)
            (hE_le x hw) (mul_nonneg (pow_nonneg hlam_inv_pos.le k) (Real.exp_pos _).le)
            (mul_nonneg hc₀_inv_pos.le hMh_pos.le)
        _ = Ksup * μu := by dsimp [Ksup]; ring
    · rw [dite_eq_right hw, abs_zero]; exact mul_nonneg hKsup_pos.le hμu_nn
  have hvar : ∀ (r : ℕ) (x x' : OneSidedMarkovSpace T), OneSidedAgreesUpTo r x x' →
      |g_u x - g_u x'| ≤ (Klip * μu) * ρ ^ r := fun r x x' hxx' ↦ by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [pow_zero, mul_one]
      calc |g_u x - g_u x'| ≤ |g_u x| + |g_u x'| := abs_sub _ _
        _ ≤ (2 * Ksup) * μu := by linarith [hsup x, hsup x']
        _ ≤ Klip * μu := mul_le_mul_of_nonneg_right (le_max_left _ _) hμu_nn
    · have hx0 : x.1 0 = x'.1 0 := hxx' 0 hr
      dsimp only [g_u]
      rw [H.normalizedTransferOp_iterate_indicator_oneSidedCylinder u x,
        H.normalizedTransferOp_iterate_indicator_oneSidedCylinder u x']
      by_cases hw : IsAdmissibleWord T (@Fin.snoc k (fun _ ↦ ι) u (x.1 0))
      · have hw' : IsAdmissibleWord T (@Fin.snoc k (fun _ ↦ ι) u (x'.1 0)) := hx0 ▸ hw
        rw [dite_eq_left hw, dite_eq_left hw']
        let z := oneSidedWordBranch u x hw; let z' := oneSidedWordBranch u x' hw'
        have hzz' : OneSidedAgreesUpTo (k + r) z z' := fun t ht ↦ by
          by_cases htk : t < k
          · rw [oneSidedWordBranch_val_lt u x hw htk, oneSidedWordBranch_val_lt u x' hw' htk]
          · rw [show t = k + (t - k) by omega, oneSidedWordBranch_val_add,
              oneSidedWordBranch_val_add]
            exact hxx' (t - k) (by omega)
        let Ax := (h x)⁻¹; let Ax' := (h x')⁻¹; let Bz := h z; let Bz' := h z'
        let Ez := lam⁻¹ ^ k * Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ k z)
        let Ez' := lam⁻¹ ^ k * Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ k z')
        have hAx'_le : |Ax'| ≤ c₀⁻¹ := by
          rw [abs_of_pos (inv_pos.mpr (H.eigenfunc_pos x'))]; exact inv_anti₀ hc₀ (hh_lo x')
        have hBz_le : |Bz| ≤ Mh := by rw [abs_of_pos (H.eigenfunc_pos z)]; exact hh_hi z
        have hBz'_le : |Bz'| ≤ Mh := by rw [abs_of_pos (H.eigenfunc_pos z')]; exact hh_hi z'
        have hEz_le : |Ez| ≤ C₁⁻¹ * μu := by
          rw [abs_of_pos (mul_pos (pow_pos hlam_inv_pos k) (Real.exp_pos _))]; exact hE_le x hw
        have hdA : |Ax - Ax'| ≤ Hinv * ρ ^ r :=
          abs_sub_le_oneSidedHolderSeminorm_mul_pow hh_inv hxx'
        have hdB : |Bz - Bz'| ≤ Hh * ρ ^ r :=
          (abs_sub_le_oneSidedHolderSeminorm_mul_pow H.isOneSidedHolder_eigenfunc hzz').trans
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one H.rho_pos.le H.rho_lt_one.le (Nat.le_add_left r k)) hHh_nn)
        have hdE : |Ez - Ez'| ≤ (C₁⁻¹ * Dψ * μu) * ρ ^ r := by
          rw [show Ez - Ez' = lam⁻¹ ^ k * (Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ k z) -
              Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ k z')) by dsimp [Ez, Ez']; ring,
            abs_mul, abs_of_pos (pow_pos hlam_inv_pos k)]
          have hmax_le : lam⁻¹ ^ k * max (Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ k z))
              (Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ k z')) ≤ C₁⁻¹ * μu := by
            rw [mul_max_of_nonneg _ _ (pow_nonneg hlam_inv_pos.le k)]
            exact max_le (hE_le x hw) (hE_le x' hw')
          calc lam⁻¹ ^ k * |Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ k z) -
                  Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ k z')|
              ≤ (lam⁻¹ ^ k * max (Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ k z))
                  (Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ k z'))) *
                  |birkhoffSum (oneSidedMarkovShift T) ψ k z -
                    birkhoffSum (oneSidedMarkovShift T) ψ k z'| := by
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_left (abs_exp_sub_exp_le_max _ _)
                  (pow_nonneg hlam_inv_pos.le k)
            _ ≤ (C₁⁻¹ * μu) * (Dψ * ρ ^ r) := mul_le_mul hmax_le
                (H.abs_birkhoffSum_sub_le_pow hzz') (abs_nonneg _)
                (mul_nonneg (inv_pos.mpr hC₁_pos).le hμu_nn)
            _ = (C₁⁻¹ * Dψ * μu) * ρ ^ r := by ring
        have ht1 : |(Ax - Ax') * Bz * Ez| ≤ (Hinv * Mh * C₁⁻¹) * μu * ρ ^ r := by
          rw [abs_mul, abs_mul]
          exact (mul_le_mul (mul_le_mul hdA hBz_le (abs_nonneg _)
            (mul_nonneg hHinv_nn (pow_nonneg H.rho_pos.le r))) hEz_le (abs_nonneg _)
            (mul_nonneg (mul_nonneg hHinv_nn (pow_nonneg H.rho_pos.le r)) hMh_pos.le)).trans_eq
            (by ring)
        have ht2 : |Ax' * (Bz - Bz') * Ez| ≤ (c₀⁻¹ * Hh * C₁⁻¹) * μu * ρ ^ r := by
          rw [abs_mul, abs_mul]
          exact (mul_le_mul (mul_le_mul hAx'_le hdB (abs_nonneg _) hc₀_inv_pos.le) hEz_le
            (abs_nonneg _)
            (mul_nonneg hc₀_inv_pos.le (mul_nonneg hHh_nn (pow_nonneg H.rho_pos.le r)))).trans_eq
            (by ring)
        have ht3 : |Ax' * Bz' * (Ez - Ez')| ≤ (c₀⁻¹ * Mh * C₁⁻¹ * Dψ) * μu * ρ ^ r := by
          rw [abs_mul, abs_mul]
          exact (mul_le_mul (mul_le_mul hAx'_le hBz'_le (abs_nonneg _) hc₀_inv_pos.le) hdE
            (abs_nonneg _) (mul_nonneg hc₀_inv_pos.le hMh_pos.le)).trans_eq (by ring)
        change |lam⁻¹ ^ k * Ax * Bz * Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ k z) -
            lam⁻¹ ^ k * Ax' * Bz' * Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ k z')| ≤ _
        rw [show lam⁻¹ ^ k * Ax * Bz * Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ k z) -
            lam⁻¹ ^ k * Ax' * Bz' * Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ k z') =
            (Ax - Ax') * Bz * Ez + Ax' * (Bz - Bz') * Ez + Ax' * Bz' * (Ez - Ez') by
          dsimp [Ez, Ez']; ring]
        have htri : |(Ax - Ax') * Bz * Ez + Ax' * (Bz - Bz') * Ez + Ax' * Bz' * (Ez - Ez')| ≤
            |(Ax - Ax') * Bz * Ez| + |Ax' * (Bz - Bz') * Ez| + |Ax' * Bz' * (Ez - Ez')| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        exact (by linarith : _ ≤
            (Hinv * Mh * C₁⁻¹ + c₀⁻¹ * Hh * C₁⁻¹ + c₀⁻¹ * Mh * C₁⁻¹ * Dψ) * μu * ρ ^ r).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hμu_nn)
            (pow_nonneg H.rho_pos.le r))
      · have hw' : ¬ IsAdmissibleWord T (@Fin.snoc k (fun _ ↦ ι) u (x'.1 0)) := hx0 ▸ hw
        rw [dite_eq_right hw, dite_eq_right hw', sub_self, abs_zero]
        exact mul_nonneg (mul_nonneg hKlip_pos.le hμu_nn) (pow_nonneg H.rho_pos.le r)
  obtain ⟨hhol, _, _, hnorm⟩ := isOneSidedHolder_of_bounds H.rho_pos
    (mul_nonneg hKsup_pos.le hμu_nn) (mul_nonneg hKlip_pos.le hμu_nn) hsup hvar
  exact ⟨hhol, hnorm.trans_eq (by ring)⟩

/-- **Bowen's exponential decay of correlations for cylinders against arbitrary measurable sets**:
over a primitive transition relation, there exist `D > 0` and `γ ∈ (0, 1)` such that for every
cylinder `oneSidedCylinder T u` of length `k`, every measurable set `B`, and every `n ≥ k`,
`|ν.real ([u] ∩ (σ_T^+)^[n] ⁻¹' B) - ν.real [u] * ν.real B|` is at most
`D * γ ^ (n - k) * (ν.real [u] * ν.real B)`. -/
theorem exists_exp_cylinder_mixing [DecidableEq ι]
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) :
    ∃ D : ℝ, 0 < D ∧ ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (k : ℕ) (u : Fin k → ι) (B : Set (OneSidedMarkovSpace T)),
        MeasurableSet B → ∀ n : ℕ, k ≤ n →
          |ν.real (oneSidedCylinder T u ∩ (oneSidedMarkovShift T)^[n] ⁻¹' B) -
              ν.real (oneSidedCylinder T u) * ν.real B| ≤
            D * γ ^ (n - k) * (ν.real (oneSidedCylinder T u) * ν.real B) := by
  have := H.isProbabilityMeasure_nu
  obtain ⟨M, hM_pos, hcyl_norm⟩ :=
    H.exists_oneSidedHolderNorm_normalizedTransferOp_indicator_cylinder_le hprim
  obtain ⟨K, hK_pos, θ, ⟨hθ0, hθ1⟩, hgap⟩ := H.exists_abs_normalizedTransferOp_sub_integral_le
  refine ⟨K * M, mul_pos hK_pos hM_pos, θ, ⟨hθ0, hθ1⟩, fun k u B hB n hkn ↦ ?_⟩
  let σ₁ := oneSidedMarkovShift T; let Lnorm := normalizedTransferOp T ψ lam h
  let f : OneSidedMarkovSpace T → ℝ := (oneSidedCylinder T u).indicator (fun _ ↦ 1)
  let g : OneSidedMarkovSpace T → ℝ := B.indicator (fun _ ↦ 1)
  let g_u : OneSidedMarkovSpace T → ℝ := Lnorm^[k] f
  have hu_m := measurableSet_oneSidedCylinder T u
  have hf_m : Measurable f := measurable_const.indicator hu_m
  have hf_bd : ∀ x, |f x| ≤ (1 : ℝ) := fun x ↦ by
    by_cases hx : x ∈ oneSidedCylinder T u <;> simp [f, hx]
  have hg_m : Measurable g := measurable_const.indicator hB
  have hg_bd : ∀ x, |g x| ≤ (1 : ℝ) := fun x ↦ by by_cases hx : x ∈ B <;> simp [g, hx]
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ by by_cases hx : x ∈ B <;> simp [g, hx]
  obtain ⟨hgu_hol, hgu_norm⟩ := hcyl_norm k u
  have hint_g : ∫ x, g x ∂ν = ν.real B := by
    rw [integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one]
  have hint_gu : ∫ x, g_u x ∂ν = ν.real (oneSidedCylinder T u) := by
    rw [H.integral_normalizedTransferOp_iterate_eq hf_m ⟨1, hf_bd⟩ k,
      integral_indicator hu_m, setIntegral_const, smul_eq_mul, mul_one]
  have hint_inter : ∫ x, f x * g (σ₁^[n] x) ∂ν =
      ν.real (oneSidedCylinder T u ∩ σ₁^[n] ⁻¹' B) := by
    rw [show (fun x ↦ f x * g (σ₁^[n] x)) =
          (oneSidedCylinder T u ∩ σ₁^[n] ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) from funext fun x ↦ by
        by_cases hx1 : x ∈ oneSidedCylinder T u <;> by_cases hx2 : σ₁^[n] x ∈ B <;>
          simp [f, g, hx1, hx2],
      integral_indicator (hu_m.inter (((measurable_oneSidedMarkovShift T).iterate n) hB)),
      setIntegral_const, smul_eq_mul, mul_one]
  have hadj := H.integral_normalizedTransferOp_iterate_mul hf_m ⟨1, hf_bd⟩ hg_m ⟨1, hg_bd⟩ n
  have hiter : Lnorm^[n] f = Lnorm^[n - k] g_u := by
    conv_lhs => rw [show n = (n - k) + k from (Nat.sub_add_cancel hkn).symm,
      Function.iterate_add_apply]
  have hL_m : Measurable (Lnorm^[n - k] g_u) := by
    have hh_m := H.isOneSidedHolder_eigenfunc.measurable H.rho_lt_one
    rw [show Lnorm^[n - k] g_u = fun x ↦ lam⁻¹ ^ (n - k) * (h x)⁻¹ * (sftTransferOp T ψ)^[n - k]
        (fun y ↦ h y * g_u y) x from funext (normalizedTransferOp_iterate_eq (fun y ↦
        (H.eigenfunc_pos y).ne') (n - k) g_u)]
    exact (measurable_const.mul hh_m.inv).mul (measurable_sftTransferOp_iterate
      (H.isOneSidedHolder_potential.measurable H.rho_lt_one)
      (hh_m.mul (hgu_hol.measurable H.rho_lt_one)) (n - k))
  have hprod1_int : Integrable (fun x ↦ Lnorm^[n - k] g_u x * g x) ν :=
    .of_bound (hL_m.mul hg_m).aestronglyMeasurable
      (|∫ y, g_u y ∂ν| + K * θ ^ (n - k) * oneSidedHolderNorm ρ g_u) (.of_forall fun x ↦ by
        have htri := abs_add_le (Lnorm^[n - k] g_u x - ∫ y, g_u y ∂ν) (∫ y, g_u y ∂ν)
        rw [sub_add_cancel] at htri
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (by linarith [hgap g_u hgu_hol (n - k) x]) (hg_bd x) (abs_nonneg _)
          (add_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg hK_pos.le (pow_nonneg hθ0.le _))
            (oneSidedHolderNorm_nonneg H.rho_pos g_u)))).trans_eq (mul_one _))
  have hg_int : Integrable g ν := .of_bound hg_m.aestronglyMeasurable 1
    (.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hg_bd x))
  have hprod2_int : Integrable (fun x ↦ (∫ y, g_u y ∂ν) * g x) ν := hg_int.const_mul _
  conv_lhs =>
    rw [← hint_inter, ← hadj, hiter, ← hint_gu, ← hint_g,
      show (∫ y, g_u y ∂ν) * ∫ x, g x ∂ν = ∫ x, (∫ y, g_u y ∂ν) * g x ∂ν by
        rw [integral_const_mul], ← integral_sub hprod1_int hprod2_int]
  calc |∫ x, (Lnorm^[n - k] g_u x * g x - (∫ y, g_u y ∂ν) * g x) ∂ν|
      ≤ ∫ x, |Lnorm^[n - k] g_u x * g x - (∫ y, g_u y ∂ν) * g x| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ x, (K * θ ^ (n - k) * oneSidedHolderNorm ρ g_u) * g x ∂ν :=
        integral_mono (hprod1_int.sub hprod2_int).abs (hg_int.const_mul _) fun x ↦ by
          dsimp only; rw [← sub_mul, abs_mul, abs_of_nonneg (hg_nn x)]
          exact mul_le_mul_of_nonneg_right (hgap g_u hgu_hol (n - k) x) (hg_nn x)
    _ = (K * θ ^ (n - k) * oneSidedHolderNorm ρ g_u) * ν.real B := by
        rw [integral_const_mul, hint_g]
    _ ≤ (K * θ ^ (n - k) * (M * ν.real (oneSidedCylinder T u))) * ν.real B :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hgu_norm (mul_nonneg hK_pos.le (pow_nonneg hθ0.le _)))
          measureReal_nonneg
    _ = (K * M) * θ ^ (n - k) * (ν.real (oneSidedCylinder T u) * ν.real B) := by ring

/-- **Exponential cylinder-vs-cylinder mixing corollary**: specialization of
`exists_exp_cylinder_mixing` to pairs of prefix cylinders. -/
theorem exists_exp_cylinder_cylinder_mixing [DecidableEq ι]
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive) :
    ∃ D : ℝ, 0 < D ∧ ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (k l : ℕ) (u : Fin k → ι) (v : Fin l → ι) (n : ℕ), k ≤ n →
        |ν.real (oneSidedCylinder T u ∩ (oneSidedMarkovShift T)^[n] ⁻¹' oneSidedCylinder T v) -
            ν.real (oneSidedCylinder T u) * ν.real (oneSidedCylinder T v)| ≤
          D * γ ^ (n - k) * (ν.real (oneSidedCylinder T u) * ν.real (oneSidedCylinder T v)) := by
  obtain ⟨D, hD, γ, hγ, hmix⟩ := H.exists_exp_cylinder_mixing hprim
  exact ⟨D, hD, γ, hγ, fun k _ u v n hkn ↦
    hmix k u (oneSidedCylinder T v) (measurableSet_oneSidedCylinder T v) n hkn⟩

end IsRuelleGibbsEquilibrium

/-! ### 4. Cylinder-Density Zero-One Lemma -/

section CylinderDensityZeroOne

private lemma isSetRing_oneSidedCylinderUnions {ι : Type*} [Finite ι] (T : ι → ι → Prop) :
    IsSetRing (⋃ N : ℕ, {A : Set (OneSidedMarkovSpace T) |
      ∃ F : Finset (Fin N → ι), A = {x | oneSidedPrefixWord N x ∈ F}}) := by
  classical
  have := Fintype.ofFinite ι
  have liftSet {N M : ℕ} (hNM : N ≤ M) (F : Finset (Fin N → ι)) :
      ∃ F' : Finset (Fin M → ι),
        ({x : OneSidedMarkovSpace T | oneSidedPrefixWord N x ∈ F} : Set (OneSidedMarkovSpace T)) =
          {x | oneSidedPrefixWord M x ∈ F'} := by
    let restrict : (Fin M → ι) → (Fin N → ι) := fun w j ↦ w ⟨j.1, lt_of_lt_of_le j.2 hNM⟩
    refine ⟨Finset.univ.filter (fun w ↦ restrict w ∈ F), ?_⟩
    ext x; simp only [Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [show restrict (oneSidedPrefixWord M x) = oneSidedPrefixWord N x from funext fun _ ↦ rfl]
  refine ⟨Set.mem_iUnion.mpr ⟨0, ∅, by ext x; simp⟩, fun A₁ A₂ hA₁ hA₂ ↦ ?_,
    fun A₁ A₂ hA₁ hA₂ ↦ ?_⟩
  · obtain ⟨N₁, F₁, rfl⟩ := Set.mem_iUnion.mp hA₁; obtain ⟨N₂, F₂, rfl⟩ := Set.mem_iUnion.mp hA₂
    obtain ⟨F₁', h₁⟩ := liftSet (le_max_left N₁ N₂) F₁
    obtain ⟨F₂', h₂⟩ := liftSet (le_max_right N₁ N₂) F₂
    exact Set.mem_iUnion.mpr ⟨max N₁ N₂, F₁' ∪ F₂', by rw [h₁, h₂]; ext x; simp [Finset.mem_union]⟩
  · obtain ⟨N₁, F₁, rfl⟩ := Set.mem_iUnion.mp hA₁; obtain ⟨N₂, F₂, rfl⟩ := Set.mem_iUnion.mp hA₂
    obtain ⟨F₁', h₁⟩ := liftSet (le_max_left N₁ N₂) F₁
    obtain ⟨F₂', h₂⟩ := liftSet (le_max_right N₁ N₂) F₂
    exact Set.mem_iUnion.mpr ⟨max N₁ N₂, F₁' \ F₂', by rw [h₁, h₂]; ext x; simp [Finset.mem_sdiff]⟩

/-- **Beresnevich–Dickinson–Velani cylinder-density zero-one lemma** on `OneSidedMarkovSpace T`:
if a measurable set `S` captures at least a uniform positive fraction `c > 0` of every finite
prefix cylinder under a probability measure `μ`, then `μ S = 1`. -/
theorem measure_eq_one_of_cylinder_density {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {T : ι → ι → Prop} {μ : Measure (OneSidedMarkovSpace T)}
    [IsProbabilityMeasure μ] {S : Set (OneSidedMarkovSpace T)} (hS : MeasurableSet S)
    {c : ℝ} (hc : 0 < c)
    (hdens : ∀ (n : ℕ) (w : Fin n → ι),
      c * μ.real (oneSidedCylinder T w) ≤ μ.real (oneSidedCylinder T w ∩ S)) :
    μ S = 1 := by
  classical
  have := Fintype.ofFinite ι
  let Cfam : Set (Set (OneSidedMarkovSpace T)) :=
    ⋃ N : ℕ, {A | ∃ F : Finset (Fin N → ι), A = {x | oneSidedPrefixWord N x ∈ F}}
  have hprefix_eq : ∀ {N : ℕ} (F : Finset (Fin N → ι)),
      ({x : OneSidedMarkovSpace T | oneSidedPrefixWord N x ∈ F} : Set _) =
        ⋃ w ∈ F, oneSidedCylinder T w := fun {N} F ↦ by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop,
      mem_oneSidedCylinder_iff_oneSidedPrefixWord_eq]
    exact ⟨fun hx ↦ ⟨oneSidedPrefixWord N x, hx, rfl⟩, fun ⟨_, hw, hwx⟩ ↦ hwx ▸ hw⟩
  have hgen : (inferInstance : MeasurableSpace (OneSidedMarkovSpace T)) =
      MeasurableSpace.generateFrom Cfam := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun A hA ↦ ?_)
    · rw [generateFrom_oneSidedCylinders]
      refine MeasurableSpace.generateFrom_le fun C ⟨N, w, hC⟩ ↦ hC ▸
        @MeasurableSpace.measurableSet_generateFrom _ _ _ (Set.mem_iUnion.mpr ⟨N, {w}, by
          ext x; simp only [Set.mem_ofPred_eq, Finset.mem_singleton]
          exact mem_oneSidedCylinder_iff_oneSidedPrefixWord_eq⟩)
    · obtain ⟨N, F, rfl⟩ := Set.mem_iUnion.mp hA
      rw [hprefix_eq F]
      exact MeasurableSet.biUnion F.countable_toSet fun w _ ↦ measurableSet_oneSidedCylinder T w
  have hCcov : ∃ D : Set (Set (OneSidedMarkovSpace T)), D.Countable ∧ D ⊆ Cfam ∧ μ (⋃₀ D)ᶜ = 0 :=
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr
      (Set.mem_iUnion.mpr ⟨0, Finset.univ, Set.ext fun _ ↦
        ⟨fun _ ↦ Set.mem_ofPred_eq.mpr (Finset.mem_univ _), fun _ ↦ Set.mem_univ _⟩⟩), by simp⟩
  have hcompl_real : μ.real Sᶜ = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) measureReal_nonneg
    rw [zero_add]
    let δ : ℝ := ε / (c⁻¹ + 1); have hδ_pos : 0 < δ := div_pos hε (by positivity)
    obtain ⟨A, hAC, hlt⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
      (isSetRing_oneSidedCylinderUnions T) hCcov hgen hS.compl
      (ε := ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ_pos)
    obtain ⟨N, F, rfl⟩ := Set.mem_iUnion.mp hAC
    let A : Set (OneSidedMarkovSpace T) := {x | oneSidedPrefixWord N x ∈ F}
    have hdisj : (F : Set (Fin N → ι)).PairwiseDisjoint (oneSidedCylinder T) :=
      fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
        hne ((mem_oneSidedCylinder_iff_oneSidedPrefixWord_eq.mp hx₁).symm.trans
          (mem_oneSidedCylinder_iff_oneSidedPrefixWord_eq.mp hx₂))
    have hA_real : μ.real A = ∑ w ∈ F, μ.real (oneSidedCylinder T w) := by
      rw [show A = ⋃ w ∈ F, oneSidedCylinder T w from hprefix_eq F,
        measureReal_biUnion_finset hdisj fun w _ ↦ measurableSet_oneSidedCylinder T w]
    have hAS_real : μ.real (A ∩ S) = ∑ w ∈ F, μ.real (oneSidedCylinder T w ∩ S) := by
      rw [show A ∩ S = ⋃ w ∈ F, (oneSidedCylinder T w ∩ S) by
          dsimp only [A]; rw [hprefix_eq F, Set.iUnion₂_inter],
        measureReal_biUnion_finset (fun _ hw₁ _ hw₂ hne ↦ (hdisj hw₁ hw₂ hne).mono
          Set.inter_subset_left Set.inter_subset_left)
          fun w _ ↦ (measurableSet_oneSidedCylinder T w).inter hS]
    have hsym_lt : μ.real (A ∆ Sᶜ) < δ := by
      simpa [A, Measure.real, ENNReal.toReal_ofReal hδ_pos.le] using
        ENNReal.toReal_lt_of_lt_ofReal hlt
    have hcA_le : c * μ.real A ≤ δ := by
      calc c * μ.real A = ∑ w ∈ F, c * μ.real (oneSidedCylinder T w) := by
            rw [hA_real, Finset.mul_sum]
        _ ≤ ∑ w ∈ F, μ.real (oneSidedCylinder T w ∩ S) := Finset.sum_le_sum fun w _ ↦ hdens N w
        _ = μ.real (A ∩ S) := hAS_real.symm
        _ ≤ μ.real (A ∆ Sᶜ) := measureReal_mono fun _ ⟨hxA, hxS⟩ ↦ Or.inl ⟨hxA, fun h ↦ h hxS⟩
        _ ≤ δ := hsym_lt.le
    have hA_le : μ.real A ≤ c⁻¹ * δ := by
      have h1 := mul_le_mul_of_nonneg_left hcA_le (inv_pos.mpr hc).le
      rwa [inv_mul_cancel_left₀ hc.ne'] at h1
    calc μ.real Sᶜ ≤ μ.real (A ∪ (A ∆ Sᶜ)) := measureReal_mono fun x hx ↦
          if hxA : x ∈ A then Or.inl hxA else Or.inr (Or.inr ⟨hx, hxA⟩)
      _ ≤ μ.real A + μ.real (A ∆ Sᶜ) := measureReal_union_le _ _
      _ ≤ c⁻¹ * δ + δ := add_le_add hA_le hsym_lt.le
      _ = ε := by dsimp [δ]; field_simp [(by positivity : c⁻¹ + 1 ≠ 0)]
  have hadd := measure_add_measure_compl hS (μ := μ)
  have hcompl_zero : μ Sᶜ = 0 := (measureReal_eq_zero_iff (measure_ne_top μ Sᶜ)).mp hcompl_real
  rwa [hcompl_zero, add_zero, measure_univ] at hadd

/-- Real-valued form of `Dynamics.measure_eq_one_of_cylinder_density`. -/
theorem measureReal_eq_one_of_cylinder_density {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {T : ι → ι → Prop} {μ : Measure (OneSidedMarkovSpace T)}
    [IsProbabilityMeasure μ] {S : Set (OneSidedMarkovSpace T)} (hS : MeasurableSet S)
    {c : ℝ} (hc : 0 < c)
    (hdens : ∀ (n : ℕ) (w : Fin n → ι),
      c * μ.real (oneSidedCylinder T w) ≤ μ.real (oneSidedCylinder T w ∩ S)) :
    μ.real S = 1 := by
  rw [Measure.real, measure_eq_one_of_cylinder_density hS hc hdens, ENNReal.toReal_one]

/-- Null-complement form of `Dynamics.measure_eq_one_of_cylinder_density`. -/
theorem measure_compl_eq_zero_of_cylinder_density {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {T : ι → ι → Prop} {μ : Measure (OneSidedMarkovSpace T)}
    [IsProbabilityMeasure μ] {S : Set (OneSidedMarkovSpace T)} (hS : MeasurableSet S)
    {c : ℝ} (hc : 0 < c)
    (hdens : ∀ (n : ℕ) (w : Fin n → ι),
      c * μ.real (oneSidedCylinder T w) ≤ μ.real (oneSidedCylinder T w ∩ S)) :
    μ Sᶜ = 0 := by
  rw [prob_compl_eq_one_sub hS, measure_eq_one_of_cylinder_density hS hc hdens, tsub_self]

end CylinderDensityZeroOne

/-! ### 5. Gibbs Entropy Identities and Positivity -/

section AtomPartitionParts

private lemma dynamicalRefinement_oneSidedAtomPartition_parts {ι : Type*} [Fintype ι]
    {T : ι → ι → Prop} (hne : Nonempty (OneSidedMarkovSpace T)) (n : ℕ) :
    ((oneSidedAtomPartition T).dynamicalRefinement (oneSidedMarkovShift T) n).parts =
      (by
        classical
        exact (Finset.univ.filter fun w : Fin n → ι ↦ (oneSidedCylinder T w).Nonempty).image
          (oneSidedCylinder T)) := by
  classical
  induction n with
  | zero =>
    obtain ⟨x₀⟩ := hne
    rw [Finpartition.dynamicalRefinement_zero,
      Finpartition.parts_top (Set.nonempty_iff_ne_empty.mp ⟨x₀, Set.mem_univ x₀⟩)]
    ext A
    simp only [Finset.mem_singleton, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hA ↦ ⟨Fin.elim0, ⟨x₀, fun j ↦ j.elim0⟩, by subst hA; ext y; simp⟩,
      fun ⟨_, _, hw⟩ ↦ by subst hw; ext y; simp⟩
  | succ k ih =>
    rw [Finpartition.dynamicalRefinement_succ, Finpartition.parts_inf, Set.bot_eq_empty]
    ext A
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_product, Finset.mem_filter,
      Finset.mem_univ, true_and, Prod.exists, Finpartition.mem_parts_preimage_iff, ih]
    simp only [oneSidedAtomPartition_def, Finpartition.mem_ofFibers_parts]
    constructor
    · rintro ⟨hAne, B, C, ⟨⟨x, rfl⟩, ⟨_, D, ⟨u, _, rfl⟩, rfl⟩⟩, rfl⟩
      obtain ⟨y, hyB, hyC⟩ := Set.nonempty_iff_ne_empty.mpr hAne
      refine ⟨oneSidedPrefixWord (k + 1) y,
        ⟨y, mem_oneSidedCylinder_oneSidedPrefixWord (k + 1) y⟩, ?_⟩
      ext z; simp only [mem_oneSidedCylinder_iff, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff, oneSidedMarkovShift_val_apply] at hyB hyC ⊢
      exact ⟨fun hz ↦ ⟨(hz 0).trans hyB, fun j ↦ (hz j.succ).trans (hyC j)⟩,
        fun ⟨hz0, hzu⟩ j ↦ Fin.cases (hz0.trans hyB.symm) (fun i ↦ (hzu i).trans (hyC i).symm) j⟩
    · rintro ⟨w, ⟨y, hy⟩, rfl⟩
      refine ⟨Set.nonempty_iff_ne_empty.mp ⟨y, hy⟩,
        (fun z : OneSidedMarkovSpace T ↦ z.1 0) ⁻¹' {y.1 0},
        oneSidedMarkovShift T ⁻¹' oneSidedCylinder T (Fin.tail w),
        ⟨⟨y, rfl⟩, ⟨Set.nonempty_iff_ne_empty.mp ⟨y, fun j ↦ hy j.succ⟩,
          oneSidedCylinder T (Fin.tail w),
          ⟨Fin.tail w, ⟨oneSidedMarkovShift T y, fun j ↦ hy j.succ⟩, rfl⟩, rfl⟩⟩, ?_⟩
      ext z; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        mem_oneSidedCylinder_iff, oneSidedMarkovShift_val_apply, Fin.tail]
      exact ⟨fun ⟨hz0, hzt⟩ j ↦ Fin.cases (hz0.trans (hy 0)) hzt j,
        fun hz ↦ ⟨(hz 0).trans (hy 0).symm, fun j ↦ hz j.succ⟩⟩

private lemma continuous_branchWeight_of_continuous {ι : Type*} [TopologicalSpace ι]
    [DiscreteTopology ι] {T : ι → ι → Prop} {g : OneSidedMarkovSpace T → ℝ}
    (hg : Continuous g) (a : ι) :
    Continuous (branchWeight T g a) := by
  have hcl := isClopen_oneSidedBranchDomain T a
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ oneSidedBranchDomain T a
  · exact (hg.comp (continuous_oneSidedInverseBranch T a)).continuousAt.congr
      (Filter.eventually_of_mem (hcl.isOpen.mem_nhds hx) fun y hy ↦ (branchWeight_of_mem hy).symm)
  · exact (continuousAt_const (y := (0 : ℝ))).congr
      (Filter.eventually_of_mem (hcl.isClosed.isOpen_compl.mem_nhds hx) fun y hy ↦
        (branchWeight_of_notMem hy).symm)

end AtomPartitionParts

namespace IsRuelleGibbsEquilibrium

section GibbsEntropy

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [TopologicalSpace ι]
  [MeasurableSingletonClass ι]
  {T : ι → ι → Prop} {ρ lam : ℝ} {ψ h : OneSidedMarkovSpace T → ℝ}
  {m ν : Measure (OneSidedMarkovSpace T)} {νHat : Measure (TwoSidedMarkovSpace T)}
  (H : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat)
include H

/-- **Gibbs Kolmogorov–Sinai entropy identity**:
`(kolmogorovSinaiEntropy (oneSidedMarkovShift T) ν).toReal` equals
`sftTopologicalPressure T ψ - ∫ ψ dν`. -/
theorem kolmogorovSinaiEntropy_toReal_eq_pressure_sub_integral :
    (MeasureTheory.kolmogorovSinaiEntropy (oneSidedMarkovShift T) ν).toReal =
      sftTopologicalPressure T ψ - ∫ x, ψ x ∂ν := by
  have hfe := H.measureFreeEnergy_eq_sftTopologicalPressure
  rw [measureFreeEnergy_def] at hfe; linarith

/-- **Convergence of normalized cylinder Shannon entropy**: for a Ruelle–Gibbs equilibrium,
`-(1 / n) * ∑ w : Fin n → ι, ν.real [w] * log (ν.real [w])` converges as `n → ∞` to
`sftTopologicalPressure T ψ - ∫ x, ψ x ∂ν`. -/
theorem tendsto_cylinder_shannon_entropy :
    Tendsto (fun n : ℕ ↦
        -(1 / (n : ℝ)) * ∑ w : Fin n → ι,
          ν.real (oneSidedCylinder T w) * Real.log (ν.real (oneSidedCylinder T w)))
      atTop (𝓝 (sftTopologicalPressure T ψ - ∫ x, ψ x ∂ν)) := by
  classical
  have := H.isProbabilityMeasure_nu; have hν_mp := H.measurePreserving_oneSidedMarkovShift_nu
  have hlim := hν_mp.tendsto_partitionEntropy_div
    (P := oneSidedAtomPartition T) (fun _ ↦ measurableSet_of_mem_oneSidedAtomPartition T)
  have hdyn_eq : MeasureTheory.dynamicalPartitionEntropy (oneSidedMarkovShift T) ν
      (oneSidedAtomPartition T) = sftTopologicalPressure T ψ - ∫ x, ψ x ∂ν := by
    rw [← H.kolmogorovSinaiEntropy_toReal_eq_pressure_sub_integral,
      kolmogorovSinaiEntropy_oneSidedMarkovShift_eq_dynamical hν_mp,
      ENNReal.toReal_ofReal (MeasureTheory.dynamicalPartitionEntropy_nonneg _ _)]
  rw [hdyn_eq] at hlim
  refine hlim.congr fun n ↦ ?_
  have hpart_eq : MeasureTheory.partitionEntropy ν
      ((oneSidedAtomPartition T).dynamicalRefinement (oneSidedMarkovShift T) n) =
      -∑ w : Fin n → ι,
        ν.real (oneSidedCylinder T w) * Real.log (ν.real (oneSidedCylinder T w)) := by
    let F : Finset (Fin n → ι) := Finset.univ.filter fun w ↦ (oneSidedCylinder T w).Nonempty
    have hinj : Set.InjOn (oneSidedCylinder T) (F : Set (Fin n → ι)) := by
      intro w₁ h₁ w₂ h₂ h12
      obtain ⟨x, hx₁⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
      exact (mem_oneSidedCylinder_iff_oneSidedPrefixWord_eq.mp hx₁).symm.trans
        (mem_oneSidedCylinder_iff_oneSidedPrefixWord_eq.mp (h12 ▸ hx₁))
    have htot : ∑ w : Fin n → ι, Real.negMulLog (ν.real (oneSidedCylinder T w)) =
        ∑ w ∈ F, Real.negMulLog (ν.real (oneSidedCylinder T w)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun w : Fin n → ι ↦ (oneSidedCylinder T w).Nonempty),
        Finset.sum_eq_zero (s := Finset.univ.filter fun w : Fin n → ι ↦
          ¬ (oneSidedCylinder T w).Nonempty) fun w hw ↦ by
          rw [Set.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hw).2, measureReal_empty,
            Real.negMulLog_zero], add_zero]
    rw [MeasureTheory.partitionEntropy_def,
      dynamicalRefinement_oneSidedAtomPartition_parts (Measure.nonempty_of_neZero ν) n,
      Finset.sum_image hinj, ← htot, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.negMulLog]; ring
  rw [hpart_eq]; ring

/-- **Positivity of Gibbs entropy from positive asymptotic variance**: on a primitive topological
Markov shift, if `0 < asymptoticVariance (oneSidedMarkovShift T) ψ ν`, then
`0 < sftTopologicalPressure T ψ - ∫ x, ψ x ∂ν`. -/
theorem entropy_pos_of_asymptoticVariance_pos [DecidableEq ι] [Nonempty ι] [DiscreteTopology ι]
    (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    (hvar : 0 < asymptoticVariance (oneSidedMarkovShift T) ψ ν) :
    0 < sftTopologicalPressure T ψ - ∫ x, ψ x ∂ν := by
  have := H.isProbabilityMeasure_nu; have hν_mp := H.measurePreserving_oneSidedMarkovShift_nu
  have _ : Measure.IsOpenPosMeasure ν := H.isOpenPosMeasure_nu hprim
  have hnonneg : 0 ≤ sftTopologicalPressure T ψ - ∫ x, ψ x ∂ν := by
    rw [← H.kolmogorovSinaiEntropy_toReal_eq_pressure_sub_integral]; exact ENNReal.toReal_nonneg
  refine lt_of_le_of_ne hnonneg fun hzero ↦ ?_
  have hent0 : (MeasureTheory.kolmogorovSinaiEntropy (oneSidedMarkovShift T) ν).toReal = 0 := by
    rw [H.kolmogorovSinaiEntropy_toReal_eq_pressure_sub_integral, ← hzero]
  let g := ruelleNormalizedWeight T ψ lam h
  have hh_m : Measurable h := H.isOneSidedHolder_eigenfunc.measurable H.rho_lt_one
  have hg_pos : ∀ y, 0 < g y := ruelleNormalizedWeight_pos H.eigval_pos H.eigenfunc_pos
  have hg_m : Measurable g :=
    (measurable_const.mul (hh_m.div (hh_m.comp (measurable_oneSidedMarkovShift T)))).mul
      (H.isOneSidedHolder_potential.measurable H.rho_lt_one).exp
  have hsum_w : ∀ x : OneSidedMarkovSpace T, ∑ a : ι, branchWeight T g a x = 1 := fun x ↦ by
    have h1 := sftBranchTransferOp_ruelleNormalizedWeight_eq (T := T) (ψ := ψ) (lam := lam)
      (fun y ↦ (H.eigenfunc_pos y).ne') (fun _ ↦ 1) x
    rw [normalizedTransferOp_one H.eigval_pos.ne' (fun y ↦ (H.eigenfunc_pos y).ne')
      H.sftTransferOp_eigenfunc x, sftBranchTransferOp_def] at h1
    simpa only [mul_one] using h1
  obtain ⟨c₀, hc₀, hlo⟩ := exists_pos_le_of_isOneSidedHolder H.isOneSidedHolder_eigenfunc
    H.rho_lt_one H.eigenfunc_pos
  let Bu := max |Real.log c₀| |Real.log (max (oneSidedSupNorm h) c₀)|
  have hBu : ∀ y, |-Real.log (h y)| ≤ Bu := fun y ↦ by
    rw [abs_neg, abs_le]
    exact ⟨by linarith [Real.log_le_log hc₀ (hlo y), neg_abs_le (Real.log c₀),
        le_max_left |Real.log c₀| |Real.log (max (oneSidedSupNorm h) c₀)|],
      by linarith [Real.log_le_log (H.eigenfunc_pos y) (((le_abs_self (h y)).trans
        (abs_apply_le_oneSidedSupNorm H.isOneSidedHolder_eigenfunc y)).trans (le_max_left _ c₀)),
        le_abs_self (Real.log (max (oneSidedSupNorm h) c₀)),
        le_max_right |Real.log c₀| |Real.log (max (oneSidedSupNorm h) c₀)|]⟩
  have hlog_int : Integrable (fun y ↦ Real.log (g y)) ν := by
    rw [show (fun y ↦ Real.log (g y)) = fun y ↦ (ψ y - Real.log lam) +
        ((-Real.log (h (oneSidedMarkovShift T y))) - (-Real.log (h y))) from
      funext (log_ruelleNormalizedWeight H.eigval_pos H.eigenfunc_pos)]
    have hshift_m : Measurable (fun y ↦ -Real.log (h (oneSidedMarkovShift T y))) :=
      hh_m.log.neg.comp (measurable_oneSidedMarkovShift T)
    exact ((H.isOneSidedHolder_potential.integrable H.rho_lt_one ν).sub (integrable_const _)).add
      ((Integrable.of_bound hshift_m.aestronglyMeasurable Bu
          (.of_forall fun y ↦ (Real.norm_eq_abs _).trans_le (hBu _))).sub
        (Integrable.of_bound hh_m.log.neg.aestronglyMeasurable Bu
          (.of_forall fun y ↦ (Real.norm_eq_abs _).trans_le (hBu y))))
  have hfe_log0 : measureFreeEnergy (oneSidedMarkovShift T) (fun y ↦ Real.log (g y)) ν = 0 := by
    have hψ_int := H.isOneSidedHolder_potential.integrable H.rho_lt_one ν
    have hfe := measureFreeEnergy_add_coboundary_of_bounded hν_mp (ψ := fun y ↦ ψ y - Real.log lam)
      (u := fun y ↦ -Real.log (h y)) (hψ_int.sub (integrable_const _)) hh_m.log.neg ⟨Bu, hBu⟩
    rw [show (fun y ↦ Real.log (g y)) = fun y ↦ (ψ y - Real.log lam) +
        ((-Real.log (h (oneSidedMarkovShift T y))) - (-Real.log (h y))) from
      funext (log_ruelleNormalizedWeight H.eigval_pos H.eigenfunc_pos), hfe, measureFreeEnergy_def,
      integral_sub hψ_int (integrable_const _), integral_const, probReal_univ, one_smul,
      ← H.sftTopologicalPressure_eq_log_eigval]
    linarith [H.kolmogorovSinaiEntropy_toReal_eq_pressure_sub_integral]
  have hae_eq := (measureFreeEnergy_log_eq_zero_iff hν_mp hg_m hg_pos hlog_int
    (.of_forall hsum_w)).mp hfe_log0
  have hsum_int : ∑ a : ι, ∫ x, Real.negMulLog (branchWeight T g a x) ∂ν = 0 := by
    rw [← hent0, kolmogorovSinaiEntropy_oneSidedMarkovShift_eq_integral_negMulLog hν_mp]
    exact Finset.sum_congr rfl fun a _ ↦
      integral_congr_ae ((hae_eq a).mono fun _ hx ↦ congrArg Real.negMulLog hx.symm)
  have hnn_term : ∀ (a : ι) (x : OneSidedMarkovSpace T),
      0 ≤ Real.negMulLog (branchWeight T g a x) := fun a x ↦
    Real.negMulLog_nonneg (branchWeight_nonneg (fun y ↦ (hg_pos y).le) a x)
      ((Finset.single_le_sum (fun b _ ↦ branchWeight_nonneg (fun y ↦ (hg_pos y).le) b x)
        (Finset.mem_univ a)).trans_eq (hsum_w x))
  have hcont_g : Continuous g :=
    (continuous_const.mul ((H.isOneSidedHolder_eigenfunc.continuous H.rho_lt_one).div
      ((H.isOneSidedHolder_eigenfunc.continuous H.rho_lt_one).comp
        (continuous_oneSidedMarkovShift T)) fun _ ↦ (H.eigenfunc_pos _).ne')).mul
      (Real.continuous_exp.comp (H.isOneSidedHolder_potential.continuous H.rho_lt_one))
  have hnegMulLog_zero : ∀ (a : ι) (x : OneSidedMarkovSpace T),
      Real.negMulLog (branchWeight T g a x) = 0 := fun a ↦ by
    have hcont_a : Continuous (fun x ↦ Real.negMulLog (branchWeight T g a x)) :=
      Real.continuous_negMulLog.comp (continuous_branchWeight_of_continuous hcont_g a)
    have hint_a : Integrable (fun x ↦ Real.negMulLog (branchWeight T g a x)) ν :=
      .of_bound hcont_a.measurable.aestronglyMeasurable 1 (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hnn_term a x)]
        linarith [Real.negMulLog_le_one_sub_self (branchWeight_nonneg (fun y ↦ (hg_pos y).le) a x),
          branchWeight_nonneg (fun y ↦ (hg_pos y).le) a x])
    exact congrFun ((Continuous.ae_eq_iff_eq ν hcont_a continuous_const).mp <|
      (integral_eq_zero_iff_of_nonneg (hnn_term a) hint_a).mp <|
        (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ integral_nonneg (hnn_term b)).mp
          hsum_int a (Finset.mem_univ a))
  have hcob : IsContCoboundary (oneSidedMarkovShift T) (fun y ↦ ψ y - ∫ z, ψ z ∂ν) := by
    refine ⟨fun y ↦ Real.log (h y),
      (H.isOneSidedHolder_eigenfunc.continuous H.rho_lt_one).log fun y ↦ (H.eigenfunc_pos y).ne',
      fun y ↦ ?_⟩
    have hy0 := hnegMulLog_zero (y.1 0) (oneSidedMarkovShift T y)
    rw [branchWeight_of_mem (y.2 0), oneSidedInverseBranch_oneSidedMarkovShift, Real.negMulLog,
      mul_eq_zero, neg_eq_zero] at hy0
    have hlog_id := log_ruelleNormalizedWeight (T := T) (ψ := ψ) H.eigval_pos H.eigenfunc_pos y
    rw [hy0.resolve_left (hg_pos y).ne'] at hlog_id
    have hint_eq : ∫ z, ψ z ∂ν = Real.log lam := by
      rw [← H.sftTopologicalPressure_eq_log_eigval]; linarith
    rw [hint_eq]; linarith
  have htfae := H.asymptoticVariance_eq_zero_tfae hprim H.isOneSidedHolder_potential
  have hvar0 : asymptoticVariance (oneSidedMarkovShift T) ψ ν = 0 :=
    (htfae (asymptoticVariance (oneSidedMarkovShift T) ψ ν = 0) (List.Mem.head _)
      (IsContCoboundary (oneSidedMarkovShift T) (fun x ↦ ψ x - ∫ y, ψ y ∂ν))
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))).mpr hcob
  linarith

end GibbsEntropy

end IsRuelleGibbsEquilibrium

/-! ### 6. General Finite-Alphabet Bernoulli Ruelle–Gibbs Equilibrium -/

section GeneralBernoulliGibbs

private abbrev mkOneFull {ι : Type*} (ω : ℕ → ι) : OneSidedMarkovSpace (FullRel ι) :=
  ⟨ω, fun _ ↦ trivial⟩

private lemma measurable_mkOneFull {ι : Type*} [MeasurableSpace ι] :
    Measurable (mkOneFull (ι := ι)) := .subtype_mk measurable_id

/-- One-sided Bernoulli product measure on `OneSidedMarkovSpace (FullRel ι)` with symbol
probabilities `p : ι → ℝ`. -/
noncomputable def bernoulliOneSidedMeasure {ι : Type*} [MeasurableSpace ι] (p : ι → ℝ) :
    Measure (OneSidedMarkovSpace (FullRel ι)) :=
  (Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.bernoulliAlphabetMeasure p).map
    fun ω : ℕ → ι ↦ ⟨ω, fun _ ↦ trivial⟩

/-- Definitional unfolding of `Dynamics.bernoulliOneSidedMeasure`. -/
lemma bernoulliOneSidedMeasure_def {ι : Type*} [MeasurableSpace ι] (p : ι → ℝ) :
    bernoulliOneSidedMeasure p =
      (Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.bernoulliAlphabetMeasure p).map
        fun ω : ℕ → ι ↦ ⟨ω, fun _ ↦ trivial⟩ := rfl

/-- `bernoulliOneSidedMeasure p` is a probability measure whenever `p` is a probability vector on
a finite alphabet `ι`. -/
theorem isProbabilityMeasure_bernoulliOneSidedMeasure {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    IsProbabilityMeasure (bernoulliOneSidedMeasure p) := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.bernoulliAlphabetMeasure p) :=
    ProbabilityTheory.isProbabilityMeasure_bernoulliAlphabetMeasure hp0 hp1
  exact ⟨by
    rw [bernoulliOneSidedMeasure_def, Measure.map_apply measurable_mkOneFull .univ,
      Set.preimage_univ, measure_univ]⟩

private lemma bernoulliOneSidedMeasure_cylinder {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    {n : ℕ} (w : Fin n → ι) :
    bernoulliOneSidedMeasure p (oneSidedCylinder (FullRel ι) w) =
      ∏ j : Fin n, ENNReal.ofReal (p (w j)) := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.bernoulliAlphabetMeasure p) :=
    ProbabilityTheory.isProbabilityMeasure_bernoulliAlphabetMeasure hp0 hp1
  have hpre : mkOneFull ⁻¹' oneSidedCylinder (FullRel ι) w =
      (Finset.range n : Set ℕ).pi (fun k ↦ if hk : k < n then {w ⟨k, hk⟩} else Set.univ) := by
    ext ω
    simp only [Set.mem_preimage, mem_oneSidedCylinder_iff, Set.mem_pi, Finset.mem_coe,
      Finset.mem_range, mkOneFull]
    exact ⟨fun h k hk ↦ by simpa [hk] using h ⟨k, hk⟩,
      fun h j ↦ by simpa [j.2] using h j.1 j.2⟩
  rw [bernoulliOneSidedMeasure_def, Measure.map_apply measurable_mkOneFull
      (measurableSet_oneSidedCylinder _ w), hpre,
    Measure.infinitePi_pi (fun _ : ℕ ↦ ProbabilityTheory.bernoulliAlphabetMeasure p) fun k hk ↦ by
      simp only [Finset.mem_range.mp hk, ↓reduceDIte]; exact measurableSet_singleton _]
  exact (Finset.prod_bij (fun (j : Fin n) _ ↦ j.1) (fun j _ ↦ Finset.mem_range.mpr j.2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
    fun j _ ↦ by
      simp only [j.2, ↓reduceDIte, ProbabilityTheory.bernoulliAlphabetMeasure_singleton]).symm

/-- Real cylinder measure formula for `Dynamics.bernoulliOneSidedMeasure`:
`(bernoulliOneSidedMeasure p).real (oneSidedCylinder (FullRel ι) w) = ∏ j : Fin n, p (w j)`. -/
theorem bernoulliOneSidedMeasure_cylinder_real {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    {n : ℕ} (w : Fin n → ι) :
    (bernoulliOneSidedMeasure p).real (oneSidedCylinder (FullRel ι) w) =
      ∏ j : Fin n, p (w j) := by
  rw [Measure.real, bernoulliOneSidedMeasure_cylinder hp0 hp1 w, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun j _ ↦ ENNReal.toReal_ofReal (hp0 (w j))

/-- Locally constant Bernoulli potential `x ↦ Real.log (p (x.1 0))` on
`OneSidedMarkovSpace (FullRel ι)`. -/
noncomputable def bernoulliPotential {ι : Type*} (p : ι → ℝ)
    (x : OneSidedMarkovSpace (FullRel ι)) : ℝ := Real.log (p (x.1 0))

/-- Definitional unfolding of `Dynamics.bernoulliPotential`. -/
lemma bernoulliPotential_def {ι : Type*} (p : ι → ℝ) (x : OneSidedMarkovSpace (FullRel ι)) :
    bernoulliPotential p x = Real.log (p (x.1 0)) := rfl

/-- Pointwise evaluation of `Dynamics.bernoulliPotential`. -/
@[simp, grind =]
lemma bernoulliPotential_apply {ι : Type*} (p : ι → ℝ) (x : OneSidedMarkovSpace (FullRel ι)) :
    bernoulliPotential p x = Real.log (p (x.1 0)) := rfl

/-- Every `bernoulliPotential p` on a finite alphabet is one-sided `ρ`-Hölder for every `ρ > 0`. -/
theorem isOneSidedHolder_bernoulliPotential {ι : Type*} [Finite ι] {ρ : ℝ} (hρ0 : 0 < ρ)
    (p : ι → ℝ) : IsOneSidedHolder ρ (bernoulliPotential p) := by
  have := Fintype.ofFinite ι
  let B : ℝ := ∑ i : ι, |Real.log (p i)|
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hsup : ∀ x : OneSidedMarkovSpace (FullRel ι), |bernoulliPotential p x| ≤ B := fun x ↦
    Finset.single_le_sum (fun i _ ↦ abs_nonneg (Real.log (p i))) (Finset.mem_univ (x.1 0))
  refine (isOneSidedHolder_of_bounds hρ0 hB_nn (mul_nonneg zero_le_two hB_nn) hsup fun n x y hxy ↦
    ?_).1
  cases n with
  | zero =>
    rw [pow_zero, mul_one]
    exact (abs_sub _ _).trans ((add_le_add (hsup x) (hsup y)).trans_eq (two_mul B).symm)
  | succ k =>
    rw [bernoulliPotential_apply, bernoulliPotential_apply, hxy 0 (Nat.zero_lt_succ k), sub_self,
      abs_zero]
    exact mul_nonneg (mul_nonneg zero_le_two hB_nn) (pow_nonneg hρ0.le (k + 1))

private lemma fullRel_true {ι : Type*} (a b : ι) : FullRel ι a b := trivial

private lemma sftTransferOp_bernoulliPotential {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp0 : ∀ i, 0 < p i) (f : OneSidedMarkovSpace (FullRel ι) → ℝ)
    (x : OneSidedMarkovSpace (FullRel ι)) :
    sftTransferOp (FullRel ι) (bernoulliPotential p) f x =
      ∑ a : ι, p a * f (oneSidedMarkovCons a x (fullRel_true a (x.1 0))) := by
  classical
  rw [sftTransferOp_def]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [dite_eq_left (fullRel_true a (x.1 0)), bernoulliPotential_apply,
      oneSidedMarkovCons_val_zero, Real.exp_log (hp0 a)]

private lemma integral_bernoulliOneSidedMeasure_eval_zero {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (f : ι → ℝ) :
    ∫ x, f (x.1 0) ∂(bernoulliOneSidedMeasure p) = ∑ i : ι, p i * f i := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.bernoulliAlphabetMeasure p) :=
    ProbabilityTheory.isProbabilityMeasure_bernoulliAlphabetMeasure hp0 hp1
  have hf : Measurable f := measurable_of_finite f
  have hmap : ∫ x, f (x.1 0) ∂(bernoulliOneSidedMeasure p) =
      ∫ ω : ℕ → ι, f (ω 0) ∂(Measure.infinitePi fun _ : ℕ ↦
        ProbabilityTheory.bernoulliAlphabetMeasure p) :=
    integral_map (φ := mkOneFull) measurable_mkOneFull.aemeasurable
      (hf.comp (measurable_val_apply_oneSided _ 0)).aestronglyMeasurable
  have h1 := integral_map (μ := Measure.infinitePi fun _ : ℕ ↦
      ProbabilityTheory.bernoulliAlphabetMeasure p)
    (φ := Function.eval 0) (measurable_pi_apply 0).aemeasurable hf.aestronglyMeasurable
  rw [Measure.infinitePi_map_eval] at h1
  exact hmap.trans (h1.symm.trans (ProbabilityTheory.integral_bernoulliAlphabetMeasure hp0 hp1 f))

/-- **General finite-alphabet Bernoulli Ruelle–Gibbs equilibrium**: for any strictly positive
probability vector `p` on a finite alphabet `ι` and every `ρ ∈ (0, 1)`, the Bernoulli measure
`bernoulliOneSidedMeasure p` is the Ruelle–Gibbs equilibrium for `bernoulliPotential p` with
leading eigenvalue `1` and constant eigenfunction `1` (under standard Lean axioms). -/
theorem exists_isRuelleGibbsEquilibrium_bernoulli {ι : Type*} [Fintype ι] [TopologicalSpace ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {p : ι → ℝ}
    (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ νHat : Measure (TwoSidedMarkovSpace (FullRel ι)),
      IsRuelleGibbsEquilibrium (FullRel ι) ρ (bernoulliPotential p) 1 (fun _ ↦ 1)
        (bernoulliOneSidedMeasure p) (bernoulliOneSidedMeasure p) νHat := by
  classical
  have hp_nn : ∀ i, 0 ≤ p i := fun i ↦ (hp0 i).le
  have _ : IsProbabilityMeasure (ProbabilityTheory.bernoulliAlphabetMeasure p) :=
    ProbabilityTheory.isProbabilityMeasure_bernoulliAlphabetMeasure hp_nn hp1
  let μ := bernoulliOneSidedMeasure p
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_bernoulliOneSidedMeasure hp_nn hp1
  let mkTwo : (ℤ → ι) → TwoSidedMarkovSpace (FullRel ι) := fun ω ↦ ⟨ω, fun _ ↦ trivial⟩
  have hmkTwo : Measurable mkTwo := .subtype_mk measurable_id
  let νHat : Measure (TwoSidedMarkovSpace (FullRel ι)) :=
    (Measure.infinitePi fun _ : ℤ ↦ ProbabilityTheory.bernoulliAlphabetMeasure p).map mkTwo
  have hνHat_prob : IsProbabilityMeasure νHat :=
    ⟨by rw [Measure.map_apply hmkTwo .univ, Set.preimage_univ, measure_univ]⟩
  have hνHat_mp : MeasurePreserving ⇑(twoSidedMarkovShift (FullRel ι)) νHat νHat := by
    refine ⟨measurable_twoSidedMarkovShift _, ?_⟩
    let e : ℤ ≃ ℤ := Equiv.subRight 1
    have hcomm : ⇑(twoSidedMarkovShift (FullRel ι)) ∘ mkTwo =
        mkTwo ∘ MeasurableEquiv.piCongrLeft (fun _ : ℤ ↦ ι) e := funext fun ω ↦ Subtype.ext <|
      funext fun z ↦ by simp [mkTwo, e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    rw [Measure.map_map (measurable_twoSidedMarkovShift _) hmkTwo, hcomm,
      ← Measure.map_map hmkTwo (MeasurableEquiv.measurable _)]
    exact congrArg (·.map mkTwo) (Measure.infinitePi_map_piCongrLeft
      (fun _ : ℤ ↦ ProbabilityTheory.bernoulliAlphabetMeasure p) e)
  have hνHat_map : νHat.map (twoSidedToOneSided (FullRel ι)) = μ := by
    have _ : IsProbabilityMeasure (νHat.map (twoSidedToOneSided (FullRel ι))) :=
      ⟨by rw [Measure.map_apply (measurable_twoSidedToOneSided _) .univ, Set.preimage_univ,
        measure_univ]⟩
    refine ext_of_generate_finite _ generateFrom_oneSidedCylinders
      (isPiSystem_oneSidedCylinders _) (fun _ ⟨n, w, hs⟩ ↦ ?_) (by simp)
    subst hs
    let IZ : Finset ℤ := (Finset.range n).map ⟨Nat.cast, Nat.cast_injective⟩
    have hpre : mkTwo ⁻¹' (twoSidedToOneSided (FullRel ι) ⁻¹' oneSidedCylinder (FullRel ι) w) =
        (IZ : Set ℤ).pi fun z ↦ if hz : z.toNat < n then {w ⟨z.toNat, hz⟩} else Set.univ := by
      ext ω
      simp only [Set.mem_preimage, mem_oneSidedCylinder_iff, twoSidedToOneSided_val_apply,
        Set.mem_pi, Finset.mem_coe, IZ, Finset.mem_map, Finset.mem_range,
        Function.Embedding.coeFn_mk, mkTwo]
      exact ⟨fun h z ⟨k, hk, hkz⟩ ↦ by subst hkz; simpa [hk] using h ⟨k, hk⟩,
        fun h j ↦ by simpa [j.2] using h (j.1 : ℤ) ⟨j.1, j.2, rfl⟩⟩
    rw [Measure.map_apply (measurable_twoSidedToOneSided _) (measurableSet_oneSidedCylinder _ w),
      Measure.map_apply hmkTwo ((measurable_twoSidedToOneSided _)
        (measurableSet_oneSidedCylinder _ w)), hpre,
      Measure.infinitePi_pi (fun _ : ℤ ↦ ProbabilityTheory.bernoulliAlphabetMeasure p)
        (fun z hz ↦ by
          obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hz
          simp only [Function.Embedding.coeFn_mk, Int.toNat_natCast, Finset.mem_range.mp hk,
            ↓reduceDIte]; exact measurableSet_singleton _),
      bernoulliOneSidedMeasure_cylinder hp_nn hp1 w]
    exact (Finset.prod_bij (fun (j : Fin n) _ ↦ (j.1 : ℤ))
      (fun j _ ↦ Finset.mem_map.mpr ⟨j.1, Finset.mem_range.mpr j.2, rfl⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Int.ofNat.inj h))
      (fun z hz ↦ let ⟨k, hk, hkz⟩ := Finset.mem_map.mp hz
        ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, hkz⟩)
      fun j _ ↦ by simp only [Int.toNat_natCast, j.2, ↓reduceDIte,
        ProbabilityTheory.bernoulliAlphabetMeasure_singleton]).symm
  let c : ι → OneSidedMarkovSpace (FullRel ι) → OneSidedMarkovSpace (FullRel ι) :=
    fun a x ↦ oneSidedMarkovCons a x (fullRel_true a (x.1 0))
  have hc_m : ∀ a : ι, Measurable (c a) := fun a ↦ .subtype_mk (Measurable.of_eval fun n ↦ by
    cases n with
    | zero => exact measurable_const
    | succ k => exact measurable_val_apply_oneSided _ k)
  have hself_sim : (∑ a : ι, ENNReal.ofReal (p a) • μ.map (c a)) = μ := by
    let lhs := ∑ a : ι, ENNReal.ofReal (p a) • μ.map (c a)
    have hlhs_apply (s : Set (OneSidedMarkovSpace (FullRel ι))) (hs : MeasurableSet s) :
        lhs s = ∑ a : ι, ENNReal.ofReal (p a) * μ (c a ⁻¹' s) := by
      simp only [lhs, sum_apply, smul_apply, smul_eq_mul, Measure.map_apply (hc_m _) hs]
    have hlhs_univ : lhs Set.univ = 1 := by
      rw [hlhs_apply _ .univ]
      simp only [Set.preimage_univ, measure_univ, mul_one,
        ← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hp_nn a, hp1, ENNReal.ofReal_one]
    have _ : IsFiniteMeasure lhs := ⟨hlhs_univ ▸ ENNReal.one_lt_top⟩
    refine ext_of_generate_finite _ generateFrom_oneSidedCylinders
      (isPiSystem_oneSidedCylinders _) (fun _ ⟨n, w, hs⟩ ↦ ?_) (by rw [hlhs_univ, measure_univ])
    subst hs; rw [hlhs_apply _ (measurableSet_oneSidedCylinder _ w)]
    cases n with
    | zero =>
      rw [show oneSidedCylinder (FullRel ι) w = Set.univ by ext x; simp]
      simp only [Set.preimage_univ, measure_univ, mul_one,
        ← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hp_nn a, hp1, ENNReal.ofReal_one]
    | succ k =>
      have hpre (a : ι) : c a ⁻¹' oneSidedCylinder (FullRel ι) w =
          if w 0 = a then oneSidedCylinder (FullRel ι) (Fin.tail w) else ∅ := by
        by_cases hwa : w 0 = a
        · rw [ite_eq_left hwa]; ext x; simp only [Set.mem_preimage, mem_oneSidedCylinder_iff]
          exact ⟨fun hx j ↦ hx j.succ, fun hx j ↦ Fin.cases hwa.symm hx j⟩
        · rw [ite_eq_right hwa]; ext x; exact ⟨fun hx ↦ hwa (hx 0).symm, False.elim⟩
      simp_rw [hpre]
      rw [Finset.sum_eq_single (w 0) (fun a _ haw ↦ by rw [ite_eq_right haw.symm, measure_empty,
          mul_zero]) (fun hmem ↦ absurd (Finset.mem_univ _) hmem),
        ite_eq_left rfl, bernoulliOneSidedMeasure_cylinder hp_nn hp1 (Fin.tail w),
        bernoulliOneSidedMeasure_cylinder hp_nn hp1 w, Fin.prod_univ_succ]; rfl
  have hint_transfer : ∀ f : OneSidedMarkovSpace (FullRel ι) → ℝ, Measurable f →
      (∃ B : ℝ, ∀ x, |f x| ≤ B) →
      ∫ x, sftTransferOp (FullRel ι) (bernoulliPotential p) f x ∂μ = 1 * ∫ x, f x ∂μ := by
    intro f hf ⟨B, hB⟩
    have hint_c : ∀ a : ι, Integrable (fun x ↦ f (c a x)) μ := fun a ↦
      .of_bound (hf.comp (hc_m a)).aestronglyMeasurable (max B 0) (.of_forall fun x ↦
        (Real.norm_eq_abs _).trans_le ((hB _).trans (le_max_left B 0)))
    have h1 : ∫ x, f x ∂μ = ∑ a : ι, p a * ∫ x, f (c a x) ∂μ := by
      conv_lhs => rw [← hself_sim]
      rw [integral_finsetSum_measure fun a _ ↦ ((integrable_map_measure hf.aestronglyMeasurable
          (hc_m a).aemeasurable).mpr (hint_c a)).smul_measure ENNReal.ofReal_ne_top]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [integral_smul_measure, ENNReal.toReal_ofReal (hp_nn a), smul_eq_mul,
        integral_map (hc_m a).aemeasurable hf.aestronglyMeasurable]
    rw [one_mul, h1, show sftTransferOp (FullRel ι) (bernoulliPotential p) f =
        fun x ↦ ∑ a : ι, p a * f (c a x) from funext (sftTransferOp_bernoulliPotential hp0 f),
      integral_finsetSum Finset.univ fun a _ ↦ (hint_c a).const_mul (p a)]
    exact Finset.sum_congr rfl fun a _ ↦ integral_const_mul (p a) _
  refine ⟨νHat, hρ0, hρ1, isOneSidedHolder_bernoulliPotential hρ0 p, zero_lt_one,
    isOneSidedHolder_const hρ0 1, fun _ ↦ zero_lt_one, hμ_prob, by simp,
    fun x ↦ by rw [sftTransferOp_bernoulliPotential hp0]; simp [hp1],
    hint_transfer, ⟨2, zero_le_two, ρ, ⟨hρ0, hρ1⟩, fun g hg n ↦ ?_⟩, by simp,
    hνHat_prob, hνHat_mp, hνHat_map⟩
  let A (k : ℕ) (x : OneSidedMarkovSpace (FullRel ι)) : ℝ :=
    (sftTransferOp (FullRel ι) (bernoulliPotential p))^[k] g x
  have hAs (k : ℕ) (x) : A (k + 1) x = ∑ a : ι, p a * A k (c a x) := by
    dsimp only [A]; rw [Function.iterate_succ_apply', sftTransferOp_bernoulliPotential hp0]
  have hosc (m k : ℕ) {x y} (hxy : OneSidedAgreesUpTo k x y) :
      |A m x - A m y| ≤ oneSidedHolderSeminorm ρ g * ρ ^ (k + m) := by
    induction m generalizing k x y with
    | zero => simpa [A] using abs_sub_le_oneSidedHolderSeminorm_mul_pow hg hxy
    | succ r ih =>
      have hc (a : ι) : OneSidedAgreesUpTo (k + 1) (c a x) (c a y) := fun j hj ↦ by
        cases j with | zero => rfl | succ i => exact hxy i (by omega)
      rw [hAs, hAs, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum (g := fun a ↦ p a * (oneSidedHolderSeminorm ρ g * ρ ^ (k + (r + 1))))
          fun a _ ↦ by
            rw [← mul_sub, abs_mul, abs_of_pos (hp0 a)]
            have ha := ih (k + 1) (hc a); rw [show k + 1 + r = k + (r + 1) by omega] at ha
            exact mul_le_mul_of_nonneg_left ha (hp_nn a)).trans_eq
          (by rw [← Finset.sum_mul, hp1, one_mul])
  have hAb (m : ℕ) (x) : |A m x| ≤ oneSidedSupNorm g := by
    induction m generalizing x with
    | zero => simpa [A] using abs_apply_le_oneSidedSupNorm hg x
    | succ r ih =>
      rw [hAs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum (g := fun a ↦ p a * oneSidedSupNorm g) fun a _ ↦ by
          rw [abs_mul, abs_of_pos (hp0 a)]
          exact mul_le_mul_of_nonneg_left (ih (c a x)) (hp_nn a)).trans_eq
          (by rw [← Finset.sum_mul, hp1, one_mul])
  have hAm (m : ℕ) : Measurable (A m) :=
    measurable_sftTransferOp_iterate
      ((isOneSidedHolder_bernoulliPotential hρ0 p).measurable hρ1) (hg.measurable hρ1) m
  have hAi (m : ℕ) : ∫ y, A m y ∂μ = ∫ y, g y ∂μ := by
    induction m with
    | zero => rfl
    | succ r ih =>
      rw [show A (r + 1) = sftTransferOp (FullRel ι) (bernoulliPotential p) (A r) from
          Function.iterate_succ_apply' (sftTransferOp (FullRel ι) (bernoulliPotential p)) r g,
        hint_transfer (A r) (hAm r) ⟨_, hAb r⟩, one_mul, ih]
  have hAint : Integrable (A n) μ := .of_bound (hAm n).aestronglyMeasurable (oneSidedSupNorm g)
    (.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hAb n x))
  let E (x : OneSidedMarkovSpace (FullRel ι)) : ℝ := (1 : ℝ)⁻¹ ^ n * A n x - (∫ y, g y ∂μ) * 1
  have hnn := mul_nonneg (oneSidedHolderSeminorm_nonneg hρ0 g) (pow_nonneg hρ0.le n)
  have hsup_E : oneSidedSupNorm E ≤ oneSidedHolderSeminorm ρ g * ρ ^ n :=
    Real.sSup_le (fun _ ⟨x, hr⟩ ↦ hr ▸ by
      dsimp only [E]
      rw [inv_one, one_pow, one_mul, mul_one, ← hAi n,
        show A n x - ∫ y, A n y ∂μ = ∫ y, (A n x - A n y) ∂μ by
          rw [integral_sub (integrable_const _) hAint, integral_const, probReal_univ, one_smul]]
      exact abs_integral_le_integral_abs.trans <|
        (integral_mono (((integrable_const _).sub hAint).abs) (integrable_const _) fun y ↦ by
          dsimp only [Pi.sub_apply]
          simpa only [zero_add] using hosc n 0 (x := x) (y := y)
            (fun _ hk ↦ absurd hk (Nat.not_lt_zero _))).trans_eq (by simp)) hnn
  have hsemi_E : oneSidedHolderSeminorm ρ E ≤ oneSidedHolderSeminorm ρ g * ρ ^ n :=
    Real.sSup_le (fun _ ⟨k, hr⟩ ↦ hr ▸ (div_le_iff₀ (pow_pos hρ0 k)).mpr (Real.sSup_le
      (fun _ ⟨x, y, hxy, hxyr⟩ ↦ hxyr ▸ by
        dsimp only [E]; simp only [inv_one, one_pow, one_mul, sub_sub_sub_cancel_right]
        exact (hosc n k hxy).trans_eq (by rw [pow_add]; ring))
      (by positivity [oneSidedHolderSeminorm_nonneg hρ0 g]))) hnn
  rw [oneSidedHolderNorm_def, oneSidedHolderNorm_def]
  change oneSidedSupNorm E + oneSidedHolderSeminorm ρ E ≤ _
  nlinarith [oneSidedSupNorm_nonneg g, pow_nonneg hρ0.le n]

/-- Topological pressure of `bernoulliPotential p` vanishes identically:
`sftTopologicalPressure (FullRel ι) (bernoulliPotential p) = 0`. -/
theorem sftTopologicalPressure_bernoulliPotential {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) :
    sftTopologicalPressure (FullRel ι) (bernoulliPotential p) = 0 := by
  let _ : TopologicalSpace ι := ⊥; let _ : MeasurableSpace ι := ⊤
  have _ : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  obtain ⟨_, H⟩ := exists_isRuelleGibbsEquilibrium_bernoulli hp0 hp1 (ρ := 1 / 2)
    (by norm_num) (by norm_num)
  rw [H.sftTopologicalPressure_eq_log_eigval, Real.log_one]

/-- Kolmogorov–Sinai entropy of `bernoulliOneSidedMeasure p` equals
`ProbabilityTheory.bernoulliEntropy p`. -/
theorem entropy_bernoulliOneSidedMeasure {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {p : ι → ℝ} (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) :
    (MeasureTheory.kolmogorovSinaiEntropy (oneSidedMarkovShift (FullRel ι))
        (bernoulliOneSidedMeasure p)).toReal = ProbabilityTheory.bernoulliEntropy p := by
  let _ : TopologicalSpace ι := ⊥
  obtain ⟨_, H⟩ := exists_isRuelleGibbsEquilibrium_bernoulli hp0 hp1 (ρ := 1 / 2)
    (by norm_num) (by norm_num)
  rw [H.kolmogorovSinaiEntropy_toReal_eq_pressure_sub_integral,
    sftTopologicalPressure_bernoulliPotential hp0 hp1, zero_sub,
    show (∫ x, bernoulliPotential p x ∂bernoulliOneSidedMeasure p) =
      ∑ i : ι, p i * Real.log (p i) from
      integral_bernoulliOneSidedMeasure_eval_zero (fun i ↦ (hp0 i).le) hp1 (fun i ↦ Real.log (p i)),
    ProbabilityTheory.bernoulliEntropy_def]

/-- Asymptotic variance of `bernoulliPotential p` under `bernoulliOneSidedMeasure p` equals
`ProbabilityTheory.bernoulliInfoVariance p`. -/
theorem asymptoticVariance_bernoulliPotential {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {p : ι → ℝ} (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) :
    asymptoticVariance (oneSidedMarkovShift (FullRel ι)) (bernoulliPotential p)
        (bernoulliOneSidedMeasure p) = ProbabilityTheory.bernoulliInfoVariance p := by
  let _ : TopologicalSpace ι := ⊥
  obtain ⟨_, H⟩ := exists_isRuelleGibbsEquilibrium_bernoulli hp0 hp1 (ρ := 1 / 2)
    (by norm_num) (by norm_num)
  let μ := bernoulliOneSidedMeasure p; let f := bernoulliPotential p
  have hf_hol : IsOneSidedHolder (1 / 2) f := isOneSidedHolder_bernoulliPotential (by norm_num) p
  have hint_f : ∫ y, f y ∂μ = -ProbabilityTheory.bernoulliEntropy p := by
    rw [ProbabilityTheory.bernoulliEntropy_def, neg_neg]
    exact integral_bernoulliOneSidedMeasure_eval_zero (fun i ↦ (hp0 i).le) hp1
      (fun i ↦ Real.log (p i))
  have hL_f : ∀ x, normalizedTransferOp (FullRel ι) f 1 (fun _ ↦ 1) f x = ∫ y, f y ∂μ :=
    fun x ↦ by
      rw [normalizedTransferOp_def, show (fun y ↦ (1 : ℝ) * f y) = f from funext fun _ ↦ one_mul _,
        sftTransferOp_bernoulliPotential hp0 f x, inv_one, one_mul, one_mul, hint_f,
        ProbabilityTheory.bernoulliEntropy_def, neg_neg]
      exact Finset.sum_congr rfl fun a _ ↦ by
        dsimp only [f]; rw [bernoulliPotential_apply, oneSidedMarkovCons_val_zero]
  have hL_const : ∀ (c : ℝ) (x : OneSidedMarkovSpace (FullRel ι)),
      normalizedTransferOp (FullRel ι) f 1 (fun _ ↦ 1) (fun _ ↦ c) x = c := fun c x ↦ by
    rw [normalizedTransferOp_def, show (fun y ↦ (1 : ℝ) * c) = fun _ ↦ c from funext fun _ ↦
        one_mul c, sftTransferOp_bernoulliPotential hp0, inv_one, one_mul, one_mul,
      ← Finset.sum_mul, hp1, one_mul]
  have hterm_succ : ∀ (k : ℕ) (x : OneSidedMarkovSpace (FullRel ι)),
      (normalizedTransferOp (FullRel ι) f 1 (fun _ ↦ 1))^[k + 1] f x - ∫ y, f y ∂μ = 0 := by
    intro k; induction k with
    | zero => intro x; rw [Function.iterate_one, hL_f x, sub_self]
    | succ r ihr =>
      intro x
      rw [Function.iterate_succ_apply',
        show (normalizedTransferOp (FullRel ι) f 1 (fun _ ↦ 1))^[r + 1] f =
          fun _ ↦ ∫ y, f y ∂μ from funext fun y ↦ sub_eq_zero.mp (ihr y), hL_const, sub_self]
  have hpois_eq : poissonOneSided (FullRel ι) f 1 (fun _ ↦ 1) μ f =
      fun x ↦ f x - ∫ y, f y ∂μ := funext fun x ↦ by
    rw [poissonOneSided_def, tsum_eq_single 0 (fun n hn ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn; exact hterm_succ k x),
      Function.iterate_zero_apply]
  have hgordin_eq : gordinDefect (FullRel ι) f 1 (fun _ ↦ 1) μ f =
      fun x ↦ f x - ∫ y, f y ∂μ := funext fun x ↦ by
    have hp := H.poissonOneSided_sub_normalizedTransferOp hf_hol (oneSidedMarkovShift (FullRel ι) x)
    rw [hpois_eq] at hp
    rw [gordinDefect_def, hpois_eq,
      show normalizedTransferOp (FullRel ι) f 1 (fun _ ↦ 1) (fun z ↦ f z - ∫ w, f w ∂μ)
        (oneSidedMarkovShift (FullRel ι) x) = 0 by linarith, sub_zero]
  rw [H.asymptoticVariance_eq_gordin_l2_sq hf_hol, hgordin_eq,
    show (fun x : OneSidedMarkovSpace (FullRel ι) ↦ (f x - ∫ y, f y ∂μ) ^ 2) =
      fun x ↦ (Real.log (p (x.1 0)) + ProbabilityTheory.bernoulliEntropy p) ^ 2 from funext fun x ↦
        by rw [hint_f]; dsimp [f]; ring,
    integral_bernoulliOneSidedMeasure_eval_zero (fun i ↦ (hp0 i).le) hp1
      (fun i ↦ (Real.log (p i) + ProbabilityTheory.bernoulliEntropy p) ^ 2),
    ProbabilityTheory.bernoulliInfoVariance_eq_sum_sub_sq hp1]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Sharp non-uniformity equivalence for the asymptotic variance of `bernoulliPotential p`:
`asymptoticVariance (oneSidedMarkovShift (FullRel ι)) (bernoulliPotential p)` under
`bernoulliOneSidedMeasure p` is strictly positive iff `p` is non-constant (`∃ i j, p i ≠ p j`). -/
theorem asymptoticVariance_bernoulliPotential_pos_iff {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {p : ι → ℝ} (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) :
    0 < asymptoticVariance (oneSidedMarkovShift (FullRel ι)) (bernoulliPotential p)
        (bernoulliOneSidedMeasure p) ↔ ∃ i j : ι, p i ≠ p j := by
  rw [asymptoticVariance_bernoulliPotential hp0 hp1,
    ProbabilityTheory.bernoulliInfoVariance_pos_iff hp0 hp1]

/-! ### 7. Concrete `[Nontrivial]` Witnesses and Sharpness -/

/-- Negative boundary-transition witness for `Dynamics.concatWord`: on `GoldenMeanRel`, the two
length-`1` words `(1)` and `(1)` are each admissible, yet their concatenation `(1, 1)` fails
`IsAdmissibleWord GoldenMeanRel`. -/
theorem not_isAdmissibleWord_concatWord_goldenMeanRel :
    IsAdmissibleWord GoldenMeanRel (fun _ : Fin 1 ↦ (1 : Fin 2)) ∧
      ¬ IsAdmissibleWord GoldenMeanRel
        (concatWord (fun _ : Fin 1 ↦ (1 : Fin 2)) (fun _ : Fin 1 ↦ (1 : Fin 2))) :=
  ⟨isAdmissibleWord_one GoldenMeanRel _, fun h ↦
    ((isAdmissibleWord_concatWord_iff _ _).mp h).2.2 zero_lt_one zero_lt_one ⟨rfl, rfl⟩⟩

/-- Concrete `[Nontrivial]` positive witness: the non-uniform `(1/3, 2/3)` Bernoulli equilibrium on
`OneSidedMarkovSpace (FullRel (Fin 2))` admits a Ruelle–Gibbs equilibrium with strictly positive
asymptotic variance, strictly positive entropy `bernoulliEntropy p`, and exact cylinder mass `2/9`
on the concatenated word `(0, 1)`. -/
theorem bernoulli_fin_two_nonuniform_witness :
    let p : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 3 else 2 / 3
    (∃ νHat : Measure (TwoSidedMarkovSpace (FullRel (Fin 2))),
      IsRuelleGibbsEquilibrium (FullRel (Fin 2)) (1 / 2) (bernoulliPotential p) 1 (fun _ ↦ 1)
        (bernoulliOneSidedMeasure p) (bernoulliOneSidedMeasure p) νHat) ∧
    0 < asymptoticVariance (oneSidedMarkovShift (FullRel (Fin 2))) (bernoulliPotential p)
      (bernoulliOneSidedMeasure p) ∧
    0 < sftTopologicalPressure (FullRel (Fin 2)) (bernoulliPotential p) -
      ∫ x, bernoulliPotential p x ∂(bernoulliOneSidedMeasure p) ∧
    (MeasureTheory.kolmogorovSinaiEntropy (oneSidedMarkovShift (FullRel (Fin 2)))
      (bernoulliOneSidedMeasure p)).toReal = ProbabilityTheory.bernoulliEntropy p ∧
    (bernoulliOneSidedMeasure p).real
      (oneSidedCylinder (FullRel (Fin 2))
        (concatWord (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun _ : Fin 1 ↦ (1 : Fin 2)))) = 2 / 9 := by
  intro p
  have hp0 : ∀ i : Fin 2, 0 < p i := fun i ↦ by fin_cases i <;> norm_num [p]
  have hp1 : ∑ i : Fin 2, p i = 1 := by rw [Fin.sum_univ_two]; norm_num [p]
  obtain ⟨νHat, H⟩ := exists_isRuelleGibbsEquilibrium_bernoulli hp0 hp1 (ρ := 1 / 2)
    (by norm_num) (by norm_num)
  have hvar := (asymptoticVariance_bernoulliPotential_pos_iff hp0 hp1).mpr ⟨0, 1, by norm_num [p]⟩
  have hcyl : (bernoulliOneSidedMeasure p).real
      (oneSidedCylinder (FullRel (Fin 2))
        (concatWord (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun _ : Fin 1 ↦ (1 : Fin 2)))) = 2 / 9 := by
    rw [bernoulliOneSidedMeasure_cylinder_real (fun i ↦ (hp0 i).le) hp1, Fin.prod_univ_two,
      show concatWord (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun _ : Fin 1 ↦ (1 : Fin 2)) 0 = 0 from
        concatWord_castAdd _ _ 0,
      show concatWord (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun _ : Fin 1 ↦ (1 : Fin 2)) 1 = 1 from
        concatWord_natAdd _ _ 0]
    norm_num [p]
  exact ⟨⟨νHat, H⟩, hvar,
    H.entropy_pos_of_asymptoticVariance_pos isPrimitive_transitionMatrix_fullRel hvar,
    entropy_bernoulliOneSidedMeasure hp0 hp1, hcyl⟩

/-- Concrete `[Nontrivial]` sharpness witness: the uniform `(1/2, 1/2)` Bernoulli equilibrium on
`OneSidedMarkovSpace (FullRel (Fin 2))` has zero asymptotic variance yet strictly positive entropy
`log 2`, demonstrating sharpness of `asymptoticVariance_bernoulliPotential_pos_iff` and
non-reversibility of `entropy_pos_of_asymptoticVariance_pos`. -/
theorem bernoulli_fin_two_uniform_sharpness_witness :
    let q : Fin 2 → ℝ := fun _ ↦ 1 / 2
    asymptoticVariance (oneSidedMarkovShift (FullRel (Fin 2))) (bernoulliPotential q)
      (bernoulliOneSidedMeasure q) = 0 ∧
    (MeasureTheory.kolmogorovSinaiEntropy (oneSidedMarkovShift (FullRel (Fin 2)))
      (bernoulliOneSidedMeasure q)).toReal = Real.log 2 ∧
    0 < sftTopologicalPressure (FullRel (Fin 2)) (bernoulliPotential q) -
      ∫ x, bernoulliPotential q x ∂(bernoulliOneSidedMeasure q) := by
  intro q
  have hq0 : ∀ i : Fin 2, 0 < q i := fun _ ↦ by norm_num [q]
  have hq1 : ∑ i : Fin 2, q i = 1 := by rw [Fin.sum_univ_two]; norm_num [q]
  have hq_unif : q = fun _ : Fin 2 ↦ (Fintype.card (Fin 2) : ℝ)⁻¹ := by ext _; norm_num [q]
  obtain ⟨_, H⟩ := exists_isRuelleGibbsEquilibrium_bernoulli hq0 hq1 (ρ := 1 / 2)
    (by norm_num) (by norm_num)
  have hent : (MeasureTheory.kolmogorovSinaiEntropy (oneSidedMarkovShift (FullRel (Fin 2)))
      (bernoulliOneSidedMeasure q)).toReal = Real.log 2 := by
    rw [entropy_bernoulliOneSidedMeasure hq0 hq1, hq_unif,
      ProbabilityTheory.bernoulliEntropy_uniform]
    norm_num
  exact ⟨by rw [asymptoticVariance_bernoulliPotential hq0 hq1, hq_unif,
      ProbabilityTheory.bernoulliInfoVariance_uniform], hent,
    by rw [← H.kolmogorovSinaiEntropy_toReal_eq_pressure_sub_integral, hent]
       exact Real.log_pos one_lt_two⟩

end GeneralBernoulliGibbs

end Dynamics
