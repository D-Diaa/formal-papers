module

public import PaperLib.Analysis.Matrix.JordanBlock
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Module.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Neumann Series, Closed Cyclic Subspaces, and Unipotent Binomial Operator Expansions

This module develops the Banach-algebraic and linear-algebraic foundations of Gelfand--Hille
nilpotent-perturbation theory, reusing `Matrix.jordanBlock` from
`PaperLib.Analysis.Matrix.JordanBlock`:

1. **Neumann series and polynomial-growth bridge**: Gelfand root-test bound and Neumann series
   `PaperLib.NormedRing.isUnit_one_sub_and_inverse_eq_tsum_of_spectralRadius_lt_one` for elements
   of spectral radius `< 1`, and equivalence
   `PaperLib.ContinuousLinearMap.isBigO_pow_atTop_iff_forall_one_le` between
   `=O[atTop] (fun k ↦ (k : ℝ) ^ p)` and domination for all `k ≥ 1`.
2. **Closed cyclic subspaces and finite-rank unipotency**:
   `PaperLib.ContinuousLinearMap.cyclicSubspace`, `PaperLib.ContinuousLinearMap.IsCyclicVector`,
   finite-dimensional nilpotency
   `PaperLib.ContinuousLinearMap.sub_one_pow_finrank_eq_zero_of_spectrum_subset_singleton_one`, and
   unipotent Jordan block operators `PaperLib.ContinuousLinearMap.jordanBlockOp`.
3. **Binomial expansions and bilateral cyclic closures**: positive and negative binomial orbit
   formulas `PaperLib.ContinuousLinearMap.pow_apply_eq_sum_sub_one_pow` and
   `PaperLib.ContinuousLinearMap.inverse_pow_apply_eq_sum_sub_one_pow` when
   `(A - 1) ^ (r + 1) x = 0`, and bilateral/tail cyclic-subspace identities when
   `spectrum ℂ A = {1}`.

## Main definitions

- `PaperLib.ContinuousLinearMap.cyclicSubspace`, `PaperLib.ContinuousLinearMap.IsCyclicVector`,
  `PaperLib.ContinuousLinearMap.jordanBlockOp`.

## Main results

- `PaperLib.NormedRing.exists_norm_pow_le_of_spectralRadius_lt`,
  `PaperLib.NormedRing.isUnit_one_sub_of_summable_norm_pow`,
  `PaperLib.NormedRing.isUnit_one_sub_and_inverse_eq_tsum_of_spectralRadius_lt_one`.
- `PaperLib.Matrix.jordanBlock_eq_scalar_add_zero`,
  `PaperLib.Matrix.jordanBlock_zero_pow_apply`,
  `PaperLib.Matrix.jordanBlock_zero_pow_eq_zero`,
  `PaperLib.Matrix.isNilpotent_jordanBlock_zero`.
- `PaperLib.ContinuousLinearMap.sub_one_pow_finrank_eq_zero_of_spectrum_subset_singleton_one`,
  `PaperLib.ContinuousLinearMap.isNilpotent_sub_one_of_spectrum_eq_singleton_one`,
  `PaperLib.ContinuousLinearMap.isCyclicVector_jordanBlockOp_iff`.
- `PaperLib.ContinuousLinearMap.pow_apply_eq_sum_sub_one_pow`,
  `PaperLib.ContinuousLinearMap.inverse_pow_apply_eq_sum_sub_one_pow`,
  `PaperLib.ContinuousLinearMap.inverse_eq_tsum_one_sub_pow`,
  `PaperLib.ContinuousLinearMap.cyclicSubspace_eq_bilateral_closure`,
  `PaperLib.ContinuousLinearMap.cyclicSubspace_eq_tail_closure`,
  `PaperLib.ContinuousLinearMap.isBigO_pow_atTop_iff_forall_one_le`.

## References

- F. F. Bonsall and J. Duncan, *Complete Normed Algebras*, Springer-Verlag, Berlin, 1973.
  DOI: `10.1007/978-3-642-65669-9`.
- B. Aupetit, *A Primer on Spectral Theory*, Springer-Verlag, New York, 1991.
  DOI: `10.1007/978-1-4612-3048-9`.
- G. R. Allan and T. J. Ransford, *Power-dominated elements in a Banach algebra*,
  Studia Math. 94 (1989), 63–79. DOI: `10.4064/sm-94-1-63-79`.
- J. Zemánek, *On the Gelfand-Hille theorems*, Banach Center Publ. 30 (1994), 369–385.
-/

public section

open Filter Topology
open scoped Asymptotics

namespace PaperLib.NormedRing

/-- Gelfand root-test bound: if `spectralRadius ℂ T < ENNReal.ofReal r` with `0 < r`, there exists
$C \ge 0$ such that $\|T^n\| \le C r^n$ for every $n \in \mathbb{N}$. -/
theorem exists_norm_pow_le_of_spectralRadius_lt {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] (T : R) {r : ℝ} (hr0 : 0 < r)
    (hT : spectralRadius ℂ T < ENNReal.ofReal r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖T ^ n‖ ≤ C * r ^ n := by
  have htend := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius T
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hT))
  let C_init : ℝ := ∑ k ∈ Finset.range (max K 1), ‖T ^ k‖ / r ^ k
  refine ⟨1 + C_init, by positivity, fun n ↦ ?_⟩
  by_cases hn : max K 1 ≤ n
  · have hn_pos : (0 : ℝ) < n := by exact_mod_cast ((le_max_right K 1).trans hn)
    have hlt := (ENNReal.ofReal_lt_ofReal_iff hr0).mp (hK n ((le_max_left K 1).trans hn))
    have hle : ‖T ^ n‖ ≤ r ^ n := by
      by_cases h0 : ‖T ^ n‖ = 0
      · rw [h0]; positivity
      · have hp : 0 < ‖T ^ n‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        have heq : (‖T ^ n‖ ^ (1 / (n : ℝ))) ^ n = ‖T ^ n‖ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le, one_div_mul_cancel hn_pos.ne',
            Real.rpow_one]
        exact heq ▸ pow_le_pow_left₀ (by positivity) hlt.le n
    have hC_nn : 0 ≤ C_init := Finset.sum_nonneg fun _ _ ↦ by positivity
    exact hle.trans ((one_mul (r ^ n)).symm.le.trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  · have hmem : n ∈ Finset.range (max K 1) := Finset.mem_range.mpr (by omega)
    have hdiv := Finset.single_le_sum (f := fun k ↦ ‖T ^ k‖ / r ^ k) (fun _ _ ↦ by positivity) hmem
    rw [← div_mul_cancel₀ ‖T ^ n‖ (by positivity : r ^ n ≠ 0)]
    exact mul_le_mul_of_nonneg_right (by dsimp [C_init] at *; linarith) (by positivity)

/-- Neumann series in any complete normed ring: if `Summable (fun k : ℕ ↦ ‖T ^ k‖)`, then `1 - T`
is a unit with `Ring.inverse (1 - T) = ∑' k : ℕ, T ^ k`. -/
theorem isUnit_one_sub_of_summable_norm_pow {R : Type*} [NormedRing R] [CompleteSpace R] {T : R}
    (hsum_norm : Summable (fun k : ℕ ↦ ‖T ^ k‖)) :
    IsUnit (1 - T) ∧ Ring.inverse (1 - T) = ∑' k : ℕ, T ^ k := by
  let S : R := ∑' n : ℕ, T ^ n
  have hpart : Filter.Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range M, T ^ k) atTop (nhds S) :=
    hsum_norm.of_norm.hasSum.tendsto_sum_nat
  have hlim1 : Filter.Tendsto (fun M : ℕ ↦ (1 : R) - T ^ M) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_zero_iff_norm_tendsto_zero.mpr hsum_norm.tendsto_atTop_zero)
  have hright : S * (1 - T) = 1 :=
    tendsto_nhds_unique (hpart.mul_const (1 - T)) (hlim1.congr fun M ↦ (geom_sum_mul_neg T M).symm)
  have hleft : (1 - T) * S = 1 := by
    refine tendsto_nhds_unique (hpart.const_mul (1 - T)) (hlim1.congr fun M ↦ ?_)
    rw [(Commute.sum_right _ _ _ fun k _ ↦
      ((Commute.one_left T).sub_left (Commute.refl T)).pow_right k).eq, geom_sum_mul_neg]
  have hu : IsUnit (1 - T) := isUnit_iff_exists.mpr ⟨S, hleft, hright⟩
  refine ⟨hu, ?_⟩
  calc
    Ring.inverse (1 - T) = (Ring.inverse (1 - T) * (1 - T)) * S := by rw [mul_assoc, hleft, mul_one]
    _ = S := by rw [Ring.inverse_mul_cancel (1 - T) hu, one_mul]

/-- In any complex Banach algebra, if `spectralRadius ℂ T < 1`, then `‖T ^ k‖` is summable,
`1 - T` is a unit, and `Ring.inverse (1 - T) = ∑' k : ℕ, T ^ k`. -/
theorem isUnit_one_sub_and_inverse_eq_tsum_of_spectralRadius_lt_one
    {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] {T : R}
    (hT : spectralRadius ℂ T < 1) :
    Summable (fun k : ℕ ↦ ‖T ^ k‖) ∧ IsUnit (1 - T) ∧
      Ring.inverse (1 - T) = ∑' k : ℕ, T ^ k := by
  obtain ⟨q_enn, hq_gt, hq_lt⟩ := exists_between hT
  have hq_top : q_enn ≠ ⊤ := ne_top_of_lt hq_lt
  obtain ⟨_, hr_gt, hr_lt⟩ := exists_between hq_gt
  let q : ℝ := q_enn.toReal
  have hq_pos : 0 < q := ENNReal.toReal_pos (lt_of_le_of_lt bot_le (hr_gt.trans hr_lt)).ne' hq_top
  have hq_lt1 : q < 1 := (ENNReal.lt_ofReal_iff_toReal_lt hq_top).mp (by simpa using hq_lt)
  obtain ⟨C, _, hC⟩ := exists_norm_pow_le_of_spectralRadius_lt T hq_pos
    (by rwa [ENNReal.ofReal_toReal hq_top])
  have hsum_norm : Summable (fun n : ℕ ↦ ‖T ^ n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hC
      ((summable_geometric_of_lt_one hq_pos.le hq_lt1).mul_left C)
  exact ⟨hsum_norm, isUnit_one_sub_of_summable_norm_pow hsum_norm⟩

end PaperLib.NormedRing

namespace PaperLib.Matrix

open _root_.Matrix

/-- Decomposition of `Matrix.jordanBlock μ n` into a scalar matrix plus `Matrix.jordanBlock 0 n`. -/
theorem jordanBlock_eq_scalar_add_zero (μ : ℂ) (n : ℕ) :
    jordanBlock μ n = scalar (Fin n) μ + jordanBlock 0 n := by
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Entrywise formula for powers of the nilpotent Jordan shift `Matrix.jordanBlock 0 n`. -/
theorem jordanBlock_zero_pow_apply (n m : ℕ) (i j : Fin n) :
    ((jordanBlock 0 n) ^ m) i j = if i.1 + m = j.1 then 1 else 0 := by
  induction m generalizing i j with
  | zero =>
    rw [pow_zero, _root_.Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, show i.1 ≠ j.1 from fun hv ↦ h (Fin.ext hv)]
  | succ m ih =>
    rw [pow_succ, _root_.Matrix.mul_apply]
    have hterm : ∀ k : Fin n, ((jordanBlock 0 n) ^ m) i k * jordanBlock 0 n k j =
        if i.1 + m = k.1 ∧ k.1 + 1 = j.1 then (1 : ℂ) else 0 := fun k ↦ by
      rw [ih i k, jordanBlock_apply]
      by_cases hkj : k = j
      · subst hkj; by_cases him : i.1 + m = k.1 <;> simp [him]
      · by_cases hstep : k.1 + 1 = j.1
        · by_cases him : i.1 + m = k.1 <;> simp [hkj, hstep, him]
        · simp [hkj, hstep]
    simp_rw [hterm]
    split_ifs with hsum
    · let k₀ : Fin n := ⟨i.1 + m, by omega⟩
      rw [Finset.sum_eq_single k₀]
      · simp [show i.1 + m = k₀.1 ∧ k₀.1 + 1 = j.1 from ⟨rfl, by dsimp [k₀]; omega⟩]
      · intro k _ hk_ne
        simp [show ¬ (i.1 + m = k.1 ∧ k.1 + 1 = j.1) from
          fun ⟨_, _⟩ ↦ hk_ne (Fin.ext (by dsimp [k₀]; omega))]
      · exact fun hmem ↦ absurd (Finset.mem_univ k₀) hmem
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [show ¬ (i.1 + m = k.1 ∧ k.1 + 1 = j.1) from fun ⟨_, _⟩ ↦ hsum (by omega)]

/-- The $n$-th power of the $n \times n$ nilpotent Jordan shift vanishes. -/
theorem jordanBlock_zero_pow_eq_zero (n : ℕ) : (jordanBlock 0 n) ^ n = 0 := by
  ext i j; rw [jordanBlock_zero_pow_apply, _root_.Matrix.zero_apply]
  split_ifs with h <;> [omega; rfl]

/-- Every nilpotent Jordan shift `Matrix.jordanBlock 0 n` is nilpotent. -/
theorem isNilpotent_jordanBlock_zero (n : ℕ) : IsNilpotent (jordanBlock 0 n) :=
  ⟨n, jordanBlock_zero_pow_eq_zero n⟩

end PaperLib.Matrix

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

section CyclicVector

variable {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]
  [ContinuousAdd X] [ContinuousConstSMul 𝕜 X]

/-- The closed cyclic subspace $\overline{\mathrm{span}}\{T^k x : k \ge 0\}$ generated by $x$ under
iterates of $T$. -/
def cyclicSubspace (T : X →L[𝕜] X) (x : X) : Submodule 𝕜 X :=
  (Submodule.span 𝕜 (Set.range fun k : ℕ ↦ (T ^ k) x)).topologicalClosure

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.cyclicSubspace`. -/
theorem cyclicSubspace_def (T : X →L[𝕜] X) (x : X) :
    cyclicSubspace T x =
      (Submodule.span 𝕜 (Set.range fun k : ℕ ↦ (T ^ k) x)).topologicalClosure := by
  rw [cyclicSubspace]

/-- The cyclic subspace `cyclicSubspace T x` is topologically closed in `X`. -/
theorem isClosed_cyclicSubspace (T : X →L[𝕜] X) (x : X) :
    IsClosed (cyclicSubspace T x : Set X) :=
  Submodule.isClosed_topologicalClosure _

/-- Every iterate $(T^k) x$ belongs to `cyclicSubspace T x`. -/
theorem pow_apply_mem_cyclicSubspace (T : X →L[𝕜] X) (x : X) (k : ℕ) :
    (T ^ k) x ∈ cyclicSubspace T x :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)

@[simp]
theorem self_mem_cyclicSubspace (T : X →L[𝕜] X) (x : X) : x ∈ cyclicSubspace T x := by
  simpa using pow_apply_mem_cyclicSubspace T x 0

@[simp]
theorem cyclicSubspace_zero [T1Space X] (T : X →L[𝕜] X) : cyclicSubspace T 0 = ⊥ := by
  have hrange : (Set.range fun k : ℕ ↦ (T ^ k) (0 : X)) = {(0 : X)} := by ext y; simp
  rw [cyclicSubspace_def, hrange, Submodule.span_singleton_eq_bot.mpr rfl]
  exact (show IsClosed ((⊥ : Submodule 𝕜 X) : Set X) by simp).submodule_topologicalClosure_eq

/-- The closed cyclic subspace `cyclicSubspace T x` is invariant under $T$. -/
theorem mapsTo_cyclicSubspace (T : X →L[𝕜] X) (x : X) :
    Set.MapsTo T (cyclicSubspace T x) (cyclicSubspace T x) := by
  let S := Submodule.span 𝕜 (Set.range fun k : ℕ ↦ (T ^ k) x)
  have hS : (S : Set X) ⊆ T ⁻¹' (cyclicSubspace T x : Set X) := fun y hy ↦ by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨k, rfl⟩
      have hk : T ((T ^ k) x) = (T ^ (k + 1)) x := by rw [pow_succ']; rfl
      exact Set.mem_preimage.mpr (hk ▸ pow_apply_mem_cyclicSubspace T x (k + 1))
    · simp
    · intro u v _ _ hu hv; refine Set.mem_preimage.mpr ?_; rw [map_add]
      exact (cyclicSubspace T x).add_mem hu hv
    · intro c u _ hu; refine Set.mem_preimage.mpr ?_; rw [map_smul]
      exact (cyclicSubspace T x).smul_mem c hu
  exact fun y hy ↦ closure_minimal hS ((isClosed_cyclicSubspace T x).preimage T.continuous) hy

/-- A vector $x$ is a cyclic vector for $T$ if $x \ne 0$ and `cyclicSubspace T x = ⊤`. -/
@[expose] def IsCyclicVector (T : X →L[𝕜] X) (x : X) : Prop :=
  x ≠ 0 ∧ cyclicSubspace T x = ⊤

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.IsCyclicVector`. -/
theorem isCyclicVector_def (T : X →L[𝕜] X) (x : X) :
    IsCyclicVector T x ↔ x ≠ 0 ∧ cyclicSubspace T x = ⊤ :=
  Iff.rfl

/-- Characterization of `PaperLib.ContinuousLinearMap.IsCyclicVector`. -/
theorem isCyclicVector_iff (T : X →L[𝕜] X) (x : X) :
    IsCyclicVector T x ↔ x ≠ 0 ∧ cyclicSubspace T x = ⊤ :=
  Iff.rfl

/-- On a nontrivial $T_1$ topological module, `IsCyclicVector T x ↔ cyclicSubspace T x = ⊤`. -/
theorem isCyclicVector_iff_cyclicSubspace_eq_top [Nontrivial X] [T1Space X]
    (T : X →L[𝕜] X) (x : X) :
    IsCyclicVector T x ↔ cyclicSubspace T x = ⊤ :=
  ⟨And.right, fun htop ↦ ⟨fun h0 ↦ bot_ne_top (by rwa [h0, cyclicSubspace_zero] at htop), htop⟩⟩

end CyclicVector

section FiniteDimensionalSpectrum

/-- On a finite-dimensional complex normed space, `spectrum ℂ A.toLinearMap = spectrum ℂ A`. -/
theorem spectrum_toLinearMap_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [FiniteDimensional ℂ X] (A : X →L[ℂ] X) :
    spectrum ℂ A.toLinearMap = spectrum ℂ A := by
  ext μ; simp only [spectrum.mem_iff, not_iff_not]; constructor
  · rintro ⟨u, hu⟩
    let e : X ≃ₗ[ℂ] X := LinearEquiv.ofLinearMap u.val u.inv (hu ▸ u.val_inv) (hu ▸ u.inv_val)
    have heval : e.toLinearMap = algebraMap ℂ (Module.End ℂ X) μ - A.toLinearMap := by
      ext v; exact DFunLike.congr_fun hu v
    let ec : X ≃L[ℂ] X := e.toContinuousLinearEquiv
    refine ⟨⟨ec.toContinuousLinearMap, ec.symm.toContinuousLinearMap, ?_, ?_⟩, ?_⟩
    · ext v; exact ec.apply_symm_apply v
    · ext v; exact ec.symm_apply_apply v
    · ext v; simpa [ec, Algebra.algebraMap_eq_smul_one] using LinearMap.congr_fun heval v
  · rintro ⟨u, hu⟩
    let φ : (X →L[ℂ] X) →ₐ[ℂ] Module.End ℂ X :=
      { toFun := _root_.ContinuousLinearMap.toLinearMap
        map_one' := rfl, map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl, map_add' := fun _ _ ↦ rfl
        commutes' := fun c ↦ by ext v; simp [Algebra.algebraMap_eq_smul_one] }
    have hmap : φ (algebraMap ℂ (X →L[ℂ] X) μ - A) =
        algebraMap ℂ (Module.End ℂ X) μ - A.toLinearMap := by rw [map_sub, AlgHom.commutes]; rfl
    exact hmap ▸ IsUnit.map φ ⟨u, hu⟩

/-- On a finite-dimensional complex normed space $X$, $\sigma(A) \subseteq \{1\}$ implies
$(A - 1)^{\dim X} = 0$. -/
theorem sub_one_pow_finrank_eq_zero_of_spectrum_subset_singleton_one
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    (A : X →L[ℂ] X) (hspec : spectrum ℂ A ⊆ {1}) :
    (A - 1) ^ Module.finrank ℂ X = 0 := by
  let f : Module.End ℂ X := A.toLinearMap
  have hf_spec : spectrum ℂ f ⊆ {1} := by rwa [spectrum_toLinearMap_eq]
  have htop : f.maxGenEigenspace 1 = ⊤ := by
    rw [eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top f]
    refine iSup_le fun μ ↦ ?_
    by_cases hμ : μ = 1
    · subst hμ; exact le_rfl
    · by_contra hne
      have hbot : f.maxGenEigenspace μ ≠ ⊥ := fun hb ↦ hne (hb ▸ bot_le)
      rw [Module.End.maxGenEigenspace_eq] at hbot
      exact hμ (hf_spec (Module.End.hasEigenvalue_of_hasGenEigenvalue hbot).mem_spectrum)
  rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank] at htop
  ext v
  have hv : v ∈ f.genEigenspace 1 (Module.finrank ℂ X) := htop ▸ Submodule.mem_top
  rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker] at hv
  have hpow : ∀ m : ℕ, ((A - 1) ^ m).toLinearMap = ((A - 1).toLinearMap) ^ m := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => ext u; simp [pow_succ, ih]
  have hbase : (A - 1).toLinearMap = f - (1 : ℂ) • (1 : Module.End ℂ X) := by ext u; simp [f]
  have hlin : (((A - 1) ^ Module.finrank ℂ X) : X →L[ℂ] X) v =
      ((f - (1 : ℂ) • (1 : Module.End ℂ X)) ^ Module.finrank ℂ X) v := by
    change (((A - 1) ^ Module.finrank ℂ X).toLinearMap) v = _; rw [hpow, hbase]
  rw [zero_apply, hlin, hv]

/-- On a finite-dimensional complex normed space, if $\sigma(A) = \{1\}$, then $A - 1$ is
nilpotent. -/
theorem isNilpotent_sub_one_of_spectrum_eq_singleton_one
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    (A : X →L[ℂ] X) (hspec : spectrum ℂ A = {1}) :
    IsNilpotent (A - 1) :=
  ⟨Module.finrank ℂ X,
    sub_one_pow_finrank_eq_zero_of_spectrum_subset_singleton_one A hspec.subset⟩

end FiniteDimensionalSpectrum

section JordanBlockOperator

/-- The continuous linear operator on $\mathbb{C}^n$ (`Fin n → ℂ`) induced by
`Matrix.jordanBlock μ n`. -/
noncomputable def jordanBlockOp (n : ℕ) (μ : ℂ) : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
  (_root_.Matrix.toLin' (_root_.Matrix.jordanBlock μ n)).toContinuousLinearMap

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.jordanBlockOp`. -/
theorem jordanBlockOp_def (n : ℕ) (μ : ℂ) :
    jordanBlockOp n μ =
      (_root_.Matrix.toLin' (_root_.Matrix.jordanBlock μ n)).toContinuousLinearMap := by
  rw [jordanBlockOp]

@[simp]
theorem jordanBlockOp_apply (n : ℕ) (μ : ℂ) (x : Fin n → ℂ) (i : Fin n) :
    jordanBlockOp n μ x i =
      μ * x i + ∑ j : Fin n, (if i.1 + 1 = j.1 then (1 : ℂ) else 0) * x j := by
  have hraw : jordanBlockOp n μ x i =
      ∑ j : Fin n, (if i = j then μ else if i.1 + 1 = j.1 then (1 : ℂ) else 0) * x j := by
    rw [jordanBlockOp_def]; change (_root_.Matrix.mulVec (_root_.Matrix.jordanBlock μ n) x) i = _
    simp [_root_.Matrix.mulVec, dotProduct]
  rw [hraw]
  have hsplit : ∀ j : Fin n,
      (if i = j then μ else if i.1 + 1 = j.1 then (1 : ℂ) else 0) * x j =
        (if i = j then μ * x j else 0) + (if i.1 + 1 = j.1 then (1 : ℂ) else 0) * x j := fun j ↦ by
    by_cases hij : i = j <;> [subst hij; skip] <;> simp [*]
  simp_rw [hsplit, Finset.sum_add_distrib]; simp

private noncomputable def matrixToCLMAlgHom (n : ℕ) :
    _root_.Matrix (Fin n) (Fin n) ℂ →ₐ[ℂ] ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) where
  toFun M := (_root_.Matrix.toLin' M).toContinuousLinearMap
  map_one' := by ext x i; simp
  map_mul' M N := by ext x i; simp [_root_.Matrix.toLin'_mul]
  map_zero' := by ext x i; simp
  map_add' M N := by ext x i; simp
  commutes' c := by ext x i; simp [Algebra.algebraMap_eq_smul_one]

private theorem jordanBlockOp_eq_algHom (n : ℕ) (μ : ℂ) :
    jordanBlockOp n μ = matrixToCLMAlgHom n (_root_.Matrix.jordanBlock μ n) :=
  rfl

/-- Decomposition `jordanBlockOp n μ = μ • 1 + jordanBlockOp n 0`. -/
theorem jordanBlockOp_eq_smul_one_add_zero (n : ℕ) (μ : ℂ) :
    jordanBlockOp n μ = μ • (1 : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) + jordanBlockOp n 0 := by
  rw [jordanBlockOp_eq_algHom, jordanBlockOp_eq_algHom,
    PaperLib.Matrix.jordanBlock_eq_scalar_add_zero, map_add]
  congr 1
  change matrixToCLMAlgHom n (algebraMap ℂ (_root_.Matrix (Fin n) (Fin n) ℂ) μ) = μ • 1
  rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]

/-- Coordinatewise action of powers of the nilpotent Jordan shift `jordanBlockOp n 0`. -/
theorem jordanBlockOp_zero_pow_apply (n m : ℕ) (x : Fin n → ℂ) (i : Fin n) :
    ((jordanBlockOp n 0 ^ m) x) i =
      if h : i.1 + m < n then x ⟨i.1 + m, h⟩ else 0 := by
  have hpow :
      jordanBlockOp n 0 ^ m = matrixToCLMAlgHom n ((_root_.Matrix.jordanBlock 0 n) ^ m) := by
    rw [jordanBlockOp_eq_algHom, ← map_pow]
  have hraw : (matrixToCLMAlgHom n ((_root_.Matrix.jordanBlock 0 n) ^ m)) x i =
      ∑ j : Fin n, ((_root_.Matrix.jordanBlock 0 n) ^ m) i j * x j := by
    change (_root_.Matrix.mulVec ((_root_.Matrix.jordanBlock 0 n) ^ m) x) i = _
    simp [_root_.Matrix.mulVec, dotProduct]
  rw [hpow, hraw]; simp_rw [PaperLib.Matrix.jordanBlock_zero_pow_apply]
  split_ifs with h
  · let j₀ : Fin n := ⟨i.1 + m, h⟩
    rw [Finset.sum_eq_single j₀]
    · simp [j₀]
    · intro j _ hj; simp [show i.1 + m ≠ j.1 from fun hv ↦ hj (Fin.ext hv.symm)]
    · exact fun hmem ↦ absurd (Finset.mem_univ j₀) hmem
  · exact Finset.sum_eq_zero fun j _ ↦ by simp [show i.1 + m ≠ j.1 by omega]

/-- The $n$-th power of the $n$-dimensional nilpotent Jordan shift vanishes. -/
theorem jordanBlockOp_zero_pow_eq_zero (n : ℕ) : (jordanBlockOp n 0) ^ n = 0 := by
  ext x i; rw [jordanBlockOp_zero_pow_apply]; split_ifs with h <;> [omega; rfl]

private theorem isUnit_one_sub_of_pow_eq_zero {R : Type*} [Ring R] {T : R} {n : ℕ}
    (hT : T ^ n = 0) : IsUnit (1 - T) :=
  isUnit_iff_exists.mpr ⟨∑ m ∈ Finset.range n, T ^ m,
    by rw [(Commute.sum_right _ _ _ fun m _ ↦
      ((Commute.one_left T).sub_left (Commute.refl T)).pow_right m).eq, geom_sum_mul_neg, hT,
      sub_zero],
    by rw [geom_sum_mul_neg, hT, sub_zero]⟩

private theorem isUnit_one_add_of_pow_eq_zero {R : Type*} [Ring R] {T : R} {n : ℕ}
    (hT : T ^ n = 0) : IsUnit (1 + T) := by
  have hneg : (-T) ^ n = 0 := by rw [neg_pow, hT, mul_zero]
  simpa [sub_neg_eq_add] using isUnit_one_sub_of_pow_eq_zero hneg

/-- The unipotent Jordan block operator `jordanBlockOp n 1` is invertible. -/
theorem isUnit_jordanBlockOp_one (n : ℕ) : IsUnit (jordanBlockOp n 1) := by
  rw [jordanBlockOp_eq_smul_one_add_zero, one_smul]
  exact isUnit_one_add_of_pow_eq_zero (jordanBlockOp_zero_pow_eq_zero n)

/-- Every unipotent Jordan block operator on $\mathbb{C}^{d+1}$ has singleton spectrum $\{1\}$. -/
theorem spectrum_jordanBlockOp_one (d : ℕ) :
    spectrum ℂ (jordanBlockOp (d + 1) 1) = {1} := by
  ext μ; simp only [Set.mem_singleton_iff]; constructor
  · intro hμ; by_contra hne
    have hne0 : μ - 1 ≠ 0 := sub_ne_zero.mpr hne
    let c : ℂ := (μ - 1)⁻¹
    let N₀ : _root_.Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := _root_.Matrix.jordanBlock 0 (d + 1)
    have hN₀ : N₀ ^ (d + 1) = 0 := PaperLib.Matrix.jordanBlock_zero_pow_eq_zero (d + 1)
    obtain ⟨u, hu⟩ := isUnit_one_sub_of_pow_eq_zero (T := c • N₀) (n := d + 1)
      (by rw [smul_pow, hN₀, smul_zero])
    have hscale : algebraMap ℂ (_root_.Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) μ -
        _root_.Matrix.jordanBlock 1 (d + 1) = (μ - 1) • (1 - c • N₀) := by
      rw [Algebra.algebraMap_eq_smul_one, PaperLib.Matrix.jordanBlock_eq_scalar_add_zero]
      ext i j
      simp only [N₀, c, _root_.Matrix.scalar_apply, _root_.Matrix.diagonal_apply,
        _root_.Matrix.sub_apply, _root_.Matrix.smul_apply, _root_.Matrix.add_apply,
        _root_.Matrix.jordanBlock_apply, smul_eq_mul, _root_.Matrix.one_apply]
      split_ifs <;> field_simp [hne0] <;> ring
    have hmat : IsUnit (algebraMap ℂ (_root_.Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) μ -
        _root_.Matrix.jordanBlock 1 (d + 1)) := by
      rw [hscale, ← hu]
      exact isUnit_iff_exists.mpr ⟨c • ↑u⁻¹,
        by rw [smul_mul_smul_comm, Units.mul_inv, mul_inv_cancel₀ hne0, one_smul],
        by rw [smul_mul_smul_comm, Units.inv_mul, inv_mul_cancel₀ hne0, one_smul]⟩
    have hclm : IsUnit (algebraMap ℂ ((Fin (d + 1) → ℂ) →L[ℂ] (Fin (d + 1) → ℂ)) μ -
        jordanBlockOp (d + 1) 1) := by
      have hm := hmat.map (matrixToCLMAlgHom (d + 1))
      simpa [map_sub, AlgHom.commutes, jordanBlockOp_eq_algHom] using hm
    exact (spectrum.mem_iff.mp hμ) hclm
  · rintro rfl; rw [spectrum.mem_iff]; intro hu
    have hneg : algebraMap ℂ ((Fin (d + 1) → ℂ) →L[ℂ] (Fin (d + 1) → ℂ)) 1 -
        jordanBlockOp (d + 1) 1 = - jordanBlockOp (d + 1) 0 := by
      rw [Algebra.algebraMap_eq_smul_one, one_smul, jordanBlockOp_eq_smul_one_add_zero, one_smul]
      abel
    rw [hneg] at hu
    have hu' : IsUnit (jordanBlockOp (d + 1) 0) := by simpa using hu.neg
    have hpow : IsUnit ((jordanBlockOp (d + 1) 0) ^ (d + 1)) := hu'.pow (d + 1)
    rw [jordanBlockOp_zero_pow_eq_zero] at hpow
    have _ : Nontrivial ((Fin (d + 1) → ℂ) →L[ℂ] (Fin (d + 1) → ℂ)) := ⟨⟨0, 1, fun h01 ↦ by
      have hc := congr_fun (_root_.ContinuousLinearMap.ext_iff.mp h01 (fun _ ↦ (1 : ℂ))) 0
      norm_num at hc⟩⟩
    exact not_isUnit_zero hpow

/-- A vector $x \in \mathbb{C}^{d+1}$ is cyclic for `jordanBlockOp (d + 1) μ` if and only if its
last coordinate $x_d$ is nonzero. -/
theorem isCyclicVector_jordanBlockOp_iff (d : ℕ) (μ : ℂ) (x : Fin (d + 1) → ℂ) :
    IsCyclicVector (jordanBlockOp (d + 1) μ) x ↔ x (Fin.last d) ≠ 0 := by
  let J := jordanBlockOp (d + 1) μ
  let N := jordanBlockOp (d + 1) 0
  let S := Submodule.span ℂ (Set.range fun k : ℕ ↦ (J ^ k) x)
  have hcyc_eq : cyclicSubspace J x = S := by
    rw [cyclicSubspace_def]
    exact (Submodule.isClosed_of_finiteDimensional S).submodule_topologicalClosure_eq
  constructor
  · rintro ⟨_, htop⟩ hlast
    have hpow_last : ∀ k : ℕ, ((J ^ k) x) (Fin.last d) = 0 := fun k ↦ by
      induction k with
      | zero => simpa using hlast
      | succ k ih =>
        have hstep : ((J ^ (k + 1)) x) (Fin.last d) = J ((J ^ k) x) (Fin.last d) := by
          rw [pow_succ']; rfl
        rw [hstep, jordanBlockOp_apply, ih, mul_zero, zero_add]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : (Fin.last d).1 + 1 ≠ j.1 := by have := j.2; simp only [Fin.val_last]; omega
        split_ifs with h <;> [exact absurd h hne; simp]
    have hS_last : ∀ y ∈ S, y (Fin.last d) = 0 := fun y hy ↦ by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨k, rfl⟩; exact hpow_last k
      · rfl
      · intro u v _ _ hu hv; simp [hu, hv]
      · intro c u _ hu; simp [hu]
    rw [hcyc_eq] at htop
    have hv0 := hS_last (fun _ : Fin (d + 1) ↦ (1 : ℂ)) (htop ▸ Submodule.mem_top)
    norm_num at hv0
  · intro hlast
    refine ⟨fun hx0 ↦ hlast (by simp [hx0]), ?_⟩
    rw [hcyc_eq]
    have hJ_mem : ∀ y ∈ S, J y ∈ S := fun y hy ↦ by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨k, rfl⟩
        have hk : J ((J ^ k) x) = (J ^ (k + 1)) x := by rw [pow_succ']; rfl
        exact hk ▸ Submodule.subset_span ⟨k + 1, rfl⟩
      · simp
      · intro u v _ _ hu hv; rw [map_add]; exact S.add_mem hu hv
      · intro c u _ hu; rw [map_smul]; exact S.smul_mem c hu
    have hN_eq : N = J - μ • 1 := by
      change jordanBlockOp (d + 1) 0 = jordanBlockOp (d + 1) μ - μ • 1
      rw [jordanBlockOp_eq_smul_one_add_zero (d + 1) μ, add_sub_cancel_left]
    have hNpow_mem : ∀ m : ℕ, (N ^ m) x ∈ S := fun m ↦ by
      induction m with
      | zero => exact Submodule.subset_span ⟨0, rfl⟩
      | succ m ih =>
        have hm : (N ^ (m + 1)) x = (J - μ • 1) ((N ^ m) x) := by rw [pow_succ', ← hN_eq]; rfl
        rw [hm, sub_apply, smul_apply, one_apply_eq_self]
        exact S.sub_mem (hJ_mem _ ih) (S.smul_mem μ ih)
    have hbasis : ∀ (r : ℕ) (hr : r ≤ d),
        Pi.single (⟨r, by omega⟩ : Fin (d + 1)) (1 : ℂ) ∈ S := by
      intro r; induction r using Nat.strong_induction_on with
      | ind r ih =>
        intro hr
        let v := (N ^ (d - r)) x
        have hv_coord := jordanBlockOp_zero_pow_apply (d + 1) (d - r) x
        let tail : Fin (d + 1) → ℂ :=
          ∑ s : Fin r, v ⟨s.1, by omega⟩ • Pi.single (⟨s.1, by omega⟩ : Fin (d + 1)) (1 : ℂ)
        have htail_mem : tail ∈ S := S.sum_mem fun s _ ↦ S.smul_mem _ (ih s.1 s.2 (by omega))
        have hdiff : v - tail =
            x (Fin.last d) • Pi.single (⟨r, by omega⟩ : Fin (d + 1)) (1 : ℂ) := by
          ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          have htail_i : tail i = if i.1 < r then v i else 0 := by
            simp only [tail, Finset.sum_apply]; split_ifs with hi
            · let s₀ : Fin r := ⟨i.1, hi⟩
              rw [Finset.sum_eq_single s₀]
              · simp [show (⟨s₀.1, by omega⟩ : Fin (d + 1)) = i from Fin.ext rfl]
              · intro s _ hne
                simp [Pi.single_eq_of_ne (show i ≠ ⟨s.1, by omega⟩ from
                  fun heq ↦ hne (Fin.ext (congr_arg Fin.val heq).symm))]
              · exact fun hnot ↦ absurd (Finset.mem_univ s₀) hnot
            · refine Finset.sum_eq_zero fun s _ ↦ ?_
              simp [Pi.single_eq_of_ne (show i ≠ ⟨s.1, by omega⟩ from
                fun heq ↦ by have hv := congr_arg Fin.val heq; dsimp at hv; omega)]
          rw [htail_i]; split_ifs with hlt
          · simp [Pi.single_eq_of_ne (show i ≠ ⟨r, by omega⟩ from
              fun heq ↦ by have hv := congr_arg Fin.val heq; dsimp at hv; omega)]
          · rw [sub_zero]
            by_cases heq_val : i.1 = r
            · have hi_eq : i = (⟨r, by omega⟩ : Fin (d + 1)) := Fin.ext heq_val
              rw [hi_eq, Pi.single_eq_same, mul_one]; dsimp [v]; rw [hv_coord]; dsimp
              have hbound : r + (d - r) < d + 1 := by omega
              simp only [hbound, ↓reduceDIte]; congr 1; ext; simp only [Fin.val_last]; omega
            · rw [Pi.single_eq_of_ne (fun heq ↦ heq_val (congr_arg Fin.val heq)), mul_zero]
              dsimp [v]; rw [hv_coord]; split_ifs with hb <;> [omega; rfl]
        have hsmul_mem : x (Fin.last d) • Pi.single (⟨r, by omega⟩ : Fin (d + 1)) (1 : ℂ) ∈ S :=
          hdiff ▸ S.sub_mem (hNpow_mem (d - r)) htail_mem
        simpa [smul_smul, inv_mul_cancel₀ hlast] using S.smul_mem (x (Fin.last d))⁻¹ hsmul_mem
    rw [Submodule.eq_top_iff']; intro y
    rw [show y = ∑ i : Fin (d + 1), y i • Pi.single i (1 : ℂ) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    exact S.sum_mem fun i _ ↦ S.smul_mem (y i) (hbasis i.1 (Nat.lt_succ_iff.mp i.2))

/-- Concrete positive witness for `IsCyclicVector` on $\mathbb{C}^2$. -/
theorem exists_isCyclicVector_jordanBlockOp_two :
    ∃ x : Fin 2 → ℂ, IsCyclicVector (jordanBlockOp 2 1) x :=
  ⟨Pi.single (Fin.last 1) 1, (isCyclicVector_jordanBlockOp_iff 1 1 _).mpr (by simp)⟩

/-- Concrete non-tautology witness for `IsCyclicVector` on $\mathbb{C}^2$. -/
theorem exists_ne_zero_not_isCyclicVector_jordanBlockOp_two :
    ∃ x : Fin 2 → ℂ, x ≠ 0 ∧ ¬ IsCyclicVector (jordanBlockOp 2 1) x := by
  refine ⟨Pi.single 0 1, fun h0 ↦ by have h := congr_fun h0 0; simp at h, ?_⟩
  rw [isCyclicVector_jordanBlockOp_iff]
  exact fun h ↦ h (Pi.single_eq_of_ne (by decide : (Fin.last 1 : Fin 2) ≠ 0) 1)

end JordanBlockOperator

section BinomialOperatorFormulas

/-- If $(A - 1)^{r+1} x = 0$, then $A^k x = \sum_{j=0}^r \binom{k}{j} (A - 1)^j x$. -/
theorem pow_apply_eq_sum_sub_one_pow {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A : X →L[ℂ] X) (x : X) (r : ℕ) (hnil : ((A - 1) ^ (r + 1)) x = 0) (k : ℕ) :
    (A ^ k) x = ∑ j ∈ Finset.range (r + 1), (Nat.choose k j : ℂ) • ((A - 1) ^ j) x := by
  let B := A - 1
  have hnil_ge : ∀ j : ℕ, r + 1 ≤ j → (B ^ j) x = 0 := fun j hj ↦ by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
    have hmul : (B ^ (r + 1 + t)) x = (B ^ t) ((B ^ (r + 1)) x) := by rw [add_comm, pow_add]; rfl
    rw [hmul, hnil, map_zero]
  have happly : (A ^ k) x = ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) • (B ^ j) x := by
    rw [(sub_add_cancel A 1).symm, (Commute.one_right B).add_pow k, sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one]; change ((B ^ j) * (Nat.choose k j : X →L[ℂ] X)) x = _
    have hcast : (Nat.choose k j : X →L[ℂ] X) = (Nat.choose k j : ℂ) • 1 := by
      ext v; simp [Nat.cast_smul_eq_nsmul]
    rw [hcast, mul_smul_comm, mul_one, smul_apply]
  rw [happly]
  change ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) • (B ^ j) x =
    ∑ j ∈ Finset.range (r + 1), (Nat.choose k j : ℂ) • (B ^ j) x
  by_cases hkr : k ≤ r
  · refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hkr)) fun j _ hjnot ↦ ?_
    rw [Finset.mem_range, not_lt] at hjnot; simp [Nat.choose_eq_zero_of_lt (by omega : k < j)]
  · symm; refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hjnot ↦ ?_
    rw [Finset.mem_range, not_lt] at hjnot; simp [hnil_ge j hjnot]

private theorem sum_choose_hockey_stick (k m : ℕ) (hk : 1 ≤ k) :
    (∑ a ∈ Finset.range (m + 1), (Nat.choose (k + a - 1) a : ℂ)) =
      (Nat.choose (k + m) m : ℂ) := by
  norm_cast; induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show k + (m + 1) - 1 = k + m by omega,
      show k + (m + 1) = k + m + 1 by omega, Nat.choose_succ_succ, add_comm]

/-- If `IsUnit A` and $(A - 1)^{r+1} x = 0$, then for every $k \ge 1$,
$(A^{-1})^k x = \sum_{j=0}^r (-1)^j \binom{k+j-1}{j} (A - 1)^j x$. -/
theorem inverse_pow_apply_eq_sum_sub_one_pow {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A : X →L[ℂ] X) (hA : IsUnit A) (x : X) (r : ℕ) (hnil : ((A - 1) ^ (r + 1)) x = 0)
    {k : ℕ} (hk : 1 ≤ k) :
    (Ring.inverse A ^ k) x =
      ∑ j ∈ Finset.range (r + 1),
        ((-1 : ℂ) ^ j * (Nat.choose (k + j - 1) j : ℂ)) • ((A - 1) ^ j) x := by
  let B := A - 1
  have hnil_ge : ∀ j : ℕ, r + 1 ≤ j → (B ^ j) x = 0 := fun j hj ↦ by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
    have hmul : (B ^ (r + 1 + t)) x = (B ^ t) ((B ^ (r + 1)) x) := by rw [add_comm, pow_add]; rfl
    rw [hmul, hnil, map_zero]
  have hinvA : Ring.inverse A * A = 1 := Ring.inverse_mul_cancel A hA
  have hinv_step : ∀ y : X, ((A - 1) ^ (r + 1)) y = 0 →
      Ring.inverse A y = ∑ a ∈ Finset.range (r + 1), (-1 : ℂ) ^ a • (B ^ a) y := fun y hy ↦ by
    let rhs := ∑ a ∈ Finset.range (r + 1), (-1 : ℂ) ^ a • (B ^ a) y
    have hArhs : A rhs = y := by
      rw [show A = 1 + B by simp [B]]
      have hterm : ∀ a : ℕ, ((1 : X →L[ℂ] X) + B) ((-1 : ℂ) ^ a • (B ^ a) y) =
          (-1 : ℂ) ^ a • (B ^ a) y + (-1 : ℂ) ^ a • (B ^ (a + 1)) y := fun a ↦ by
        rw [map_smul, add_apply, one_apply_eq_self, smul_add]; congr 2; rw [pow_succ']; rfl
      simp only [rhs, map_sum, hterm, Finset.sum_add_distrib]
      have hshift : ∑ a ∈ Finset.range (r + 1), (-1 : ℂ) ^ a • (B ^ (a + 1)) y =
          - ∑ a ∈ Finset.Ico 1 (r + 1), (-1 : ℂ) ^ a • (B ^ a) y := by
        rw [Finset.sum_range_succ, hy, smul_zero, add_zero]
        have hico : Finset.Ico 1 (r + 1) = (Finset.range r).map ⟨Nat.succ, Nat.succ_injective⟩ := by
          ext m; simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range,
            Function.Embedding.coeFn_mk]
          exact ⟨fun hm ↦ ⟨m - 1, by omega, by omega⟩, fun ⟨_, _, _⟩ ↦ by omega⟩
        rw [hico, Finset.sum_map, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ by simp [pow_succ, mul_comm, neg_smul]
      have hsplit0 : ∑ a ∈ Finset.range (r + 1), (-1 : ℂ) ^ a • (B ^ a) y =
          y + ∑ a ∈ Finset.Ico 1 (r + 1), (-1 : ℂ) ^ a • (B ^ a) y := by
        rw [show Finset.range (r + 1) = insert 0 (Finset.Ico 1 (r + 1)) by
          ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
          Finset.sum_insert (by simp)]; simp
      rw [hsplit0, hshift, add_neg_cancel_right]
    calc
      Ring.inverse A y = Ring.inverse A (A rhs) := by rw [hArhs]
      _ = (Ring.inverse A * A) rhs := rfl
      _ = rhs := by rw [hinvA, one_apply_eq_self]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  induction m with
  | zero =>
    rw [pow_one, hinv_step x hnil]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show 0 + 1 + j - 1 = j by omega, Nat.choose_self, Nat.cast_one, mul_one]
  | succ m ih =>
    have hstep_pow : (Ring.inverse A ^ (m + 1 + 1)) x =
        Ring.inverse A ((Ring.inverse A ^ (m + 1)) x) := by rw [pow_succ']; rfl
    rw [hstep_pow, ih (by omega), map_sum]
    have hterm : ∀ j ∈ Finset.range (r + 1),
        Ring.inverse A (((-1 : ℂ) ^ j * (Nat.choose (m + 1 + j - 1) j : ℂ)) • (B ^ j) x) =
          ∑ l ∈ Finset.Ico j (r + 1),
            ((-1 : ℂ) ^ l * (Nat.choose (m + 1 + j - 1) j : ℂ)) • (B ^ l) x := fun j _ ↦ by
      rw [map_smul]
      have hj_nil : ((A - 1) ^ (r + 1)) ((B ^ j) x) = 0 := by
        have hmul : (B ^ (r + 1)) ((B ^ j) x) = (B ^ j) ((B ^ (r + 1)) x) := by
          change (B ^ (r + 1) * B ^ j) x = (B ^ j * B ^ (r + 1)) x
          rw [← pow_add, ← pow_add, add_comm]
        change (B ^ (r + 1)) ((B ^ j) x) = 0; rw [hmul, hnil, map_zero]
      rw [hinv_step ((B ^ j) x) hj_nil, Finset.smul_sum]
      have htrunc : (∑ a ∈ Finset.range (r + 1),
          ((-1 : ℂ) ^ j * (Nat.choose (m + 1 + j - 1) j : ℂ)) •
            ((-1 : ℂ) ^ a • (B ^ a) ((B ^ j) x))) =
          ∑ a ∈ Finset.range (r + 1 - j),
            ((-1 : ℂ) ^ (j + a) * (Nat.choose (m + 1 + j - 1) j : ℂ)) • (B ^ (j + a)) x := by
        have hcongr_all : ∀ a : ℕ,
            ((-1 : ℂ) ^ j * (Nat.choose (m + 1 + j - 1) j : ℂ)) •
              ((-1 : ℂ) ^ a • (B ^ a) ((B ^ j) x)) =
              ((-1 : ℂ) ^ (j + a) * (Nat.choose (m + 1 + j - 1) j : ℂ)) • (B ^ (j + a)) x := by
          intro a
          have hba : (B ^ a) ((B ^ j) x) = (B ^ (j + a)) x := by
            change (B ^ a * B ^ j) x = _; rw [← pow_add, add_comm]
          rw [hba, smul_smul]; congr 1; ring
        simp_rw [hcongr_all]; symm
        refine Finset.sum_subset (Finset.range_mono (Nat.sub_le (r + 1) j)) fun a _ hanot ↦ ?_
        rw [Finset.mem_range, not_lt] at hanot; rw [hnil_ge (j + a) (by omega), smul_zero]
      rw [htrunc]
      refine Finset.sum_bij (fun a _ ↦ j + a) ?_ ?_ ?_ ?_
      · intro a ha; rw [Finset.mem_range] at ha; rw [Finset.mem_Ico]; omega
      · intro _ _ _ _ h; omega
      · intro l hl; rw [Finset.mem_Ico] at hl
        exact ⟨l - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [Finset.sum_congr rfl hterm]
    have hswap : (∑ j ∈ Finset.range (r + 1), ∑ l ∈ Finset.Ico j (r + 1),
        ((-1 : ℂ) ^ l * (Nat.choose (m + 1 + j - 1) j : ℂ)) • (B ^ l) x) =
        ∑ l ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (l + 1),
          ((-1 : ℂ) ^ l * (Nat.choose (m + 1 + j - 1) j : ℂ)) • (B ^ l) x := by
      have hlhs : ∀ j ∈ Finset.range (r + 1),
          (∑ l ∈ Finset.Ico j (r + 1),
            ((-1 : ℂ) ^ l * (Nat.choose (m + 1 + j - 1) j : ℂ)) • (B ^ l) x) =
            ∑ l ∈ Finset.range (r + 1),
              if j ≤ l then ((-1 : ℂ) ^ l * (Nat.choose (m + 1 + j - 1) j : ℂ)) • (B ^ l) x
              else 0 := fun j _ ↦ by
        rw [← Finset.sum_filter]; congr 1; ext l
        simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; tauto
      rw [Finset.sum_congr rfl hlhs, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl_lt := Finset.mem_range.mp hl
      rw [← Finset.sum_filter]; congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hswap]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_smul, ← Finset.mul_sum, sum_choose_hockey_stick (m + 1) l (by omega),
      show m + 1 + 1 + l - 1 = m + 1 + l by omega]

/-- Explicit binomial expansion of `jordanBlockOp (d + 1) 1 ^ k`. -/
theorem jordanBlockOp_one_pow_eq_sum (d k : ℕ) :
    jordanBlockOp (d + 1) 1 ^ k =
      ∑ m ∈ Finset.range (d + 1), (Nat.choose k m : ℂ) • jordanBlockOp (d + 1) 0 ^ m := by
  ext x i
  have hsub : jordanBlockOp (d + 1) 1 - 1 = jordanBlockOp (d + 1) 0 := by
    rw [jordanBlockOp_eq_smul_one_add_zero, one_smul, add_sub_cancel_left]
  rw [pow_apply_eq_sum_sub_one_pow _ x d (by rw [hsub, jordanBlockOp_zero_pow_eq_zero, zero_apply])
    k, sum_apply, hsub]
  simp [Finset.sum_apply]

/-- Explicit negative-binomial expansion of `Ring.inverse (jordanBlockOp (d + 1) 1) ^ k` for
$k \ge 1$. -/
theorem inverse_jordanBlockOp_one_pow_eq_sum (d : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Ring.inverse (jordanBlockOp (d + 1) 1) ^ k =
      ∑ m ∈ Finset.range (d + 1),
        ((-1 : ℂ) ^ m * (Nat.choose (k + m - 1) m : ℂ)) • jordanBlockOp (d + 1) 0 ^ m := by
  ext x i
  have hsub : jordanBlockOp (d + 1) 1 - 1 = jordanBlockOp (d + 1) 0 := by
    rw [jordanBlockOp_eq_smul_one_add_zero, one_smul, add_sub_cancel_left]
  rw [inverse_pow_apply_eq_sum_sub_one_pow _ (isUnit_jordanBlockOp_one (d + 1)) x d
    (by rw [hsub, jordanBlockOp_zero_pow_eq_zero, zero_apply]) hk, sum_apply, hsub]
  simp [Finset.sum_apply]

/-- Explicit expansion of `jordanBlockOp (d + 1) 1 ^ k + Ring.inverse (jordanBlockOp (d + 1) 1) ^ k`
for $k \ge 1$. -/
theorem jordanBlockOp_one_pow_add_inverse_pow_eq_sum (d : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    jordanBlockOp (d + 1) 1 ^ k + Ring.inverse (jordanBlockOp (d + 1) 1) ^ k =
      ∑ m ∈ Finset.range (d + 1),
        ((Nat.choose k m : ℂ) + (-1 : ℂ) ^ m * (Nat.choose (k + m - 1) m : ℂ)) •
          jordanBlockOp (d + 1) 0 ^ m := by
  rw [jordanBlockOp_one_pow_eq_sum, inverse_jordanBlockOp_one_pow_eq_sum d hk,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ (add_smul _ _ _).symm

end BinomialOperatorFormulas

section SpectralAlgebraic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- If $\sigma(A) \subseteq \{1\}$, then $A - 1$ has spectral radius $0$. -/
theorem spectralRadius_sub_one_eq_zero {A : X →L[ℂ] X} (hspec : spectrum ℂ A ⊆ {1}) :
    spectralRadius ℂ (A - 1) = 0 := by
  rw [spectralRadius_eq_of_unital]
  refine le_antisymm (iSup₂_le fun μ hμ ↦ ?_) bot_le
  have hmem : μ + 1 ∈ spectrum ℂ A := by
    rw [spectrum.mem_iff] at hμ ⊢
    exact fun hu ↦ hμ (by rwa [show algebraMap ℂ (X →L[ℂ] X) μ - (A - 1) =
      algebraMap ℂ (X →L[ℂ] X) (μ + 1) - A by rw [map_add, map_one]; abel])
  have h0 : μ = 0 := by linear_combination Set.mem_singleton_iff.mp (hspec hmem)
  subst h0; simp

/-- If $\sigma(A) \subseteq \{1\}$, then $1 - A$ has spectral radius $0$. -/
theorem spectralRadius_one_sub_eq_zero {A : X →L[ℂ] X} (hspec : spectrum ℂ A ⊆ {1}) :
    spectralRadius ℂ (1 - A) = 0 := by
  rw [spectralRadius_eq_of_unital]
  refine le_antisymm (iSup₂_le fun μ hμ ↦ ?_) bot_le
  have hmem : 1 - μ ∈ spectrum ℂ A := by
    rw [spectrum.mem_iff] at hμ ⊢
    exact fun hu ↦ hμ ((show algebraMap ℂ (X →L[ℂ] X) μ - (1 - A) =
      - (algebraMap ℂ (X →L[ℂ] X) (1 - μ) - A) by rw [map_sub, map_one]; abel) ▸ hu.neg)
  have h0 : μ = 0 := by linear_combination -Set.mem_singleton_iff.mp (hspec hmem)
  subst h0; simp

/-- Every continuous linear operator $A$ with $\sigma(A) = \{1\}$ is invertible (`IsUnit A`). -/
theorem isUnit_of_spectrum_eq_singleton_one {A : X →L[ℂ] X} (hspec : spectrum ℂ A = {1}) :
    IsUnit A :=
  spectrum.isUnit_of_zero_notMem ℂ (by rw [hspec]; simp)

/-- If $\sigma(A) = \{1\}$, then $\sigma(A^{-1}) = \{1\}$. -/
theorem spectrum_inverse_eq_singleton_one {A : X →L[ℂ] X} (hspec : spectrum ℂ A = {1}) :
    spectrum ℂ (Ring.inverse A) = {1} := by
  obtain ⟨u, rfl⟩ := isUnit_of_spectrum_eq_singleton_one hspec
  rw [show Ring.inverse (u : X →L[ℂ] X) = ↑u⁻¹ by simp]; ext μ
  by_cases hμ0 : μ = 0
  · subst hμ0; simp [Units.zero_notMem_spectrum]
  · let r : ℂˣ := Units.mk0 μ⁻¹ (inv_ne_zero hμ0)
    have hiff : (r : ℂ) ∈ spectrum ℂ (u : X →L[ℂ] X) ↔
        (↑r⁻¹ : ℂ) ∈ spectrum ℂ (↑u⁻¹ : X →L[ℂ] X) := spectrum.inv_mem_iff
    have hr1 : (r : ℂ) = μ⁻¹ := rfl
    have hr2 : (↑r⁻¹ : ℂ) = μ := by simp [r]
    rw [hr1, hr2, hspec, Set.mem_singleton_iff, inv_eq_one] at hiff
    simpa only [Set.mem_singleton_iff] using hiff.symm

end SpectralAlgebraic

section BanachCyclicIdentities

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- If $\sigma(A) = \{1\}$, then $A^{-1} = \sum_{n=0}^\infty (1 - A)^n$. -/
theorem inverse_eq_tsum_one_sub_pow {A : X →L[ℂ] X} (hspec : spectrum ℂ A = {1}) :
    Ring.inverse A = ∑' n : ℕ, (1 - A) ^ n := by
  have hr : spectralRadius ℂ (1 - A) < 1 := by
    rw [spectralRadius_one_sub_eq_zero hspec.subset]; exact zero_lt_one
  have h := (PaperLib.NormedRing.isUnit_one_sub_and_inverse_eq_tsum_of_spectralRadius_lt_one hr).2.2
  rwa [sub_sub_cancel 1 A] at h

/-- If $\sigma(A) = \{1\}$ on a complex Banach space, the cyclic subspace $\mathfrak{M}_x$ equals
the bilateral closed span $\overline{\mathrm{span}}\{A^k x, A^{-k} x : k \ge 0\}$. -/
theorem cyclicSubspace_eq_bilateral_closure {A : X →L[ℂ] X} (hspec : spectrum ℂ A = {1})
    (x : X) :
    cyclicSubspace A x =
      (Submodule.span ℂ
        (Set.range (fun k : ℕ ↦ (A ^ k) x) ∪
          Set.range (fun k : ℕ ↦ (Ring.inverse A ^ k) x))).topologicalClosure := by
  have hclosed : IsClosed (cyclicSubspace A x : Set X) := isClosed_cyclicSubspace A x
  have h1sub_pow : ∀ (n : ℕ), ∀ y ∈ cyclicSubspace A x, ((1 - A) ^ n) y ∈ cyclicSubspace A x := by
    intro n; induction n with
    | zero => intro y hy; simpa using hy
    | succ n ih =>
      intro y hy
      have hm : ((1 - A) ^ (n + 1)) y = (1 - A) (((1 - A) ^ n) y) := by rw [pow_succ']; rfl
      rw [hm, sub_apply, one_apply_eq_self]
      exact (cyclicSubspace A x).sub_mem (ih y hy) (mapsTo_cyclicSubspace A x (ih y hy))
  have hr : spectralRadius ℂ (1 - A) < 1 := by
    rw [spectralRadius_one_sub_eq_zero hspec.subset]; exact zero_lt_one
  have hsum_op :=
    (PaperLib.NormedRing.isUnit_one_sub_and_inverse_eq_tsum_of_spectralRadius_lt_one hr).1.of_norm
  have hinv_maps : ∀ y ∈ cyclicSubspace A x, Ring.inverse A y ∈ cyclicSubspace A x := fun y hy ↦ by
    rw [inverse_eq_tsum_one_sub_pow hspec]
    have hhas := (_root_.ContinuousLinearMap.apply ℂ X y).hasSum hsum_op.hasSum
    exact hclosed.mem_of_tendsto hhas.tendsto_sum_nat
      (Filter.Eventually.of_forall fun M ↦ (cyclicSubspace A x).sum_mem fun n _ ↦ h1sub_pow n y hy)
  have hinv_pow : ∀ k : ℕ, (Ring.inverse A ^ k) x ∈ cyclicSubspace A x := fun k ↦ by
    induction k with
    | zero => exact self_mem_cyclicSubspace A x
    | succ k ih =>
      have hk : (Ring.inverse A ^ (k + 1)) x = Ring.inverse A ((Ring.inverse A ^ k) x) := by
        rw [pow_succ']; rfl
      exact hk ▸ hinv_maps _ ih
  apply le_antisymm
  · rw [cyclicSubspace_def]
    exact Submodule.topologicalClosure_mono (Submodule.span_mono Set.subset_union_left)
  · refine (Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)).trans
      hclosed.submodule_topologicalClosure_eq.le
    rintro _ (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact pow_apply_mem_cyclicSubspace A x k
    · exact hinv_pow k

/-- If $\sigma(A) = \{1\}$ on a complex Banach space, then for every $n \in \mathbb{N}$,
$\mathfrak{M}_x = \overline{\mathrm{span}}\{A^{n+k} x : k \ge 0\}$. -/
theorem cyclicSubspace_eq_tail_closure {A : X →L[ℂ] X} (hspec : spectrum ℂ A = {1})
    (x : X) (n : ℕ) :
    cyclicSubspace A x =
      (Submodule.span ℂ (Set.range fun k : ℕ ↦ (A ^ (n + k)) x)).topologicalClosure := by
  have hrhs : (Submodule.span ℂ (Set.range fun k : ℕ ↦ (A ^ (n + k)) x)).topologicalClosure =
      cyclicSubspace A ((A ^ n) x) := by
    rw [cyclicSubspace_def]; congr 2; ext y; simp only [Set.mem_range]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by rw [← hk, add_comm, pow_add]; rfl⟩,
      fun ⟨k, hk⟩ ↦ ⟨k, by rw [← hk, add_comm, pow_add]; rfl⟩⟩
  rw [hrhs]; apply le_antisymm
  · have hA : IsUnit A := isUnit_of_spectrum_eq_singleton_one hspec
    have hcancel : (Ring.inverse A ^ n) ((A ^ n) x) = x := by
      have hc : Commute (Ring.inverse A) A :=
        (Ring.inverse_mul_cancel A hA).trans (Ring.mul_inverse_cancel A hA).symm
      change (Ring.inverse A ^ n * A ^ n) x = x
      rw [← hc.mul_pow, Ring.inverse_mul_cancel A hA, one_pow, one_apply_eq_self]
    have hx_mem : x ∈ cyclicSubspace A ((A ^ n) x) := by
      rw [cyclicSubspace_eq_bilateral_closure hspec ((A ^ n) x)]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inr ⟨n, hcancel⟩))
    have hpow : ∀ k : ℕ, (A ^ k) x ∈ cyclicSubspace A ((A ^ n) x) := fun k ↦ by
      induction k with
      | zero => exact hx_mem
      | succ k ih =>
        have hk : (A ^ (k + 1)) x = A ((A ^ k) x) := by rw [pow_succ']; rfl
        exact hk ▸ mapsTo_cyclicSubspace A ((A ^ n) x) ih
    rw [cyclicSubspace_def]
    refine (Submodule.topologicalClosure_mono (Submodule.span_le.mpr fun _ h ↦ ?_)).trans
      (isClosed_cyclicSubspace A ((A ^ n) x)).submodule_topologicalClosure_eq.le
    obtain ⟨k, rfl⟩ := Set.mem_range.mp h; exact hpow k
  · rw [← hrhs, cyclicSubspace_def]
    refine Submodule.topologicalClosure_mono (Submodule.span_mono fun _ h ↦ ?_)
    obtain ⟨k, rfl⟩ := Set.mem_range.mp h; exact ⟨n + k, rfl⟩

end BanachCyclicIdentities

section AsymptoticBridge

/-- Bridge between `=O[atTop]` against `(k : ℝ) ^ p` and pointwise quasi-domination for all
positive indices $k \ge 1$. -/
theorem isBigO_pow_atTop_iff_forall_one_le {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (p : ℕ) :
    a =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ p) ↔
      ∃ M > 0, ∀ k : ℕ, 1 ≤ k → a k ≤ M * (k : ℝ) ^ p := by
  constructor
  · intro hO
    rw [Asymptotics.isBigO_iff] at hO; obtain ⟨c, hfilter⟩ := hO
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hfilter
    let c₀ : ℝ := max c 1
    let initMax : ℝ := ∑ k ∈ Finset.range (K + 1), a k
    let M : ℝ := c₀ + initMax + 1
    have hinit : 0 ≤ initMax := Finset.sum_nonneg fun k _ ↦ ha k
    have hc₀ : 0 < c₀ := lt_of_lt_of_le zero_lt_one (le_max_right c 1)
    have hMpos : 0 < M := by linarith
    refine ⟨M, hMpos, fun k hk ↦ ?_⟩
    have hkpow : (1 : ℝ) ≤ (k : ℝ) ^ p := one_le_pow₀ (by exact_mod_cast hk)
    by_cases hkK : K ≤ k
    · have hbound := hK k hkK
      rw [Real.norm_of_nonneg (ha k), Real.norm_of_nonneg (by positivity)] at hbound
      exact hbound.trans (mul_le_mul_of_nonneg_right (by linarith [le_max_left c 1])
        (by positivity))
    · have hle_init : a k ≤ initMax :=
        Finset.single_le_sum (fun j _ ↦ ha j) (Finset.mem_range.mpr (by omega))
      exact (by linarith : a k ≤ M * 1).trans (mul_le_mul_of_nonneg_left hkpow hMpos.le)
  · rintro ⟨M, _, hM⟩
    refine Asymptotics.isBigO_iff.mpr ⟨M, Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩⟩
    rw [Real.norm_of_nonneg (ha k), Real.norm_of_nonneg (by positivity)]; exact hM k hk

end AsymptoticBridge

end PaperLib.ContinuousLinearMap
