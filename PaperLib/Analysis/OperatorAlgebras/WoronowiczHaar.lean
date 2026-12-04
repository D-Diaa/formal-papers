module

public import PaperLib.Analysis.LocallyCompactQuantumGroups.CompactHaar.Representation
public import PaperLib.Analysis.OperatorAlgebras.FreeUnitaryOrthogonal

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Algebra.HopfAlgebra.Integral.Positive
import TauCeti.Analysis.StarAlgebra.GNS.Hopf

/-!
# Woronowicz Corepresentations, Contraction Ergodicity, and Haar Integration

This module develops finite-dimensional unitary corepresentations of Woronowicz compact matrix
quantum group C*-algebras, proves existence of faithful states on separable unital C*-algebras and
the finite-dimensional Hilbert-space contraction Mean Ergodic Theorem, and constructs Woronowicz's
unique two-sided invariant Haar state `W.haarState : StrongDual ℂ W.A` via Cesàro convolution
limits, establishing fixed-point orthogonal projection formulas, faithfulness on the dense
coordinate Hopf `*`-algebra `W.coordAlgebra`, and global Kac traciality on `W.A`.

## Main declarations

- `CStarAlgebra.IsCStarState`, `CStarAlgebra.IsFaithfulCStarState`,
  `CStarAlgebra.exists_faithful_cstarState`: C*-states on `StrongDual ℂ A` and faithful state
  existence on separable nontrivial unital C*-algebras.
- `CStarAlgebra.tendsto_cesaro_contraction_starProjection`: finite-dimensional contraction Mean
  Ergodic Theorem converging to `Submodule.starProjection (ker (T - id))`.
- `CStarAlgebra.WoronowiczAlgebra.IsCorepresentation`,
  `CStarAlgebra.WoronowiczAlgebra.conjCorep`, `CStarAlgebra.WoronowiczAlgebra.sumCorep`,
  `CStarAlgebra.WoronowiczAlgebra.tensorCorep`, `CStarAlgebra.WoronowiczAlgebra.coloredProd`,
  `CStarAlgebra.WoronowiczAlgebra.coloredTensorCorep`,
  `CStarAlgebra.WoronowiczAlgebra.span_coloredProd_eq_coordAlgebra`: Woronowicz corepresentations,
  operations, colored Peter–Weyl tensor powers `u^{⊗ c}`, and coordinate spanning.
- `CStarAlgebra.WoronowiczAlgebra.conv`, `CStarAlgebra.WoronowiczAlgebra.convPow`,
  `CStarAlgebra.WoronowiczAlgebra.cesaroConv`, `CStarAlgebra.WoronowiczAlgebra.haarState`,
  `CStarAlgebra.WoronowiczAlgebra.tendsto_cesaroConv_haarState`,
  `CStarAlgebra.WoronowiczAlgebra.sliceRight_haarState_comul`,
  `CStarAlgebra.WoronowiczAlgebra.sliceLeft_haarState_comul`,
  `CStarAlgebra.WoronowiczAlgebra.haarState_unique_of_sliceRight`,
  `CStarAlgebra.WoronowiczAlgebra.haarState_unique_of_sliceLeft`,
  `CStarAlgebra.WoronowiczAlgebra.haarState_corep_eq_inner_starProjection`,
  `CStarAlgebra.WoronowiczAlgebra.coordHaarState`,
  `CStarAlgebra.WoronowiczAlgebra.isHaarState_coordHaarState`,
  `CStarAlgebra.WoronowiczAlgebra.haarState_star_mul_self_eq_zero_iff`,
  `CStarAlgebra.WoronowiczAlgebra.haarState_mul_comm`: Woronowicz Haar integration theorem,
  uniqueness, fixed-space projection identity, strict positivity on `W.coordAlgebra`, and global
  traciality.
-/

@[expose] public section

open Filter Function Set TopologicalSpace Topology
open scoped CStarAlgebra ComplexOrder InnerProductSpace Matrix Pointwise TensorProduct

namespace CStarAlgebra

universe u

/-! ### 1. Faithful C*-states and the finite-dimensional contraction Mean Ergodic Theorem -/

section FaithfulStatesAndErgodic

/-- A continuous linear functional `φ : StrongDual ℂ A` on a unital C*-algebra is a **C*-state** if
`‖φ‖ = 1` and `φ 1 = 1`. -/
def IsCStarState {A : Type*} [CStarAlgebra A] (φ : StrongDual ℂ A) : Prop :=
  ‖φ‖ = 1 ∧ φ 1 = 1

/-- A C*-state `φ : StrongDual ℂ A` is **faithful** if `φ (star a * a) = 0 → a = 0` for all
`a : A`. -/
def IsFaithfulCStarState {A : Type*} [CStarAlgebra A] (φ : StrongDual ℂ A) : Prop :=
  IsCStarState φ ∧ ∀ a : A, φ (star a * a) = 0 → a = 0

theorem mem_stateSpace_toWeakDual_iff {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {φ : StrongDual ℂ A} :
    StrongDual.toWeakDual φ ∈ TauCeti.stateSpace A ↔ IsCStarState φ :=
  TauCeti.mem_stateSpace_iff_norm_eq_one_and_map_one

theorem IsCStarState.norm_apply_le {A : Type*} [CStarAlgebra A] {φ : StrongDual ℂ A}
    (hφ : IsCStarState φ) (a : A) : ‖φ a‖ ≤ ‖a‖ := by
  simpa [hφ.1] using φ.le_opNorm a

theorem IsCStarState.star_mul_self_nonneg {A : Type*} [CStarAlgebra A] {φ : StrongDual ℂ A}
    (hφ : IsCStarState φ) (a : A) : 0 ≤ φ (star a * a) := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have hmem : StrongDual.toWeakDual φ ∈ TauCeti.stateSpace A :=
    TauCeti.mem_stateSpace_iff_norm_eq_one_and_map_one.mpr hφ
  exact TauCeti.map_nonneg_of_mem_stateSpace hmem (_root_.star_mul_self_nonneg a)

theorem IsCStarState.map_star {A : Type*} [CStarAlgebra A] {φ : StrongDual ℂ A}
    (hφ : IsCStarState φ) (a : A) : φ (star a) = star (φ a) :=
  ((TauCeti.StarPositiveFunctional.mk φ.toLinearMap hφ.star_mul_self_nonneg).map_star a)

private lemma cstar_parallelogram {A : Type*} [Ring A] [StarRing A] (u v : A) :
    star (u + v) * (u + v) + star (u - v) * (u - v) =
      (star u * u + star v * v) + (star u * u + star v * v) := by
  simp only [star_add, star_sub, add_mul, mul_add, sub_mul, mul_sub]
  abel

/-- Every separable nontrivial unital complex C*-algebra admits a faithful C*-state. -/
theorem exists_faithful_cstarState (A : Type*) [CStarAlgebra A] [Nontrivial A]
    [SeparableSpace A] : ∃ φ : StrongDual ℂ A, IsFaithfulCStarState φ := by
  classical
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  obtain ⟨ω₀, hω₀⟩ := TauCeti.stateSpace_nonempty_of_nonUnital (A := A)
  let φ₀ : StrongDual ℂ A := WeakDual.toStrongDual ω₀
  have hφ₀ : IsCStarState φ₀ :=
    ⟨TauCeti.norm_toStrongDual_of_mem_stateSpace hω₀, TauCeti.map_one_of_mem_stateSpace hω₀⟩
  let d : ℕ → A := TopologicalSpace.denseSeq A
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq A
  let φs : ℕ → StrongDual ℂ A := fun m ↦
    if hm : d m = 0 then φ₀
    else WeakDual.toStrongDual (TauCeti.exists_mem_stateSpace_star_mul_self hm).choose
  have hφs_state (m : ℕ) : IsCStarState (φs m) := by
    dsimp only [φs]
    split_ifs with hm
    · exact hφ₀
    · have hmem := (TauCeti.exists_mem_stateSpace_star_mul_self hm).choose_spec.1
      exact ⟨TauCeti.norm_toStrongDual_of_mem_stateSpace hmem,
        TauCeti.map_one_of_mem_stateSpace hmem⟩
  have hφs_attain {m : ℕ} (hm : d m ≠ 0) :
      φs m (star (d m) * d m) = (‖d m‖ ^ 2 : ℂ) := by
    dsimp only [φs]
    simp only [hm, ↓reduceDIte]
    exact (TauCeti.exists_mem_stateSpace_star_mul_self hm).choose_spec.2
  let w : ℕ → ℝ := fun m ↦ (1 / 2 : ℝ) ^ (m + 1)
  have hw_pos (m : ℕ) : 0 < w m := by positivity
  have hw_hasSum : HasSum w 1 := by
    have hgeom := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 2 : ℝ)
    have hval : (1 / 2 : ℝ) * (1 - 1 / 2)⁻¹ = 1 := by norm_num
    rw [hval] at hgeom
    exact hgeom.congr_fun fun m ↦ by simp [w, pow_succ']
  have hw_sum : Summable w := hw_hasSum.summable
  have hterm_norm (m : ℕ) : ‖(w m : ℂ) • φs m‖ = w m := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw_pos m).le, (hφs_state m).1, mul_one]
  have hsum_φ : Summable (fun m : ℕ ↦ (w m : ℂ) • φs m) :=
    .of_norm (by simpa only [hterm_norm] using hw_sum)
  let φ : StrongDual ℂ A := ∑' m : ℕ, (w m : ℂ) • φs m
  have hφ_eval (a : A) : HasSum (fun m : ℕ ↦ (w m : ℂ) * φs m a) (φ a) := by
    let evA : StrongDual ℂ A →+ ℂ :=
      { toFun := fun ψ ↦ ψ a, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    have hev_cont : Continuous evA :=
      ContinuousLinearMap.continuous (ContinuousLinearMap.apply ℂ ℂ a)
    exact (hsum_φ.hasSum.map evA hev_cont).congr_fun fun m ↦ by simp [evA]
  have hφ1 : φ 1 = 1 := by
    have h1 : HasSum (fun m : ℕ ↦ (w m : ℂ)) 1 := by
      simpa using Complex.ofRealCLM.hasSum hw_hasSum
    have h2 : (fun m : ℕ ↦ (w m : ℂ) * φs m 1) = fun m : ℕ ↦ (w m : ℂ) := by
      ext m; rw [(hφs_state m).2, mul_one]
    exact (hφ_eval 1).unique (h2 ▸ h1)
  have hφ_norm : ‖φ‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine φ.opNorm_le_bound zero_le_one fun a ↦ ?_
      rw [one_mul, ← (hφ_eval a).tsum_eq]
      have hterm_le (m : ℕ) : ‖(w m : ℂ) * φs m a‖ ≤ w m * ‖a‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_pos m).le]
        exact mul_le_mul_of_nonneg_left ((hφs_state m).norm_apply_le a) (hw_pos m).le
      have hsum_rhs : HasSum (fun m : ℕ ↦ w m * ‖a‖) (1 * ‖a‖) := hw_hasSum.mul_right ‖a‖
      refine (norm_tsum_le_tsum_norm (hφ_eval a).summable.norm).trans ?_
      exact (Summable.tsum_le_tsum hterm_le (hφ_eval a).summable.norm hsum_rhs.summable).trans_eq
        (hsum_rhs.tsum_eq.trans (one_mul ‖a‖))
    · have h1le := φ.le_opNorm 1
      rw [hφ1, norm_one, norm_one, mul_one] at h1le
      exact h1le
  refine ⟨φ, ⟨hφ_norm, hφ1⟩, fun a ha0 ↦ ?_⟩
  by_contra ha_ne
  have hanorm : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
  obtain ⟨m, hm_dist⟩ := Metric.denseRange_iff.mp hd a (‖a‖ / 4) (by positivity)
  rw [dist_eq_norm, norm_sub_rev] at hm_dist
  have hdm_norm : 3 * ‖a‖ / 4 < ‖d m‖ := by
    have htri := norm_sub_norm_le a (d m)
    rw [norm_sub_rev] at htri
    linarith
  have hdm_ne : d m ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hpar := congrArg (fun x ↦ (φs m x).re) (cstar_parallelogram a (d m - a))
  have hadd : a + (d m - a) = d m := add_sub_cancel a (d m)
  rw [hadd] at hpar
  simp only [map_add, Complex.add_re] at hpar
  have hdm_re : (φs m (star (d m) * d m)).re = ‖d m‖ ^ 2 := by
    rw [hφs_attain hdm_ne, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hdiff_nn : 0 ≤ (φs m (star (a - (d m - a)) * (a - (d m - a)))).re :=
    (Complex.nonneg_iff.mp ((hφs_state m).star_mul_self_nonneg _)).1
  have herr_le : (φs m (star (d m - a) * (d m - a))).re ≤ ‖d m - a‖ ^ 2 := by
    refine (Complex.re_le_norm _).trans ?_
    have h1 := (hφs_state m).norm_apply_le (star (d m - a) * (d m - a))
    rwa [CStarRing.norm_star_mul_self, ← sq] at h1
  have hpos_m : 0 < (φs m (star a * a)).re := by
    have hsq1 : (3 * ‖a‖ / 4) ^ 2 < ‖d m‖ ^ 2 := sq_lt_sq' (by linarith) hdm_norm
    have hsq2 : ‖d m - a‖ ^ 2 < (‖a‖ / 4) ^ 2 :=
      sq_lt_sq' (by linarith [norm_nonneg (d m - a)]) hm_dist
    nlinarith
  have hre_hasSum : HasSum (fun k : ℕ ↦ w k * (φs k (star a * a)).re) 0 := by
    have hc := Complex.reCLM.hasSum (hφ_eval (star a * a))
    rw [ha0] at hc
    simpa [Complex.reCLM_apply, Complex.re_ofReal_mul] using hc
  have hterm_nn (k : ℕ) : 0 ≤ w k * (φs k (star a * a)).re :=
    mul_nonneg (hw_pos k).le (Complex.nonneg_iff.mp ((hφs_state k).star_mul_self_nonneg a)).1
  have hle0 : w m * (φs m (star a * a)).re ≤ 0 :=
    hre_hasSum.tsum_eq ▸ Summable.le_tsum hre_hasSum.summable m (fun k _ ↦ hterm_nn k)
  linarith [mul_pos (hw_pos m) hpos_m]

/-- **Finite-Dimensional Contraction Mean Ergodic Theorem**: for any contractive operator
`T : H →L[ℂ] H` (`∀ ξ, ‖T ξ‖ ≤ ‖ξ‖`) on a finite-dimensional complex Hilbert space `H`, the Cesàro
averages `(n : ℝ)⁻¹ • ∑ r ∈ Finset.range n, T ^ (r + 1)` converge strongly to the orthogonal
projection `Submodule.starProjection (LinearMap.ker (T.toLinearMap - LinearMap.id))`. -/
theorem tendsto_cesaro_contraction_starProjection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (T : H →L[ℂ] H)
    (hT : ∀ ξ : H, ‖T ξ‖ ≤ ‖ξ‖) (ξ : H) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹ : ℂ) • ∑ r ∈ Finset.range n, (T ^ (r + 1)) ξ)
      atTop (𝓝 ((LinearMap.ker (T.toLinearMap - LinearMap.id)).starProjection ξ)) := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  let K : Submodule ℂ H := LinearMap.ker (T.toLinearMap - LinearMap.id)
  have hT_opNorm : ‖T‖ ≤ 1 := T.opNorm_le_bound zero_le_one fun x ↦ by simpa using hT x
  have hTadj_norm : ∀ x : H, ‖T.adjoint x‖ ≤ ‖x‖ := fun x ↦ by
    have h1 := T.adjoint.le_opNorm x
    rw [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint T] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_right hT_opNorm (norm_nonneg x)).trans_eq (one_mul _))
  have hker_eq : LinearMap.ker (T.adjoint.toLinearMap - LinearMap.id) = K := by
    ext x
    simp only [K, LinearMap.mem_ker, LinearMap.sub_apply, ContinuousLinearMap.coe_coe,
      LinearMap.id_apply, sub_eq_zero]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have hsq : ‖T x - x‖ ^ 2 ≤ 0 := by
        rw [norm_sub_sq (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right, hx,
          inner_self_eq_norm_sq]
        have hle : ‖T x‖ ^ 2 ≤ ‖x‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg (T x), norm_nonneg x])
          (hT x)
        linarith
      exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (T x - x)]))
    · have hsq : ‖T.adjoint x - x‖ ^ 2 ≤ 0 := by
        rw [norm_sub_sq (𝕜 := ℂ), ContinuousLinearMap.adjoint_inner_left, hx,
          inner_self_eq_norm_sq]
        have hle : ‖T.adjoint x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (T.adjoint x), norm_nonneg x]) (hTadj_norm x)
        linarith
      exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (T.adjoint x - x)]))
  have hrange_eq : LinearMap.range (T.toLinearMap - LinearMap.id) = Kᗮ := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨y, rfl⟩ z hz
      have hz' : T.adjoint z = z := by
        have hmem : z ∈ LinearMap.ker (T.adjoint.toLinearMap - LinearMap.id) := hker_eq.symm ▸ hz
        exact sub_eq_zero.mp hmem
      change ⟪z, T y - y⟫_ℂ = 0
      rw [inner_sub_right, ← ContinuousLinearMap.adjoint_inner_left, hz', sub_self]
    · have hrn := LinearMap.finrank_range_add_finrank_ker (T.toLinearMap - LinearMap.id)
      have horth := Submodule.finrank_add_eq_of_isCompl K.isCompl_orthogonal
      change Module.finrank ℂ _ =
        Module.finrank ℂ (LinearMap.ker (T.toLinearMap - LinearMap.id))ᗮ
      dsimp only [K] at horth
      omega
  let p : H := K.starProjection ξ
  have hp_mem : p ∈ K := K.starProjection_apply_mem ξ
  have hp_fix : T p = p := sub_eq_zero.mp hp_mem
  have hp_pow (m : ℕ) : (T ^ m) p = p := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ']
      change T ((T ^ m) p) = p
      rw [ih, hp_fix]
  have hpow_le (m : ℕ) (x : H) : ‖(T ^ m) x‖ ≤ ‖x‖ := by
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      rw [pow_succ']
      change ‖T ((T ^ m) x)‖ ≤ ‖x‖
      exact (hT _).trans ih
  have hsub_mem : ξ - p ∈ LinearMap.range (T.toLinearMap - LinearMap.id) := by
    rw [hrange_eq]
    exact K.sub_starProjection_mem_orthogonal ξ
  obtain ⟨ζ, hζ⟩ := hsub_mem
  have hξ_decomp : ξ = p + (T ζ - ζ) := by
    change T ζ - ζ = ξ - p at hζ
    rw [hζ, add_sub_cancel]
  change Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹ : ℂ) • ∑ r ∈ Finset.range n, (T ^ (r + 1)) ξ) atTop (𝓝 p)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 * ‖ζ‖) / ε)
  refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hsum_p : ∑ r ∈ Finset.range n, (T ^ (r + 1)) p = (n : ℂ) • p := by
    simp_rw [hp_pow, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
  have hsum_diff : ∑ r ∈ Finset.range n, (T ^ (r + 1)) (T ζ - ζ) = (T ^ (n + 1)) ζ - T ζ := by
    have hterm (r : ℕ) : (T ^ (r + 1)) (T ζ - ζ) = (T ^ (r + 2)) ζ - (T ^ (r + 1)) ζ := by
      rw [map_sub]
      congr 1
    simp_rw [hterm]
    exact Finset.sum_range_sub (fun r ↦ (T ^ (r + 1)) ζ) n
  have hcalc : ((n : ℝ)⁻¹ : ℂ) • (∑ r ∈ Finset.range n, (T ^ (r + 1)) ξ) - p =
      ((n : ℝ)⁻¹ : ℂ) • ((T ^ (n + 1)) ζ - T ζ) := by
    conv_lhs => rw [hξ_decomp]
    simp only [map_add, Finset.sum_add_distrib, smul_add, hsum_p, hsum_diff, smul_smul]
    have hinv : ((n : ℝ)⁻¹ : ℂ) * (n : ℂ) = 1 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hn_pos.ne', Complex.ofReal_one]
    rw [hinv, one_smul, add_sub_cancel_left]
  rw [dist_eq_norm, hcalc, norm_smul, norm_inv, Complex.norm_real, Real.norm_natCast]
  have hbound : ‖(T ^ (n + 1)) ζ - T ζ‖ ≤ 2 * ‖ζ‖ :=
    (norm_sub_le _ _).trans (by linarith [hpow_le (n + 1) ζ, hT ζ])
  have hlt : 2 * ‖ζ‖ < ε * n := by
    have hdiv := (div_lt_iff₀ hε).mp
      (hN₀.trans_le (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn)))
    linarith
  calc (n : ℝ)⁻¹ * ‖(T ^ (n + 1)) ζ - T ζ‖
      ≤ (n : ℝ)⁻¹ * (2 * ‖ζ‖) := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ < (n : ℝ)⁻¹ * (ε * n) := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hn_pos)
    _ = ε := by field_simp [hn_pos.ne']

end FaithfulStatesAndErgodic

/-! ### 2. Woronowicz corepresentations, colored tensor powers, and coordinate spanning -/

namespace WoronowiczAlgebra

section Corepresentations

variable {N : ℕ} (W : WoronowiczAlgebra.{u} N)

/-- Every Woronowicz C*-algebra `W.A` is nontrivial (`W.counit 1 = 1 ≠ 0`). -/
instance instNontrivialA : Nontrivial W.A :=
  ⟨1, 0, fun h10 ↦ (one_ne_zero (α := ℂ)) (by simpa [h10] using (map_one W.counit).symm)⟩

/-- A finite-dimensional **corepresentation** of a Woronowicz algebra `W` indexed by `ι` is a
unitary matrix `v ∈ M_ι(W.A)` satisfying the matrix comultiplication, counit, and antipode laws. -/
def IsCorepresentation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Matrix ι ι W.A) : Prop :=
  v ∈ unitary (Matrix ι ι W.A) ∧
    (∀ i j : ι, W.comul (v i j) = ∑ k : ι, SpatialTensorProduct.tmul W.A W.A (v i k) (v k j)) ∧
    (∀ i j : ι, W.counit (v i j) = if i = j then 1 else 0) ∧
    (∀ i j : ι, W.antipode (v i j) = MulOpposite.op (star (v j i)))

/-- Every corepresentation of `W` is automatically biunitary (`v` and `v.map star` are unitary). -/
theorem isBiunitaryMatrix_of_isCorepresentation {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : Matrix ι ι W.A} (hv : W.IsCorepresentation v) :
    v ∈ unitary (Matrix ι ι W.A) ∧ v.map star ∈ unitary (Matrix ι ι W.A) := by
  have hu := Unitary.mem_iff.mp hv.1
  have hS_v (a b : ι) : W.antipodeLin (v a b) = star (v b a) := by
    change MulOpposite.unop (W.antipode (v a b)) = star (v b a)
    rw [hv.2.2.2 a b, MulOpposite.unop_op]
  have hS_star (a b : ι) : W.antipodeLin (star (v a b)) = v b a := by
    rw [W.antipodeLin_star, hS_v, star_star]
  refine ⟨hv.1, Unitary.mem_iff.mpr ⟨?_, ?_⟩⟩
  · ext i j
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.map_apply, star_star, Matrix.one_apply]
    have hrow := congrArg W.antipodeLin (congrFun (congrFun hu.2 j) i)
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply, map_sum, W.antipodeLin_mul, hS_v, hS_star] at hrow
    by_cases hij : i = j
    · subst hij; simpa using hrow
    · simpa [hij, Ne.symm hij] using hrow
  · ext i j
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.map_apply, star_star, Matrix.one_apply]
    have hcol := congrArg W.antipodeLin (congrFun (congrFun hu.1 j) i)
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply, map_sum, W.antipodeLin_mul, hS_v, hS_star] at hcol
    by_cases hij : i = j
    · subst hij; simpa using hcol
    · simpa [hij, Ne.symm hij] using hcol

/-- The fundamental matrix `W.u` is a corepresentation of `W`. -/
theorem isCorepresentation_u : W.IsCorepresentation W.u :=
  ⟨W.unitary_u, W.comul_u, W.counit_u, W.antipode_u⟩

/-- Trivial `1 × 1` corepresentation `1` indexed by `Unit`. -/
def trivialCorep : Matrix Unit Unit W.A := fun _ _ ↦ 1

theorem isCorepresentation_trivialCorep : W.IsCorepresentation W.trivialCorep := by
  refine ⟨Unitary.mem_iff.mpr ⟨by ext ⟨⟩ ⟨⟩; simp [trivialCorep, Matrix.mul_apply],
    by ext ⟨⟩ ⟨⟩; simp [trivialCorep, Matrix.mul_apply]⟩, fun ⟨⟩ ⟨⟩ ↦ by simp [trivialCorep],
    fun ⟨⟩ ⟨⟩ ↦ by simp [trivialCorep], fun ⟨⟩ ⟨⟩ ↦ by simp [trivialCorep]⟩

/-- Conjugate corepresentation `v̄ = v.map star`. -/
def conjCorep {ι : Type*} (v : Matrix ι ι W.A) : Matrix ι ι W.A :=
  v.map star

theorem isCorepresentation_conjCorep {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : Matrix ι ι W.A} (hv : W.IsCorepresentation v) :
    W.IsCorepresentation (W.conjCorep v) := by
  refine ⟨(W.isBiunitaryMatrix_of_isCorepresentation hv).2, fun i j ↦ ?_, fun i j ↦ ?_,
    fun i j ↦ ?_⟩
  · simp [conjCorep, map_star, hv.2.1 i j, star_sum]
  · simp [conjCorep, map_star, hv.2.2.1 i j, apply_ite star]
  · simp [conjCorep, map_star, hv.2.2.2 i j]

/-- Direct-sum block corepresentation `v ⊕ w = Matrix.fromBlocks v 0 0 w`. -/
def sumCorep {ι κ : Type*} (v : Matrix ι ι W.A) (w : Matrix κ κ W.A) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) W.A :=
  Matrix.fromBlocks v 0 0 w

theorem sumCorep_def {ι κ : Type*} (v : Matrix ι ι W.A) (w : Matrix κ κ W.A) :
    W.sumCorep v w = Matrix.fromBlocks v 0 0 w :=
  rfl

theorem isCorepresentation_sumCorep {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {v : Matrix ι ι W.A} {w : Matrix κ κ W.A}
    (hv : W.IsCorepresentation v) (hw : W.IsCorepresentation w) :
    W.IsCorepresentation (W.sumCorep v w) := by
  have hvu := Unitary.mem_iff.mp hv.1
  have hwu := Unitary.mem_iff.mp hw.1
  refine ⟨Unitary.mem_iff.mpr ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · change (Matrix.fromBlocks v 0 0 w)ᴴ * Matrix.fromBlocks v 0 0 w = 1
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    have hv1 : vᴴ * v = 1 := hvu.1
    have hw1 : wᴴ * w = 1 := hwu.1
    simp [hv1, hw1]
  · change Matrix.fromBlocks v 0 0 w * (Matrix.fromBlocks v 0 0 w)ᴴ = 1
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    have hv2 : v * vᴴ = 1 := hvu.2
    have hw2 : w * wᴴ = 1 := hwu.2
    simp [hv2, hw2]
  · rintro (i | i) (j | j)
    · simpa [sumCorep, Fintype.sum_sum_type] using hv.2.1 i j
    · simp [sumCorep, Fintype.sum_sum_type]
    · simp [sumCorep, Fintype.sum_sum_type]
    · simpa [sumCorep, Fintype.sum_sum_type] using hw.2.1 i j
  · rintro (i | i) (j | j)
    · simpa [sumCorep] using hv.2.2.1 i j
    · simp [sumCorep]
    · simp [sumCorep]
    · simpa [sumCorep] using hw.2.2.1 i j
  · rintro (i | i) (j | j)
    · simpa [sumCorep] using hv.2.2.2 i j
    · simp [sumCorep]
    · simp [sumCorep]
    · simpa [sumCorep] using hw.2.2.2 i j

/-- Tensor-product corepresentation `(v ⊗ w)_{(i,p),(j,q)} = v_{ij} * w_{pq}`. -/
def tensorCorep {ι κ : Type*} (v : Matrix ι ι W.A) (w : Matrix κ κ W.A) :
    Matrix (ι × κ) (ι × κ) W.A :=
  Matrix.of fun p q ↦ v p.1 q.1 * w p.2 q.2

theorem isCorepresentation_tensorCorep {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {v : Matrix ι ι W.A} {w : Matrix κ κ W.A}
    (hv : W.IsCorepresentation v) (hw : W.IsCorepresentation w) :
    W.IsCorepresentation (W.tensorCorep v w) := by
  have hvu := Unitary.mem_iff.mp hv.1
  have hwu := Unitary.mem_iff.mp hw.1
  have hv1 (j k : ι) : ∑ i : ι, star (v i j) * v i k = if j = k then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hvu.1 j) k
  have hv2 (i j : ι) : ∑ k : ι, v i k * star (v j k) = if i = j then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hvu.2 i) j
  have hw1 (q r : κ) : ∑ p : κ, star (w p q) * w p r = if q = r then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hwu.1 q) r
  have hw2 (p q : κ) : ∑ r : κ, w p r * star (w q r) = if p = q then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hwu.2 p) q
  refine ⟨Unitary.mem_iff.mpr ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · ext ⟨j, q⟩ ⟨k, r⟩
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      tensorCorep, Matrix.of_apply, star_mul, Matrix.one_apply, Prod.mk.injEq]
    rw [Fintype.sum_prod_type_right]
    have hinner (p : κ) : ∑ i : ι, (star (w p q) * star (v i j)) * (v i k * w p r) =
        if j = k then star (w p q) * w p r else 0 := by
      calc ∑ i : ι, (star (w p q) * star (v i j)) * (v i k * w p r)
          = star (w p q) * (∑ i : ι, star (v i j) * v i k) * w p r := by
              rw [Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ ↦ by simp only [mul_assoc]
        _ = if j = k then star (w p q) * w p r else 0 := by
              rw [hv1 j k]; split_ifs <;> simp
    simp_rw [hinner]
    by_cases hjk : j = k
    · subst hjk; simp [hw1 q r]
    · simp [hjk]
  · ext ⟨i, p⟩ ⟨j, q⟩
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      tensorCorep, Matrix.of_apply, star_mul, Matrix.one_apply, Prod.mk.injEq]
    rw [Fintype.sum_prod_type]
    have hinner (k : ι) : ∑ r : κ, (v i k * w p r) * (star (w q r) * star (v j k)) =
        if p = q then v i k * star (v j k) else 0 := by
      calc ∑ r : κ, (v i k * w p r) * (star (w q r) * star (v j k))
          = v i k * (∑ r : κ, w p r * star (w q r)) * star (v j k) := by
              rw [Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun r _ ↦ by simp only [mul_assoc]
        _ = if p = q then v i k * star (v j k) else 0 := by
              rw [hw2 p q]; split_ifs <;> simp
    simp_rw [hinner]
    by_cases hpq : p = q
    · subst hpq; simp [hv2 i j]
    · simp [hpq]
  · rintro ⟨i, p⟩ ⟨j, q⟩
    simp only [tensorCorep, Matrix.of_apply, map_mul, hv.2.1 i j, hw.2.1 p q, Finset.sum_mul]
    simp_rw [Finset.mul_sum, SpatialTensorProduct.tmul_mul_tmul]
    exact (Fintype.sum_prod_type fun r : ι × κ ↦
      SpatialTensorProduct.tmul W.A W.A (v i r.1 * w p r.2) (v r.1 j * w r.2 q)).symm
  · rintro ⟨i, p⟩ ⟨j, q⟩
    simp only [tensorCorep, Matrix.of_apply, map_mul, hv.2.2.1 i j, hw.2.2.1 p q, Prod.mk.injEq]
    split_ifs <;> simp_all
  · rintro ⟨i, p⟩ ⟨j, q⟩
    simp only [tensorCorep, Matrix.of_apply, map_mul, hv.2.2.2 i j, hw.2.2.2 p q,
      ← MulOpposite.op_mul, star_mul]

/-- Reindexing a corepresentation along a bijection `e : ι ≃ κ` preserves `IsCorepresentation`. -/
theorem isCorepresentation_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {v : Matrix ι ι W.A} (hv : W.IsCorepresentation v) :
    W.IsCorepresentation (Matrix.reindex e e v) := by
  have hvu := Unitary.mem_iff.mp hv.1
  refine ⟨Unitary.mem_iff.mpr ⟨?_, ?_⟩, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · ext i j
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
    rw [e.symm.sum_comp (fun k : ι ↦ star (v k (e.symm i)) * v k (e.symm j))]
    simpa [Matrix.mul_apply, Matrix.one_apply, e.symm.injective.eq_iff] using
      congrFun (congrFun hvu.1 (e.symm i)) (e.symm j)
  · ext i j
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
    rw [e.symm.sum_comp (fun k : ι ↦ v (e.symm i) k * star (v (e.symm j) k))]
    simpa [Matrix.mul_apply, Matrix.one_apply, e.symm.injective.eq_iff] using
      congrFun (congrFun hvu.2 (e.symm i)) (e.symm j)
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hv.2.1]
    exact (e.symm.sum_comp (fun k : ι ↦
      SpatialTensorProduct.tmul W.A W.A (v (e.symm i) k) (v k (e.symm j)))).symm
  · simp [Matrix.reindex_apply, hv.2.2.1, e.symm.injective.eq_iff]
  · simp [Matrix.reindex_apply, hv.2.2.2]

/-- Single colored coordinate generator `u_{ij}^b` (`u_{ij}` for `false`, `u_{ij}^*` for `true`). -/
def coloredCoord (b : Bool) (i j : Fin N) : W.A :=
  if b then star (W.u i j) else W.u i j

theorem coloredCoord_def (b : Bool) (i j : Fin N) :
    W.coloredCoord b i j = if b then star (W.u i j) else W.u i j :=
  rfl

/-- Ordered colored coordinate monomial `u_{i_0 j_0}^{c_0} ⋯ u_{i_{k-1} j_{k-1}}^{c_{k-1}}`. -/
def coloredProd {k : ℕ} (c : Fin k → Bool) (i j : Fin k → Fin N) : W.A :=
  (List.ofFn fun r : Fin k ↦ W.coloredCoord (c r) (i r) (j r)).prod

@[simp, grind =]
theorem coloredProd_zero (c : Fin 0 → Bool) (i j : Fin 0 → Fin N) :
    W.coloredProd c i j = 1 := rfl

theorem coloredProd_succ {k : ℕ} (c : Fin (k + 1) → Bool) (i j : Fin (k + 1) → Fin N) :
    W.coloredProd c i j =
      W.coloredCoord (c 0) (i 0) (j 0) *
        W.coloredProd (c ∘ Fin.succ) (i ∘ Fin.succ) (j ∘ Fin.succ) := by
  simp [coloredProd, List.ofFn_succ]

private lemma coloredProd_cast {k k' : ℕ} (h : k = k') (c : Fin k' → Bool)
    (i j : Fin k' → Fin N) :
    W.coloredProd (c ∘ Fin.cast h) (i ∘ Fin.cast h) (j ∘ Fin.cast h) =
      W.coloredProd c i j := by
  subst h; rfl

theorem coloredProd_append {k₁ k₂ : ℕ} (c₁ : Fin k₁ → Bool) (c₂ : Fin k₂ → Bool)
    (i₁ j₁ : Fin k₁ → Fin N) (i₂ j₂ : Fin k₂ → Fin N) :
    W.coloredProd c₁ i₁ j₁ * W.coloredProd c₂ i₂ j₂ =
      W.coloredProd (Fin.append c₁ c₂) (Fin.append i₁ i₂) (Fin.append j₁ j₂) := by
  induction k₁ with
  | zero =>
    rw [coloredProd_zero, one_mul,
      ← W.coloredProd_cast (Nat.zero_add k₂).symm (Fin.append c₁ c₂)
        (Fin.append i₁ i₂) (Fin.append j₁ j₂)]
    have happ {α : Type} (f₁ : Fin 0 → α) (f₂ : Fin k₂ → α) :
        Fin.append f₁ f₂ ∘ Fin.cast (Nat.zero_add k₂).symm = f₂ := by
      ext r
      have heq : Fin.cast (Nat.zero_add k₂).symm r = Fin.natAdd 0 r :=
        Fin.ext (Nat.zero_add r.val).symm
      change Fin.append f₁ f₂ (Fin.cast (Nat.zero_add k₂).symm r) = f₂ r
      rw [heq, Fin.append_right]
    rw [happ c₁ c₂, happ i₁ i₂, happ j₁ j₂]
  | succ k₁ ih =>
    rw [coloredProd_succ, mul_assoc, ih]
    let h := (Nat.succ_add k₁ k₂).symm
    rw [← W.coloredProd_cast h (Fin.append c₁ c₂) (Fin.append i₁ i₂) (Fin.append j₁ j₂),
      coloredProd_succ]
    have h0 {α : Type} (f₁ : Fin (k₁ + 1) → α) (f₂ : Fin k₂ → α) :
        (Fin.append f₁ f₂ ∘ Fin.cast h) 0 = f₁ 0 := by
      change Fin.append f₁ f₂ (Fin.cast h 0) = f₁ 0
      have heq : Fin.cast h 0 = Fin.castAdd k₂ (0 : Fin (k₁ + 1)) := Fin.ext rfl
      rw [heq, Fin.append_left]
    have hs {α : Type} (f₁ : Fin (k₁ + 1) → α) (f₂ : Fin k₂ → α) :
        (Fin.append f₁ f₂ ∘ Fin.cast h) ∘ Fin.succ = Fin.append (f₁ ∘ Fin.succ) f₂ := by
      ext r
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) r
      · change Fin.append f₁ f₂ (Fin.cast h (Fin.castAdd k₂ a).succ) = _
        have heq : Fin.cast h (Fin.castAdd k₂ a).succ = Fin.castAdd k₂ a.succ := Fin.ext rfl
        rw [heq, Fin.append_left, Fin.append_left]; rfl
      · change Fin.append f₁ f₂ (Fin.cast h (Fin.natAdd k₁ b).succ) = _
        have heq : Fin.cast h (Fin.natAdd k₁ b).succ = Fin.natAdd (k₁ + 1) b :=
          Fin.ext (Nat.succ_add k₁ b.val).symm
        rw [heq, Fin.append_right, Fin.append_right]
    rw [h0 c₁ c₂, h0 i₁ i₂, h0 j₁ j₂, hs c₁ c₂, hs i₁ i₂, hs j₁ j₂]

theorem coloredProd_mem_coordAlgebra {k : ℕ} (c : Fin k → Bool) (i j : Fin k → Fin N) :
    W.coloredProd c i j ∈ W.coordAlgebra := by
  induction k with
  | zero => exact W.coordAlgebra.one_mem
  | succ k ih =>
    rw [coloredProd_succ]
    refine W.coordAlgebra.mul_mem ?_ (ih _ _ _)
    dsimp [coloredCoord]
    split_ifs
    · exact W.coordAlgebra.star_mem' (W.u_mem_coordAlgebra _ _)
    · exact W.u_mem_coordAlgebra _ _

/-- Colored Peter–Weyl tensor-power corepresentation `u^{⊗ c}` indexed by `Fin k → Fin N`. -/
def coloredTensorCorep {k : ℕ} (c : Fin k → Bool) :
    Matrix (Fin k → Fin N) (Fin k → Fin N) W.A :=
  Matrix.of fun i j ↦ W.coloredProd c i j

theorem coloredTensorCorep_apply {k : ℕ} (c : Fin k → Bool) (i j : Fin k → Fin N) :
    W.coloredTensorCorep c i j = W.coloredProd c i j :=
  rfl

theorem isCorepresentation_coloredTensorCorep {k : ℕ} (c : Fin k → Bool) :
    W.IsCorepresentation (W.coloredTensorCorep c) := by
  induction k with
  | zero =>
    let e0 : Unit ≃ (Fin 0 → Fin N) :=
      { toFun := fun _ ↦ Fin.elim0
        invFun := fun _ ↦ ()
        left_inv := fun ⟨⟩ ↦ rfl
        right_inv := fun f ↦ funext fun r ↦ Fin.elim0 r }
    have heq : W.coloredTensorCorep c = Matrix.reindex e0 e0 W.trivialCorep := by
      ext i j; rfl
    rw [heq]
    exact W.isCorepresentation_reindex e0 W.isCorepresentation_trivialCorep
  | succ k ih =>
    let headCorep : Matrix (Fin N) (Fin N) W.A :=
      if c 0 then W.conjCorep W.u else W.u
    have hhead : W.IsCorepresentation headCorep := by
      dsimp [headCorep]
      split_ifs
      · exact W.isCorepresentation_conjCorep W.isCorepresentation_u
      · exact W.isCorepresentation_u
    let eSucc : Fin N × (Fin k → Fin N) ≃ (Fin (k + 1) → Fin N) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun f ↦ (f 0, f ∘ Fin.succ)
        left_inv := fun ⟨x, f⟩ ↦ Prod.ext rfl (funext fun r ↦ rfl)
        right_inv := fun f ↦ funext fun r ↦ Fin.cases rfl (fun _ ↦ rfl) r }
    have heq : W.coloredTensorCorep c =
        Matrix.reindex eSucc eSucc
          (W.tensorCorep headCorep (W.coloredTensorCorep (c ∘ Fin.succ))) := by
      ext i j
      simp only [coloredTensorCorep, Matrix.of_apply, coloredProd_succ, Matrix.reindex_apply,
        Matrix.submatrix_apply, tensorCorep]
      congr 1
      dsimp [eSucc, headCorep, coloredCoord, conjCorep]
      split_ifs <;> rfl
    rw [heq]
    exact W.isCorepresentation_reindex eSucc (W.isCorepresentation_tensorCorep hhead (ih _))

/-- The `ℂ`-linear span of all colored coordinate monomials `W.coloredProd c i j` equals the dense
coordinate `*`-subalgebra `W.coordAlgebra`. -/
theorem span_coloredProd_eq_coordAlgebra :
    Submodule.span ℂ
        {a : W.A | ∃ (k : ℕ) (c : Fin k → Bool) (i j : Fin k → Fin N),
          a = W.coloredProd c i j} =
      W.coordAlgebra.toSubalgebra.toSubmodule := by
  let Sset : Set W.A :=
    {a : W.A | ∃ (k : ℕ) (c : Fin k → Bool) (i j : Fin k → Fin N), a = W.coloredProd c i j}
  let M : Submodule ℂ W.A := Submodule.span ℂ Sset
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨k, c, i, j, rfl⟩
    exact W.coloredProd_mem_coordAlgebra c i j
  · have h1 : (1 : W.A) ∈ M :=
      Submodule.subset_span ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, rfl⟩
    have hmul : ∀ x ∈ M, ∀ y ∈ M, x * y ∈ M := by
      intro x hx y hy
      refine Submodule.span_induction (p := fun x _ ↦ x * y ∈ M) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨k₁, c₁, i₁, j₁, rfl⟩
        refine Submodule.span_induction (p := fun y _ ↦ W.coloredProd c₁ i₁ j₁ * y ∈ M)
          ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨k₂, c₂, i₂, j₂, rfl⟩
          rw [W.coloredProd_append]
          exact Submodule.subset_span ⟨k₁ + k₂, _, _, _, rfl⟩
        · rw [mul_zero]; exact M.zero_mem
        · intro u v _ _ hu hv; rw [mul_add]; exact M.add_mem hu hv
        · intro z u _ hu; rw [mul_smul_comm]; exact M.smul_mem z hu
      · rw [zero_mul]; exact M.zero_mem
      · intro u v _ _ hu hv; rw [add_mul]; exact M.add_mem hu hv
      · intro z u _ hu; rw [smul_mul_assoc]; exact M.smul_mem z hu
    let SubA : Subalgebra ℂ W.A :=
      { carrier := M
        mul_mem' := fun hx hy ↦ hmul _ hx _ hy
        one_mem' := h1
        add_mem' := M.add_mem
        zero_mem' := M.zero_mem
        algebraMap_mem' := fun z ↦ by
          rw [Algebra.algebraMap_eq_smul_one]; exact M.smul_mem z h1 }
    have hadj : W.coordAlgebra.toSubalgebra ≤ SubA := by
      change Algebra.adjoin ℂ
          ({x : W.A | ∃ i j : Fin N, x = W.u i j} ∪
            star {x : W.A | ∃ i j : Fin N, x = W.u i j}) ≤ SubA
      rw [Algebra.adjoin_le_iff]
      rintro _ (⟨i, j, rfl⟩ | hx)
      · exact Submodule.subset_span ⟨1, fun _ ↦ false, fun _ ↦ i, fun _ ↦ j, by
          simp [coloredProd, coloredCoord]⟩
      · rcases Set.mem_star.mp hx with ⟨i, j, hij⟩
        have heq : star (W.u i j) = _ := congrArg star hij.symm
        rw [star_star] at heq; subst heq
        exact Submodule.subset_span ⟨1, fun _ ↦ true, fun _ ↦ i, fun _ ↦ j, by
          simp [coloredProd, coloredCoord]⟩
    exact hadj

/-- Every Woronowicz C*-algebra `W.A` is norm-separable, being the norm closure of the `ℂ`-linear
span of the countable family of colored coordinate monomials `W.coloredProd c i j`. -/
instance instSeparableSpaceA : SeparableSpace W.A := by
  let Mset : Set W.A :=
    {a : W.A | ∃ (k : ℕ) (c : Fin k → Bool) (i j : Fin k → Fin N), a = W.coloredProd c i j}
  have hM_count : Mset.Countable := by
    have heq : Mset = ⋃ k : ℕ, Set.range
        (fun p : (Fin k → Bool) × (Fin k → Fin N) × (Fin k → Fin N) ↦
          W.coloredProd p.1 p.2.1 p.2.2) := by
      ext a
      simp only [Mset, Set.mem_ofPred, Set.mem_iUnion, Set.mem_range, Prod.exists]
      exact ⟨fun ⟨k, c, i, j, h⟩ ↦ ⟨k, c, i, j, h.symm⟩,
        fun ⟨k, c, i, j, h⟩ ↦ ⟨k, c, i, j, h.symm⟩⟩
    rw [heq]
    exact Set.countable_iUnion fun _ ↦ (Set.finite_range _).countable
  have : Countable Mset := hM_count.to_subtype
  let combo (m : ℕ) (p : (Fin m → ℂ) × (Fin m → Mset)) : W.A :=
    ∑ r : Fin m, p.1 r • (p.2 r).1
  have hspan_eq : (Submodule.span ℂ Mset : Set W.A) = ⋃ m : ℕ, Set.range (combo m) := by
    refine le_antisymm ?_ ?_
    · intro a ha
      refine Submodule.span_induction
        (p := fun x _ ↦ x ∈ ⋃ m : ℕ, Set.range (combo m)) ?_ ?_ ?_ ?_ ha
      · intro x hx
        exact Set.mem_iUnion.mpr ⟨1, (fun _ ↦ 1, fun _ ↦ ⟨x, hx⟩), by simp [combo]⟩
      · exact Set.mem_iUnion.mpr ⟨0, (Fin.elim0, Fin.elim0), by simp [combo]⟩
      · rintro u v _ _ hu hv
        obtain ⟨m₁, p₁, rfl⟩ := Set.mem_iUnion.mp hu
        obtain ⟨m₂, p₂, rfl⟩ := Set.mem_iUnion.mp hv
        refine Set.mem_iUnion.mpr ⟨m₁ + m₂, (Fin.append p₁.1 p₂.1, Fin.append p₁.2 p₂.2), ?_⟩
        dsimp only [combo]
        rw [Fin.sum_univ_add]
        congr 1
        · exact Finset.sum_congr rfl fun r _ ↦ by
            simp only [Fin.append_left]
        · exact Finset.sum_congr rfl fun r _ ↦ by
            simp only [Fin.append_right]
      · rintro z u _ hu
        obtain ⟨m, p, rfl⟩ := Set.mem_iUnion.mp hu
        refine Set.mem_iUnion.mpr ⟨m, (fun r ↦ z * p.1 r, p.2), ?_⟩
        dsimp only [combo]
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [mul_smul]
    · rintro _ ⟨_, ⟨m, rfl⟩, p, rfl⟩
      exact Submodule.sum_mem _ fun r _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (p.2 r).2)
  have hsep_span : IsSeparable (Submodule.span ℂ Mset : Set W.A) := by
    rw [hspan_eq]
    exact IsSeparable.iUnion fun m ↦ isSeparable_range (by fun_prop)
  have hsep_cl : IsSeparable (closure (W.coordAlgebra : Set W.A)) := by
    have hcoe : (W.coordAlgebra : Set W.A) = (Submodule.span ℂ Mset : Set W.A) :=
      congrArg (fun S : Submodule ℂ W.A ↦ (S : Set W.A)) W.span_coloredProd_eq_coordAlgebra.symm
    rw [hcoe]
    exact hsep_span.closure
  have huniv : closure (W.coordAlgebra : Set W.A) = Set.univ := by
    rw [← StarSubalgebra.topologicalClosure_coe, W.topologicalClosure_coordAlgebra]
    rfl
  rw [huniv] at hsep_cl
  exact isSeparable_univ_iff.mp hsep_cl

end Corepresentations

/-! ### 3. Fixed-point subspaces, convolution Cesàro limits, and the Woronowicz Haar state -/

section HaarIntegration

variable {N : ℕ} (W : WoronowiczAlgebra.{u} N)

/-- Fixed-vector subspace `Fix(v) = {ξ ∈ ℂ^ι | ∀ i, ∑_j ξ_j v_{ij} = ξ_i · 1}` of a matrix `v`
in `M_ι(W.A)`. -/
def fixedSpace {ι : Type*} [Fintype ι] (v : Matrix ι ι W.A) :
    Submodule ℂ (EuclideanSpace ℂ ι) where
  carrier := {ξ | ∀ i : ι, ∑ j : ι, ξ j • v i j = ξ i • (1 : W.A)}
  zero_mem' i := by simp
  add_mem' {ξ η} hξ hη i := by
    simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib, hξ i, hη i]
  smul_mem' c {ξ} hξ i := by
    simp only [PiLp.smul_apply, smul_eq_mul]
    calc ∑ j : ι, (c * ξ j) • v i j
        = c • ∑ j : ι, ξ j • v i j := by rw [Finset.smul_sum]; simp [mul_smul]
      _ = (c * ξ i) • (1 : W.A) := by rw [hξ i, mul_smul]

/-- Continuous linear operator `(id ⊗ φ)(v)` on `EuclideanSpace ℂ ι` with matrix `(φ (v i j))`. -/
noncomputable def corepSliceOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : StrongDual ℂ W.A) (v : Matrix ι ι W.A) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (v.map φ))

@[simp]
theorem corepSliceOp_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : StrongDual ℂ W.A) (v : Matrix ι ι W.A) (ξ : EuclideanSpace ℂ ι) (i : ι) :
    corepSliceOp W φ v ξ i = ∑ j : ι, φ (v i j) * ξ j := by
  simp [corepSliceOp, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- **Woronowicz Positivity Lemma**: for any C*-state `φ` on `W.A` and unitary matrix
`v ∈ unitary (Matrix ι ι W.A)`, `corepSliceOp W φ v` is a Hilbert-space contraction; if moreover `φ`
is faithful, its `1`-eigenspace `ker (corepSliceOp W φ v - id)` equals `W.fixedSpace v`. -/
theorem norm_corepSliceOp_le_and_ker_eq_fixedSpace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : Matrix ι ι W.A} (hu : v ∈ unitary (Matrix ι ι W.A)) :
    (∀ {φ : StrongDual ℂ W.A}, IsCStarState φ →
      ∀ ξ : EuclideanSpace ℂ ι, ‖corepSliceOp W φ v ξ‖ ≤ ‖ξ‖) ∧
    (∀ {φ : StrongDual ℂ W.A}, IsFaithfulCStarState φ →
      LinearMap.ker ((corepSliceOp W φ v).toLinearMap - LinearMap.id) = W.fixedSpace v) := by
  have hv_col (k l : ι) : ∑ i : ι, star (v i k) * v i l = if k = l then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using
      congrFun (congrFun (Unitary.mem_iff.mp hu).1 k) l
  have hsum_y (ξ : EuclideanSpace ℂ ι) :
      ∑ i : ι, star (∑ j : ι, ξ j • v i j) * (∑ j : ι, ξ j • v i j) =
        (‖ξ‖ ^ 2 : ℂ) • (1 : W.A) := by
    calc ∑ i : ι, star (∑ k : ι, ξ k • v i k) * (∑ l : ι, ξ l • v i l)
        = ∑ i : ι, ∑ k : ι, ∑ l : ι, (star (ξ k) * ξ l) • (star (v i k) * v i l) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun l _ ↦ by
              rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
      _ = ∑ k : ι, ∑ l : ι, (star (ξ k) * ξ l) • ∑ i : ι, star (v i k) * v i l := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun l _ ↦ (Finset.smul_sum).symm
      _ = ∑ k : ι, (‖ξ k‖ ^ 2 : ℂ) • (1 : W.A) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp_rw [hv_col k]
            rw [Fintype.sum_eq_single k (fun l hl ↦ by simp [Ne.symm hl])]
            simp only [↓reduceIte]
            rw [Complex.star_def, mul_comm, Complex.mul_conj']
      _ = (‖ξ‖ ^ 2 : ℂ) • (1 : W.A) := by
            rw [← Finset.sum_smul]
            congr 1
            norm_cast
            exact EuclideanSpace.norm_sq_eq ξ |>.symm
  have hquad {φ : StrongDual ℂ W.A} (hφ : IsCStarState φ) (ξ η : EuclideanSpace ℂ ι) :
      (∑ i : ι, φ (star ((∑ j : ι, ξ j • v i j) - η i • 1) *
          ((∑ j : ι, ξ j • v i j) - η i • 1))).re =
        ‖ξ‖ ^ 2 - 2 * (⟪η, corepSliceOp W φ v ξ⟫_ℂ).re + ‖η‖ ^ 2 := by
    let y : ι → W.A := fun i ↦ ∑ j : ι, ξ j • v i j
    have hφy (i : ι) : φ (y i) = corepSliceOp W φ v ξ i := by
      simp [y, map_sum, mul_comm]
    have hexp (i : ι) : star (y i - η i • 1) * (y i - η i • 1) =
        star (y i) * y i - η i • star (y i) - star (η i) • y i +
          (star (η i) * η i) • (1 : W.A) := by
      rw [star_sub, star_smul, star_one, sub_mul, mul_sub, mul_sub, smul_mul_assoc, one_mul,
        mul_smul_comm, mul_one, smul_mul_assoc, mul_smul_comm, mul_one, smul_smul]
      abel
    simp_rw [show ∀ i, (∑ j : ι, ξ j • v i j) = y i from fun _ ↦ rfl, hexp, map_add, map_sub,
      map_smul, hφ.map_star, hφy, hφ.2, smul_eq_mul, mul_one]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← map_sum φ,
      hsum_y ξ, map_smul, hφ.2, smul_eq_mul, mul_one]
    simp only [Complex.add_re, Complex.sub_re, ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.re_sum]
    have hη_sq : ∑ i : ι, (star (η i) * η i).re = ‖η‖ ^ 2 := by
      have hterm (i : ι) : (star (η i) * η i).re = ‖η i‖ ^ 2 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      simp_rw [hterm, EuclideanSpace.norm_sq_eq]
    have hin : (⟪η, corepSliceOp W φ v ξ⟫_ℂ).re =
        ∑ i : ι, (star (η i) * corepSliceOp W φ v ξ i).re := by
      rw [PiLp.inner_apply, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [RCLike.inner_apply', ← Complex.star_def]
    have hin' : ∑ i : ι, (η i * star (corepSliceOp W φ v ξ i)).re =
        (⟪η, corepSliceOp W φ v ξ⟫_ℂ).re := by
      rw [hin]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hc := Complex.conj_re (star (η i) * corepSliceOp W φ v ξ i)
      simpa [mul_comm] using hc
    linarith [hη_sq, hin, hin']
  have hself (w : EuclideanSpace ℂ ι) : (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := by
    simpa using inner_self_eq_norm_sq (𝕜 := ℂ) w
  refine ⟨fun {φ} hφ ξ ↦ ?_, fun {φ} hφ ↦ ?_⟩
  · have hnn : 0 ≤ (∑ i : ι, φ (star ((∑ j : ι, ξ j • v i j) - corepSliceOp W φ v ξ i • 1) *
        ((∑ j : ι, ξ j • v i j) - corepSliceOp W φ v ξ i • 1))).re := by
      rw [Complex.re_sum]
      exact Finset.sum_nonneg fun i _ ↦ (Complex.nonneg_iff.mp (hφ.star_mul_self_nonneg _)).1
    rw [hquad hφ ξ (corepSliceOp W φ v ξ), hself] at hnn
    have hsq : ‖corepSliceOp W φ v ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by linarith
    nlinarith [norm_nonneg (corepSliceOp W φ v ξ), norm_nonneg ξ]
  · ext ξ
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, ContinuousLinearMap.coe_coe,
      LinearMap.id_apply, sub_eq_zero]
    refine ⟨fun hfix i ↦ ?_, fun hfix ↦ ?_⟩
    · have h0 : (∑ k : ι, φ (star ((∑ j : ι, ξ j • v k j) - ξ k • 1) *
          ((∑ j : ι, ξ j • v k j) - ξ k • 1))).re = 0 := by
        rw [hquad hφ.1 ξ ξ, hfix, hself]
        ring
      rw [Complex.re_sum] at h0
      have hterm_re : (φ (star ((∑ j : ι, ξ j • v i j) - ξ i • 1) *
          ((∑ j : ι, ξ j • v i j) - ξ i • 1))).re = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
          (Complex.nonneg_iff.mp (hφ.1.star_mul_self_nonneg _)).1).mp h0 i (Finset.mem_univ i)
      have hterm_im : (φ (star ((∑ j : ι, ξ j • v i j) - ξ i • 1) *
          ((∑ j : ι, ξ j • v i j) - ξ i • 1))).im = 0 :=
        (Complex.nonneg_iff.mp (hφ.1.star_mul_self_nonneg _)).2.symm
      exact sub_eq_zero.mp (hφ.2 _ (Complex.ext hterm_re hterm_im))
    · ext i
      have hi := congrArg φ (hfix i)
      simpa [corepSliceOp_apply, map_sum, hφ.1.2, mul_comm] using hi

/-- Bounded C*-comultiplication `W.comul` as a continuous linear map `W.A →L[ℂ] A ⊗_min A`. -/
noncomputable def comulCLM : W.A →L[ℂ] SpatialTensorProduct W.A W.A :=
  { toLinearMap := W.comul.toLinearMap
    cont := NonUnitalStarAlgHom.instContinuousLinearMapClassComplex.map_continuous
      W.comul.toNonUnitalStarAlgHom }

/-- Bounded C*-counit `W.counit` as a continuous linear functional `StrongDual ℂ W.A`. -/
noncomputable def counitCLM : StrongDual ℂ W.A :=
  { toLinearMap := W.counit.toLinearMap
    cont := NonUnitalStarAlgHom.instContinuousLinearMapClassComplex.map_continuous
      W.counit.toNonUnitalStarAlgHom }

/-- Convolution product `φ ⋆ ψ = (φ ⊗ ψ) ∘ Δ` on `StrongDual ℂ W.A`. -/
noncomputable def conv (φ ψ : StrongDual ℂ W.A) : StrongDual ℂ W.A :=
  (φ.comp (SpatialTensorProduct.sliceRight ψ)).comp W.comulCLM

theorem conv_apply (φ ψ : StrongDual ℂ W.A) (a : W.A) :
    W.conv φ ψ a = φ (SpatialTensorProduct.sliceRight ψ (W.comul a)) := rfl

theorem conv_apply_eq_sliceLeft (φ ψ : StrongDual ℂ W.A) (a : W.A) :
    W.conv φ ψ a = ψ (SpatialTensorProduct.sliceLeft φ (W.comul a)) :=
  SpatialTensorProduct.apply_sliceRight_eq_apply_sliceLeft φ ψ (W.comul a)

theorem norm_conv_le (φ ψ : StrongDual ℂ W.A) : ‖W.conv φ ψ‖ ≤ ‖φ‖ * ‖ψ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg φ) (norm_nonneg ψ))
    fun a ↦ ?_
  have h1 := φ.le_opNorm (SpatialTensorProduct.sliceRight ψ (W.comul a))
  have h2 := SpatialTensorProduct.norm_sliceRight_le ψ (W.comul a)
  have h3 := NonUnitalStarAlgHom.norm_apply_le W.comul.toNonUnitalStarAlgHom a
  have h23 : ‖SpatialTensorProduct.sliceRight ψ (W.comul a)‖ ≤ ‖ψ‖ * ‖a‖ :=
    h2.trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg ψ))
  exact h1.trans ((mul_le_mul_of_nonneg_left h23 (norm_nonneg φ)).trans_eq (mul_assoc _ _ _).symm)

theorem isCStarState_conv {φ ψ : StrongDual ℂ W.A} (hφ : IsCStarState φ) (hψ : IsCStarState ψ) :
    IsCStarState (W.conv φ ψ) := by
  have h1 : W.conv φ ψ 1 = 1 := by
    rw [conv_apply, map_one, ← SpatialTensorProduct.tmul_one_one,
      SpatialTensorProduct.sliceRight_tmul, map_smul, hψ.2, hφ.2, smul_eq_mul, mul_one]
  refine ⟨le_antisymm ?_ ?_, h1⟩
  · simpa [hφ.1, hψ.1] using W.norm_conv_le φ ψ
  · simpa [h1] using (W.conv φ ψ).le_opNorm 1

/-- Two continuous linear maps out of `W.A` into a `T2Space` topological `ℂ`-module are equal as
soon as they agree on every colored coordinate monomial `W.coloredProd c i j`. -/
theorem clm_ext_coloredProd {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [T2Space E] {F G : W.A →L[ℂ] E}
    (h : ∀ {k : ℕ} (c : Fin k → Bool) (i j : Fin k → Fin N),
      F (W.coloredProd c i j) = G (W.coloredProd c i j)) : F = G := by
  have hspan : Submodule.span ℂ
      {a : W.A | ∃ (k : ℕ) (c : Fin k → Bool) (i j : Fin k → Fin N),
        a = W.coloredProd c i j} ≤ LinearMap.eqLocus F.toLinearMap G.toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨k, c, i, j, rfl⟩
    exact h c i j
  rw [W.span_coloredProd_eq_coordAlgebra] at hspan
  have hcl : closure (W.coordAlgebra : Set W.A) ⊆ {a : W.A | F a = G a} :=
    (isClosed_eq F.continuous G.continuous).closure_subset_iff.mpr
      fun a ha ↦ show F a = G a from hspan ha
  ext a
  refine hcl ?_
  rw [← StarSubalgebra.topologicalClosure_coe, W.topologicalClosure_coordAlgebra]
  trivial

@[simp]
theorem sliceLeft_counitCLM_comul (a : W.A) :
    SpatialTensorProduct.sliceLeft W.counitCLM (W.comul a) = a := by
  have hF : (SpatialTensorProduct.sliceLeft W.counitCLM).comp W.comulCLM =
      ContinuousLinearMap.id ℂ W.A := W.clm_ext_coloredProd fun c i j ↦ by
    have hv := W.isCorepresentation_coloredTensorCorep c
    change SpatialTensorProduct.sliceLeft W.counitCLM
      (W.comul (W.coloredTensorCorep c i j)) = W.coloredTensorCorep c i j
    rw [hv.2.1 i j, map_sum]
    simp only [SpatialTensorProduct.sliceLeft_tmul]
    change ∑ k, W.counit (W.coloredTensorCorep c i k) • W.coloredTensorCorep c k j = _
    simp_rw [hv.2.2.1]
    rw [Fintype.sum_eq_single i (fun k hk ↦ by simp [Ne.symm hk])]
    simp
  exact congrArg (fun T : W.A →L[ℂ] W.A ↦ T a) hF

@[simp]
theorem sliceRight_counitCLM_comul (a : W.A) :
    SpatialTensorProduct.sliceRight W.counitCLM (W.comul a) = a := by
  have hF : (SpatialTensorProduct.sliceRight W.counitCLM).comp W.comulCLM =
      ContinuousLinearMap.id ℂ W.A := W.clm_ext_coloredProd fun c i j ↦ by
    have hv := W.isCorepresentation_coloredTensorCorep c
    change SpatialTensorProduct.sliceRight W.counitCLM
      (W.comul (W.coloredTensorCorep c i j)) = W.coloredTensorCorep c i j
    rw [hv.2.1 i j, map_sum]
    simp only [SpatialTensorProduct.sliceRight_tmul]
    change ∑ k, W.counit (W.coloredTensorCorep c k j) • W.coloredTensorCorep c i k = _
    simp_rw [hv.2.2.1]
    rw [Fintype.sum_eq_single j (fun k hk ↦ by simp [hk])]
    simp
  exact congrArg (fun T : W.A →L[ℂ] W.A ↦ T a) hF

theorem isCStarState_counitCLM : IsCStarState W.counitCLM := by
  have h1 : W.counitCLM 1 = 1 := W.counit.map_one
  refine ⟨le_antisymm ?_ ?_, h1⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ ?_
    rw [one_mul]
    exact NonUnitalStarAlgHom.norm_apply_le W.counit.toNonUnitalStarAlgHom a
  · simpa [h1] using W.counitCLM.le_opNorm 1

theorem conv_corep_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : Matrix ι ι W.A} (hv : W.IsCorepresentation v)
    (φ ψ : StrongDual ℂ W.A) (i j : ι) :
    W.conv φ ψ (v i j) = ∑ k : ι, φ (v i k) * ψ (v k j) := by
  rw [conv_apply, hv.2.1 i j, map_sum, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp only [SpatialTensorProduct.sliceRight_tmul, map_smul, smul_eq_mul, mul_comm]

theorem conv_assoc (φ ψ θ : StrongDual ℂ W.A) :
    W.conv (W.conv φ ψ) θ = W.conv φ (W.conv ψ θ) :=
  W.clm_ext_coloredProd fun c i j ↦ by
    have hv := W.isCorepresentation_coloredTensorCorep c
    change W.conv (W.conv φ ψ) θ (W.coloredTensorCorep c i j) =
      W.conv φ (W.conv ψ θ) (W.coloredTensorCorep c i j)
    simp only [W.conv_corep_apply hv, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ mul_assoc _ _ _

theorem corepSliceOp_conv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : Matrix ι ι W.A} (hv : W.IsCorepresentation v)
    (φ ψ : StrongDual ℂ W.A) :
    W.corepSliceOp (W.conv φ ψ) v =
      (W.corepSliceOp φ v).comp (W.corepSliceOp ψ v) := by
  ext ξ i
  simp only [ContinuousLinearMap.comp_apply, corepSliceOp_apply, W.conv_corep_apply hv,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _

theorem corepSliceOp_counitCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : Matrix ι ι W.A} (hv : W.IsCorepresentation v) :
    W.corepSliceOp W.counitCLM v = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι) := by
  ext ξ i
  simp only [corepSliceOp_apply, ContinuousLinearMap.id_apply]
  change ∑ j : ι, W.counit (v i j) * ξ j = ξ i
  simp_rw [hv.2.2.1]
  rw [Fintype.sum_eq_single i (fun j hj ↦ by simp [Ne.symm hj])]
  simp

/-- Iterated convolution powers `φ^{⋆ m}` on `StrongDual ℂ W.A` (`φ^{⋆ 0} = ε`). -/
noncomputable def convPow (φ : StrongDual ℂ W.A) : ℕ → StrongDual ℂ W.A
  | 0 => W.counitCLM
  | m + 1 => W.conv φ (convPow φ m)

theorem isCStarState_convPow {φ : StrongDual ℂ W.A} (hφ : IsCStarState φ) :
    ∀ m : ℕ, IsCStarState (W.convPow φ m)
  | 0 => W.isCStarState_counitCLM
  | m + 1 => W.isCStarState_conv hφ (isCStarState_convPow hφ m)

theorem corepSliceOp_convPow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : Matrix ι ι W.A} (hv : W.IsCorepresentation v)
    (φ : StrongDual ℂ W.A) :
    ∀ m : ℕ, W.corepSliceOp (W.convPow φ m) v = (W.corepSliceOp φ v) ^ m
  | 0 => W.corepSliceOp_counitCLM hv
  | m + 1 => by
    rw [convPow, W.corepSliceOp_conv hv, corepSliceOp_convPow hv φ m]
    exact (pow_succ' (W.corepSliceOp φ v) m).symm

/-- Cesàro convolution averages `n⁻¹ • ∑_{r=0}^{n-1} φ^{⋆ (r + 1)}` on `StrongDual ℂ W.A`. -/
noncomputable def cesaroConv (φ : StrongDual ℂ W.A) (n : ℕ) : StrongDual ℂ W.A :=
  ((n : ℝ)⁻¹ : ℂ) • ∑ r ∈ Finset.range n, W.convPow φ (r + 1)

theorem norm_cesaroConv_le_one {φ : StrongDual ℂ W.A} (hφ : IsCStarState φ) (n : ℕ) :
    ‖W.cesaroConv φ n‖ ≤ 1 := by
  by_cases hn : n = 0
  · subst hn; simp [cesaroConv]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [cesaroConv, norm_smul, norm_inv, Complex.norm_real, Real.norm_natCast]
    have hsum : ‖∑ r ∈ Finset.range n, W.convPow φ (r + 1)‖ ≤ (n : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm (r : ℕ) : ‖W.convPow φ (r + 1)‖ = 1 := (W.isCStarState_convPow hφ (r + 1)).1
      simp [hterm]
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (inv_mul_cancel₀ hn_pos.ne')

private lemma inner_single_corepSliceOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : StrongDual ℂ W.A) (v : Matrix ι ι W.A) (i j : ι) :
    ⟪EuclideanSpace.single i (1 : ℂ), W.corepSliceOp ψ v (EuclideanSpace.single j (1 : ℂ))⟫_ℂ =
      ψ (v i j) := by
  rw [EuclideanSpace.inner_single_left, map_one, one_mul, corepSliceOp_apply]
  simp [PiLp.single_apply]

private lemma tendsto_cesaroConv_corep {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : Matrix ι ι W.A} (hv : W.IsCorepresentation v)
    {φ : StrongDual ℂ W.A} (hφ : IsCStarState φ) (i j : ι) :
    Tendsto (fun n : ℕ ↦ W.cesaroConv φ n (v i j)) atTop
      (𝓝 ⟪EuclideanSpace.single i (1 : ℂ),
        (LinearMap.ker ((W.corepSliceOp φ v).toLinearMap - LinearMap.id)).starProjection
          (EuclideanSpace.single j (1 : ℂ))⟫_ℂ) := by
  have hlim := tendsto_cesaro_contraction_starProjection (W.corepSliceOp φ v)
    ((W.norm_corepSliceOp_le_and_ker_eq_fixedSpace hv.1).1 hφ) (EuclideanSpace.single j (1 : ℂ))
  have hcont : Continuous (fun η : EuclideanSpace ℂ ι ↦
      ⟪EuclideanSpace.single i (1 : ℂ), η⟫_ℂ) :=
    continuous_const.inner continuous_id
  have hinner := (hcont.tendsto _).comp hlim
  refine hinner.congr fun n ↦ ?_
  dsimp only [Function.comp_apply, cesaroConv]
  rw [smul_apply, sum_apply,
    inner_smul_right, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← W.corepSliceOp_convPow hv φ (r + 1), W.inner_single_corepSliceOp]

theorem exists_tendsto_cesaroConv {φ : StrongDual ℂ W.A} (hφ : IsCStarState φ)
    (a : W.A) : ∃ z : ℂ, Tendsto (fun n : ℕ ↦ W.cesaroConv φ n a) atTop (𝓝 z) := by
  let M : Submodule ℂ W.A :=
    { carrier := {x : W.A | ∃ z : ℂ, Tendsto (fun n : ℕ ↦ W.cesaroConv φ n x) atTop (𝓝 z)}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ ↦ ⟨z₁ + z₂, by simpa using hz₁.add hz₂⟩
      smul_mem' := fun c _ ⟨z, hz⟩ ↦ ⟨c * z, by simpa using hz.const_mul c⟩ }
  have hcoord : W.coordAlgebra.toSubalgebra.toSubmodule ≤ M := by
    rw [← W.span_coloredProd_eq_coordAlgebra, Submodule.span_le]
    rintro _ ⟨k, c, i, j, rfl⟩
    exact ⟨_, W.tendsto_cesaroConv_corep (W.isCorepresentation_coloredTensorCorep c) hφ i j⟩
  have hcauchy : CauchySeq (fun n : ℕ ↦ W.cesaroConv φ n a) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hd : a ∈ closure (W.coordAlgebra : Set W.A) := by
      rw [← StarSubalgebra.topologicalClosure_coe, W.topologicalClosure_coordAlgebra]
      trivial
    obtain ⟨x, hx_mem, hx_dist⟩ := Metric.mem_closure_iff.mp hd (ε / 3) (by positivity)
    obtain ⟨z, hz⟩ := hcoord hx_mem
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hz.cauchySeq (ε / 3) (by positivity)
    refine ⟨N₀, fun m hm n hn ↦ ?_⟩
    have hbd (k : ℕ) : dist (W.cesaroConv φ k a) (W.cesaroConv φ k x) ≤ dist a x := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact ((W.cesaroConv φ k).le_opNorm (a - x)).trans
        ((mul_le_mul_of_nonneg_right (W.norm_cesaroConv_le_one hφ k) (norm_nonneg _)).trans_eq
          (one_mul _))
    have htr1 := dist_triangle (W.cesaroConv φ m a) (W.cesaroConv φ m x) (W.cesaroConv φ n a)
    have htr2 := dist_triangle (W.cesaroConv φ m x) (W.cesaroConv φ n x) (W.cesaroConv φ n a)
    rw [dist_comm (W.cesaroConv φ n x)] at htr2
    linarith [hbd m, hbd n, hN₀ m hm n hn]
  exact cauchySeq_tendsto_of_complete hcauchy

/-- Pointwise Banach limit functional of the Cesàro convolution averages of a C*-state `φ`. -/
noncomputable def limCesaroCLM {φ : StrongDual ℂ W.A} (hφ : IsCStarState φ) :
    StrongDual ℂ W.A :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ (W.exists_tendsto_cesaroConv hφ a).choose
      map_add' := fun a b ↦ tendsto_nhds_unique
        (W.exists_tendsto_cesaroConv hφ (a + b)).choose_spec
        (by
          have ha := (W.exists_tendsto_cesaroConv hφ a).choose_spec
          have hb := (W.exists_tendsto_cesaroConv hφ b).choose_spec
          simpa using ha.add hb)
      map_smul' := fun c a ↦ tendsto_nhds_unique
        (W.exists_tendsto_cesaroConv hφ (c • a)).choose_spec
        (by
          have ha := (W.exists_tendsto_cesaroConv hφ a).choose_spec
          simpa using ha.const_mul c) }
    1 fun a ↦
      le_of_tendsto (W.exists_tendsto_cesaroConv hφ a).choose_spec.norm
        (Eventually.of_forall fun n ↦
          ((W.cesaroConv φ n).le_opNorm a).trans
            (mul_le_mul_of_nonneg_right (W.norm_cesaroConv_le_one hφ n) (norm_nonneg a)))

private lemma tendsto_cesaroConv_limCesaroCLM {φ : StrongDual ℂ W.A} (hφ : IsCStarState φ)
    (a : W.A) :
    Tendsto (fun n : ℕ ↦ W.cesaroConv φ n a) atTop (𝓝 (W.limCesaroCLM hφ a)) := by
  rw [limCesaroCLM, LinearMap.mkContinuous_apply]
  exact (W.exists_tendsto_cesaroConv hφ a).choose_spec

/-- **Woronowicz Haar State** `∫_G` on `W.A`, constructed as the Cesàro convolution limit of a
faithful C*-state on the separable unital C*-algebra `W.A`. -/
noncomputable def haarState : StrongDual ℂ W.A :=
  W.limCesaroCLM (exists_faithful_cstarState W.A).choose_spec.1

/-- On any finite-dimensional corepresentation `v`, the Haar state evaluates matrix entries as the
coordinate matrix elements of the orthogonal projection onto `W.fixedSpace v`. -/
theorem haarState_corep_eq_inner_starProjection {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : Matrix ι ι W.A} (hv : W.IsCorepresentation v) (i j : ι) :
    W.haarState (v i j) =
      ⟪EuclideanSpace.single i (1 : ℂ),
        (W.fixedSpace v).starProjection (EuclideanSpace.single j (1 : ℂ))⟫_ℂ := by
  let φ₀ := (exists_faithful_cstarState W.A).choose
  have hφ₀ : IsFaithfulCStarState φ₀ := (exists_faithful_cstarState W.A).choose_spec
  have hker := (W.norm_corepSliceOp_le_and_ker_eq_fixedSpace hv.1).2 hφ₀
  have h1 := W.tendsto_cesaroConv_limCesaroCLM hφ₀.1 (v i j)
  have h2 := W.tendsto_cesaroConv_corep hv hφ₀.1 i j
  rw [hker] at h2
  exact tendsto_nhds_unique h1 h2

/-- Operator form of the Haar projection formula:
`(id ⊗ ∫_G) v = starProjection (W.fixedSpace v)`. -/
theorem corepSliceOp_haarState {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : Matrix ι ι W.A} (hv : W.IsCorepresentation v) :
    W.corepSliceOp W.haarState v = (W.fixedSpace v).starProjection := by
  ext ξ i
  have hξ : ξ = ∑ j : ι, ξ j • EuclideanSpace.single j (1 : ℂ) := by
    ext j
    have hsum := map_sum (WithLp.linearEquiv 2 ℂ (ι → ℂ))
      (fun k : ι ↦ ξ k • EuclideanSpace.single k (1 : ℂ)) Finset.univ
    change ξ j = (WithLp.linearEquiv 2 ℂ (ι → ℂ)
      (∑ k : ι, ξ k • EuclideanSpace.single k (1 : ℂ))) j
    rw [hsum, Finset.sum_apply]
    simp [Pi.single_apply]
  let evI : EuclideanSpace ℂ ι →+ ℂ :=
    { toFun := fun x ↦ x i, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  rw [corepSliceOp_apply]
  change ∑ j : ι, W.haarState (v i j) * ξ j = evI ((W.fixedSpace v).starProjection ξ)
  conv_rhs => rw [hξ, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change _ = ((W.fixedSpace v).starProjection (ξ j • EuclideanSpace.single j (1 : ℂ))) i
  rw [W.haarState_corep_eq_inner_starProjection hv i j, map_smul, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_single_left, map_one, one_mul, mul_comm]

/-- For **every** faithful C*-state `φ` on `W.A`, the Cesàro convolution averages `W.cesaroConv φ n`
converge weak-* (pointwise on `W.A`) to `W.haarState`. -/
theorem tendsto_cesaroConv_haarState {φ : StrongDual ℂ W.A} (hφ : IsFaithfulCStarState φ)
    (a : W.A) :
    Tendsto (fun n : ℕ ↦ W.cesaroConv φ n a) atTop (𝓝 (W.haarState a)) := by
  have heq : W.limCesaroCLM hφ.1 = W.haarState := W.clm_ext_coloredProd fun c i j ↦ by
    let v := W.coloredTensorCorep c
    have hv := W.isCorepresentation_coloredTensorCorep c
    have hker := (W.norm_corepSliceOp_le_and_ker_eq_fixedSpace hv.1).2 hφ
    have h1 := W.tendsto_cesaroConv_limCesaroCLM hφ.1 (v i j)
    have h2 := W.tendsto_cesaroConv_corep hv hφ.1 i j
    rw [hker] at h2
    exact (tendsto_nhds_unique h1 h2).trans (W.haarState_corep_eq_inner_starProjection hv i j).symm
  rw [← heq]
  exact W.tendsto_cesaroConv_limCesaroCLM hφ.1 a

/-- `W.haarState` is a normalized C*-state on `W.A`. -/
theorem isCStarState_haarState : IsCStarState W.haarState := by
  have h1 : W.haarState 1 = 1 := by
    change W.haarState (W.trivialCorep () ()) = 1
    rw [W.haarState_corep_eq_inner_starProjection W.isCorepresentation_trivialCorep]
    have htop : W.fixedSpace W.trivialCorep = ⊤ := by
      rw [eq_top_iff]
      intro ξ _ ⟨⟩
      simp [trivialCorep]
    have hfix : (W.fixedSpace W.trivialCorep).starProjection
        (EuclideanSpace.single () (1 : ℂ)) = EuclideanSpace.single () (1 : ℂ) :=
      (Submodule.starProjection_eq_self_iff).mpr (htop ▸ Submodule.mem_top)
    rw [hfix, EuclideanSpace.inner_single_left]
    simp
  refine ⟨le_antisymm ?_ ?_, h1⟩
  · rw [haarState, limCesaroCLM]
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  · simpa [h1] using W.haarState.le_opNorm 1

/-- Global right-slice Haar invariance `(id ⊗ ∫_G) Δ(a) = (∫_G a) · 1` on `W.A`. -/
@[simp]
theorem sliceRight_haarState_comul (a : W.A) :
    SpatialTensorProduct.sliceRight W.haarState (W.comul a) = W.haarState a • (1 : W.A) := by
  have hF : (SpatialTensorProduct.sliceRight W.haarState).comp W.comulCLM =
      ContinuousLinearMap.smulRight W.haarState (1 : W.A) := W.clm_ext_coloredProd fun c i j ↦ by
    let v := W.coloredTensorCorep c
    have hv := W.isCorepresentation_coloredTensorCorep c
    let η := (W.fixedSpace v).starProjection (EuclideanSpace.single j (1 : ℂ))
    have hη_mem : η ∈ W.fixedSpace v :=
      (W.fixedSpace v).starProjection_apply_mem (EuclideanSpace.single j (1 : ℂ))
    have hval (k : Fin _ → Fin N) : η k = W.haarState (v k j) := by
      rw [W.haarState_corep_eq_inner_starProjection hv k j, EuclideanSpace.inner_single_left,
        map_one, one_mul]
    change SpatialTensorProduct.sliceRight W.haarState (W.comul (v i j)) = W.haarState (v i j) • 1
    rw [hv.2.1 i j, map_sum]
    simp only [SpatialTensorProduct.sliceRight_tmul]
    calc ∑ k, W.haarState (v k j) • v i k
        = ∑ k, η k • v i k := Finset.sum_congr rfl fun k _ ↦ by rw [← hval k]
      _ = η i • 1 := hη_mem i
      _ = W.haarState (v i j) • 1 := by rw [hval i]
  exact congrArg (fun T : W.A →L[ℂ] W.A ↦ T a) hF

/-- Restriction of `W.haarState` to an algebraic `TauCeti.StarPositiveFunctional` on the dense
coordinate Hopf `*`-algebra `W.coordAlgebra`. -/
noncomputable def coordHaarState : TauCeti.StarPositiveFunctional W.coordAlgebra :=
  TauCeti.StarPositiveFunctional.mk
    (W.haarState.toLinearMap.comp W.coordAlgebra.toSubalgebra.toSubmodule.subtype)
    fun x ↦ W.isCStarState_haarState.star_mul_self_nonneg (x : W.A)

@[simp]
theorem coordHaarState_apply (x : W.coordAlgebra) :
    W.coordHaarState x = W.haarState (x : W.A) := rfl

private lemma sliceRight_coordTensorToSpatial (t : W.coordAlgebra ⊗[ℂ] W.coordAlgebra) :
    SpatialTensorProduct.sliceRight W.haarState (W.coordTensorToSpatial t) =
      ((TensorProduct.rid ℂ W.coordAlgebra
        (W.coordHaarState.toLinearMap.lTensor W.coordAlgebra t)) : W.A) := by
  refine TensorProduct.inductionOn t (fun u v ↦ ?_) (fun t₁ t₂ ht₁ ht₂ ↦ ?_)
  · simp [WoronowiczAlgebra.coordTensorToSpatial_tmul]
  · rw [map_add, map_add, ht₁, ht₂, map_add, map_add, AddMemClass.coe_add]

private lemma sliceLeft_coordTensorToSpatial (t : W.coordAlgebra ⊗[ℂ] W.coordAlgebra) :
    SpatialTensorProduct.sliceLeft W.haarState (W.coordTensorToSpatial t) =
      ((TensorProduct.lid ℂ W.coordAlgebra
        (W.coordHaarState.toLinearMap.rTensor W.coordAlgebra t)) : W.A) := by
  refine TensorProduct.inductionOn t (fun u v ↦ ?_) (fun t₁ t₂ ht₁ ht₂ ↦ ?_)
  · simp [WoronowiczAlgebra.coordTensorToSpatial_tmul]
  · rw [map_add, map_add, ht₁, ht₂, map_add, map_add, AddMemClass.coe_add]

/-- `W.coordHaarState` is the unique algebraic two-sided Haar state on the Hopf `*`-algebra
`W.coordAlgebra`. -/
theorem isHaarState_coordHaarState : W.coordHaarState.IsHaarState := by
  refine TauCeti.StarPositiveFunctional.isHaarState_of_isLeftInvariantIntegral
    W.isCStarState_haarState.2 ?_
  rw [LinearMap.isLeftInvariantIntegral_iff]
  intro x
  apply Subtype.ext
  rw [← W.sliceRight_coordTensorToSpatial (Coalgebra.comul (R := ℂ) x)]
  have hcomul : W.coordTensorToSpatial (Coalgebra.comul (R := ℂ) x) = W.comul x.1 :=
    (W.exists_coordTensor_eq_comul x).choose_spec
  rw [hcomul, W.sliceRight_haarState_comul]
  rfl

/-- Global left-slice Haar invariance `(∫_G ⊗ id) Δ(a) = (∫_G a) · 1` on `W.A`. -/
@[simp]
theorem sliceLeft_haarState_comul (a : W.A) :
    SpatialTensorProduct.sliceLeft W.haarState (W.comul a) = W.haarState a • (1 : W.A) := by
  let F : W.A →L[ℂ] W.A := (SpatialTensorProduct.sliceLeft W.haarState).comp W.comulCLM
  let G : W.A →L[ℂ] W.A := ContinuousLinearMap.smulRight W.haarState (1 : W.A)
  have hcl : closure (W.coordAlgebra : Set W.A) ⊆ {x : W.A | F x = G x} := by
    refine (isClosed_eq F.continuous G.continuous).closure_subset_iff.mpr fun x hx ↦ ?_
    let X : W.coordAlgebra := ⟨x, hx⟩
    have hR := LinearMap.isRightInvariantIntegral_iff.mp
      W.isHaarState_coordHaarState.isRightInvariantIntegral X
    have hval := congrArg Subtype.val hR
    have hcomul : W.coordTensorToSpatial (Coalgebra.comul (R := ℂ) X) = W.comul X.1 :=
      (W.exists_coordTensor_eq_comul X).choose_spec
    rw [← W.sliceLeft_coordTensorToSpatial, hcomul] at hval
    exact hval
  refine hcl ?_
  rw [← StarSubalgebra.topologicalClosure_coe, W.topologicalClosure_coordAlgebra]
  trivial

/-- **Haar Uniqueness (right-slice form)**: any continuous linear functional `ψ : StrongDual ℂ W.A`
with `ψ 1 = 1` and `(id ⊗ ψ) Δ(a) = ψ(a) · 1` for all `a : W.A` equals `W.haarState`. -/
theorem haarState_unique_of_sliceRight {ψ : StrongDual ℂ W.A} (h1 : ψ 1 = 1)
    (hinv : ∀ a : W.A, SpatialTensorProduct.sliceRight ψ (W.comul a) = ψ a • (1 : W.A)) :
    ψ = W.haarState := by
  ext a
  have hL : W.conv W.haarState ψ a = ψ a := by
    rw [conv_apply, hinv a, map_smul, W.isCStarState_haarState.2, smul_eq_mul, mul_one]
  have hR : W.conv W.haarState ψ a = W.haarState a := by
    rw [conv_apply_eq_sliceLeft, W.sliceLeft_haarState_comul a, map_smul, h1, smul_eq_mul, mul_one]
  exact hL.symm.trans hR

/-- **Haar Uniqueness (left-slice form)**: any continuous linear functional `ψ : StrongDual ℂ W.A`
with `ψ 1 = 1` and `(ψ ⊗ id) Δ(a) = ψ(a) · 1` for all `a : W.A` equals `W.haarState`. -/
theorem haarState_unique_of_sliceLeft {ψ : StrongDual ℂ W.A} (h1 : ψ 1 = 1)
    (hinv : ∀ a : W.A, SpatialTensorProduct.sliceLeft ψ (W.comul a) = ψ a • (1 : W.A)) :
    ψ = W.haarState := by
  ext a
  have hL : W.conv ψ W.haarState a = W.haarState a := by
    rw [conv_apply, W.sliceRight_haarState_comul a, map_smul, h1, smul_eq_mul, mul_one]
  have hR : W.conv ψ W.haarState a = ψ a := by
    rw [conv_apply_eq_sliceLeft, hinv a, map_smul, W.isCStarState_haarState.2, smul_eq_mul, mul_one]
  exact hR.symm.trans hL

/-- **Faithfulness on the Dense Coordinate Algebra**: for every `a ∈ W.coordAlgebra`,
`W.haarState (star a * a) = 0 ↔ a = 0`. -/
theorem haarState_star_mul_self_eq_zero_iff {a : W.A} (ha : a ∈ W.coordAlgebra) :
    W.haarState (star a * a) = 0 ↔ a = 0 := by
  let x : W.coordAlgebra := ⟨a, ha⟩
  have hnull : W.coordHaarState.nullSubmodule = ⊥ :=
    W.coordHaarState.nullSubmodule_eq_bot_of_isRightInvariantIntegral
      W.isHaarState_coordHaarState.isRightInvariantIntegral
      W.isHaarState_coordHaarState.toLinearMap_ne_zero
  have hiff := W.coordHaarState.apply_star_mul_self_eq_zero_iff_of_nullSubmodule_eq_bot hnull x
  simpa [x, Subtype.ext_iff] using hiff

/-- **Global Kac Traciality**: because `W.coordAlgebra` has involutive antipode `S^2 = id`,
`W.haarState` is tracial (`∫_G (a * b) = ∫_G (b * a)`) on the entire C*-algebra `W.A`. -/
theorem haarState_mul_comm (a b : W.A) :
    W.haarState (a * b) = W.haarState (b * a) := by
  have hcoord : ∀ x ∈ W.coordAlgebra, ∀ y ∈ W.coordAlgebra,
      W.haarState (x * y) = W.haarState (y * x) := fun x hx y hy ↦
    W.isHaarState_coordHaarState.map_mul_comm_of_isKacAntipode
      W.isKacAntipode_coordAlgebra ⟨x, hx⟩ ⟨y, hy⟩
  have hleft : ∀ x ∈ W.coordAlgebra, W.haarState (x * b) = W.haarState (b * x) := fun x hx ↦ by
    have hcl : closure (W.coordAlgebra : Set W.A) ⊆
        {y : W.A | W.haarState (x * y) = W.haarState (y * x)} :=
      (isClosed_eq (W.haarState.continuous.comp (continuous_const.mul continuous_id))
        (W.haarState.continuous.comp (continuous_id.mul continuous_const))).closure_subset_iff.mpr
          fun y hy ↦ hcoord x hx y hy
    refine hcl ?_
    rw [← StarSubalgebra.topologicalClosure_coe, W.topologicalClosure_coordAlgebra]
    trivial
  have hcl : closure (W.coordAlgebra : Set W.A) ⊆
      {x : W.A | W.haarState (x * b) = W.haarState (b * x)} :=
    (isClosed_eq (W.haarState.continuous.comp (continuous_id.mul continuous_const))
      (W.haarState.continuous.comp (continuous_const.mul continuous_id))).closure_subset_iff.mpr
        fun x hx ↦ hleft x hx
  refine hcl ?_
  rw [← StarSubalgebra.topologicalClosure_coe, W.topologicalClosure_coordAlgebra]
  trivial

/-- Antipode invariance `∫_G (S a) = ∫_G a` on the entire C*-algebra `W.A`. -/
@[simp]
theorem haarState_antipodeLin (a : W.A) :
    W.haarState (W.antipodeLin a) = W.haarState a := by
  have hS_cont : Continuous W.antipodeLin :=
    MulOpposite.continuous_unop.comp
      (NonUnitalStarAlgHom.instContinuousLinearMapClassComplex.map_continuous
        W.antipode.toNonUnitalStarAlgHom)
  have hcl : closure (W.coordAlgebra : Set W.A) ⊆
      {x : W.A | W.haarState (W.antipodeLin x) = W.haarState x} := by
    refine (isClosed_eq (W.haarState.continuous.comp hS_cont)
      W.haarState.continuous).closure_subset_iff.mpr fun x hx ↦ ?_
    exact W.isHaarState_coordHaarState.map_antipode ⟨x, hx⟩
  refine hcl ?_
  rw [← StarSubalgebra.topologicalClosure_coe, W.topologicalClosure_coordAlgebra]
  trivial

end HaarIntegration

end WoronowiczAlgebra

end CStarAlgebra
