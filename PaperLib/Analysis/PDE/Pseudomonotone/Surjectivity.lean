module

public import PaperLib.Analysis.PDE.Pseudomonotone.Basic
public import Mathlib.Analysis.Normed.Module.DoubleDual

import PaperLib.Topology.FixedPoint.AcuteAngleZero
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Brézis's Surjectivity Theorem for Coercive Pseudomonotone Operators

Let `V` be a reflexive, separable real Banach space (with reflexivity expressed directly via
`Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V)`). Following Brézis (1968) and
Roubíček (*Nonlinear Partial Differential Equations with Applications*, 2nd ed., Theorem 2.6,
p. 33), this module proves that every coercive, Brézis-pseudomonotone dual-valued operator
`A : V → StrongDual ℝ V` is surjective onto `StrongDual ℝ V`.

The proof proceeds by finite-dimensional Galerkin approximation on nested spans
`V_m = span_ℝ {e_0, …, e_m}` of a dense sequence `(e_j)` in `V`:
1. On each finite-dimensional subspace `W ⊆ V`, transferring `(A · - g)|_W` to
   `EuclideanSpace ℝ (Fin (Module.finrank ℝ W))` and applying Temam's acute-angle zero theorem
   (`exists_zero_of_exists_radius_inner_pos_on_sphere`) produces a Galerkin solution `u_m ∈ V_m`
   satisfying `⟨A(u_m), w⟩ = ⟨g, w⟩` for all `w ∈ V_m` (`exists_galerkin_subspace_eq`).
2. Coercivity of `A` bounds `‖u_m‖` uniformly
   (`IsCoerciveDualOperator.isBounded_of_eval_le_mul_norm`), and boundedness of `A` bounds
   `‖A(u_m)‖` uniformly.
3. Reflexivity (`TauCeti.isCompact_closure_toWeakSpace`) and Šmulian's weak sequential compactness
   theorem (`TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure`) extract a weakly convergent
   subsequence `u_{φ(n)} ⇀ u_0` in `V`.
4. Dense Galerkin approximation yields `⟨A(u_{φ(n)}), u_{φ(n)} - z⟩ → ⟨g, u_0 - z⟩` for every
   `z ∈ V`, and Brézis-pseudomonotonicity identifies `A u_0 = g`.

We also establish sharpness counterexamples on the reflexive separable space `V = ℝ` demonstrating
that neither coercivity nor pseudomonotonicity can be omitted.

## Main declarations

- `NormedSpace.exists_galerkin_subspace_eq`: finite-dimensional Galerkin solvability on any
  finite-dimensional subspace `W : Submodule ℝ V` for a pseudomonotone operator with a strict
  positivity radius.
- `NormedSpace.surjective_of_isCoerciveDualOperator_of_isPseudomonotoneOperator`: Brézis's
  surjectivity theorem on reflexive separable real normed spaces.
- `NormedSpace.not_surjective_zero_real`,
  `NormedSpace.exists_isPseudomonotoneOperator_not_surjective_real`,
  `NormedSpace.not_surjective_scalarJumpOperator`,
  `NormedSpace.exists_isCoerciveDualOperator_not_surjective_real`: sharpness counterexamples on `ℝ`
  showing neither `IsCoerciveDualOperator` nor `IsPseudomonotoneOperator` can be dropped.
-/

public section

namespace NormedSpace

open Filter Bornology Topology

/-! ### Finite-dimensional Galerkin solvability and Brézis's surjectivity theorem -/

section Surjectivity

private lemma euclideanSpace_eq_sum_single {d : ℕ} (η : EuclideanSpace ℝ (Fin d)) :
    η = ∑ i : Fin d, η.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
  apply (EuclideanSpace.equiv (Fin d) ℝ).injective
  ext j
  rw [map_sum, Finset.sum_apply]
  simp [EuclideanSpace.equiv, PiLp.single_apply]

private lemma inner_euclideanSpace_single_one {d : ℕ} (i : Fin d)
    (η : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (EuclideanSpace.single i (1 : ℝ)) η = η.ofLp i := by
  rw [EuclideanSpace.inner_single_left, map_one, one_mul]

/-- **Finite-dimensional Galerkin solvability**: let `W` be a finite-dimensional subspace of a real
normed space `V`, `A : V → StrongDual ℝ V` a Brézis-pseudomonotone operator, and
`g : StrongDual ℝ V` such that `0 < (A u - g) u` whenever `R ≤ ‖u‖` (`R > 0`). Then there exists
`u_W ∈ W` satisfying `A u_W w = g w` for all `w ∈ W`. -/
theorem exists_galerkin_subspace_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (W : Submodule ℝ V) [FiniteDimensional ℝ W] {A : V → StrongDual ℝ V}
    (hpseudo : IsPseudomonotoneOperator A) (g : StrongDual ℝ V) {R : ℝ} (hR : 0 < R)
    (hpos : ∀ u : V, R ≤ ‖u‖ → 0 < (A u - g) u) :
    ∃ uW ∈ W, ∀ w ∈ W, A uW w = g w := by
  set d : ℕ := Module.finrank ℝ W
  let b : Module.Basis (Fin d) ℝ W := Module.finBasis ℝ W
  let Φ_lin : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] W :=
    (EuclideanSpace.equiv (Fin d) ℝ).toLinearEquiv.trans b.equivFun.symm
  let Φ : EuclideanSpace ℝ (Fin d) ≃L[ℝ] W := Φ_lin.toContinuousLinearEquiv
  let ψ : EuclideanSpace ℝ (Fin d) →L[ℝ] V := W.subtypeL.comp Φ.toContinuousLinearMap
  let P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun ξ ↦
    ∑ i : Fin d, ((A (ψ ξ) - g) (ψ (EuclideanSpace.single i 1))) • EuclideanSpace.single i (1 : ℝ)
  have hP_inner : ∀ ξ η : EuclideanSpace ℝ (Fin d),
      inner ℝ (P ξ) η = (A (ψ ξ) - g) (ψ η) := by
    intro ξ η
    simp only [P, sum_inner, real_inner_smul_left, inner_euclideanSpace_single_one]
    have hlin : ∑ i : Fin d,
        η.ofLp i * ((A (ψ ξ) - g) (ψ (EuclideanSpace.single i 1))) =
        (A (ψ ξ) - g) (ψ (∑ i : Fin d, η.ofLp i • EuclideanSpace.single i (1 : ℝ))) := by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, map_smul, smul_eq_mul]
    calc
      ∑ i : Fin d, ((A (ψ ξ) - g) (ψ (EuclideanSpace.single i 1))) * η.ofLp i
        = ∑ i : Fin d, η.ofLp i * ((A (ψ ξ) - g) (ψ (EuclideanSpace.single i 1))) :=
          Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      _ = (A (ψ ξ) - g) (ψ (∑ i : Fin d, η.ofLp i • EuclideanSpace.single i (1 : ℝ))) := hlin
      _ = (A (ψ ξ) - g) (ψ η) := by rw [← euclideanSpace_eq_sum_single η]
  have hP_cont : Continuous P := by
    refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    refine (?_ : Continuous fun ξ ↦ (A (ψ ξ) - g) (ψ (EuclideanSpace.single i 1))).smul
      continuous_const
    refine SeqContinuous.continuous fun ξs ξ₀ hξs ↦ ?_
    have hψ_tendsto : Tendsto (fun n ↦ ψ (ξs n)) atTop (𝓝 (ψ ξ₀)) :=
      (ψ.continuous.tendsto ξ₀).comp hξs
    have hA_tendsto :=
      hpseudo.tendsto_eval_of_tendsto_norm hψ_tendsto (ψ (EuclideanSpace.single i 1))
    simpa only [Function.comp_def, FunLike.coe_sub, Pi.sub_apply] using
      hA_tendsto.sub_const (g (ψ (EuclideanSpace.single i 1)))
  set M_inv : ℝ := max ‖(Φ.symm : W →L[ℝ] EuclideanSpace ℝ (Fin d))‖ 1
  have hM_inv_pos : 0 < M_inv := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  set k : ℝ := M_inv * R
  have hk_pos : 0 < k := mul_pos hM_inv_pos hR
  have hP_sphere : ∀ ξ : EuclideanSpace ℝ (Fin d), ‖ξ‖ = k → 0 < inner ℝ (P ξ) ξ := by
    intro ξ hξ
    rw [hP_inner]
    apply hpos (ψ ξ)
    have hle₁ : k ≤ M_inv * ‖Φ ξ‖ := by
      calc
        k = ‖ξ‖ := hξ.symm
        _ = ‖Φ.symm (Φ ξ)‖ := by rw [Φ.symm_apply_apply]
        _ ≤ ‖(Φ.symm : W →L[ℝ] EuclideanSpace ℝ (Fin d))‖ * ‖Φ ξ‖ :=
          (Φ.symm : W →L[ℝ] EuclideanSpace ℝ (Fin d)).le_opNorm (Φ ξ)
        _ ≤ M_inv * ‖Φ ξ‖ := mul_le_mul_of_nonneg_right (le_max_left _ 1) (norm_nonneg _)
    have hnorm_ψ : ‖Φ ξ‖ = ‖ψ ξ‖ := (Submodule.norm_coe (Φ ξ)).symm
    rw [hnorm_ψ] at hle₁
    exact le_of_mul_le_mul_left hle₁ hM_inv_pos
  obtain ⟨_, _, ξ₀, -, hP_zero⟩ :=
    exists_zero_of_exists_radius_inner_pos_on_sphere hP_cont ⟨k, hk_pos, hP_sphere⟩
  refine ⟨ψ ξ₀, (Φ ξ₀).2, fun w hw ↦ ?_⟩
  let η : EuclideanSpace ℝ (Fin d) := Φ.symm ⟨w, hw⟩
  have hψ_η : ψ η = w := by
    simp [ψ, η]
  have hzero_eval : (A (ψ ξ₀) - g) (ψ η) = 0 := by
    rw [← hP_inner ξ₀ η, hP_zero, inner_zero_left]
  rw [hψ_η, FunLike.coe_sub, Pi.sub_apply, sub_eq_zero] at hzero_eval
  exact hzero_eval

/-- **Brézis's Surjectivity Theorem** (Brézis 1968): on a reflexive, separable real normed space
`V`, every coercive and Brézis-pseudomonotone operator `A : V → StrongDual ℝ V` is surjective onto
`StrongDual ℝ V`. -/
theorem surjective_of_isCoerciveDualOperator_of_isPseudomonotoneOperator
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace.SeparableSpace V]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    {A : V → StrongDual ℝ V} (hcoerc : IsCoerciveDualOperator A)
    (hpseudo : IsPseudomonotoneOperator A) :
    Function.Surjective A := by
  intro g
  let e : ℕ → V := TopologicalSpace.denseSeq V
  have he_dense : DenseRange e := TopologicalSpace.denseRange_denseSeq V
  let Vm : ℕ → Submodule ℝ V := fun m ↦
    Submodule.span ℝ (e '' (Finset.range (m + 1) : Set ℕ))
  have hVm_fd : ∀ m : ℕ, FiniteDimensional ℝ (Vm m) := fun m ↦ by
    have hfin : (e '' (Finset.range (m + 1) : Set ℕ)).Finite :=
      (Finset.finite_toSet (Finset.range (m + 1))).image e
    exact FiniteDimensional.span_of_finite ℝ hfin
  have he_mem : ∀ {k m : ℕ}, k ≤ m → e k ∈ Vm m := fun {k m} hkm ↦
    Submodule.subset_span ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hkm)),
      rfl⟩
  obtain ⟨R, hR, hpos⟩ := hcoerc.exists_sub_const_pos g
  have hgal : ∀ m : ℕ, ∃ u ∈ Vm m, ∀ w ∈ Vm m, A u w = g w := fun m ↦ by
    have := hVm_fd m
    exact exists_galerkin_subspace_eq (Vm m) hpseudo g hR hpos
  choose u hu_mem hu_eq using hgal
  have hu_eval : ∀ m : ℕ, A (u m) (u m) ≤ ‖g‖ * ‖u m‖ := fun m ↦ by
    rw [hu_eq m (u m) (hu_mem m)]
    exact (le_abs_self (g (u m))).trans (Real.norm_eq_abs (g (u m)) ▸ g.le_opNorm (u m))
  have hu_bdd : IsBounded (Set.range u) := hcoerc.isBounded_of_eval_le_mul_norm hu_eval
  obtain ⟨M, hM₀, hM⟩ := hpseudo.isBoundedDualOperator.exists_norm_le_of_isBounded_range hu_bdd
  obtain ⟨u₀, φ, hφ, hu_weak⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
    (TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hu_bdd) (fun m ↦ Set.mem_range_self m)
  let u' : ℕ → V := fun n ↦ u (φ n)
  have hlim_z : ∀ z : V,
      Tendsto (fun n ↦ A (u' n) (u' n - z)) atTop (𝓝 (g (u₀ - z))) := by
    intro z
    rw [Metric.tendsto_nhds]
    intro δ hδ
    set D : ℝ := M + ‖g‖ + 1
    have hD_pos : 0 < D := by positivity
    have hrad : 0 < δ / (3 * D) := div_pos hδ (by positivity)
    obtain ⟨K, hK⟩ := Metric.denseRange_iff.mp he_dense z (δ / (3 * D)) hrad
    rw [dist_eq_norm] at hK
    have hg_weak : Tendsto (fun n ↦ g (u' n - z)) atTop (𝓝 (g (u₀ - z))) := by
      have heval := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_weak) g
      simpa [map_sub] using heval.sub_const (g z)
    have hg_close : ∀ᶠ n in atTop, |g (u' n - z) - g (u₀ - z)| < δ / 3 := by
      simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hg_weak (δ / 3) (by positivity)
    filter_upwards [eventually_ge_atTop K, hg_close] with n hn hg_n
    have hK_le : K ≤ φ n := hn.trans (hφ.id_le n)
    have hdiff_mem : u' n - e K ∈ Vm (φ n) :=
      (Vm (φ n)).sub_mem (hu_mem (φ n)) (he_mem hK_le)
    have hgal_n : A (u' n) (u' n - e K) = g (u' n - e K) :=
      hu_eq (φ n) (u' n - e K) hdiff_mem
    have hsplit₁ : u' n - z = (u' n - e K) + (e K - z) := (sub_add_sub_cancel (u' n) (e K) z).symm
    have hsplit₂ : u' n - e K = (u' n - z) + (z - e K) := (sub_add_sub_cancel (u' n) z (e K)).symm
    have hid : A (u' n) (u' n - z) - g (u₀ - z) =
        (g (u' n - z) - g (u₀ - z)) + g (z - e K) + A (u' n) (e K - z) := by
      conv_lhs => rw [hsplit₁, map_add, hgal_n, hsplit₂, map_add]
      ring
    have hterm₂ : |g (z - e K)| ≤ ‖g‖ * ‖z - e K‖ := by
      rw [← Real.norm_eq_abs]
      exact g.le_opNorm (z - e K)
    have hterm₃ : |A (u' n) (e K - z)| ≤ M * ‖z - e K‖ := by
      rw [← Real.norm_eq_abs]
      calc
        ‖A (u' n) (e K - z)‖ ≤ ‖A (u' n)‖ * ‖e K - z‖ := (A (u' n)).le_opNorm (e K - z)
        _ = ‖A (u' n)‖ * ‖z - e K‖ := by rw [norm_sub_rev]
        _ ≤ M * ‖z - e K‖ := mul_le_mul_of_nonneg_right (hM (φ n)) (norm_nonneg _)
    have hsum_bound : |g (z - e K)| + |A (u' n) (e K - z)| < 2 * (δ / 3) := by
      have hle : |g (z - e K)| + |A (u' n) (e K - z)| ≤ D * ‖z - e K‖ := by
        calc
          |g (z - e K)| + |A (u' n) (e K - z)| ≤ (‖g‖ + M) * ‖z - e K‖ := by linarith
          _ ≤ D * ‖z - e K‖ := mul_le_mul_of_nonneg_right (by dsimp [D]; linarith) (norm_nonneg _)
      have hlt : D * ‖z - e K‖ < D * (δ / (3 * D)) := mul_lt_mul_of_pos_left hK hD_pos
      have hsimp : D * (δ / (3 * D)) = δ / 3 := by
        field_simp [hD_pos.ne']
      linarith
    rw [Real.dist_eq, hid]
    calc
      |(g (u' n - z) - g (u₀ - z)) + g (z - e K) + A (u' n) (e K - z)|
        ≤ |g (u' n - z) - g (u₀ - z)| + |g (z - e K)| + |A (u' n) (e K - z)| := by
          linarith [abs_add_le (g (u' n - z) - g (u₀ - z) + g (z - e K)) (A (u' n) (e K - z)),
            abs_add_le (g (u' n - z) - g (u₀ - z)) (g (z - e K))]
      _ < δ := by linarith
  have hlimsup_u₀ : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, A (u' n) (u' n - u₀) < ε := by
    intro ε hε
    have h0 : Tendsto (fun n ↦ A (u' n) (u' n - u₀)) atTop (𝓝 0) := by
      simpa [sub_self, map_zero] using hlim_z u₀
    exact (tendsto_order.mp h0).2 ε hε
  have hineq : ∀ v : V, A u₀ (u₀ - v) ≤ g (u₀ - v) := by
    intro v
    by_contra! hgt
    set ε : ℝ := (A u₀ (u₀ - v) - g (u₀ - v)) / 2
    have hε_pos : 0 < ε := half_pos (sub_pos.mpr hgt)
    have hev₁ := (isPseudomonotoneOperator_iff_forall_pos.mp hpseudo).2 u' u₀ hu_weak
      hlimsup_u₀ v ε hε_pos
    have hev₂ := (tendsto_order.mp (hlim_z v)).2 (g (u₀ - v) + ε) (lt_add_of_pos_right _ hε_pos)
    obtain ⟨n, hn₁, hn₂⟩ := (hev₁.and hev₂).exists
    dsimp [ε] at hn₁ hn₂
    linarith
  refine ⟨u₀, ContinuousLinearMap.ext fun w ↦ le_antisymm ?_ ?_⟩
  · have h1 := hineq (u₀ - w)
    rwa [sub_sub_cancel] at h1
  · have h2 := hineq (u₀ + w)
    rw [sub_add_cancel_left, map_neg, map_neg, neg_le_neg_iff] at h2
    exact h2

end Surjectivity

/-! ### Hypothesis-sharpness counterexamples on `ℝ` -/

section Sharpness

/-- The zero operator `0 : ℝ → StrongDual ℝ ℝ` is not surjective (`ContinuousLinearMap.id ℝ ℝ` is
not in its range). -/
theorem not_surjective_zero_real :
    ¬ Function.Surjective (0 : ℝ → StrongDual ℝ ℝ) := by
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj (ContinuousLinearMap.id ℝ ℝ)
  have h1 := ContinuousLinearMap.ext_iff.mp hx 1
  simp at h1

/-- Sharpness of `IsCoerciveDualOperator` in Brézis's surjectivity theorem: on the reflexive
separable Banach space `ℝ`, there exists a bounded Brézis-pseudomonotone operator that is not
coercive and not surjective. -/
theorem exists_isPseudomonotoneOperator_not_surjective_real :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ ℝ) ∧
      ∃ A : ℝ → StrongDual ℝ ℝ,
        IsPseudomonotoneOperator A ∧ ¬ IsCoerciveDualOperator A ∧ ¬ Function.Surjective A :=
  ⟨TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional,
    0, isPseudomonotoneOperator_zero, not_isCoerciveDualOperator_zero_real,
    not_surjective_zero_real⟩

/-- `scalarJumpOperator` is not surjective onto `StrongDual ℝ ℝ` (`0` is not in its range). -/
theorem not_surjective_scalarJumpOperator :
    ¬ Function.Surjective scalarJumpOperator := by
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj 0
  have h1 := ContinuousLinearMap.ext_iff.mp hx 1
  rw [scalarJumpOperator_apply, FunLike.coe_zero, Pi.zero_apply, mul_one] at h1
  split_ifs at h1 with hx_pos <;> linarith

/-- Sharpness of `IsPseudomonotoneOperator` in Brézis's surjectivity theorem: on the reflexive
separable Banach space `ℝ`, there exists a bounded coercive dual operator that is not
Brézis-pseudomonotone and not surjective. -/
theorem exists_isCoerciveDualOperator_not_surjective_real :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ ℝ) ∧
      ∃ A : ℝ → StrongDual ℝ ℝ,
        IsBoundedDualOperator A ∧ IsCoerciveDualOperator A ∧
          ¬ IsPseudomonotoneOperator A ∧ ¬ Function.Surjective A :=
  ⟨TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional,
    scalarJumpOperator, isBoundedDualOperator_scalarJumpOperator,
    isCoerciveDualOperator_scalarJumpOperator, not_isPseudomonotoneOperator_scalarJumpOperator,
    not_surjective_scalarJumpOperator⟩

end Sharpness

end NormedSpace
