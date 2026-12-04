/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
public import PaperLib.Analysis.UnboundedOperator.Multiplication
public import Mathlib.Analysis.InnerProductSpace.l2Space

import PaperLib.Analysis.UnboundedOperator.ClosedRange
import PaperLib.Analysis.UnboundedOperator.Deficiency
import PaperLib.Analysis.UnboundedOperator.Friedrichs
import Mathlib.Analysis.PSeries
import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore

/-!
# Nelson's Commutator Theorem

This module formalizes Nelson's commutator criterion for essential self-adjointness of symmetric
unbounded operators (Reed–Simon II, Theorem X.37), together with real-scaling invariance, extension
of relative operator bounds from graph cores, a general lower-semibounded formulation, and
infinite-dimensional non-commuting unbounded and sharpness witnesses on `ℓ²(ℕ)`.

## Main declarations

* `LinearPMap.isSelfAdjoint_real_smul_iff`, `LinearPMap.IsFormalAdjoint.real_smul`,
  `LinearPMap.isEssentiallySelfAdjoint_real_smul_iff`: invariance of self-adjointness, symmetry,
  and essential self-adjointness under nonzero real scaling.
* `LinearPMap.HasCore.domain_le_closure_domRestrict_of_norm_le`: propagation of relative operator
  bounds `‖A x‖ ≤ a * ‖N x‖ + b * ‖x‖` from a core `S` of a closed operator `N` to `N.domain ≤
  (A.domRestrict S).closure.domain`.
* `LinearPMap.isEssentiallySelfAdjoint_domRestrict_of_commutator_bound`,
  `LinearPMap.isEssentiallySelfAdjoint_of_core_commutator_bound`,
  `LinearPMap.isEssentiallySelfAdjoint_of_commutator_bound`,
  `LinearPMap.closure_domRestrict_eq_closure_of_commutator_bound`: Nelson's commutator theorem
  (Reed–Simon Theorem X.37) for self-adjoint comparison operators `N ≥ I`, showing essential
  self-adjointness of symmetric operators on cores of `N` and equality of closures.
* `LinearPMap.isEssentiallySelfAdjoint_domRestrict_of_hasLowerBound_commutator_bound`,
  `LinearPMap.isEssentiallySelfAdjoint_of_hasLowerBound_commutator_bound`,
  `LinearPMap.isEssentiallySelfAdjoint_domRestrict_of_isNonnegative_commutator_bound`: shifted
  Nelson commutator criteria for general lower-semibounded (`HasLowerBound γ`) and nonnegative
  (`IsNonnegative`) self-adjoint comparison operators `N`.
* `LinearPMap.exists_isEssentiallySelfAdjoint_noncommuting_l2`,
  `LinearPMap.exists_not_isEssentiallySelfAdjoint_core_domain_l2`: infinite-dimensional
  non-commuting unbounded positive witness and symmetric core-domain sharpness witness on `ℓ²(ℕ)`.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics II: Fourier Analysis,
  Self-Adjointness*, Academic Press (1975), Section X.5 (Theorem X.37).
* E. Nelson, *Time-ordered operator products of sharp-time quadratic forms*, J. Functional
  Analysis 11 (1972), 211–219.
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Springer (2012), Chapter 9.
-/

@[expose] public section

noncomputable section

open Complex Filter Topology
open scoped InnerProductSpace LinearPMap ComplexConjugate ENNReal

namespace LinearPMap

/-! ### Real scaling invariance -/

section RealScaling

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Symmetry is preserved by real scalar multiplication. -/
theorem IsFormalAdjoint.real_smul {T : H →ₗ.[𝕜] H} (hT : T.IsFormalAdjoint T) (r : ℝ) :
    ((r : 𝕜) • T).IsFormalAdjoint ((r : 𝕜) • T) := fun x y ↦ by
  rw [smul_apply, smul_apply, inner_smul_left, inner_smul_right, RCLike.conj_ofReal]
  congr 1
  exact hT ⟨(x : H), x.2⟩ ⟨(y : H), y.2⟩

variable [CompleteSpace H]

/-- A partial linear map scaled by a nonzero real number is self-adjoint if and only if the
original map is self-adjoint. -/
theorem isSelfAdjoint_real_smul_iff (T : H →ₗ.[𝕜] H) {r : ℝ} (hr : r ≠ 0) :
    IsSelfAdjoint ((r : 𝕜) • T) ↔ IsSelfAdjoint T := by
  have hrk : (r : 𝕜) ≠ 0 := by exact_mod_cast hr
  constructor
  · intro h
    have heq : (r : 𝕜) • T = (r : 𝕜) • T† := by
      simpa only [adjoint_smul T hrk, RCLike.conj_ofReal] using (isSelfAdjoint_def.mp h).symm
    have hdom : T.domain = T†.domain := by
      simpa only [smul_domain] using congrArg LinearPMap.domain heq
    refine isSelfAdjoint_def.mpr (LinearPMap.ext hdom.symm fun x hx hx' ↦ ?_)
    have hval := (LinearPMap.ext_iff.mp heq).2 (x := x) (hf := hx') (hg := hx)
    simp only [smul_apply] at hval
    exact (smul_right_inj hrk).mp hval.symm
  · intro h
    rw [isSelfAdjoint_def, adjoint_smul T hrk, RCLike.conj_ofReal, isSelfAdjoint_def.mp h]

private theorem isEssentiallySelfAdjoint_real_smul_of {T : H →ₗ.[𝕜] H}
    (hT : T.IsEssentiallySelfAdjoint) {r : ℝ} (hr : r ≠ 0) :
    ((r : 𝕜) • T).IsEssentiallySelfAdjoint := by
  have hrk : (r : 𝕜) ≠ 0 := by exact_mod_cast hr
  have hsym : T.IsFormalAdjoint T :=
    hT.isSelfAdjoint_closure.isFormalAdjoint.mono T.le_closure T.le_closure
  have hdense' : Dense (((r : 𝕜) • T).domain : Set H) := by
    simpa only [smul_domain] using hT.dense_domain
  rw [isEssentiallySelfAdjoint_iff_isSelfAdjoint_adjoint hdense' (hsym.real_smul r),
    adjoint_smul T hrk, RCLike.conj_ofReal, isSelfAdjoint_real_smul_iff T† hr]
  exact (isEssentiallySelfAdjoint_iff_isSelfAdjoint_adjoint hT.dense_domain hsym).mp hT

/-- Essential self-adjointness is invariant under nonzero real scalar multiplication. -/
theorem isEssentiallySelfAdjoint_real_smul_iff (T : H →ₗ.[𝕜] H) {r : ℝ} (hr : r ≠ 0) :
    ((r : 𝕜) • T).IsEssentiallySelfAdjoint ↔ T.IsEssentiallySelfAdjoint := by
  refine ⟨fun h ↦ ?_, fun h ↦ isEssentiallySelfAdjoint_real_smul_of h hr⟩
  have hback := isEssentiallySelfAdjoint_real_smul_of h (inv_ne_zero hr)
  have heq : ((r⁻¹ : ℝ) : 𝕜) • ((r : 𝕜) • T) = T := by
    refine LinearPMap.ext (by rw [smul_domain, smul_domain]) fun x hx hx' ↦ ?_
    rw [smul_apply]
    change ((r⁻¹ : ℝ) : 𝕜) • (((r : 𝕜) • T) ⟨x, hx⟩) = T ⟨x, hx'⟩
    rw [smul_apply]
    change ((r⁻¹ : ℝ) : 𝕜) • ((r : 𝕜) • T ⟨x, hx'⟩) = T ⟨x, hx'⟩
    have hinv : ((r⁻¹ : ℝ) : 𝕜) * (r : 𝕜) = 1 := by
      rw [← RCLike.ofReal_mul, inv_mul_cancel₀ hr, RCLike.ofReal_one]
    rw [smul_smul, hinv, one_smul]
  rwa [heq] at hback

end RealScaling

/-! ### Core graph approximation and extension of relative bounds -/

section CoreExtension

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma exists_seq_tendsto_of_hasCore {N : H →ₗ.[ℂ] H} {S : Submodule ℂ H}
    (hNcl : N.IsClosed) (hcore : N.HasCore S) (y : N.domain) :
    ∃ x : ℕ → S,
      Tendsto (fun n ↦ (x n : H)) atTop (𝓝 (y : H)) ∧
      Tendsto (fun n ↦ N ⟨(x n : H), hcore.le_domain (x n).2⟩) atTop (𝓝 (N y)) := by
  have hclosN : (N.domRestrict S).IsClosable := hNcl.isClosable.leIsClosable domRestrict_le
  have hmem_cl : ((y : H), N y) ∈ _root_.closure ((N.domRestrict S).graph : Set (H × H)) := by
    rw [← Submodule.topologicalClosure_coe, hclosN.graph_closure_eq_closure_graph,
      hcore.closure_eq]
    exact N.mem_graph y
  have hex : ∀ n : ℕ, ∃ p ∈ (N.domRestrict S).graph,
      dist ((y : H), N y) p < ((n : ℝ) + 1)⁻¹ :=
    fun n ↦ Metric.mem_closure_iff.mp hmem_cl _ (inv_pos.mpr (by positivity))
  choose p hp_mem hp_dist using hex
  have hp_spec : ∀ n : ℕ, ∃ x : S,
      (p n).1 = (x : H) ∧ (p n).2 = N ⟨(x : H), hcore.le_domain x.2⟩ := fun n ↦ by
    obtain ⟨u, hu1, hu2⟩ := (N.domRestrict S).mem_graph_iff.mp (hp_mem n)
    have huS : (u : H) ∈ S := (Submodule.mem_inf.mp u.2).1
    refine ⟨⟨(u : H), huS⟩, hu1.symm, ?_⟩
    rw [← hu2, domRestrict_apply (x := u) (y := ⟨(u : H), hcore.le_domain huS⟩) rfl]
  choose x hx1 hx2 using hp_spec
  have hp_tend : Tendsto p atTop (𝓝 ((y : H), N y)) :=
    Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
      refine ⟨M, fun n hn ↦ ?_⟩
      rw [dist_comm]
      refine (hp_dist n).trans_le ?_
      have hle : (M : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
      exact (inv_anti₀ (by positivity : (0 : ℝ) < (M : ℝ) + 1) hle).trans
        (by rw [← one_div]; exact hM.le)
  refine ⟨x, ?_, ?_⟩
  · exact (continuous_fst.continuousAt.tendsto.comp hp_tend).congr fun n ↦ hx1 n
  · exact (continuous_snd.continuousAt.tendsto.comp hp_tend).congr fun n ↦ hx2 n

/-- If `S` is a core for a closed densely defined operator `N` and `A` is a symmetric operator
defined on `S` satisfying the relative bound `‖A x‖ ≤ a * ‖N x‖ + b * ‖x‖` on `S`, then
`N.domain` is contained in the domain of `(A.domRestrict S).closure`, and the same relative bound
extends to all of `N.domain`. -/
theorem HasCore.domain_le_closure_domRestrict_of_norm_le {N A : H →ₗ.[ℂ] H} {S : Submodule ℂ H}
    (hNcl : N.IsClosed) (hNd : Dense (N.domain : Set H)) (hcore : N.HasCore S)
    (hSA : S ≤ A.domain) (hAsym : A.IsFormalAdjoint A) {a b : ℝ}
    (hnorm : ∀ x : S,
      ‖A ⟨(x : H), hSA x.2⟩‖ ≤ a * ‖N ⟨(x : H), hcore.le_domain x.2⟩‖ + b * ‖(x : H)‖) :
    ∃ hle : N.domain ≤ (A.domRestrict S).closure.domain,
      ∀ y : N.domain,
        ‖(A.domRestrict S).closure ⟨(y : H), hle y.2⟩‖ ≤ a * ‖N y‖ + b * ‖(y : H)‖ := by
  let A₀ := A.domRestrict S
  have hSdense : Dense (S : Set H) := hcore.dense_of_dense hNcl hNd
  have hA₀dom : A₀.domain = S := by rw [domRestrict_domain, inf_eq_left.mpr hSA]
  have hA₀dense : Dense (A₀.domain : Set H) := by rwa [hA₀dom]
  have hA₀sym : A₀.IsFormalAdjoint A₀ := hAsym.mono domRestrict_le domRestrict_le
  have hA₀clos : A₀.IsClosable := hA₀sym.isClosable hA₀dense
  have hA₁cl : A₀.closure.IsClosed := hA₀clos.closure_isClosed
  have hkey : ∀ y : N.domain, ∃ hy : (y : H) ∈ A₀.closure.domain,
      ‖A₀.closure ⟨(y : H), hy⟩‖ ≤ a * ‖N y‖ + b * ‖(y : H)‖ := by
    intro y
    obtain ⟨x, hx_lim, hNx_lim⟩ := exists_seq_tendsto_of_hasCore hNcl hcore y
    let u : ℕ → A₀.closure.domain := fun n ↦
      ⟨(x n : H), A₀.le_closure.1 (Submodule.mem_inf.mpr ⟨(x n).2, hSA (x n).2⟩)⟩
    have hu_val : ∀ n : ℕ, A₀.closure (u n) = A ⟨(x n : H), hSA (x n).2⟩ := fun n ↦ by
      let x₀ : A₀.domain := ⟨(x n : H), Submodule.mem_inf.mpr ⟨(x n).2, hSA (x n).2⟩⟩
      rw [← A₀.le_closure.2 (x := x₀) (y := u n) rfl]
      exact domRestrict_apply (x := x₀) (y := ⟨(x n : H), hSA (x n).2⟩) rfl
    have hdiff_bd : ∀ m n : ℕ, ‖A₀.closure (u m) - A₀.closure (u n)‖ ≤
        max a 0 * ‖N ⟨(x m : H), hcore.le_domain (x m).2⟩ -
            N ⟨(x n : H), hcore.le_domain (x n).2⟩‖ +
          max b 0 * ‖(x m : H) - (x n : H)‖ := fun m n ↦ by
      have hxm_n : ((x m - x n : S) : H) ∈ S := (x m - x n).2
      rw [hu_val m, hu_val n]
      have hsubA : A ⟨(x m : H), hSA (x m).2⟩ - A ⟨(x n : H), hSA (x n).2⟩ =
          A ⟨((x m - x n : S) : H), hSA hxm_n⟩ := by
        rw [← map_sub]; rfl
      have hsubN : N ⟨(x m : H), hcore.le_domain (x m).2⟩ -
          N ⟨(x n : H), hcore.le_domain (x n).2⟩ =
          N ⟨((x m - x n : S) : H), hcore.le_domain hxm_n⟩ := by
        rw [← map_sub]; rfl
      rw [hsubA, hsubN]
      calc ‖A ⟨((x m - x n : S) : H), hSA hxm_n⟩‖
          ≤ a * ‖N ⟨((x m - x n : S) : H), hcore.le_domain hxm_n⟩‖ +
              b * ‖((x m - x n : S) : H)‖ := hnorm (x m - x n)
        _ ≤ max a 0 * ‖N ⟨((x m - x n : S) : H), hcore.le_domain hxm_n⟩‖ +
              max b 0 * ‖((x m - x n : S) : H)‖ := by
            gcongr <;> exact le_max_left _ _
        _ = _ := rfl
    have hcauchy : CauchySeq (fun n ↦ A₀.closure (u n)) :=
      Metric.cauchySeq_iff.mpr fun ε hε ↦ by
        let M : ℝ := max a 0 + max b 0 + 1
        have hM : 0 < M := by positivity
        have hεM : 0 < ε / M := div_pos hε hM
        obtain ⟨K₁, hK₁⟩ := Metric.cauchySeq_iff.mp hNx_lim.cauchySeq (ε / M) hεM
        obtain ⟨K₂, hK₂⟩ := Metric.cauchySeq_iff.mp hx_lim.cauchySeq (ε / M) hεM
        refine ⟨max K₁ K₂, fun m hm n hn ↦ ?_⟩
        have h1 := hK₁ m ((le_max_left K₁ K₂).trans hm) n ((le_max_left K₁ K₂).trans hn)
        have h2 := hK₂ m ((le_max_right K₁ K₂).trans hm) n ((le_max_right K₁ K₂).trans hn)
        rw [dist_eq_norm] at h1 h2 ⊢
        calc ‖A₀.closure (u m) - A₀.closure (u n)‖
            ≤ max a 0 * ‖N ⟨(x m : H), hcore.le_domain (x m).2⟩ -
                  N ⟨(x n : H), hcore.le_domain (x n).2⟩‖ +
                max b 0 * ‖(x m : H) - (x n : H)‖ := hdiff_bd m n
          _ ≤ max a 0 * (ε / M) + max b 0 * (ε / M) :=
              add_le_add (mul_le_mul_of_nonneg_left h1.le (le_max_right _ _))
                (mul_le_mul_of_nonneg_left h2.le (le_max_right _ _))
          _ < M * (ε / M) := by
              have : (max a 0 + max b 0) * (ε / M) < M * (ε / M) := by
                gcongr; dsimp only [M]; linarith
              linarith
          _ = ε := mul_div_cancel₀ _ hM.ne'
    obtain ⟨z, hz_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
    obtain ⟨hy, hy_eq⟩ := hA₁cl.mem_domain_of_tendsto (fun n ↦ (u n).2) hx_lim hz_lim
    refine ⟨hy, ?_⟩
    have h_lhs : Tendsto (fun n ↦ ‖A ⟨(x n : H), hSA (x n).2⟩‖) atTop (𝓝 ‖z‖) := by
      have h' : Tendsto (fun n ↦ ‖A₀.closure (u n)‖) atTop (𝓝 ‖z‖) := hz_lim.norm
      simpa only [hu_val] using h'
    have h_rhs : Tendsto (fun n ↦ a * ‖N ⟨(x n : H), hcore.le_domain (x n).2⟩‖ + b * ‖(x n : H)‖)
        atTop (𝓝 (a * ‖N y‖ + b * ‖(y : H)‖)) :=
      (hNx_lim.norm.const_mul a).add (hx_lim.norm.const_mul b)
    rw [hy_eq]
    exact le_of_tendsto_of_tendsto h_lhs h_rhs (Eventually.of_forall fun n ↦ hnorm (x n))
  exact ⟨fun y hy ↦ (hkey ⟨y, hy⟩).1, fun y ↦ (hkey y).2⟩

omit [CompleteSpace H] in
private lemma extend_commutator_bound {N A : H →ₗ.[ℂ] H} {S : Submodule ℂ H}
    (hNcl : N.IsClosed) (hcore : N.HasCore S) (hSA : S ≤ A.domain)
    (hle : N.domain ≤ (A.domRestrict S).closure.domain) {a b d : ℝ}
    (hnorm_ext : ∀ y : N.domain,
      ‖(A.domRestrict S).closure ⟨(y : H), hle y.2⟩‖ ≤ a * ‖N y‖ + b * ‖(y : H)‖)
    (hcomm : ∀ x : S,
      ‖⟪A ⟨(x : H), hSA x.2⟩, N ⟨(x : H), hcore.le_domain x.2⟩⟫_ℂ -
        ⟪N ⟨(x : H), hcore.le_domain x.2⟩, A ⟨(x : H), hSA x.2⟩⟫_ℂ‖ ≤
        d * (⟪(x : H), N ⟨(x : H), hcore.le_domain x.2⟩⟫_ℂ).re)
    (y : N.domain) :
    ‖⟪(A.domRestrict S).closure ⟨(y : H), hle y.2⟩, N y⟫_ℂ -
        ⟪N y, (A.domRestrict S).closure ⟨(y : H), hle y.2⟩⟫_ℂ‖ ≤
      d * (⟪(y : H), N y⟫_ℂ).re := by
  let A₀ := A.domRestrict S
  obtain ⟨x, hx_lim, hNx_lim⟩ := exists_seq_tendsto_of_hasCore hNcl hcore y
  have hAx_lim : Tendsto (fun n ↦ A ⟨(x n : H), hSA (x n).2⟩) atTop
      (𝓝 (A₀.closure ⟨(y : H), hle y.2⟩)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim0 : Tendsto (fun n ↦
        max a 0 * ‖N ⟨(x n : H), hcore.le_domain (x n).2⟩ - N y‖ +
          max b 0 * ‖(x n : H) - (y : H)‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ N ⟨(x n : H), hcore.le_domain (x n).2⟩ - N y) atTop (𝓝 0) := by
        simpa [sub_self] using hNx_lim.sub_const (N y)
      have h2 : Tendsto (fun n ↦ (x n : H) - (y : H)) atTop (𝓝 0) := by
        simpa [sub_self] using hx_lim.sub_const (y : H)
      simpa using (h1.norm.const_mul (max a 0)).add (h2.norm.const_mul (max b 0))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim0
    let w : N.domain := ⟨(x n : H), hcore.le_domain (x n).2⟩ - y
    have hAx_eq : A ⟨(x n : H), hSA (x n).2⟩ =
        A₀.closure ⟨(x n : H), hle (hcore.le_domain (x n).2)⟩ := by
      let x₀ : A₀.domain := ⟨(x n : H), Submodule.mem_inf.mpr ⟨(x n).2, hSA (x n).2⟩⟩
      exact (domRestrict_apply (x := x₀) (y := ⟨(x n : H), hSA (x n).2⟩) rfl).symm.trans
        (A₀.le_closure.2 (x := x₀) (y := ⟨(x n : H), hle (hcore.le_domain (x n).2)⟩) rfl)
    have hdiffA : A ⟨(x n : H), hSA (x n).2⟩ - A₀.closure ⟨(y : H), hle y.2⟩ =
        A₀.closure ⟨(w : H), hle w.2⟩ := by
      rw [hAx_eq, ← map_sub]; rfl
    have hdiffN : N w = N ⟨(x n : H), hcore.le_domain (x n).2⟩ - N y := by rw [← map_sub]
    rw [hdiffA]
    calc ‖A₀.closure ⟨(w : H), hle w.2⟩‖
        ≤ a * ‖N w‖ + b * ‖(w : H)‖ := hnorm_ext w
      _ ≤ max a 0 * ‖N ⟨(x n : H), hcore.le_domain (x n).2⟩ - N y‖ +
            max b 0 * ‖(x n : H) - (y : H)‖ := by
          rw [hdiffN, show (w : H) = (x n : H) - (y : H) from rfl]
          gcongr <;> exact le_max_left _ _
  have h_lhs : Tendsto (fun n ↦
      ‖⟪A ⟨(x n : H), hSA (x n).2⟩, N ⟨(x n : H), hcore.le_domain (x n).2⟩⟫_ℂ -
        ⟪N ⟨(x n : H), hcore.le_domain (x n).2⟩, A ⟨(x n : H), hSA (x n).2⟩⟫_ℂ‖)
      atTop (𝓝 ‖⟪A₀.closure ⟨(y : H), hle y.2⟩, N y⟫_ℂ -
        ⟪N y, A₀.closure ⟨(y : H), hle y.2⟩⟫_ℂ‖) :=
    ((hAx_lim.inner hNx_lim).sub (hNx_lim.inner hAx_lim)).norm
  have h_rhs : Tendsto (fun n ↦ d * (⟪(x n : H), N ⟨(x n : H), hcore.le_domain (x n).2⟩⟫_ℂ).re)
      atTop (𝓝 (d * (⟪(y : H), N y⟫_ℂ).re)) :=
    (Complex.continuous_re.continuousAt.tendsto.comp (hx_lim.inner hNx_lim)).const_mul d
  exact le_of_tendsto_of_tendsto h_lhs h_rhs (Eventually.of_forall fun n ↦ hcomm (x n))

end CoreExtension

/-! ### Nelson's Commutator Theorem -/

section NelsonTheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma deficiency_eq_bot_of_commutator_lt_two {N B₁ : H →ₗ.[ℂ] H}
    (hN : IsSelfAdjoint N) (hN_lb : N.HasLowerBound 1) (hB₁d : Dense (B₁.domain : Set H))
    (hle : N.domain ≤ B₁.domain) {d' : ℝ} (hd' : d' < 2)
    (hcomm : ∀ y : N.domain,
      ‖⟪B₁ ⟨(y : H), hle y.2⟩, N y⟫_ℂ - ⟪N y, B₁ ⟨(y : H), hle y.2⟩⟫_ℂ‖ ≤
        d' * (⟪(y : H), N y⟫_ℂ).re)
    {z : ℂ} (hz : z = I ∨ z = -I) :
    B₁.deficiencySubspace z = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro u hu
  obtain ⟨hu_dom, hu_eig⟩ := (mem_deficiencySubspace_iff B₁ z u).mp hu
  have hsurj : Function.Surjective (fun v : N.domain ↦ (0 : ℂ) • (v : H) - N v) :=
    hN.smul_sub_surjective_of_norm_le one_pos fun v ↦ by
      rw [zero_smul, zero_sub, norm_neg, one_mul]
      simpa only [RCLike.ofReal_zero, zero_smul, sub_zero, one_mul] using
        hN_lb.mul_norm_le_norm_sub_smul 0 v
  obtain ⟨v, hv⟩ := hsurj (-u)
  have hNv : N v = u := by
    dsimp only at hv
    rw [zero_smul, zero_sub] at hv
    exact neg_inj.mp hv
  let r : ℝ := (⟪(v : H), N v⟫_ℂ).re
  have hr_lb : ‖(v : H)‖ ^ 2 ≤ r := by simpa only [one_mul, RCLike.re_to_complex] using hN_lb v
  have hr_nonneg : 0 ≤ r := (sq_nonneg _).trans hr_lb
  have hNv_real : ⟪N v, (v : H)⟫_ℂ = (r : ℂ) := by
    have him := hN.isFormalAdjoint.im_inner_self_apply v
    rw [hN.isFormalAdjoint v v]
    exact Complex.ext rfl (by simpa using him)
  let vB : B₁.domain := ⟨(v : H), hle v.2⟩
  have hinner1 : ⟪N v, B₁ vB⟫_ℂ = starRingEnd ℂ z * (r : ℂ) := by
    calc ⟪N v, B₁ vB⟫_ℂ = ⟪u, B₁ vB⟫_ℂ := by rw [hNv]
      _ = ⟪B₁† ⟨u, hu_dom⟩, (vB : H)⟫_ℂ := (adjoint_isFormalAdjoint hB₁d ⟨u, hu_dom⟩ vB).symm
      _ = ⟪z • u, (v : H)⟫_ℂ := by rw [hu_eig]
      _ = starRingEnd ℂ z * ⟪u, (v : H)⟫_ℂ := inner_smul_left _ _ _
      _ = starRingEnd ℂ z * (r : ℂ) := by rw [← hNv, hNv_real]
  have hinner2 : ⟪B₁ vB, N v⟫_ℂ = z * (r : ℂ) := by
    calc ⟪B₁ vB, N v⟫_ℂ = starRingEnd ℂ ⟪N v, B₁ vB⟫_ℂ := (inner_conj_symm _ _).symm
      _ = starRingEnd ℂ (starRingEnd ℂ z * (r : ℂ)) := by rw [hinner1]
      _ = z * (r : ℂ) := by rw [_root_.map_mul, Complex.conj_conj, Complex.conj_ofReal]
  have hdiff_norm : ‖⟪B₁ vB, N v⟫_ℂ - ⟪N v, B₁ vB⟫_ℂ‖ = 2 * r := by
    rw [hinner2, hinner1, ← sub_mul]
    have hcoeff : ‖z - starRingEnd ℂ z‖ = 2 := by
      rcases hz with rfl | rfl
      · simp [Complex.conj_I, show I - (-I) = (2 : ℂ) * I by ring]
      · simp [Complex.conj_I, show (-I) - I = (-2 : ℂ) * I by ring]
    rw [norm_mul, hcoeff, Complex.norm_real, Real.norm_of_nonneg hr_nonneg]
  have hr_zero : r = 0 := by
    have hbd := hcomm v
    change ‖⟪B₁ vB, N v⟫_ℂ - ⟪N v, B₁ vB⟫_ℂ‖ ≤ d' * r at hbd
    rw [hdiff_norm] at hbd
    nlinarith
  have hv_zero : (v : H) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [hr_lb]))
  have hv0 : v = 0 := Subtype.ext hv_zero
  rw [← hNv, hv0, map_zero]

/-- **Nelson's Commutator Theorem on a core (`N ≥ I`).** Let `N` be a self-adjoint operator on a
complex Hilbert space with `N.HasLowerBound 1` and core `S`. If `A` is symmetric on `S` and
satisfies `‖A x‖ ≤ C * ‖N x‖` and `‖⟪A x, N x⟫ - ⟪N x, A x⟫‖ ≤ d * (⟪x, N x⟫).re` for all
`x ∈ S`, then `A.domRestrict S` is essentially self-adjoint. -/
theorem isEssentiallySelfAdjoint_domRestrict_of_commutator_bound {N A : H →ₗ.[ℂ] H}
    {S : Submodule ℂ H} (hN : IsSelfAdjoint N) (hN_lb : N.HasLowerBound 1) (hcore : N.HasCore S)
    (hSA : S ≤ A.domain) (hA : A.IsFormalAdjoint A) {C d : ℝ}
    (hnorm : ∀ x : S, ‖A ⟨(x : H), hSA x.2⟩‖ ≤ C * ‖N ⟨(x : H), hcore.le_domain x.2⟩‖)
    (hcomm : ∀ x : S,
      ‖⟪A ⟨(x : H), hSA x.2⟩, N ⟨(x : H), hcore.le_domain x.2⟩⟫_ℂ -
        ⟪N ⟨(x : H), hcore.le_domain x.2⟩, A ⟨(x : H), hSA x.2⟩⟫_ℂ‖ ≤
        d * (⟪(x : H), N ⟨(x : H), hcore.le_domain x.2⟩⟫_ℂ).re) :
    (A.domRestrict S).IsEssentiallySelfAdjoint := by
  let A₀ := A.domRestrict S
  have hA₀dom : A₀.domain = S := by rw [domRestrict_domain, inf_eq_left.mpr hSA]
  have hSdense : Dense (S : Set H) := hcore.dense_of_dense hN.isClosed hN.dense_domain
  have hA₀dense : Dense (A₀.domain : Set H) := by rwa [hA₀dom]
  let ε : ℝ := (max d 0 + 1)⁻¹
  have hε_pos : 0 < ε := inv_pos.mpr (by positivity)
  let B : H →ₗ.[ℂ] H := (ε : ℂ) • A
  have hSB : S ≤ B.domain := by rwa [smul_domain]
  have hBsym : B.IsFormalAdjoint B := hA.real_smul ε
  have hB_norm : ∀ x : S, ‖B ⟨(x : H), hSB x.2⟩‖ ≤ (ε * C) * ‖N ⟨(x : H), hcore.le_domain x.2⟩‖ +
      0 * ‖(x : H)‖ := fun x ↦ by
    rw [zero_mul, add_zero]
    change ‖((ε : ℂ) • A) ⟨(x : H), hSB x.2⟩‖ ≤ _
    rw [smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hε_pos.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hnorm x) hε_pos.le
  have hB_comm : ∀ x : S,
      ‖⟪B ⟨(x : H), hSB x.2⟩, N ⟨(x : H), hcore.le_domain x.2⟩⟫_ℂ -
        ⟪N ⟨(x : H), hcore.le_domain x.2⟩, B ⟨(x : H), hSB x.2⟩⟫_ℂ‖ ≤
        (ε * d) * (⟪(x : H), N ⟨(x : H), hcore.le_domain x.2⟩⟫_ℂ).re := fun x ↦ by
    change ‖⟪(ε : ℂ) • A ⟨(x : H), hSA x.2⟩, N ⟨(x : H), hcore.le_domain x.2⟩⟫_ℂ -
        ⟪N ⟨(x : H), hcore.le_domain x.2⟩, (ε : ℂ) • A ⟨(x : H), hSA x.2⟩⟫_ℂ‖ ≤ _
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_sub, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hε_pos.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hcomm x) hε_pos.le
  obtain ⟨hle, hnorm_ext⟩ := hcore.domain_le_closure_domRestrict_of_norm_le
    hN.isClosed hN.dense_domain hSB hBsym hB_norm
  have hcomm_ext := extend_commutator_bound hN.isClosed hcore hSB hle hnorm_ext hB_comm
  let B₀ := B.domRestrict S
  let B₁ := B₀.closure
  have hB₀dom : B₀.domain = S := by rw [domRestrict_domain, inf_eq_left.mpr hSB]
  have hB₀dense : Dense (B₀.domain : Set H) := by rwa [hB₀dom]
  have hB₀sym : B₀.IsFormalAdjoint B₀ := hBsym.mono domRestrict_le domRestrict_le
  have hB₀clos : B₀.IsClosable := hB₀sym.isClosable hB₀dense
  have hB₁dense : Dense (B₁.domain : Set H) := dense_closure_domain hB₀dense
  have hB₁sym : B₁.IsFormalAdjoint B₁ := hB₀sym.closure
  have hB₁cl : B₁.IsClosed := hB₀clos.closure_isClosed
  have hεd_lt : ε * d < 2 := by
    have h1 : d ≤ max d 0 := le_max_left _ _
    have h2 : ε * d ≤ ε * max d 0 := mul_le_mul_of_nonneg_left h1 hε_pos.le
    have h3 : ε * max d 0 < 1 := by
      dsimp only [ε]
      rw [inv_mul_lt_iff₀ (by positivity)]
      linarith [le_max_right d 0]
    linarith
  have hplus : B₁.deficiencyPlus = ⊥ :=
    deficiency_eq_bot_of_commutator_lt_two hN hN_lb hB₁dense hle hεd_lt hcomm_ext (Or.inl rfl)
  have hminus : B₁.deficiencyMinus = ⊥ :=
    deficiency_eq_bot_of_commutator_lt_two hN hN_lb hB₁dense hle hεd_lt hcomm_ext (Or.inr rfl)
  have hB₁sa : IsSelfAdjoint B₁ :=
    (isSelfAdjoint_iff_deficiency_eq_bot hB₁dense hB₁sym hB₁cl).mpr ⟨hplus, hminus⟩
  have hB₀esa : B₀.IsEssentiallySelfAdjoint := ⟨hB₀dense, hB₀clos, hB₁sa⟩
  have hB₀eq : B₀ = (ε : ℂ) • A₀ := LinearPMap.ext (by rw [hB₀dom, smul_domain, hA₀dom])
    fun x hx hx' ↦ by
      rw [smul_apply]
      change ((ε : ℂ) • A) ⟨x, hSB (hB₀dom ▸ hx)⟩ = (ε : ℂ) • A ⟨x, hSA (hA₀dom ▸ hx')⟩
      rw [smul_apply]
  exact (isEssentiallySelfAdjoint_real_smul_iff A₀ hε_pos.ne').mp (hB₀eq ▸ hB₀esa)

/-- **Nelson's Commutator Theorem for an operator containing a core of `N` (`N ≥ I`).** Under the
hypotheses of `isEssentiallySelfAdjoint_domRestrict_of_commutator_bound`, `A` itself is
essentially self-adjoint. -/
theorem isEssentiallySelfAdjoint_of_core_commutator_bound {N A : H →ₗ.[ℂ] H} {S : Submodule ℂ H}
    (hN : IsSelfAdjoint N) (hN_lb : N.HasLowerBound 1) (hcore : N.HasCore S)
    (hSA : S ≤ A.domain) (hA : A.IsFormalAdjoint A) {C d : ℝ}
    (hnorm : ∀ x : S, ‖A ⟨(x : H), hSA x.2⟩‖ ≤ C * ‖N ⟨(x : H), hcore.le_domain x.2⟩‖)
    (hcomm : ∀ x : S,
      ‖⟪A ⟨(x : H), hSA x.2⟩, N ⟨(x : H), hcore.le_domain x.2⟩⟫_ℂ -
        ⟪N ⟨(x : H), hcore.le_domain x.2⟩, A ⟨(x : H), hSA x.2⟩⟫_ℂ‖ ≤
        d * (⟪(x : H), N ⟨(x : H), hcore.le_domain x.2⟩⟫_ℂ).re) :
    A.IsEssentiallySelfAdjoint :=
  (isEssentiallySelfAdjoint_domRestrict_of_commutator_bound hN hN_lb hcore hSA hA hnorm hcomm
    ).of_le_of_isFormalAdjoint domRestrict_le hA

/-- **Nelson's Commutator Theorem (Reed–Simon Theorem X.37).** If `N ≥ I` is self-adjoint,
`N.domain ≤ A.domain`, `A` is symmetric, and `‖A x‖ ≤ C * ‖N x‖` and
`‖⟪A x, N x⟫ - ⟪N x, A x⟫‖ ≤ d * (⟪x, N x⟫).re` for all `x ∈ N.domain`, then `A` is essentially
self-adjoint. -/
theorem isEssentiallySelfAdjoint_of_commutator_bound {N A : H →ₗ.[ℂ] H}
    (hN : IsSelfAdjoint N) (hN_lb : N.HasLowerBound 1) (hNA : N.domain ≤ A.domain)
    (hA : A.IsFormalAdjoint A) {C d : ℝ}
    (hnorm : ∀ x : N.domain, ‖A ⟨(x : H), hNA x.2⟩‖ ≤ C * ‖N x‖)
    (hcomm : ∀ x : N.domain,
      ‖⟪A ⟨(x : H), hNA x.2⟩, N x⟫_ℂ - ⟪N x, A ⟨(x : H), hNA x.2⟩⟫_ℂ‖ ≤
        d * (⟪(x : H), N x⟫_ℂ).re) :
    A.IsEssentiallySelfAdjoint := by
  have hcore : N.HasCore N.domain := by
    have hc := N.closureHasCore
    rwa [hN.isClosed.closure_eq] at hc
  exact isEssentiallySelfAdjoint_of_core_commutator_bound hN hN_lb hcore hNA hA hnorm hcomm

/-- Every core `S` of `N` satisfying the hypotheses of Nelson's commutator theorem has the same
operator closure as `A`, i.e. `S` is also a core for `A.closure`. -/
theorem closure_domRestrict_eq_closure_of_commutator_bound {N A : H →ₗ.[ℂ] H} {S : Submodule ℂ H}
    (hN : IsSelfAdjoint N) (hN_lb : N.HasLowerBound 1) (hcore : N.HasCore S)
    (hSA : S ≤ A.domain) (hA : A.IsFormalAdjoint A) {C d : ℝ}
    (hnorm : ∀ x : S, ‖A ⟨(x : H), hSA x.2⟩‖ ≤ C * ‖N ⟨(x : H), hcore.le_domain x.2⟩‖)
    (hcomm : ∀ x : S,
      ‖⟪A ⟨(x : H), hSA x.2⟩, N ⟨(x : H), hcore.le_domain x.2⟩⟫_ℂ -
        ⟪N ⟨(x : H), hcore.le_domain x.2⟩, A ⟨(x : H), hSA x.2⟩⟫_ℂ‖ ≤
        d * (⟪(x : H), N ⟨(x : H), hcore.le_domain x.2⟩⟫_ℂ).re) :
    (A.domRestrict S).closure = A.closure :=
  ((isEssentiallySelfAdjoint_domRestrict_of_commutator_bound hN hN_lb hcore hSA hA hnorm hcomm
    ).closure_eq_of_le_of_isFormalAdjoint domRestrict_le hA).symm

/-- **Shifted Nelson Commutator Theorem for general semibounded operators.** If `N` is
self-adjoint and bounded below by `γ : ℝ` with core `S ≤ A.domain`, `A` is symmetric, and
`‖A x‖ ≤ a * ‖N x‖ + b * ‖x‖` and
`‖⟪A x, N x⟫ - ⟪N x, A x⟫‖ ≤ d * ((⟪x, N x⟫).re + max (1 - γ) 0 * ‖x‖ ^ 2)` on `S`, then
`A.domRestrict S` is essentially self-adjoint. -/
theorem isEssentiallySelfAdjoint_domRestrict_of_hasLowerBound_commutator_bound
    {N A : H →ₗ.[ℂ] H} {S : Submodule ℂ H} {γ : ℝ}
    (hN : IsSelfAdjoint N) (hN_lb : N.HasLowerBound γ) (hcore : N.HasCore S)
    (hSA : S ≤ A.domain) (hA : A.IsFormalAdjoint A) {a b d : ℝ}
    (hnorm : ∀ x : S,
      ‖A ⟨(x : H), hSA x.2⟩‖ ≤ a * ‖N ⟨(x : H), hcore.le_domain x.2⟩‖ + b * ‖(x : H)‖)
    (hcomm : ∀ x : S,
      ‖⟪A ⟨(x : H), hSA x.2⟩, N ⟨(x : H), hcore.le_domain x.2⟩⟫_ℂ -
        ⟪N ⟨(x : H), hcore.le_domain x.2⟩, A ⟨(x : H), hSA x.2⟩⟫_ℂ‖ ≤
        d * ((⟪(x : H), N ⟨(x : H), hcore.le_domain x.2⟩⟫_ℂ).re +
          max (1 - γ) 0 * ‖(x : H)‖ ^ 2)) :
    (A.domRestrict S).IsEssentiallySelfAdjoint := by
  let μ : ℝ := max (1 - γ) 0
  have hμ_nonneg : 0 ≤ μ := le_max_right _ _
  let B : H →L[ℂ] H := (μ : ℂ) • ContinuousLinearMap.id ℂ H
  let N₁ : H →ₗ.[ℂ] H := N + (B : H →ₗ[ℂ] H).toPMap ⊤
  have hBsa : IsSelfAdjoint B := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪(μ : ℂ) • x, y⟫_ℂ = ⟪x, (μ : ℂ) • y⟫_ℂ
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  have hN₁sa : IsSelfAdjoint N₁ := by
    change IsSelfAdjoint (N + (B : H →ₗ[ℂ] H).toPMap ⊤)
    rw [add_toPMap_top_eq_vadd]
    exact isSelfAdjoint_perturb_bounded hN hBsa
  have hN₁dom : N₁.domain = N.domain := by rw [add_domain, LinearMap.toPMap_domain, inf_top_eq]
  have hN₁apply : ∀ y : N₁.domain,
      N₁ y = N ⟨(y : H), hN₁dom ▸ y.2⟩ + (μ : ℂ) • (y : H) := fun y ↦ rfl
  have hN₁lb : N₁.HasLowerBound 1 := fun y ↦ by
    rw [hN₁apply, inner_add_right, inner_smul_right, _root_.map_add]
    have hre_mul : (RCLike.re ((μ : ℂ) * ⟪(y : H), (y : H)⟫_ℂ)) =
        μ * (⟪(y : H), (y : H)⟫_ℂ).re := by
      simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    have hinner : (⟪(y : H), (y : H)⟫_ℂ).re = ‖(y : H)‖ ^ 2 := by
      simpa only [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (y : H)
    have hγ := hN_lb ⟨(y : H), hN₁dom ▸ y.2⟩
    have hge1 : 1 ≤ γ + μ := by dsimp only [μ]; linarith [le_max_left (1 - γ) 0]
    rw [hre_mul, hinner]
    nlinarith [sq_nonneg ‖(y : H)‖, hinner]
  have hN₁core : N₁.HasCore S := by
    refine ⟨hN₁dom.symm ▸ hcore.le_domain, ?_⟩
    have hrest : N₁.domRestrict S = (N.domRestrict S) + (B : H →ₗ[ℂ] H).toPMap ⊤ := by
      refine LinearPMap.ext ?_ fun x hx hx' ↦ ?_
      · rw [domRestrict_domain, hN₁dom, add_domain, domRestrict_domain, LinearMap.toPMap_domain,
          inf_top_eq]
      · rfl
    rw [hrest, closure_add_toPMap_top, hcore.closure_eq]
  have hnorm₁ : ∀ x : S,
      ‖A ⟨(x : H), hSA x.2⟩‖ ≤
        (max a 0 * (1 + μ) + max b 0) * ‖N₁ ⟨(x : H), hN₁core.le_domain x.2⟩‖ := fun x ↦ by
    let x₁ : N₁.domain := ⟨(x : H), hN₁core.le_domain x.2⟩
    have hx_le : ‖(x : H)‖ ≤ ‖N₁ x₁‖ := by
      simpa only [RCLike.ofReal_zero, zero_smul, sub_zero, one_mul] using
        hN₁lb.mul_norm_le_norm_sub_smul 0 x₁
    have hNx_le : ‖N ⟨(x : H), hcore.le_domain x.2⟩‖ ≤ (1 + μ) * ‖N₁ x₁‖ := by
      have heq : N ⟨(x : H), hcore.le_domain x.2⟩ = N₁ x₁ - (μ : ℂ) • (x : H) := by
        rw [hN₁apply x₁, add_sub_cancel_right]
      rw [heq]
      calc ‖N₁ x₁ - (μ : ℂ) • (x : H)‖
          ≤ ‖N₁ x₁‖ + ‖(μ : ℂ) • (x : H)‖ := norm_sub_le _ _
        _ = ‖N₁ x₁‖ + μ * ‖(x : H)‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hμ_nonneg]
        _ ≤ ‖N₁ x₁‖ + μ * ‖N₁ x₁‖ := by gcongr
        _ = (1 + μ) * ‖N₁ x₁‖ := by ring
    calc ‖A ⟨(x : H), hSA x.2⟩‖
        ≤ a * ‖N ⟨(x : H), hcore.le_domain x.2⟩‖ + b * ‖(x : H)‖ := hnorm x
      _ ≤ max a 0 * ‖N ⟨(x : H), hcore.le_domain x.2⟩‖ + max b 0 * ‖(x : H)‖ := by
          gcongr <;> exact le_max_left _ _
      _ ≤ max a 0 * ((1 + μ) * ‖N₁ x₁‖) + max b 0 * ‖N₁ x₁‖ := by
          gcongr
      _ = (max a 0 * (1 + μ) + max b 0) * ‖N₁ x₁‖ := by ring
  have hcomm₁ : ∀ x : S,
      ‖⟪A ⟨(x : H), hSA x.2⟩, N₁ ⟨(x : H), hN₁core.le_domain x.2⟩⟫_ℂ -
        ⟪N₁ ⟨(x : H), hN₁core.le_domain x.2⟩, A ⟨(x : H), hSA x.2⟩⟫_ℂ‖ ≤
        d * (⟪(x : H), N₁ ⟨(x : H), hN₁core.le_domain x.2⟩⟫_ℂ).re := fun x ↦ by
    let x₁ : N₁.domain := ⟨(x : H), hN₁core.le_domain x.2⟩
    let xN : N.domain := ⟨(x : H), hcore.le_domain x.2⟩
    let xA : A.domain := ⟨(x : H), hSA x.2⟩
    have hcancel : ⟪A xA, (μ : ℂ) • (x : H)⟫_ℂ - ⟪(μ : ℂ) • (x : H), A xA⟫_ℂ = 0 := by
      rw [inner_smul_right, inner_smul_left, Complex.conj_ofReal, hA xA xA, sub_self]
    have hdiff : ⟪A xA, N₁ x₁⟫_ℂ - ⟪N₁ x₁, A xA⟫_ℂ = ⟪A xA, N xN⟫_ℂ - ⟪N xN, A xA⟫_ℂ := by
      have hact : N₁ x₁ = N xN + (μ : ℂ) • (x : H) := rfl
      rw [hact, inner_add_right, inner_add_left]
      linear_combination hcancel
    have hrhs : (⟪(x : H), N₁ x₁⟫_ℂ).re = (⟪(x : H), N xN⟫_ℂ).re + μ * ‖(x : H)‖ ^ 2 := by
      have hact : N₁ x₁ = N xN + (μ : ℂ) • (x : H) := rfl
      rw [hact, inner_add_right, inner_smul_right, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hinner : (⟪(x : H), (x : H)⟫_ℂ).re = ‖(x : H)‖ ^ 2 := by
        simpa only [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (x : H)
      rw [hinner]
    rw [hdiff, hrhs]
    exact hcomm x
  exact isEssentiallySelfAdjoint_domRestrict_of_commutator_bound
    hN₁sa hN₁lb hN₁core hSA hA hnorm₁ hcomm₁

/-- Shifted Nelson Commutator Theorem for an operator containing a core of a semibounded
self-adjoint operator `N`. -/
theorem isEssentiallySelfAdjoint_of_hasLowerBound_commutator_bound
    {N A : H →ₗ.[ℂ] H} {S : Submodule ℂ H} {γ : ℝ}
    (hN : IsSelfAdjoint N) (hN_lb : N.HasLowerBound γ) (hcore : N.HasCore S)
    (hSA : S ≤ A.domain) (hA : A.IsFormalAdjoint A) {a b d : ℝ}
    (hnorm : ∀ x : S,
      ‖A ⟨(x : H), hSA x.2⟩‖ ≤ a * ‖N ⟨(x : H), hcore.le_domain x.2⟩‖ + b * ‖(x : H)‖)
    (hcomm : ∀ x : S,
      ‖⟪A ⟨(x : H), hSA x.2⟩, N ⟨(x : H), hcore.le_domain x.2⟩⟫_ℂ -
        ⟪N ⟨(x : H), hcore.le_domain x.2⟩, A ⟨(x : H), hSA x.2⟩⟫_ℂ‖ ≤
        d * ((⟪(x : H), N ⟨(x : H), hcore.le_domain x.2⟩⟫_ℂ).re +
          max (1 - γ) 0 * ‖(x : H)‖ ^ 2)) :
    A.IsEssentiallySelfAdjoint :=
  (isEssentiallySelfAdjoint_domRestrict_of_hasLowerBound_commutator_bound
    hN hN_lb hcore hSA hA hnorm hcomm).of_le_of_isFormalAdjoint domRestrict_le hA

/-- Nelson Commutator Theorem for a nonnegative self-adjoint comparison operator `N ≥ 0`. -/
theorem isEssentiallySelfAdjoint_domRestrict_of_isNonnegative_commutator_bound
    {N A : H →ₗ.[ℂ] H} {S : Submodule ℂ H}
    (hN : IsSelfAdjoint N) (hN_nn : N.IsNonnegative) (hcore : N.HasCore S)
    (hSA : S ≤ A.domain) (hA : A.IsFormalAdjoint A) {a b d : ℝ}
    (hnorm : ∀ x : S,
      ‖A ⟨(x : H), hSA x.2⟩‖ ≤ a * ‖N ⟨(x : H), hcore.le_domain x.2⟩‖ + b * ‖(x : H)‖)
    (hcomm : ∀ x : S,
      ‖⟪A ⟨(x : H), hSA x.2⟩, N ⟨(x : H), hcore.le_domain x.2⟩⟫_ℂ -
        ⟪N ⟨(x : H), hcore.le_domain x.2⟩, A ⟨(x : H), hSA x.2⟩⟫_ℂ‖ ≤
        d * ((⟪(x : H), N ⟨(x : H), hcore.le_domain x.2⟩⟫_ℂ).re + ‖(x : H)‖ ^ 2)) :
    (A.domRestrict S).IsEssentiallySelfAdjoint :=
  isEssentiallySelfAdjoint_domRestrict_of_hasLowerBound_commutator_bound
    hN hN_nn hcore hSA hA hnorm (by simpa [sub_zero] using hcomm)

end NelsonTheorem

/-! ### Infinite-dimensional non-commuting and sharpness witnesses on `ℓ²(ℕ)` -/

section Witnesses

private abbrev SeqHilbert : Type := lp (fun _ : ℕ ↦ ℂ) 2

private noncomputable def finSuppSeq : Submodule ℂ SeqHilbert where
  carrier := {x : SeqHilbert | Set.Finite {n : ℕ | x n ≠ 0}}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    refine (hx.union hy).subset fun n hn ↦ ?_
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
    exact hn (by simp [hnot.1, hnot.2])
  smul_mem' c {x} hx := hx.subset fun n hn h0 ↦ hn (by simp [h0])

private lemma single_mem_finSuppSeq (n : ℕ) (a : ℂ) :
    lp.single (E := fun _ : ℕ ↦ ℂ) 2 n a ∈ finSuppSeq := by
  refine (Set.finite_singleton n).subset fun m hm ↦ ?_
  simp only [Set.mem_ofPred_eq, lp.single_apply, Set.mem_singleton_iff] at hm ⊢
  by_contra hmn
  exact hm (by simp [hmn])

private lemma finSuppSeq_cutoff (x : finSuppSeq) :
    ∃ K : ℕ, ∀ n : ℕ, K ≤ n → (x : SeqHilbert) n = 0 := by
  classical
  refine ⟨x.2.toFinset.sup _root_.id + 1, fun n hn ↦ ?_⟩
  by_contra hne
  have hmem : n ∈ x.2.toFinset := x.2.mem_toFinset.mpr hne
  have hle : n ≤ x.2.toFinset.sup _root_.id := Finset.le_sup (f := _root_.id) hmem
  omega

private lemma inner_eq_sum_range_of_cutoff {u : SeqHilbert} {K : ℕ}
    (hu : ∀ n : ℕ, K ≤ n → u n = 0) (w : SeqHilbert) :
    ⟪w, u⟫_ℂ = ∑ n ∈ Finset.range K, u n * starRingEnd ℂ (w n) := by
  rw [lp.inner_eq_tsum]
  refine tsum_eq_sum fun n hn ↦ ?_
  rw [Finset.mem_range, not_lt] at hn
  rw [RCLike.inner_apply, hu n hn, zero_mul]

private lemma norm_sq_eq_sum_range_of_cutoff {u : SeqHilbert} {K : ℕ}
    (hu : ∀ n : ℕ, K ≤ n → u n = 0) :
    ‖u‖ ^ 2 = ∑ n ∈ Finset.range K, ‖u n‖ ^ 2 := by
  have hre : ‖u‖ ^ 2 = (⟪u, u⟫_ℂ).re := by
    simpa only [RCLike.re_to_complex] using (inner_self_eq_norm_sq (𝕜 := ℂ) u).symm
  rw [hre, inner_eq_sum_range_of_cutoff hu u, ← Complex.reCLM_apply, _root_.map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Complex.reCLM_apply, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma mem_lpDiagonal_hasCore_finSuppSeq (Λ : ℕ → ℂ) :
    (MeasureTheory.lpDiagonalOp Λ).HasCore finSuppSeq := by
  classical
  have hle : finSuppSeq ≤ (MeasureTheory.lpDiagonalOp Λ).domain := by
    intro x hx
    rw [MeasureTheory.lpDiagonalOp_domain, MeasureTheory.mem_lpDiagonalOpDomain_iff_summable]
    refine summable_of_ne_finset_zero (s := hx.toFinset) fun n hn ↦ ?_
    have hxn : x n = 0 := by_contra fun h0 ↦ hn (hx.mem_toFinset.mpr h0)
    simp [hxn]
  refine ((MeasureTheory.lpDiagonalOp_isClosed Λ).hasCore_iff_graph_subset_closure hle).mpr ?_
  rintro ⟨y0, z0⟩ hyz
  obtain ⟨y, rfl, rfl⟩ := (MeasureTheory.lpDiagonalOp Λ).mem_graph_iff.mp hyz
  let z : SeqHilbert := MeasureTheory.lpDiagonalOp Λ y
  have hy_sum := lp.hasSum_single (E := fun _ : ℕ ↦ ℂ) (p := 2) (by norm_num) (y : SeqHilbert)
  have hz_sum := lp.hasSum_single (E := fun _ : ℕ ↦ ℂ) (p := 2) (by norm_num) z
  have hpair_tend : Tendsto (fun N : ℕ ↦
      (∑ n ∈ Finset.range N, lp.single (E := fun _ : ℕ ↦ ℂ) 2 n ((y : SeqHilbert) n),
       ∑ n ∈ Finset.range N, lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (z n)))
      atTop (𝓝 ((y : SeqHilbert), z)) :=
    (hy_sum.tendsto_sum_nat).prodMk_nhds (hz_sum.tendsto_sum_nat)
  refine mem_closure_of_tendsto hpair_tend (Eventually.of_forall fun N ↦ ?_)
  let xN_val : SeqHilbert :=
    ∑ n ∈ Finset.range N, lp.single (E := fun _ : ℕ ↦ ℂ) 2 n ((y : SeqHilbert) n)
  have hxN_fin : xN_val ∈ finSuppSeq :=
    Submodule.sum_mem _ fun n _ ↦ single_mem_finSuppSeq n ((y : SeqHilbert) n)
  have hxN_dom : xN_val ∈ ((MeasureTheory.lpDiagonalOp Λ).domRestrict finSuppSeq).domain :=
    Submodule.mem_inf.mpr ⟨hxN_fin, hle hxN_fin⟩
  have hval : ((MeasureTheory.lpDiagonalOp Λ).domRestrict finSuppSeq) ⟨xN_val, hxN_dom⟩ =
      ∑ n ∈ Finset.range N, lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (z n) := by
    apply lp.ext; funext k
    change Λ k * (∑ n ∈ Finset.range N,
      lp.single (E := fun _ : ℕ ↦ ℂ) 2 n ((y : SeqHilbert) n)) k = _
    rw [lp.coeFn_sum, lp.coeFn_sum, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [lp.single_apply, Pi.single_apply]
    split_ifs with h
    · subst h; rfl
    · simp
  exact hval ▸ ((MeasureTheory.lpDiagonalOp Λ).domRestrict finSuppSeq).mem_graph ⟨xN_val, hxN_dom⟩

private def jacobiFun (c : ℕ → ℝ) (x : SeqHilbert) : ℕ → ℂ := fun n ↦
  (c n : ℂ) * x (n + 1) + if 0 < n then (c (n - 1) : ℂ) * x (n - 1) else 0

private lemma jacobiFun_finite_support (c : ℕ → ℝ) (x : finSuppSeq) :
    Set.Finite {n : ℕ | jacobiFun c (x : SeqHilbert) n ≠ 0} := by
  have hplus : Set.Finite {n : ℕ | (x : SeqHilbert) (n + 1) ≠ 0} :=
    (x.2.preimage (Nat.succ_injective.injOn)).subset fun _ h ↦ h
  have hminus : Set.Finite {n : ℕ | 0 < n ∧ (x : SeqHilbert) (n - 1) ≠ 0} := by
    refine (x.2.image Nat.succ).subset fun n hn ↦ ?_
    exact ⟨n - 1, hn.2, Nat.succ_pred_eq_of_pos hn.1⟩
  refine (hplus.union hminus).subset fun n hn ↦ ?_
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_not] at hnot
  refine hn ?_
  dsimp only [jacobiFun]
  rw [hnot.1, mul_zero, zero_add]
  split_ifs with hpos
  · rw [hnot.2 hpos, mul_zero]
  · rfl

private lemma jacobiFun_mem_ℓp (c : ℕ → ℝ) (x : finSuppSeq) :
    Memℓp (jacobiFun c (x : SeqHilbert)) 2 := by
  classical
  have hfin := jacobiFun_finite_support c x
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  exact summable_of_ne_finset_zero (s := hfin.toFinset) fun n hn ↦ by
    have h0 : jacobiFun c (x : SeqHilbert) n = 0 :=
      by_contra fun hne ↦ hn (hfin.mem_toFinset.mpr hne)
    simp [h0]

private noncomputable def jacobiFinSupp (c : ℕ → ℝ) : SeqHilbert →ₗ.[ℂ] SeqHilbert where
  domain := finSuppSeq
  toFun :=
    { toFun := fun x ↦ ⟨jacobiFun c (x : SeqHilbert), jacobiFun_mem_ℓp c x⟩
      map_add' := fun x y ↦ lp.ext <| funext fun n ↦ by
        change jacobiFun c ((x : SeqHilbert) + (y : SeqHilbert)) n =
          jacobiFun c (x : SeqHilbert) n + jacobiFun c (y : SeqHilbert) n
        dsimp only [jacobiFun]
        simp only [lp.coeFn_add, Pi.add_apply]
        split_ifs <;> ring
      map_smul' := fun r x ↦ lp.ext <| funext fun n ↦ by
        change jacobiFun c (r • (x : SeqHilbert)) n = r * jacobiFun c (x : SeqHilbert) n
        dsimp only [jacobiFun]
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> ring }

private lemma jacobiFinSupp_cutoff (c : ℕ → ℝ) (x : finSuppSeq) {K : ℕ}
    (hx : ∀ n : ℕ, K ≤ n → (x : SeqHilbert) n = 0) (n : ℕ) (hn : K + 1 ≤ n) :
    jacobiFinSupp c x n = 0 := by
  change jacobiFun c (x : SeqHilbert) n = 0
  dsimp only [jacobiFun]
  rw [hx (n + 1) (by omega), mul_zero, zero_add]
  split_ifs with hpos
  · rw [hx (n - 1) (by omega), mul_zero]
  · rfl

private lemma inner_jacobiFinSupp_sum_range (c : ℕ → ℝ) (w : SeqHilbert) (x : finSuppSeq) {K : ℕ}
    (hx : ∀ n : ℕ, K ≤ n → (x : SeqHilbert) n = 0) :
    ⟪w, jacobiFinSupp c x⟫_ℂ =
      ∑ k ∈ Finset.range K, (x : SeqHilbert) k *
        ((c k : ℂ) * starRingEnd ℂ (w (k + 1)) +
          if 0 < k then (c (k - 1) : ℂ) * starRingEnd ℂ (w (k - 1)) else 0) := by
  rw [inner_eq_sum_range_of_cutoff (K := K + 1) (jacobiFinSupp_cutoff c x hx) w]
  have hterm : ∀ n ∈ Finset.range (K + 1),
      jacobiFinSupp c x n * starRingEnd ℂ (w n) =
        ((c n : ℂ) * (x : SeqHilbert) (n + 1) * starRingEnd ℂ (w n)) +
          (if 0 < n then (c (n - 1) : ℂ) * (x : SeqHilbert) (n - 1) * starRingEnd ℂ (w n) else 0) :=
    fun n _ ↦ by
      change jacobiFun c (x : SeqHilbert) n * starRingEnd ℂ (w n) = _
      dsimp only [jacobiFun]
      split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have h1 : ∑ n ∈ Finset.range (K + 1), (c n : ℂ) * (x : SeqHilbert) (n + 1) * starRingEnd ℂ (w n) =
      ∑ k ∈ Finset.range K,
        if 0 < k then (x : SeqHilbert) k * ((c (k - 1) : ℂ) * starRingEnd ℂ (w (k - 1)))
        else 0 := by
    have hpad : (∑ k ∈ Finset.range K,
          if 0 < k then (x : SeqHilbert) k * ((c (k - 1) : ℂ) * starRingEnd ℂ (w (k - 1)))
          else 0) =
        ∑ k ∈ Finset.range (K + 1),
          if 0 < k then (x : SeqHilbert) k * ((c (k - 1) : ℂ) * starRingEnd ℂ (w (k - 1)))
          else 0 := by
      rw [Finset.sum_range_succ, hx K le_rfl]
      simp
    rw [Finset.sum_range_succ, hx (K + 1) (by omega), mul_zero, zero_mul, add_zero, hpad,
      Finset.sum_range_succ']
    simp only [Nat.not_lt_zero, ↓reduceIte, add_zero]
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).symm
    simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel]
    ring
  have h2 : ∑ n ∈ Finset.range (K + 1),
        (if 0 < n then (c (n - 1) : ℂ) * (x : SeqHilbert) (n - 1) * starRingEnd ℂ (w n) else 0) =
      ∑ k ∈ Finset.range K, (x : SeqHilbert) k * ((c k : ℂ) * starRingEnd ℂ (w (k + 1))) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.not_lt_zero, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel]
    ring
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> ring

private lemma jacobiFinSupp_isFormalAdjoint (c : ℕ → ℝ) :
    (jacobiFinSupp c).IsFormalAdjoint (jacobiFinSupp c) := fun x y ↦ by
  obtain ⟨Kx, hKx⟩ := finSuppSeq_cutoff x
  obtain ⟨Ky, hKy⟩ := finSuppSeq_cutoff y
  let K : ℕ := max Kx Ky
  have hx : ∀ n, K ≤ n → (x : SeqHilbert) n = 0 := fun n hn ↦ hKx n ((le_max_left _ _).trans hn)
  have hy : ∀ n, K ≤ n → (y : SeqHilbert) n = 0 := fun n hn ↦ hKy n ((le_max_right _ _).trans hn)
  have hxy : ⟪(y : SeqHilbert), jacobiFinSupp c x⟫_ℂ = ⟪jacobiFinSupp c y, (x : SeqHilbert)⟫_ℂ := by
    rw [inner_jacobiFinSupp_sum_range c y x hx]
    have hRHS : ⟪jacobiFinSupp c y, (x : SeqHilbert)⟫_ℂ =
        ∑ k ∈ Finset.range K, (x : SeqHilbert) k * starRingEnd ℂ (jacobiFinSupp c y k) :=
      inner_eq_sum_range_of_cutoff hx (jacobiFinSupp c y)
    rw [hRHS]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    change _ = starRingEnd ℂ (jacobiFun c (y : SeqHilbert) k)
    dsimp only [jacobiFun]
    split_ifs <;> simp only [_root_.map_add, _root_.map_mul, Complex.conj_ofReal, _root_.map_zero]
  rw [← inner_conj_symm (jacobiFinSupp c x) y, hxy, inner_conj_symm]

private lemma lpDiagonalOp_succ_isSelfAdjoint :
    IsSelfAdjoint (MeasureTheory.lpDiagonalOp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ))) :=
  (MeasureTheory.isSelfAdjoint_lpDiagonalOp_iff _).mpr fun n ↦ by
    rw [← Complex.ofReal_natCast]
    exact Complex.ofReal_im _

private lemma lpDiagonalOp_succ_isLowerBound_one :
    (MeasureTheory.lpDiagonalOp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ))).HasLowerBound 1 := fun y ↦ by
  let N := MeasureTheory.lpDiagonalOp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ))
  have hs1 : Summable fun n : ℕ ↦ ⟪(y : SeqHilbert) n, (y : SeqHilbert) n⟫_ℂ :=
    lp.summable_inner (y : SeqHilbert) (y : SeqHilbert)
  have hs2 : Summable fun n : ℕ ↦ ⟪(y : SeqHilbert) n, N y n⟫_ℂ :=
    lp.summable_inner (y : SeqHilbert) (N y)
  have h1 : ‖(y : SeqHilbert)‖ ^ 2 = ∑' n : ℕ, (⟪(y : SeqHilbert) n, (y : SeqHilbert) n⟫_ℂ).re := by
    have hre : ‖(y : SeqHilbert)‖ ^ 2 = (⟪(y : SeqHilbert), (y : SeqHilbert)⟫_ℂ).re := by
      simpa only [RCLike.re_to_complex] using (inner_self_eq_norm_sq (𝕜 := ℂ) (y : SeqHilbert)).symm
    rw [hre, lp.inner_eq_tsum, Complex.re_tsum hs1]
  have h2 : (⟪(y : SeqHilbert), N y⟫_ℂ).re = ∑' n : ℕ, (⟪(y : SeqHilbert) n, N y n⟫_ℂ).re := by
    rw [lp.inner_eq_tsum, Complex.re_tsum hs2]
  rw [one_mul, RCLike.re_to_complex, h1, h2]
  refine (Complex.reCLM.summable hs1).tsum_le_tsum (fun n ↦ ?_) (Complex.reCLM.summable hs2)
  have hN_apply : (N y : SeqHilbert) n = ((n + 1 : ℕ) : ℂ) * (y : SeqHilbert) n := rfl
  rw [hN_apply, RCLike.inner_apply, RCLike.inner_apply, Complex.mul_conj', mul_assoc,
    Complex.mul_conj', ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re, Complex.ofReal_re]
  exact le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast Nat.succ_pos n)

private lemma dense_finSuppSeq : Dense (finSuppSeq : Set SeqHilbert) :=
  (mem_lpDiagonal_hasCore_finSuppSeq (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ))).dense_of_dense
    (MeasureTheory.lpDiagonalOp_isClosed _) (MeasureTheory.lpDiagonalOp_denseDomain _)

private lemma norm_sq_lpDiagonalOp_succ_cutoff (x : finSuppSeq) {K : ℕ}
    (hKx : ∀ n, K ≤ n → (x : SeqHilbert) n = 0) :
    ‖MeasureTheory.lpDiagonalOp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ))
        ⟨(x : SeqHilbert), (mem_lpDiagonal_hasCore_finSuppSeq _).le_domain x.2⟩‖ ^ 2 =
      ∑ n ∈ Finset.range K, (n + 1 : ℝ) ^ 2 * ‖(x : SeqHilbert) n‖ ^ 2 := by
  let N := MeasureTheory.lpDiagonalOp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ))
  have hcore := mem_lpDiagonal_hasCore_finSuppSeq (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ))
  have hcutoff : ∀ n, K ≤ n → (N ⟨(x : SeqHilbert), hcore.le_domain x.2⟩ : SeqHilbert) n = 0 :=
    fun n hn ↦ by
      change ((n + 1 : ℕ) : ℂ) * (x : SeqHilbert) n = 0
      rw [hKx n hn, mul_zero]
  rw [norm_sq_eq_sum_range_of_cutoff hcutoff]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  change ‖((n + 1 : ℕ) : ℂ) * (x : SeqHilbert) n‖ ^ 2 = _
  rw [norm_mul, mul_pow, ← Complex.ofReal_natCast, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  push_cast
  rfl

private lemma jacobiFinSupp_succ_norm_le (x : finSuppSeq) :
    ‖jacobiFinSupp (fun n ↦ (n + 1 : ℝ)) x‖ ≤
      2 * ‖MeasureTheory.lpDiagonalOp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ))
        ⟨(x : SeqHilbert), (mem_lpDiagonal_hasCore_finSuppSeq _).le_domain x.2⟩‖ := by
  let c : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)
  let N := MeasureTheory.lpDiagonalOp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ))
  have hcore := mem_lpDiagonal_hasCore_finSuppSeq (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ))
  obtain ⟨K, hKx⟩ := finSuppSeq_cutoff x
  have hsq : ‖jacobiFinSupp c x‖ ^ 2 ≤
      (2 * ‖N ⟨(x : SeqHilbert), hcore.le_domain x.2⟩‖) ^ 2 := by
    have hAx_sq : ‖jacobiFinSupp c x‖ ^ 2 =
        ∑ n ∈ Finset.range (K + 1), ‖(jacobiFinSupp c x : SeqHilbert) n‖ ^ 2 :=
      norm_sq_eq_sum_range_of_cutoff (jacobiFinSupp_cutoff c x hKx)
    have hterm : ∀ n ∈ Finset.range (K + 1),
        ‖(jacobiFinSupp c x : SeqHilbert) n‖ ^ 2 ≤
          2 * ((c n) ^ 2 * ‖(x : SeqHilbert) (n + 1)‖ ^ 2) +
            2 * (if 0 < n then (c (n - 1)) ^ 2 * ‖(x : SeqHilbert) (n - 1)‖ ^ 2 else 0) := by
      intro n _
      change ‖jacobiFun c (x : SeqHilbert) n‖ ^ 2 ≤ _
      dsimp only [jacobiFun]
      let u : ℝ := ‖(c n : ℂ) * (x : SeqHilbert) (n + 1)‖
      let v : ℝ := ‖if 0 < n then (c (n - 1) : ℂ) * (x : SeqHilbert) (n - 1) else 0‖
      have hsq1 : ‖(c n : ℂ) * (x : SeqHilbert) (n + 1) +
          (if 0 < n then (c (n - 1) : ℂ) * (x : SeqHilbert) (n - 1) else 0)‖ ^ 2 ≤
          2 * u ^ 2 + 2 * v ^ 2 := by
        have h1 : ‖(c n : ℂ) * (x : SeqHilbert) (n + 1) +
            (if 0 < n then (c (n - 1) : ℂ) * (x : SeqHilbert) (n - 1) else 0)‖ ^ 2 ≤
            (u + v) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
        nlinarith [sq_nonneg (u - v)]
      have hu : u ^ 2 = (c n) ^ 2 * ‖(x : SeqHilbert) (n + 1)‖ ^ 2 := by
        dsimp only [u]
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by dsimp [c]; positivity)]
      have hv : v ^ 2 = if 0 < n then (c (n - 1)) ^ 2 * ‖(x : SeqHilbert) (n - 1)‖ ^ 2 else 0 := by
        dsimp only [v]
        split_ifs with hn
        · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by dsimp [c]; positivity)]
        · simp
      linarith [hsq1, hu, hv]
    have h1 : ∑ n ∈ Finset.range (K + 1), (c n) ^ 2 * ‖(x : SeqHilbert) (n + 1)‖ ^ 2 ≤
        ‖N ⟨(x : SeqHilbert), hcore.le_domain x.2⟩‖ ^ 2 := by
      rw [Finset.sum_range_succ, hKx (K + 1) (by omega), norm_zero, zero_pow two_ne_zero,
        mul_zero, add_zero, norm_sq_lpDiagonalOp_succ_cutoff x hKx]
      calc ∑ n ∈ Finset.range K, (c n) ^ 2 * ‖(x : SeqHilbert) (n + 1)‖ ^ 2
          ≤ ∑ n ∈ Finset.range K, (n + 1 + 1 : ℝ) ^ 2 * ‖(x : SeqHilbert) (n + 1)‖ ^ 2 := by
            refine Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            exact pow_le_pow_left₀ (by dsimp [c]; positivity) (by dsimp [c]; linarith) 2
        _ ≤ 1 ^ 2 * ‖(x : SeqHilbert) 0‖ ^ 2 +
              ∑ n ∈ Finset.range K, (n + 1 + 1 : ℝ) ^ 2 * ‖(x : SeqHilbert) (n + 1)‖ ^ 2 :=
            le_add_of_nonneg_left (by positivity)
        _ = ∑ k ∈ Finset.range (K + 1), (k + 1 : ℝ) ^ 2 * ‖(x : SeqHilbert) k‖ ^ 2 := by
            symm
            rw [Finset.sum_range_succ', add_comm]
            congr 1
            · simp
            · refine Finset.sum_congr rfl fun n _ ↦ ?_
              push_cast; ring
        _ = ∑ k ∈ Finset.range K, (k + 1 : ℝ) ^ 2 * ‖(x : SeqHilbert) k‖ ^ 2 := by
            rw [Finset.sum_range_succ, hKx K le_rfl, norm_zero, zero_pow two_ne_zero, mul_zero,
              add_zero]
    have h2 : ∑ n ∈ Finset.range (K + 1),
          (if 0 < n then (c (n - 1)) ^ 2 * ‖(x : SeqHilbert) (n - 1)‖ ^ 2 else 0) =
        ‖N ⟨(x : SeqHilbert), hcore.le_domain x.2⟩‖ ^ 2 := by
      rw [Finset.sum_range_succ', norm_sq_lpDiagonalOp_succ_cutoff x hKx]
      simp only [Nat.not_lt_zero, ↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel]
      rfl
    calc ‖jacobiFinSupp c x‖ ^ 2
        = ∑ n ∈ Finset.range (K + 1), ‖(jacobiFinSupp c x : SeqHilbert) n‖ ^ 2 := hAx_sq
      _ ≤ ∑ n ∈ Finset.range (K + 1),
            (2 * ((c n) ^ 2 * ‖(x : SeqHilbert) (n + 1)‖ ^ 2) +
              2 * (if 0 < n then (c (n - 1)) ^ 2 * ‖(x : SeqHilbert) (n - 1)‖ ^ 2 else 0)) :=
          Finset.sum_le_sum hterm
      _ = 2 * (∑ n ∈ Finset.range (K + 1), (c n) ^ 2 * ‖(x : SeqHilbert) (n + 1)‖ ^ 2) +
            2 * (∑ n ∈ Finset.range (K + 1),
              (if 0 < n then (c (n - 1)) ^ 2 * ‖(x : SeqHilbert) (n - 1)‖ ^ 2 else 0)) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 2 * ‖N ⟨(x : SeqHilbert), hcore.le_domain x.2⟩‖ ^ 2 +
            2 * ‖N ⟨(x : SeqHilbert), hcore.le_domain x.2⟩‖ ^ 2 := by
          gcongr
          exact h2.le
      _ = (2 * ‖N ⟨(x : SeqHilbert), hcore.le_domain x.2⟩‖) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma jacobiFinSupp_succ_commutator_le (x : finSuppSeq) :
    ‖⟪jacobiFinSupp (fun n ↦ (n + 1 : ℝ)) x,
        MeasureTheory.lpDiagonalOp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ))
          ⟨(x : SeqHilbert), (mem_lpDiagonal_hasCore_finSuppSeq _).le_domain x.2⟩⟫_ℂ -
      ⟪MeasureTheory.lpDiagonalOp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ))
          ⟨(x : SeqHilbert), (mem_lpDiagonal_hasCore_finSuppSeq _).le_domain x.2⟩,
        jacobiFinSupp (fun n ↦ (n + 1 : ℝ)) x⟫_ℂ‖ ≤
      2 * (⟪(x : SeqHilbert),
        MeasureTheory.lpDiagonalOp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ))
          ⟨(x : SeqHilbert), (mem_lpDiagonal_hasCore_finSuppSeq _).le_domain x.2⟩⟫_ℂ).re := by
  let c : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)
  let N := MeasureTheory.lpDiagonalOp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ))
  have hcore := mem_lpDiagonal_hasCore_finSuppSeq (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ))
  obtain ⟨K, hKx⟩ := finSuppSeq_cutoff x
  let w : SeqHilbert := N ⟨(x : SeqHilbert), hcore.le_domain x.2⟩
  have hw_val : ∀ k : ℕ, w k = ((k + 1 : ℕ) : ℂ) * (x : SeqHilbert) k := fun _ ↦ rfl
  have hNx_re : (⟪(x : SeqHilbert), w⟫_ℂ).re =
      ∑ k ∈ Finset.range K, (k + 1 : ℝ) * ‖(x : SeqHilbert) k‖ ^ 2 := by
    have hw_cut : ∀ n, K ≤ n → w n = 0 := fun n hn ↦ by rw [hw_val, hKx n hn, mul_zero]
    rw [inner_eq_sum_range_of_cutoff hw_cut (x : SeqHilbert), ← Complex.reCLM_apply, _root_.map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.reCLM_apply, hw_val, mul_assoc, Complex.mul_conj', ← Complex.ofReal_natCast,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    push_cast; rfl
  have hNA_inner : ⟪w, jacobiFinSupp c x⟫_ℂ =
      ∑ k ∈ Finset.range K,
        ((k + 1 : ℂ) * (k + 2 : ℂ) * (x : SeqHilbert) k *
            starRingEnd ℂ ((x : SeqHilbert) (k + 1)) +
          (k + 1 : ℂ) ^ 2 * (x : SeqHilbert) (k + 1) *
            starRingEnd ℂ ((x : SeqHilbert) k)) := by
    rw [inner_jacobiFinSupp_sum_range c w x hKx]
    have hterm_split : ∀ k ∈ Finset.range K,
        (x : SeqHilbert) k * ((c k : ℂ) * starRingEnd ℂ (w (k + 1)) +
          if 0 < k then (c (k - 1) : ℂ) * starRingEnd ℂ (w (k - 1)) else 0) =
          ((k + 1 : ℂ) * (k + 2 : ℂ) * (x : SeqHilbert) k *
              starRingEnd ℂ ((x : SeqHilbert) (k + 1))) +
            (if 0 < k then (k : ℂ) ^ 2 * (x : SeqHilbert) k *
              starRingEnd ℂ ((x : SeqHilbert) (k - 1)) else 0) := fun k _ ↦ by
      rw [hw_val (k + 1)]
      have hc1 : (c k : ℂ) = (k + 1 : ℂ) := by dsimp [c]; push_cast; rfl
      have hw1 : starRingEnd ℂ (((k + 1 + 1 : ℕ) : ℂ) * (x : SeqHilbert) (k + 1)) =
          (k + 2 : ℂ) * starRingEnd ℂ ((x : SeqHilbert) (k + 1)) := by
        rw [_root_.map_mul, Complex.conj_natCast]
        push_cast; ring
      rw [hc1, hw1]
      split_ifs with hk
      · have hnat : k - 1 + 1 = k := Nat.sub_add_cancel hk
        have hc0 : (c (k - 1) : ℂ) = (k : ℂ) := by
          dsimp [c]
          exact_mod_cast hnat
        rw [hc0, hw_val (k - 1), _root_.map_mul, Complex.conj_natCast,
          show (((k - 1 + 1 : ℕ) : ℂ)) = (k : ℂ) by rw [hnat]]
        ring
      · ring
    rw [Finset.sum_congr rfl hterm_split, Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    have hpad : (∑ k ∈ Finset.range K,
          if 0 < k then (k : ℂ) ^ 2 * (x : SeqHilbert) k *
            starRingEnd ℂ ((x : SeqHilbert) (k - 1)) else 0) =
        ∑ k ∈ Finset.range (K + 1),
          if 0 < k then (k : ℂ) ^ 2 * (x : SeqHilbert) k *
            starRingEnd ℂ ((x : SeqHilbert) (k - 1)) else 0 := by
      rw [Finset.sum_range_succ, hKx K le_rfl]
      simp
    rw [hpad, Finset.sum_range_succ']
    simp only [Nat.not_lt_zero, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel]
    push_cast; ring
  have hAN_inner : ⟪jacobiFinSupp c x, w⟫_ℂ =
      ∑ k ∈ Finset.range K,
        ((k + 1 : ℂ) * (k + 2 : ℂ) * starRingEnd ℂ ((x : SeqHilbert) k) *
            (x : SeqHilbert) (k + 1) +
          (k + 1 : ℂ) ^ 2 * starRingEnd ℂ ((x : SeqHilbert) (k + 1)) *
            (x : SeqHilbert) k) := by
    have hsym : ⟪jacobiFinSupp c x, w⟫_ℂ = starRingEnd ℂ ⟪w, jacobiFinSupp c x⟫_ℂ :=
      (inner_conj_symm _ _).symm
    rw [hsym, hNA_inner, _root_.map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [_root_.map_add, _root_.map_mul, _root_.map_pow, _root_.map_one,
      Complex.conj_natCast, Complex.conj_ofNat, Complex.conj_conj]
  have hcomm_sum : ⟪jacobiFinSupp c x, w⟫_ℂ - ⟪w, jacobiFinSupp c x⟫_ℂ =
      ∑ k ∈ Finset.range K, (k + 1 : ℂ) *
        (starRingEnd ℂ ((x : SeqHilbert) k) * (x : SeqHilbert) (k + 1) -
          (x : SeqHilbert) k * starRingEnd ℂ ((x : SeqHilbert) (k + 1))) := by
    rw [hAN_inner, hNA_inner, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hbound_sum :
      ‖⟪jacobiFinSupp c x, w⟫_ℂ - ⟪w, jacobiFinSupp c x⟫_ℂ‖ ≤
        ∑ k ∈ Finset.range K,
          ((k + 1 : ℝ) * ‖(x : SeqHilbert) k‖ ^ 2 +
            (k + 2 : ℝ) * ‖(x : SeqHilbert) (k + 1)‖ ^ 2) := by
    rw [hcomm_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    have hnorm_diff : ‖(k + 1 : ℂ) *
        (starRingEnd ℂ ((x : SeqHilbert) k) * (x : SeqHilbert) (k + 1) -
          (x : SeqHilbert) k * starRingEnd ℂ ((x : SeqHilbert) (k + 1)))‖ ≤
        (k + 1 : ℝ) * (2 * ‖(x : SeqHilbert) k‖ * ‖(x : SeqHilbert) (k + 1)‖) := by
      rw [norm_mul, show ((k : ℂ) + 1) = (((k + 1 : ℝ) : ℂ)) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ‖starRingEnd ℂ ((x : SeqHilbert) k) * (x : SeqHilbert) (k + 1) -
            (x : SeqHilbert) k * starRingEnd ℂ ((x : SeqHilbert) (k + 1))‖
          ≤ ‖starRingEnd ℂ ((x : SeqHilbert) k) * (x : SeqHilbert) (k + 1)‖ +
              ‖(x : SeqHilbert) k * starRingEnd ℂ ((x : SeqHilbert) (k + 1))‖ :=
            norm_sub_le _ _
        _ = 2 * ‖(x : SeqHilbert) k‖ * ‖(x : SeqHilbert) (k + 1)‖ := by
            rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]; ring
    have h_amgm : (k + 1 : ℝ) * (2 * ‖(x : SeqHilbert) k‖ * ‖(x : SeqHilbert) (k + 1)‖) ≤
        (k + 1 : ℝ) * ‖(x : SeqHilbert) k‖ ^ 2 +
          (k + 2 : ℝ) * ‖(x : SeqHilbert) (k + 1)‖ ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_left
        (two_mul_le_add_sq ‖(x : SeqHilbert) k‖ ‖(x : SeqHilbert) (k + 1)‖)
        (by positivity : (0 : ℝ) ≤ (k + 1 : ℝ))
      nlinarith [sq_nonneg ‖(x : SeqHilbert) (k + 1)‖]
    exact hnorm_diff.trans h_amgm
  have hshift : ∑ k ∈ Finset.range K, (k + 2 : ℝ) * ‖(x : SeqHilbert) (k + 1)‖ ^ 2 ≤
      (⟪(x : SeqHilbert), w⟫_ℂ).re := by
    rw [hNx_re]
    calc ∑ k ∈ Finset.range K, (k + 2 : ℝ) * ‖(x : SeqHilbert) (k + 1)‖ ^ 2
        ≤ 1 * ‖(x : SeqHilbert) 0‖ ^ 2 +
            ∑ k ∈ Finset.range K, (k + 2 : ℝ) * ‖(x : SeqHilbert) (k + 1)‖ ^ 2 :=
          le_add_of_nonneg_left (by positivity)
      _ = ∑ n ∈ Finset.range (K + 1), (n + 1 : ℝ) * ‖(x : SeqHilbert) n‖ ^ 2 := by
          symm
          rw [Finset.sum_range_succ', add_comm]
          congr 1
          · simp
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            push_cast; ring
      _ = ∑ n ∈ Finset.range K, (n + 1 : ℝ) * ‖(x : SeqHilbert) n‖ ^ 2 := by
          rw [Finset.sum_range_succ, hKx K le_rfl, norm_zero, zero_pow two_ne_zero, mul_zero,
            add_zero]
  rw [Finset.sum_add_distrib, ← hNx_re] at hbound_sum
  linarith

/-- **Positive witness on `ℓ²(ℕ)` with non-commuting unbounded operators:** there exists an
essentially self-adjoint operator `A` on `lp (fun _ : ℕ ↦ ℂ) 2` that is unbounded and satisfies
Nelson's commutator hypotheses with respect to `N = lpDiagonalOp (fun n ↦ n + 1)` on the core
`finSuppSeq` of finitely supported sequences, yet fails to commute with `N` on that core. -/
theorem exists_isEssentiallySelfAdjoint_noncommuting_l2 :
    ∃ A : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      A.IsEssentiallySelfAdjoint ∧
      (∀ B : ℝ, ∃ (x : lp (fun _ : ℕ ↦ ℂ) 2) (hx : x ∈ A.domain), B * ‖x‖ < ‖A ⟨x, hx⟩‖) ∧
      (∃ (x : lp (fun _ : ℕ ↦ ℂ) 2) (hxA : x ∈ A.domain)
        (hxN : x ∈ (MeasureTheory.lpDiagonalOp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ))).domain)
        (hAN : A ⟨x, hxA⟩ ∈ (MeasureTheory.lpDiagonalOp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ))).domain)
        (hNA : MeasureTheory.lpDiagonalOp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)) ⟨x, hxN⟩ ∈ A.domain),
        MeasureTheory.lpDiagonalOp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)) ⟨A ⟨x, hxA⟩, hAN⟩ ≠
          A ⟨MeasureTheory.lpDiagonalOp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)) ⟨x, hxN⟩, hNA⟩) := by
  let c : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)
  let Λ : ℕ → ℂ := fun n ↦ ((n + 1 : ℕ) : ℂ)
  let N := MeasureTheory.lpDiagonalOp Λ
  let A := jacobiFinSupp c
  have hAesa : A.IsEssentiallySelfAdjoint :=
    isEssentiallySelfAdjoint_of_core_commutator_bound lpDiagonalOp_succ_isSelfAdjoint
      lpDiagonalOp_succ_isLowerBound_one (mem_lpDiagonal_hasCore_finSuppSeq Λ) le_rfl
      (jacobiFinSupp_isFormalAdjoint c) jacobiFinSupp_succ_norm_le jacobiFinSupp_succ_commutator_le
  refine ⟨A, hAesa, ?_, ?_⟩
  · intro B
    obtain ⟨n, hn⟩ := exists_nat_gt B
    let x : SeqHilbert := lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1
    have hx : x ∈ A.domain := single_mem_finSuppSeq n 1
    have hx_norm : ‖x‖ = 1 := by simp [x, lp.norm_single]
    have hAx_val : (A ⟨x, hx⟩ : SeqHilbert) (n + 1) = ((n + 1 : ℝ) : ℂ) := by
      change jacobiFun c x (n + 1) = _
      dsimp only [jacobiFun, c, x]
      rw [lp.single_apply, Pi.single_eq_of_ne (by omega : n + 1 + 1 ≠ n), mul_zero, zero_add]
      simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, lp.single_apply, Pi.single_eq_same,
        mul_one]
    have hAx_norm : ((n + 1 : ℝ) : ℝ) ≤ ‖A ⟨x, hx⟩‖ := by
      have hle := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (A ⟨x, hx⟩) (n + 1)
      rw [hAx_val, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle
      exact hle
    refine ⟨x, hx, ?_⟩
    rw [hx_norm, mul_one]
    linarith
  · let e₀ : SeqHilbert := lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1
    have he₀A : e₀ ∈ A.domain := single_mem_finSuppSeq 0 1
    have he₀N : e₀ ∈ N.domain := MeasureTheory.lpDiagonalOp_single_mem Λ 0 1
    have hNe₀_eq : N ⟨e₀, he₀N⟩ = e₀ := by
      apply lp.ext; funext k
      change Λ k * e₀ k = e₀ k
      dsimp only [e₀, Λ]
      rw [lp.single_apply]
      by_cases hk : k = 0
      · subst hk; simp
      · simp [Pi.single_eq_of_ne hk]
    have hAN : A ⟨e₀, he₀A⟩ ∈ N.domain := by
      refine (mem_lpDiagonal_hasCore_finSuppSeq Λ).le_domain ?_
      change Set.Finite {k : ℕ | jacobiFun c e₀ k ≠ 0}
      exact jacobiFun_finite_support c ⟨e₀, he₀A⟩
    have hNA : N ⟨e₀, he₀N⟩ ∈ A.domain := by
      rw [hNe₀_eq]
      exact he₀A
    refine ⟨e₀, he₀A, he₀N, hAN, hNA, ?_⟩
    intro heq
    have h1 := congrArg (fun u : SeqHilbert ↦ u 1) heq
    have hLHS : (N ⟨A ⟨e₀, he₀A⟩, hAN⟩ : SeqHilbert) 1 = 2 := by
      change Λ 1 * jacobiFun c e₀ 1 = 2
      dsimp only [Λ, jacobiFun, c, e₀]
      rw [lp.single_apply, Pi.single_eq_of_ne (by omega : (2 : ℕ) ≠ 0), mul_zero, zero_add]
      simp only [Nat.one_pos, ↓reduceIte, Nat.sub_self, lp.single_apply, Pi.single_eq_same]
      norm_num
    have hRHS : (A ⟨N ⟨e₀, he₀N⟩, hNA⟩ : SeqHilbert) 1 = 1 := by
      have hcut : A ⟨N ⟨e₀, he₀N⟩, hNA⟩ = A ⟨e₀, he₀A⟩ := by congr 1; exact Subtype.ext hNe₀_eq
      rw [hcut]
      change jacobiFun c e₀ 1 = 1
      dsimp only [jacobiFun, c, e₀]
      rw [lp.single_apply, Pi.single_eq_of_ne (by omega : (2 : ℕ) ≠ 0), mul_zero, zero_add]
      simp only [Nat.one_pos, ↓reduceIte, Nat.sub_self, lp.single_apply, Pi.single_eq_same]
      norm_num
    rw [hLHS, hRHS] at h1
    norm_num at h1

/-- **Sharpness witness on `ℓ²(ℕ)` (Nelson's relative norm and commutator bounds cannot be
dropped):** there exist a self-adjoint operator `N ≥ I` on `lp (fun _ : ℕ ↦ ℂ) 2`, a core `S` of
`N`, and a symmetric operator `T` with domain `S` such that `T` is **not** essentially
self-adjoint. -/
theorem exists_not_isEssentiallySelfAdjoint_core_domain_l2 :
    ∃ (N T : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (S : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2)),
      IsSelfAdjoint N ∧ N.HasLowerBound 1 ∧ N.HasCore S ∧
      T.domain = S ∧ T.IsFormalAdjoint T ∧ ¬ T.IsEssentiallySelfAdjoint := by
  let c : ℕ → ℝ := Nat.rec 2 (fun _ prev ↦ 4 * prev + 2)
  let Λ : ℕ → ℂ := fun n ↦ ((n + 1 : ℕ) : ℂ)
  let N := MeasureTheory.lpDiagonalOp Λ
  let T := jacobiFinSupp c
  have hT_sym : T.IsFormalAdjoint T := jacobiFinSupp_isFormalAdjoint c
  refine ⟨N, T, finSuppSeq, lpDiagonalOp_succ_isSelfAdjoint, lpDiagonalOp_succ_isLowerBound_one,
    mem_lpDiagonal_hasCore_finSuppSeq Λ, rfl, hT_sym, ?_⟩
  intro hT_esa
  have hu_mem : Memℓp (fun n : ℕ ↦ (I / 2 : ℂ) ^ n) 2 := by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    have hnorm : ∀ n : ℕ, ‖(I / 2 : ℂ) ^ n‖ ^ (2 : ℝ≥0∞).toReal = (1 / 4 : ℝ) ^ n := fun n ↦ by
      rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_pow, norm_div, Complex.norm_I,
        Complex.norm_ofNat, ← pow_mul, mul_comm n 2, pow_mul]
      norm_num
    simp_rw [hnorm]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  let u : SeqHilbert := ⟨fun n : ℕ ↦ (I / 2 : ℂ) ^ n, hu_mem⟩
  have hu_eig : ∀ x : T.domain, ⟪I • u, (x : SeqHilbert)⟫_ℂ = ⟪u, T x⟫_ℂ := fun x ↦ by
    let x' : finSuppSeq := ⟨(x : SeqHilbert), x.2⟩
    obtain ⟨K, hKx⟩ := finSuppSeq_cutoff x'
    have hTxx' : T x = jacobiFinSupp c x' := rfl
    rw [inner_eq_sum_range_of_cutoff hKx (I • u), hTxx',
      inner_jacobiFinSupp_sum_range c u x' hKx]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    have hu_conj : ∀ m : ℕ, starRingEnd ℂ (u m) = (-I / 2 : ℂ) ^ m := fun m ↦ by
      change starRingEnd ℂ ((I / 2 : ℂ) ^ m) = _
      rw [_root_.map_pow, _root_.map_div₀, Complex.conj_I, Complex.conj_ofNat]
    change starRingEnd ℂ (I * u k) = _
    rw [_root_.map_mul, Complex.conj_I, hu_conj k, hu_conj (k + 1)]
    rcases k with _ | m
    · have hc0 : (c 0 : ℂ) = 2 := by change ((2 : ℝ) : ℂ) = 2; norm_num
      simp only [Nat.not_lt_zero, ↓reduceIte, add_zero, hc0, pow_zero, mul_one]
      ring
    · have hc_rec : c (m + 1) = 4 * c m + 2 := rfl
      have hc_eq : (c (m + 1) : ℂ) = 4 * (c m : ℂ) + 2 := by exact_mod_cast hc_rec
      simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel]
      rw [hu_conj m, hc_eq]
      have hlhs : -I * (-I / 2 : ℂ) ^ (m + 1) = (-1 / 2 : ℂ) * (-I / 2 : ℂ) ^ m := by
        rw [pow_succ', ← mul_assoc]
        congr 1
        rw [← mul_div_assoc, neg_mul_neg, Complex.I_mul_I]
      have hp2 : (-I / 2 : ℂ) ^ (m + 1 + 1) = (-1 / 4 : ℂ) * (-I / 2 : ℂ) ^ m := by
        rw [pow_succ', pow_succ', ← mul_assoc]
        congr 1
        rw [div_mul_div_comm, neg_mul_neg, Complex.I_mul_I]
        norm_num
      rw [hlhs, hp2]
      ring
  have hu_dom : u ∈ T†.domain := mem_adjoint_domain_of_exists u ⟨I • u, hu_eig⟩
  have hu_adj : T† ⟨u, hu_dom⟩ = I • u := adjoint_apply_eq dense_finSuppSeq ⟨u, hu_dom⟩ hu_eig
  have hadj_sa : IsSelfAdjoint T† :=
    (isEssentiallySelfAdjoint_iff_isSelfAdjoint_adjoint dense_finSuppSeq hT_sym).mp hT_esa
  have hu_zero : u = 0 :=
    hadj_sa.isFormalAdjoint.eq_zero_of_apply_eq_smul (c := I) (by simp) hu_adj
  have h0 := congrArg (fun v : SeqHilbert ↦ v 0) hu_zero
  change (I / 2 : ℂ) ^ 0 = 0 at h0
  rw [pow_zero] at h0
  exact one_ne_zero h0

end Witnesses

end LinearPMap

end
