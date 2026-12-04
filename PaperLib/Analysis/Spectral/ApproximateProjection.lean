module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import PaperLib.Analysis.Spectral.RieszProjection.SimplePole

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Approximate Projections, Circle Riesz Recovery, and Neumann Minimal-Norm Extensions

Operator-theoretic tools for:
1. **Approximate projections with spectral gap**: closedness of `range Q = (ker Q)ᗮ = range P_perp`,
   spectral restriction to `[a, b]`, `(P - τ • Q) ^ r - P + P_perp = (P_perp - τ • Q) ^ r`,
   geometric contraction for `τ ∈ (0, 2 / b)`, word expansions, ceiling balance, and `A* ∘ A`.
2. **Resolvent bounds, circle Riesz recovery, and perturbation series**: spectral-cycle Riesz
   recovery of `P_perp`, idempotent resolvents, Riesz perturbation series, Cauchy residues, `B₁`.
3. **Neumann minimal-norm extensions**: summability, norm bounds, inverse identities, optimality.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Springer, 1995.
* J. B. Conway, *A Course in Functional Analysis*, Springer, 1985.
* P. R. Halmos, *A Hilbert Space Problem Book*, Springer, 1982.
* C. Davis and W. M. Kahan, *The rotation of eigenvectors by a perturbation. III*,
  SIAM J. Numer. Anal. 7 (1970), 1–46.
* R. G. Douglas, *On majorization, factorization, and range inclusion of operators on Hilbert
  space*, Proc. Amer. Math. Soc. 17 (1966), 413–415.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped InnerProductSpace Real

namespace PaperLib

namespace Real

/-- **Quantitative ceiling balance lemma.** For `0 < C`, `0 ≤ α`, `0 < γ`, `M = max C 2`, and
`r = ⌈γ * α / Real.log M⌉₊`, we have `0 < M`, `0 < Real.log M`,
`C ^ r * Real.exp (-α) ≤ M * Real.exp (-(1 - γ) * α)`, and for `0 < ε < 1`,
`ε ^ r ≤ Real.exp (-(γ * (Real.log ε⁻¹ / Real.log M)) * α)`. -/
theorem pow_mul_exp_le_of_nat_ceil {C α γ : ℝ} (hC : 0 < C) (hα : 0 ≤ α) (hγ0 : 0 < γ) :
    let M : ℝ := max C 2
    let r : ℕ := ⌈γ * α / Real.log M⌉₊
    0 < M ∧ 0 < Real.log M ∧ C ^ r * Real.exp (-α) ≤ M * Real.exp (-(1 - γ) * α) ∧
      ∀ {ε : ℝ}, 0 < ε → ε < 1 → ε ^ r ≤ Real.exp (-(γ * (Real.log ε⁻¹ / Real.log M)) * α) := by
  intro M r
  have hM_pos : 0 < M := lt_of_lt_of_le two_pos (le_max_right C 2)
  have hlogM : 0 < Real.log M := Real.log_pos (by linarith [le_max_right C 2])
  refine ⟨hM_pos, hlogM, ?_, fun {ε} hε0 hε1 ↦ ?_⟩
  · refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC.le (le_max_left C 2) r)
      (Real.exp_pos _).le).trans ?_
    rw [← Real.rpow_natCast M r, Real.rpow_def_of_pos hM_pos, mul_comm (Real.log M), ← Real.exp_add,
      ← sub_eq_add_neg, show M * Real.exp (-(1 - γ) * α) =
        Real.exp (Real.log M + (-(1 - γ) * α)) by rw [Real.exp_add, Real.exp_log hM_pos]]
    refine Real.exp_le_exp.mpr ?_
    have h1 := mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hγ0.le hα) hlogM.le)).le hlogM.le
    rw [add_mul, div_mul_cancel₀ _ hlogM.ne', one_mul] at h1; linarith
  · have hlog_inv : 0 < Real.log ε⁻¹ := Real.log_pos ((one_lt_inv₀ hε0).mpr hε1)
    rw [← Real.rpow_natCast ε r, Real.rpow_def_of_pos hε0]
    refine Real.exp_le_exp.mpr ?_
    have h1 := mul_le_mul_of_nonneg_right (Nat.le_ceil (γ * α / Real.log M)) hlog_inv.le
    rw [show γ * α / Real.log M * Real.log ε⁻¹ = γ * (Real.log ε⁻¹ / Real.log M) * α by ring] at h1
    rw [show Real.log ε * ↑r = -(↑r * Real.log ε⁻¹) by rw [Real.log_inv]; ring]; linarith

end Real

/-! ## Noncommutative `2 ^ r - 1` word expansion and paired difference expansion -/

section WordExpansion

private lemma list_prod_replicate_idem {R : Type*} [Ring R] {P : R} (hP : P * P = P) :
    ∀ r : ℕ, 1 ≤ r → (List.replicate r P).prod = P
  | 0, hr => (Nat.not_succ_le_zero 0 hr).elim
  | 1, _ => by simp
  | r + 2, _ => by
    rw [List.replicate_succ, List.prod_cons,
      list_prod_replicate_idem hP (r + 1) (Nat.succ_pos r), hP]

private lemma list_prod_expansion {R : Type*} [Ring R] (P D : R) :
    ∀ r : ℕ, (P + D) ^ r =
      ∑ s : Finset (Fin r), (List.ofFn fun i : Fin r ↦ if i ∈ s then D else P).prod
  | 0 => by simp
  | r + 1 => by
    rw [pow_succ', list_prod_expansion P D r, Finset.mul_sum]
    let e : (Bool × Finset (Fin r)) ≃ Finset (Fin (r + 1)) :=
      { toFun := fun ⟨b, s⟩ ↦ (if b then {0} else ∅) ∪ s.map ⟨Fin.succ, Fin.succ_injective r⟩
        invFun := fun t ↦ (0 ∈ t, Finset.univ.filter fun i : Fin r ↦ i.succ ∈ t)
        left_inv := fun ⟨b, s⟩ ↦ by ext <;> cases b <;> simp [Fin.succ_ne_zero]
        right_inv := fun t ↦ by ext j; refine Fin.cases ?_ (fun i ↦ ?_) j <;>
          (by_cases h0 : (0 : Fin (r + 1)) ∈ t <;> simp [h0, Fin.succ_ne_zero]) }
    rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hstep (b : Bool) : (List.ofFn fun j : Fin (r + 1) ↦ if j ∈ e (b, s) then D else P).prod =
        (if b then D else P) * (List.ofFn fun i : Fin r ↦ if i ∈ s then D else P).prod := by
      rw [List.ofFn_succ, List.prod_cons]; congr 1
      · cases b <;> simp [e]
      · congr 1; ext i; cases b <;> simp [e]
    rw [hstep true, hstep false, add_mul]; simp [add_comm]

/-- **`2 ^ r - 1` noncommutative word expansion** of `(P + D) ^ r - P` when `P * P = P`. -/
theorem add_pow_sub_self_eq_sum_nonempty_words {R : Type*} [Ring R] {P : R} (D : R)
    (hP : P * P = P) {r : ℕ} (hr : 1 ≤ r) :
    (Finset.univ.filter fun s : Finset (Fin r) ↦ s.Nonempty).card = 2 ^ r - 1 ∧
      (∀ s ∈ Finset.univ.filter (fun s : Finset (Fin r) ↦ s.Nonempty),
        ∃ i : Fin r, (if i ∈ s then D else P) = D) ∧
      (P + D) ^ r - P = ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin r) ↦ s.Nonempty),
          (List.ofFn fun i : Fin r ↦ if i ∈ s then D else P).prod := by
  have hfilt : (Finset.univ.filter fun s : Finset (Fin r) ↦ s.Nonempty) = Finset.univ.erase ∅ := by
    ext s; simp [Finset.nonempty_iff_ne_empty]
  refine ⟨by rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ ∅), Finset.card_univ,
    Fintype.card_finset, Fintype.card_fin], fun s hs ↦ ?_, ?_⟩
  · obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hs).2; exact ⟨i, by simp [hi]⟩
  · rw [list_prod_expansion P D r, hfilt, ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)]
    have hfn : (List.ofFn fun _ : Fin r ↦ P) = List.replicate r P := by ext; simp [List.ofFn_eq_map]
    simp [hfn, list_prod_replicate_idem hP r hr]

private lemma list_ofFn_prod_sub {R : Type*} [Ring R] {r : ℕ} (f g : Fin r → R) :
    (List.ofFn f).prod - (List.ofFn g).prod = ∑ k : Fin r,
        ((List.ofFn f).take k).prod * (f k - g k) * ((List.ofFn g).drop ((k : ℕ) + 1)).prod := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, show f 0 *
      (List.ofFn fun i ↦ f i.succ).prod - g 0 * (List.ofFn fun i ↦ g i.succ).prod =
      (f 0 - g 0) * (List.ofFn fun i ↦ g i.succ).prod + f 0 * ((List.ofFn fun i ↦ f i.succ).prod
        - (List.ofFn fun i ↦ g i.succ).prod) by simp only [sub_mul, mul_sub]; abel,
      ih, Fin.sum_univ_succ, Finset.mul_sum]; simp [List.drop_zero, Fin.val_succ, mul_assoc]

/-- **Paired difference telescoping expansion** for `((P₁ + D₁) ^ r - P₁) - ((P₂ + D₂) ^ r - P₂)`
when `P₁ * P₁ = P₁` and `P₂ * P₂ = P₂`. -/
theorem add_pow_sub_self_sub_eq_sum_telescoping {R : Type*} [Ring R] {P₁ P₂ : R} (D₁ D₂ : R)
    (hP₁ : P₁ * P₁ = P₁) (hP₂ : P₂ * P₂ = P₂) {r : ℕ} (hr : 1 ≤ r) :
    ((P₁ + D₁) ^ r - P₁) - ((P₂ + D₂) ^ r - P₂) =
      ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin r) ↦ s.Nonempty), ∑ k : Fin r,
          ((List.ofFn fun i : Fin r ↦ if i ∈ s then D₁ else P₁).take k).prod *
            (if k ∈ s then D₁ - D₂ else P₁ - P₂) *
            ((List.ofFn fun i : Fin r ↦ if i ∈ s then D₂ else P₂).drop ((k : ℕ) + 1)).prod := by
  rw [(add_pow_sub_self_eq_sum_nonempty_words D₁ hP₁ hr).2.2,
    (add_pow_sub_self_eq_sum_nonempty_words D₂ hP₂ hr).2.2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [list_ofFn_prod_sub]
  exact Finset.sum_congr rfl fun k _ ↦ by congr 2; by_cases hks : k ∈ s <;> simp [hks]

end WordExpansion

namespace ContinuousLinearMap

open _root_.ContinuousLinearMap

/-! ## Part 1: Approximate projections and polynomial spectral-gap bounds -/

section ApproxProjection

variable {H H' : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

private lemma apply_eq_comp_proj_perp {P P_perp : H →L[ℂ] H} {A : H →L[ℂ] H'}
    (hAP : A ∘L P = A) (hA_diff : ∀ x, A (P x - P_perp x) = 0) : A ∘L P_perp = A := by
  ext x; exact (sub_eq_zero.mp ((map_sub A (P x) (P_perp x)).symm.trans
    (hA_diff x))).symm.trans (DFunLike.congr_fun hAP x)

private lemma add_pow_of_mul_zero_ring {R : Type*} [Ring R] {p s : R}
    (hp : p * p = p) (hps : p * s = 0) (hsp : s * p = 0) :
    ∀ {r : ℕ}, 1 ≤ r → (p + s) ^ r = p + s ^ r
  | 0, hr => (Nat.not_succ_le_zero 0 hr).elim | 1, _ => by simp
  | r + 2, _ => by rw [pow_succ, add_pow_of_mul_zero_ring hp hps hsp (Nat.succ_pos r), add_mul,
    mul_add, mul_add, hp, hps, add_zero, pow_succ s r, mul_assoc, hsp, mul_zero, zero_add,
    ← pow_succ, ← pow_succ]

variable [CompleteSpace H]

private lemma starProjection_eq_of_ker_eq {P₁ : H →L[ℂ] H}
    (hP₁_sa : IsSelfAdjoint P₁) (hP₁_idem : P₁ * P₁ = P₁)
    {W : Submodule ℂ H} [W.HasOrthogonalProjection]
    (hker : LinearMap.ker P₁.toLinearMap = Wᗮ) : W.starProjection = P₁ := by
  have hP₁_adj : P₁.adjoint = P₁ := by simpa [star_eq_adjoint] using hP₁_sa.star_eq
  ext x; refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
  · rw [← W.orthogonal_orthogonal]; intro v hv
    rw [← adjoint_inner_left P₁ x v, hP₁_adj, show P₁ v = 0 by
      rwa [← hker, LinearMap.mem_ker] at hv, inner_zero_left]
  · rw [← hker, LinearMap.mem_ker]; change P₁ (x - P₁ x) = 0
    rw [map_sub, ← comp_apply P₁ P₁, show P₁ ∘L P₁ = P₁ from hP₁_idem, sub_self]

private lemma mem_ker_orth_of_isSelfAdjoint {Q : H →L[ℂ] H} (hQ_sa : IsSelfAdjoint Q) (x : H) :
    Q x ∈ (LinearMap.ker Q.toLinearMap)ᗮ := fun k hk ↦ by
  rw [← adjoint_inner_left Q x k, (by simpa [star_eq_adjoint] using hQ_sa.star_eq :
    Q.adjoint = Q), show Q k = 0 from hk, inner_zero_left]

/-- **Orthogonal splitting onto `(ker Q)ᗮ`** for a self-adjoint operator `Q` satisfying
`P * Q = Q` and `Q * P = Q` with respect to an orthogonal projection `P`. -/
theorem starProjection_ker_orth_splitting {P Q : H →L[ℂ] H}
    (hP_sa : IsSelfAdjoint P) (hP_idem : P * P = P) (hQ_sa : IsSelfAdjoint Q)
    (_ : P * Q = Q) (hQP : Q * P = Q) :
    let W : Submodule ℂ H := (LinearMap.ker Q.toLinearMap)ᗮ
    let P_perp : H →L[ℂ] H := W.starProjection
    IsSelfAdjoint P_perp ∧ P_perp * P_perp = P_perp ∧
      LinearMap.ker P_perp.toLinearMap = LinearMap.ker Q.toLinearMap ∧
      P * P_perp = P_perp ∧ P_perp * P = P_perp ∧ P_perp * Q = Q ∧ Q * P_perp = Q := by
  intro W P_perp
  have : CompleteSpace W := (Submodule.isClosed_orthogonal _).completeSpace_coe
  have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  have hPp_sa : IsSelfAdjoint P_perp := by
    rw [IsSelfAdjoint, star_eq_adjoint, eq_comm, eq_adjoint_iff]
    exact W.inner_starProjection_left_eq_right
  have hPp_idem : P_perp * P_perp = P_perp := by
    ext x; exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem W x)
  have hker : LinearMap.ker P_perp.toLinearMap = LinearMap.ker Q.toLinearMap := by
    rw [Submodule.ker_starProjection, Submodule.orthogonal_orthogonal]
  have hPpQ : P_perp * Q = Q := by
    ext x; exact Submodule.starProjection_eq_self_iff.mpr (mem_ker_orth_of_isSelfAdjoint hQ_sa x)
  have hPPp : P * P_perp = P_perp := by
    ext y
    have h1P_idem : ((1 : H →L[ℂ] H) - P) ∘L ((1 : H →L[ℂ] H) - P) = 1 - P := by
      change (1 - P) * (1 - P) = 1 - P
      simp only [sub_mul, mul_sub, one_mul, mul_one, hP_idem]; abel
    have hsub_ker : ((1 : H →L[ℂ] H) - P) (P_perp y) ∈ LinearMap.ker Q.toLinearMap := by
      change Q (P_perp y - P (P_perp y)) = 0
      rw [map_sub, ← comp_apply Q P, show Q ∘L P = Q from hQP, sub_self]
    have hre : ‖((1 : H →L[ℂ] H) - P) (P_perp y)‖ ^ 2 =
        RCLike.re (inner ℂ (((1 : H →L[ℂ] H) - P) (P_perp y)) (P_perp y)) := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]; congr 1
      rw [← adjoint_inner_left, show ((1 : H →L[ℂ] H) - P).adjoint = 1 - P by
        rw [← star_eq_adjoint, star_sub, star_one, hP_sa.star_eq],
        ← comp_apply (1 - P) (1 - P), h1P_idem]
    rw [W.starProjection_apply_mem y _ hsub_ker, map_zero] at hre
    have h0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hre); change P (P_perp y) = P_perp y
    exact (sub_eq_zero.mp (by simpa [sub_apply, one_apply] using h0)).symm
  exact ⟨hPp_sa, hPp_idem, hker, hPPp,
    by have h := congrArg star hPPp; rwa [star_mul, hP_sa.star_eq, hPp_sa.star_eq] at h,
    hPpQ, by have h := congrArg star hPpQ; rwa [star_mul, hPp_sa.star_eq, hQ_sa.star_eq] at h⟩

private lemma norm_le_of_isStarNormal_spectrum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {T : E →L[ℂ] E} (hT : IsStarNormal T) {c : ℝ}
    (hc : 0 ≤ c) (hspec : ∀ μ ∈ spectrum ℂ T, ‖μ‖ ≤ c) : ‖T‖ ≤ c := by
  rw [← (by rw [hT.spectralRadius_eq_nnNorm, ENNReal.coe_toReal,
    coe_nnNorm] : (spectralRadius ℂ T).toReal = ‖T‖)]
  refine ENNReal.toReal_le_of_le_ofReal hc (iSup₂_le fun μ hμ ↦ ?_)
  rw [quasispectrum_eq_spectrum_union_zero, Set.mem_union, Set.mem_singleton_iff] at hμ
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
  exact ENNReal.ofReal_le_ofReal (hμ.elim (hspec μ) fun h ↦ by subst h; simpa using hc)

private lemma not_zero_mem_spectrum_of_isSelfAdjoint_of_isolated {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {T : E →L[ℂ] E}
    (hT_sa : IsSelfAdjoint T) (hT_inj : ∀ x : E, T x = 0 → x = 0)
    (h0_iso : (T.toLinearMap.toPMap ⊤).IsIsolatedSpectralPoint 0) : False := by
  obtain ⟨Ω, hΩ_sc⟩ := h0_iso.exists_isSpectralCycle
  set M₀ := LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection Ω).toLinearMap
  have : CompleteSpace ↥M₀ := (LinearPMap.isClosed_range_rieszProjection hΩ_sc).completeSpace_coe
  let A_M : M₀ →L[ℂ] M₀ := LinearPMap.spectralPartOnRange hΩ_sc
  have hAM_sa : IsSelfAdjoint A_M := by
    rw [IsSelfAdjoint, star_eq_adjoint, eq_comm, eq_adjoint_iff A_M A_M]; intro u v
    have hT_adj : T.adjoint = T := by simpa [star_eq_adjoint] using hT_sa.star_eq
    change inner ℂ (A_M u : E) (v : E) = inner ℂ (u : E) (A_M v : E)
    rw [LinearPMap.coe_spectralPartOnRange_apply hΩ_sc u,
      LinearPMap.coe_spectralPartOnRange_apply hΩ_sc v]
    change inner ℂ (T u.1) v.1 = inner ℂ u.1 (T v.1); rw [← adjoint_inner_right T u.1 v.1, hT_adj]
  have hAM_norm : ‖A_M‖ = 0 := le_antisymm
    (norm_le_of_isStarNormal_spectrum hAM_sa.isStarNormal le_rfl fun s hs ↦ by
      dsimp only [A_M] at hs
      rw [LinearPMap.spectrum_spectralPartOnRange hΩ_sc, Set.mem_singleton_iff] at hs; simp [hs])
    (norm_nonneg A_M)
  obtain ⟨u, huM, hu_ne⟩ : ∃ u : E, u ∈ M₀ ∧ u ≠ 0 := by
    by_contra hnot; push Not at hnot
    exact LinearPMap.rieszProjection_ne_zero_of_nonempty hΩ_sc ⟨0, rfl⟩
      (ext fun x ↦ hnot _ ⟨x, rfl⟩)
  have hTu0 : T u = 0 := by
    have h0 : A_M ⟨u, huM⟩ = 0 := norm_eq_zero.mp <| le_antisymm
      ((A_M.le_opNorm ⟨u, huM⟩).trans (by rw [hAM_norm, zero_mul])) (norm_nonneg _)
    have := congrArg Subtype.val h0
    rw [LinearPMap.coe_spectralPartOnRange_apply hΩ_sc] at this; exact this
  exact hu_ne (hT_inj u hTu0)

/-- **Closed range and spectral restriction to `(ker Q)ᗮ`** for a self-adjoint operator `Q`
with spectral gap `spectrum ℂ Q ⊆ {0} ∪ [a, b]` (`0 < a ≤ b`). -/
theorem isClosed_range_and_spectrum_restrict_of_spectral_gap {Q : H →L[ℂ] H}
    (hQ_sa : IsSelfAdjoint Q) {a b : ℝ} (ha : 0 < a) (_hab : a ≤ b)
    (hQ_spec : spectrum ℂ Q ⊆ ({0} : Set ℂ) ∪ (Complex.ofReal '' Set.Icc a b)) :
    let W : Submodule ℂ H := (LinearMap.ker Q.toLinearMap)ᗮ
    IsClosed (LinearMap.range Q.toLinearMap : Set H) ∧ LinearMap.range Q.toLinearMap = W ∧
      ∃ Q₁ : W →L[ℂ] W, (∀ u : W, (Q₁ u : H) = Q u) ∧
        IsSelfAdjoint Q₁ ∧ spectrum ℂ Q₁ ⊆ Complex.ofReal '' Set.Icc a b := by
  intro W
  have hW_closed : IsClosed (W : Set H) := Submodule.isClosed_orthogonal _
  have : CompleteSpace W := hW_closed.completeSpace_coe
  have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  let P_perp : H →L[ℂ] H := W.starProjection
  obtain ⟨_, _, _, _, _, hPpQ, hQPp⟩ := starProjection_ker_orth_splitting
    (IsSelfAdjoint.one (R := H →L[ℂ] H)) (one_mul 1) hQ_sa (one_mul Q) (mul_one Q)
  let Q₁ : W →L[ℂ] W :=
    (Q.comp W.subtypeL).codRestrict W fun u ↦ mem_ker_orth_of_isSelfAdjoint hQ_sa u.1
  have hQ₁_val : ∀ u : W, (Q₁ u : H) = Q u := fun _ ↦ rfl
  have hQ₁_sa : IsSelfAdjoint Q₁ := by
    rw [IsSelfAdjoint, star_eq_adjoint, eq_comm, eq_adjoint_iff Q₁ Q₁]; intro u v
    have hQ_adj : Q.adjoint = Q := by simpa [star_eq_adjoint] using hQ_sa.star_eq
    change inner ℂ (Q u.1) v.1 = inner ℂ u.1 (Q v.1); rw [← adjoint_inner_left Q v.1 u.1, hQ_adj]
  have hQ₁_spec_sub : spectrum ℂ Q₁ ⊆ spectrum ℂ Q := fun z hz ↦ by
    by_contra hz_not; rw [spectrum.mem_iff, not_not] at hz_not
    let Rz : H →L[ℂ] H := Ring.inverse (algebraMap ℂ (H →L[ℂ] H) z - Q)
    have hcomm_U : (algebraMap ℂ (H →L[ℂ] H) z - Q) * P_perp =
        P_perp * (algebraMap ℂ (H →L[ℂ] H) z - Q) := by
      rw [Algebra.algebraMap_eq_smul_one, sub_mul, mul_sub, smul_mul_assoc, one_mul,
        mul_smul_comm, mul_one, hQPp, hPpQ]
    have hcomm_R : P_perp * Rz = Rz * P_perp := by
      have hl : Rz * ((algebraMap ℂ (H →L[ℂ] H) z - Q) * P_perp) * Rz = P_perp * Rz := by
        rw [← mul_assoc Rz _ P_perp, Ring.inverse_mul_cancel _ hz_not, one_mul]
      have hr : Rz * (P_perp * (algebraMap ℂ (H →L[ℂ] H) z - Q)) * Rz = Rz * P_perp := by
        rw [← mul_assoc Rz P_perp, mul_assoc (Rz * P_perp),
          Ring.mul_inverse_cancel _ hz_not, mul_one]
      exact (hl.symm.trans (congrArg (fun X ↦ Rz * X * Rz) hcomm_U)).trans hr
    let R₁ : W →L[ℂ] W := (Rz.comp W.subtypeL).codRestrict W fun u ↦ by
      rw [← Submodule.starProjection_eq_self_iff]; change (P_perp * Rz) u.1 = Rz u.1
      rw [hcomm_R]; change Rz (P_perp u.1) = Rz u.1
      rw [Submodule.starProjection_eq_self_iff.mpr u.2]
    exact hz (spectrum.mem_resolventSet_iff.mpr ⟨⟨algebraMap ℂ (W →L[ℂ] W) z - Q₁, R₁,
      by ext u : 1; exact Subtype.ext (DFunLike.congr_fun (Ring.mul_inverse_cancel _ hz_not) u.1),
      by ext u : 1; exact Subtype.ext (DFunLike.congr_fun (Ring.inverse_mul_cancel _ hz_not) u.1)⟩,
      rfl⟩)
  have hQ₁_spec : spectrum ℂ Q₁ ⊆ Complex.ofReal '' Set.Icc a b := fun z hz ↦ by
    rcases hQ_spec (hQ₁_spec_sub hz) with rfl | hzIcc; swap; · exact hzIcc
    refine False.elim (not_zero_mem_spectrum_of_isSelfAdjoint_of_isolated (E := W) hQ₁_sa
      (fun u hu ↦ Subtype.ext <| (Submodule.mem_bot ℂ).mp <|
        Submodule.inf_orthogonal_eq_bot (LinearMap.ker Q.toLinearMap) ▸
          (⟨show Q u.1 = 0 by rw [← hQ₁_val u, hu]; rfl, u.2⟩ :
            (u : H) ∈ LinearMap.ker Q.toLinearMap ⊓ W)) ?_)
    rw [LinearPMap.isIsolatedSpectralPoint_iff]; refine ⟨a / 2, half_pos ha, ?_⟩
    ext s; simp only [Set.mem_inter_iff, Metric.mem_ball, dist_zero_right, spectrum_toPMap_top,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨hs_b, hs_s⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨by simpa using half_pos ha, hz⟩⟩
    rcases hQ_spec (hQ₁_spec_sub hs_s) with rfl | ⟨t, ht, rfl⟩; · rfl
    · rw [Complex.norm_real, Real.norm_of_nonneg (ha.le.trans ht.1)] at hs_b; linarith [ht.1]
  obtain ⟨u₁, hu₁⟩ : IsUnit Q₁ := by
    have h0_not : (0 : ℂ) ∉ spectrum ℂ Q₁ := fun h0 ↦ by
      obtain ⟨t, ht, ht0⟩ := hQ₁_spec h0
      exact absurd (by simpa using congrArg Complex.re ht0 : t = 0) (ha.trans_le ht.1).ne'
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, zero_smul, zero_sub, not_not] at h0_not
    simpa using h0_not.neg
  have hrange : LinearMap.range Q.toLinearMap = W :=
    le_antisymm (fun _ ⟨x, hx⟩ ↦ hx ▸ mem_ker_orth_of_isSelfAdjoint hQ_sa x) fun y hy ↦
      ⟨(u₁.inv ⟨y, hy⟩ : H), congrArg Subtype.val <| by
        simpa [hu₁] using DFunLike.congr_fun u₁.mul_inv ⟨y, hy⟩⟩
  exact ⟨hrange ▸ hW_closed, hrange, ⟨Q₁, hQ₁_val, hQ₁_sa, hQ₁_spec⟩⟩

omit [CompleteSpace H] in
/-- **Exact algebraic power identity:** for `r ≥ 1` and operators satisfying
`P * P = P`, `P_perp * P_perp = P_perp`, `P * P_perp = P_perp`, `P_perp * P = P_perp`,
`P_perp * Q = Q`, and `Q * P_perp = Q`,
`(P - τ • Q) ^ r - P + P_perp = (P_perp - τ • Q) ^ r`. -/
theorem pow_sub_smul_sub_add_eq {P P_perp Q : H →L[ℂ] H}
    (hP_idem : P * P = P) (hPp_idem : P_perp * P_perp = P_perp)
    (hPPp : P * P_perp = P_perp) (hPpP : P_perp * P = P_perp)
    (hPpQ : P_perp * Q = Q) (hQPp : Q * P_perp = Q)
    (τ : ℂ) {r : ℕ} (hr : 1 ≤ r) :
    let T_r := (P - τ • Q) ^ r - P + P_perp
    T_r = (P_perp - τ • Q) ^ r ∧ P * T_r = T_r ∧ T_r * P = T_r := by
  intro T_r
  set P₀ : H →L[ℂ] H := P - P_perp; set S : H →L[ℂ] H := P_perp - τ • Q
  have hP₀_idem : P₀ * P₀ = P₀ := by
    simp only [P₀, sub_mul, mul_sub, hP_idem, hPPp, hPpP, hPp_idem]; abel
  have hP₀Pp : P₀ * P_perp = 0 := by simp [P₀, sub_mul, hPPp, hPp_idem]
  have hPpP₀ : P_perp * P₀ = 0 := by simp [P₀, mul_sub, hPpP, hPp_idem]
  have hP₀S : P₀ * S = 0 := by rw [show S = P_perp - τ • Q from rfl, mul_sub, hP₀Pp,
    mul_smul_comm, ← hPpQ, ← mul_assoc, hP₀Pp, zero_mul, smul_zero, sub_self]
  have hSP₀ : S * P₀ = 0 := by rw [show S = P_perp - τ • Q from rfl, sub_mul, hPpP₀,
    smul_mul_assoc, ← hQPp, mul_assoc, hPpP₀, mul_zero, smul_zero, sub_self]
  have hTr_eq : T_r = S ^ r := by
    rw [show T_r = (P₀ + S) ^ r - P₀ by simp only [T_r, P₀, S]; abel_nf,
      add_pow_of_mul_zero_ring hP₀_idem hP₀S hSP₀ hr, add_sub_cancel_left]
  have hPS : P * S = S := by rw [show S = P_perp - τ • Q from rfl, mul_sub, hPPp,
    mul_smul_comm, ← hPpQ, ← mul_assoc, hPPp, hPpQ]
  have hSP : S * P = S := by rw [show S = P_perp - τ • Q from rfl, sub_mul, hPpP,
    smul_mul_assoc, ← hQPp, mul_assoc, hPpP, hQPp]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  exact ⟨hTr_eq, hTr_eq ▸ by rw [pow_succ', ← mul_assoc, hPS],
    hTr_eq ▸ by rw [pow_succ, mul_assoc, hSP]⟩

/-- **Full binomial expansion** of `(P - τ • Q) ^ r - P`
when `P * P = P` and `P * Q = Q = Q * P`. -/
theorem pow_sub_smul_sub_eq_sum_choose {R : Type*} [Ring R] [Algebra ℂ R] {P Q : R}
    (hP_idem : P * P = P) (hPQ : P * Q = Q) (hQP : Q * P = Q) (τ : ℂ) {r : ℕ} (hr : 1 ≤ r) :
    (P - τ • Q) ^ r - P = ∑ j ∈ Finset.Icc 1 r, (Nat.choose r j : ℂ) • ((-τ) ^ j • Q ^ j) := by
  have hcomm : Commute (-(τ • Q)) P := by
    rw [Commute, SemiconjBy, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, hQP, hPQ]
  rw [show P - τ • Q = -(τ • Q) + P from sub_eq_neg_add _ _, hcomm.add_pow, Finset.sum_range_succ']
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hPpow : ∀ m : ℕ, P ^ (m + 1) = P :=
    Nat.rec (pow_one P) fun _ ih ↦ by rw [pow_succ, ih, hP_idem]
  simp only [Nat.sub_zero]; rw [show (-(τ • Q)) ^ 0 * P ^ (k + 1) * (Nat.choose (k + 1) 0 : R) = P
    by simp [hPpow k], add_sub_cancel_right]
  have hIcc : Finset.Icc 1 (k + 1) = (Finset.range (k + 1)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨j - 1, by omega, by omega⟩, fun ⟨m, _, h⟩ ↦ by subst h; omega⟩
  have hQP_k : ∀ k a : ℕ, Q ^ (a + 1) * P ^ k = Q ^ (a + 1) := fun k a ↦ Nat.rec (by simp)
    (fun _ ih ↦ by rw [pow_succ' (a := P), ← mul_assoc, show Q ^ (a + 1) * P = Q ^ (a + 1) from
      by rw [pow_succ, mul_assoc, hQP], ih]) k
  rw [hIcc, Finset.sum_map]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Function.Embedding.coeFn_mk]; rw [← neg_smul, smul_pow, smul_mul_assoc,
    hQP_k (k + 1 - (m + 1)) m, ← map_natCast (algebraMap ℂ R), ← Algebra.commutes,
    ← Algebra.smul_def, smul_smul, mul_comm (Nat.choose (k + 1) (m + 1) : ℂ), ← smul_smul]

/-- **Spectral-gap contraction bound** for `‖P_perp - (τ : ℂ) • Q‖` and `τ ∈ (0, 2 / b)`. -/
theorem norm_sub_smul_le_of_spectral_gap {Q : H →L[ℂ] H} (hQ_sa : IsSelfAdjoint Q)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hQ_spec : spectrum ℂ Q ⊆ ({0} : Set ℂ) ∪ (Complex.ofReal '' Set.Icc a b))
    {τ : ℝ} (hτ0 : 0 < τ) (hτb : τ < 2 / b) :
    let P_perp : H →L[ℂ] H := (LinearMap.ker Q.toLinearMap)ᗮ.starProjection
    let ε : ℝ := max |1 - τ * a| |1 - τ * b|
    0 ≤ ε ∧ ε < 1 ∧ ‖P_perp - (τ : ℂ) • Q‖ ≤ ε ∧ (τ ≤ 1 / b → ε = 1 - τ * a) ∧
      (τ = (2 * b)⁻¹ → ε = 1 - a / (2 * b) ∧ 1 / 2 ≤ ε ∧ ε < 1) := by
  intro P_perp ε
  have hb : 0 < b := ha.trans_le hab
  have hτb_mul : τ * b < 2 := (lt_div_iff₀ hb).mp hτb
  have h1ba : 1 - τ * b ≤ 1 - τ * a := by nlinarith [hτ0.le, hab]
  have hε0 : 0 ≤ ε := le_max_of_le_left (abs_nonneg _)
  have hε1 : ε < 1 := max_lt (abs_lt.mpr ⟨by linarith, by linarith [mul_pos hτ0 ha]⟩)
    (abs_lt.mpr ⟨by linarith, by linarith [mul_pos hτ0 hb]⟩)
  let W : Submodule ℂ H := (LinearMap.ker Q.toLinearMap)ᗮ
  obtain ⟨_, _, Q₁, hQ₁_val, hQ₁_sa, hQ₁_spec⟩ :=
    isClosed_range_and_spectrum_restrict_of_spectral_gap hQ_sa ha hab hQ_spec
  have : CompleteSpace W := (Submodule.isClosed_orthogonal _).completeSpace_coe
  have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  let B₁ : W →L[ℂ] W := 1 - (τ : ℂ) • Q₁
  have hB₁_sa : IsSelfAdjoint B₁ := by
    rw [IsSelfAdjoint, star_eq_adjoint, eq_comm, eq_adjoint_iff B₁ B₁]; intro u v
    change inner ℂ (u - (τ : ℂ) • Q₁ u) v = inner ℂ u (v - (τ : ℂ) • Q₁ v)
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal]
    rw [← adjoint_inner_right Q₁ u v, (by simpa [star_eq_adjoint] using hQ₁_sa.star_eq :
      Q₁.adjoint = Q₁)]
  have hB₁_le : ‖B₁‖ ≤ ε := norm_le_of_isStarNormal_spectrum hB₁_sa.isStarNormal hε0 fun μ hμ ↦ by
    have hτ_ne : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ0.ne'
    have hmem_Q₁ : (1 - μ) / (τ : ℂ) ∈ spectrum ℂ Q₁ := by
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]; intro hunit
      have heq : algebraMap ℂ _ μ - B₁ =
          ((-(τ : ℂ)) • (1 : W →L[ℂ] W)) * (((1 - μ) / (τ : ℂ)) • (1 : W →L[ℂ] W) - Q₁) := by
        rw [Algebra.algebraMap_eq_smul_one]; ext u : 1
        change μ • u - (u - (τ : ℂ) • Q₁ u) = (-(τ : ℂ)) • (((1 - μ) / (τ : ℂ)) • u - Q₁ u)
        rw [smul_sub, smul_smul, neg_mul, mul_div_cancel₀ _ hτ_ne, neg_sub, sub_smul, one_smul,
          neg_smul]; abel
      have hneg : IsUnit ((-(τ : ℂ)) • (1 : W →L[ℂ] W)) := by
        rw [← Algebra.algebraMap_eq_smul_one]
        exact (Units.mk0 (-(τ : ℂ)) (neg_ne_zero.mpr hτ_ne)).isUnit.map (algebraMap ℂ _)
      exact hμ (spectrum.mem_resolventSet_iff.mpr (heq ▸ hneg.mul hunit))
    obtain ⟨t, ht, ht_eq⟩ := hQ₁_spec hmem_Q₁
    have hμ_eq : μ = ((1 - τ * t : ℝ) : ℂ) := by
      have : 1 - μ = (τ : ℂ) * (t : ℂ) :=
        mul_comm (t : ℂ) (τ : ℂ) ▸ (div_eq_iff hτ_ne).mp ht_eq.symm
      push_cast; linear_combination -this
    rw [hμ_eq, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have h1 : -ε ≤ 1 - τ * b :=
      by linarith [neg_le_abs (1 - τ * b), le_max_right |1 - τ * a| |1 - τ * b|]
    have h2 : 1 - τ * a ≤ ε := (le_abs_self _).trans (le_max_left _ _)
    constructor <;> nlinarith [ht.1, ht.2, hτ0.le]
  obtain ⟨_, hPp_idem, hker, _, _, _, _⟩ := starProjection_ker_orth_splitting
    (IsSelfAdjoint.one (R := H →L[ℂ] H)) (one_mul 1) hQ_sa (one_mul Q) (mul_one Q)
  have hnorm_le : ‖P_perp - (τ : ℂ) • Q‖ ≤ ε := opNorm_le_bound _ hε0 fun x ↦ by
    set u : H := P_perp x; set v : H := x - P_perp x
    have hu_mem : u ∈ (LinearMap.ker Q.toLinearMap)ᗮ := Submodule.starProjection_apply_mem _ x
    have hPv : P_perp v = 0 := by
      change P_perp (x - P_perp x) = 0
      rw [map_sub, ← comp_apply P_perp P_perp,
        show P_perp ∘L P_perp = P_perp from hPp_idem, sub_self]
    have hQv : Q v = 0 := by
      change v ∈ LinearMap.ker Q.toLinearMap; rw [← hker, LinearMap.mem_ker]; exact hPv
    have happly : (P_perp - (τ : ℂ) • Q) x = (B₁ ⟨u, hu_mem⟩ : H) := by
      rw [show x = u + v by simp [u, v], map_add]; simp only [sub_apply, smul_apply]
      rw [Submodule.starProjection_eq_self_iff.mpr hu_mem, hPv, hQv, smul_zero, sub_self, add_zero]
      simp only [B₁, sub_apply, smul_apply, Submodule.coe_sub, Submodule.coe_smul]
      rw [hQ₁_val ⟨u, hu_mem⟩]; rfl
    calc ‖(P_perp - (τ : ℂ) • Q) x‖ = ‖B₁ ⟨u, hu_mem⟩‖ := by rw [happly]; rfl
      _ ≤ ‖B₁‖ * ‖(⟨u, hu_mem⟩ : (LinearMap.ker Q.toLinearMap)ᗮ)‖ := B₁.le_opNorm _
      _ ≤ ε * ‖x‖ := mul_le_mul hB₁_le
          (Submodule.norm_starProjection_apply_le _ x) (norm_nonneg _) hε0
  have hτ_le_eq : τ ≤ 1 / b → ε = 1 - τ * a := fun hτ_le ↦ by
    have hb_nn : 0 ≤ 1 - τ * b := by
      have := mul_le_mul_of_nonneg_right hτ_le hb.le
      rw [one_div_mul_cancel hb.ne'] at this; linarith
    dsimp only [ε]; rw [abs_of_nonneg (hb_nn.trans h1ba), abs_of_nonneg hb_nn, max_eq_left h1ba]
  refine ⟨hε0, hε1, hnorm_le, hτ_le_eq, fun hτ_eq ↦ ?_⟩; subst hτ_eq
  have hle1 : (2 * b)⁻¹ ≤ 1 / b := by rw [one_div, inv_le_inv₀ (by positivity) hb]; linarith
  have ha2b : a / (2 * b) ≤ 1 / 2 := (div_le_div_iff₀ (by positivity) two_pos).mpr (by nlinarith)
  have hpos : 0 < a / (2 * b) := by positivity
  have hε_eq : ε = 1 - a / (2 * b) := by rw [hτ_le_eq hle1, inv_mul_eq_div]
  exact ⟨hε_eq, by linarith, by linarith⟩

/-- **Polynomial spectral-gap approximation bound** for a general self-adjoint operator `Q`
with `P * Q = Q = Q * P` and `spectrum ℂ Q ⊆ {0} ∪ [a, b]` (`0 < a ≤ b`) and any step size
`τ ∈ (0, 2 / b)`. -/
theorem norm_pow_sub_smul_sub_add_le_of_spectral_gap {P Q : H →L[ℂ] H}
    (hP_sa : IsSelfAdjoint P) (hP_idem : P * P = P) (hQ_sa : IsSelfAdjoint Q)
    (hPQ : P * Q = Q) (hQP : Q * P = Q)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hQ_spec : spectrum ℂ Q ⊆ ({0} : Set ℂ) ∪ (Complex.ofReal '' Set.Icc a b))
    {τ : ℝ} (hτ0 : 0 < τ) (hτb : τ < 2 / b) {r : ℕ} (hr : 1 ≤ r) :
    let P_perp : H →L[ℂ] H := (LinearMap.ker Q.toLinearMap)ᗮ.starProjection
    ‖(P - (τ : ℂ) • Q) ^ r - P + P_perp‖ ≤ (max |1 - τ * a| |1 - τ * b|) ^ r := by
  intro P_perp
  obtain ⟨_, hPp_idem, _, hPPp, hPpP, hPpQ, hQPp⟩ :=
    starProjection_ker_orth_splitting hP_sa hP_idem hQ_sa hPQ hQP
  obtain ⟨_, _, hnorm_le, _, _⟩ := norm_sub_smul_le_of_spectral_gap hQ_sa ha hab hQ_spec hτ0 hτb
  rw [(pow_sub_smul_sub_add_eq hP_idem hPp_idem hPPp hPpP hPpQ hQPp (τ : ℂ) hr).1]
  exact (norm_pow_le' _ hr).trans (pow_le_pow_left₀ (norm_nonneg _) hnorm_le r)

section AdjointMulSelfCorollaries

variable [CompleteSpace H']

omit [CompleteSpace H] in
private lemma exists_pos_norm_sub_ge_of_not_mem_Icc {T : H →L[ℂ] H} {a b t : ℝ} {P : H → Prop}
    (hnot : t < a ∨ b < t)
    (hbound : ∀ u, P u → a * ‖u‖ ^ 2 ≤ RCLike.re (inner ℂ (T u) u) ∧
      RCLike.re (inner ℂ (T u) u) ≤ b * ‖u‖ ^ 2) :
    ∃ δ > 0, ∀ u, P u → δ * ‖u‖ ≤ ‖((t : ℂ) • (1 : H →L[ℂ] H) - T) u‖ := by
  set S := (t : ℂ) • (1 : H →L[ℂ] H) - T
  have hre_sub (u : H) :
      RCLike.re (inner ℂ (S u) u) = t * ‖u‖ ^ 2 - RCLike.re (inner ℂ (T u) u) := by
    rw [show S u = (t : ℂ) • u - T u from rfl, inner_sub_left, map_sub, inner_smul_left,
      Complex.conj_ofReal, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, ← RCLike.re_to_complex, inner_self_eq_norm_sq]
  have finish (δ : ℝ) (hδ : 0 < δ) (hq : ∀ u, P u → δ * ‖u‖ ^ 2 ≤ |RCLike.re (inner ℂ (S u) u)|) :
      ∃ δ' > 0, ∀ u, P u → δ' * ‖u‖ ≤ ‖S u‖ := ⟨δ, hδ, fun u hu ↦ by
    by_cases hu0 : ‖u‖ = 0; · simp [hu0]
    have h := (hq u hu).trans <| (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm (S u) u)
    rw [sq, ← mul_assoc] at h
    exact le_of_mul_le_mul_right h (lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0))⟩
  rcases hnot with hta | hbt
  · exact finish (a - t) (sub_pos.mpr hta) fun u hu ↦ by
      have := neg_le_abs (RCLike.re (inner ℂ (S u) u)); rw [hre_sub] at this ⊢
      nlinarith [(hbound u hu).1]
  · exact finish (t - b) (sub_pos.mpr hbt) fun u hu ↦ by
      have := le_abs_self (RCLike.re (inner ℂ (S u) u)); rw [hre_sub] at this ⊢
      nlinarith [(hbound u hu).2]

private lemma isUnit_of_isSelfAdjoint_lower_bound {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {γ : ℝ} (hγ : 0 < γ) (hlow : ∀ x : H, γ * ‖x‖ ≤ ‖T x‖) : IsUnit T := by
  have hinj : LinearMap.ker T.toLinearMap = ⊥ := (Submodule.eq_bot_iff _).mpr fun x hx ↦
    norm_eq_zero.mp <| le_antisymm (nonpos_of_mul_nonpos_right
      (by simpa [show T x = 0 from hx] using hlow x) hγ) (norm_nonneg x)
  have hal : AntilipschitzWith ⟨γ⁻¹, inv_nonneg.mpr hγ.le⟩ T := T.antilipschitz_of_bound fun x ↦ by
    change ‖x‖ ≤ γ⁻¹ * ‖T x‖; rw [inv_mul_eq_div, le_div_iff₀' hγ]; exact hlow x
  have : CompleteSpace (LinearMap.range T.toLinearMap) := (by simpa [LinearMap.coe_range] using
    hal.isClosed_range : IsClosed (LinearMap.range T.toLinearMap : Set H)).completeSpace_coe
  have : (LinearMap.range T.toLinearMap).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  have hsurj : LinearMap.range T.toLinearMap = ⊤ := Submodule.eq_top_iff'.mpr fun y ↦ by
    set z := y - (LinearMap.range T.toLinearMap).starProjection y
    have hTz : T z = 0 := by
      have hsymm : T.adjoint = T := by simpa [star_eq_adjoint] using hT.star_eq
      have horth := (Submodule.mem_orthogonal _ _).mp
        (Submodule.sub_starProjection_mem_orthogonal (K := LinearMap.range T.toLinearMap) y)
        (T (T z)) (LinearMap.mem_range.mpr ⟨T z, rfl⟩)
      rw [← inner_self_eq_zero (𝕜 := ℂ), ← adjoint_inner_right, hsymm, ← inner_conj_symm,
        horth, map_zero]
    have hz0 : z = 0 := (Submodule.mem_bot ℂ).mp (by rw [← hinj]; exact hTz)
    rw [sub_eq_zero.mp hz0]; exact (LinearMap.range T.toLinearMap).starProjection_apply_mem y
  let e : H ≃L[ℂ] H := ContinuousLinearEquiv.ofBijective T hinj hsurj
  exact ⟨⟨T, e.symm.toContinuousLinearMap, ext e.apply_symm_apply, ext e.symm_apply_apply⟩, rfl⟩

/-- **Algebraic reduction and exact kernel identities** for `C = A.adjoint ∘L A`. -/
theorem adjoint_mul_self_reduction_and_ker {P P_perp : H →L[ℂ] H} {A : H →L[ℂ] H'}
    (hP_sa : IsSelfAdjoint P) (hPp_sa : IsSelfAdjoint P_perp) (hPp_idem : P_perp * P_perp = P_perp)
    (hAP : A ∘L P = A) (hA_diff : ∀ x, A (P x - P_perp x) = 0)
    {a : ℝ} (ha : 0 < a) (hlow : ∀ x, P_perp x = x → a * ‖x‖ ^ 2 ≤ ‖A x‖ ^ 2) :
    let C : H →L[ℂ] H := A.adjoint ∘L A
    IsSelfAdjoint C ∧ C * P = C ∧ P * C = C ∧ C * P_perp = C ∧ P_perp * C = C ∧
      LinearMap.ker C.toLinearMap = LinearMap.ker P_perp.toLinearMap := by
  intro C
  have hAPp : A ∘L P_perp = A := apply_eq_comp_proj_perp hAP hA_diff
  have hC_sa : IsSelfAdjoint C := by
    rw [IsSelfAdjoint, star_eq_adjoint, adjoint_comp, adjoint_adjoint]
  have hCP : C * P = C := by change (A.adjoint ∘L A) ∘L P = _; rw [comp_assoc, hAP]
  have hCPp : C * P_perp = C := by change (A.adjoint ∘L A) ∘L P_perp = _; rw [comp_assoc, hAPp]
  refine ⟨hC_sa, hCP, ?_, hCPp, ?_, ?_⟩
  · have h := congrArg star hCP; rwa [star_mul, hP_sa.star_eq, hC_sa.star_eq] at h
  · have h := congrArg star hCPp; rwa [star_mul, hPp_sa.star_eq, hC_sa.star_eq] at h
  · rw [show C = A.adjoint ∘L A from rfl, ker_adjoint_comp_self]; ext x
    simp only [LinearMap.mem_ker, coe_coe]
    have hAx : A x = A (P_perp x) := (DFunLike.congr_fun hAPp x).symm
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [hAx, h0, map_zero]⟩
    have hle := hlow (P_perp x) (DFunLike.congr_fun hPp_idem x)
    rw [← hAx, h0, norm_zero, zero_pow two_ne_zero] at hle
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
      (nonpos_of_mul_nonpos_right hle ha) (sq_nonneg _)))

/-- **Uniform spectral gap inclusion** for `A.adjoint ∘L A`. -/
theorem spectrum_adjoint_mul_self_subset_zero_union_Icc {P P_perp : H →L[ℂ] H} {A : H →L[ℂ] H'}
    (hPp_sa : IsSelfAdjoint P_perp) (hPp_idem : P_perp * P_perp = P_perp)
    (hAP : A ∘L P = A) (hA_diff : ∀ x, A (P x - P_perp x) = 0)
    {a b : ℝ} (hbound : ∀ x, P_perp x = x → a * ‖x‖ ^ 2 ≤ ‖A x‖ ^ 2 ∧ ‖A x‖ ^ 2 ≤ b * ‖x‖ ^ 2) :
    spectrum ℂ (A.adjoint ∘L A) ⊆ ({0} : Set ℂ) ∪ (Complex.ofReal '' Set.Icc a b) := by
  set C : H →L[ℂ] H := A.adjoint ∘L A
  have hC_sa : IsSelfAdjoint C := by
    rw [IsSelfAdjoint, star_eq_adjoint, adjoint_comp, adjoint_adjoint]
  have hCPp : C * P_perp = C := by
    change (A.adjoint ∘L A) ∘L P_perp = _; rw [comp_assoc, apply_eq_comp_proj_perp hAP hA_diff]
  have hPpC : P_perp * C = C := by
    have h := congrArg star hCPp; rwa [star_mul, hPp_sa.star_eq, hC_sa.star_eq] at h
  intro z hz; by_cases hz0 : z = 0; · exact Or.inl hz0
  right; have hz_re : (z.re : ℂ) = z := (hC_sa.mem_spectrum_eq_re hz).symm
  refine ⟨z.re, by_contra fun hnot ↦ ?_, hz_re⟩
  have ht0 : z.re ≠ 0 := fun h ↦ hz0 (by rw [← hz_re, h]; simp)
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
  set t := z.re; set T := (t : ℂ) • (1 : H →L[ℂ] H) - C
  have hT_sa : IsSelfAdjoint T := by
    rw [IsSelfAdjoint, star_sub, hC_sa.star_eq, star_smul, star_one, Complex.star_def,
      Complex.conj_ofReal]
  obtain ⟨δ₁, hδ₁_pos, hTu_low⟩ := exists_pos_norm_sub_ge_of_not_mem_Icc (T := C) (t := t)
    (P := fun u ↦ P_perp u = u) hnot fun u hu ↦ by
      rw [show RCLike.re (inner ℂ (C u) u) = ‖A u‖ ^ 2 by
        change RCLike.re (inner ℂ (A.adjoint (A u)) u) = ‖A u‖ ^ 2
        rw [adjoint_inner_left, inner_self_eq_norm_sq]]
      exact hbound u hu
  set γ := min δ₁ |t|; have hγ : 0 < γ := lt_min hδ₁_pos (abs_pos.mpr ht0)
  have hPp_adj : P_perp.adjoint = P_perp := by simpa [star_eq_adjoint] using hPp_sa.star_eq
  refine hz (hz_re ▸ ?_); rw [spectrum.mem_resolventSet_iff, Algebra.algebraMap_eq_smul_one]
  refine isUnit_of_isSelfAdjoint_lower_bound hT_sa hγ fun x ↦ ?_
  set u := P_perp x; set v := x - P_perp x
  have hu_idem : P_perp u = u := DFunLike.congr_fun hPp_idem x
  have hPpv : P_perp v = 0 := by change P_perp (x - u) = 0; rw [map_sub, hu_idem, sub_self]
  have hTv : T v = (t : ℂ) • v := by
    have h := DFunLike.congr_fun hCPp v; change C (P_perp v) = C v at h
    rw [hPpv, map_zero] at h; simp [T, ← h]
  have hTorth : inner ℂ (T u) (T v) = 0 := by
    have hP_Tu : P_perp (T u) = T u := by
      have hCu : P_perp (C u) = C u := DFunLike.congr_fun hPpC u; simp [T, map_sub, hu_idem, hCu]
    rw [hTv, ← hP_Tu, ← hPp_adj, adjoint_inner_left, map_smul, hPpv, smul_zero, inner_zero_right]
  have hxorth : inner ℂ u v = 0 := by
    rw [← hu_idem, ← hPp_adj, adjoint_inner_left, hPpv, inner_zero_right]
  have hTx_pyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (T u) (T v) hTorth
  rw [← map_add, show u + v = x by simp [u, v], hTv, norm_smul, Complex.norm_real,
    Real.norm_eq_abs] at hTx_pyth
  have hx_pyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u v hxorth
  rw [show u + v = x by simp [u, v]] at hx_pyth
  have h1 := (mul_le_mul_of_nonneg_right (min_le_left δ₁ |t|) (norm_nonneg u)).trans
    (hTu_low u hu_idem)
  have h2 : γ ^ 2 * ‖u‖ ^ 2 ≤ ‖T u‖ ^ 2 := by
    nlinarith [mul_self_le_mul_self (mul_nonneg hγ.le (norm_nonneg u)) h1]
  have h3 : γ ^ 2 * ‖v‖ ^ 2 ≤ |t| ^ 2 * ‖v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith [min_le_right δ₁ |t|, abs_nonneg t]) (sq_nonneg _)
  have hsq : (γ * ‖x‖) ^ 2 ≤ ‖T x‖ ^ 2 := by
    nlinarith [sq ‖T x‖, sq ‖T u‖, sq (|t| * ‖v‖), sq ‖x‖, sq ‖u‖, sq ‖v‖, mul_pow |t| ‖v‖ 2,
      mul_pow γ ‖x‖ 2]
  nlinarith [norm_nonneg (T x), mul_nonneg hγ.le (norm_nonneg x)]

end AdjointMulSelfCorollaries

end ApproxProjection

/-! ## Part 2: Spectrum inclusion, resolvent norm bound, circle Riesz recovery, and perturbations -/

section SpectrumAndRiesz

section AlgebraicResolvent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Idempotent projection resolvent formula:** for `C₀ * C₀ = C₀` and `z ∉ {0, 1}`,
`Ring.inverse (z • 1 - C₀) = z⁻¹ • (1 - C₀) + (z - 1)⁻¹ • C₀ = z⁻¹ • 1 + (z * (z - 1))⁻¹ • C₀`. -/
theorem inverse_sub_of_mul_self_eq {C₀ : E →L[ℂ] E} (hC₀ : C₀ * C₀ = C₀)
    {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    IsUnit (z • (1 : E →L[ℂ] E) - C₀) ∧
      Ring.inverse (z • (1 : E →L[ℂ] E) - C₀) = z⁻¹ • (1 - C₀) + (z - 1)⁻¹ • C₀ ∧
      Ring.inverse (z • (1 : E →L[ℂ] E) - C₀) = z⁻¹ • (1 : E →L[ℂ] E) + (z * (z - 1))⁻¹ • C₀ := by
  have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  let R : E →L[ℂ] E := z⁻¹ • (1 - C₀) + (z - 1)⁻¹ • C₀
  have hm : (z • (1 : E →L[ℂ] E) - C₀) * (1 - C₀) = z • (1 - C₀) ∧
      (z • (1 : E →L[ℂ] E) - C₀) * C₀ = (z - 1) • C₀ ∧
      (1 - C₀) * (z • (1 : E →L[ℂ] E) - C₀) = z • (1 - C₀) ∧
      C₀ * (z • (1 : E →L[ℂ] E) - C₀) = (z - 1) • C₀ := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, hC₀, sub_self, sub_zero, sub_smul, one_smul, smul_sub]; abel_nf
  let u : (E →L[ℂ] E)ˣ := ⟨z • (1 : E →L[ℂ] E) - C₀, R,
    by dsimp only [R]; rw [mul_add, mul_smul_comm, mul_smul_comm, hm.1, hm.2.1, smul_smul,
      smul_smul, inv_mul_cancel₀ hz0, inv_mul_cancel₀ hz1', one_smul, one_smul, sub_add_cancel],
    by dsimp only [R]; rw [add_mul, smul_mul_assoc, smul_mul_assoc, hm.2.2.1, hm.2.2.2, smul_smul,
      smul_smul, inv_mul_cancel₀ hz0, inv_mul_cancel₀ hz1', one_smul, one_smul, sub_add_cancel]⟩
  refine ⟨⟨u, rfl⟩, Ring.inverse_unit u, ?_⟩; rw [Ring.inverse_unit u]
  have hcoef : (z - 1)⁻¹ - z⁻¹ = (z * (z - 1))⁻¹ := by field_simp [hz0, hz1']; ring
  change R = _; dsimp only [R]; rw [smul_sub, sub_add_eq_add_sub, add_sub_assoc, ← sub_smul, hcoef]

/-- **`P`-splitting resolvent identity:** if `P * C = C`, `z • 1 - C` is invertible, and `z ≠ 0`,
then `Ring.inverse (z • 1 - C) = P * Ring.inverse (z • 1 - C) + z⁻¹ • (1 - P)`. -/
theorem inverse_sub_eq_mul_add_inv_smul_one_sub {P C : E →L[ℂ] E} (hPC : P * C = C) {z : ℂ}
    (hC : IsUnit (z • (1 : E →L[ℂ] E) - C)) (hz0 : z ≠ 0) :
    Ring.inverse (z • (1 : E →L[ℂ] E) - C) =
      P * Ring.inverse (z • (1 : E →L[ℂ] E) - C) + z⁻¹ • (1 - P) := by
  set Rz := Ring.inverse (z • (1 : E →L[ℂ] E) - C)
  have h2 : z • ((1 - P) * Rz) = 1 - P := by
    rw [← smul_mul_assoc, show z • (1 - P) = (1 - P) * (z • (1 : E →L[ℂ] E) - C) by rw [mul_sub,
      mul_smul_comm, mul_one, sub_mul, one_mul, hPC, sub_self, sub_zero], mul_assoc,
      Ring.mul_inverse_cancel _ hC, mul_one]
  have h3 : (1 - P) * Rz = z⁻¹ • (1 - P) := by
    simpa [smul_smul, inv_mul_cancel₀ hz0] using congrArg (fun X : E →L[ℂ] E ↦ z⁻¹ • X) h2
  rw [sub_mul, one_mul] at h3; exact eq_add_of_sub_eq' h3

/-- **Inductive order-`k` resolvent expansion:** `R_t = R_t * A_k + B_k`. -/
theorem inverse_sub_eq_sum_range_add_mul_pow {C C₀ : E →L[ℂ] E} {z : ℂ}
    (hC : IsUnit (z • (1 : E →L[ℂ] E) - C)) (hC₀ : IsUnit (z • (1 : E →L[ℂ] E) - C₀)) (k : ℕ) :
    let R_t := Ring.inverse (z • (1 : E →L[ℂ] E) - C)
    let R₀ := Ring.inverse (z • (1 : E →L[ℂ] E) - C₀)
    R_t = R_t * ((C - C₀) * R₀) ^ k + ∑ j ∈ Finset.range k, R₀ * ((C - C₀) * R₀) ^ j := by
  intro R_t R₀; induction k with
  | zero => simp
  | succ k ih =>
    have hstep : R_t = R₀ + R_t * ((C - C₀) * R₀) := by
      have h := spectrum.resolvent_sub_resolvent
        (show z ∈ resolventSet ℂ C from by
          rwa [spectrum.mem_resolventSet_iff, Algebra.algebraMap_eq_smul_one])
        (show z ∈ resolventSet ℂ C₀ from by
          rwa [spectrum.mem_resolventSet_iff, Algebra.algebraMap_eq_smul_one])
      simp only [resolvent, Algebra.algebraMap_eq_smul_one] at h
      rw [mul_assoc] at h; exact eq_add_of_sub_eq' (by simpa [add_comm] using h)
    calc R_t = (R₀ + R_t * ((C - C₀) * R₀)) * ((C - C₀) * R₀) ^ k +
            ∑ j ∈ Finset.range k, R₀ * ((C - C₀) * R₀) ^ j := by nth_rw 1 [ih, hstep]
      _ = R_t * ((C - C₀) * R₀) ^ (k + 1) +
            ∑ j ∈ Finset.range (k + 1), R₀ * ((C - C₀) * R₀) ^ j := by
          rw [add_mul, mul_assoc, ← pow_succ', Finset.sum_range_succ]; abel

/-- **`P`-split inductive order-`k` resolvent expansion:**
`R_t = P * R_t * A_k + z⁻¹ • (1 - P) * A_k + B_k`. -/
theorem inverse_sub_eq_split_add_sum_range {P C C₀ : E →L[ℂ] E} (hPC : P * C = C) {z : ℂ}
    (hC : IsUnit (z • (1 : E →L[ℂ] E) - C)) (hC₀ : IsUnit (z • (1 : E →L[ℂ] E) - C₀))
    (hz0 : z ≠ 0) (k : ℕ) :
    let R_t := Ring.inverse (z • (1 : E →L[ℂ] E) - C)
    let R₀ := Ring.inverse (z • (1 : E →L[ℂ] E) - C₀)
    let A_k := ((C - C₀) * R₀) ^ k
    let B_k := ∑ j ∈ Finset.range k, R₀ * ((C - C₀) * R₀) ^ j
    R_t = P * R_t * A_k + z⁻¹ • (1 - P) * A_k + B_k := by
  intro R_t R₀ A_k B_k; dsimp only [R_t, R₀, A_k, B_k]
  nth_rw 1 [inverse_sub_eq_sum_range_add_mul_pow hC hC₀ k,
    inverse_sub_eq_mul_add_inv_smul_one_sub hPC hC hz0]; rw [add_mul]

end AlgebraicResolvent

section HilbertSpectrumAndRiesz

open TauCeti.Contour

private lemma isSpectralCycle_toPMap_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E →L[ℂ] E} {S : Set ℂ} {Ω : Cycle}
    (hΩ : Ω.IsIn (resolventSet ℂ A)) (hsub : S ⊆ spectrum ℂ A) (hc : IsCompact S)
    (hsd : IsClosed (spectrum ℂ A \ S))
    (hw1 : ∀ z ∈ S, Ω.windingNumber z = 1) (hw0 : ∀ z ∈ spectrum ℂ A \ S, Ω.windingNumber z = 0) :
    (A.toLinearMap.toPMap ⊤).IsSpectralCycle S Ω :=
  { isIn_resolventSet := Cycle.isIn_iff.mpr fun z hz ↦
      (mem_resolventSet_toPMap_top_iff A z).mpr (Cycle.isIn_iff.mp hΩ hz)
    subset_spectrum := by rwa [spectrum_toPMap_top]
    isCompact := hc
    isClosed_sdiff := by rwa [spectrum_toPMap_top]
    windingNumber_eq_one := hw1
    windingNumber_eq_zero := fun z hz ↦ hw0 z (by rwa [spectrum_toPMap_top] at hz) }

private lemma rieszProjection_eq_one_of_isSpectralCycle {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {A : E →L[ℂ] E} {Ω : Cycle}
    (hsc : (A.toLinearMap.toPMap ⊤).IsSpectralCycle (spectrum ℂ A) Ω) :
    (A.toLinearMap.toPMap ⊤).rieszProjection Ω = 1 := by
  set RProj := (A.toLinearMap.toPMap ⊤).rieszProjection Ω
  set N := LinearMap.ker RProj.toLinearMap
  have : CompleteSpace N := (LinearPMap.isClosed_ker_rieszProjection _ Ω).completeSpace_coe
  let A_N : N →L[ℂ] N := (A.comp N.subtypeL).codRestrict N fun x ↦
    (LinearPMap.isInvariant_ker_rieszProjection hsc.isIn_resolventSet).apply_mem
      ⟨(x : E), Submodule.mem_top⟩ x.2
  have hAN_eq : A_N.toLinearMap.toPMap ⊤ = LinearPMap.spectralPartOnKer hsc.isIn_resolventSet :=
    LinearPMap.ext (by ext u; exact iff_of_true trivial (by
      rw [LinearPMap.mem_spectralPartOnKer_domain]; trivial)) fun x _ _ ↦
      Subtype.ext (by rw [LinearPMap.coe_spectralPartOnKer_apply]; rfl)
  have : Subsingleton N := by
    by_contra hnot; have : Nontrivial N := not_subsingleton_iff_nontrivial.mp hnot
    obtain ⟨x, y, hxy⟩ := exists_pair_ne N
    have : Nontrivial (N →L[ℂ] N) :=
      ⟨⟨1, 0, fun h ↦ hxy <| sub_eq_zero.mp <| by simpa using DFunLike.congr_fun h (x - y)⟩⟩
    obtain ⟨s₀, hs₀⟩ := spectrum.nonempty A_N
    rw [← spectrum_toPMap_top, hAN_eq, LinearPMap.spectrum_spectralPartOnKer hsc,
      spectrum_toPMap_top, Set.sdiff_self] at hs₀; exact hs₀
  ext u : 1; exact (sub_eq_zero.mp (congrArg Subtype.val (Subsingleton.elim (⟨u - RProj u, by
    change RProj (u - RProj u) = 0; rw [RProj.map_sub,
      LinearPMap.rieszProjection_apply_idem hsc, sub_self]⟩ : N) 0))).symm

private lemma cycleIntegral_resolvent_eq_self_of_spectrum_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {A : E →L[ℂ] E} {a b : ℝ}
    (hA_spec : spectrum ℂ A ⊆ Complex.ofReal '' Set.Icc a b) {c : ℂ} {R : ℝ}
    (hencl : ∀ t ∈ Set.Icc a b, ‖(t : ℂ) - c‖ < R) :
    let Ω : Cycle := circleCycle c R
    (∀ z ∈ Cycle.trace Ω, z ∈ resolventSet ℂ A) ∧ ∀ u : E,
      ContinuousOn (fun z ↦ resolvent A z u) (Cycle.trace Ω) ∧
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • Cycle.integral (fun z ↦ resolvent A z u) Ω = u := by
  intro Ω
  have hΩ : Ω.IsIn (resolventSet ℂ A) := Cycle.isIn_iff.mpr fun z hz ↦ by_contra fun h ↦ by
    obtain ⟨t, ht, htz⟩ := hA_spec h
    have hR : 0 < R := (norm_nonneg ((t : ℂ) - c)).trans_lt (hencl t ht)
    rw [Cycle.trace_circleCycle, abs_of_pos hR, Metric.mem_sphere, Complex.dist_eq, ← htz] at hz
    linarith [hencl t ht]
  have hsc := isSpectralCycle_toPMap_top hΩ Subset.rfl (spectrum.isCompact A)
    (by rw [Set.sdiff_self]; exact isClosed_empty)
    (fun z hz ↦ by
      obtain ⟨t, ht, rfl⟩ := hA_spec hz
      exact Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
        (by simpa [Complex.dist_eq] using hencl t ht))
    (fun z hz ↦ by rw [Set.sdiff_self] at hz; exact hz.elim)
  have hP1 := rieszProjection_eq_one_of_isSpectralCycle hsc
  refine ⟨fun z hz ↦ Cycle.isIn_iff.mp hΩ hz, fun u ↦ ⟨?_, ?_⟩⟩
  · exact ((apply ℂ E u).continuous.comp_continuousOn ((A.toLinearMap.toPMap ⊤)
      |>.analyticOnNhd_resolvent.continuousOn.mono (Cycle.isIn_iff.mp hsc.isIn_resolventSet))).congr
      fun z hz ↦ (DFunLike.congr_fun (resolvent_toPMap_top A (Cycle.isIn_iff.mp hΩ hz)) u).symm
  · have h1 := DFunLike.congr_fun hP1 u
    rw [LinearPMap.rieszProjection_def, LinearPMap.rieszIntegral_apply hsc.isIn_resolventSet
      continuousOn_const, Cycle.integral_congr fun z hz ↦ by
        rw [one_smul, resolvent_toPMap_top A (Cycle.isIn_iff.mp hΩ hz)]] at h1
    exact h1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Explicit resolvent invertibility and norm bound** for any self-adjoint `Q` with
`spectrum ℂ Q ⊆ {0} ∪ [a, b]`: when `z ≠ 0` and `∀ t ∈ Set.Icc a b, δ ≤ ‖z - (t : ℂ)‖`
(`0 < δ`), `z • 1 - Q` is invertible and `‖Ring.inverse (z • 1 - Q)‖ ≤ (min ‖z‖ δ)⁻¹`. -/
theorem isUnit_and_norm_inverse_sub_le {Q : H →L[ℂ] H} (hQ_sa : IsSelfAdjoint Q)
    {a b : ℝ} (hQ_spec : spectrum ℂ Q ⊆ ({0} : Set ℂ) ∪ (Complex.ofReal '' Set.Icc a b))
    {z : ℂ} (hz0 : z ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hdist : ∀ t ∈ Set.Icc a b, δ ≤ ‖z - (t : ℂ)‖) :
    IsUnit (z • (1 : H →L[ℂ] H) - Q) ∧
      ‖Ring.inverse (z • (1 : H →L[ℂ] H) - Q)‖ ≤ (min ‖z‖ δ)⁻¹ := by
  set γ := min ‖z‖ δ; have hγ : 0 < γ := lt_min (norm_pos_iff.mpr hz0) hδ
  have hu : IsUnit (z • (1 : H →L[ℂ] H) - Q) := by
    rw [← Algebra.algebraMap_eq_smul_one]; by_contra hnot
    rcases hQ_spec (spectrum.mem_iff.mpr hnot) with rfl | ⟨t, ht, rfl⟩
    · exact hz0 rfl
    · have := hdist t ht; rw [sub_self, norm_zero] at this; linarith
  refine ⟨hu, ?_⟩
  set U := z • (1 : H →L[ℂ] H) - Q; set Rz : H →L[ℂ] H := Ring.inverse U
  have hR_right : U * Rz = 1 := Ring.mul_inverse_cancel U hu
  have hR_left : Rz * U = 1 := Ring.inverse_mul_cancel U hu
  have hcomm_u : U * star U = star U * U := by
    dsimp only [U]; rw [star_sub, star_smul, star_one, hQ_sa.star_eq]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub,
      smul_smul, mul_comm z (star z)]; abel
  have hRz_normal : IsStarNormal Rz := ⟨by
    rw [Commute, SemiconjBy]
    have h1 : (star U * U) * (Rz * star Rz) = 1 := by
      rw [mul_assoc (star U) U, ← mul_assoc U Rz, hR_right, one_mul,
        ← star_mul Rz U, hR_left, star_one]
    have h2 : (star U * U) * (star Rz * Rz) = 1 := by
      rw [← hcomm_u, mul_assoc U (star U), ← mul_assoc (star U) (star Rz) Rz, ← star_mul Rz U,
        hR_left, star_one, one_mul, hR_right]
    exact (hu.star.mul hu).mul_left_cancel (h2.trans h1.symm)⟩
  refine norm_le_of_isStarNormal_spectrum hRz_normal (inv_nonneg.mpr hγ.le) fun μ hμ ↦ ?_
  by_cases hμ0 : μ = 0; · simpa [hμ0] using inv_nonneg.mpr hγ.le
  have hmem_Q : z - μ⁻¹ ∈ spectrum ℂ Q := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]; intro hw
    have hfac : (μ • (1 : H →L[ℂ] H)) * (((z - μ⁻¹) • (1 : H →L[ℂ] H) - Q) * Rz) =
        algebraMap ℂ (H →L[ℂ] H) μ - Rz := by
      rw [Algebra.algebraMap_eq_smul_one, smul_one_mul,
        show ((z - μ⁻¹) • (1 : H →L[ℂ] H) - Q) * Rz = 1 - μ⁻¹ • Rz by
          rw [show (z - μ⁻¹) • (1 : H →L[ℂ] H) - Q = U - μ⁻¹ • 1 by
              dsimp only [U]; rw [sub_smul]; abel,
            sub_mul, hR_right, smul_mul_assoc, one_mul],
        smul_sub, smul_smul, mul_inv_cancel₀ hμ0, one_smul]
    exact hμ (spectrum.mem_resolventSet_iff.mpr (hfac ▸
      (((Algebra.algebraMap_eq_smul_one (A := H →L[ℂ] H) μ ▸
        (Units.mk0 μ hμ0).isUnit.map (algebraMap ℂ (H →L[ℂ] H)))).mul
          (hw.mul ⟨⟨Rz, U, hR_left, hR_right⟩, rfl⟩))))
  have hdist_γ : γ ≤ ‖μ⁻¹‖ := by
    rcases hQ_spec hmem_Q with h0 | ⟨t, ht, ht_eq⟩
    · rw [← sub_eq_zero.mp h0]; exact min_le_left _ _
    · rw [← show z - (t : ℂ) = μ⁻¹ by linear_combination -ht_eq]
      exact (min_le_right _ _).trans (hdist t ht)
  rw [norm_inv] at hdist_γ; exact (le_inv_comm₀ hγ (norm_pos_iff.mpr hμ0)).mp hdist_γ

/-- **Circle Riesz recovery and spectral-cycle property** for any self-adjoint `Q` with
`spectrum ℂ Q ⊆ {0} ∪ [a, b]` (`0 < a ≤ b`) and any circle `C(c_center, R_rad)` enclosing
`[a, b]` with `0` strictly outside (`R_rad < ‖c_center‖`). -/
theorem isSpectralCycle_and_circleIntegral_inverse_sub_eq {Q : H →L[ℂ] H}
    (hQ_sa : IsSelfAdjoint Q) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hQ_spec : spectrum ℂ Q ⊆ ({0} : Set ℂ) ∪ (Complex.ofReal '' Set.Icc a b))
    {c_center : ℂ} {R_rad : ℝ} (h0_out : R_rad < ‖c_center‖)
    (hencl : ∀ t : ℝ, t ∈ Set.Icc a b → ‖(t : ℂ) - c_center‖ < R_rad) :
    let P_perp : H →L[ℂ] H := (LinearMap.ker Q.toLinearMap)ᗮ.starProjection
    let Ω : Cycle := circleCycle c_center R_rad
    (Q.toLinearMap.toPMap ⊤).IsSpectralCycle
      (spectrum ℂ Q ∩ (Complex.ofReal '' Set.Icc a b)) Ω ∧
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        ∮ z in C(c_center, R_rad), Ring.inverse (z • (1 : H →L[ℂ] H) - Q) = P_perp := by
  intro P_perp Ω
  have hR_pos : 0 < R_rad :=
    (norm_nonneg ((a : ℂ) - c_center)).trans_lt (hencl a (Set.left_mem_Icc.mpr hab))
  let W : Submodule ℂ H := (LinearMap.ker Q.toLinearMap)ᗮ
  have : CompleteSpace W := (Submodule.isClosed_orthogonal _).completeSpace_coe
  have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  obtain ⟨_, _, _, _, _, _, hQPp⟩ := starProjection_ker_orth_splitting
    (IsSelfAdjoint.one (R := H →L[ℂ] H)) (one_mul 1) hQ_sa (one_mul Q) (mul_one Q)
  obtain ⟨_, _, Q_W, hQW_val, _, hQW_spec⟩ :=
    isClosed_range_and_spectrum_restrict_of_spectral_gap hQ_sa ha hab hQ_spec
  have htr : Cycle.trace Ω = Metric.sphere c_center R_rad := by
    rw [Cycle.trace_circleCycle, abs_of_pos hR_pos]
  have h0_not_tr : (0 : ℂ) ∉ Cycle.trace Ω := by
    rw [htr, Metric.mem_sphere, dist_zero_left]; exact h0_out.ne'
  have hΩ_Q_res : Ω.IsIn (resolventSet ℂ Q) := Cycle.isIn_iff.mpr fun z hz ↦ by_contra fun h ↦ by
    rcases hQ_spec h with h0 | ⟨t, ht, htz⟩
    · exact h0_not_tr (h0 ▸ hz)
    · rw [htr, Metric.mem_sphere, Complex.dist_eq, ← htz] at hz; linarith [hencl t ht]
  have hspec_sdiff : spectrum ℂ Q \ (spectrum ℂ Q ∩ (Complex.ofReal '' Set.Icc a b)) ⊆ {0} :=
    fun z ⟨hz_sp, hz_not⟩ ↦ (hQ_spec hz_sp).elim id fun hzI ↦ (hz_not ⟨hz_sp, hzI⟩).elim
  have hsc_Q := isSpectralCycle_toPMap_top hΩ_Q_res Set.inter_subset_left
    ((spectrum.isCompact Q).inter_right (isCompact_Icc.image Complex.continuous_ofReal).isClosed)
    (Set.subsingleton_singleton.anti hspec_sdiff).isClosed
    (fun z ⟨_, ⟨t, ht, htz⟩⟩ ↦ htz ▸ Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
      (by simpa [Complex.dist_eq] using hencl t ht))
    (fun z hz ↦ (hspec_sdiff hz).symm ▸ Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist
      hR_pos.le (by simpa [dist_zero_left] using h0_out))
  have hriesz_eq : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      ∮ z in C(c_center, R_rad), Ring.inverse (z • (1 : H →L[ℂ] H) - Q) =
      (Q.toLinearMap.toPMap ⊤).rieszProjection Ω := by
    rw [LinearPMap.rieszProjection_def, LinearPMap.rieszIntegral_def, Cycle.integral_circleCycle]
    congr 1; refine circleIntegral.integral_congr hR_pos.le fun z hz ↦ ?_
    have hzQ := Cycle.isIn_iff.mp hΩ_Q_res (by rwa [htr])
    rw [one_smul, resolvent_toPMap_top Q hzQ, resolvent, Algebra.algebraMap_eq_smul_one]
  refine ⟨hsc_Q, ?_⟩; rw [hriesz_eq]
  obtain ⟨hΩ_QW_res, hQW_int⟩ := cycleIntegral_resolvent_eq_self_of_spectrum_Icc hQW_spec hencl
  have hP_on_W : ∀ u : W, (Q.toLinearMap.toPMap ⊤).rieszProjection Ω (u : H) = (u : H) := fun u ↦ by
    have hres_W : ∀ z ∈ Cycle.trace Ω,
        (Q.toLinearMap.toPMap ⊤).resolvent z (u : H) = (resolvent Q_W z u : H) := fun z hz ↦ by
      have hzQ := Cycle.isIn_iff.mp hΩ_Q_res hz; have hzQW := hΩ_QW_res z hz
      have hQW_mul : (algebraMap ℂ (H →L[ℂ] H) z - Q) ((resolvent Q_W z u : W) : H) =
          (u : H) := by
        have h1 := DFunLike.congr_fun (Ring.mul_inverse_cancel _ hzQW) u; rw [← resolvent] at h1
        simpa [Algebra.algebraMap_eq_smul_one, mul_apply, sub_apply, smul_apply, one_apply,
          hQW_val] using congrArg Subtype.val h1
      rw [resolvent_toPMap_top Q hzQ, ← hQW_mul, ← comp_apply (resolvent Q z)]
      have hQ_mul :=
        DFunLike.congr_fun (Ring.inverse_mul_cancel _ hzQ) ((resolvent Q_W z u : W) : H)
      rw [← resolvent] at hQ_mul; exact hQ_mul
    rw [LinearPMap.rieszProjection_def,
      LinearPMap.rieszIntegral_apply hsc_Q.isIn_resolventSet continuousOn_const]
    have hcongr : Cycle.integral (fun z ↦
        (1 : ℂ) • (Q.toLinearMap.toPMap ⊤).resolvent z (u : H)) Ω =
        Cycle.integral (fun z ↦ W.subtypeL (resolvent Q_W z u)) Ω :=
      Cycle.integral_congr fun z hz ↦ by simp [hres_W z hz]
    obtain ⟨hcont, hint⟩ := hQW_int u
    rw [hcongr, Cycle.integral_comp_comm (fun _ hγ ↦
      Cycle.intervalIntegrable_of_mem_support hcont hγ) W.subtypeL, ← W.subtypeL.map_smul]
    exact congrArg Subtype.val hint
  have hres_orth : ∀ z ∈ Cycle.trace Ω, ∀ v ∈ Wᗮ,
      (Q.toLinearMap.toPMap ⊤).resolvent z v = z⁻¹ • v := fun z hz v hv ↦ by
    have hzQ := Cycle.isIn_iff.mp hΩ_Q_res hz; have hz0 : z ≠ 0 := fun h ↦ h0_not_tr (h ▸ hz)
    have hQv : Q v = 0 := by
      have h := DFunLike.congr_fun hQPp v; change Q (P_perp v) = Q v at h
      rw [← h, (Submodule.starProjection_apply_eq_zero_iff (K := W)).mpr hv, map_zero]
    rw [resolvent_toPMap_top Q hzQ]; nth_rw 1 [← show (algebraMap ℂ (H →L[ℂ] H) z - Q) (z⁻¹ • v) =
      v by change z • (z⁻¹ • v) - Q (z⁻¹ • v) = v; rw [smul_smul, mul_inv_cancel₀ hz0, one_smul,
        map_smul, hQv, smul_zero, sub_zero]]
    rw [← comp_apply (resolvent Q z)]
    exact DFunLike.congr_fun (Ring.inverse_mul_cancel _ hzQ) (z⁻¹ • v) ▸ rfl
  have hP_on_orth : ∀ v ∈ Wᗮ, (Q.toLinearMap.toPMap ⊤).rieszProjection Ω v = 0 := fun v hv ↦ by
    have hwn := Cycle.windingNumber_eq_integral_of_not_mem_trace Ω h0_not_tr
    rw [Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hR_pos.le
      (by simpa [dist_zero_left] using h0_out)] at hwn; simp only [sub_zero] at hwn
    rw [LinearPMap.rieszProjection_def, LinearPMap.rieszIntegral_apply hsc_Q.isIn_resolventSet
      continuousOn_const, Cycle.integral_congr (fun s hs ↦ by rw [one_smul, hres_orth s hs v hv]),
      Cycle.integral_smul_const, smul_smul, ← hwn, zero_smul]
  ext x; conv_lhs => rw [show x = W.starProjection x + (x - W.starProjection x) by abel]
  rw [map_add, hP_on_W ⟨W.starProjection x, W.starProjection_apply_mem x⟩,
    hP_on_orth _ (Submodule.sub_starProjection_mem_orthogonal x), add_zero]

end HilbertSpectrumAndRiesz

end SpectrumAndRiesz

end ContinuousLinearMap

/-! ## Elementary Cauchy residue integrals and first-order & series Riesz perturbations -/

namespace Complex

/-- **Five elementary Cauchy residue integrals** on any circle `C(c_center, R_rad)` with `0`
strictly outside (`R_rad < ‖c_center‖`) and `1` strictly inside (`‖(1 : ℂ) - c_center‖ < R_rad`). -/
theorem circleIntegral_five_cauchy_residues {c_center : ℂ} {R_rad : ℝ}
    (h0_out : R_rad < ‖c_center‖) (h1_in : ‖(1 : ℂ) - c_center‖ < R_rad) :
    let κ : ℂ := (2 * (Real.pi : ℂ) * Complex.I)⁻¹
    κ * (∮ z in C(c_center, R_rad), z⁻¹) = 0 ∧ κ * (∮ z in C(c_center, R_rad), (z - 1)⁻¹) = 1 ∧
      κ * (∮ z in C(c_center, R_rad), (z ^ 2)⁻¹) = 0 ∧
      κ * (∮ z in C(c_center, R_rad), ((z - 1) ^ 2)⁻¹) = 0 ∧
      κ * (∮ z in C(c_center, R_rad), (z * (z - 1))⁻¹) = 1 := by
  open TauCeti.Contour in
  intro κ
  have hR : 0 < R_rad := (norm_nonneg ((1 : ℂ) - c_center)).trans_lt h1_in
  set Ω := circleCycle c_center R_rad
  have htr : Cycle.trace Ω = Metric.sphere c_center R_rad := by
    rw [Cycle.trace_circleCycle, abs_of_pos hR]
  have h0_tr : (0 : ℂ) ∉ Cycle.trace Ω := by
    rw [htr, Metric.mem_sphere, dist_zero_left]; exact h0_out.ne'
  have h1_tr : (1 : ℂ) ∉ Cycle.trace Ω := by
    rw [htr, Metric.mem_sphere, Complex.dist_eq]; exact h1_in.ne
  have hsq (w : ℂ) (hw : w ∉ Cycle.trace Ω) :
      κ * (∮ z in C(c_center, R_rad), ((z - w) ^ 2)⁻¹) = 0 := by
    rw [← Cycle.integral_circleCycle (fun z : ℂ ↦ ((z - w) ^ 2)⁻¹) c_center R_rad]
    have hcif := Cycle.cauchyIntegralFormula_deriv_nullHomologous (f := fun _ : ℂ ↦ (1 : ℂ))
      (z := w) isOpen_univ (differentiableOn_const 1) (Cycle.isIn_iff.mpr (subset_univ _))
      (Cycle.isNullHomologous_univ _) hw
    rw [show Cycle.integral (fun z : ℂ ↦ ((z - w) ^ 2)⁻¹) Ω = 0 by simpa [one_div] using hcif,
      mul_zero]
  have hi1 : κ * (∮ z in C(c_center, R_rad), z⁻¹) = 0 := by
    rw [← Cycle.integral_circleCycle (fun z : ℂ ↦ z⁻¹) c_center R_rad]
    have hwn := Cycle.windingNumber_eq_integral_of_not_mem_trace Ω h0_tr
    rw [Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hR.le
      (by simpa [dist_zero_left] using h0_out)] at hwn; simpa only [κ, sub_zero] using hwn.symm
  have hi2 : κ * (∮ z in C(c_center, R_rad), (z - 1)⁻¹) = 1 := by
    rw [circleIntegral.integral_sub_inv_of_mem_ball (by rwa [Metric.mem_ball, Complex.dist_eq])]
    exact inv_mul_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
  have hne0 : ∀ z ∈ Metric.sphere c_center R_rad, z ≠ 0 := fun z hz h ↦ h0_tr (htr ▸ h ▸ hz)
  have hne1 : ∀ z ∈ Metric.sphere c_center R_rad, z - 1 ≠ 0 :=
    fun z hz h ↦ h1_tr (htr ▸ sub_eq_zero.mp h ▸ hz)
  have hi5 : κ * (∮ z in C(c_center, R_rad), (z * (z - 1))⁻¹) = 1 := by
    rw [circleIntegral.integral_congr hR.le (fun z hz ↦ by
          have hz0 := hne0 z hz; have hz1 := hne1 z hz; field_simp [hz0, hz1]; ring :
          EqOn (fun z : ℂ ↦ (z * (z - 1))⁻¹) (fun z ↦ (z - 1)⁻¹ - z⁻¹) _),
      circleIntegral.integral_sub
        (((continuousOn_id.sub continuousOn_const).inv₀ hne1).circleIntegrable hR.le :
          CircleIntegrable (fun z : ℂ ↦ (z - 1)⁻¹) c_center R_rad)
        ((continuousOn_id.inv₀ hne0).circleIntegrable hR.le :
          CircleIntegrable (fun z : ℂ ↦ z⁻¹) c_center R_rad), mul_sub, hi2, hi1, sub_zero]
  exact ⟨hi1, hi2, by simpa using hsq 0 h0_tr, hsq 1 h1_tr, hi5⟩

end Complex

namespace ContinuousLinearMap

open _root_.ContinuousLinearMap

section FirstOrderAndSeriesPerturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **First-order integrated `B₁` Riesz perturbation identity:**
`(2πi)⁻¹ • ∮_{C(c_center, R_rad)} (R₀ z + R₀ z * (C - C₀) * R₀ z) =
  C₀ + (1 - C₀) * (C - C₀) * C₀ + C₀ * (C - C₀) * (1 - C₀)`. -/
theorem circleIntegral_first_order_resolvent_perturbation {C₀ C : E →L[ℂ] E} (hC₀ : C₀ * C₀ = C₀)
    {c_center : ℂ} {R_rad : ℝ} (h0_out : R_rad < ‖c_center‖)
    (h1_in : ‖(1 : ℂ) - c_center‖ < R_rad) :
    let R₀ : ℂ → E →L[ℂ] E := fun z ↦ Ring.inverse (z • (1 : E →L[ℂ] E) - C₀)
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      ∮ z in C(c_center, R_rad), (R₀ z + R₀ z * (C - C₀) * R₀ z) =
      C₀ + (1 - C₀) * (C - C₀) * C₀ + C₀ * (C - C₀) * (1 - C₀) := by
  intro R₀
  have hR : 0 < R_rad := (norm_nonneg ((1 : ℂ) - c_center)).trans_lt h1_in
  obtain ⟨hi1, hi2, hi3, hi4, hi5⟩ := Complex.circleIntegral_five_cauchy_residues h0_out h1_in
  set S := Metric.sphere c_center R_rad; set D := C - C₀
  have hne0 : ∀ z ∈ S, z ≠ 0 :=
    fun z hz h ↦ h0_out.ne' (by rwa [h, Metric.mem_sphere, dist_zero_left] at hz)
  have hne1 : ∀ z ∈ S, z - 1 ≠ 0 := fun z hz h ↦
    h1_in.ne (by rwa [sub_eq_zero.mp h, Metric.mem_sphere, Complex.dist_eq] at hz)
  let g : Fin 6 → ℂ → E →L[ℂ] E
    | 0 => fun z ↦ z⁻¹ • (1 - C₀) | 1 => fun z ↦ (z - 1)⁻¹ • C₀
    | 2 => fun z ↦ (z ^ 2)⁻¹ • ((1 - C₀) * D * (1 - C₀))
    | 3 => fun z ↦ (z * (z - 1))⁻¹ • ((1 - C₀) * D * C₀)
    | 4 => fun z ↦ (z * (z - 1))⁻¹ • (C₀ * D * (1 - C₀))
    | 5 => fun z ↦ ((z - 1) ^ 2)⁻¹ • (C₀ * D * C₀)
  have ci : ∀ {f : ℂ → ℂ}, ContinuousOn f S → (∀ z ∈ S, f z ≠ 0) →
      ∀ op : E →L[ℂ] E, CircleIntegrable (fun z ↦ (f z)⁻¹ • op) c_center R_rad :=
    fun hf hf0 _ ↦ ((hf.inv₀ hf0).smul continuousOn_const).circleIntegrable hR.le
  have hc1 := continuousOn_id.sub (continuousOn_const : ContinuousOn (fun _ : ℂ ↦ (1 : ℂ)) S)
  have h01 := fun z hz ↦ mul_ne_zero (hne0 z hz) (hne1 z hz)
  have hci : ∀ i : Fin 6, CircleIntegrable (g i) c_center R_rad := fun i ↦ by
    fin_cases i <;> [exact ci continuousOn_id hne0 _; exact ci hc1 hne1 _;
      exact ci (continuousOn_id.pow 2) (fun z hz ↦ pow_ne_zero 2 (hne0 z hz)) _;
      exact ci (continuousOn_id.mul hc1) h01 _; exact ci (continuousOn_id.mul hc1) h01 _;
      exact ci (hc1.pow 2) (fun z hz ↦ pow_ne_zero 2 (hne1 z hz)) _]
  rw [circleIntegral.integral_congr hR.le (fun z hz ↦ by
      have hR0z := (inverse_sub_of_mul_self_eq hC₀ (hne0 z hz) (sub_ne_zero.mp (hne1 z hz))).2.1
      change R₀ z + R₀ z * D * R₀ z = ∑ i : Fin 6, g i z
      rw [show R₀ z = z⁻¹ • (1 - C₀) + (z - 1)⁻¹ • C₀ from hR0z]
      simp only [Fin.sum_univ_six, g, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add,
        smul_smul, show z⁻¹ * z⁻¹ = (z ^ 2)⁻¹ by rw [sq, mul_inv],
        show z⁻¹ * (z - 1)⁻¹ = (z * (z - 1))⁻¹ by rw [mul_inv],
        show (z - 1)⁻¹ * z⁻¹ = (z * (z - 1))⁻¹ by rw [← mul_inv, mul_comm],
        show (z - 1)⁻¹ * (z - 1)⁻¹ = ((z - 1) ^ 2)⁻¹ by rw [sq, mul_inv]]
      abel_nf : EqOn (fun z ↦ R₀ z + R₀ z * D * R₀ z) (fun z ↦ ∑ i ∈ Finset.univ, g i z) S),
    circleIntegral.integral_fun_sum fun i _ ↦ hci i]
  simp only [Fin.sum_univ_six, g, circleIntegral.integral_smul_const, smul_add, smul_smul]
  rw [hi1, hi2, hi3, hi5, hi4]; simp only [zero_smul, one_smul, zero_add, add_zero]

private lemma circleIntegral_sum_range {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [CompleteSpace E'] (f : ℕ → ℂ → E') (c : ℂ) (R : ℝ) (hR : 0 ≤ R)
    (hf : ∀ j : ℕ, CircleIntegrable (f j) c R) :
    ∀ k : ℕ, CircleIntegrable (fun z ↦ ∑ j ∈ Finset.range k, f j z) c R ∧
      (∮ z in C(c, R), ∑ j ∈ Finset.range k, f j z) = ∑ j ∈ Finset.range k, ∮ z in C(c, R), f j z
  | 0 => ⟨by simp [continuousOn_const.circleIntegrable hR], by simp [circleIntegral]⟩
  | k + 1 => by
    obtain ⟨ih_ci, ih_int⟩ := circleIntegral_sum_range f c R hR hf k
    have hsplit : (fun z ↦ ∑ j ∈ Finset.range (k + 1), f j z) =
        (fun z ↦ ∑ j ∈ Finset.range k, f j z) + f k := by ext z; simp [Finset.sum_range_succ]
    refine ⟨hsplit ▸ ih_ci.add (hf k), ?_⟩
    rw [show (fun z ↦ ∑ j ∈ Finset.range (k + 1), f j z) = _ from hsplit]
    exact (circleIntegral.integral_add ih_ci (hf k)).trans (by rw [ih_int, Finset.sum_range_succ])

/-- **Norm-convergent Riesz perturbation series** around an arbitrary bounded idempotent `Q₀`
for a self-adjoint operator `Q` with `spectrum ℂ Q ⊆ {0} ∪ [a, b]` (`0 < a ≤ b`). -/
theorem circleIntegral_riesz_perturbation_tsum
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q Q₀ : H →L[ℂ] H} (hQ_sa : IsSelfAdjoint Q) (hQ₀ : Q₀ * Q₀ = Q₀)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hQ_spec : spectrum ℂ Q ⊆ ({0} : Set ℂ) ∪ (Complex.ofReal '' Set.Icc a b))
    {c_center : ℂ} {R_rad : ℝ} (h0_out : R_rad < ‖c_center‖)
    (hencl : ∀ t : ℝ, t ∈ Set.Icc a b → ‖(t : ℂ) - c_center‖ < R_rad)
    (h1_in : ‖(1 : ℂ) - c_center‖ < R_rad)
    {M : ℝ} (hM_nn : 0 ≤ M)
    (hR₀_bound : ∀ z ∈ Metric.sphere c_center R_rad, ‖Ring.inverse (z • (1 : H →L[ℂ] H) - Q₀)‖ ≤ M)
    (hq : ‖Q - Q₀‖ * M < 1) :
    let P_perp : H →L[ℂ] H := (LinearMap.ker Q.toLinearMap)ᗮ.starProjection
    let R₀ : ℂ → H →L[ℂ] H := fun z ↦ Ring.inverse (z • (1 : H →L[ℂ] H) - Q₀)
    let Δ : H →L[ℂ] H := Q - Q₀
    let κ : ℂ := (2 * (Real.pi : ℂ) * Complex.I)⁻¹
    Summable (fun j : ℕ ↦ ‖κ • ∮ z in C(c_center, R_rad), R₀ z * (Δ * R₀ z) ^ (j + 1)‖) ∧
      P_perp = Q₀ + ∑' j : ℕ, κ • ∮ z in C(c_center, R_rad), R₀ z * (Δ * R₀ z) ^ (j + 1) := by
  intro P_perp R₀ Δ κ
  have hR : 0 < R_rad := (norm_nonneg ((1 : ℂ) - c_center)).trans_lt h1_in
  set S := Metric.sphere c_center R_rad
  have hne0 : ∀ z ∈ S, z ≠ 0 := fun z hz h ↦
    h0_out.ne' (by rwa [h, Metric.mem_sphere, dist_zero_left] at hz)
  have hne1 : ∀ z ∈ S, z - 1 ≠ 0 := fun z hz h ↦
    h1_in.ne (by rwa [sub_eq_zero.mp h, Metric.mem_sphere, Complex.dist_eq] at hz)
  have hR₀_eq : ∀ z ∈ S, IsUnit (z • (1 : H →L[ℂ] H) - Q₀) ∧
      R₀ z = z⁻¹ • (1 - Q₀) + (z - 1)⁻¹ • Q₀ := fun z hz ↦
    let h := inverse_sub_of_mul_self_eq hQ₀ (hne0 z hz) (sub_ne_zero.mp (hne1 z hz)); ⟨h.1, h.2.1⟩
  have hR₀_cont : ContinuousOn R₀ S := (((continuousOn_id.inv₀ hne0).smul continuousOn_const).add
      (((continuousOn_id.sub continuousOn_const).inv₀ hne1).smul continuousOn_const)).congr
      fun z hz ↦ (hR₀_eq z hz).2
  obtain ⟨δ, hδ_pos, hdist⟩ : ∃ δ > 0, ∀ t ∈ Set.Icc a b, ∀ z ∈ S, δ ≤ ‖z - (t : ℂ)‖ := by
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, Set.left_mem_Icc.mpr hab⟩
      (continuous_const.sub (Complex.continuous_ofReal.sub continuous_const).norm).continuousOn
    refine ⟨R_rad - ‖(t₀ : ℂ) - c_center‖, sub_pos.mpr (hencl t₀ ht₀), fun t ht z hz ↦ ?_⟩
    rw [Metric.mem_sphere, Complex.dist_eq] at hz
    have hns := norm_sub_norm_le (z - c_center) ((t : ℂ) - c_center)
    rw [show (z - c_center) - ((t : ℂ) - c_center) = z - (t : ℂ) by ring] at hns
    linarith [show R_rad - ‖(t₀ : ℂ) - c_center‖ ≤ R_rad - ‖(t : ℂ) - c_center‖ from hmin ht]
  set δ₀ := min (‖c_center‖ - R_rad) δ; have hδ₀_pos : 0 < δ₀ := lt_min (sub_pos.mpr h0_out) hδ_pos
  have hRt_unit : ∀ z ∈ S, IsUnit (z • (1 : H →L[ℂ] H) - Q) ∧
      ‖Ring.inverse (z • (1 : H →L[ℂ] H) - Q)‖ ≤ δ₀⁻¹ := fun z hz ↦ by
    obtain ⟨hu, hle⟩ := isUnit_and_norm_inverse_sub_le hQ_sa hQ_spec (hne0 z hz) hδ_pos
      (fun t ht ↦ hdist t ht z hz)
    rw [Metric.mem_sphere, Complex.dist_eq, norm_sub_rev] at hz
    exact ⟨hu, hle.trans (inv_anti₀ hδ₀_pos (min_le_min (by linarith [norm_sub_norm_le c_center z])
      le_rfl))⟩
  set R_t : ℂ → H →L[ℂ] H := fun z ↦ Ring.inverse (z • (1 : H →L[ℂ] H) - Q)
  have hRt_cont : ContinuousOn R_t S := fun z hz ↦ by
    have hS : ∀ w ∈ S, w ∈ (Q.toLinearMap.toPMap ⊤).resolventSet := fun w hw ↦ by
      rw [mem_resolventSet_toPMap_top_iff, spectrum.mem_resolventSet_iff,
        Algebra.algebraMap_eq_smul_one]; exact (hRt_unit w hw).1
    have hrw (w : ℂ) (hw : w ∈ S) : (Q.toLinearMap.toPMap ⊤).resolvent w = R_t w := by
      rw [resolvent_toPMap_top Q ((mem_resolventSet_toPMap_top_iff Q w).mp (hS w hw)),
        resolvent, Algebra.algebraMap_eq_smul_one]
    exact ((Q.toLinearMap.toPMap ⊤).analyticOnNhd_resolvent.continuousOn.mono hS z hz).congr
      (fun w hw ↦ (hrw w hw).symm) (hrw z hz).symm
  set q : ℝ := ‖Δ‖ * M; have hq_nn : 0 ≤ q := mul_nonneg (norm_nonneg Δ) hM_nn
  have hpow_int (F : ℂ → H →L[ℂ] H) (C : ℝ) (hC : 0 ≤ C) (hF : ∀ z ∈ S, ‖F z‖ ≤ C) (m : ℕ) :
      ‖κ • ∮ z in C(c_center, R_rad), F z * (Δ * R₀ z) ^ (m + 1)‖ ≤ R_rad * C * q ^ (m + 1) := by
    rw [norm_smul, show ‖κ‖ = (2 * Real.pi)⁻¹ by simp [κ, abs_of_pos Real.pi_pos]]
    have hint := circleIntegral.norm_integral_le_of_norm_le_const (C := C * q ^ (m + 1)) hR.le
      fun z hz ↦ (norm_mul_le _ _).trans <| mul_le_mul (hF z hz) ((norm_pow_le' _
        (Nat.succ_pos m)).trans (pow_le_pow_left₀ (norm_nonneg _) ((norm_mul_le Δ (R₀ z)).trans
          (mul_le_mul_of_nonneg_left (hR₀_bound z hz) (norm_nonneg Δ))) (m + 1)))
        (norm_nonneg _) hC
    exact (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq
      (by field_simp [Real.pi_ne_zero])
  have hsum_norm : Summable (fun j : ℕ ↦
      ‖κ • ∮ z in C(c_center, R_rad), R₀ z * (Δ * R₀ z) ^ (j + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hpow_int R₀ M hM_nn hR₀_bound)
      (((summable_geometric_of_lt_one hq_nn hq).mul_left (R_rad * M * q)).congr fun j ↦ by ring)
  refine ⟨hsum_norm, ?_⟩
  have hQ₀_int : κ • ∮ z in C(c_center, R_rad), R₀ z = Q₀ := by
    obtain ⟨hi1, hi2, _, _, _⟩ := Complex.circleIntegral_five_cauchy_residues h0_out h1_in
    rw [circleIntegral.integral_congr hR.le fun z hz ↦ (hR₀_eq z hz).2, circleIntegral.integral_add
      (((continuousOn_id.inv₀ hne0).smul continuousOn_const).circleIntegrable hR.le :
        CircleIntegrable (fun z : ℂ ↦ z⁻¹ • (1 - Q₀)) c_center R_rad)
      ((((continuousOn_id.sub continuousOn_const).inv₀ hne1).smul
        continuousOn_const).circleIntegrable hR.le :
        CircleIntegrable (fun z : ℂ ↦ (z - 1)⁻¹ • Q₀) c_center R_rad), smul_add,
      circleIntegral.integral_smul_const, circleIntegral.integral_smul_const, smul_smul, smul_smul,
      hi1, hi2, zero_smul, one_smul, zero_add]
  have hrem (k : ℕ) : P_perp - (Q₀ + ∑ j ∈ Finset.range k,
      κ • ∮ z in C(c_center, R_rad), R₀ z * (Δ * R₀ z) ^ (j + 1)) =
      κ • ∮ z in C(c_center, R_rad), R_t z * (Δ * R₀ z) ^ (k + 1) := by
    obtain ⟨hci_sum, hint_sum⟩ := circleIntegral_sum_range (fun j z ↦ R₀ z * (Δ * R₀ z) ^ j)
      c_center R_rad hR.le (fun j ↦ (hR₀_cont.mul ((continuousOn_const.mul hR₀_cont).pow j))
        |>.circleIntegrable hR.le) (k + 1)
    have hci1 : CircleIntegrable (fun z ↦ R_t z * (Δ * R₀ z) ^ (k + 1)) c_center R_rad :=
      (hRt_cont.mul ((continuousOn_const.mul hR₀_cont).pow (k + 1))).circleIntegrable hR.le
    refine sub_eq_of_eq_add ?_; dsimp only [P_perp]
    rw [← (isSpectralCycle_and_circleIntegral_inverse_sub_eq hQ_sa ha hab hQ_spec h0_out hencl).2,
      circleIntegral.integral_congr hR.le (fun z hz ↦
        inverse_sub_eq_sum_range_add_mul_pow (hRt_unit z hz).1 (hR₀_eq z hz).1 (k + 1))]
    dsimp only [κ, R_t, Δ, R₀] at hint_sum hci1 hci_sum hQ₀_int ⊢
    rw [circleIntegral.integral_add hci1 hci_sum, hint_sum, smul_add, Finset.sum_range_succ',
      smul_add, Finset.smul_sum]
    simp only [pow_zero, mul_one, hQ₀_int, add_comm]
  have htend_rem : Tendsto (fun k : ℕ ↦ P_perp - (Q₀ + ∑ j ∈ Finset.range k,
        κ • ∮ z in C(c_center, R_rad), R₀ z * (Δ * R₀ z) ^ (j + 1))) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero
      (g := fun k : ℕ ↦ (R_rad * δ₀⁻¹ * q) * q ^ k) (fun _ ↦ norm_nonneg _)
      (fun k ↦ (hrem k ▸ hpow_int R_t δ₀⁻¹ (inv_nonneg.mpr hδ₀_pos.le)
        (fun z hz ↦ (hRt_unit z hz).2) k).trans_eq (by ring))
      (by simpa using ((tendsto_const_nhds (x := R_rad * δ₀⁻¹ * q)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq) :
          Tendsto (fun k : ℕ ↦ (R_rad * δ₀⁻¹ * q) * q ^ k) atTop (𝓝 ((R_rad * δ₀⁻¹ * q) * 0))))
  have htend_sum : Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range k,
      κ • ∮ z in C(c_center, R_rad), R₀ z * (Δ * R₀ z) ^ (j + 1)) atTop (𝓝 (P_perp - Q₀)) := by
    simpa only [sub_zero] using ((tendsto_const_nhds (x := P_perp - Q₀)).sub htend_rem).congr
      fun k ↦ by rw [sub_add_eq_sub_sub, sub_sub_cancel]
  exact eq_add_of_sub_eq' <| tendsto_nhds_unique htend_sum hsum_norm.of_norm.hasSum.tendsto_sum_nat

end FirstOrderAndSeriesPerturbation

/-! ## Part 3: Neumann series for minimal-norm extension operators -/

section NeumannExtension

section BanachNeumann

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The **alternating Neumann correction series** `∑' i : ℕ, (-1 : ℂ) ^ (i + 1) • G ^ (i + 1)`. -/
def neumannCorrection (G : E →L[ℂ] E) : E →L[ℂ] E := ∑' i : ℕ, (-1 : ℂ) ^ (i + 1) • G ^ (i + 1)

/-- Unfolding lemma for `PaperLib.ContinuousLinearMap.neumannCorrection`. -/
theorem neumannCorrection_def (G : E →L[ℂ] E) :
    neumannCorrection G = ∑' i : ℕ, (-1 : ℂ) ^ (i + 1) • G ^ (i + 1) := by rw [neumannCorrection]

/-- Evaluating `PaperLib.ContinuousLinearMap.neumannCorrection` at `0` yields `0`. -/
@[simp, grind =]
theorem neumannCorrection_zero : neumannCorrection (0 : E →L[ℂ] E) = 0 := by
  simp [neumannCorrection_def]

private lemma norm_neg_one_smul_pow_le (G : E →L[ℂ] E) (i : ℕ) :
    ‖(-1 : ℂ) ^ (i + 1) • G ^ (i + 1)‖ ≤ ‖G‖ * ‖G‖ ^ i := by
  rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact (norm_pow_le' G (Nat.succ_pos i)).trans_eq (pow_succ' ‖G‖ i)

/-- Norm-summability of the alternating Neumann series when `‖G‖ < 1`. -/
theorem summable_norm_neumannCorrection {G : E →L[ℂ] E} (hG : ‖G‖ < 1) :
    Summable (fun i : ℕ ↦ ‖(-1 : ℂ) ^ (i + 1) • G ^ (i + 1)‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_neg_one_smul_pow_le G)
    ((summable_geometric_of_lt_one (norm_nonneg G) hG).mul_left ‖G‖)

/-- Quantitative norm bound `‖neumannCorrection G‖ ≤ ‖G‖ / (1 - ‖G‖)` when `‖G‖ < 1`. -/
theorem norm_neumannCorrection_le {G : E →L[ℂ] E} (hG : ‖G‖ < 1) :
    ‖neumannCorrection G‖ ≤ ‖G‖ / (1 - ‖G‖) := by
  refine (norm_tsum_le_tsum_norm (summable_norm_neumannCorrection hG)).trans
    (((summable_norm_neumannCorrection hG).tsum_le_tsum (norm_neg_one_smul_pow_le G)
      ((summable_geometric_of_lt_one (norm_nonneg G) hG).mul_left ‖G‖)).trans_eq ?_)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg G) hG, div_eq_mul_inv]

variable [CompleteSpace E]

/-- Summability of `∑' i : ℕ, (-1 : ℂ) ^ (i + 1) • G ^ (i + 1)` when `‖G‖ < 1`. -/
theorem summable_neumannCorrection {G : E →L[ℂ] E} (hG : ‖G‖ < 1) :
    Summable (fun i : ℕ ↦ (-1 : ℂ) ^ (i + 1) • G ^ (i + 1)) :=
  (summable_norm_neumannCorrection hG).of_norm

/-- Algebraic Neumann cancellation identity `G + T + G * T = 0` when `‖G‖ < 1`. -/
theorem add_neumannCorrection_add_mul {G : E →L[ℂ] E} (hG : ‖G‖ < 1) :
    G + neumannCorrection G + G * neumannCorrection G = 0 := by
  have hsum := summable_neumannCorrection hG
  have hmul : G * neumannCorrection G = ∑' i : ℕ, (-1 : ℂ) ^ (i + 1) • G ^ (i + 2) := by
    have hL := (_root_.ContinuousLinearMap.mul ℂ (E →L[ℂ] E) G).map_tsum hsum
    change G * ∑' i : ℕ, (-1 : ℂ) ^ (i + 1) • G ^ (i + 1) = _ at hL
    rw [neumannCorrection_def, hL]
    exact tsum_congr fun i ↦ by rw [map_smul]; change _ • (G * G ^ (i + 1)) = _; rw [← pow_succ']
  have h0 := hsum.tsum_eq_zero_add
  have hshift : ∑' i : ℕ, (-1 : ℂ) ^ (i + 1 + 1) • G ^ (i + 1 + 1) =
      -(G * neumannCorrection G) := by
    rw [hmul, ← tsum_neg]
    exact tsum_congr fun i ↦ by rw [pow_succ (a := (-1 : ℂ)), mul_neg_one, neg_smul]
  rw [← neumannCorrection_def, hshift] at h0
  nth_rw 1 [show neumannCorrection G = -G - G * neumannCorrection G by
    simpa [sub_eq_add_neg] using h0]; abel

end BanachNeumann

section HilbertExtension

variable {H_X H_Y : Type*} [NormedAddCommGroup H_X] [InnerProductSpace ℂ H_X]
  [NormedAddCommGroup H_Y] [InnerProductSpace ℂ H_Y] [CompleteSpace H_Y]

/-- **Neumann series identities for minimal-norm right-inverse extensions.** -/
theorem neumannMinimalExtension_properties
    {B_perp : H_X →L[ℂ] H_X} {B_Y : H_Y →L[ℂ] H_Y}
    {Res : H_X →L[ℂ] H_Y} {E₀ : H_Y →L[ℂ] H_X}
    (hBp_idem : B_perp * B_perp = B_perp) (hBY_idem : B_Y * B_Y = B_Y)
    (hBY_Res : B_Y ∘L Res ∘L B_perp = Res ∘L B_perp)
    (hG : ‖Res ∘L (B_perp ∘L E₀ ∘L B_Y) - B_Y‖ < 1) :
    let I_op : H_Y →L[ℂ] H_X := B_perp ∘L E₀ ∘L B_Y
    let G : H_Y →L[ℂ] H_Y := Res ∘L I_op - B_Y
    let T : H_Y →L[ℂ] H_Y := neumannCorrection G
    let Ext : H_Y →L[ℂ] H_X := I_op + I_op ∘L T
    Summable (fun i : ℕ ↦ (-1 : ℂ) ^ (i + 1) • G ^ (i + 1)) ∧ ‖T‖ ≤ ‖G‖ / (1 - ‖G‖) ∧
      (∀ i : ℕ, 1 ≤ i → Res ∘L I_op ∘L (G ^ i) = G ^ (i + 1) + G ^ i) ∧
      B_Y * G = G ∧ G * B_Y = G ∧ B_Y * T = T ∧ T * B_Y = T ∧
      (B_Y + G) * (B_Y + T) = B_Y ∧ (B_Y + T) * (B_Y + G) = B_Y ∧
      B_perp ∘L Ext = Ext ∧ Ext ∘L B_Y = Ext ∧ Res ∘L Ext = B_Y ∧
      ‖Ext - I_op‖ ≤ ‖I_op‖ * ‖G‖ / (1 - ‖G‖) ∧ ‖Ext‖ ≤ ‖I_op‖ / (1 - ‖G‖) := by
  intro I_op G T Ext
  have hBp_I : B_perp ∘L I_op = I_op := by
    rw [← comp_assoc, show B_perp ∘L B_perp = B_perp from hBp_idem]
  have hI_BY : I_op ∘L B_Y = I_op := by
    rw [comp_assoc, comp_assoc, show B_Y ∘L B_Y = B_Y from hBY_idem]
  have hBY_G : B_Y * G = G := by
    change B_Y ∘L (Res ∘L (B_perp ∘L E₀ ∘L B_Y) - B_Y) = _
    rw [comp_sub, ← comp_assoc Res B_perp, ← comp_assoc B_Y (Res ∘L B_perp), hBY_Res,
      comp_assoc, show B_Y ∘L B_Y = B_Y from hBY_idem]
  have hG_BY : G * B_Y = G := by
    change (Res ∘L I_op - B_Y) ∘L B_Y = _
    rw [sub_comp, comp_assoc, hI_BY, show B_Y ∘L B_Y = B_Y from hBY_idem]
  have hsum := summable_neumannCorrection hG
  have hmul_L (A : H_Y →L[ℂ] H_Y) : A * T = ∑' i : ℕ, (-1 : ℂ) ^ (i + 1) • (A * G ^ (i + 1)) := by
    have hL := (_root_.ContinuousLinearMap.mul ℂ (H_Y →L[ℂ] H_Y) A).map_tsum hsum
    change A * ∑' i : ℕ, (-1 : ℂ) ^ (i + 1) • G ^ (i + 1) = _ at hL
    rw [show T = neumannCorrection G from rfl, neumannCorrection_def, hL]
    exact tsum_congr fun i ↦ by rw [map_smul]; rfl
  have hmul_R (A : H_Y →L[ℂ] H_Y) : T * A = ∑' i : ℕ, (-1 : ℂ) ^ (i + 1) • (G ^ (i + 1) * A) := by
    have hR := ((_root_.ContinuousLinearMap.mul ℂ (H_Y →L[ℂ] H_Y)).flip A).map_tsum hsum
    change (∑' i : ℕ, (-1 : ℂ) ^ (i + 1) • G ^ (i + 1)) * A = _ at hR
    rw [show T = neumannCorrection G from rfl, neumannCorrection_def, hR]
    exact tsum_congr fun i ↦ by rw [map_smul]; rfl
  have hT_BY : T * B_Y = T := by
    rw [hmul_R, show T = neumannCorrection G from rfl, neumannCorrection_def]
    exact tsum_congr fun i ↦ by rw [pow_succ (a := G), mul_assoc, hG_BY]
  have hBY_T : B_Y * T = T := by
    rw [hmul_L, show T = neumannCorrection G from rfl, neumannCorrection_def]
    exact tsum_congr fun i ↦ by rw [pow_succ' (a := G), ← mul_assoc, hBY_G]
  have hdiff : ‖Ext - I_op‖ ≤ ‖I_op‖ * ‖G‖ / (1 - ‖G‖) := (show Ext - I_op = I_op ∘L T by
    simp [Ext]) ▸ (opNorm_comp_le _ _).trans ((mul_le_mul_of_nonneg_left (norm_neumannCorrection_le
    hG) (norm_nonneg _)).trans (mul_div_assoc _ _ _).symm.le)
  refine ⟨hsum, norm_neumannCorrection_le hG, fun i hi ↦ ?_, hBY_G, hG_BY, hBY_T, hT_BY,
      ?_, ?_, ?_, ?_, ?_, hdiff, ?_⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [← comp_assoc, show Res ∘L I_op = G + B_Y by dsimp only [G]; abel]
    change (G + B_Y) * G ^ (j + 1) = _
    rw [add_mul, ← pow_succ' G (j + 1), pow_succ' G j, ← mul_assoc, hBY_G, ← pow_succ' G j]
  · rw [add_mul, mul_add, mul_add, hBY_idem, hBY_T, hG_BY, show B_Y + T + (G + G * T) =
      B_Y + (G + T + G * T) by abel, add_neumannCorrection_add_mul hG, add_zero]
  · have hGT : G * T = T * G := by
      rw [hmul_L, hmul_R]; exact tsum_congr fun i ↦ by rw [← pow_succ', ← pow_succ]
    rw [add_mul, mul_add, mul_add, hBY_idem, hBY_G, hT_BY, ← hGT, show B_Y + G + (T + G * T) =
      B_Y + (G + T + G * T) by abel, add_neumannCorrection_add_mul hG, add_zero]
  · change B_perp ∘L (I_op + I_op ∘L T) = _; rw [comp_add, ← comp_assoc B_perp I_op T, hBp_I]
  · change (I_op + I_op ∘L T) ∘L B_Y = _; rw [add_comp, comp_assoc I_op T B_Y, hI_BY]
    change I_op + I_op ∘L (T * B_Y) = _; rw [hT_BY]
  · change Res ∘L (I_op + I_op ∘L T) = _; rw [comp_add, ← comp_assoc Res I_op T,
      show Res ∘L I_op = G + B_Y by dsimp only [G]; abel, add_comp]
    change (G + B_Y) + (G * T + B_Y * T) = _
    rw [hBY_T, show (G + B_Y) + (G * T + T) = B_Y + (G + T + G * T) by abel,
      add_neumannCorrection_add_mul hG, add_zero]
  · have h1G : 1 - ‖G‖ ≠ 0 := (sub_pos.mpr hG).ne'
    calc ‖Ext‖ = ‖I_op + (Ext - I_op)‖ := by congr 1; abel
      _ ≤ ‖I_op‖ + ‖I_op‖ * ‖G‖ / (1 - ‖G‖) := (norm_add_le _ _).trans (by linarith)
      _ = ‖I_op‖ / (1 - ‖G‖) := by field_simp; ring

variable [CompleteSpace H_X]

/-- **Unique minimal-norm optimality and two-sided inverse property of `Ext := I_op + I_op ∘L T`**
among all `f ∈ range B_X` with `Res f = g`. -/
theorem norm_neumannMinimalExtension_apply_le_and_eq_iff
    {B_X B_perp : H_X →L[ℂ] H_X} {B_Y : H_Y →L[ℂ] H_Y}
    {Res : H_X →L[ℂ] H_Y} {E₀ : H_Y →L[ℂ] H_X}
    (hBp_sa : IsSelfAdjoint B_perp) (hBp_idem : B_perp * B_perp = B_perp)
    (hBX_Bp : B_X * B_perp = B_perp) (hBY_idem : B_Y * B_Y = B_Y)
    (hRes_diff : ∀ x, Res (B_X x - B_perp x) = 0)
    (hRes_inj : ∀ u, B_perp u = u → Res u = 0 → u = 0)
    (hBY_Res : B_Y ∘L Res ∘L B_perp = Res ∘L B_perp)
    (hG : ‖Res ∘L (B_perp ∘L E₀ ∘L B_Y) - B_Y‖ < 1)
    {g : H_Y} (hg : B_Y g = g) {f : H_X} (hf : B_X f = f) (hRf : Res f = g) :
    let I_op : H_Y →L[ℂ] H_X := B_perp ∘L E₀ ∘L B_Y
    let Ext : H_Y →L[ℂ] H_X := I_op + I_op ∘L neumannCorrection (Res ∘L I_op - B_Y)
    Ext g ∈ LinearMap.range B_X.toLinearMap ∧ Res (Ext g) = g ∧
      (∀ u : H_X, B_perp u = u → Ext (Res u) = u) ∧
      ‖f‖ ^ 2 = ‖Ext g‖ ^ 2 + ‖f - Ext g‖ ^ 2 ∧ ‖Ext g‖ ≤ ‖f‖ ∧
      (‖Ext g‖ = ‖f‖ ↔ f = Ext g) := by
  intro I_op Ext
  obtain ⟨_, _, _, _, _, _, _, _, _, hBp_Ext, _, hRes_Ext, _, _⟩ :=
    neumannMinimalExtension_properties hBp_idem hBY_idem hBY_Res hG
  have hBp_Eg : B_perp (Ext g) = Ext g := DFunLike.congr_fun hBp_Ext g
  have hREg : Res (Ext g) = g := (DFunLike.congr_fun hRes_Ext g).trans hg
  set f₀ := f - B_perp f
  have hBp_Bpf : B_perp (B_perp f) = B_perp f := DFunLike.congr_fun hBp_idem f
  have hf_eq_Bp : B_perp f = Ext g := sub_eq_zero.mp (hRes_inj _ (by rw [map_sub, hBp_Bpf, hBp_Eg])
    (by rw [map_sub, (show Res (B_perp f) = Res f from (sub_eq_zero.mp <| by
      rw [← map_sub]; simpa [hf] using hRes_diff f).symm).trans hRf, hREg, sub_self]))
  have horth : inner ℂ f₀ (Ext g) = 0 := by
    have hBp_f0 : B_perp f₀ = 0 := by
      change B_perp (f - B_perp f) = 0; rw [map_sub, hBp_Bpf, sub_self]
    rw [← hf_eq_Bp, ← hBp_Bpf, ← (by simpa [star_eq_adjoint] using hBp_sa.star_eq :
      B_perp.adjoint = B_perp), adjoint_inner_right, hBp_f0, inner_zero_left]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero f₀ (Ext g) horth
  rw [show f₀ + Ext g = f by simp [f₀, ← hf_eq_Bp], show f₀ = f - Ext g by simp [f₀, hf_eq_Bp]]
    at hpyth
  simp only [← sq] at hpyth; rw [add_comm] at hpyth
  refine ⟨⟨Ext g, by change B_X (Ext g) = Ext g; rw [← hBp_Eg, ← comp_apply B_X B_perp,
      show B_X ∘L B_perp = B_perp from hBX_Bp, hBp_Eg]⟩,
    hREg, fun u hu ↦ sub_eq_zero.mp (hRes_inj _
      (by rw [map_sub, ← comp_apply B_perp Ext, hBp_Ext, hu]) <| by
        rw [map_sub, ← comp_apply Res Ext, hRes_Ext, show B_Y (Res u) = Res u by
          rw [← hu, ← comp_apply Res B_perp, ← comp_apply B_Y, hBY_Res], sub_self]),
    hpyth, by nlinarith [sq_nonneg ‖f - Ext g‖, norm_nonneg (Ext g), norm_nonneg f],
    ⟨fun heq ↦ sub_eq_zero.mp
      (norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [heq] at hpyth; linarith))),
      fun h ↦ by rw [h]⟩⟩

end HilbertExtension
end NeumannExtension

/-! ## Part 4: Concrete non-vacuity and sharpness checks on `EuclideanSpace ℂ (Fin 2)` -/

section Witnesses

private lemma norm_diagTwoOp_one_zero : ‖LinearPMap.diagTwoOp 1 0‖ = 1 := by
  set P := LinearPMap.diagTwoOp 1 0; let e0 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have h := P.le_opNorm e0
  rw [show P e0 = e0 by ext i; fin_cases i <;> simp [P, e0],
    show ‖e0‖ = 1 by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e0], mul_one] at h
  exact le_antisymm (opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two,
      LinearPMap.diagTwoOp_apply_zero, LinearPMap.diagTwoOp_apply_one]; norm_num) h

/-- Non-vacuity and sharpness checks on `EuclideanSpace ℂ (Fin 2)` for the general `Q`
spectral-gap contraction, circle-Riesz recovery, Neumann minimal-norm extension, and
divergence at `‖G‖ = 1`. -/
example :
    let P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := 1
    let P_perp := LinearPMap.diagTwoOp 1 0
    let I_op := P_perp ∘L ((1 / 2 : ℂ) • P_perp) ∘L P_perp
    let G := P_perp ∘L I_op - P_perp
    let G₁ := P_perp ∘L (P_perp ∘L 0 ∘L P_perp) - P_perp
    spectrum ℂ P_perp ⊆ ({0} : Set ℂ) ∪ (Complex.ofReal '' Set.Icc 1 1) ∧
      (∀ r : ℕ, 1 ≤ r → ‖(P - (2⁻¹ : ℂ) • P_perp) ^ r - P + P_perp‖ ≤ (1 / 2 : ℝ) ^ r) ∧
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        (∮ z in C(1, 1 / 2), Ring.inverse (z • (1 : _ →L[ℂ] _) - P_perp)) = P_perp ∧
      ‖G‖ < 1 ∧ I_op + I_op ∘L neumannCorrection G = P_perp ∧ ‖G₁‖ = 1 ∧
      ¬ Summable (fun i : ℕ ↦ (-1 : ℂ) ^ (i + 1) • G₁ ^ (i + 1)) ∧
      (P_perp ∘L 0 ∘L P_perp) + (P_perp ∘L 0 ∘L P_perp) ∘L neumannCorrection G₁ ≠ P_perp := by
  intro P P_perp I_op G G₁
  have hPp_idem : P_perp * P_perp = P_perp := by
    ext x i; fin_cases i <;>
      simp [P_perp, LinearPMap.diagTwoOp_apply_zero, LinearPMap.diagTwoOp_apply_one]
  have hPp_sa : IsSelfAdjoint P_perp := by
    rw [IsSelfAdjoint, star_eq_adjoint, eq_comm, eq_adjoint_iff P_perp P_perp]
    intro x y; simp [P_perp, PiLp.inner_apply, Fin.sum_univ_two]
  have hspec : spectrum ℂ P_perp ⊆ ({0} : Set ℂ) ∪ (Complex.ofReal '' Set.Icc 1 1) := by
    rw [← spectrum_toPMap_top, LinearPMap.spectrum_diagTwoOp]
    rintro z (rfl | rfl); exacts [Or.inr ⟨1, ⟨le_rfl, le_rfl⟩, rfl⟩, Or.inl rfl]
  have : CompleteSpace (LinearMap.ker P_perp.toLinearMap)ᗮ :=
    (Submodule.isClosed_orthogonal _).completeSpace_coe
  have : (LinearMap.ker P_perp.toLinearMap)ᗮ.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  have hstar : (LinearMap.ker P_perp.toLinearMap)ᗮ.starProjection = P_perp :=
    starProjection_eq_of_ker_eq hPp_sa hPp_idem (Submodule.orthogonal_orthogonal _).symm
  have hG_eq : G = -(1 / 2 : ℂ) • P_perp := by
    dsimp only [G, I_op]; ext x i
    fin_cases i <;> simp [P_perp, LinearPMap.diagTwoOp_apply_zero, LinearPMap.diagTwoOp_apply_one]
    ring
  have hG_lt : ‖G‖ < 1 := by rw [hG_eq, norm_smul, norm_neg, norm_div, norm_one,
    Complex.norm_ofNat, norm_diagTwoOp_one_zero]; norm_num
  obtain ⟨_, _, _, _, _, _, _, _, _, hBp_Ext, _, hRes_Ext, _, _⟩ :=
    neumannMinimalExtension_properties (B_perp := P_perp) (B_Y := P_perp) (Res := P_perp)
      (E₀ := (1 / 2 : ℂ) • P_perp) hPp_idem hPp_idem
      (by change P_perp * P_perp * P_perp = P_perp * P_perp; simp [hPp_idem]) hG_lt
  have hPp_pow : ∀ n : ℕ, P_perp ^ (n + 1) = P_perp :=
    Nat.rec (pow_one P_perp) fun _ ih ↦ by rw [pow_succ, ih, hPp_idem]
  refine ⟨hspec, fun r hr ↦ ?_, ?_, hG_lt, hBp_Ext.symm.trans hRes_Ext,
    by rw [show G₁ = -P_perp by simp [G₁], norm_neg, norm_diagTwoOp_one_zero],
    fun hsum ↦ ?_, fun h0 ↦ ?_⟩
  · have h := norm_pow_sub_smul_sub_add_le_of_spectral_gap (IsSelfAdjoint.one (R := _ →L[ℂ] _))
      (one_mul 1) hPp_sa (one_mul P_perp) (mul_one P_perp) zero_lt_one le_rfl hspec
      (by norm_num) (by norm_num : (2⁻¹ : ℝ) < 2 / 1) hr
    rw [hstar] at h; push_cast at h; exact h.trans_eq (by norm_num)
  · have h := (isSpectralCycle_and_circleIntegral_inverse_sub_eq hPp_sa zero_lt_one le_rfl hspec
      (by norm_num : (1 / 2 : ℝ) < ‖(1 : ℂ)‖)
      (fun t ⟨h1, h2⟩ ↦ by rw [le_antisymm h2 h1]; norm_num)).2
    rwa [hstar] at h
  · have hterm : (fun i : ℕ ↦ (-1 : ℂ) ^ (i + 1) • G₁ ^ (i + 1)) = fun _ ↦ P_perp := funext fun i
      ↦ by rw [show G₁ = -P_perp by simp [G₁], (neg_one_smul ℂ P_perp).symm, smul_pow,
        hPp_pow i, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]
    exact absurd (congrArg norm <| tendsto_nhds_unique tendsto_const_nhds
      (hterm ▸ hsum.tendsto_atTop_zero)) (by rw [norm_zero, norm_diagTwoOp_one_zero]; norm_num)
  · simp only [zero_comp, comp_zero, add_zero] at h0
    exact absurd (congrArg norm h0) (by rw [norm_zero, norm_diagTwoOp_one_zero]; norm_num)

end Witnesses
end ContinuousLinearMap
end PaperLib
end
