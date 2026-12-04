module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.LyapunovGap
import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Simplicity and Strict Hyperbolicity of the Induced Lyapunov Spectrum

This module extracts the simple, strictly decreasing, symmetric Lyapunov spectrum
`rvLyap : Fin (2 * g) → ℝ` of the induced symplectic cocycle `rvInducedMatSp` over the
unbordered positive loop `γ₀` from the strict subadditive gap
`subadditiveConstant_comp_sub_proj1_lt` proved in `LyapunovGap`:

- `rvTopExp`: cumulative sum `Λ_k` of the top `k` Lyapunov exponents (`0 ≤ k ≤ g`),
  defined as `subadditiveConstant` of `log ‖rvInducedWedgeOp ...‖` for `1 ≤ k ≤ g` and `0`
  otherwise.
- `rvLyap`: individual induced Lyapunov exponents `λ_i` (`i : Fin (2 * g)`), defined by
  telescoping `Λ_{i+1} - Λ_i` for `i < g` and `-(Λ_{i.rev + 1} - Λ_{i.rev})` for `g ≤ i`,
  satisfying `rvLyap_rev : rvLyap ... i.rev = -rvLyap ... i`.
- `ae_tendsto_log_singularValues_rvInducedMatSp`: `rvInvMeasure π γ₀`-a.e. pointwise
  convergence `n⁻¹ * log σ_i(A^{(n)}(y)) → rvLyap i` for every `i : Fin (2 * g)`.
- `strictAnti_rvLyap`: simplicity and strict hyperbolicity (`StrictAnti rvLyap` and
  `0 < rvLyap i` for `i < g`), proved by pairing `singularValues_one_le_norm_comp_sub_proj1`
  with `subadditiveConstant_comp_sub_proj1_lt` at a single generic point `y`.
- `ae_tendsto_birkhoff_rvInvMeasure`: Birkhoff ergodic averages and one-step sublinear growth
  (`f (F^[n] y) / n → 0`) for the roof function `rvInducedRoof`, one-step symplectic cocycle
  norm `log ‖A^{(1)}‖`, and induced column-sum bound `log (fvMaxCS π η)`. -/

@[expose] public section

universe u

open scoped BigOperators ENNReal Matrix
open MeasureTheory Filter Topology ContinuousLinearMap

namespace Dynamics

section LyapunovSimplicity

variable {𝒜 : Type u} [Fintype 𝒜] [Nonempty 𝒜]

/-- Cumulative sum `Λ_k` of the top `k` induced Lyapunov exponents (`1 ≤ k ≤ g`), and `0`
otherwise (in particular at `k = 0`). -/
noncomputable def rvTopExp {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g : ℕ}
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π) (hunb : IsUnbordered γ₀)
    (k : ℕ) : ℝ :=
  if hk : 1 ≤ k ∧ k ≤ g then
    subadditiveConstant
      (fun n y ↦ Real.log ‖rvInducedWedgeOp hπ hm hk.2 e he hγ₀_loop hunb n y‖)
      (rvInvMeasure π γ₀)
  else 0

lemma rvTopExp_zero {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g : ℕ}
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π) (hunb : IsUnbordered γ₀) :
    rvTopExp hπ hm e he hγ₀_loop hunb 0 = 0 := by
  simp [rvTopExp]

lemma rvTopExp_of_mem {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g k : ℕ} (hk1 : 1 ≤ k) (hkg : k ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π) (hunb : IsUnbordered γ₀) :
    rvTopExp hπ hm e he hγ₀_loop hunb k =
      subadditiveConstant
        (fun n y ↦ Real.log ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y‖)
        (rvInvMeasure π γ₀) := by
  simp [rvTopExp, hk1, hkg]

/-- Individual induced Lyapunov exponents `rvLyap i` (`i : Fin (2 * g)`), defined by
`Λ_{i+1} - Λ_i` for `i < g` and symplectically negated for `g ≤ i`. -/
noncomputable def rvLyap {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g : ℕ}
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π) (hunb : IsUnbordered γ₀)
    (i : Fin (2 * g)) : ℝ :=
  if i.1 < g then
    rvTopExp hπ hm e he hγ₀_loop hunb (i.1 + 1) - rvTopExp hπ hm e he hγ₀_loop hunb i.1
  else
    -(rvTopExp hπ hm e he hγ₀_loop hunb (i.rev.1 + 1) -
      rvTopExp hπ hm e he hγ₀_loop hunb i.rev.1)

lemma rvLyap_of_lt {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g : ℕ}
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π) (hunb : IsUnbordered γ₀)
    {i : Fin (2 * g)} (hi : i.1 < g) :
    rvLyap hπ hm e he hγ₀_loop hunb i =
      rvTopExp hπ hm e he hγ₀_loop hunb (i.1 + 1) -
        rvTopExp hπ hm e he hγ₀_loop hunb i.1 := by
  simp [rvLyap, hi]

lemma rvLyap_rev {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g : ℕ}
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π) (hunb : IsUnbordered γ₀)
    (i : Fin (2 * g)) :
    rvLyap hπ hm e he hγ₀_loop hunb i.rev = -rvLyap hπ hm e he hγ₀_loop hunb i := by
  by_cases hi : i.1 < g
  · have hrev : ¬ i.rev.1 < g := by simp only [Fin.val_rev]; omega
    simp only [rvLyap, hi, hrev, ↓reduceIte, Fin.rev_rev]
  · have hrev : i.rev.1 < g := by simp only [Fin.val_rev]; omega
    simp only [rvLyap, hi, hrev, ↓reduceIte, neg_neg]

lemma sum_rvLyap_eq_rvTopExp {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g : ℕ}
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π) (hunb : IsUnbordered γ₀)
    {k : ℕ} (hkg : k ≤ g) :
    (∑ i : Fin k, rvLyap hπ hm e he hγ₀_loop hunb ⟨i.1, by omega⟩) =
      rvTopExp hπ hm e he hγ₀_loop hunb k := by
  induction k with
  | zero => simp [rvTopExp_zero]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (Nat.le_of_succ_le hkg)]
    rw [rvLyap_of_lt hπ hm e he hγ₀_loop hunb (by dsimp; omega)]
    ring

private lemma singularValues_euclidOp_pos {g : ℕ} {A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ}
    (hA : IsSympMat g A) (i : Fin (2 * g)) :
    0 < (euclidOp g A).singularValues i := by
  obtain ⟨_, _, d, -, -, -, -, hd_pos, -, -, -, hd_sv⟩ := exists_symplectic_svd hA
  rw [← hd_sv i]
  exact hd_pos i

private lemma singularValues_euclidOp_rev {g : ℕ} {A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ}
    (hA : IsSympMat g A) (i : Fin (2 * g)) :
    (euclidOp g A).singularValues i.rev = ((euclidOp g A).singularValues i)⁻¹ := by
  obtain ⟨_, _, d, -, -, -, -, -, -, hd_rev, -, hd_sv⟩ := exists_symplectic_svd hA
  rw [← hd_sv i.rev, ← hd_sv i]
  exact hd_rev i

private lemma log_norm_wedgeFundCLM_eq_sum {g k : ℕ} (hk1 : 1 ≤ k) (hkg : k ≤ g)
    {A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ} (hA : IsSympMat g A) :
    Real.log ‖wedgeFundCLM hkg A hA‖ =
      ∑ i : Fin k, Real.log ((euclidOp g A).singularValues i) := by
  have hnorm : ‖wedgeFundCLM hkg A hA‖ = (wedgeFundOp hkg A hA).singularValues 0 := by
    rw [wedgeFundCLM_def, LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
  rw [hnorm, (wedgeFundOp_singularValues_zero_and_one hk1 hkg hA).1]
  exact Real.log_prod fun i _ ↦
    (singularValues_euclidOp_pos hA ⟨i.1, by omega⟩).ne'

private lemma log_norm_rvInducedWedgeOp_eq_sum {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {g k : ℕ}
    (hk1 : 1 ≤ k) (hkg : k ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π) (hunb : IsUnbordered γ₀)
    (n : ℕ) (y : 𝒜 → ℝ) :
    Real.log ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y‖ =
      ∑ i : Fin k,
        Real.log ((euclidOp g (rvInducedMatSp hπ hm e hγ₀_loop hunb n y)).singularValues i) := by
  rw [rvInducedWedgeOp_def]
  exact log_norm_wedgeFundCLM_eq_sum hk1 hkg
    (isSympMat_rvInducedMatSp hπ hm e he hγ₀_loop hunb n y)

/-- Almost-everywhere convergence of every individual singular-value logarithm
`n⁻¹ * log σ_i(rvInducedMatSp n y) → rvLyap i` under `rvInvMeasure π γ₀`. -/
theorem ae_tendsto_log_singularValues_rvInducedMatSp {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {g : ℕ}
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π)
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀) :
    ∀ᵐ y ∂(rvInvMeasure π γ₀), ∀ i : Fin (2 * g),
      Tendsto (fun n : ℕ ↦
        Real.log ((euclidOp g (rvInducedMatSp hπ hm e hγ₀_loop hunb n y)).singularValues i) /
          (n : ℝ))
        atTop (𝓝 (rvLyap hπ hm e he hγ₀_loop hunb i)) := by
  let ν₀ := rvInvMeasure π γ₀
  have _ : IsProbabilityMeasure ν₀ := isProbabilityMeasure_rvInvMeasure hπ hm hγ₀_pos hunb
  have herg := ergodic_rvInducedMap_rvInvMeasure hπ hm hγ₀_loop hγ₀_pos hunb
  have hsum_ae : ∀ᵐ y ∂ν₀, ∀ k : Fin g,
      Tendsto (fun n : ℕ ↦
        (∑ j : Fin (k.1 + 1),
          Real.log ((euclidOp g (rvInducedMatSp hπ hm e hγ₀_loop hunb n y)).singularValues j)) /
            (n : ℝ))
        atTop (𝓝 (rvTopExp hπ hm e he hγ₀_loop hunb (k.1 + 1))) := by
    rw [ae_all_iff]
    intro k
    have hk1 : 1 ≤ k.1 + 1 := Nat.succ_pos k.1
    have hkg : k.1 + 1 ≤ g := k.2
    have hking := herg.ae_tendsto_div_subadditiveConstant
      (isSubadditiveCocycle_log_norm_rvInducedWedgeOp hπ hm hk1 hkg e he hγ₀_loop hγ₀_pos hunb)
      (bddBelow_log_norm_rvInducedWedgeOp hπ hm hk1 hkg e he hγ₀_loop hunb)
    filter_upwards [hking] with y hy
    rw [rvTopExp_of_mem hπ hm hk1 hkg e he hγ₀_loop hunb]
    refine hy.congr fun n ↦ ?_
    rw [log_norm_rvInducedWedgeOp_eq_sum hπ hm hk1 hkg e he hγ₀_loop hunb n y]
  filter_upwards [hsum_ae] with y hy
  have hlt : ∀ (i : Fin (2 * g)), i.1 < g →
      Tendsto (fun n : ℕ ↦
        Real.log ((euclidOp g (rvInducedMatSp hπ hm e hγ₀_loop hunb n y)).singularValues i) /
          (n : ℝ))
        atTop (𝓝 (rvLyap hπ hm e he hγ₀_loop hunb i)) := by
    intro i hi
    rw [rvLyap_of_lt hπ hm e he hγ₀_loop hunb hi]
    cases h0 : i.1 with
    | zero =>
      rw [rvTopExp_zero, sub_zero]
      have h1 := hy ⟨0, by omega⟩
      refine h1.congr fun n ↦ ?_
      simp
    | succ m =>
      have hm_lt : m < g := by omega
      have hhi := hy ⟨m + 1, by omega⟩
      have hlo := hy ⟨m, hm_lt⟩
      have hdiff := hhi.sub hlo
      refine hdiff.congr fun n ↦ ?_
      dsimp only
      rw [← sub_div, Fin.sum_univ_castSucc]
      simp
  intro i
  by_cases hi : i.1 < g
  · exact hlt i hi
  · have hrev_lt : i.rev.1 < g := by simp only [Fin.val_rev]; omega
    have hneg := (hlt i.rev hrev_lt).neg
    have heq_lyap : -rvLyap hπ hm e he hγ₀_loop hunb i.rev =
        rvLyap hπ hm e he hγ₀_loop hunb i := by
      rw [rvLyap_rev, neg_neg]
    rw [heq_lyap] at hneg
    refine hneg.congr fun n ↦ ?_
    have hsym := singularValues_euclidOp_rev
      (isSympMat_rvInducedMatSp hπ hm e he hγ₀_loop hunb n y) i.rev
    rw [Fin.rev_rev] at hsym
    rw [hsym, Real.log_inv, neg_div]

/-- Adjacent strict inequality `rvLyap ⟨k, _⟩ < rvLyap ⟨k - 1, _⟩` for every `1 ≤ k ≤ g`. -/
private lemma rvLyap_succ_lt_of_le {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {g k : ℕ}
    (hk1 : 1 ≤ k) (hkg : k ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π)
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀) :
    rvLyap hπ hm e he hγ₀_loop hunb ⟨k, by omega⟩ <
      rvLyap hπ hm e he hγ₀_loop hunb ⟨k - 1, by omega⟩ := by
  let ν₀ := rvInvMeasure π γ₀
  have _ : IsProbabilityMeasure ν₀ := isProbabilityMeasure_rvInvMeasure hπ hm hγ₀_pos hunb
  have herg := ergodic_rvInducedMap_rvInvMeasure hπ hm hγ₀_loop hγ₀_pos hunb
  obtain ⟨P_fwd, hPfwd_meas, hPfwd_ae⟩ :=
    exists_rvFwdProjLimit hπ hm hk1 hkg e he hγ₀_loop hγ₀_pos hunb
  have hPfwd_eqv : ∀ᵐ y ∂ν₀,
      P_fwd y = projAct (rvWordWedgeOpAdj hπ hm hkg e he (rvInducedFRWord hγ₀_loop hunb y))
        (rvWordWedgeOpAdj_injective hπ hm hkg e he _) (P_fwd (rvInducedMap π γ₀ y)) :=
    hPfwd_ae.mono fun _ h ↦ h.1
  have hPfwd_sub : ∀ᵐ y ∂ν₀, Tendsto (fun n ↦
      ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y ∘L
        (ContinuousLinearMap.id ℝ (wedgeFund g k hkg) - (P_fwd y).1)‖ /
        ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y‖) atTop (𝓝 0) :=
    hPfwd_ae.mono fun _ h ↦ h.2.1
  have hPfwd_vec : ∀ᵐ y ∂ν₀, ∀ v : wedgeFund g k hkg, Tendsto (fun n ↦
      ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y v‖ /
        ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y‖) atTop (𝓝 ‖(P_fwd y).1 v‖) :=
    hPfwd_ae.mono fun _ h ↦ h.2.2
  let Ucoc : ℕ → (𝒜 → ℝ) → ℝ := fun n y ↦
    Real.log ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y ∘L
      (ContinuousLinearMap.id ℝ (wedgeFund g k hkg) - (P_fwd y).1)‖
  have hgap : subadditiveConstant Ucoc ν₀ < rvTopExp hπ hm e he hγ₀_loop hunb k := by
    rw [rvTopExp_of_mem hπ hm hk1 hkg e he hγ₀_loop hunb]
    exact subadditiveConstant_comp_sub_proj1_lt hπ hm hk1 hkg e he hγ₀_loop hγ₀_pos hunb
      hPfwd_meas hPfwd_eqv hPfwd_sub hPfwd_vec
  have hU_ae : ∀ᵐ y ∂ν₀,
      Tendsto (fun n : ℕ ↦ Ucoc n y / (n : ℝ)) atTop (𝓝 (subadditiveConstant Ucoc ν₀)) :=
    herg.ae_tendsto_div_subadditiveConstant
      (isSubadditiveCocycle_log_norm_comp_sub_proj1 hπ hm hk1 hkg e he hγ₀_loop hγ₀_pos hunb
        hPfwd_meas hPfwd_eqv)
      (bddBelow_log_norm_comp_sub_proj1 hπ hm hk1 hkg e he hγ₀_loop hγ₀_pos hunb
        hPfwd_meas hPfwd_eqv)
  have hboth := (ae_tendsto_log_singularValues_rvInducedMatSp hπ hm e he hγ₀_loop hγ₀_pos
    hunb).and hU_ae
  obtain ⟨y, hsv_y, hU_y⟩ := hboth.exists
  have hsum_lim : Tendsto (fun n : ℕ ↦
      ((∑ i : Fin (k - 1),
          Real.log ((euclidOp g (rvInducedMatSp hπ hm e hγ₀_loop hunb n y)).singularValues i)) +
        Real.log ((euclidOp g (rvInducedMatSp hπ hm e hγ₀_loop hunb n y)).singularValues k)) /
          (n : ℝ))
      atTop
      (𝓝 ((∑ i : Fin (k - 1), rvLyap hπ hm e he hγ₀_loop hunb ⟨i.1, by omega⟩) +
        rvLyap hπ hm e he hγ₀_loop hunb ⟨k, by omega⟩)) := by
    have h1 : Tendsto (fun n : ℕ ↦
        ∑ i : Fin (k - 1),
          Real.log ((euclidOp g (rvInducedMatSp hπ hm e hγ₀_loop hunb n y)).singularValues i) /
            (n : ℝ))
        atTop (𝓝 (∑ i : Fin (k - 1), rvLyap hπ hm e he hγ₀_loop hunb ⟨i.1, by omega⟩)) := by
      let f : Fin (k - 1) → ℕ → ℝ := fun i n ↦
        Real.log ((euclidOp g (rvInducedMatSp hπ hm e hγ₀_loop hunb n y)).singularValues i) /
          (n : ℝ)
      let c : Fin (k - 1) → ℝ := fun i ↦ rvLyap hπ hm e he hγ₀_loop hunb ⟨i.1, by omega⟩
      have hf : ∀ i : Fin (k - 1), Tendsto (f i) atTop (𝓝 (c i)) :=
        fun i ↦ hsv_y ⟨i.1, by omega⟩
      suffices ∀ s : Finset (Fin (k - 1)),
          Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, c i)) from this Finset.univ
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        simp only [Finset.sum_cons]
        exact (hf a).add ih
    have h2 := h1.add (hsv_y ⟨k, by omega⟩)
    refine h2.congr fun n ↦ ?_
    dsimp only
    rw [add_div, Finset.sum_div]
  have hle_ev : ∀ᶠ n : ℕ in atTop,
      ((∑ i : Fin (k - 1),
          Real.log ((euclidOp g (rvInducedMatSp hπ hm e hγ₀_loop hunb n y)).singularValues i)) +
        Real.log ((euclidOp g (rvInducedMatSp hπ hm e hγ₀_loop hunb n y)).singularValues k)) /
          (n : ℝ) ≤ Ucoc n y / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    let A := rvInducedMatSp hπ hm e hγ₀_loop hunb n y
    have hA : IsSympMat g A := isSympMat_rvInducedMatSp hπ hm e he hγ₀_loop hunb n y
    have hsv1 := (wedgeFundOp_singularValues_zero_and_one hk1 hkg hA).2
    have hle_norm :
        (wedgeFundOp hkg A hA).singularValues 1 ≤
          ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y ∘L
            (ContinuousLinearMap.id ℝ (wedgeFund g k hkg) - (P_fwd y).1)‖ := by
      have h := singularValues_one_le_norm_comp_sub_proj1
        (rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y) (P_fwd y)
      have hco : (rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y).toLinearMap =
          wedgeFundOp hkg A hA := by
        rw [rvInducedWedgeOp_def, wedgeFundCLM_def]
        ext x
        rfl
      rwa [hco] at h
    have hprod_pos : 0 < ∏ i : Fin (k - 1), (euclidOp g A).singularValues i :=
      Finset.prod_pos fun i _ ↦ singularValues_euclidOp_pos hA ⟨i.1, by omega⟩
    have hsk_pos : 0 < (euclidOp g A).singularValues k :=
      singularValues_euclidOp_pos hA ⟨k, by omega⟩
    have hsv1_pos : 0 < (wedgeFundOp hkg A hA).singularValues 1 := by
      rw [hsv1]; exact mul_pos hprod_pos hsk_pos
    have hlog_le := Real.log_le_log hsv1_pos hle_norm
    rw [hsv1, Real.log_mul hprod_pos.ne' hsk_pos.ne',
      Real.log_prod fun i _ ↦ (singularValues_euclidOp_pos hA ⟨i.1, by omega⟩).ne'] at hlog_le
    exact hlog_le
  have hlim_le :
      (∑ i : Fin (k - 1), rvLyap hπ hm e he hγ₀_loop hunb ⟨i.1, by omega⟩) +
        rvLyap hπ hm e he hγ₀_loop hunb ⟨k, by omega⟩ ≤ subadditiveConstant Ucoc ν₀ :=
    le_of_tendsto_of_tendsto hsum_lim hU_y hle_ev
  have hsum_eq :
      (∑ i : Fin (k - 1), rvLyap hπ hm e he hγ₀_loop hunb ⟨i.1, by omega⟩) =
        rvTopExp hπ hm e he hγ₀_loop hunb (k - 1) :=
    sum_rvLyap_eq_rvTopExp hπ hm e he hγ₀_loop hunb (by omega)
  have htop_diff :
      rvLyap hπ hm e he hγ₀_loop hunb ⟨k - 1, by omega⟩ =
        rvTopExp hπ hm e he hγ₀_loop hunb k - rvTopExp hπ hm e he hγ₀_loop hunb (k - 1) := by
    rw [rvLyap_of_lt hπ hm e he hγ₀_loop hunb (by dsimp; omega)]
    have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk1
    simp only [hk_eq]
  linarith

/-- **Simplicity of the Induced Lyapunov Spectrum**: the induced symplectic Lyapunov exponents
`rvLyap : Fin (2 * g) → ℝ` are strictly decreasing. -/
theorem strictAnti_rvLyap {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g : ℕ}
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π)
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀) :
    StrictAnti (rvLyap hπ hm e he hγ₀_loop hunb) := by
  have hadj : ∀ (j : ℕ) (hj : j + 1 < 2 * g),
      rvLyap hπ hm e he hγ₀_loop hunb ⟨j + 1, hj⟩ <
        rvLyap hπ hm e he hγ₀_loop hunb ⟨j, by omega⟩ := by
    intro j hj
    by_cases hjg : j < g
    · simpa using rvLyap_succ_lt_of_le hπ hm (k := j + 1) (Nat.succ_pos j) (by omega)
        e he hγ₀_loop hγ₀_pos hunb
    · let k : ℕ := 2 * g - 1 - j
      have hk1 : 1 ≤ k := by omega
      have hkg : k ≤ g := by omega
      have hlt := rvLyap_succ_lt_of_le hπ hm hk1 hkg e he hγ₀_loop hγ₀_pos hunb
      have h1 : (⟨k, by omega⟩ : Fin (2 * g)).rev = ⟨j, by omega⟩ := by
        ext; simp [k]; omega
      have h2 : (⟨k - 1, by omega⟩ : Fin (2 * g)).rev = ⟨j + 1, hj⟩ := by
        ext; simp [k]; omega
      rw [← h1, ← h2, rvLyap_rev, rvLyap_rev]
      linarith
  intro i j hij
  have hij_lt : i.1 < j.1 := hij
  suffices ∀ (d : ℕ) (hd : i.1 + d + 1 < 2 * g),
      rvLyap hπ hm e he hγ₀_loop hunb ⟨i.1 + d + 1, hd⟩ <
        rvLyap hπ hm e he hγ₀_loop hunb i by
    have heq : (⟨i.1 + (j.1 - i.1 - 1) + 1, by omega⟩ : Fin (2 * g)) = j := by
      ext; dsimp; omega
    simpa [heq] using this (j.1 - i.1 - 1) (by omega)
  intro d
  induction d with
  | zero => intro hd; exact hadj i.1 hd
  | succ d ih =>
    intro hd
    exact (hadj (i.1 + d + 1) hd).trans (ih (by omega))

/-- Strict positivity of the top `g` induced Lyapunov exponents. -/
theorem rvLyap_pos_of_lt {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g : ℕ}
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π)
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀)
    {i : Fin (2 * g)} (hi : i.1 < g) :
    0 < rvLyap hπ hm e he hγ₀_loop hunb i := by
  have hanti := strictAnti_rvLyap hπ hm e he hγ₀_loop hγ₀_pos hunb
  have hlt : i < i.rev := by
    change i.1 < i.rev.1
    simp only [Fin.val_rev]
    omega
  have h := hanti hlt
  rw [rvLyap_rev] at h
  linarith

private lemma tendsto_zero_of_tendsto_birkhoffAverage {X : Type*} {T : X → X}
    {f : X → ℝ} {x : X} {c : ℝ}
    (hlim : Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T f n x) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ f (T^[n] x) / (n : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) *
      birkhoffAverage ℝ T f (n + 1) x - birkhoffAverage ℝ T f n x) atTop (𝓝 (1 * c - c)) := by
    have hratio : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ 1 + (n : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      rw [add_zero] at h0
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hne]
    exact (hratio.mul (hlim.comp (tendsto_add_atTop_nat 1))).sub hlim
  rw [one_mul, sub_self] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hne1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  simp only [birkhoffAverage, smul_eq_mul, birkhoffSum_succ_apply]
  field_simp [hne, hne1]
  ring

/-- **Birkhoff Ergodic & One-Step Sublinear Controls** under `rvInvMeasure π γ₀`:
for `ν₀`-a.e. `y`,
1. `birkhoffSum F (rvInducedRoof π γ₀) n y / n → ∫ rvInducedRoof dν₀ > 0`,
2. `log ‖A^{(1)}(F^[n] y)‖ / n → 0`,
3. `log (fvMaxCS π (rvInducedWord π γ₀ (F^[n] y))) / n → 0`. -/
theorem ae_birkhoff_controls_rvInvMeasure {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {g : ℕ} (hg : 1 ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π)
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀) :
    ∀ᵐ y ∂(rvInvMeasure π γ₀),
      Tendsto (fun n : ℕ ↦
        birkhoffSum (rvInducedMap π γ₀) (rvInducedRoof π γ₀) n y / (n : ℝ))
        atTop (𝓝 (∫ x, rvInducedRoof π γ₀ x ∂(rvInvMeasure π γ₀))) ∧
      Tendsto (fun n : ℕ ↦
        Real.log ‖(euclidOp g (rvInducedMatSp hπ hm e hγ₀_loop hunb 1
          ((rvInducedMap π γ₀)^[n] y))).toContinuousLinearMap‖ / (n : ℝ))
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦
        Real.log (fvMaxCS π (rvInducedWord π γ₀ ((rvInducedMap π γ₀)^[n] y)) : ℝ) /
          (n : ℝ))
        atTop (𝓝 0) := by
  let ν₀ := rvInvMeasure π γ₀
  have _ : IsProbabilityMeasure ν₀ := isProbabilityMeasure_rvInvMeasure hπ hm hγ₀_pos hunb
  have herg := ergodic_rvInducedMap_rvInvMeasure hπ hm hγ₀_loop hγ₀_pos hunb
  have hroof_int := integrable_rvInducedRoof_rvInvMeasure hπ hm hγ₀_pos hunb
  have hmat_int := integrable_log_norm_rvInducedMatSp_rvInvMeasure hπ hm hg e he hγ₀_loop
    hγ₀_pos hunb
  have hcol_int : Integrable
      (fun x ↦ Real.log (fvMaxCS π (rvInducedWord π γ₀ x) : ℝ)) ν₀ :=
    ((integrable_log_rvMaxColSum_rvInducedWord hπ hm hunb).smul_measure
      ENNReal.ofReal_ne_top).mono_measure (rvInvMeasure_le_smul_rvRefMeasure hπ hm hγ₀_pos hunb)
  filter_upwards [herg.ae_tendsto_birkhoffAverage_integral hroof_int,
    herg.ae_tendsto_birkhoffAverage_integral hmat_int,
    herg.ae_tendsto_birkhoffAverage_integral hcol_int] with y hroof hmat hcol
  refine ⟨?_, ?_, ?_⟩
  · refine hroof.congr fun n ↦ ?_
    rw [birkhoffAverage, smul_eq_mul, div_eq_inv_mul]
  · exact tendsto_zero_of_tendsto_birkhoffAverage hmat
  · exact tendsto_zero_of_tendsto_birkhoffAverage hcol

end LyapunovSimplicity

end Dynamics
