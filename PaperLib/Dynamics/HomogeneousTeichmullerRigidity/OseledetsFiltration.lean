module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.InducedFiltration
import Mathlib.Data.Nat.Nth

/-!
# Global Symplectic Oseledets Filtration and Forni–Avila–Viana Theorem

This module completes the proof of `Dynamics.forniAvilaViana_rauzyVeech_simpleLyapunovSpectrum` by
propagating the `rvInvMeasure π γ₀`-almost-everywhere discrete simple symplectic Oseledets flag
(`ae_hasDiscreteSimpleFlag_rvInvMeasure`) to Lebesgue-almost every positive length vector
`ℓ : 𝒜 → ℝ`:

1. **Scaling invariance (`hasDiscreteSimpleFlag_smul`)**: positive scaling `ℓ ↦ c • ℓ` preserves
   `HasDiscreteSimpleFlag` verbatim with the same return times and flag.
2. **Loop-prefix shift invariance (`hasDiscreteSimpleFlag_mulVec_rvPathMatReal`)**: prepending any
   Rauzy–Veech loop `γ` at `π` shifts return times by `r (k₀ + j) = γ.length + r' j`, shifts
   logarithmic return times by the additive constant `log (|ℓ| / |ℓ'|)`, and pulls the filtration
   back along the symplectic automorphism `rvLoopEnd hπ hm hloop`.
3. **Global measure transfer (`ae_hasDiscreteSimpleFlag_volume`)**: transports the null exceptional
   set from `rvInvMeasure π γ₀` to `rvRefMeasure π γ₀`, `rvSimplexMeasure 𝒜`, `rvConeMeasure 𝒜`,
   and Lebesgue measure via `rvConeOver` and countable pushforwards by unimodular Rauzy–Veech path
   matrices `(rvPathMatReal γ π).mulVecLin`, then invokes Poincaré recurrence
   `ae_infinitely_often_rvCylinder_volume`.
4. **Main theorem (`forniAvilaViana_rauzyVeech_simpleLyapunovSpectrum_proof`)**: plugs
   `ae_hasDiscreteSimpleFlag_volume` directly into `forniAvilaViana_of_discrete_simple_flag`. -/

@[expose] public section

universe u

open scoped BigOperators ENNReal Matrix
open MeasureTheory Filter Topology

namespace Dynamics

section GlobalFiltration

variable {𝒜 : Type u} [Fintype 𝒜] [Nonempty 𝒜]

/-- Positive scaling preserves `HasDiscreteSimpleFlag` with the same return times and flag. -/
theorem hasDiscreteSimpleFlag_smul {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g : ℕ} {lyap : Fin (2 * g) → ℝ}
    {J₀ : Module.End ℝ (ietSymplecticSpace π)} {ℓ : 𝒜 → ℝ} {c : ℝ} (hc : 0 < c)
    (h : HasDiscreteSimpleFlag hπ hm lyap J₀ ℓ) :
    HasDiscreteSimpleFlag hπ hm lyap J₀ (c • ℓ) := by
  obtain ⟨hinf, r, F, hr0, hr_mono, hr_iff, ht_top, ht_ratio, hF0, hFlast, hF_anti, hF_dim,
    hF_lim⟩ := h
  have hinf' : IsInfinitelyRauzyInducible π (c • ℓ) :=
    (fvInfRauzyInd_smul hc).mpr hinf
  have hratio_eq : ∀ n : ℕ,
      ietTotalLength (c • ℓ) / ietTotalLength (rauzyVeechLenIter n π (c • ℓ)) =
        ietTotalLength ℓ / ietTotalLength (rauzyVeechLenIter n π ℓ) := fun n ↦ by
    rw [rauzyVeechLenIter_smul hc, ietTotalLength_smul, ietTotalLength_smul,
      mul_div_mul_left _ _ hc.ne']
  refine ⟨hinf', r, F, hr0, hr_mono, ?_, ?_, ?_, hF0, hFlast, hF_anti, hF_dim, ?_⟩
  · intro n
    rw [rauzyVeechPermIter_smul hc]
    exact hr_iff n
  · simp_rw [hratio_eq]
    exact ht_top
  · simp_rw [hratio_eq]
    exact ht_ratio
  · intro i v hvin hvout hret_fn
    have hret_fn' : ∀ k, rauzyVeechPermIter (r k) π ℓ = π := fun k ↦ by
      rw [← rauzyVeechPermIter_smul hc (r k) π ℓ]
      exact hret_fn k
    have hret_end : ∀ k,
        rauzyVeechReturnEnd hπ hm hinf' (hret_fn k) =
          rauzyVeechReturnEnd hπ hm hinf (hret_fn' k) := by
      intro k
      ext u α
      rw [rauzyVeechReturnEnd_apply, rauzyVeechReturnEnd_apply, fvRauzyCocycle_smul hc]
    refine (hF_lim i v hvin hvout hret_fn').congr fun k ↦ ?_
    rw [hratio_eq (r k), hret_end k]

private lemma tendsto_add_const_div_add_const {f : ℕ → ℝ} (hf : Tendsto f atTop atTop)
    (hr : Tendsto (fun j ↦ f (j + 1) / f j) atTop (𝓝 1)) (s₀ : ℝ) :
    Tendsto (fun j ↦ (f (j + 1) + s₀) / (f j + s₀)) atTop (𝓝 1) := by
  have hs0 : Tendsto (fun j ↦ s₀ / f j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hf
  have hnum : Tendsto (fun j ↦ f (j + 1) / f j + s₀ / f j) atTop (𝓝 (1 + 0)) :=
    hr.add hs0
  have hden : Tendsto (fun j ↦ 1 + s₀ / f j) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hs0
  rw [add_zero] at hnum hden
  have hq := hnum.div hden one_ne_zero
  rw [div_one] at hq
  refine hq.congr' ?_
  filter_upwards [hf.eventually_gt_atTop 0,
      (hf.atTop_add (tendsto_const_nhds (x := s₀))).eventually_gt_atTop 0] with j hfj hfs
  dsimp only [Pi.div_apply]
  have hne1 : f j ≠ 0 := hfj.ne'
  have hne2 : f j + s₀ ≠ 0 := hfs.ne'
  field_simp [hne1, hne2]

private lemma tendsto_div_add_const {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) (s₀ : ℝ) :
    Tendsto (fun j ↦ f j / (f j + s₀)) atTop (𝓝 1) := by
  have hs0 : Tendsto (fun j ↦ s₀ / f j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hf
  have hden : Tendsto (fun j ↦ 1 + s₀ / f j) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hs0
  rw [add_zero] at hden
  have hq := hden.inv₀ one_ne_zero
  rw [inv_one] at hq
  refine hq.congr' ?_
  filter_upwards [hf.eventually_gt_atTop 0,
      (hf.atTop_add (tendsto_const_nhds (x := s₀))).eventually_gt_atTop 0] with j hfj hfs
  have hne1 : f j ≠ 0 := hfj.ne'
  have hne2 : f j + s₀ ≠ 0 := hfs.ne'
  field_simp [hne1, hne2]

/-- Prepending any Rauzy–Veech loop `γ` at `π` preserves `HasDiscreteSimpleFlag`. -/
theorem hasDiscreteSimpleFlag_mulVec_rvPathMatReal {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {g : ℕ}
    {lyap : Fin (2 * g) → ℝ} {J₀ : Module.End ℝ (ietSymplecticSpace π)}
    {γ : List Bool} (hloop : fvPathPerm γ π = π) {ℓ' : 𝒜 → ℝ}
    (h : HasDiscreteSimpleFlag hπ hm lyap J₀ ℓ') :
    HasDiscreteSimpleFlag hπ hm lyap J₀ (rvPathMatReal γ π *ᵥ ℓ') := by
  classical
  obtain ⟨hinf', r', F', hr'0, hr'_mono, hr'_iff, ht'_top, ht'_ratio, hF'0, hF'last, hF'_anti,
    hF'_dim, hF'_lim⟩ := h
  let ℓ : 𝒜 → ℝ := rvPathMatReal γ π *ᵥ ℓ'
  let L : ℕ := γ.length
  have hiter := rvIter_of_mulVec_rvPathMat hπ hm γ hinf'.1
  have hℓ_eq : ℓ = (fvPathMat γ π).map (Int.cast : ℤ → ℝ) *ᵥ ℓ' := rfl
  have hℓ_pos : IsPosLengthVec ℓ := hiter.1
  have hℓ_permL : rauzyVeechPermIter L π ℓ = π := hiter.2.1.trans hloop
  have hℓ_lenL : rauzyVeechLenIter L π ℓ = ℓ' := hiter.2.2.1
  have hℓ_cocL : rauzyVeechCocycleMatrix 0 L π ℓ = fvPathMat γ π := hiter.2.2.2.1
  have hℓ_cyl : ℓ ∈ rvCylinder π γ := ⟨ℓ', hinf'.1, rfl⟩
  have hiter_add : ∀ n : ℕ, rauzyVeechIter (L + n) π ℓ = rauzyVeechIter n π ℓ' := fun n ↦ by
    rw [rauzyVeechIter_add L n π ℓ, hℓ_permL, hℓ_lenL]
  have hperm_add : ∀ n : ℕ, rauzyVeechPermIter (L + n) π ℓ = rauzyVeechPermIter n π ℓ' :=
    fun n ↦ by rw [rauzyVeechPermIter_def, hiter_add n]; rfl
  have hlen_add : ∀ n : ℕ, rauzyVeechLenIter (L + n) π ℓ = rauzyVeechLenIter n π ℓ' :=
    fun n ↦ by rw [rauzyVeechLenIter_def, hiter_add n]; rfl
  have hinf : IsInfinitelyRauzyInducible π ℓ := by
    refine ⟨hℓ_pos, fun m ↦ ?_⟩
    by_cases hml : m < L
    · exact rvCylinder_no_tie hπ hm hℓ_cyl hml
    · have hm_eq : m = L + (m - L) := (Nat.add_sub_cancel' (not_lt.mp hml)).symm
      rw [hm_eq, hperm_add (m - L), hlen_add (m - L)]
      exact hinf'.2 (m - L)
  have hP_inf : {m : ℕ | rauzyVeechPermIter m π ℓ = π}.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun j ↦ L + r' j)
      (fun j₁ j₂ hij ↦ hr'_mono.injective (Nat.add_left_cancel hij)) fun j ↦ ?_
    rw [Set.mem_ofPred_eq, hperm_add (r' j)]
    exact (hr'_iff (r' j)).mpr ⟨j, rfl⟩
  let r : ℕ → ℕ := Nat.nth (fun m ↦ rauzyVeechPermIter m π ℓ = π)
  have hr_mono : StrictMono r := Nat.nth_strictMono hP_inf
  have hr0 : r 0 = 0 := by
    have h0 := Nat.nth_count (p := fun m ↦ rauzyVeechPermIter m π ℓ = π)
      (rauzyVeechPermIter_zero π ℓ)
    simpa [r] using h0
  have hr_iff : ∀ m, rauzyVeechPermIter m π ℓ = π ↔ ∃ k, r k = m := fun m ↦
    ⟨fun hret ↦ ⟨Nat.count (fun j ↦ rauzyVeechPermIter j π ℓ = π) m, Nat.nth_count hret⟩,
     fun ⟨k, hk⟩ ↦ hk ▸ Nat.nth_mem_of_infinite hP_inf k⟩
  let k₀ : ℕ := Nat.count (fun m ↦ rauzyVeechPermIter m π ℓ = π) L
  have hr_shift : ∀ j : ℕ, r (j + k₀) = L + r' j := by
    intro j
    induction j with
    | zero =>
      rw [zero_add, hr'0, add_zero]
      exact Nat.nth_count hℓ_permL
    | succ j ih =>
      have hret_next : rauzyVeechPermIter (L + r' (j + 1)) π ℓ = π := by
        rw [hperm_add (r' (j + 1))]
        exact (hr'_iff (r' (j + 1))).mpr ⟨j + 1, rfl⟩
      have hle1 : r (j + 1 + k₀) ≤ L + r' (j + 1) := by
        obtain ⟨m, hm_eq⟩ := (hr_iff (L + r' (j + 1))).mp hret_next
        have hlt : r (j + k₀) < r m := by
          rw [ih, hm_eq]
          exact Nat.add_lt_add_left (hr'_mono (Nat.lt_succ_self j)) L
        have hm_gt : j + k₀ < m := hr_mono.lt_iff_lt.mp hlt
        rw [← hm_eq]
        exact hr_mono.monotone (by omega)
      have hle2 : L + r' (j + 1) ≤ r (j + 1 + k₀) := by
        have hlt_step : r (j + k₀) < r (j + 1 + k₀) := hr_mono (by omega)
        have hL_le : L ≤ r (j + 1 + k₀) := by omega
        let d : ℕ := r (j + 1 + k₀) - L
        have hd_eq : L + d = r (j + 1 + k₀) := Nat.add_sub_cancel' hL_le
        have hret_d : rauzyVeechPermIter d π ℓ' = π := by
          rw [← hperm_add d, hd_eq]
          exact (hr_iff _).mpr ⟨j + 1 + k₀, rfl⟩
        obtain ⟨i, hi_eq⟩ := (hr'_iff d).mp hret_d
        have hji : r' j < r' i := by omega
        have hj_lt : j < i := hr'_mono.lt_iff_lt.mp hji
        have hri : r' (j + 1) ≤ r' i := hr'_mono.monotone (by omega)
        omega
      exact le_antisymm hle1 hle2
  let t : ℕ → ℝ := fun m ↦
    Real.log (ietTotalLength ℓ / ietTotalLength (rauzyVeechLenIter m π ℓ))
  let t' : ℕ → ℝ := fun m ↦
    Real.log (ietTotalLength ℓ' / ietTotalLength (rauzyVeechLenIter m π ℓ'))
  let s₀ : ℝ := Real.log (ietTotalLength ℓ / ietTotalLength ℓ')
  have htot_ℓ : 0 < ietTotalLength ℓ := ietTotalLength_pos_of_pos hℓ_pos
  have htot_ℓ' : 0 < ietTotalLength ℓ' := ietTotalLength_pos_of_pos hinf'.1
  have ht_shift : ∀ n : ℕ, t (L + n) = t' n + s₀ := by
    intro n
    have htot_n : 0 < ietTotalLength (rauzyVeechLenIter n π ℓ') :=
      ietTotalLength_pos_of_pos (hinf'.isPosLengthVec hπ hm n)
    dsimp only [t, t', s₀]
    rw [hlen_add n, add_comm,
      ← Real.log_mul (div_pos htot_ℓ htot_ℓ').ne' (div_pos htot_ℓ' htot_n).ne',
      div_mul_div_cancel₀ htot_ℓ'.ne']
  have ht_r_shift : ∀ j : ℕ, t (r (j + k₀)) = t' (r' j) + s₀ := fun j ↦ by
    rw [hr_shift j, ht_shift (r' j)]
  have ht_top : Tendsto (fun k ↦ t (r k)) atTop atTop := by
    rw [← tendsto_add_atTop_iff_nat k₀]
    have h1 : Tendsto (fun j ↦ t' (r' j) + s₀) atTop atTop :=
      ht'_top.atTop_add tendsto_const_nhds
    exact h1.congr fun j ↦ (ht_r_shift j).symm
  have ht_ratio : Tendsto (fun k ↦ t (r (k + 1)) / t (r k)) atTop (𝓝 1) := by
    rw [← tendsto_add_atTop_iff_nat k₀]
    refine (tendsto_add_const_div_add_const ht'_top ht'_ratio s₀).congr fun j ↦ ?_
    have h1 : j + 1 + k₀ = j + k₀ + 1 := by omega
    rw [ht_r_shift j, ← ht_r_shift (j + 1), h1]
  let M₀ : Module.End ℝ (ietSymplecticSpace π) := rvLoopEnd hπ hm hloop
  let e₀ : ietSymplecticSpace π ≃ₗ[ℝ] ietSymplecticSpace π :=
    symplecticEquiv (nondegenerate_ietSymplecticForm π) (ietSymplecticForm_rvLoopEnd hπ hm hloop)
  let F : Fin (2 * g + 1) → Submodule ℝ (ietSymplecticSpace π) :=
    fun k ↦ (F' k).comap e₀.toLinearMap
  have hcoc_add : ∀ n : ℕ, rauzyVeechCocycleMatrix 0 (L + n) π ℓ =
      fvPathMat γ π * rauzyVeechCocycleMatrix 0 n π ℓ' := by
    intro n
    rw [← rauzyVeechCocycleMatrix_mul (Nat.zero_le L) (Nat.le_add_right L n) π ℓ, hℓ_cocL,
      rauzyVeechCocycleMatrix_add_shift L n π ℓ, hℓ_permL, hℓ_lenL]
  refine ⟨hinf, r, F, hr0, hr_mono, hr_iff, ht_top, ht_ratio, ?_, ?_, ?_, ?_, ?_⟩
  · simp [F, hF'0]
  · ext v
    simp only [F, hF'last, Submodule.mem_comap, Submodule.mem_bot, LinearEquiv.coe_coe,
      map_eq_zero_iff _ e₀.injective]
  · intro k₁ k₂ hle v hv
    exact hF'_anti hle hv
  · intro k
    have heq : (F k).map e₀.toLinearMap = F' k := by
      ext w
      constructor
      · rintro ⟨u, hu, rfl⟩; exact hu
      · intro hw; exact ⟨e₀.symm w, by simp [F, hw], e₀.apply_symm_apply w⟩
    have hfr := LinearEquiv.finrank_map_eq e₀ (F k)
    change Module.finrank ℝ ((F k).map e₀.toLinearMap) = Module.finrank ℝ (F k) at hfr
    rw [heq, hF'_dim k] at hfr
    exact hfr.symm
  · intro i v hvin hvout hret_fn
    rw [← tendsto_add_atTop_iff_nat k₀]
    let w : ietSymplecticSpace π := M₀ v
    have hwin : w ∈ F' i.castSucc := hvin
    have hwout : w ∉ F' i.succ := hvout
    have hret'_fn : ∀ j, rauzyVeechPermIter (r' j) π ℓ' = π :=
      fun j ↦ (hr'_iff (r' j)).mpr ⟨j, rfl⟩
    have hlim' := hF'_lim i w hwin hwout hret'_fn
    have hfactor := tendsto_div_add_const ht'_top s₀
    have hprod := hfactor.mul hlim'
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [ht'_top.eventually_gt_atTop 0,
        (ht'_top.atTop_add (tendsto_const_nhds (x := s₀))).eventually_gt_atTop 0] with j ht'p htsp
    have hret_end : rauzyVeechReturnEnd hπ hm hinf (hret_fn (j + k₀)) v =
        rauzyVeechReturnEnd hπ hm hinf' (hret'_fn j) w := by
      apply Subtype.ext
      ext α
      have hmap_mul : (fvPathMat γ π * rauzyVeechCocycleMatrix 0 (r' j) π ℓ').map
            (Int.cast : ℤ → ℝ) =
          (fvPathMat γ π).map (Int.cast : ℤ → ℝ) *
            (rauzyVeechCocycleMatrix 0 (r' j) π ℓ').map (Int.cast : ℤ → ℝ) := by
        ext a b; simp [Matrix.mul_apply]
      rw [rauzyVeechReturnEnd_apply, rauzyVeechReturnEnd_apply, hr_shift j, hcoc_add (r' j),
        hmap_mul, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
      dsimp only [w, M₀]
      rw [rvLoopEnd_apply, rvPathMatReal_def]
    rw [hret_end]
    change (t' (r' j) / (t' (r' j) + s₀)) *
        ((t' (r' j))⁻¹ * Real.log (hodgeNorm (ietSymplecticForm π) J₀
          (rauzyVeechReturnEnd hπ hm hinf' (hret'_fn j) w))) =
      (t (r (j + k₀)))⁻¹ * Real.log (hodgeNorm (ietSymplecticForm π) J₀
        (rauzyVeechReturnEnd hπ hm hinf' (hret'_fn j) w))
    rw [ht_r_shift j]
    have hne1 : t' (r' j) ≠ 0 := ht'p.ne'
    have hne2 : t' (r' j) + s₀ ≠ 0 := htsp.ne'
    field_simp [hne1, hne2]

private lemma rvRefMeasure_ac_rvInvMeasure {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀) :
    rvRefMeasure π γ₀ ≪ rvInvMeasure π γ₀ := by
  intro s hs
  have hle := smul_rvRefMeasure_le_rvInvMeasure hπ hm hγ₀_pos hunb s
  rw [smul_apply, smul_eq_mul, hs, nonpos_iff_eq_zero] at hle
  have hc_pos : 0 < (rvDistConst π γ₀)⁻¹ := inv_pos.mpr (rvDistConst_pos hπ hm γ₀)
  have hc_ne : ENNReal.ofReal (rvDistConst π γ₀)⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
  exact (mul_eq_zero.mp hle).resolve_left hc_ne

/-- **Global Lebesgue-a.e. Discrete Simple Symplectic Oseledets Filtration**: for Lebesgue-a.e.
positive length vector `ℓ : 𝒜 → ℝ`, `ℓ` admits a discrete simple symplectic forward Oseledets flag
along all Rauzy–Veech return times to `π`, with spectrum
`lyap i = rvLyap i / ∫ rvInducedRoof dν₀`. -/
theorem ae_hasDiscreteSimpleFlag_volume {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {g : ℕ} (hg : 1 ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π)
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀) :
    ∀ᵐ ℓ ∂(volume.restrict {ℓ : 𝒜 → ℝ | IsPosLengthVec ℓ}),
      HasDiscreteSimpleFlag hπ hm
        (fun i ↦ rvLyap hπ hm e he hγ₀_loop hunb i /
          ∫ x, rvInducedRoof π γ₀ x ∂(rvInvMeasure π γ₀))
        (sympHodgeStar e) ℓ := by
  classical
  let lyap : Fin (2 * g) → ℝ := fun i ↦
    rvLyap hπ hm e he hγ₀_loop hunb i /
      ∫ x, rvInducedRoof π γ₀ x ∂(rvInvMeasure π γ₀)
  have href_ac := rvRefMeasure_ac_rvInvMeasure hπ hm hγ₀_pos hunb
  have hgood_ref : ∀ᵐ y ∂(rvRefMeasure π γ₀),
      HasDiscreteSimpleFlag hπ hm lyap (sympHodgeStar e) y :=
    href_ac.ae_le (ae_hasDiscreteSimpleFlag_rvInvMeasure hπ hm hg e he hγ₀_loop hγ₀_pos hunb)
  let Bad : Set (𝒜 → ℝ) :=
    {y | y ∈ rvSimplexCyl π γ₀ ∧ ¬ HasDiscreteSimpleFlag hπ hm lyap (sympHodgeStar e) y}
  have hBad_zero : rvRefMeasure π γ₀ Bad = 0 :=
    measure_mono_null (fun _ hy ↦ hy.2) (ae_iff.mp hgood_ref)
  let B₀ : Set (𝒜 → ℝ) := toMeasurable (rvRefMeasure π γ₀) Bad ∩ rvSimplexCyl π γ₀
  have hB₀_meas : MeasurableSet B₀ :=
    (measurableSet_toMeasurable _ _).inter (measurableSet_rvSimplexCyl hπ hm γ₀)
  have hBad_sub : Bad ⊆ B₀ := Set.subset_inter (subset_toMeasurable _ _) (fun _ hy ↦ hy.1)
  have hB₀_sub : B₀ ⊆ rvSimplexCyl π γ₀ := Set.inter_subset_right
  have hB₀_ref_zero : rvRefMeasure π γ₀ B₀ = 0 :=
    measure_mono_null Set.inter_subset_left (by rw [measure_toMeasurable]; exact hBad_zero)
  have hB₀_simp_zero : rvSimplexMeasure 𝒜 B₀ = 0 := by
    rw [rvRefMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply hB₀_meas,
      Set.inter_eq_left.mpr hB₀_sub] at hB₀_ref_zero
    have hinv_ne : (rvSimplexMeasure 𝒜 (rvSimplexCyl π γ₀))⁻¹ ≠ 0 := by
      rw [rvSimplexMeasure_rvSimplexCyl hπ hm γ₀]
      exact ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
    exact (mul_eq_zero.mp hB₀_ref_zero).resolve_left hinv_ne
  have hcone_cone_zero : rvConeMeasure 𝒜 (rvConeOver B₀) = 0 := by
    rw [← rvSimplexMeasure_apply hB₀_meas, hB₀_simp_zero]
  have hcone_vol_zero : volume (rvConeOver B₀) = 0 := by
    have hres : volume.restrict {x : 𝒜 → ℝ | IsPosLengthVec x} (rvConeOver B₀) = 0 :=
      volume_restrict_posLengthSet_ac_rvConeMeasure hcone_cone_zero
    have hsub : rvConeOver B₀ ⊆ {x : 𝒜 → ℝ | IsPosLengthVec x} := fun _ hx ↦ hx.2
    rwa [Measure.restrict_apply (measurableSet_rvConeOver hB₀_meas),
      Set.inter_eq_left.mpr hsub] at hres
  let N_all : Set (𝒜 → ℝ) := ⋃ γ : List Bool, (fun x ↦ rvPathMatReal γ π *ᵥ x) '' rvConeOver B₀
  have hN_vol_zero : volume N_all = 0 := by
    refine measure_iUnion_null fun γ ↦ ?_
    let T : (𝒜 → ℝ) →ₗ[ℝ] (𝒜 → ℝ) := (rvPathMatReal γ π).mulVecLin
    change volume (T '' rvConeOver B₀) = 0
    rw [Measure.addHaar_image_linearMap volume T (rvConeOver B₀), hcone_vol_zero, mul_zero]
  have hN_res_zero : volume.restrict {x : 𝒜 → ℝ | IsPosLengthVec x} N_all = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.restrict_le_self N_all).trans hN_vol_zero.le)
  have hnotN : ∀ᵐ ℓ ∂(volume.restrict {x : 𝒜 → ℝ | IsPosLengthVec x}), ℓ ∉ N_all := by
    rw [ae_iff]
    have hset : {a : 𝒜 → ℝ | ¬ a ∉ N_all} = N_all := by ext x; simp
    rw [hset]
    exact hN_res_zero
  have hae_inf : ∀ᵐ ℓ ∂(volume.restrict {x : 𝒜 → ℝ | IsPosLengthVec x}),
      IsInfinitelyRauzyInducible π ℓ :=
    volume_restrict_posLengthSet_ac_rvConeMeasure.ae_le
      (ae_isInfinitelyRauzyInducible_rvConeMeasure hπ hm)
  filter_upwards [hae_inf, ae_infinitely_often_rvCylinder_volume hπ hm γ₀, hnotN]
    with ℓ hinf hhit hℓnotN
  obtain ⟨n, -, hret, hmem⟩ := hhit 0
  let ℓ' : 𝒜 → ℝ := rauzyVeechLenIter n π ℓ
  let γ : List Bool := rvOrbitWord π ℓ n
  have hloop : fvPathPerm γ π = π := (rvOrbitWord_perm_mat hinf n).1.trans hret
  have hℓ_eq : ℓ = rvPathMatReal γ π *ᵥ ℓ' := by
    have hcoc := hinf.cocycle_mulVec_lenIter_of_le hπ hm (Nat.zero_le n)
    rw [rauzyVeechLenIter_zero] at hcoc
    rw [rvPathMatReal_def, (rvOrbitWord_perm_mat hinf n).2]
    exact hcoc.symm
  have hℓ'_notB : ℓ' ∉ rvConeOver B₀ := by
    intro hmemB
    exact hℓnotN (Set.mem_iUnion.mpr ⟨γ, ℓ', hmemB, hℓ_eq.symm⟩)
  have hℓ'_cone : ℓ' ∈ rvConeOver (rvSimplexCyl π γ₀) := by
    rwa [rvConeOver_rvSimplexCyl hπ hm γ₀]
  have hℓ'_pos : IsPosLengthVec ℓ' := hℓ'_cone.2
  have hproj_cyl : rvProj ℓ' ∈ rvSimplexCyl π γ₀ := hℓ'_cone.1
  have hproj_notB : rvProj ℓ' ∉ B₀ := fun h ↦ hℓ'_notB ⟨h, hℓ'_pos⟩
  have hproj_good : HasDiscreteSimpleFlag hπ hm lyap (sympHodgeStar e) (rvProj ℓ') := by
    by_contra hbad
    exact hproj_notB (hBad_sub ⟨hproj_cyl, hbad⟩)
  have htot' : 0 < ietTotalLength ℓ' := ietTotalLength_pos_of_pos hℓ'_pos
  have hℓ'_eq_smul : ietTotalLength ℓ' • rvProj ℓ' = ℓ' := by
    rw [rvProj_def, smul_smul, mul_inv_cancel₀ htot'.ne', one_smul]
  have hℓ'_good : HasDiscreteSimpleFlag hπ hm lyap (sympHodgeStar e) ℓ' := by
    rw [← hℓ'_eq_smul]
    exact hasDiscreteSimpleFlag_smul hπ hm htot' hproj_good
  rw [hℓ_eq]
  exact hasDiscreteSimpleFlag_mulVec_rvPathMatReal hπ hm hloop hℓ'_good

/-- Pure-proof under standard Lean axioms of the Forni–Avila–Viana Kontsevich–Zorich simplicity
theorem
`Dynamics.forniAvilaViana_rauzyVeech_simpleLyapunovSpectrum`. -/
theorem forniAvilaViana_rauzyVeech_simpleLyapunovSpectrum_proof {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {g : ℕ} (hg : 1 ≤ g)
    (hdim : Module.finrank ℝ (ietSymplecticSpace π) = 2 * g) :
    ∃ (φ : ℝ → (𝒜 → ℝ) → (𝒜 → ℝ))
      (J₀ : Module.End ℝ (ietSymplecticSpace π))
      (G : ℝ → (𝒜 → ℝ) → Module.End ℝ (ietSymplecticSpace π))
      (lyap : Fin (2 * g) → ℝ)
      (L : Fin (2 * g) → (𝒜 → ℝ) → Submodule ℝ (ietSymplecticSpace π)),
      IsCompatibleHodge (ietSymplecticForm π) J₀ ∧
      (∀ ℓ, φ 0 ℓ = ℓ) ∧
      (∀ s t ℓ, φ (s + t) ℓ = φ s (φ t ℓ)) ∧
      (∀ ℓ, G 0 ℓ = LinearMap.id) ∧
      (∀ s t ℓ, G (s + t) ℓ = (G s (φ t ℓ)).comp (G t ℓ)) ∧
      (∀ (t : ℝ) (ℓ : 𝒜 → ℝ) (u v : ietSymplecticSpace π),
        ietSymplecticForm π (G t ℓ u) (G t ℓ v) = ietSymplecticForm π u v) ∧
      (∀ᵐ ℓ ∂(volume.restrict {ℓ : 𝒜 → ℝ | IsPosLengthVec ℓ}),
        ∃ hinf : IsInfinitelyRauzyInducible π ℓ,
          (∀ (n : ℕ) (hret : rauzyVeechPermIter n π ℓ = π),
            G (Real.log (ietTotalLength ℓ / ietTotalLength (rauzyVeechLenIter n π ℓ))) ℓ =
              rauzyVeechReturnEnd hπ hm hinf hret) ∧
          HasSimpleSymplecticOseledetsAt φ (fun _ ↦ ietSymplecticForm π) (fun _ ↦ J₀) G ℓ
            lyap L) := by
  classical
  have hskew : ∀ u v : ietSymplecticSpace π,
      ietSymplecticForm π u v = -ietSymplecticForm π v u :=
    fun u v ↦ ietSymplecticForm_skew π v u
  obtain ⟨e, he⟩ := exists_symplectic_equiv_std hskew (nondegenerate_ietSymplecticForm π) hdim
  obtain ⟨γ₀, hunb, hγ₀_loop, hγ₀_ge⟩ := exists_neat_pos_rvLoop hπ hm
  have hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β :=
    fun α β ↦ lt_of_lt_of_le zero_lt_one (hγ₀_ge α β)
  let τ : ℝ := ∫ x, rvInducedRoof π γ₀ x ∂(rvInvMeasure π γ₀)
  have hτ_pos : 0 < τ := integral_rvInducedRoof_rvInvMeasure_pos hπ hm hγ₀_loop hγ₀_pos hunb
  let lyap : Fin (2 * g) → ℝ := fun i ↦ rvLyap hπ hm e he hγ₀_loop hunb i / τ
  have hlyap_anti : StrictAnti lyap := fun i j hij ↦
    div_lt_div_of_pos_right (strictAnti_rvLyap hπ hm e he hγ₀_loop hγ₀_pos hunb hij) hτ_pos
  have hlyap_sym : ∀ i : Fin (2 * g), lyap i.rev = -lyap i := fun i ↦ by
    dsimp only [lyap]
    rw [rvLyap_rev hπ hm e he hγ₀_loop hunb i, neg_div]
  have hM_zero : ∀ ℓ (hinf : IsInfinitelyRauzyInducible π ℓ),
      rauzyVeechReturnEnd hπ hm hinf (rauzyVeechPermIter_zero π ℓ) = LinearMap.id := by
    intro ℓ hinf
    rw [← rvLoopEnd_eq_rauzyVeechReturnEnd hπ hm hinf (rauzyVeechPermIter_zero π ℓ)]
    exact rvLoopEnd_nil hπ hm
  exact forniAvilaViana_of_discrete_simple_flag hskew (nondegenerate_ietSymplecticForm π)
    hπ hm hg hdim
    (fun ℓ hinf n hret ↦ rauzyVeechReturnEnd hπ hm hinf hret)
    hM_zero
    (fun ℓ hinf n hret u v ↦ ietSymplecticForm_rauzyVeechReturnEnd hπ hm hinf hret u v)
    (sympHodgeStar e) (isCompatibleHodge_sympHodgeStar e he)
    lyap hlyap_anti hlyap_sym
    (ae_hasDiscreteSimpleFlag_volume hπ hm hg e he hγ₀_loop hγ₀_pos hunb)

end GlobalFiltration

end Dynamics
