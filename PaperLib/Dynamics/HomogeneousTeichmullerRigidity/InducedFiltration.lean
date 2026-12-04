module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.LyapunovSimplicity
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SymplecticRaghunathan
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SymplecticOseledets
import Mathlib.Data.Nat.Nth

/-!
# Induced Forward Oseledets Filtration on the Base Simplex Cylinder

This module bridges the deterministic symplectic Raghunathan Oseledets filtration
(`exists_forward_oseledets_filtration`) and the simple induced Lyapunov spectrum (`rvLyap`,
`strictAnti_rvLyap`) to the full sequence of Rauzy–Veech return times to `π` for
`rvInvMeasure π γ₀`-almost every `y ∈ rvSimplexCyl π γ₀`:

1. **Canonical Hodge star and Euclidean bridge**: `sympHodgeStar e` is a compatible Hodge star on
   `(ietSymplecticSpace π, ietSymplecticForm π)` whose Hodge norm equals the Euclidean norm under
   `sympEuclidEquiv e`, intertwining `rvLoopEnd` with `euclidOp g (rvLoopMatSp ...)`.
2. **Positive scaling invariance**: `fvRauzyIter_smul`, `rauzyVeechPermIter_smul`,
   `rauzyVeechLenIter_smul`, and `fvRauzyCocycle_smul`.
3. **Full return-time Oseledets predicate `HasDiscreteSimpleFlag`**: matches the exact hypothesis
   of `forniAvilaViana_of_discrete_simple_flag`, interpolating arbitrary `π`-return times `r k`
   between consecutive induced return times `R (n k) ≤ r k < R (n k + 1)` via the sublinear prefix
   distortion control `log (fvMaxCS π η_n) / n → 0`.
4. **`ae_hasDiscreteSimpleFlag_rvInvMeasure`**: proves `HasDiscreteSimpleFlag` with spectrum
   `lyap i = rvLyap i / τ` (`τ = ∫ rvInducedRoof d(rvInvMeasure π γ₀) > 0`) for
   `rvInvMeasure π γ₀`-almost every `y`. -/

@[expose] public section

universe u

open scoped BigOperators ENNReal Matrix RealInnerProductSpace
open MeasureTheory Filter Topology ContinuousLinearMap

namespace Dynamics

section HodgeEuclideanBridge

variable {𝒜 : Type u} [Fintype 𝒜]

/-- Compatible Hodge star `J₀ = e⁻¹ ∘ stdHodge g ∘ e` on `ietSymplecticSpace π` induced by a
symplectic coordinate isomorphism `e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ)`. -/
def sympHodgeStar {π : PermPair 𝒜} {g : ℕ}
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ)) :
    Module.End ℝ (ietSymplecticSpace π) :=
  e.symm.toLinearMap.comp ((stdHodge g).comp e.toLinearMap)

@[simp]
lemma sympHodgeStar_apply {π : PermPair 𝒜} {g : ℕ}
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ)) (u : ietSymplecticSpace π) :
    sympHodgeStar e u = e.symm (stdHodge g (e u)) := rfl

lemma isCompatibleHodge_sympHodgeStar {π : PermPair 𝒜} {g : ℕ}
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v) :
    IsCompatibleHodge (ietSymplecticForm π) (sympHodgeStar e) := by
  have hstd := isCompatibleHodge_iff.mp (isCompatibleHodge_stdHodge g)
  rw [isCompatibleHodge_iff]
  refine ⟨fun u v ↦ ietSymplecticForm_skew π v u, fun u ↦ ?_, fun u v ↦ ?_, fun u hu ↦ ?_⟩
  · rw [sympHodgeStar_apply, sympHodgeStar_apply, e.apply_symm_apply, hstd.2.1 (e u), map_neg,
      e.symm_apply_apply]
  · rw [← he, sympHodgeStar_apply, sympHodgeStar_apply, e.apply_symm_apply, e.apply_symm_apply,
      hstd.2.2.1, he]
  · rw [← he, sympHodgeStar_apply, e.apply_symm_apply]
    exact hstd.2.2.2 (e u) fun h0 ↦ hu (e.injective (h0.trans (map_zero e).symm))

/-- Linear equivalence from `ietSymplecticSpace π` to `EuclideanSpace ℝ (Fin (2 * g))` induced by
a symplectic coordinate equivalence `e`. -/
noncomputable def sympEuclidEquiv {π : PermPair 𝒜} {g : ℕ}
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ)) :
    ietSymplecticSpace π ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * g)) :=
  e.trans (WithLp.linearEquiv 2 ℝ (Fin (2 * g) → ℝ)).symm

@[simp]
lemma sympEuclidEquiv_ofLp {π : PermPair 𝒜} {g : ℕ}
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ)) (u : ietSymplecticSpace π) :
    (sympEuclidEquiv e u).ofLp = e u := rfl

lemma hodgeNorm_sympHodgeStar_eq_norm {π : PermPair 𝒜} {g : ℕ}
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    (u : ietSymplecticSpace π) :
    hodgeNorm (ietSymplecticForm π) (sympHodgeStar e) u = ‖sympEuclidEquiv e u‖ := by
  have hsq : hodgeInner (ietSymplecticForm π) (sympHodgeStar e) u u =
      ‖sympEuclidEquiv e u‖ ^ 2 := by
    rw [hodgeInner_def, ← he, sympHodgeStar_apply, e.apply_symm_apply, ← hodgeInner_def,
      hodgeInner_stdHodge, ← real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    rfl
  rw [hodgeNorm_def, hsq, Real.sqrt_sq (norm_nonneg _)]

lemma sympEuclidEquiv_rvLoopEnd [Nonempty 𝒜] {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {g : ℕ}
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    {γ : List Bool} (hloop : fvPathPerm γ π = π) (u : ietSymplecticSpace π) :
    sympEuclidEquiv e (rvLoopEnd hπ hm hloop u) =
      euclidOp g (rvLoopMatSp hπ hm e hloop) (sympEuclidEquiv e u) := by
  ext i
  rw [euclidOp_apply_coord, rvLoopMatSp_def, sympEuclidEquiv_ofLp, sympEuclidEquiv_ofLp,
    sympCoordMat_mulVec_apply]

lemma rvLoopEnd_congr [Nonempty 𝒜] {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜)
    {γ₁ γ₂ : List Bool} (h₁ : fvPathPerm γ₁ π = π) (h₂ : fvPathPerm γ₂ π = π) (h : γ₁ = γ₂) :
    rvLoopEnd hπ hm h₁ = rvLoopEnd hπ hm h₂ := by
  subst h; rfl

end HodgeEuclideanBridge

section ScalingInvariance

variable {𝒜 : Type u} [Fintype 𝒜] [Nonempty 𝒜]

private lemma rvZeroLen_smul (π : PermPair 𝒜) (c : ℝ) (ℓ : 𝒜 → ℝ) :
    rvZeroLen π (c • ℓ) = c • rvZeroLen π ℓ := by
  ext α
  by_cases hα : α = topRightLabel π
  · subst hα
    simp only [rvZeroLen_topRightLabel, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [rvZeroLen_of_ne _ _ hα, Pi.smul_apply, smul_eq_mul]

private lemma rauzyVeechStep_smul {c : ℝ} (hc : 0 < c) (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) :
    rauzyVeechStep π (c • ℓ) =
      ((rauzyVeechStep π ℓ).1, c • (rauzyVeechStep π ℓ).2) := by
  rw [rauzyVeechStep_def, rauzyVeechStep_def]
  dsimp only [Pi.smul_apply, smul_eq_mul]
  simp only [mul_lt_mul_iff_right₀ hc]
  split_ifs <;> simp [rvZeroLen_smul]

private lemma rauzyVeechMatrix_smul {c : ℝ} (hc : 0 < c) (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) :
    rauzyVeechMatrix π (c • ℓ) = rauzyVeechMatrix π ℓ := by
  rw [rauzyVeechMatrix_def, rauzyVeechMatrix_def]
  dsimp only [Pi.smul_apply, smul_eq_mul]
  simp only [mul_lt_mul_iff_right₀ hc]

lemma fvRauzyIter_smul {c : ℝ} (hc : 0 < c) (n : ℕ) (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) :
    rauzyVeechIter n π (c • ℓ) =
      (rauzyVeechPermIter n π ℓ, c • rauzyVeechLenIter n π ℓ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rauzyVeechIter_succ, ih]
    exact rauzyVeechStep_smul hc _ _

lemma rauzyVeechPermIter_smul {c : ℝ} (hc : 0 < c) (n : ℕ) (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) :
    rauzyVeechPermIter n π (c • ℓ) = rauzyVeechPermIter n π ℓ := by
  rw [rauzyVeechPermIter_def, fvRauzyIter_smul hc]

lemma rauzyVeechLenIter_smul {c : ℝ} (hc : 0 < c) (n : ℕ) (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) :
    rauzyVeechLenIter n π (c • ℓ) = c • rauzyVeechLenIter n π ℓ := by
  rw [rauzyVeechLenIter_def, fvRauzyIter_smul hc]

lemma fvRauzyCocycle_smul {c : ℝ} (hc : 0 < c) (m n : ℕ) (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) :
    rauzyVeechCocycleMatrix m n π (c • ℓ) = rauzyVeechCocycleMatrix m n π ℓ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases hnm : n < m
    · rw [rauzyVeechCocycleMatrix_of_le (Nat.succ_le_of_lt hnm),
        rauzyVeechCocycleMatrix_of_le (Nat.succ_le_of_lt hnm)]
    · have hmn : m ≤ n := not_lt.mp hnm
      rw [rauzyVeechCocycleMatrix_succ_of_le hmn, rauzyVeechCocycleMatrix_succ_of_le hmn, ih,
        rauzyVeechStepMatrix_def, rauzyVeechStepMatrix_def,
        rauzyVeechPermIter_smul hc, rauzyVeechLenIter_smul hc, rauzyVeechMatrix_smul hc]

lemma fvInfRauzyInd_smul {c : ℝ} (hc : 0 < c) {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ} :
    IsInfinitelyRauzyInducible π (c • ℓ) ↔ IsInfinitelyRauzyInducible π ℓ := by
  simp only [isInfinitelyRauzyInducible_iff, rauzyVeechPermIter_smul hc, rauzyVeechLenIter_smul hc,
    Pi.smul_apply, smul_eq_mul, ne_eq, mul_eq_mul_left_iff, hc.ne', or_false]
  constructor
  · rintro ⟨hpos, hne⟩
    exact ⟨fun α ↦ pos_of_mul_pos_right (hpos α) hc.le, hne⟩
  · rintro ⟨hpos, hne⟩
    exact ⟨fun α ↦ mul_pos hc (hpos α), hne⟩

end ScalingInvariance

section InducedFiltration

variable {𝒜 : Type u} [Fintype 𝒜] [Nonempty 𝒜]

/-- Exact discrete simple symplectic Oseledets flag predicate at a positive length vector `ℓ`
matching the hypothesis of `forniAvilaViana_of_discrete_simple_flag`. -/
def HasDiscreteSimpleFlag {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g : ℕ} (lyap : Fin (2 * g) → ℝ)
    (J₀ : Module.End ℝ (ietSymplecticSpace π)) (ℓ : 𝒜 → ℝ) : Prop :=
  ∃ (hinf : IsInfinitelyRauzyInducible π ℓ) (r : ℕ → ℕ)
    (F : Fin (2 * g + 1) → Submodule ℝ (ietSymplecticSpace π)),
    r 0 = 0 ∧ StrictMono r ∧
    (∀ n, rauzyVeechPermIter n π ℓ = π ↔ ∃ k, r k = n) ∧
    Tendsto (fun k ↦
      Real.log (ietTotalLength ℓ / ietTotalLength (rauzyVeechLenIter (r k) π ℓ)))
      atTop atTop ∧
    Tendsto (fun k ↦
      Real.log (ietTotalLength ℓ / ietTotalLength (rauzyVeechLenIter (r (k + 1)) π ℓ)) /
      Real.log (ietTotalLength ℓ / ietTotalLength (rauzyVeechLenIter (r k) π ℓ)))
      atTop (𝓝 1) ∧
    F 0 = ⊤ ∧ F (Fin.last (2 * g)) = ⊥ ∧ Antitone F ∧
    (∀ k : Fin (2 * g + 1), Module.finrank ℝ (F k) = 2 * g - k.1) ∧
    (∀ (i : Fin (2 * g)) (v : ietSymplecticSpace π), v ∈ F i.castSucc → v ∉ F i.succ →
      ∀ (hret_fn : ∀ k, rauzyVeechPermIter (r k) π ℓ = π),
      Tendsto (fun k ↦
        (Real.log (ietTotalLength ℓ / ietTotalLength (rauzyVeechLenIter (r k) π ℓ)))⁻¹ *
        Real.log (hodgeNorm (ietSymplecticForm π) J₀
          (rauzyVeechReturnEnd hπ hm hinf (hret_fn k) v)))
        atTop (𝓝 (lyap i)))

/-- Any vector in the cylinder `rvCylinder π γ` has no length tie at any step `n < γ.length`. -/
lemma rvCylinder_no_tie {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ : List Bool} {y : 𝒜 → ℝ} (hy : y ∈ rvCylinder π γ)
    {n : ℕ} (hlen : n < γ.length) :
    rauzyVeechLenIter n π y (topRightLabel (rauzyVeechPermIter n π y)) ≠
      rauzyVeechLenIter n π y (botRightLabel (rauzyVeechPermIter n π y)) := by
  obtain ⟨x, hx, rfl⟩ := hy
  have hsplit : γ = γ.take n ++ γ.drop n := (List.take_append_drop n γ).symm
  have hdrop_ne : γ.drop n ≠ [] := by
    intro hnil
    have := congrArg List.length hnil
    simp only [List.length_drop, List.length_nil] at this
    omega
  obtain ⟨t, v, htv⟩ := List.exists_cons_of_ne_nil hdrop_ne
  let u := γ.take n
  have hu_len : u.length = n := by simp [u, List.length_take, Nat.min_eq_left hlen.le]
  let π' := fvPathPerm u π
  have hπ' : IsIrreduciblePermPair π' := isIrred_fvPathPerm hπ hm u
  have hπ1 : IsIrreduciblePermPair (fvStepPerm t π') :=
    isIrred_fvStepPerm hπ' hm t
  let w : 𝒜 → ℝ := (fvPathMat v (fvStepPerm t π')).map (Int.cast : ℤ → ℝ) *ᵥ x
  have hw_pos : IsPosLengthVec w := (rvIter_of_mulVec_rvPathMat hπ1 hm v hx).1
  let z : 𝒜 → ℝ := (fvPathMat (t :: v) π').map (Int.cast : ℤ → ℝ) *ᵥ x
  have hz_eq : z = (fvPathMat [t] π').map (Int.cast : ℤ → ℝ) *ᵥ w := by
    have h1 : t :: v = [t] ++ v := rfl
    have hmap : rvPathMatReal ([t] ++ v) π' =
        rvPathMatReal [t] π' * rvPathMatReal v (fvPathPerm [t] π') :=
      rvPathMatReal_append [t] v π'
    change rvPathMatReal (t :: v) π' *ᵥ x = rvPathMatReal [t] π' *ᵥ (rvPathMatReal v _ *ᵥ x)
    rw [h1, hmap, Matrix.mulVec_mulVec]; rfl
  have hz_pos : IsPosLengthVec z := (rvIter_of_mulVec_rvPathMat hπ' hm (t :: v) hx).1
  have hy_eq : (fvPathMat γ π).map (Int.cast : ℤ → ℝ) *ᵥ x =
      (fvPathMat u π).map (Int.cast : ℤ → ℝ) *ᵥ z := by
    change rvPathMatReal γ π *ᵥ x = rvPathMatReal u π *ᵥ (rvPathMatReal (t :: v) π' *ᵥ x)
    rw [hsplit, htv, rvPathMatReal_append, Matrix.mulVec_mulVec]
  dsimp only
  rw [hy_eq]
  have hiter := rvIter_of_mulVec_rvPathMat hπ hm u hz_pos
  rw [hu_len] at hiter
  rw [hiter.2.1, hiter.2.2.1]
  intro heq
  have hstep1 : rauzyVeechLenIter 1 π' z = w := by
    rw [hz_eq]
    exact (rvIter_of_mulVec_rvPathMat hπ' hm [t] hw_pos).2.2.1
  have hnotlt : ¬ (z (botRightLabel π') < z (topRightLabel π')) := by
    rw [heq]; exact lt_irrefl _
  have hzero : w (botRightLabel π') = 0 := by
    rw [← hstep1, rauzyVeechLenIter_succ, rauzyVeechPermIter_zero, rauzyVeechLenIter_zero,
      rauzyVeechStep_def]
    dsimp only
    simp only [hnotlt, ↓reduceIte]
    have ht := rvZeroLen_topRightLabel π'.swap z
    simp only [topRightLabel_swap, botRightLabel_swap] at ht
    linarith
  exact (hw_pos (botRightLabel π')).ne' hzero

private lemma isInfinitelyRauzyInducible_of_cyl {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {y : 𝒜 → ℝ}
    (h : ∀ n : ℕ, ∃ γ : List Bool, n < γ.length ∧ y ∈ rvCylinder π γ) :
    IsInfinitelyRauzyInducible π y := by
  refine ⟨?_, fun n ↦ ?_⟩
  · obtain ⟨γ, -, x, hx, rfl⟩ := h 0
    exact (rvIter_of_mulVec_rvPathMat hπ hm γ hx).1
  · obtain ⟨γ, hlen, hy⟩ := h n
    exact rvCylinder_no_tie hπ hm hy hlen

private lemma mem_rvSimplexCyl_orbitFRList {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π)
    (hunb : IsUnbordered γ₀) {y : 𝒜 → ℝ}
    (hcy : ∀ n : ℕ, ∃ ws : FirstReturnList π γ₀ n, y ∈ rvSimplexCyl π (ws.1.flatten ++ γ₀))
    (n : ℕ) :
    y ∈ rvSimplexCyl π (((rvOrbitFRList hγ₀_loop hunb n y).map Subtype.val).flatten ++ γ₀) := by
  obtain ⟨ws, hws⟩ := hcy n
  let l : List (FirstReturnWord π γ₀) :=
    ws.1.pmap (fun w hw ↦ ⟨w, hw⟩) fun w hw ↦ ws.2.2 w hw
  have hl_map : l.map Subtype.val = ws.1 := by
    simp only [l, List.map_pmap, List.pmap_eq_map, List.map_id']
  have hl_len : l.length = n := by
    rw [← List.length_map (f := Subtype.val), hl_map, ws.2.1]
  have hy_l : y ∈ rvSimplexCyl π ((l.map Subtype.val).flatten ++ γ₀) := by
    rwa [hl_map]
  have heq := rvOrbitFRList_of_mem_rvSimplexCyl hπ hm hγ₀_loop hunb l hy_l
  rw [hl_len] at heq
  rwa [heq]

private lemma mem_rvSimplexCyl_induced_iter {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π)
    (hunb : IsUnbordered γ₀) {y : 𝒜 → ℝ}
    (hcy : ∀ n : ℕ, ∃ ws : FirstReturnList π γ₀ n, y ∈ rvSimplexCyl π (ws.1.flatten ++ γ₀))
    (n : ℕ) :
    (rvInducedMap π γ₀)^[n] y ∈
      rvSimplexCyl π (rvInducedWord π γ₀ ((rvInducedMap π γ₀)^[n] y) ++ γ₀) := by
  have hy_succ := mem_rvSimplexCyl_orbitFRList hπ hm hγ₀_loop hunb hcy (n + 1)
  have hadd : rvOrbitFRList hγ₀_loop hunb (n + 1) y =
      rvOrbitFRList hγ₀_loop hunb n y ++
        [rvInducedFRWord hγ₀_loop hunb ((rvInducedMap π γ₀)^[n] y)] := by
    rw [rvOrbitFRList_add hγ₀_loop hunb n 1 y, rvOrbitFRList_one]
  let W := ((rvOrbitFRList hγ₀_loop hunb n y).map Subtype.val).flatten
  let η := rvInducedWord π γ₀ ((rvInducedMap π γ₀)^[n] y)
  have hfl : ((rvOrbitFRList hγ₀_loop hunb (n + 1) y).map Subtype.val).flatten ++ γ₀ =
      W ++ (η ++ γ₀) := by
    rw [hadd, List.map_append, List.flatten_append]
    simp [W, η, List.append_assoc]
  rw [hfl] at hy_succ
  have hperm_W : fvPathPerm W π = π :=
    rvPathPerm_flatten_map_firstReturn (rvOrbitFRList hγ₀_loop hunb n y)
  rw [rvSimplexCyl_append_eq_projAction hπ hm hperm_W] at hy_succ
  obtain ⟨z, hz, hz_eq⟩ := hy_succ
  have hη : IsFirstReturnWord π γ₀ η := isFirstReturnWord_rvInducedWord hγ₀_loop hunb _
  have hz0 : z ∈ rvSimplexCyl π γ₀ := by
    let ws1 : FirstReturnList π γ₀ 1 :=
      ⟨[η], rfl, fun w hw ↦ by rw [List.mem_singleton.mp hw]; exact hη⟩
    exact rvSimplexCyl_firstReturnList_subset hπ hm ws1 (by simpa [ws1] using hz)
  let ws : FirstReturnList π γ₀ n :=
    ⟨(rvOrbitFRList hγ₀_loop hunb n y).map Subtype.val,
      by rw [List.length_map, rvOrbitFRList_length],
      fun w hw ↦ by obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw; exact u.2⟩
  have hiter := rvInducedMap_iterate_projAction hπ hm hunb.1 n ws hz0
  change (rvInducedMap π γ₀)^[n] (rvProjAction (rvPathMatReal W π) z) = z at hiter
  rw [hz_eq] at hiter
  dsimp only [η] at hz
  rw [hiter] at hz
  rwa [hiter]

private lemma orbit_return_identities {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π)
    (hunb : IsUnbordered γ₀) {y : 𝒜 → ℝ}
    (hcy : ∀ n : ℕ, ∃ ws : FirstReturnList π γ₀ n, y ∈ rvSimplexCyl π (ws.1.flatten ++ γ₀)) :
    let W := fun n ↦ ((rvOrbitFRList hγ₀_loop hunb n y).map Subtype.val).flatten
    let R := fun n ↦ (W n).length
    IsInfinitelyRauzyInducible π y ∧
    R 0 = 0 ∧ StrictMono R ∧
    (∀ n, W (n + 1) = W n ++ rvInducedWord π γ₀ ((rvInducedMap π γ₀)^[n] y)) ∧
    (∀ n, rvOrbitWord π y (R n) = W n) ∧
    (∀ n, rauzyVeechPermIter (R n) π y = π) ∧
    (∀ n, (rvInducedMap π γ₀)^[n] y = rvProj (rauzyVeechLenIter (R n) π y) ∧
      birkhoffSum (rvInducedMap π γ₀) (rvInducedRoof π γ₀) n y =
        Real.log (ietTotalLength y / ietTotalLength (rauzyVeechLenIter (R n) π y))) := by
  intro W R
  have hW_cyl : ∀ n, y ∈ rvSimplexCyl π (W n ++ γ₀) :=
    mem_rvSimplexCyl_orbitFRList hπ hm hγ₀_loop hunb hcy
  have hW_succ : ∀ n, W (n + 1) = W n ++ rvInducedWord π γ₀ ((rvInducedMap π γ₀)^[n] y) := by
    intro n
    dsimp only [W]
    rw [rvOrbitFRList_add hγ₀_loop hunb n 1 y, rvOrbitFRList_one, List.map_append,
      List.flatten_append]
    simp
  have hR0 : R 0 = 0 := by simp [R, W]
  have hR_mono : StrictMono R := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    have hη := isFirstReturnWord_rvInducedWord hγ₀_loop hunb ((rvInducedMap π γ₀)^[n] y)
    have hpos : 0 < (rvInducedWord π γ₀ ((rvInducedMap π γ₀)^[n] y)).length := by
      have hlen_le := hη.1.length_le
      have hγ₀_pos : 0 < γ₀.length := List.length_pos_of_ne_nil hunb.1
      omega
    dsimp only [R]
    rw [hW_succ n, List.length_append]
    omega
  have hinf : IsInfinitelyRauzyInducible π y := by
    refine isInfinitelyRauzyInducible_of_cyl hπ hm fun n ↦ ?_
    refine ⟨W (n + 1) ++ γ₀, ?_, (hW_cyl (n + 1)).2⟩
    have hn_le : n + 1 ≤ R (n + 1) := hR_mono.id_le (n + 1)
    simp only [List.length_append]
    dsimp only [R] at hn_le
    omega
  have horb : ∀ n, rvOrbitWord π y (R n) = W n := by
    intro n
    obtain ⟨x, hx, hyeq⟩ := (hW_cyl n).2
    dsimp only at hyeq
    have hiter := rvIter_of_mulVec_rvPathMat hπ hm (W n ++ γ₀) hx
    dsimp only at hiter
    rw [hyeq] at hiter
    have htake := rvOrbitWord_take π y (k := R n) (n := (W n ++ γ₀).length)
      (by simp [R])
    rw [hiter.2.2.2.2] at htake
    rw [← htake, List.take_left' rfl]
  have hret : ∀ n, rauzyVeechPermIter (R n) π y = π := by
    intro n
    rw [← (rvOrbitWord_perm_mat hinf (R n)).1, horb n]
    exact rvPathPerm_flatten_map_firstReturn (rvOrbitFRList hγ₀_loop hunb n y)
  have hbirk : ∀ n, (rvInducedMap π γ₀)^[n] y = rvProj (rauzyVeechLenIter (R n) π y) ∧
      birkhoffSum (rvInducedMap π γ₀) (rvInducedRoof π γ₀) n y =
        Real.log (ietTotalLength y / ietTotalLength (rauzyVeechLenIter (R n) π y)) := by
    intro n
    induction n with
    | zero =>
      rw [hR0, rauzyVeechLenIter_zero, Function.iterate_zero_apply, birkhoffSum_zero]
      have hy0 : y ∈ rvSimplex 𝒜 := (hW_cyl 0).1
      have htot : 0 < ietTotalLength y := ietTotalLength_pos_of_pos hy0.1
      exact ⟨(rvProj_eq_self hy0).symm, by rw [div_self htot.ne', Real.log_one]; rfl⟩
    | succ n ih =>
      let z := rauzyVeechLenIter (R n) π y
      let yn := (rvInducedMap π γ₀)^[n] y
      let η := rvInducedWord π γ₀ yn
      have hz_pos : IsPosLengthVec z := hinf.isPosLengthVec hπ hm (R n)
      have hz_tot : 0 < ietTotalLength z := ietTotalLength_pos_of_pos hz_pos
      have hy_tot : 0 < ietTotalLength y := hinf.1.ietTotalLength_pos
      let c := (ietTotalLength z)⁻¹
      have hc : 0 < c := inv_pos.mpr hz_tot
      have hyn_eq : yn = c • z := by dsimp only [yn, c]; rw [ih.1, rvProj_def]
      have hyn_mem : yn ∈ rvSimplexCyl π (η ++ γ₀) :=
        mem_rvSimplexCyl_induced_iter hπ hm hγ₀_loop hunb hcy n
      have hη_fr : IsFirstReturnWord π γ₀ η := isFirstReturnWord_rvInducedWord hγ₀_loop hunb yn
      obtain ⟨hF_eq, hroof_eq⟩ := rvInducedMap_eq_proj_lenIter hπ hm hunb.1 hη_fr hyn_mem
      have hR_succ : R (n + 1) = R n + η.length := by
        dsimp only [R]; rw [hW_succ n, List.length_append]
      have hlen_shift : rauzyVeechLenIter η.length π z = rauzyVeechLenIter (R (n + 1)) π y := by
        dsimp only [z]
        simp only [hR_succ, rauzyVeechLenIter_def, rauzyVeechIter_add, hret n]
      have hlen_yn : rauzyVeechLenIter η.length π yn = c • rauzyVeechLenIter (R (n + 1)) π y := by
        rw [hyn_eq, rauzyVeechLenIter_smul hc, hlen_shift]
      let z' := rauzyVeechLenIter (R (n + 1)) π y
      have hz'_pos : IsPosLengthVec z' := hinf.isPosLengthVec hπ hm (R (n + 1))
      have hz'_tot : 0 < ietTotalLength z' := ietTotalLength_pos_of_pos hz'_pos
      refine ⟨?_, ?_⟩
      · rw [Function.iterate_succ_apply', hF_eq, hlen_yn, rvProj_smul hc]
      · rw [birkhoffSum_succ_apply, ih.2, hroof_eq, hlen_yn, hyn_eq,
          ietTotalLength_smul, ietTotalLength_smul, mul_div_mul_left _ _ hc.ne',
          ← Real.log_mul (div_pos hy_tot hz_tot).ne' (div_pos hz_tot hz'_tot).ne',
          div_mul_div_cancel₀ hz_tot.ne']
  exact ⟨hinf, hR0, hR_mono, hW_succ, horb, hret, hbirk⟩

private lemma tendsto_div_shift_nat {f : ℕ → ℝ} {L : ℝ}
    (hf : Tendsto (fun n : ℕ ↦ f n / (n : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ f (n + 1) / (n : ℝ)) atTop (𝓝 L) := by
  have hratio : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 + (n : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [add_zero] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hne]
  have hprod := hratio.mul (hf.comp (tendsto_add_atTop_nat 1))
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hne1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  dsimp only [Function.comp_apply]
  field_simp [hne1]

private lemma hasDiscreteSimpleFlag_of_point {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {g : ℕ} (hg : 1 ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π)
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀)
    {y : 𝒜 → ℝ}
    (hcy : ∀ n : ℕ, ∃ ws : FirstReturnList π γ₀ n, y ∈ rvSimplexCyl π (ws.1.flatten ++ γ₀))
    (hsv : ∀ i : Fin (2 * g),
      Tendsto (fun n : ℕ ↦
        Real.log ((euclidOp g (rvInducedMatSp hπ hm e hγ₀_loop hunb n y)).singularValues i) /
          (n : ℝ))
        atTop (𝓝 (rvLyap hπ hm e he hγ₀_loop hunb i)))
    (hroof : Tendsto (fun n : ℕ ↦
      birkhoffSum (rvInducedMap π γ₀) (rvInducedRoof π γ₀) n y / (n : ℝ))
      atTop (𝓝 (∫ x, rvInducedRoof π γ₀ x ∂(rvInvMeasure π γ₀))))
    (hmat : Tendsto (fun n : ℕ ↦
      Real.log ‖(euclidOp g (rvInducedMatSp hπ hm e hγ₀_loop hunb 1
        ((rvInducedMap π γ₀)^[n] y))).toContinuousLinearMap‖ / (n : ℝ))
      atTop (𝓝 0))
    (hcol : Tendsto (fun n : ℕ ↦
      Real.log (fvMaxCS π (rvInducedWord π γ₀ ((rvInducedMap π γ₀)^[n] y)) : ℝ) / (n : ℝ))
      atTop (𝓝 0)) :
    let τ := ∫ x, rvInducedRoof π γ₀ x ∂(rvInvMeasure π γ₀)
    HasDiscreteSimpleFlag hπ hm (fun i ↦ rvLyap hπ hm e he hγ₀_loop hunb i / τ)
      (sympHodgeStar e) y := by
  classical
  intro τ
  have hτ_pos : 0 < τ := integral_rvInducedRoof_rvInvMeasure_pos hπ hm hγ₀_loop hγ₀_pos hunb
  let W : ℕ → List Bool := fun n ↦ ((rvOrbitFRList hγ₀_loop hunb n y).map Subtype.val).flatten
  let R : ℕ → ℕ := fun n ↦ (W n).length
  obtain ⟨hinf, hR0, hR_mono, hW_succ, horb, hret_R, hbirk⟩ :=
    orbit_return_identities hπ hm hγ₀_loop hunb hcy
  let A : ℕ → Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ :=
    fun n ↦ rvInducedMatSp hπ hm e hγ₀_loop hunb n y
  have hA_symp : ∀ n, IsSympMat g (A n) :=
    fun n ↦ isSympMat_rvInducedMatSp hπ hm e he hγ₀_loop hunb n y
  have hstep : Tendsto (fun n : ℕ ↦
      Real.log ‖(euclidOp g (A (n + 1) * sympMatInv (A n))).toContinuousLinearMap‖ / (n : ℝ))
      atTop (𝓝 0) := by
    refine hmat.congr fun n ↦ ?_
    have hmul : A (n + 1) * sympMatInv (A n) =
        rvInducedMatSp hπ hm e hγ₀_loop hunb 1 ((rvInducedMap π γ₀)^[n] y) := by
      dsimp only [A]
      rw [rvInducedMatSp_add hπ hm e hγ₀_loop hunb n 1 y, Matrix.mul_assoc,
        mul_sympMatInv (hA_symp n), Matrix.mul_one]
    rw [hmul]
  have hθ_anti : StrictAnti (rvLyap hπ hm e he hγ₀_loop hunb) :=
    strictAnti_rvLyap hπ hm e he hγ₀_loop hγ₀_pos hunb
  obtain ⟨FE, hFE0, hFElast, hFE_anti, hFE_dim, hFE_lim⟩ :=
    exists_forward_oseledets_filtration hg A hA_symp (rvLyap hπ hm e he hγ₀_loop hunb)
      hθ_anti hsv hstep
  let eE := sympEuclidEquiv e
  let F : Fin (2 * g + 1) → Submodule ℝ (ietSymplecticSpace π) :=
    fun k ↦ (FE k).comap eE.toLinearMap
  have hP_inf : {m : ℕ | rauzyVeechPermIter m π y = π}.Infinite :=
    Set.infinite_of_injective_forall_mem hR_mono.injective hret_R
  let r : ℕ → ℕ := Nat.nth (fun m ↦ rauzyVeechPermIter m π y = π)
  have hr_mono : StrictMono r := Nat.nth_strictMono hP_inf
  have hr0 : r 0 = 0 := by
    have h0 := Nat.nth_count (p := fun m ↦ rauzyVeechPermIter m π y = π)
      (rauzyVeechPermIter_zero π y)
    simpa [r] using h0
  have hr_iff : ∀ m, rauzyVeechPermIter m π y = π ↔ ∃ k, r k = m := fun m ↦
    ⟨fun hret ↦ ⟨Nat.count (fun j ↦ rauzyVeechPermIter j π y = π) m, Nat.nth_count hret⟩,
     fun ⟨k, hk⟩ ↦ hk ▸ Nat.nth_mem_of_infinite hP_inf k⟩
  have hbr_ex : ∀ k, ∃ n : ℕ, r k < R n := fun k ↦
    ⟨r k + 1, lt_of_lt_of_le (Nat.lt_succ_self (r k)) (hR_mono.id_le (r k + 1))⟩
  let nb : ℕ → ℕ := fun k ↦ Nat.find (hbr_ex k) - 1
  have hnb_spec : ∀ k, R (nb k) ≤ r k ∧ r k < R (nb k + 1) := by
    intro k
    let m := Nat.find (hbr_ex k)
    have hm_gt : r k < R m := Nat.find_spec (hbr_ex k)
    have hm_pos : 0 < m := by
      by_contra h0
      have : m = 0 := by omega
      rw [this] at hm_gt
      have hR0' : R 0 = 0 := hR0
      omega
    have hprev : ¬ (r k < R (m - 1)) := Nat.find_min (hbr_ex k) (by omega)
    refine ⟨not_lt.mp hprev, ?_⟩
    rwa [show nb k + 1 = m by dsimp only [nb]; omega]
  have hnb_atTop : Tendsto nb atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    refine ⟨R (N + 1), fun k hk ↦ ?_⟩
    have h1 : R (N + 1) ≤ r k := hk.trans (hr_mono.id_le k)
    have h2 : R (N + 1) < R (nb k + 1) := lt_of_le_of_lt h1 (hnb_spec k).2
    have hlt : N + 1 < nb k + 1 := hR_mono.lt_iff_lt.mp h2
    omega
  let t : ℕ → ℝ := fun m ↦
    Real.log (ietTotalLength y / ietTotalLength (rauzyVeechLenIter m π y))
  have ht_mono : StrictMono t := log_ietTotalLength_ratio_strictMono hπ hm hinf
  have ht_R : Tendsto (fun n : ℕ ↦ t (R n) / (n : ℝ)) atTop (𝓝 τ) :=
    hroof.congr fun n ↦ by dsimp only [t]; rw [(hbirk n).2]
  have ht_R_succ : Tendsto (fun n : ℕ ↦ t (R (n + 1)) / (n : ℝ)) atTop (𝓝 τ) :=
    tendsto_div_shift_nat ht_R
  have ht_rk_div : Tendsto (fun k : ℕ ↦ t (r k) / (nb k : ℝ)) atTop (𝓝 τ) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (ht_R.comp hnb_atTop)
      (ht_R_succ.comp hnb_atTop) ?_ ?_
    · filter_upwards with k
      exact div_le_div_of_nonneg_right (ht_mono.monotone (hnb_spec k).1) (Nat.cast_nonneg _)
    · filter_upwards with k
      exact div_le_div_of_nonneg_right (ht_mono.monotone (hnb_spec k).2.le) (Nat.cast_nonneg _)
  have ht_rk_atTop : Tendsto (fun k : ℕ ↦ t (r k)) atTop atTop := by
    have hcast : Tendsto (fun k : ℕ ↦ (nb k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hnb_atTop
    have hmul : Tendsto (fun k : ℕ ↦ (t (r k) / (nb k : ℝ)) * (nb k : ℝ)) atTop atTop :=
      Tendsto.pos_mul_atTop hτ_pos ht_rk_div hcast
    refine hmul.congr' ?_
    filter_upwards [hnb_atTop.eventually_ge_atTop 1] with k hk
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))
  have ht_ratio : Tendsto (fun k : ℕ ↦ t (r (k + 1)) / t (r k)) atTop (𝓝 1) := by
    have hR_ratio : Tendsto (fun n : ℕ ↦ t (R (n + 1)) / t (R n)) atTop (𝓝 1) := by
      have hdiv := ht_R_succ.div ht_R hτ_pos.ne'
      rw [div_self hτ_pos.ne'] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact div_div_div_cancel_right₀ hn_ne _ _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hR_ratio.comp hnb_atTop) ?_ ?_
    · filter_upwards [ht_rk_atTop.eventually_gt_atTop 0] with k hpos
      exact (one_le_div hpos).mpr (ht_mono.monotone (hr_mono (Nat.lt_succ_self k)).le)
    · filter_upwards [hnb_atTop.eventually_ge_atTop 1, ht_rk_atTop.eventually_gt_atTop 0]
        with k hnb1 hpos
      have htR_pos : 0 < t (R (nb k)) := by
        have h0 : t 0 = 0 := by
          dsimp only [t]; rw [rauzyVeechLenIter_zero, div_self hinf.1.ietTotalLength_pos.ne',
            Real.log_one]
        rw [← h0]
        exact ht_mono (lt_of_lt_of_le (show 0 < nb k by omega) (hR_mono.id_le (nb k)))
      have hr_succ_le : r (k + 1) ≤ R (nb k + 1) := by
        obtain ⟨j, hj⟩ := (hr_iff (R (nb k + 1))).mp (hret_R (nb k + 1))
        have hkj : k < j := hr_mono.lt_iff_lt.mp (by rw [hj]; exact (hnb_spec k).2)
        rw [← hj]
        exact hr_mono.monotone (by omega)
      calc t (r (k + 1)) / t (r k)
          ≤ t (R (nb k + 1)) / t (r k) :=
            div_le_div_of_nonneg_right (ht_mono.monotone hr_succ_le) hpos.le
        _ ≤ t (R (nb k + 1)) / t (R (nb k)) :=
            div_le_div_of_nonneg_left (le_trans hpos.le (ht_mono.monotone (hnb_spec k).2.le))
              htR_pos (ht_mono.monotone (hnb_spec k).1)
  refine ⟨hinf, r, F, hr0, hr_mono, hr_iff, ht_rk_atTop, ht_ratio, ?_, ?_, ?_, ?_, ?_⟩
  · simp [F, hFE0]
  · ext v
    simp only [F, hFElast, Submodule.mem_comap, Submodule.mem_bot, LinearEquiv.coe_coe,
      map_eq_zero_iff _ eE.injective]
  · intro k₁ k₂ hle v hv
    exact hFE_anti hle hv
  · intro k
    have heq : (F k).map eE.toLinearMap = FE k := by
      ext w
      constructor
      · rintro ⟨u, hu, rfl⟩; exact hu
      · intro hw; exact ⟨eE.symm w, by simp [F, hw], eE.apply_symm_apply w⟩
    have hfr := LinearEquiv.finrank_map_eq eE (F k)
    change Module.finrank ℝ ((F k).map eE.toLinearMap) = Module.finrank ℝ (F k) at hfr
    rw [heq, hFE_dim k] at hfr
    exact hfr.symm
  · intro i v hvin hvout hret_fn
    obtain ⟨C, hC1, hCbd⟩ := exists_norm_euclidOp_rvLoopMatSp_le hπ hm e
    have hv_ne : eE v ≠ 0 := fun h0 ↦
      hvout (show eE v ∈ FE i.succ by rw [h0]; exact Submodule.zero_mem _)
    have hlog_An : Tendsto (fun n : ℕ ↦ Real.log ‖euclidOp g (A n) (eE v)‖ / (n : ℝ))
        atTop (𝓝 (rvLyap hπ hm e he hγ₀_loop hunb i)) :=
      hFE_lim i (eE v) hvin hvout
    have hlog_err : Tendsto (fun n : ℕ ↦
        Real.log (C * (fvMaxCS π (rvInducedWord π γ₀ ((rvInducedMap π γ₀)^[n] y)) : ℝ)) /
          (n : ℝ)) atTop (𝓝 0) := by
      have hC0 : Tendsto (fun n : ℕ ↦ Real.log C / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hsum := hC0.add hcol
      rw [zero_add] at hsum
      refine hsum.congr fun n ↦ ?_
      have hpos_m : (0 : ℝ) <
          (fvMaxCS π (rvInducedWord π γ₀ ((rvInducedMap π γ₀)^[n] y)) : ℝ) :=
        Nat.cast_pos.mpr (rvMaxColSum_pos hπ hm _)
      rw [Real.log_mul (by linarith) hpos_m.ne', add_div]
    have hlog_rk : Tendsto (fun k : ℕ ↦
        Real.log (hodgeNorm (ietSymplecticForm π) (sympHodgeStar e)
          (rauzyVeechReturnEnd hπ hm hinf (hret_fn k) v)) / (nb k : ℝ))
        atTop (𝓝 (rvLyap hπ hm e he hγ₀_loop hunb i)) := by
      have hlo := (hlog_An.sub hlog_err).comp hnb_atTop
      have hhi := (hlog_An.add hlog_err).comp hnb_atTop
      rw [sub_zero] at hlo
      rw [add_zero] at hhi
      have hbounds : ∀ k : ℕ,
          (Real.log ‖euclidOp g (A (nb k)) (eE v)‖ -
            Real.log (C * (fvMaxCS π (rvInducedWord π γ₀
              ((rvInducedMap π γ₀)^[nb k] y)) : ℝ))) ≤
            Real.log (hodgeNorm (ietSymplecticForm π) (sympHodgeStar e)
              (rauzyVeechReturnEnd hπ hm hinf (hret_fn k) v)) ∧
          Real.log (hodgeNorm (ietSymplecticForm π) (sympHodgeStar e)
              (rauzyVeechReturnEnd hπ hm hinf (hret_fn k) v)) ≤
            (Real.log ‖euclidOp g (A (nb k)) (eE v)‖ +
              Real.log (C * (fvMaxCS π (rvInducedWord π γ₀
                ((rvInducedMap π γ₀)^[nb k] y)) : ℝ))) := by
        intro k
        have hk_le : R (nb k) ≤ r k := (hnb_spec k).1
        have hk_lt : r k < R (nb k + 1) := (hnb_spec k).2
        let η := rvInducedWord π γ₀ ((rvInducedMap π γ₀)^[nb k] y)
        let u := η.take (r k - R (nb k))
        have hu_pre : u <+: η := List.take_prefix _ _
        have horb_eq : rvOrbitWord π y (r k) = W (nb k) ++ u := by
          have h1 := rvOrbitWord_take π y hk_lt.le
          rw [horb (nb k + 1), hW_succ (nb k)] at h1
          rw [← h1, List.take_append]
          have hlen_W : (W (nb k)).length = R (nb k) := rfl
          rw [List.take_of_length_le (by omega), hlen_W]
        have hW_perm : fvPathPerm (W (nb k)) π = π :=
          rvPathPerm_flatten_map_firstReturn (rvOrbitFRList hγ₀_loop hunb (nb k) y)
        have hu_perm : fvPathPerm u π = π := by
          have h1 := (rvOrbitWord_perm_mat hinf (r k)).1.trans (hret_fn k)
          rw [horb_eq, fvPathPerm_append, hW_perm] at h1
          exact h1
        have hM_eq : rauzyVeechReturnEnd hπ hm hinf (hret_fn k) =
            (rvLoopEnd hπ hm hu_perm).comp (rvLoopEnd hπ hm hW_perm) := by
          rw [← rvLoopEnd_eq_rauzyVeechReturnEnd hπ hm hinf (hret_fn k),
            ← rvLoopEnd_append hπ hm hW_perm hu_perm]
          exact rvLoopEnd_congr hπ hm _ _ horb_eq
        let U := rvLoopMatSp hπ hm e hu_perm
        let wk := euclidOp g (A (nb k)) (eE v)
        have hnorm_eq : hodgeNorm (ietSymplecticForm π) (sympHodgeStar e)
            (rauzyVeechReturnEnd hπ hm hinf (hret_fn k) v) = ‖euclidOp g U wk‖ := by
          rw [hodgeNorm_sympHodgeStar_eq_norm e he, hM_eq, LinearMap.comp_apply,
            sympEuclidEquiv_rvLoopEnd hπ hm e hu_perm,
            sympEuclidEquiv_rvLoopEnd hπ hm e hW_perm]
          rfl
        have hU_symp : IsSympMat g U := isSympMat_rvLoopMatSp hπ hm e he hu_perm
        have hB : ‖(euclidOp g U).toContinuousLinearMap‖ ≤ C * (fvMaxCS π η : ℝ) :=
          (hCbd hu_perm).trans (mul_le_mul_of_nonneg_left
            (Nat.cast_le.mpr (rvMaxColSum_le_of_prefix hπ hm hu_pre)) (by linarith))
        have hBinv : ‖(euclidOp g (sympMatInv U)).toContinuousLinearMap‖ ≤
            C * (fvMaxCS π η : ℝ) := by
          rwa [norm_euclidOp_sympMatInv hU_symp]
        have hwk_pos : 0 < ‖wk‖ := by
          refine norm_pos_iff.mpr fun h0 ↦ hv_ne ?_
          have h1 := congrArg (euclidOp g (sympMatInv (A (nb k)))) h0
          rw [map_zero, ← LinearMap.comp_apply, ← euclidOp_mul, sympMatInv_mul (hA_symp (nb k)),
            euclidOp_one, LinearMap.id_apply] at h1
          exact h1
        have hUwk_pos : 0 < ‖euclidOp g U wk‖ := by
          refine norm_pos_iff.mpr fun h0 ↦ hwk_pos.ne' (norm_eq_zero.mpr ?_)
          have h1 := congrArg (euclidOp g (sympMatInv U)) h0
          rw [map_zero, ← LinearMap.comp_apply, ← euclidOp_mul, sympMatInv_mul hU_symp,
            euclidOp_one, LinearMap.id_apply] at h1
          exact h1
        have hK_pos : 0 < C * (fvMaxCS π η : ℝ) :=
          mul_pos (by linarith) (Nat.cast_pos.mpr (rvMaxColSum_pos hπ hm η))
        have hle_up : ‖euclidOp g U wk‖ ≤ (C * (fvMaxCS π η : ℝ)) * ‖wk‖ :=
          (le_opNorm (euclidOp g U).toContinuousLinearMap wk).trans
            (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
        have hle_lo : ‖wk‖ ≤ (C * (fvMaxCS π η : ℝ)) * ‖euclidOp g U wk‖ := by
          have hid : wk = euclidOp g (sympMatInv U) (euclidOp g U wk) := by
            rw [← LinearMap.comp_apply, ← euclidOp_mul, sympMatInv_mul hU_symp,
              euclidOp_one, LinearMap.id_apply]
          conv_lhs => rw [hid]
          exact (le_opNorm (euclidOp g (sympMatInv U)).toContinuousLinearMap _).trans
            (mul_le_mul_of_nonneg_right hBinv (norm_nonneg _))
        have hlog_up : Real.log ‖euclidOp g U wk‖ ≤
            Real.log ‖wk‖ + Real.log (C * (fvMaxCS π η : ℝ)) := by
          have := Real.log_le_log hUwk_pos hle_up
          rw [Real.log_mul hK_pos.ne' hwk_pos.ne'] at this
          linarith
        have hlog_lo : Real.log ‖wk‖ - Real.log (C * (fvMaxCS π η : ℝ)) ≤
            Real.log ‖euclidOp g U wk‖ := by
          have := Real.log_le_log hwk_pos hle_lo
          rw [Real.log_mul hK_pos.ne' hUwk_pos.ne'] at this
          linarith
        rw [hnorm_eq]
        exact ⟨hlog_lo, hlog_up⟩
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
      · filter_upwards with k
        dsimp only [Function.comp_apply]
        rw [← sub_div]
        exact div_le_div_of_nonneg_right (hbounds k).1 (Nat.cast_nonneg _)
      · filter_upwards with k
        dsimp only [Function.comp_apply]
        rw [← add_div]
        exact div_le_div_of_nonneg_right (hbounds k).2 (Nat.cast_nonneg _)
    have hcomb := (ht_rk_div.inv₀ hτ_pos.ne').mul hlog_rk
    rw [inv_mul_eq_div] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [hnb_atTop.eventually_ge_atTop 1, ht_rk_atTop.eventually_gt_atTop 0]
      with k hnb1 htpos
    have hnb_ne : (nb k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [t] at htpos ⊢
    field_simp [hnb_ne, htpos.ne']

/-- **Almost-Everywhere Induced Forward Oseledets Filtration**: for `rvInvMeasure π γ₀`-a.e.
`y ∈ rvSimplexCyl π γ₀`, `y` admits a complete simple symplectic forward Oseledets flag along all
Rauzy–Veech return times to `π`, with spectrum `lyap i = rvLyap i / ∫ rvInducedRoof dν₀`. -/
theorem ae_hasDiscreteSimpleFlag_rvInvMeasure {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {g : ℕ} (hg : 1 ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π)
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀) :
    ∀ᵐ y ∂(rvInvMeasure π γ₀),
      HasDiscreteSimpleFlag hπ hm
        (fun i ↦ rvLyap hπ hm e he hγ₀_loop hunb i /
          ∫ x, rvInducedRoof π γ₀ x ∂(rvInvMeasure π γ₀))
        (sympHodgeStar e) y := by
  have hcy_ref : ∀ᵐ y ∂(rvRefMeasure π γ₀),
      ∀ n : ℕ, ∃ ws : FirstReturnList π γ₀ n, y ∈ rvSimplexCyl π (ws.1.flatten ++ γ₀) := by
    rw [ae_all_iff]
    intro n
    have hnull : rvRefMeasure π γ₀
        (rvSimplexCyl π γ₀ \
          ⋃ ws : FirstReturnList π γ₀ n, rvSimplexCyl π (ws.1.flatten ++ γ₀)) = 0 := by
      rw [rvRefMeasure_def, smul_apply,
        Measure.restrict_apply' (measurableSet_rvSimplexCyl hπ hm γ₀)]
      have hsub : (rvSimplexCyl π γ₀ \
          ⋃ ws : FirstReturnList π γ₀ n, rvSimplexCyl π (ws.1.flatten ++ γ₀)) ∩
          rvSimplexCyl π γ₀ =
        rvSimplexCyl π γ₀ \
          ⋃ ws : FirstReturnList π γ₀ n, rvSimplexCyl π (ws.1.flatten ++ γ₀) :=
        Set.inter_eq_left.mpr Set.sdiff_subset
      rw [hsub, rvSimplexMeasure_firstReturnList_sdiff hπ hm hunb n, smul_zero]
    have hmem := ae_mem_rvSimplexCyl_rvRefMeasure hπ hm γ₀
    have hnot : ∀ᵐ y ∂(rvRefMeasure π γ₀),
        y ∉ rvSimplexCyl π γ₀ \
          ⋃ ws : FirstReturnList π γ₀ n, rvSimplexCyl π (ws.1.flatten ++ γ₀) := by
      rw [ae_iff]
      have hset : {a : 𝒜 → ℝ |
          ¬ a ∉ rvSimplexCyl π γ₀ \
            ⋃ ws : FirstReturnList π γ₀ n, rvSimplexCyl π (ws.1.flatten ++ γ₀)} =
          rvSimplexCyl π γ₀ \
            ⋃ ws : FirstReturnList π γ₀ n, rvSimplexCyl π (ws.1.flatten ++ γ₀) := by
        ext x; simp
      rw [hset]
      exact hnull
    filter_upwards [hmem, hnot] with y hy hny
    by_contra hnone
    exact hny ⟨hy, fun hU ↦ hnone (Set.mem_iUnion.mp hU)⟩
  have hinv_ac : rvInvMeasure π γ₀ ≪ rvRefMeasure π γ₀ :=
    (Measure.absolutelyContinuous_of_le
      (rvInvMeasure_le_smul_rvRefMeasure hπ hm hγ₀_pos hunb)).trans
      (Measure.AbsolutelyContinuous.rfl.smul_left _)
  have hcy_inv : ∀ᵐ y ∂(rvInvMeasure π γ₀),
      ∀ n : ℕ, ∃ ws : FirstReturnList π γ₀ n, y ∈ rvSimplexCyl π (ws.1.flatten ++ γ₀) :=
    hinv_ac.ae_le hcy_ref
  filter_upwards [hcy_inv,
    ae_tendsto_log_singularValues_rvInducedMatSp hπ hm e he hγ₀_loop hγ₀_pos hunb,
    ae_birkhoff_controls_rvInvMeasure hπ hm hg e he hγ₀_loop hγ₀_pos hunb]
    with y hcy hsv ⟨hroof, hmat, hcol⟩
  exact hasDiscreteSimpleFlag_of_point hπ hm hg e he hγ₀_loop hγ₀_pos hunb hcy hsv hroof hmat hcol

end InducedFiltration

end Dynamics
