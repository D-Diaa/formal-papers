module

public import PaperLib.Analysis.NonlinearKineticDecoupling.PbdBroadNar

import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Bases
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Narrow-Slab Paraboloid Decoupling via Householder Rotation and Cylindrical Lifting

This module establishes the narrow-slab decoupling estimates used in the Bourgain–Guth
broad–narrow induction:

1. **Householder reflections and orthogonal invariance** (`householderLI`,
   `exists_linearIsometryEquiv_map_eq_last`, `liftOrthoLI`,
   `hasLpDecoupling_of_linearIsometryEquiv`):
   maps any unit normal `n ∈ ℝ^{d' + 1}` to `e_{d'}` while preserving the paraboloid height
   `ξ_{last} - |ξ'|²` and all `L^p` norms exactly.
2. **Cylindrical lifting** (`splitPenultME`, `dropPenult`, `hasLpDecoupling_cylindricalLift`):
   lifts global `(ℓ², L^p)` decoupling for closed frequency sets in `ℝ^{d' + 1}` to cylindrical
   sets in `ℝ^{d' + 2}` via Fubini, 1D Fourier inversion, separability, and Minkowski's inequality.
3. **`d = 1` narrow-slab decoupling** (`narrowSlabCard_one`, `narrowSlabDecoupling_one`):
   at most `9` intervals meet any `2 K₀⁻¹`-slab, giving weighted decoupling constant `3`.
4. **`d = d' + 1` narrow-slab decoupling** (`narrowSlabConst`, `narrowSlabDecoupling_succ`):
   reduces weighted decoupling on any `(1 + √(d' + 1)) K₀⁻¹`-slab of `ℙ^{d' + 1}` at scale
   `R ≥ K₀²` to `d'`-dimensional decoupling at scale `K₀` with a dimension-and-decay constant.

## Main declarations

* `MeasureTheory.householderLI`, `MeasureTheory.exists_linearIsometryEquiv_map_eq_last`,
  `MeasureTheory.liftOrthoLI`, `MeasureTheory.hasLpDecoupling_of_linearIsometryEquiv`.
* `MeasureTheory.splitPenultME`, `MeasureTheory.dropPenult`,
  `MeasureTheory.hasLpDecoupling_cylindricalLift`.
* `MeasureTheory.narrowSlabCard_one`, `MeasureTheory.narrowSlabDecoupling_one`.
* `MeasureTheory.narrowSlabConst`, `MeasureTheory.narrowSlabDecoupling_succ`.
-/

open scoped BigOperators ENNReal NNReal FourierTransform InnerProductSpace
open MeasureTheory Set Filter

namespace MeasureTheory

@[expose] public section

/-! ### Householder reflections, lifted isometries, and orthogonal decoupling invariance -/

section OrthogonalInvariance

/-- Householder reflection `x ↦ x - 2 ⟪u, x⟫ u` across the hyperplane orthogonal to a unit
vector `u`. -/
noncomputable def householderLI {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  let hu_self : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  let f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun x ↦ x - (2 * ⟪u, x⟫_ℝ) • u
      map_add' := fun x y ↦ by rw [inner_add_right, mul_add, add_smul]; abel
      map_smul' := fun r x ↦ by
        rw [real_inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]; congr 2; ring }
  have hinv : f.comp f = LinearMap.id := by
    ext x
    simp only [LinearMap.comp_apply, f, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
      inner_sub_right, real_inner_smul_right, hu_self, mul_one]
    have h1 : (2 * (⟪u, x⟫_ℝ - 2 * ⟪u, x⟫_ℝ)) • u = -((2 * ⟪u, x⟫_ℝ) • u) := by
      rw [← neg_smul]; congr 1; ring
    rw [h1, sub_neg_eq_add, sub_add_cancel]
  { toLinearEquiv := LinearEquiv.ofLinearMap f f hinv hinv
    norm_map' := fun x ↦ by
      change ‖x - (2 * ⟪u, x⟫_ℝ) • u‖ = ‖x‖
      have hsq : ‖x - (2 * ⟪u, x⟫_ℝ) • u‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
          real_inner_smul_right, hu_self, real_inner_comm x u]
        ring
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq }

/-- Pointwise evaluation formula for the Householder reflection `householderLI u hu`. -/
@[simp] lemma householderLI_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    householderLI u hu x = x - (2 * ⟪u, x⟫_ℝ) • u := rfl

/-- Any unit vector `n ∈ ℝ^{d' + 1}` can be mapped to the last standard basis vector `e_{d'}` by
a linear isometry equivalence. -/
theorem exists_linearIsometryEquiv_map_eq_last {d' : ℕ}
    (n : EuclideanSpace ℝ (Fin (d' + 1))) (hn : ‖n‖ = 1) :
    ∃ Q : EuclideanSpace ℝ (Fin (d' + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d' + 1)),
      Q n = EuclideanSpace.single (Fin.last d') (1 : ℝ) := by
  let eL : EuclideanSpace ℝ (Fin (d' + 1)) := EuclideanSpace.single (Fin.last d') (1 : ℝ)
  have heL_norm : ‖eL‖ = 1 := by simp [eL, PiLp.norm_single]
  by_cases hne : n = eL
  · exact ⟨LinearIsometryEquiv.refl ℝ _, by simp [hne, eL]⟩
  · let w : EuclideanSpace ℝ (Fin (d' + 1)) := n - eL
    have hw_ne : w ≠ 0 := sub_ne_zero.2 hne
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw_ne
    let u : EuclideanSpace ℝ (Fin (d' + 1)) := ‖w‖⁻¹ • w
    have hu_norm : ‖u‖ = 1 := by
      simp only [u, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hw_pos]
      exact inv_mul_cancel₀ hw_pos.ne'
    refine ⟨householderLI u hu_norm, ?_⟩
    rw [householderLI_apply]
    have hw_sq : ‖w‖ ^ 2 = 2 * ⟪w, n⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [w, inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq, hn, heL_norm,
        one_pow, real_inner_comm n eL]
      ring
    have hcoeff : (2 * ⟪u, n⟫_ℝ) • u = w := by
      simp only [u, real_inner_smul_left, smul_smul]
      have h1 : 2 * (‖w‖⁻¹ * ⟪w, n⟫_ℝ) * ‖w‖⁻¹ = 1 := by
        have h2 : 2 * ⟪w, n⟫_ℝ = ‖w‖ ^ 2 := hw_sq.symm
        field_simp [hw_pos.ne']
        linarith
      rw [h1, one_smul]
    rw [hcoeff]
    simp only [w, sub_sub_cancel]; rfl

/-- Projection of `ℝ^{d + 1}` onto its first `d` coordinates. -/
noncomputable def projFirst {d : ℕ} (ξ : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ ξ (Fin.castSucc i))

/-- Coordinate evaluation of the first-`d`-coordinates projection `projFirst`. -/
@[simp] lemma projFirst_apply {d : ℕ} (ξ : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin d) :
    projFirst ξ i = ξ (Fin.castSucc i) := rfl

/-- The first-`d`-coordinates projection `projFirst` is `1`-Lipschitz. -/
lemma norm_projFirst_le {d : ℕ} (ξ : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖projFirst ξ‖ ≤ ‖ξ‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp only [projFirst_apply]
  linarith [sq_nonneg ‖ξ (Fin.last d)‖]

/-- Lift a linear isometry equivalence `Q` on `ℝ^d` to `ℝ^{d + 1}` fixing the last coordinate. -/
noncomputable def liftOrthoLI {d : ℕ}
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  { toLinearEquiv := LinearEquiv.ofLinearMap
      { toFun := fun ξ ↦
          WithLp.toLp 2 (Fin.lastCases (motive := fun _ ↦ ℝ) (ξ (Fin.last d)) (Q (projFirst ξ)))
        map_add' := fun x y ↦ by
          ext j
          have hproj : projFirst (x + y) = projFirst x + projFirst y := by ext i; rfl
          refine Fin.lastCases (by simp) (fun i ↦ by simp [hproj]) j
        map_smul' := fun r x ↦ by
          ext j
          have hproj : projFirst (r • x) = r • projFirst x := by ext i; rfl
          refine Fin.lastCases (by simp) (fun i ↦ by simp [hproj]) j }
      { toFun := fun ξ ↦
          WithLp.toLp 2
            (Fin.lastCases (motive := fun _ ↦ ℝ) (ξ (Fin.last d)) (Q.symm (projFirst ξ)))
        map_add' := fun x y ↦ by
          ext j
          have hproj : projFirst (x + y) = projFirst x + projFirst y := by ext i; rfl
          refine Fin.lastCases (by simp) (fun i ↦ by simp [hproj]) j
        map_smul' := fun r x ↦ by
          ext j
          have hproj : projFirst (r • x) = r • projFirst x := by ext i; rfl
          refine Fin.lastCases (by simp) (fun i ↦ by simp [hproj]) j }
      (by
        ext ξ j
        have hproj : projFirst (WithLp.toLp 2 (Fin.lastCases (motive := fun _ ↦ ℝ)
            (ξ (Fin.last d)) (Q.symm (projFirst ξ)))) = Q.symm (projFirst ξ) := by
          ext i; simp [projFirst]
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp
        · simp [hproj])
      (by
        ext ξ j
        have hproj : projFirst (WithLp.toLp 2 (Fin.lastCases (motive := fun _ ↦ ℝ)
            (ξ (Fin.last d)) (Q (projFirst ξ)))) = Q (projFirst ξ) := by
          ext i; simp [projFirst]
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp
        · simp [hproj])
    norm_map' := fun ξ ↦ by
      change ‖WithLp.toLp 2
        (Fin.lastCases (motive := fun _ ↦ ℝ) (ξ (Fin.last d)) (Q (projFirst ξ)))‖ = ‖ξ‖
      have hsq : ‖WithLp.toLp 2
          (Fin.lastCases (motive := fun _ ↦ ℝ) (ξ (Fin.last d)) (Q (projFirst ξ)))‖ ^ 2 =
          ‖ξ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc,
          Fin.sum_univ_castSucc]
        simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
        have hQ : ∑ i : Fin d, ‖Q (projFirst ξ) i‖ ^ 2 = ∑ i : Fin d, ‖ξ (Fin.castSucc i)‖ ^ 2 := by
          rw [← EuclideanSpace.norm_sq_eq, Q.norm_map, EuclideanSpace.norm_sq_eq]
          rfl
        rw [hQ]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq }

/-- Action of `liftOrthoLI Q` on the first `d` coordinates via `Q ∘ projFirst`. -/
@[simp] lemma liftOrthoLI_castSucc {d : ℕ}
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin d) :
    liftOrthoLI Q ξ (Fin.castSucc i) = Q (projFirst ξ) i := by
  simp [liftOrthoLI]

/-- `liftOrthoLI Q` fixes the last coordinate `Fin.last d`. -/
@[simp] lemma liftOrthoLI_last {d : ℕ}
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin (d + 1))) :
    liftOrthoLI Q ξ (Fin.last d) = ξ (Fin.last d) := by
  simp [liftOrthoLI]

/-- Intertwining identity `projFirst (liftOrthoLI Q ξ) = Q (projFirst ξ)`. -/
lemma liftOrthoLI_projFirst {d : ℕ}
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin (d + 1))) :
    projFirst (liftOrthoLI Q ξ) = Q (projFirst ξ) := by
  ext i; simp

/-- `liftOrthoLI Q` preserves the paraboloid height `ξ_{last} - ∑ ξ_i²` identically. -/
lemma liftOrthoLI_height {d : ℕ}
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin (d + 1))) :
    liftOrthoLI Q ξ (Fin.last d) - ∑ i : Fin d, (liftOrthoLI Q ξ (Fin.castSucc i)) ^ 2 =
      ξ (Fin.last d) - ∑ i : Fin d, (ξ (Fin.castSucc i)) ^ 2 := by
  simp only [liftOrthoLI_last, liftOrthoLI_castSucc]
  have hQ : ∑ i : Fin d, (Q (projFirst ξ) i) ^ 2 = ∑ i : Fin d, (ξ (Fin.castSucc i)) ^ 2 := by
    have h1 : ∑ i : Fin d, (Q (projFirst ξ) i) ^ 2 = ‖Q (projFirst ξ)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    have h2 : ∑ i : Fin d, (ξ (Fin.castSucc i)) ^ 2 = ‖projFirst ξ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    rw [h1, Q.norm_map, ← h2]
  rw [hQ]

/-- **Exact orthogonal invariance of `HasLpDecoupling`**: if a linear isometry equivalence `Qlift`
maps each frequency set `S i` into `T i`, then `(ℓ^q, L^p)` decoupling transfers with the exact
same constant `D`. -/
theorem hasLpDecoupling_of_linearIsometryEquiv {n : ℕ} {ι : Type*} (s : Finset ι)
    {S T : ι → Set (EuclideanSpace ℝ (Fin n))}
    (Qlift : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hmap : ∀ i ∈ s, ∀ ξ ∈ S i, Qlift ξ ∈ T i)
    {q p D : ℝ≥0∞}
    (hdec : HasLpDecoupling s (fun i ↦ fourierSupportedIn (T i)) q p D volume) :
    HasLpDecoupling s (fun i ↦ fourierSupportedIn (S i)) q p D volume := by
  intro g hgLp hgS
  let f : ι → EuclideanSpace ℝ (Fin n) → ℂ := fun i x ↦ g i (Qlift.symm x)
  have hmp : MeasurePreserving Qlift volume volume := Qlift.measurePreserving
  have hmp_symm : MeasurePreserving Qlift.symm volume volume := Qlift.symm.measurePreserving
  have hf_norm : ∀ i ∈ s, eLpNorm (f i) p volume = eLpNorm (g i) p volume := fun i hi ↦
    eLpNorm_comp_measurePreserving (hgLp i hi).aestronglyMeasurable hmp_symm
  have hfLp : ∀ i ∈ s, MemLp (f i) p volume := fun i hi ↦
    (hgLp i hi).comp_measurePreserving hmp_symm
  have hfT : ∀ i ∈ s, f i ∈ fourierSupportedIn (T i) := fun i hi ↦ by
    refine ⟨(hmp_symm.integrable_comp_emb
        Qlift.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding).2 (hgS i hi).1,
      fun η hη ↦ ?_⟩
    have hF : 𝓕 (f i) η = 𝓕 (g i) (Qlift.symm η) := by
      simp only [Real.fourier_eq, f]
      have hcomp := hmp.integral_comp
        Qlift.toHomeomorph.toMeasurableEquiv.measurableEmbedding
        (fun x ↦ 𝐞 (-⟪x, η⟫_ℝ) • g i (Qlift.symm x))
      rw [← hcomp]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp only [LinearIsometryEquiv.symm_apply_apply]
      have hin : ⟪Qlift y, η⟫_ℝ = ⟪y, Qlift.symm η⟫_ℝ := by
        have h0 := Qlift.inner_map_map y (Qlift.symm η)
        simpa using h0
      rw [hin]
    rw [hF]
    have hnot : Qlift.symm η ∉ S i := fun hmem ↦ hη (by simpa using hmap i hi (Qlift.symm η) hmem)
    exact (hgS i hi).2 (Qlift.symm η) hnot
  have hsum_eq : ∑ i ∈ s, f i = (∑ i ∈ s, g i) ∘ Qlift.symm := by
    ext x; simp [f]
  have hsum_meas : AEStronglyMeasurable (∑ i ∈ s, g i) volume :=
    Finset.aestronglyMeasurable_sum s fun i hi ↦ (hgLp i hi).aestronglyMeasurable
  have hsum_norm : eLpNorm (∑ i ∈ s, f i) p volume = eLpNorm (∑ i ∈ s, g i) p volume := by
    rw [hsum_eq]
    exact eLpNorm_comp_measurePreserving hsum_meas hmp_symm
  have hmix_eq : finsetLpMixedNorm s q p f volume = finsetLpMixedNorm s q p g volume := by
    rcases eq_or_ne q 0 with rfl | hq0
    · simp [finsetLpMixedNorm_zero_left]
    · rcases eq_or_ne q ∞ with rfl | hqtop
      · simp only [finsetLpMixedNorm_top_left]
        exact Finset.sup_congr rfl fun i hi ↦ hf_norm i hi
      · rw [finsetLpMixedNorm_of_ne_zero_of_ne_top s hq0 hqtop,
          finsetLpMixedNorm_of_ne_zero_of_ne_top s hq0 hqtop]
        congr 1
        exact Finset.sum_congr rfl fun i hi ↦ by rw [hf_norm i hi]
  rw [← hsum_norm, ← hmix_eq]
  exact hdec f hfLp hfT

end OrthogonalInvariance

/-! ### Coordinate splitting and cylindrical lifting -/

section CylindricalLift

/-- Volume-preserving coordinate split `ℝ^{d' + 2} ≃ᵐ ℝ × ℝ^{d' + 1}` separating the penultimate
coordinate `Fin.castSucc (Fin.last d')`. -/
noncomputable def splitPenultME (d' : ℕ) :
    EuclideanSpace ℝ (Fin (d' + 2)) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin (d' + 1)) :=
  ((MeasurableEquiv.toLp 2 (Fin (d' + 2) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d' + 2) ↦ ℝ)
      (Fin.castSucc (Fin.last d')))).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin (d' + 1) → ℝ)))

/-- Drop the penultimate coordinate `Fin.castSucc (Fin.last d')` from `ℝ^{d' + 2}`, retaining the
first `d'` coordinates and `Fin.last (d' + 1)`. -/
noncomputable def dropPenult {d' : ℕ} (ξ : EuclideanSpace ℝ (Fin (d' + 2))) :
    EuclideanSpace ℝ (Fin (d' + 1)) :=
  (splitPenultME d' ξ).2

/-- First component of `splitPenultME d' ξ` extracts the penultimate coordinate of `ξ`. -/
@[simp] lemma splitPenultME_fst {d' : ℕ} (ξ : EuclideanSpace ℝ (Fin (d' + 2))) :
    (splitPenultME d' ξ).1 = ξ (Fin.castSucc (Fin.last d')) := rfl

/-- Action of `dropPenult` on the first `d'` coordinates. -/
@[simp] lemma dropPenult_castSucc {d' : ℕ} (ξ : EuclideanSpace ℝ (Fin (d' + 2))) (j : Fin d') :
    dropPenult ξ (Fin.castSucc j) = ξ (Fin.castSucc (Fin.castSucc j)) := by
  have hidx : (Fin.castSucc (Fin.last d')).succAbove (Fin.castSucc j) =
      Fin.castSucc (Fin.castSucc j) := by
    ext; simp [Fin.succAbove, Fin.lt_def, j.isLt]
  change ξ ((Fin.castSucc (Fin.last d')).succAbove (Fin.castSucc j)) = _
  rw [hidx]

/-- `dropPenult` sends the last coordinate `Fin.last d'` to `ξ (Fin.last (d' + 1))`. -/
@[simp] lemma dropPenult_last {d' : ℕ} (ξ : EuclideanSpace ℝ (Fin (d' + 2))) :
    dropPenult ξ (Fin.last d') = ξ (Fin.last (d' + 1)) := by
  have hidx : (Fin.castSucc (Fin.last d')).succAbove (Fin.last d') = Fin.last (d' + 1) := by
    ext; simp [Fin.succAbove]
  change ξ ((Fin.castSucc (Fin.last d')).succAbove (Fin.last d')) = _
  rw [hidx]

/-- Left inverse property `dropPenult ((splitPenultME d').symm (s, η)) = η`. -/
lemma dropPenult_symm {d' : ℕ} (s : ℝ) (η : EuclideanSpace ℝ (Fin (d' + 1))) :
    dropPenult ((splitPenultME d').symm (s, η)) = η := by
  simp [dropPenult]

/-- `splitPenultME d'` preserves Lebesgue measure from `ℝ^{d' + 2}` to `ℝ × ℝ^{d' + 1}`. -/
lemma measurePreserving_splitPenultME (d' : ℕ) :
    MeasurePreserving (splitPenultME d') volume (volume.prod volume) := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d' + 2))
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin (d' + 2) ↦ ℝ)
    (Fin.castSucc (Fin.last d'))
  have h3 : MeasurePreserving
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin (d' + 1) → ℝ)))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d' + 1))).symm
  exact h3.comp (h2.comp h1)

/-- Orthogonal splitting of the Euclidean inner product under `splitPenultME d'`. -/
lemma inner_splitPenultME {d' : ℕ} (x ξ : EuclideanSpace ℝ (Fin (d' + 2))) :
    ⟪x, ξ⟫_ℝ =
      (splitPenultME d' x).1 * (splitPenultME d' ξ).1 + ⟪dropPenult x, dropPenult ξ⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  rw [Fin.sum_univ_succAbove _ (Fin.castSucc (Fin.last d'))]
  congr 1
  · simp [splitPenultME_fst, mul_comm]

/-- Almost every slice along the penultimate coordinate of a function Fourier-supported in a
closed cylinder `dropPenult ⁻¹' S` is Fourier-supported in `S`. -/
lemma slice_mem_fourierSupportedIn_ae {d' : ℕ} {S : Set (EuclideanSpace ℝ (Fin (d' + 1)))}
    (_hS : IsClosed S) {f : EuclideanSpace ℝ (Fin (d' + 2)) → ℂ}
    (hf : f ∈ fourierSupportedIn {ξ | dropPenult ξ ∈ S}) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      (fun u : EuclideanSpace ℝ (Fin (d' + 1)) ↦ f ((splitPenultME d').symm (t, u))) ∈
        fourierSupportedIn S := by
  have hmp := measurePreserving_splitPenultME d'
  have hmp_symm := hmp.symm
  let fpair : ℝ × EuclideanSpace ℝ (Fin (d' + 1)) → ℂ := fun p ↦ f ((splitPenultME d').symm p)
  have hfpair_int : Integrable fpair (volume.prod volume) :=
    (hmp_symm.integrable_comp_emb (splitPenultME d').symm.measurableEmbedding).2 hf.1
  have hslice_int : ∀ᵐ t ∂(volume : Measure ℝ), Integrable (fun u ↦ fpair (t, u)) volume :=
    hfpair_int.prod_right_ae
  -- For each fixed `η ∉ S`, the 1D Fourier transform in `t` of `t ↦ 𝓕 (fpair (t, ·)) η` vanishes
  have hvanish_pt : ∀ η : EuclideanSpace ℝ (Fin (d' + 1)), η ∉ S →
      ∀ᵐ t ∂(volume : Measure ℝ), 𝓕 (fun u ↦ fpair (t, u)) η = 0 := by
    intro η hη
    let hη_fn : ℝ → ℂ := fun t ↦ 𝓕 (fun u ↦ fpair (t, u)) η
    have hη_int : Integrable hη_fn volume := by
      let kern : ℝ × EuclideanSpace ℝ (Fin (d' + 1)) → ℂ :=
        fun z ↦ 𝐞 (-⟪z.2, η⟫_ℝ) • fpair z
      have hchar_cont : Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin (d' + 1)) ↦
          𝐞 (-⟪z.2, η⟫_ℝ)) :=
        Real.continuous_fourierChar.comp (continuous_snd.inner continuous_const).neg
      have hkern_int : Integrable kern (volume.prod volume) :=
        hfpair_int.mono (hchar_cont.aestronglyMeasurable.smul hfpair_int.aestronglyMeasurable)
          (Eventually.of_forall fun z ↦ by simp [kern, Circle.norm_smul])
      exact hkern_int.integral_prod_left
    have hFzero : 𝓕 hη_fn = 0 := by
      ext s
      simp only [Pi.zero_apply, Real.fourier_eq, hη_fn]
      have hkern2_int : Integrable
          (fun z : ℝ × EuclideanSpace ℝ (Fin (d' + 1)) ↦
            𝐞 (-(z.1 * s + ⟪z.2, η⟫_ℝ)) • fpair z) (volume.prod volume) := by
        have hchar2 : Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin (d' + 1)) ↦
            𝐞 (-(z.1 * s + ⟪z.2, η⟫_ℝ))) :=
          Real.continuous_fourierChar.comp
            (((continuous_fst.mul continuous_const).add
              (continuous_snd.inner continuous_const)).neg)
        exact hfpair_int.mono (hchar2.aestronglyMeasurable.smul hfpair_int.aestronglyMeasurable)
          (Eventually.of_forall fun z ↦ by simp [Circle.norm_smul])
      have hstep1 : ∫ t : ℝ, 𝐞 (-⟪t, s⟫_ℝ) • ∫ u, 𝐞 (-⟪u, η⟫_ℝ) • fpair (t, u) =
          ∫ t : ℝ, ∫ u, 𝐞 (-(t * s + ⟪u, η⟫_ℝ)) • fpair (t, u) := by
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        dsimp only
        have hsmul : ∀ (c : Circle) (w : ℂ), c • w = (c : ℂ) * w := fun _ _ ↦ rfl
        rw [hsmul, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
        dsimp only
        rw [← hsmul, smul_smul, ← AddChar.map_add_eq_mul]
        congr 2; simp only [RCLike.inner_apply, conj_trivial]; ring
      rw [hstep1, ← integral_prod _ hkern2_int]
      have hcomp := hmp.integral_comp' (g := fun z : ℝ × EuclideanSpace ℝ (Fin (d' + 1)) ↦
        𝐞 (-(z.1 * s + ⟪z.2, η⟫_ℝ)) • fpair z)
      rw [← hcomp]
      have hrew : (fun x : EuclideanSpace ℝ (Fin (d' + 2)) ↦
            𝐞 (-((splitPenultME d' x).1 * s + ⟪(splitPenultME d' x).2, η⟫_ℝ)) •
              fpair (splitPenultME d' x)) =
          fun x ↦ 𝐞 (-⟪x, (splitPenultME d').symm (s, η)⟫_ℝ) • f x := by
        ext x
        simp only [fpair, MeasurableEquiv.symm_apply_apply]
        have hin := inner_splitPenultME x ((splitPenultME d').symm (s, η))
        have h1 : (splitPenultME d' ((splitPenultME d').symm (s, η))).1 = s := by simp
        have h2 : dropPenult ((splitPenultME d').symm (s, η)) = η := dropPenult_symm s η
        rw [h1, h2] at hin
        rw [hin]
        rfl
      rw [hrew]
      change 𝓕 f ((splitPenultME d').symm (s, η)) = 0
      refine hf.2 ((splitPenultME d').symm (s, η)) ?_
      simpa [dropPenult_symm] using hη
    have hinv := ae_eq_fourierInv_fourier_of_integrable hη_int
      (by rw [hFzero]; exact integrable_zero _ _ _)
    filter_upwards [hinv] with t ht
    change hη_fn t = 0
    rw [ht, hFzero]
    simp [Real.fourierInv_eq]
  -- Pass from each `η ∈ Sᶜ` to all `η ∈ Sᶜ` via a countable dense subset of the open set `Sᶜ`
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense (↥(Sᶜ))
  have hD_ae : ∀ᵐ t ∂(volume : Measure ℝ),
      ∀ η ∈ D, 𝓕 (fun u ↦ fpair (t, u)) (η : EuclideanSpace ℝ (Fin (d' + 1))) = 0 :=
    (ae_ball_iff hD_count).2 fun η _ ↦ hvanish_pt η.1 η.2
  filter_upwards [hslice_int, hD_ae] with t ht_int ht_D
  refine ⟨ht_int, fun η hη ↦ ?_⟩
  have hFcont : Continuous (𝓕 (fun u ↦ fpair (t, u))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ ht_int
  have hcont : Continuous (fun ξ : ↥(Sᶜ) ↦ 𝓕 (fun u ↦ fpair (t, u)) ξ.1) :=
    hFcont.comp continuous_subtype_val
  have heq : (fun ξ : ↥(Sᶜ) ↦ 𝓕 (fun u ↦ fpair (t, u)) ξ.1) = fun _ ↦ (0 : ℂ) :=
    hcont.ext_on hD_dense continuous_const (fun ξ hξ ↦ ht_D ξ hξ)
  exact congrFun heq ⟨η, hη⟩

/-- **Cylindrical lifting of `(ℓ², L^p)` decoupling**: for `2 ≤ p < ∞`, global decoupling for
closed frequency sets `S i ⊆ ℝ^{d' + 1}` lifts to `dropPenult ⁻¹' (S i) ⊆ ℝ^{d' + 2}` with the
exact same constant `D`. -/
theorem hasLpDecoupling_cylindricalLift {d' : ℕ} {ι : Type*} (s : Finset ι)
    {S : ι → Set (EuclideanSpace ℝ (Fin (d' + 1)))}
    (hS : ∀ i ∈ s, IsClosed (S i))
    {p D : ℝ≥0∞} (hp2 : 2 ≤ p) (hptop : p ≠ ∞)
    (hdec : HasLpDecoupling s (fun i ↦ fourierSupportedIn (S i)) 2 p D volume) :
    HasLpDecoupling s
      (fun i ↦ fourierSupportedIn {ξ : EuclideanSpace ℝ (Fin (d' + 2)) | dropPenult ξ ∈ S i})
      2 p D volume := by
  have hp0 : p ≠ 0 := (zero_lt_two.trans_le hp2).ne'
  have hpR2 : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop hp2
  have hpR0 : 0 < p.toReal := zero_lt_two.trans_le hpR2
  have hmp := measurePreserving_splitPenultME d'
  have hmp_symm := hmp.symm
  intro f hfLp hfS
  rcases eq_or_ne D ∞ with rfl | hDtop
  · by_cases h0 : finsetLpMixedNorm s 2 p f volume = 0
    · rw [finsetLpMixedNorm_of_ne_zero_of_ne_top s two_ne_zero ENNReal.ofNat_ne_top,
        show (2 : ℝ≥0∞).toReal = 2 by simp] at h0
      have hsum0 : ∑ i ∈ s, eLpNorm (f i) p volume ^ (2 : ℝ) = 0 := by
        rcases (ENNReal.rpow_eq_zero_iff).1 h0 with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · linarith
      have hf0 : ∀ i ∈ s, f i =ᵐ[volume] 0 := fun i hi ↦ by
        have hterm0 : eLpNorm (f i) p volume ^ (2 : ℝ) = 0 :=
          (Finset.sum_eq_zero_iff.1 hsum0) i hi
        have he0 : eLpNorm (f i) p volume = 0 := by
          rcases (ENNReal.rpow_eq_zero_iff).1 hterm0 with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact h1
          · linarith
        exact (eLpNorm_eq_zero_iff hp0).1 he0
      have htot0 : (∑ i ∈ s, f i) =ᵐ[volume] 0 := by
        have hall : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (d' + 2)))),
            ∀ i ∈ s, f i x = 0 := (ae_ball_iff s.countable_toSet).2 hf0
        filter_upwards [hall] with x hx
        simp [Finset.sum_apply, Finset.sum_eq_zero hx]
      rw [eLpNorm_congr_ae htot0, eLpNorm_zero]
      exact bot_le
    · rw [ENNReal.top_mul h0]
      exact le_top
  let fpair : ι → ℝ × EuclideanSpace ℝ (Fin (d' + 1)) → ℂ :=
    fun i z ↦ f i ((splitPenultME d').symm z)
  have hfpair_Lp : ∀ i ∈ s, MemLp (fpair i) p (volume.prod volume) := fun i hi ↦
    (hfLp i hi).comp_measurePreserving hmp_symm
  have hslice_Lp : ∀ i ∈ s, ∀ᵐ t ∂(volume : Measure ℝ),
      MemLp (fun u ↦ fpair i (t, u)) p volume := fun i hi ↦ by
    have hint_fin : ∫⁻ t : ℝ, ∫⁻ u, ‖fpair i (t, u)‖ₑ ^ p.toReal ∂volume ∂volume < ∞ := by
      rw [← lintegral_prod _ ((hfpair_Lp i hi).aestronglyMeasurable.eNorm.pow_const p.toReal)]
      have hnorm := (hfpair_Lp i hi).eLpNorm_lt_top
      rw [eLpNorm_eq_eLpNorm' hp0 hptop (hfpair_Lp i hi).aestronglyMeasurable, eLpNorm'] at hnorm
      by_contra htop
      push Not at htop
      have heq : ∫⁻ x, ‖fpair i x‖ₑ ^ p.toReal ∂volume.prod volume = ∞ := le_antisymm le_top htop
      rw [heq, ENNReal.top_rpow_of_pos (one_div_pos.2 hpR0)] at hnorm
      exact lt_irrefl ∞ hnorm
    have hae_fin : ∀ᵐ t ∂(volume : Measure ℝ),
        ∫⁻ u, ‖fpair i (t, u)‖ₑ ^ p.toReal ∂volume < ∞ := ae_lt_top'
      ((hfpair_Lp i hi).aestronglyMeasurable.eNorm.pow_const p.toReal).lintegral_prod_right'
      hint_fin.ne
    have hae_meas : ∀ᵐ t ∂(volume : Measure ℝ),
        AEStronglyMeasurable (fun u ↦ fpair i (t, u)) volume := by
      rcases (hfpair_Lp i hi).aestronglyMeasurable with ⟨g, hg_sm, hfg⟩
      have hae_ae : ∀ᵐ t ∂(volume : Measure ℝ),
          ∀ᵐ u ∂(volume : Measure (EuclideanSpace ℝ (Fin (d' + 1)))),
            fpair i (t, u) = g (t, u) := Measure.ae_ae_of_ae_prod hfg
      filter_upwards [hae_ae] with t ht
      exact ⟨fun u ↦ g (t, u), hg_sm.comp_measurable (measurable_const.prodMk measurable_id), ht⟩
    filter_upwards [hae_fin, hae_meas] with t ht_fin ht_meas
    rw [MemLp, eLpNorm_eq_eLpNorm' hp0 hptop ht_meas, eLpNorm']
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hpR0.le) ht_fin.ne
  have hall_Lp : ∀ᵐ t ∂(volume : Measure ℝ),
      ∀ i ∈ s, MemLp (fun u ↦ fpair i (t, u)) p volume :=
    (ae_ball_iff s.countable_toSet).2 hslice_Lp
  have hall_S : ∀ᵐ t ∂(volume : Measure ℝ),
      ∀ i ∈ s, (fun u ↦ fpair i (t, u)) ∈ fourierSupportedIn (S i) :=
    (ae_ball_iff s.countable_toSet).2 fun i hi ↦
      slice_mem_fourierSupportedIn_ae (hS i hi) (hfS i hi)
  -- Slicewise decoupling bound raised to `p.toReal`
  have hslice_bd : ∀ᵐ t ∂(volume : Measure ℝ),
      ∫⁻ u, ‖(∑ i ∈ s, fpair i (t, u))‖ₑ ^ p.toReal ∂volume ≤
        D ^ p.toReal *
          (∑ i ∈ s, (∫⁻ u, ‖fpair i (t, u)‖ₑ ^ p.toReal ∂volume) ^ (2 / p.toReal)) ^
            (p.toReal / 2) := by
    filter_upwards [hall_Lp, hall_S] with t htLp htS
    have hd_t := hdec (fun i u ↦ fpair i (t, u)) htLp htS
    have hsum_meas : AEStronglyMeasurable (∑ i ∈ s, fun u ↦ fpair i (t, u)) volume :=
      Finset.aestronglyMeasurable_sum s fun i hi ↦ (htLp i hi).aestronglyMeasurable
    rw [eLpNorm_eq_eLpNorm' hp0 hptop hsum_meas, eLpNorm',
      finsetLpMixedNorm_of_ne_zero_of_ne_top s two_ne_zero ENNReal.ofNat_ne_top,
      show (2 : ℝ≥0∞).toReal = 2 by simp] at hd_t
    have hpow := ENNReal.rpow_le_rpow hd_t hpR0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hpR0.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hpR0.le, ← ENNReal.rpow_mul,
      one_div_mul_eq_div] at hpow
    refine (le_of_eq ?_).trans (hpow.trans_eq ?_)
    · refine lintegral_congr fun u ↦ ?_; simp
    · congr 2
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [eLpNorm_eq_eLpNorm' hp0 hptop (htLp i hi).aestronglyMeasurable, eLpNorm',
        ← ENNReal.rpow_mul, one_div_mul_eq_div]
  -- Apply Minkowski's integral inequality (`p.toReal / 2 ≥ 1`) to swap `∫⁻ t` and `∑ i ∈ s`
  let e : {i // i ∈ s} ≃ Fin s.card := s.equivFin
  let F : ℝ → Fin s.card → ℝ≥0∞ :=
    fun t j ↦ (∫⁻ u, ‖fpair (e.symm j).1 (t, u)‖ₑ ^ p.toReal ∂volume) ^ (2 / p.toReal)
  have hF_meas : AEMeasurable (Function.uncurry F) (volume.prod Measure.count) := by
    have hFj : ∀ j : Fin s.card, AEMeasurable (fun t : ℝ ↦ F t j) volume := fun j ↦
      (((hfpair_Lp (e.symm j).1 (e.symm j).2).aestronglyMeasurable.eNorm.pow_const
        p.toReal).lintegral_prod_right').pow_const (2 / p.toReal)
    let G : Fin s.card → ℝ → ℝ≥0∞ := fun j ↦ (hFj j).mk (fun t ↦ F t j)
    refine ⟨fun z ↦ G z.2 z.1, measurable_from_prod_countable_left fun j ↦ (hFj j).measurable_mk,
      ?_⟩
    have hae_all : ∀ᵐ t ∂(volume : Measure ℝ), ∀ j : Fin s.card, F t j = G j t :=
      ae_all_iff.2 fun j ↦ (hFj j).ae_eq_mk
    exact (Measure.quasiMeasurePreserving_fst.ae hae_all).mono fun z hz ↦ hz z.2
  have hmink := TauCeti.lintegral_Lp_lintegral_le (μ := (volume : Measure ℝ))
    (ν := (Measure.count : Measure (Fin s.card))) (f := F) hF_meas (by linarith : 1 ≤ p.toReal / 2)
  have hlhs_mink : ∫⁻ t : ℝ, (∫⁻ j : Fin s.card, F t j ∂Measure.count) ^ (p.toReal / 2) =
      ∫⁻ t : ℝ, (∑ i ∈ s, (∫⁻ u, ‖fpair i (t, u)‖ₑ ^ p.toReal ∂volume) ^ (2 / p.toReal)) ^
        (p.toReal / 2) := by
    refine lintegral_congr fun t ↦ ?_
    congr 1
    rw [lintegral_count, tsum_fintype, ← Finset.sum_attach s]
    exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
  have hrhs_mink : ∫⁻ j : Fin s.card,
        (∫⁻ t : ℝ, F t j ^ (p.toReal / 2)) ^ (1 / (p.toReal / 2)) ∂Measure.count =
      ∑ i ∈ s, (∫⁻ x, ‖f i x‖ₑ ^ p.toReal ∂volume) ^ (2 / p.toReal) := by
    rw [lintegral_count, tsum_fintype, ← Finset.sum_attach s]
    refine Fintype.sum_equiv e.symm _ _ fun j ↦ ?_
    rw [show (1 : ℝ) / (p.toReal / 2) = 2 / p.toReal by field_simp]
    congr 1
    have hinner : ∫⁻ t : ℝ, F t j ^ (p.toReal / 2) =
        ∫⁻ t : ℝ, ∫⁻ u, ‖fpair (e.symm j).1 (t, u)‖ₑ ^ p.toReal ∂volume := by
      refine lintegral_congr fun t ↦ ?_
      simp only [F, ← ENNReal.rpow_mul, show (2 / p.toReal) * (p.toReal / 2) = 1 by field_simp,
        ENNReal.rpow_one]
    rw [hinner, ← lintegral_prod _
      ((hfpair_Lp (e.symm j).1 (e.symm j).2).aestronglyMeasurable.eNorm.pow_const p.toReal)]
    exact hmp_symm.lintegral_comp_emb (splitPenultME d').symm.measurableEmbedding
      (fun x ↦ ‖f (e.symm j).1 x‖ₑ ^ p.toReal)
  rw [hlhs_mink, hrhs_mink, show (1 : ℝ) / (p.toReal / 2) = 2 / p.toReal by field_simp] at hmink
  have hsum_meas_glob : AEStronglyMeasurable (∑ i ∈ s, f i) volume :=
    Finset.aestronglyMeasurable_sum s fun i hi ↦ (hfLp i hi).aestronglyMeasurable
  have hlhs_eq : ∫⁻ x, ‖(∑ i ∈ s, f i) x‖ₑ ^ p.toReal ∂volume =
      ∫⁻ t : ℝ, ∫⁻ u, ‖(∑ i ∈ s, fpair i (t, u))‖ₑ ^ p.toReal ∂volume := by
    have hsum_pair : (fun z : ℝ × EuclideanSpace ℝ (Fin (d' + 1)) ↦
          ‖(∑ i ∈ s, f i) ((splitPenultME d').symm z)‖ₑ ^ p.toReal) =
        fun z ↦ ‖∑ i ∈ s, fpair i z‖ₑ ^ p.toReal := by
      ext z; simp [fpair]
    have hmeas_sum_pair : AEMeasurable
        (fun z : ℝ × EuclideanSpace ℝ (Fin (d' + 1)) ↦ ‖∑ i ∈ s, fpair i z‖ₑ ^ p.toReal)
        (volume.prod volume) := by
      rw [← hsum_pair]
      exact (hsum_meas_glob.comp_measurePreserving hmp_symm).eNorm.pow_const p.toReal
    rw [← hmp_symm.lintegral_comp_emb (splitPenultME d').symm.measurableEmbedding
      (fun x ↦ ‖(∑ i ∈ s, f i) x‖ₑ ^ p.toReal), hsum_pair, lintegral_prod _ hmeas_sum_pair]
  have hmain_p : (∫⁻ x, ‖(∑ i ∈ s, f i) x‖ₑ ^ p.toReal ∂volume) ^ (1 / p.toReal) ≤
      D * (∑ i ∈ s, (∫⁻ x, ‖f i x‖ₑ ^ p.toReal ∂volume) ^ (2 / p.toReal)) ^ (1 / (2 : ℝ)) := by
    have h1 : ∫⁻ x, ‖(∑ i ∈ s, f i) x‖ₑ ^ p.toReal ∂volume ≤
        D ^ p.toReal *
          ∫⁻ t : ℝ, (∑ i ∈ s, (∫⁻ u, ‖fpair i (t, u)‖ₑ ^ p.toReal ∂volume) ^ (2 / p.toReal)) ^
            (p.toReal / 2) := by
      rw [hlhs_eq]
      calc ∫⁻ t : ℝ, ∫⁻ u, ‖∑ i ∈ s, fpair i (t, u)‖ₑ ^ p.toReal ∂volume
          ≤ ∫⁻ t : ℝ, D ^ p.toReal *
              (∑ i ∈ s, (∫⁻ u, ‖fpair i (t, u)‖ₑ ^ p.toReal ∂volume) ^ (2 / p.toReal)) ^
                (p.toReal / 2) := lintegral_mono_ae hslice_bd
        _ = D ^ p.toReal * ∫⁻ t : ℝ, _ :=
            lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hpR0.le hDtop)
    have hpow := ENNReal.rpow_le_rpow h1 (one_div_nonneg.2 hpR0.le)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hpR0.le), ← ENNReal.rpow_mul,
      mul_one_div_cancel hpR0.ne', ENNReal.rpow_one] at hpow
    have hmink_half := ENNReal.rpow_le_rpow hmink (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← ENNReal.rpow_mul,
      show (2 / p.toReal) * (1 / 2) = 1 / p.toReal by field_simp] at hmink_half
    exact hpow.trans (mul_le_mul_right hmink_half D)
  rw [eLpNorm_eq_eLpNorm' hp0 hptop hsum_meas_glob, eLpNorm',
    finsetLpMixedNorm_of_ne_zero_of_ne_top s two_ne_zero ENNReal.ofNat_ne_top,
    show (2 : ℝ≥0∞).toReal = 2 by simp]
  refine hmain_p.trans_eq ?_
  congr 2
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [eLpNorm_eq_eLpNorm' hp0 hptop (hfLp i hi).aestronglyMeasurable, eLpNorm',
    ← ENNReal.rpow_mul, one_div_mul_eq_div]

/-- Every tolerance-enlarged paraboloid cap `paraboloidCapTol d N a b k` is closed. -/
lemma isClosed_paraboloidCapTol (d N : ℕ) (a b : ℝ) (k : Fin d → Fin N) :
    IsClosed (paraboloidCapTol d N a b k) := by
  have heq : paraboloidCapTol d N a b k =
      (⋂ i : Fin d, {ξ : EuclideanSpace ℝ (Fin (d + 1)) |
        ((k i : ℕ) : ℝ) / (N : ℝ) - a / (N : ℝ) ≤ ξ (Fin.castSucc i) ∧
          ξ (Fin.castSucc i) ≤ (((k i : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ) + a / (N : ℝ)}) ∩
      {ξ : EuclideanSpace ℝ (Fin (d + 1)) |
        |ξ (Fin.last d) - ∑ i : Fin d, (ξ (Fin.castSucc i)) ^ 2| ≤ b * ((N : ℝ)⁻¹) ^ 2} := by
    ext ξ; simp [mem_paraboloidCapTol_iff]
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun i ↦ ?_) ?_
  · exact isClosed_Icc.preimage (EuclideanSpace.proj (Fin.castSucc i)).continuous
  · have hcont : Continuous (fun ξ : EuclideanSpace ℝ (Fin (d + 1)) ↦
        |ξ (Fin.last d) - ∑ i : Fin d, (ξ (Fin.castSucc i)) ^ 2|) := by
      have hproj : ∀ j : Fin (d + 1), Continuous (fun ξ : EuclideanSpace ℝ (Fin (d + 1)) ↦ ξ j) :=
        fun j ↦ (EuclideanSpace.proj j).continuous
      fun_prop
    exact isClosed_le hcont continuous_const

/-- Continuity of the parabolic frequency rescaling map `paraboloidFreqMap c σ`. -/
lemma continuous_paraboloidFreqMap {d : ℕ} (c : Fin d → ℝ) (σ : ℝ) :
    Continuous (paraboloidFreqMap c σ) := by
  rw [continuous_iff_continuousAt]
  intro ξ
  have hcomp : paraboloidFreqMap c σ =
      (WithLp.equiv 2 (Fin (d + 1) → ℝ)).symm ∘
        fun x j ↦ Fin.lastCases
          ((σ ^ 2)⁻¹ * (x (Fin.last d) - 2 * ∑ i : Fin d, c i * x (Fin.castSucc i) +
            ∑ i : Fin d, (c i) ^ 2))
          (fun i ↦ σ⁻¹ * (x (Fin.castSucc i) - c i)) j := by
    ext x j; rfl
  rw [hcomp]
  refine ((PiLp.continuous_toLp 2 (fun _ : Fin (d + 1) ↦ ℝ)).comp ?_).continuousAt
  refine continuous_pi fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp only [Fin.lastCases_last]
    have hproj : ∀ j : Fin (d + 1), Continuous (fun ξ : EuclideanSpace ℝ (Fin (d + 1)) ↦ ξ j) :=
      fun j ↦ (EuclideanSpace.proj j).continuous
    fun_prop
  · simp only [Fin.lastCases_castSucc]
    exact continuous_const.mul ((EuclideanSpace.proj (Fin.castSucc i)).continuous.sub
      continuous_const)

end CylindricalLift

/-! ### Reusable finite-partition and fiber-overlap decoupling combinators -/

section Combinators

/-- Combine `(ℓ², L^p)` decoupling over a finite partition `P : β → Finset α` with `|β| ≤ M`,
incurring factor `M^{1/2}`. -/
lemma hasLpDecoupling_of_finset_partition {α β E : Type*} [Fintype β] [DecidableEq β]
    [MeasurableSpace E] {μ : Measure E} {s : Finset α}
    {V : α → Set (E → ℂ)} {p D : ℝ≥0∞} (hp : 1 ≤ p)
    (cls : α → β)
    (hpart : ∀ b : β, HasLpDecoupling (s.filter fun a ↦ cls a = b) V 2 p D μ) :
    HasLpDecoupling s V 2 p (((Fintype.card β : ℕ) : ℝ≥0∞) ^ (1 / (2 : ℝ)) * D) μ := by
  classical
  let P : β → Finset α := fun b ↦ s.filter fun a ↦ cls a = b
  intro f hfLp hfV
  let G : β → E → ℂ := fun b ↦ ∑ a ∈ P b, f a
  have hsum_part : ∑ a ∈ s, f a = ∑ b : β, G b := by
    simp only [G]
    rw [← Finset.sum_biUnion]
    · congr 1; ext a; simp [P]
    · intro b₁ _ b₂ _ hne
      refine Finset.disjoint_left.2 fun a ha₁ ha₂ ↦ hne ?_
      rw [← (Finset.mem_filter.1 ha₁).2, (Finset.mem_filter.1 ha₂).2]
  have hG_le : ∀ b : β, eLpNorm (G b) p μ ≤ D * finsetLpMixedNorm (P b) 2 p f μ := fun b ↦
    hpart b f (fun a ha ↦ hfLp a (Finset.mem_filter.1 ha).1)
      (fun a ha ↦ hfV a (Finset.mem_filter.1 ha).1)
  have htr := eLpNorm_sum_le_card_rpow_mul_finsetLpMixedNorm (s := (Finset.univ : Finset β))
    hp one_le_two ENNReal.ofNat_ne_top G μ
  rw [← hsum_part] at htr
  have hcard : ((Finset.univ : Finset β).card : ℝ≥0∞) ^ (1 - 1 / (2 : ℝ≥0∞).toReal) =
      ((Fintype.card β : ℕ) : ℝ≥0∞) ^ (1 / (2 : ℝ)) := by
    simp only [Finset.card_univ, show (2 : ℝ≥0∞).toReal = 2 by simp]
    norm_num
  have hmix_G : finsetLpMixedNorm Finset.univ 2 p G μ ≤ D * finsetLpMixedNorm s 2 p f μ := by
    rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
      finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top]
    simp only [show (2 : ℝ≥0∞).toReal = 2 by simp]
    have hbi : ∑ b : β, ∑ a ∈ P b, eLpNorm (f a) p μ ^ (2 : ℝ) =
        ∑ a ∈ s, eLpNorm (f a) p μ ^ (2 : ℝ) := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext a; simp [P]
      · intro b₁ _ b₂ _ hne
        refine Finset.disjoint_left.2 fun a ha₁ ha₂ ↦ hne ?_
        rw [← (Finset.mem_filter.1 ha₁).2, (Finset.mem_filter.1 ha₂).2]
    calc (∑ b : β, eLpNorm (G b) p μ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
        ≤ (∑ b : β, (D * finsetLpMixedNorm (P b) 2 p f μ) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
          gcongr with b _; exact hG_le b
      _ = (D ^ (2 : ℝ) * ∑ b : β, ∑ a ∈ P b, eLpNorm (f a) p μ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
          congr 1; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
            show (2 : ℝ≥0∞).toReal = 2 by simp, ← ENNReal.rpow_mul,
            one_div_mul_cancel (two_ne_zero' ℝ), ENNReal.rpow_one]
      _ = D * (∑ a ∈ s, eLpNorm (f a) p μ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
          rw [hbi, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
            mul_one_div_cancel (two_ne_zero' ℝ), ENNReal.rpow_one]
  rw [hcard] at htr
  calc eLpNorm (∑ a ∈ s, f a) p μ
      ≤ ((Fintype.card β : ℕ) : ℝ≥0∞) ^ (1 / (2 : ℝ)) * finsetLpMixedNorm Finset.univ 2 p G μ :=
        htr
    _ ≤ ((Fintype.card β : ℕ) : ℝ≥0∞) ^ (1 / (2 : ℝ)) * (D * finsetLpMixedNorm s 2 p f μ) :=
        mul_le_mul_right hmix_G _
    _ = (((Fintype.card β : ℕ) : ℝ≥0∞) ^ (1 / (2 : ℝ)) * D) * finsetLpMixedNorm s 2 p f μ := by
        rw [mul_assoc]

/-- Pull back `(ℓ², L^p)` decoupling along a map `π : α → β` whose fibers in `s` have cardinality
at most `M`, incurring factor `M^{1/2}`. -/
lemma hasLpDecoupling_of_fiber_bound {α β E : Type*} [DecidableEq β]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {s : Finset α} {S : α → Set E} {T : β → Set E}
    (π : α → β) (M : ℕ)
    (hfib : ∀ b ∈ s.image π, (s.filter fun a ↦ π a = b).card ≤ M)
    (hsub : ∀ a ∈ s, S a ⊆ T (π a))
    {p D : ℝ≥0∞} (hp : 1 ≤ p)
    (hdec : HasLpDecoupling (s.image π) (fun b ↦ fourierSupportedIn (T b)) 2 p D volume) :
    HasLpDecoupling s (fun a ↦ fourierSupportedIn (S a)) 2 p
      ((M : ℝ≥0∞) ^ (1 / (2 : ℝ)) * D) volume := by
  classical
  let F : β → Finset α := fun b ↦ s.filter fun a ↦ π a = b
  intro f hfLp hfS
  let g : β → E → ℂ := fun b ↦ ∑ a ∈ F b, f a
  have hbi_eq : (s.image π).biUnion F = s := by
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_image, F, Finset.mem_filter]
    exact ⟨fun ⟨_, _, ha, _⟩ ↦ ha, fun ha ↦ ⟨π a, ⟨a, ha, rfl⟩, ha, rfl⟩⟩
  have hsum_eq : ∑ a ∈ s, f a = ∑ b ∈ s.image π, g b := by
    simp only [g]
    rw [← Finset.sum_biUnion]
    · rw [hbi_eq]
    · intro b₁ _ b₂ _ hne
      refine Finset.disjoint_left.2 fun a ha₁ ha₂ ↦ hne ?_
      rw [← (Finset.mem_filter.1 ha₁).2, (Finset.mem_filter.1 ha₂).2]
  have hgLp : ∀ b ∈ s.image π, MemLp (g b) p volume := fun b _ ↦ by
    have hsumLp : ∀ t : Finset α, (∀ a ∈ t, MemLp (f a) p volume) →
        MemLp (∑ a ∈ t, f a) p volume := fun t ↦ by
      induction t using Finset.induction with
      | empty => intro _; simp [MemLp.zero]
      | @insert x t hx ih =>
        intro ht
        rw [Finset.sum_insert hx]
        exact (ht x (Finset.mem_insert_self x t)).add
          (ih fun a ha ↦ ht a (Finset.mem_insert_of_mem ha))
    exact hsumLp (F b) fun a ha ↦ hfLp a (Finset.mem_filter.1 ha).1
  have hgT : ∀ b ∈ s.image π, g b ∈ fourierSupportedIn (T b) := fun b _ ↦
    sum_mem_fourierSupportedIn fun a ha ↦ by
      have has : a ∈ s := (Finset.mem_filter.1 ha).1
      have hπ : π a = b := (Finset.mem_filter.1 ha).2
      exact fourierSupportedIn_mono (hπ ▸ hsub a has) (hfS a has)
  have hdec_g := hdec g hgLp hgT
  rw [← hsum_eq] at hdec_g
  have hg_fib : ∀ b ∈ s.image π,
      eLpNorm (g b) p volume ≤
        (M : ℝ≥0∞) ^ (1 / (2 : ℝ)) * finsetLpMixedNorm (F b) 2 p f volume := by
    intro b hb
    have htr := eLpNorm_sum_le_card_rpow_mul_finsetLpMixedNorm (s := F b)
      hp one_le_two ENNReal.ofNat_ne_top f volume
    have hexp : 1 - 1 / (2 : ℝ≥0∞).toReal = 1 / 2 := by
      simp only [show (2 : ℝ≥0∞).toReal = 2 by simp]; norm_num
    rw [hexp] at htr
    refine htr.trans (mul_le_mul_left ?_ _)
    exact ENNReal.rpow_le_rpow (Nat.cast_le.2 (hfib b hb)) (by norm_num)
  have hmix : finsetLpMixedNorm (s.image π) 2 p g volume ≤
      (M : ℝ≥0∞) ^ (1 / (2 : ℝ)) * finsetLpMixedNorm s 2 p f volume := by
    rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
      finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top]
    simp only [show (2 : ℝ≥0∞).toReal = 2 by simp]
    have hbi : ∑ b ∈ s.image π, ∑ a ∈ F b, eLpNorm (f a) p volume ^ (2 : ℝ) =
        ∑ a ∈ s, eLpNorm (f a) p volume ^ (2 : ℝ) := by
      rw [← Finset.sum_biUnion]
      · rw [hbi_eq]
      · intro b₁ _ b₂ _ hne
        refine Finset.disjoint_left.2 fun a ha₁ ha₂ ↦ hne ?_
        rw [← (Finset.mem_filter.1 ha₁).2, (Finset.mem_filter.1 ha₂).2]
    calc (∑ b ∈ s.image π, eLpNorm (g b) p volume ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
        ≤ (∑ b ∈ s.image π,
            ((M : ℝ≥0∞) ^ (1 / (2 : ℝ)) * finsetLpMixedNorm (F b) 2 p f volume) ^ (2 : ℝ)) ^
              (1 / (2 : ℝ)) := by
          gcongr with b hb; exact hg_fib b hb
      _ = ((M : ℝ≥0∞) * ∑ b ∈ s.image π,
            ∑ a ∈ F b, eLpNorm (f a) p volume ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
          congr 1; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
            one_div_mul_cancel (two_ne_zero' ℝ), ENNReal.rpow_one,
            finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
            show (2 : ℝ≥0∞).toReal = 2 by simp, ← ENNReal.rpow_mul,
            one_div_mul_cancel (two_ne_zero' ℝ), ENNReal.rpow_one]
      _ = (M : ℝ≥0∞) ^ (1 / (2 : ℝ)) *
            (∑ a ∈ s, eLpNorm (f a) p volume ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
          rw [hbi, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  calc eLpNorm (∑ a ∈ s, f a) p volume
      ≤ D * finsetLpMixedNorm (s.image π) 2 p g volume := hdec_g
    _ ≤ D * ((M : ℝ≥0∞) ^ (1 / (2 : ℝ)) * finsetLpMixedNorm s 2 p f volume) :=
        mul_le_mul_right hmix D
    _ = ((M : ℝ≥0∞) ^ (1 / (2 : ℝ)) * D) * finsetLpMixedNorm s 2 p f volume := by
        rw [← mul_assoc, mul_comm D]

end Combinators

/-! ### `d = 1` narrow-slab decoupling -/

section NarrowSlabOne

/-- In dimension `d = 1`, any `(1 + √1) K₀⁻¹`-slab contains at most `9` scale-`K₀` caps. -/
lemma narrowSlabCard_one {K₀ : ℕ} (hK₀ : 1 ≤ K₀)
    {x₀ n : EuclideanSpace ℝ (Fin 1)} (hn : ‖n‖ = 1)
    (T : Finset (Fin 1 → Fin K₀))
    (hT : ∀ τ ∈ T,
      |⟪WithLp.toLp 2 (gridCapCenter τ) - x₀, n⟫_ℝ| ≤
        (1 + Real.sqrt ((1 : ℕ) : ℝ)) * (K₀ : ℝ)⁻¹) :
    T.card ≤ 9 := by
  classical
  have hK₀pos : (0 : ℝ) < K₀ := Nat.cast_pos.2 hK₀
  rcases T.eq_empty_or_nonempty with rfl | ⟨τ₀, hτ₀⟩
  · simp
  have hn0 : |n 0| = 1 := by
    have hsq : ‖n‖ ^ 2 = (n 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp [Real.norm_eq_abs, sq_abs]
    have h1 : |n 0| ^ 2 = 1 ^ 2 := by rw [sq_abs, ← hsq, hn, one_pow]
    exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).1 h1
  have hdiff : ∀ τ ∈ T, |(τ 0 : ℤ) - (τ₀ 0 : ℤ)| ≤ 4 := fun τ hτ ↦ by
    have hpt : ∀ σ ∈ T, |((σ 0 : ℕ) : ℝ) / (K₀ : ℝ) - x₀ 0| ≤ 2 * (K₀ : ℝ)⁻¹ := fun σ hσ ↦ by
      have h1 := hT σ hσ
      rw [Nat.cast_one, Real.sqrt_one] at h1
      have hin : |⟪WithLp.toLp 2 (gridCapCenter σ) - x₀, n⟫_ℝ| =
          |((σ 0 : ℕ) : ℝ) / (K₀ : ℝ) - x₀ 0| := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
          Fin.sum_univ_one, PiLp.sub_apply]
        change |n 0 * (gridCapCenter σ 0 - x₀ 0)| = _
        rw [gridCapCenter_apply, abs_mul, hn0, one_mul]
      linarith
    have h1 := hpt τ hτ
    have h2 := hpt τ₀ hτ₀
    have hsub : |((τ 0 : ℕ) : ℝ) / (K₀ : ℝ) - ((τ₀ 0 : ℕ) : ℝ) / (K₀ : ℝ)| ≤ 4 * (K₀ : ℝ)⁻¹ := by
      have hrew : ((τ 0 : ℕ) : ℝ) / (K₀ : ℝ) - ((τ₀ 0 : ℕ) : ℝ) / (K₀ : ℝ) =
          (((τ 0 : ℕ) : ℝ) / (K₀ : ℝ) - x₀ 0) - (((τ₀ 0 : ℕ) : ℝ) / (K₀ : ℝ) - x₀ 0) := by ring
      rw [hrew]
      exact (abs_sub _ _).trans (by linarith)
    rw [← sub_div, abs_div, abs_of_pos hK₀pos, div_eq_mul_inv] at hsub
    have hreal : |((τ 0 : ℕ) : ℝ) - ((τ₀ 0 : ℕ) : ℝ)| ≤ 4 :=
      le_of_mul_le_mul_right hsub (inv_pos.2 hK₀pos)
    exact_mod_cast hreal
  let f : (Fin 1 → Fin K₀) → Fin 9 := fun τ ↦
    if h : τ ∈ T then ⟨((τ 0 : ℤ) - (τ₀ 0 : ℤ) + 4).toNat, by
      have hd := hdiff τ h
      have hl : -4 ≤ (τ 0 : ℤ) - (τ₀ 0 : ℤ) := (abs_le.1 hd).1
      have hr : (τ 0 : ℤ) - (τ₀ 0 : ℤ) ≤ 4 := (abs_le.1 hd).2
      omega⟩
    else ⟨0, by omega⟩
  have hinj : Set.InjOn f (T : Set (Fin 1 → Fin K₀)) := fun τ₁ h₁ τ₂ h₂ heq ↦ by
    have h₁' : τ₁ ∈ T := Finset.mem_coe.1 h₁
    have h₂' : τ₂ ∈ T := Finset.mem_coe.1 h₂
    have hd1 := hdiff τ₁ h₁'
    have hd2 := hdiff τ₂ h₂'
    have hl1 : -4 ≤ (τ₁ 0 : ℤ) - (τ₀ 0 : ℤ) := (abs_le.1 hd1).1
    have hl2 : -4 ≤ (τ₂ 0 : ℤ) - (τ₀ 0 : ℤ) := (abs_le.1 hd2).1
    simp only [f, h₁', h₂', ↓reduceDIte, Fin.mk.injEq] at heq
    have hn1 := Int.toNat_of_nonneg (by omega : 0 ≤ (τ₁ 0 : ℤ) - (τ₀ 0 : ℤ) + 4)
    have hn2 := Int.toNat_of_nonneg (by omega : 0 ≤ (τ₂ 0 : ℤ) - (τ₀ 0 : ℤ) + 4)
    have hval_int : ((τ₁ 0 : ℕ) : ℤ) = ((τ₂ 0 : ℕ) : ℤ) := by
      have hcast : (((((τ₁ 0 : ℤ) - (τ₀ 0 : ℤ) + 4).toNat : ℕ) : ℤ)) =
          (((((τ₂ 0 : ℤ) - (τ₀ 0 : ℤ) + 4).toNat : ℕ) : ℤ)) := congrArg Nat.cast heq
      linarith
    ext i
    fin_cases i
    exact Int.ofNat.inj hval_int
  calc T.card = (T.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin 9)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = 9 := by simp

/-- **`d = 1` narrow-slab weighted decoupling**: any `(1 + √1) K₀⁻¹`-slab of the parabola has
weighted `(ℓ², L^p)` decoupling constant `≤ 3` on every `polyMeasure E c R`. -/
theorem narrowSlabDecoupling_one {K₀ : ℕ} (hK₀ : 1 ≤ K₀)
    {E R : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {x₀ n : EuclideanSpace ℝ (Fin 1)} (hn : ‖n‖ = 1)
    (T : Finset (Fin 1 → Fin K₀))
    (hT : ∀ τ ∈ T,
      |⟪WithLp.toLp 2 (gridCapCenter τ) - x₀, n⟫_ℝ| ≤
        (1 + Real.sqrt ((1 : ℕ) : ℝ)) * (K₀ : ℝ)⁻¹)
    (c : EuclideanSpace ℝ (Fin 2)) :
    HasLpDecoupling T
      (fun τ ↦ fourierSupportedIn (paraboloidCap 1 K₀ τ))
      2 p 3 (polyMeasure E c R) := by
  intro f _ _
  have htr := eLpNorm_sum_le_card_rpow_mul_finsetLpMixedNorm (s := T)
    hp one_le_two ENNReal.ofNat_ne_top f (polyMeasure E c R)
  have hcard : (T.card : ℝ≥0∞) ^ (1 - 1 / (2 : ℝ≥0∞).toReal) ≤ 3 := by
    have hexp : 1 - 1 / (2 : ℝ≥0∞).toReal = 1 / 2 := by
      simp only [show (2 : ℝ≥0∞).toReal = 2 by simp]; norm_num
    rw [hexp]
    calc (T.card : ℝ≥0∞) ^ (1 / (2 : ℝ))
        ≤ (9 : ℝ≥0∞) ^ (1 / (2 : ℝ)) :=
          ENNReal.rpow_le_rpow (by exact_mod_cast narrowSlabCard_one hK₀ hn T hT) (by norm_num)
      _ = ((3 : ℝ≥0∞) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
          congr 1
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
          norm_num
      _ = 3 := by rw [← ENNReal.rpow_mul, mul_one_div_cancel (two_ne_zero' ℝ), ENNReal.rpow_one]
  exact htr.trans (mul_le_mul_left hcard _)

end NarrowSlabOne

/-! ### `d = d' + 1` narrow-slab decoupling via Householder rotation and cylindrical lifting -/

section NarrowSlabSucc

/-- Constant for `narrowSlabDecoupling_succ`, depending only on `d'` and `E`. -/
noncomputable def narrowSlabConst (d' : ℕ) (E : ℝ) : ℝ≥0∞ :=
  localBallConst (d' + 1) 1 zero_lt_one E *
    ((((6 * d' + 9) ^ (d' + 1) : ℕ) : ℝ≥0∞) ^ (1 / (2 : ℝ)) *
      (((2 * (d' + 2)) ^ d' : ℕ) : ℝ≥0∞) ^ (1 / (2 : ℝ)) *
      ((Nat.ceil (2 * ((d' : ℝ) + 2) + 2) +
        Nat.ceil (Real.sqrt (3 * (d' : ℝ) + 5 + 4 * ((d' : ℝ) + 2) ^ 2)) + 2 : ℕ) : ℝ≥0∞) ^
          ((d' : ℝ) / 2))

/-- Unfolding identity for the narrow-slab decoupling constant `narrowSlabConst d' E`. -/
lemma narrowSlabConst_def (d' : ℕ) (E : ℝ) :
    narrowSlabConst d' E =
      localBallConst (d' + 1) 1 zero_lt_one E *
        ((((6 * d' + 9) ^ (d' + 1) : ℕ) : ℝ≥0∞) ^ (1 / (2 : ℝ)) *
          (((2 * (d' + 2)) ^ d' : ℕ) : ℝ≥0∞) ^ (1 / (2 : ℝ)) *
          ((Nat.ceil (2 * ((d' : ℝ) + 2) + 2) +
            Nat.ceil (Real.sqrt (3 * (d' : ℝ) + 5 + 4 * ((d' : ℝ) + 2) ^ 2)) + 2 : ℕ) : ℝ≥0∞) ^
              ((d' : ℝ) / 2)) := rfl

/-- Finiteness of `narrowSlabConst d' E` for `E > d' + 2`. -/
lemma narrowSlabConst_ne_top {d' : ℕ} {E : ℝ} (hE : ((d' + 2 : ℕ) : ℝ) < E) :
    narrowSlabConst d' E ≠ ∞ := by
  refine ENNReal.mul_ne_top (localBallConst_ne_top zero_lt_one hE) ?_
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ ?_) ?_
  · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.natCast_ne_top _)
  · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.natCast_ne_top _)
  · exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.natCast_ne_top _)

/-- **`d = d' + 1` narrow-slab weighted decoupling**: reduces weighted `(ℓ², L^p)` decoupling on
any `(1 + √(d' + 1)) K₀⁻¹`-slab of `ℙ^{d' + 1}` at scale `R ≥ K₀²` to global `d'`-dimensional
paraboloid decoupling at scale `K₀`. -/
theorem narrowSlabDecoupling_succ {d' K₀ : ℕ} (hK₀ : 1 ≤ K₀)
    {E R : ℝ} (hE : ((d' + 2 : ℕ) : ℝ) < E) (hR : (K₀ : ℝ) ^ 2 ≤ R)
    {p D : ℝ≥0∞} (hp2 : 2 ≤ p) (hptop : p ≠ ∞)
    (hdec : HasLpDecoupling Finset.univ
      (fun k : Fin d' → Fin K₀ ↦ fourierSupportedIn (paraboloidCap d' K₀ k)) 2 p D volume)
    {x₀ n : EuclideanSpace ℝ (Fin (d' + 1))}
    (_hx₀ : ∀ i, 0 ≤ x₀ i ∧ x₀ i ≤ 1) (hn : ‖n‖ = 1)
    (T : Finset (Fin (d' + 1) → Fin K₀))
    (hT : ∀ τ ∈ T,
      |⟪WithLp.toLp 2 (gridCapCenter τ) - x₀, n⟫_ℝ| ≤
        (1 + Real.sqrt ((d' + 1 : ℕ) : ℝ)) * (K₀ : ℝ)⁻¹)
    (c : EuclideanSpace ℝ (Fin (d' + 2))) :
    HasLpDecoupling T
      (fun τ ↦ fourierSupportedIn (paraboloidCap (d' + 1) K₀ τ))
      2 p (narrowSlabConst d' E * D) (polyMeasure E c R) := by
  classical
  have hK₀pos : (0 : ℝ) < K₀ := Nat.cast_pos.2 hK₀
  have hK₀ge1 : (1 : ℝ) ≤ K₀ := by exact_mod_cast hK₀
  have hRpos : 0 < R := (pow_pos hK₀pos 2).trans_le hR
  have hp1 : 1 ≤ p := one_le_two.trans hp2
  -- Parameters for thickened caps and `d'`-dimensional enlarged caps
  let a_tol : ℝ := (d' : ℝ) + 2
  let b₀ : ℝ := 1 + (2 * ((d' + 1 : ℕ) : ℝ) + 1) * 1 + ((d' + 1 : ℕ) : ℝ) * 1 ^ 2
  let b_tol : ℝ := 3 * (d' : ℝ) + 5 + 4 * ((d' : ℝ) + 2) ^ 2
  have hb₀_eq : b₀ = 3 * (d' : ℝ) + 5 := by simp only [b₀]; push_cast; ring
  have ha_nn : 0 ≤ a_tol := by positivity
  have hb_ge1 : 1 ≤ b_tol := by simp only [b_tol]; nlinarith [Nat.cast_nonneg (α := ℝ) d']
  have hsqrt_le : Real.sqrt ((d' + 1 : ℕ) : ℝ) ≤ (d' : ℝ) + 1 := by
    have h1 : ((d' + 1 : ℕ) : ℝ) ≤ ((d' : ℝ) + 1) ^ 2 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) d']
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
  -- Step 1: Ball-thickened caps `U τ` inside `paraboloidCapTol (d' + 1) K₀ 1 b₀ τ`
  let U : (Fin (d' + 1) → Fin K₀) → Set (EuclideanSpace ℝ (Fin (d' + 2))) :=
    fun τ ↦ {ξ | ∃ η ∈ paraboloidCap (d' + 1) K₀ τ, ξ - η ∈ Metric.ball 0 (1 / R)}
  have hU_sub_tol : ∀ τ, U τ ⊆ paraboloidCapTol (d' + 1) K₀ 1 b₀ τ := fun τ ξ ⟨η, hη, hball⟩ ↦ by
    apply paraboloidCap_add_ball_subset_tol hK₀ zero_le_one τ
    refine ⟨η, hη, Metric.ball_subset_ball ?_ hball⟩
    rw [one_mul, inv_pow, one_div]
    exact inv_anti₀ (pow_pos hK₀pos 2) hR
  have hU_bdd : ∀ τ ∈ T, Bornology.IsBounded (U τ) := fun τ _ ↦
    (isBounded_paraboloidCapTol hK₀ 1 b₀ τ).subset (hU_sub_tol τ)
  -- Step 2: Householder rotation `Q n = e_{d'}` and parabolic shear at `t₀ = (Q x₀)_{d'}`
  obtain ⟨Q, hQn⟩ := exists_linearIsometryEquiv_map_eq_last n hn
  let Qlift := liftOrthoLI Q
  let t₀ : ℝ := Q x₀ (Fin.last d')
  let c_shear : Fin (d' + 1) → ℝ := Fin.lastCases t₀ (fun _ ↦ (0 : ℝ))
  let c_rot : (Fin (d' + 1) → Fin K₀) → EuclideanSpace ℝ (Fin (d' + 1)) :=
    fun τ ↦ Q (WithLp.toLp 2 (gridCapCenter τ))
  -- Quantize first `d'` rotated coordinates to `ℤ^{d'}`
  let π : (Fin (d' + 1) → Fin K₀) → (Fin d' → ℤ) :=
    fun τ j ↦ ⌊(K₀ : ℝ) * c_rot τ (Fin.castSucc j)⌋
  -- Step 3: Prove fiber cardinality `≤ (6 * d' + 9) ^ (d' + 1)`
  let R_fib : ℕ := 3 * d' + 4
  have hfib_bd : ∀ m ∈ T.image π, (T.filter fun τ ↦ π τ = m).card ≤ (6 * d' + 9) ^ (d' + 1) := by
    intro m hm
    let F := T.filter fun τ ↦ π τ = m
    rcases F.eq_empty_or_nonempty with hFempty | ⟨τ₀, hτ₀⟩
    · change F.card ≤ _
      rw [hFempty]; simp
    have hτ₀T : τ₀ ∈ T := (Finset.mem_filter.1 hτ₀).1
    have hτ₀m : π τ₀ = m := (Finset.mem_filter.1 hτ₀).2
    have hcoord_diff : ∀ τ ∈ F, ∀ i : Fin (d' + 1), |(τ i : ℤ) - (τ₀ i : ℤ)| ≤ (R_fib : ℤ) := by
      intro τ hτ i
      have hτT : τ ∈ T := (Finset.mem_filter.1 hτ).1
      have hτm : π τ = m := (Finset.mem_filter.1 hτ).2
      have hrot_j : ∀ j : Fin d',
          |c_rot τ (Fin.castSucc j) - c_rot τ₀ (Fin.castSucc j)| ≤ (K₀ : ℝ)⁻¹ := fun j ↦ by
        have hfl : ⌊(K₀ : ℝ) * c_rot τ (Fin.castSucc j)⌋ =
            ⌊(K₀ : ℝ) * c_rot τ₀ (Fin.castSucc j)⌋ := by
          have := congrFun (hτm.trans hτ₀m.symm) j
          simpa [π] using this
        have ha1 := Int.floor_le ((K₀ : ℝ) * c_rot τ (Fin.castSucc j))
        have ha2 := Int.lt_floor_add_one ((K₀ : ℝ) * c_rot τ (Fin.castSucc j))
        have hb1 := Int.floor_le ((K₀ : ℝ) * c_rot τ₀ (Fin.castSucc j))
        have hb2 := Int.lt_floor_add_one ((K₀ : ℝ) * c_rot τ₀ (Fin.castSucc j))
        rw [hfl] at ha1 ha2
        have hmul : |(K₀ : ℝ) * (c_rot τ (Fin.castSucc j) - c_rot τ₀ (Fin.castSucc j))| ≤ 1 := by
          rw [mul_sub, abs_le]; constructor <;> linarith
        rw [abs_mul, abs_of_pos hK₀pos] at hmul
        calc |c_rot τ (Fin.castSucc j) - c_rot τ₀ (Fin.castSucc j)|
            = (K₀ : ℝ)⁻¹ * ((K₀ : ℝ) * |c_rot τ (Fin.castSucc j) - c_rot τ₀ (Fin.castSucc j)|) := by
                field_simp [hK₀pos.ne']
          _ ≤ (K₀ : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.2 hK₀pos.le)
          _ = (K₀ : ℝ)⁻¹ := mul_one _
      have hrot_last : |c_rot τ (Fin.last d') - c_rot τ₀ (Fin.last d')| ≤
          2 * (1 + ((d' : ℝ) + 1)) * (K₀ : ℝ)⁻¹ := by
        have hpt : ∀ σ ∈ T, |c_rot σ (Fin.last d') - t₀| ≤
            (1 + ((d' : ℝ) + 1)) * (K₀ : ℝ)⁻¹ := fun σ hσ ↦ by
          have hin : c_rot σ (Fin.last d') - t₀ = ⟪WithLp.toLp 2 (gridCapCenter σ) - x₀, n⟫_ℝ := by
            have h1 : c_rot σ (Fin.last d') - t₀ =
                ⟪Q (WithLp.toLp 2 (gridCapCenter σ) - x₀),
                  EuclideanSpace.single (Fin.last d') (1 : ℝ)⟫_ℝ := by
              simp [c_rot, t₀, EuclideanSpace.inner_single_right]
            rw [h1, ← hQn, Q.inner_map_map]
          rw [hin]
          exact (hT σ hσ).trans (mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 hK₀pos.le))
        have hrew : c_rot τ (Fin.last d') - c_rot τ₀ (Fin.last d') =
            (c_rot τ (Fin.last d') - t₀) - (c_rot τ₀ (Fin.last d') - t₀) := by ring
        rw [hrew]
        exact (abs_sub _ _).trans (by linarith [hpt τ hτT, hpt τ₀ hτ₀T])
      have hnorm_le : ‖c_rot τ - c_rot τ₀‖ ≤ (R_fib : ℝ) * (K₀ : ℝ)⁻¹ := by
        rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity), Fin.sum_univ_castSucc]
        have hfirst : ∑ j : Fin d', ‖(c_rot τ - c_rot τ₀) (Fin.castSucc j)‖ ^ 2 ≤
            (d' : ℝ) * ((K₀ : ℝ)⁻¹) ^ 2 := by
          calc ∑ j : Fin d', ‖(c_rot τ - c_rot τ₀) (Fin.castSucc j)‖ ^ 2
              ≤ ∑ _j : Fin d', ((K₀ : ℝ)⁻¹) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
                  rw [PiLp.sub_apply, Real.norm_eq_abs]
                  exact sq_le_sq' (by linarith [abs_nonneg (c_rot τ (Fin.castSucc j) -
                    c_rot τ₀ (Fin.castSucc j)), inv_nonneg.2 hK₀pos.le]) (hrot_j j)
            _ = (d' : ℝ) * ((K₀ : ℝ)⁻¹) ^ 2 := by simp
        have hlast : ‖(c_rot τ - c_rot τ₀) (Fin.last d')‖ ^ 2 ≤
            (2 * ((d' : ℝ) + 2)) ^ 2 * ((K₀ : ℝ)⁻¹) ^ 2 := by
          rw [PiLp.sub_apply, Real.norm_eq_abs, ← mul_pow]
          exact sq_le_sq'
            (by linarith [abs_nonneg (c_rot τ (Fin.last d') - c_rot τ₀ (Fin.last d')),
              show (0 : ℝ) ≤ 2 * ((d' : ℝ) + 2) * (K₀ : ℝ)⁻¹ by positivity])
            (by linarith [hrot_last])
        have hR_eq : (R_fib : ℝ) = 3 * (d' : ℝ) + 4 := by simp only [R_fib]; push_cast; ring
        rw [mul_pow, hR_eq]
        have hcoef : (d' : ℝ) + (2 * ((d' : ℝ) + 2)) ^ 2 ≤ (3 * (d' : ℝ) + 4) ^ 2 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) d']
        nlinarith [sq_nonneg ((K₀ : ℝ)⁻¹)]
      have hdist_eq : ‖WithLp.toLp 2 (gridCapCenter τ) - WithLp.toLp 2 (gridCapCenter τ₀)‖ =
          ‖c_rot τ - c_rot τ₀‖ := by
        simp only [c_rot, ← map_sub, Q.norm_map]
      have hcoord_real : |((τ i : ℕ) : ℝ) / (K₀ : ℝ) - ((τ₀ i : ℕ) : ℝ) / (K₀ : ℝ)| ≤
          (R_fib : ℝ) * (K₀ : ℝ)⁻¹ := by
        have hle := PiLp.norm_apply_le
          (WithLp.toLp 2 (gridCapCenter τ) - WithLp.toLp 2 (gridCapCenter τ₀)) i
        rw [hdist_eq] at hle
        simpa [PiLp.sub_apply, gridCapCenter_apply] using hle.trans hnorm_le
      rw [← sub_div, abs_div, abs_of_pos hK₀pos, div_eq_mul_inv] at hcoord_real
      have hreal : |((τ i : ℕ) : ℝ) - ((τ₀ i : ℕ) : ℝ)| ≤ (R_fib : ℝ) :=
        le_of_mul_le_mul_right hcoord_real (inv_pos.2 hK₀pos)
      exact_mod_cast hreal
    let enc : (Fin (d' + 1) → Fin K₀) → (Fin (d' + 1) → Fin (6 * d' + 9)) := fun τ i ↦
      if h : τ ∈ F then ⟨((τ i : ℤ) - (τ₀ i : ℤ) + (R_fib : ℤ)).toNat, by
        have hd := hcoord_diff τ h i
        have h1 : -(R_fib : ℤ) ≤ (τ i : ℤ) - (τ₀ i : ℤ) := (abs_le.1 hd).1
        have h2 : (τ i : ℤ) - (τ₀ i : ℤ) ≤ (R_fib : ℤ) := (abs_le.1 hd).2
        simp only [R_fib] at h1 h2 ⊢; omega⟩
      else ⟨0, by omega⟩
    have hinj : Set.InjOn enc (F : Set (Fin (d' + 1) → Fin K₀)) := fun τ₁ h₁ τ₂ h₂ heq ↦ by
      have h₁' : τ₁ ∈ F := Finset.mem_coe.1 h₁
      have h₂' : τ₂ ∈ F := Finset.mem_coe.1 h₂
      ext i
      have hl1 := (abs_le.1 (hcoord_diff τ₁ h₁' i)).1
      have hl2 := (abs_le.1 (hcoord_diff τ₂ h₂' i)).1
      have hi := congrFun heq i
      simp only [enc, h₁', h₂', ↓reduceDIte, Fin.mk.injEq] at hi
      have hn1 := Int.toNat_of_nonneg (by omega : 0 ≤ (τ₁ i : ℤ) - (τ₀ i : ℤ) + (R_fib : ℤ))
      have hn2 := Int.toNat_of_nonneg (by omega : 0 ≤ (τ₂ i : ℤ) - (τ₀ i : ℤ) + (R_fib : ℤ))
      have hval_int : ((τ₁ i : ℕ) : ℤ) = ((τ₂ i : ℕ) : ℤ) := by
        have hcast : (((((τ₁ i : ℤ) - (τ₀ i : ℤ) + (R_fib : ℤ)).toNat : ℕ) : ℤ)) =
            (((((τ₂ i : ℤ) - (τ₀ i : ℤ) + (R_fib : ℤ)).toNat : ℕ) : ℤ)) := congrArg Nat.cast hi
        linarith
      exact Int.ofNat.inj hval_int
    calc F.card = (F.image enc).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin (d' + 1) → Fin (6 * d' + 9))).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = (6 * d' + 9) ^ (d' + 1) := by simp
  -- Step 4: Frequency image sets `V m` for each `m ∈ T.image π`
  let B_int : ℕ := d' + 2
  have hm_bounds : ∀ m ∈ T.image π, ∀ j : Fin d',
      -((B_int : ℤ) * (K₀ : ℤ)) ≤ m j ∧ m j < (B_int : ℤ) * (K₀ : ℤ) := by
    intro m hm j
    obtain ⟨τ, _, rfl⟩ := Finset.mem_image.1 hm
    have hnorm_grid : ‖WithLp.toLp 2 (gridCapCenter τ)‖ ≤ (d' : ℝ) + 1 := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
      calc ∑ i : Fin (d' + 1), ‖gridCapCenter τ i‖ ^ 2
          ≤ ∑ _i : Fin (d' + 1), (1 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              rw [Real.norm_eq_abs, gridCapCenter_apply]
              have h0 : 0 ≤ ((τ i : ℕ) : ℝ) / (K₀ : ℝ) := div_nonneg (Nat.cast_nonneg _) hK₀pos.le
              have h1 : ((τ i : ℕ) : ℝ) / (K₀ : ℝ) ≤ 1 :=
                (div_le_one hK₀pos).2 (by exact_mod_cast (τ i).isLt.le)
              rw [abs_of_nonneg h0]
              exact sq_le_sq' (by linarith) h1
        _ = ((d' + 1 : ℕ) : ℝ) := by simp
        _ ≤ ((d' : ℝ) + 1) ^ 2 := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) d']
    have hc_le : |c_rot τ (Fin.castSucc j)| ≤ (d' : ℝ) + 1 := by
      have h1 := PiLp.norm_apply_le (c_rot τ) (Fin.castSucc j)
      have h2 : ‖c_rot τ‖ = ‖WithLp.toLp 2 (gridCapCenter τ)‖ := Q.norm_map _
      rw [h2] at h1
      simpa using h1.trans hnorm_grid
    have hmul_le : |(K₀ : ℝ) * c_rot τ (Fin.castSucc j)| ≤ ((d' : ℝ) + 1) * (K₀ : ℝ) := by
      rw [abs_mul, abs_of_pos hK₀pos, mul_comm]
      exact mul_le_mul_of_nonneg_right hc_le hK₀pos.le
    rw [abs_le] at hmul_le
    have hB : ((B_int : ℤ) * (K₀ : ℤ) : ℝ) = ((d' : ℝ) + 2) * (K₀ : ℝ) := by
      simp only [B_int]; push_cast; ring
    have hfl_le := Int.floor_le ((K₀ : ℝ) * c_rot τ (Fin.castSucc j))
    have hfl_lt := Int.lt_floor_add_one ((K₀ : ℝ) * c_rot τ (Fin.castSucc j))
    constructor
    · have hreal : -((B_int : ℤ) * (K₀ : ℤ) : ℝ) ≤ ((π τ j : ℤ) : ℝ) := by
        simp only [π]; linarith
      exact_mod_cast hreal
    · have hreal : ((π τ j : ℤ) : ℝ) < ((B_int : ℤ) * (K₀ : ℤ) : ℝ) := by
        simp only [π]; linarith
      exact_mod_cast hreal
  -- Block index `q_of m : Fin d' → Fin (2 * B_int)` and cap index `k_of m : Fin d' → Fin K₀`
  let q_of : (Fin d' → ℤ) → (Fin d' → Fin (2 * B_int)) := fun m j ↦
    if h : m ∈ T.image π then
      ⟨((m j + (B_int : ℤ) * (K₀ : ℤ)).toNat) / K₀, by
        have hb := hm_bounds m h j
        have hlt_int : m j + (B_int : ℤ) * (K₀ : ℤ) < ((2 * B_int * K₀ : ℕ) : ℤ) := by
          push_cast; linarith [hb.2]
        have hlt : (m j + (B_int : ℤ) * (K₀ : ℤ)).toNat < 2 * B_int * K₀ := by
          have hnn : 0 ≤ m j + (B_int : ℤ) * (K₀ : ℤ) := by linarith [hb.1]
          have := Int.toNat_of_nonneg hnn
          omega
        exact Nat.div_lt_of_lt_mul (mul_comm (2 * B_int) K₀ ▸ hlt)⟩
    else ⟨0, by simp only [B_int]; omega⟩
  let k_of : (Fin d' → ℤ) → (Fin d' → Fin K₀) := fun m j ↦
    ⟨((m j + (B_int : ℤ) * (K₀ : ℤ)).toNat) % K₀, Nat.mod_lt _ hK₀⟩
  let c_block : (Fin d' → Fin (2 * B_int)) → Fin d' → ℝ :=
    fun q j ↦ (((q j : ℕ) : ℤ) - (B_int : ℤ) : ℝ)
  let W : (Fin d' → Fin (2 * B_int)) → (Fin d' → Fin K₀) →
      Set (EuclideanSpace ℝ (Fin (d' + 2))) :=
    fun q k ↦ {ξ | paraboloidFreqMap (c_block q) 1
      (dropPenult (paraboloidFreqMap c_shear 1 (Qlift ξ))) ∈ paraboloidCapTol d' K₀ a_tol b_tol k}
  let V : (Fin d' → ℤ) → Set (EuclideanSpace ℝ (Fin (d' + 2))) := fun m ↦ W (q_of m) (k_of m)
  -- Step 5: Verify `U τ ⊆ V (π τ)` for every `τ ∈ T`
  have hU_sub_V : ∀ τ ∈ T, U τ ⊆ V (π τ) := by
    intro τ hτ ξ hξ
    have hm_mem : π τ ∈ T.image π := Finset.mem_image.2 ⟨τ, hτ, rfl⟩
    obtain ⟨η, hη, hball⟩ := hξ
    have hη_cap := mem_paraboloidCap_iff.1 hη
    have hξ_tol := mem_paraboloidCapTol_iff.1 (hU_sub_tol τ ⟨η, hη, hball⟩)
    have hball_norm : ‖ξ - η‖ ≤ (K₀ : ℝ)⁻¹ := by
      have h1 : ‖ξ - η‖ < 1 / R := by simpa [Metric.mem_ball, dist_zero_right] using hball
      have h2 : 1 / R ≤ ((K₀ : ℝ)⁻¹) ^ 2 := by
        rw [inv_pow, one_div]; exact inv_anti₀ (pow_pos hK₀pos 2) hR
      have h3 : ((K₀ : ℝ)⁻¹) ^ 2 ≤ (K₀ : ℝ)⁻¹ := by
        have : (K₀ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hK₀ge1
        nlinarith [inv_nonneg.2 hK₀pos.le]
      linarith
    have hη_dist : ‖projFirst η - WithLp.toLp 2 (gridCapCenter τ)‖ ≤
        Real.sqrt ((d' + 1 : ℕ) : ℝ) * (K₀ : ℝ)⁻¹ := by
      rw [EuclideanSpace.norm_eq]
      have hsq : ∑ i : Fin (d' + 1), ‖(projFirst η - WithLp.toLp 2 (gridCapCenter τ)) i‖ ^ 2 ≤
          ((d' + 1 : ℕ) : ℝ) * ((K₀ : ℝ)⁻¹) ^ 2 := by
        calc ∑ i : Fin (d' + 1), ‖(projFirst η - WithLp.toLp 2 (gridCapCenter τ)) i‖ ^ 2
            ≤ ∑ _i : Fin (d' + 1), ((K₀ : ℝ)⁻¹) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
                rw [PiLp.sub_apply, projFirst_apply, Real.norm_eq_abs]
                change |η (Fin.castSucc i) - gridCapCenter τ i| ^ 2 ≤ _
                rw [gridCapCenter_apply]
                have hi := hη_cap.1 i
                have hhi : (((τ i : ℕ) + 1 : ℕ) : ℝ) / (K₀ : ℝ) =
                    ((τ i : ℕ) : ℝ) / (K₀ : ℝ) + (K₀ : ℝ)⁻¹ := by
                  push_cast; rw [add_div, one_div]
                rw [hhi] at hi
                have habs : |η (Fin.castSucc i) - ((τ i : ℕ) : ℝ) / (K₀ : ℝ)| ≤ (K₀ : ℝ)⁻¹ := by
                  rw [abs_le]; constructor <;> linarith [hi.1, hi.2]
                exact sq_le_sq' (by linarith [abs_nonneg (η (Fin.castSucc i) -
                  ((τ i : ℕ) : ℝ) / (K₀ : ℝ))]) habs
          _ = ((d' + 1 : ℕ) : ℝ) * ((K₀ : ℝ)⁻¹) ^ 2 := by simp
      calc Real.sqrt (∑ i : Fin (d' + 1), ‖(projFirst η - WithLp.toLp 2 (gridCapCenter τ)) i‖ ^ 2)
          ≤ Real.sqrt (((d' + 1 : ℕ) : ℝ) * ((K₀ : ℝ)⁻¹) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt ((d' + 1 : ℕ) : ℝ) * (K₀ : ℝ)⁻¹ := by
            rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (inv_nonneg.2 hK₀pos.le)]
    have hξ_dist : ‖projFirst ξ - WithLp.toLp 2 (gridCapCenter τ)‖ ≤
        (1 + Real.sqrt ((d' + 1 : ℕ) : ℝ)) * (K₀ : ℝ)⁻¹ := by
      have htri : ‖projFirst ξ - WithLp.toLp 2 (gridCapCenter τ)‖ ≤
          ‖projFirst (ξ - η)‖ + ‖projFirst η - WithLp.toLp 2 (gridCapCenter τ)‖ := by
        have hsub : projFirst ξ - WithLp.toLp 2 (gridCapCenter τ) =
            projFirst (ξ - η) + (projFirst η - WithLp.toLp 2 (gridCapCenter τ)) := by
          ext i; simp [projFirst]
        rw [hsub]; exact norm_add_le _ _
      linarith [norm_projFirst_le (ξ - η), hball_norm, hη_dist]
    let y : EuclideanSpace ℝ (Fin (d' + 2)) := Qlift ξ
    let z : EuclideanSpace ℝ (Fin (d' + 2)) := paraboloidFreqMap c_shear 1 y
    let u : EuclideanSpace ℝ (Fin (d' + 1)) := dropPenult z
    -- Coordinate formulas for `u`
    have hu_j : ∀ j : Fin d', u (Fin.castSucc j) = Q (projFirst ξ) (Fin.castSucc j) := fun j ↦ by
      simp only [u, z, y, Qlift, dropPenult_castSucc, paraboloidFreqMap_castSucc, c_shear,
        Fin.lastCases_castSucc, inv_one, one_mul, sub_zero, liftOrthoLI_castSucc]
    have hu_last : u (Fin.last d') =
        y (Fin.last (d' + 1)) - 2 * t₀ * Q (projFirst ξ) (Fin.last d') + t₀ ^ 2 := by
      simp only [u, z, dropPenult_last, paraboloidFreqMap_last, one_pow, inv_one, one_mul]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [c_shear, Fin.lastCases_castSucc, Fin.lastCases_last, zero_mul,
        Finset.sum_const_zero, zero_add, zero_pow two_ne_zero, y, Qlift, liftOrthoLI_castSucc]
      ring
    -- Slab bound `|Q (projFirst ξ) (last d') - t₀| ≤ 2 * (d' + 2) * K₀⁻¹`
    have hslab_ξ : |Q (projFirst ξ) (Fin.last d') - t₀| ≤ 2 * ((d' : ℝ) + 2) * (K₀ : ℝ)⁻¹ := by
      have hin : Q (projFirst ξ) (Fin.last d') - t₀ = ⟪projFirst ξ - x₀, n⟫_ℝ := by
        have h1 : Q (projFirst ξ) (Fin.last d') - t₀ =
            ⟪Q (projFirst ξ - x₀), EuclideanSpace.single (Fin.last d') (1 : ℝ)⟫_ℝ := by
          simp [t₀, EuclideanSpace.inner_single_right]
        rw [h1, ← hQn, Q.inner_map_map]
      rw [hin]
      have hsplit : ⟪projFirst ξ - x₀, n⟫_ℝ =
          ⟪projFirst ξ - WithLp.toLp 2 (gridCapCenter τ), n⟫_ℝ +
            ⟪WithLp.toLp 2 (gridCapCenter τ) - x₀, n⟫_ℝ := by
        rw [← inner_add_left]; congr 1; abel
      rw [hsplit]
      have hcs : |⟪projFirst ξ - WithLp.toLp 2 (gridCapCenter τ), n⟫_ℝ| ≤
          (1 + Real.sqrt ((d' + 1 : ℕ) : ℝ)) * (K₀ : ℝ)⁻¹ := by
        calc |⟪projFirst ξ - WithLp.toLp 2 (gridCapCenter τ), n⟫_ℝ|
            ≤ ‖projFirst ξ - WithLp.toLp 2 (gridCapCenter τ)‖ * ‖n‖ := abs_real_inner_le_norm _ _
          _ = ‖projFirst ξ - WithLp.toLp 2 (gridCapCenter τ)‖ := by rw [hn, mul_one]
          _ ≤ (1 + Real.sqrt ((d' + 1 : ℕ) : ℝ)) * (K₀ : ℝ)⁻¹ := hξ_dist
      have hsum := (abs_add_le _ _).trans (add_le_add hcs (hT τ hτ))
      have h2le : 2 * (1 + Real.sqrt ((d' + 1 : ℕ) : ℝ)) ≤ 2 * ((d' : ℝ) + 2) := by linarith
      exact hsum.trans (by
        calc (1 + Real.sqrt ((d' + 1 : ℕ) : ℝ)) * (K₀ : ℝ)⁻¹ +
              (1 + Real.sqrt ((d' + 1 : ℕ) : ℝ)) * (K₀ : ℝ)⁻¹
            = 2 * (1 + Real.sqrt ((d' + 1 : ℕ) : ℝ)) * (K₀ : ℝ)⁻¹ := by ring
          _ ≤ 2 * ((d' : ℝ) + 2) * (K₀ : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right h2le (inv_nonneg.2 hK₀pos.le))
    -- Check membership in `paraboloidCapTol d' K₀ a_tol b_tol (k_of (π τ))`
    change paraboloidFreqMap (c_block (q_of (π τ))) 1 u ∈
      paraboloidCapTol d' K₀ a_tol b_tol (k_of (π τ))
    rw [mem_paraboloidCapTol_iff]
    refine ⟨fun j ↦ ?_, ?_⟩
    · simp only [paraboloidFreqMap_castSucc, inv_one, one_mul, hu_j j]
      have hdiff_j : |Q (projFirst ξ) (Fin.castSucc j) - c_rot τ (Fin.castSucc j)| ≤
          a_tol / (K₀ : ℝ) := by
        have h1 : |Q (projFirst ξ) (Fin.castSucc j) - c_rot τ (Fin.castSucc j)| ≤
            ‖Q (projFirst ξ) - c_rot τ‖ := by
          simpa [PiLp.sub_apply] using
            PiLp.norm_apply_le (Q (projFirst ξ) - c_rot τ) (Fin.castSucc j)
        have h2 : ‖Q (projFirst ξ) - c_rot τ‖ =
            ‖projFirst ξ - WithLp.toLp 2 (gridCapCenter τ)‖ := by
          simp only [c_rot, ← map_sub, Q.norm_map]
        rw [h2] at h1
        rw [div_eq_mul_inv]
        exact h1.trans (hξ_dist.trans (mul_le_mul_of_nonneg_right
          (by simp only [a_tol]; linarith) (inv_nonneg.2 hK₀pos.le)))
      -- Relate `c_rot τ (castSucc j) - c_block (q_of (π τ)) j` to cap `k_of (π τ) j`
      have hdiv_mod : (π τ j : ℤ) =
          (((q_of (π τ) j : ℕ) : ℤ) - (B_int : ℤ)) * (K₀ : ℤ) + ((k_of (π τ) j : ℕ) : ℤ) := by
        have hb := hm_bounds (π τ) hm_mem j
        have hnat : ((π τ j + (B_int : ℤ) * (K₀ : ℤ)).toNat) =
            K₀ * (((π τ j + (B_int : ℤ) * (K₀ : ℤ)).toNat) / K₀) +
              ((π τ j + (B_int : ℤ) * (K₀ : ℤ)).toNat) % K₀ :=
          (Nat.div_add_mod _ K₀).symm
        have hq_val : (q_of (π τ) j : ℕ) = ((π τ j + (B_int : ℤ) * (K₀ : ℤ)).toNat) / K₀ := by
          dsimp only [q_of]; rw [dite_eq_left hm_mem]
        have hk_val : (k_of (π τ) j : ℕ) = ((π τ j + (B_int : ℤ) * (K₀ : ℤ)).toNat) % K₀ := rfl
        rw [hq_val, hk_val]
        have hnn : 0 ≤ π τ j + (B_int : ℤ) * (K₀ : ℤ) := by omega
        have hint : π τ j + (B_int : ℤ) * (K₀ : ℤ) =
            (K₀ : ℤ) * (((π τ j + (B_int : ℤ) * (K₀ : ℤ)).toNat / K₀ : ℕ) : ℤ) +
              (((π τ j + (B_int : ℤ) * (K₀ : ℤ)).toNat % K₀ : ℕ) : ℤ) := by
          have := Int.toNat_of_nonneg hnn
          omega
        linarith
      have hfl_lo : ((π τ j : ℤ) : ℝ) / (K₀ : ℝ) ≤ c_rot τ (Fin.castSucc j) := by
        rw [div_le_iff₀ hK₀pos, mul_comm]
        exact Int.floor_le ((K₀ : ℝ) * c_rot τ (Fin.castSucc j))
      have hfl_hi : c_rot τ (Fin.castSucc j) < (((π τ j : ℤ) : ℝ) + 1) / (K₀ : ℝ) := by
        rw [lt_div_iff₀ hK₀pos, mul_comm]
        exact Int.lt_floor_add_one ((K₀ : ℝ) * c_rot τ (Fin.castSucc j))
      have hsub_lo : ((π τ j : ℤ) : ℝ) / (K₀ : ℝ) - c_block (q_of (π τ)) j =
          ((k_of (π τ) j : ℕ) : ℝ) / (K₀ : ℝ) := by
        have hreal : ((π τ j : ℤ) : ℝ) =
            c_block (q_of (π τ)) j * (K₀ : ℝ) + ((k_of (π τ) j : ℕ) : ℝ) := by
          simp only [c_block]; exact_mod_cast hdiv_mod
        rw [hreal]; field_simp [hK₀pos.ne']; ring
      have hsub_hi : (((π τ j : ℤ) : ℝ) + 1) / (K₀ : ℝ) - c_block (q_of (π τ)) j =
          ((((k_of (π τ) j : ℕ) + 1 : ℕ) : ℝ)) / (K₀ : ℝ) := by
        push_cast; rw [add_div, add_sub_right_comm, hsub_lo, ← add_div]
      rw [abs_le] at hdiff_j
      constructor <;> linarith
    · -- Height bound via `paraboloidFreqMap_height` and `liftOrthoLI_height`
      rw [paraboloidFreqMap_height, one_pow, inv_one, one_mul, hu_last]
      simp_rw [hu_j]
      have hht_eq : y (Fin.last (d' + 1)) - 2 * t₀ * Q (projFirst ξ) (Fin.last d') + t₀ ^ 2 -
            ∑ j : Fin d', (Q (projFirst ξ) (Fin.castSucc j)) ^ 2 =
          (ξ (Fin.last (d' + 1)) - ∑ i : Fin (d' + 1), (ξ (Fin.castSucc i)) ^ 2) +
            (Q (projFirst ξ) (Fin.last d') - t₀) ^ 2 := by
        have hQht := liftOrthoLI_height Q ξ
        change y (Fin.last (d' + 1)) - ∑ i : Fin (d' + 1), (y (Fin.castSucc i)) ^ 2 = _ at hQht
        rw [Fin.sum_univ_castSucc] at hQht
        simp only [y, Qlift, liftOrthoLI_castSucc] at hQht
        linarith
      rw [hht_eq]
      have hsq_slab : |(Q (projFirst ξ) (Fin.last d') - t₀) ^ 2| ≤
          4 * ((d' : ℝ) + 2) ^ 2 * ((K₀ : ℝ)⁻¹) ^ 2 := by
        rw [abs_of_nonneg (sq_nonneg _)]
        calc (Q (projFirst ξ) (Fin.last d') - t₀) ^ 2
            = |Q (projFirst ξ) (Fin.last d') - t₀| ^ 2 := (sq_abs _).symm
          _ ≤ (2 * ((d' : ℝ) + 2) * (K₀ : ℝ)⁻¹) ^ 2 :=
              sq_le_sq' (by linarith [abs_nonneg (Q (projFirst ξ) (Fin.last d') - t₀)]) hslab_ξ
          _ = 4 * ((d' : ℝ) + 2) ^ 2 * ((K₀ : ℝ)⁻¹) ^ 2 := by ring
      have hht_ξ : |ξ (Fin.last (d' + 1)) - ∑ i : Fin (d' + 1), (ξ (Fin.castSucc i)) ^ 2| ≤
          (3 * (d' : ℝ) + 5) * ((K₀ : ℝ)⁻¹) ^ 2 := by
        rw [← hb₀_eq]; exact hξ_tol.2
      calc |(ξ (Fin.last (d' + 1)) - ∑ i : Fin (d' + 1), (ξ (Fin.castSucc i)) ^ 2) +
              (Q (projFirst ξ) (Fin.last d') - t₀) ^ 2|
          ≤ |ξ (Fin.last (d' + 1)) - ∑ i : Fin (d' + 1), (ξ (Fin.castSucc i)) ^ 2| +
              |(Q (projFirst ξ) (Fin.last d') - t₀) ^ 2| := abs_add_le _ _
        _ ≤ b_tol * ((K₀ : ℝ)⁻¹) ^ 2 := by simp only [b_tol]; linarith
  -- Step 6: Global decoupling for each block `q` via `hasLpDecoupling_paraboloidCapTol` +
  -- shift in `ℝ^{d' + 1}` + cylindrical lift + parabolic shear + orthogonal lift
  let D_tol : ℝ≥0∞ :=
    ((Nat.ceil (2 * a_tol + 2) + Nat.ceil (Real.sqrt b_tol) + 2 : ℕ) : ℝ≥0∞) ^
      ((d' : ℝ) / 2) * D
  have hdec_tol : HasLpDecoupling Finset.univ
      (fun k : Fin d' → Fin K₀ ↦ fourierSupportedIn (paraboloidCapTol d' K₀ a_tol b_tol k))
      2 p D_tol volume :=
    hasLpDecoupling_paraboloidCapTol hK₀ ha_nn hb_ge1 hp1 hdec
  have hblock_dec : ∀ q : Fin d' → Fin (2 * B_int),
      HasLpDecoupling ((T.image π).filter fun m ↦ q_of m = q)
        (fun m ↦ fourierSupportedIn (V m)) 2 p D_tol volume := by
    intro q
    let S_q : (Fin d' → Fin K₀) → Set (EuclideanSpace ℝ (Fin (d' + 1))) :=
      fun k ↦ {u | paraboloidFreqMap (c_block q) 1 u ∈ paraboloidCapTol d' K₀ a_tol b_tol k}
    have hdec_Sq : HasLpDecoupling Finset.univ (fun k ↦ fourierSupportedIn (S_q k))
        2 p D_tol volume :=
      hasLpDecoupling_of_paraboloidFreqMap (c_block q) one_ne_zero id
        (Set.injOn_id _) (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ hξ ↦ hξ) two_ne_zero hdec_tol
    have hSq_closed : ∀ k ∈ (Finset.univ : Finset (Fin d' → Fin K₀)), IsClosed (S_q k) :=
      fun k _ ↦ (isClosed_paraboloidCapTol d' K₀ a_tol b_tol k).preimage
        (continuous_paraboloidFreqMap (c_block q) 1)
    have hdec_cyl := hasLpDecoupling_cylindricalLift Finset.univ hSq_closed hp2 hptop hdec_Sq
    -- Pull back along `paraboloidFreqMap c_shear 1` and `Qlift`, with injective `k_of` on block `q`
    have hk_inj : Set.InjOn k_of
        (((T.image π).filter fun m ↦ q_of m = q) : Set (Fin d' → ℤ)) := by
      intro m₁ hm₁ m₂ hm₂ heq
      have hm₁_mem : m₁ ∈ T.image π := (Finset.mem_filter.1 hm₁).1
      have hm₂_mem : m₂ ∈ T.image π := (Finset.mem_filter.1 hm₂).1
      have hq₁ : q_of m₁ = q := (Finset.mem_filter.1 hm₁).2
      have hq₂ : q_of m₂ = q := (Finset.mem_filter.1 hm₂).2
      ext j
      have hb1 := hm_bounds m₁ hm₁_mem j
      have hb2 := hm_bounds m₂ hm₂_mem j
      have hdiv : ((m₁ j + (B_int : ℤ) * (K₀ : ℤ)).toNat) / K₀ =
          ((m₂ j + (B_int : ℤ) * (K₀ : ℤ)).toNat) / K₀ := by
        have hq := congrArg Fin.val (congrFun (hq₁.trans hq₂.symm) j)
        dsimp only [q_of] at hq
        rw [dite_eq_left hm₁_mem, dite_eq_left hm₂_mem] at hq
        exact hq
      have hmod : ((m₁ j + (B_int : ℤ) * (K₀ : ℤ)).toNat) % K₀ =
          ((m₂ j + (B_int : ℤ) * (K₀ : ℤ)).toNat) % K₀ := by
        have hk := congrFun heq j
        simpa [k_of, Fin.ext_iff] using hk
      have h1 := Nat.div_add_mod ((m₁ j + (B_int : ℤ) * (K₀ : ℤ)).toNat) K₀
      have h2 := Nat.div_add_mod ((m₂ j + (B_int : ℤ) * (K₀ : ℤ)).toNat) K₀
      have hnat : (m₁ j + (B_int : ℤ) * (K₀ : ℤ)).toNat =
          (m₂ j + (B_int : ℤ) * (K₀ : ℤ)).toNat := by
        rw [← h1, ← h2, hdiv, hmod]
      have hnn1 : 0 ≤ m₁ j + (B_int : ℤ) * (K₀ : ℤ) := by linarith [hb1.1]
      have hnn2 : 0 ≤ m₂ j + (B_int : ℤ) * (K₀ : ℤ) := by linarith [hb2.1]
      have heq1 := Int.toNat_of_nonneg hnn1
      have heq2 := Int.toNat_of_nonneg hnn2
      omega
    let S_rot : (Fin d' → ℤ) → Set (EuclideanSpace ℝ (Fin (d' + 2))) :=
      fun m ↦ {y | dropPenult (paraboloidFreqMap c_shear 1 y) ∈ S_q (k_of m)}
    have hdec_shear : HasLpDecoupling ((T.image π).filter fun m ↦ q_of m = q)
        (fun m ↦ fourierSupportedIn (S_rot m)) 2 p D_tol volume :=
      hasLpDecoupling_of_paraboloidFreqMap c_shear one_ne_zero k_of hk_inj
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ hξ ↦ hξ) two_ne_zero hdec_cyl
    refine hasLpDecoupling_of_linearIsometryEquiv _ Qlift (fun m hm ξ hξ ↦ ?_) hdec_shear
    have hqm : q_of m = q := (Finset.mem_filter.1 hm).2
    simpa only [V, W, S_rot, S_q, Set.mem_ofPred_eq, hqm] using hξ
  -- Step 7: Combine blocks via `hasLpDecoupling_of_finset_partition` and fibers via
  -- `hasLpDecoupling_of_fiber_bound`, then localize via `localWeightedDecoupling_of_ball`
  have hdec_img := hasLpDecoupling_of_finset_partition hp1 q_of hblock_dec
  have hcard_q : Fintype.card (Fin d' → Fin (2 * B_int)) = (2 * (d' + 2)) ^ d' := by
    simp [B_int]
  rw [hcard_q] at hdec_img
  have hdec_U := hasLpDecoupling_of_fiber_bound π ((6 * d' + 9) ^ (d' + 1)) hfib_bd
    hU_sub_V hp1 hdec_img
  have hloc := localWeightedDecoupling_of_ball T zero_lt_one hRpos hE
    (fun τ _ ↦ isBounded_paraboloidCap hK₀ τ) hU_bdd (fun _ _ _ h ↦ h) hp2 hptop hdec_U c
  refine hloc.mono_const (le_of_eq ?_)
  simp only [narrowSlabConst_def, D_tol, a_tol, b_tol]
  ring

end NarrowSlabSucc

end

end MeasureTheory
