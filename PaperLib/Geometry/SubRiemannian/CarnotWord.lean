module

public import PaperLib.Analysis.HomogeneousGroup.Calculus
public import PaperLib.Geometry.SubRiemannian.CarnotHom
public import Mathlib.Analysis.Calculus.ContDiff.Basic

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Horizontal Flow Words, Forward–Backward Endpoint Maps, and Bounded Horizontal Generation

This module develops smooth horizontal word generation and multi-basis local diffeomorphism
stability in stratified Carnot groups (`CarnotGroup`):

1. **Signed horizontal steps and finite horizontal words**:
   `CarnotGroup.signedHorizontalStep`, `CarnotGroup.horizontalWord`,
   `CarnotGroup.forwardBackIdx`, `CarnotGroup.forwardBackScalars`,
   and `CarnotGroup.forwardBackEndpoint`, together with exact group identities, dilation scaling,
   and joint $C^\infty$ smoothness in canonical global coordinates.
2. **Bounded horizontal generation and multi-basis local diffeomorphism stability**:
   `CarnotGroup.HasBoundedHorizontalGeneration`,
   `CarnotGroup.exists_uniform_localDiffeo_of_hasBoundedHorizontalGeneration`,
   and global `M = 2 * dim G` bounded horizontal generation
   (`CarnotGroup.exists_bounded_horizontalWord`).
3. **Unconditional concrete models**: pure-proofs under standard Lean axioms of
   `CarnotGroup.hasBoundedHorizontalGeneration_euclidean` (`1 ≤ n`) and
   `CarnotGroup.hasBoundedHorizontalGeneration_heisenbergOne` on `HeisenbergGroupN 1`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology InnerProductSpace

namespace CarnotGroup

/-! ### 1. Signed Horizontal Steps, Horizontal Words, and Forward–Backward Endpoint Maps -/

section HorizontalWords

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]

/-- Signed horizontal step `δ_s(w) := horizontalEmbed (s • w)`. -/
noncomputable def signedHorizontalStep (s : ℝ)
    (w : EuclideanSpace ℝ (Fin (horDim G))) : G :=
  horizontalEmbed (s • w)

/-- Definitional unfolding of `CarnotGroup.signedHorizontalStep`. -/
theorem signedHorizontalStep_def (s : ℝ) (w : EuclideanSpace ℝ (Fin (horDim G))) :
    signedHorizontalStep s w = horizontalEmbed (s • w) := rfl

@[simp, grind =]
theorem signedHorizontalStep_zero_left (w : EuclideanSpace ℝ (Fin (horDim G))) :
    signedHorizontalStep (0 : ℝ) w = (1 : G) := by simp [signedHorizontalStep_def]

@[simp, grind =]
theorem signedHorizontalStep_zero_right (s : ℝ) :
    signedHorizontalStep s (0 : EuclideanSpace ℝ (Fin (horDim G))) = (1 : G) := by
  simp [signedHorizontalStep_def]

@[simp, grind =]
theorem signedHorizontalStep_one_left (w : EuclideanSpace ℝ (Fin (horDim G))) :
    signedHorizontalStep (1 : ℝ) w = horizontalEmbed w := by simp [signedHorizontalStep_def]

@[simp, grind =]
theorem signedHorizontalStep_inv (s : ℝ) (w : EuclideanSpace ℝ (Fin (horDim G))) :
    (signedHorizontalStep s w)⁻¹ = signedHorizontalStep (-s) w := by
  rw [signedHorizontalStep_def, signedHorizontalStep_def, neg_smul, horizontalEmbed_neg]

theorem signedHorizontalStep_add (a b : ℝ) (w : EuclideanSpace ℝ (Fin (horDim G))) :
    signedHorizontalStep (a + b) w = signedHorizontalStep a w * signedHorizontalStep b w :=
  horizontalEmbed_add_smul a b w

@[simp, grind =]
theorem homNorm_signedHorizontalStep (s : ℝ) (w : EuclideanSpace ℝ (Fin (horDim G))) :
    homNorm (signedHorizontalStep s w) = |s| * ‖w‖ := by
  rw [signedHorizontalStep_def, homNorm_horizontalEmbed, norm_smul, Real.norm_eq_abs]

@[simp, grind =]
theorem piOne_signedHorizontalStep (s : ℝ) (w : EuclideanSpace ℝ (Fin (horDim G))) :
    piOne (signedHorizontalStep s w) = s • w := by
  rw [signedHorizontalStep_def, piOne_horizontalEmbed]

theorem dilation_signedHorizontalStep {r : ℝ} (hr : 0 ≤ r) (s : ℝ)
    (w : EuclideanSpace ℝ (Fin (horDim G))) :
    HomogeneousGroup.dilation r (signedHorizontalStep s w) = signedHorizontalStep (r * s) w := by
  rw [signedHorizontalStep_def, signedHorizontalStep_def, mul_smul, horizontalEmbed_smul hr]

/-- Smoothness of `(s, w) ↦ coords (signedHorizontalStep s w)`. -/
theorem contDiff_coords_signedHorizontalStep :
    ContDiff ℝ ⊤ (fun p : ℝ × EuclideanSpace ℝ (Fin (horDim G)) ↦
      HomogeneousGroup.coords (signedHorizontalStep p.1 p.2)) :=
  contDiff_coords_horizontalEmbed.comp (contDiff_fst.smul contDiff_snd)

/-- Finite product `δ_{s_0}(u_0) ⋯ δ_{s_{M-1}}(u_{M-1})` of `M` signed horizontal steps in `G`. -/
noncomputable def horizontalWord {M : ℕ}
    (u : Fin M → EuclideanSpace ℝ (Fin (horDim G))) (s : Fin M → ℝ) : G :=
  (List.ofFn fun k : Fin M ↦ signedHorizontalStep (s k) (u k)).prod

/-- Definitional unfolding of `CarnotGroup.horizontalWord`. -/
theorem horizontalWord_def {M : ℕ}
    (u : Fin M → EuclideanSpace ℝ (Fin (horDim G))) (s : Fin M → ℝ) :
    horizontalWord u s =
      (List.ofFn fun k : Fin M ↦ signedHorizontalStep (s k) (u k)).prod := rfl

@[simp, grind =]
theorem horizontalWord_zero_len (u : Fin 0 → EuclideanSpace ℝ (Fin (horDim G)))
    (s : Fin 0 → ℝ) : horizontalWord u s = (1 : G) := by simp [horizontalWord_def]

@[simp, grind =]
theorem horizontalWord_zero_scalars {M : ℕ}
    (u : Fin M → EuclideanSpace ℝ (Fin (horDim G))) :
    horizontalWord u (0 : Fin M → ℝ) = (1 : G) := by
  rw [horizontalWord_def]
  induction M with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, Pi.zero_apply, signedHorizontalStep_zero_left, one_mul]
    exact ih (fun k ↦ u k.succ)

theorem horizontalWord_succ {M : ℕ}
    (u : Fin (M + 1) → EuclideanSpace ℝ (Fin (horDim G))) (s : Fin (M + 1) → ℝ) :
    horizontalWord u s =
      signedHorizontalStep (s 0) (u 0) *
        horizontalWord (fun k ↦ u k.succ) (fun k ↦ s k.succ) := by
  simp [horizontalWord_def, List.ofFn_succ]

theorem dilation_horizontalWord {M : ℕ} {r : ℝ} (hr : 0 < r)
    (u : Fin M → EuclideanSpace ℝ (Fin (horDim G))) (s : Fin M → ℝ) :
    HomogeneousGroup.dilation r (horizontalWord u s) = horizontalWord u (r • s) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [horizontalWord_succ, horizontalWord_succ, HomogeneousGroup.dilation_mul hr,
      dilation_signedHorizontalStep hr.le, ih]; rfl

/-- Triangle-inequality bound on the homogeneous norm of a finite `horizontalWord`. -/
theorem homNorm_horizontalWord_le {M : ℕ}
    (u : Fin M → EuclideanSpace ℝ (Fin (horDim G))) (s : Fin M → ℝ) :
    homNorm (horizontalWord u s) ≤ ∑ k : Fin M, |s k| * ‖u k‖ := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [horizontalWord_succ, Fin.sum_univ_succ]
    calc homNorm (signedHorizontalStep (s 0) (u 0) *
          horizontalWord (fun k ↦ u k.succ) (fun k ↦ s k.succ))
      _ ≤ homNorm (signedHorizontalStep (s 0) (u 0)) +
            homNorm (horizontalWord (fun k ↦ u k.succ) (fun k ↦ s k.succ)) := homNorm_mul_le _ _
      _ ≤ |s 0| * ‖u 0‖ + ∑ k : Fin m, |s k.succ| * ‖u k.succ‖ := by
          rw [homNorm_signedHorizontalStep]; exact add_le_add_right (ih _ _) _

/-- Joint $C^\infty$ smoothness of `(u, s) ↦ coords (horizontalWord u s)`. -/
theorem contDiff_coords_horizontalWord (M : ℕ) :
    ContDiff ℝ ⊤ (fun p : (Fin M → EuclideanSpace ℝ (Fin (horDim G))) × (Fin M → ℝ) ↦
      HomogeneousGroup.coords (horizontalWord p.1 p.2)) := by
  induction M with
  | zero =>
    have heq : (fun p : (Fin 0 → EuclideanSpace ℝ (Fin (horDim G))) × (Fin 0 → ℝ) ↦
        HomogeneousGroup.coords (horizontalWord p.1 p.2)) = fun _ ↦ 0 := by ext p i; simp
    rw [heq]; exact contDiff_const
  | succ m ih =>
    have heq : (fun p : (Fin (m + 1) → EuclideanSpace ℝ (Fin (horDim G))) × (Fin (m + 1) → ℝ) ↦
        HomogeneousGroup.coords (horizontalWord p.1 p.2)) =
      fun p ↦ HomogeneousGroup.mulCoords
        (HomogeneousGroup.coords (signedHorizontalStep (p.2 0) (p.1 0)))
        (HomogeneousGroup.coords (horizontalWord (fun k ↦ p.1 k.succ) (fun k ↦ p.2 k.succ))) := by
      ext p i; rw [horizontalWord_succ, ← HomogeneousGroup.mulCoords_coords]
    rw [heq]
    let g1 : ((Fin (m + 1) → EuclideanSpace ℝ (Fin (horDim G))) × (Fin (m + 1) → ℝ)) →
        (ℝ × EuclideanSpace ℝ (Fin (horDim G))) := fun p ↦ (p.2 0, p.1 0)
    have hg1 : ContDiff ℝ ⊤ g1 :=
      ((contDiff_apply ℝ _ (0 : Fin (m + 1))).comp contDiff_snd).prodMk
        ((contDiff_apply ℝ _ (0 : Fin (m + 1))).comp contDiff_fst)
    let g2 : ((Fin (m + 1) → EuclideanSpace ℝ (Fin (horDim G))) × (Fin (m + 1) → ℝ)) →
        ((Fin m → EuclideanSpace ℝ (Fin (horDim G))) × (Fin m → ℝ)) :=
      fun p ↦ ((fun k ↦ p.1 k.succ), (fun k ↦ p.2 k.succ))
    have hg2 : ContDiff ℝ ⊤ g2 :=
      (contDiff_pi.mpr fun k ↦ (contDiff_apply ℝ _ k.succ).comp contDiff_fst).prodMk
        (contDiff_pi.mpr fun k ↦ (contDiff_apply ℝ _ k.succ).comp contDiff_snd)
    exact HomogeneousGroup.contDiff_mulCoords.comp
      (((contDiff_coords_signedHorizontalStep (G := G)).comp hg1).prodMk (ih.comp hg2))

/-- Combined index tuple of length `2 * dim G` concatenating `idx` with its reversal. -/
def forwardBackIdx (idx : Fin (HomogeneousGroup.dim G) → Fin (horDim G)) :
    Fin (2 * HomogeneousGroup.dim G) → Fin (horDim G) := fun k ↦
  if hk : k.val < HomogeneousGroup.dim G then idx ⟨k.val, hk⟩
  else idx ⟨2 * HomogeneousGroup.dim G - 1 - k.val, by omega⟩

/-- Combined scalar tuple of length `2 * dim G` concatenating `s` with `-sHat ∘ rev`. -/
def forwardBackScalars (s sHat : Fin (HomogeneousGroup.dim G) → ℝ) :
    Fin (2 * HomogeneousGroup.dim G) → ℝ := fun k ↦
  if hk : k.val < HomogeneousGroup.dim G then s ⟨k.val, hk⟩
  else -sHat ⟨2 * HomogeneousGroup.dim G - 1 - k.val, by omega⟩

/-- Forward–backward horizontal endpoint map as a single `2 * dim G` horizontal word. -/
noncomputable def forwardBackEndpoint
    (idx : Fin (HomogeneousGroup.dim G) → Fin (horDim G))
    (sHat : Fin (HomogeneousGroup.dim G) → ℝ)
    (w : Fin (horDim G) → EuclideanSpace ℝ (Fin (horDim G)))
    (s : Fin (HomogeneousGroup.dim G) → ℝ) : G :=
  horizontalWord (fun k ↦ w (forwardBackIdx idx k)) (forwardBackScalars s sHat)

/-- Definitional unfolding of `CarnotGroup.forwardBackEndpoint`. -/
theorem forwardBackEndpoint_def
    (idx : Fin (HomogeneousGroup.dim G) → Fin (horDim G))
    (sHat : Fin (HomogeneousGroup.dim G) → ℝ)
    (w : Fin (horDim G) → EuclideanSpace ℝ (Fin (horDim G)))
    (s : Fin (HomogeneousGroup.dim G) → ℝ) :
    forwardBackEndpoint idx sHat w s =
      horizontalWord (fun k ↦ w (forwardBackIdx idx k)) (forwardBackScalars s sHat) := rfl

/-- Product factorization of `forwardBackEndpoint` into `forward(s) * forward(sHat)⁻¹`. -/
theorem forwardBackEndpoint_eq_mul_inv
    (idx : Fin (HomogeneousGroup.dim G) → Fin (horDim G))
    (sHat : Fin (HomogeneousGroup.dim G) → ℝ)
    (w : Fin (horDim G) → EuclideanSpace ℝ (Fin (horDim G)))
    (s : Fin (HomogeneousGroup.dim G) → ℝ) :
    forwardBackEndpoint idx sHat w s =
      horizontalWord (fun k ↦ w (idx k)) s * (horizontalWord (fun k ↦ w (idx k)) sHat)⁻¹ := by
  let n := HomogeneousGroup.dim G
  have hsplit : List.ofFn (fun k : Fin (2 * n) ↦
      signedHorizontalStep (forwardBackScalars s sHat k) (w (forwardBackIdx idx k))) =
    List.ofFn (fun k : Fin n ↦ signedHorizontalStep (s k) (w (idx k))) ++
      ((List.ofFn (fun k : Fin n ↦ signedHorizontalStep (sHat k) (w (idx k)))).map
        (fun x ↦ x⁻¹)).reverse := by
    apply List.ext_getElem
    · simp; omega
    · intro k hk1 _
      have hk_bound : k < 2 * HomogeneousGroup.dim G := by simpa [n] using hk1
      rw [List.getElem_ofFn]
      by_cases hk : k < HomogeneousGroup.dim G
      · rw [List.getElem_append_left (by simp [n, hk]), List.getElem_ofFn]
        simp [forwardBackScalars, forwardBackIdx, hk]
      · rw [List.getElem_append_right (by simp [n]; omega)]
        simp only [List.getElem_reverse, List.length_map, List.length_ofFn, List.getElem_map,
          List.getElem_ofFn, signedHorizontalStep_inv, forwardBackScalars, forwardBackIdx, hk,
          ↓reduceDIte]
        have hfin : (⟨2 * HomogeneousGroup.dim G - 1 - k, by omega⟩ :
            Fin (HomogeneousGroup.dim G)) = ⟨n - 1 - (k - n), by dsimp [n]; omega⟩ := by
          ext; dsimp [n]; omega
        simp [hfin]
  rw [forwardBackEndpoint_def, horizontalWord_def, hsplit, List.prod_append,
    ← List.prod_inv_reverse, ← horizontalWord_def, ← horizontalWord_def]

@[simp, grind =]
theorem forwardBackEndpoint_self
    (idx : Fin (HomogeneousGroup.dim G) → Fin (horDim G))
    (sHat : Fin (HomogeneousGroup.dim G) → ℝ)
    (w : Fin (horDim G) → EuclideanSpace ℝ (Fin (horDim G))) :
    forwardBackEndpoint idx sHat w sHat = 1 := by
  rw [forwardBackEndpoint_eq_mul_inv, mul_inv_cancel]

theorem dilation_forwardBackEndpoint {r : ℝ} (hr : 0 < r)
    (idx : Fin (HomogeneousGroup.dim G) → Fin (horDim G))
    (sHat : Fin (HomogeneousGroup.dim G) → ℝ)
    (w : Fin (horDim G) → EuclideanSpace ℝ (Fin (horDim G)))
    (s : Fin (HomogeneousGroup.dim G) → ℝ) :
    HomogeneousGroup.dilation r (forwardBackEndpoint idx sHat w s) =
      horizontalWord (fun k ↦ w (forwardBackIdx idx k)) (r • forwardBackScalars s sHat) :=
  dilation_horizontalWord hr _ _

/-- Joint $C^\infty$ smoothness of `(w, s) ↦ coords (forwardBackEndpoint idx sHat w s)`. -/
theorem contDiff_coords_forwardBackEndpoint
    (idx : Fin (HomogeneousGroup.dim G) → Fin (horDim G))
    (sHat : Fin (HomogeneousGroup.dim G) → ℝ) :
    ContDiff ℝ ⊤
      (fun p : (Fin (horDim G) → EuclideanSpace ℝ (Fin (horDim G))) ×
          (Fin (HomogeneousGroup.dim G) → ℝ) ↦
        HomogeneousGroup.coords (forwardBackEndpoint idx sHat p.1 p.2)) := by
  let ψ : ((Fin (horDim G) → EuclideanSpace ℝ (Fin (horDim G))) ×
      (Fin (HomogeneousGroup.dim G) → ℝ)) →
      ((Fin (2 * HomogeneousGroup.dim G) → EuclideanSpace ℝ (Fin (horDim G))) ×
        (Fin (2 * HomogeneousGroup.dim G) → ℝ)) :=
    fun p ↦ ((fun k ↦ p.1 (forwardBackIdx idx k)), forwardBackScalars p.2 sHat)
  have hψ : ContDiff ℝ ⊤ ψ := by
    refine (contDiff_pi.mpr fun k ↦ (contDiff_apply ℝ _ (forwardBackIdx idx k)).comp
      contDiff_fst).prodMk (contDiff_pi.mpr fun k ↦ ?_)
    by_cases hk : k.val < HomogeneousGroup.dim G
    · let j : Fin (HomogeneousGroup.dim G) := ⟨k.val, hk⟩
      have heq : (fun p : (Fin (horDim G) → EuclideanSpace ℝ (Fin (horDim G))) ×
          (Fin (HomogeneousGroup.dim G) → ℝ) ↦ forwardBackScalars p.2 sHat k) =
          fun p ↦ p.2 j := funext fun _ ↦ dite_eq_left hk
      rw [heq]; exact (contDiff_apply ℝ _ j).comp contDiff_snd
    · have heq : (fun p : (Fin (horDim G) → EuclideanSpace ℝ (Fin (horDim G))) ×
          (Fin (HomogeneousGroup.dim G) → ℝ) ↦ forwardBackScalars p.2 sHat k) =
          fun _ ↦ -sHat ⟨2 * HomogeneousGroup.dim G - 1 - k.val, by omega⟩ :=
        funext fun _ ↦ dite_eq_right hk
      rw [heq]; exact contDiff_const
  exact (contDiff_coords_horizontalWord (G := G) (2 * HomogeneousGroup.dim G)).comp hψ

variable (G) in
/-- **Bounded horizontal generation** (smooth Chow–Rashevskii submersion property at `1`) for a
Carnot group `G`. -/
def HasBoundedHorizontalGeneration : Prop :=
  ∀ v : Fin (horDim G) → EuclideanSpace ℝ (Fin (horDim G)),
    LinearIndependent ℝ v →
      ∃ (idx : Fin (HomogeneousGroup.dim G) → Fin (horDim G))
        (sHat : Fin (HomogeneousGroup.dim G) → ℝ)
        (L : (Fin (HomogeneousGroup.dim G) → ℝ) ≃L[ℝ] (Fin (HomogeneousGroup.dim G) → ℝ)),
        (∀ i, sHat i ∈ Ioo (0 : ℝ) 1) ∧
          HasFDerivAt (fun s ↦ HomogeneousGroup.coords (forwardBackEndpoint idx sHat v s))
            (L : (Fin (HomogeneousGroup.dim G) → ℝ) →L[ℝ]
              (Fin (HomogeneousGroup.dim G) → ℝ)) sHat

/-- Definitional unfolding of `CarnotGroup.HasBoundedHorizontalGeneration`. -/
theorem hasBoundedHorizontalGeneration_def :
    HasBoundedHorizontalGeneration G =
      ∀ v : Fin (horDim G) → EuclideanSpace ℝ (Fin (horDim G)),
        LinearIndependent ℝ v →
          ∃ (idx : Fin (HomogeneousGroup.dim G) → Fin (horDim G))
            (sHat : Fin (HomogeneousGroup.dim G) → ℝ)
            (L : (Fin (HomogeneousGroup.dim G) → ℝ) ≃L[ℝ] (Fin (HomogeneousGroup.dim G) → ℝ)),
            (∀ i, sHat i ∈ Ioo (0 : ℝ) 1) ∧
              HasFDerivAt (fun s ↦ HomogeneousGroup.coords (forwardBackEndpoint idx sHat v s))
                (L : (Fin (HomogeneousGroup.dim G) → ℝ) →L[ℝ]
                  (Fin (HomogeneousGroup.dim G) → ℝ)) sHat := rfl

@[simp, grind =]
theorem hasBoundedHorizontalGeneration_iff :
    HasBoundedHorizontalGeneration G ↔
      ∀ v : Fin (horDim G) → EuclideanSpace ℝ (Fin (horDim G)),
        LinearIndependent ℝ v →
          ∃ (idx : Fin (HomogeneousGroup.dim G) → Fin (horDim G))
            (sHat : Fin (HomogeneousGroup.dim G) → ℝ)
            (L : (Fin (HomogeneousGroup.dim G) → ℝ) ≃L[ℝ] (Fin (HomogeneousGroup.dim G) → ℝ)),
            (∀ i, sHat i ∈ Ioo (0 : ℝ) 1) ∧
              HasFDerivAt (fun s ↦ HomogeneousGroup.coords (forwardBackEndpoint idx sHat v s))
                (L : (Fin (HomogeneousGroup.dim G) → ℝ) →L[ℝ]
                  (Fin (HomogeneousGroup.dim G) → ℝ)) sHat := Iff.rfl

private theorem openPartialHomeomorph_symm_lipschitzOnWith {E : Type*} [MetricSpace E]
    (e₀ : OpenPartialHomeomorph E E) {f : E → E} {U : Set E} {K : ℝ≥0}
    (hsrc : e₀.source = U) (hcoe : (e₀ : E → E) = f)
    (hanti : AntilipschitzWith K (U.domRestrict f)) :
    LipschitzOnWith K e₀.symm e₀.target :=
  LipschitzOnWith.of_dist_le_mul fun u₁ hu₁ u₂ hu₂ ↦ by
    have hs₁ : e₀.symm u₁ ∈ U := hsrc ▸ e₀.map_target hu₁
    have hs₂ : e₀.symm u₂ ∈ U := hsrc ▸ e₀.map_target hu₂
    have hle := hanti.le_mul_dist ⟨e₀.symm u₁, hs₁⟩ ⟨e₀.symm u₂, hs₂⟩
    have hr₁ : f (e₀.symm u₁) = u₁ := hcoe ▸ e₀.right_inv hu₁
    have hr₂ : f (e₀.symm u₂) = u₂ := hcoe ▸ e₀.right_inv hu₂
    rwa [Subtype.dist_eq, show dist (U.domRestrict f ⟨e₀.symm u₁, hs₁⟩)
      (U.domRestrict f ⟨e₀.symm u₂, hs₂⟩) = dist u₁ u₂ by
      change dist (f (e₀.symm u₁)) (f (e₀.symm u₂)) = dist u₁ u₂; rw [hr₁, hr₂]] at hle

/-- Construct the `OpenPartialHomeomorph` on `ball sHat r₀` from `ApproximatesLinearOn`. -/
private theorem openPartialHomeomorph_of_approx {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L : E ≃L[ℝ] E) {f : E → E} {sHat : E} {r₀ : ℝ} {c : ℝ≥0}
    (hr₀ : 0 < r₀) (hf_zero : f sHat = 0) (hc_lt : c < ‖(L.symm : E →L[ℝ] E)‖₊⁻¹)
    (hf_approx : ApproximatesLinearOn f (L : E →L[ℝ] E) (ball sHat r₀) c) :
    ∃ e₀ : OpenPartialHomeomorph E E,
      e₀.source = ball sHat r₀ ∧ (∀ s, e₀ s = f s) ∧
      e₀ sHat = 0 ∧ sHat ∈ e₀.source ∧
      ball (0 : E) ((((‖(L.symm : E →L[ℝ] E)‖₊⁻¹ - c : ℝ≥0) : ℝ)) * (r₀ / 2)) ⊆ e₀.target ∧
      LipschitzOnWith (‖(L.symm : E →L[ℝ] E)‖₊⁻¹ - c)⁻¹ e₀.symm e₀.target := by
  have hc_or : Subsingleton E ∨ c < ‖(L.symm : E →L[ℝ] E)‖₊⁻¹ := Or.inr hc_lt
  have hanti : AntilipschitzWith (‖(L.symm : E →L[ℝ] E)‖₊⁻¹ - c)⁻¹
      ((ball sHat r₀).domRestrict f) :=
    ApproximatesLinearOn.antilipschitzWith (f' := L) hf_approx hc_or
  have hcb : closedBall (f sHat) ((↑‖(L.symm : E →L[ℝ] E)‖₊⁻¹ - ↑c) * (r₀ / 2)) ⊆
      (ApproximatesLinearOn.toOpenPartialHomeomorph (f' := L) f (ball sHat r₀) hf_approx hc_or
        isOpen_ball).target :=
    ApproximatesLinearOn.closedBall_subset_target (f' := L) hf_approx hc_or isOpen_ball
      (half_pos hr₀).le (closedBall_subset_ball (half_lt_self hr₀))
  have hsrc := ApproximatesLinearOn.toOpenPartialHomeomorph_source (f' := L) f (ball sHat r₀)
    hf_approx hc_or isOpen_ball
  have hcoe := ApproximatesLinearOn.toOpenPartialHomeomorph_coe (f' := L) f (ball sHat r₀)
    hf_approx hc_or isOpen_ball
  generalize ApproximatesLinearOn.toOpenPartialHomeomorph (f' := L) f (ball sHat r₀) hf_approx
    hc_or isOpen_ball = e₀ at hcb hsrc hcoe
  refine ⟨e₀, hsrc, fun s ↦ congrFun hcoe s, (congrFun hcoe sHat).trans hf_zero,
    hsrc.symm ▸ mem_ball_self hr₀, fun y hy ↦ hcb ?_,
    openPartialHomeomorph_symm_lipschitzOnWith e₀ hsrc hcoe hanti⟩
  rw [hf_zero, ← NNReal.coe_sub hc_lt.le]
  exact ball_subset_closedBall hy

/-- Finite-dimensional parametric local diffeomorphism stability via `ApproximatesLinearOn`. -/
private theorem exists_finDim_openPartialHomeomorph {P E : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {F : P × E → E} (hF_smooth : ContDiff ℝ ⊤ F) {p₀ : P} {sHat : E}
    (hF_zero : ∀ p, F (p, sHat) = 0) {L : E ≃L[ℝ] E}
    (hL_fderiv : HasFDerivAt (fun s ↦ F (p₀, s)) (L : E →L[ℝ] E) sHat) :
    ∃ (δ₁ : ℝ) (K_inv : ℝ≥0), 0 < δ₁ ∧
      ∀ (r₀ : ℝ), 0 < r₀ → r₀ ≤ δ₁ / 2 →
      ∃ r_tar : ℝ, 0 < r_tar ∧
        ∀ p : P, dist p p₀ ≤ min 1 (δ₁ / 2) →
          ∃ e₀ : OpenPartialHomeomorph E E,
            e₀.source = ball sHat r₀ ∧ (∀ s, e₀ s = F (p, s)) ∧
            e₀ sHat = 0 ∧ sHat ∈ e₀.source ∧ ball (0 : E) r_tar ⊆ e₀.target ∧
            LipschitzOnWith K_inv e₀.symm e₀.target := by
  obtain ⟨x_ne, hx_ne⟩ := exists_ne (0 : E)
  have hN_pos : 0 < ‖(L.symm : E →L[ℝ] E)‖₊ := by
    rw [pos_iff_ne_zero]; intro h0
    have h1 := L.apply_symm_apply x_ne
    have h2 : L.symm x_ne = 0 := DFunLike.congr_fun (nnNorm_eq_zero.mp h0) x_ne
    rw [h2, map_zero] at h1; exact hx_ne h1.symm
  have hc_lt : ‖(L.symm : E →L[ℝ] E)‖₊⁻¹ / 2 < ‖(L.symm : E →L[ℝ] E)‖₊⁻¹ :=
    NNReal.half_lt_self (inv_pos.mpr hN_pos).ne'
  have hc_pos : (0 : ℝ) < ((‖(L.symm : E →L[ℝ] E)‖₊⁻¹ / 2 : ℝ≥0) : ℝ) := by
    exact_mod_cast half_pos (inv_pos.mpr hN_pos)
  have hF_diff : Differentiable ℝ F := hF_smooth.differentiable (by simp)
  have hdFs_has : ∀ p s,
      HasFDerivAt (fun s' ↦ F (p, s')) ((fderiv ℝ F (p, s)).comp (.inr ℝ P E)) s := fun p s ↦
    (hF_diff (p, s)).hasFDerivAt.comp s (hasFDerivAt_prodMk_right p s)
  have hdFs_cont : Continuous (fun q : P × E ↦ (fderiv ℝ F q).comp (.inr ℝ P E)) := by
    rw [continuous_clm_apply]; intro y
    have heval : (fun q : P × E ↦ ((fderiv ℝ F q).comp (.inr ℝ P E)) y) =
        fun q ↦ fderiv ℝ F q ((0, y)) := funext fun _ ↦ rfl
    rw [heval]
    exact (hF_smooth.continuous_fderiv_apply (by simp)).comp
      (continuous_id.prodMk (continuous_const (y := ((0 : P), y))))
  have hdFs_p₀ : (fderiv ℝ F (p₀, sHat)).comp (.inr ℝ P E) = (L : E →L[ℝ] E) :=
    (hdFs_has p₀ sHat).unique hL_fderiv
  have hopen_c : IsOpen {q : P × E |
      ‖(fderiv ℝ F q).comp (.inr ℝ P E) - (L : E →L[ℝ] E)‖ <
        ((‖(L.symm : E →L[ℝ] E)‖₊⁻¹ / 2 : ℝ≥0) : ℝ)} :=
    isOpen_lt ((hdFs_cont.sub (continuous_const (y := (L : E →L[ℝ] E)))).norm)
      (continuous_const (y := ((‖(L.symm : E →L[ℝ] E)‖₊⁻¹ / 2 : ℝ≥0) : ℝ)))
  obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := Metric.isOpen_iff.mp hopen_c (p₀, sHat) (by
    change ‖(fderiv ℝ F (p₀, sHat)).comp (.inr ℝ P E) - (L : E →L[ℝ] E)‖ < _
    rw [hdFs_p₀, sub_self, norm_zero]; exact hc_pos)
  refine ⟨δ₁, (‖(L.symm : E →L[ℝ] E)‖₊⁻¹ - ‖(L.symm : E →L[ℝ] E)‖₊⁻¹ / 2)⁻¹, hδ₁_pos,
    fun r₀ hr₀ hr₀_le ↦
      ⟨(((‖(L.symm : E →L[ℝ] E)‖₊⁻¹ - ‖(L.symm : E →L[ℝ] E)‖₊⁻¹ / 2 : ℝ≥0) : ℝ)) * (r₀ / 2),
        mul_pos (by exact_mod_cast tsub_pos_iff_lt.mpr hc_lt) (half_pos hr₀), fun p hp ↦ ?_⟩⟩
  refine openPartialHomeomorph_of_approx L hr₀ (hF_zero p) hc_lt (fun s₁ hs₁ s₂ hs₂ ↦ ?_)
  have hg_diff : ∀ s ∈ ball sHat r₀,
      DifferentiableAt ℝ (fun s' ↦ F (p, s') - L s') s := fun s _ ↦
    (hdFs_has p s).differentiableAt.sub (L : E →L[ℝ] E).differentiableAt
  have hg_fderiv : ∀ s ∈ ball sHat r₀,
      ‖fderiv ℝ (fun s' ↦ F (p, s') - L s') s‖ ≤
        ((‖(L.symm : E →L[ℝ] E)‖₊⁻¹ / 2 : ℝ≥0) : ℝ) := fun s hs ↦ by
    have hfd : fderiv ℝ (fun s' ↦ F (p, s') - L s') s =
        (fderiv ℝ F (p, s)).comp (.inr ℝ P E) - (L : E →L[ℝ] E) :=
      ((hdFs_has p s).sub (L : E →L[ℝ] E).hasFDerivAt).fderiv
    rw [hfd]
    have hs_lt : dist s sHat < δ₁ :=
      ((mem_ball.mp hs).trans_le hr₀_le).trans (half_lt_self hδ₁_pos)
    have hp_lt : dist p p₀ < δ₁ :=
      hp.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₁_pos))
    exact le_of_lt (hδ₁_ball (mem_ball.mpr (by rw [Prod.dist_eq]; exact max_lt hp_lt hs_lt)))
  have hmvt := (convex_ball sHat r₀).norm_image_sub_le_of_norm_fderiv_le
    hg_diff hg_fderiv hs₂ hs₁
  have hsub_eq : (F (p, s₁) - L s₁) - (F (p, s₂) - L s₂) =
      F (p, s₁) - F (p, s₂) - (L : E →L[ℝ] E) (s₁ - s₂) := by
    change (F (p, s₁) - (L : E →L[ℝ] E) s₁) - (F (p, s₂) - (L : E →L[ℝ] E) s₂) = _
    rw [map_sub]; abel
  rwa [hsub_eq] at hmvt

/-- **Local diffeomorphism and uniform multi-basis stability** deduced from
`HasBoundedHorizontalGeneration`. -/
theorem exists_uniform_localDiffeo_of_hasBoundedHorizontalGeneration
    (hgen : HasBoundedHorizontalGeneration G)
    {v : Fin (horDim G) → EuclideanSpace ℝ (Fin (horDim G))} (hv : LinearIndependent ℝ v) :
    ∃ (idx : Fin (HomogeneousGroup.dim G) → Fin (horDim G))
      (sHat : Fin (HomogeneousGroup.dim G) → ℝ)
      (r₀ ξ₀ σ₀ ζ : ℝ) (K_inv : ℝ≥0),
      0 < r₀ ∧ 0 < ξ₀ ∧ ξ₀ ≤ 1 / 10 ∧ 0 < σ₀ ∧ σ₀ ≤ 1 ∧ 0 < ζ ∧ ζ ≤ 1 ∧
      closedBall sHat r₀ ⊆ Set.pi univ (fun _ ↦ Ioo ξ₀ 1) ∧
      ∀ w : Fin (horDim G) → EuclideanSpace ℝ (Fin (horDim G)),
        (∀ l, ‖w l - v l‖ ≤ σ₀) →
          ∃ e : OpenPartialHomeomorph (Fin (HomogeneousGroup.dim G) → ℝ) G,
            e.source = ball sHat r₀ ∧
            (∀ s, e s = forwardBackEndpoint idx sHat w s) ∧
            e sHat = 1 ∧ sHat ∈ e.source ∧
            ball (1 : G) ζ ⊆ e.target ∧
            LipschitzOnWith K_inv (e.symm ∘ HomogeneousGroup.coords.symm)
              (HomogeneousGroup.coords '' e.target) := by
  obtain ⟨idx, sHat, L, hsHat, hL_fderiv⟩ := hgen v hv
  have hdim_pos : 0 < HomogeneousGroup.dim G := HomogeneousGroup.dim_pos (G := G)
  have hnt : Nontrivial (Fin (HomogeneousGroup.dim G) → ℝ) :=
    ⟨0, fun _ ↦ 1, fun h ↦ zero_ne_one (congrFun h ⟨0, hdim_pos⟩)⟩
  obtain ⟨δ₁, K_inv, hδ₁_pos, hfin⟩ :=
    @exists_finDim_openPartialHomeomorph _ _ _ _ _ _ _ hnt _
      (contDiff_coords_forwardBackEndpoint (G := G) idx sHat) v sHat (fun _ ↦ by simp) L hL_fderiv
  let i0 : Fin (HomogeneousGroup.dim G) := ⟨0, hdim_pos⟩
  have hsHat_min_pos : 0 < Finset.univ.inf' ⟨i0, Finset.mem_univ i0⟩ sHat :=
    (Finset.lt_inf'_iff _).mpr fun i _ ↦ (hsHat i).1
  have hsHat_max_lt : Finset.univ.sup' ⟨i0, Finset.mem_univ i0⟩ sHat < 1 :=
    (Finset.sup'_lt_iff _).mpr fun i _ ↦ (hsHat i).2
  let ξ₀ : ℝ := min (1 / 10) (Finset.univ.inf' ⟨i0, Finset.mem_univ i0⟩ sHat / 2)
  have hξ₀_pos : 0 < ξ₀ := lt_min (by norm_num) (half_pos hsHat_min_pos)
  let r₀ : ℝ := min (δ₁ / 2)
    (min (Finset.univ.inf' ⟨i0, Finset.mem_univ i0⟩ sHat / 4)
      ((1 - Finset.univ.sup' ⟨i0, Finset.mem_univ i0⟩ sHat) / 2))
  have hr₀_pos : 0 < r₀ :=
    lt_min (half_pos hδ₁_pos) (lt_min (by linarith) (half_pos (sub_pos.mpr hsHat_max_lt)))
  let σ₀ : ℝ := min 1 (δ₁ / 2)
  have hσ₀_pos : 0 < σ₀ := lt_min zero_lt_one (half_pos hδ₁_pos)
  have hcb_sub : closedBall sHat r₀ ⊆ Set.pi univ (fun _ ↦ Ioo ξ₀ 1) := by
    intro s hs i _
    have hsi : |s i - sHat i| ≤ r₀ := (norm_le_pi_norm (s - sHat) i).trans (mem_closedBall.mp hs)
    have hlo : Finset.univ.inf' ⟨i0, Finset.mem_univ i0⟩ sHat ≤ sHat i :=
      Finset.inf'_le _ (Finset.mem_univ i)
    have hhi : sHat i ≤ Finset.univ.sup' ⟨i0, Finset.mem_univ i0⟩ sHat :=
      Finset.le_sup' _ (Finset.mem_univ i)
    have hr1 : r₀ ≤ Finset.univ.inf' ⟨i0, Finset.mem_univ i0⟩ sHat / 4 :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hr2 : r₀ ≤ (1 - Finset.univ.sup' ⟨i0, Finset.mem_univ i0⟩ sHat) / 2 :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hξ_le : ξ₀ ≤ Finset.univ.inf' ⟨i0, Finset.mem_univ i0⟩ sHat / 2 := min_le_right _ _
    rw [abs_le] at hsi; exact ⟨by linarith, by linarith⟩
  obtain ⟨r_tar, hr_tar, hparam⟩ := hfin r₀ hr₀_pos (min_le_left _ _)
  have h1_mem : (1 : G) ∈ HomogeneousGroup.coords ⁻¹'
      ball (0 : Fin (HomogeneousGroup.dim G) → ℝ) r_tar := by
    rw [mem_preimage, HomogeneousGroup.coords_one, mem_ball_zero_iff, norm_zero]; exact hr_tar
  obtain ⟨ζ₁, hζ₁_pos, hζ₁_sub⟩ := Metric.isOpen_iff.mp
    (isOpen_ball.preimage (HomogeneousGroup.coords (G := G)).continuous) (1 : G) h1_mem
  let ζ : ℝ := min 1 ζ₁
  refine ⟨idx, sHat, r₀, ξ₀, σ₀, ζ, K_inv, hr₀_pos, hξ₀_pos, min_le_left _ _, hσ₀_pos,
    min_le_left _ _, lt_min zero_lt_one hζ₁_pos, min_le_left _ _, hcb_sub, fun w hw ↦ ?_⟩
  have hw_dist : dist w v ≤ σ₀ :=
    (dist_pi_le_iff hσ₀_pos.le).mpr fun l ↦ by simpa [dist_eq_norm] using hw l
  obtain ⟨e₀, he₀_src, he₀_fun, _, hsHat_src, he₀_tar, he₀_lip⟩ := hparam w hw_dist
  let e : OpenPartialHomeomorph (Fin (HomogeneousGroup.dim G) → ℝ) G :=
    e₀.transHomeomorph HomogeneousGroup.coords.symm
  refine ⟨e, by simp [e, he₀_src], fun s ↦ ?_, ?_, by simp [e, hsHat_src], ?_, ?_⟩
  · change HomogeneousGroup.coords.symm (e₀ s) = forwardBackEndpoint idx sHat w s
    rw [he₀_fun, Homeomorph.symm_apply_apply]
  · change HomogeneousGroup.coords.symm (e₀ sHat) = 1
    rw [he₀_fun, forwardBackEndpoint_self, Homeomorph.symm_apply_apply]
  · intro x hx
    rw [OpenPartialHomeomorph.transHomeomorph_target]
    exact he₀_tar (hζ₁_sub (ball_subset_ball (min_le_right 1 ζ₁) hx))
  · have htar_img : HomogeneousGroup.coords '' e.target = e₀.target := by ext u; simp [e]
    have hsymm : e.symm ∘ HomogeneousGroup.coords.symm = e₀.symm := funext fun _ ↦ by simp [e]
    rw [htar_img, hsymm]; exact he₀_lip

/-- **Global bounded horizontal generation** (`M = 2 * dim G`) deduced from
`HasBoundedHorizontalGeneration`. -/
theorem exists_bounded_horizontalWord
    (hgen : HasBoundedHorizontalGeneration G)
    {v : Fin (horDim G) → EuclideanSpace ℝ (Fin (horDim G))} (hv : LinearIndependent ℝ v) :
    ∃ (idx : Fin (2 * HomogeneousGroup.dim G) → Fin (horDim G)) (c₀ : ℝ),
      0 < c₀ ∧ ∀ g : G, ∃ s : Fin (2 * HomogeneousGroup.dim G) → ℝ,
        g = horizontalWord (fun k ↦ v (idx k)) s ∧
        ∀ k, |s k| * ‖v (idx k)‖ ≤ c₀ * homNorm g := by
  obtain ⟨idx₀, sHat, r₀, ξ₀, σ₀, ζ, _, hr₀, _, _, hσ₀, _, hζ, _, hcb_sub, hdiffeo⟩ :=
    exists_uniform_localDiffeo_of_hasBoundedHorizontalGeneration hgen hv
  obtain ⟨e, he_src, he_fun, _, _, he_ball, _⟩ := hdiffeo v (fun _ ↦ by simp [hσ₀.le])
  let i₀ : Fin (horDim G) := ⟨0, horDim_pos (G := G)⟩
  let vmax : ℝ := Finset.univ.sup' ⟨i₀, Finset.mem_univ i₀⟩ (fun i ↦ ‖v i‖)
  have hvmax_pos : 0 < vmax :=
    (norm_pos_iff.mpr (hv.ne_zero i₀)).trans_le
      (Finset.le_sup' (fun i ↦ ‖v i‖) (Finset.mem_univ i₀))
  let c₀ : ℝ := 2 * vmax / ζ
  refine ⟨forwardBackIdx idx₀, c₀, div_pos (mul_pos zero_lt_two hvmax_pos) hζ, fun g ↦ ?_⟩
  by_cases hg1 : g = 1
  · exact ⟨0, by simp [hg1], fun k ↦ by simp [hg1]⟩
  · have hng_pos : 0 < homNorm g := homNorm_pos_iff.mpr hg1
    let r : ℝ := 2 * homNorm g / ζ
    have hr_pos : 0 < r := div_pos (mul_pos zero_lt_two hng_pos) hζ
    let g' : G := HomogeneousGroup.dilation r⁻¹ g
    have hg'_ball : g' ∈ ball (1 : G) ζ := by
      rw [mem_ball, dist_one_right, homNorm_dilation (inv_pos.mpr hr_pos).le]
      have hval : r⁻¹ * homNorm g = ζ / 2 := by dsimp [r]; field_simp [hng_pos.ne', hζ.ne']
      rw [hval]; exact half_lt_self hζ
    have hg'_tar : g' ∈ e.target := he_ball hg'_ball
    let s' := e.symm g'
    have hs'_src : s' ∈ ball sHat r₀ := by rw [← he_src]; exact e.map_target hg'_tar
    have hs'_Ioo : ∀ i, s' i ∈ Ioo ξ₀ 1 := fun i ↦
      hcb_sub (ball_subset_closedBall hs'_src) i (mem_univ i)
    have hsHat_Ioo : ∀ i, sHat i ∈ Ioo ξ₀ 1 := fun i ↦
      hcb_sub (mem_closedBall_self hr₀.le) i (mem_univ i)
    have hg'_eq : g' = forwardBackEndpoint idx₀ sHat v s' := by
      rw [← he_fun s']; exact (e.right_inv hg'_tar).symm
    refine ⟨r • forwardBackScalars s' sHat, ?_, fun k ↦ ?_⟩
    · calc g = HomogeneousGroup.dilation r g' :=
            (HomogeneousGroup.dilation_dilation_inv hr_pos g).symm
        _ = HomogeneousGroup.dilation r (forwardBackEndpoint idx₀ sHat v s') := by rw [hg'_eq]
        _ = horizontalWord (fun k ↦ v (forwardBackIdx idx₀ k)) (r • forwardBackScalars s' sHat) :=
            dilation_forwardBackEndpoint hr_pos idx₀ sHat v s'
    · have hsc_le : |forwardBackScalars s' sHat k| ≤ 1 := by
        dsimp [forwardBackScalars]; split_ifs with hk
        · exact abs_le.mpr ⟨by linarith [(hs'_Ioo ⟨k.val, hk⟩).1], (hs'_Ioo ⟨k.val, hk⟩).2.le⟩
        · rw [abs_neg]
          have hi := hsHat_Ioo ⟨2 * HomogeneousGroup.dim G - 1 - k.val, by omega⟩
          exact abs_le.mpr ⟨by linarith [hi.1], hi.2.le⟩
      have hv_le : ‖v (forwardBackIdx idx₀ k)‖ ≤ vmax :=
        Finset.le_sup' (fun i ↦ ‖v i‖) (Finset.mem_univ _)
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr_pos, mul_assoc]
      calc r * (|forwardBackScalars s' sHat k| * ‖v (forwardBackIdx idx₀ k)‖)
        _ ≤ r * (1 * vmax) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hsc_le hv_le (norm_nonneg _) zero_le_one) hr_pos.le
        _ = c₀ * homNorm g := by dsimp [r, c₀]; ring

end HorizontalWords

/-! ### 2. Unconditional Euclidean and First Heisenberg Bounded Horizontal Generation -/

section ConcreteModels

/-- Helper creating `Fact (1 ≤ n)` from `[NeZero n]`. -/
theorem fact_one_le_of_neZero (n : ℕ) [NeZero n] : Fact (1 ≤ n) :=
  ⟨Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)⟩

private noncomputable def cleOfDetNeZero {m : ℕ}
    (A : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    (hdet : LinearMap.det (A : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) ≠ 0) :
    (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ) :=
  (LinearMap.equivOfDetNeZero (A : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) hdet).toContinuousLinearEquiv

private theorem toAdd_horizontalWord_euclidean {n M : ℕ} [Fact (1 ≤ n)]
    (u : Fin M → EuclideanSpace ℝ (Fin n)) (s : Fin M → ℝ) :
    Multiplicative.toAdd
        (horizontalWord (G := Multiplicative (EuclideanSpace ℝ (Fin n))) u s) =
      ∑ k : Fin M, s k • u k := by
  induction M with
  | zero => simp
  | succ m ih => rw [horizontalWord_succ, toAdd_mul, Fin.sum_univ_succ, ← ih]; rfl

/-- **Unconditional bounded horizontal generation on Euclidean space** `ℝ^n` (`1 ≤ n`). -/
theorem hasBoundedHorizontalGeneration_euclidean (n : ℕ) [NeZero n] :
    @HasBoundedHorizontalGeneration (Multiplicative (EuclideanSpace ℝ (Fin n))) _ _ _ _ _
      (let _ := fact_one_le_of_neZero n; inferInstance) := by
  let _ : Fact (1 ≤ n) := fact_one_le_of_neZero n
  change HasBoundedHorizontalGeneration (Multiplicative (EuclideanSpace ℝ (Fin n)))
  intro v hv
  let sHat : Fin n → ℝ := fun _ ↦ 1 / 2
  have hsHat : ∀ i : Fin n, sHat i ∈ Ioo (0 : ℝ) 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hcard : Fintype.card (Fin n) = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simp
  let b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    Module.Basis.mk hv (hv.span_eq_top_of_card_eq_finrank hcard).ge
  let e_lp : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  let L_equiv : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
    (b.equivFun.symm.toContinuousLinearEquiv).trans e_lp
  refine ⟨id, sHat, L_equiv, hsHat, ?_⟩
  have hderiv_rhs : HasFDerivAt (fun s : Fin n → ℝ ↦ L_equiv s - L_equiv sHat)
      (L_equiv : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) sHat := by
    simpa using (L_equiv : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).hasFDerivAt.sub_const (L_equiv sHat)
  refine hderiv_rhs.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  ext i
  let j : Fin n := ⟨i.val, i.isLt⟩
  change WithLp.ofLp (Multiplicative.toAdd
    (forwardBackEndpoint (G := Multiplicative (EuclideanSpace ℝ (Fin n))) id sHat v s)) j =
    (L_equiv s - L_equiv sHat) j
  rw [forwardBackEndpoint_eq_mul_inv, toAdd_mul, toAdd_inv,
    toAdd_horizontalWord_euclidean, toAdd_horizontalWord_euclidean]
  have hL : ∀ t : Fin n → ℝ, L_equiv t j = WithLp.ofLp (∑ k : Fin n, t k • v k) j := fun t ↦ by
    change (e_lp (b.equivFun.symm t)) j = _; rw [Module.Basis.equivFun_symm_apply]; simp [b, e_lp]
  rw [Pi.sub_apply, hL s, hL sHat, sub_eq_add_neg]; rfl

/-- **Unconditional bounded horizontal generation on the first Heisenberg group**
`HeisenbergGroupN 1` (`step = 2`, `horDim = 2`, `dim = 3`, `homDim = 4`). -/
theorem hasBoundedHorizontalGeneration_heisenbergOne :
    HasBoundedHorizontalGeneration (HeisenbergGroupN 1) := by
  intro v hv
  let idx : Fin 3 → Fin 2 := ![0, 1, 0]
  let sHat : Fin 3 → ℝ := fun _ ↦ 1 / 2
  have hsHat : ∀ i : Fin 3, sHat i ∈ Ioo (0 : ℝ) 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
  let Δ : ℝ := v 0 0 * v 1 1 - v 1 0 * v 0 1
  have hΔ_ne : Δ ≠ 0 := by
    intro h0
    have hex : v 0 0 ≠ 0 ∨ v 0 1 ≠ 0 := by
      by_contra hboth; push Not at hboth
      exact hv.ne_zero 0 (by ext j; fin_cases j <;> simp [hboth.1, hboth.2])
    have hli : ∀ c₀ c₁ : ℝ, c₀ • v 0 + c₁ • v 1 = 0 → c₁ = 0 := fun c₀ c₁ hc ↦ by
      have hsum : ∑ i : Fin 2, ![c₀, c₁] i • v i = 0 := by rw [Fin.sum_univ_two]; exact hc
      exact Fintype.linearIndependent_iff.mp hv ![c₀, c₁] hsum 1
    rcases hex with h00 | h01
    · exact h00 (neg_eq_zero.mp (hli (v 1 0) (-v 0 0) (by
        ext j; fin_cases j <;> [ (simp; ring); (simp; dsimp [Δ] at h0; linarith) ])))
    · exact h01 (neg_eq_zero.mp (hli (v 1 1) (-v 0 1) (by
        ext j; fin_cases j <;> [ (simp; dsimp [Δ] at h0; linarith); (simp; ring) ])))
  let G_map : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun s i ↦
    match i with
    | 0 => (s 0 + s 2 - 1) * v 0 0 + (s 1 - 1 / 2) * v 1 0
    | 1 => (s 0 + s 2 - 1) * v 0 1 + (s 1 - 1 / 2) * v 1 1
    | 2 => 2 * Δ * (s 1 * (s 0 - s 2) - (s 0 + s 2) * (1 / 2) + s 1)
  have hword : ∀ t : Fin 3 → ℝ,
      horizontalWord (G := HeisenbergGroupN 1) (fun k ↦ v (idx k)) t =
        ⟨EuclideanSpace.single 0 ((t 0 + t 2) * v 0 0 + t 1 * v 1 0),
         EuclideanSpace.single 0 ((t 0 + t 2) * v 0 1 + t 1 * v 1 1),
         2 * Δ * t 1 * (t 0 - t 2)⟩ := by
    intro t
    rw [horizontalWord_succ, horizontalWord_succ, horizontalWord_succ, horizontalWord_zero_len,
      mul_one]
    have hstep : ∀ (a : ℝ) (u : EuclideanSpace ℝ (Fin 2)),
        signedHorizontalStep (G := HeisenbergGroupN 1) a u =
          ⟨EuclideanSpace.single 0 (a * u 0), EuclideanSpace.single 0 (a * u 1), 0⟩ :=
      fun _ _ ↦ rfl
    rw [hstep, hstep, hstep]
    have hidx1 : idx (Fin.succ 0) = 1 := rfl
    have hidx2 : idx (Fin.succ 0).succ = 0 := rfl
    have ht1 : t (Fin.succ 0) = t 1 := rfl
    have ht2 : t (Fin.succ 0).succ = t 2 := rfl
    ext j
    · fin_cases j; simp [idx]; ring
    · fin_cases j; simp [idx]; ring
    · simp only [hidx1, hidx2, ht1, ht2, idx, Fin.isValue, Matrix.cons_val_zero,
        HeisenbergGroupN.mul_τ, HeisenbergGroupN.mul_x, HeisenbergGroupN.mul_y,
        inner_add_left, inner_add_right, EuclideanSpace.inner_single_left,
        PiLp.single_apply, ↓reduceIte, starRingEnd_apply, star_trivial, Δ]; ring
  have hcoord_eq : ∀ s : Fin 3 → ℝ,
      HomogeneousGroup.coords (forwardBackEndpoint (G := HeisenbergGroupN 1) idx sHat v s) =
        G_map s := by
    intro s; ext i
    have hfb : forwardBackEndpoint (G := HeisenbergGroupN 1) idx sHat v s =
        ⟨EuclideanSpace.single 0 ((s 0 + s 2) * v 0 0 + s 1 * v 1 0),
         EuclideanSpace.single 0 ((s 0 + s 2) * v 0 1 + s 1 * v 1 1),
         2 * Δ * s 1 * (s 0 - s 2)⟩ *
        (⟨EuclideanSpace.single 0 ((sHat 0 + sHat 2) * v 0 0 + sHat 1 * v 1 0),
          EuclideanSpace.single 0 ((sHat 0 + sHat 2) * v 0 1 + sHat 1 * v 1 1),
          2 * Δ * sHat 1 * (sHat 0 - sHat 2)⟩ : HeisenbergGroupN 1)⁻¹ := by
      rw [forwardBackEndpoint_eq_mul_inv]; congr 1; · exact hword s
      · congr 1; exact hword sHat
    rw [hfb]
    fin_cases i
    · change ((_ : HeisenbergGroupN 1) * (_ : HeisenbergGroupN 1)⁻¹).x 0 = _
      simp [sHat, G_map]; ring
    · change ((_ : HeisenbergGroupN 1) * (_ : HeisenbergGroupN 1)⁻¹).y 0 = _
      simp [sHat, G_map]; ring
    · change ((_ : HeisenbergGroupN 1) * (_ : HeisenbergGroupN 1)⁻¹).τ = G_map s 2
      simp only [sHat, G_map, Fin.isValue, HeisenbergGroupN.mul_τ, HeisenbergGroupN.inv_x,
        HeisenbergGroupN.inv_y, HeisenbergGroupN.inv_τ, inner_neg_left, inner_neg_right,
        EuclideanSpace.inner_single_left, PiLp.single_apply, ↓reduceIte,
        starRingEnd_apply, star_trivial, Δ]; ring
  let A_lin : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun h i ↦
        match i with
        | 0 => (h 0 + h 2) * v 0 0 + h 1 * v 1 0
        | 1 => (h 0 + h 2) * v 0 1 + h 1 * v 1 1
        | 2 => 2 * Δ * (h 1 - h 2)
      map_add' := fun h₁ h₂ ↦ by ext i; fin_cases i <;> (simp; ring)
      map_smul' := fun c h ↦ by ext i; fin_cases i <;> (simp; ring) }
  let A_clm : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := A_lin.toContinuousLinearMap
  have hdet_A : LinearMap.det A_lin ≠ 0 := by
    have hmat : LinearMap.toMatrix' A_lin =
        Matrix.of (fun i j : Fin 3 ↦
          match i, j with
          | 0, 0 => v 0 0 | 0, 1 => v 1 0 | 0, 2 => v 0 0
          | 1, 0 => v 0 1 | 1, 1 => v 1 1 | 1, 2 => v 0 1
          | 2, 0 => 0 | 2, 1 => 2 * Δ | 2, 2 => -2 * Δ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix'_apply, A_lin]
    rw [← LinearMap.det_toMatrix', hmat, Matrix.det_fin_three]
    simp only [Fin.isValue, Matrix.of_apply]; intro h0
    have hsq : -2 * Δ ^ 2 = 0 := by
      calc -2 * Δ ^ 2 =
            (v 0).ofLp 0 * (v 1).ofLp 1 * (-2 * Δ) - (v 0).ofLp 0 * (v 0).ofLp 1 * (2 * Δ) -
              (v 1).ofLp 0 * (v 0).ofLp 1 * (-2 * Δ) + (v 1).ofLp 0 * (v 0).ofLp 1 * 0 +
            (v 0).ofLp 0 * (v 0).ofLp 1 * (2 * Δ) - (v 0).ofLp 0 * (v 1).ofLp 1 * 0 := by
              dsimp [Δ]; ring
        _ = 0 := h0
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hΔ_ne) hsq
  let L_equiv : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) := cleOfDetNeZero A_clm hdet_A
  refine ⟨idx, sHat, L_equiv, hsHat, ?_⟩
  have hG_deriv : HasFDerivAt G_map A_clm sHat := by
    rw [hasFDerivAt_pi']; intro i
    have hp0 := (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)).hasFDerivAt (x := sHat)
    have hp1 := (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).hasFDerivAt (x := sHat)
    have hp2 := (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)).hasFDerivAt (x := sHat)
    fin_cases i
    · refine ((((hp0.add hp2).sub_const (1 : ℝ)).mul_const (v 0 0)).add
        ((hp1.sub_const (1 / 2 : ℝ)).mul_const (v 1 0))).congr_fderiv ?_
      ext h; simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
      change (v 0 0) * (h 0 + h 2) + (v 1 0) * h 1 = (h 0 + h 2) * v 0 0 + h 1 * v 1 0; ring
    · refine ((((hp0.add hp2).sub_const (1 : ℝ)).mul_const (v 0 1)).add
        ((hp1.sub_const (1 / 2 : ℝ)).mul_const (v 1 1))).congr_fderiv ?_
      ext h; simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
      change (v 0 1) * (h 0 + h 2) + (v 1 1) * h 1 = (h 0 + h 2) * v 0 1 + h 1 * v 1 1; ring
    · have hd2 := (((hp1.mul (hp0.sub hp2)).sub
        ((hp0.add hp2).mul_const (1 / 2 : ℝ))).add hp1).const_mul (2 * Δ)
      have heq_f : (fun s : Fin 3 → ℝ ↦ G_map s 2) = fun s ↦
          2 * Δ * (s 1 * (s 0 - s 2) - (s 0 + s 2) * (1 / 2) + s 1) := funext fun _ ↦ rfl
      change HasFDerivAt (fun s : Fin 3 → ℝ ↦ G_map s 2) _ sHat
      rw [heq_f]; refine hd2.congr_fderiv ?_; ext h
      simp only [ContinuousLinearMap.comp_apply, sHat, smul_apply, add_apply, sub_apply,
        ContinuousLinearMap.proj_apply, Pi.sub_apply, smul_eq_mul]
      change 2 * Δ * ((1 / 2) * (h 0 - h 2) + (1 / 2 - 1 / 2) * h 1 - (1 / 2) * (h 0 + h 2) +
        h 1) = 2 * Δ * (h 1 - h 2); ring
  have hL_coe : (L_equiv : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) = A_clm := by ext h i; rfl
  rw [hL_coe]; exact hG_deriv.congr_of_eventuallyEq (Eventually.of_forall hcoord_eq)

end ConcreteModels

end CarnotGroup
