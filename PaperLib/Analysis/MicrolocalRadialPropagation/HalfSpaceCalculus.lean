module

public import PaperLib.Analysis.MicrolocalRadialPropagation.BoundaryGeometry
public import TauCeti.Analysis.Sobolev.Trace.Reflection.HalfSpace

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import TauCeti.Analysis.Calculus.Hadamard
import TauCeti.Geometry.Manifold.ContMDiffMap.ExtChartAt
import TauCeti.Geometry.Manifold.DerivationBundle
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Half-Space Smooth Calculus and Derivations on Manifolds with Boundary

Smooth calculus tools on closed half-spaces $\mathbb{R}_+ \times E$ and their application to
derivations on manifolds with boundary:

1. **Half-space $C^\infty$ calculus**: Hestenes finite-order reflection across the boundary of
   $\mathbb{R}_+ \times E$ yields a $C^\infty$ inverse function theorem on half-spaces, a
   $C^\infty$ Hadamard factorization at any point of $\mathbb{R}_+^{n+1}$, and a $C^\infty$
   boundary-ideal factorization $f(0, y) = 0 \implies f(t, y) = t \cdot g(t, y)$.
2. **Derivations on manifolds with boundary**: half-space Hadamard factorization extends the
   identification of point derivations with tangent vectors to boundary points, giving every
   real derivation of $C^\infty(X; \mathbb{R})$ a unique smooth tangent vector field.

## Main declarations

- `Microlocal.halfSpaceLinearEquiv`: canonical linear equivalence splitting
  $\mathbb{R}^{n+1} \simeq \mathbb{R} \times \mathbb{R}^n$.
- `Microlocal.exists_halfSpace_localInverse_contDiffOn`: half-space $C^\infty$ inverse function
  theorem.
- `Microlocal.exists_hadamard_halfSpace`: half-space $C^\infty$ Hadamard factorization at any
  point of $\mathbb{R}_+^{n+1}$.
- `Microlocal.exists_contDiffOn_smul_fst_of_zero_on_boundary`: half-space $C^\infty$ division by
  the boundary coordinate.
- `Microlocal.tangentToPointDerivation_surjective_halfSpace`,
  `Microlocal.boundaryPointDerivationEquivTangentSpace`,
  `Microlocal.realDerivationVectorField`, `Microlocal.contMDiff_realDerivationVectorField`:
  identification of smooth real derivations on manifolds with boundary with smooth vector fields.

## Source correspondence

- `sec:mrp_manifold_pillars`, `thm:mrp_melrose_manifold_b_calculus`: half-space calculus and
  boundary derivation infrastructure supporting the proof of `Microlocal.melrose_bCalculus_exists`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Bundle Function
open scoped Manifold ContDiff

namespace Microlocal

/-! ### Section 1: Half-Space $C^\infty$ Inverse Function Theorem and Hadamard Lemmas -/

section HalfSpaceCalculus

/-- Linear equivalence splitting `EuclideanSpace ℝ (Fin (n + 1))` into its zeroth (normal)
coordinate and remaining `n` (tangential) coordinates. -/
def halfSpaceLinearEquiv (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ (x 0, (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦ x i.succ)
      invFun := fun p ↦ (WithLp.equiv 2 (Fin (n + 1) → ℝ)).symm (Fin.cons p.1 fun i ↦ p.2 i)
      map_add' := fun _ _ ↦ by ext <;> rfl
      map_smul' := fun _ _ ↦ by ext <;> rfl
      left_inv := fun x ↦ by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j; simp
      right_inv := fun p ↦ by
        ext <;> simp }

@[simp] lemma halfSpaceLinearEquiv_apply_fst (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (halfSpaceLinearEquiv n x).1 = x 0 := rfl

@[simp] lemma halfSpaceLinearEquiv_apply_snd (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1)))
    (i : Fin n) : (halfSpaceLinearEquiv n x).2 i = x i.succ := rfl

@[simp] lemma halfSpaceLinearEquiv_symm_apply_zero (n : ℕ)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    (halfSpaceLinearEquiv n).symm p 0 = p.1 := rfl

@[simp] lemma halfSpaceLinearEquiv_symm_apply_succ (n : ℕ)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (halfSpaceLinearEquiv n).symm p i.succ = p.2 i := rfl

lemma halfSpaceLinearEquiv_mapsTo_upperHalfSpace (n : ℕ) :
    MapsTo (halfSpaceLinearEquiv n) (range (𝓡∂ (n + 1)))
      (TauCeti.HalfSpaceExtension.upperHalfSpace (EuclideanSpace ℝ (Fin n))) := by
  intro x hx
  have hx0 : 0 ≤ x 0 := by simpa [range_modelWithCornersEuclideanHalfSpace] using hx
  exact TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mpr hx0

lemma halfSpaceLinearEquiv_symm_mapsTo_range (n : ℕ) :
    MapsTo (halfSpaceLinearEquiv n).symm
      (TauCeti.HalfSpaceExtension.upperHalfSpace (EuclideanSpace ℝ (Fin n)))
      (range (𝓡∂ (n + 1))) := by
  intro p hp
  have hp0 : 0 ≤ p.1 := TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mp hp
  simpa [range_modelWithCornersEuclideanHalfSpace] using hp0

/-- Local $C^\infty$ inverse function theorem on the closed half-space `ℝ₊ × E`.
Given a `C^∞` map `f : ℝ × E → ℝ × E` on `upperHalfSpace E ∩ U` sending `{0} × E` into `{0} × E`
and `upperHalfSpace E ∩ U` into `upperHalfSpace E`, whose within-half-space derivative at `(0, y₀)`
is an invertible continuous linear map with positive normal-to-normal entry, `f` admits a local
`C^∞` two-sided inverse between open half-space neighborhoods of `(0, y₀)` and `f (0, y₀)`. -/
theorem exists_halfSpace_localInverse_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℝ × E → ℝ × E} {U : Set (ℝ × E)} {y₀ : E}
    (hU : IsOpen U) (hy₀ : ((0 : ℝ), y₀) ∈ U)
    (hf : ContDiffOn ℝ ∞ f (TauCeti.HalfSpaceExtension.upperHalfSpace E ∩ U))
    (hf0 : ∀ y, ((0 : ℝ), y) ∈ U → (f (0, y)).1 = 0)
    (hf_nonneg : ∀ z ∈ TauCeti.HalfSpaceExtension.upperHalfSpace E ∩ U, 0 ≤ (f z).1)
    {L : (ℝ × E) ≃L[ℝ] (ℝ × E)}
    (hL : HasFDerivWithinAt f (L : (ℝ × E) →L[ℝ] (ℝ × E))
      (TauCeti.HalfSpaceExtension.upperHalfSpace E) (0, y₀))
    (hpos : 0 < (L (1, 0)).1) :
    ∃ (V W : Set (ℝ × E)) (g : ℝ × E → ℝ × E),
      IsOpen V ∧ ((0 : ℝ), y₀) ∈ V ∧ V ⊆ U ∧
      IsOpen W ∧ f (0, y₀) ∈ W ∧
      ContDiffOn ℝ ∞ g (TauCeti.HalfSpaceExtension.upperHalfSpace E ∩ W) ∧
      MapsTo f (TauCeti.HalfSpaceExtension.upperHalfSpace E ∩ V)
        (TauCeti.HalfSpaceExtension.upperHalfSpace E ∩ W) ∧
      MapsTo g (TauCeti.HalfSpaceExtension.upperHalfSpace E ∩ W)
        (TauCeti.HalfSpaceExtension.upperHalfSpace E ∩ V) ∧
      LeftInvOn g f (TauCeti.HalfSpaceExtension.upperHalfSpace E ∩ V) ∧
      RightInvOn g f (TauCeti.HalfSpaceExtension.upperHalfSpace E ∩ W) := by
  -- Step 1: Take a `C^1` extension `F₁` to construct the local homeomorphism `φ₁`.
  have hf1 : ContDiffOn ℝ (1 : ℕ) f (TauCeti.HalfSpaceExtension.upperHalfSpace E ∩ U) :=
    hf.of_le (by simp)
  obtain ⟨F₁, hF₁, hF₁_eq⟩ :=
    TauCeti.HalfSpaceExtension.exists_local_contDiff_extension_halfSpace 1 f hU hf1 y₀ hy₀
  have hL₁ : HasFDerivAt F₁ (L : (ℝ × E) →L[ℝ] (ℝ × E)) (0, y₀) := by
    have hdiff : HasFDerivAt F₁ (fderiv ℝ F₁ (0, y₀)) (0, y₀) :=
      (hF₁.differentiable (by simp) (0, y₀)).hasFDerivAt
    have hFwithin : HasFDerivWithinAt F₁ (L : (ℝ × E) →L[ℝ] (ℝ × E))
        (TauCeti.HalfSpaceExtension.upperHalfSpace E) (0, y₀) := by
      refine hL.congr_of_eventuallyEq ?_ (hF₁_eq.self_of_nhds le_rfl)
      rw [eventuallyEq_iff_exists_mem]
      obtain ⟨t, ht_sub, ht_open, ht_mem⟩ := eventually_nhds_iff.mp hF₁_eq
      exact ⟨TauCeti.HalfSpaceExtension.upperHalfSpace E ∩ t,
        inter_mem_nhdsWithin _ (ht_open.mem_nhds ht_mem),
        fun z hz ↦ ht_sub z hz.2 (TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mp hz.1)⟩
    have huniq := (TauCeti.HalfSpaceExtension.uniqueDiffOn_upperHalfSpace (E := E) (0, y₀)
      (TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mpr le_rfl)).eq
      hdiff.hasFDerivWithinAt hFwithin
    rwa [← huniq]
  have hF₁_cont : ContDiffAt ℝ (1 : ℕ) F₁ (0, y₀) := hF₁.contDiffAt
  let φ₁ := hF₁_cont.toOpenPartialHomeomorph F₁ hL₁ (by simp)
  have hφ₁_coe : ⇑φ₁ = F₁ := rfl
  have h0_src : ((0 : ℝ), y₀) ∈ φ₁.source :=
    ContDiffAt.mem_toOpenPartialHomeomorph_source hF₁_cont hL₁ (by simp)
  have hF₁0 : F₁ (0, y₀) = f (0, y₀) := hF₁_eq.self_of_nhds le_rfl
  -- Step 2: Shrink to an open ball `V` inside `U ∩ φ₁.source` where `F₁ = f` on `t ≥ 0`,
  -- `∂_t (F₁.1) > 0`, and `fderiv ℝ F₁ z` is invertible.
  have hcont_df : Continuous (fderiv ℝ F₁) := hF₁.continuous_fderiv (by simp)
  have hderiv_pos_ev : ∀ᶠ z in 𝓝 ((0 : ℝ), y₀), 0 < (fderiv ℝ F₁ z (1, 0)).1 := by
    have hcont_d : Continuous (fun z : ℝ × E ↦ (fderiv ℝ F₁ z (1, 0)).1) :=
      continuous_fst.comp (hcont_df.clm_apply continuous_const)
    have hval0 : (fderiv ℝ F₁ (0, y₀) (1, 0)).1 = (L (1, 0)).1 := by rw [hL₁.fderiv]; rfl
    exact (isOpen_lt continuous_const hcont_d).mem_nhds (by simpa [hval0] using hpos)
  have hunit_ev : ∀ᶠ z in 𝓝 ((0 : ℝ), y₀), IsUnit (fderiv ℝ F₁ z) := by
    have hunit0 : IsUnit (fderiv ℝ F₁ (0, y₀)) := by
      rw [hL₁.fderiv]
      exact ⟨ContinuousLinearEquiv.toUnit L, rfl⟩
    exact hcont_df.continuousAt.preimage_mem_nhds
      ((Units.isOpen (R := (ℝ × E) →L[ℝ] (ℝ × E))).mem_nhds hunit0)
  have hnhds_ball : ((U ∩ φ₁.source) ∩ {z : ℝ × E | IsUnit (fderiv ℝ F₁ z)}) ∩
      ({z : ℝ × E | 0 ≤ z.1 → F₁ z = f z} ∩
        {z : ℝ × E | 0 < (fderiv ℝ F₁ z (1, 0)).1}) ∈ 𝓝 ((0 : ℝ), y₀) :=
    inter_mem (inter_mem (inter_mem (hU.mem_nhds hy₀) (φ₁.open_source.mem_nhds h0_src)) hunit_ev)
      (inter_mem hF₁_eq hderiv_pos_ev)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hnhds_ball
  let V : Set (ℝ × E) := Metric.ball ((0 : ℝ), y₀) r
  have hV_open : IsOpen V := Metric.isOpen_ball
  have h0_V : ((0 : ℝ), y₀) ∈ V := Metric.mem_ball_self hr_pos
  have hV_U : V ⊆ U := fun z hz ↦ (hr_sub hz).1.1.1
  have hV_src : V ⊆ φ₁.source := fun z hz ↦ (hr_sub hz).1.1.2
  have hV_unit : ∀ z ∈ V, IsUnit (fderiv ℝ F₁ z) := fun z hz ↦ (hr_sub hz).1.2
  have hV_eq : ∀ z ∈ V, 0 ≤ z.1 → F₁ z = f z := fun z hz ↦ (hr_sub hz).2.1
  have hV_pos : ∀ z ∈ V, 0 < (fderiv ℝ F₁ z (1, 0)).1 := fun z hz ↦ (hr_sub hz).2.2
  -- Key sign equivalence on `V`: for `z ∈ V`, `0 ≤ (F₁ z).1 ↔ 0 ≤ z.1`.
  have hsign : ∀ z ∈ V, 0 ≤ (F₁ z).1 ↔ 0 ≤ z.1 := by
    intro z hz
    constructor
    · intro hFz
      by_contra hneg
      push Not at hneg
      have hseg : ∀ t ∈ Icc z.1 0, (t, z.2) ∈ V := by
        intro t ht
        have hz_dist : dist z ((0 : ℝ), y₀) < r := Metric.mem_ball.mp hz
        rw [Prod.dist_eq, max_lt_iff] at hz_dist
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        refine ⟨?_, hz_dist.2⟩
        rw [Real.dist_eq, sub_zero] at hz_dist ⊢
        rw [abs_of_nonpos ht.2]
        rw [abs_of_neg hneg] at hz_dist
        linarith [ht.1]
      have h0z : ((0 : ℝ), z.2) ∈ V := hseg 0 ⟨hneg.le, le_rfl⟩
      have hF₁_0z : (F₁ (0, z.2)).1 = 0 := by
        rw [hV_eq (0, z.2) h0z le_rfl]
        exact hf0 z.2 (hV_U h0z)
      let γ : ℝ → ℝ := fun t ↦ (F₁ (t, z.2)).1
      have hγ_deriv : ∀ t ∈ Icc z.1 0,
          HasDerivAt γ (fderiv ℝ F₁ (t, z.2) (1, 0)).1 t := by
        intro t _
        have hFdiff : HasFDerivAt F₁ (fderiv ℝ F₁ (t, z.2)) (t, z.2) :=
          (hF₁.differentiable (by simp) (t, z.2)).hasFDerivAt
        have hline : HasDerivAt (fun s : ℝ ↦ (s, z.2)) ((1 : ℝ), (0 : E)) t :=
          (hasDerivAt_id t).prodMk (hasDerivAt_const t z.2)
        exact (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt t
          (hFdiff.comp_hasDerivAt t hline)
      have hmono : StrictMonoOn γ (Icc z.1 0) :=
        strictMonoOn_of_deriv_pos (convex_Icc z.1 0)
          (fun t ht ↦ (hγ_deriv t ht).continuousAt.continuousWithinAt)
          (fun t ht ↦ by
            have ht' : t ∈ Icc z.1 0 := interior_subset ht
            rw [(hγ_deriv t ht').deriv]
            exact hV_pos (t, z.2) (hseg t ht'))
      have hlt : γ z.1 < γ 0 := hmono ⟨le_rfl, hneg.le⟩ ⟨hneg.le, le_rfl⟩ hneg
      have : (F₁ z).1 < 0 := by simpa [γ, hF₁_0z] using hlt
      linarith
    · intro hz0
      rw [hV_eq z hz hz0]
      exact hf_nonneg z ⟨TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mpr hz0, hV_U hz⟩
  -- Define `W := φ₁ '' V` and `g := φ₁.symm`.
  let W : Set (ℝ × E) := φ₁ '' V
  have hW_open : IsOpen W := φ₁.isOpen_image_of_subset_source hV_open hV_src
  have hW_tgt : W ⊆ φ₁.target := (image_mono hV_src).trans (by rw [φ₁.image_source_eq_target])
  have hf0_W : f (0, y₀) ∈ W := ⟨(0, y₀), h0_V, by rw [hφ₁_coe, hF₁0]⟩
  have hg_maps_V : MapsTo φ₁.symm W V := by
    rintro w ⟨z, hzV, rfl⟩
    rwa [φ₁.left_inv (hV_src hzV)]
  have hf_maps : MapsTo f (TauCeti.HalfSpaceExtension.upperHalfSpace E ∩ V)
      (TauCeti.HalfSpaceExtension.upperHalfSpace E ∩ W) := by
    rintro z ⟨hz0, hzV⟩
    refine ⟨TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mpr
      (hf_nonneg z ⟨hz0, hV_U hzV⟩), ?_⟩
    exact ⟨z, hzV, by
      rw [hφ₁_coe, hV_eq z hzV (TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mp hz0)]⟩
  have hg_maps : MapsTo φ₁.symm (TauCeti.HalfSpaceExtension.upperHalfSpace E ∩ W)
      (TauCeti.HalfSpaceExtension.upperHalfSpace E ∩ V) := by
    rintro w ⟨hw0, hwW⟩
    have hVmem : φ₁.symm w ∈ V := hg_maps_V hwW
    refine ⟨TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mpr ?_, hVmem⟩
    have hright : F₁ (φ₁.symm w) = w := by
      simpa only [hφ₁_coe] using φ₁.right_inv (hW_tgt hwW)
    rw [← hsign (φ₁.symm w) hVmem, hright]
    exact TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mp hw0
  have hleft : LeftInvOn φ₁.symm f (TauCeti.HalfSpaceExtension.upperHalfSpace E ∩ V) := by
    rintro z ⟨hz0, hzV⟩
    rw [← hV_eq z hzV (TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mp hz0), ← hφ₁_coe]
    exact φ₁.left_inv (hV_src hzV)
  have hright : RightInvOn φ₁.symm f (TauCeti.HalfSpaceExtension.upperHalfSpace E ∩ W) := by
    rintro w ⟨hw0, hwW⟩
    have hmem := hg_maps ⟨hw0, hwW⟩
    rw [← hV_eq (φ₁.symm w) hmem.2 (TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mp hmem.1),
      ← hφ₁_coe]
    exact φ₁.right_inv (hW_tgt hwW)
  -- Step 3: Prove `ContDiffOn ℝ ∞ φ₁.symm (upperHalfSpace E ∩ W)` via `contDiffOn_infty`.
  have hg_smooth : ContDiffOn ℝ ∞ φ₁.symm (TauCeti.HalfSpaceExtension.upperHalfSpace E ∩ W) := by
    rw [contDiffOn_infty]
    intro k
    by_cases hk0 : k = 0
    · subst hk0
      exact contDiffOn_zero.mpr (φ₁.continuousOn_symm.mono (inter_subset_right.trans hW_tgt))
    intro w hw
    have hmem_z : φ₁.symm w ∈ TauCeti.HalfSpaceExtension.upperHalfSpace E ∩ V := hg_maps hw
    set z₀ := φ₁.symm w with hz₀_def
    have hz₀_f : f z₀ = w := hright hw
    -- Extract the invertible linear equivalence `L₀ = fderiv ℝ F₁ z₀`.
    obtain ⟨u₀, hu₀⟩ := hV_unit z₀ hmem_z.2
    let L₀ : (ℝ × E) ≃L[ℝ] (ℝ × E) := ContinuousLinearEquiv.ofUnit u₀
    have hL₀_coe : (L₀ : (ℝ × E) →L[ℝ] (ℝ × E)) = fderiv ℝ F₁ z₀ := hu₀
    have hF₁_diff : HasFDerivAt F₁ (L₀ : (ℝ × E) →L[ℝ] (ℝ × E)) z₀ := by
      rw [hL₀_coe]
      exact (hF₁.differentiable (by simp) z₀).hasFDerivAt
    rcases lt_or_eq_of_le (TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mp hmem_z.1) with
      hz₀_pos | hz₀_zero
    · -- Interior point `z₀.1 > 0`: `F₁ = f` near `z₀`, so `φ₁.symm` is `C^k` at `w`.
      have hopen_int : IsOpen ({z : ℝ × E | 0 < z.1} ∩ V) :=
        (isOpen_lt continuous_const continuous_fst).inter hV_open
      have hz₀_int : z₀ ∈ {z : ℝ × E | 0 < z.1} ∩ V := ⟨hz₀_pos, hmem_z.2⟩
      have hsub_int : {z : ℝ × E | 0 < z.1} ∩ V ⊆
          TauCeti.HalfSpaceExtension.upperHalfSpace E ∩ U := fun z hz ↦
        ⟨TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mpr hz.1.le, hV_U hz.2⟩
      have hf_at : ContDiffAt ℝ k f z₀ :=
        ((hf.of_le (by simp : (k : WithTop ℕ∞) ≤ ∞)).mono hsub_int).contDiffAt
          (hopen_int.mem_nhds hz₀_int)
      have hF₁_at : ContDiffAt ℝ k F₁ z₀ := by
        refine hf_at.congr_of_eventuallyEq ?_
        filter_upwards [hopen_int.mem_nhds hz₀_int] with z hz
        exact hV_eq z hz.2 hz.1.le
      exact (φ₁.contDiffAt_symm (hW_tgt hw.2) (f₀' := L₀) hF₁_diff hF₁_at).contDiffWithinAt
    · -- Boundary point `z₀.1 = 0`: construct a `C^k` Hestenes extension `F_k` of `f` near `z₀`.
      have hz₀_eq : z₀ = (0, z₀.2) := Prod.ext hz₀_zero.symm rfl
      have hfk : ContDiffOn ℝ (k : ℕ) f (TauCeti.HalfSpaceExtension.upperHalfSpace E ∩ U) :=
        hf.of_le (by simp)
      obtain ⟨Fk, hFk, hFk_eq⟩ :=
        TauCeti.HalfSpaceExtension.exists_local_contDiff_extension_halfSpace k f hU hfk z₀.2
          (hz₀_eq ▸ hV_U hmem_z.2)
      rw [← hz₀_eq] at hFk_eq
      have hFk_diff : HasFDerivAt Fk (L₀ : (ℝ × E) →L[ℝ] (ℝ × E)) z₀ := by
        have hdiff_k : HasFDerivAt Fk (fderiv ℝ Fk z₀) z₀ :=
          (hFk.differentiable (by exact_mod_cast hk0) z₀).hasFDerivAt
        have hFk_within : HasFDerivWithinAt Fk (L₀ : (ℝ × E) →L[ℝ] (ℝ × E))
            (TauCeti.HalfSpaceExtension.upperHalfSpace E) z₀ := by
          refine hF₁_diff.hasFDerivWithinAt.congr_of_eventuallyEq ?_ ?_
          · rw [eventuallyEq_iff_exists_mem]
            obtain ⟨t, ht_sub, ht_open, ht_mem⟩ := eventually_nhds_iff.mp hFk_eq
            refine ⟨TauCeti.HalfSpaceExtension.upperHalfSpace E ∩ (t ∩ V),
              inter_mem_nhdsWithin _ ((ht_open.inter hV_open).mem_nhds ⟨ht_mem, hmem_z.2⟩),
              fun z hz ↦ ?_⟩
            have hz0 : 0 ≤ z.1 := TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mp hz.1
            rw [ht_sub z hz.2.1 hz0, ← hV_eq z hz.2.2 hz0]
          · rw [hFk_eq.self_of_nhds (TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mp hmem_z.1),
              ← hV_eq z₀ hmem_z.2 (TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mp hmem_z.1)]
        have huniq := (TauCeti.HalfSpaceExtension.uniqueDiffOn_upperHalfSpace (E := E) z₀
          hmem_z.1).eq hdiff_k.hasFDerivWithinAt hFk_within
        rwa [← huniq]
      have hFk_at : ContDiffAt ℝ (k : ℕ) Fk z₀ := hFk.contDiffAt
      have hFk_z₀ : Fk z₀ = w := by
        rw [hFk_eq.self_of_nhds (TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mp hmem_z.1), hz₀_f]
      let gk := hFk_at.localInverse hFk_diff (by exact_mod_cast hk0)
      have hgk_at : ContDiffAt ℝ (k : ℕ) gk w :=
        hFk_z₀ ▸ hFk_at.to_localInverse hFk_diff (by exact_mod_cast hk0)
      -- On `upperHalfSpace E ∩ W` near `w`, `φ₁.symm` agrees with `gk`.
      have hev_left : ∀ᶠ z in 𝓝 z₀, gk (Fk z) = z :=
        (hFk_at.hasStrictFDerivAt hFk_diff (by exact_mod_cast hk0)).eventually_left_inverse
      have hcont_symm : ContinuousAt φ₁.symm w :=
        (φ₁.continuousOn_symm.continuousAt (φ₁.open_target.mem_nhds (hW_tgt hw.2)))
      have hev_z : ∀ᶠ w' in 𝓝 w, (0 ≤ (φ₁.symm w').1 → Fk (φ₁.symm w') = f (φ₁.symm w')) ∧
          gk (Fk (φ₁.symm w')) = φ₁.symm w' :=
        hcont_symm.tendsto.eventually (hFk_eq.and hev_left)
      refine hgk_at.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
      · rw [eventuallyEq_iff_exists_mem]
        obtain ⟨t, ht_sub, ht_open, ht_mem⟩ := eventually_nhds_iff.mp hev_z
        refine ⟨(TauCeti.HalfSpaceExtension.upperHalfSpace E ∩ W) ∩ t,
          inter_mem_nhdsWithin _ (ht_open.mem_nhds ht_mem), fun w' hw' ↦ ?_⟩
        have hz' := hg_maps hw'.1
        have hspec := ht_sub w' hw'.2
        have hFk_w' : Fk (φ₁.symm w') = w' := by
          rw [hspec.1 (TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mp hz'.1)]
          exact hright hw'.1
        rw [← hspec.2, hFk_w']
      · have h0 := hFk_at.localInverse_apply_image hFk_diff (by exact_mod_cast hk0)
        change gk (Fk z₀) = z₀ at h0
        rw [hFk_z₀] at h0
        exact h0.symm
  exact ⟨V, W, φ₁.symm, hV_open, h0_V, hV_U, hW_open, hf0_W, hg_smooth, hf_maps, hg_maps,
    hleft, hright⟩

/-- Half-space $C^\infty$ Hadamard factorization at any point `x ∈ range (𝓡∂ (n + 1))`. -/
theorem exists_hadamard_halfSpace {n : ℕ}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : ContDiffOn ℝ ∞ f (range (𝓡∂ (n + 1))))
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ range (𝓡∂ (n + 1))) :
    ∃ a : Fin (n + 1) → (EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
      (∀ i, ContDiffOn ℝ ∞ (a i) (range (𝓡∂ (n + 1)))) ∧
      (∀ i, a i x = fderivWithin ℝ f (range (𝓡∂ (n + 1))) x (EuclideanSpace.single i 1)) ∧
      (∀ y ∈ range (𝓡∂ (n + 1)),
        f y - f x = ∑ i : Fin (n + 1), a i y * (y i - x i)) := by
  let e := halfSpaceLinearEquiv n
  let U := TauCeti.HalfSpaceExtension.upperHalfSpace (EuclideanSpace ℝ (Fin n))
  let F : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := f ∘ e.symm
  have hF : ContDiffOn ℝ ∞ F U :=
    hf.comp e.symm.contDiff.contDiffOn (halfSpaceLinearEquiv_symm_mapsTo_range n)
  -- For each `k : ℕ`, take a `C^(k+1)` extension `G_k` of `F` on `ℝ × ℝ^n` via Hestenes reflection.
  have hex_ext : ∀ k : ℕ, ∃ G : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      ContDiff ℝ (k + 1 : ℕ) G ∧ EqOn G f (range (𝓡∂ (n + 1))) := fun k ↦ by
    obtain ⟨G', hG', hG'_eq⟩ :=
      TauCeti.HalfSpaceExtension.exists_contDiff_extension_halfSpace (k + 1) F
        (hF.of_le (by simp))
    refine ⟨G' ∘ e, hG'.comp e.contDiff, fun y hy ↦ ?_⟩
    simpa [F, e] using hG'_eq (halfSpaceLinearEquiv_mapsTo_upperHalfSpace n hy)
  -- Define `a i y` via the `C^1` extension `G_0` (which depends only on `f` on `range (𝓡∂ (n+1))`).
  obtain ⟨G₀, hG₀, hG₀_eq⟩ := hex_ext 0
  let a : Fin (n + 1) → (EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :=
    fun i y ↦ hadamardFactor G₀ x y (EuclideanSpace.single i 1)
  -- Any two extensions `G, G'` agreeing with `f` on `range (𝓡∂ (n+1))` have equal `hadamardFactor`
  -- on `range (𝓡∂ (n+1))` because `range (𝓡∂ (n+1))` is convex with unique derivatives.
  have hconv : Convex ℝ (range (𝓡∂ (n + 1))) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    intro y hy z hz s t hs ht _
    exact add_nonneg (mul_nonneg hs hy) (mul_nonneg ht hz)
  have huniq : UniqueDiffOn ℝ (range (𝓡∂ (n + 1))) := by
    have hpre : range (𝓡∂ (n + 1)) = e.symm '' U := by
      ext y
      constructor
      · intro hy
        exact ⟨e y, halfSpaceLinearEquiv_mapsTo_upperHalfSpace n hy, e.symm_apply_apply y⟩
      · rintro ⟨p, hp, rfl⟩
        exact halfSpaceLinearEquiv_symm_mapsTo_range n hp
    rw [hpre]
    exact e.symm.uniqueDiffOn_image TauCeti.HalfSpaceExtension.uniqueDiffOn_upperHalfSpace
  have hfderiv_eq : ∀ {G : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {k : ℕ},
      ContDiff ℝ (k + 1 : ℕ) G → EqOn G f (range (𝓡∂ (n + 1))) →
      ∀ z ∈ range (𝓡∂ (n + 1)),
        fderiv ℝ G z = fderivWithin ℝ f (range (𝓡∂ (n + 1))) z := by
    intro G k hG hGeq z hz
    have hdiffG : DifferentiableAt ℝ G z := hG.differentiable (by simp) z
    have h1 : fderiv ℝ G z = fderivWithin ℝ G (range (𝓡∂ (n + 1))) z :=
      (hdiffG.hasFDerivAt.hasFDerivWithinAt.fderivWithin (huniq z hz)).symm
    rw [h1]
    exact fderivWithin_congr hGeq (hGeq hz)
  have hhad_eq : ∀ {G : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {k : ℕ},
      ContDiff ℝ (k + 1 : ℕ) G → EqOn G f (range (𝓡∂ (n + 1))) →
      ∀ y ∈ range (𝓡∂ (n + 1)), hadamardFactor G x y = hadamardFactor G₀ x y := by
    intro G k hG hGeq y hy
    rw [congrFun (hadamardFactor_eq_integral_Icc G x) y,
      congrFun (hadamardFactor_eq_integral_Icc G₀ x) y]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    have hseg : x + t • (y - x) ∈ range (𝓡∂ (n + 1)) := by
      have : x + t • (y - x) = (1 - t) • x + t • y := by module
      rw [this]
      exact hconv hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
    rw [hfderiv_eq hG hGeq _ hseg, hfderiv_eq hG₀ hG₀_eq _ hseg]
  refine ⟨a, fun i ↦ ?_, fun i ↦ ?_, fun y hy ↦ ?_⟩
  · rw [contDiffOn_infty]
    intro k
    obtain ⟨Gk, hGk, hGk_eq⟩ := hex_ext k
    have hGk_had : ContDiff ℝ k (fun y ↦ hadamardFactor Gk x y (EuclideanSpace.single i 1)) :=
      ((ContDiff.contDiff_hadamardFactor_of_succ k Gk
        (by simpa [Nat.cast_add] using hGk) x).clm_apply contDiff_const)
    exact hGk_had.contDiffOn.congr fun y hy ↦ by
      simp only [a, hhad_eq hGk hGk_eq y hy]
  · simp only [a, hadamardFactor_self, hfderiv_eq hG₀ hG₀_eq x hx]
  · have hsub : G₀ y - G₀ x = hadamardFactor G₀ x y (y - x) :=
      (hG₀.of_le (by simp)).sub_eq_hadamardFactor_apply G₀ x y
    rw [← hG₀_eq hy, ← hG₀_eq hx, hsub]
    have hbasis : y - x = ∑ i : Fin (n + 1), (y i - x i) • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    conv_lhs => rw [hbasis]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]

/-- Half-space $C^\infty$ boundary factorization: if `f : ℝ × E → F` is `C^∞` on
`Ico 0 ε ×ˢ U` (with `U` open and `0 < ε`) and vanishes along `{0} × U`, then there is a `C^∞`
map `g` on `Ico 0 ε ×ˢ U` such that `f (t, y) = t • g (t, y)` on `Ico 0 ε ×ˢ U`. -/
theorem exists_contDiffOn_smul_fst_of_zero_on_boundary
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : ℝ × E → F} {U : Set E} {ε : ℝ} (hU : IsOpen U) (hε : 0 < ε)
    (hf : ContDiffOn ℝ ∞ f (Ico 0 ε ×ˢ U))
    (hf0 : ∀ y ∈ U, f (0, y) = 0) :
    ∃ g : ℝ × E → F,
      ContDiffOn ℝ ∞ g (Ico 0 ε ×ˢ U) ∧
      ∀ p ∈ Ico 0 ε ×ˢ U, f p = p.1 • g p := by
  let S : Set (ℝ × E) := Ico 0 ε ×ˢ U
  let g : ℝ × E → F := fun p ↦
    ∫ s in (0 : ℝ)..1, fderivWithin ℝ f S (s * p.1, p.2) ((1 : ℝ), (0 : E))
  have huniqS : UniqueDiffOn ℝ S := (uniqueDiffOn_Ico (0 : ℝ) ε).prod hU.uniqueDiffOn
  have hfk_slab : ∀ k : ℕ, ContDiffOn ℝ (k + 1 : ℕ)
      (TauCeti.HalfSpaceExtension.halfSpaceReflection (k + 2) f) (Ioo (-ε) ε ×ˢ U) := fun k ↦
    TauCeti.HalfSpaceExtension.contDiffOn_halfSpaceReflection_slab (Nat.lt_succ_self (k + 1)) f hU
      (hf.of_le (by simp))
  have hslab_open : IsOpen (Ioo (-ε) ε ×ˢ U) := isOpen_Ioo.prod hU
  have hS_sub_slab : S ⊆ Ioo (-ε) ε ×ˢ U :=
    prod_mono (fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩) Subset.rfl
  have hfderiv_slab : ∀ (k : ℕ) (q : ℝ × E), q ∈ S →
      fderiv ℝ (TauCeti.HalfSpaceExtension.halfSpaceReflection (k + 2) f) q =
        fderivWithin ℝ f S q := by
    intro k q hq
    have hdiff : DifferentiableAt ℝ (TauCeti.HalfSpaceExtension.halfSpaceReflection (k + 2) f) q :=
      ((hfk_slab k).contDiffAt (hslab_open.mem_nhds (hS_sub_slab hq))).differentiableAt (by simp)
    have h1 : fderiv ℝ (TauCeti.HalfSpaceExtension.halfSpaceReflection (k + 2) f) q =
        fderivWithin ℝ (TauCeti.HalfSpaceExtension.halfSpaceReflection (k + 2) f) S q :=
      (hdiff.hasFDerivAt.hasFDerivWithinAt.fderivWithin (huniqS q hq)).symm
    rw [h1]
    exact fderivWithin_congr
      (fun z hz ↦ TauCeti.HalfSpaceExtension.halfSpaceReflection_of_nonneg _ _ hz.1.1)
      (TauCeti.HalfSpaceExtension.halfSpaceReflection_of_nonneg _ _ hq.1.1)
  have hseg_mem : ∀ {p : ℝ × E}, p ∈ S → ∀ s ∈ Icc (0 : ℝ) 1, (s * p.1, p.2) ∈ S := by
    rintro ⟨t, y⟩ ⟨⟨ht0, htε⟩, hy⟩ s ⟨hs0, hs1⟩
    refine ⟨⟨mul_nonneg hs0 ht0, ?_⟩, hy⟩
    calc s * t ≤ 1 * t := mul_le_mul_of_nonneg_right hs1 ht0
      _ = t := one_mul t
      _ < ε := htε
  refine ⟨g, ?_, ?_⟩
  · rw [contDiffOn_infty]
    intro k
    let Fk := TauCeti.HalfSpaceExtension.halfSpaceReflection (k + 2) f
    let hk_int : ℝ × E → F := fun p ↦
      ∫ s in (0 : ℝ)..1, fderiv ℝ Fk (s * p.1, p.2) ((1 : ℝ), (0 : E))
    have hFk_deriv : ContDiffOn ℝ (k : ℕ) (fun q : ℝ × E ↦ fderiv ℝ Fk q ((1 : ℝ), (0 : E)))
        (Ioo (-ε) ε ×ˢ U) := by
      have h1 : ContDiffOn ℝ (k : ℕ) (fderiv ℝ Fk) (Ioo (-ε) ε ×ˢ U) := by
        intro q hq
        have hcd := (hfk_slab k).contDiffAt (hslab_open.mem_nhds hq)
        exact (hcd.fderiv_right (m := (k : ℕ)) (by simp)).contDiffWithinAt
      exact h1.clm_apply contDiffOn_const
    have hhk_smooth : ContDiffOn ℝ (k : ℕ) hk_int (Ioo (-ε) ε ×ˢ U) := by
      let map_seg : (ℝ × E) × ℝ → ℝ × E := fun z ↦ (z.2 * z.1.1, z.1.2)
      have hmap : ContDiff ℝ (k : ℕ) map_seg :=
        (contDiff_snd.mul (contDiff_fst.comp contDiff_fst)).prodMk
          (contDiff_snd.comp contDiff_fst)
      let W : Set ((ℝ × E) × ℝ) := map_seg ⁻¹' (Ioo (-ε) ε ×ˢ U)
      have hW_open : IsOpen W := hslab_open.preimage hmap.continuous
      have hjoint : ContDiffOn ℝ (k : ℕ)
          (fun z : (ℝ × E) × ℝ ↦ fderiv ℝ Fk (map_seg z) ((1 : ℝ), (0 : E))) W :=
        hFk_deriv.comp hmap.contDiffOn fun _ hz ↦ hz
      have hUW : ∀ p ∈ Ioo (-ε) ε ×ˢ U, ∀ s : unitInterval, (p, (s : ℝ)) ∈ W := by
        rintro ⟨t, y⟩ ⟨⟨ht1, ht2⟩, hy⟩ ⟨s, hs0, hs1⟩
        refine ⟨⟨?_, ?_⟩, hy⟩ <;> nlinarith
      have hint := TauCeti.contDiffOn_integral_smul_of_contDiffOn
        (μ := (MeasureTheory.volume : MeasureTheory.Measure unitInterval))
        (g := fun _ : unitInterval ↦ (1 : ℝ))
        (MeasureTheory.integrable_const (1 : ℝ))
        continuous_subtype_val hW_open hjoint hUW
      refine hint.congr fun p _ ↦ ?_
      simp only [hk_int, map_seg, TauCeti.intervalIntegral_eq_integral_unitInterval, one_smul]
    refine (hhk_smooth.mono hS_sub_slab).congr fun p hp ↦ ?_
    simp only [g, hk_int]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    rw [hfderiv_slab k _ (hseg_mem hp s hs)]
  · rintro ⟨t, y⟩ hp
    let F₀ := TauCeti.HalfSpaceExtension.halfSpaceReflection 2 f
    have hF₀_cd : ContDiffOn ℝ (1 : ℕ) F₀ (Ioo (-ε) ε ×ˢ U) := hfk_slab 0
    have hγ : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun r : ℝ ↦ F₀ (r * t, y))
          (t • fderiv ℝ F₀ (s * t, y) ((1 : ℝ), (0 : E))) s := by
      intro s hs
      have hmem : (s * t, y) ∈ Ioo (-ε) ε ×ˢ U := hS_sub_slab (hseg_mem hp s hs)
      have hFd : HasFDerivAt F₀ (fderiv ℝ F₀ (s * t, y)) (s * t, y) :=
        ((hF₀_cd.contDiffAt (hslab_open.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
      have hline : HasDerivAt (fun r : ℝ ↦ (r * t, y)) (t, (0 : E)) s := by
        have h1 : HasDerivAt (fun r : ℝ ↦ r * t) t s := by
          simpa [one_mul] using (hasDerivAt_id s).mul_const t
        exact h1.prodMk (hasDerivAt_const s y)
      have hcomp := hFd.comp_hasDerivAt s hline
      have hvec : (t, (0 : E)) = t • ((1 : ℝ), (0 : E)) := by ext <;> simp
      rwa [hvec, map_smul] at hcomp
    have hcont : ContinuousOn (fun s : ℝ ↦ t • fderiv ℝ F₀ (s * t, y) ((1 : ℝ), (0 : E)))
        (Icc 0 1) := by
      intro s hs
      have hmem : (s * t, y) ∈ Ioo (-ε) ε ×ˢ U := hS_sub_slab (hseg_mem hp s hs)
      have hcd : ContinuousAt (fun q : ℝ × E ↦ fderiv ℝ F₀ q ((1 : ℝ), (0 : E))) (s * t, y) := by
        have h1 : ContDiffAt ℝ 1 F₀ (s * t, y) := hF₀_cd.contDiffAt (hslab_open.mem_nhds hmem)
        exact ((h1.continuousAt_fderiv (by simp)).clm_apply continuousAt_const)
      have hline_cont : ContinuousAt (fun r : ℝ ↦ (r * t, y)) s := by fun_prop
      have hcomp : ContinuousAt (fun r : ℝ ↦ fderiv ℝ F₀ (r * t, y) ((1 : ℝ), (0 : E))) s :=
        ContinuousAt.comp (g := fun q : ℝ × E ↦ fderiv ℝ F₀ q ((1 : ℝ), (0 : E)))
          (f := fun r : ℝ ↦ (r * t, y)) hcd hline_cont
      exact (continuousAt_const.smul hcomp).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hγ s (by rwa [Set.uIcc_of_le zero_le_one] at hs))
      (hcont.intervalIntegrable_of_Icc zero_le_one)
    have h1 : F₀ (1 * t, y) = f (t, y) := by
      rw [one_mul]
      exact TauCeti.HalfSpaceExtension.halfSpaceReflection_of_nonneg _ _ hp.1.1
    have h0 : F₀ (0 * t, y) = 0 := by
      rw [zero_mul]
      exact (TauCeti.HalfSpaceExtension.halfSpaceReflection_of_nonneg 2 f (x := (0, y))
        le_rfl).trans (hf0 y hp.2)
    rw [h1, h0, sub_zero, intervalIntegral.integral_smul] at hftc
    rw [← hftc]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    rw [hfderiv_slab 0 _ (hseg_mem hp s hs)]

end HalfSpaceCalculus

/-! ### Section 2: Derivations and Smooth Vector Fields on Manifolds with Boundary -/

section BoundaryDerivations

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]

/-- Every point derivation on the model half-space `EuclideanHalfSpace (n + 1)` is directional
differentiation along a tangent vector. -/
private theorem tangentToPointDerivation_surjective_halfSpaceModel
    (p : EuclideanHalfSpace (n + 1)) :
    Function.Surjective (tangentToPointDerivation (I := 𝓡∂ (n + 1)) p) := by
  intro D
  let coord : Fin (n + 1) → C^∞⟮𝓡∂ (n + 1), EuclideanHalfSpace (n + 1); ℝ⟯ := fun i ↦
    ⟨fun z ↦ z.1 i, (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff.comp (𝓡∂ (n + 1)).contMDiff⟩
  let v : TangentSpace (𝓡∂ (n + 1)) p := ∑ i : Fin (n + 1), D (coord i) • EuclideanSpace.single i 1
  refine ⟨v, ?_⟩
  ext f
  let f' : C^∞⟮𝓡∂ (n + 1), EuclideanHalfSpace (n + 1); ℝ⟯ := ⟨f, f.contMDiff⟩
  change mvfderiv (𝓡∂ (n + 1)) f' p v = D f'
  have hf_cd : ContDiffOn ℝ ∞ (f' ∘ (𝓡∂ (n + 1)).symm) (range (𝓡∂ (n + 1))) := by
    have h := (contMDiff_iff.mp f'.contMDiff).2
    simpa [chartAt_self_eq, extChartAt] using h p (f' p)
  have hp_mem : p.1 ∈ range (𝓡∂ (n + 1)) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact p.2
  obtain ⟨a, ha_cd, ha_self, ha_eq⟩ := exists_hadamard_halfSpace hf_cd hp_mem
  let aM : Fin (n + 1) → C^∞⟮𝓡∂ (n + 1), EuclideanHalfSpace (n + 1); ℝ⟯ := fun i ↦
    ⟨fun z ↦ a i z.1, fun z ↦ by
      rw [contMDiffAt_iff]
      refine ⟨?_, ?_⟩
      · exact ((ha_cd i).continuousOn.comp continuous_subtype_val.continuousOn
          (fun w _ ↦ by rw [range_modelWithCornersEuclideanHalfSpace]; exact w.2)).continuousAt
          Filter.univ_mem
      · refine ((ha_cd i) z.1
            (by rw [range_modelWithCornersEuclideanHalfSpace]; exact z.2)).congr_of_eventuallyEq
            ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with y hy
          have hy0 : 0 ≤ y 0 := by simpa [range_modelWithCornersEuclideanHalfSpace] using hy
          simp [extChartAt, chartAt_self_eq,
            modelWithCornersEuclideanHalfSpace_symm_apply_of_le hy0]
        · simp [extChartAt, chartAt_self_eq,
            modelWithCornersEuclideanHalfSpace_symm_apply_of_le z.2]⟩
  have hfactor : f' - algebraMap ℝ C^∞⟮𝓡∂ (n + 1), EuclideanHalfSpace (n + 1); ℝ⟯ (f' p) =
      ∑ i : Fin (n + 1),
        aM i * (coord i -
          algebraMap ℝ C^∞⟮𝓡∂ (n + 1), EuclideanHalfSpace (n + 1); ℝ⟯ (coord i p)) := by
    refine TauCeti.sub_algebraMap_eq_sum_mul_sub_algebraMap p f' aM coord fun z ↦ ?_
    have hz_mem : z.1 ∈ range (𝓡∂ (n + 1)) := by
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact z.2
    have hval := ha_eq z.1 hz_mem
    have hfz : (f' ∘ (𝓡∂ (n + 1)).symm) z.1 = f' z := by
      simp [modelWithCornersEuclideanHalfSpace_symm_apply_of_le z.2]
    have hfp : (f' ∘ (𝓡∂ (n + 1)).symm) p.1 = f' p := by
      simp [modelWithCornersEuclideanHalfSpace_symm_apply_of_le p.2]
    rw [hfz, hfp] at hval
    exact hval
  have hD_sub : ∀ q : C^∞⟮𝓡∂ (n + 1), EuclideanHalfSpace (n + 1); ℝ⟯,
      D (q - algebraMap ℝ C^∞⟮𝓡∂ (n + 1), EuclideanHalfSpace (n + 1); ℝ⟯ (q p)) = D q := by
    intro q
    let q' : PointedContMDiffMap ℝ (𝓡∂ (n + 1)) (EuclideanHalfSpace (n + 1)) ∞ p := q
    let c' : PointedContMDiffMap ℝ (𝓡∂ (n + 1)) (EuclideanHalfSpace (n + 1)) ∞ p :=
      algebraMap ℝ C^∞⟮𝓡∂ (n + 1), EuclideanHalfSpace (n + 1); ℝ⟯ (q p)
    have h1 : D (q' - c') = D q' - D c' := D.map_sub q' c'
    have h2 : D c' = 0 := D.map_algebraMap (q p)
    change D (q' - c') = D q'
    rw [h1, h2, sub_zero]
  have hD_mul : ∀ (q₁ q₂ : C^∞⟮𝓡∂ (n + 1), EuclideanHalfSpace (n + 1); ℝ⟯),
      D (q₁ * (q₂ - algebraMap ℝ C^∞⟮𝓡∂ (n + 1), EuclideanHalfSpace (n + 1); ℝ⟯ (q₂ p))) =
        q₁ p * D q₂ := by
    intro q₁ q₂
    let r : C^∞⟮𝓡∂ (n + 1), EuclideanHalfSpace (n + 1); ℝ⟯ :=
      q₂ - algebraMap ℝ C^∞⟮𝓡∂ (n + 1), EuclideanHalfSpace (n + 1); ℝ⟯ (q₂ p)
    let q₁' : PointedContMDiffMap ℝ (𝓡∂ (n + 1)) (EuclideanHalfSpace (n + 1)) ∞ p := q₁
    let r' : PointedContMDiffMap ℝ (𝓡∂ (n + 1)) (EuclideanHalfSpace (n + 1)) ∞ p := r
    have hleib : D (q₁' * r') = q₁ p * D r' + r p * D q₁' := D.leibniz q₁' r'
    have hrp : r p = 0 := by simp [r]
    change D (q₁' * r') = q₁ p * D q₂
    rw [hleib, hrp, zero_mul, add_zero]
    exact congrArg (q₁ p * ·) (hD_sub q₂)
  have hsum : ∀ q : Fin (n + 1) → C^∞⟮𝓡∂ (n + 1), EuclideanHalfSpace (n + 1); ℝ⟯,
      D (∑ i, q i) = ∑ i, D (q i) := fun q ↦ map_sum D q Finset.univ
  have hmvf : ∀ u : TangentSpace (𝓡∂ (n + 1)) p,
      mvfderiv (𝓡∂ (n + 1)) f' p u =
        fderivWithin ℝ (f' ∘ (𝓡∂ (n + 1)).symm) (range (𝓡∂ (n + 1))) p.1 u := by
    intro u
    have hfd := ((hf_cd p.1 hp_mem).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have hdiff : HasMFDerivAt (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) f' p
        (fderivWithin ℝ (f' ∘ (𝓡∂ (n + 1)).symm) (range (𝓡∂ (n + 1))) p.1) :=
      ⟨f'.contMDiff.continuous.continuousAt, hfd⟩
    rw [mvfderiv_apply_eq_mfderiv_apply, hdiff.mfderiv]
    rfl
  calc
    mvfderiv (𝓡∂ (n + 1)) f' p v
        = ∑ i : Fin (n + 1),
            fderivWithin ℝ (f' ∘ (𝓡∂ (n + 1)).symm) (range (𝓡∂ (n + 1))) p.1
              (EuclideanSpace.single i 1) * D (coord i) := by
          rw [hmvf v]
          change fderivWithin ℝ (f' ∘ (𝓡∂ (n + 1)).symm) (range (𝓡∂ (n + 1))) p.1
            (∑ i : Fin (n + 1), D (coord i) • EuclideanSpace.single i 1) = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, smul_eq_mul, mul_comm]
    _ = ∑ i : Fin (n + 1), aM i p * D (coord i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [show aM i p = a i p.1 from rfl, ha_self i]
    _ = D (∑ i : Fin (n + 1),
          aM i * (coord i - algebraMap ℝ C^∞⟮𝓡∂ (n + 1), EuclideanHalfSpace (n + 1); ℝ⟯
            (coord i p))) := by
          rw [hsum]
          exact Finset.sum_congr rfl fun i _ ↦ (hD_mul (aM i) (coord i)).symm
    _ = D (f' - algebraMap ℝ C^∞⟮𝓡∂ (n + 1), EuclideanHalfSpace (n + 1); ℝ⟯ (f' p)) :=
          congrArg D hfactor.symm
    _ = D f' := hD_sub f'

/-- Every point derivation at ANY point (interior or boundary) of a manifold with boundary
modeled on `EuclideanHalfSpace (n + 1)` arises from a tangent vector. -/
theorem tangentToPointDerivation_surjective_halfSpace (x : X) :
    Function.Surjective (tangentToPointDerivation (I := 𝓡∂ (n + 1)) x) := by
  intro D
  -- Build a global `C^∞` map `F : X → EuclideanHalfSpace (n + 1)` with the germ of `chartAt _ x`.
  let b : SmoothBumpFunction (𝓡∂ (n + 1)) x := Classical.choice inferInstance
  have hF_nonneg : ∀ y : X, 0 ≤ (b y • extChartAt (𝓡∂ (n + 1)) x y) 0 := fun y ↦ by
    by_cases hy : y ∈ (chartAt (EuclideanHalfSpace (n + 1)) x).source
    · have h0 : 0 ≤ (extChartAt (𝓡∂ (n + 1)) x y) 0 :=
        (chartAt (EuclideanHalfSpace (n + 1)) x y).2
      exact mul_nonneg b.nonneg h0
    · have hb0 : b y = 0 := by
        by_contra hne
        exact hy (b.support_subset_source hne)
      simp [hb0]
  have hF_vec : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
      (fun y : X ↦ b y • extChartAt (𝓡∂ (n + 1)) x y) :=
    b.contMDiff_smul contMDiffOn_extChartAt
  let F : C^∞⟮𝓡∂ (n + 1), X; 𝓡∂ (n + 1), EuclideanHalfSpace (n + 1)⟯ :=
    ⟨fun y ↦ ⟨b y • extChartAt (𝓡∂ (n + 1)) x y, hF_nonneg y⟩, fun y ↦ by
      rw [contMDiffAt_iff]
      refine ⟨(hF_vec.continuous.subtype_mk hF_nonneg).continuousAt, ?_⟩
      exact (contMDiffAt_iff.mp (hF_vec y)).2⟩
  have hF_ev :
      (F : X → EuclideanHalfSpace (n + 1)) =ᶠ[𝓝 x] chartAt (EuclideanHalfSpace (n + 1)) x := by
    filter_upwards [b.eventuallyEq_one] with y hy
    ext i
    simp [F, hy, extChartAt]
  have hFx : F x = chartAt (EuclideanHalfSpace (n + 1)) x x := hF_ev.eq_of_nhds
  obtain ⟨w, hw⟩ := tangentToPointDerivation_surjective_halfSpaceModel (F x) (fdifferential F x D)
  let v : TangentSpace (𝓡∂ (n + 1)) x := w
  have hv : mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) F x v = w := by
    have hmf : mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) F x =
        mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (chartAt (EuclideanHalfSpace (n + 1)) x) x :=
      hF_ev.mfderiv_eq
    rw [hmf]
    have hch : HasMFDerivAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (chartAt (EuclideanHalfSpace (n + 1)) x) x
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1)))) := by
      refine ⟨(chartAt (EuclideanHalfSpace (n + 1)) x).continuousAt (mem_chart_source _ x), ?_⟩
      refine (hasFDerivWithinAt_id (extChartAt (𝓡∂ (n + 1)) x x)
        (range (𝓡∂ (n + 1)))).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [extChartAt_target_mem_nhdsWithin x] with z hz
        exact (extChartAt (𝓡∂ (n + 1)) x).right_inv hz
      · exact (extChartAt (𝓡∂ (n + 1)) x).right_inv (mem_extChartAt_target x)
    rw [hch.mfderiv]
    rfl
  refine ⟨v, ?_⟩
  ext f
  -- Factor `f` near `x` as `g ∘ F` for a global smooth `g` on `EuclideanHalfSpace (n + 1)`
  -- using a Euclidean `ContDiffBump` restricted to the half-space.
  have htarget_open : IsOpen (chartAt (EuclideanHalfSpace (n + 1)) x).target :=
    (chartAt (EuclideanHalfSpace (n + 1)) x).open_target
  have hFx_tgt : F x ∈ (chartAt (EuclideanHalfSpace (n + 1)) x).target :=
    hFx ▸ mem_chart_target _ x
  obtain ⟨U_euc, hU_euc_open, hU_euc_eq⟩ := isOpen_induced_iff.mp htarget_open
  have hFx_U : (F x).1 ∈ U_euc := by
    have : F x ∈ Subtype.val ⁻¹' U_euc := hU_euc_eq ▸ hFx_tgt
    exact this
  obtain ⟨R, hR_pos, hball_sub⟩ := Metric.isOpen_iff.mp hU_euc_open (F x).1 hFx_U
  let cBump : ContDiffBump (F x).1 :=
    ⟨R / 4, R / 2, by linarith, by linarith⟩
  let c : EuclideanHalfSpace (n + 1) → ℝ := fun z ↦ cBump z.1
  have hc_cd : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ c :=
    cBump.contDiff.contMDiff.comp (𝓡∂ (n + 1)).contMDiff
  have hc_supp_sub : tsupport c ⊆ (chartAt (EuclideanHalfSpace (n + 1)) x).target := by
    have hcomp : tsupport (fun z : EuclideanHalfSpace (n + 1) ↦ cBump z.1) ⊆
        Subtype.val ⁻¹' tsupport cBump :=
      tsupport_comp_subset_preimage cBump (continuous_subtype_val : Continuous (Subtype.val :
        EuclideanHalfSpace (n + 1) → _))
    intro z hz
    have hz_tsupp : z.1 ∈ tsupport cBump := hcomp hz
    have htsupp_sub : tsupport cBump ⊆ Metric.ball (F x).1 R := by
      rw [cBump.tsupport_eq]
      exact Metric.closedBall_subset_ball (by change R / 2 < R; linarith)
    have : z ∈ Subtype.val ⁻¹' U_euc := hball_sub (htsupp_sub hz_tsupp)
    exact hU_euc_eq ▸ this
  let g : C^∞⟮𝓡∂ (n + 1), EuclideanHalfSpace (n + 1); ℝ⟯ :=
    ⟨fun z ↦ c z * f ((chartAt (EuclideanHalfSpace (n + 1)) x).symm z),
      contMDiff_of_tsupport fun z hz ↦ by
        have hzt : z ∈ (chartAt (EuclideanHalfSpace (n + 1)) x).target :=
          hc_supp_sub (tsupport_mul_subset_left (f := c)
            (g := fun w ↦ f ((chartAt (EuclideanHalfSpace (n + 1)) x).symm w)) hz)
        exact (hc_cd z).mul
          (f.contMDiff.contMDiffAt.comp z
            ((contMDiffOn_chart_symm (I := 𝓡∂ (n + 1)) (x := x)).contMDiffAt
              ((chartAt (EuclideanHalfSpace (n + 1)) x).open_target.mem_nhds hzt)))⟩
  have hlocal : (f : X → ℝ) =ᶠ[𝓝 x] (g.comp F : X → ℝ) := by
    have hFt : Tendsto (F : X → EuclideanHalfSpace (n + 1)) (𝓝 x) (𝓝 (F x)) :=
      F.contMDiff.continuous.continuousAt
    have hsrc : ∀ᶠ y in 𝓝 x, y ∈ (chartAt (EuclideanHalfSpace (n + 1)) x).source :=
      (chartAt (EuclideanHalfSpace (n + 1)) x).open_source.mem_nhds (mem_chart_source _ x)
    have hc_one : ∀ᶠ z in 𝓝 (F x), c z = 1 :=
      continuous_subtype_val.continuousAt.eventually cBump.eventuallyEq_one
    filter_upwards [hF_ev, hsrc, hFt.eventually hc_one] with y hFy hy hcy
    change f y = c (F y) * f ((chartAt (EuclideanHalfSpace (n + 1)) x).symm (F y))
    rw [hcy, one_mul, hFy, (chartAt (EuclideanHalfSpace (n + 1)) x).left_inv hy]
  rw [(tangentToPointDerivation x v).congr_of_eventuallyEq f (g.comp F) hlocal,
    D.congr_of_eventuallyEq f (g.comp F) hlocal]
  have hpush : fdifferential F x (tangentToPointDerivation x v) =
      tangentToPointDerivation (F x) w := by
    rw [← tangentToPointDerivation_mfderiv F x v, hv]
  exact congrArg (fun d : PointDerivation (𝓡∂ (n + 1)) (F x) ↦ d g) (hpush.trans hw)

/-- Canonical linear equivalence between point derivations and tangent vectors at EVERY point
(interior or boundary) of a smooth manifold with boundary. -/
def boundaryPointDerivationEquivTangentSpace (x : X) :
    PointDerivation (𝓡∂ (n + 1)) x ≃ₗ[ℝ] TangentSpace (𝓡∂ (n + 1)) x :=
  (LinearEquiv.ofBijective (tangentToPointDerivation (I := 𝓡∂ (n + 1)) x)
    ⟨tangentToPointDerivation_injective x,
      tangentToPointDerivation_surjective_halfSpace x⟩).symm

/-- Tangent vector field associated to a real derivation on a manifold with boundary. -/
def realDerivationVectorField
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯) (x : X) :
    TangentSpace (𝓡∂ (n + 1)) x :=
  boundaryPointDerivationEquivTangentSpace x (Derivation.evalAt x δ)

lemma mvfderiv_realDerivationVectorField
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (f : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯) (x : X) :
    mvfderiv (𝓡∂ (n + 1)) f x (realDerivationVectorField δ x) = δ f x := by
  have hsymm : (boundaryPointDerivationEquivTangentSpace x).symm
      (realDerivationVectorField δ x) = Derivation.evalAt x δ :=
    (boundaryPointDerivationEquivTangentSpace x).symm_apply_apply (Derivation.evalAt x δ)
  have htgt : tangentToPointDerivation (I := 𝓡∂ (n + 1)) x (realDerivationVectorField δ x) =
      Derivation.evalAt x δ := by
    have h1 : (boundaryPointDerivationEquivTangentSpace x).symm (realDerivationVectorField δ x) =
        tangentToPointDerivation (I := 𝓡∂ (n + 1)) x (realDerivationVectorField δ x) := by
      simpa only [boundaryPointDerivationEquivTangentSpace, LinearEquiv.symm_symm] using
        (LinearEquiv.ofBijective_apply (tangentToPointDerivation (I := 𝓡∂ (n + 1)) x)
          (realDerivationVectorField δ x))
    exact h1.symm.trans hsymm
  have h2 := congrArg (fun d : PointDerivation (𝓡∂ (n + 1)) x ↦ d f) htgt
  simpa [tangentToPointDerivation_apply, Derivation.evalAt_apply] using h2

/-- The tangent vector field of a real derivation on a manifold with boundary is globally smooth. -/
theorem contMDiff_realDerivationVectorField
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯) :
    ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞ (T% (realDerivationVectorField δ)) := by
  intro x₀
  rw [contMDiffAt_section_iff]
  obtain ⟨F, hF⟩ := TauCeti.exists_contMDiffMap_eventuallyEq_extChartAt (I := 𝓡∂ (n + 1)) x₀
  let b := Module.finBasis ℝ (EuclideanSpace ℝ (Fin (n + 1)))
  let φ (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) :
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (b.coord i)
  let c (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) :
      C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ :=
    ⟨fun y ↦ φ i (F y), (φ i).contMDiff.comp F.contMDiff⟩
  have hsmooth : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
      (fun y ↦ ∑ i, δ (c i) y • b i) x₀ :=
    contMDiffAt_finsetSum fun i _ ↦ (δ (c i)).contMDiff.contMDiffAt.smul contMDiffAt_const
  refine hsmooth.congr_of_eventuallyEq ?_
  have hsource : ∀ᶠ y in 𝓝 x₀, y ∈ (chartAt (EuclideanHalfSpace (n + 1)) x₀).source :=
    (chartAt (EuclideanHalfSpace (n + 1)) x₀).open_source.mem_nhds (mem_chart_source _ x₀)
  filter_upwards [hF.eventuallyEq_nhds, hsource] with y hFy hy
  have hFd : MDiffAt F y := F.contMDiff.mdifferentiable (by simp) y
  have hcoord (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) :
      δ (c i) y = b.coord i (mvfderiv (𝓡∂ (n + 1)) (extChartAt (𝓡∂ (n + 1)) x₀) y
        (realDerivationVectorField δ y)) := by
    rw [← mvfderiv_realDerivationVectorField, ← hFy.mvfderiv_eq]
    change mvfderiv (𝓡∂ (n + 1)) (φ i ∘ F) y (realDerivationVectorField δ y) = _
    rw [mvfderiv_comp y (φ i).mdifferentiableAt hFd, ContinuousLinearMap.comp_apply,
      mvfderiv_eq_fderiv, (φ i).fderiv, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', mvfderiv_apply_eq_mfderiv_apply,
      ContinuousLinearEquiv.coe_coe, NormedSpace.fromTangentSpace_apply]
  have htriv : (trivializationAt (EuclideanSpace ℝ (Fin (n + 1)))
      (TangentSpace (𝓡∂ (n + 1))) x₀ (T% (realDerivationVectorField δ) y)).2 =
      mvfderiv (𝓡∂ (n + 1)) (extChartAt (𝓡∂ (n + 1)) x₀) y (realDerivationVectorField δ y) := by
    have h := Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ)
      (trivializationAt (EuclideanSpace ℝ (Fin (n + 1))) (TangentSpace (𝓡∂ (n + 1))) x₀)
      (b := y) (by simpa using hy) (realDerivationVectorField δ y)
    rw [TangentBundle.continuousLinearMapAt_trivializationAt hy] at h
    rw [mvfderiv_apply_eq_mfderiv_apply]
    exact h.symm
  rw [htriv]
  conv_lhs =>
    rw [← b.sum_repr (mvfderiv (𝓡∂ (n + 1)) (extChartAt (𝓡∂ (n + 1)) x₀) y
      (realDerivationVectorField δ y))]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hcoord, Module.Basis.coord_apply]

end BoundaryDerivations

end Microlocal
