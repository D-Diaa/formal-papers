module

public import PaperLib.Dynamics.Hamiltonian.SymplecticFrame

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Moving-Frame Identities and Tame Bounds for Smooth KAM

Torus-valued moving-frame maps (`torusMap`, `frameL`, `frameG`, `frameW`, `frameOm`, `resError`,
`defectRW`, `torsionS`, `meanTorsion`, `rhsB1`, `rhsB2`), exact differential and zero-mean
symplectic cancellation identities, non-degeneracy invertibility of the averaged torsion operator,
and uniform Moser tame $C^s$ estimates for the smooth ($C^\infty$) KAM Newton step.

## Main declarations

- `Dynamics.torusMap`, `Dynamics.frameL`, `Dynamics.frameG`, `Dynamics.frameW`,
  `Dynamics.frameOm`, `Dynamics.resError`, `Dynamics.defectRW`, `Dynamics.torsionS`,
  `Dynamics.meanTorsion`, `Dynamics.rhsB1`, `Dynamics.rhsB2`: moving-frame objects on the torus.
- `Dynamics.tame_comp_torusMap`: tame $C^k$ composition bound for $g \circ K$.
- `Dynamics.fderiv_resError`, `Dynamics.norm_sympPair_frameL_defectRW_le`,
  `Dynamics.norm_lineDerivR_frameOm_le`, `Dynamics.torusMeanV_frameOm_eq_zero`,
  `Dynamics.torusMeanV_rhsB2_eq_zero`: exact symplectic cancellation and zero-mean identities.
- `Dynamics.exists_meanTorsion_invertible`: uniform invertibility of $\bar S$ for small
  $C^2$-deformation and $|\varepsilon|$.
- `Dynamics.exists_tame_frame_bounds`: uniform Moser tame $C^s$ bounds for all moving-frame maps.
-/

@[expose] public section

namespace Dynamics

open Set Metric
open scoped InnerProductSpace Topology

/-! ### Torus moving-frame maps and basic properties -/

section MovingFrame

variable {ι : Type*}

/-- Torus embedding parameterized by a single phase-space deformation $w = (u, v)$. -/
def torusMap (I₀ : EuclideanSpace ℝ ι)
    (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (φ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  (φ + (w φ).1, I₀ + (w φ).2)

@[simp]
lemma torusMap_apply (I₀ : EuclideanSpace ℝ ι)
    (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (φ : EuclideanSpace ℝ ι) :
    torusMap I₀ w φ = (φ + (w φ).1, I₀ + (w φ).2) := rfl

lemma torusMap_eq_torusEmbedding (I₀ : EuclideanSpace ℝ ι)
    (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    torusMap I₀ w = torusEmbedding I₀ (fun φ ↦ (w φ).1) (fun φ ↦ (w φ).2) := rfl

private lemma torusMap_shift (I₀ : EuclideanSpace ℝ ι)
    {w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hw_per : IsTwoPiPeriodic w) (φ : EuclideanSpace ℝ ι) (k : ι → ℤ) :
    torusMap I₀ w (φ + twoPiLatticeVec k) =
      ((φ + (w φ).1) + twoPiLatticeVec k, I₀ + (w φ).2) := by
  ext <;> simp [torusMap, hw_per φ k]; abel

variable [Fintype ι]

private lemma stdSymp_sub_left (u v w : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    TauCeti.stdSymplecticForm (u - v) w =
      TauCeti.stdSymplecticForm u w - TauCeti.stdSymplecticForm v w := by
  simp only [map_sub, LinearMap.sub_apply]

private lemma stdSymp_sub_right (u v w : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    TauCeti.stdSymplecticForm u (v - w) =
      TauCeti.stdSymplecticForm u v - TauCeti.stdSymplecticForm u w := by
  simp only [map_sub]

private lemma contDiffOn_perturbedHamiltonian
    {D : Set (EuclideanSpace ℝ ι)} {h : EuclideanSpace ℝ ι → ℝ}
    (hh : ContDiffOn ℝ (⊤ : ℕ∞) h D)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    (hf_sm : ContDiffOn ℝ (⊤ : ℕ∞) f (Set.univ ×ˢ D)) (ε : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (perturbedHamiltonian h f ε) (Set.univ ×ˢ D) :=
  (hh.comp (contDiffOn_snd (s := (Set.univ : Set (EuclideanSpace ℝ ι)) ×ˢ D))
    fun _ hx ↦ hx.2).add (contDiffOn_const.mul hf_sm)

private lemma eq_of_inner_right_eq {x y : EuclideanSpace ℝ ι}
    (h : ∀ a : EuclideanSpace ℝ ι, ⟪x, a⟫_ℝ = ⟪y, a⟫_ℝ) : x = y := by
  have h0 : ⟪x - y, x - y⟫_ℝ = 0 := by rw [inner_sub_left, h, sub_self]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h0)

/-- Tangent frame $L(\varphi) = L_0 + Dw(\varphi) = DK(\varphi)$. -/
noncomputable def frameL (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (φ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  flatFrameL + fderiv ℝ w φ
lemma frameL_def (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (φ : EuclideanSpace ℝ ι) : frameL w φ = flatFrameL + fderiv ℝ w φ := rfl

/-- Metric family $G(\varphi) = L(\varphi)^\top L(\varphi)$. -/
noncomputable def frameG (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (φ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  frameMetric (frameL w φ)
lemma frameG_def (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (φ : EuclideanSpace ℝ ι) : frameG w φ = frameMetric (frameL w φ) := rfl

/-- Normal frame family $W(\varphi) = J L(\varphi) G(\varphi)^{-1}$. -/
noncomputable def frameW (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (φ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  frameNormal (frameL w φ)
lemma frameW_def (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (φ : EuclideanSpace ℝ ι) : frameW w φ = frameNormal (frameL w φ) := rfl

/-- Symplectic pullback family $\Omega(\varphi) = L(\varphi)^\top J L(\varphi)$. -/
noncomputable def frameOm (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (φ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  frameOmega (frameL w φ)
lemma frameOm_def (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (φ : EuclideanSpace ℝ ι) : frameOm w φ = frameOmega (frameL w φ) := rfl

/-- Invariance residual $E(\varphi) = L(\varphi)\omega - X_\varepsilon(K(\varphi))$. -/
noncomputable def resError (h : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) (I₀ ω : EuclideanSpace ℝ ι) (ε : ℝ)
    (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (φ : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  frameL w φ ω - perturbedField h f ε (torusMap I₀ w φ)
lemma resError_def (h : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) (I₀ ω : EuclideanSpace ℝ ι) (ε : ℝ)
    (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (φ : EuclideanSpace ℝ ι) :
    resError h f I₀ ω ε w φ = frameL w φ ω - perturbedField h f ε (torusMap I₀ w φ) := rfl

/-- Normal frame invariance defect
$R_W(\varphi) = D_\omega W(\varphi) - DX_\varepsilon(K(\varphi)) W(\varphi)$. -/
noncomputable def defectRW (h : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) (I₀ ω : EuclideanSpace ℝ ι) (ε : ℝ)
    (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (φ : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  lineDerivR (frameW w) ω φ - (fderiv ℝ (perturbedField h f ε) (torusMap I₀ w φ)).comp (frameW w φ)
lemma defectRW_def (h : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) (I₀ ω : EuclideanSpace ℝ ι) (ε : ℝ)
    (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (φ : EuclideanSpace ℝ ι) :
    defectRW h f I₀ ω ε w φ = lineDerivR (frameW w) ω φ -
      (fderiv ℝ (perturbedField h f ε) (torusMap I₀ w φ)).comp (frameW w φ) := rfl

/-- Torsion operator $S(\varphi) = W(\varphi)^\top J R_W(\varphi)$. -/
noncomputable def torsionS (h : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) (I₀ ω : EuclideanSpace ℝ ι) (ε : ℝ)
    (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (φ : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  sympPair (frameW w φ) (defectRW h f I₀ ω ε w φ)
lemma torsionS_def (h : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) (I₀ ω : EuclideanSpace ℝ ι) (ε : ℝ)
    (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (φ : EuclideanSpace ℝ ι) :
    torsionS h f I₀ ω ε w φ = sympPair (frameW w φ) (defectRW h f I₀ ω ε w φ) := rfl

/-- Torus-averaged torsion operator $\bar S = \int_{\mathbb{T}^\iota} S(\varphi)\,d\varphi$. -/
noncomputable def meanTorsion (h : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) (I₀ ω : EuclideanSpace ℝ ι) (ε : ℝ)
    (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  torusMeanV (torsionS h f I₀ ω ε w)
lemma meanTorsion_def (h : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) (I₀ ω : EuclideanSpace ℝ ι) (ε : ℝ)
    (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    meanTorsion h f I₀ ω ε w = torusMeanV (torsionS h f I₀ ω ε w) := rfl

/-- Symplectic normal projection of the residual $b_2(\varphi) = L(\varphi)^\top J E(\varphi)$. -/
noncomputable def rhsB2 (h : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) (I₀ ω : EuclideanSpace ℝ ι) (ε : ℝ)
    (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (φ : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  adjL (frameL w φ) (sympJ (resError h f I₀ ω ε w φ))
lemma rhsB2_def (h : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) (I₀ ω : EuclideanSpace ℝ ι) (ε : ℝ)
    (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (φ : EuclideanSpace ℝ ι) :
    rhsB2 h f I₀ ω ε w φ = adjL (frameL w φ) (sympJ (resError h f I₀ ω ε w φ)) := rfl

/-- Symplectic tangent projection of the residual $b_1(\varphi) = W(\varphi)^\top J E(\varphi)$. -/
noncomputable def rhsB1 (h : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) (I₀ ω : EuclideanSpace ℝ ι) (ε : ℝ)
    (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (φ : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  adjL (frameW w φ) (sympJ (resError h f I₀ ω ε w φ))
lemma rhsB1_def (h : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) (I₀ ω : EuclideanSpace ℝ ι) (ε : ℝ)
    (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (φ : EuclideanSpace ℝ ι) :
    rhsB1 h f I₀ ω ε w φ = adjL (frameW w φ) (sympJ (resError h f I₀ ω ε w φ)) := rfl

lemma fderiv_torusMap (I₀ : EuclideanSpace ℝ ι)
    {w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hw : Differentiable ℝ w) (φ : EuclideanSpace ℝ ι) :
    fderiv ℝ (torusMap I₀ w) φ = frameL w φ := by
  have heq : torusMap I₀ w = fun x ↦ (flatFrameL x + ((0 : EuclideanSpace ℝ ι), I₀)) + w x := by
    funext x; ext <;> simp [torusMap]
  rw [heq]
  have hfd : HasFDerivAt (fun x ↦ (flatFrameL x + ((0 : EuclideanSpace ℝ ι), I₀)) + w x)
      (flatFrameL + fderiv ℝ w φ) φ :=
    (flatFrameL.hasFDerivAt.add_const _).add (hw φ).hasFDerivAt
  exact hfd.fderiv

lemma frameL_sub_flatFrameL
    (w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (φ : EuclideanSpace ℝ ι) :
    frameL w φ - flatFrameL = fderiv ℝ w φ := by
  simp [frameL]

lemma isTwoPiPeriodic_frameL
    {w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hw_per : IsTwoPiPeriodic w) : IsTwoPiPeriodic (frameL w) := fun θ k ↦ by
  simp only [frameL, hw_per.fderiv_self θ k]

lemma contDiff_frameL
    {w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hw_sm : ContDiff ℝ (⊤ : ℕ∞) w) : ContDiff ℝ (⊤ : ℕ∞) (frameL w) :=
  contDiff_const.add (hw_sm.fderiv_right (m := (⊤ : ℕ∞)) (by simp))

lemma isSmoothBounded_frameL
    {w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hw_sm : ContDiff ℝ (⊤ : ℕ∞) w) (hw_per : IsTwoPiPeriodic w) :
    IsSmoothBounded (frameL w) :=
  (isTwoPiPeriodic_frameL hw_per).isSmoothBounded (contDiff_frameL hw_sm)

lemma cNorm_frameL_le (k : ℕ)
    {w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hw_sm : ContDiff ℝ (⊤ : ℕ∞) w) (hw_per : IsTwoPiPeriodic w) :
    cNorm k (frameL w) ≤ 1 + cNorm (k + 1) w := by
  have hsb := hw_per.isSmoothBounded hw_sm
  have h1 := cNorm_add_le k (isSmoothBounded_const (flatFrameL (ι := ι))) hsb.fderiv_self
  rw [cNorm_const] at h1
  exact h1.trans (add_le_add norm_flatFrameL_le (cNorm_fderiv_le k w))

/-- Exact tame composition bound for `g ∘ torusMap I₀ w` on a uniform derivative strip. -/
theorem tame_comp_torusMap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D)
    {I₀ : EuclideanSpace ℝ ι} {r₀ : ℝ} (hr₀_sub : Metric.closedBall I₀ r₀ ⊆ D)
    {g : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → F}
    (hg_sm : ContDiffOn ℝ (⊤ : ℕ∞) g (Set.univ ×ˢ D))
    {w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hw_sm : ContDiff ℝ (⊤ : ℕ∞) w) (hw_per : IsTwoPiPeriodic w)
    (hw_ball : ∀ φ, ‖(w φ).2‖ ≤ r₀) (hw1 : cNorm 1 w ≤ 1)
    (k : ℕ) {Cg : ℝ} (hCg0 : 0 ≤ Cg)
    (hCg : ∀ j ≤ k, ∀ x ∈ Set.univ ×ˢ Metric.closedBall I₀ r₀, ‖iteratedFDeriv ℝ j g x‖ ≤ Cg) :
    cNorm k (g ∘ torusMap I₀ w) ≤
      (∑ j ∈ Finset.range (k + 1), (j.factorial : ℝ) * ((3 : ℝ) ^ (j ^ 2) * 2) ^ j) *
        Cg * (2 + cNorm k w) := by
  have hsb := hw_per.isSmoothBounded hw_sm
  have hopen : IsOpen ((Set.univ : Set (EuclideanSpace ℝ ι)) ×ˢ D) := isOpen_univ.prod hD
  have hK_sm : ContDiff ℝ (⊤ : ℕ∞) (torusMap I₀ w) :=
    (contDiff_id.add hw_sm.fst).prodMk (contDiff_const.add hw_sm.snd)
  have hK_mem : ∀ φ, torusMap I₀ w φ ∈ Set.univ ×ˢ Metric.closedBall I₀ r₀ := fun φ ↦
    ⟨mem_univ _, by simpa [Metric.mem_closedBall, dist_eq_norm, torusMap] using hw_ball φ⟩
  have hrange : Set.range (torusMap I₀ w) ⊆ Set.univ ×ˢ D := by
    rintro _ ⟨φ, rfl⟩; exact ⟨mem_univ _, hr₀_sub (hK_mem φ).2⟩
  let aff : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
    fun x ↦ flatFrameL x + ((0 : EuclideanSpace ℝ ι), I₀)
  have hK_eq : torusMap I₀ w = aff + w := by
    funext x; ext <;> simp [torusMap, aff]
  have hK_it_ge2 : ∀ j, 2 ≤ j → ∀ φ, iteratedFDeriv ℝ j (torusMap I₀ w) φ =
      iteratedFDeriv ℝ j w φ := by
    intro j hj φ
    have haff : ContDiff ℝ (⊤ : ℕ∞) aff :=
      (flatFrameL (ι := ι)).contDiff.add (contDiff_const (c := ((0 : EuclideanSpace ℝ ι), I₀)))
    rw [hK_eq, iteratedFDeriv_add_apply (haff.contDiffAt.of_le (by simp))
      (hw_sm.contDiffAt.of_le (by simp))]
    have haff0 : iteratedFDeriv ℝ j aff φ = 0 := by
      rcases Nat.exists_eq_add_of_le' hj with ⟨m, rfl⟩
      have hfd_aff : fderiv ℝ aff = fun _ ↦ flatFrameL :=
        funext fun x ↦ (flatFrameL.hasFDerivAt.add_const _).fderiv
      rw [show m + 2 = (m + 1) + 1 from rfl, iteratedFDeriv_succ_eq_comp_right,
        Function.comp_apply, show (fun y ↦ fderiv ℝ aff y) = fun _ ↦ flatFrameL from hfd_aff,
        iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m), Pi.zero_apply, map_zero]
    rw [haff0, zero_add]
  have hK1 : ∀ φ, ‖iteratedFDeriv ℝ 1 (torusMap I₀ w) φ‖ ≤ 2 := fun φ ↦ by
    rw [norm_iteratedFDeriv_one, fderiv_torusMap I₀ (hw_sm.differentiable (by simp)) φ, frameL]
    calc ‖flatFrameL + fderiv ℝ w φ‖
        ≤ ‖flatFrameL (ι := ι)‖ + ‖fderiv ℝ w φ‖ := norm_add_le _ _
      _ ≤ 1 + cNorm 1 w := add_le_add norm_flatFrameL_le (norm_fderiv_le_cNorm_one hsb φ)
      _ ≤ 2 := by linarith
  have hK_bdd : ∀ j, 1 ≤ j →
      BddAbove (Set.range fun φ : EuclideanSpace ℝ ι ↦ ‖iteratedFDeriv ℝ j (torusMap I₀ w) φ‖) := by
    intro j hj
    by_cases hj1 : j = 1
    · subst hj1; refine ⟨2, ?_⟩; rintro _ ⟨φ, rfl⟩; exact hK1 φ
    · have hj2 : 2 ≤ j := by omega
      refine (hsb.2 j).mono ?_
      rintro _ ⟨φ, rfl⟩; exact ⟨φ, congrArg norm (hK_it_ge2 j hj2 φ).symm⟩
  have htc := tame_comp_cNorm hopen hrange hg_sm hK_sm hK_bdd k hCg0
    (fun j hj φ ↦ hCg j hj (torusMap I₀ w φ) (hK_mem φ)) (by norm_num : (1 : ℝ) ≤ 2) hK1
  have hsum_le : ∑ j ∈ Finset.Icc 1 k, derivSup j (torusMap I₀ w) ≤ 1 + cNorm k w := by
    by_cases hk0 : k = 0
    · subst hk0
      have h0 : Finset.Icc 1 0 = ∅ := rfl
      rw [h0, Finset.sum_empty]
      linarith [cNorm_nonneg 0 w]
    · have h1k : 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.2 ⟨le_rfl, Nat.pos_of_ne_zero hk0⟩
      rw [← Finset.add_sum_erase (Finset.Icc 1 k) (fun j ↦ derivSup j (torusMap I₀ w)) h1k]
      have hd1 : derivSup 1 (torusMap I₀ w) ≤ 1 + derivSup 1 w := by
        refine derivSup_le fun φ ↦ ?_
        rw [norm_iteratedFDeriv_one, fderiv_torusMap I₀ (hw_sm.differentiable (by simp)) φ, frameL]
        calc ‖flatFrameL + fderiv ℝ w φ‖
            ≤ ‖flatFrameL (ι := ι)‖ + ‖fderiv ℝ w φ‖ := norm_add_le _ _
          _ ≤ 1 + derivSup 1 w := add_le_add norm_flatFrameL_le (by
              rw [← norm_iteratedFDeriv_one]; exact norm_iteratedFDeriv_le_derivSup (hsb.2 1) φ)
      have hrest : ∑ j ∈ (Finset.Icc 1 k).erase 1, derivSup j (torusMap I₀ w) =
          ∑ j ∈ (Finset.Icc 1 k).erase 1, derivSup j w := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjne : j ≠ 1 := (Finset.mem_erase.1 hj).1
        have hj1 : 1 ≤ j := (Finset.mem_Icc.1 (Finset.mem_erase.1 hj).2).1
        have hj2 : 2 ≤ j := by omega
        exact le_antisymm
          (derivSup_le fun φ ↦ by
            rw [hK_it_ge2 j hj2 φ]; exact norm_iteratedFDeriv_le_derivSup (hsb.2 j) φ)
          (derivSup_le fun φ ↦ by
            rw [← hK_it_ge2 j hj2 φ]; exact norm_iteratedFDeriv_le_derivSup (hK_bdd j hj1) φ)
      rw [hrest]
      have hcomb : derivSup 1 w + ∑ j ∈ (Finset.Icc 1 k).erase 1, derivSup j w =
          ∑ j ∈ Finset.Icc 1 k, derivSup j w :=
        Finset.add_sum_erase (Finset.Icc 1 k) (fun j ↦ derivSup j w) h1k
      have hsub_le : ∑ j ∈ Finset.Icc 1 k, derivSup j w ≤ cNorm k w :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun j hj ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_Icc.1 hj).2))
          (fun j _ _ ↦ derivSup_nonneg j w)
      linarith
  refine htc.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

/-! #### Exact differential and zero-mean identities -/

lemma fderiv_resError
    {D : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D)
    {h : EuclideanSpace ℝ ι → ℝ} (hh : ContDiffOn ℝ (⊤ : ℕ∞) h D)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    (hf_sm : ContDiffOn ℝ (⊤ : ℕ∞) f (Set.univ ×ˢ D))
    (I₀ ω : EuclideanSpace ℝ ι) (ε : ℝ)
    {w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hw_sm : ContDiff ℝ (⊤ : ℕ∞) w) (hwD : ∀ φ, I₀ + (w φ).2 ∈ D)
    (φ : EuclideanSpace ℝ ι) :
    fderiv ℝ (resError h f I₀ ω ε w) φ =
      lineDerivR (frameL w) ω φ -
        (fderiv ℝ (perturbedField h f ε) (torusMap I₀ w φ)).comp (frameL w φ) := by
  let K := torusMap I₀ w
  let X := perturbedField h f ε
  have hK_sm : ContDiff ℝ (⊤ : ℕ∞) K :=
    (contDiff_id.add hw_sm.fst).prodMk (contDiff_const.add hw_sm.snd)
  have hX_at : DifferentiableAt ℝ X (K φ) :=
    ((contDiffOn_perturbedField hD hh hf_sm ε).contDiffAt
      ((isOpen_univ.prod hD).mem_nhds ⟨mem_univ _, hwD φ⟩)).differentiableAt (by simp)
  have hL_eq : frameL w = fderiv ℝ K := funext fun x ↦
    (fderiv_torusMap I₀ (hw_sm.differentiable (by simp)) x).symm
  have h1 : HasFDerivAt (fun x ↦ frameL w x ω)
      ((ContinuousLinearMap.apply ℝ _ ω).comp (fderiv ℝ (frameL w) φ)) φ := by
    change HasFDerivAt ((ContinuousLinearMap.apply ℝ _ ω) ∘ frameL w) _ φ
    exact (ContinuousLinearMap.apply ℝ _ ω).hasFDerivAt.comp φ
      ((contDiff_frameL hw_sm).differentiable (by simp) φ).hasFDerivAt
  have h2 : HasFDerivAt (X ∘ K) ((fderiv ℝ X (K φ)).comp (frameL w φ)) φ := by
    rw [hL_eq]
    exact hX_at.hasFDerivAt.comp φ (hK_sm.differentiable (by simp) φ).hasFDerivAt
  have hsub := h1.sub h2
  have hfun : resError h f I₀ ω ε w = (fun x ↦ frameL w x ω) - X ∘ K := rfl
  rw [hfun, hsub.fderiv]
  refine ContinuousLinearMap.ext fun a ↦ ?_
  simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    lineDerivR_def]
  congr 1
  rw [hL_eq]
  exact ((hK_sm.contDiffAt (x := φ)).of_le
    (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).isSymmSndFDerivAt
    (by norm_num [minSmoothness_of_isRCLikeNormedField]) a ω

lemma contDiff_frameG_inv_and_frameW
    {w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hw_sm : ContDiff ℝ (⊤ : ℕ∞) w) (hw_per : IsTwoPiPeriodic w)
    (hw1 : cNorm 1 w ≤ 1 / 64) :
    ContDiff ℝ (⊤ : ℕ∞) (frameG w) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun φ ↦ (frameG w φ).inverse) ∧
      ContDiff ℝ (⊤ : ℕ∞) (frameW w) ∧
      IsTwoPiPeriodic (frameG w) ∧
      IsTwoPiPeriodic (fun φ ↦ (frameG w φ).inverse) ∧
      IsTwoPiPeriodic (frameW w) := by
  have hsb := hw_per.isSmoothBounded hw_sm
  have hL_sm : ContDiff ℝ (⊤ : ℕ∞) (frameL w) := contDiff_frameL hw_sm
  have hL_per : IsTwoPiPeriodic (frameL w) := isTwoPiPeriodic_frameL hw_per
  have hG_sm : ContDiff ℝ (⊤ : ℕ∞) (frameG w) := by
    have heq : frameG w =
        (fun p ↦ (metricBL (ι := ι)) p.1 p.2) ∘ fun φ ↦ (frameL w φ, frameL w φ) :=
      funext fun φ ↦ (metricBL_apply (frameL w φ) (frameL w φ)).symm
    rw [heq]
    exact (metricBL (ι := ι)).isBoundedBilinearMap.contDiff.comp (hL_sm.prodMk hL_sm)
  have hG_per : IsTwoPiPeriodic (frameG w) := fun φ k ↦ by simp only [frameG, hL_per φ k]
  have hGinv_pt : ∀ φ, (frameG w φ).IsInvertible := fun φ ↦ by
    have hLsmall : ‖frameL w φ - flatFrameL‖ ≤ 1 / 64 := by
      rw [frameL_sub_flatFrameL]; exact (norm_fderiv_le_cNorm_one hsb φ).trans hw1
    exact (frame_small_estimates hLsmall).2.2.1
  have hGinv_sm : ContDiff ℝ (⊤ : ℕ∞) (fun φ ↦ (frameG w φ).inverse) :=
    contDiff_iff_contDiffAt.2 fun φ ↦ (hG_sm.contDiffAt (x := φ)).clm_inverse (hGinv_pt φ)
  have hGinv_per : IsTwoPiPeriodic (fun φ ↦ (frameG w φ).inverse) := fun φ k ↦ by
    simp only [hG_per φ k]
  have hW_sm : ContDiff ℝ (⊤ : ℕ∞) (frameW w) := by
    let comp1 := ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)
      (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    have hcomp : ContDiff ℝ (⊤ : ℕ∞) (fun φ ↦ (frameL w φ).comp (frameG w φ).inverse) :=
      comp1.isBoundedBilinearMap.contDiff.comp (hL_sm.prodMk hGinv_sm)
    exact (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ ι)
      (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
      (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) sympJ).contDiff.comp hcomp
  have hW_per : IsTwoPiPeriodic (frameW w) := fun φ k ↦ by
    simp only [frameW, hL_per φ k]
  exact ⟨hG_sm, hGinv_sm, hW_sm, hG_per, hGinv_per, hW_per⟩

/-- Pointwise bound on the directional derivative $D_\omega W(\varphi)$ in terms of `cNorm 2 w`. -/
lemma norm_lineDerivR_frameW_le
    {w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hw_sm : ContDiff ℝ (⊤ : ℕ∞) w) (hw_per : IsTwoPiPeriodic w)
    (hw1 : cNorm 1 w ≤ 1 / 64) (ω φ : EuclideanSpace ℝ ι) :
    ‖lineDerivR (frameW w) ω φ‖ ≤ 70 * cNorm 2 w * ‖ω‖ := by
  have hsb := hw_per.isSmoothBounded hw_sm
  have hc2 : 0 ≤ cNorm 2 w := cNorm_nonneg 2 w
  have hLsmall : ‖frameL w φ - flatFrameL‖ ≤ 1 / 64 := by
    rw [frameL_sub_flatFrameL]; exact (norm_fderiv_le_cNorm_one hsb φ).trans hw1
  obtain ⟨hLnorm, _, hGinv, hGinv_norm, _, _, _, _⟩ := frame_small_estimates hLsmall
  have hL_diff : DifferentiableAt ℝ (frameL w) φ :=
    (contDiff_frameL hw_sm).differentiable (by simp) φ
  have hG_sm := (contDiff_frameG_inv_and_frameW hw_sm hw_per hw1).1
  have hGi_sm := (contDiff_frameG_inv_and_frameW hw_sm hw_per hw1).2.1
  have hfd_L : ‖fderiv ℝ (frameL w) φ‖ ≤ cNorm 2 w := by
    have heq : fderiv ℝ (frameL w) φ = fderiv ℝ (fderiv ℝ w) φ := by
      change fderiv ℝ (fun x ↦ flatFrameL + fderiv ℝ w x) φ = _
      exact fderiv_const_add _
    rw [heq, ← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact norm_iteratedFDeriv_le_cNorm le_rfl (hsb.2 2) φ
  have hfd_G : ‖fderiv ℝ (frameG w) φ‖ ≤ 8 * cNorm 2 w := by
    have hG_eq : frameG w = fun x ↦ (metricBL (ι := ι)) (frameL w x) (frameL w x) :=
      funext fun x ↦ (metricBL_apply _ _).symm
    have hGq : fderiv ℝ (frameG w) φ =
        (metricBL (ι := ι)).precompR _ (frameL w φ) (fderiv ℝ (frameL w) φ) +
        (metricBL (ι := ι)).precompL _ (fderiv ℝ (frameL w) φ) (frameL w φ) := by
      rw [hG_eq]; exact (metricBL (ι := ι)).fderiv_of_bilinear hL_diff hL_diff
    rw [hGq]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hval : ((metricBL (ι := ι)).precompR _ (frameL w φ) (fderiv ℝ (frameL w) φ) +
        (metricBL (ι := ι)).precompL _ (fderiv ℝ (frameL w) φ) (frameL w φ)) v =
        (adjL (frameL w φ)).comp (fderiv ℝ (frameL w) φ v) +
        (adjL (fderiv ℝ (frameL w) φ v)).comp (frameL w φ) := by
      simp only [add_apply, ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
        ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply, metricBL_apply]
    rw [hval]
    have hLv : ‖fderiv ℝ (frameL w) φ v‖ ≤ cNorm 2 w * ‖v‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hfd_L (norm_nonneg v))
    have hadjL : ‖adjL (frameL w φ)‖ ≤ 4 :=
      (norm_adjL_apply_le _).trans (by linarith)
    have h1 : ‖(adjL (frameL w φ)).comp (fderiv ℝ (frameL w) φ v)‖ ≤ 4 * cNorm 2 w * ‖v‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
        (mul_le_mul hadjL hLv (norm_nonneg _) (by norm_num)).trans_eq (by ring)
    have h2 : ‖(adjL (fderiv ℝ (frameL w) φ v)).comp (frameL w φ)‖ ≤ 4 * cNorm 2 w * ‖v‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
        (mul_le_mul ((norm_adjL_apply_le _).trans (mul_le_mul_of_nonneg_left hLv (by norm_num)))
          hLnorm (norm_nonneg _) (by positivity)).trans_eq (by ring)
    exact (norm_add_le _ _).trans (by linarith)
  have hfd_Gi : ‖fderiv ℝ (fun x ↦ (frameG w x).inverse) φ‖ ≤ 32 * cNorm 2 w := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [(hG_sm.differentiable (by simp) φ).fderiv_clm_inverse hGinv v, norm_neg]
    have hGv : ‖fderiv ℝ (frameG w) φ v‖ ≤ 8 * cNorm 2 w * ‖v‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hfd_G (norm_nonneg v))
    calc ‖(frameG w φ).inverse.comp ((fderiv ℝ (frameG w) φ v).comp (frameG w φ).inverse)‖
        ≤ ‖(frameG w φ).inverse‖ * (‖fderiv ℝ (frameG w) φ v‖ * ‖(frameG w φ).inverse‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 2 * (8 * cNorm 2 w * ‖v‖ * 2) :=
          mul_le_mul hGinv_norm (mul_le_mul hGv hGinv_norm (norm_nonneg _) (by positivity))
            (by positivity) (by norm_num)
      _ = 32 * cNorm 2 w * ‖v‖ := by ring
  let comp1 := ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
  let compJ := ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ ι)
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) sympJ
  have hLG_diff : DifferentiableAt ℝ (fun x ↦ comp1 (frameL w x) (frameG w x).inverse) φ :=
    (comp1.hasFDerivAt_of_bilinear hL_diff.hasFDerivAt
      (hGi_sm.differentiable (by simp) φ).hasFDerivAt).differentiableAt
  have hW_fd : fderiv ℝ (frameW w) φ =
      compJ.comp (fderiv ℝ (fun x ↦ comp1 (frameL w x) (frameG w x).inverse) φ) :=
    (compJ.hasFDerivAt.comp φ hLG_diff.hasFDerivAt).fderiv
  rw [lineDerivR_def, hW_fd, ContinuousLinearMap.comp_apply,
    comp1.fderiv_of_bilinear hL_diff (hGi_sm.differentiable (by simp) φ)]
  simp only [add_apply, ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
    comp1, compJ, ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply]
  have h1 : ‖(frameL w φ).comp (fderiv ℝ (fun x ↦ (frameG w x).inverse) φ ω)‖ ≤
      64 * cNorm 2 w * ‖ω‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul hLnorm ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hfd_Gi (norm_nonneg ω))) (norm_nonneg _) (by norm_num)).trans_eq
        (by ring)
  have h2 : ‖(fderiv ℝ (frameL w) φ ω).comp (frameG w φ).inverse‖ ≤ 2 * cNorm 2 w * ‖ω‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hfd_L (norm_nonneg ω))) hGinv_norm (norm_nonneg _)
        (by positivity)).trans_eq (by ring)
  calc ‖sympJ.comp _‖
      ≤ ‖sympJ (ι := ι)‖ * ‖_ + _‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (64 * cNorm 2 w * ‖ω‖ + 2 * cNorm 2 w * ‖ω‖) :=
        mul_le_mul norm_sympJ_le ((norm_add_le _ _).trans (add_le_add h1 h2))
          (norm_nonneg _) zero_le_one
    _ ≤ 70 * cNorm 2 w * ‖ω‖ := by
        have := norm_nonneg ω; nlinarith

private lemma lineDerivR_stdSymplecticForm_clm
    {A B : EuclideanSpace ℝ ι → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) (hB : ContDiff ℝ (⊤ : ℕ∞) B)
    (ω a b φ : EuclideanSpace ℝ ι) :
    lineDerivR (fun x ↦ TauCeti.stdSymplecticForm (A x a) (B x b)) ω φ =
      TauCeti.stdSymplecticForm (lineDerivR A ω φ a) (B φ b) +
      TauCeti.stdSymplecticForm (A φ a) (lineDerivR B ω φ b) := by
  have hfa : HasFDerivAt (fun x ↦ A x a)
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) a).comp
        (fderiv ℝ A φ)) φ :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) a).hasFDerivAt.comp φ
      (hA.differentiable (by simp) φ).hasFDerivAt
  have hfb : HasFDerivAt (fun x ↦ B x b)
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) b).comp
        (fderiv ℝ B φ)) φ :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) b).hasFDerivAt.comp φ
      (hB.differentiable (by simp) φ).hasFDerivAt
  let fstCLM := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)
  let sndCLM := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)
  have hfd : HasFDerivAt
      (fun x ↦ ⟪(A x a).1, (B x b).2⟫_ℝ - ⟪(A x a).2, (B x b).1⟫_ℝ) _ φ :=
    ((fstCLM.hasFDerivAt (x := A φ a)).comp φ hfa |>.inner ℝ
      ((sndCLM.hasFDerivAt (x := B φ b)).comp φ hfb)).sub
      ((sndCLM.hasFDerivAt (x := A φ a)).comp φ hfa |>.inner ℝ
        ((fstCLM.hasFDerivAt (x := B φ b)).comp φ hfb))
  have hfun : (fun x ↦ TauCeti.stdSymplecticForm (A x a) (B x b)) =
      fun x ↦ ⟪(A x a).1, (B x b).2⟫_ℝ - ⟪(A x a).2, (B x b).1⟫_ℝ :=
    funext fun x ↦ TauCeti.stdSymplecticForm_apply _ _
  rw [lineDerivR_def, hfun, hfd.fderiv]
  simp only [sub_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, fstCLM, sndCLM,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.apply_apply,
    lineDerivR_def, TauCeti.stdSymplecticForm_apply]
  ring

/-- Key symplectic cancellation: `‖L(φ)ᵀ J R_W(φ)‖ ≤ 2 ‖W(φ)‖ ‖DE(φ)‖`. -/
lemma norm_sympPair_frameL_defectRW_le
    {D : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D)
    {h : EuclideanSpace ℝ ι → ℝ} (hh : ContDiffOn ℝ (⊤ : ℕ∞) h D)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    (hf_sm : ContDiffOn ℝ (⊤ : ℕ∞) f (Set.univ ×ˢ D))
    (I₀ ω : EuclideanSpace ℝ ι) (ε : ℝ)
    {w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hw_sm : ContDiff ℝ (⊤ : ℕ∞) w) (hw_per : IsTwoPiPeriodic w)
    (hw1 : cNorm 1 w ≤ 1 / 64) (hwD : ∀ φ, I₀ + (w φ).2 ∈ D)
    (φ : EuclideanSpace ℝ ι) :
    ‖sympPair (frameL w φ) (defectRW h f I₀ ω ε w φ)‖ ≤
      2 * ‖frameW w φ‖ * ‖fderiv ℝ (resError h f I₀ ω ε w) φ‖ := by
  have hsb := hw_per.isSmoothBounded hw_sm
  have hW_sm := (contDiff_frameG_inv_and_frameW hw_sm hw_per hw1).2.2.1
  have hL_sm : ContDiff ℝ (⊤ : ℕ∞) (frameL w) := contDiff_frameL hw_sm
  have hH_at : ContDiffAt ℝ 2 (perturbedHamiltonian h f ε) (torusMap I₀ w φ) :=
    ((contDiffOn_perturbedHamiltonian hh hf_sm ε).contDiffAt
      ((isOpen_univ.prod hD).mem_nhds ⟨mem_univ _, hwD φ⟩)).of_le (by simp)
  have hinner : ∀ a b : EuclideanSpace ℝ ι,
      ⟪sympPair (frameL w φ) (defectRW h f I₀ ω ε w φ) a, b⟫_ℝ =
        -TauCeti.stdSymplecticForm (frameW w φ a) (fderiv ℝ (resError h f I₀ ω ε w) φ b) := by
    intro a b
    have hconst : (fun x ↦ TauCeti.stdSymplecticForm (frameW w x a) (frameL w x b)) =
        fun _ ↦ -⟪a, b⟫_ℝ := funext fun x ↦ by
      have hLx : ‖frameL w x - flatFrameL‖ ≤ 1 / 64 := by
        rw [frameL_sub_flatFrameL]; exact (norm_fderiv_le_cNorm_one hsb x).trans hw1
      have hGinv := (frame_small_estimates hLx).2.2.1
      rw [← inner_sympPair_left, frameW, sympPair_self_frameNormal hGinv]
      simp
    have h0 : lineDerivR
        (fun x ↦ TauCeti.stdSymplecticForm (frameW w x a) (frameL w x b)) ω φ = 0 := by
      rw [hconst, lineDerivR_def, fderiv_const_apply]; rfl
    rw [lineDerivR_stdSymplecticForm_clm hW_sm hL_sm ω a b φ] at h0
    have hsymp : TauCeti.stdSymplecticForm
        (fderiv ℝ (perturbedField h f ε) (torusMap I₀ w φ) (frameW w φ a)) (frameL w φ b) +
        TauCeti.stdSymplecticForm (frameW w φ a)
          (fderiv ℝ (perturbedField h f ε) (torusMap I₀ w φ) (frameL w φ b)) = 0 :=
      (TauCeti.stdSymplecticForm
        (V := EuclideanSpace ℝ ι)).apply_fderiv_hamiltonianVectorField_add
        hH_at (frameW w φ a) (frameL w φ b)
    rw [inner_sympPair_left, defectRW, sub_apply, ContinuousLinearMap.comp_apply,
      fderiv_resError hD hh hf_sm I₀ ω ε hw_sm hwD φ, sub_apply, ContinuousLinearMap.comp_apply,
      stdSymp_sub_left, stdSymp_sub_right]
    linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a ↦ ?_
  set v := sympPair (frameL w φ) (defectRW h f I₀ ω ε w φ) a
  by_cases hv : v = 0
  · rw [hv, norm_zero]; positivity
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hsq : ‖v‖ ^ 2 ≤ 2 * ‖frameW w φ‖ * ‖fderiv ℝ (resError h f I₀ ω ε w) φ‖ * ‖a‖ * ‖v‖ := by
      rw [← real_inner_self_eq_norm_sq, hinner a v]
      calc -TauCeti.stdSymplecticForm (frameW w φ a) (fderiv ℝ (resError h f I₀ ω ε w) φ v)
          ≤ |TauCeti.stdSymplecticForm (frameW w φ a) (fderiv ℝ (resError h f I₀ ω ε w) φ v)| :=
            neg_le_abs _
        _ ≤ 2 * ‖frameW w φ a‖ * ‖fderiv ℝ (resError h f I₀ ω ε w) φ v‖ :=
            abs_stdSymplecticForm_le _ _
        _ ≤ 2 * (‖frameW w φ‖ * ‖a‖) * (‖fderiv ℝ (resError h f I₀ ω ε w) φ‖ * ‖v‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (by norm_num))
              (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) (by positivity)
        _ = 2 * ‖frameW w φ‖ * ‖fderiv ℝ (resError h f I₀ ω ε w) φ‖ * ‖a‖ * ‖v‖ := by ring
    nlinarith

/-- Directional derivative of the isotropy defect $\Omega(\varphi)$ is controlled by $DE$. -/
lemma norm_lineDerivR_frameOm_le
    {D : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D)
    {h : EuclideanSpace ℝ ι → ℝ} (hh : ContDiffOn ℝ (⊤ : ℕ∞) h D)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    (hf_sm : ContDiffOn ℝ (⊤ : ℕ∞) f (Set.univ ×ˢ D))
    (I₀ ω : EuclideanSpace ℝ ι) (ε : ℝ)
    {w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hw_sm : ContDiff ℝ (⊤ : ℕ∞) w) (hwD : ∀ φ, I₀ + (w φ).2 ∈ D)
    (φ : EuclideanSpace ℝ ι) :
    ‖lineDerivR (frameOm w) ω φ‖ ≤
      4 * ‖frameL w φ‖ * ‖fderiv ℝ (resError h f I₀ ω ε w) φ‖ := by
  have hL_sm : ContDiff ℝ (⊤ : ℕ∞) (frameL w) := contDiff_frameL hw_sm
  have hOm_sm : ContDiff ℝ (⊤ : ℕ∞) (frameOm w) := by
    have heq : frameOm w =
        (fun p ↦ (sympPairBL (ι := ι)) p.1 p.2) ∘ fun x ↦ (frameL w x, frameL w x) :=
      funext fun x ↦ (sympPairBL_apply (frameL w x) (frameL w x)).symm
    rw [heq]
    exact (sympPairBL (ι := ι)).isBoundedBilinearMap.contDiff.comp (hL_sm.prodMk hL_sm)
  have hH_at : ContDiffAt ℝ 2 (perturbedHamiltonian h f ε) (torusMap I₀ w φ) :=
    ((contDiffOn_perturbedHamiltonian hh hf_sm ε).contDiffAt
      ((isOpen_univ.prod hD).mem_nhds ⟨mem_univ _, hwD φ⟩)).of_le (by simp)
  have hinner : ∀ a b : EuclideanSpace ℝ ι,
      ⟪lineDerivR (frameOm w) ω φ a, b⟫_ℝ =
        TauCeti.stdSymplecticForm (fderiv ℝ (resError h f I₀ ω ε w) φ a) (frameL w φ b) +
        TauCeti.stdSymplecticForm (frameL w φ a) (fderiv ℝ (resError h f I₀ ω ε w) φ b) := by
    intro a b
    let ev : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) →L[ℝ] ℝ :=
      (innerSL ℝ b).comp (ContinuousLinearMap.apply ℝ _ a)
    have hfd_ev := ev.hasFDerivAt.comp φ (hOm_sm.differentiable (by simp) φ).hasFDerivAt
    have hfun_ev : ev ∘ frameOm w =
        fun x ↦ TauCeti.stdSymplecticForm (frameL w x a) (frameL w x b) := funext fun x ↦ by
      change ⟪b, frameOm w x a⟫_ℝ = _
      rw [real_inner_comm, frameOm, frameOmega_def, inner_sympPair_left]
    have hld_eq : ⟪lineDerivR (frameOm w) ω φ a, b⟫_ℝ =
        lineDerivR (fun x ↦ TauCeti.stdSymplecticForm (frameL w x a) (frameL w x b)) ω φ := by
      rw [← hfun_ev]
      simp only [lineDerivR_def, hfd_ev.fderiv, ContinuousLinearMap.comp_apply]
      change ⟪(fderiv ℝ (frameOm w) φ ω) a, b⟫_ℝ = ⟪b, (fderiv ℝ (frameOm w) φ ω) a⟫_ℝ
      rw [real_inner_comm]
    rw [hld_eq, lineDerivR_stdSymplecticForm_clm hL_sm hL_sm ω a b φ]
    have hsymp : TauCeti.stdSymplecticForm
        (fderiv ℝ (perturbedField h f ε) (torusMap I₀ w φ) (frameL w φ a)) (frameL w φ b) +
        TauCeti.stdSymplecticForm (frameL w φ a)
          (fderiv ℝ (perturbedField h f ε) (torusMap I₀ w φ) (frameL w φ b)) = 0 :=
      (TauCeti.stdSymplecticForm
        (V := EuclideanSpace ℝ ι)).apply_fderiv_hamiltonianVectorField_add
        hH_at (frameL w φ a) (frameL w φ b)
    rw [fderiv_resError hD hh hf_sm I₀ ω ε hw_sm hwD φ, sub_apply, sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      stdSymp_sub_left, stdSymp_sub_right]
    linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a ↦ ?_
  set v := lineDerivR (frameOm w) ω φ a
  by_cases hv : v = 0
  · rw [hv, norm_zero]; positivity
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
    let dE := fderiv ℝ (resError h f I₀ ω ε w) φ
    have hsq : ‖v‖ ^ 2 ≤ 4 * ‖frameL w φ‖ * ‖dE‖ * ‖a‖ * ‖v‖ := by
      rw [← real_inner_self_eq_norm_sq, hinner a v]
      have h1 : TauCeti.stdSymplecticForm (dE a) (frameL w φ v) ≤
          2 * ‖frameL w φ‖ * ‖dE‖ * ‖a‖ * ‖v‖ :=
        (le_abs_self _).trans <| (abs_stdSymplecticForm_le _ _).trans <|
          (mul_le_mul (mul_le_mul_of_nonneg_left (dE.le_opNorm a) (by norm_num))
            ((frameL w φ).le_opNorm v) (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have h2 : TauCeti.stdSymplecticForm (frameL w φ a) (dE v) ≤
          2 * ‖frameL w φ‖ * ‖dE‖ * ‖a‖ * ‖v‖ :=
        (le_abs_self _).trans <| (abs_stdSymplecticForm_le _ _).trans <|
          (mul_le_mul (mul_le_mul_of_nonneg_left ((frameL w φ).le_opNorm a) (by norm_num))
            (dE.le_opNorm v) (norm_nonneg _) (by positivity)).trans_eq (by ring)
      linarith
    nlinarith

lemma torusMeanV_frameOm_eq_zero
    {w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hw_sm : ContDiff ℝ (⊤ : ℕ∞) w) (hw_per : IsTwoPiPeriodic w) :
    torusMeanV (frameOm w) = 0 := by
  have hOm_sm : ContDiff ℝ (⊤ : ℕ∞) (frameOm w) := by
    have heq : frameOm w =
        (fun p ↦ (sympPairBL (ι := ι)) p.1 p.2) ∘ fun x ↦ (frameL w x, frameL w x) :=
      funext fun x ↦ (sympPairBL_apply (frameL w x) (frameL w x)).symm
    rw [heq]
    exact (sympPairBL (ι := ι)).isBoundedBilinearMap.contDiff.comp
      ((contDiff_frameL hw_sm).prodMk (contDiff_frameL hw_sm))
  have hOm_per : IsTwoPiPeriodic (frameOm w) := fun φ k ↦ by
    simp only [frameOm, isTwoPiPeriodic_frameL hw_per φ k]
  refine ContinuousLinearMap.ext fun a ↦ eq_of_inner_right_eq fun b ↦ ?_
  rw [zero_apply, inner_zero_left]
  let ev : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) →L[ℝ] ℝ :=
    (innerSL ℝ b).comp (ContinuousLinearMap.apply ℝ _ a)
  have hcomm := torusMeanV_comp_clm ev hOm_sm.continuous hOm_per
  have hlhs : ev (torusMeanV (frameOm w)) = ⟪torusMeanV (frameOm w) a, b⟫_ℝ := by
    change ⟪b, torusMeanV (frameOm w) a⟫_ℝ = _
    rw [real_inner_comm]
  rw [← hlhs, ← hcomm]
  let K₀ := torusEmbedding (0 : EuclideanSpace ℝ ι) (fun x ↦ (w x).1) (fun x ↦ (w x).2)
  have hfun : ev ∘ frameOm w = fun φ ↦
      TauCeti.stdSymplecticForm (fderiv ℝ K₀ φ a) (fderiv ℝ K₀ φ b) := funext fun φ ↦ by
    have hfd := fderiv_torusMap (0 : EuclideanSpace ℝ ι) (hw_sm.differentiable (by simp)) φ
    have hK0 : K₀ = torusMap 0 w := rfl
    rw [hK0, hfd]
    change ⟪b, frameOm w φ a⟫_ℝ = _
    rw [real_inner_comm, frameOm, frameOmega_def, inner_sympPair_left]
  rw [hfun]
  exact torusMeanV_symplectic_pullback_eq_zero 0 hw_sm.fst hw_sm.snd
    (fun θ k ↦ congrArg Prod.fst (hw_per θ k)) (fun θ k ↦ congrArg Prod.snd (hw_per θ k)) a b

lemma torusMeanV_rhsB2_eq_zero
    {D : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D)
    {h : EuclideanSpace ℝ ι → ℝ} (hh : ContDiffOn ℝ (⊤ : ℕ∞) h D)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    (hf_per : IsAnglePeriodicOn f D) (hf_sm : ContDiffOn ℝ (⊤ : ℕ∞) f (Set.univ ×ˢ D))
    (I₀ ω : EuclideanSpace ℝ ι) (ε : ℝ)
    {w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hw_sm : ContDiff ℝ (⊤ : ℕ∞) w) (hw_per : IsTwoPiPeriodic w)
    (hwD : ∀ φ, I₀ + (w φ).2 ∈ D) :
    torusMeanV (rhsB2 h f I₀ ω ε w) = 0 := by
  have hK_sm : ContDiff ℝ (⊤ : ℕ∞) (torusMap I₀ w) :=
    (contDiff_id.add hw_sm.fst).prodMk (contDiff_const.add hw_sm.snd)
  have hH_sm := contDiffOn_perturbedHamiltonian hh hf_sm ε
  have hX_sm := contDiffOn_perturbedField hD hh hf_sm ε
  have hX_per := isAnglePeriodicOn_perturbedField (h := h) hD hf_per ε
  have hres_sm : ContDiff ℝ (⊤ : ℕ∞) (resError h f I₀ ω ε w) :=
    ((contDiff_frameL hw_sm).clm_apply contDiff_const).sub
      (hX_sm.comp_contDiff hK_sm fun φ ↦ ⟨mem_univ _, hwD φ⟩)
  have hres_per : IsTwoPiPeriodic (resError h f I₀ ω ε w) := fun φ k ↦ by
    simp only [resError, isTwoPiPeriodic_frameL hw_per φ k, torusMap_shift I₀ hw_per φ k]
    rw [hX_per (φ + (w φ).1) (I₀ + (w φ).2) (hwD φ) k]; rfl
  have hb2_sm : ContDiff ℝ (⊤ : ℕ∞) (rhsB2 h f I₀ ω ε w) := by
    have heq : rhsB2 h f I₀ ω ε w =
        (fun p ↦ (sympEvalBL (ι := ι)) p.1 p.2) ∘ fun φ ↦ (frameL w φ, resError h f I₀ ω ε w φ) :=
      funext fun φ ↦ (sympEvalBL_apply (frameL w φ) (resError h f I₀ ω ε w φ)).symm
    rw [heq]
    exact (sympEvalBL (ι := ι)).isBoundedBilinearMap.contDiff.comp
      ((contDiff_frameL hw_sm).prodMk hres_sm)
  have hb2_per : IsTwoPiPeriodic (rhsB2 h f I₀ ω ε w) := fun φ k ↦ by
    simp only [rhsB2, isTwoPiPeriodic_frameL hw_per φ k, hres_per φ k]
  refine eq_of_inner_right_eq fun a ↦ ?_
  rw [inner_zero_left]
  have hcomm := torusMeanV_comp_clm (innerSL ℝ a) hb2_sm.continuous hb2_per
  have hlhs : (innerSL ℝ a) (torusMeanV (rhsB2 h f I₀ ω ε w)) =
      ⟪torusMeanV (rhsB2 h f I₀ ω ε w), a⟫_ℝ := by
    change ⟪a, torusMeanV (rhsB2 h f I₀ ω ε w)⟫_ℝ = _; rw [real_inner_comm]
  rw [← hlhs, ← hcomm]
  let g1 : EuclideanSpace ℝ ι → ℝ := fun φ ↦ TauCeti.stdSymplecticForm
    (fderiv ℝ (torusEmbedding I₀ (fun x ↦ (w x).1) (fun x ↦ (w x).2)) φ ω)
    (fderiv ℝ (torusEmbedding I₀ (fun x ↦ (w x).1) (fun x ↦ (w x).2)) φ a)
  let g2 : EuclideanSpace ℝ ι → ℝ := lineDerivR (perturbedHamiltonian h f ε ∘ torusMap I₀ w) a
  have hHK_sm : ContDiff ℝ (⊤ : ℕ∞) (perturbedHamiltonian h f ε ∘ torusMap I₀ w) :=
    hH_sm.comp_contDiff hK_sm fun φ ↦ ⟨mem_univ _, hwD φ⟩
  have hHK_per : IsTwoPiPeriodic (perturbedHamiltonian h f ε ∘ torusMap I₀ w) := fun φ k ↦ by
    simp only [Function.comp_apply, perturbedHamiltonian_def, torusMap_shift I₀ hw_per φ k]
    simp only [hf_per (φ + (w φ).1) (I₀ + (w φ).2) (hwD φ) k, torusMap]
  have hfun : (innerSL ℝ a) ∘ rhsB2 h f I₀ ω ε w = g1 - g2 := funext fun φ ↦ by
    have hfdK := fderiv_torusMap I₀ (hw_sm.differentiable (by simp)) φ
    have hfdHK : HasFDerivAt (perturbedHamiltonian h f ε ∘ torusMap I₀ w)
        ((fderiv ℝ (perturbedHamiltonian h f ε) (torusMap I₀ w φ)).comp (frameL w φ)) φ := by
      rw [← hfdK]
      have hmem : torusMap I₀ w φ ∈ Set.univ ×ˢ D := ⟨mem_univ _, hwD φ⟩
      have hH_at := hH_sm.contDiffAt ((isOpen_univ.prod hD).mem_nhds hmem)
      exact (hH_at.differentiableAt (by simp)).hasFDerivAt.comp φ
        (hK_sm.differentiable (by simp) φ).hasFDerivAt
    change ⟪a, adjL (frameL w φ) (sympJ (resError h f I₀ ω ε w φ))⟫_ℝ = g1 φ - g2 φ
    rw [real_inner_comm, inner_adjL_sympJ_left, resError, stdSymp_sub_left]
    have hham : TauCeti.stdSymplecticForm (perturbedField h f ε (torusMap I₀ w φ)) (frameL w φ a) =
        fderiv ℝ (perturbedHamiltonian h f ε) (torusMap I₀ w φ) (frameL w φ a) :=
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).apply_hamiltonianVectorField _ _ _
    rw [hham]
    simp only [g1, g2, lineDerivR_def, hfdHK.fderiv, ContinuousLinearMap.comp_apply,
      ← torusMap_eq_torusEmbedding, hfdK]
  have hg1_sm : ContDiff ℝ (⊤ : ℕ∞) g1 := by
    have hfd_eq : (fun x ↦ fderiv ℝ (torusEmbedding I₀ (fun y ↦ (w y).1) (fun y ↦ (w y).2)) x) =
        frameL w := funext fun x ↦ fderiv_torusMap I₀ (hw_sm.differentiable (by simp)) x
    have h1 : g1 = fun x ↦ ⟪(frameL w x ω).1, (frameL w x a).2⟫_ℝ -
        ⟪(frameL w x ω).2, (frameL w x a).1⟫_ℝ := funext fun x ↦ by
      simp only [g1, hfd_eq, TauCeti.stdSymplecticForm_apply]
    rw [h1]
    have ha := (contDiff_frameL hw_sm).clm_apply (contDiff_const (c := a))
    have hω := (contDiff_frameL hw_sm).clm_apply (contDiff_const (c := ω))
    exact (hω.fst.inner ℝ ha.snd).sub (hω.snd.inner ℝ ha.fst)
  have hg1_per : IsTwoPiPeriodic g1 := fun φ k ↦ by
    have hfd_eq : ∀ x, fderiv ℝ (torusEmbedding I₀ (fun y ↦ (w y).1) (fun y ↦ (w y).2)) x =
        frameL w x := fun x ↦ fderiv_torusMap I₀ (hw_sm.differentiable (by simp)) x
    simp only [g1, hfd_eq, isTwoPiPeriodic_frameL hw_per φ k]
  have hg2_c : Continuous g2 :=
    (hHK_sm.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous.clm_apply continuous_const
  have hg2_per : IsTwoPiPeriodic g2 := fun φ k ↦ by
    simp only [g2, lineDerivR_def, hHK_per.fderiv_self φ k]
  rw [hfun, torusMeanV_sub hg1_sm.continuous hg1_per hg2_c hg2_per,
    torusMeanV_symplectic_pullback_eq_zero I₀ hw_sm.fst hw_sm.snd
      (fun θ k ↦ congrArg Prod.fst (hw_per θ k)) (fun θ k ↦ congrArg Prod.snd (hw_per θ k)) ω a,
    torusMeanV_lineDerivR_real hHK_sm hHK_per a, sub_zero]

/-! #### Torsion non-degeneracy and averaged invertibility -/

lemma torsionS_zero
    {D : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D)
    {h : EuclideanSpace ℝ ι → ℝ} (hh : ContDiffOn ℝ (⊤ : ℕ∞) h D)
    {I₀ : EuclideanSpace ℝ ι} (hI₀ : I₀ ∈ D)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ} (ω φ : EuclideanSpace ℝ ι) :
    torsionS h f I₀ ω 0 0 φ = -(fderiv ℝ (gradient h) I₀) := by
  let w0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι := 0
  have hL0 : frameL w0 = fun _ ↦ flatFrameL := funext fun x ↦ by simp [frameL, w0]
  have hW0 : frameW w0 = fun _ ↦ flatFrameW := funext fun x ↦ by simp [frameW, hL0]
  have hld0 : lineDerivR (frameW w0) ω φ = 0 := by
    rw [hW0, lineDerivR_def, fderiv_const_apply]; rfl
  refine ContinuousLinearMap.ext fun a ↦ eq_of_inner_right_eq fun b ↦ ?_
  change ⟪sympPair (frameW w0 φ) (defectRW h f I₀ ω 0 w0 φ) a, b⟫_ℝ = _
  rw [inner_sympPair_left, defectRW, hld0, hW0, zero_sub, neg_apply,
    ContinuousLinearMap.comp_apply]
  have hK0 : torusMap I₀ w0 φ = (φ, I₀) := by simp [torusMap, w0]
  rw [hK0, fderiv_perturbedField_zero_apply hD hh hI₀ φ a]
  simp only [TauCeti.stdSymplecticForm_apply, flatFrameW_apply, Prod.fst_neg, Prod.snd_neg,
    inner_neg_left, inner_zero_right, sub_zero, neg_apply]

lemma isInvertible_neg_hessian
    {h : EuclideanSpace ℝ ι → ℝ} {I₀ : EuclideanSpace ℝ ι}
    (hnd : IsKolmogorovNondegenerate h I₀) :
    (-(fderiv ℝ (gradient h) I₀)).IsInvertible := by
  let A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := -(fderiv ℝ (gradient h) I₀)
  have hbij : Function.Bijective A := by
    refine ⟨fun x y hxy ↦ hnd.2.2.1 (neg_inj.1 hxy), fun y ↦ ?_⟩
    obtain ⟨x, hx⟩ := hnd.2.2.2 (-y)
    exact ⟨x, by simp [A, hx]⟩
  let e : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι :=
    (LinearEquiv.ofBijective A.toLinearMap hbij).toContinuousLinearEquiv
  have he : A = (e : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  change A.IsInvertible
  rw [he]
  exact ContinuousLinearMap.isInvertible_equiv (f := e)

/-- Uniform invertibility of the averaged torsion operator `meanTorsion` for small `cNorm 2 w`
and small `|ε|`. -/
theorem exists_meanTorsion_invertible
    {D : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D)
    {h : EuclideanSpace ℝ ι → ℝ} (hh : ContDiffOn ℝ (⊤ : ℕ∞) h D)
    {I₀ : EuclideanSpace ℝ ι} (hI₀ : I₀ ∈ D)
    (hnd : IsKolmogorovNondegenerate h I₀)
    {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_sub : Metric.closedBall I₀ r₀ ⊆ D)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    (hf_per : IsAnglePeriodicOn f D) (hf_sm : ContDiffOn ℝ (⊤ : ℕ∞) f (Set.univ ×ˢ D))
    (ω : EuclideanSpace ℝ ι) :
    ∃ η₂ > 0, η₂ ≤ min (1 / 64) (r₀ / 2) ∧ ∃ ε₁ > 0, ε₁ ≤ 1 ∧ ∃ M_S > 0,
      ∀ ε : ℝ, |ε| ≤ ε₁ →
      ∀ w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        ContDiff ℝ (⊤ : ℕ∞) w → IsTwoPiPeriodic w → cNorm 2 w ≤ η₂ →
          (meanTorsion h f I₀ ω ε w).IsInvertible ∧
            ‖(meanTorsion h f I₀ ω ε w).inverse‖ ≤ M_S := by
  let S₀ : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := -(fderiv ℝ (gradient h) I₀)
  have hS₀_inv : S₀.IsInvertible := isInvertible_neg_hessian hnd
  set M₀ : ℝ := max 1 ‖S₀.inverse‖
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_uniform_bounds_perturbedField hD hh hr₀_sub hf_per hf_sm 1
  obtain ⟨C_lip, hClip0, hClip⟩ :=
    norm_fderiv_perturbedField_sub_zero_le hD hh hr₀_pos hr₀_sub hf_per hf_sm
  set K_S : ℝ := 8 * (70 * ‖ω‖ + 28 * C₁ + 8 * C_lip + 1)
  have hKS_pos : 0 < K_S := by positivity
  set η₂ : ℝ := min (min (1 / 64) (r₀ / 2)) (1 / (4 * M₀ * K_S))
  set ε₁ : ℝ := min 1 (1 / (4 * M₀ * K_S))
  have hη₂_pos : 0 < η₂ := by positivity
  have hε₁_pos : 0 < ε₁ := by positivity
  refine ⟨η₂, hη₂_pos, min_le_left _ _, ε₁, hε₁_pos, min_le_left _ _, 2 * M₀, by positivity,
    fun ε hε w hw_sm hw_per hw2 ↦ ?_⟩
  have hsb := hw_per.isSmoothBounded hw_sm
  have hw_le64 : cNorm 2 w ≤ 1 / 64 := hw2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hw_ler : cNorm 2 w ≤ r₀ / 2 := hw2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hw1 : cNorm 1 w ≤ 1 / 64 := (cNorm_mono (by norm_num) w).trans hw_le64
  have hε1 : |ε| ≤ 1 := hε.trans (min_le_left _ _)
  have hW0_norm : ‖flatFrameW (ι := ι)‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul norm_sympJ_le norm_flatFrameL_le (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hS_diff : ∀ φ, ‖torsionS h f I₀ ω ε w φ - S₀‖ ≤ K_S * (cNorm 2 w + |ε|) := by
    intro φ
    have hLsmall : ‖frameL w φ - flatFrameL‖ ≤ 1 / 64 := by
      rw [frameL_sub_flatFrameL]; exact (norm_fderiv_le_cNorm_one hsb φ).trans hw1
    obtain ⟨_, _, _, _, hWsub, hWnorm, _, _⟩ := frame_small_estimates hLsmall
    have hK_mem : torusMap I₀ w φ ∈ Set.univ ×ˢ Metric.closedBall I₀ r₀ := ⟨mem_univ _, by
      have : ‖(w φ).2‖ ≤ r₀ / 2 := (norm_snd_le (w φ)).trans
        ((norm_apply_le_cNorm (k := 2) hsb φ).trans hw_ler)
      simpa [Metric.mem_closedBall, dist_eq_norm, torusMap] using show ‖(w φ).2‖ ≤ r₀ by linarith⟩
    have hX1 : ‖fderiv ℝ (perturbedField h f ε) (torusMap I₀ w φ)‖ ≤ C₁ := by
      rw [← norm_iteratedFDeriv_one]; exact hC₁ ε hε1 _ hK_mem
    have hX0_1 : ‖fderiv ℝ (perturbedField h f 0) ((torusMap I₀ w φ).1, I₀)‖ ≤ C₁ := by
      rw [← norm_iteratedFDeriv_one]
      exact hC₁ 0 (by simp) _ ⟨mem_univ _, Metric.mem_closedBall_self hr₀_pos.le⟩
    have hld_W : ‖lineDerivR (frameW w) ω φ‖ ≤ 70 * cNorm 2 w * ‖ω‖ :=
      norm_lineDerivR_frameW_le hw_sm hw_per hw1 ω φ
    let RW₀ := -((fderiv ℝ (perturbedField h f 0) ((torusMap I₀ w φ).1, I₀)).comp flatFrameW)
    have hS₀_eq : sympPair flatFrameW RW₀ = S₀ := by
      refine ContinuousLinearMap.ext fun a ↦ eq_of_inner_right_eq fun b ↦ ?_
      rw [inner_sympPair_left]
      change TauCeti.stdSymplecticForm
          (-(fderiv ℝ (perturbedField h f 0) ((torusMap I₀ w φ).1, I₀) (flatFrameW a)))
          (flatFrameW b) = ⟪S₀ a, b⟫_ℝ
      rw [fderiv_perturbedField_zero_apply hD hh hI₀ _ a]
      simp only [S₀, TauCeti.stdSymplecticForm_apply, flatFrameW_apply, Prod.fst_neg, Prod.snd_neg,
        inner_neg_left, inner_zero_right, sub_zero, neg_apply]
    have hRW_diff : ‖defectRW h f I₀ ω ε w φ - RW₀‖ ≤
        70 * cNorm 2 w * ‖ω‖ + 14 * C₁ * cNorm 2 w + C_lip * (cNorm 2 w + |ε|) := by
      let t1 := lineDerivR (frameW w) ω φ
      let t2 := (fderiv ℝ (perturbedField h f ε) (torusMap I₀ w φ)).comp (frameW w φ - flatFrameW)
      let t3 := (fderiv ℝ (perturbedField h f ε) (torusMap I₀ w φ) -
        fderiv ℝ (perturbedField h f 0) ((torusMap I₀ w φ).1, I₀)).comp flatFrameW
      have heq : defectRW h f I₀ ω ε w φ - RW₀ = t1 - t2 - t3 := by
        refine ContinuousLinearMap.ext fun a ↦ ?_
        simp only [defectRW, RW₀, t1, t2, t3, sub_apply, neg_apply,
          ContinuousLinearMap.comp_apply, map_sub]
        abel
      rw [heq]
      have h1 : ‖t2‖ ≤ 14 * C₁ * cNorm 2 w := by
        calc ‖t2‖ ≤ ‖fderiv ℝ (perturbedField h f ε) (torusMap I₀ w φ)‖ *
                ‖frameW w φ - flatFrameW‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ C₁ * (14 * ‖frameL w φ - flatFrameL‖) :=
              mul_le_mul hX1 hWsub (norm_nonneg _) hC₁0
          _ ≤ C₁ * (14 * cNorm 2 w) := by
              rw [frameL_sub_flatFrameL]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                ((norm_fderiv_le_cNorm_one hsb φ).trans (cNorm_mono (by norm_num) w))
                (by norm_num)) hC₁0
          _ = 14 * C₁ * cNorm 2 w := by ring
      have h2 : ‖t3‖ ≤ C_lip * (cNorm 2 w + |ε|) := by
        calc ‖t3‖ ≤ ‖fderiv ℝ (perturbedField h f ε) (torusMap I₀ w φ) -
                fderiv ℝ (perturbedField h f 0) ((torusMap I₀ w φ).1, I₀)‖ *
              ‖flatFrameW (ι := ι)‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (C_lip * (‖(torusMap I₀ w φ).2 - I₀‖ + |ε|)) * 1 :=
              mul_le_mul (hClip ε hε1 _ hK_mem) hW0_norm (norm_nonneg _)
                (mul_nonneg hClip0 (by positivity))
          _ ≤ C_lip * (cNorm 2 w + |ε|) := by
              rw [mul_one]
              have hv : ‖(torusMap I₀ w φ).2 - I₀‖ ≤ cNorm 2 w := by
                simpa [torusMap] using (norm_snd_le (w φ)).trans
                  (norm_apply_le_cNorm (k := 2) hsb φ)
              exact mul_le_mul_of_nonneg_left (by linarith) hClip0
      have htri : ‖t1 - t2 - t3‖ ≤ ‖t1‖ + ‖t2‖ + ‖t3‖ := by
        linarith [norm_sub_le (t1 - t2) t3, norm_sub_le t1 t2]
      linarith
    have hRW0_norm : ‖RW₀‖ ≤ C₁ := by
      rw [norm_neg]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul hX0_1 hW0_norm (norm_nonneg _) hC₁0).trans_eq (mul_one C₁))
    have hSsplit : torsionS h f I₀ ω ε w φ - S₀ =
        sympPair (frameW w φ) (defectRW h f I₀ ω ε w φ - RW₀) +
        sympPair (frameW w φ - flatFrameW) RW₀ := by
      rw [← hS₀_eq]
      refine ContinuousLinearMap.ext fun a ↦ ?_
      simp only [torsionS, sympPair_apply, sub_apply, add_apply, map_sub]
      abel
    rw [hSsplit]
    have hpair_bd : ∀ A B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        ‖sympPair A B‖ ≤ 2 * ‖A‖ * ‖B‖ := fun A B ↦
      (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
        mul_le_mul (norm_adjL_apply_le A)
          ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_of_le_one_left (norm_nonneg B) norm_sympJ_le))
          (norm_nonneg _) (by positivity)
    have hc2 : 0 ≤ cNorm 2 w := cNorm_nonneg 2 w
    change ‖frameW w φ‖ ≤ 4 at hWnorm
    have ht1 : ‖sympPair (frameW w φ) (defectRW h f I₀ ω ε w φ - RW₀)‖ ≤
        8 * (70 * cNorm 2 w * ‖ω‖ + 14 * C₁ * cNorm 2 w + C_lip * (cNorm 2 w + |ε|)) :=
      (hpair_bd _ _).trans <| by
        calc 2 * ‖frameW w φ‖ * ‖defectRW h f I₀ ω ε w φ - RW₀‖
            ≤ 2 * 4 * (70 * cNorm 2 w * ‖ω‖ + 14 * C₁ * cNorm 2 w + C_lip * (cNorm 2 w + |ε|)) :=
              mul_le_mul (by linarith) hRW_diff (norm_nonneg _) (by norm_num)
          _ = _ := by ring
    have ht2 : ‖sympPair (frameW w φ - flatFrameW) RW₀‖ ≤ 28 * C₁ * cNorm 2 w :=
      (hpair_bd _ _).trans <| by
        have hWsub2 : ‖frameW w φ - flatFrameW‖ ≤ 14 * cNorm 2 w :=
          hWsub.trans <| mul_le_mul_of_nonneg_left (by
            rw [frameL_sub_flatFrameL]
            exact (norm_fderiv_le_cNorm_one hsb φ).trans (cNorm_mono (by norm_num) w)) (by norm_num)
        calc 2 * ‖frameW w φ - flatFrameW‖ * ‖RW₀‖
            ≤ 2 * (14 * cNorm 2 w) * C₁ :=
              mul_le_mul (by linarith) hRW0_norm (norm_nonneg _) (by positivity)
          _ = 28 * C₁ * cNorm 2 w := by ring
    calc ‖_ + _‖ ≤ _ + _ := norm_add_le _ _
      _ ≤ 8 * (70 * cNorm 2 w * ‖ω‖ + 14 * C₁ * cNorm 2 w + C_lip * (cNorm 2 w + |ε|)) +
            28 * C₁ * cNorm 2 w := add_le_add ht1 ht2
      _ ≤ K_S * (cNorm 2 w + |ε|) := by
          simp only [K_S]
          have := abs_nonneg ε; have := norm_nonneg ω
          nlinarith
  have hmean_diff : ‖meanTorsion h f I₀ ω ε w - S₀‖ ≤ K_S * (cNorm 2 w + |ε|) := by
    have hW_sm := (contDiff_frameG_inv_and_frameW hw_sm hw_per hw1).2.2.1
    have hW_per := (contDiff_frameG_inv_and_frameW hw_sm hw_per hw1).2.2.2.2.2
    have hK_sm : ContDiff ℝ (⊤ : ℕ∞) (torusMap I₀ w) :=
      (contDiff_id.add hw_sm.fst).prodMk (contDiff_const.add hw_sm.snd)
    have hopen : IsOpen ((Set.univ : Set (EuclideanSpace ℝ ι)) ×ˢ D) := isOpen_univ.prod hD
    have hDX_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (perturbedField h f ε)) (Set.univ ×ˢ D) :=
      fun x hx ↦ (((contDiffOn_perturbedField hD hh hf_sm ε).contDiffAt
        (hopen.mem_nhds hx)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).contDiffWithinAt
    have hK_D : ∀ φ, torusMap I₀ w φ ∈ Set.univ ×ˢ D := fun φ ↦ ⟨mem_univ _, hr₀_sub <| by
      have : ‖(w φ).2‖ ≤ r₀ / 2 := (norm_snd_le (w φ)).trans
        ((norm_apply_le_cNorm (k := 2) hsb φ).trans hw_ler)
      simpa [Metric.mem_closedBall, dist_eq_norm, torusMap] using show ‖(w φ).2‖ ≤ r₀ by linarith⟩
    have hDXK_sm : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (perturbedField h f ε) ∘ torusMap I₀ w) :=
      hDX_sm.comp_contDiff hK_sm hK_D
    let comp2 := ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ ι)
      (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    have hRW_sm : ContDiff ℝ (⊤ : ℕ∞) (defectRW h f I₀ ω ε w) :=
      ((hW_sm.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).sub
        (comp2.isBoundedBilinearMap.contDiff.comp (hDXK_sm.prodMk hW_sm))
    have hS_sm : ContDiff ℝ (⊤ : ℕ∞) (torsionS h f I₀ ω ε w) := by
      have heq : torsionS h f I₀ ω ε w =
          (fun p ↦ (sympPairBL (ι := ι)) p.1 p.2) ∘
            fun φ ↦ (frameW w φ, defectRW h f I₀ ω ε w φ) :=
        funext fun φ ↦ (sympPairBL_apply (frameW w φ) (defectRW h f I₀ ω ε w φ)).symm
      rw [heq]
      exact (sympPairBL (ι := ι)).isBoundedBilinearMap.contDiff.comp (hW_sm.prodMk hRW_sm)
    have hS_per : IsTwoPiPeriodic (torsionS h f I₀ ω ε w) := fun φ k ↦ by
      have hX_per := isAnglePeriodicOn_perturbedField (h := h) hD hf_per ε
      have hDX_per : fderiv ℝ (perturbedField h f ε) (torusMap I₀ w (φ + twoPiLatticeVec k)) =
          fderiv ℝ (perturbedField h f ε) (torusMap I₀ w φ) := by
        rw [torusMap_shift I₀ hw_per φ k]
        have h1 := hX_per.iteratedFDeriv_self hD 1 (φ + (w φ).1) (I₀ + (w φ).2) (hK_D φ).2 k
        refine ContinuousLinearMap.ext fun v ↦ ?_
        have h2 := congrArg (fun M ↦ M ![v]) h1
        simpa only [iteratedFDeriv_one_apply, Matrix.cons_val_zero, torusMap] using h2
      simp only [torsionS, defectRW, lineDerivR_def, hW_per φ k, hW_per.fderiv_self φ k, hDX_per]
    have hsub_eq : meanTorsion h f I₀ ω ε w - S₀ =
        torusMeanV (fun φ ↦ torsionS h f I₀ ω ε w φ - S₀) := by
      have hc := torusMeanV_sub hS_sm.continuous hS_per continuous_const (isTwoPiPeriodic_const S₀)
      rw [torusMeanV_const] at hc
      exact hc.symm
    rw [hsub_eq]
    exact norm_torusMeanV_le hS_diff
  have hsmall : M₀ * ‖meanTorsion h f I₀ ω ε w - S₀‖ ≤ 1 / 2 := by
    have h1 : cNorm 2 w ≤ 1 / (4 * M₀ * K_S) := hw2.trans (min_le_right _ _)
    have h2 : |ε| ≤ 1 / (4 * M₀ * K_S) := hε.trans (min_le_right _ _)
    calc M₀ * ‖meanTorsion h f I₀ ω ε w - S₀‖
        ≤ M₀ * (K_S * (cNorm 2 w + |ε|)) := mul_le_mul_of_nonneg_left hmean_diff hM₀_pos.le
      _ ≤ M₀ * (K_S * (1 / (4 * M₀ * K_S) + 1 / (4 * M₀ * K_S))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hKS_pos.le)
            hM₀_pos.le
      _ = 1 / 2 := by field_simp [hM₀_pos.ne', hKS_pos.ne']; ring
  have hlt : M₀ * ‖meanTorsion h f I₀ ω ε w - S₀‖ < 1 := lt_of_le_of_lt hsmall (by norm_num)
  have hM₀_ge : ‖S₀.inverse‖ ≤ M₀ := le_max_right _ _
  refine ⟨hS₀_inv.of_mul_norm_sub_lt hM₀_ge hlt, ?_⟩
  have hbd := hS₀_inv.norm_inverse_le_of_mul_norm_sub_lt hM₀_ge hlt
  have hden : (1 / 2 : ℝ) ≤ 1 - M₀ * ‖meanTorsion h f I₀ ω ε w - S₀‖ := by linarith
  calc ‖(meanTorsion h f I₀ ω ε w).inverse‖
      ≤ M₀ / (1 - M₀ * ‖meanTorsion h f I₀ ω ε w - S₀‖) := hbd
    _ ≤ M₀ / (1 / 2) := div_le_div_of_nonneg_left hM₀_pos.le (by norm_num) hden
    _ = 2 * M₀ := by ring

/-! #### Tame $C^s$ bounds for all moving-frame objects -/

private lemma frameL_zero_bounds
    {w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hw_sm : ContDiff ℝ (⊤ : ℕ∞) w) (hw_per : IsTwoPiPeriodic w) (hw1 : cNorm 1 w ≤ 1 / 64) :
    cNorm 0 (frameL w) ≤ 2 ∧ cNorm 0 (frameW w) ≤ 4 ∧ ∀ φ, ‖frameG w φ - 1‖ ≤ 1 / 2 := by
  have hsb := hw_per.isSmoothBounded hw_sm
  have hsmall : ∀ φ, ‖frameL w φ - flatFrameL‖ ≤ 1 / 64 := fun φ ↦ by
    rw [frameL_sub_flatFrameL]; exact (norm_fderiv_le_cNorm_one hsb φ).trans hw1
  refine ⟨cNorm_zero_le fun φ ↦ (frame_small_estimates (hsmall φ)).1,
    cNorm_zero_le fun φ ↦ (frame_small_estimates (hsmall φ)).2.2.2.2.2.1,
    fun φ ↦ (frame_small_estimates (hsmall φ)).2.1.trans (by linarith only [hsmall φ])⟩

private lemma exists_tame_frameG_bound (k : ℕ) :
    ∃ C_G : ℝ, 0 ≤ C_G ∧ ∀ w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      ContDiff ℝ (⊤ : ℕ∞) w → IsTwoPiPeriodic w → cNorm 1 w ≤ 1 / 64 →
        IsSmoothBounded (frameG w) ∧ cNorm k (frameG w) ≤ C_G * (1 + cNorm (k + 1) w) := by
  obtain ⟨nMet, hnMet⟩ : ∃ x : ℝ, x = ‖metricBL (ι := ι)‖ := ⟨_, rfl⟩
  have hnMet0 : 0 ≤ nMet := hnMet ▸ norm_nonneg _
  let Kb : ℝ := ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k * (9 : ℝ) ^ (k ^ 2)
  have hKb0 : 0 ≤ Kb := by positivity
  refine ⟨4 * Kb * nMet, mul_nonneg (mul_nonneg (by norm_num) hKb0) hnMet0,
    fun w hw_sm hw_per hw1 ↦ ?_⟩
  have hL_sb := isSmoothBounded_frameL hw_sm hw_per
  have hL0 := (frameL_zero_bounds hw_sm hw_per hw1).1
  have hG_eq : frameG w = fun φ ↦ (metricBL (ι := ι)) (frameL w φ) (frameL w φ) :=
    funext fun φ ↦ (metricBL_apply _ _).symm
  refine ⟨by rw [hG_eq]; exact hL_sb.bilinear (metricBL (ι := ι)) hL_sb, ?_⟩
  rw [hG_eq]
  have hb := tame_bilinear_cNorm (metricBL (ι := ι)) k hL_sb hL_sb
  rw [← hnMet] at hb
  have hLk := cNorm_frameL_le k hw_sm hw_per
  have hck1 : 0 ≤ cNorm (k + 1) w := cNorm_nonneg _ _
  have h1 := mul_le_mul hL0 hLk (cNorm_nonneg _ _) (by norm_num)
  have h2 := mul_le_mul hLk hL0 (cNorm_nonneg _ _) (by linarith only [hck1])
  have hsum : cNorm 0 (frameL w) * cNorm k (frameL w) +
      cNorm k (frameL w) * cNorm 0 (frameL w) ≤ 4 * (1 + cNorm (k + 1) w) := by
    linarith only [h1, h2]
  exact hb.trans ((mul_le_mul_of_nonneg_left hsum
    (mul_nonneg hKb0 hnMet0)).trans_eq (by simp only [Kb]; ring))

private lemma exists_tame_frameG_inv_bound (k : ℕ) :
    ∃ C_Gi : ℝ, 0 ≤ C_Gi ∧ ∀ w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      ContDiff ℝ (⊤ : ℕ∞) w → IsTwoPiPeriodic w → cNorm 2 w ≤ 1 / 64 →
        IsSmoothBounded (fun φ ↦ (frameG w φ).inverse) ∧
        cNorm k (fun φ ↦ (frameG w φ).inverse) ≤ C_Gi * (1 + cNorm (k + 1) w) := by
  obtain ⟨CG1, hCG10, hCG1⟩ := exists_tame_frameG_bound (ι := ι) 1
  obtain ⟨CGk, hCGk0, hCGk⟩ := exists_tame_frameG_bound (ι := ι) k
  let BG : ℝ := max 1 (2 * CG1)
  obtain ⟨Cinv, hCinv0, hCinv⟩ := tame_clm_inverse_cNorm
    (D := EuclideanSpace ℝ ι) (E := EuclideanSpace ℝ ι) k (le_max_left 1 (2 * CG1))
  refine ⟨Cinv * (1 + CGk), mul_nonneg hCinv0 (add_nonneg zero_le_one hCGk0),
    fun w hw_sm hw_per hw2 ↦ ?_⟩
  have hw1 : cNorm 1 w ≤ 1 / 64 := (cNorm_mono (by norm_num) w).trans hw2
  have hG_half := (frameL_zero_bounds hw_sm hw_per hw1).2.2
  obtain ⟨_, hG1_le⟩ := hCG1 w hw_sm hw_per hw1
  obtain ⟨hG_sb, hGk_le⟩ := hCGk w hw_sm hw_per hw1
  have hG1 : cNorm 1 (frameG w) ≤ BG :=
    (hG1_le.trans (mul_le_mul_of_nonneg_left (by linarith only [hw2]) hCG10)).trans
      ((by linarith only [hCG10] : CG1 * (1 + 1 / 64) ≤ 2 * CG1).trans (le_max_right _ _))
  obtain ⟨hGi_sb, hGi_k⟩ := hCinv (frameG w) hG_sb hG_half hG1
  have hck1 : 0 ≤ cNorm (k + 1) w := cNorm_nonneg _ _
  have h1 : 1 + cNorm k (frameG w) ≤ (1 + CGk) * (1 + cNorm (k + 1) w) :=
    (add_le_add (le_add_of_nonneg_right hck1) hGk_le).trans_eq (by ring)
  exact ⟨hGi_sb, hGi_k.trans ((mul_le_mul_of_nonneg_left h1 hCinv0).trans_eq (by ring))⟩

private lemma cNorm_fixed_clm_comp_le {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (k : ℕ) (T : F →L[ℝ] G) {B : EuclideanSpace ℝ ι → (E →L[ℝ] F)} (hB : IsSmoothBounded B) :
    IsSmoothBounded (fun φ ↦ T.comp (B φ)) ∧ cNorm k (fun φ ↦ T.comp (B φ)) ≤ ‖T‖ * cNorm k B := by
  let compT : (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] G) := ContinuousLinearMap.compL ℝ E F G T
  have hnorm : ‖compT‖ ≤ ‖T‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun S ↦
    ContinuousLinearMap.opNorm_comp_le T S
  exact ⟨hB.comp_clm_left compT,
    (cNorm_comp_clm_left_le k compT hB).trans (mul_le_mul_of_nonneg_right hnorm (cNorm_nonneg _ _))⟩

private lemma cNorm_clm_comp_le {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (k : ℕ) {A : EuclideanSpace ℝ ι → (F →L[ℝ] G)} {B : EuclideanSpace ℝ ι → (E →L[ℝ] F)}
    (hA : IsSmoothBounded A) (hB : IsSmoothBounded B) :
    IsSmoothBounded (fun φ ↦ (A φ).comp (B φ)) ∧
    cNorm k (fun φ ↦ (A φ).comp (B φ)) ≤ ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k * (9 : ℝ) ^ (k ^ 2) *
      (cNorm 0 A * cNorm k B + cNorm k A * cNorm 0 B) := by
  let compB := ContinuousLinearMap.compL ℝ E F G
  have hnorm : ‖compB‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun S ↦
      (ContinuousLinearMap.opNorm_comp_le T S).trans_eq (by ring)
  refine ⟨hA.bilinear compB hB, (tame_bilinear_cNorm compB k hA hB).trans <|
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hnorm)
      (add_nonneg (mul_nonneg (cNorm_nonneg _ _) (cNorm_nonneg _ _))
        (mul_nonneg (cNorm_nonneg _ _) (cNorm_nonneg _ _)))⟩

private lemma exists_tame_frameW_only_bound (k : ℕ) :
    ∃ C_W : ℝ, 0 ≤ C_W ∧ ∀ w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      ContDiff ℝ (⊤ : ℕ∞) w → IsTwoPiPeriodic w → cNorm 2 w ≤ 1 / 64 →
        IsSmoothBounded (frameW w) ∧ cNorm k (frameW w) ≤ C_W * (1 + cNorm (k + 1) w) := by
  obtain ⟨C_Gi, hCGi0, hCGi⟩ := exists_tame_frameG_inv_bound (ι := ι) k
  let Kb : ℝ := ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k * (9 : ℝ) ^ (k ^ 2)
  have hKb0 : 0 ≤ Kb := by positivity
  refine ⟨Kb * (2 * C_Gi + 2), mul_nonneg hKb0 (by linarith only [hCGi0]),
    fun w hw_sm hw_per hw2 ↦ ?_⟩
  have hw1 : cNorm 1 w ≤ 1 / 64 := (cNorm_mono (by norm_num) w).trans hw2
  have hL_sb := isSmoothBounded_frameL hw_sm hw_per
  obtain ⟨hL0, _, hG_half⟩ := frameL_zero_bounds hw_sm hw_per hw1
  obtain ⟨hGi_sb, hGi_bd⟩ := hCGi w hw_sm hw_per hw2
  have hGi0 : cNorm 0 (fun φ ↦ (frameG w φ).inverse) ≤ 2 := cNorm_zero_le fun φ ↦
    norm_inverse_le_two_of_norm_sub_one_le_half (hG_half φ)
  obtain ⟨hLG_sb, hLG_bd⟩ := cNorm_clm_comp_le k hL_sb hGi_sb
  obtain ⟨hJLG_sb, hJLG_bd⟩ := cNorm_fixed_clm_comp_le k (sympJ (ι := ι)) hLG_sb
  have hW_eq : frameW w = fun φ ↦ sympJ.comp ((frameL w φ).comp (frameG w φ).inverse) :=
    funext fun φ ↦ by simp only [frameW, frameNormal_def, frameG]
  refine ⟨hW_eq ▸ hJLG_sb, ?_⟩
  rw [hW_eq]
  have h1 := hJLG_bd.trans (mul_le_of_le_one_left (cNorm_nonneg _ _) norm_sympJ_le)
  have ha := mul_le_mul hL0 hGi_bd (cNorm_nonneg _ _) (by norm_num)
  have hb := mul_le_mul (cNorm_frameL_le k hw_sm hw_per) hGi0
    (cNorm_nonneg _ _) (by linarith only [cNorm_nonneg (k + 1) w])
  have hsum : cNorm 0 (frameL w) * cNorm k (fun φ ↦ (frameG w φ).inverse) +
      cNorm k (frameL w) * cNorm 0 (fun φ ↦ (frameG w φ).inverse) ≤
      (2 * C_Gi + 2) * (1 + cNorm (k + 1) w) := by linarith only [ha, hb]
  exact (h1.trans hLG_bd).trans
    ((mul_le_mul_of_nonneg_left hsum hKb0).trans_eq (by simp only [Kb]; ring))

private lemma exists_tame_frameOm_bound (k : ℕ) :
    ∃ C_Om : ℝ, 0 ≤ C_Om ∧ ∀ w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      ContDiff ℝ (⊤ : ℕ∞) w → IsTwoPiPeriodic w → cNorm 1 w ≤ 1 / 64 →
        IsSmoothBounded (frameOm w) ∧ cNorm k (frameOm w) ≤ C_Om * (1 + cNorm (k + 1) w) := by
  obtain ⟨nPair, hnPair⟩ : ∃ x : ℝ, x = ‖sympPairBL (ι := ι)‖ := ⟨_, rfl⟩
  have hnPair0 : 0 ≤ nPair := hnPair ▸ norm_nonneg _
  let Kb : ℝ := ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k * (9 : ℝ) ^ (k ^ 2)
  have hKb0 : 0 ≤ Kb := by positivity
  refine ⟨4 * Kb * nPair, mul_nonneg (mul_nonneg (by norm_num) hKb0) hnPair0,
    fun w hw_sm hw_per hw1 ↦ ?_⟩
  have hL_sb := isSmoothBounded_frameL hw_sm hw_per
  have hL0 := (frameL_zero_bounds hw_sm hw_per hw1).1
  have hOm_eq : frameOm w = fun φ ↦ (sympPairBL (ι := ι)) (frameL w φ) (frameL w φ) :=
    funext fun φ ↦ (sympPairBL_apply _ _).symm
  refine ⟨by rw [hOm_eq]; exact hL_sb.bilinear (sympPairBL (ι := ι)) hL_sb, ?_⟩
  rw [hOm_eq]
  have htb := tame_bilinear_cNorm (sympPairBL (ι := ι)) k hL_sb hL_sb
  rw [← hnPair] at htb
  have hck1 : 0 ≤ cNorm (k + 1) w := cNorm_nonneg _ _
  have ha := mul_le_mul hL0 (cNorm_frameL_le k hw_sm hw_per) (cNorm_nonneg _ _) (by norm_num)
  have hb := mul_le_mul (cNorm_frameL_le k hw_sm hw_per) hL0
    (cNorm_nonneg _ _) (by linarith only [hck1])
  have hsum : cNorm 0 (frameL w) * cNorm k (frameL w) +
      cNorm k (frameL w) * cNorm 0 (frameL w) ≤ 4 * (1 + cNorm (k + 1) w) := by
    linarith only [ha, hb]
  exact htb.trans ((mul_le_mul_of_nonneg_left hsum
    (mul_nonneg hKb0 hnPair0)).trans_eq (by simp only [Kb]; ring))

private lemma exists_tame_resError_bounds
    {D : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D)
    {h : EuclideanSpace ℝ ι → ℝ} (hh : ContDiffOn ℝ (⊤ : ℕ∞) h D)
    {I₀ : EuclideanSpace ℝ ι} {r₀ : ℝ} (hr₀_sub : Metric.closedBall I₀ r₀ ⊆ D)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    (hf_per : IsAnglePeriodicOn f D) (hf_sm : ContDiffOn ℝ (⊤ : ℕ∞) f (Set.univ ×ˢ D))
    (ω : EuclideanSpace ℝ ι) (s : ℕ) :
    ∃ C_e : ℝ, 0 ≤ C_e ∧ ∀ ε : ℝ, |ε| ≤ 1 →
      ∀ w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        ContDiff ℝ (⊤ : ℕ∞) w → IsTwoPiPeriodic w → cNorm 2 w ≤ min (1 / 64) (r₀ / 2) →
          IsSmoothBounded (resError h f I₀ ω ε w) ∧
          IsSmoothBounded (rhsB1 h f I₀ ω ε w) ∧
          IsSmoothBounded (rhsB2 h f I₀ ω ε w) ∧
          cNorm s (resError h f I₀ ω ε w) ≤ C_e * (1 + cNorm (s + 1) w) ∧
          cNorm s (rhsB1 h f I₀ ω ε w) ≤ C_e * (1 + cNorm (s + 1) w) ∧
          cNorm s (rhsB2 h f I₀ ω ε w) ≤ C_e * (1 + cNorm (s + 1) w) := by
  obtain ⟨C_W, hCW0, hCW⟩ := exists_tame_frameW_only_bound (ι := ι) s
  have hbd_each : ∀ j : ℕ, ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ ε : ℝ, |ε| ≤ 1 →
      ∀ x ∈ Set.univ ×ˢ Metric.closedBall I₀ r₀,
        ‖iteratedFDeriv ℝ j (perturbedField h f ε) x‖ ≤ Cj :=
    fun j ↦ exists_uniform_bounds_perturbedField hD hh hr₀_sub hf_per hf_sm j
  choose Cj hCj0 hCj using hbd_each
  obtain ⟨nEval, hnEval⟩ : ∃ x : ℝ, x = ‖sympEvalBL (ι := ι)‖ := ⟨_, rfl⟩
  have hnEval0 : 0 ≤ nEval := hnEval ▸ norm_nonneg _
  let CX : ℝ := ∑ j ∈ Finset.range (s + 1), Cj j
  have hCX0 : 0 ≤ CX := Finset.sum_nonneg fun j _ ↦ hCj0 j
  let Ccomp : ℝ := ∑ j ∈ Finset.range (s + 1), (j.factorial : ℝ) * ((3 : ℝ) ^ (j ^ 2) * 2) ^ j
  have hCcomp0 : 0 ≤ Ccomp := by positivity
  let Kb_s : ℝ := ((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ s * (9 : ℝ) ^ (s ^ 2)
  have hKb_s0 : 0 ≤ Kb_s := by positivity
  let C_E : ℝ := ‖ω‖ + 2 * Ccomp * CX
  let C_E0 : ℝ := 2 * ‖ω‖ + Cj 0
  have hCE0 : 0 ≤ C_E :=
    add_nonneg (norm_nonneg ω) (mul_nonneg (mul_nonneg (by norm_num) hCcomp0) hCX0)
  have hCE0_0 : 0 ≤ C_E0 := add_nonneg (mul_nonneg (by norm_num) (norm_nonneg ω)) (hCj0 0)
  let C_b1 : ℝ := Kb_s * nEval * (4 * C_E + C_W * C_E0)
  let C_b2 : ℝ := Kb_s * nEval * (2 * C_E + C_E0)
  have hCb10 : 0 ≤ C_b1 := mul_nonneg (mul_nonneg hKb_s0 hnEval0)
    (add_nonneg (mul_nonneg (by norm_num) hCE0) (mul_nonneg hCW0 hCE0_0))
  have hCb20 : 0 ≤ C_b2 := mul_nonneg (mul_nonneg hKb_s0 hnEval0)
    (add_nonneg (mul_nonneg (by norm_num) hCE0) hCE0_0)
  refine ⟨C_E + C_b1 + C_b2, by linarith only [hCE0, hCb10, hCb20],
    fun ε hε w hw_sm hw_per hw2 ↦ ?_⟩
  have hsb := hw_per.isSmoothBounded hw_sm
  have hw_64 : cNorm 2 w ≤ 1 / 64 := hw2.trans (min_le_left _ _)
  have hw_r : cNorm 2 w ≤ r₀ / 2 := hw2.trans (min_le_right _ _)
  have hw1 : cNorm 1 w ≤ 1 / 64 := (cNorm_mono (by norm_num) w).trans hw_64
  have hL_sb : IsSmoothBounded (frameL w) := isSmoothBounded_frameL hw_sm hw_per
  obtain ⟨hL0, hW0, _⟩ := frameL_zero_bounds hw_sm hw_per hw1
  obtain ⟨hW_sb, hW_s⟩ := hCW w hw_sm hw_per hw_64
  have hcs1 : 0 ≤ cNorm (s + 1) w := cNorm_nonneg _ _
  have h1p1 : 0 ≤ 1 + cNorm (s + 1) w := by linarith only [hcs1]
  have hw_ball : ∀ φ, ‖(w φ).2‖ ≤ r₀ := fun φ ↦ by
    have h2 : ‖(w φ).2‖ ≤ r₀ / 2 := (norm_snd_le (w φ)).trans
      ((norm_apply_le_cNorm (k := 2) hsb φ).trans hw_r)
    linarith only [h2, norm_nonneg (w φ).2]
  have hX_sm := contDiffOn_perturbedField hD hh hf_sm ε
  have hX_per := isAnglePeriodicOn_perturbedField (h := h) hD hf_per ε
  have hK_sm : ContDiff ℝ (⊤ : ℕ∞) (torusMap I₀ w) :=
    (contDiff_id.add hw_sm.fst).prodMk (contDiff_const.add hw_sm.snd)
  have hK_D : ∀ φ, torusMap I₀ w φ ∈ Set.univ ×ˢ D := fun φ ↦ ⟨mem_univ _, hr₀_sub <| by
    simpa [Metric.mem_closedBall, dist_eq_norm, torusMap] using hw_ball φ⟩
  have hXK_sm : ContDiff ℝ (⊤ : ℕ∞) (perturbedField h f ε ∘ torusMap I₀ w) :=
    hX_sm.comp_contDiff hK_sm hK_D
  have hXK_per : IsTwoPiPeriodic (perturbedField h f ε ∘ torusMap I₀ w) := fun φ k ↦ by
    simp only [Function.comp_apply, torusMap_shift I₀ hw_per φ k]
    exact hX_per (φ + (w φ).1) (I₀ + (w φ).2) (hK_D φ).2 k
  have hXK_sb : IsSmoothBounded (perturbedField h f ε ∘ torusMap I₀ w) :=
    hXK_per.isSmoothBounded hXK_sm
  let evω := ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ω
  have hE_eq : resError h f I₀ ω ε w = evω ∘ frameL w - perturbedField h f ε ∘ torusMap I₀ w :=
    funext fun φ ↦ by
      simp only [resError, Pi.sub_apply, Function.comp_apply, evω, ContinuousLinearMap.apply_apply]
  have hE_sb : IsSmoothBounded (resError h f I₀ ω ε w) := by
    rw [hE_eq]; exact (hL_sb.comp_clm_left evω).sub hXK_sb
  have hXK_s : cNorm s (perturbedField h f ε ∘ torusMap I₀ w) ≤
      Ccomp * CX * (2 + cNorm s w) :=
    tame_comp_torusMap hD hr₀_sub hX_sm hw_sm hw_per hw_ball (hw1.trans (by norm_num)) s hCX0
      (fun j hj x hx ↦ (hCj j ε hε x hx).trans
        (Finset.single_le_sum (fun i _ ↦ hCj0 i) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))))
  have hE_s : cNorm s (resError h f I₀ ω ε w) ≤ C_E * (1 + cNorm (s + 1) w) := by
    rw [hE_eq]
    have h1 := cNorm_sub_le s (hL_sb.comp_clm_left evω) hXK_sb
    have h2 : cNorm s (evω ∘ frameL w) ≤ ‖ω‖ * (1 + cNorm (s + 1) w) :=
      (cNorm_comp_clm_left_le s evω hL_sb).trans <|
        mul_le_mul (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ω) fun L ↦
          (L.le_opNorm ω).trans_eq (mul_comm _ _)) (cNorm_frameL_le s hw_sm hw_per)
          (cNorm_nonneg _ _) (norm_nonneg ω)
    have h3 : 2 + cNorm s w ≤ 2 * (1 + cNorm (s + 1) w) := by
      have hm := cNorm_mono (Nat.le_succ s) w; linarith only [hm, hcs1]
    exact (h1.trans (add_le_add h2 (hXK_s.trans
      (mul_le_mul_of_nonneg_left h3 (mul_nonneg hCcomp0 hCX0))))).trans_eq
      (by simp only [C_E]; ring)
  have hE0 : cNorm 0 (resError h f I₀ ω ε w) ≤ C_E0 := cNorm_zero_le fun φ ↦ by
    have h1 : ‖frameL w φ ω‖ ≤ 2 * ‖ω‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ((norm_apply_le_cNorm_zero hL_sb φ).trans hL0) (norm_nonneg ω))
    have h2 : ‖perturbedField h f ε (torusMap I₀ w φ)‖ ≤ Cj 0 := by
      rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
      exact hCj 0 ε hε _ ⟨mem_univ _, by
        simpa [Metric.mem_closedBall, dist_eq_norm, torusMap] using hw_ball φ⟩
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  have hb1_eq : rhsB1 h f I₀ ω ε w =
      fun φ ↦ (sympEvalBL (ι := ι)) (frameW w φ) (resError h f I₀ ω ε w φ) :=
    funext fun φ ↦ (sympEvalBL_apply _ _).symm
  have hb1_sb : IsSmoothBounded (rhsB1 h f I₀ ω ε w) := by
    rw [hb1_eq]; exact hW_sb.bilinear (sympEvalBL (ι := ι)) hE_sb
  have hb1_s : cNorm s (rhsB1 h f I₀ ω ε w) ≤ C_b1 * (1 + cNorm (s + 1) w) := by
    rw [hb1_eq]
    have htb := tame_bilinear_cNorm (sympEvalBL (ι := ι)) s hW_sb hE_sb
    rw [← hnEval] at htb
    have ha := mul_le_mul hW0 hE_s (cNorm_nonneg _ _) (by norm_num)
    have hb := mul_le_mul hW_s hE0 (cNorm_nonneg _ _) (mul_nonneg hCW0 h1p1)
    have hsum : cNorm 0 (frameW w) * cNorm s (resError h f I₀ ω ε w) +
        cNorm s (frameW w) * cNorm 0 (resError h f I₀ ω ε w) ≤
        (4 * C_E + C_W * C_E0) * (1 + cNorm (s + 1) w) := by linarith only [ha, hb]
    exact htb.trans ((mul_le_mul_of_nonneg_left hsum
      (mul_nonneg hKb_s0 hnEval0)).trans_eq (by simp only [C_b1, Kb_s]; ring))
  have hb2_eq : rhsB2 h f I₀ ω ε w =
      fun φ ↦ (sympEvalBL (ι := ι)) (frameL w φ) (resError h f I₀ ω ε w φ) :=
    funext fun φ ↦ (sympEvalBL_apply _ _).symm
  have hb2_sb : IsSmoothBounded (rhsB2 h f I₀ ω ε w) := by
    rw [hb2_eq]; exact hL_sb.bilinear (sympEvalBL (ι := ι)) hE_sb
  have hb2_s : cNorm s (rhsB2 h f I₀ ω ε w) ≤ C_b2 * (1 + cNorm (s + 1) w) := by
    rw [hb2_eq]
    have htb := tame_bilinear_cNorm (sympEvalBL (ι := ι)) s hL_sb hE_sb
    rw [← hnEval] at htb
    have ha := mul_le_mul hL0 hE_s (cNorm_nonneg _ _) (by norm_num)
    have hb := mul_le_mul (cNorm_frameL_le s hw_sm hw_per) hE0 (cNorm_nonneg _ _) h1p1
    have hsum : cNorm 0 (frameL w) * cNorm s (resError h f I₀ ω ε w) +
        cNorm s (frameL w) * cNorm 0 (resError h f I₀ ω ε w) ≤
        (2 * C_E + C_E0) * (1 + cNorm (s + 1) w) := by linarith only [ha, hb]
    exact htb.trans ((mul_le_mul_of_nonneg_left hsum
      (mul_nonneg hKb_s0 hnEval0)).trans_eq (by simp only [C_b2, Kb_s]; ring))
  exact ⟨hE_sb, hb1_sb, hb2_sb,
    hE_s.trans (mul_le_mul_of_nonneg_right (by linarith only [hCb10, hCb20]) h1p1),
    hb1_s.trans (mul_le_mul_of_nonneg_right (by linarith only [hCE0, hCb20]) h1p1),
    hb2_s.trans (mul_le_mul_of_nonneg_right (by linarith only [hCE0, hCb10]) h1p1)⟩

/-- Uniform tame $C^s$ estimates for all moving-frame objects (`L, W, Ω, E, S, b₁, b₂`),
uniform in `|ε| ≤ 1` and smooth periodic `w` with `cNorm 2 w ≤ min (1 / 64) (r₀ / 2)`. -/
theorem exists_tame_frame_bounds
    {D : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D)
    {h : EuclideanSpace ℝ ι → ℝ} (hh : ContDiffOn ℝ (⊤ : ℕ∞) h D)
    {I₀ : EuclideanSpace ℝ ι} {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_sub : Metric.closedBall I₀ r₀ ⊆ D)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    (hf_per : IsAnglePeriodicOn f D) (hf_sm : ContDiffOn ℝ (⊤ : ℕ∞) f (Set.univ ×ˢ D))
    (ω : EuclideanSpace ℝ ι) (s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, |ε| ≤ 1 →
      ∀ w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        ContDiff ℝ (⊤ : ℕ∞) w → IsTwoPiPeriodic w → cNorm 2 w ≤ min (1 / 64) (r₀ / 2) →
          IsSmoothBounded (frameW w) ∧
          IsSmoothBounded (frameOm w) ∧
          IsSmoothBounded (resError h f I₀ ω ε w) ∧
          IsSmoothBounded (torsionS h f I₀ ω ε w) ∧
          IsSmoothBounded (rhsB1 h f I₀ ω ε w) ∧
          IsSmoothBounded (rhsB2 h f I₀ ω ε w) ∧
          cNorm s (frameL w) ≤ C * (1 + cNorm (s + 1) w) ∧
          cNorm s (frameW w) ≤ C * (1 + cNorm (s + 1) w) ∧
          cNorm s (frameOm w) ≤ C * (1 + cNorm (s + 1) w) ∧
          cNorm s (resError h f I₀ ω ε w) ≤ C * (1 + cNorm (s + 1) w) ∧
          cNorm s (torsionS h f I₀ ω ε w) ≤ C * (1 + cNorm (s + 2) w) ∧
          cNorm s (rhsB1 h f I₀ ω ε w) ≤ C * (1 + cNorm (s + 1) w) ∧
          cNorm s (rhsB2 h f I₀ ω ε w) ≤ C * (1 + cNorm (s + 1) w) := by
  have _ := hr₀_pos
  have hopen : IsOpen ((Set.univ : Set (EuclideanSpace ℝ ι)) ×ˢ D) := isOpen_univ.prod hD
  obtain ⟨C_W, hCW0, hCW⟩ := exists_tame_frameW_only_bound (ι := ι) s
  obtain ⟨C_W1, hCW10, hCW1⟩ := exists_tame_frameW_only_bound (ι := ι) (s + 1)
  obtain ⟨C_Om, hCOm0, hCOm⟩ := exists_tame_frameOm_bound (ι := ι) s
  obtain ⟨C_e, hCe0, hCe⟩ := exists_tame_resError_bounds hD hh hr₀_sub hf_per hf_sm ω s
  have hbd_each : ∀ j : ℕ, ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ ε : ℝ, |ε| ≤ 1 →
      ∀ x ∈ Set.univ ×ˢ Metric.closedBall I₀ r₀,
        ‖iteratedFDeriv ℝ j (perturbedField h f ε) x‖ ≤ Cj :=
    fun j ↦ exists_uniform_bounds_perturbedField hD hh hr₀_sub hf_per hf_sm j
  choose Cj hCj0 hCj using hbd_each
  obtain ⟨nPair, hnPair⟩ : ∃ x : ℝ, x = ‖sympPairBL (ι := ι)‖ := ⟨_, rfl⟩
  have hnPair0 : 0 ≤ nPair := hnPair ▸ norm_nonneg _
  let CDX : ℝ := ∑ j ∈ Finset.range (s + 1), Cj (j + 1)
  have hCDX0 : 0 ≤ CDX := Finset.sum_nonneg fun j _ ↦ hCj0 (j + 1)
  let Ccomp : ℝ := ∑ j ∈ Finset.range (s + 1), (j.factorial : ℝ) * ((3 : ℝ) ^ (j ^ 2) * 2) ^ j
  have hCcomp0 : 0 ≤ Ccomp := by positivity
  let Kb_s : ℝ := ((s + 1 : ℕ) : ℝ) * (2 : ℝ) ^ s * (9 : ℝ) ^ (s ^ 2)
  have hKb_s0 : 0 ≤ Kb_s := by positivity
  let C_RW : ℝ := ‖ω‖ * C_W1 + Kb_s * (Cj 1 * C_W + 8 * Ccomp * CDX)
  let C_RW0 : ℝ := 70 * ‖ω‖ + 4 * Cj 1
  have hCRW0 : 0 ≤ C_RW := by have := hCj0 1; positivity
  have hCRW0_0 : 0 ≤ C_RW0 := by have := hCj0 1; positivity
  let C_S : ℝ := Kb_s * nPair * (4 * C_RW + C_W * C_RW0)
  have hCS0 : 0 ≤ C_S := by positivity
  refine ⟨1 + C_W + C_Om + C_e + C_S, by linarith only [hCW0, hCOm0, hCe0, hCS0],
    fun ε hε w hw_sm hw_per hw2 ↦ ?_⟩
  have hsb := hw_per.isSmoothBounded hw_sm
  have hw_64 : cNorm 2 w ≤ 1 / 64 := hw2.trans (min_le_left _ _)
  have hw_r : cNorm 2 w ≤ r₀ / 2 := hw2.trans (min_le_right _ _)
  have hw1 : cNorm 1 w ≤ 1 / 64 := (cNorm_mono (by norm_num) w).trans hw_64
  have hW0 := (frameL_zero_bounds hw_sm hw_per hw1).2.1
  obtain ⟨hW_sb, hW_s⟩ := hCW w hw_sm hw_per hw_64
  obtain ⟨_, hW_s1⟩ := hCW1 w hw_sm hw_per hw_64
  obtain ⟨hOm_sb, hOm_s⟩ := hCOm w hw_sm hw_per hw1
  obtain ⟨hE_sb, hb1_sb, hb2_sb, hE_s, hb1_s, hb2_s⟩ := hCe ε hε w hw_sm hw_per hw2
  have h1p1 : 0 ≤ 1 + cNorm (s + 1) w := by linarith only [cNorm_nonneg (s + 1) w]
  have h1p2 : 0 ≤ 1 + cNorm (s + 2) w := by linarith only [cNorm_nonneg (s + 2) w]
  have hw_ball : ∀ φ, ‖(w φ).2‖ ≤ r₀ := fun φ ↦ by
    have h2 : ‖(w φ).2‖ ≤ r₀ / 2 := (norm_snd_le (w φ)).trans
      ((norm_apply_le_cNorm (k := 2) hsb φ).trans hw_r)
    linarith only [h2, norm_nonneg (w φ).2]
  have hX_sm := contDiffOn_perturbedField hD hh hf_sm ε
  have hX_per := isAnglePeriodicOn_perturbedField (h := h) hD hf_per ε
  have hK_sm : ContDiff ℝ (⊤ : ℕ∞) (torusMap I₀ w) :=
    (contDiff_id.add hw_sm.fst).prodMk (contDiff_const.add hw_sm.snd)
  have hK_D : ∀ φ, torusMap I₀ w φ ∈ Set.univ ×ˢ D := fun φ ↦ ⟨mem_univ _, hr₀_sub <| by
    simpa [Metric.mem_closedBall, dist_eq_norm, torusMap] using hw_ball φ⟩
  have hDX_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (perturbedField h f ε)) (Set.univ ×ˢ D) :=
    fun x hx ↦ ((hX_sm.contDiffAt (hopen.mem_nhds hx)).fderiv_right (m := (⊤ : ℕ∞))
      (by simp)).contDiffWithinAt
  have hDXK_per : IsTwoPiPeriodic (fderiv ℝ (perturbedField h f ε) ∘ torusMap I₀ w) := fun φ k ↦ by
    simp only [Function.comp_apply, torusMap_shift I₀ hw_per φ k]
    have h1 := hX_per.iteratedFDeriv_self hD 1 (φ + (w φ).1) (I₀ + (w φ).2) (hK_D φ).2 k
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simpa only [iteratedFDeriv_one_apply, Matrix.cons_val_zero, torusMap] using
      congrArg (fun M ↦ M ![v]) h1
  have hDXK_sb := hDXK_per.isSmoothBounded (hDX_sm.comp_contDiff hK_sm hK_D)
  have hDXK0 : cNorm 0 (fderiv ℝ (perturbedField h f ε) ∘ torusMap I₀ w) ≤ Cj 1 :=
    cNorm_zero_le fun φ ↦ by
      simp only [Function.comp_apply, ← norm_iteratedFDeriv_one]
      exact hCj 1 ε hε _ ⟨mem_univ _, by
        simpa [Metric.mem_closedBall, dist_eq_norm, torusMap] using hw_ball φ⟩
  have hDXK_s : cNorm s (fderiv ℝ (perturbedField h f ε) ∘ torusMap I₀ w) ≤
      Ccomp * CDX * (2 + cNorm s w) :=
    tame_comp_torusMap hD hr₀_sub hDX_sm hw_sm hw_per hw_ball (hw1.trans (by norm_num)) s hCDX0
      (fun j hj x hx ↦ by
        rw [norm_iteratedFDeriv_fderiv]
        exact (hCj (j + 1) ε hε x hx).trans (Finset.single_le_sum (fun i _ ↦ hCj0 (i + 1))
          (Finset.mem_range.2 (Nat.lt_succ_of_le hj))))
  obtain ⟨hcomp_sb, hcomp_bd⟩ := cNorm_clm_comp_le s hDXK_sb hW_sb
  have hRW_eq : defectRW h f I₀ ω ε w = lineDerivR (frameW w) ω -
      fun φ ↦ ((fderiv ℝ (perturbedField h f ε) ∘ torusMap I₀ w) φ).comp (frameW w φ) := rfl
  have hRW_sb : IsSmoothBounded (defectRW h f I₀ ω ε w) :=
    hRW_eq ▸ (hW_sb.lineDeriv ω).sub hcomp_sb
  have hw_m1 : 1 + cNorm (s + 1) w ≤ 1 + cNorm (s + 2) w := by
    have hm := cNorm_mono (Nat.le_succ (s + 1)) w; linarith only [hm]
  have hRW_s : cNorm s (defectRW h f I₀ ω ε w) ≤ C_RW * (1 + cNorm (s + 2) w) := by
    rw [hRW_eq]
    have h1 := cNorm_sub_le s (hW_sb.lineDeriv ω) hcomp_sb
    have h2 : cNorm s (lineDerivR (frameW w) ω) ≤ ‖ω‖ * C_W1 * (1 + cNorm (s + 2) w) :=
      ((cNorm_lineDeriv_le s hW_sb ω).trans
        (mul_le_mul_of_nonneg_left hW_s1 (norm_nonneg ω))).trans_eq (by ring)
    have h3 : cNorm s (fun φ ↦
          ((fderiv ℝ (perturbedField h f ε) ∘ torusMap I₀ w) φ).comp (frameW w φ)) ≤
        Kb_s * (Cj 1 * C_W + 8 * Ccomp * CDX) * (1 + cNorm (s + 2) w) := by
      have hw_m2 : 2 + cNorm s w ≤ 2 * (1 + cNorm (s + 2) w) := by
        linarith only [cNorm_mono (by omega : s ≤ s + 2) w, cNorm_nonneg (s + 2) w]
      have ha := mul_le_mul hDXK0 (hW_s.trans (mul_le_mul_of_nonneg_left hw_m1 hCW0))
        (cNorm_nonneg _ _) (hCj0 1)
      have hb := mul_le_mul (hDXK_s.trans (mul_le_mul_of_nonneg_left hw_m2 (by positivity))) hW0
        (cNorm_nonneg _ _) (by positivity)
      have hsum : cNorm 0 (fderiv ℝ (perturbedField h f ε) ∘ torusMap I₀ w) * cNorm s (frameW w) +
          cNorm s (fderiv ℝ (perturbedField h f ε) ∘ torusMap I₀ w) * cNorm 0 (frameW w) ≤
          (Cj 1 * C_W + 8 * Ccomp * CDX) * (1 + cNorm (s + 2) w) := by linarith only [ha, hb]
      exact hcomp_bd.trans
        ((mul_le_mul_of_nonneg_left hsum hKb_s0).trans_eq (by simp only [Kb_s]; ring))
    exact (h1.trans (add_le_add h2 h3)).trans_eq (by simp only [C_RW]; ring)
  have hRW0 : cNorm 0 (defectRW h f I₀ ω ε w) ≤ C_RW0 := cNorm_zero_le fun φ ↦
    (norm_sub_le _ _).trans <| add_le_add
      ((norm_lineDerivR_frameW_le hw_sm hw_per hw1 ω φ).trans <|
        mul_le_mul_of_nonneg_right (by linarith only [hw_64]) (norm_nonneg ω))
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans <|
        (mul_le_mul ((norm_apply_le_cNorm_zero hDXK_sb φ).trans hDXK0)
          ((norm_apply_le_cNorm_zero hW_sb φ).trans hW0) (norm_nonneg _) (hCj0 1)).trans_eq
          (by ring))
  have hS_eq : torsionS h f I₀ ω ε w =
      fun φ ↦ (sympPairBL (ι := ι)) (frameW w φ) (defectRW h f I₀ ω ε w φ) :=
    funext fun φ ↦ (sympPairBL_apply _ _).symm
  have hS_sb : IsSmoothBounded (torsionS h f I₀ ω ε w) :=
    hS_eq ▸ hW_sb.bilinear (sympPairBL (ι := ι)) hRW_sb
  have hS_s : cNorm s (torsionS h f I₀ ω ε w) ≤ C_S * (1 + cNorm (s + 2) w) := by
    rw [hS_eq]
    have htb := tame_bilinear_cNorm (sympPairBL (ι := ι)) s hW_sb hRW_sb
    rw [← hnPair] at htb
    have ha := mul_le_mul hW0 hRW_s (cNorm_nonneg _ _) (by norm_num)
    have hb := mul_le_mul (hW_s.trans (mul_le_mul_of_nonneg_left hw_m1 hCW0)) hRW0
      (cNorm_nonneg _ _) (mul_nonneg hCW0 h1p2)
    have hsum : cNorm 0 (frameW w) * cNorm s (defectRW h f I₀ ω ε w) +
        cNorm s (frameW w) * cNorm 0 (defectRW h f I₀ ω ε w) ≤
        (4 * C_RW + C_W * C_RW0) * (1 + cNorm (s + 2) w) := by linarith only [ha, hb]
    exact htb.trans ((mul_le_mul_of_nonneg_left hsum
      (mul_nonneg hKb_s0 hnPair0)).trans_eq (by simp only [C_S, Kb_s]; ring))
  exact ⟨hW_sb, hOm_sb, hE_sb, hS_sb, hb1_sb, hb2_sb,
    (cNorm_frameL_le s hw_sm hw_per).trans
      (le_mul_of_one_le_left h1p1 (by linarith only [hCW0, hCOm0, hCe0, hCS0])),
    hW_s.trans (mul_le_mul_of_nonneg_right (by linarith only [hCOm0, hCe0, hCS0]) h1p1),
    hOm_s.trans (mul_le_mul_of_nonneg_right (by linarith only [hCW0, hCe0, hCS0]) h1p1),
    hE_s.trans (mul_le_mul_of_nonneg_right (by linarith only [hCW0, hCOm0, hCS0]) h1p1),
    hS_s.trans (mul_le_mul_of_nonneg_right (by linarith only [hCW0, hCOm0, hCe0]) h1p2),
    hb1_s.trans (mul_le_mul_of_nonneg_right (by linarith only [hCW0, hCOm0, hCS0]) h1p1),
    hb2_s.trans (mul_le_mul_of_nonneg_right (by linarith only [hCW0, hCOm0, hCS0]) h1p1)⟩

end MovingFrame

end Dynamics
