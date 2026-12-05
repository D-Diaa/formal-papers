module

public import PaperLib.Analysis.MicrolocalRadialPropagation.AgmonFourier
public import PaperLib.Analysis.MicrolocalRadialPropagation.DiffeoSobolev

import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.BesselPotential.Rellich

/-!
# Universe-Lifted Hilbert Spaces, Weighted $\mathrm{b}$-Rellich Cutoffs, and Cylindrical Pullbacks

Three reusable analytic building blocks for Melrose's weighted $\mathrm{b}$-Sobolev spaces on the
log-collar $(-\infty, \log \varepsilon) \times \partial X$:

1. **Universe-lifted complex Hilbert spaces (`ULiftHilbert`)**: lifts any `Type`-level Hilbert
   space $H$ to `Type u` with exact `NormedAddCommGroup`, `InnerProductSpace ℂ`, `CompleteSpace`,
   and canonical linear isometry equivalence `uliftHilbertEquiv : ULiftHilbert.{u} H ≃ₗᵢ[ℂ] H`.
2. **Radial/tail smooth bounded multipliers and weighted $\mathrm{b}$-Rellich compactness**:
   exponentially decaying radial cutoffs `expCutoff` on $(-\infty, b]$, translation-invariant tail
   bounds via `norm_smulBoundedCLM_translate`, and norm-limit compactness
   `isCompactOperator_inclusion_comp_expRadial_tail` for
   $H^{r_2}(\mathbb{R}^{n+1}) \to H^{r_1}(\mathbb{R}^{n+1})$ ($r_1 < r_2$, $\delta > 0$).
3. **Cylindrical diffeomorphism pullbacks (`compCylDiffeoCLM`)**: boundedness of
   $u \mapsto \eta(y) u(x, \Phi(y))$ on $H^r(\mathbb{R}^{n+1}, \mathbb{C})$ for all
   $r \in \mathbb{R}$ via partial Fourier disintegration (`partialFourierX`),
   `DiffeoSobolev.exists_norm_pullback_le`, duality, and complex interpolation.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Filter Function Set Topology
open scoped ENNReal NNReal SchwartzMap BesselPotentialSpace ContDiff LineDeriv
  InnerProductSpace FourierTransform

namespace Microlocal

/-! ### Section 1: Universe-Lifted Complex Hilbert Spaces -/

section ULiftHilbertSection

universe u

/-- Universe lift of a `Type`-level complex Hilbert space into `Type u`. -/
structure ULiftHilbert (H : Type) : Type u where
  /-- Constructor lifting an element of `H` to `ULiftHilbert.{u} H`. -/
  of ::
  /-- Underlying element of `H`. -/
  val : H

namespace ULiftHilbert

lemma ext {H : Type} {x y : ULiftHilbert.{u} H} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  congr

instance {H : Type} [Zero H] : Zero (ULiftHilbert.{u} H) := ⟨⟨0⟩⟩

instance {H : Type} [Add H] : Add (ULiftHilbert.{u} H) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

instance {H : Type} [Neg H] : Neg (ULiftHilbert.{u} H) := ⟨fun x ↦ ⟨-x.val⟩⟩

instance {H : Type} [Sub H] : Sub (ULiftHilbert.{u} H) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

instance {H : Type} [SMul ℕ H] : SMul ℕ (ULiftHilbert.{u} H) := ⟨fun n x ↦ ⟨n • x.val⟩⟩

instance {H : Type} [SMul ℤ H] : SMul ℤ (ULiftHilbert.{u} H) := ⟨fun n x ↦ ⟨n • x.val⟩⟩

instance {H : Type} [AddCommGroup H] : AddCommGroup (ULiftHilbert.{u} H) :=
  Function.Injective.addCommGroup ULiftHilbert.val (fun _ _ ↦ ext) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance {H : Type} [AddCommGroup H] [Module ℂ H] : Module ℂ (ULiftHilbert.{u} H) where
  smul c x := ⟨c • x.val⟩
  one_smul x := ext (one_smul ℂ x.val)
  mul_smul a b x := ext (mul_smul a b x.val)
  smul_zero a := ext (smul_zero a)
  smul_add a x y := ext (smul_add a x.val y.val)
  add_smul a b x := ext (add_smul a b x.val)
  zero_smul x := ext (zero_smul ℂ x.val)

instance {H : Type} [NormedAddCommGroup H] : NormedAddCommGroup (ULiftHilbert.{u} H) where
  norm x := ‖x.val‖
  dist x y := dist x.val y.val
  dist_self x := dist_self x.val
  dist_comm x y := dist_comm x.val y.val
  dist_triangle x y z := dist_triangle x.val y.val z.val
  eq_of_dist_eq_zero h := ext (eq_of_dist_eq_zero h)
  dist_eq x y := by rw [dist_comm, dist_eq_norm, sub_eq_add_neg, add_comm]; rfl

instance {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] :
    NormedSpace ℂ (ULiftHilbert.{u} H) where
  norm_smul_le c x := norm_smul_le c x.val

instance {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Inner ℂ (ULiftHilbert.{u} H) where
  inner x y := ⟪x.val, y.val⟫_ℂ

instance {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    InnerProductSpace ℂ (ULiftHilbert.{u} H) where
  norm_sq_eq_re_inner x := InnerProductSpace.norm_sq_eq_re_inner x.val
  conj_inner_symm x y := inner_conj_symm x.val y.val
  add_left x y z := inner_add_left x.val y.val z.val
  smul_left x y r := inner_smul_left x.val y.val r

instance {H : Type} [NormedAddCommGroup H] [CompleteSpace H] :
    CompleteSpace (ULiftHilbert.{u} H) :=
  Metric.complete_of_cauchySeq_tendsto fun s hs ↦ by
    have hs' : CauchySeq (fun k ↦ (s k).val) :=
      Metric.cauchySeq_iff.mpr fun ε hε ↦ Metric.cauchySeq_iff.mp hs ε hε
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hs'
    refine ⟨⟨a⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    exact Metric.tendsto_atTop.mp ha ε hε

@[simp] lemma norm_of {H : Type} [NormedAddCommGroup H] (x : H) :
    ‖ULiftHilbert.of.{u} x‖ = ‖x‖ := rfl

@[simp] lemma inner_of {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (x y : H) :
    ⟪ULiftHilbert.of.{u} x, ULiftHilbert.of.{u} y⟫_ℂ = ⟪x, y⟫_ℂ := rfl

@[simp] lemma val_add {H : Type} [AddCommGroup H] (x y : ULiftHilbert.{u} H) :
    (x + y).val = x.val + y.val := rfl

@[simp] lemma val_smul {H : Type} [AddCommGroup H] [Module ℂ H] (c : ℂ) (x : ULiftHilbert.{u} H) :
    (c • x).val = c • x.val := rfl

end ULiftHilbert

/-- Canonical complex-linear isometric equivalence `ULiftHilbert.{u} H ≃ₗᵢ[ℂ] H`. -/
def uliftHilbertEquiv (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    ULiftHilbert.{u} H ≃ₗᵢ[ℂ] H where
  toFun x := x.val
  invFun x := ULiftHilbert.of x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp] lemma uliftHilbertEquiv_apply {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : ULiftHilbert.{u} H) : uliftHilbertEquiv.{u} H x = x.val := rfl

@[simp] lemma uliftHilbertEquiv_symm_apply {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (x : H) :
    (uliftHilbertEquiv.{u} H).symm x = ULiftHilbert.of x := rfl

end ULiftHilbertSection

/-! ### Section 2: Radial/Tail Smooth Multipliers and Weighted $\mathrm{b}$-Rellich Compactness -/

section WeightedBRellich

variable {n : ℕ}

/-- First-coordinate projection `CoordinateSpace (n + 1) →L[ℝ] ℝ`. -/
def headCLM (n : ℕ) : TauCeti.CoordinateSpace (n + 1) →L[ℝ] ℝ :=
  EuclideanSpace.proj (0 : Fin (n + 1))

/-- Tail projection `CoordinateSpace (n + 1) →L[ℝ] CoordinateSpace n`. -/
def tailCLM (n : ℕ) : TauCeti.CoordinateSpace (n + 1) →L[ℝ] TauCeti.CoordinateSpace n :=
  LinearMap.toContinuousLinearMap
    { toFun := tailCoord
      map_add' := fun _ _ ↦ by ext i; simp [tailCoord_apply]
      map_smul' := fun _ _ ↦ by ext i; simp [tailCoord_apply] }

@[simp] lemma headCLM_apply (p : TauCeti.CoordinateSpace (n + 1)) :
    headCLM n p = p 0 := rfl

@[simp] lemma tailCLM_apply (p : TauCeti.CoordinateSpace (n + 1)) :
    tailCLM n p = tailCoord p := rfl

lemma norm_headCLM_le (n : ℕ) : ‖headCLM n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ ?_
  rw [one_mul, headCLM_apply]
  have hsq : ‖p 0‖ ^ 2 ≤ ‖p‖ ^ 2 := by
    have h := norm_consCoord_sq (p 0) (tailCoord p)
    rw [consCoord_head_tail p] at h
    rw [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg ‖tailCoord p‖]
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq

lemma norm_tailCLM_le (n : ℕ) : ‖tailCLM n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ ?_
  rw [one_mul, tailCLM_apply]
  have hsq : ‖tailCoord p‖ ^ 2 ≤ ‖p‖ ^ 2 := by
    have h := norm_consCoord_sq (p 0) (tailCoord p)
    rw [consCoord_head_tail p] at h
    nlinarith [sq_nonneg (p 0)]
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq

lemma bounded_derivs_comp_head {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (hbd : ∀ m : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ m g x‖ ≤ C) :
    ContDiff ℝ ∞ (fun p : TauCeti.CoordinateSpace (n + 1) ↦ g (p 0)) ∧
      ∀ m : ℕ, ∃ C, ∀ p : TauCeti.CoordinateSpace (n + 1),
        ‖iteratedFDeriv ℝ m (fun q : TauCeti.CoordinateSpace (n + 1) ↦ g (q 0)) p‖ ≤ C := by
  refine ⟨hg.comp (headCLM n).contDiff, fun m ↦ ?_⟩
  obtain ⟨C, hC⟩ := hbd m
  refine ⟨max C 0, fun p ↦ ?_⟩
  have h1 : ‖iteratedFDeriv ℝ m (g ∘ headCLM n) p‖ ≤
      ‖iteratedFDeriv ℝ m g (headCLM n p)‖ * ‖headCLM n‖ ^ m := by
    rw [(headCLM n).iteratedFDeriv_comp_right hg p (by exact_mod_cast le_top)]
    simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le
        (iteratedFDeriv ℝ m g (headCLM n p)) (fun _ : Fin m ↦ headCLM n)
  calc ‖iteratedFDeriv ℝ m (g ∘ headCLM n) p‖
      ≤ ‖iteratedFDeriv ℝ m g (headCLM n p)‖ * ‖headCLM n‖ ^ m := h1
    _ ≤ max C 0 * 1 ^ m := mul_le_mul ((hC _).trans (le_max_left _ _))
        (pow_le_pow_left₀ (norm_nonneg _) (norm_headCLM_le n) m) (by positivity) (le_max_right _ _)
    _ = max C 0 := by simp

lemma bounded_derivs_comp_tail {η : TauCeti.CoordinateSpace n → ℂ} (hη : ContDiff ℝ ∞ η)
    (hbd : ∀ m : ℕ, ∃ C, ∀ y, ‖iteratedFDeriv ℝ m η y‖ ≤ C) :
    ContDiff ℝ ∞ (fun p : TauCeti.CoordinateSpace (n + 1) ↦ η (tailCoord p)) ∧
      ∀ m : ℕ, ∃ C, ∀ p : TauCeti.CoordinateSpace (n + 1),
        ‖iteratedFDeriv ℝ m (fun q : TauCeti.CoordinateSpace (n + 1) ↦ η (tailCoord q)) p‖ ≤ C := by
  refine ⟨hη.comp (tailCLM n).contDiff, fun m ↦ ?_⟩
  obtain ⟨C, hC⟩ := hbd m
  refine ⟨max C 0, fun p ↦ ?_⟩
  have h1 : ‖iteratedFDeriv ℝ m (η ∘ tailCLM n) p‖ ≤
      ‖iteratedFDeriv ℝ m η (tailCLM n p)‖ * ‖tailCLM n‖ ^ m := by
    rw [(tailCLM n).iteratedFDeriv_comp_right hη p (by exact_mod_cast le_top)]
    simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le
        (iteratedFDeriv ℝ m η (tailCLM n p)) (fun _ : Fin m ↦ tailCLM n)
  calc ‖iteratedFDeriv ℝ m (η ∘ tailCLM n) p‖
      ≤ ‖iteratedFDeriv ℝ m η (tailCLM n p)‖ * ‖tailCLM n‖ ^ m := h1
    _ ≤ max C 0 * 1 ^ m := mul_le_mul ((hC _).trans (le_max_left _ _))
        (pow_le_pow_left₀ (norm_nonneg _) (norm_tailCLM_le n) m) (by positivity) (le_max_right _ _)
    _ = max C 0 := by simp

lemma bounded_derivs_schwartz {d : ℕ} (η : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    ContDiff ℝ ∞ (η : TauCeti.CoordinateSpace d → ℂ) ∧
      ∀ m : ℕ, ∃ C, ∀ y, ‖iteratedFDeriv ℝ m (η : TauCeti.CoordinateSpace d → ℂ) y‖ ≤ C := by
  refine ⟨η.smooth', fun m ↦ ?_⟩
  obtain ⟨C, hC⟩ := η.decay' 0 m
  refine ⟨C, fun y ↦ ?_⟩
  have h := hC y
  rw [pow_zero, one_mul] at h
  exact h

lemma bounded_derivs_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hbdf : ∀ m : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ m f x‖ ≤ C)
    (hbdg : ∀ m : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ m g x‖ ≤ C) :
    ContDiff ℝ ∞ (fun x ↦ f x * g x) ∧
      ∀ m : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ m (fun y ↦ f y * g y) x‖ ≤ C := by
  refine ⟨hf.mul hg, fun m ↦ ?_⟩
  choose Cf hCf using hbdf
  choose Cg hCg using hbdg
  refine ⟨∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * max (Cf i) 0 * max (Cg (m - i)) 0,
    fun x ↦ ?_⟩
  refine (norm_iteratedFDeriv_mul_le hf hg x (by exact_mod_cast le_top)).trans ?_
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact mul_le_mul ((hCf i x).trans (le_max_left _ _)) ((hCg (m - i) x).trans (le_max_left _ _))
    (norm_nonneg _) (le_max_right _ _)

lemma smulBoundedCLM_mul {d : ℕ} (s : ℝ) {f g : TauCeti.CoordinateSpace d → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hbdf : ∀ m : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ m f x‖ ≤ C)
    (hbdg : ∀ m : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ m g x‖ ≤ C) :
    smulBoundedCLM s (fun x ↦ f x * g x) = (smulBoundedCLM s f).comp (smulBoundedCLM s g) := by
  obtain ⟨hfg, hbdfg⟩ := bounded_derivs_mul hf hg hbdf hbdg
  have htgf := hasTemperateGrowth_of_bounded_derivs hf hbdf
  have htgg := hasTemperateGrowth_of_bounded_derivs hg hbdg
  have htgfg := hasTemperateGrowth_of_bounded_derivs hfg hbdfg
  refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦ ?_
  rw [ContinuousLinearMap.comp_apply, smulBoundedCLM_toBessel s hfg hbdfg,
    smulBoundedCLM_toBessel s hg hbdg, smulBoundedCLM_toBessel s hf hbdf]
  congr 1
  ext x
  simp [SchwartzMap.smulLeftCLM_apply_apply htgf, SchwartzMap.smulLeftCLM_apply_apply htgg,
    SchwartzMap.smulLeftCLM_apply_apply htgfg, mul_assoc]

lemma smulBoundedCLM_sub {d : ℕ} (s : ℝ) {f g : TauCeti.CoordinateSpace d → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hbdf : ∀ m : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ m f x‖ ≤ C)
    (hbdg : ∀ m : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ m g x‖ ≤ C) :
    smulBoundedCLM s (fun x ↦ f x - g x) = smulBoundedCLM s f - smulBoundedCLM s g := by
  have hsub : ContDiff ℝ ∞ (fun x ↦ f x - g x) := hf.sub hg
  have hbdsub : ∀ m : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ m (fun y ↦ f y - g y) x‖ ≤ C := fun m ↦ by
    obtain ⟨Cf, hCf⟩ := hbdf m
    obtain ⟨Cg, hCg⟩ := hbdg m
    refine ⟨max Cf 0 + max Cg 0, fun x ↦ ?_⟩
    have hfd : iteratedFDeriv ℝ m (fun y ↦ f y - g y) x =
        iteratedFDeriv ℝ m f x - iteratedFDeriv ℝ m g x :=
      iteratedFDeriv_sub_apply (hf.contDiffAt.of_le (by exact_mod_cast le_top))
        (hg.contDiffAt.of_le (by exact_mod_cast le_top))
    rw [hfd]
    exact (norm_sub_le _ _).trans
      (add_le_add ((hCf x).trans (le_max_left _ _)) ((hCg x).trans (le_max_left _ _)))
  have htgf := hasTemperateGrowth_of_bounded_derivs hf hbdf
  have htgg := hasTemperateGrowth_of_bounded_derivs hg hbdg
  have htgsub := hasTemperateGrowth_of_bounded_derivs hsub hbdsub
  refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦ ?_
  rw [sub_apply, smulBoundedCLM_toBessel s hsub hbdsub,
    smulBoundedCLM_toBessel s hf hbdf, smulBoundedCLM_toBessel s hg hbdg, ← map_sub]
  congr 1
  ext x
  simp [SchwartzMap.smulLeftCLM_apply_apply htgf, SchwartzMap.smulLeftCLM_apply_apply htgg,
    SchwartzMap.smulLeftCLM_apply_apply htgsub, sub_mul]

lemma smulBoundedCLM_const_mul {d : ℕ} (s : ℝ) (c : ℂ) {g : TauCeti.CoordinateSpace d → ℂ}
    (hg : ContDiff ℝ ∞ g) (hbdg : ∀ m : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ m g x‖ ≤ C) :
    smulBoundedCLM s (fun x ↦ c * g x) = c • smulBoundedCLM s g := by
  have hcg : ContDiff ℝ ∞ (fun x ↦ c * g x) := contDiff_const.mul hg
  have hbdcg : ∀ m : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ m (fun y ↦ c * g y) x‖ ≤ C := fun m ↦ by
    obtain ⟨Cg, hCg⟩ := hbdg m
    refine ⟨‖c‖ * max Cg 0, fun x ↦ ?_⟩
    have heq : (fun y ↦ c * g y) = c • g := rfl
    rw [heq, iteratedFDeriv_const_smul_apply (hg.contDiffAt.of_le (by exact_mod_cast le_top)),
      norm_smul]
    exact mul_le_mul_of_nonneg_left ((hCg x).trans (le_max_left _ _)) (norm_nonneg c)
  have htgg := hasTemperateGrowth_of_bounded_derivs hg hbdg
  have htgcg := hasTemperateGrowth_of_bounded_derivs hcg hbdcg
  refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦ ?_
  rw [smul_apply, smulBoundedCLM_toBessel s hcg hbdcg,
    smulBoundedCLM_toBessel s hg hbdg, ← map_smul]
  congr 1
  ext x
  simp [SchwartzMap.smulLeftCLM_apply_apply htgg, SchwartzMap.smulLeftCLM_apply_apply htgcg,
    mul_assoc]

/-- Smooth exponential left-tail cutoff $x \mapsto e^{\delta x} \varphi(1 - x)$, equal to
$e^{\delta x}$ on $(-\infty, 0]$ and vanishing on $[1, \infty)$. -/
def expCutoff (δ : ℝ) (x : ℝ) : ℂ :=
  ((Real.exp (δ * x) * Real.smoothTransition (1 - x) : ℝ) : ℂ)

lemma contDiff_expCutoff (δ : ℝ) : ContDiff ℝ ∞ (expCutoff δ) :=
  Complex.ofRealCLM.contDiff.comp
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)))

lemma bounded_derivs_expCutoff {δ : ℝ} (hδ : 0 < δ) :
    ∀ m : ℕ, ∃ C, ∀ x : ℝ, ‖iteratedFDeriv ℝ m (expCutoff δ) x‖ ≤ C := fun m ↦ by
  have hcont : Continuous (fun x : ℝ ↦ ‖iteratedFDeriv ℝ m (expCutoff δ) x‖) :=
    ((contDiff_expCutoff δ).continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) hcont.continuousOn
  refine ⟨max (|δ| ^ m) (max C₁ 0), fun x ↦ ?_⟩
  rcases lt_or_ge x 0 with hx0 | hx0
  · have hev : expCutoff δ =ᶠ[𝓝 x] fun y : ℝ ↦ ((Real.exp (δ * y) : ℝ) : ℂ) := by
      filter_upwards [Iio_mem_nhds hx0] with y hy
      have hy0 : y < 0 := Set.mem_Iio.mp hy
      simp [expCutoff, Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 1 - y)]
    rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hcomp : (fun y : ℝ ↦ ((Real.exp (δ * y) : ℝ) : ℂ)) =
        Complex.ofRealLI ∘ (fun y : ℝ ↦ Real.exp (δ * y)) := rfl
    have hexp_cd : ContDiffAt ℝ ∞ (fun y : ℝ ↦ Real.exp (δ * y)) x :=
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt
    have h1 : ‖iteratedDeriv m (fun y : ℝ ↦ ((Real.exp (δ * y) : ℝ) : ℂ)) x‖ =
        ‖iteratedDeriv m (fun y : ℝ ↦ Real.exp (δ * y)) x‖ := by
      rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
        hcomp, Complex.ofRealLI.norm_iteratedFDeriv_comp_left hexp_cd (by exact_mod_cast le_top)]
    rw [h1, iteratedDeriv_exp_const_mul, norm_mul, norm_pow, Real.norm_eq_abs,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have hexp : Real.exp (δ * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc |δ| ^ m * Real.exp (δ * x)
        ≤ |δ| ^ m * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = |δ| ^ m := mul_one _
      _ ≤ max (|δ| ^ m) (max C₁ 0) := le_max_left _ _
  · rcases le_or_gt x 1 with hx1 | hx1
    · have := hC₁ x ⟨hx0, hx1⟩
      rw [Real.norm_of_nonneg (norm_nonneg _)] at this
      exact this.trans ((le_max_left C₁ 0).trans (le_max_right _ _))
    · have hev : expCutoff δ =ᶠ[𝓝 x] fun _ : ℝ ↦ (0 : ℂ) := by
        filter_upwards [Ioi_mem_nhds hx1] with y hy
        have hy1 : 1 < y := Set.mem_Ioi.mp hy
        simp [expCutoff, Real.smoothTransition.zero_of_nonpos (by linarith : 1 - y ≤ 0)]
      rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_fun_zero]
      simp only [Pi.zero_apply, norm_zero]
      exact le_trans (le_max_right C₁ 0) (le_max_right _ _)

lemma bounded_derivs_exp_mul_of_supp_le {δ b : ℝ} (hδ : 0 < δ) {χ : ℝ → ℂ}
    (hχ_sm : ContDiff ℝ ∞ χ) (hχ_bd : ∀ m : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ m χ x‖ ≤ C)
    (hχ_supp : ∀ x : ℝ, b ≤ x → χ x = 0) :
    ContDiff ℝ ∞ (fun x : ℝ ↦ (Real.exp (δ * x) : ℂ) * χ x) ∧
      ∀ m : ℕ, ∃ C, ∀ x : ℝ,
        ‖iteratedFDeriv ℝ m (fun y : ℝ ↦ (Real.exp (δ * y) : ℂ) * χ y) x‖ ≤ C := by
  have heq : (fun x : ℝ ↦ (Real.exp (δ * x) : ℂ) * χ x) =
      fun x : ℝ ↦ (((Real.exp (δ * b) : ℝ) : ℂ) * expCutoff δ (x - b)) * χ x := by
    funext x
    rcases le_or_gt x b with hxb | hxb
    · simp only [expCutoff,
        Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 1 - (x - b)), mul_one]
      rw [← Complex.ofReal_mul, ← Real.exp_add, show δ * b + δ * (x - b) = δ * x by ring]
    · simp [hχ_supp x hxb.le]
  rw [heq]
  have hshift_sm : ContDiff ℝ ∞ (fun x : ℝ ↦ ((Real.exp (δ * b) : ℝ) : ℂ) * expCutoff δ (x - b)) :=
    contDiff_const.mul ((contDiff_expCutoff δ).comp (contDiff_id.sub contDiff_const))
  have hshift_bd : ∀ m : ℕ, ∃ C, ∀ x : ℝ,
      ‖iteratedFDeriv ℝ m (fun y : ℝ ↦ ((Real.exp (δ * b) : ℝ) : ℂ) * expCutoff δ (y - b)) x‖ ≤ C :=
    fun m ↦ by
      obtain ⟨C, hC⟩ := bounded_derivs_expCutoff hδ m
      refine ⟨Real.exp (δ * b) * max C 0, fun x ↦ ?_⟩
      have hcd : ContDiffAt ℝ m (fun y : ℝ ↦ expCutoff δ (y - b)) x :=
        ((contDiff_expCutoff δ).comp (contDiff_id.sub contDiff_const)).contDiffAt.of_le
          (by exact_mod_cast le_top)
      have h1 : (fun y : ℝ ↦ ((Real.exp (δ * b) : ℝ) : ℂ) * expCutoff δ (y - b)) =
          ((Real.exp (δ * b) : ℝ) : ℂ) • (fun y : ℝ ↦ expCutoff δ (y - b)) := rfl
      rw [h1, iteratedFDeriv_const_smul_apply hcd, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, iteratedFDeriv_comp_sub m b x]
      exact mul_le_mul_of_nonneg_left ((hC (x - b)).trans (le_max_left _ _)) (Real.exp_pos _).le
  exact bounded_derivs_mul hshift_sm hχ_sm hshift_bd hχ_bd

private def expRadialCutoffSchwartz (δ : ℝ) {b : ℝ} {χ : ℝ → ℂ} (hχ_sm : ContDiff ℝ ∞ χ)
    (hχ_supp : ∀ x : ℝ, b ≤ x → χ x = 0) (η : 𝓢(TauCeti.CoordinateSpace n, ℂ))
    (hη : HasCompactSupport (η : TauCeti.CoordinateSpace n → ℂ)) (N : ℕ) :
    𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) :=
  let fN : TauCeti.CoordinateSpace (n + 1) → ℂ := fun p ↦
    ((Real.exp (δ * p 0) * (1 - Real.smoothTransition (1 - (p 0 + (N : ℝ)))) : ℝ) : ℂ) *
      χ (p 0) * η (tailCoord p)
  have hfN_sm : ContDiff ℝ ∞ fN := by
    have h1 : ContDiff ℝ ∞ (fun p : TauCeti.CoordinateSpace (n + 1) ↦
        ((Real.exp (δ * p 0) * (1 - Real.smoothTransition (1 - (p 0 + (N : ℝ)))) : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp
        ((Real.contDiff_exp.comp (contDiff_const.mul (headCLM n).contDiff)).mul
          (contDiff_const.sub (Real.smoothTransition.contDiff.comp
            (contDiff_const.sub ((headCLM n).contDiff.add contDiff_const)))))
    exact (h1.mul (hχ_sm.comp (headCLM n).contDiff)).mul (η.smooth'.comp (tailCLM n).contDiff)
  have hfN_cs : HasCompactSupport fN := by
    let K : Set (TauCeti.CoordinateSpace (n + 1)) :=
      (consCoordMeasEquiv n) ''
        (Set.Icc (-(N : ℝ)) b ×ˢ tsupport (η : TauCeti.CoordinateSpace n → ℂ))
    have hK_cpt : IsCompact K := by
      have hcont_c : Continuous (fun q : ℝ × TauCeti.CoordinateSpace n ↦ consCoord q.1 q.2) := by
        have heq : (fun q : ℝ × TauCeti.CoordinateSpace n ↦ consCoord q.1 q.2) =
            fun q ↦ q.1 • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) +
              WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) (0 : ℝ) q.2.ofLp) := by
          funext q; ext i; refine Fin.cases (by simp) (fun j ↦ by simp) i
        have htail : Continuous (fun y : TauCeti.CoordinateSpace n ↦
            WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) (0 : ℝ) y.ofLp)) := by
          refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
          refine Fin.cases continuous_const (fun j ↦ ?_) i
          exact (EuclideanSpace.proj j).continuous
        rw [heq]
        exact (continuous_fst.smul continuous_const).add (htail.comp continuous_snd)
      have himg_eq : K = (fun q : ℝ × TauCeti.CoordinateSpace n ↦ consCoord q.1 q.2) ''
          (Set.Icc (-(N : ℝ)) b ×ˢ tsupport (η : TauCeti.CoordinateSpace n → ℂ)) := by
        ext p
        simp only [K, Set.mem_image, Prod.exists, consCoordMeasEquiv_apply]
      rw [himg_eq]
      exact (isCompact_Icc.prod hη).image hcont_c
    refine HasCompactSupport.of_support_subset_isCompact hK_cpt fun p hp ↦ ?_
    have hx_le : p 0 ≤ b := by
      by_contra hgt
      push Not at hgt
      exact hp (by simp [fN, hχ_supp (p 0) hgt.le])
    have hx_ge : -(N : ℝ) ≤ p 0 := by
      by_contra hlt
      push Not at hlt
      have htr : Real.smoothTransition (1 - (p 0 + (N : ℝ))) = 1 :=
        Real.smoothTransition.one_of_one_le (by linarith)
      exact hp (by simp [fN, htr])
    have hy_mem : tailCoord p ∈ tsupport (η : TauCeti.CoordinateSpace n → ℂ) := by
      by_contra hnot
      exact hp (by simp [fN, image_eq_zero_of_notMem_tsupport hnot])
    exact ⟨(p 0, tailCoord p), ⟨⟨hx_ge, hx_le⟩, hy_mem⟩, by
      rw [consCoordMeasEquiv_apply, consCoord_head_tail]⟩
  hfN_cs.toSchwartzMap hfN_sm

private lemma expRadialCutoffSchwartz_apply (δ : ℝ) {b : ℝ} {χ : ℝ → ℂ} (hχ_sm : ContDiff ℝ ∞ χ)
    (hχ_supp : ∀ x : ℝ, b ≤ x → χ x = 0) (η : 𝓢(TauCeti.CoordinateSpace n, ℂ))
    (hη : HasCompactSupport (η : TauCeti.CoordinateSpace n → ℂ)) (N : ℕ)
    (p : TauCeti.CoordinateSpace (n + 1)) :
    expRadialCutoffSchwartz δ hχ_sm hχ_supp η hη N p =
      ((Real.exp (δ * p 0) * (1 - Real.smoothTransition (1 - (p 0 + (N : ℝ)))) : ℝ) : ℂ) *
        χ (p 0) * η (tailCoord p) := rfl

private def shiftVec (n N : ℕ) : TauCeti.CoordinateSpace (n + 1) :=
  (-(N : ℝ)) • EuclideanSpace.single (0 : Fin (n + 1)) 1

private lemma expRadial_smulLeftCLM_eq {r₂ δ b : ℝ} (hδ : 0 < δ)
    {χ : ℝ → ℂ} (hχ_sm : ContDiff ℝ ∞ χ)
    (hχ_bd : ∀ m : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ m χ x‖ ≤ C)
    (hχ_supp : ∀ x : ℝ, b ≤ x → χ x = 0)
    (η : 𝓢(TauCeti.CoordinateSpace n, ℂ))
    (hη : HasCompactSupport (η : TauCeti.CoordinateSpace n → ℂ)) (N : ℕ) :
    BesselPotentialSpace.smulLeftCLM r₂ (expRadialCutoffSchwartz δ hχ_sm hχ_supp η hη N) =
      smulBoundedCLM r₂ (fun p : TauCeti.CoordinateSpace (n + 1) ↦
          ((Real.exp (δ * p 0) : ℝ) : ℂ) * χ (p 0) * η (tailCoord p)) -
        ((Real.exp (-(δ * (N : ℝ))) : ℝ) : ℂ) •
          ((smulBoundedCLM r₂ (fun p : TauCeti.CoordinateSpace (n + 1) ↦
              expCutoff δ ((p - shiftVec n N) 0))).comp
            (smulBoundedCLM r₂ (fun p : TauCeti.CoordinateSpace (n + 1) ↦
              χ (p 0) * η (tailCoord p)))) := by
  let gTot : TauCeti.CoordinateSpace (n + 1) → ℂ :=
    fun p ↦ ((Real.exp (δ * p 0) : ℝ) : ℂ) * χ (p 0) * η (tailCoord p)
  let gBase : TauCeti.CoordinateSpace (n + 1) → ℂ := fun p ↦ χ (p 0) * η (tailCoord p)
  let gShift : TauCeti.CoordinateSpace (n + 1) → ℂ := fun p ↦ expCutoff δ ((p - shiftVec n N) 0)
  obtain ⟨hexpχ_sm, hexpχ_bd⟩ := bounded_derivs_exp_mul_of_supp_le hδ hχ_sm hχ_bd hχ_supp
  obtain ⟨hexpχ_hd_sm, hexpχ_hd_bd⟩ := bounded_derivs_comp_head (n := n) hexpχ_sm hexpχ_bd
  obtain ⟨hχ_hd_sm, hχ_hd_bd⟩ := bounded_derivs_comp_head (n := n) hχ_sm hχ_bd
  obtain ⟨hη_sm, hη_bd⟩ := bounded_derivs_schwartz η
  obtain ⟨hη_tl_sm, hη_tl_bd⟩ := bounded_derivs_comp_tail hη_sm hη_bd
  obtain ⟨hgBase_sm, hgBase_bd⟩ := bounded_derivs_mul hχ_hd_sm hη_tl_sm hχ_hd_bd hη_tl_bd
  obtain ⟨hgTot_sm, hgTot_bd⟩ := bounded_derivs_mul hexpχ_hd_sm hη_tl_sm hexpχ_hd_bd hη_tl_bd
  obtain ⟨hg0_sm, hg0_bd⟩ :=
    bounded_derivs_comp_head (n := n) (contDiff_expCutoff δ) (bounded_derivs_expCutoff hδ)
  have hshift_eq : ∀ p : TauCeti.CoordinateSpace (n + 1),
      gShift p = expCutoff δ (p 0 + (N : ℝ)) := fun p ↦ by
    simp [gShift, shiftVec, sub_neg_eq_add]
  have hgShift_sm : ContDiff ℝ ∞ gShift := hg0_sm.comp (contDiff_id.sub contDiff_const)
  have hgShift_bd : ∀ m : ℕ, ∃ C, ∀ p, ‖iteratedFDeriv ℝ m gShift p‖ ≤ C := fun m ↦ by
    obtain ⟨C, hC⟩ := hg0_bd m
    refine ⟨C, fun p ↦ ?_⟩
    change ‖iteratedFDeriv ℝ m (fun q ↦ (fun r : TauCeti.CoordinateSpace (n + 1) ↦
      expCutoff δ (r 0)) (q - shiftVec n N)) p‖ ≤ C
    rw [iteratedFDeriv_comp_sub
      (f := fun r : TauCeti.CoordinateSpace (n + 1) ↦ expCutoff δ (r 0)) m (shiftVec n N) p]
    exact hC (p - shiftVec n N)
  have hΦ_eq : (expRadialCutoffSchwartz δ hχ_sm hχ_supp η hη N :
      TauCeti.CoordinateSpace (n + 1) → ℂ) =
      fun p ↦ gTot p - ((Real.exp (-(δ * (N : ℝ))) : ℝ) : ℂ) * (gShift p * gBase p) := by
    funext p
    rw [expRadialCutoffSchwartz_apply, hshift_eq p]
    simp only [gTot, gBase, expCutoff]
    have hexp : Real.exp (-(δ * (N : ℝ))) * Real.exp (δ * (p 0 + (N : ℝ))) =
        Real.exp (δ * p 0) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexpC : ((Real.exp (-(δ * (N : ℝ))) : ℝ) : ℂ) *
        ((Real.exp (δ * (p 0 + (N : ℝ))) : ℝ) : ℂ) = ((Real.exp (δ * p 0) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hexp]
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
    rw [← hexpC]
    ring
  obtain ⟨hprod_sm, hprod_bd⟩ := bounded_derivs_mul hgShift_sm hgBase_sm hgShift_bd hgBase_bd
  have hrem_sm : ContDiff ℝ ∞ (fun p ↦ ((Real.exp (-(δ * (N : ℝ))) : ℝ) : ℂ) *
      (gShift p * gBase p)) := contDiff_const.mul hprod_sm
  have hrem_bd : ∀ m : ℕ, ∃ C, ∀ p,
      ‖iteratedFDeriv ℝ m (fun q ↦ ((Real.exp (-(δ * (N : ℝ))) : ℝ) : ℂ) *
        (gShift q * gBase q)) p‖ ≤ C := fun m ↦ by
    obtain ⟨C, hC⟩ := hprod_bd m
    refine ⟨Real.exp (-(δ * (N : ℝ))) * max C 0, fun p ↦ ?_⟩
    have h1 : (fun q ↦ ((Real.exp (-(δ * (N : ℝ))) : ℝ) : ℂ) * (gShift q * gBase q)) =
        ((Real.exp (-(δ * (N : ℝ))) : ℝ) : ℂ) • (fun q ↦ gShift q * gBase q) := rfl
    rw [h1,
      iteratedFDeriv_const_smul_apply (hprod_sm.contDiffAt.of_le (by exact_mod_cast le_top)),
      norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left ((hC p).trans (le_max_left _ _)) (Real.exp_pos _).le
  rw [← smulBoundedCLM_eq_smulLeftCLM, hΦ_eq,
    smulBoundedCLM_sub r₂ hgTot_sm hrem_sm hgTot_bd hrem_bd,
    smulBoundedCLM_const_mul r₂ _ hprod_sm hprod_bd,
    smulBoundedCLM_mul r₂ hgShift_sm hgBase_sm hgShift_bd hgBase_bd]

private lemma norm_comp_sub_smul_le {E G : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    [SeminormedAddCommGroup G] [NormedSpace ℂ G]
    (I : E →L[ℂ] G) (A B C K : E →L[ℂ] E) (c : ℝ) (hc : 0 ≤ c)
    (hK : K = A - (c : ℂ) • (B.comp C)) :
    ‖I.comp A - I.comp K‖ ≤ c * (‖I‖ * (‖B‖ * ‖C‖)) := by
  rw [hK, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_smul, sub_sub_cancel,
    norm_smul, Complex.norm_real, Real.norm_of_nonneg hc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))

private lemma expRadial_tail_diff_le {r₁ r₂ δ b : ℝ} (hr : r₁ < r₂) (hδ : 0 < δ)
    {χ : ℝ → ℂ} (hχ_sm : ContDiff ℝ ∞ χ)
    (hχ_bd : ∀ m : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ m χ x‖ ≤ C)
    (hχ_supp : ∀ x : ℝ, b ≤ x → χ x = 0)
    (η : 𝓢(TauCeti.CoordinateSpace n, ℂ))
    (hη : HasCompactSupport (η : TauCeti.CoordinateSpace n → ℂ)) (N : ℕ) :
    ‖(BesselPotentialSpace.inclusion (E := TauCeti.CoordinateSpace (n + 1)) (G := ℂ) hr.le).comp
        (smulBoundedCLM r₂ (fun p : TauCeti.CoordinateSpace (n + 1) ↦
          ((Real.exp (δ * p 0) : ℝ) : ℂ) * χ (p 0) * η (tailCoord p))) -
      (BesselPotentialSpace.inclusion (E := TauCeti.CoordinateSpace (n + 1)) (G := ℂ) hr.le).comp
        (BesselPotentialSpace.smulLeftCLM r₂ (expRadialCutoffSchwartz δ hχ_sm hχ_supp η hη N))‖ ≤
      Real.exp (-(δ * (N : ℝ))) *
        (‖BesselPotentialSpace.inclusion (E := TauCeti.CoordinateSpace (n + 1)) (G := ℂ)
            (p := 2) hr.le‖ *
          (‖smulBoundedCLM r₂ (fun p : TauCeti.CoordinateSpace (n + 1) ↦ expCutoff δ (p 0))‖ *
            ‖smulBoundedCLM r₂ (fun p : TauCeti.CoordinateSpace (n + 1) ↦
              χ (p 0) * η (tailCoord p))‖)) := by
  obtain ⟨hg0_sm, hg0_bd⟩ :=
    bounded_derivs_comp_head (n := n) (contDiff_expCutoff δ) (bounded_derivs_expCutoff hδ)
  have hK_smul := expRadial_smulLeftCLM_eq (r₂ := r₂) hδ hχ_sm hχ_bd hχ_supp η hη N
  have hnorm_shift := norm_smulBoundedCLM_translate r₂ (shiftVec n N) hg0_sm hg0_bd
  have hbound := norm_comp_sub_smul_le
    (BesselPotentialSpace.inclusion (E := TauCeti.CoordinateSpace (n + 1)) (G := ℂ) hr.le)
    _ _ _ _ _ (Real.exp_pos _).le hK_smul
  rwa [hnorm_shift] at hbound

/-- **Weighted $\mathrm{b}$-Rellich compactness** on the log-collar cylinder
$\mathbb{R}_x \times \mathbb{R}^n_y$: multiplication by $e^{\delta x} \chi(x) \eta(y)$
($\delta > 0$, $\chi$ supported in $(-\infty, b]$, $\eta \in C_c^\infty(\mathbb{R}^n)$) composed
with $H^{r_2}(\mathbb{R}^{n+1}) \hookrightarrow H^{r_1}(\mathbb{R}^{n+1})$ ($r_1 < r_2$) is a
compact operator. -/
theorem isCompactOperator_inclusion_comp_expRadial_tail {r₁ r₂ δ b : ℝ} (hr : r₁ < r₂)
    (hδ : 0 < δ) {χ : ℝ → ℂ} (hχ_sm : ContDiff ℝ ∞ χ)
    (hχ_bd : ∀ m : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ m χ x‖ ≤ C)
    (hχ_supp : ∀ x : ℝ, b ≤ x → χ x = 0)
    (η : 𝓢(TauCeti.CoordinateSpace n, ℂ))
    (hη : HasCompactSupport (η : TauCeti.CoordinateSpace n → ℂ)) :
    IsCompactOperator
      ((BesselPotentialSpace.inclusion (E := TauCeti.CoordinateSpace (n + 1)) (G := ℂ) hr.le) ∘L
        smulBoundedCLM r₂ (fun p : TauCeti.CoordinateSpace (n + 1) ↦
          ((Real.exp (δ * p 0) : ℝ) : ℂ) * χ (p 0) * η (tailCoord p))) := by
  let T : H^{r₂}(TauCeti.CoordinateSpace (n + 1), ℂ) →L[ℂ]
      H^{r₁}(TauCeti.CoordinateSpace (n + 1), ℂ) :=
    BesselPotentialSpace.inclusion hr.le ∘L smulBoundedCLM r₂
      (fun p ↦ ((Real.exp (δ * p 0) : ℝ) : ℂ) * χ (p 0) * η (tailCoord p))
  let K : ℕ → H^{r₂}(TauCeti.CoordinateSpace (n + 1), ℂ) →L[ℂ]
      H^{r₁}(TauCeti.CoordinateSpace (n + 1), ℂ) := fun N ↦
    BesselPotentialSpace.inclusion hr.le ∘L
      BesselPotentialSpace.smulLeftCLM r₂ (expRadialCutoffSchwartz δ hχ_sm hχ_supp η hη N)
  have hK_cpt : ∀ N : ℕ, IsCompactOperator (K N) := fun N ↦
    BesselPotentialSpace.isCompactOperator_inclusion_comp_smulLeftCLM (F := ℂ)
      (expRadialCutoffSchwartz δ hχ_sm hχ_supp η hη N) hr
  let C₀ : ℝ :=
    ‖BesselPotentialSpace.inclusion (E := TauCeti.CoordinateSpace (n + 1)) (G := ℂ)
        (p := 2) hr.le‖ *
      (‖smulBoundedCLM r₂ (fun p : TauCeti.CoordinateSpace (n + 1) ↦ expCutoff δ (p 0))‖ *
        ‖smulBoundedCLM r₂ (fun p : TauCeti.CoordinateSpace (n + 1) ↦
          χ (p 0) * η (tailCoord p))‖)
  have htend : Tendsto K atTop (𝓝 T) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hzero : Tendsto (fun N : ℕ ↦ Real.exp (-(δ * (N : ℝ))) * C₀) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ -(δ * (N : ℝ))) atTop atBot :=
        Filter.tendsto_neg_atTop_atBot.comp
          (Filter.Tendsto.const_mul_atTop hδ tendsto_natCast_atTop_atTop)
      simpa using (Real.tendsto_exp_atBot.comp h1).mul_const C₀
    exact squeeze_zero (fun N ↦ norm_nonneg _) (fun N ↦ by
      rw [norm_sub_rev]
      exact expRadial_tail_diff_le hr hδ hχ_sm hχ_bd hχ_supp η hη N) hzero
  exact isCompactOperator_of_tendsto htend (Eventually.of_forall hK_cpt)

end WeightedBRellich

/-! ### Section 3: Cylindrical Diffeomorphism Pullbacks on $H^r(\mathbb{R}^{n+1})$ -/

section CylindricalPullback

variable {n : ℕ}

/-- Pointwise cylindrical pullback $p \mapsto \eta(\mathrm{tail}(p)) u(p_0, \Phi(\mathrm{tail}(p)))$
extended by zero outside $\mathrm{tail}^{-1}(U)$. -/
def cylPullbackFun (U : Set (TauCeti.CoordinateSpace n))
    (Φ : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (η : 𝓢(TauCeti.CoordinateSpace n, ℂ))
    (u : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)) (p : TauCeti.CoordinateSpace (n + 1)) : ℂ :=
  Set.indicator U (fun y ↦ η y * u (consCoord (p 0) (Φ y))) (tailCoord p)

private def cylMap (Φ : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (p : TauCeti.CoordinateSpace (n + 1)) : TauCeti.CoordinateSpace (n + 1) :=
  consCoord (p 0) (Φ (tailCoord p))

private def tailEmbedCLM' (n : ℕ) :
    TauCeti.CoordinateSpace n →L[ℝ] TauCeti.CoordinateSpace (n + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := consCoord 0
      map_add' := fun _ _ ↦ by ext i; refine Fin.cases (by simp) (fun _ ↦ by simp) i
      map_smul' := fun _ _ ↦ by ext i; refine Fin.cases (by simp) (fun _ ↦ by simp) i }

private def headEmbedCLM (n : ℕ) : ℝ →L[ℝ] TauCeti.CoordinateSpace (n + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ consCoord x 0
      map_add' := fun _ _ ↦ by ext i; refine Fin.cases (by simp) (fun _ ↦ by simp) i
      map_smul' := fun _ _ ↦ by ext i; refine Fin.cases (by simp) (fun _ ↦ by simp) i }

private lemma cylMap_eq (Φ : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (p : TauCeti.CoordinateSpace (n + 1)) :
    cylMap Φ p = headEmbedCLM n (headCLM n p) + tailEmbedCLM' n (Φ (tailCLM n p)) := by
  ext i
  refine Fin.cases (by simp [cylMap, headEmbedCLM, tailEmbedCLM', headCLM, tailCLM])
    (fun j ↦ by simp [cylMap, headEmbedCLM, tailEmbedCLM', headCLM, tailCLM]) i

private lemma contDiffOn_cylMap {U : Set (TauCeti.CoordinateSpace n)}
    {Φ : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n} (hΦ : ContDiffOn ℝ ∞ Φ U) :
    ContDiffOn ℝ ∞ (cylMap Φ) (tailCLM n ⁻¹' U) := by
  have heq : cylMap Φ = (headEmbedCLM n).comp (headCLM n) +
      fun p ↦ tailEmbedCLM' n (Φ (tailCLM n p)) := by
    funext p; exact cylMap_eq Φ p
  rw [heq]
  exact ((headEmbedCLM n).comp (headCLM n)).contDiff.contDiffOn.add
    ((tailEmbedCLM' n).contDiff.comp_contDiffOn
      (hΦ.comp (tailCLM n).contDiff.contDiffOn fun _ hp ↦ hp))

private lemma norm_iteratedFDerivWithin_cylMap_bound {U : Set (TauCeti.CoordinateSpace n)}
    (hU : IsOpen U) {Φ : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n}
    (hΦ : ContDiffOn ℝ ∞ Φ U) {K : Set (TauCeti.CoordinateSpace n)} (hK : IsCompact K)
    (hKU : K ⊆ U) (m : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ p : TauCeti.CoordinateSpace (n + 1), tailCoord p ∈ K →
      ∀ j : ℕ, 1 ≤ j → j ≤ m →
        ‖iteratedFDerivWithin ℝ j (cylMap Φ) (tailCLM n ⁻¹' U) p‖ ≤ D ^ j := by
  let S : Set (TauCeti.CoordinateSpace (n + 1)) := tailCLM n ⁻¹' U
  have hS : IsOpen S := hU.preimage (tailCLM n).continuous
  have hbound_j : ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ K,
      ‖iteratedFDerivWithin ℝ j Φ U y‖ ≤ B := fun j ↦ by
    have hcont : ContinuousOn (fun y ↦ ‖iteratedFDerivWithin ℝ j Φ U y‖) K :=
      ((hΦ.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top)
        hU.uniqueDiffOn).mono hKU).norm
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hcont
    exact ⟨max B 0, le_max_right _ _, fun y hy ↦ by
      have := hB y hy; rw [Real.norm_of_nonneg (norm_nonneg _)] at this
      exact this.trans (le_max_left _ _)⟩
  choose B hB0 hB using hbound_j
  let D : ℝ := 1 + ‖(headEmbedCLM n).comp (headCLM n)‖ +
    ∑ j ∈ Finset.range (m + 1), ‖tailEmbedCLM' n‖ * B j
  have hD1 : 1 ≤ D := by
    have hsum : 0 ≤ ∑ j ∈ Finset.range (m + 1), ‖tailEmbedCLM' n‖ * B j :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg _) (hB0 j)
    linarith [norm_nonneg ((headEmbedCLM n).comp (headCLM n))]
  refine ⟨D, hD1, fun p hpK j hj1 hjm ↦ ?_⟩
  have hpS : p ∈ S := by
    change tailCLM n p ∈ U
    rw [tailCLM_apply]
    exact hKU hpK
  have heq : cylMap Φ = fun q ↦ ((headEmbedCLM n).comp (headCLM n)) q +
      (tailEmbedCLM' n ∘ Φ ∘ tailCLM n) q := by
    funext q; exact cylMap_eq Φ q
  have hsm1 : ContDiffOn ℝ ∞ ((headEmbedCLM n).comp (headCLM n)) S :=
    ((headEmbedCLM n).comp (headCLM n)).contDiff.contDiffOn
  have hsm2 : ContDiffOn ℝ ∞ (tailEmbedCLM' n ∘ Φ ∘ tailCLM n) S :=
    (tailEmbedCLM' n).contDiff.comp_contDiffOn (hΦ.comp (tailCLM n).contDiff.contDiffOn fun _ h ↦ h)
  have hadd : iteratedFDerivWithin ℝ j (cylMap Φ) S p =
      iteratedFDerivWithin ℝ j ((headEmbedCLM n).comp (headCLM n)) S p +
        iteratedFDerivWithin ℝ j (tailEmbedCLM' n ∘ Φ ∘ tailCLM n) S p := by
    rw [heq]
    exact iteratedFDerivWithin_add_apply
      (hsm1.contDiffWithinAt hpS |>.of_le (by exact_mod_cast le_top))
      (hsm2.contDiffWithinAt hpS |>.of_le (by exact_mod_cast le_top)) hS.uniqueDiffOn hpS
  have hterm1 : ‖iteratedFDerivWithin ℝ j ((headEmbedCLM n).comp (headCLM n)) S p‖ ≤
      ‖(headEmbedCLM n).comp (headCLM n)‖ := by
    rw [iteratedFDerivWithin_of_isOpen j hS hpS]
    rcases eq_or_lt_of_le hj1 with rfl | hj2
    · rw [norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ j from hj2)
      have hfd : fderiv ℝ ((headEmbedCLM n).comp (headCLM n)) =
          fun _ ↦ (headEmbedCLM n).comp (headCLM n) := by
        funext q; exact ((headEmbedCLM n).comp (headCLM n)).fderiv
      rw [show 2 + k = (k + 1) + 1 by omega, ← norm_iteratedFDeriv_fderiv, hfd,
        iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
      simp [norm_nonneg]
  have hterm2 : ‖iteratedFDerivWithin ℝ j (tailEmbedCLM' n ∘ Φ ∘ tailCLM n) S p‖ ≤
      ‖tailEmbedCLM' n‖ * B j := by
    have hcomp_eq : iteratedFDerivWithin ℝ j (tailEmbedCLM' n ∘ Φ ∘ tailCLM n) S p =
        (tailEmbedCLM' n).compContinuousMultilinearMap
          (iteratedFDerivWithin ℝ j (Φ ∘ tailCLM n) S p) :=
      (tailEmbedCLM' n).iteratedFDerivWithin_comp_left
        ((hΦ.comp (tailCLM n).contDiff.contDiffOn fun _ h ↦ h).contDiffWithinAt hpS)
        hS.uniqueDiffOn hpS (by exact_mod_cast le_top)
    have hcomp_r : ‖iteratedFDerivWithin ℝ j (Φ ∘ tailCLM n) S p‖ ≤
        ‖iteratedFDerivWithin ℝ j Φ U (tailCLM n p)‖ * ‖tailCLM n‖ ^ j := by
      have h1 : iteratedFDerivWithin ℝ j (Φ ∘ tailCLM n) S p =
          (iteratedFDerivWithin ℝ j Φ U (tailCLM n p)).compContinuousLinearMap
            fun _ ↦ tailCLM n :=
        (tailCLM n).iteratedFDerivWithin_comp_right hΦ hU.uniqueDiffOn hS.uniqueDiffOn hpS
          (by exact_mod_cast le_top)
      rw [h1]
      simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le
          (iteratedFDerivWithin ℝ j Φ U (tailCLM n p)) (fun _ : Fin j ↦ tailCLM n)
    calc ‖iteratedFDerivWithin ℝ j (tailEmbedCLM' n ∘ Φ ∘ tailCLM n) S p‖
        ≤ ‖tailEmbedCLM' n‖ * ‖iteratedFDerivWithin ℝ j (Φ ∘ tailCLM n) S p‖ := by
          rw [hcomp_eq]; exact (tailEmbedCLM' n).norm_compContinuousMultilinearMap_le _
      _ ≤ ‖tailEmbedCLM' n‖ * (‖iteratedFDerivWithin ℝ j Φ U (tailCLM n p)‖ * ‖tailCLM n‖ ^ j) :=
          mul_le_mul_of_nonneg_left hcomp_r (norm_nonneg _)
      _ ≤ ‖tailEmbedCLM' n‖ * (B j * 1 ^ j) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact mul_le_mul (hB j (tailCoord p) hpK)
            (pow_le_pow_left₀ (norm_nonneg _) (norm_tailCLM_le n) j) (by positivity) (hB0 j)
      _ = ‖tailEmbedCLM' n‖ * B j := by simp
  have hmem : j ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hjm)
  have hterm2_le : ‖tailEmbedCLM' n‖ * B j ≤
      ∑ i ∈ Finset.range (m + 1), ‖tailEmbedCLM' n‖ * B i :=
    Finset.single_le_sum (fun i _ ↦ mul_nonneg (norm_nonneg _) (hB0 i)) hmem
  have hle_D : ‖iteratedFDerivWithin ℝ j (cylMap Φ) S p‖ ≤ D := by
    rw [hadd]
    exact (norm_add_le _ _).trans (by linarith)
  exact hle_D.trans (le_self_pow₀ hD1 (by omega))

/-- Cylindrical diffeomorphism pullback $u \mapsto \eta(y) u(x, \Phi(y))$ as a Schwartz map on
$\mathbb{R}^{n+1}$. -/
def cylPullbackSchwartz {U : Set (TauCeti.CoordinateSpace n)} (hU : IsOpen U)
    {Φ : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n} (hΦ : ContDiffOn ℝ ∞ Φ U)
    (η : 𝓢(TauCeti.CoordinateSpace n, ℂ))
    (hη : HasCompactSupport (η : TauCeti.CoordinateSpace n → ℂ))
    (hηU : tsupport (η : TauCeti.CoordinateSpace n → ℂ) ⊆ U)
    (u : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)) : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) where
  toFun := cylPullbackFun U Φ η u
  smooth' := by
    let S : Set (TauCeti.CoordinateSpace (n + 1)) := tailCLM n ⁻¹' U
    have hS : IsOpen S := hU.preimage (tailCLM n).continuous
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : tailCoord p ∈ U
    · have hpS : p ∈ S := hp
      have hev : cylPullbackFun U Φ η u =ᶠ[𝓝 p]
          fun q ↦ η (tailCoord q) * u (cylMap Φ q) := by
        filter_upwards [hS.mem_nhds hpS] with q hq
        exact Set.indicator_of_mem (show tailCoord q ∈ U from hq) _
      have hη_sm : ContDiffAt ℝ ∞ (fun q ↦ η (tailCoord q)) p :=
        (η.smooth'.comp (tailCLM n).contDiff).contDiffAt
      have hu_sm : ContDiffAt ℝ ∞ (fun q ↦ u (cylMap Φ q)) p :=
        u.smooth'.contDiffAt.comp p ((contDiffOn_cylMap hΦ).contDiffAt (hS.mem_nhds hpS))
      exact (hη_sm.mul hu_sm).congr_of_eventuallyEq hev
    · have hnot : tailCoord p ∉ tsupport (η : TauCeti.CoordinateSpace n → ℂ) :=
        fun hm ↦ hp (hηU hm)
      have hopen : IsOpen (tailCLM n ⁻¹' (tsupport (η : TauCeti.CoordinateSpace n → ℂ))ᶜ) :=
        (isClosed_tsupport _).isOpen_compl.preimage (tailCLM n).continuous
      have hev : cylPullbackFun U Φ η u =ᶠ[𝓝 p] fun _ ↦ (0 : ℂ) := by
        filter_upwards [hopen.mem_nhds hnot] with q hq
        have hη0 : η (tailCoord q) = 0 := image_eq_zero_of_notMem_tsupport hq
        by_cases hqU : tailCoord q ∈ U
        · simp [cylPullbackFun, Set.indicator_of_mem hqU, hη0]
        · exact Set.indicator_of_notMem hqU _
      exact contDiffAt_const.congr_of_eventuallyEq hev
  decay' k m := by
    let K : Set (TauCeti.CoordinateSpace n) := tsupport (η : TauCeti.CoordinateSpace n → ℂ)
    let S : Set (TauCeti.CoordinateSpace (n + 1)) := tailCLM n ⁻¹' U
    have hS : IsOpen S := hU.preimage (tailCLM n).continuous
    obtain ⟨R, hR⟩ := hη.exists_bound_of_continuousOn (s := K) continuous_norm.continuousOn
    let R0 : ℝ := max R 0
    have hR0 : 0 ≤ R0 := le_max_right _ _
    have hy_le : ∀ y ∈ K, ‖y‖ ≤ R0 := fun y hy ↦ by
      have := hR y hy; rw [Real.norm_of_nonneg (norm_nonneg _)] at this
      exact this.trans (le_max_left _ _)
    obtain ⟨D, hD1, hD⟩ := norm_iteratedFDerivWithin_cylMap_bound hU hΦ hη hηU m
    obtain ⟨hη_sm, hη_bd⟩ := bounded_derivs_schwartz η
    obtain ⟨hη_tl_sm, hη_tl_bd⟩ := bounded_derivs_comp_tail hη_sm hη_bd
    choose Cη hCη using hη_tl_bd
    have hu_dec : ∀ i : ℕ, ∃ Cu : ℝ, 0 ≤ Cu ∧ ∀ z : TauCeti.CoordinateSpace (n + 1),
        (1 + ‖z‖) ^ k * ‖iteratedFDeriv ℝ i u z‖ ≤ Cu := fun i ↦ by
      obtain ⟨A0, hA0⟩ := u.decay' 0 i
      obtain ⟨Ak, hAk⟩ := u.decay' k i
      refine ⟨2 ^ k * (max A0 0 + max Ak 0), by positivity, fun z ↦ ?_⟩
      have hpow : (1 + ‖z‖) ^ k ≤ 2 ^ k * (1 + ‖z‖ ^ k) := by
        rcases le_or_gt ‖z‖ 1 with hz1 | hz1
        · calc (1 + ‖z‖) ^ k ≤ (1 + 1) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
            _ = 2 ^ k * 1 := by norm_num
            _ ≤ 2 ^ k * (1 + ‖z‖ ^ k) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              linarith [pow_nonneg (norm_nonneg z) k]
        · calc (1 + ‖z‖) ^ k ≤ (‖z‖ + ‖z‖) ^ k :=
              pow_le_pow_left₀ (by positivity) (by linarith) k
            _ = 2 ^ k * ‖z‖ ^ k := by rw [← two_mul, mul_pow]
            _ ≤ 2 ^ k * (1 + ‖z‖ ^ k) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity); linarith
      calc (1 + ‖z‖) ^ k * ‖iteratedFDeriv ℝ i u z‖
          ≤ 2 ^ k * (1 + ‖z‖ ^ k) * ‖iteratedFDeriv ℝ i u z‖ :=
            mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
        _ = 2 ^ k * (‖iteratedFDeriv ℝ i u z‖ + ‖z‖ ^ k * ‖iteratedFDeriv ℝ i u z‖) := by ring
        _ ≤ 2 ^ k * (max A0 0 + max Ak 0) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
            · have := hA0 z; simp at this; exact this.trans (le_max_left _ _)
            · exact (hAk z).trans (le_max_left _ _)
    choose Cu hCu0 hCu using hu_dec
    let Cmax : ℝ := ∑ i ∈ Finset.range (m + 1), Cu i
    have hCmax0 : 0 ≤ Cmax := Finset.sum_nonneg fun i _ ↦ hCu0 i
    let Ctot : ℝ := (1 + R0) ^ k * ∑ i ∈ Finset.range (m + 1),
      (m.choose i : ℝ) * max (Cη i) 0 * ((Nat.factorial (m - i) : ℝ) * Cmax * D ^ (m - i))
    refine ⟨max Ctot 0, fun p ↦ ?_⟩
    by_cases hpK : tailCoord p ∈ K
    · have hpS : p ∈ S := by
        change tailCLM n p ∈ U
        rw [tailCLM_apply]
        exact hηU hpK
      have hev : cylPullbackFun U Φ η u =ᶠ[𝓝 p]
          fun q ↦ η (tailCoord q) * (u ∘ cylMap Φ) q := by
        filter_upwards [hS.mem_nhds hpS] with q hq
        exact Set.indicator_of_mem (show tailCoord q ∈ U from hq) _
      have hfd_eq : iteratedFDeriv ℝ m (cylPullbackFun U Φ η u) p =
          iteratedFDerivWithin ℝ m (fun q ↦ η (tailCoord q) * (u ∘ cylMap Φ) q) S p := by
        rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDerivWithin_of_isOpen m hS hpS]
      have hnorm_p : ‖p‖ ≤ (1 + R0) * (1 + ‖cylMap Φ p‖) := by
        have h0 : |p 0| ≤ ‖cylMap Φ p‖ := by
          have hsq : |p 0| ^ 2 ≤ ‖cylMap Φ p‖ ^ 2 := by
            rw [cylMap, norm_consCoord_sq, sq_abs]
            nlinarith [sq_nonneg ‖Φ (tailCoord p)‖]
          exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq
        have hp_tri : ‖p‖ ≤ |p 0| + ‖tailCoord p‖ := by
          have hsq : ‖p‖ ^ 2 ≤ (|p 0| + ‖tailCoord p‖) ^ 2 := by
            have h := norm_consCoord_sq (p 0) (tailCoord p)
            rw [consCoord_head_tail p] at h
            nlinarith [sq_abs (p 0), abs_nonneg (p 0), norm_nonneg (tailCoord p)]
          exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
        have hyR : ‖tailCoord p‖ ≤ R0 := hy_le (tailCoord p) hpK
        nlinarith [norm_nonneg (cylMap Φ p)]
      have hcomp_bd : ∀ j ≤ m,
          (1 + ‖cylMap Φ p‖) ^ k * ‖iteratedFDerivWithin ℝ j (u ∘ cylMap Φ) S p‖ ≤
            (Nat.factorial j : ℝ) * Cmax * D ^ j := fun j hjm ↦ by
        have h1pos : 0 < (1 + ‖cylMap Φ p‖) ^ k := by positivity
        have hC_step : ∀ i ≤ j,
            ‖iteratedFDerivWithin ℝ i u univ (cylMap Φ p)‖ ≤
              Cmax / (1 + ‖cylMap Φ p‖) ^ k := fun i hij ↦ by
          rw [iteratedFDerivWithin_univ, le_div_iff₀ h1pos, mul_comm]
          have hCi : Cu i ≤ Cmax :=
            Finset.single_le_sum (fun l _ ↦ hCu0 l) (Finset.mem_range.mpr (by omega))
          exact (hCu i (cylMap Φ p)).trans hCi
        have hcomp := norm_iteratedFDerivWithin_comp_le (g := u) (f := cylMap Φ) (n := j)
          (N := ∞) (t := univ) (s := S) u.smooth'.contDiffOn (contDiffOn_cylMap hΦ)
          (by exact_mod_cast le_top) uniqueDiffOn_univ hS.uniqueDiffOn
          (fun _ _ ↦ trivial) hpS hC_step (fun i hi1 hij ↦ hD p hpK i hi1 (hij.trans hjm))
        calc (1 + ‖cylMap Φ p‖) ^ k * ‖iteratedFDerivWithin ℝ j (u ∘ cylMap Φ) S p‖
            ≤ (1 + ‖cylMap Φ p‖) ^ k *
                ((Nat.factorial j : ℝ) * (Cmax / (1 + ‖cylMap Φ p‖) ^ k) * D ^ j) :=
              mul_le_mul_of_nonneg_left hcomp (by positivity)
          _ = (Nat.factorial j : ℝ) * Cmax * D ^ j := by field_simp [h1pos.ne']
      rw [hfd_eq]
      have hmul := norm_iteratedFDerivWithin_mul_le (n := m) hη_tl_sm.contDiffOn
        (u.smooth'.comp_contDiffOn (contDiffOn_cylMap hΦ)) hS.uniqueDiffOn hpS
        (by exact_mod_cast le_top)
      calc ‖p‖ ^ k * ‖iteratedFDerivWithin ℝ m (fun q ↦ η (tailCoord q) * (u ∘ cylMap Φ) q) S p‖
          ≤ ((1 + R0) ^ k * (1 + ‖cylMap Φ p‖) ^ k) *
              ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
                ‖iteratedFDerivWithin ℝ i (fun q ↦ η (tailCoord q)) S p‖ *
                ‖iteratedFDerivWithin ℝ (m - i) (u ∘ cylMap Φ) S p‖ := by
            rw [← mul_pow]
            exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg p) hnorm_p k) hmul (norm_nonneg _)
              (by positivity)
        _ = (1 + R0) ^ k * ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
              ‖iteratedFDerivWithin ℝ i (fun q ↦ η (tailCoord q)) S p‖ *
              ((1 + ‖cylMap Φ p‖) ^ k * ‖iteratedFDerivWithin ℝ (m - i) (u ∘ cylMap Φ) S p‖) := by
            rw [mul_assoc, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ ≤ Ctot := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) (by positivity)
            rw [iteratedFDerivWithin_of_isOpen i hS hpS]
            have h1 : ‖iteratedFDeriv ℝ i (fun q ↦ η (tailCoord q)) p‖ ≤ max (Cη i) 0 :=
              (hCη i p).trans (le_max_left _ _)
            have h2 := hcomp_bd (m - i) (Nat.sub_le m i)
            rw [mul_assoc, mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            exact mul_le_mul h1 h2 (by positivity) (le_max_right _ _)
        _ ≤ max Ctot 0 := le_max_left _ _
    · have hopen : IsOpen (tailCLM n ⁻¹' Kᶜ) :=
        (isClosed_tsupport _).isOpen_compl.preimage (tailCLM n).continuous
      have hev : cylPullbackFun U Φ η u =ᶠ[𝓝 p] fun _ ↦ (0 : ℂ) := by
        filter_upwards [hopen.mem_nhds hpK] with q hq
        have hη0 : η (tailCoord q) = 0 := image_eq_zero_of_notMem_tsupport hq
        by_cases hqU : tailCoord q ∈ U
        · simp [cylPullbackFun, Set.indicator_of_mem hqU, hη0]
        · exact Set.indicator_of_notMem hqU _
      rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_fun_zero]
      simp

lemma cylPullbackSchwartz_apply {U : Set (TauCeti.CoordinateSpace n)} (hU : IsOpen U)
    {Φ : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n} (hΦ : ContDiffOn ℝ ∞ Φ U)
    (η : 𝓢(TauCeti.CoordinateSpace n, ℂ))
    (hη : HasCompactSupport (η : TauCeti.CoordinateSpace n → ℂ))
    (hηU : tsupport (η : TauCeti.CoordinateSpace n → ℂ) ⊆ U)
    (u : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)) (p : TauCeti.CoordinateSpace (n + 1)) :
    cylPullbackSchwartz hU hΦ η hη hηU u p = cylPullbackFun U Φ η u p := rfl

/-- Complex-linear map wrapper for `cylPullbackSchwartz`. -/
def cylPullbackSchwartzLM {U : Set (TauCeti.CoordinateSpace n)} (hU : IsOpen U)
    {Φ : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n} (hΦ : ContDiffOn ℝ ∞ Φ U)
    (η : 𝓢(TauCeti.CoordinateSpace n, ℂ))
    (hη : HasCompactSupport (η : TauCeti.CoordinateSpace n → ℂ))
    (hηU : tsupport (η : TauCeti.CoordinateSpace n → ℂ) ⊆ U) :
    𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) →ₗ[ℂ] 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) where
  toFun := cylPullbackSchwartz hU hΦ η hη hηU
  map_add' u v := by
    ext p
    simp only [cylPullbackSchwartz_apply, cylPullbackFun, add_apply]
    by_cases hp : tailCoord p ∈ U
    · simp only [Set.indicator_of_mem hp]; ring
    · simp [Set.indicator_of_notMem hp]
  map_smul' c u := by
    ext p
    simp only [cylPullbackSchwartz_apply, cylPullbackFun, smul_apply, RingHom.id_apply,
      smul_eq_mul]
    by_cases hp : tailCoord p ∈ U
    · simp only [Set.indicator_of_mem hp]; ring
    · simp [Set.indicator_of_notMem hp]

@[simp] lemma cylPullbackSchwartzLM_apply {U : Set (TauCeti.CoordinateSpace n)} (hU : IsOpen U)
    {Φ : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n} (hΦ : ContDiffOn ℝ ∞ Φ U)
    (η : 𝓢(TauCeti.CoordinateSpace n, ℂ))
    (hη : HasCompactSupport (η : TauCeti.CoordinateSpace n → ℂ))
    (hηU : tsupport (η : TauCeti.CoordinateSpace n → ℂ) ⊆ U)
    (u : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)) :
    cylPullbackSchwartzLM hU hΦ η hη hηU u = cylPullbackSchwartz hU hΦ η hη hηU u := rfl

lemma partialFourierX_cylPullback {U : Set (TauCeti.CoordinateSpace n)} (hU : IsOpen U)
    {Φ : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n} (hΦ : ContDiffOn ℝ ∞ Φ U)
    (η : 𝓢(TauCeti.CoordinateSpace n, ℂ))
    (hη : HasCompactSupport (η : TauCeti.CoordinateSpace n → ℂ))
    (hηU : tsupport (η : TauCeti.CoordinateSpace n → ℂ) ⊆ U)
    (u : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)) (ζ : ℝ) :
    partialFourierX (cylPullbackSchwartz hU hΦ η hη hηU u) ζ =
      pullbackSchwartz hU hΦ η hη hηU (partialFourierX u ζ) := by
  ext y
  rw [partialFourierX_apply, pullbackSchwartz_apply]
  by_cases hy : y ∈ U
  · simp only [Set.indicator_of_mem hy, cylPullbackSchwartz_apply, cylPullbackFun,
      tailCoord_consCoord, consCoord_zero, partialFourierX_apply]
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [Circle.smul_def, smul_eq_mul]
    ring
  · simp [Set.indicator_of_notMem hy, cylPullbackSchwartz_apply, cylPullbackFun,
      tailCoord_consCoord]

private lemma exists_norm_cylPullback_nat_le (k : ℕ)
    {U V : Set (TauCeti.CoordinateSpace n)} (hU : IsOpen U) (hV : IsOpen V)
    {Φ Ψ : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n}
    (hΦ : ContDiffOn ℝ ∞ Φ U) (hΨ : ContDiffOn ℝ ∞ Ψ V)
    (hΦ_maps : MapsTo Φ U V) (hΨ_maps : MapsTo Ψ V U)
    (hΨΦ : LeftInvOn Ψ Φ U) (hΦΨ : LeftInvOn Φ Ψ V)
    (η : 𝓢(TauCeti.CoordinateSpace n, ℂ))
    (hη : HasCompactSupport (η : TauCeti.CoordinateSpace n → ℂ))
    (hηU : tsupport (η : TauCeti.CoordinateSpace n → ℂ) ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 (cylPullbackSchwartz hU hΦ η hη hηU u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ := by
  have hbd : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ g : 𝓢(TauCeti.CoordinateSpace n, ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM (m : ℝ) 2 (pullbackSchwartz hU hΦ η hη hηU g)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM (m : ℝ) 2 g‖ :=
    fun m ↦ exists_norm_pullback_le (m : ℝ) hU hV hΦ hΨ hΦ_maps hΨ_maps hΨΦ hΦΨ η hη hηU
  choose C hC0 hCle using hbd
  let M : ℝ := ∑ j ∈ Finset.range (k + 1), C (k - j)
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun j _ ↦ hC0 (k - j)
  have hC_le_M : ∀ j ∈ Finset.range (k + 1), C (k - j) ≤ M :=
    fun j hj ↦ Finset.single_le_sum (fun l _ ↦ hC0 (k - l)) hj
  have hslice_eq : ∀ (v : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)) (ζ : ℝ),
      (∫ ξ : TauCeti.CoordinateSpace n,
          (1 + ζ ^ 2 + ‖ξ‖ ^ 2) ^ (k : ℝ) * ‖𝓕 (partialFourierX v ζ) ξ‖ ^ 2) =
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (ζ ^ 2) ^ j *
          ‖SchwartzMap.toBesselPotentialSpaceCLM ((k - j : ℕ) : ℝ) 2
            (partialFourierX v ζ)‖ ^ 2 := by
    intro v ζ
    have hint_j : ∀ j ∈ Finset.range (k + 1),
        Integrable (fun ξ : TauCeti.CoordinateSpace n ↦
          ((k.choose j : ℝ) * (ζ ^ 2) ^ j) *
            ((1 + ‖ξ‖ ^ 2) ^ ((k - j : ℕ) : ℝ) * ‖𝓕 (partialFourierX v ζ) ξ‖ ^ 2))
          volume := fun j _ ↦
      (integrable_paramSobolevIntegrand ((k - j : ℕ) : ℝ) 0 (partialFourierX v ζ)).congr
        (.of_forall fun ξ ↦ by simp [zero_pow two_ne_zero]) |>.const_mul _
    have hpoint : ∀ ξ : TauCeti.CoordinateSpace n,
        (1 + ζ ^ 2 + ‖ξ‖ ^ 2) ^ (k : ℝ) * ‖𝓕 (partialFourierX v ζ) ξ‖ ^ 2 =
          ∑ j ∈ Finset.range (k + 1),
            ((k.choose j : ℝ) * (ζ ^ 2) ^ j) *
              ((1 + ‖ξ‖ ^ 2) ^ ((k - j : ℕ) : ℝ) * ‖𝓕 (partialFourierX v ζ) ξ‖ ^ 2) := fun ξ ↦ by
      rw [Real.rpow_natCast, show 1 + ζ ^ 2 + ‖ξ‖ ^ 2 = ζ ^ 2 + (1 + ‖ξ‖ ^ 2) by ring,
        add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Real.rpow_natCast]
      ring
    simp_rw [hpoint]
    rw [integral_finsetSum _ hint_j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, norm_toBessel_sq_eq_integral]
  have hdis_int : ∀ v : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ),
      Integrable (fun ζ : ℝ ↦ ∫ ξ : TauCeti.CoordinateSpace n,
          (1 + ζ ^ 2 + ‖ξ‖ ^ 2) ^ (k : ℝ) * ‖𝓕 (partialFourierX v ζ) ξ‖ ^ 2) volume ∧
        ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 v‖ ^ 2 =
          ∫ ζ : ℝ, ∫ ξ : TauCeti.CoordinateSpace n,
            (1 + ζ ^ 2 + ‖ξ‖ ^ 2) ^ (k : ℝ) * ‖𝓕 (partialFourierX v ζ) ξ‖ ^ 2 := fun v ↦ by
    have hL2 := SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier (k : ℝ) v 2
    have h1 := (memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).mp hL2
    have h2 : Integrable (fun ξ : TauCeti.CoordinateSpace (n + 1) ↦
        (1 + ‖ξ‖ ^ 2) ^ (k : ℝ) * ‖𝓕 v ξ‖ ^ 2) volume :=
      h1.congr (.of_forall fun ξ ↦ by
        dsimp only
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
          ← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2)) 2,
          ← Real.rpow_mul (by positivity)]
        congr 2; ring)
    have hprod : Integrable (fun p : ℝ × TauCeti.CoordinateSpace n ↦
        (1 + ‖consCoordMeasEquiv n p‖ ^ 2) ^ (k : ℝ) * ‖𝓕 v (consCoordMeasEquiv n p)‖ ^ 2)
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (measurePreserving_consCoordMeasEquiv n).integrable_comp_emb
        (consCoordMeasEquiv n).measurableEmbedding |>.mpr h2
    have hcongr : ∀ ζ : ℝ,
        (∫ ξ : TauCeti.CoordinateSpace n,
          (1 + ‖consCoordMeasEquiv n (ζ, ξ)‖ ^ 2) ^ (k : ℝ) *
            ‖𝓕 v (consCoordMeasEquiv n (ζ, ξ))‖ ^ 2) =
        ∫ ξ : TauCeti.CoordinateSpace n,
          (1 + ζ ^ 2 + ‖ξ‖ ^ 2) ^ (k : ℝ) * ‖𝓕 (partialFourierX v ζ) ξ‖ ^ 2 := fun ζ ↦ by
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [consCoordMeasEquiv_apply, norm_consCoord_sq, fourier_partialFourierX, add_assoc]
    refine ⟨hprod.integral_prod_left.congr (.of_forall hcongr), ?_⟩
    rw [norm_toBessel_sq_eq_integral,
      ← (measurePreserving_consCoordMeasEquiv n).integral_comp
        (consCoordMeasEquiv n).measurableEmbedding
        (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (k : ℝ) * ‖𝓕 v ξ‖ ^ 2),
      Measure.volume_eq_prod, MeasureTheory.integral_prod _ hprod]
    exact integral_congr_ae (.of_forall hcongr)
  refine ⟨M, hM0, fun u ↦ ?_⟩
  have hsq : ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
        (cylPullbackSchwartz hU hΦ η hη hηU u)‖ ^ 2 ≤
      M ^ 2 * ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ ^ 2 := by
    rw [(hdis_int _).2, (hdis_int u).2, ← integral_const_mul]
    refine integral_mono (hdis_int _).1 ((hdis_int u).1.const_mul _) fun ζ ↦ ?_
    rw [hslice_eq, hslice_eq, partialFourierX_cylPullback, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hstep : ‖SchwartzMap.toBesselPotentialSpaceCLM ((k - j : ℕ) : ℝ) 2
          (pullbackSchwartz hU hΦ η hη hηU (partialFourierX u ζ))‖ ^ 2 ≤
        M ^ 2 * ‖SchwartzMap.toBesselPotentialSpaceCLM ((k - j : ℕ) : ℝ) 2
          (partialFourierX u ζ)‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hCle (k - j) (partialFourierX u ζ)) 2
      rw [mul_pow] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hC0 (k - j)) (hC_le_M j hj) 2) (sq_nonneg _))
    calc (k.choose j : ℝ) * (ζ ^ 2) ^ j *
          ‖SchwartzMap.toBesselPotentialSpaceCLM ((k - j : ℕ) : ℝ) 2
            (pullbackSchwartz hU hΦ η hη hηU (partialFourierX u ζ))‖ ^ 2
        ≤ (k.choose j : ℝ) * (ζ ^ 2) ^ j *
          (M ^ 2 * ‖SchwartzMap.toBesselPotentialSpaceCLM ((k - j : ℕ) : ℝ) 2
            (partialFourierX u ζ)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = M ^ 2 * ((k.choose j : ℝ) * (ζ ^ 2) ^ j *
          ‖SchwartzMap.toBesselPotentialSpaceCLM ((k - j : ℕ) : ℝ) 2
            (partialFourierX u ζ)‖ ^ 2) := by ring
  have hsq' : ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2
        (cylPullbackSchwartz hU hΦ η hη hηU u)‖ ^ 2 ≤
      (M * ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖) ^ 2 := by
    rw [mul_pow]; exact hsq
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq'

private lemma contDiff_clm_det_cyl :
    ContDiff ℝ ∞ (fun L : TauCeti.CoordinateSpace n →L[ℝ] TauCeti.CoordinateSpace n ↦ L.det) := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hdet : (fun L : TauCeti.CoordinateSpace n →L[ℝ] TauCeti.CoordinateSpace n ↦ L.det) =
      fun L ↦ ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ i : Fin n, L (EuclideanSpace.single i (1 : ℝ)) (σ i) := by
    ext L
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
    congr 1
  rw [hdet]
  refine ContDiff.sum fun σ _ ↦ ContDiff.mul contDiff_const (contDiff_prod fun i _ ↦ ?_)
  let ev : (TauCeti.CoordinateSpace n →L[ℝ] TauCeti.CoordinateSpace n) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (σ i)).comp
      (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i (1 : ℝ)))
  exact ev.contDiff

private lemma contDiffAt_abs_ne_zero {r : ℝ} (hr : r ≠ 0) : ContDiffAt ℝ ∞ abs r := by
  rcases hr.lt_or_gt with hlt | hgt
  · exact contDiffAt_id.neg.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun x hx ↦ abs_of_neg hx)
  · exact contDiffAt_id.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun x hx ↦ abs_of_pos hx)

private lemma exists_norm_cylPullback_int_le (k : ℤ)
    {U V : Set (TauCeti.CoordinateSpace n)} (hU : IsOpen U) (hV : IsOpen V)
    {Φ Ψ : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n}
    (hΦ : ContDiffOn ℝ ∞ Φ U) (hΨ : ContDiffOn ℝ ∞ Ψ V)
    (hΦ_maps : MapsTo Φ U V) (hΨ_maps : MapsTo Ψ V U)
    (hΨΦ : LeftInvOn Ψ Φ U) (hΦΨ : LeftInvOn Φ Ψ V)
    (η : 𝓢(TauCeti.CoordinateSpace n, ℂ))
    (hη : HasCompactSupport (η : TauCeti.CoordinateSpace n → ℂ))
    (hηU : tsupport (η : TauCeti.CoordinateSpace n → ℂ) ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 (cylPullbackSchwartz hU hΦ η hη hηU u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) 2 u‖ := by
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · have hcast : ((m : ℤ) : ℝ) = (m : ℝ) := Int.cast_natCast m
    rw [hcast]
    exact exists_norm_cylPullback_nat_le m hU hV hΦ hΨ hΦ_maps hΨ_maps hΨΦ hΦΨ η hη hηU
  · have hdetΨ_ne : ∀ y ∈ V, (fderiv ℝ Ψ y).det ≠ 0 := fun y hy ↦ by
      have h1 : HasFDerivAt Ψ (fderiv ℝ Ψ y) y :=
        ((hΨ.differentiableOn (by simp)).differentiableAt (hV.mem_nhds hy)).hasFDerivAt
      have h2 : HasFDerivAt Φ (fderiv ℝ Φ (Ψ y)) (Ψ y) :=
        ((hΦ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hΨ_maps hy))).hasFDerivAt
      have hcomp := h2.comp y h1
      have hid : HasFDerivAt (Φ ∘ Ψ) (ContinuousLinearMap.id ℝ _) y :=
        (hasFDerivAt_id y).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hV.mem_nhds hy) fun z hz ↦ hΦΨ hz)
      have hmul : (fderiv ℝ Φ (Ψ y)).det * (fderiv ℝ Ψ y).det = 1 := by
        simpa [ContinuousLinearMap.det] using congrArg ContinuousLinearMap.det (hcomp.unique hid)
      exact right_ne_zero_of_mul_eq_one hmul
    have himg_comp : IsCompact (Φ '' tsupport (η : TauCeti.CoordinateSpace n → ℂ)) :=
      hη.image_of_continuousOn (hΦ.continuousOn.mono hηU)
    have himg_sub : Φ '' tsupport (η : TauCeti.CoordinateSpace n → ℂ) ⊆ V := by
      rintro y ⟨x, hx, rfl⟩; exact hΦ_maps (hηU hx)
    let f_adj : TauCeti.CoordinateSpace n → ℂ := Set.indicator V fun y ↦
      ((|(fderiv ℝ Ψ y).det| : ℝ) : ℂ) * η (Ψ y)
    have hf_adj_supp :
        Function.support f_adj ⊆ Φ '' tsupport (η : TauCeti.CoordinateSpace n → ℂ) := fun y hy ↦ by
      by_cases hyV : y ∈ V
      · simp only [Function.mem_support, f_adj, Set.indicator_of_mem hyV] at hy
        exact ⟨Ψ y, subset_tsupport _ (right_ne_zero_of_mul hy), hΦΨ hyV⟩
      · simp only [Function.mem_support, f_adj, Set.indicator_of_notMem hyV, ne_eq,
          not_true_eq_false] at hy
    have hf_adj_cs : HasCompactSupport f_adj :=
      HasCompactSupport.of_support_subset_isCompact himg_comp hf_adj_supp
    have hf_adj_sm : ContDiff ℝ ∞ f_adj := by
      rw [contDiff_iff_contDiffAt]
      intro y
      by_cases hy : y ∈ V
      · have hev : f_adj =ᶠ[𝓝 y] fun z ↦ ((|(fderiv ℝ Ψ z).det| : ℝ) : ℂ) * η (Ψ z) := by
          filter_upwards [hV.mem_nhds hy] with z hz; exact Set.indicator_of_mem hz _
        have hdet_sm : ContDiffAt ℝ ∞ (abs ∘ fun z ↦ (fderiv ℝ Ψ z).det) y :=
          (contDiffAt_abs_ne_zero (hdetΨ_ne y hy)).comp y
            (contDiff_clm_det_cyl.contDiffAt.comp y
              ((hΨ.fderiv_of_isOpen hV (m := ∞) (by simp)).contDiffAt (hV.mem_nhds hy)))
        exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp y hdet_sm).mul
          (η.smooth'.contDiffAt.comp y (hΨ.contDiffAt (hV.mem_nhds hy)))).congr_of_eventuallyEq hev
      · have hnot : y ∉ Φ '' tsupport (η : TauCeti.CoordinateSpace n → ℂ) :=
          fun h ↦ hy (himg_sub h)
        have hev : f_adj =ᶠ[𝓝 y] 0 := by
          filter_upwards [himg_comp.isClosed.isOpen_compl.mem_nhds hnot] with z hz
          by_contra hne; exact hz (hf_adj_supp hne)
        exact contDiffAt_const.congr_of_eventuallyEq hev
    let η_adj : 𝓢(TauCeti.CoordinateSpace n, ℂ) := hf_adj_cs.toSchwartzMap hf_adj_sm
    have hη_adj_coe : (η_adj : TauCeti.CoordinateSpace n → ℂ) = f_adj :=
      funext (HasCompactSupport.toSchwartzMap_toFun _ _)
    have hη_adj_cs : HasCompactSupport (η_adj : TauCeti.CoordinateSpace n → ℂ) := by
      rw [hη_adj_coe]; exact hf_adj_cs
    have hη_adj_V : tsupport (η_adj : TauCeti.CoordinateSpace n → ℂ) ⊆ V := by
      rw [hη_adj_coe]; exact (closure_minimal hf_adj_supp himg_comp.isClosed).trans himg_sub
    obtain ⟨C, hC0, hle⟩ :=
      exists_norm_cylPullback_nat_le m hV hU hΨ hΦ hΨ_maps hΦ_maps hΦΨ hΨΦ η_adj hη_adj_cs hη_adj_V
    let M : H^{(m : ℝ)}(TauCeti.CoordinateSpace (n + 1), ℂ) →L[ℂ]
        H^{(m : ℝ)}(TauCeti.CoordinateSpace (n + 1), ℂ) :=
      LinearMap.extendOfNorm
        ((SchwartzMap.toBesselPotentialSpaceCLM (m : ℝ) 2).toLinearMap.comp
          (cylPullbackSchwartzLM hV hΨ η_adj hη_adj_cs hη_adj_V))
        (SchwartzMap.toBesselPotentialSpaceCLM (m : ℝ) 2).toLinearMap
    have hM_norm : ‖M‖ ≤ C := LinearMap.opNorm_extendOfNorm_le
      (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (p := 2) (m : ℝ) ENNReal.ofNat_ne_top)
      hC0 hle
    have hM_eq : ∀ φ : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ),
        M (SchwartzMap.toBesselPotentialSpaceCLM (m : ℝ) 2 φ) =
          SchwartzMap.toBesselPotentialSpaceCLM (m : ℝ) 2
            (cylPullbackSchwartz hV hΨ η_adj hη_adj_cs hη_adj_V φ) :=
      fun φ ↦ LinearMap.extendOfNorm_eq
        (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (p := 2) (m : ℝ) ENNReal.ofNat_ne_top)
        ⟨C, hle⟩ φ
    refine ⟨C, hC0, fun u ↦ ?_⟩
    have hcast : ((-(m : ℤ) : ℤ) : ℝ) = -(m : ℝ) := by simp
    rw [hcast]
    have hdual : scalarDualEquiv (m : ℝ)
        (SchwartzMap.toBesselPotentialSpaceCLM (-(m : ℝ)) 2
          (cylPullbackSchwartz hU hΦ η hη hηU u)) =
        (scalarDualEquiv (m : ℝ)
          (SchwartzMap.toBesselPotentialSpaceCLM (-(m : ℝ)) 2 u)).comp M := by
      refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun φ ↦ ?_
      rw [ContinuousLinearMap.comp_apply, hM_eq, scalarDualEquiv_toBesselPotentialSpaceCLM,
        scalarDualEquiv_toBesselPotentialSpaceCLM]
      have himg : Ψ '' V = U := by
        ext x
        exact ⟨by rintro ⟨y, hy, rfl⟩; exact hΨ_maps hy, fun hx ↦ ⟨Φ x, hΦ_maps hx, hΨΦ hx⟩⟩
      have hintL : Integrable (fun p : ℝ × TauCeti.CoordinateSpace n ↦
          φ (consCoordMeasEquiv n p) *
            cylPullbackSchwartz hU hΦ η hη hηU u (consCoordMeasEquiv n p))
          (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        have h1 := ((measurePreserving_consCoordMeasEquiv n).integrable_comp_emb
          (consCoordMeasEquiv n).measurableEmbedding).mpr
            (SchwartzMap.integrable (SchwartzMap.smulLeftCLM ℂ (φ : _ → ℂ)
              (cylPullbackSchwartz hU hΦ η hη hηU u)))
        exact h1.congr (.of_forall fun p ↦ by
          simp [SchwartzMap.smulLeftCLM_apply_apply φ.hasTemperateGrowth])
      have hintR : Integrable (fun p : ℝ × TauCeti.CoordinateSpace n ↦
          cylPullbackSchwartz hV hΨ η_adj hη_adj_cs hη_adj_V φ (consCoordMeasEquiv n p) *
            u (consCoordMeasEquiv n p))
          (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        have h1 := ((measurePreserving_consCoordMeasEquiv n).integrable_comp_emb
          (consCoordMeasEquiv n).measurableEmbedding).mpr
            (SchwartzMap.integrable (SchwartzMap.smulLeftCLM ℂ
              (cylPullbackSchwartz hV hΨ η_adj hη_adj_cs hη_adj_V φ : _ → ℂ) u))
        exact h1.congr (.of_forall fun p ↦ by
          simp [SchwartzMap.smulLeftCLM_apply_apply
            (cylPullbackSchwartz hV hΨ η_adj hη_adj_cs hη_adj_V φ).hasTemperateGrowth])
      rw [← (measurePreserving_consCoordMeasEquiv n).integral_comp
          (consCoordMeasEquiv n).measurableEmbedding
          (fun p ↦ φ p * cylPullbackSchwartz hU hΦ η hη hηU u p),
        ← (measurePreserving_consCoordMeasEquiv n).integral_comp
          (consCoordMeasEquiv n).measurableEmbedding
          (fun p ↦ cylPullbackSchwartz hV hΨ η_adj hη_adj_cs hη_adj_V φ p * u p),
        Measure.volume_eq_prod, MeasureTheory.integral_prod _ hintL,
        MeasureTheory.integral_prod _ hintR]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp_rw [consCoordMeasEquiv_apply]
      have hlhs : ∫ y : TauCeti.CoordinateSpace n,
            φ (consCoord x y) * cylPullbackSchwartz hU hΦ η hη hηU u (consCoord x y) =
          ∫ y in U, φ (consCoord x y) * (η y * u (consCoord x (Φ y))) := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun y hy ↦ by
          simp [cylPullbackSchwartz_apply, cylPullbackFun, tailCoord_consCoord,
            Set.indicator_of_notMem hy]]
        refine setIntegral_congr_fun hU.measurableSet fun y hy ↦ ?_
        simp [cylPullbackSchwartz_apply, cylPullbackFun, tailCoord_consCoord, consCoord_zero,
          Set.indicator_of_mem hy]
      have hrhs : ∫ y : TauCeti.CoordinateSpace n,
            cylPullbackSchwartz hV hΨ η_adj hη_adj_cs hη_adj_V φ (consCoord x y) *
              u (consCoord x y) =
          ∫ y in V, (η_adj y * φ (consCoord x (Ψ y))) * u (consCoord x y) := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := V) fun y hy ↦ by
          simp [cylPullbackSchwartz_apply, cylPullbackFun, tailCoord_consCoord,
            Set.indicator_of_notMem hy]]
        refine setIntegral_congr_fun hV.measurableSet fun y hy ↦ ?_
        simp [cylPullbackSchwartz_apply, cylPullbackFun, tailCoord_consCoord, consCoord_zero,
          Set.indicator_of_mem hy]
      rw [hlhs, hrhs, ← himg, integral_image_eq_integral_abs_det_fderiv_smul volume hV.measurableSet
        (fun y hy ↦ ((hΨ.differentiableOn (by simp)).differentiableAt
          (hV.mem_nhds hy)).hasFDerivAt.hasFDerivWithinAt) hΦΨ.injOn]
      refine setIntegral_congr_fun hV.measurableSet fun y hy ↦ ?_
      rw [hΦΨ hy, Complex.real_smul, congrFun hη_adj_coe y]
      simp only [f_adj, Set.indicator_of_mem hy]
      ring
    calc ‖SchwartzMap.toBesselPotentialSpaceCLM (-(m : ℝ)) 2
            (cylPullbackSchwartz hU hΦ η hη hηU u)‖
        = ‖scalarDualEquiv (m : ℝ) (SchwartzMap.toBesselPotentialSpaceCLM (-(m : ℝ)) 2
            (cylPullbackSchwartz hU hΦ η hη hηU u))‖ := (LinearIsometryEquiv.norm_map _ _).symm
      _ = ‖(scalarDualEquiv (m : ℝ)
            (SchwartzMap.toBesselPotentialSpaceCLM (-(m : ℝ)) 2 u)).comp M‖ := by rw [hdual]
      _ ≤ ‖scalarDualEquiv (m : ℝ)
            (SchwartzMap.toBesselPotentialSpaceCLM (-(m : ℝ)) 2 u)‖ * ‖M‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖SchwartzMap.toBesselPotentialSpaceCLM (-(m : ℝ)) 2 u‖ * C := by
            rw [LinearIsometryEquiv.norm_map]
            exact mul_le_mul_of_nonneg_left hM_norm (norm_nonneg _)
      _ = C * ‖SchwartzMap.toBesselPotentialSpaceCLM (-(m : ℝ)) 2 u‖ := mul_comm _ _

/-- Boundedness of the cylindrical diffeomorphism pullback
$u \mapsto \eta(y) u(x, \Phi(y))$ on $H^s(\mathbb{R}^{n+1}, \mathbb{C})$ for every
real order $s \in \mathbb{R}$. -/
lemma exists_norm_cylPullback_le (s : ℝ)
    {U V : Set (TauCeti.CoordinateSpace n)} (hU : IsOpen U) (hV : IsOpen V)
    {Φ Ψ : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n}
    (hΦ : ContDiffOn ℝ ∞ Φ U) (hΨ : ContDiffOn ℝ ∞ Ψ V)
    (hΦ_maps : MapsTo Φ U V) (hΨ_maps : MapsTo Ψ V U)
    (hΨΦ : LeftInvOn Ψ Φ U) (hΦΨ : LeftInvOn Φ Ψ V)
    (η : 𝓢(TauCeti.CoordinateSpace n, ℂ))
    (hη : HasCompactSupport (η : TauCeti.CoordinateSpace n → ℂ))
    (hηU : tsupport (η : TauCeti.CoordinateSpace n → ℂ) ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (cylPullbackSchwartz hU hΦ η hη hηU u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ :=
  exists_norm_schwartzLM_toBessel_le (cylPullbackSchwartzLM hU hΦ η hη hηU)
    (fun k ↦ exists_norm_cylPullback_int_le k hU hV hΦ hΨ hΦ_maps hΨ_maps hΨΦ hΦΨ η hη hηU) s

/-- Continuous linear extension of the cylindrical diffeomorphism pullback
$u \mapsto \eta(y) u(x, \Phi(y))$ to $H^s(\mathbb{R}^{n+1}, \mathbb{C})$ for all $s \in \mathbb{R}$.
-/
def compCylDiffeoCLM (s : ℝ)
    {U : Set (TauCeti.CoordinateSpace n)} (hU : IsOpen U)
    {Φ : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n} (hΦ : ContDiffOn ℝ ∞ Φ U)
    (η : 𝓢(TauCeti.CoordinateSpace n, ℂ))
    (hη : HasCompactSupport (η : TauCeti.CoordinateSpace n → ℂ))
    (hηU : tsupport (η : TauCeti.CoordinateSpace n → ℂ) ⊆ U) :
    H^{s}(TauCeti.CoordinateSpace (n + 1), ℂ) →L[ℂ]
      H^{s}(TauCeti.CoordinateSpace (n + 1), ℂ) :=
  LinearMap.extendOfNorm
    ((SchwartzMap.toBesselPotentialSpaceCLM s 2).toLinearMap.comp
      (cylPullbackSchwartzLM hU hΦ η hη hηU))
    (SchwartzMap.toBesselPotentialSpaceCLM s 2).toLinearMap

lemma compCylDiffeoCLM_toBessel (s : ℝ)
    {U V : Set (TauCeti.CoordinateSpace n)} (hU : IsOpen U) (hV : IsOpen V)
    {Φ Ψ : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n}
    (hΦ : ContDiffOn ℝ ∞ Φ U) (hΨ : ContDiffOn ℝ ∞ Ψ V)
    (hΦ_maps : MapsTo Φ U V) (hΨ_maps : MapsTo Ψ V U)
    (hΨΦ : LeftInvOn Ψ Φ U) (hΦΨ : LeftInvOn Φ Ψ V)
    (η : 𝓢(TauCeti.CoordinateSpace n, ℂ))
    (hη : HasCompactSupport (η : TauCeti.CoordinateSpace n → ℂ))
    (hηU : tsupport (η : TauCeti.CoordinateSpace n → ℂ) ⊆ U)
    (u : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)) :
    compCylDiffeoCLM s hU hΦ η hη hηU (SchwartzMap.toBesselPotentialSpaceCLM s 2 u) =
      SchwartzMap.toBesselPotentialSpaceCLM s 2 (cylPullbackSchwartz hU hΦ η hη hηU u) :=
  let ⟨C, _, hle⟩ := exists_norm_cylPullback_le s hU hV hΦ hΨ hΦ_maps hΨ_maps hΨΦ hΦΨ η hη hηU
  LinearMap.extendOfNorm_eq
    (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (p := 2) s ENNReal.ofNat_ne_top) ⟨C, hle⟩ u

end CylindricalPullback

end Microlocal
