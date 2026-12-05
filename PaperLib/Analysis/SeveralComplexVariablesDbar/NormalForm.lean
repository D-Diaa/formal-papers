module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.BivarTaylor
public import PaperLib.Analysis.SeveralComplexVariablesDbar.LeviExhaustion
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Calculus.JointImplicitFunction
import TauCeti.Analysis.Complex.QuadraticLeviForm

/-!
# Real-Analytic Graph Normal Form, Holomorphic Shear Elimination, and Model Containment Reduction

This module establishes the coordinate-normalization and master reduction pipeline for
`Complex.diederichFornaess_modelContainment`:

1. **Unitary normal axis (`Complex.exists_unitary_normal_axis`)** and **real-analytic graph normal
   form (`Complex.exists_graphNormalForm`)**: every boundary point `p ∈ frontier Ω` of a
   pseudoconvex domain with real-analytic boundary and D'Angelo `1`-type `≤ 2 * L` admits a
   unitary coordinate change `w = U (z - p)` in which `Ω` is cut out near `0` by
   `r w = (w.ofLp 0).re + φ ((w.ofLp 0).im, euclideanTail w)` with `φ` real-analytic,
   `φ (0, 0) = 0`, `fderiv ℝ φ (0, 0) = 0`, nonnegative boundary Levi form, and D'Angelo `1`-type
   bound `2 * L`.
2. **Inductive holomorphic shear pluriharmonic elimination (`Complex.exists_holoShear_elim`)**:
   global polynomial shears `Θ(w₀, z') = (w₀ + H(z'), z')` eliminate all pluriharmonic terms from
   `φ(0, z')` through any prescribed degree `N`, keeping the defining function in exact `Re ξ₀`
   graph form.
3. **Lowest nonzero homogeneous term and PSH blowup**: finite D'Angelo `1`-type forces a lowest
   nonzero homogeneous term `H_low` of degree `2 ≤ d_min ≤ 2 * L`, which is plurisubharmonic on
   `univ` by boundary blowup and therefore has even degree `d_min = 2 * k` (`1 ≤ k ≤ L`) by
   `Complex.hermitianPart_eq_zero_of_odd_psh`.
4. **Master reduction theorem**: any real-analytic outward Levi-pseudoconvex bumping `φ₁` of `φ`
   satisfying `φ - φ₁ ≥ c₀ * (y² + ‖z'‖²)^N` and `φ - φ₁ = O(‖(y, z')‖^(2*L+1))` implies local
   pseudoconvex bumpability, `HasDFModelContainmentAt` (`m ≤ 1`), and
   `HasDFBivarPolyContainmentAt` (`m = 1`).
-/

open Set Filter Topology Metric Real Complex
open scoped ComplexInnerProductSpace ComplexConjugate

namespace Complex

@[expose] public section

/-! ### Unitary Normal Axis and Real-Analytic Graph Normal Form -/

section GraphNormalFormSec

/-- Bundled real-analytic graph normal form for `Ω ⊆ ℂ^{m+2}` at `p ∈ frontier Ω` of D'Angelo
`1`-type at most `2 * L`. -/
structure GraphNormalForm (m L : ℕ) (Ω : Set (EuclideanSpace ℂ (Fin (m + 2))))
    (p : EuclideanSpace ℂ (Fin (m + 2))) where
  /-- Unitary rotation aligning the outward normal at `p` with the `Re w₀` axis. -/
  U : EuclideanSpace ℂ (Fin (m + 2)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (m + 2))
  /-- Positive radius on which the graph normal form holds. -/
  ρ : ℝ
  /-- Positivity of `ρ`. -/
  hρ : 0 < ρ
  /-- Real-analytic graph function `φ(Im w₀, z')`. -/
  φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ
  /-- `φ` is real-analytic on `ball 0 ρ`. -/
  hφ_an : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ)
  /-- `φ` vanishes at `(0, 0)`. -/
  hφ_zero : φ (0, 0) = 0
  /-- The real differential of `φ` vanishes at `(0, 0)`. -/
  hφ_fderiv : fderiv ℝ φ (0, 0) = 0
  /-- `Ω` is cut out by `r w < 0` on `ball 0 ρ`. -/
  hcut : ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ,
    U.symm w + p ∈ Ω ↔ (w.ofLp 0).re + φ ((w.ofLp 0).im, euclideanTail w) < 0
  /-- `frontier Ω` is cut out by `r w = 0` on `ball 0 ρ`. -/
  hfront : ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ,
    U.symm w + p ∈ frontier Ω ↔ (w.ofLp 0).re + φ ((w.ofLp 0).im, euclideanTail w) = 0
  /-- Boundary Levi pseudoconvexity of `r` on `{r = 0} ∩ ball 0 ρ`. -/
  hlevi : ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ,
    (w.ofLp 0).re + φ ((w.ofLp 0).im, euclideanTail w) = 0 →
    ∀ v : EuclideanSpace ℂ (Fin (m + 2)),
      StrongDual.extendRCLike (𝕜 := ℂ)
        (fderiv ℝ (fun z ↦ (z.ofLp 0).re + φ ((z.ofLp 0).im, euclideanTail z)) w) v = 0 →
      0 ≤ (TauCeti.leviForm (fun z ↦ (z.ofLp 0).re + φ ((z.ofLp 0).im, euclideanTail z))
        w v v).re
  /-- D'Angelo `1`-type upper bound `2 * L` in normal coordinates. -/
  htype : ∀ γ : ℂ → EuclideanSpace ℂ (Fin (m + 2)),
    AnalyticAt ℂ γ 0 → γ 0 = 0 → analyticOrderAt γ 0 ≠ ⊤ →
    ∀ d : ℕ, Asymptotics.IsBigO (𝓝 (0 : ℂ))
      (fun ζ ↦ ((γ ζ).ofLp 0).re + φ (((γ ζ).ofLp 0).im, euclideanTail (γ ζ)))
      (fun ζ : ℂ ↦ ‖ζ‖ ^ d) →
      (d : ℝ) ≤ (2 * (L : ℝ)) * (analyticOrderNatAt γ 0 : ℝ)

/-- The canonical graph defining function `r w = (w_0).re + φ ((w_0).im, euclideanTail w)`. -/
def graphDefFn {m : ℕ} (φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ)
    (w : EuclideanSpace ℂ (Fin (m + 2))) : ℝ :=
  (w.ofLp 0).re + φ ((w.ofLp 0).im, euclideanTail w)

/-- Explicit unfolding of `Complex.graphDefFn`. -/
@[simp] theorem graphDefFn_apply {m : ℕ} (φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ)
    (w : EuclideanSpace ℂ (Fin (m + 2))) :
    graphDefFn φ w = (w.ofLp 0).re + φ ((w.ofLp 0).im, euclideanTail w) := rfl

/-- Exact translation equivariance of `graphDefFn φ` along real multiples of `e₀`. -/
theorem graphDefFn_add_real_single_zero {m : ℕ} (φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ)
    (w : EuclideanSpace ℂ (Fin (m + 2))) (t : ℝ) :
    graphDefFn φ (w + (t : ℂ) • EuclideanSpace.single 0 1) = graphDefFn φ w + t := by
  have h0 : ((w + (t : ℂ) • EuclideanSpace.single (0 : Fin (m + 2)) (1 : ℂ)).ofLp 0) =
      w.ofLp 0 + (t : ℂ) := by
    simp [PiLp.add_apply, PiLp.smul_apply]
  have htail : euclideanTail (w + (t : ℂ) • EuclideanSpace.single (0 : Fin (m + 2)) (1 : ℂ)) =
      euclideanTail w := by
    rw [euclideanTail_add, euclideanTail_smul, euclideanTail_single_zero, smul_zero, add_zero]
  simp only [graphDefFn_apply, h0, htail, Complex.add_re, Complex.ofReal_re, Complex.add_im,
    Complex.ofReal_im, add_zero]
  ring

/-- The projection `w ↦ ((w_0).im, euclideanTail w)` maps `ball 0 ρ` into `ball 0 ρ`. -/
theorem imTail_mem_ball {m : ℕ} {ρ : ℝ} {w : EuclideanSpace ℂ (Fin (m + 2))}
    (hw : w ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ) :
    ((w.ofLp 0).im, euclideanTail w) ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ := by
  rw [mem_ball_zero_iff] at hw ⊢
  rw [Prod.norm_def]
  have hsq := norm_sq_eq_norm_zero_sq_add_norm_euclideanTail_sq w
  have h0 : ‖w.ofLp 0‖ ≤ ‖w‖ := by
    nlinarith [sq_nonneg ‖euclideanTail w‖, norm_nonneg (w.ofLp 0), norm_nonneg w]
  have h1 : ‖euclideanTail w‖ ≤ ‖w‖ := by
    nlinarith [sq_nonneg ‖w.ofLp 0‖, norm_nonneg (euclideanTail w), norm_nonneg w]
  have him : ‖(w.ofLp 0).im‖ ≤ ‖w.ofLp 0‖ := by
    rw [Real.norm_eq_abs]
    exact Complex.abs_im_le_norm (w.ofLp 0)
  exact max_lt (him.trans_lt (h0.trans_lt hw)) (h1.trans_lt hw)

/-- Continuous real-linear projection `w ↦ ((w_0).im, euclideanTail w)`. -/
noncomputable def imTailCLM (m : ℕ) :
    EuclideanSpace ℂ (Fin (m + 2)) →L[ℝ] ℝ × EuclideanSpace ℂ (Fin (m + 1)) :=
  (Complex.imCLM.comp ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin (m + 2))).restrictScalars ℝ)).prod
    (((ContinuousLinearMap.snd ℂ ℂ (EuclideanSpace ℂ (Fin (m + 1)))).comp
      (normalSplitCLE (m + 1)).toContinuousLinearMap).restrictScalars ℝ)

/-- Evaluation of `Complex.imTailCLM`. -/
@[simp] theorem imTailCLM_apply (m : ℕ) (w : EuclideanSpace ℂ (Fin (m + 2))) :
    imTailCLM m w = ((w.ofLp 0).im, euclideanTail w) := rfl

/-- If `φ` is real-analytic on `ball 0 ρ`, then `graphDefFn φ` is real-analytic on `ball 0 ρ`. -/
theorem analyticOnNhd_graphDefFn {m : ℕ} {ρ : ℝ}
    {φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ)) :
    AnalyticOnNhd ℝ (graphDefFn φ) (ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ) := by
  intro w hw
  have hre : AnalyticAt ℝ (fun z : EuclideanSpace ℂ (Fin (m + 2)) ↦ (z.ofLp 0).re) w :=
    (Complex.reCLM.comp
      ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin (m + 2))).restrictScalars ℝ)).analyticAt w
  have hcomp : AnalyticAt ℝ (fun z ↦ φ ((z.ofLp 0).im, euclideanTail z)) w :=
    AnalyticAt.comp (g := φ) (f := imTailCLM m) (hφ _ (imTail_mem_ball hw))
      ((imTailCLM m).analyticAt w)
  exact hre.add hcomp

/-- Real-analytic translation invariance of `fderiv ℝ (graphDefFn φ)` along `e₀`. -/
theorem fderiv_graphDefFn_add_real_single_zero {m : ℕ}
    {φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (w : EuclideanSpace ℂ (Fin (m + 2))) (t : ℝ) :
    fderiv ℝ (graphDefFn φ) (w + (t : ℂ) • EuclideanSpace.single 0 1) =
      fderiv ℝ (graphDefFn φ) w := by
  let a : EuclideanSpace ℂ (Fin (m + 2)) := (t : ℂ) • EuclideanSpace.single 0 1
  have hfun : (fun z ↦ graphDefFn φ (z + a)) = fun z ↦ graphDefFn φ z + t :=
    funext fun z ↦ graphDefFn_add_real_single_zero φ z t
  have h1 : fderiv ℝ (fun z ↦ graphDefFn φ (z + a)) w = fderiv ℝ (graphDefFn φ) (w + a) :=
    fderiv_comp_add_right a
  rw [hfun, fderiv_add_const] at h1
  exact h1.symm

/-- Real-analytic translation invariance of `TauCeti.leviForm (graphDefFn φ)` along `e₀`. -/
theorem leviForm_graphDefFn_add_real_single_zero {m : ℕ}
    {φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (w : EuclideanSpace ℂ (Fin (m + 2))) (t : ℝ) :
    TauCeti.leviForm (graphDefFn φ) (w + (t : ℂ) • EuclideanSpace.single 0 1) =
      TauCeti.leviForm (graphDefFn φ) w := by
  let a : EuclideanSpace ℂ (Fin (m + 2)) := (t : ℂ) • EuclideanSpace.single 0 1
  have hfun : (fun z ↦ fderiv ℝ (graphDefFn φ) (z + a)) = fderiv ℝ (graphDefFn φ) :=
    funext fun z ↦ fderiv_graphDefFn_add_real_single_zero z t
  have h2 : fderiv ℝ (fderiv ℝ (graphDefFn φ)) (w + a) =
      fderiv ℝ (fderiv ℝ (graphDefFn φ)) w := by
    have h : fderiv ℝ (fun z ↦ fderiv ℝ (graphDefFn φ) (z + a)) w =
        fderiv ℝ (fderiv ℝ (graphDefFn φ)) (w + a) := fderiv_comp_add_right a
    rw [hfun] at h
    exact h.symm
  rw [TauCeti.leviForm_def, TauCeti.leviForm_def, h2]

/-- Derivative of `graphDefFn φ` along the real normal axis `e₀` equals `1`. -/
theorem fderiv_graphDefFn_single_zero {m : ℕ} {ρ : ℝ}
    {φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ))
    {w : EuclideanSpace ℂ (Fin (m + 2))}
    (hw : w ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ) :
    fderiv ℝ (graphDefFn φ) w (EuclideanSpace.single 0 1) = 1 := by
  have hdiff : HasFDerivAt (graphDefFn φ) (fderiv ℝ (graphDefFn φ) w)
      (w + (0 : ℝ) • EuclideanSpace.single 0 1) := by
    simpa using (analyticOnNhd_graphDefFn hφ w hw).differentiableAt.hasFDerivAt
  have hpath : HasDerivAt (fun t : ℝ ↦ w + t • EuclideanSpace.single (0 : Fin (m + 2)) (1 : ℂ))
      (EuclideanSpace.single 0 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single (0 : Fin (m + 2)) (1 : ℂ))).const_add w
  have hcomp := hdiff.comp_hasDerivAt (0 : ℝ) hpath
  have heq : (graphDefFn φ ∘ fun t : ℝ ↦
      w + t • EuclideanSpace.single (0 : Fin (m + 2)) (1 : ℂ)) =
      fun t : ℝ ↦ graphDefFn φ w + t := funext fun t ↦ by
    simpa [Complex.real_smul] using graphDefFn_add_real_single_zero φ w t
  rw [heq] at hcomp
  have hid : HasDerivAt (fun t : ℝ ↦ graphDefFn φ w + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (graphDefFn φ w)
  exact hcomp.unique hid

/-- For any nonzero real linear functional `L` on `ℂ^{m+2}`, there exists a unitary equivalence
`U` and a constant `c > 0` such that `L (U.symm w) = c * (w.ofLp 0).re`. -/
theorem exists_unitary_normal_axis {m : ℕ}
    {L : EuclideanSpace ℂ (Fin (m + 2)) →L[ℝ] ℝ} (hL : L ≠ 0) :
    ∃ (U : EuclideanSpace ℂ (Fin (m + 2)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (m + 2))) (c : ℝ),
      0 < c ∧ ∀ w, L (U.symm w) = c * (w.ofLp 0).re := by
  let ν : EuclideanSpace ℂ (Fin (m + 2)) :=
    (InnerProductSpace.toDual ℂ (EuclideanSpace ℂ (Fin (m + 2)))).symm
      (StrongDual.extendRCLike (𝕜 := ℂ) L)
  have hν_inner : ∀ z, ⟪ν, z⟫ = StrongDual.extendRCLike (𝕜 := ℂ) L z := fun z ↦ by
    simp [ν, InnerProductSpace.toDual_symm_apply]
  have hν_ne : ν ≠ 0 := by
    intro h0
    apply hL
    ext z
    have hz : (StrongDual.extendRCLike (𝕜 := ℂ) L z).re = L z := by
      simp [StrongDual.extendRCLike_apply]
    rw [← hz, ← hν_inner z, h0, inner_zero_left, Complex.zero_re]
    rfl
  let c : ℝ := ‖ν‖
  have hc_pos : 0 < c := norm_pos_iff.mpr hν_ne
  let u₀ : EuclideanSpace ℂ (Fin (m + 2)) := ((c⁻¹ : ℝ) : ℂ) • ν
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc_pos)]
    exact inv_mul_cancel₀ (ne_of_gt hc_pos)
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ (Fin (m + 2))) =
      Fintype.card (Fin (m + 2)) := by
    simp
  have hortho : Orthonormal ℂ (({0} : Set (Fin (m + 2))).domRestrict (fun _ ↦ u₀)) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hij : i = j := by
      rw [Set.mem_singleton_iff] at hi hj
      exact hi.trans hj.symm
    have hsub : (⟨i, hi⟩ : ({0} : Set (Fin (m + 2)))) = ⟨j, hj⟩ := Subtype.ext hij
    simp [hsub, inner_self_eq_norm_sq_to_K, hu₀_norm]
  obtain ⟨b, hb⟩ := hortho.exists_orthonormalBasis_extension_of_card_eq hcard
  have hb0 : b 0 = u₀ := hb 0 (Set.mem_singleton 0)
  refine ⟨b.repr, c, hc_pos, fun w ↦ ?_⟩
  have hν_eq : ν = (c : ℂ) • b 0 := by
    rw [hb0, smul_smul]
    have h1 : (c : ℂ) * ((c⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hc_pos), Complex.ofReal_one]
    rw [h1, one_smul]
  have hLw : L (b.repr.symm w) = (⟪ν, b.repr.symm w⟫).re := by
    rw [hν_inner, StrongDual.extendRCLike_apply]
    simp
  rw [hLw, hν_eq, inner_smul_left, Complex.conj_ofReal]
  have hinner : ⟪b 0, b.repr.symm w⟫ = w.ofLp 0 := by
    have h := b.repr_apply_apply (b.repr.symm w) 0
    rw [b.repr.apply_symm_apply] at h
    exact h.symm
  rw [hinner, Complex.re_ofReal_mul]

/-- Composing a holomorphic curve with a `ℂ`-linear isometry preserves `analyticOrderAt`. -/
private lemma analyticOrderAt_comp_linearIsometryEquiv {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    {γ : ℂ → EuclideanSpace ℂ (Fin n)} (hγ : AnalyticAt ℂ γ 0) :
    analyticOrderAt (fun ζ ↦ U (γ ζ)) 0 = analyticOrderAt γ 0 := by
  have hUγ : AnalyticAt ℂ (fun ζ ↦ U (γ ζ)) 0 :=
    (U.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt (γ 0)).comp hγ
  by_cases htop : analyticOrderAt γ 0 = ⊤
  · rw [htop, analyticOrderAt_eq_top]
    rw [analyticOrderAt_eq_top] at htop
    filter_upwards [htop] with ζ hζ
    rw [hζ, map_zero]
  · obtain ⟨g, hg, hg0, heq⟩ := hγ.analyticOrderAt_ne_top.mp htop
    have h1 : analyticOrderAt (fun ζ ↦ U (γ ζ)) 0 = analyticOrderNatAt γ 0 := by
      rw [hUγ.analyticOrderAt_eq_natCast]
      refine ⟨fun ζ ↦ U (g ζ),
        (U.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt (g 0)).comp hg,
        fun h0 ↦ hg0 (U.injective (by simpa using h0)), ?_⟩
      filter_upwards [heq] with ζ hζ
      change U (γ ζ) = (ζ - 0) ^ analyticOrderNatAt γ 0 • U (g ζ)
      rw [hζ, map_smul]
    rw [h1, Nat.cast_analyticOrderNatAt htop]

/-- Existence of a real-analytic graph normal form at any boundary point of a pseudoconvex domain
with real-analytic boundary and finite D'Angelo `1`-type `2 * L`. -/
theorem exists_graphNormalForm {m L : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin (m + 2)))} {p : EuclideanSpace ℂ (Fin (m + 2))}
    (hpsc : IsPseudoconvex Ω) (han : HasRealAnalyticBoundary Ω)
    (hp : p ∈ frontier Ω) (htype : HasDAngeloOneTypeAtMost Ω p (2 * (L : ℝ))) :
    Nonempty (GraphNormalForm m L Ω p) := by
  obtain ⟨U₀, r₀, hr₀_an, hr₀_def⟩ := han.exists_isDefiningFunctionAt hp
  obtain ⟨U, c, hc_pos, hU_deriv⟩ := exists_unitary_normal_axis hr₀_def.fderiv_ne_zero
  -- Rotated defining function `r_rot w = r₀ (U.symm w + p)`.
  let r_rot : EuclideanSpace ℂ (Fin (m + 2)) → ℝ := fun w ↦ r₀ (U.symm w + p)
  have hrot_map : Continuous (fun w : EuclideanSpace ℂ (Fin (m + 2)) ↦ U.symm w + p) :=
    U.symm.continuous.add continuous_const
  have hrot_an0 : AnalyticAt ℝ r_rot 0 := by
    have haff : AnalyticAt ℝ (fun w : EuclideanSpace ℂ (Fin (m + 2)) ↦ U.symm w + p) 0 :=
      ((U.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).analyticAt 0).add
        analyticAt_const
    exact (hr₀_an p hr₀_def.mem_nhd).comp_of_eq haff (by simp)
  have hrot_zero : r_rot 0 = 0 := by
    simpa [r_rot] using hr₀_def.apply_eq_zero
  have hrot_fderiv : ∀ w, fderiv ℝ r_rot 0 w = c * (w.ofLp 0).re := fun w ↦ by
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℂ (Fin (m + 2)) ↦ U.symm z + p)
        (U.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ) 0 := by
      simpa using
        ((U.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt
          (x := (0 : EuclideanSpace ℂ (Fin (m + 2))))).add_const p
    have h2 : HasFDerivAt r₀ (fderiv ℝ r₀ p) (U.symm 0 + p) := by
      simpa using (hr₀_an p hr₀_def.mem_nhd).differentiableAt.hasFDerivAt
    have h3 := h2.comp (0 : EuclideanSpace ℂ (Fin (m + 2))) h1
    change fderiv ℝ (r₀ ∘ fun z ↦ U.symm z + p) 0 w = c * (w.ofLp 0).re
    rw [h3.fderiv]
    simpa using hU_deriv w
  -- Apply `TauCeti`'s joint implicit function theorem to `F((y, z'), x) = r_rot (⟨x, y⟩, z')`.
  let E₁ := ℝ × EuclideanSpace ℂ (Fin (m + 1))
  let toComplex : ℝ × ℝ →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (I : ℂ)).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have htoComplex : ∀ a b : ℝ, toComplex (a, b) = (a : ℂ) + (b : ℂ) * I := fun a b ↦ by
    simp [toComplex, Complex.real_smul]
  let toSpace : E₁ × ℝ →L[ℝ] EuclideanSpace ℂ (Fin (m + 2)) :=
    ((normalSplitCLE (m + 1)).symm.toContinuousLinearMap.restrictScalars ℝ).comp
      ((toComplex.comp ((ContinuousLinearMap.snd ℝ E₁ ℝ).prod
        ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℂ (Fin (m + 1)))).comp
          (ContinuousLinearMap.fst ℝ E₁ ℝ)))).prod
        ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℂ (Fin (m + 1)))).comp
          (ContinuousLinearMap.fst ℝ E₁ ℝ)))
  have htoSpace_apply : ∀ (q : E₁) (x : ℝ),
      (toSpace (q, x)).ofLp 0 = (x : ℂ) + (q.1 : ℂ) * I ∧
      euclideanTail (toSpace (q, x)) = q.2 := fun q x ↦ by
    constructor
    · change (toComplex (x, q.1)) = (x : ℂ) + (q.1 : ℂ) * I
      exact htoComplex x q.1
    · change euclideanTail ((normalSplitCLE (m + 1)).symm (toComplex (x, q.1), q.2)) = q.2
      exact euclideanTail_normalSplitCLE_symm (m + 1) _
  have htoSpace_inv : ∀ w : EuclideanSpace ℂ (Fin (m + 2)),
      toSpace (((w.ofLp 0).im, euclideanTail w), (w.ofLp 0).re) = w := fun w ↦ by
    apply (normalSplitCLE (m + 1)).injective
    apply Prod.ext
    · simp only [normalSplitCLE_apply, (htoSpace_apply _ _).1]
      exact Complex.re_add_im (w.ofLp 0)
    · simp only [normalSplitCLE_apply, (htoSpace_apply _ _).2]
  have htoSpace0 : toSpace ((0 : E₁), (0 : ℝ)) = 0 := map_zero toSpace
  let F : E₁ × ℝ → ℝ := fun p' ↦ r_rot (toSpace p')
  have hF_an : AnalyticAt ℝ F ((0 : E₁), (0 : ℝ)) :=
    hrot_an0.comp_of_eq (toSpace.analyticAt ((0 : E₁), (0 : ℝ))) htoSpace0
  have hF_fderiv_val : HasFDerivAt F ((fderiv ℝ r_rot 0).comp toSpace) ((0 : E₁), (0 : ℝ)) := by
    have h1 : HasFDerivAt r_rot (fderiv ℝ r_rot 0) (toSpace ((0 : E₁), (0 : ℝ))) := by
      rw [htoSpace0]
      exact hrot_an0.differentiableAt.hasFDerivAt
    exact h1.comp ((0 : E₁), (0 : ℝ)) toSpace.hasFDerivAt
  have hF_strict : HasStrictFDerivAt F ((fderiv ℝ r_rot 0).comp toSpace) ((0 : E₁), (0 : ℝ)) :=
    hF_an.contDiffAt.hasStrictFDerivAt hF_fderiv_val one_ne_zero
  have hF_inr : ((fderiv ℝ r_rot 0).comp toSpace) ∘L ContinuousLinearMap.inr ℝ E₁ ℝ =
      c • ContinuousLinearMap.id ℝ ℝ := by
    ext
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [hrot_fderiv, (htoSpace_apply (0 : E₁) 1).1]
    simp
  have hF_inv :
      (((fderiv ℝ r_rot 0).comp toSpace) ∘L ContinuousLinearMap.inr ℝ E₁ ℝ).IsInvertible := by
    rw [hF_inr]
    refine ContinuousLinearMap.IsInvertible.of_inverse
      (g := c⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_
    · ext; simp [inv_mul_cancel₀ (ne_of_gt hc_pos)]
    · ext; simp [mul_inv_cancel₀ (ne_of_gt hc_pos)]
  let ψ : E₁ × ℝ → ℝ := hF_strict.jointImplicitFunctionOfProdDomain hF_inv
  have hF0 : F ((0 : E₁), (0 : ℝ)) = 0 := by simp [F, htoSpace0, hrot_zero]
  have hψ_an : AnalyticAt ℝ ψ ((0 : E₁), (0 : ℝ)) := by
    simpa [hF0] using hF_strict.analyticAt_jointImplicitFunctionOfProdDomain hF_inv hF_an
  have hψ_strict : HasStrictFDerivAt ψ
      ((((fderiv ℝ r_rot 0).comp toSpace) ∘L ContinuousLinearMap.inr ℝ E₁ ℝ).inverse ∘L
        (ContinuousLinearMap.snd ℝ E₁ ℝ -
          ((fderiv ℝ r_rot 0).comp toSpace) ∘L ContinuousLinearMap.inl ℝ E₁ ℝ ∘L
            ContinuousLinearMap.fst ℝ E₁ ℝ)) ((0 : E₁), (0 : ℝ)) := by
    simpa [hF0] using hF_strict.hasStrictFDerivAt_jointImplicitFunctionOfProdDomain hF_inv
  let φ : E₁ → ℝ := fun q ↦ -ψ (q, 0)
  have hφ_zero : φ (0 : E₁) = 0 := by
    have hself := hF_strict.jointImplicitFunctionOfProdDomain_apply_self hF_inv
    simp only [hF0] at hself
    change -ψ ((0 : E₁), (0 : ℝ)) = 0
    rw [show ψ ((0 : E₁), (0 : ℝ)) = 0 from hself]
    simp
  have hφ_an0 : AnalyticAt ℝ φ (0 : E₁) :=
    (AnalyticAt.comp_of_eq (g := ψ) (f := fun q : E₁ ↦ (q, (0 : ℝ))) hψ_an
      ((analyticAt_id (𝕜 := ℝ) (z := (0 : E₁))).prod analyticAt_const) rfl).neg
  have hφ_fderiv : fderiv ℝ φ (0 : E₁) = 0 := by
    have hcomp := (hψ_strict.hasFDerivAt.comp (0 : E₁)
      ((hasFDerivAt_id (𝕜 := ℝ) (0 : E₁)).prodMk (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (0 : E₁)))).neg
    change fderiv ℝ (-ψ ∘ fun x : E₁ ↦ (id x, (0 : ℝ))) (0 : E₁) = 0
    rw [hcomp.fderiv]
    refine ContinuousLinearMap.ext fun q ↦ ?_
    have hzero : fderiv ℝ r_rot 0 (toSpace (q, 0)) = 0 := by
      rw [hrot_fderiv, (htoSpace_apply q 0).1]
      simp
    simp [hzero]
  -- Choose radii so that `φ` is analytic on `ball 0 ρ`, `U.symm w + p ∈ U₀`,
  -- `F(q, -φ q) = 0`, and `∂F/∂x > c / 2 > 0` on a box containing `(q, x)` and `(q, -φ q)`.
  obtain ⟨ρ_an, hρ_an_pos, hφ_an_ball⟩ :=
    Metric.isOpen_iff.mp (isOpen_analyticAt ℝ φ) (0 : E₁) hφ_an0
  obtain ⟨ρ_U₀, hρ_U₀_pos, hU₀_sub⟩ := Metric.isOpen_iff.mp
    (hr₀_def.isOpen.preimage hrot_map) 0 (by simpa using hr₀_def.mem_nhd)
  have hF_an_nhd : ∀ᶠ p' in 𝓝 (0 : E₁ × ℝ), AnalyticAt ℝ F p' :=
    (isOpen_analyticAt ℝ F).mem_nhds hF_an
  have hF_d_cont : ContinuousAt (fun p' : E₁ × ℝ ↦ fderiv ℝ F p' ((0 : E₁), (1 : ℝ)))
      (0 : E₁ × ℝ) := by
    have hcd : ContDiffAt ℝ 1 F (0 : E₁ × ℝ) := hF_an.contDiffAt
    exact (hcd.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have hF_d0 : fderiv ℝ F (0 : E₁ × ℝ) ((0 : E₁), (1 : ℝ)) = c := by
    change fderiv ℝ F ((0 : E₁), (0 : ℝ)) ((0 : E₁), (1 : ℝ)) = c
    rw [hF_fderiv_val.fderiv]
    simp only [ContinuousLinearMap.comp_apply, hrot_fderiv, (htoSpace_apply (0 : E₁) 1).1]
    simp
  have hF_d_pos : ∀ᶠ p' in 𝓝 (0 : E₁ × ℝ), 0 < fderiv ℝ F p' ((0 : E₁), (1 : ℝ)) :=
    hF_d_cont.eventually (Ioi_mem_nhds (by dsimp only; rw [hF_d0]; exact hc_pos))
  have hF_imp_zero : ∀ᶠ q in 𝓝 (0 : E₁), F (q, -φ q) = 0 := by
    have h1 := hF_strict.eventually_apply_jointImplicitFunctionOfProdDomain hF_inv
    rw [hF0] at h1
    have hcont : ContinuousAt (fun q : E₁ ↦ (q, (0 : ℝ))) (0 : E₁) :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcont.tendsto.eventually h1] with q hq
    simpa [φ, ψ] using hq
  obtain ⟨ρ_F, hρ_F_pos, hF_ball⟩ := Metric.eventually_nhds_iff_ball.mp (hF_an_nhd.and hF_d_pos)
  obtain ⟨ρ_imp, hρ_imp_pos, himp_ball⟩ := Metric.eventually_nhds_iff_ball.mp hF_imp_zero
  have hφ_cont0 : ContinuousAt φ (0 : E₁) := hφ_an0.continuousAt
  obtain ⟨ρ_φb, hρ_φb_pos, hφ_small⟩ := Metric.eventually_nhds_iff_ball.mp
    (hφ_cont0.tendsto.eventually
      (by rw [hφ_zero]; exact Metric.ball_mem_nhds (0 : ℝ) hρ_F_pos))
  -- Also compare `r_rot` with the D'Angelo type defining function `r_t`.
  obtain ⟨U_t, r_t, hr_t_def, hr_t_type⟩ := htype
  obtain ⟨ρ_t, hρ_t_pos, ht_ball⟩ := Metric.isOpen_iff.mp
    (hr_t_def.isOpen.preimage hrot_map) 0 (by simpa using hr_t_def.mem_nhd)
  let ρ : ℝ := min (min (min ρ_an ρ_U₀) (min ρ_F ρ_imp)) (min ρ_φb (ρ_t / 2))
  have hρ_pos : 0 < ρ := by positivity
  have hφ_an_ρ : AnalyticOnNhd ℝ φ (ball (0 : E₁) ρ) := fun q hq ↦
    hφ_an_ball (Metric.ball_subset_ball
      ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))) hq)
  -- Key monotonicity lemma on `ball 0 ρ`: `F(q, x) < 0 ↔ x + φ q < 0` and `= 0 ↔ x + φ q = 0`.
  have hmono : ∀ q ∈ ball (0 : E₁) ρ, StrictMonoOn (fun x : ℝ ↦ F (q, x)) (Ioo (-ρ_F) ρ_F) := by
    intro q hq
    refine strictMonoOn_of_deriv_pos (convex_Ioo (-ρ_F) ρ_F) ?_ ?_
    · intro x hx
      have hmem : (q, x) ∈ ball (0 : E₁ × ℝ) ρ_F := by
        rw [mem_ball_zero_iff, Prod.norm_def]
        refine max_lt ?_ ?_
        · exact (mem_ball_zero_iff.mp hq).trans_le
            ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        · rw [Real.norm_eq_abs, abs_lt]
          exact hx
      exact ((hF_ball _ hmem).1.continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      have hmem : (q, x) ∈ ball (0 : E₁ × ℝ) ρ_F := by
        rw [mem_ball_zero_iff, Prod.norm_def]
        refine max_lt ?_ ?_
        · exact (mem_ball_zero_iff.mp hq).trans_le
            ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        · rw [Real.norm_eq_abs, abs_lt]
          exact hx
      have hfd : HasFDerivAt F (fderiv ℝ F (q, x)) (q, x) :=
        (hF_ball _ hmem).1.differentiableAt.hasFDerivAt
      have hline : HasDerivAt (fun t : ℝ ↦ F (q, t)) (fderiv ℝ F (q, x) ((0 : E₁), 1)) x := by
        have hp : HasDerivAt (fun t : ℝ ↦ (q, t)) ((0 : E₁), (1 : ℝ)) x :=
          (hasDerivAt_const x q).prodMk (hasDerivAt_id x)
        exact hfd.comp_hasDerivAt x hp
      rw [hline.deriv]
      exact (hF_ball _ hmem).2
  have hcut : ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ,
      U.symm w + p ∈ Ω ↔ graphDefFn φ w < 0 := by
    intro w hw
    have hwU₀ : U.symm w + p ∈ U₀ := hU₀_sub (Metric.ball_subset_ball
      ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))) hw)
    rw [hr₀_def.mem_inter_iff hwU₀]
    change r_rot w < 0 ↔ (w.ofLp 0).re + φ ((w.ofLp 0).im, euclideanTail w) < 0
    let q : E₁ := ((w.ofLp 0).im, euclideanTail w)
    have hq_mem : q ∈ ball (0 : E₁) ρ := imTail_mem_ball hw
    have hq_imp : F (q, -φ q) = 0 := himp_ball q (Metric.ball_subset_ball
      ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) hq_mem)
    have hnegφ : -φ q ∈ Ioo (-ρ_F) ρ_F := by
      have h1 := hφ_small q (Metric.ball_subset_ball
        ((min_le_right _ _).trans (min_le_left _ _)) hq_mem)
      rw [Real.dist_eq, sub_zero, abs_lt] at h1
      exact ⟨by linarith, by linarith⟩
    have hx_mem : (w.ofLp 0).re ∈ Ioo (-ρ_F) ρ_F := by
      have h0 : |(w.ofLp 0).re| < ρ := by
        have hsq := norm_sq_eq_norm_zero_sq_add_norm_euclideanTail_sq w
        have hle : ‖w.ofLp 0‖ ≤ ‖w‖ := by
          nlinarith [sq_nonneg ‖euclideanTail w‖, norm_nonneg (w.ofLp 0), norm_nonneg w]
        exact (Complex.abs_re_le_norm (w.ofLp 0)).trans_lt (hle.trans_lt (mem_ball_zero_iff.mp hw))
      have hρF : ρ ≤ ρ_F := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      exact abs_lt.mp (h0.trans_le hρF)
    have hFq : r_rot w = F (q, (w.ofLp 0).re) := by
      change r_rot w = r_rot (toSpace (q, (w.ofLp 0).re))
      rw [htoSpace_inv w]
    rw [hFq, ← hq_imp, (hmono q hq_mem).lt_iff_lt hx_mem hnegφ]
    constructor <;> intro h <;> linarith
  have hfront : ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ,
      U.symm w + p ∈ frontier Ω ↔ graphDefFn φ w = 0 := by
    intro w hw
    have hwU₀ : U.symm w + p ∈ U₀ := hU₀_sub (Metric.ball_subset_ball
      ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))) hw)
    rw [hr₀_def.mem_frontier_iff hwU₀]
    change r_rot w = 0 ↔ (w.ofLp 0).re + φ ((w.ofLp 0).im, euclideanTail w) = 0
    let q : E₁ := ((w.ofLp 0).im, euclideanTail w)
    have hq_mem : q ∈ ball (0 : E₁) ρ := imTail_mem_ball hw
    have hq_imp : F (q, -φ q) = 0 := himp_ball q (Metric.ball_subset_ball
      ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) hq_mem)
    have hnegφ : -φ q ∈ Ioo (-ρ_F) ρ_F := by
      have h1 := hφ_small q (Metric.ball_subset_ball
        ((min_le_right _ _).trans (min_le_left _ _)) hq_mem)
      rw [Real.dist_eq, sub_zero, abs_lt] at h1
      exact ⟨by linarith, by linarith⟩
    have hx_mem : (w.ofLp 0).re ∈ Ioo (-ρ_F) ρ_F := by
      have h0 : |(w.ofLp 0).re| < ρ := by
        have hsq := norm_sq_eq_norm_zero_sq_add_norm_euclideanTail_sq w
        have hle : ‖w.ofLp 0‖ ≤ ‖w‖ := by
          nlinarith [sq_nonneg ‖euclideanTail w‖, norm_nonneg (w.ofLp 0), norm_nonneg w]
        exact (Complex.abs_re_le_norm (w.ofLp 0)).trans_lt (hle.trans_lt (mem_ball_zero_iff.mp hw))
      have hρF : ρ ≤ ρ_F := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      exact abs_lt.mp (h0.trans_le hρF)
    have hFq : r_rot w = F (q, (w.ofLp 0).re) := by
      change r_rot w = r_rot (toSpace (q, (w.ofLp 0).re))
      rw [htoSpace_inv w]
    rw [hFq, ← hq_imp]
    constructor
    · intro heq
      have h1 := (hmono q hq_mem).injOn hx_mem hnegφ heq
      linarith
    · intro heq
      have h1 : (w.ofLp 0).re = -φ q := by linarith
      rw [h1]
  -- Pull back `graphDefFn φ` to `Ω` for Levi pseudoconvexity.
  let A : EuclideanSpace ℂ (Fin (m + 2)) → EuclideanSpace ℂ (Fin (m + 2)) := fun z ↦ U (z - p)
  have hA_eq : A = fun z ↦ U z - U p := funext fun z ↦ map_sub U z p
  let r_pull : EuclideanSpace ℂ (Fin (m + 2)) → ℝ := graphDefFn φ ∘ A
  let U_pull : Set (EuclideanSpace ℂ (Fin (m + 2))) := A ⁻¹' ball 0 ρ
  have hA_cont : Continuous A := U.continuous.comp (continuous_id.sub continuous_const)
  have hU_pull_open : IsOpen U_pull := isOpen_ball.preimage hA_cont
  have hA_cd : ContDiff ℂ 2 A :=
    (U.toContinuousLinearEquiv.toContinuousLinearMap.contDiff).comp
      (contDiff_id.sub contDiff_const)
  have hA_fd_c : ∀ z, HasFDerivAt A U.toContinuousLinearEquiv.toContinuousLinearMap z := fun z ↦ by
    rw [hA_eq]
    exact U.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.sub_const (U p)
  have hr_cd : ContDiffOn ℝ 2 (graphDefFn φ) (ball 0 ρ) :=
    (analyticOnNhd_graphDefFn hφ_an_ρ).contDiffOn isOpen_ball.uniqueDiffOn
  have hr_pull_def : IsDefiningFunctionAt Ω p U_pull r_pull := by
    refine ⟨hU_pull_open, hp, by simp [U_pull, A, hρ_pos],
      hr_cd.comp (hA_cd.restrict_scalars ℝ).contDiffOn (fun _ hz ↦ hz), ?_, ?_, ?_⟩
    · ext z; simp only [mem_inter_iff, mem_ofPred_eq, U_pull, mem_preimage, r_pull,
        Function.comp_apply]
      refine ⟨fun ⟨hzΩ, hzB⟩ ↦ ⟨hzB, (hcut (A z) hzB).mp (by simpa [A] using hzΩ)⟩,
        fun ⟨hzB, hrlt⟩ ↦ ⟨by simpa [A] using (hcut (A z) hzB).mpr hrlt, hzB⟩⟩
    · ext z; simp only [mem_inter_iff, mem_ofPred_eq, U_pull, mem_preimage, r_pull,
        Function.comp_apply]
      refine ⟨fun ⟨hzF, hzB⟩ ↦ ⟨hzB, (hfront (A z) hzB).mp (by simpa [A] using hzF)⟩,
        fun ⟨hzB, hreq⟩ ↦ ⟨by simpa [A] using (hfront (A z) hzB).mpr hreq, hzB⟩⟩
    · intro hfd0
      have hfd_p : fderiv ℝ r_pull p (U.symm (EuclideanSpace.single 0 1)) = 1 := by
        have h1 := (hA_fd_c p).restrictScalars ℝ
        have h2 : HasFDerivAt (graphDefFn φ) (fderiv ℝ (graphDefFn φ) 0) (A p) := by
          simpa [A] using
            (analyticOnNhd_graphDefFn hφ_an_ρ 0 (mem_ball_self hρ_pos)).differentiableAt.hasFDerivAt
        change fderiv ℝ (graphDefFn φ ∘ A) p (U.symm (EuclideanSpace.single 0 1)) = 1
        rw [(h2.comp p h1).fderiv]
        simpa using fderiv_graphDefFn_single_zero hφ_an_ρ (mem_ball_self hρ_pos)
      rw [hfd0] at hfd_p
      norm_num at hfd_p
  have hlevi : ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ, graphDefFn φ w = 0 →
      ∀ v : EuclideanSpace ℂ (Fin (m + 2)),
        StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (graphDefFn φ) w) v = 0 →
        0 ≤ (TauCeti.leviForm (graphDefFn φ) w v v).re := by
    intro w hw hrw v hv
    let z := U.symm w + p
    have hAz : A z = w := by simp [A, z]
    have hzF : z ∈ frontier Ω := (hfront w hw).mpr hrw
    have hzU : z ∈ U_pull := by simp [U_pull, hAz, hw]
    have hA_fd_r : HasFDerivAt A
        (U.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ) z :=
      (hA_fd_c z).restrictScalars ℝ
    have hr_fd : HasFDerivAt (graphDefFn φ) (fderiv ℝ (graphDefFn φ) w) (A z) := by
      rw [hAz]
      exact (analyticOnNhd_graphDefFn hφ_an_ρ w hw).differentiableAt.hasFDerivAt
    have hpull_fd : fderiv ℝ r_pull z =
        (fderiv ℝ (graphDefFn φ) w).comp
          (U.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ) :=
      (hr_fd.comp z hA_fd_r).fderiv
    have hpull_ne : fderiv ℝ r_pull z ≠ 0 := by
      intro h0
      have h1 : fderiv ℝ r_pull z (U.symm (EuclideanSpace.single 0 1)) = 1 := by
        rw [hpull_fd]
        simpa using fderiv_graphDefFn_single_zero hφ_an_ρ hw
      rw [h0] at h1
      norm_num at h1
    have hv_tan : StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ r_pull z) (U.symm v) = 0 := by
      rw [StrongDual.extendRCLike_apply, hpull_fd]
      have hU1 : (U.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ) (U.symm v) =
          v := U.apply_symm_apply v
      simp only [ContinuousLinearMap.comp_apply, hU1]
      simpa [StrongDual.extendRCLike_apply] using hv
    have hpos := re_leviForm_nonneg_of_isPseudoconvex hpsc hr_pull_def hzF hzU hpull_ne hv_tan
    have hlevi_eq : TauCeti.leviForm r_pull z (U.symm v) (U.symm v) =
        TauCeti.leviForm (graphDefFn φ) w v v := by
      have hc1 : ContDiffAt ℝ 2 (graphDefFn φ) (A z) := by
        rw [hAz]
        exact hr_cd.contDiffAt (isOpen_ball.mem_nhds hw)
      have hcomp := TauCeti.leviForm_comp_apply hc1 hA_cd.contDiffAt (U.symm v) (U.symm v)
      rw [hAz, (hA_fd_c z).fderiv] at hcomp
      exact hcomp.trans (by simp)
    rwa [hlevi_eq] at hpos
  -- Transfer D'Angelo `1`-type bound from `(U_t, r_t)` to `graphDefFn φ`.
  have htype_norm : ∀ γ : ℂ → EuclideanSpace ℂ (Fin (m + 2)),
      AnalyticAt ℂ γ 0 → γ 0 = 0 → analyticOrderAt γ 0 ≠ ⊤ →
      ∀ d : ℕ, Asymptotics.IsBigO (𝓝 (0 : ℂ)) (fun ζ ↦ graphDefFn φ (γ ζ))
        (fun ζ : ℂ ↦ ‖ζ‖ ^ d) →
        (d : ℝ) ≤ (2 * (L : ℝ)) * (analyticOrderNatAt γ 0 : ℝ) := by
    intro γ hγ_an hγ0 hγ_nt d hO
    -- Compare `r_t (U.symm w + p)` with `graphDefFn φ w` near `0` via MVT.
    let r_t_rot : EuclideanSpace ℂ (Fin (m + 2)) → ℝ := fun w ↦ r_t (U.symm w + p)
    have hrt_cd : ContDiffOn ℝ 2 r_t_rot (ball 0 ρ_t) := by
      have haff : ContDiff ℝ 2 (fun w : EuclideanSpace ℂ (Fin (m + 2)) ↦ U.symm w + p) :=
        ((U.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).contDiff).add
          contDiff_const
      exact hr_t_def.contDiffOn.comp haff.contDiffOn fun _ hw ↦ ht_ball hw
    let ρ_c : ℝ := min (ρ / 2) (ρ_t / 4)
    have hρ_c_pos : 0 < ρ_c := by positivity
    have hsub_t : closedBall (0 : EuclideanSpace ℂ (Fin (m + 2))) (2 * ρ_c) ⊆ ball 0 ρ_t :=
      closedBall_subset_ball (by linarith [min_le_right (ρ / 2) (ρ_t / 4)])
    have hfd_cont : ContinuousOn (fun w ↦ ‖fderiv ℝ r_t_rot w‖)
        (closedBall (0 : EuclideanSpace ℂ (Fin (m + 2))) (2 * ρ_c)) :=
      ((hrt_cd.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).continuousOn.norm).mono hsub_t
    obtain ⟨wM, _, hwM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin (m + 2)))
      (2 * ρ_c)).exists_isMaxOn (nonempty_closedBall.mpr (by positivity)) hfd_cont
    let M_lip : ℝ := ‖fderiv ℝ r_t_rot wM‖
    have hcomp_O : Asymptotics.IsBigO (𝓝 (0 : EuclideanSpace ℂ (Fin (m + 2))))
        r_t_rot (graphDefFn φ) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨M_lip, ?_⟩
      have hr0 : graphDefFn φ 0 = 0 := by
        simp only [graphDefFn_apply, PiLp.zero_apply, zero_re, zero_im, euclideanTail_zero,
          zero_add]
        exact hφ_zero
      have hr_cont0 : ContinuousAt (graphDefFn φ) 0 :=
        (analyticOnNhd_graphDefFn hφ_an_ρ 0 (mem_ball_self hρ_pos)).continuousAt
      have hev1 : ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℂ (Fin (m + 2))), ‖w‖ < ρ_c :=
        Metric.eventually_nhds_iff_ball.mpr ⟨ρ_c, hρ_c_pos, fun _ hw ↦ mem_ball_zero_iff.mp hw⟩
      have hev2 : ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℂ (Fin (m + 2))), |graphDefFn φ w| < ρ_c := by
        have h1 := hr_cont0.tendsto.eventually
          (by rw [hr0]; exact Metric.ball_mem_nhds (0 : ℝ) hρ_c_pos)
        filter_upwards [h1] with w hw
        simpa [mem_ball_zero_iff, Real.norm_eq_abs] using hw
      filter_upwards [hev1, hev2] with w hw1 hw2
      let w_star : EuclideanSpace ℂ (Fin (m + 2)) :=
        w + ((-graphDefFn φ w : ℝ) : ℂ) • EuclideanSpace.single 0 1
      have hw_cb : w ∈ closedBall (0 : EuclideanSpace ℂ (Fin (m + 2))) (2 * ρ_c) :=
        mem_closedBall_zero_iff.mpr (by linarith)
      have hw_star_norm : ‖w_star‖ < 2 * ρ_c := by
        calc ‖w_star‖
            ≤ ‖w‖ + ‖((-graphDefFn φ w : ℝ) : ℂ) •
                EuclideanSpace.single (0 : Fin (m + 2)) (1 : ℂ)‖ := norm_add_le _ _
          _ = ‖w‖ + |graphDefFn φ w| := by
              rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
                show ‖EuclideanSpace.single (0 : Fin (m + 2)) (1 : ℂ)‖ = 1 by simp, mul_one]
          _ < ρ_c + ρ_c := add_lt_add hw1 hw2
          _ = 2 * ρ_c := by ring
      have hw_star_cb : w_star ∈ closedBall (0 : EuclideanSpace ℂ (Fin (m + 2))) (2 * ρ_c) :=
        mem_closedBall_zero_iff.mpr hw_star_norm.le
      have hw_star_ρ : w_star ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ :=
        mem_ball_zero_iff.mpr (hw_star_norm.trans_le (by linarith [min_le_left (ρ / 2) (ρ_t / 4)]))
      have hr_w_star : graphDefFn φ w_star = 0 := by
        rw [graphDefFn_add_real_single_zero]; ring
      have hrt_w_star : r_t_rot w_star = 0 := by
        have hF : U.symm w_star + p ∈ frontier Ω := (hfront w_star hw_star_ρ).mpr hr_w_star
        exact (hr_t_def.mem_frontier_iff (ht_ball (hsub_t hw_star_cb))).mp hF
      have hlip := (convex_closedBall (0 : EuclideanSpace ℂ (Fin (m + 2)))
        (2 * ρ_c)).norm_image_sub_le_of_norm_fderiv_le
        (fun x hx ↦ ((hrt_cd.contDiffAt (isOpen_ball.mem_nhds (hsub_t hx))).differentiableAt
          (by norm_num)))
        (fun x hx ↦ hwM hx) hw_star_cb hw_cb
      rw [hrt_w_star, sub_zero] at hlip
      have hdiff_norm : ‖w - w_star‖ = ‖graphDefFn φ w‖ := by
        have hsub_eq : w - w_star = ((graphDefFn φ w : ℝ) : ℂ) •
            EuclideanSpace.single (0 : Fin (m + 2)) (1 : ℂ) := by
          simp only [w_star, sub_add_cancel_left, Complex.ofReal_neg, neg_smul, neg_neg]
        rw [hsub_eq, norm_smul, Complex.norm_real,
          show ‖EuclideanSpace.single (0 : Fin (m + 2)) (1 : ℂ)‖ = 1 by simp, mul_one]
      rwa [hdiff_norm] at hlip
    let γ_p : ℂ → EuclideanSpace ℂ (Fin (m + 2)) := fun ζ ↦ U.symm (γ ζ) + p
    have hγ_p_an : AnalyticAt ℂ γ_p 0 :=
      ((U.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt (γ 0)).comp hγ_an).add
        analyticAt_const
    have hγ_p0 : γ_p 0 = p := by simp [γ_p, hγ0]
    have hγ_p_sub : (fun ζ ↦ γ_p ζ - p) = fun ζ ↦ U.symm (γ ζ) := funext fun ζ ↦ by simp [γ_p]
    have hord_eq : analyticOrderAt (fun ζ ↦ γ_p ζ - p) 0 = analyticOrderAt γ 0 := by
      rw [hγ_p_sub]
      exact analyticOrderAt_comp_linearIsometryEquiv U.symm hγ_an
    have hord_nat_eq : analyticOrderNatAt (fun ζ ↦ γ_p ζ - p) 0 = analyticOrderNatAt γ 0 := by
      simp [analyticOrderNatAt, hord_eq]
    have hO_t : Asymptotics.IsBigO (𝓝 (0 : ℂ)) (r_t ∘ γ_p) (fun ζ : ℂ ↦ ‖ζ‖ ^ d) := by
      have h1 : Asymptotics.IsBigO (𝓝 (0 : ℂ)) (r_t_rot ∘ γ) (graphDefFn φ ∘ γ) :=
        hcomp_O.comp_tendsto (by simpa [hγ0] using hγ_an.continuousAt.tendsto)
      exact h1.trans hO
    have hres := hr_t_type γ_p hγ_p_an hγ_p0 (by rw [hord_eq]; exact hγ_nt) d hO_t
    rwa [hord_nat_eq] at hres
  exact ⟨⟨U, ρ, hρ_pos, φ, hφ_an_ρ, hφ_zero, hφ_fderiv, hcut, hfront, hlevi, htype_norm⟩⟩

end GraphNormalFormSec

/-! ### Derivative `IsBigO` Transfer and Inductive Holomorphic Shear Elimination -/

section HoloShearElimSec

/-- If `f` has power series `p` at `0` and `f =O[𝓝 0] (fun z ↦ ‖z‖ ^ N)`, then `p j (fun _ ↦ v) = 0`
for every `j < N` and `v`. -/
theorem fpowerSeries_apply_eq_zero_of_isBigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {p : FormalMultilinearSeries ℝ E ℝ}
    (hf : HasFPowerSeriesAt f p 0) {N : ℕ}
    (hO : Asymptotics.IsBigO (𝓝 (0 : E)) f (fun z ↦ ‖z‖ ^ N)) :
    ∀ j < N, ∀ v : E, p j (fun _ ↦ v) = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj v
    have hps_eq : ∀ t : ℝ, p.partialSum (j + 1) (t • v) = t ^ j * p j (fun _ ↦ v) := fun t ↦ by
      rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ]
      have hprev : ∑ k ∈ Finset.range j, p k (fun _ ↦ t • v) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ ih k (Finset.mem_range.mp hk)
          ((Finset.mem_range.mp hk).trans hj) (t • v)
      rw [hprev, zero_add]
      have hsmul := (p j).map_smul_univ (fun _ : Fin j ↦ t) (fun _ : Fin j ↦ v)
      simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hsmul
    have hline_tendsto : Tendsto (fun t : ℝ ↦ t • v) (𝓝[>] (0 : ℝ)) (𝓝 (0 : E)) := by
      have hc : ContinuousAt (fun t : ℝ ↦ t • v) (0 : ℝ) := continuousAt_id.smul continuousAt_const
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hO_f : Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) (fun t : ℝ ↦ f (t • v))
        (fun t : ℝ ↦ ‖t • v‖ ^ N) := hO.comp_tendsto hline_tendsto
    have hO_rem : Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
        (fun t : ℝ ↦ f (t • v) - p.partialSum (j + 1) (t • v))
        (fun t : ℝ ↦ ‖t • v‖ ^ (j + 1)) := by
      simpa only [Function.comp_def, zero_add] using
        (hf.isBigO_sub_partialSum_pow (j + 1)).comp_tendsto hline_tendsto
    have hO_f_j1 : Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) (fun t : ℝ ↦ f (t • v))
        (fun t : ℝ ↦ ‖t • v‖ ^ (j + 1)) := by
      refine hO_f.trans ?_
      rw [Asymptotics.isBigO_iff]
      refine ⟨1, ?_⟩
      have hsm : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ‖t • v‖ ≤ 1 := by
        have h1 : ∀ᶠ z : E in 𝓝 (0 : E), ‖z‖ < 1 :=
          Metric.eventually_nhds_iff_ball.mpr ⟨1, zero_lt_one, fun _ hz ↦ mem_ball_zero_iff.mp hz⟩
        filter_upwards [hline_tendsto.eventually h1] with t ht
        exact ht.le
      filter_upwards [hsm] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _),
        Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _), one_mul]
      exact pow_le_pow_of_le_one (norm_nonneg _) ht (by omega)
    have hO_ps : Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
        (fun t : ℝ ↦ t ^ j * p j (fun _ ↦ v)) (fun t : ℝ ↦ ‖t • v‖ ^ (j + 1)) := by
      have h1 := hO_f_j1.sub hO_rem
      refine h1.congr' (Eventually.of_forall fun t ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
      change f (t • v) - (f (t • v) - p.partialSum (j + 1) (t • v)) = t ^ j * p j (fun _ ↦ v)
      rw [sub_sub_cancel, hps_eq t]
    rw [Asymptotics.isBigO_iff] at hO_ps
    obtain ⟨C, hC⟩ := hO_ps
    by_contra hne
    have hpos_val : 0 < |p j (fun _ ↦ v)| := abs_pos.mpr hne
    let ε : ℝ := |p j (fun _ ↦ v)| / (max C 0 * ‖v‖ ^ (j + 1) + 1)
    have hε_pos : 0 < ε := div_pos hpos_val (by positivity)
    have hlt_ε : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t ∧ t < ε :=
      Filter.Eventually.and self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hε_pos))
    obtain ⟨t, ht_le, ht_pos, ht_lt⟩ := (hC.and hlt_ε).exists
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos ht_pos j),
      Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _),
      norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, mul_pow, pow_succ] at ht_le
    have hcancel : |p j (fun _ ↦ v)| ≤ C * (t * ‖v‖ ^ (j + 1)) := by
      have ht_pow_pos : 0 < t ^ j := pow_pos ht_pos j
      nlinarith
    have hC_le : C * (t * ‖v‖ ^ (j + 1)) ≤ (max C 0 * ‖v‖ ^ (j + 1) + 1) * t := by
      have h1 : C ≤ max C 0 := le_max_left C 0
      nlinarith [mul_nonneg ht_pos.le (pow_nonneg (norm_nonneg v) (j + 1))]
    have hstrict : (max C 0 * ‖v‖ ^ (j + 1) + 1) * t < |p j (fun _ ↦ v)| := by
      have hden : 0 < max C 0 * ‖v‖ ^ (j + 1) + 1 := by positivity
      calc (max C 0 * ‖v‖ ^ (j + 1) + 1) * t
          < (max C 0 * ‖v‖ ^ (j + 1) + 1) * ε := mul_lt_mul_of_pos_left ht_lt hden
        _ = |p j (fun _ ↦ v)| := mul_div_cancel₀ _ (ne_of_gt hden)
    linarith

/-- For any real-analytic `f : E → ℝ` at `0` with `f =O[𝓝 0] (fun z ↦ ‖z‖ ^ N)` (`2 ≤ N`),
its first and second Fréchet derivatives satisfy `fderiv ℝ f =O[𝓝 0] (‖·‖ ^ (N - 1))` and
`fderiv ℝ (fderiv ℝ f) =O[𝓝 0] (‖·‖ ^ (N - 2))`. -/
theorem analyticAt_deriv_isBigO_of_isBigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : AnalyticAt ℝ f 0) {N : ℕ} (hN : 2 ≤ N)
    (hO : Asymptotics.IsBigO (𝓝 (0 : E)) f (fun z ↦ ‖z‖ ^ N)) :
    fderiv ℝ f =O[𝓝 (0 : E)] (fun z ↦ ‖z‖ ^ (N - 1)) ∧
    fderiv ℝ (fderiv ℝ f) =O[𝓝 (0 : E)] (fun z ↦ ‖z‖ ^ (N - 2)) := by
  obtain ⟨p, hp⟩ := hf
  have hps0 : ∀ z : E, p.partialSum N z = 0 := fun z ↦
    Finset.sum_eq_zero fun k hk ↦
      fpowerSeries_apply_eq_zero_of_isBigO hp hO k (Finset.mem_range.mp hk) z
  have hsub_eq : (fun z ↦ f z - p.partialSum N z) = f := funext fun z ↦ by rw [hps0 z, sub_zero]
  have hderiv := HasFPowerSeriesAt.sub_partialSum_deriv_isBigO hp hN
  rw [hsub_eq] at hderiv
  exact ⟨hderiv.2.1, hderiv.2.2⟩

/-- Canonical `ℂ`-linear embedding `ℂ^{m+1} →L[ℂ] ℂ²` for `m ≤ 1` (`id` when `m = 1`, first
coordinate when `m = 0`). -/
noncomputable def tangEmbed : (m : ℕ) →
    EuclideanSpace ℂ (Fin (m + 1)) →L[ℂ] EuclideanSpace ℂ (Fin 2)
  | 0 => ((ContinuousLinearMap.id ℂ ℂ).smulRight
      (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))).comp (EuclideanSpace.proj (𝕜 := ℂ) 0)
  | 1 => ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))
  | _ + 2 => 0

/-- Canonical `ℂ`-linear projection `ℂ² →L[ℂ] ℂ^{m+1}` left-inverse to `tangEmbed m` for
`m ≤ 1`. -/
noncomputable def tangProj : (m : ℕ) →
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin (m + 1))
  | 0 => ((ContinuousLinearMap.id ℂ ℂ).smulRight
      (EuclideanSpace.single (0 : Fin 1) (1 : ℂ))).comp (EuclideanSpace.proj (𝕜 := ℂ) 0)
  | 1 => ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))
  | _ + 2 => 0

/-- For `m = 1`, `tangEmbed 1` is the identity map. -/
@[simp] theorem tangEmbed_one (z : EuclideanSpace ℂ (Fin 2)) : tangEmbed 1 z = z := rfl

/-- For `m = 0`, `tangEmbed 0 z` is `EuclideanSpace.single 0 (z.ofLp 0)`. -/
@[simp] theorem tangEmbed_zero (z : EuclideanSpace ℂ (Fin 1)) :
    tangEmbed 0 z = EuclideanSpace.single (0 : Fin 2) (z.ofLp 0) := by
  ext i
  fin_cases i <;> simp [tangEmbed, PiLp.smul_apply]

/-- For `m ≤ 1`, `tangProj m (tangEmbed m z') = z'`. -/
@[simp] theorem tangProj_tangEmbed {m : ℕ} (hm : m ≤ 1) (z' : EuclideanSpace ℂ (Fin (m + 1))) :
    tangProj m (tangEmbed m z') = z' := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
  · ext i
    fin_cases i
    simp [tangProj, tangEmbed, PiLp.smul_apply]
  · rfl

/-- For `m = 0`, `tangEmbed 0 (tangProj 0 z) = EuclideanSpace.single 0 (z.ofLp 0)`. -/
theorem tangEmbed_tangProj_zero (z : EuclideanSpace ℂ (Fin 2)) :
    tangEmbed 0 (tangProj 0 z) = EuclideanSpace.single (0 : Fin 2) (z.ofLp 0) := by
  ext i
  fin_cases i <;> simp [tangEmbed, tangProj, PiLp.smul_apply]

/-- For `m = 0`, `tangProj 0` annihilates `realBasis2 2` and `realBasis2 3`. -/
theorem tangProj_zero_realBasis2_23 {v : EuclideanSpace ℂ (Fin 2)}
    (hv : v = realBasis2 2 ∨ v = realBasis2 3) : tangProj 0 v = 0 := by
  rcases hv with rfl | rfl
  · ext i; fin_cases i
    change ((EuclideanSpace.single (1 : Fin 2) (1 : ℂ)).ofLp 0) *
      (EuclideanSpace.single (0 : Fin 1) (1 : ℂ)).ofLp 0 = 0
    simp
  · ext i; fin_cases i
    change ((EuclideanSpace.single (1 : Fin 2) I).ofLp 0) *
      (EuclideanSpace.single (0 : Fin 1) (1 : ℂ)).ofLp 0 = 0
    simp

/-- Global biholomorphic shear `Θ(w₀, z') = (w₀ + H(z'), z')`. -/
noncomputable def holoShear {m : ℕ} (H : EuclideanSpace ℂ (Fin (m + 1)) → ℂ)
    (w : EuclideanSpace ℂ (Fin (m + 2))) : EuclideanSpace ℂ (Fin (m + 2)) :=
  (normalSplitCLE (m + 1)).symm (w.ofLp 0 + H (euclideanTail w), euclideanTail w)

/-- Inverse global biholomorphic shear `Θ⁻¹(ξ₀, z') = (ξ₀ - H(z'), z')`. -/
noncomputable def holoShearInv {m : ℕ} (H : EuclideanSpace ℂ (Fin (m + 1)) → ℂ)
    (ξ : EuclideanSpace ℂ (Fin (m + 2))) : EuclideanSpace ℂ (Fin (m + 2)) :=
  (normalSplitCLE (m + 1)).symm (ξ.ofLp 0 - H (euclideanTail ξ), euclideanTail ξ)

/-- `holoShear H` and `holoShearInv H` are mutual global inverses. -/
@[simp] theorem holoShear_holoShearInv {m : ℕ} (H : EuclideanSpace ℂ (Fin (m + 1)) → ℂ)
    (ξ : EuclideanSpace ℂ (Fin (m + 2))) :
    holoShear H (holoShearInv H ξ) = ξ := by
  apply (normalSplitCLE (m + 1)).injective
  apply Prod.ext <;> simp [holoShear, holoShearInv]

/-- `holoShearInv H` and `holoShear H` are mutual global inverses. -/
@[simp] theorem holoShearInv_holoShear {m : ℕ} (H : EuclideanSpace ℂ (Fin (m + 1)) → ℂ)
    (w : EuclideanSpace ℂ (Fin (m + 2))) :
    holoShearInv H (holoShear H w) = w := by
  apply (normalSplitCLE (m + 1)).injective
  apply Prod.ext <;> simp [holoShear, holoShearInv]

/-- If `H` is entire (`AnalyticOnNhd ℂ H univ`), then `holoShear H` is entire. -/
theorem analyticOnNhd_holoShear {m : ℕ} {H : EuclideanSpace ℂ (Fin (m + 1)) → ℂ}
    (hH : AnalyticOnNhd ℂ H univ) : AnalyticOnNhd ℂ (holoShear H) univ := by
  intro w _
  have h0 : AnalyticAt ℂ (fun z : EuclideanSpace ℂ (Fin (m + 2)) ↦ z.ofLp 0) w :=
    (EuclideanSpace.proj (𝕜 := ℂ) 0).analyticAt w
  have htail : AnalyticAt ℂ (euclideanTail (m := m + 1)) w :=
    ((ContinuousLinearMap.snd ℂ ℂ (EuclideanSpace ℂ (Fin (m + 1)))).comp
      (normalSplitCLE (m + 1)).toContinuousLinearMap).analyticAt w
  exact ((normalSplitCLE (m + 1)).symm.toContinuousLinearMap.analyticAt _).comp
    ((h0.add ((hH _ (mem_univ _)).comp htail)).prod htail)

/-- If `H` is entire (`AnalyticOnNhd ℂ H univ`), then `holoShearInv H` is entire. -/
theorem analyticOnNhd_holoShearInv {m : ℕ} {H : EuclideanSpace ℂ (Fin (m + 1)) → ℂ}
    (hH : AnalyticOnNhd ℂ H univ) : AnalyticOnNhd ℂ (holoShearInv H) univ := by
  intro ξ _
  have h0 : AnalyticAt ℂ (fun z : EuclideanSpace ℂ (Fin (m + 2)) ↦ z.ofLp 0) ξ :=
    (EuclideanSpace.proj (𝕜 := ℂ) 0).analyticAt ξ
  have htail : AnalyticAt ℂ (euclideanTail (m := m + 1)) ξ :=
    ((ContinuousLinearMap.snd ℂ ℂ (EuclideanSpace ℂ (Fin (m + 1)))).comp
      (normalSplitCLE (m + 1)).toContinuousLinearMap).analyticAt ξ
  exact ((normalSplitCLE (m + 1)).symm.toContinuousLinearMap.analyticAt _).comp
    ((h0.sub ((hH _ (mem_univ _)).comp htail)).prod htail)

/-- Pulled-back graph function under `holoShearInv H`:
`φ̃(y, z') = -(H z').re + φ(y - (H z').im, z')`. -/
def shearedGraph {m : ℕ} (φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ)
    (H : EuclideanSpace ℂ (Fin (m + 1)) → ℂ)
    (q : ℝ × EuclideanSpace ℂ (Fin (m + 1))) : ℝ :=
  -(H q.2).re + φ (q.1 - (H q.2).im, q.2)

/-- Pulling back `graphDefFn φ` by `holoShearInv H` yields `graphDefFn (shearedGraph φ H)`. -/
theorem graphDefFn_comp_holoShearInv {m : ℕ}
    (φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ) (H : EuclideanSpace ℂ (Fin (m + 1)) → ℂ)
    (ξ : EuclideanSpace ℂ (Fin (m + 2))) :
    graphDefFn φ (holoShearInv H ξ) = graphDefFn (shearedGraph φ H) ξ := by
  simp only [graphDefFn_apply, holoShearInv, shearedGraph, normalSplitCLE_symm_ofLp_zero,
    euclideanTail_normalSplitCLE_symm, Complex.sub_re, Complex.sub_im]
  ring

/-- `shearedGraph φ H` preserves vanishing and zero differential at `(0, 0)` when `H 0 = 0` and
`fderiv ℂ H 0 = 0`. -/
theorem shearedGraph_props {m : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hφ_an : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ))
    (hφ0 : φ (0, 0) = 0) (hφd : fderiv ℝ φ (0, 0) = 0)
    {H : EuclideanSpace ℂ (Fin (m + 1)) → ℂ} (hH_an : AnalyticOnNhd ℂ H univ)
    (hH0 : H 0 = 0) (hHd : fderiv ℂ H 0 = 0) :
    ∃ ρ' : ℝ, 0 < ρ' ∧ ρ' ≤ ρ ∧
      (∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ',
        (q.1 - (H q.2).im, q.2) ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ) ∧
      AnalyticOnNhd ℝ (shearedGraph φ H) (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ') ∧
      shearedGraph φ H (0, 0) = 0 ∧ fderiv ℝ (shearedGraph φ H) (0, 0) = 0 := by
  have hmap_cont : Continuous (fun q : ℝ × EuclideanSpace ℂ (Fin (m + 1)) ↦
      (q.1 - (H q.2).im, q.2)) := by
    have hHc : Continuous H := continuousOn_univ.mp hH_an.continuousOn
    exact (continuous_fst.sub (Complex.continuous_im.comp (hHc.comp continuous_snd))).prodMk
      continuous_snd
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := Metric.isOpen_iff.mp
    ((isOpen_ball (x := (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1)))) (ε := ρ)).preimage hmap_cont)
    (0, 0) (by simp [hH0, hρ])
  let ρ' : ℝ := min ρ₁ ρ
  have hρ'_pos : 0 < ρ' := lt_min hρ₁_pos hρ
  have hmap_ball : ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ',
      (q.1 - (H q.2).im, q.2) ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ := fun q hq ↦
    hρ₁_sub (Metric.ball_subset_ball (min_le_left _ _) hq)
  have hH_an_r : AnalyticOnNhd ℝ H univ := fun z _ ↦ (hH_an z (mem_univ _)).restrictScalars
  have h_an : AnalyticOnNhd ℝ (shearedGraph φ H)
      (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ') := by
    intro q hq
    have hH2 : AnalyticAt ℝ (fun p : ℝ × EuclideanSpace ℂ (Fin (m + 1)) ↦ H p.2) q :=
      (hH_an_r q.2 (mem_univ _)).comp (ContinuousLinearMap.snd ℝ ℝ _ |>.analyticAt q)
    have hre : AnalyticAt ℝ (fun p : ℝ × EuclideanSpace ℂ (Fin (m + 1)) ↦ -(H p.2).re) q :=
      (AnalyticAt.comp (g := Complex.reCLM)
        (f := fun p : ℝ × EuclideanSpace ℂ (Fin (m + 1)) ↦ H p.2)
        (Complex.reCLM.analyticAt (H q.2)) hH2).neg
    have him : AnalyticAt ℝ (fun p : ℝ × EuclideanSpace ℂ (Fin (m + 1)) ↦
        (p.1 - (H p.2).im, p.2)) q :=
      ((ContinuousLinearMap.fst ℝ ℝ _ |>.analyticAt q).sub
        (AnalyticAt.comp (g := Complex.imCLM)
          (f := fun p : ℝ × EuclideanSpace ℂ (Fin (m + 1)) ↦ H p.2)
          (Complex.imCLM.analyticAt (H q.2)) hH2)).prod
        (ContinuousLinearMap.snd ℝ ℝ _ |>.analyticAt q)
    exact hre.add (AnalyticAt.comp (g := φ)
      (f := fun p : ℝ × EuclideanSpace ℂ (Fin (m + 1)) ↦ (p.1 - (H p.2).im, p.2))
      (hφ_an _ (hmap_ball q hq)) him)
  have h0 : shearedGraph φ H (0, 0) = 0 := by simp [shearedGraph, hH0, hφ0]
  have hHd_r : fderiv ℝ H 0 = 0 := by
    have h1 := ((hH_an 0 (mem_univ _)).differentiableAt).fderiv_restrictScalars ℝ
    rw [hHd] at h1
    simpa using h1
  have hfd : fderiv ℝ (shearedGraph φ H) (0, 0) = 0 := by
    let p₀ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) := (0, 0)
    have hH2_fd : HasFDerivAt (fun p : ℝ × EuclideanSpace ℂ (Fin (m + 1)) ↦ H p.2)
        (0 : (ℝ × EuclideanSpace ℂ (Fin (m + 1))) →L[ℝ] ℂ) p₀ := by
      have h1 : HasFDerivAt H (0 : EuclideanSpace ℂ (Fin (m + 1)) →L[ℝ] ℂ) 0 := by
        rw [← hHd_r]
        exact (hH_an_r 0 (mem_univ _)).differentiableAt.hasFDerivAt
      exact (h1.comp p₀ (hasFDerivAt_snd (𝕜 := ℝ))).congr_fderiv (by ext <;> simp)
    have hre_fd : HasFDerivAt (fun p : ℝ × EuclideanSpace ℂ (Fin (m + 1)) ↦ -(H p.2).re)
        (0 : (ℝ × EuclideanSpace ℂ (Fin (m + 1))) →L[ℝ] ℝ) p₀ :=
      ((Complex.reCLM.hasFDerivAt.comp p₀ hH2_fd).neg).congr_fderiv (by ext <;> simp)
    have harg_fd : HasFDerivAt (fun p : ℝ × EuclideanSpace ℂ (Fin (m + 1)) ↦
        (p.1 - (H p.2).im, p.2))
        (ContinuousLinearMap.id ℝ (ℝ × EuclideanSpace ℂ (Fin (m + 1)))) p₀ := by
      have him_fd : HasFDerivAt (fun p : ℝ × EuclideanSpace ℂ (Fin (m + 1)) ↦ (H p.2).im)
          (0 : (ℝ × EuclideanSpace ℂ (Fin (m + 1))) →L[ℝ] ℝ) p₀ :=
        (Complex.imCLM.hasFDerivAt.comp p₀ hH2_fd).congr_fderiv (by ext <;> simp)
      have h1 := ((hasFDerivAt_fst (𝕜 := ℝ)).sub him_fd).prodMk (hasFDerivAt_snd (𝕜 := ℝ))
      refine h1.congr_fderiv ?_
      ext q <;> simp
    have hφ_fd : HasFDerivAt φ (0 : (ℝ × EuclideanSpace ℂ (Fin (m + 1))) →L[ℝ] ℝ)
        ((0 : ℝ) - (H 0).im, (0 : EuclideanSpace ℂ (Fin (m + 1)))) := by
      simpa [hH0, hφd] using (hφ_an (0, 0) (mem_ball_self hρ)).differentiableAt.hasFDerivAt
    have hcomp : HasFDerivAt (shearedGraph φ H)
        (0 : (ℝ × EuclideanSpace ℂ (Fin (m + 1))) →L[ℝ] ℝ) p₀ :=
      (hre_fd.add (hφ_fd.comp p₀ harg_fd)).congr_fderiv (by ext <;> simp)
    exact hcomp.fderiv
  exact ⟨ρ', hρ'_pos, min_le_right _ _, hmap_ball, h_an, h0, hfd⟩

/-- Inductive holomorphic shear elimination of pluriharmonic terms through degree `N` for `m ≤ 1`.
Produces an entire function `H` (`AnalyticOnNhd ℂ H univ`, `H 0 = 0`, `fderiv ℂ H 0 = 0`) and
homogeneous pluriharmonic-free `BivarMixedPoly` terms `Q j` (`2 ≤ j ≤ N`) such that the sheared
slice `z' ↦ shearedGraph φ H (0, z')` matches
`∑ j ∈ Finset.Icc 2 N, hermitianPart (Q j) (tangEmbed m z')` up to `O(‖z'‖ ^ (N + 1))`. -/
theorem exists_holoShear_elim {m : ℕ} (hm : m ≤ 1) {ρ : ℝ} (hρ : 0 < ρ)
    {φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hφ_an : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ))
    (hφ0 : φ (0, 0) = 0) (hφd : fderiv ℝ φ (0, 0) = 0) (N : ℕ) :
    ∃ (H : EuclideanSpace ℂ (Fin (m + 1)) → ℂ) (Q : ℕ → BivarMixedPoly),
      AnalyticOnNhd ℂ H univ ∧ H 0 = 0 ∧ fderiv ℂ H 0 = 0 ∧
      (∀ j ∈ Finset.Icc 2 N, IsPluriharmonicFreeBivarPoly (Q j) ∧
        (∀ a ∈ (Q j).support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = j) ∧
        (m = 0 → ∀ a ∈ (Q j).support, a.2.2.1 = 0 ∧ a.2.2.2 = 0)) ∧
      Asymptotics.IsBigO (𝓝 (0 : EuclideanSpace ℂ (Fin (m + 1))))
        (fun z' ↦ shearedGraph φ H (0, z') -
          ∑ j ∈ Finset.Icc 2 N, hermitianPart (Q j) (tangEmbed m z'))
        (fun z' ↦ ‖z'‖ ^ (N + 1)) := by
  induction N with
  | zero =>
    refine ⟨0, fun _ ↦ 0, fun _ _ ↦ analyticAt_const, rfl, by simp,
      fun j hj ↦ by simp at hj, ?_⟩
    have hslice_an : AnalyticAt ℝ (fun z' : EuclideanSpace ℂ (Fin (m + 1)) ↦ φ (0, z')) 0 :=
      (hφ_an (0, 0) (mem_ball_self hρ)).comp_of_eq
        (analyticAt_const.prod
          (analyticAt_id (𝕜 := ℝ) (z := (0 : EuclideanSpace ℂ (Fin (m + 1)))))) rfl
    obtain ⟨p, hp⟩ := hslice_an
    have hp0 : p 0 = 0 := by
      ext v
      have h1 : p 0 v = φ (0, 0) := by
        have hv : v = fun _ ↦ 0 := funext fun i ↦ Fin.elim0 i
        rw [hv]
        exact hp.coeff_zero _
      rw [h1, hφ0]
      rfl
    have hO := HasFPowerSeriesAt.isBigO_pow_of_eq_zero_lt (N := 1) hp fun k hk ↦ by
      have hk0 : k = 0 := by omega
      rw [hk0]; exact hp0
    simpa [shearedGraph] using hO
  | succ d ih =>
    by_cases hd : d = 0
    · subst hd
      refine ⟨0, fun _ ↦ 0, fun _ _ ↦ analyticAt_const, rfl, by simp,
        fun j hj ↦ by simp at hj, ?_⟩
      have hslice_an : AnalyticAt ℝ (fun z' : EuclideanSpace ℂ (Fin (m + 1)) ↦ φ (0, z')) 0 :=
        (hφ_an (0, 0) (mem_ball_self hρ)).comp_of_eq
          (analyticAt_const.prod
            (analyticAt_id (𝕜 := ℝ) (z := (0 : EuclideanSpace ℂ (Fin (m + 1)))))) rfl
      obtain ⟨p, hp⟩ := hslice_an
      have hp0 : p 0 = 0 := by
        ext v
        have hv : v = fun _ ↦ 0 := funext fun i ↦ Fin.elim0 i
        rw [hv, hp.coeff_zero _, hφ0]
        rfl
      have hp1 : p 1 = 0 := by
        have hfd0 : HasFDerivAt (fun z' : EuclideanSpace ℂ (Fin (m + 1)) ↦ φ (0, z'))
            (0 : EuclideanSpace ℂ (Fin (m + 1)) →L[ℝ] ℝ) 0 := by
          have h1 : HasFDerivAt φ (0 : (ℝ × EuclideanSpace ℂ (Fin (m + 1))) →L[ℝ] ℝ)
              (0, (0 : EuclideanSpace ℂ (Fin (m + 1)))) := by
            simpa [hφd] using (hφ_an (0, 0) (mem_ball_self hρ)).differentiableAt.hasFDerivAt
          have h2 : HasFDerivAt (fun z' : EuclideanSpace ℂ (Fin (m + 1)) ↦ ((0 : ℝ), z'))
              (ContinuousLinearMap.inr ℝ ℝ _) 0 :=
            (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) 0).prodMk (hasFDerivAt_id (𝕜 := ℝ) 0)
          exact (h1.comp 0 h2).congr_fderiv (by ext; simp)
        let L : EuclideanSpace ℂ (Fin (m + 1)) →L[ℝ] ℝ :=
          continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℂ (Fin (m + 1))) ℝ (p 1)
        have hfdL : HasFDerivAt (fun z' : EuclideanSpace ℂ (Fin (m + 1)) ↦ φ (0, z')) L 0 := by
          rw [hasFDerivAt_iff_isLittleO_nhds_zero]
          have hO2 := hp.isBigO_sub_partialSum_pow 2
          rw [Asymptotics.isBigO_iff] at hO2
          obtain ⟨C, hC⟩ := hO2
          rw [Asymptotics.isLittleO_iff]
          intro c hc
          have hsm : ∀ᶠ z' : EuclideanSpace ℂ (Fin (m + 1)) in 𝓝 0,
              ‖z'‖ < c / (max C 0 + 1) := by
            have hpos : 0 < c / (max C 0 + 1) := by positivity
            exact Metric.eventually_nhds_iff_ball.mpr
              ⟨_, hpos, fun _ hz ↦ mem_ball_zero_iff.mp hz⟩
          filter_upwards [hC, hsm] with z' hzC hzsm
          have hps : p.partialSum 2 z' = L z' := by
            simp only [FormalMultilinearSeries.partialSum, Finset.sum_range_succ,
              Finset.sum_range_zero, zero_add, hp0, zero_apply, L,
              continuousMultilinearCurryFin1_apply]
            congr 1
          have h1 : φ (0, 0 + z') - φ (0, 0) - L z' = φ (0, z') - p.partialSum 2 z' := by
            rw [zero_add, hφ0, sub_zero, hps]
          rw [h1]
          rw [zero_add] at hzC
          have hzC' : ‖φ (0, z') - p.partialSum 2 z'‖ ≤ C * ‖z'‖ ^ 2 := by
            simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖z'‖)] using hzC
          have hC_nn : 0 ≤ max C 0 := le_max_right _ _
          have hmul : max C 0 * ‖z'‖ ≤ c := by
            have hden : 0 < max C 0 + 1 := by positivity
            have hlt : (max C 0 + 1) * ‖z'‖ < c := by
              calc (max C 0 + 1) * ‖z'‖
                  < (max C 0 + 1) * (c / (max C 0 + 1)) := mul_lt_mul_of_pos_left hzsm hden
                _ = c := mul_div_cancel₀ c (ne_of_gt hden)
            nlinarith [norm_nonneg z']
          calc ‖φ (0, z') - p.partialSum 2 z'‖
              ≤ C * ‖z'‖ ^ 2 := hzC'
            _ ≤ max C 0 * ‖z'‖ ^ 2 :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
            _ = (max C 0 * ‖z'‖) * ‖z'‖ := by ring
            _ ≤ c * ‖z'‖ := mul_le_mul_of_nonneg_right hmul (norm_nonneg z')
        have hL0 : L = 0 := hfdL.unique hfd0
        ext v
        have hv : v = fun _ : Fin 1 ↦ v 0 := funext fun i ↦ by fin_cases i; rfl
        rw [hv]
        change L (v 0) = 0
        rw [hL0]; rfl
      have hO := HasFPowerSeriesAt.isBigO_pow_of_eq_zero_lt (N := 2) hp fun k hk ↦ by
        rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
        · exact hp0
        · exact hp1
      simpa [shearedGraph] using hO
    · -- Inductive step `d ≥ 1`, so `d + 1 ≥ 2`.
      have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd
      obtain ⟨H_d, Q_d, hHd_an, hHd0, hHdd, hQ_d, hO_d⟩ := ih
      obtain ⟨ρ_d, hρ_d_pos, hρ_d_le, _, hφd_an, _, _⟩ :=
        shearedGraph_props hρ hφ_an hφ0 hφd hHd_an hHd0 hHdd
      let R_d : EuclideanSpace ℂ (Fin (m + 1)) → ℝ :=
        fun z' ↦ ∑ j ∈ Finset.Icc 2 d, hermitianPart (Q_d j) (tangEmbed m z')
      let E_d : EuclideanSpace ℂ (Fin (m + 1)) → ℝ :=
        fun z' ↦ shearedGraph φ H_d (0, z') - R_d z'
      have hEd_an : AnalyticAt ℝ E_d 0 := by
        have h1 : AnalyticAt ℝ (fun z' ↦ shearedGraph φ H_d (0, z')) 0 :=
          (hφd_an (0, 0) (mem_ball_self hρ_d_pos)).comp_of_eq
            (analyticAt_const.prod
              (analyticAt_id (𝕜 := ℝ) (z := (0 : EuclideanSpace ℂ (Fin (m + 1)))))) rfl
        have h2 : AnalyticAt ℝ R_d 0 :=
          Finset.analyticAt_fun_sum (Finset.Icc 2 d) fun j _ ↦
            (analyticOnNhd_hermitianPart (Q_d j) _ (mem_univ _)).comp
              ((tangEmbed m).restrictScalars ℝ |>.analyticAt 0)
        exact h1.sub h2
      obtain ⟨p_E, hp_E⟩ := hEd_an
      have hp_E_lt : ∀ k < d + 1, ∀ z', p_E k (fun _ ↦ z') = 0 :=
        fpowerSeries_apply_eq_zero_of_isBigO hp_E hO_d
      have hps_eq : ∀ z', p_E.partialSum (d + 2) z' = p_E (d + 1) (fun _ ↦ z') := fun z' ↦ by
        rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ]
        have hprev : ∑ k ∈ Finset.range (d + 1), p_E k (fun _ ↦ z') = 0 :=
          Finset.sum_eq_zero fun k hk ↦ hp_E_lt k (Finset.mem_range.mp hk) z'
        rw [hprev, zero_add]
      have hEd_rem : Asymptotics.IsBigO (𝓝 (0 : EuclideanSpace ℂ (Fin (m + 1))))
          (fun z' ↦ E_d z' - p_E (d + 1) (fun _ ↦ z')) (fun z' ↦ ‖z'‖ ^ (d + 2)) := by
        simpa [hps_eq] using hp_E.isBigO_sub_partialSum_pow (d + 2)
      -- Pull `p_E (d + 1)` back to `ℂ²` via `tangProj m` and split into holomorphic + PF parts.
      let M₂ : ContinuousMultilinearMap ℝ (fun _ : Fin (d + 1) ↦ EuclideanSpace ℂ (Fin 2)) ℝ :=
        (p_E (d + 1)).compContinuousLinearMap fun _ ↦ (tangProj m).restrictScalars ℝ
      let P : BivarMixedPoly := bivarOfMultilinear M₂
      let Q_new : BivarMixedPoly := pfPartPoly P
      let h_new : EuclideanSpace ℂ (Fin (m + 1)) → ℂ := fun z' ↦ holoPartFun P (tangEmbed m z')
      have hP_deg : ∀ a ∈ P.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = d + 1 :=
        fun a ha ↦ deg_bivarOfMultilinear M₂ ha
      have hP_only : m = 0 → ∀ a ∈ P.support, a.2.2.1 = 0 ∧ a.2.2.2 = 0 := fun hm0 a ha ↦ by
        subst hm0
        refine onlyFirst_bivarOfMultilinear M₂ (fun v j hv ↦ ?_) ha
        change (p_E (d + 1)) (fun k ↦ tangProj 0 (v k)) = 0
        exact (p_E (d + 1)).map_coord_zero j (tangProj_zero_realBasis2_23 hv)
      have hsplit : ∀ z', p_E (d + 1) (fun _ ↦ z') =
          (h_new z').re + hermitianPart Q_new (tangEmbed m z') := fun z' ↦ by
        have h1 : hermitianPart P (tangEmbed m z') = p_E (d + 1) (fun _ ↦ z') := by
          rw [hermitianPart_bivarOfMultilinear]
          change (p_E (d + 1)) (fun _ ↦ tangProj m (tangEmbed m z')) = _
          simp [tangProj_tangEmbed hm]
        rw [← h1]
        exact hermitianPart_eq_re_holoPartFun_add_pfPartPoly P (tangEmbed m z')
      have hh_an : AnalyticOnNhd ℂ h_new univ := fun z' _ ↦
        (analyticOnNhd_holoPartFun P _ (mem_univ _)).comp ((tangEmbed m).analyticAt z')
      have hh0 : h_new 0 = 0 := by
        simp only [h_new, map_zero]
        exact holoPartFun_zero_of_deg (by omega) hP_deg
      have hhd : fderiv ℂ h_new 0 = 0 := by
        have h1 : HasFDerivAt (holoPartFun P) (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ)
            (tangEmbed m 0) := by
          rw [map_zero, ← fderiv_holoPartFun_zero_of_deg (by omega) hP_deg]
          exact (analyticOnNhd_holoPartFun P 0 (mem_univ _)).differentiableAt.hasFDerivAt
        have h2 := h1.comp (0 : EuclideanSpace ℂ (Fin (m + 1))) (tangEmbed m).hasFDerivAt
        simpa [h_new, Function.comp_def] using h2.fderiv
      have hh_O : Asymptotics.IsBigO (𝓝 (0 : EuclideanSpace ℂ (Fin (m + 1))))
          h_new (fun z' ↦ ‖z'‖ ^ (d + 1)) := by
        rw [Asymptotics.isBigO_iff]
        have hcont : Continuous fun z' : EuclideanSpace ℂ (Fin (m + 1)) ↦ ‖h_new z'‖ :=
          (continuousOn_univ.mp hh_an.continuousOn).norm
        obtain ⟨zM, _, hzM⟩ :=
          (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin (m + 1))) 1).exists_isMaxOn
            (nonempty_closedBall.mpr zero_le_one) hcont.continuousOn
        refine ⟨‖h_new zM‖, Eventually.of_forall fun z' ↦ ?_⟩
        by_cases hz0 : z' = 0
        · simp [hz0, hh0, zero_pow (by omega : d + 1 ≠ 0)]
        · have hn_pos : 0 < ‖z'‖ := norm_pos_iff.mpr hz0
          let u : EuclideanSpace ℂ (Fin (m + 1)) := ((‖z'‖⁻¹ : ℝ) : ℂ) • z'
          have hu_norm : ‖u‖ = 1 := by
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos)]
            exact inv_mul_cancel₀ (ne_of_gt hn_pos)
          have hz_eq : z' = (‖z'‖ : ℂ) • u := by
            rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hn_pos),
              Complex.ofReal_one, one_smul]
          have hhom : h_new z' = (‖z'‖ : ℂ) ^ (d + 1) * h_new u := by
            conv_lhs => rw [hz_eq]
            simp only [h_new, map_smul]
            exact holoPartFun_smul_of_deg hP_deg (‖z'‖ : ℂ) (tangEmbed m u)
          rw [hhom, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hn_pos, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hn_pos.le _)]
          have hle : ‖h_new u‖ ≤ ‖h_new zM‖ := hzM (mem_closedBall_zero_iff.mpr hu_norm.le)
          nlinarith [pow_nonneg hn_pos.le (d + 1)]
      -- Assemble `H_{d+1} = H_d + h_new` and `Q_{d+1}`.
      let H_next : EuclideanSpace ℂ (Fin (m + 1)) → ℂ := fun z' ↦ H_d z' + h_new z'
      let Q_next : ℕ → BivarMixedPoly := fun j ↦ if j = d + 1 then Q_new else Q_d j
      have hH_next_an : AnalyticOnNhd ℂ H_next univ := fun z' hz ↦ (hHd_an z' hz).add (hh_an z' hz)
      have hH_next0 : H_next 0 = 0 := by simp [H_next, hHd0, hh0]
      have hH_nextd : fderiv ℂ H_next 0 = 0 := by
        have h1 := ((hHd_an 0 (mem_univ _)).differentiableAt.hasFDerivAt.add
          (hh_an 0 (mem_univ _)).differentiableAt.hasFDerivAt).fderiv
        rw [hHdd, hhd, add_zero] at h1
        exact h1
      -- MVT bound on the shear shift `φ(-(H_d + h_new).im, z') - φ(-H_d.im, z')`.
      have hΔ_O : Asymptotics.IsBigO (𝓝 (0 : EuclideanSpace ℂ (Fin (m + 1))))
          (fun z' ↦ φ (-(H_d z' + h_new z').im, z') - φ (-(H_d z').im, z'))
          (fun z' ↦ ‖z'‖ ^ (d + 2)) := by
        -- Since `fderiv ℝ φ (0, 0) = 0` and `φ` is analytic near `0`, `‖fderiv ℝ φ q‖ = O(‖q‖)`.
        have hφ_fd_O : Asymptotics.IsBigO (𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))))
            (fderiv ℝ φ) (fun q ↦ ‖q‖) := by
          have hfd_an : AnalyticAt ℝ (fderiv ℝ φ) (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) :=
            (hφ_an 0 (mem_ball_self hρ)).fderiv
          obtain ⟨p_fd, hp_fd⟩ := hfd_an
          have hp_fd0 : p_fd 0 = 0 := by
            refine ContinuousMultilinearMap.ext fun v ↦ ?_
            have hv : v = fun _ ↦ 0 := funext fun i ↦ Fin.elim0 i
            rw [hv, hp_fd.coeff_zero _]
            exact hφd
          have h1 := HasFPowerSeriesAt.isBigO_pow_of_eq_zero_lt (N := 1) hp_fd fun k hk ↦ by
            have hk0 : k = 0 := by omega
            rw [hk0]; exact hp_fd0
          simpa using h1
        rw [Asymptotics.isBigO_iff] at hφ_fd_O hh_O
        obtain ⟨C_φ, hC_φ⟩ := hφ_fd_O
        obtain ⟨C_h, hC_h⟩ := hh_O
        have hCφ_nn : 0 ≤ max C_φ 0 := le_max_right _ _
        have hCh_nn : 0 ≤ max C_h 0 := le_max_right _ _
        -- `H_d z' = O(‖z'‖)` since `H_d 0 = 0` and `H_d` is analytic.
        have hHd_O1 : Asymptotics.IsBigO (𝓝 (0 : EuclideanSpace ℂ (Fin (m + 1))))
            H_d (fun z' ↦ ‖z'‖) := by
          have hHd_an_r : AnalyticAt ℝ H_d 0 := (hHd_an 0 (mem_univ _)).restrictScalars
          obtain ⟨pH, hpH⟩ := hHd_an_r
          have hpH0 : pH 0 = 0 := by
            refine ContinuousMultilinearMap.ext fun v ↦ ?_
            have hv : v = fun _ ↦ 0 := funext fun i ↦ Fin.elim0 i
            rw [hv, hpH.coeff_zero _, hHd0]
            rfl
          simpa using HasFPowerSeriesAt.isBigO_pow_of_eq_zero_lt (N := 1) hpH fun k hk ↦ by
            have hk0 : k = 0 := by omega
            rw [hk0]; exact hpH0
        rw [Asymptotics.isBigO_iff] at hHd_O1
        obtain ⟨C_H, hC_H⟩ := hHd_O1
        obtain ⟨r_φ, hr_φ_pos, hr_φ_ball⟩ := Metric.eventually_nhds_iff_ball.mp hC_φ
        let r₀ : ℝ := min (ρ / 2) r_φ
        have hr₀_pos : 0 < r₀ := lt_min (half_pos hρ) hr_φ_pos
        rw [Asymptotics.isBigO_iff]
        let K : ℝ := max C_φ 0 * (max C_H 0 + max C_h 0 + 1) * max C_h 0
        refine ⟨K, ?_⟩
        have hsmall : ∀ᶠ z' : EuclideanSpace ℂ (Fin (m + 1)) in 𝓝 0,
            ‖z'‖ < min 1 (r₀ / (max C_H 0 + max C_h 0 + 1)) := by
          have hpos : 0 < min 1 (r₀ / (max C_H 0 + max C_h 0 + 1)) := by positivity
          exact Metric.eventually_nhds_iff_ball.mpr ⟨_, hpos, fun _ hz ↦ mem_ball_zero_iff.mp hz⟩
        filter_upwards [hC_h, hC_H, hsmall] with z' hzh hzH hz_sm
        have hz1 : ‖z'‖ ≤ 1 := (hz_sm.trans_le (min_le_left _ _)).le
        have hnorm_h : ‖h_new z'‖ ≤ max C_h 0 * ‖z'‖ ^ (d + 1) := by
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg z') _)] at hzh
          exact hzh.trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (norm_nonneg z') _))
        have hnorm_h1 : ‖h_new z'‖ ≤ max C_h 0 * ‖z'‖ := by
          refine hnorm_h.trans (mul_le_mul_of_nonneg_left ?_ hCh_nn)
          have hle : ‖z'‖ ^ (d + 1) ≤ ‖z'‖ ^ 1 :=
            pow_le_pow_of_le_one (norm_nonneg z') hz1 (by omega)
          simpa using hle
        have hnorm_H : ‖H_d z'‖ ≤ max C_H 0 * ‖z'‖ := by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z')] at hzH
          exact hzH.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg z'))
        let M_r : ℝ := (max C_H 0 + max C_h 0 + 1) * ‖z'‖
        have hMr_lt : M_r < r₀ := by
          have hden : 0 < max C_H 0 + max C_h 0 + 1 := by positivity
          have hz_lt : ‖z'‖ < r₀ / (max C_H 0 + max C_h 0 + 1) :=
            hz_sm.trans_le (min_le_right _ _)
          calc M_r = (max C_H 0 + max C_h 0 + 1) * ‖z'‖ := rfl
            _ < (max C_H 0 + max C_h 0 + 1) * (r₀ / (max C_H 0 + max C_h 0 + 1)) :=
                mul_lt_mul_of_pos_left hz_lt hden
            _ = r₀ := mul_div_cancel₀ _ (ne_of_gt hden)
        let q₀ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) := (-(H_d z').im, z')
        let q₁ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) := (-(H_d z' + h_new z').im, z')
        have hq₀_cb : q₀ ∈ closedBall (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) M_r := by
          rw [mem_closedBall_zero_iff, Prod.norm_def]
          refine max_le ?_ ?_
          · rw [Real.norm_eq_abs, abs_neg]
            calc |(H_d z').im| ≤ ‖H_d z'‖ := Complex.abs_im_le_norm _
              _ ≤ max C_H 0 * ‖z'‖ := hnorm_H
              _ ≤ M_r := by nlinarith [norm_nonneg z', hCh_nn]
          · nlinarith [norm_nonneg z', le_max_right C_H 0, hCh_nn]
        have hq₁_cb : q₁ ∈ closedBall (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) M_r := by
          rw [mem_closedBall_zero_iff, Prod.norm_def]
          refine max_le ?_ ?_
          · rw [Real.norm_eq_abs, abs_neg]
            calc |(H_d z' + h_new z').im| ≤ ‖H_d z' + h_new z'‖ := Complex.abs_im_le_norm _
              _ ≤ ‖H_d z'‖ + ‖h_new z'‖ := norm_add_le _ _
              _ ≤ max C_H 0 * ‖z'‖ + max C_h 0 * ‖z'‖ := add_le_add hnorm_H hnorm_h1
              _ ≤ M_r := by nlinarith [norm_nonneg z']
          · nlinarith [norm_nonneg z', le_max_right C_H 0, hCh_nn]
        have hcb_sub_r0 : closedBall (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) M_r ⊆ ball 0 r₀ :=
          closedBall_subset_ball hMr_lt
        have hconv := convex_closedBall (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) M_r
        have hlip := hconv.norm_image_sub_le_of_norm_fderiv_le
            (fun x hx ↦ (hφ_an x (Metric.ball_subset_ball
              ((min_le_left _ _).trans (by linarith)) (hcb_sub_r0 hx))).differentiableAt)
            (fun x hx ↦ by
              have hx_rφ : x ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) r_φ :=
                Metric.ball_subset_ball (min_le_right _ _) (hcb_sub_r0 hx)
              have h1 := hr_φ_ball x hx_rφ
              rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)] at h1
              have h2 : ‖x‖ ≤ M_r := mem_closedBall_zero_iff.mp hx
              exact h1.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x)).trans
                (mul_le_mul_of_nonneg_left h2 hCφ_nn)))
            hq₀_cb hq₁_cb
        have hq_dist : ‖q₁ - q₀‖ ≤ max C_h 0 * ‖z'‖ ^ (d + 1) := by
          have hsub : q₁ - q₀ = (-(h_new z').im, 0) := by
            ext <;> simp [q₁, q₀]
          rw [hsub, Prod.norm_def, norm_zero, Real.norm_eq_abs, abs_neg,
            max_eq_left (abs_nonneg _)]
          exact (Complex.abs_im_le_norm _).trans hnorm_h
        calc ‖φ q₁ - φ q₀‖
            ≤ (max C_φ 0 * M_r) * ‖q₁ - q₀‖ := hlip
          _ ≤ (max C_φ 0 * M_r) * (max C_h 0 * ‖z'‖ ^ (d + 1)) :=
              mul_le_mul_of_nonneg_left hq_dist (by positivity)
          _ = K * ‖z'‖ ^ (d + 2) := by
              dsimp only [K, M_r]
              rw [pow_succ]
              ring
          _ = K * ‖‖z'‖ ^ (d + 2)‖ := by
              rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg z') _)]
      refine ⟨H_next, Q_next, hH_next_an, hH_next0, hH_nextd, ?_, ?_⟩
      · intro j hj
        rw [Finset.mem_Icc] at hj
        by_cases hjd : j = d + 1
        · subst hjd
          simp only [Q_next, ite_true]
          exact ⟨isPluriharmonicFreeBivarPoly_pfPartPoly P,
            fun a ha ↦ hP_deg a (support_pfPartPoly_subset P ha),
            fun hm0 a ha ↦ hP_only hm0 a (support_pfPartPoly_subset P ha)⟩
        · simp only [Q_next, ite_false, hjd]
          exact hQ_d j (Finset.mem_Icc.mpr ⟨hj.1, by omega⟩)
      · have hsum_next : ∀ z', ∑ j ∈ Finset.Icc 2 (d + 1),
            hermitianPart (Q_next j) (tangEmbed m z') =
            R_d z' + hermitianPart Q_new (tangEmbed m z') := fun z' ↦ by
          have hsplit_Icc : Finset.Icc 2 (d + 1) = insert (d + 1) (Finset.Icc 2 d) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit_Icc, Finset.sum_insert (by simp), add_comm]
          congr 1
          · refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hne : j ≠ d + 1 := by
              rw [Finset.mem_Icc] at hj; omega
            simp [Q_next, hne]
          · simp [Q_next]
        have hident : (fun z' ↦ shearedGraph φ H_next (0, z') -
            ∑ j ∈ Finset.Icc 2 (d + 1), hermitianPart (Q_next j) (tangEmbed m z')) =
            fun z' ↦ (φ (-(H_d z' + h_new z').im, z') - φ (-(H_d z').im, z')) +
              (E_d z' - p_E (d + 1) (fun _ ↦ z')) := funext fun z' ↦ by
          rw [hsum_next z', hsplit z']
          simp only [shearedGraph, H_next, E_d, Complex.add_re, zero_sub]
          ring
        rw [hident]
        exact hΔ_O.add hEd_rem

end HoloShearElimSec


end

end Complex
