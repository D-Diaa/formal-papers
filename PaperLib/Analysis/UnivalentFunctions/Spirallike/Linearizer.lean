module

public import PaperLib.Analysis.UnivalentFunctions.Spirallike.Basic
public import Mathlib.Analysis.Complex.HasPrimitives

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.UpperHalfPlane.Primitive

/-!
# Spirallike Semigroups, Disc and Half-Plane ODE Linearizers, and Witnesses

This module constructs continuous one-parameter holomorphic semigroups from $\psi$-spirallike maps,
solves the linearizer ODEs on the unit disc `Metric.ball (0 : ℂ) 1` and the upper half-plane
`UpperHalfPlane.upperHalfPlaneSet`, and records positive and negative benchmark witnesses:

1. **Spirallike semigroups (`Complex.spirallikeSemigroup`)**:
   $\varphi_t(z) = f^{-1}(\exp(-c e^{i\psi} t) f(z))$ for $c \ge 0$ and $\psi$-spirallike $f$,
   proved to form a continuous one-parameter holomorphic semigroup on $B(0, 1)$ with explicit ODE
   and infinitesimal generator $c e^{i\psi} f(z) / f'(z)$.
2. **Disc linearizers (`Complex.spirallikeLinearizer`)**:
   explicit wedge-integral linearizer solving $z h'(z) = q(z) h(z)$ with $h(0) = 0, h'(0) = 1$,
   proved $\psi$-spirallike whenever $\mathrm{Re}(e^{-i\psi} q(z)) > 0$.
3. **Upper half-plane linearizers (`Complex.uhpSpirallikeLinearizer`)**:
   explicit wedge-integral linearizer solving $(z - \beta) h'(z) = r(z) h(z)$ on
   `UpperHalfPlane.upperHalfPlaneSet`, proved $\psi$-spirallike wrt $\beta$ whenever
   $\mathrm{Im}(e^{-i\psi} (z - \overline{\beta}) r(z)) > 0$.
4. **Witnesses**:
   positive witnesses (`id`, `koebeFun`) and negative counterexamples (`z^2`, `exp(3z) - 1`
   separating univalence from starlikeness, and the horizontal strip separating `0`-starlikeness
   from `(π/4)`-spirallikeness).

## Main declarations

* `Complex.spirallikeSemigroup`, `Complex.differentiableOn_spirallikeSemigroup`,
  `Complex.mapsTo_spirallikeSemigroup`, `Complex.tendstoLocallyUniformlyOn_spirallikeSemigroup`,
  `Complex.hasDerivAt_spirallikeSemigroup`, `Complex.hasDerivWithinAt_spirallikeSemigroup`,
  `Complex.tendsto_spirallikeSemigroup_generator`
* `Complex.spirallikeLinearizer`, `Complex.isSpirallikeOnDisc_spirallikeLinearizer`
* `Complex.uhpSpirallikeLinearizer`, `Complex.isSpirallikeOnUHP_uhpSpirallikeLinearizer`
* `Complex.isSpirallikeOnDisc_id`, `Complex.isSpirallikeOnDisc_koebeFun`,
  `Complex.not_isSpirallikeOnDisc_sq`, `Complex.not_isSpirallikeOnDisc_zero_exp_three_sub_one`,
  `Complex.not_isSpirallikeDomain_strip`
-/

@[expose] public section

open Filter Metric Set Topology UpperHalfPlane
open scoped ComplexConjugate NNReal

namespace Complex

/-! ### Section 1: Spirallike Semigroups on the Unit Disc -/

section SpirallikeSemigroups

/-- The continuous one-parameter holomorphic semigroup `t ↦ φ_t` induced by a `ψ`-spirallike
function `f` on `Metric.ball 0 1` with radial contraction rate `c ≥ 0`:
`φ_t(z) = f⁻¹(exp (-c * exp (ψ * I) * t) * f z)`. -/
noncomputable def spirallikeSemigroup (ψ c : ℝ) (f : ℂ → ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  Function.invFunOn f (Metric.ball 0 1)
    (Complex.exp (-((c : ℂ) * Complex.exp ((ψ : ℂ) * I)) * (t : ℂ)) * f z)

/-- Definitional formula for `Complex.spirallikeSemigroup`. -/
theorem spirallikeSemigroup_def (ψ c : ℝ) (f : ℂ → ℂ) (t : ℝ) (z : ℂ) :
    spirallikeSemigroup ψ c f t z =
      Function.invFunOn f (Metric.ball 0 1)
        (Complex.exp (-((c : ℂ) * Complex.exp ((ψ : ℂ) * I)) * (t : ℂ)) * f z) := rfl

/-- Origin-fixing evaluation `spirallikeSemigroup ψ c f t 0 = 0` on `Metric.ball 0 1`. -/
theorem spirallikeSemigroup_zero_right {ψ c : ℝ} {f : ℂ → ℂ} (hf : IsSpirallikeOnDisc ψ f)
    (t : ℝ) : spirallikeSemigroup ψ c f t 0 = 0 := by
  rw [spirallikeSemigroup_def, hf.map_zero, mul_zero]
  have hinv0 := hf.injOn.leftInvOn_invFunOn (mem_ball_self one_pos)
  rwa [hf.map_zero] at hinv0

/-- Identity evaluation `spirallikeSemigroup ψ c f 0 z = z` on `Metric.ball 0 1`. -/
theorem spirallikeSemigroup_zero_left {ψ c : ℝ} {f : ℂ → ℂ} (hf : IsSpirallikeOnDisc ψ f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : spirallikeSemigroup ψ c f 0 z = z := by
  rw [spirallikeSemigroup_def, ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  exact hf.injOn.leftInvOn_invFunOn hz

/-- Forward disc invariance for `Complex.spirallikeSemigroup`. -/
theorem spirallikeSemigroup_mem_ball {ψ c : ℝ} (hc : 0 ≤ c) {f : ℂ → ℂ}
    (hf : IsSpirallikeOnDisc ψ f) {t : ℝ} (ht : 0 ≤ t) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    spirallikeSemigroup ψ c f t z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [spirallikeSemigroup_def]
  refine Function.invFunOn_mem ?_
  have hct : 0 ≤ c * t := mul_nonneg hc ht
  have heq : -((c : ℂ) * Complex.exp ((ψ : ℂ) * I)) * (t : ℂ) =
      -Complex.exp ((ψ : ℂ) * I) * ((c * t : ℝ) : ℂ) := by push_cast; ring
  rw [heq, mul_comm]
  exact hf.isSpirallikeDomain.spiral_mem (mem_image_of_mem f hz) hct

/-- Linearization identity `f (spirallikeSemigroup ψ c f t z) = exp (-c * exp (ψ * I) * t) * f z`.
-/
theorem apply_spirallikeSemigroup {ψ c : ℝ} (hc : 0 ≤ c) {f : ℂ → ℂ}
    (hf : IsSpirallikeOnDisc ψ f) {t : ℝ} (ht : 0 ≤ t) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    f (spirallikeSemigroup ψ c f t z) =
      Complex.exp (-((c : ℂ) * Complex.exp ((ψ : ℂ) * I)) * (t : ℂ)) * f z := by
  rw [spirallikeSemigroup_def]
  have hct : 0 ≤ c * t := mul_nonneg hc ht
  have heq : -((c : ℂ) * Complex.exp ((ψ : ℂ) * I)) * (t : ℂ) =
      -Complex.exp ((ψ : ℂ) * I) * ((c * t : ℝ) : ℂ) := by push_cast; ring
  refine Function.invFunOn_eq ?_
  rw [heq, mul_comm]
  exact hf.isSpirallikeDomain.spiral_mem (mem_image_of_mem f hz) hct

/-- Semigroup additivity law for `Complex.spirallikeSemigroup`. -/
theorem spirallikeSemigroup_add {ψ c : ℝ} (hc : 0 ≤ c) {f : ℂ → ℂ}
    (hf : IsSpirallikeOnDisc ψ f) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    spirallikeSemigroup ψ c f (t + s) z =
      spirallikeSemigroup ψ c f t (spirallikeSemigroup ψ c f s z) := by
  apply hf.injOn (spirallikeSemigroup_mem_ball hc hf (add_nonneg ht hs) hz)
    (spirallikeSemigroup_mem_ball hc hf ht (spirallikeSemigroup_mem_ball hc hf hs hz))
  rw [apply_spirallikeSemigroup hc hf (add_nonneg ht hs) hz,
    apply_spirallikeSemigroup hc hf ht (spirallikeSemigroup_mem_ball hc hf hs hz),
    apply_spirallikeSemigroup hc hf hs hz, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Holomorphicity of `Complex.spirallikeSemigroup ψ c f t` on `Metric.ball 0 1` for `t ≥ 0`. -/
theorem differentiableOn_spirallikeSemigroup {ψ c : ℝ} (hc : 0 ≤ c) {f : ℂ → ℂ}
    (hf : IsSpirallikeOnDisc ψ f) {t : ℝ} (ht : 0 ≤ t) :
    DifferentiableOn ℂ (spirallikeSemigroup ψ c f t) (Metric.ball 0 1) := by
  have hinv_diff : DifferentiableOn ℂ (Function.invFunOn f (Metric.ball 0 1))
      (f '' Metric.ball 0 1) := hf.differentiableOn.invFunOn isOpen_ball hf.injOn
  refine hinv_diff.comp (hf.differentiableOn.const_mul _) fun z hz ↦ ?_
  have heq : -((c : ℂ) * Complex.exp ((ψ : ℂ) * I)) * (t : ℂ) =
      -Complex.exp ((ψ : ℂ) * I) * ((c * t : ℝ) : ℂ) := by push_cast; ring
  rw [heq, mul_comm]
  exact hf.isSpirallikeDomain.spiral_mem (mem_image_of_mem f hz) (mul_nonneg hc ht)

/-- Forward self-mapping `Set.MapsTo (spirallikeSemigroup ψ c f t) (ball 0 1) (ball 0 1)`. -/
theorem mapsTo_spirallikeSemigroup {ψ c : ℝ} (hc : 0 ≤ c) {f : ℂ → ℂ}
    (hf : IsSpirallikeOnDisc ψ f) {t : ℝ} (ht : 0 ≤ t) :
    Set.MapsTo (spirallikeSemigroup ψ c f t) (Metric.ball 0 1) (Metric.ball 0 1) :=
  fun _ hz ↦ spirallikeSemigroup_mem_ball hc hf ht hz

/-- Locally uniform convergence of `spirallikeSemigroup ψ c f t` to `id` on `Metric.ball 0 1`
as `t → 0⁺`. -/
theorem tendstoLocallyUniformlyOn_spirallikeSemigroup {ψ c : ℝ} (_hc : 0 ≤ c) {f : ℂ → ℂ}
    (hf : IsSpirallikeOnDisc ψ f) :
    TendstoLocallyUniformlyOn (spirallikeSemigroup ψ c f) id (𝓝[≥] 0) (Metric.ball 0 1) := by
  have hinv_diff : DifferentiableOn ℂ (Function.invFunOn f (Metric.ball 0 1))
      (f '' Metric.ball 0 1) := hf.differentiableOn.invFunOn isOpen_ball hf.injOn
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
  intro K hK_sub hKc
  by_cases hKne : K.Nonempty
  · let S_f : Set ℂ := f '' K
    let U : Set ℂ := f '' Metric.ball 0 1
    have hSf_sub : S_f ⊆ U := Set.image_mono hK_sub
    have hSf_cpt : IsCompact S_f := hKc.image_of_continuousOn
      (hf.differentiableOn.continuousOn.mono hK_sub)
    obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ :=
      hSf_cpt.exists_cthickening_subset_open hf.isSpirallikeDomain.isOpen hSf_sub
    obtain ⟨δ₂, hδ₂_pos, hδ₂_cpt⟩ := hSf_cpt.exists_isCompact_cthickening
    let δ : ℝ := min δ₁ δ₂
    have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
    let C : Set ℂ := Metric.cthickening δ S_f
    have hC_sub : C ⊆ U := (Metric.cthickening_mono (min_le_left δ₁ δ₂) S_f).trans hδ₁_sub
    have hC_cpt : IsCompact C := hδ₂_cpt.of_isClosed_subset Metric.isClosed_cthickening
      (Metric.cthickening_mono (min_le_right δ₁ δ₂) S_f)
    have huc : UniformContinuousOn (Function.invFunOn f (Metric.ball 0 1)) C :=
      hC_cpt.uniformContinuousOn_of_continuous (hinv_diff.continuousOn.mono hC_sub)
    obtain ⟨M, hM⟩ := hSf_cpt.exists_bound_of_continuousOn continuousOn_id
    let M' : ℝ := max M 1
    have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    let a : ℝ → ℂ := fun t ↦ Complex.exp (-((c : ℂ) * Complex.exp ((ψ : ℂ) * I)) * (t : ℂ))
    have ha_lim : Tendsto (fun t : ℝ ↦ ‖a t - 1‖) (𝓝[≥] 0) (𝓝 0) := by
      have hc_a : Continuous (fun t : ℝ ↦ ‖a t - 1‖) := by fun_prop
      simpa [a] using (hc_a.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
    let ρ : ℝ := min η δ
    have hρ_pos : 0 < ρ := lt_min hη_pos hδ_pos
    filter_upwards [ha_lim.eventually (gt_mem_nhds (div_pos hρ_pos hM'_pos))] with t ht z hzK
    have hfz_mem : f z ∈ S_f := mem_image_of_mem f hzK
    have hdist_w : dist (a t * f z) (f z) < ρ := by
      rw [dist_eq_norm, show a t * f z - f z = (a t - 1) * f z by ring, norm_mul]
      have hfz_le : ‖f z‖ ≤ M' :=
        le_trans (by simpa using hM (f z) hfz_mem) (le_max_left M 1)
      calc ‖a t - 1‖ * ‖f z‖ ≤ ‖a t - 1‖ * M' :=
            mul_le_mul_of_nonneg_left hfz_le (norm_nonneg _)
        _ < (ρ / M') * M' := mul_lt_mul_of_pos_right ht hM'_pos
        _ = ρ := div_mul_cancel₀ ρ hM'_pos.ne'
    have hat_mem : a t * f z ∈ C := Metric.thickening_subset_cthickening δ S_f
      (Metric.mem_thickening_iff.mpr ⟨f z, hfz_mem, hdist_w.trans_le (min_le_right η δ)⟩)
    have hf_inv_z : Function.invFunOn f (Metric.ball 0 1) (f z) = z :=
      hf.injOn.leftInvOn_invFunOn (hK_sub hzK)
    rw [dist_comm]
    change dist (spirallikeSemigroup ψ c f t z) z < ε
    rw [spirallikeSemigroup_def]
    conv_lhs => arg 2; rw [← hf_inv_z]
    exact hη (a t * f z) hat_mem (f z) (Metric.self_subset_cthickening S_f hfz_mem)
      (hdist_w.trans_le (min_le_left η δ))
  · rw [not_nonempty_iff_eq_empty.mp hKne]; exact tendstoUniformlyOn_empty

/-- Trajectory ODE for `Complex.spirallikeSemigroup`: when `0 ≤ c` and `IsSpirallikeOnDisc ψ f`,
`t ↦ spirallikeSemigroup ψ c f t z` solves `φ'(t) = -c * exp (ψ * I) * (f (φ t) / deriv f (φ t))`
for all `t ≥ 0`. -/
theorem hasDerivAt_spirallikeSemigroup {ψ c : ℝ} (hc : 0 ≤ c) {f : ℂ → ℂ}
    (hf : IsSpirallikeOnDisc ψ f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) {t : ℝ}
    (ht : 0 ≤ t) :
    HasDerivAt (fun s : ℝ ↦ spirallikeSemigroup ψ c f s z)
      (-((c : ℂ) * Complex.exp ((ψ : ℂ) * I) *
        (f (spirallikeSemigroup ψ c f t z) / deriv f (spirallikeSemigroup ψ c f t z)))) t := by
  let invf := Function.invFunOn f (Metric.ball 0 1)
  let cψ : ℂ := (c : ℂ) * Complex.exp ((ψ : ℂ) * I)
  have hwt_mem : spirallikeSemigroup ψ c f t z ∈ Metric.ball (0 : ℂ) 1 :=
    spirallikeSemigroup_mem_ball hc hf ht hz
  have hft : f (spirallikeSemigroup ψ c f t z) = Complex.exp (-cψ * (t : ℂ)) * f z :=
    apply_spirallikeSemigroup hc hf ht hz
  have hinv_at : HasDerivAt invf (deriv f (spirallikeSemigroup ψ c f t z))⁻¹
      (Complex.exp (-cψ * (t : ℂ)) * f z) := by
    rw [← hft]
    exact TauCeti.hasDerivAt_invFunOn hf.differentiableOn isOpen_ball hf.injOn hwt_mem
  have hexp_at : HasDerivAt (fun s : ℝ ↦ Complex.exp (-cψ * (s : ℂ)) * f z)
      (-cψ * (Complex.exp (-cψ * (t : ℂ)) * f z)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ Complex.exp (-cψ * (s : ℂ)))
        (Complex.exp (-cψ * (t : ℂ)) * (-cψ)) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.const_mul (-cψ)).cexp
    exact (h1.mul_const (f z)).congr_deriv (by ring)
  refine (hinv_at.scomp t hexp_at).congr_deriv ?_
  rw [smul_eq_mul, ← hft]
  dsimp only [cψ]
  ring

/-- Right-sided trajectory derivative for `Complex.spirallikeSemigroup` on `Set.Ici 0`. -/
theorem hasDerivWithinAt_spirallikeSemigroup {ψ c : ℝ} (hc : 0 ≤ c) {f : ℂ → ℂ}
    (hf : IsSpirallikeOnDisc ψ f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) {t : ℝ}
    (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s : ℝ ↦ spirallikeSemigroup ψ c f s z)
      (-((c : ℂ) * Complex.exp ((ψ : ℂ) * I) *
        (f (spirallikeSemigroup ψ c f t z) / deriv f (spirallikeSemigroup ψ c f t z))))
      (Set.Ici 0) t :=
  (hasDerivAt_spirallikeSemigroup hc hf hz ht).hasDerivWithinAt

/-- Infinitesimal generator limit for `Complex.spirallikeSemigroup` at `t → 0⁺`:
`(t : ℂ)⁻¹ * (z - spirallikeSemigroup ψ c f t z) → c * exp (ψ * I) * (f z / deriv f z)`. -/
theorem tendsto_spirallikeSemigroup_generator {ψ c : ℝ} (hc : 0 ≤ c) {f : ℂ → ℂ}
    (hf : IsSpirallikeOnDisc ψ f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Filter.Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ * (z - spirallikeSemigroup ψ c f t z))
      (𝓝[>] 0)
      (𝓝 ((c : ℂ) * Complex.exp ((ψ : ℂ) * I) * (f z / deriv f z))) := by
  have hd0 := hasDerivWithinAt_spirallikeSemigroup hc hf hz (le_refl 0)
  rw [spirallikeSemigroup_zero_left hf hz] at hd0
  have hsl := ((hasDerivWithinAt_iff_tendsto_slope.mp hd0).mono_left
    (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) (t := Ici 0 \ {0}) fun _ ht ↦ ⟨ht.le, ht.ne'⟩)).neg
  simp only [neg_neg] at hsl
  refine hsl.congr' (eventually_nhdsWithin_of_forall fun _ _ ↦ ?_)
  simp only [slope_def_module, sub_zero, spirallikeSemigroup_zero_left hf hz, Complex.real_smul,
    ofReal_inv]
  ring

end SpirallikeSemigroups

/-! ### Section 2: Disc and Upper Half-Plane ODE Linearizers -/

section Linearizers

/-- The disc spirallike linearizer `h(z) = z * exp (∫_0^z dslope q 0)` solving `z h'(z) = q(z) h(z)`
on `Metric.ball 0 1` with `h(0) = 0` and `h'(0) = 1` whenever `q` is holomorphic on `ball 0 1` and
`q 0 = 1`. -/
noncomputable def spirallikeLinearizer (q : ℂ → ℂ) (z : ℂ) : ℂ :=
  z * Complex.exp (Complex.wedgeIntegral 0 z (dslope q 0))

/-- Definitional formula for `Complex.spirallikeLinearizer`. -/
theorem spirallikeLinearizer_def (q : ℂ → ℂ) (z : ℂ) :
    spirallikeLinearizer q z = z * Complex.exp (Complex.wedgeIntegral 0 z (dslope q 0)) := rfl

@[simp, grind =]
theorem spirallikeLinearizer_zero (q : ℂ → ℂ) : spirallikeLinearizer q 0 = 0 := by
  simp [spirallikeLinearizer_def]

/-- Complex derivative of `Complex.spirallikeLinearizer q` at `z ∈ Metric.ball 0 1`. -/
theorem hasDerivAt_spirallikeLinearizer {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q (Metric.ball 0 1))
    (hq0 : q 0 = 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (spirallikeLinearizer q)
      (q z * Complex.exp (Complex.wedgeIntegral 0 z (dslope q 0))) z := by
  have hd_q : DifferentiableOn ℂ (dslope q 0) (Metric.ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hq
  have hd : HasDerivAt (spirallikeLinearizer q) _ z :=
    (hasDerivAt_id z).mul (hd_q.isConservativeOn.hasDerivAt_wedgeIntegral hd_q.continuousOn hz).cexp
  refine hd.congr_deriv ?_
  have hslope := sub_smul_dslope q 0 z
  rw [sub_zero, smul_eq_mul, hq0] at hslope
  rw [← show 1 + z * dslope q 0 z = q z by linear_combination hslope]
  simp only [id_eq]; ring

/-- Holomorphicity of `Complex.spirallikeLinearizer q` on `Metric.ball 0 1`. -/
theorem differentiableOn_spirallikeLinearizer {q : ℂ → ℂ}
    (hq : DifferentiableOn ℂ q (Metric.ball 0 1)) (hq0 : q 0 = 1) :
    DifferentiableOn ℂ (spirallikeLinearizer q) (Metric.ball 0 1) := fun _ hz ↦
  (hasDerivAt_spirallikeLinearizer hq hq0 hz).differentiableAt.differentiableWithinAt

/-- Normalization `deriv (spirallikeLinearizer q) 0 = 1`. -/
theorem deriv_spirallikeLinearizer_zero {q : ℂ → ℂ}
    (hq : DifferentiableOn ℂ q (Metric.ball 0 1)) (hq0 : q 0 = 1) :
    deriv (spirallikeLinearizer q) 0 = 1 := by
  rw [(hasDerivAt_spirallikeLinearizer hq hq0 (mem_ball_self one_pos)).deriv, hq0,
    show Complex.wedgeIntegral 0 0 (dslope q 0) = 0 by simp [Complex.wedgeIntegral],
    Complex.exp_zero, mul_one]

/-- Zero characterization `spirallikeLinearizer q z = 0 ↔ z = 0`. -/
theorem spirallikeLinearizer_eq_zero_iff (q : ℂ → ℂ) (z : ℂ) :
    spirallikeLinearizer q z = 0 ↔ z = 0 := by
  rw [spirallikeLinearizer_def, mul_eq_zero, or_iff_left (Complex.exp_ne_zero _)]

/-- Linearizer ODE `z * h'(z) = q(z) * h(z)` for `Complex.spirallikeLinearizer`. -/
theorem mul_deriv_spirallikeLinearizer_eq {q : ℂ → ℂ}
    (hq : DifferentiableOn ℂ q (Metric.ball 0 1)) (hq0 : q 0 = 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    z * deriv (spirallikeLinearizer q) z = q z * spirallikeLinearizer q z := by
  rw [(hasDerivAt_spirallikeLinearizer hq hq0 hz).deriv, spirallikeLinearizer_def]
  ring

/-- Every holomorphic `q : ℂ → ℂ` on `Metric.ball 0 1` with `q 0 = 1` and
`0 < (exp (-ψ * I) * q z).re` (`ψ ∈ (-π / 2, π / 2)`) generates a univalent `ψ`-spirallike
function `Complex.spirallikeLinearizer q` on `Metric.ball 0 1`. -/
theorem isSpirallikeOnDisc_spirallikeLinearizer {ψ : ℝ}
    (hψ : ψ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) {q : ℂ → ℂ}
    (hq : DifferentiableOn ℂ q (Metric.ball 0 1)) (hq0 : q 0 = 1)
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (Complex.exp (-((ψ : ℂ) * I)) * q z).re) :
    IsSpirallikeOnDisc ψ (spirallikeLinearizer q) := by
  have hf_diff := differentiableOn_spirallikeLinearizer hq hq0
  have hf0' : deriv (spirallikeLinearizer q) 0 ≠ 0 := by
    rw [deriv_spirallikeLinearizer_zero hq hq0]; exact one_ne_zero
  have hf0 : ∀ z ∈ Metric.ball (0 : ℂ) 1, spirallikeLinearizer q z = 0 ↔ z = 0 := fun z _ ↦
    spirallikeLinearizer_eq_zero_iff q z
  rw [isSpirallikeOnDisc_iff_ne_zero hψ hf_diff hf0' hf0]
  intro z hz
  have hmul : z * deriv (spirallikeLinearizer q) z / spirallikeLinearizer q z = q z := by
    rw [mul_deriv_spirallikeLinearizer_eq hq hq0 hz.1,
      mul_div_cancel_right₀ _ ((spirallikeLinearizer_eq_zero_iff q z).not.mpr hz.2)]
  rw [hmul]
  exact hre z hz.1

/-- The upper half-plane spirallike linearizer
`h(z) = (z - β) * exp (∫_β^z dslope r β)` solving `(z - β) h'(z) = r(z) h(z)` on
`upperHalfPlaneSet` with `h(β) = 0` and `h'(β) = 1` whenever `0 < β.im`, `r` is holomorphic on
`upperHalfPlaneSet`, and `r β = 1`. -/
noncomputable def uhpSpirallikeLinearizer (β : ℂ) (r : ℂ → ℂ) (z : ℂ) : ℂ :=
  (z - β) * Complex.exp (Complex.wedgeIntegral β z (dslope r β))

/-- Definitional formula for `Complex.uhpSpirallikeLinearizer`. -/
theorem uhpSpirallikeLinearizer_def (β : ℂ) (r : ℂ → ℂ) (z : ℂ) :
    uhpSpirallikeLinearizer β r z =
      (z - β) * Complex.exp (Complex.wedgeIntegral β z (dslope r β)) := rfl

@[simp, grind =]
theorem uhpSpirallikeLinearizer_beta (β : ℂ) (r : ℂ → ℂ) :
    uhpSpirallikeLinearizer β r β = 0 := by
  simp [uhpSpirallikeLinearizer_def]

/-- Complex derivative of `Complex.uhpSpirallikeLinearizer β r` at `z ∈ upperHalfPlaneSet`. -/
theorem hasDerivAt_uhpSpirallikeLinearizer {β : ℂ} (hβ : 0 < β.im) {r : ℂ → ℂ}
    (hr : DifferentiableOn ℂ r upperHalfPlaneSet) (hrβ : r β = 1) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) :
    HasDerivAt (uhpSpirallikeLinearizer β r)
      (r z * Complex.exp (Complex.wedgeIntegral β z (dslope r β))) z := by
  have hd_r : DifferentiableOn ℂ (dslope r β) upperHalfPlaneSet :=
    (Complex.differentiableOn_dslope (isOpen_upperHalfPlaneSet.mem_nhds hβ)).mpr hr
  have hw := (hd_r.hasDerivAt_wedgeIntegral_upperHalfPlane ⟨β, hβ⟩ hz).cexp
  have hlin : HasDerivAt (fun w : ℂ ↦ w - β) 1 z := by
    simpa using (hasDerivAt_id z).sub_const β
  have hd : HasDerivAt (uhpSpirallikeLinearizer β r) _ z := hlin.mul hw
  refine hd.congr_deriv ?_
  have hslope := sub_smul_dslope r β z
  rw [smul_eq_mul, hrβ] at hslope
  rw [← show 1 + (z - β) * dslope r β z = r z by linear_combination hslope]
  ring

/-- Holomorphicity of `Complex.uhpSpirallikeLinearizer β r` on `upperHalfPlaneSet`. -/
theorem differentiableOn_uhpSpirallikeLinearizer {β : ℂ} (hβ : 0 < β.im) {r : ℂ → ℂ}
    (hr : DifferentiableOn ℂ r upperHalfPlaneSet) (hrβ : r β = 1) :
    DifferentiableOn ℂ (uhpSpirallikeLinearizer β r) upperHalfPlaneSet := fun _ hz ↦
  (hasDerivAt_uhpSpirallikeLinearizer hβ hr hrβ hz).differentiableAt.differentiableWithinAt

/-- Normalization `deriv (uhpSpirallikeLinearizer β r) β = 1`. -/
theorem deriv_uhpSpirallikeLinearizer_beta {β : ℂ} (hβ : 0 < β.im) {r : ℂ → ℂ}
    (hr : DifferentiableOn ℂ r upperHalfPlaneSet) (hrβ : r β = 1) :
    deriv (uhpSpirallikeLinearizer β r) β = 1 := by
  rw [(hasDerivAt_uhpSpirallikeLinearizer hβ hr hrβ hβ).deriv, hrβ,
    show Complex.wedgeIntegral β β (dslope r β) = 0 by simp [Complex.wedgeIntegral],
    Complex.exp_zero, mul_one]

/-- Zero characterization `uhpSpirallikeLinearizer β r z = 0 ↔ z = β`. -/
theorem uhpSpirallikeLinearizer_eq_zero_iff (β : ℂ) (r : ℂ → ℂ) (z : ℂ) :
    uhpSpirallikeLinearizer β r z = 0 ↔ z = β := by
  rw [uhpSpirallikeLinearizer_def, mul_eq_zero, or_iff_left (Complex.exp_ne_zero _), sub_eq_zero]

/-- Linearizer ODE `(z - β) * h'(z) = r(z) * h(z)` on `upperHalfPlaneSet`. -/
theorem sub_mul_deriv_uhpSpirallikeLinearizer_eq {β : ℂ} (hβ : 0 < β.im) {r : ℂ → ℂ}
    (hr : DifferentiableOn ℂ r upperHalfPlaneSet) (hrβ : r β = 1) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) :
    (z - β) * deriv (uhpSpirallikeLinearizer β r) z = r z * uhpSpirallikeLinearizer β r z := by
  rw [(hasDerivAt_uhpSpirallikeLinearizer hβ hr hrβ hz).deriv, uhpSpirallikeLinearizer_def]
  ring

/-- Every holomorphic `r : ℂ → ℂ` on `upperHalfPlaneSet` with `r β = 1` (`0 < β.im`) and
`0 < (exp (-ψ * I) * ((z - conj β) * r z)).im` (`ψ ∈ (-π / 2, π / 2)`) generates a univalent
`ψ`-spirallike function `Complex.uhpSpirallikeLinearizer β r` on `upperHalfPlaneSet`. -/
theorem isSpirallikeOnUHP_uhpSpirallikeLinearizer {ψ : ℝ}
    (hψ : ψ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) {β : ℂ} (hβ : 0 < β.im) {r : ℂ → ℂ}
    (hr : DifferentiableOn ℂ r upperHalfPlaneSet) (hrβ : r β = 1)
    (him : ∀ z ∈ upperHalfPlaneSet,
      0 < (Complex.exp (-((ψ : ℂ) * I)) * ((z - starRingEnd ℂ β) * r z)).im) :
    IsSpirallikeOnUHP ψ β (uhpSpirallikeLinearizer β r) := by
  have hf_diff := differentiableOn_uhpSpirallikeLinearizer hβ hr hrβ
  have hfβ' : deriv (uhpSpirallikeLinearizer β r) β ≠ 0 := by
    rw [deriv_uhpSpirallikeLinearizer_beta hβ hr hrβ]; exact one_ne_zero
  have hfβ : ∀ z ∈ upperHalfPlaneSet, uhpSpirallikeLinearizer β r z = 0 ↔ z = β := fun z _ ↦
    uhpSpirallikeLinearizer_eq_zero_iff β r z
  rw [isSpirallikeOnUHP_iff_ne_beta hψ hβ hf_diff hfβ' hfβ]
  intro z hz
  have hmul : (z - β) * (z - starRingEnd ℂ β) * deriv (uhpSpirallikeLinearizer β r) z /
      uhpSpirallikeLinearizer β r z = (z - starRingEnd ℂ β) * r z := by
    have hne := (uhpSpirallikeLinearizer_eq_zero_iff β r z).not.mpr hz.2
    calc (z - β) * (z - starRingEnd ℂ β) * deriv (uhpSpirallikeLinearizer β r) z /
          uhpSpirallikeLinearizer β r z
        = ((z - starRingEnd ℂ β) * ((z - β) * deriv (uhpSpirallikeLinearizer β r) z)) /
            uhpSpirallikeLinearizer β r z := by ring
      _ = ((z - starRingEnd ℂ β) * (r z * uhpSpirallikeLinearizer β r z)) /
            uhpSpirallikeLinearizer β r z := by
          rw [sub_mul_deriv_uhpSpirallikeLinearizer_eq hβ hr hrβ hz.1]
      _ = (z - starRingEnd ℂ β) * r z := by
          rw [← mul_assoc, mul_div_cancel_right₀ _ hne]
  rw [hmul]
  exact him z hz.1

end Linearizers

/-! ### Section 3: Positive and Negative Benchmark Witnesses -/

section Witnesses

/-- Positive witness: `id` is `ψ`-spirallike on `Metric.ball 0 1` for every
`ψ ∈ (-π / 2, π / 2)`. -/
theorem isSpirallikeOnDisc_id {ψ : ℝ} (hψ : ψ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    IsSpirallikeOnDisc ψ id := by
  have hf0' : deriv (id : ℂ → ℂ) 0 ≠ 0 := by rw [deriv_id]; exact one_ne_zero
  rw [isSpirallikeOnDisc_iff_ne_zero hψ differentiableOn_id hf0' (fun _ _ ↦ Iff.rfl)]
  intro z hz
  rw [deriv_id, mul_one, id_eq, div_self hz.2, mul_one,
    show -((ψ : ℂ) * I) = ((-ψ : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  exact Real.cos_pos_of_mem_Ioo hψ

/-- Positive witness: the Koebe function `koebeFun` is `0`-spirallike (starlike) on
`Metric.ball 0 1`. -/
theorem isSpirallikeOnDisc_koebeFun : IsSpirallikeOnDisc 0 koebeFun := by
  have h1z : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ≠ 0 := fun z hz ↦
    (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz)).ne_zero
  have hd : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt koebeFun ((1 + z) / (1 - z) ^ 3) z := fun z hz ↦ by
    have hlin : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
      simpa using (hasDerivAt_id z).const_sub (1 : ℂ)
    have hpow := hlin.pow 2
    change HasDerivAt (fun w : ℂ ↦ (1 - w) ^ 2) (2 * (1 - z) ^ (2 - 1) * -1) z at hpow
    rw [koebeFun_def]
    refine ((hasDerivAt_id z).div hpow (pow_ne_zero 2 (h1z z hz))).congr_deriv ?_
    simp only [id_eq]; field_simp [h1z z hz]; ring
  have hf_diff : DifferentiableOn ℂ koebeFun (Metric.ball 0 1) := fun z hz ↦
    (hd z hz).differentiableAt.differentiableWithinAt
  have hf0' : deriv koebeFun 0 ≠ 0 := by
    rw [(hd 0 (mem_ball_self one_pos)).deriv]; norm_num
  have hf0 : ∀ z ∈ Metric.ball (0 : ℂ) 1, koebeFun z = 0 ↔ z = 0 := fun z hz ↦ by
    rw [koebeFun_apply, div_eq_zero_iff, pow_eq_zero_iff (by norm_num), or_iff_left (h1z z hz)]
  rw [isSpirallikeOnDisc_iff_ne_zero (by constructor <;> linarith [Real.pi_pos]) hf_diff hf0' hf0]
  intro z hz
  rw [(hd z hz.1).deriv, koebeFun_apply]
  have heq : Complex.exp (-(((0 : ℝ) : ℂ) * I)) * (z * ((1 + z) / (1 - z) ^ 3) /
      (z / (1 - z) ^ 2)) = cayleyCaratheodoryKernel z := by
    rw [ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul, cayleyCaratheodoryKernel_apply]
    have h1 := h1z z hz.1
    calc z * ((1 + z) / (1 - z) ^ 3) / (z / (1 - z) ^ 2)
        = z * ((1 + z) / (1 - z) ^ 3) * (1 - z) ^ 2 / z := div_div_eq_mul_div _ _ _
      _ = (z * (1 + z) * (1 - z) ^ 2 / (1 - z) ^ 3) / z := by
          rw [mul_div_assoc', div_mul_eq_mul_div]
      _ = z * (1 + z) * (1 - z) ^ 2 / ((1 - z) ^ 3 * z) := div_div _ _ _
      _ = (1 + z) * ((1 - z) ^ 2 * z) / ((1 - z) * ((1 - z) ^ 2 * z)) := by
          congr 1 <;> ring
      _ = (1 + z) / (1 - z) := mul_div_mul_right _ _ (mul_ne_zero (pow_ne_zero 2 h1) hz.2)
  rw [heq]
  exact isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos hz.1

/-- Negative witness: `z ↦ z ^ 2` is not `ψ`-spirallike on `Metric.ball 0 1` for any `ψ`. -/
theorem not_isSpirallikeOnDisc_sq (ψ : ℝ) : ¬ IsSpirallikeOnDisc ψ (fun z : ℂ ↦ z ^ 2) := by
  intro hsp
  have hhalf : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have hnhalf : -(1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have heq := hsp.injOn hhalf hnhalf (by norm_num)
  norm_num at heq

/-- Negative witness separating univalence from starlikeness: `z ↦ exp (3 * z) - 1` is entire,
injective on `Metric.ball 0 1`, and satisfies `f 0 = 0` and `f' 0 ≠ 0`, yet is not `0`-spirallike
(starlike) on `Metric.ball 0 1`. -/
theorem not_isSpirallikeOnDisc_zero_exp_three_sub_one :
    let f : ℂ → ℂ := fun z ↦ Complex.exp (3 * z) - 1
    DifferentiableOn ℂ f (Metric.ball 0 1) ∧ Set.InjOn f (Metric.ball 0 1) ∧
      f 0 = 0 ∧ deriv f 0 ≠ 0 ∧ ¬ IsSpirallikeOnDisc 0 f := by
  intro f
  have hf_at : ∀ z : ℂ, HasDerivAt f (3 * Complex.exp (3 * z)) z := fun z ↦ by
    have h : HasDerivAt (fun x : ℂ ↦ Complex.exp (3 * x) - 1)
        (Complex.exp (3 * z) * (3 * 1)) z :=
      (((hasDerivAt_id z).const_mul (3 : ℂ)).cexp).sub_const (1 : ℂ)
    exact h.congr_deriv (by ring)
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) := fun z _ ↦
    (hf_at z).differentiableAt.differentiableWithinAt
  have hinj : Set.InjOn f (Metric.ball 0 1) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    have hexp : Complex.exp (3 * z₁) = Complex.exp (3 * z₂) := sub_left_inj.mp heq
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have him1 : |z₁.im| < 1 := (abs_im_le_norm z₁).trans_lt (mem_ball_zero_iff.mp hz₁)
    have him2 : |z₂.im| < 1 := (abs_im_le_norm z₂).trans_lt (mem_ball_zero_iff.mp hz₂)
    have hkim : (k : ℝ) * (2 * Real.pi) = 3 * (z₁.im - z₂.im) := by
      have him := congrArg Complex.im hk
      simp only [add_im, mul_im, ofReal_re, ofReal_im, intCast_re, intCast_im, re_ofNat, im_ofNat,
        I_re, I_im, mul_zero, zero_mul, add_zero, mul_one] at him
      have hre2 : (2 * (Real.pi : ℂ)).re = 2 * Real.pi := by simp
      rw [hre2] at him
      linarith
    have hk0 : k = 0 := by
      by_contra hkne
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
      have h2 : 2 * Real.pi ≤ |(k : ℝ) * (2 * Real.pi)| := by
        rw [abs_mul, abs_of_pos Real.two_pi_pos]
        nlinarith [Real.pi_pos]
      have h3 : |3 * (z₁.im - z₂.im)| < 6 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        linarith [abs_sub z₁.im z₂.im]
      rw [hkim] at h2
      linarith [Real.pi_gt_three]
    subst hk0
    simp only [Int.cast_zero, zero_mul, add_zero] at hk
    exact mul_left_cancel₀ (by norm_num) hk
  have hf0 : f 0 = 0 := by simp [f]
  have hf0' : deriv f 0 ≠ 0 := by rw [(hf_at 0).deriv]; simp
  refine ⟨hf_diff, hinj, hf0, hf0', fun hsp ↦ ?_⟩
  have hf_zero_iff : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = 0 ↔ z = 0 := fun z hz ↦
    ⟨fun h ↦ hinj hz (mem_ball_self one_pos) (h.trans hf0.symm), fun h ↦ h ▸ hf0⟩
  have hchar := (isSpirallikeOnDisc_iff_ne_zero (by constructor <;> linarith [Real.pi_pos])
    hf_diff hf0' hf_zero_iff).mp hsp
  let z₀ : ℂ := (-1 / 6 : ℝ) + (59 / 60 : ℝ) * I
  have hz₀_mem : z₀ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg z₀), ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    simp only [z₀, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, sub_zero, add_im,
      mul_im, zero_mul, add_zero]
    norm_num
  have hz₀_ne : z₀ ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h
    simp [z₀] at this
  have hpos := hchar z₀ ⟨hz₀_mem, hz₀_ne⟩
  let θ : ℝ := 59 / 20
  have hw_eq : 3 * z₀ = (-1 / 2 : ℝ) + (θ : ℂ) * I := by
    apply Complex.ext <;> simp [z₀, θ] <;> ring
  have hden_ne : 1 - Complex.exp (-(3 * z₀)) ≠ 0 := fun h0 ↦ by
    have hnorm : ‖Complex.exp (-(3 * z₀))‖ = Real.exp (1 / 2) := by
      rw [Complex.norm_exp, hw_eq]
      simp; norm_num
    have h1 := congrArg norm (sub_eq_zero.mp h0)
    rw [norm_one, hnorm, eq_comm, Real.exp_eq_one_iff] at h1
    norm_num at h1
  have hexpr : Complex.exp (-(((0 : ℝ) : ℂ) * I)) * (z₀ * deriv f z₀ / f z₀) =
      (3 * z₀) / (1 - Complex.exp (-(3 * z₀))) := by
    rw [ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul, (hf_at z₀).deriv]
    dsimp only [f]
    have hfz_ne : Complex.exp (3 * z₀) - 1 ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hz₀_ne ((hf_zero_iff z₀ hz₀_mem).mp (sub_eq_zero.mpr h))
    have he1 : Complex.exp (3 * z₀) * (1 - Complex.exp (-(3 * z₀))) =
        Complex.exp (3 * z₀) - 1 := by
      rw [mul_sub, mul_one, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [div_eq_div_iff (mul_ne_zero hfz_ne one_ne_zero |>.imp fun h ↦ by simp_all) hden_ne]
    calc z₀ * (3 * Complex.exp (3 * z₀)) * (1 - Complex.exp (-(3 * z₀)))
        = 3 * z₀ * (Complex.exp (3 * z₀) * (1 - Complex.exp (-(3 * z₀)))) := by ring
      _ = 3 * z₀ * (Complex.exp (3 * z₀) - 1) := by rw [he1]
  rw [hexpr, Complex.div_re, ← add_div, div_pos_iff] at hpos
  have hnum_neg : ((3 * z₀).re * (1 - Complex.exp (-(3 * z₀))).re +
      (3 * z₀).im * (1 - Complex.exp (-(3 * z₀))).im) < 0 := by
    have hexp_split : -(3 * z₀) = ((1 / 2 : ℝ) : ℂ) + ((-θ : ℝ) : ℂ) * I := by
      rw [hw_eq]; push_cast; ring
    have hexp_val : Complex.exp (-(3 * z₀)) =
        ((Real.exp (1 / 2) : ℝ) : ℂ) * (((Real.cos θ : ℝ) : ℂ) - ((Real.sin θ : ℝ) : ℂ) * I) := by
      rw [hexp_split, Complex.exp_add, ← Complex.ofReal_exp (1 / 2), Complex.exp_ofReal_mul_I,
        Real.cos_neg, Real.sin_neg, ofReal_neg, neg_mul, sub_eq_add_neg]
    have hexp_re : (Complex.exp (-(3 * z₀))).re = Real.exp (1 / 2) * Real.cos θ := by
      rw [hexp_val]
      simp only [mul_re, sub_re, ofReal_re, ofReal_im, mul_im, I_re, I_im, sub_im, mul_zero,
        mul_one, zero_mul, sub_zero, add_zero]
    have hexp_im : (Complex.exp (-(3 * z₀))).im = -Real.exp (1 / 2) * Real.sin θ := by
      rw [hexp_val]
      simp only [mul_im, sub_re, sub_im, ofReal_re, ofReal_im, mul_re, I_re, I_im, mul_zero,
        mul_one, zero_mul, sub_zero, add_zero]
      ring
    have hnum_eq : (3 * z₀).re * (1 - Complex.exp (-(3 * z₀))).re +
        (3 * z₀).im * (1 - Complex.exp (-(3 * z₀))).im =
        -(1 / 2 : ℝ) + Real.exp (1 / 2) * ((1 / 2 : ℝ) * Real.cos θ + θ * Real.sin θ) := by
      rw [sub_re, one_re, sub_im, one_im, zero_sub, hexp_re, hexp_im, hw_eq]
      simp; ring
    rw [hnum_eq]
    set u : ℝ := Real.pi - θ
    have hu_pos : 0 < u := by dsimp [u, θ]; linarith [Real.pi_gt_three]
    have hu_lt : u < 1 / 5 := by dsimp [u, θ]; linarith [Real.pi_lt_d2]
    have hsin_lt : Real.sin θ < 1 / 5 := by
      rw [show θ = Real.pi - u by dsimp [u]; ring, Real.sin_pi_sub]
      exact (Real.sin_le hu_pos.le).trans_lt hu_lt
    have hcos_lt : Real.cos θ < -((86 : ℝ) / 100) := by
      rw [show θ = Real.pi - u by dsimp [u]; ring, Real.cos_pi_sub]
      have hu_pi6 : u < Real.pi / 6 := by linarith [Real.pi_gt_three]
      have hcos_anti := Real.strictAntiOn_cos ⟨hu_pos.le, by linarith [Real.pi_pos]⟩
        ⟨(div_pos Real.pi_pos (by norm_num)).le, by linarith [Real.pi_pos]⟩ hu_pi6
      rw [Real.cos_pi_div_six] at hcos_anti
      have hsq : (86 / 100 : ℝ) < √3 / 2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
      linarith
    have hcomb_lt : (1 / 2 : ℝ) * Real.cos θ + θ * Real.sin θ < 16 / 100 := by
      dsimp [θ]; nlinarith
    have hexp_half_lt : Real.exp (1 / 2) < 2 := by
      have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have hexp1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hexp_prod : Real.exp (1 / 2) * ((1 / 2 : ℝ) * Real.cos θ + θ * Real.sin θ) <
        2 * (16 / 100) := by
      have h1 : Real.exp (1 / 2) * ((1 / 2 : ℝ) * Real.cos θ + θ * Real.sin θ) <
          Real.exp (1 / 2) * (16 / 100) := mul_lt_mul_of_pos_left hcomb_lt (Real.exp_pos _)
      have h2 : Real.exp (1 / 2) * (16 / 100) < 2 * (16 / 100) := by linarith
      linarith
    linarith
  have hden_pos : 0 < Complex.normSq (1 - Complex.exp (-(3 * z₀))) :=
    Complex.normSq_pos.mpr hden_ne
  rcases hpos with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

/-- Negative witness for `Complex.IsSpirallikeDomain`: the horizontal strip
`{z : ℂ | -1 < z.im ∧ z.im < 1}` is open, connected, simply connected, contains `0`, and is
`0`-spirallike, yet fails `IsSpirallikeDomain (Real.pi / 4)`. -/
theorem not_isSpirallikeDomain_strip :
    let strip : Set ℂ := {z : ℂ | -1 < z.im ∧ z.im < 1}
    IsSpirallikeDomain 0 strip ∧ ¬ IsSpirallikeDomain (Real.pi / 4) strip := by
  intro strip
  have hconv : Convex ℝ strip := by
    intro x hx y hy a b ha hb hab
    have hx' : -1 < x.im ∧ x.im < 1 := hx
    have hy' : -1 < y.im ∧ y.im < 1 := hy
    change -1 < (a • x + b • y).im ∧ (a • x + b • y).im < 1
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    have hlow1 : a * (-1) ≤ a * x.im := mul_le_mul_of_nonneg_left hx'.1.le ha
    have hlow2 : b * (-1) ≤ b * y.im := mul_le_mul_of_nonneg_left hy'.1.le hb
    have hhi1 : a * x.im ≤ a * 1 := mul_le_mul_of_nonneg_left hx'.2.le ha
    have hhi2 : b * y.im ≤ b * 1 := mul_le_mul_of_nonneg_left hy'.2.le hb
    have hne : x.im < 1 ∧ y.im < 1 := ⟨hx'.2, hy'.2⟩
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; constructor <;> linarith
    · have ha1 : a * (-1) < a * x.im := mul_lt_mul_of_pos_left hx'.1 ha_pos
      have ha2 : a * x.im < a * 1 := mul_lt_mul_of_pos_left hx'.2 ha_pos
      constructor <;> linarith
  have h0_mem : (0 : ℂ) ∈ strip := by simp [strip]
  have hopen : IsOpen strip := (isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).preimage Complex.continuous_im
  have hconn : IsConnected strip := hconv.isConnected ⟨0, h0_mem⟩
  have hsc : IsSimplyConnected strip := by
    have : ContractibleSpace strip := Convex.contractibleSpace hconv ⟨0, h0_mem⟩
    exact SimplyConnectedSpace.ofContractible _
  refine ⟨⟨hopen, hconn, hsc, h0_mem, fun w₀ hw₀ t ht ↦ ?_⟩, fun hsp ↦ ?_⟩
  · have hw_im : -1 < w₀.im ∧ w₀.im < 1 := hw₀
    change -1 < (w₀ * Complex.exp (-Complex.exp (((0 : ℝ) : ℂ) * I) * (t : ℂ))).im ∧
      (w₀ * Complex.exp (-Complex.exp (((0 : ℝ) : ℂ) * I) * (t : ℂ))).im < 1
    rw [ofReal_zero, zero_mul, Complex.exp_zero, neg_mul, one_mul, ← Complex.ofReal_neg,
      ← Complex.ofReal_exp, im_mul_ofReal]
    have he0 : 0 < Real.exp (-t) := Real.exp_pos (-t)
    have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    constructor <;> nlinarith
  · have hz₀ : (-10 : ℂ) ∈ strip := by simp [strip]
    have ht_nn : 0 ≤ Real.pi / √2 := by positivity
    have hmem := hsp.spiral_mem hz₀ ht_nn
    have hexp_eq : -Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * I) * ((Real.pi / √2 : ℝ) : ℂ) =
        ((-(Real.pi / 2) : ℝ) : ℂ) + ((-(Real.pi / 2) : ℝ) : ℂ) * I := by
      rw [Complex.exp_ofReal_mul_I, Real.cos_pi_div_four, Real.sin_pi_div_four]
      apply Complex.ext <;> simp
    have him_eq : ((-10 : ℂ) *
        Complex.exp (-Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * I) *
          ((Real.pi / √2 : ℝ) : ℂ))).im = 10 * Real.exp (-(Real.pi / 2)) := by
      rw [hexp_eq, Complex.exp_add, ← Complex.ofReal_exp (-(Real.pi / 2)), Complex.exp_ofReal_mul_I,
        Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp only [mul_im, mul_re, ofReal_re, ofReal_im, re_ofNat, im_ofNat, neg_re, neg_im,
        add_re, add_im, ofReal_neg, I_re, I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero,
        neg_zero]
      ring
    rw [Set.mem_ofPred_eq, him_eq] at hmem
    have hexp_gt : (1 / 10 : ℝ) < Real.exp (-(Real.pi / 2)) := by
      rw [Real.exp_neg, inv_eq_one_div, lt_div_iff₀ (Real.exp_pos _)]
      have h2 : Real.exp (Real.pi / 2) < Real.exp 2 :=
        Real.exp_lt_exp.mpr (by linarith [Real.pi_lt_d2])
      have hexp2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      nlinarith [Real.exp_pos 1]
    linarith [hmem.2]

end Witnesses

end Complex
