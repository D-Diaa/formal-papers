module

public import PaperLib.Analysis.NonlinearKineticDecoupling.DiscreteRestriction
public import PaperLib.Analysis.NonlinearKineticDecoupling.HypersurfaceSignature

import PaperLib.Analysis.NonlinearKineticDecoupling.HyperbolicPramanikSeeger
import PaperLib.Analysis.NonlinearKineticDecoupling.ParaboloidRescaling

/-!
# Signature-$(m - k, k)$ Curved-Hypersurface $\ell^2$ Decoupling and Discrete Restriction

Under standard Lean axioms, proves the Bourgain–Demeter $\ell^2(L^p(\mathbb{R}^{m + 1}))$ decoupling
theorem for $C^3$ hypersurfaces of nondegenerate Hessian signature $(m - k, k)$ ($1 \le m$,
$2 k \le m$) across $2 \le p \le \frac{2(m + 2 - k)}{m - k}$, together with its real-valued $L^p$
norm formulation, model-hyperboloid specialization, subcritical, critical, and supercritical
discrete exponential-sum restriction corollaries across $p \ge 2$, the signature-zero ($k = 0$)
discrete exponential-sum theorem across all $p \ge 2$, and sub-unit and null-$k$-plane sharpness
counterexamples.

## Main declarations

* Signature-zero discrete restriction and sharpness counterexamples:
  `MeasureTheory.definite_hypersurface_discrete_expSum`,
  `MeasureTheory.not_bourgainDemeter_signature_hypersurface_sub_unit`,
  `MeasureTheory.not_modelHyperboloid_expSum_below_signature_loss`.
* Canonical signature-$(m - k, k)$ curved-hypersurface $\ell^2$ decoupling theorem:
  `MeasureTheory.bourgainDemeter_signature_hypersurface_l2`.
* Real-valued $L^p$, model-hyperboloid, and discrete exponential-sum corollaries:
  `MeasureTheory.bourgainDemeter_signature_hypersurface_l2_toReal`,
  `MeasureTheory.bourgainDemeter_modelHyperboloid_l2_decoupling`,
  `MeasureTheory.bourgainDemeter_signature_discrete_expSum_subcritical`,
  `MeasureTheory.bourgainDemeter_signature_discrete_expSum_critical`,
  `MeasureTheory.bourgainDemeter_signature_discrete_expSum`,
  `MeasureTheory.bourgainDemeter_signature_discrete_expSum_all`.

## Source correspondence

Companion TeX file `HyperbolicDecoupling.tex` (`\label{sec:nkd-hyperbolic-decoupling}`):
* `\label{thm:hypdec-definite-exp-sum}`:
  `MeasureTheory.definite_hypersurface_discrete_expSum`.
* `\label{thm:hypdec-sharpness-witnesses}`:
  `MeasureTheory.not_bourgainDemeter_signature_hypersurface_sub_unit`,
  `MeasureTheory.not_modelHyperboloid_expSum_below_signature_loss`.
* `\label{thm:hypdec-signature-hypersurface-l2}`:
  `MeasureTheory.bourgainDemeter_signature_hypersurface_l2`,
  `MeasureTheory.bourgainDemeter_signature_hypersurface_l2_toReal`,
  `MeasureTheory.bourgainDemeter_modelHyperboloid_l2_decoupling`.
* `\label{cor:hypdec-discrete-restriction}`:
  `MeasureTheory.bourgainDemeter_signature_discrete_expSum_subcritical`,
  `MeasureTheory.bourgainDemeter_signature_discrete_expSum_critical`,
  `MeasureTheory.bourgainDemeter_signature_discrete_expSum`,
  `MeasureTheory.bourgainDemeter_signature_discrete_expSum_all`.
-/

@[expose] public section

namespace MeasureTheory

open FourierTransform
open scoped ENNReal SchwartzMap

/-! ### Signature-Zero Discrete Restriction and Sharpness Witnesses (under standard Lean axioms)-/

section StandardLeanAxiomsBaseAndSharpness

private lemma definite_hypersurface_discrete_expSum_subcritical {m : ℕ} (hm : 1 ≤ m)
    {ε p M c₁ c₂ : ℝ} (hε : 0 < ε) (hp2 : 2 ≤ p)
    (hp_hi : p ≤ 2 * ((m : ℝ) + 2) / (m : ℝ))
    (hM : 0 ≤ M) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ φ : EuclideanSpace ℝ (Fin m) → ℝ,
      HasBoundedC3NormOnUnitCube m φ M →
      HasPinchedHessianSignatureOnUnitCube m 0 φ c₁ c₂ →
      ∀ {L R : ℝ}, 1 ≤ L → L ^ 2 ≤ R →
      ∀ {ι : Type*} (S : Finset ι) (η : ι → EuclideanSpace ℝ (Fin m)) (a : ι → ℂ),
        (∀ s ∈ S, η s ∈ unitFreqCube m) →
        (∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → L⁻¹ ≤ ‖η s₁ - η s₂‖) →
        hypersurfaceExpSumBoxIntegral S η φ a p R ≤
          C * L ^ ε * R ^ (m + 1) * (∑ s ∈ S, ‖a s‖ ^ 2) ^ (p / 2) := by
  have hp0 : 0 < p := by linarith
  let β : ℝ := ε / (2 * p)
  have hβ : 0 < β := by dsimp only [β]; positivity
  have hA : (1 : ℝ) ≤ max 4 (1 + M * (1 + Real.sqrt (m : ℝ))) :=
    by linarith [le_max_left (4 : ℝ) (1 + M * (1 + Real.sqrt (m : ℝ)))]
  obtain ⟨C_dec, hC_dec, hdec⟩ :=
    bourgainDemeter_signature_hypersurface_l2_zero hm hβ hp2 hp_hi hM hc₁ hc₁₂ hA
  obtain ⟨C_br, hC_br, hbr⟩ := hypersurfaceExpSumBoxIntegral_le_of_decoupling hm hp2 hβ.le
  refine ⟨C_br * C_dec ^ p, by positivity,
    fun φ hC3 hsig {L R} hL hLR {ι} S η a hη_unit hsep ↦ ?_⟩
  have hb := hbr hM hC_dec φ hC3.lipschitz_unitFreqCube
    (fun δ hδ0 hδ1 𝓣 h𝓣 f hf ↦ hdec δ hδ0 hδ1 φ hC3 hsig 𝓣 h𝓣 f hf) hL hLR S η a hη_unit hsep
  have hexp : 2 * β * p = ε := by dsimp only [β]; field_simp [hp0.ne']
  rwa [hexp] at hb

/-- **Standard Lean axioms full-range ($2 \le p < \infty$) discrete exponential-sum restriction for
signature-zero ($k = 0$) $C^3$ hypersurfaces**: for every $m \ge 1$, $\varepsilon > 0$, $p \ge 2$,
$M \ge 0$, and $0 < c_1 \le c_2$, every $C^3([-1, 1]^m)$ phase $\varphi$ of norm at most $M$ and
$(c_1, c_2)$-pinched Hessian of signature $0$ satisfies
$I_{p, R}(S, \eta, \varphi, a) \le C L^{\max(0, (m / 2 - (m + 2) / p) p) + \varepsilon} R^{m + 1}
(\sum_{s \in S} \lvert a_s \rvert^2)^{p / 2}$ across all $L \ge 1$, $R \ge L^2$, and
$L^{-1}$-separated configurations in $[-1, 1]^m$. -/
theorem definite_hypersurface_discrete_expSum {m : ℕ} (hm : 1 ≤ m)
    {ε p M c₁ c₂ : ℝ} (hε : 0 < ε) (hp2 : 2 ≤ p)
    (hM : 0 ≤ M) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ φ : EuclideanSpace ℝ (Fin m) → ℝ,
      HasBoundedC3NormOnUnitCube m φ M →
      HasPinchedHessianSignatureOnUnitCube m 0 φ c₁ c₂ →
      ∀ {L R : ℝ}, 1 ≤ L → L ^ 2 ≤ R →
      ∀ {ι : Type*} (S : Finset ι) (η : ι → EuclideanSpace ℝ (Fin m)) (a : ι → ℂ),
        (∀ s ∈ S, η s ∈ unitFreqCube m) →
        (∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → L⁻¹ ≤ ‖η s₁ - η s₂‖) →
        hypersurfaceExpSumBoxIntegral S η φ a p R ≤
          C * L ^ (max 0 (((m : ℝ) / 2 - ((m : ℝ) + 2) / p) * p) + ε) * R ^ (m + 1) *
            (∑ s ∈ S, ‖a s‖ ^ 2) ^ (p / 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hp_pos : 0 < p := by linarith
  let p₀ : ℝ := 2 * ((m : ℝ) + 2) / (m : ℝ)
  have hp₀2 : 2 ≤ p₀ := by
    dsimp only [p₀]; rw [le_div_iff₀ hm_pos]; linarith
  have heq : ((m : ℝ) / 2 - ((m : ℝ) + 2) / p) * p = (m : ℝ) / 2 * p - ((m : ℝ) + 2) := by
    field_simp [hp_pos.ne']
  rcases le_or_gt p p₀ with hle | hgt
  · obtain ⟨C, hC, hsub⟩ :=
      definite_hypersurface_discrete_expSum_subcritical hm hε hp2 hle hM hc₁ hc₁₂
    have hnonpos : ((m : ℝ) / 2 - ((m : ℝ) + 2) / p) * p ≤ 0 := by
      rw [heq]
      have hmp : (m : ℝ) * p ≤ 2 * ((m : ℝ) + 2) := by
        have := (le_div_iff₀ hm_pos).mp (show p ≤ 2 * ((m : ℝ) + 2) / (m : ℝ) from hle)
        linarith
      linarith
    have hmax : max 0 (((m : ℝ) / 2 - ((m : ℝ) + 2) / p) * p) + ε = ε := by
      rw [max_eq_left hnonpos, zero_add]
    refine ⟨C, hC, fun φ hC3 hsig {L R} hL hLR {ι} S η a h1 h2 ↦ ?_⟩
    rw [hmax]; exact hsub φ hC3 hsig hL hLR S η a h1 h2
  · obtain ⟨C₀, hC₀, hsub0⟩ :=
      definite_hypersurface_discrete_expSum_subcritical hm hε hp₀2 le_rfl hM hc₁ hc₁₂
    obtain ⟨C_sup, hC_sup, hsup⟩ :=
      hypersurfaceExpSumBoxIntegral_supercritical_of_endpoint hm hp₀2 hgt.le
    have hpos : 0 ≤ ((m : ℝ) / 2 - ((m : ℝ) + 2) / p) * p := by
      rw [heq]
      have hmp : 2 * ((m : ℝ) + 2) < (m : ℝ) * p := by
        have := (div_lt_iff₀ hm_pos).mp (show 2 * ((m : ℝ) + 2) / (m : ℝ) < p from hgt)
        linarith
      linarith
    have hmax : ε + ((m : ℝ) / 2) * (p - p₀) =
        max 0 (((m : ℝ) / 2 - ((m : ℝ) + 2) / p) * p) + ε := by
      rw [max_eq_right hpos, heq]
      dsimp only [p₀]; field_simp [hm_pos.ne']; ring
    refine ⟨C_sup * C₀, mul_pos hC_sup hC₀, fun φ hC3 hsig {L R} hL hLR {ι} S η a h1 h2 ↦ ?_⟩
    have hup := hsup hC₀.le hL ((sq_nonneg L).trans hLR) S η φ a h1 h2
      (hsub0 φ hC3 hsig hL hLR S η a h1 h2)
    rwa [hmax] at hup

/-- **Sub-unit constant refutation on the model signature-$(m - k, k)$ hyperboloid**: for every
$2 k \le m$, $p > 0$, and $C < 1$, there exist a scale-$\delta$ cube tiling
$\mathcal{T}$ ($\delta = 1 / 4$) and a nonzero supported Schwartz family over $\Phi_{m, k}$
violating `HypersurfaceDecouplingBound 𝓣 f p 2 C`. -/
theorem not_bourgainDemeter_signature_hypersurface_sub_unit {m k : ℕ} (hkm : 2 * k ≤ m)
    {p C : ℝ} (hp : 0 < p) (hC : C < 1) :
    ∃ (φ : EuclideanSpace ℝ (Fin m) → ℝ) (𝓣 : Finset (EuclideanSpace ℝ (Fin m)))
      (f : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)),
      HasBoundedC3NormOnUnitCube m φ ((m : ℝ) + 2) ∧
      HasPinchedHessianSignatureOnUnitCube m k φ 1 1 ∧
      IsHypersurfaceCubeTiling m (Real.sqrt (1 / 4)) 𝓣 ∧
      IsHypersurfaceDecouplingSupported φ (1 / 4)
        (max 4 (1 + ((m : ℝ) + 2) * (1 + Real.sqrt (m : ℝ)))) 𝓣 f ∧
      ¬ HypersurfaceDecouplingBound 𝓣 f p 2 C := by
  classical
  let φ := hypersurfaceModelHyperboloid m k
  have hC3 : HasBoundedC3NormOnUnitCube m φ ((m : ℝ) + 2) :=
    hasBoundedC3NormOnUnitCube_modelHyperboloid m k
  have hsig : HasPinchedHessianSignatureOnUnitCube m k φ 1 1 :=
    hasPinchedHessianSignatureOnUnitCube_modelHyperboloid hkm
  have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  let 𝓣 := hypersurfaceGridTiling m (Real.sqrt (1 / 4))
  have h𝓣 : IsHypersurfaceCubeTiling m (Real.sqrt (1 / 4)) 𝓣 :=
    isHypersurfaceCubeTiling_hypersurfaceGridTiling m (by rw [hsqrt]; positivity)
      (by rw [hsqrt]; norm_num)
  have h0_unit : (0 : EuclideanSpace ℝ (Fin m)) ∈ unitFreqCube m :=
    fun _ ↦ ⟨by norm_num, by norm_num⟩
  obtain ⟨c₀, hc₀_mem, hc₀_cube⟩ := Set.mem_iUnion₂.mp (h𝓣.2.1 h0_unit)
  obtain ⟨Φ, hΦ⟩ := bourgainDemeterExistsFreqEnvelope (m + 1) (by positivity : (0 : ℝ) < 1 / 4)
  let W := bourgainDemeterWavePacket hΦ.hasCompactSupport hΦ.contDiff
    (by positivity : (0 : ℝ) < 1 / 4) (euclidSnoc 0 (φ 0))
  have hW_ne : W ≠ 0 := by
    intro h0
    have h1 := hΦ.one_le_norm_fourierInv 0 (fun _ ↦ ⟨by norm_num, by norm_num⟩)
    have h2 : W 0 = 0 := by rw [h0]; rfl
    rw [bourgainDemeterWavePacket_apply hΦ.hasCompactSupport hΦ.contDiff _ _ 0,
      inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, smul_zero] at h2
    rw [h2, norm_zero] at h1
    linarith
  let A := max 4 (1 + ((m : ℝ) + 2) * (1 + Real.sqrt (m : ℝ)))
  let f : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) :=
    fun c ↦ if c = c₀ then W else 0
  refine ⟨φ, 𝓣, f, hC3, hsig, h𝓣, ?_, ?_⟩
  · intro c _ ξ hξ
    by_cases hcc : c = c₀
    · rw [hcc] at hξ ⊢
      simp only [f, ↓reduceIte] at hξ
      have hball : ξ ∈ Metric.ball (euclidSnoc 0 (φ 0)) ((1 / 4) * (1 / 4)) := by
        have hts := bourgainDemeterWavePacket_tsupport_fourier_subset hΦ.hasCompactSupport
          hΦ.contDiff hΦ.tsupport_subset_ball (by positivity : (0 : ℝ) < 1 / 4) (euclidSnoc 0 (φ 0))
        simpa [W, SchwartzMap.fourier_coe] using hts hξ
      rw [Metric.mem_ball, dist_eq_norm] at hball
      have hcoord : ∀ j : Fin (m + 1), |(ξ - euclidSnoc 0 (φ 0)).ofLp j| ≤ 1 / 16 := fun j ↦ by
        have hj := PiLp.norm_apply_le (ξ - euclidSnoc 0 (φ 0)) j
        rw [Real.norm_eq_abs] at hj
        linarith
      have hproj_norm : ‖hypersurfaceHorizProj ξ‖ ≤ 1 / 16 := by
        have hsub : hypersurfaceHorizProj ξ =
            hypersurfaceHorizProj (ξ - euclidSnoc 0 (φ 0)) := by
          ext i; simp [hypersurfaceHorizProj_apply, euclidSnoc_apply, i.isLt]
        rw [hsub]
        refine (show ‖hypersurfaceHorizProj (ξ - euclidSnoc 0 (φ 0))‖ ≤
          ‖ξ - euclidSnoc 0 (φ 0)‖ from ?_).trans (by linarith)
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
        have hnn : 0 ≤ ‖(ξ - euclidSnoc 0 (φ 0)).ofLp (Fin.last m)‖ ^ 2 := sq_nonneg _
        simp only [hypersurfaceHorizProj_apply]
        linarith
      have hx_unit : hypersurfaceHorizProj ξ ∈ unitFreqCube m :=
        mem_unitFreqCube_iff_abs_le.mpr fun i ↦ by
          have hi := PiLp.norm_apply_le (hypersurfaceHorizProj ξ) i
          rw [Real.norm_eq_abs] at hi
          linarith
      have hc0_abs : ∀ i : Fin m, |c₀.ofLp i| ≤ 1 / 4 := fun i ↦ by
        have := hc₀_cube i; rw [hsqrt] at this
        simp only [PiLp.zero_apply, zero_sub, abs_neg] at this
        linarith
      refine ⟨⟨hx_unit, fun i ↦ ?_⟩, ?_⟩
      · rw [hsqrt]
        have hxi : |(hypersurfaceHorizProj ξ).ofLp i| ≤ 1 / 16 := by
          have hi := PiLp.norm_apply_le (hypersurfaceHorizProj ξ) i
          rw [Real.norm_eq_abs] at hi
          linarith
        have htri : |(hypersurfaceHorizProj ξ).ofLp i - c₀.ofLp i| ≤
            |(hypersurfaceHorizProj ξ).ofLp i| + |c₀.ofLp i| := abs_sub _ _
        have h4A : (4 : ℝ) ≤ A := le_max_left _ _
        change |(hypersurfaceHorizProj ξ).ofLp i - c₀.ofLp i| ≤ A * (1 / 2) / 2
        linarith [hc0_abs i]
      · have hlast : |ξ.ofLp (Fin.last m) - φ 0| ≤ 1 / 16 := by
          simpa [euclidSnoc_apply] using hcoord (Fin.last m)
        have hlip := hC3.lipschitz_unitFreqCube (hypersurfaceHorizProj ξ) hx_unit 0 h0_unit
        rw [sub_zero] at hlip
        have htri : |ξ.ofLp (Fin.last m) - φ (hypersurfaceHorizProj ξ)| ≤
            |ξ.ofLp (Fin.last m) - φ 0| + |φ (hypersurfaceHorizProj ξ) - φ 0| := by
          rw [abs_sub_comm (φ _) (φ 0)]
          exact (abs_add_le (ξ.ofLp (Fin.last m) - φ 0)
            (φ 0 - φ (hypersurfaceHorizProj ξ))).trans_eq' (by ring_nf)
        have h1A : 1 + ((m : ℝ) + 2) * (1 + Real.sqrt (m : ℝ)) ≤ A := le_max_right _ _
        have hsqrt_nn : 0 ≤ Real.sqrt (m : ℝ) := Real.sqrt_nonneg _
        change |ξ.ofLp (Fin.last m) - φ (hypersurfaceHorizProj ξ)| ≤ A * (1 / 4)
        nlinarith
    · have hfc : f c = 0 := by simp [f, hcc]
      rw [hfc, ← SchwartzMap.fourier_coe, FourierTransform.fourier_zero, FunLike.coe_zero,
        tsupport_zero] at hξ
      exact False.elim hξ
  · intro hb
    refine not_hypersurfaceDecouplingBound_single_tile_of_lt_one c₀ f (by simp [f, hW_ne])
      hp zero_lt_two hC ?_
    rw [hypersurfaceDecouplingBound_iff] at hb ⊢
    have hsumL : (∑ c ∈ 𝓣, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) =
        (f c₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) :=
      Finset.sum_eq_single c₀ (fun c _ hne ↦ by simp [f, hne]) (fun hnot ↦ absurd hc₀_mem hnot)
    have hsumR : ∑ c ∈ 𝓣, eLpNorm (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
          (ENNReal.ofReal p) volume ^ (2 : ℝ) =
        eLpNorm (f c₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
          (ENNReal.ofReal p) volume ^ (2 : ℝ) :=
      Finset.sum_eq_single c₀
        (fun c _ hne ↦ by simp [f, hne, ENNReal.zero_rpow_of_pos zero_lt_two])
        (fun hnot ↦ absurd hc₀_mem hnot)
    simpa only [Finset.sum_singleton, hsumL, hsumR] using hb

/-- **Null-$k$-plane sharpness on the model signature-$(m - k, k)$ hyperboloid (under standard Lean
  axioms)**: when
$1 \le k$, $2 k \le m$, $p > 2$, and $\beta < k (p / 2 - 1)$, no universal constant $C > 0$ can
bound `hypersurfaceExpSumBoxIntegral` on $\Phi_{m, k}$ with frequency loss $L^\beta$. -/
theorem not_modelHyperboloid_expSum_below_signature_loss {k m : ℕ} (hk : 1 ≤ k) (hkm : 2 * k ≤ m)
    {p β : ℝ} (hp : 2 < p) (hβ : β < (k : ℝ) * (p / 2 - 1)) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ (L R : ℝ), 1 ≤ L → L ^ 2 ≤ R →
      ∀ (S : Finset (EuclideanSpace ℝ (Fin m))) (a : EuclideanSpace ℝ (Fin m) → ℂ),
        (∀ ξ ∈ S, ξ ∈ unitFreqCube m) →
        (∀ ξ₁ ∈ S, ∀ ξ₂ ∈ S, ξ₁ ≠ ξ₂ → L⁻¹ ≤ ‖ξ₁ - ξ₂‖) →
        hypersurfaceExpSumBoxIntegral S id (hypersurfaceModelHyperboloid m k) a p R ≤
          C * L ^ β * R ^ (m + 1) * (∑ ξ ∈ S, ‖a ξ‖ ^ 2) ^ (p / 2) :=
  not_expSum_below_null_subspace_loss hk hkm hp hβ fun _ hpair htail ↦
    hypersurfaceModelHyperboloid_eq_zero_of_null hkm hpair htail

end StandardLeanAxiomsBaseAndSharpness

/-! ### Bourgain–Demeter Signature-$(m - k, k)$ Curved-Hypersurface $\ell^2$ Decoupling Pillar -/

section SignatureHypersurfaceDecoupling

/-- **Bourgain–Demeter $\ell^2(L^p)$ decoupling for $C^3$ hypersurfaces of signature $(m - k, k)$**
(Bourgain–Demeter, *Ann. of Math.* (2) **182** (2015), 351–389, Theorems 1.1 and 1.3 and
Section 7; *J. Anal. Math.* **133** (2017), 279–311, Theorem 1.1; *Geom. Funct. Anal.* **27**
(2017), 27–82, Theorem 1.1 and Section 7): for every $m \ge 1$, $2 k \le m$, $\varepsilon > 0$,
$2 \le p \le \frac{2(m + 2 - k)}{m - k}$, $M \ge 0$, $0 < c_1 \le c_2$, and $A \ge 1$, there exists
$C_{\mathrm{dec}} > 0$ such that for every $0 < \delta < 1$, every $C^3([-1, 1]^m)$ phase $\varphi$
of $C^3$ norm at most $M$ having $(c_1, c_2)$-pinched Hessian of signature $k$ on $[-1, 1]^m$,
every side-$\delta^{1 / 2}$ cube tiling $\mathcal{T}$ of $[-1, 1]^m$, and every aperture-$A$
$\varphi$-supported Schwartz family $\{f_c\}_{c \in \mathcal{T}}$, one has
$\ell^2(L^p(\mathbb{R}^{m + 1}))$ decoupling with worst-case $k$-dimensional flat loss
$\delta^{-\frac{k}{2}(\frac{1}{2} - \frac{1}{p}) - \varepsilon}$. -/
theorem bourgainDemeter_signature_hypersurface_l2 {m k : ℕ}
    (hm : 1 ≤ m) (hkm : 2 * k ≤ m)
    {ε p M c₁ c₂ A : ℝ}
    (hε : 0 < ε) (hp2 : 2 ≤ p)
    (hp_hi : p ≤ 2 * ((m : ℝ) + 2 - (k : ℝ)) / ((m : ℝ) - (k : ℝ)))
    (hM : 0 ≤ M) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hA : 1 ≤ A) :
    ∃ C_dec : ℝ, 0 < C_dec ∧ ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∀ φ : EuclideanSpace ℝ (Fin m) → ℝ,
        HasBoundedC3NormOnUnitCube m φ M →
        HasPinchedHessianSignatureOnUnitCube m k φ c₁ c₂ →
          ∀ 𝓣, IsHypersurfaceCubeTiling m (Real.sqrt δ) 𝓣 → ∀ f,
            IsHypersurfaceDecouplingSupported φ δ A 𝓣 f →
              HypersurfaceDecouplingBound 𝓣 f p 2
                (C_dec * δ ^ (-((k : ℝ) / 2 * (1 / 2 - 1 / p)) - ε)) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · obtain ⟨C₀, hC₀, hzero⟩ := bourgainDemeter_signature_hypersurface_l2_zero hm hε hp2
      (by simpa using hp_hi) hM hc₁ hc₁₂ hA
    refine ⟨C₀, hC₀, fun δ hδ0 hδ1 φ hC3 hsig 𝓣 h𝓣 f hf ↦ ?_⟩
    simpa using hzero δ hδ0 hδ1 φ hC3 hsig 𝓣 h𝓣 f hf
  have hk : 1 ≤ k := hk_pos
  have hp1 : 1 ≤ p := by linarith
  have h12p_nn : 0 ≤ (1 : ℝ) / 2 - 1 / p :=
    sub_nonneg.mpr (one_div_le_one_div_of_le two_pos hp2)
  obtain ⟨η₀, C_ps, hη₀_pos, hCps_pos, hps⟩ :=
    pramanikSeeger_signature_grid_l2 hk hkm (ε := 2 * ε) (by positivity) hp2 hp_hi
  let M_H : ℝ := max 1 M
  let C_T : ℝ := max 1 (Real.sqrt c₁)⁻¹
  let C_Ts : ℝ := Real.sqrt (max 1 c₂)
  let X_cov : ℝ := C_T ^ 3 * C_Ts * Real.sqrt (m : ℝ) * M_H / η₀
  let N_cov : ℕ := max 1 ⌈X_cov⌉₊
  have hN_pos : 0 < N_cov := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have hNr_pos : (0 : ℝ) < (N_cov : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN_scale : C_T ^ 3 * (C_Ts * Real.sqrt (m : ℝ) * (N_cov : ℝ)⁻¹) * M_H ≤ η₀ := by
    have hX_le : X_cov ≤ (N_cov : ℝ) :=
      (Nat.le_ceil X_cov).trans (by exact_mod_cast le_max_right 1 ⌈X_cov⌉₊)
    have hmul : X_cov * (η₀ * (N_cov : ℝ)⁻¹) ≤ (N_cov : ℝ) * (η₀ * (N_cov : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_right hX_le (by positivity)
    have hlhs : X_cov * (η₀ * (N_cov : ℝ)⁻¹) =
        C_T ^ 3 * (C_Ts * Real.sqrt (m : ℝ) * (N_cov : ℝ)⁻¹) * M_H := by
      dsimp [X_cov]; field_simp [hη₀_pos.ne', hNr_pos.ne']
    have hrhs : (N_cov : ℝ) * (η₀ * (N_cov : ℝ)⁻¹) = η₀ := by field_simp [hNr_pos.ne']
    linarith
  let B_fib : ℝ := (7 * (m : ℝ) * A * C_T * C_Ts) ^ m
  let C_small : ℝ := (((2 * N_cov) ^ m : ℕ) : ℝ) * B_fib * C_ps
  let C_large : ℝ := (8 * A * (N_cov : ℝ)) ^ m
  let C_dec : ℝ := max C_large C_small
  have hCdec_pos : 0 < C_dec :=
    lt_of_lt_of_le (by dsimp [C_large]; positivity) (le_max_left _ _)
  refine ⟨C_dec, hCdec_pos, fun δ hδ0 hδ1 φ hφ hsig 𝓣 h𝓣 f hf ↦ ?_⟩
  have hsδ_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
  by_cases hsmall : A * Real.sqrt δ < (2 * (N_cov : ℝ))⁻¹
  · -- Small-`δ` regime: partition active tiles across `(2 * N_cov)^m` cover cells.
    set 𝓣_act := 𝓣.filter fun c ↦ (unitFreqCube m ∩ hypersurfaceCube c (A * Real.sqrt δ)).Nonempty
    have hzero : ∀ c ∈ 𝓣, c ∉ 𝓣_act → f c = 0 := fun c hc hnot ↦ by
      have hempty : ¬ (unitFreqCube m ∩ hypersurfaceCube c (A * Real.sqrt δ)).Nonempty :=
        fun hne ↦ hnot (Finset.mem_filter.mpr ⟨hc, hne⟩)
      refine schwartz_eq_zero_of_tsupport_fourier_eq_empty (f c) ?_
      rw [Set.eq_empty_iff_forall_notMem]
      exact fun ξ hξ ↦ hempty ⟨hypersurfaceHorizProj ξ, (hf c hc hξ).1⟩
    let M_grid : ℕ := ⌊(A * (N_cov : ℝ) * Real.sqrt δ)⁻¹⌋₊
    let D_grid : ℝ :=
      C_ps * (M_grid : ℝ) ^ (2 * ε) * (M_grid : ℝ) ^ ((k : ℝ) * ((1 : ℝ) / 2 - 1 / p))
    have hDgrid_nn : 0 ≤ B_fib * D_grid := by dsimp [B_fib, D_grid]; positivity
    let bucket : (Fin m → Fin (2 * N_cov)) → Finset (EuclideanSpace ℝ (Fin m)) :=
      fun τ ↦ 𝓣_act.filter fun c ↦ gridIdx m N_cov hN_pos (cubeAnchor m (A * Real.sqrt δ) c) = τ
    let F_cov : (Fin m → Fin (2 * N_cov)) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) :=
      fun τ ↦ ∑ c ∈ bucket τ, f c
    have hbucket_sq : ∀ τ : Fin m → Fin (2 * N_cov),
        eLpNorm (F_cov τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
            (ENNReal.ofReal p) volume ^ (2 : ℝ) ≤
          ENNReal.ofReal (B_fib * D_grid) ^ (2 : ℝ) *
            ∑ c ∈ bucket τ,
              eLpNorm (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
                (ENNReal.ofReal p) volume ^ (2 : ℝ) := fun τ ↦ by
      have hb := (hypersurfaceDecouplingBound_iff).mp <|
        signature_cover_bucket hm hN_pos hp2 hc₁ hA hδ0 hCps_pos hφ hsig h𝓣 hf hps
          hN_scale hsmall τ (bucket τ)
          (fun c hc ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1)
          (fun c hc ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2)
          (fun c hc ↦ (Finset.mem_filter.mp hc).2)
      have hcoe : (F_cov τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) =
          ∑ c ∈ bucket τ, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) := by
        ext x; simp [F_cov]
      rw [hcoe]
      have hsq := ENNReal.rpow_le_rpow hb zero_le_two
      rwa [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at hsq
    have hsum_lhs : (∑ c ∈ 𝓣, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) =
        ∑ τ : Fin m → Fin (2 * N_cov), (F_cov τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) := by
      ext x
      have hact : ∑ c ∈ 𝓣, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x =
          ∑ c ∈ 𝓣_act, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x :=
        (Finset.sum_subset (Finset.filter_subset _ _)
          fun c hc hnot ↦ by simp [hzero c hc hnot]).symm
      simp only [Finset.sum_apply, F_cov, sum_apply]
      rw [hact]
      exact (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
    have hsum_rhs : ∑ τ : Fin m → Fin (2 * N_cov),
          ∑ c ∈ bucket τ,
            eLpNorm (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
              (ENNReal.ofReal p) volume ^ (2 : ℝ) ≤
        ∑ c ∈ 𝓣,
          eLpNorm (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
            (ENNReal.ofReal p) volume ^ (2 : ℝ) := by
      have heq : ∑ τ : Fin m → Fin (2 * N_cov),
            ∑ c ∈ bucket τ,
              eLpNorm (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
                (ENNReal.ofReal p) volume ^ (2 : ℝ) =
          ∑ c ∈ 𝓣_act,
            eLpNorm (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
              (ENNReal.ofReal p) volume ^ (2 : ℝ) :=
        Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
      rw [heq]
      exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hcs_cov := eLpNorm_finset_sum_le_cs Finset.univ
      (fun τ : Fin m → Fin (2 * N_cov) ↦ (F_cov τ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) hp1
    have hcard_cov : (Finset.univ : Finset (Fin m → Fin (2 * N_cov))).card = (2 * N_cov) ^ m := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    rw [hcard_cov] at hcs_cov
    rw [hypersurfaceDecouplingBound_iff, hsum_lhs]
    calc eLpNorm (∑ τ : Fin m → Fin (2 * N_cov), (F_cov τ : _ → ℂ)) (ENNReal.ofReal p) volume
        ≤ ENNReal.ofReal ((((2 * N_cov) ^ m : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) *
            (∑ τ : Fin m → Fin (2 * N_cov),
              ENNReal.ofReal (B_fib * D_grid) ^ (2 : ℝ) *
                ∑ c ∈ bucket τ,
                  eLpNorm (f c : _ → ℂ) (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) :=
          hcs_cov.trans (mul_le_mul_right
            (ENNReal.rpow_le_rpow (Finset.sum_le_sum fun τ _ ↦ hbucket_sq τ) (by positivity)) _)
      _ ≤ ENNReal.ofReal ((((2 * N_cov) ^ m : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * (B_fib * D_grid)) *
            (∑ c ∈ 𝓣,
              eLpNorm (f c : _ → ℂ) (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
          rw [← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ← ENNReal.rpow_mul, mul_one_div_cancel two_ne_zero, ENNReal.rpow_one, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity)]
          exact mul_le_mul_right (ENNReal.rpow_le_rpow hsum_rhs (by positivity)) _
      _ ≤ ENNReal.ofReal (C_dec * δ ^ (-((k : ℝ) / 2 * (1 / 2 - 1 / p)) - ε)) *
            (∑ c ∈ 𝓣,
              eLpNorm (f c : _ → ℂ) (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          have hMg_le_inv : (M_grid : ℝ) ≤ (Real.sqrt δ)⁻¹ := by
            have hfl : (M_grid : ℝ) ≤ (A * (N_cov : ℝ) * Real.sqrt δ)⁻¹ :=
              Nat.floor_le (by positivity)
            have hAN_ge1 : 1 ≤ A * (N_cov : ℝ) :=
              one_le_mul_of_one_le_of_one_le hA (by exact_mod_cast hN_pos)
            calc (M_grid : ℝ) ≤ (A * (N_cov : ℝ) * Real.sqrt δ)⁻¹ := hfl
              _ ≤ (1 * Real.sqrt δ)⁻¹ :=
                  inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right hAN_ge1 hsδ_pos.le)
              _ = (Real.sqrt δ)⁻¹ := by rw [one_mul]
          have hsδ_inv_pow : ∀ α : ℝ, ((Real.sqrt δ)⁻¹) ^ α = δ ^ (-(α / 2)) := fun α ↦ by
            rw [Real.inv_rpow hsδ_pos.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hδ0.le,
              ← Real.rpow_neg hδ0.le]
            congr 1; ring
          have hMg_eps : (M_grid : ℝ) ^ (2 * ε) ≤ δ ^ (-ε) := by
            calc (M_grid : ℝ) ^ (2 * ε) ≤ ((Real.sqrt δ)⁻¹) ^ (2 * ε) :=
                  Real.rpow_le_rpow (Nat.cast_nonneg _) hMg_le_inv (by positivity)
              _ = δ ^ (-ε) := by rw [hsδ_inv_pow]; congr 1; ring
          have hMg_k : (M_grid : ℝ) ^ ((k : ℝ) * ((1 : ℝ) / 2 - 1 / p)) ≤
              δ ^ (-((k : ℝ) / 2 * (1 / 2 - 1 / p))) := by
            calc (M_grid : ℝ) ^ ((k : ℝ) * ((1 : ℝ) / 2 - 1 / p))
                ≤ ((Real.sqrt δ)⁻¹) ^ ((k : ℝ) * ((1 : ℝ) / 2 - 1 / p)) :=
                  Real.rpow_le_rpow (Nat.cast_nonneg _) hMg_le_inv (by positivity)
              _ = δ ^ (-((k : ℝ) / 2 * (1 / 2 - 1 / p))) := by rw [hsδ_inv_pow]; congr 1; ring
          have hD_le : D_grid ≤ C_ps * δ ^ (-((k : ℝ) / 2 * (1 / 2 - 1 / p)) - ε) := by
            dsimp [D_grid]
            calc C_ps * (M_grid : ℝ) ^ (2 * ε) *
                  (M_grid : ℝ) ^ ((k : ℝ) * ((1 : ℝ) / 2 - 1 / p))
                ≤ C_ps * δ ^ (-ε) * δ ^ (-((k : ℝ) / 2 * (1 / 2 - 1 / p))) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hMg_eps hCps_pos.le) hMg_k
                    (by positivity) (by positivity)
              _ = C_ps * δ ^ (-((k : ℝ) / 2 * (1 / 2 - 1 / p)) - ε) := by
                  rw [mul_assoc, ← Real.rpow_add hδ0]
                  congr 2; ring
          have hcov_sqrt : (((2 * N_cov) ^ m : ℕ) : ℝ) ^ ((1 : ℝ) / 2) ≤
              (((2 * N_cov) ^ m : ℕ) : ℝ) := by
            have hge1 : (1 : ℝ) ≤ (((2 * N_cov) ^ m : ℕ) : ℝ) := by
              exact_mod_cast Nat.one_le_pow m (2 * N_cov) (by omega)
            calc (((2 * N_cov) ^ m : ℕ) : ℝ) ^ ((1 : ℝ) / 2)
                ≤ (((2 * N_cov) ^ m : ℕ) : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num)
              _ = (((2 * N_cov) ^ m : ℕ) : ℝ) := Real.rpow_one _
          calc (((2 * N_cov) ^ m : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * (B_fib * D_grid)
              ≤ (((2 * N_cov) ^ m : ℕ) : ℝ) *
                  (B_fib * (C_ps * δ ^ (-((k : ℝ) / 2 * (1 / 2 - 1 / p)) - ε))) :=
                mul_le_mul hcov_sqrt
                  (mul_le_mul_of_nonneg_left hD_le (by dsimp [B_fib]; positivity))
                  hDgrid_nn (by positivity)
            _ = C_small * δ ^ (-((k : ℝ) / 2 * (1 / 2 - 1 / p)) - ε) := by
                dsimp [C_small]; ring
            _ ≤ C_dec * δ ^ (-((k : ℝ) / 2 * (1 / 2 - 1 / p)) - ε) :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · -- Large-`δ` regime `(2 * N_cov)⁻¹ ≤ A * √δ`: trivial Cauchy–Schwarz over `𝓣`.
    have hlarge : (2 * (N_cov : ℝ))⁻¹ ≤ A * Real.sqrt δ := not_lt.mp hsmall
    rw [hypersurfaceDecouplingBound_iff]
    refine (eLpNorm_finset_sum_le_cs 𝓣
      (fun c ↦ (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) hp1).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    have hcard_ge1 : (1 : ℝ) ≤ (𝓣.card : ℝ) := by exact_mod_cast h𝓣.nonempty.card_pos
    have hdiv_le : 4 / Real.sqrt δ ≤ 8 * A * (N_cov : ℝ) := by
      rw [div_le_iff₀ hsδ_pos]
      have hmul := mul_le_mul_of_nonneg_left hlarge (by positivity : (0 : ℝ) ≤ 8 * (N_cov : ℝ))
      have hlhs : 8 * (N_cov : ℝ) * (2 * (N_cov : ℝ))⁻¹ = 4 := by field_simp [hNr_pos.ne']; ring
      linarith
    have hδ_pow_ge1 : 1 ≤ δ ^ (-((k : ℝ) / 2 * (1 / 2 - 1 / p)) - ε) := by
      have hexp : -((k : ℝ) / 2 * (1 / 2 - 1 / p)) - ε =
          -(((k : ℝ) / 2 * (1 / 2 - 1 / p)) + ε) := by ring
      rw [hexp, Real.rpow_neg hδ0.le]
      exact one_le_inv_iff₀.mpr ⟨Real.rpow_pos_of_pos hδ0 _,
        Real.rpow_le_one hδ0.le hδ1.le (by positivity)⟩
    calc (𝓣.card : ℝ) ^ ((1 : ℝ) / 2)
        ≤ (𝓣.card : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hcard_ge1 (by norm_num)
      _ = (𝓣.card : ℝ) := Real.rpow_one _
      _ ≤ (4 / Real.sqrt δ) ^ m := h𝓣.card_le_four_div_pow
      _ ≤ (8 * A * (N_cov : ℝ)) ^ m := pow_le_pow_left₀ (by positivity) hdiv_le m
      _ ≤ C_dec := le_max_left _ _
      _ = C_dec * 1 := (mul_one _).symm
      _ ≤ C_dec * δ ^ (-((k : ℝ) / 2 * (1 / 2 - 1 / p)) - ε) :=
          mul_le_mul_of_nonneg_left hδ_pow_ge1 hCdec_pos.le

/-- Real-valued $L^p(\mathbb{R}^{m + 1})$ norm formulation of signature-$(m - k, k)$
curved-hypersurface $\ell^2$ decoupling across $2 \le p \le \frac{2(m + 2 - k)}{m - k}$. -/
theorem bourgainDemeter_signature_hypersurface_l2_toReal {m k : ℕ}
    (hm : 1 ≤ m) (hkm : 2 * k ≤ m)
    {ε p M c₁ c₂ A : ℝ}
    (hε : 0 < ε) (hp2 : 2 ≤ p)
    (hp_hi : p ≤ 2 * ((m : ℝ) + 2 - (k : ℝ)) / ((m : ℝ) - (k : ℝ)))
    (hM : 0 ≤ M) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hA : 1 ≤ A) :
    ∃ C_dec : ℝ, 0 < C_dec ∧ ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∀ φ : EuclideanSpace ℝ (Fin m) → ℝ,
        HasBoundedC3NormOnUnitCube m φ M →
        HasPinchedHessianSignatureOnUnitCube m k φ c₁ c₂ →
          ∀ 𝓣, IsHypersurfaceCubeTiling m (Real.sqrt δ) 𝓣 → ∀ f,
            IsHypersurfaceDecouplingSupported φ δ A 𝓣 f →
              (eLpNorm (∑ c ∈ 𝓣, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ))
                (ENNReal.ofReal p) volume).toReal ≤
                C_dec * δ ^ (-((k : ℝ) / 2 * (1 / 2 - 1 / p)) - ε) *
                (∑ c ∈ 𝓣, (eLpNorm (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
                  (ENNReal.ofReal p) volume).toReal ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
  obtain ⟨C_dec, hC_dec, hdec⟩ :=
    bourgainDemeter_signature_hypersurface_l2 hm hkm hε hp2 hp_hi hM hc₁ hc₁₂ hA
  exact ⟨C_dec, hC_dec, fun δ hδ0 hδ1 φ hC3 hsig 𝓣 h𝓣 f hf ↦
    (hdec δ hδ0 hδ1 φ hC3 hsig 𝓣 h𝓣 f hf).toReal_le zero_lt_two (by positivity)⟩

/-- Specialization of signature-$(m - k, k)$ $\ell^2(L^p)$ decoupling to the canonical model
hyperboloid $\Phi_{m, k}(x) = \frac{1}{2}\bigl(-\sum_{i < k} x_i^2 + \sum_{i \ge k} x_i^2\bigr)$. -/
theorem bourgainDemeter_modelHyperboloid_l2_decoupling {m k : ℕ}
    (hm : 1 ≤ m) (hkm : 2 * k ≤ m)
    {ε p A : ℝ}
    (hε : 0 < ε) (hp2 : 2 ≤ p)
    (hp_hi : p ≤ 2 * ((m : ℝ) + 2 - (k : ℝ)) / ((m : ℝ) - (k : ℝ)))
    (hA : 1 ≤ A) :
    ∃ C_dec : ℝ, 0 < C_dec ∧ ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∀ 𝓣, IsHypersurfaceCubeTiling m (Real.sqrt δ) 𝓣 → ∀ f,
        IsHypersurfaceDecouplingSupported (hypersurfaceModelHyperboloid m k) δ A 𝓣 f →
          HypersurfaceDecouplingBound 𝓣 f p 2
            (C_dec * δ ^ (-((k : ℝ) / 2 * (1 / 2 - 1 / p)) - ε)) := by
  obtain ⟨C_dec, hC_dec, hdec⟩ :=
    bourgainDemeter_signature_hypersurface_l2 hm hkm hε hp2 hp_hi
      (by positivity : 0 ≤ (m : ℝ) + 2) zero_lt_one le_rfl hA
  exact ⟨C_dec, hC_dec, fun δ hδ0 hδ1 𝓣 h𝓣 f hf ↦
    hdec δ hδ0 hδ1 (hypersurfaceModelHyperboloid m k)
      (hasBoundedC3NormOnUnitCube_modelHyperboloid m k)
      (hasPinchedHessianSignatureOnUnitCube_modelHyperboloid hkm) 𝓣 h𝓣 f hf⟩

/-- **Subcritical discrete exponential-sum restriction for signature-$(m - k, k)$ $C^3$
hypersurfaces** across $2 \le p \le \frac{2(m + 2 - k)}{m - k}$, with sharp frequency loss
$k (p / 2 - 1) + \varepsilon$. -/
theorem bourgainDemeter_signature_discrete_expSum_subcritical {m k : ℕ}
    (hm : 1 ≤ m) (hkm : 2 * k ≤ m)
    {ε p M c₁ c₂ : ℝ} (hε : 0 < ε) (hp2 : 2 ≤ p)
    (hp_hi : p ≤ 2 * ((m : ℝ) + 2 - (k : ℝ)) / ((m : ℝ) - (k : ℝ)))
    (hM : 0 ≤ M) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ φ : EuclideanSpace ℝ (Fin m) → ℝ,
      HasBoundedC3NormOnUnitCube m φ M →
      HasPinchedHessianSignatureOnUnitCube m k φ c₁ c₂ →
      ∀ {L R : ℝ}, 1 ≤ L → L ^ 2 ≤ R →
      ∀ {ι : Type*} (S : Finset ι) (η : ι → EuclideanSpace ℝ (Fin m)) (a : ι → ℂ),
        (∀ s ∈ S, η s ∈ unitFreqCube m) →
        (∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → L⁻¹ ≤ ‖η s₁ - η s₂‖) →
        hypersurfaceExpSumBoxIntegral S η φ a p R ≤
          C * L ^ ((k : ℝ) * (p / 2 - 1) + ε) * R ^ (m + 1) *
            (∑ s ∈ S, ‖a s‖ ^ 2) ^ (p / 2) := by
  have hp_pos : 0 < p := by linarith
  let ε' : ℝ := ε / (2 * p)
  have hε' : 0 < ε' := by dsimp only [ε']; positivity
  let β : ℝ := (k : ℝ) / 2 * (1 / 2 - 1 / p) + ε'
  have h12_nn : 0 ≤ 1 / (2 : ℝ) - 1 / p :=
    sub_nonneg.mpr (one_div_le_one_div_of_le two_pos hp2)
  have hβ : 0 ≤ β := add_nonneg (mul_nonneg (by positivity) h12_nn) hε'.le
  have hA : (1 : ℝ) ≤ max 4 (1 + M * (1 + Real.sqrt (m : ℝ))) :=
    by linarith [le_max_left (4 : ℝ) (1 + M * (1 + Real.sqrt (m : ℝ)))]
  obtain ⟨C_dec, hC_dec, hdec⟩ :=
    bourgainDemeter_signature_hypersurface_l2 hm hkm hε' hp2 hp_hi hM hc₁ hc₁₂ hA
  obtain ⟨C_br, hC_br, hbr⟩ := hypersurfaceExpSumBoxIntegral_le_of_decoupling hm hp2 hβ
  refine ⟨C_br * C_dec ^ p, by positivity,
    fun φ hC3 hsig {L R} hL hLR {ι} S η a hη_unit hsep ↦ ?_⟩
  have hb := hbr hM hC_dec φ hC3.lipschitz_unitFreqCube
    (fun δ hδ0 hδ1 𝓣 h𝓣 f hf ↦ by
      have hd := hdec δ hδ0 hδ1 φ hC3 hsig 𝓣 h𝓣 f hf
      rwa [show -((k : ℝ) / 2 * (1 / 2 - 1 / p)) - ε' = -β by dsimp only [β]; ring] at hd)
    hL hLR S η a hη_unit hsep
  have hexp : 2 * β * p = (k : ℝ) * (p / 2 - 1) + ε := by
    dsimp only [β, ε']
    field_simp [hp_pos.ne']
  rwa [hexp] at hb

/-- **Critical-exponent discrete exponential-sum restriction for signature-$(m - k, k)$ $C^3$
hypersurfaces** at $p_0 = \frac{2(m + 2 - k)}{m - k}$. -/
theorem bourgainDemeter_signature_discrete_expSum_critical {m k : ℕ}
    (hm : 1 ≤ m) (hkm : 2 * k ≤ m)
    {ε M c₁ c₂ : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) :
    let p₀ : ℝ := 2 * ((m : ℝ) + 2 - (k : ℝ)) / ((m : ℝ) - (k : ℝ))
    ∃ C : ℝ, 0 < C ∧ ∀ φ : EuclideanSpace ℝ (Fin m) → ℝ,
      HasBoundedC3NormOnUnitCube m φ M →
      HasPinchedHessianSignatureOnUnitCube m k φ c₁ c₂ →
      ∀ {L R : ℝ}, 1 ≤ L → L ^ 2 ≤ R →
      ∀ {ι : Type*} (S : Finset ι) (η : ι → EuclideanSpace ℝ (Fin m)) (a : ι → ℂ),
        (∀ s ∈ S, η s ∈ unitFreqCube m) →
        (∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → L⁻¹ ≤ ‖η s₁ - η s₂‖) →
        hypersurfaceExpSumBoxIntegral S η φ a p₀ R ≤
          C * L ^ (((m : ℝ) / 2 - ((m : ℝ) + 2) / p₀) * p₀ + ε) * R ^ (m + 1) *
            (∑ s ∈ S, ‖a s‖ ^ 2) ^ (p₀ / 2) := by
  intro p₀
  have hmk_pos : (0 : ℝ) < (m : ℝ) - (k : ℝ) := by
    have : k < m := by omega
    exact sub_pos.mpr (Nat.cast_lt.mpr this)
  have hm2k_pos : (0 : ℝ) < (m : ℝ) + 2 - (k : ℝ) := by linarith
  have hp₀2 : 2 ≤ p₀ := by dsimp only [p₀]; rw [le_div_iff₀ hmk_pos]; linarith
  obtain ⟨C, hC, hsub⟩ :=
    bourgainDemeter_signature_discrete_expSum_subcritical hm hkm hε hp₀2 le_rfl hM hc₁ hc₁₂
  have hexp : (k : ℝ) * (p₀ / 2 - 1) + ε = ((m : ℝ) / 2 - ((m : ℝ) + 2) / p₀) * p₀ + ε := by
    dsimp only [p₀]
    field_simp [hmk_pos.ne', hm2k_pos.ne']
    ring
  refine ⟨C, hC, fun φ hC3 hsig {L R} hL hLR {ι} S η a h1 h2 ↦ ?_⟩
  rw [← hexp]
  exact hsub φ hC3 hsig hL hLR S η a h1 h2

/-- **Critical and supercritical discrete exponential-sum restriction for signature-$(m - k, k)$
$C^3$ hypersurfaces** (Bourgain–Demeter, *J. Anal. Math.* **133** (2017), Theorem 2.4;
*Ann. of Math.* (2) **182** (2015), Theorems 1.1 and 1.3): for every $m \ge 1$, $2 k \le m$,
$\varepsilon > 0$, $p \ge \frac{2(m + 2 - k)}{m - k}$, $M \ge 0$, and $0 < c_1 \le c_2$, there
exists $C > 0$ such that every $C^3([-1, 1]^m)$ phase $\varphi$ of norm at most $M$ and
$(c_1, c_2)$-pinched Hessian of signature $k$ satisfies
$I_{p, R}(S, \eta, \varphi, a) \le C L^{(m / 2 - (m + 2) / p) p + \varepsilon} R^{m + 1}
(\sum_{s \in S} \lvert a_s \rvert^2)^{p / 2}$ across all $L \ge 1$, $R \ge L^2$, and
$L^{-1}$-separated configurations in $[-1, 1]^m$. -/
theorem bourgainDemeter_signature_discrete_expSum {m k : ℕ}
    (hm : 1 ≤ m) (hkm : 2 * k ≤ m)
    {ε p M c₁ c₂ : ℝ} (hε : 0 < ε)
    (hp : 2 * ((m : ℝ) + 2 - (k : ℝ)) / ((m : ℝ) - (k : ℝ)) ≤ p)
    (hM : 0 ≤ M) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ φ : EuclideanSpace ℝ (Fin m) → ℝ,
      HasBoundedC3NormOnUnitCube m φ M →
      HasPinchedHessianSignatureOnUnitCube m k φ c₁ c₂ →
      ∀ {L R : ℝ}, 1 ≤ L → L ^ 2 ≤ R →
      ∀ {ι : Type*} (S : Finset ι) (η : ι → EuclideanSpace ℝ (Fin m)) (a : ι → ℂ),
        (∀ s ∈ S, η s ∈ unitFreqCube m) →
        (∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → L⁻¹ ≤ ‖η s₁ - η s₂‖) →
        hypersurfaceExpSumBoxIntegral S η φ a p R ≤
          C * L ^ (((m : ℝ) / 2 - ((m : ℝ) + 2) / p) * p + ε) * R ^ (m + 1) *
            (∑ s ∈ S, ‖a s‖ ^ 2) ^ (p / 2) := by
  let p₀ : ℝ := 2 * ((m : ℝ) + 2 - (k : ℝ)) / ((m : ℝ) - (k : ℝ))
  have hmk_pos : (0 : ℝ) < (m : ℝ) - (k : ℝ) := by
    have : k < m := by omega
    exact sub_pos.mpr (Nat.cast_lt.mpr this)
  have hp₀2 : 2 ≤ p₀ := by dsimp only [p₀]; rw [le_div_iff₀ hmk_pos]; linarith
  have hp_pos : 0 < p := by linarith
  have hp₀_pos : 0 < p₀ := by linarith
  obtain ⟨C₀, hC₀, hcrit⟩ :=
    bourgainDemeter_signature_discrete_expSum_critical hm hkm hε hM hc₁ hc₁₂
  obtain ⟨C_sup, hC_sup, hsup⟩ :=
    hypersurfaceExpSumBoxIntegral_supercritical_of_endpoint hm hp₀2 hp
  have hexp : (((m : ℝ) / 2 - ((m : ℝ) + 2) / p₀) * p₀ + ε) + ((m : ℝ) / 2) * (p - p₀) =
      ((m : ℝ) / 2 - ((m : ℝ) + 2) / p) * p + ε := by
    field_simp [hp_pos.ne', hp₀_pos.ne']
    ring
  refine ⟨C_sup * C₀, mul_pos hC_sup hC₀, fun φ hC3 hsig {L R} hL hLR {ι} S η a h1 h2 ↦ ?_⟩
  have hup := hsup hC₀.le hL ((sq_nonneg L).trans hLR) S η φ a h1 h2
    (hcrit φ hC3 hsig hL hLR S η a h1 h2)
  rwa [hexp] at hup

/-- **Full-range ($2 \le p < \infty$) discrete exponential-sum restriction for
signature-$(m - k, k)$ $C^3$ hypersurfaces**: across all $p \ge 2$, the frequency loss exponent is
$\max\bigl(k (p / 2 - 1),\, (m / 2 - (m + 2) / p) p\bigr) + \varepsilon$. -/
theorem bourgainDemeter_signature_discrete_expSum_all {m k : ℕ}
    (hm : 1 ≤ m) (hkm : 2 * k ≤ m)
    {ε p M c₁ c₂ : ℝ} (hε : 0 < ε) (hp2 : 2 ≤ p)
    (hM : 0 ≤ M) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ φ : EuclideanSpace ℝ (Fin m) → ℝ,
      HasBoundedC3NormOnUnitCube m φ M →
      HasPinchedHessianSignatureOnUnitCube m k φ c₁ c₂ →
      ∀ {L R : ℝ}, 1 ≤ L → L ^ 2 ≤ R →
      ∀ {ι : Type*} (S : Finset ι) (η : ι → EuclideanSpace ℝ (Fin m)) (a : ι → ℂ),
        (∀ s ∈ S, η s ∈ unitFreqCube m) →
        (∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → L⁻¹ ≤ ‖η s₁ - η s₂‖) →
        hypersurfaceExpSumBoxIntegral S η φ a p R ≤
          C * L ^ (max ((k : ℝ) * (p / 2 - 1)) (((m : ℝ) / 2 - ((m : ℝ) + 2) / p) * p) + ε) *
            R ^ (m + 1) * (∑ s ∈ S, ‖a s‖ ^ 2) ^ (p / 2) := by
  let p₀ : ℝ := 2 * ((m : ℝ) + 2 - (k : ℝ)) / ((m : ℝ) - (k : ℝ))
  have hmk_pos : (0 : ℝ) < (m : ℝ) - (k : ℝ) := by
    have : k < m := by omega
    exact sub_pos.mpr (Nat.cast_lt.mpr this)
  have hp_pos : 0 < p := by linarith
  have hdiff : ((m : ℝ) / 2 - ((m : ℝ) + 2) / p) * p - (k : ℝ) * (p / 2 - 1) =
      ((m : ℝ) - (k : ℝ)) / 2 * (p - p₀) := by
    dsimp only [p₀]
    field_simp [hp_pos.ne', hmk_pos.ne']
    ring
  rcases le_or_gt p p₀ with hle | hgt
  · obtain ⟨C, hC, hsub⟩ :=
      bourgainDemeter_signature_discrete_expSum_subcritical hm hkm hε hp2 hle hM hc₁ hc₁₂
    have hle_exp : ((m : ℝ) / 2 - ((m : ℝ) + 2) / p) * p ≤ (k : ℝ) * (p / 2 - 1) := by
      have : ((m : ℝ) - (k : ℝ)) / 2 * (p - p₀) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hle)
      linarith
    refine ⟨C, hC, fun φ hC3 hsig {L R} hL hLR {ι} S η a h1 h2 ↦ ?_⟩
    rw [max_eq_left hle_exp]
    exact hsub φ hC3 hsig hL hLR S η a h1 h2
  · obtain ⟨C, hC, hsup⟩ :=
      bourgainDemeter_signature_discrete_expSum hm hkm hε hgt.le hM hc₁ hc₁₂
    have hge_exp : (k : ℝ) * (p / 2 - 1) ≤ ((m : ℝ) / 2 - ((m : ℝ) + 2) / p) * p := by
      have : 0 ≤ ((m : ℝ) - (k : ℝ)) / 2 * (p - p₀) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr hgt.le)
      linarith
    refine ⟨C, hC, fun φ hC3 hsig {L R} hL hLR {ι} S η a h1 h2 ↦ ?_⟩
    rw [max_eq_right hge_exp]
    exact hsup φ hC3 hsig hL hLR S η a h1 h2

end SignatureHypersurfaceDecoupling

end MeasureTheory
