module

public import PaperLib.Geometry.BoundedSymmetricDomain.HarishChandra
public import PaperLib.Geometry.BoundedSymmetricDomain.MatrixBallEmbedding

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Kronecker
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.LinearAlgebra.Matrix.Adjugate.FinTwo
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Polydisk Total Geodesy and the Rank-Two Contractive Matrix Domain

Composition and coordinate-slice closure for totally geodesic holomorphic Kähler maps, maximal
polydisk and minimal-disk total geodesy in `PaperLib.Complex.HarishChandraDomain`, and the
irreducible rank-`2` contractive matrix model `Complex.matrixTwoHarishChandraDomain`
($D^{\mathrm{I}}_{2,2}$). Binary `L²` product domains live in `HarishChandraProduct`.

## Main declarations

* `Complex.IsTotallyGeodesicHolomorphicMapOn.comp`,
  `Complex.isTotallyGeodesicHolomorphicMapOn_piLp_single`, `Complex.minimalDiskEmbedding`,
  `PaperLib.Complex.HarishChandraDomain.polydiskFrameEmbedding`,
  `Complex.standardPolydiskHarishChandraFamily`,
  `PaperLib.Complex.HarishChandraDomain.isTotallyGeodesicHolomorphicMapOn_polydiskFrameEmbedding`,
  `PaperLib.Complex.HarishChandraDomain.isTotallyGeodesicHolomorphicMapOn_minimalDiskEmbedding`.
* `Complex.matrixTwoHarishChandraDomain`, `Complex.isIrreducible_matrixTwoHarishChandraDomain`.
-/

public section

open Filter Function Metric Set
open scoped ComplexConjugate ContDiff Kronecker Matrix Topology

namespace Complex

open PaperLib.Complex

/-! ### Totally geodesic composition, factor slices, maximal polydisks, and minimal disks -/

section DiskAndPolydiskTotalGeodesy

/-- Composition of totally geodesic holomorphic maps between open subsets of finite-dimensional
complex Hilbert spaces is totally geodesic. -/
theorem IsTotallyGeodesicHolomorphicMapOn.comp {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁] [NormedAddCommGroup E₂]
    [InnerProductSpace ℂ E₂] [FiniteDimensional ℂ E₂] [NormedAddCommGroup E₃]
    [InnerProductSpace ℂ E₃] [FiniteDimensional ℂ E₃] {g₁ : E₁ → E₁ →ₗ⋆[ℂ] E₁ →ₗ[ℂ] ℂ}
    {g₂ : E₂ → E₂ →ₗ⋆[ℂ] E₂ →ₗ[ℂ] ℂ} {g₃ : E₃ → E₃ →ₗ⋆[ℂ] E₃ →ₗ[ℂ] ℂ} {U₁ : Set E₁}
    {U₂ : Set E₂} {U₃ : Set E₃} {F : E₁ → E₂} {G : E₂ → E₃} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hF : IsTotallyGeodesicHolomorphicMapOn g₁ g₂ U₁ U₂ F)
    (hG : IsTotallyGeodesicHolomorphicMapOn g₂ g₃ U₂ U₃ G) :
    IsTotallyGeodesicHolomorphicMapOn g₁ g₃ U₁ U₃ (G ∘ F) := by
  obtain ⟨hF_iso, hF_tg⟩ := isTotallyGeodesicHolomorphicMapOn_iff.mp hF
  obtain ⟨hFM, hFd, hF_met⟩ := isHolomorphicIsometryOn_iff.mp hF_iso
  obtain ⟨hG_iso, hG_tg⟩ := isTotallyGeodesicHolomorphicMapOn_iff.mp hG
  obtain ⟨hGM, hGd, hG_met⟩ := isHolomorphicIsometryOn_iff.mp hG_iso
  have hFc (z : E₁) (hz : z ∈ U₁) : ContDiffAt ℂ 2 F z :=
    (hFd.contDiffOn_of_finiteDimensional hU₁).contDiffAt (hU₁.mem_nhds hz)
  have hGc (z : E₁) (hz : z ∈ U₁) : ContDiffAt ℂ 2 G (F z) :=
    (hGd.contDiffOn_of_finiteDimensional hU₂).contDiffAt (hU₂.mem_nhds (hFM hz))
  have hcd (z : E₁) (hz : z ∈ U₁) (a : E₁) :
      fderiv ℂ (G ∘ F) z a = fderiv ℂ G (F z) (fderiv ℂ F z a) := by
    rw [fderiv_comp z ((hGc z hz).differentiableAt (by norm_num))
      ((hFc z hz).differentiableAt (by norm_num)), ContinuousLinearMap.comp_apply]
  refine isTotallyGeodesicHolomorphicMapOn_iff.mpr ⟨isHolomorphicIsometryOn_iff.mpr
    ⟨hGM.comp hFM, hGd.comp hFd hFM, fun z hz u v ↦ ?_⟩, fun z hz u v ↦ ?_⟩
  · rw [Function.comp_apply, hcd z hz u, hcd z hz v, hG_met (F z) (hFM hz), hF_met z hz]
  · have h0F := hF_tg z hz u v
    have h0G := hG_tg (F z) (hFM hz) (fderiv ℂ F z u) (fderiv ℂ F z v)
    rw [holomorphicSecondFundForm_def] at h0F h0G
    rw [holomorphicSecondFundForm_def, Function.comp_apply, hcd z hz u, hcd z hz v,
      hcd z hz (kahlerChristoffel g₁ z u v), TauCeti.fderiv_fderiv_comp_apply (hGc z hz) (hFc z hz),
      eq_sub_of_add_eq (sub_eq_zero.mp h0F), eq_sub_of_add_eq (sub_eq_zero.mp h0G), map_sub]; abel

private noncomputable def piLpSingleCLM {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
    [∀ k, NormedAddCommGroup (E k)] [∀ k, NormedSpace ℂ (E k)] (j : ι) : E j →L[ℂ] PiLp 2 E :=
  LinearMap.mkContinuous
    { toFun := PiLp.single 2 j
      map_add' := fun x y ↦ PiLp.ext fun k ↦ if hk : k = j then by subst hk; simp else by simp [hk]
      map_smul' := fun c x ↦ PiLp.ext fun k ↦
        if hk : k = j then by subst hk; simp else by simp [hk] }
    1 fun x ↦ by simp [PiLp.norm_single]

/-- Coordinate factor inclusion `PiLp.single 2 j` (`lam j = 1`) is a totally geodesic holomorphic
embedding into `scaledProductMetric D lam`. -/
theorem isTotallyGeodesicHolomorphicMapOn_piLp_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : ι → Type*} [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℂ (E k)]
    [∀ k, FiniteDimensional ℂ (E k)] (D : ∀ k, HarishChandraDomain (E k)) {lam : ι → ℝ}
    (hlam : ∀ k, 0 < lam k) {j : ι} (hj : lam j = 1) :
    IsTotallyGeodesicHolomorphicMapOn (D j).kahlerMetric (scaledProductMetric D lam)
      (D j).domain (piLpDomain fun k ↦ (D k).domain) (PiLp.single 2 j) := by
  let S : E j →L[ℂ] PiLp 2 E := piLpSingleCLM j
  have hS_coe : (S : E j → PiLp 2 E) = PiLp.single 2 j := rfl
  have hfd : fderiv ℂ (PiLp.single 2 j : E j → PiLp 2 E) = fun _ ↦ S := by
    rw [← hS_coe]; exact funext fun _ ↦ S.fderiv
  have hM : MapsTo (PiLp.single 2 j) (D j).domain (piLpDomain fun k ↦ (D k).domain) :=
    fun x hx ↦ mem_piLpDomain_iff.mpr fun k ↦ by
      by_cases hk : k = j; · subst hk; simpa using hx
      · simp [hk, (D k).zero_mem_domain]
  refine isTotallyGeodesicHolomorphicMapOn_iff.mpr ⟨isHolomorphicIsometryOn_iff.mpr
    ⟨hM, hS_coe ▸ S.differentiable.differentiableOn, fun x hx u v ↦ ?_⟩, fun x hx u v ↦ ?_⟩
  · rw [congr_fun hfd x, scaledProductMetric_apply D lam (hM hx), Finset.sum_eq_single j
      (fun k _ hkj ↦ by simp [S, piLpSingleCLM, hkj]) (fun h ↦ (h (Finset.mem_univ j)).elim)]
    simp [S, piLpSingleCLM, hj]
  · have h2f : fderiv ℂ (fderiv ℂ (PiLp.single 2 j : E j → PiLp 2 E)) x u v = 0 := by
      rw [hfd]; simp
    rw [holomorphicSecondFundForm_def, h2f, zero_add, congr_fun hfd x]
    refine sub_eq_zero.mpr (PiLp.ext fun k ↦ ?_)
    rw [kahlerChristoffel_scaledProductMetric_apply D hlam (hM hx)]
    if hk : k = j then subst hk; simp [S, piLpSingleCLM] else simp [S, piLpSingleCLM, hk]

/-- Linear minimal-disk map `ζ ↦ ζ • e` associated with a vector `e : E`. -/
def minimalDiskEmbedding {E : Type*} [SMul ℂ E] (e : E) (ζ : ℂ) : E := ζ • e

theorem minimalDiskEmbedding_def {E : Type*} [SMul ℂ E] (e : E) (ζ : ℂ) :
    minimalDiskEmbedding e ζ = ζ • e := by rfl

@[simp, grind =] theorem minimalDiskEmbedding_apply {E : Type*} [SMul ℂ E] (e : E) (ζ : ℂ) :
    minimalDiskEmbedding e ζ = ζ • e := by rfl

/-- Constant family `fun _ : Fin n ↦ unitDiskHarishChandraDomain` modeling the standard polydisk. -/
noncomputable def standardPolydiskHarishChandraFamily (n : ℕ) :
    Fin n → HarishChandraDomain ℂ := fun _ ↦ unitDiskHarishChandraDomain

theorem standardPolydiskHarishChandraFamily_def (n : ℕ) :
    standardPolydiskHarishChandraFamily n = fun _ ↦ unitDiskHarishChandraDomain := by rfl

@[simp] theorem standardPolydiskHarishChandraFamily_apply (n : ℕ) (i : Fin n) :
    standardPolydiskHarishChandraFamily n i = unitDiskHarishChandraDomain := by rfl

end DiskAndPolydiskTotalGeodesy
end Complex

namespace PaperLib.Complex.HarishChandraDomain

open _root_.Complex

section PolydiskFrame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  (D : HarishChandraDomain E)
/-- Linear polydisk frame map `ζ ↦ ∑ i, ζ i • e i` for `e : Fin D.rank → E`. -/
noncomputable def polydiskFrameEmbedding (e : Fin D.rank → E)
    (ζ : PiLp 2 fun _ : Fin D.rank ↦ ℂ) : E := ∑ i, ζ i • e i

theorem polydiskFrameEmbedding_def (e : Fin D.rank → E) (ζ : PiLp 2 fun _ : Fin D.rank ↦ ℂ) :
    D.polydiskFrameEmbedding e ζ = ∑ i, ζ i • e i := by rfl

@[simp, grind =] theorem polydiskFrameEmbedding_apply (e : Fin D.rank → E)
    (ζ : PiLp 2 fun _ : Fin D.rank ↦ ℂ) : D.polydiskFrameEmbedding e ζ = ∑ i, ζ i • e i := by rfl

private lemma isUnitTripotent_of_pairwise_isBoxOrthogonal {v : Fin D.rank → E}
    (hnorm : ∀ i, ‖v i‖ = 1) (horth : Pairwise fun i j ↦ D.jordan.IsBoxOrthogonal (v i) (v j))
    (i₀ : Fin D.rank) : D.jordan.IsUnitTripotent (v i₀) := by
  choose f s hf hfo hs_nn hveq _ using fun j ↦ D.exists_spectral_frame (v j)
  have hex (j : Fin D.rank) : ∃ a, s j a ≠ 0 := by
    by_contra hall; push Not at hall
    have hv0 : v j = 0 := by rw [hveq j]; simp [hall]
    have h1 := hnorm j; rw [hv0, norm_zero] at h1; exact zero_ne_one h1
  choose a_nz ha_nz using hex
  have hcross {j k a b : Fin D.rank} (hjk : j ≠ k) (hja : s j a ≠ 0) (hkb : s k b ≠ 0) :
      D.jordan.IsBoxOrthogonal (f j a) (f k b) := by
    have hjk_o : D.jordan.IsBoxOrthogonal (v j) (v k) := horth hjk
    rw [hveq j] at hjk_o
    have h1 : D.jordan.IsBoxOrthogonal (f j a) (v k) :=
      PaperLib.Complex.HermitianJordanTriple.isBoxOrthogonal_of_sum_smul D.jordan (hf j)
        (fun x y hxy ↦ hfo j x y hxy) hjk_o (ofReal_ne_zero.mpr hja)
    have hkj_o : D.jordan.IsBoxOrthogonal (v k) (f j a) :=
      (PaperLib.Complex.HermitianJordanTriple.isBoxOrthogonal_comm D.jordan _ _).mp h1
    rw [hveq k] at hkj_o
    have h2 : D.jordan.IsBoxOrthogonal (f k b) (f j a) :=
      PaperLib.Complex.HermitianJordanTriple.isBoxOrthogonal_of_sum_smul D.jordan (hf k)
        (fun x y hxy ↦ hfo k x y hxy) hkj_o (ofReal_ne_zero.mpr hkb)
    exact (PaperLib.Complex.HermitianJordanTriple.isBoxOrthogonal_comm D.jordan _ _).mp h2
  have huniq : ∀ a₁ a₂, s i₀ a₁ ≠ 0 → s i₀ a₂ ≠ 0 → a₁ = a₂ := by
    intro a₁ a₂ h₁ h₂; by_contra! hne
    let g : Fin (D.rank + 1) → E := Fin.lastCases (f i₀ a₂)
      fun k ↦ if k = i₀ then f i₀ a₁ else f k (a_nz k)
    have hg_ut (m : Fin (D.rank + 1)) : D.jordan.IsUnitTripotent (g m) := by
      induction m using Fin.lastCases with
      | last => dsimp only [g]; rw [Fin.lastCases_last]; exact hf i₀ a₂
      | cast k => dsimp only [g]; rw [Fin.lastCases_castSucc]; split_ifs <;> exact hf _ _
    have hg_orth (m₁ m₂ : Fin (D.rank + 1)) (hm : m₁ ≠ m₂) :
        D.jordan.IsBoxOrthogonal (g m₁) (g m₂) := by
      induction m₁ using Fin.lastCases with
      | last =>
        induction m₂ using Fin.lastCases with
        | last => exact (hm rfl).elim
        | cast k₂ =>
          dsimp only [g]; rw [Fin.lastCases_last, Fin.lastCases_castSucc]
          split_ifs with hk₂
          · exact hfo i₀ a₂ a₁ hne.symm
          · exact hcross (Ne.symm hk₂) h₂ (ha_nz k₂)
      | cast k₁ =>
        induction m₂ using Fin.lastCases with
        | last =>
          dsimp only [g]; rw [Fin.lastCases_last, Fin.lastCases_castSucc]
          split_ifs with hk₁
          · exact hfo i₀ a₁ a₂ hne
          · exact hcross hk₁ (ha_nz k₁) h₂
        | cast k₂ =>
          have hk₁₂ : k₁ ≠ k₂ := fun h ↦ hm (congrArg Fin.castSucc h)
          dsimp only [g]; rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
          by_cases hk₁ : k₁ = i₀ <;> by_cases hk₂ : k₂ = i₀ <;>
            simp only [hk₁, hk₂, ite_true, ite_false]
          · exact (hk₁₂ (hk₁.trans hk₂.symm)).elim
          · subst hk₁; exact hcross hk₁₂ h₁ (ha_nz k₂)
          · subst hk₂; exact hcross hk₁₂ (ha_nz k₁) h₁
          · exact hcross hk₁₂ (ha_nz k₁) (ha_nz k₂)
    have hle := D.card_le_rank_of_isUnitTripotent g hg_ut hg_orth
    omega
  have hv_single : v i₀ = (s i₀ (a_nz i₀) : ℂ) • f i₀ (a_nz i₀) := by
    rw [hveq i₀, Finset.sum_eq_single (a_nz i₀) (fun b _ hb ↦ ?_)
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    have hsb : s i₀ b = 0 := by by_contra hnb; exact hb (huniq b (a_nz i₀) hnb (ha_nz i₀))
    simp [hsb]
  have hs1 : s i₀ (a_nz i₀) = 1 := by
    have hn := hnorm i₀
    rw [hv_single, norm_smul, norm_real, Real.norm_of_nonneg (hs_nn i₀ _),
      (hf i₀ _).norm_eq_one, mul_one] at hn
    exact hn
  rw [hv_single, hs1, ofReal_one, one_smul]
  exact hf i₀ (a_nz i₀)

private lemma isHolomorphicIsometryOn_polydiskFrameEmbedding {e : Fin D.rank → E}
    (he : ∀ i, D.jordan.IsUnitTripotent (e i))
    (horth : ∀ i j, i ≠ j → D.jordan.IsBoxOrthogonal (e i) (e j)) :
    IsHolomorphicIsometryOn
      (scaledProductMetric (standardPolydiskHarishChandraFamily D.rank) fun _ ↦ 1) D.kahlerMetric
      (piLpDomain fun i ↦ (standardPolydiskHarishChandraFamily D.rank i).domain) D.domain
      (D.polydiskFrameEmbedding e) := by
  let fam := standardPolydiskHarishChandraFamily D.rank
  let lam : Fin D.rank → ℝ := fun _ ↦ 1; let U := piLpDomain fun i ↦ (fam i).domain
  have hU_open : IsOpen U := isOpen_piLpDomain fun i ↦ (fam i).isOpen_domain
  let L : (PiLp 2 fun _ : Fin D.rank ↦ ℂ) →L[ℂ] E :=
    ∑ i, (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin D.rank ↦ ℂ) i).smulRight (e i)
  have hL_coe : (L : (PiLp 2 fun _ : Fin D.rank ↦ ℂ) → E) = D.polydiskFrameEmbedding e := by
    ext ζ; simp [L]
  have hM : MapsTo (D.polydiskFrameEmbedding e) U D.domain := fun z hz ↦
    D.sum_smul_mem_domain_of_isUnitTripotent he horth fun i ↦
      mem_ball_zero_iff.mp (by simpa [fam] using mem_piLpDomain_iff.mp hz i)
  have hpot_eq (w : PiLp 2 fun _ : Fin D.rank ↦ ℂ) (hw : w ∈ U) :
      D.kahlerPotential (L w) = scaledProductPotential fam lam w := by
    have hwi (i : Fin D.rank) : ‖w i‖ < 1 :=
      mem_ball_zero_iff.mp (by simpa [fam] using mem_piLpDomain_iff.mp hw i)
    have hpos (i : Fin D.rank) : 0 < 1 - ‖w i‖ ^ 2 := by nlinarith [hwi i, norm_nonneg (w i)]
    have hgen : (D.genericNorm (L w) (L w)).re = ∏ i, (1 - ‖w i‖ ^ 2) := by
      have hg := D.genericNorm_sum_isUnitTripotent e he horth (fun i ↦ w i) (fun i ↦ w i)
      have hpr : ∏ i, (1 - w i * starRingEnd ℂ (w i)) = ((∏ i, (1 - ‖w i‖ ^ 2) : ℝ) : ℂ) := by
        rw [ofReal_prod]; exact Finset.prod_congr rfl fun i _ ↦ by rw [mul_conj']; push_cast; rfl
      rw [show L w = ∑ i, w i • e i by simp [L], hg, hpr, ofReal_re]
    rw [D.kahlerPotential_def, hgen, Real.log_prod fun i _ ↦ (hpos i).ne',
      ← Finset.sum_neg_distrib, scaledProductPotential_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [lam, fam, HarishChandraDomain.kahlerPotential_def, unitBallGenericNorm_def,
      inner_self_eq_norm_sq_to_K, ← ofReal_pow]
  refine isHolomorphicIsometryOn_iff.mpr
    ⟨hM, hL_coe ▸ L.differentiable.differentiableOn, fun z hz u v ↦ ?_⟩
  have hev : scaledProductPotential fam lam =ᶠ[𝓝 z] (D.kahlerPotential ∘ L) := by
    filter_upwards [hU_open.mem_nhds hz] with w hw; exact (hpot_eq w hw).symm
  have hLz_mem : L z ∈ D.domain := by rw [congr_fun hL_coe z]; exact hM hz
  have hcd : ContDiffAt ℝ 2 D.kahlerPotential (L z) :=
    (D.contDiffOn_kahlerPotential.contDiffAt (D.isOpen_domain.mem_nhds hLz_mem)).of_le le_top
  rw [scaledProductMetric_def, congr($(TauCeti.leviForm_congr_of_eventuallyEq hev) u v),
    TauCeti.leviForm_comp_apply hcd (L.contDiff.contDiffAt.of_le le_top), L.fderiv,
    ← hL_coe, L.fderiv, D.kahlerMetric_def]

/-- **Maximal polydisk total geodesy**: for any maximal orthogonal unit-tripotent frame `e`,
`D.polydiskFrameEmbedding e` is a totally geodesic holomorphic embedding of the standard polydisk
into `(D.domain, D.kahlerMetric)`. -/
theorem isTotallyGeodesicHolomorphicMapOn_polydiskFrameEmbedding {e : Fin D.rank → E}
    (he : ∀ i, D.jordan.IsUnitTripotent (e i))
    (horth : ∀ i j, i ≠ j → D.jordan.IsBoxOrthogonal (e i) (e j)) :
    IsTotallyGeodesicHolomorphicMapOn
      (scaledProductMetric (standardPolydiskHarishChandraFamily D.rank) fun _ ↦ 1) D.kahlerMetric
      (piLpDomain fun i ↦ (standardPolydiskHarishChandraFamily D.rank i).domain) D.domain
      (D.polydiskFrameEmbedding e) := by
  let fam := standardPolydiskHarishChandraFamily D.rank; let lam : Fin D.rank → ℝ := fun _ ↦ 1
  have hlam : ∀ i, 0 < lam i := fun _ ↦ one_pos
  let L : (PiLp 2 fun _ : Fin D.rank ↦ ℂ) →L[ℂ] E :=
    ∑ i, (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin D.rank ↦ ℂ) i).smulRight (e i)
  have hL_coe : (L : (PiLp 2 fun _ : Fin D.rank ↦ ℂ) → E) = D.polydiskFrameEmbedding e := by
    ext ζ; simp [L]
  have hfd : fderiv ℂ (D.polydiskFrameEmbedding e) = fun _ ↦ L := hL_coe ▸ funext fun _ ↦ L.fderiv
  have hiso := D.isHolomorphicIsometryOn_polydiskFrameEmbedding he horth
  have hg_poly := isKahlerPotentialMetricOn_scaledProductMetric fam hlam
  refine isTotallyGeodesicHolomorphicMapOn_iff.mpr ⟨hiso, fun z hz u v ↦ ?_⟩
  let ε (i : Fin D.rank) : PiLp 2 fun _ : Fin D.rank ↦ ℂ := PiLp.single 2 i (1 : ℂ)
  have hε_ne (i : Fin D.rank) : ε i ≠ 0 := fun h0 ↦
    (one_ne_zero (α := ℂ)) (by simpa [ε] using congrArg (fun x : PiLp 2 (fun _ ↦ ℂ) ↦ x i) h0)
  let g (i : Fin D.rank) : ℝ := (scaledProductMetric fam lam z (ε i) (ε i)).re
  have hg_pos (i : Fin D.rank) : 0 < g i := re_scaledProductMetric_pos fam hlam hz (hε_ne i)
  let c (i : Fin D.rank) : ℂ := (((Real.sqrt (g i))⁻¹ : ℝ) : ℂ)
  have hc_ne (i : Fin D.rank) : c i ≠ 0 :=
    ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (hg_pos i)).ne')
  let wv (i : Fin D.rank) : PiLp 2 fun _ : Fin D.rank ↦ ℂ := c i • ε i
  have hwv_single (i : Fin D.rank) : wv i = PiLp.single 2 i (c i) := by
    ext k; by_cases hk : k = i <;> simp [wv, ε, hk]
  have hg_wv (i : Fin D.rank) : (scaledProductMetric fam lam z (wv i) (wv i)).re = 1 := by
    have h1 : scaledProductMetric fam lam z (wv i) (wv i) =
        (((Real.sqrt (g i))⁻¹ ^ 2 : ℝ) : ℂ) * scaledProductMetric fam lam z (ε i) (ε i) := by
      simp only [wv, c, map_smul, map_smulₛₗ, LinearMap.smul_apply, conj_ofReal, smul_eq_mul]
      push_cast; ring
    rw [h1, re_ofReal_mul, inv_pow, Real.sq_sqrt (hg_pos i).le]
    exact inv_mul_cancel₀ (hg_pos i).ne'
  let ψ := D.symmetry (D.polydiskFrameEmbedding e z)
  have hLz : D.polydiskFrameEmbedding e z ∈ D.domain := (isHolomorphicIsometryOn_iff.mp hiso).1 hz
  have hψ_bihol := D.isBiholomorphicOn_symmetry _ hLz
  have hψ_iso := D.isHolomorphicIsometryOn_symmetry hLz
  let v_0 (i : Fin D.rank) : E := fderiv ℂ ψ (D.polydiskFrameEmbedding e z) (L (wv i))
  have hv_norm (i : Fin D.rank) : ‖v_0 i‖ = 1 := by
    have hm1 := (isHolomorphicIsometryOn_iff.mp hψ_iso).2.2 _ hLz (L (wv i)) (L (wv i))
    have hm2 := (isHolomorphicIsometryOn_iff.mp hiso).2.2 z hz (wv i) (wv i)
    rw [congr_fun hfd z] at hm2
    rw [D.symmetry_self _ hLz, D.kahlerMetric_zero, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, ← ofReal_pow, hm2] at hm1
    have hsq : ‖v_0 i‖ ^ 2 = 1 := by
      simpa only [ofReal_re] using (congrArg Complex.re hm1).trans (hg_wv i)
    nlinarith [norm_nonneg (v_0 i)]
  have hσ_eq_zero_of_re {a b : PiLp 2 fun _ : Fin D.rank ↦ ℂ}
      (h0 : (D.kahlerMetric (D.polydiskFrameEmbedding e z)
        (holomorphicSecondFundForm (scaledProductMetric fam lam) D.kahlerMetric
          (D.polydiskFrameEmbedding e) z a b)
        (holomorphicSecondFundForm (scaledProductMetric fam lam) D.kahlerMetric
          (D.polydiskFrameEmbedding e) z a b)).re ≤ 0) :
      holomorphicSecondFundForm (scaledProductMetric fam lam) D.kahlerMetric
        (D.polydiskFrameEmbedding e) z a b = 0 := by
    by_contra hne; linarith [D.re_kahlerMetric_pos hLz hne]
  have hoff (i j : Fin D.rank) (hij : i ≠ j) :
      holomorphicSecondFundForm (scaledProductMetric fam lam) D.kahlerMetric
        (D.polydiskFrameEmbedding e) z (ε i) (ε j) = 0 ∧
      D.jordan.IsBoxOrthogonal (v_0 i) (v_0 j) := by
    have hc_poly1 : kahlerBisectionalCurvature (scaledProductMetric fam lam) z (ε i) (ε j) = 0 :=
      kahlerBisectionalCurvature_scaledProductMetric_single_of_ne fam hlam hz hij 1 1
    have hg1 := hiso.re_holomorphicSecondFundForm_self_eq hg_poly D.isKahlerPotentialMetricOn hz
      (ε i) (ε j)
    have hle1 := D.kahlerBisectionalCurvature_nonpos hLz
      (fderiv ℂ (D.polydiskFrameEmbedding e) z (ε i))
      (fderiv ℂ (D.polydiskFrameEmbedding e) z (ε j))
    have hσij : holomorphicSecondFundForm (scaledProductMetric fam lam) D.kahlerMetric
        (D.polydiskFrameEmbedding e) z (ε i) (ε j) = 0 :=
      hσ_eq_zero_of_re (by linarith)
    have hc_poly2 : kahlerBisectionalCurvature (scaledProductMetric fam lam) z (wv i) (wv j) = 0 :=
      by rw [hwv_single i, hwv_single j]
         exact kahlerBisectionalCurvature_scaledProductMetric_single_of_ne fam hlam hz hij _ _
    have hg2 := hiso.re_holomorphicSecondFundForm_self_eq hg_poly D.isKahlerPotentialMetricOn hz
      (wv i) (wv j)
    have hle2 := D.kahlerBisectionalCurvature_nonpos hLz
      (fderiv ℂ (D.polydiskFrameEmbedding e) z (wv i))
      (fderiv ℂ (D.polydiskFrameEmbedding e) z (wv j))
    have hR0 : kahlerBisectionalCurvature D.kahlerMetric (D.polydiskFrameEmbedding e z)
        (L (wv i)) (L (wv j)) = 0 := by
      have hnn : 0 ≤ (D.kahlerMetric (D.polydiskFrameEmbedding e z)
          (holomorphicSecondFundForm (scaledProductMetric fam lam) D.kahlerMetric
            (D.polydiskFrameEmbedding e) z (wv i) (wv j))
          (holomorphicSecondFundForm (scaledProductMetric fam lam) D.kahlerMetric
            (D.polydiskFrameEmbedding e) z (wv i) (wv j))).re := by
        by_contra hlt; have h0 := hσ_eq_zero_of_re (le_of_not_ge hlt); simp [h0] at hlt
      rw [congr_fun hfd z] at hg2 hle2; linarith
    have hRψ := hψ_bihol.kahlerBisectionalCurvature_eq D.isKahlerPotentialMetricOn
      D.isKahlerPotentialMetricOn hψ_iso hLz (L (wv i)) (L (wv j))
    rw [D.symmetry_self _ hLz, D.kahlerBisectionalCurvature_zero, hR0] at hRψ
    exact ⟨hσij, D.jordan.isBoxOrthogonal_iff.mpr
      ((D.jordan.re_inner_triple_self_eq_zero_iff (v_0 i) (v_0 j)).mp (by linarith))⟩
  have hv_ut (i : Fin D.rank) : D.jordan.IsUnitTripotent (v_0 i) :=
    D.isUnitTripotent_of_pairwise_isBoxOrthogonal hv_norm (fun i j hij ↦ (hoff i j hij).2) i
  have hdiag (i : Fin D.rank) : holomorphicSecondFundForm (scaledProductMetric fam lam)
      D.kahlerMetric (D.polydiskFrameEmbedding e) z (ε i) (ε i) = 0 := by
    have hR_amb : kahlerBisectionalCurvature D.kahlerMetric (D.polydiskFrameEmbedding e z)
        (fderiv ℂ (D.polydiskFrameEmbedding e) z (wv i))
        (fderiv ℂ (D.polydiskFrameEmbedding e) z (wv i)) = -2 := by
      rw [congr_fun hfd z]
      have hRψ := hψ_bihol.kahlerBisectionalCurvature_eq D.isKahlerPotentialMetricOn
        D.isKahlerPotentialMetricOn hψ_iso hLz (L (wv i)) (L (wv i))
      rwa [D.symmetry_self _ hLz, D.kahlerBisectionalCurvature_zero_unitTripotent (hv_ut i),
        eq_comm] at hRψ
    have hzi : z i ∈ unitDiskHarishChandraDomain.domain := by
      simpa [fam] using mem_piLpDomain_iff.mp hz i
    have hdisk_curv : kahlerBisectionalCurvature unitDiskHarishChandraDomain.kahlerMetric (z i)
        (c i) (c i) = -2 * (unitDiskHarishChandraDomain.kahlerMetric (z i) (c i) (c i)).re ^ 2 := by
      have hlo := unitDiskHarishChandraDomain.neg_two_mul_sq_le_kahlerBisectionalCurvature_self
        hzi (c i)
      have hhi :=
        unitDiskHarishChandraDomain.kahlerBisectionalCurvature_self_le_neg_two_div_rank_mul_sq
          hzi (c i)
      rw [unitDiskHarishChandraDomain_rank, Nat.cast_one, div_one] at hhi; linarith
    have hdisk_met : (unitDiskHarishChandraDomain.kahlerMetric (z i) (c i) (c i)).re = 1 := by
      have hm := congrArg Complex.re (scaledProductMetric_apply fam lam hz (wv i) (wv i))
      rw [hg_wv i, hwv_single i, Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki])
        (fun h ↦ (h (Finset.mem_univ i)).elim)] at hm
      simpa [lam, fam] using hm.symm
    have hR_poly : kahlerBisectionalCurvature (scaledProductMetric fam lam) z (wv i) (wv i) = -2 :=
      by rw [kahlerBisectionalCurvature_scaledProductMetric fam hlam hz, hwv_single i,
           Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki])
             (fun h ↦ (h (Finset.mem_univ i)).elim)]
         simp [lam, fam, hdisk_curv, hdisk_met]
    have hg := hiso.re_holomorphicSecondFundForm_self_eq hg_poly D.isKahlerPotentialMetricOn hz
      (wv i) (wv i)
    have hσ_wv : holomorphicSecondFundForm (scaledProductMetric fam lam) D.kahlerMetric
        (D.polydiskFrameEmbedding e) z (wv i) (wv i) = 0 :=
      hσ_eq_zero_of_re (by linarith)
    rw [show wv i = c i • ε i from rfl, holomorphicSecondFundForm_smul_left,
      holomorphicSecondFundForm_smul_right, smul_smul] at hσ_wv
    exact (smul_eq_zero.mp hσ_wv).resolve_left (mul_ne_zero (hc_ne i) (hc_ne i))
  have hbasis (i j : Fin D.rank) : holomorphicSecondFundForm (scaledProductMetric fam lam)
      D.kahlerMetric (D.polydiskFrameEmbedding e) z (ε i) (ε j) = 0 := by
    if hij : i = j then subst hij; exact hdiag i else exact (hoff i j hij).1
  have hexp (x : PiLp 2 fun _ : Fin D.rank ↦ ℂ) : x = ∑ i, x i • ε i := PiLp.ext fun k ↦ by
    have hk := map_sum (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin D.rank ↦ ℂ) k) (fun i ↦ x i • ε i)
      Finset.univ
    rw [show (∑ i, x i • ε i) k = ∑ i, (x i • ε i) k from hk, Finset.sum_eq_single k
      (fun j _ hjk ↦ by simp [ε, hjk.symm]) (fun h ↦ (h (Finset.mem_univ k)).elim)]; simp [ε]
  have hsum_r (i : Fin D.rank) (s : Finset (Fin D.rank)) :
      holomorphicSecondFundForm (scaledProductMetric fam lam) D.kahlerMetric
        (D.polydiskFrameEmbedding e) z (ε i) (∑ j ∈ s, v j • ε j) = 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert b s hb ih =>
      rw [Finset.sum_insert hb, holomorphicSecondFundForm_add_right hg_poly
        D.isKahlerPotentialMetricOn (isHolomorphicIsometryOn_iff.mp hiso).1
        (isHolomorphicIsometryOn_iff.mp hiso).2.1 hz,
        holomorphicSecondFundForm_smul_right, hbasis i b, smul_zero, ih, zero_add]
  have hsum_l (s : Finset (Fin D.rank)) :
      holomorphicSecondFundForm (scaledProductMetric fam lam) D.kahlerMetric
        (D.polydiskFrameEmbedding e) z (∑ i ∈ s, u i • ε i) (∑ j, v j • ε j) = 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, holomorphicSecondFundForm_add_left,
        holomorphicSecondFundForm_smul_left, hsum_r a, smul_zero, ih, zero_add]
  change holomorphicSecondFundForm (scaledProductMetric fam lam) D.kahlerMetric
    (D.polydiskFrameEmbedding e) z u v = 0
  rw [hexp u, hexp v]; exact hsum_l Finset.univ

/-- **Minimal-disk total geodesy**: for any unit tripotent `e₀` of `D.jordan`,
`minimalDiskEmbedding e₀` embeds `(ball 0 1, unitDiskHarishChandraDomain.kahlerMetric)` totally
geodesically into `(D.domain, D.kahlerMetric)`. -/
theorem isTotallyGeodesicHolomorphicMapOn_minimalDiskEmbedding {e₀ : E}
    (he₀ : D.jordan.IsUnitTripotent e₀) :
    IsTotallyGeodesicHolomorphicMapOn unitDiskHarishChandraDomain.kahlerMetric D.kahlerMetric
      (Metric.ball (0 : ℂ) 1) D.domain (minimalDiskEmbedding e₀) := by
  obtain ⟨e, i₀, he, horth, rfl⟩ := D.exists_frame_mem_of_isUnitTripotent he₀
  let fam := standardPolydiskHarishChandraFamily D.rank
  have hlam : ∀ i : Fin D.rank, 0 < (fun _ ↦ (1 : ℝ)) i := fun _ ↦ one_pos
  have hsingle := isTotallyGeodesicHolomorphicMapOn_piLp_single fam hlam (j := i₀) rfl
  have hpoly := D.isTotallyGeodesicHolomorphicMapOn_polydiskFrameEmbedding he horth
  have hcomp := hsingle.comp (fam i₀).isOpen_domain
    (isOpen_piLpDomain fun i ↦ (fam i).isOpen_domain) hpoly
  have hfn : D.polydiskFrameEmbedding e ∘ PiLp.single 2 i₀ = minimalDiskEmbedding (e i₀) := by
    ext ζ
    rw [Function.comp_apply, D.polydiskFrameEmbedding_apply, minimalDiskEmbedding_apply,
      Finset.sum_eq_single i₀ (fun j _ hji ↦ by simp [hji])
        (fun h ↦ (h (Finset.mem_univ i₀)).elim)]
    simp
  have hdom : (fam i₀).domain = Metric.ball (0 : ℂ) 1 := by simp [fam]
  have hmet : (fam i₀).kahlerMetric = unitDiskHarishChandraDomain.kahlerMetric := rfl
  rwa [hfn, hdom, hmet] at hcomp

end PolydiskFrame

end PaperLib.Complex.HarishChandraDomain

namespace Complex

open PaperLib.Complex

/-! ### Classical rank-`2` contractive matrix Harish-Chandra model and irreducibility -/

section MatrixTwoHarishChandra
local notation "Mat2" => EuclideanSpace ℂ (Fin 2 × Fin 2)
local notation "SqMat2" => Matrix (Fin 2) (Fin 2) ℂ
private lemma toMatrixTwo_triple (X Y Z : Mat2) : toMatrixTwo (matrixTwoJordanTriple.triple X Y Z)
    = toMatrixTwo X * (toMatrixTwo Y)ᴴ * toMatrixTwo Z + toMatrixTwo Z * (toMatrixTwo Y)ᴴ *
    toMatrixTwo X := by
  have hm (W : Mat2) : (Matrix.of fun i j ↦ W.ofLp (i, j)) = toMatrixTwo W :=
    Matrix.ext fun i j ↦ (toMatrixTwo_apply W i j).symm
  ext r s; have h := congrFun (congrFun (matrixTwoJordanTriple_triple_matrix X Y Z) r) s
  rwa [hm X, hm Y, hm Z, hm (matrixTwoJordanTriple.triple X Y Z)] at h

private lemma tr_conj_mul_self_mat2 (Z : Mat2) : ((toMatrixTwo Z)ᴴ * toMatrixTwo Z).trace = ((‖Z‖ ^
    2 : ℝ) : ℂ) := by
  rw [← inner_eq_trace_conjTranspose_mul_toMatrixTwo, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ofReal_pow]

private lemma eq_zero_of_conj_mul_self_trace_zero {M : SqMat2} (h : (Mᴴ * M).trace = 0) : M = 0 :=
    by
  have hn := tr_conj_mul_self_mat2 (toMatrixTwo.symm M)
  rw [toMatrixTwo_toMatrixTwo_symm, h] at hn
  simpa using congrArg toMatrixTwo
    (norm_eq_zero.mp (sq_eq_zero_iff.mp (ofReal_injective (hn.symm.trans ofReal_zero.symm))))

private lemma mat2_tripotent_cube {E₀ : Mat2} (hE : matrixTwoJordanTriple.IsUnitTripotent E₀) :
    toMatrixTwo E₀ * (toMatrixTwo E₀)ᴴ * toMatrixTwo E₀ = toMatrixTwo E₀ ∧ (toMatrixTwo E₀ *
    (toMatrixTwo E₀)ᴴ).trace = 1 := by
  have ht := congrArg toMatrixTwo hE.triple_self
  rw [toMatrixTwo_triple, map_smul, ← two_smul ℂ] at ht
  refine ⟨(smul_right_inj two_ne_zero).mp ht, ?_⟩
  rw [Matrix.trace_mul_comm, tr_conj_mul_self_mat2, hE.norm_eq_one]; simp

private lemma mat2_orthog_props {E₁ E₂ : Mat2} (hE₁ : matrixTwoJordanTriple.IsUnitTripotent E₁)
    (hE₂ : matrixTwoJordanTriple.IsUnitTripotent E₂) (horth : matrixTwoJordanTriple.IsBoxOrthogonal
    E₁ E₂) : let A := toMatrixTwo E₁; let B := toMatrixTwo E₂
    A * Aᴴ * B = 0 ∧ B * Aᴴ * A = 0 ∧ Aᴴ * B = 0 ∧ B * Aᴴ = 0 ∧ Bᴴ * A = 0 ∧ A * Bᴴ = 0 ∧
      A * Aᴴ + B * Bᴴ = 1 := by
  intro A B
  obtain ⟨hA3, htrA⟩ := mat2_tripotent_cube hE₁; obtain ⟨hB3, htrB⟩ := mat2_tripotent_cube hE₂
  change A * Aᴴ * A = A at hA3; change (A * Aᴴ).trace = 1 at htrA
  change B * Bᴴ * B = B at hB3; change (B * Bᴴ).trace = 1 at htrB
  have hsum0 : A * Aᴴ * B + B * Aᴴ * A = 0 := by
    simpa only [toMatrixTwo_triple, map_zero] using
      congrArg toMatrixTwo (matrixTwoJordanTriple.isBoxOrthogonal_iff.mp horth)
  have hPA2 : (A * Aᴴ) * (A * Aᴴ) = A * Aᴴ := by rw [← Matrix.mul_assoc, hA3]
  have hQA2 : (Aᴴ * A) * (Aᴴ * A) = Aᴴ * A := by
    have h := congrArg Matrix.conjTranspose hA3
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h
    rw [← Matrix.mul_assoc, Matrix.mul_assoc Aᴴ A Aᴴ, h]
  have hPAB : A * Aᴴ * B = 0 := by
    have h1 : (A * Aᴴ) * (A * Aᴴ * B + B * (Aᴴ * A)) = 0 := by
      rw [← Matrix.mul_assoc B Aᴴ A, hsum0, mul_zero]
    rw [mul_add, ← Matrix.mul_assoc (A * Aᴴ) (A * Aᴴ), hPA2, ← Matrix.mul_assoc (A * Aᴴ) B] at h1
    have h2 : (A * Aᴴ * B) * (1 + Aᴴ * A) = 0 := by rw [mul_add, mul_one, h1]
    have hinv : (1 + Aᴴ * A) * (1 - (2⁻¹ : ℂ) • (Aᴴ * A)) = 1 := by
      rw [add_mul, one_mul, mul_sub, mul_one, Matrix.mul_smul, hQA2]; ext r s; simp; ring
    rw [← mul_one (A * Aᴴ * B), ← hinv, ← Matrix.mul_assoc (A * Aᴴ * B), h2, zero_mul]
  have hBQA : B * Aᴴ * A = 0 := by rwa [hPAB, zero_add] at hsum0
  have hAHB : Aᴴ * B = 0 := by
    have hA3H : Aᴴ = Aᴴ * (A * Aᴴ) := by
      simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc] using
        (congrArg Matrix.conjTranspose hA3).symm
    rw [hA3H, Matrix.mul_assoc, hPAB, mul_zero]
  have hBAH : B * Aᴴ = 0 := by
    have hA3H : Aᴴ = (Aᴴ * A) * Aᴴ := by
      simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc] using
        (congrArg Matrix.conjTranspose hA3).symm
    rw [hA3H, ← Matrix.mul_assoc B (Aᴴ * A) Aᴴ, ← Matrix.mul_assoc B Aᴴ A, hBQA, zero_mul]
  have hBHA : Bᴴ * A = 0 := by simpa using congrArg Matrix.conjTranspose hAHB
  have hABH : A * Bᴴ = 0 := by simpa using congrArg Matrix.conjTranspose hBAH
  have hPB2 : (B * Bᴴ) * (B * Bᴴ) = B * Bᴴ := by rw [← Matrix.mul_assoc, hB3]
  have hPAPB : (A * Aᴴ) * (B * Bᴴ) = 0 := by rw [← Matrix.mul_assoc, hPAB, zero_mul]
  have hPBPA : (B * Bᴴ) * (A * Aᴴ) = 0 := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc B Bᴴ A, hBHA, mul_zero, zero_mul]
  refine ⟨hPAB, hBQA, hAHB, hBAH, hBHA, hABH, ?_⟩; let D : SqMat2 := 1 - (A * Aᴴ + B * Bᴴ)
  have hDH : Dᴴ = D := by simp [D]
  have hD2 : D * D = D := by
    dsimp only [D]; simp only [sub_mul, mul_sub, one_mul, mul_one, add_mul, mul_add, hPA2, hPB2,
      hPAPB, hPBPA, add_zero, zero_add]; abel
  have hD0 : D = 0 := eq_zero_of_conj_mul_self_trace_zero <| by
    rw [hDH, hD2]; simp [D, htrA, htrB, Matrix.trace_one]; norm_num
  exact (sub_eq_zero.mp hD0).symm

private lemma det_left_right_mul_sqMat2 (P Q : SqMat2) :
    LinearMap.det
      ({ toFun := fun Z : Mat2 ↦ toMatrixTwo.symm (P * toMatrixTwo Z * Q)
         map_add' := fun X Y ↦ by simp [map_add, mul_add, add_mul]
         map_smul' := fun c X ↦ by simp [map_smul] } :
        Mat2 →ₗ[ℂ] Mat2) = P.det ^ 2 * Q.det ^ 2 := by
  let b := (EuclideanSpace.basisFun (Fin 2 × Fin 2) ℂ).toBasis
  let L : Mat2 →ₗ[ℂ] Mat2 :=
    { toFun := fun Z ↦ toMatrixTwo.symm (P * toMatrixTwo Z * Q)
      map_add' := fun X Y ↦ by simp [map_add, mul_add, add_mul]
      map_smul' := fun c X ↦ by simp [map_smul] }
  have hm : LinearMap.toMatrix b b L = P ⊗ₖ Qᵀ := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
      simp [b, L, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply,
        EuclideanSpace.basisFun_repr, Matrix.mul_apply, Fin.sum_univ_two]
  rw [show _ = LinearMap.det L from rfl, ← LinearMap.det_toMatrix b, hm, Matrix.det_kronecker,
    Fintype.card_fin, Matrix.det_transpose]

private lemma genericNorm_sum_mat2 (e : Fin 2 → Mat2) (he : ∀ i,
    matrixTwoJordanTriple.IsUnitTripotent (e i)) (horth : ∀ i j, i ≠ j →
    matrixTwoJordanTriple.IsBoxOrthogonal (e i) (e j)) (ζ η : Fin 2 → ℂ) : matrixTwoGenericNorm (∑
    i, ζ i • e i) (∑ i, η i • e i) = ∏ i, (1 - ζ i * starRingEnd ℂ (η i)) := by
  obtain ⟨hPAB, -, -, hBAH, -, hABH, hsum1⟩ :=
    mat2_orthog_props (he 0) (he 1) (horth 0 1 (by decide))
  obtain ⟨hA3, htrA⟩ := mat2_tripotent_cube (he 0)
  obtain ⟨hB3, htrB⟩ := mat2_tripotent_cube (he 1)
  let A := toMatrixTwo (e 0); let B := toMatrixTwo (e 1)
  change A * Aᴴ * B = 0 at hPAB; change B * Aᴴ = 0 at hBAH; change A * Bᴴ = 0 at hABH
  change A * Aᴴ + B * Bᴴ = 1 at hsum1; change A * Aᴴ * A = A at hA3; change B * Bᴴ * B = B at hB3
  change (A * Aᴴ).trace = 1 at htrA; change (B * Bᴴ).trace = 1 at htrB
  let c₀ : ℂ := 1 - ζ 0 * conj (η 0); let c₁ : ℂ := 1 - ζ 1 * conj (η 1)
  let M : SqMat2 := c₀ • (A * Aᴴ) + c₁ • (B * Bᴴ)
  have hPA2 : (A * Aᴴ) * (A * Aᴴ) = A * Aᴴ := by rw [← Matrix.mul_assoc, hA3]
  have hPB2 : (B * Bᴴ) * (B * Bᴴ) = B * Bᴴ := by rw [← Matrix.mul_assoc, hB3]
  have hPAPB : (A * Aᴴ) * (B * Bᴴ) = 0 := by rw [← Matrix.mul_assoc, hPAB, zero_mul]
  have hPBPA : (B * Bᴴ) * (A * Aᴴ) = 0 := by
    simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc] using congrArg Matrix.conjTranspose hPAPB
  have hMeq : 1 - toMatrixTwo (∑ i, ζ i • e i) * (toMatrixTwo (∑ i, η i • e i))ᴴ = M := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [map_add, map_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Complex.star_def, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [show toMatrixTwo (e 0) = A from rfl, show toMatrixTwo (e 1) = B from rfl,
      hABH, hBAH, ← hsum1]
    dsimp only [M, c₀, c₁]; ext r s; simp; ring
  have htrM : M.trace = c₀ + c₁ := by
    dsimp only [M]; rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htrA, htrB]; simp
  have hM2 : M * M = (c₀ ^ 2) • (A * Aᴴ) + (c₁ ^ 2) • (B * Bᴴ) := by
    dsimp only [M]; simp only [add_mul, mul_add, smul_mul_smul_comm, hPA2, hPB2, hPAPB, hPBPA,
      smul_zero, add_zero, zero_add, sq]
  have hch := congrArg Matrix.trace (Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two M)
  rw [sq, hM2, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htrA, htrB,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    htrM] at hch
  simp only [smul_eq_mul, mul_one, Nat.cast_ofNat] at hch; dsimp only [c₀, c₁] at hch
  rw [matrixTwoGenericNorm_def, hMeq, Fin.prod_univ_two]
  exact (mul_right_inj' (two_ne_zero' ℂ)).mp (by linear_combination hch)

private lemma exists_spectral_frame_mat2 (Z : Mat2) : ∃ (e : Fin 2 → Mat2) (s : Fin 2 → ℝ), (∀ i,
    matrixTwoJordanTriple.IsUnitTripotent (e i)) ∧ (∀ i j, i ≠ j →
    matrixTwoJordanTriple.IsBoxOrthogonal (e i) (e j)) ∧ (∀ i, 0 ≤ s i) ∧ Z = ∑ i, (s i : ℂ) • e i
    ∧ (Z ∈ matrixTwoBall ↔ ∀ i, s i < 1) := by
  by_cases hZ0 : Z = 0
  · have ho0 : ∀ i j : Fin 2, i ≠ j → matrixTwoJordanTriple.IsBoxOrthogonal
        (![matrixTwoTripotent₀, matrixTwoTripotent₁] i)
        (![matrixTwoTripotent₀, matrixTwoTripotent₁] j) := by
      intro i j hij; fin_cases i <;> fin_cases j <;> try contradiction
      · exact isBoxOrthogonal_matrixTwoTripotent₀_matrixTwoTripotent₁
      · exact isBoxOrthogonal_matrixTwoTripotent₁_matrixTwoTripotent₀
    exact ⟨![matrixTwoTripotent₀, matrixTwoTripotent₁], ![0, 0],
      fun i ↦ by fin_cases i; exacts [isUnitTripotent_matrixTwoTripotent₀,
        isUnitTripotent_matrixTwoTripotent₁],
      ho0, fun i ↦ by fin_cases i <;> exact le_rfl,
      by simp [hZ0, Fin.sum_univ_two], by simp [hZ0]⟩
  · let R : ℝ := 2 * ‖Z‖; have hR_pos : 0 < R := mul_pos two_pos (norm_pos_iff.mpr hZ0)
    let W : Mat2 := ((R⁻¹ : ℝ) : ℂ) • Z
    have hW_mem : W ∈ matrixTwoBall := by
      have hWn : ‖W‖ = 2⁻¹ := by
        dsimp only [W, R]
        rw [norm_smul, norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le),
          mul_inv, mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hZ0), mul_one]
      rw [mem_matrixTwoBall_iff, hWn]; exact ⟨by norm_num, by positivity⟩
    obtain ⟨E₁, E₂, ζ₁, ζ₂, _, _, hWeq, hE₁n, hE₂n, hE₁t, hE₂t, horth₁₂, -⟩ :=
      exists_matrixTwoBall_svd_tripotents hW_mem
    have hE₁ : matrixTwoJordanTriple.IsUnitTripotent E₁ :=
      matrixTwoJordanTriple.isUnitTripotent_iff.mpr
        ⟨hE₁n, toMatrixTwo.injective (by rw [toMatrixTwo_triple, map_smul, hE₁t, two_smul])⟩
    have hE₂ : matrixTwoJordanTriple.IsUnitTripotent E₂ :=
      matrixTwoJordanTriple.isUnitTripotent_iff.mpr
        ⟨hE₂n, toMatrixTwo.injective (by rw [toMatrixTwo_triple, map_smul, hE₂t, two_smul])⟩
    let ph (ζ : ℂ) : ℂ := if ζ = 0 then 1 else ζ / (‖ζ‖ : ℂ)
    have hph_n (ζ : ℂ) : ‖ph ζ‖ = 1 := by
      dsimp only [ph]; split_ifs with h; · simp
      · rw [norm_div, norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr h)]
    have hph_eq (ζ : ℂ) : (‖ζ‖ : ℂ) * ph ζ = ζ := by
      dsimp only [ph]; split_ifs with h; · simp [h]
      · exact mul_div_cancel₀ _ (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))
    let e : Fin 2 → Mat2 := ![ph ζ₁ • E₁, ph ζ₂ • E₂]; let s : Fin 2 → ℝ := ![R * ‖ζ₁‖, R * ‖ζ₂‖]
    have hs0 : 0 ≤ s 0 := mul_nonneg hR_pos.le (norm_nonneg _)
    have hs1 : 0 ≤ s 1 := mul_nonneg hR_pos.le (norm_nonneg _)
    have he : ∀ i, matrixTwoJordanTriple.IsUnitTripotent (e i) := fun i ↦ by
      fin_cases i; exacts [hE₁.smul_of_norm_eq_one (hph_n ζ₁), hE₂.smul_of_norm_eq_one (hph_n ζ₂)]
    have horth : ∀ i j, i ≠ j → matrixTwoJordanTriple.IsBoxOrthogonal (e i) (e j) := by
      have h12 : matrixTwoJordanTriple.IsBoxOrthogonal E₁ E₂ :=
        matrixTwoJordanTriple.isBoxOrthogonal_iff.mpr <| toMatrixTwo.injective <| by
          rw [toMatrixTwo_triple, map_zero, horth₁₂]
      have h21 :=
        (PaperLib.Complex.HermitianJordanTriple.isBoxOrthogonal_comm matrixTwoJordanTriple E₁ E₂).mp
          h12
      intro i j hij; fin_cases i <;> fin_cases j <;> try contradiction
      · rw [matrixTwoJordanTriple.isBoxOrthogonal_iff]
        simp [e, matrixTwoJordanTriple.isBoxOrthogonal_iff.mp h12]
      · rw [matrixTwoJordanTriple.isBoxOrthogonal_iff]
        simp [e, matrixTwoJordanTriple.isBoxOrthogonal_iff.mp h21]
    have hZ_eq : Z = ∑ i, (s i : ℂ) • e i := by
      have hZW : Z = (R : ℂ) • W := by
        dsimp only [W]; rw [smul_smul, ← ofReal_mul, mul_inv_cancel₀ hR_pos.ne', ofReal_one,
          one_smul]
      rw [hZW, hWeq, Fin.sum_univ_two]
      simp only [s, e, Matrix.cons_val_zero, Matrix.cons_val_one, ofReal_mul, smul_add,
        smul_smul, mul_assoc, hph_eq]
    refine ⟨e, s, he, horth, fun i ↦ by fin_cases i; exacts [hs0, hs1], hZ_eq, ?_⟩
    have hortho := matrixTwoJordanTriple.orthonormal_of_isUnitTripotent he horth
    have hnormZ : ‖Z‖ ^ 2 = s 0 ^ 2 + s 1 ^ 2 := by
      have ho01 : inner ℂ ((s 0 : ℂ) • e 0) ((s 1 : ℂ) • e 1) = 0 := by
        rw [inner_smul_left, inner_smul_right, hortho.2 (by decide : (0 : Fin 2) ≠ 1), mul_zero,
          mul_zero]
      rw [hZ_eq, Fin.sum_univ_two, sq,
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho01, ← sq, ← sq, norm_smul,
        norm_smul, hortho.1 0, hortho.1 1, mul_one, mul_one, norm_real, norm_real,
        Real.norm_of_nonneg hs0, Real.norm_of_nonneg hs1]
    have hdetZ : 1 - ‖Z‖ ^ 2 + ‖(toMatrixTwo Z).det‖ ^ 2 = (1 - s 0 ^ 2) * (1 - s 1 ^ 2) := by
      rw [← re_matrixTwoGenericNorm_self, hZ_eq, genericNorm_sum_mat2 e he horth,
        Fin.prod_univ_two]
      simp [conj_ofReal, ← ofReal_mul, sq]
    rw [mem_matrixTwoBall_iff, hdetZ, hnormZ, Fin.forall_fin_two]
    refine ⟨fun ⟨hsum, hpr⟩ ↦ ⟨?_, ?_⟩, fun ⟨h0, h1⟩ ↦
      ⟨by nlinarith [hs0, hs1, h0, h1], mul_pos (by nlinarith [hs0, h0]) (by nlinarith [hs1, h1])⟩⟩
    · by_contra hge; push Not at hge
      linarith [hpr, mul_nonpos_of_nonpos_of_nonneg
        (by nlinarith [hs0] : 1 - s 0 ^ 2 ≤ 0) (by nlinarith [hs0] : 0 ≤ 1 - s 1 ^ 2)]
    · by_contra hge; push Not at hge
      linarith [hpr, mul_nonpos_of_nonneg_of_nonpos
        (by nlinarith [hs1] : 0 ≤ 1 - s 0 ^ 2) (by nlinarith [hs1] : 1 - s 1 ^ 2 ≤ 0)]

private lemma norm_det_fderiv_matrixTwoMobius_sq (A : Mat2) (hA : A ∈ matrixTwoBall) :
    ‖LinearMap.det (fderiv ℂ (matrixTwoMobius A) A).toLinearMap‖ ^ 2 = ((matrixTwoGenericNorm A
    A).re) ^ (-((2 + 2 : ℕ) : ℝ)) := by
  obtain ⟨hA_n2, hA_det⟩ := mem_matrixTwoBall_iff.mp hA
  let a := toMatrixTwo A; let PL : SqMat2 := 1 - a * aᴴ; let PR : SqMat2 := 1 - aᴴ * a
  let DL := posHermSqrt2 PL; let DR := posHermSqrt2 PR
  have hPR_eq : PR.det = ((1 - ‖A‖ ^ 2 + ‖a.det‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [PR, a]; rw [Matrix.det_one_sub_fin_two, tr_conj_mul_self_mat2, Matrix.det_mul,
      Matrix.det_conjTranspose, Complex.star_def, mul_comm, mul_conj, normSq_eq_norm_sq]
    push_cast; ring
  have hPL_eq : PL.det = PR.det := by
    dsimp only [PL, PR]; rw [Matrix.det_one_sub_fin_two, Matrix.det_one_sub_fin_two,
      Matrix.trace_mul_comm, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose,
      mul_comm a.det]
  have hPR_pos : 0 < PR.det.re := by rw [hPR_eq, ofReal_re]; exact hA_det
  have hPR_u : IsUnit PR.det := Ne.isUnit fun h0 ↦ by rw [h0, zero_re] at hPR_pos; linarith
  have hsqrt_sq (P : SqMat2) (hPH : P.IsHermitian) (htr : 0 < P.trace.re)
      (hd_re : (P.det.re : ℂ) = P.det) (hd_pos : 0 < P.det.re) :
      posHermSqrt2 P * posHermSqrt2 P = P ∧ IsUnit (posHermSqrt2 P).det := by
    let sd := Real.sqrt P.det.re; let st := Real.sqrt (P.trace.re + 2 * sd)
    have hst_pos : 0 < st := Real.sqrt_pos.mpr (by positivity)
    have htr_re : (P.trace.re : ℂ) = P.trace := by
      have hd (i : Fin 2) : (P i i).im = 0 := by
        have h := congrArg im (hPH.apply i i); simp at h; linarith
      apply Complex.ext <;> simp [Matrix.trace_fin_two, hd]
    have hst_sq : ((st ^ 2 : ℝ) : ℂ) = P.trace + 2 * (sd : ℂ) := by
      dsimp only [st]; rw [Real.sq_sqrt (by positivity), ofReal_add, htr_re, ofReal_mul,
        ofReal_ofNat]
    have hsd_sq : (sd : ℂ) ^ 2 = P.det := by
      dsimp only [sd]; rw [← ofReal_pow, Real.sq_sqrt hd_pos.le, hd_re]
    have hsq : posHermSqrt2 P * posHermSqrt2 P = P := by
      have hch := Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two P; rw [sq] at hch
      have hin : (P + (sd : ℂ) • 1) * (P + (sd : ℂ) • 1) = ((st ^ 2 : ℝ) : ℂ) • P := by
        calc (P + (sd : ℂ) • 1) * (P + (sd : ℂ) • 1)
            = P * P + ((2 * (sd : ℂ)) • P + ((sd : ℂ) ^ 2) • (1 : SqMat2)) := by
                ext i j; simp [Matrix.add_mul, Matrix.mul_add]; ring
          _ = ((st ^ 2 : ℝ) : ℂ) • P := by rw [hch, hsd_sq, hst_sq]; ext i j; simp; ring
      rw [posHermSqrt2_def, ← coe_smul, smul_mul_smul_comm, hin, smul_smul, ← ofReal_mul,
        ← ofReal_mul, sq, mul_mul_mul_comm, inv_mul_cancel₀ hst_pos.ne', one_mul, ofReal_one,
        one_smul]
    refine ⟨hsq, Ne.isUnit fun h0 ↦ ?_⟩
    have hd0 : P.det = 0 := by rw [← hsq, Matrix.det_mul, h0, zero_mul]
    rw [hd0, zero_re] at hd_pos; linarith
  have htrPR : 0 < PR.trace.re := by
    dsimp only [PR, a]; rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
      Nat.cast_ofNat, tr_conj_mul_self_mat2, ← ofReal_ofNat, ← ofReal_sub, ofReal_re]
    linarith [hA_n2]
  have htrPL : 0 < PL.trace.re := by
    dsimp only [PL, a]; rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
      Nat.cast_ofNat, Matrix.trace_mul_comm, tr_conj_mul_self_mat2, ← ofReal_ofNat,
      ← ofReal_sub, ofReal_re]; linarith [hA_n2]
  obtain ⟨hDL_sq, _⟩ := hsqrt_sq PL
    (Matrix.isHermitian_one.sub (Matrix.isHermitian_mul_conjTranspose_self a)) htrPL
    (by rw [hPL_eq, hPR_eq, ofReal_re]) (by rwa [hPL_eq])
  obtain ⟨hDR_sq, hDR_u⟩ := hsqrt_sq PR
    (Matrix.isHermitian_one.sub (Matrix.isHermitian_conjTranspose_mul_self a)) htrPR
    (by rw [hPR_eq, ofReal_re]) hPR_pos
  have hfd_apply (U : Mat2) :
      fderiv ℂ (matrixTwoMobius A) A U = -toMatrixTwo.symm (DL⁻¹ * toMatrixTwo U * DR⁻¹) := by
    let M : ℂ → SqMat2 := fun t ↦ 1 - aᴴ * toMatrixTwo (A + t • U)
    let G : ℂ → Mat2 := fun t ↦
      ((M t).det)⁻¹ • toMatrixTwo.symm (DL⁻¹ * toMatrixTwo U * (M t).adjugate * DR)
    have hcurve (t : ℂ) : matrixTwoMobius A (A + t • U) = (-t) • G t := by
      rw [matrixTwoMobius_def, show toMatrixTwo A - toMatrixTwo (A + t • U) = -(t • toMatrixTwo U)
        by simp [map_add, map_smul], Matrix.inv_def (1 - aᴴ * toMatrixTwo (A + t • U)),
        Ring.inverse_eq_inv']; dsimp only [G, M, DL, DR, PL, PR, a]
      simp [smul_smul, mul_comm]
    have hM_cd (i j : Fin 2) : Differentiable ℂ (fun t : ℂ ↦ M t i j) := by
      dsimp only [M]; simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, map_add,
        map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop
    have hdet_d : Differentiable ℂ (fun t : ℂ ↦ (M t).det) := by
      rw [show (fun t : ℂ ↦ (M t).det) = fun t ↦ M t 0 0 * M t 1 1 - M t 0 1 * M t 1 0
        from funext fun _ ↦ Matrix.det_fin_two _]
      exact ((hM_cd 0 0).mul (hM_cd 1 1)).sub ((hM_cd 0 1).mul (hM_cd 1 0))
    have hadj_d (i j : Fin 2) : Differentiable ℂ (fun t : ℂ ↦ (M t).adjugate i j) := by
      fin_cases i <;> fin_cases j <;> simp only [Matrix.adjugate_fin_two, Matrix.of_apply]
      exacts [hM_cd 1 1, (hM_cd 0 1).neg, (hM_cd 1 0).neg, hM_cd 0 0]
    have hmat_d (i j : Fin 2) :
        Differentiable ℂ (fun t : ℂ ↦ (DL⁻¹ * toMatrixTwo U * (M t).adjugate * DR) i j) := by
      have h1 (r s : Fin 2) :
          Differentiable ℂ (fun t : ℂ ↦ ((DL⁻¹ * toMatrixTwo U) * (M t).adjugate) r s) := by
        rw [show (fun t : ℂ ↦ ((DL⁻¹ * toMatrixTwo U) * (M t).adjugate) r s) =
            fun t ↦ (DL⁻¹ * toMatrixTwo U) r 0 * (M t).adjugate 0 s +
              (DL⁻¹ * toMatrixTwo U) r 1 * (M t).adjugate 1 s
          from funext fun _ ↦ by simp [Matrix.mul_apply, Fin.sum_univ_two]]
        exact ((hadj_d 0 s).const_mul _).fun_add ((hadj_d 1 s).const_mul _)
      rw [show (fun t : ℂ ↦ (DL⁻¹ * toMatrixTwo U * (M t).adjugate * DR) i j) =
          fun t ↦ (DL⁻¹ * toMatrixTwo U * (M t).adjugate) i 0 * DR 0 j +
            (DL⁻¹ * toMatrixTwo U * (M t).adjugate) i 1 * DR 1 j
        from funext fun _ ↦ by simp [Matrix.mul_apply, Fin.sum_univ_two]]
      exact ((h1 i 0).mul_const _).fun_add ((h1 i 1).mul_const _)
    let eb (p : Fin 2 × Fin 2) : Mat2 := WithLp.toLp 2 (Pi.single p 1)
    have hG_d : DifferentiableAt ℂ G 0 := by
      have hM0 : (M 0).det ≠ 0 := by simpa [M, a] using hPR_u.ne_zero
      have hNum : DifferentiableAt ℂ
          (fun t : ℂ ↦ toMatrixTwo.symm (DL⁻¹ * toMatrixTwo U * (M t).adjugate * DR)) 0 := by
        rw [show (fun t : ℂ ↦ toMatrixTwo.symm (DL⁻¹ * toMatrixTwo U * (M t).adjugate * DR)) =
            fun t ↦ ∑ p : Fin 2 × Fin 2,
              ((DL⁻¹ * toMatrixTwo U * (M t).adjugate * DR) p.1 p.2) • eb p by
          ext t ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
            simp [eb, Fintype.sum_prod_type, Fin.sum_univ_two]]
        exact DifferentiableAt.fun_sum fun p _ ↦ (hmat_d p.1 p.2).differentiableAt.smul_const _
      exact (hdet_d.differentiableAt.inv hM0).smul hNum
    have hd1 : HasDerivAt (fun t : ℂ ↦ matrixTwoMobius A (A + t • U))
        (fderiv ℂ (matrixTwoMobius A) A U) 0 := by
      have hγ0 : HasDerivAt (fun t : ℂ ↦ t • U) ((1 : ℂ) • U) 0 :=
        (hasDerivAt_id (0 : ℂ)).smul_const U
      rw [one_smul] at hγ0
      have hmob : HasFDerivAt (matrixTwoMobius A) (fderiv ℂ (matrixTwoMobius A) A)
          (A + (0 : ℂ) • U) := by
        rw [zero_smul, add_zero]
        exact ((contDiffAt_matrixTwoMobius hA hA (n := 1)).differentiableAt
          one_ne_zero).hasFDerivAt
      exact hmob.comp_hasDerivAt 0 (hγ0.const_add A)
    have hd2 : HasDerivAt (fun t : ℂ ↦ (-t) • G t) (-(G 0)) 0 := by
      have h := (hasDerivAt_id (0 : ℂ)).neg.smul hG_d.hasDerivAt
      change HasDerivAt (fun t : ℂ ↦ (-t) • G t) ((- (0 : ℂ)) • deriv G 0 + (-1 : ℂ) • G 0) 0 at h
      rwa [neg_zero, zero_smul, zero_add, neg_one_smul] at h
    rw [hd1.unique (hd2.congr_of_eventuallyEq (Eventually.of_forall hcurve))]
    have hG0 : G 0 = toMatrixTwo.symm (DL⁻¹ * toMatrixTwo U * PR⁻¹ * DR) := by
      dsimp only [G]; rw [show M 0 = PR by simp [M, PR, a], ← map_smul,
        ← Matrix.smul_mul, ← Matrix.mul_smul, ← Ring.inverse_eq_inv PR.det, ← Matrix.inv_def PR]
    have hPR_DR : PR⁻¹ * DR = DR⁻¹ := by
      rw [show PR = DR * DR from hDR_sq.symm, Matrix.mul_inv_rev, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ hDR_u, mul_one]
    rw [hG0, Matrix.mul_assoc _ PR⁻¹ DR, hPR_DR]
  have hL_eq : (fderiv ℂ (matrixTwoMobius A) A).toLinearMap =
      { toFun := fun U : Mat2 ↦ toMatrixTwo.symm ((-DL⁻¹) * toMatrixTwo U * DR⁻¹)
        map_add' := fun X Y ↦ by simp [map_add, mul_add, add_mul]
        map_smul' := fun c X ↦ by simp [map_smul] } := by
    ext U; simp [hfd_apply U]
  have hdetL : LinearMap.det (fderiv ℂ (matrixTwoMobius A) A).toLinearMap =
      ((matrixTwoGenericNorm A A).re : ℂ)⁻¹ ^ 2 := by
    rw [hL_eq, det_left_right_mul_sqMat2 (-DL⁻¹) DR⁻¹, Matrix.det_neg, Fintype.card_fin,
      even_two.neg_one_pow, one_mul, Matrix.det_nonsing_inv, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv, Ring.inverse_eq_inv, inv_pow, inv_pow, sq DL.det, sq DR.det,
      ← Matrix.det_mul, hDL_sq, ← Matrix.det_mul, hDR_sq, hPL_eq, hPR_eq,
      re_matrixTwoGenericNorm_self, ← mul_inv, ← sq, inv_pow]
  have hre_pos : 0 < (matrixTwoGenericNorm A A).re := by
    rw [re_matrixTwoGenericNorm_self]; exact hA_det
  rw [hdetL, norm_pow, norm_inv, norm_real, Real.norm_of_nonneg hre_pos.le, ← pow_mul, inv_pow,
    show ((2 + 2 : ℕ) : ℝ) = (4 : ℕ) by norm_num, Real.rpow_neg hre_pos.le, Real.rpow_natCast]

/-- Classical rank-`2` Harish-Chandra bounded symmetric domain $D^{\mathrm{I}}_{2,2}$ on
`EuclideanSpace ℂ (Fin 2 × Fin 2)`, with `rank = 2`, `peirceDim = 2`, and `genus = 4`. -/
noncomputable def matrixTwoHarishChandraDomain :
    HarishChandraDomain (EuclideanSpace ℂ (Fin 2 × Fin 2)) where
  jordan := matrixTwoJordanTriple
  domain := matrixTwoBall
  rank := 2
  genericNorm := matrixTwoGenericNorm
  peirceDim := 2
  symmetry := matrixTwoMobius
  rank_pos := by decide
  isOpen_domain := isOpen_matrixTwoBall
  isBounded_domain := isBounded_matrixTwoBall
  convex_domain := convex_matrixTwoBall
  balanced_domain Z hZ c hc := balanced_matrixTwoBall c hc ⟨Z, hZ, rfl⟩
  zero_mem_domain := zero_mem_matrixTwoBall
  isSesquiPolynomial_genericNorm := by
    convert isSesquiPolynomial_det_one_sub_matrixTwo using 1
    ext Z W; rw [matrixTwoGenericNorm_eq, Matrix.det_fin_two, Matrix.det_fin_two]; simp
  genericNorm_neg Z := by simp [matrixTwoGenericNorm_def]
  re_genericNorm_pos Z hZ := by
    rw [re_matrixTwoGenericNorm_self]; exact (mem_matrixTwoBall_iff.mp hZ).2
  isCompact_sublevel _ hε := isCompact_matrixTwoBall_sublevel hε
  card_le_rank_of_isUnitTripotent E hE horth :=
    matrixTwo_tripotent_rank_le_two E (fun i ↦ (hE i).norm_eq_one)
      (fun i ↦ (mat2_tripotent_cube (hE i)).1) fun i j hij ↦ by
        simpa only [toMatrixTwo_triple, map_zero] using
          congrArg toMatrixTwo (matrixTwoJordanTriple.isBoxOrthogonal_iff.mp (horth i j hij))
  exists_spectral_frame := exists_spectral_frame_mat2
  genericNorm_sum_isUnitTripotent := genericNorm_sum_mat2
  leviForm_potential_zero u v := by
    rw [show (fun Z ↦ -Real.log (matrixTwoGenericNorm Z Z).re) = matrixTwoPotential from
      funext fun Z ↦ by simp [matrixTwoPotential_def, re_matrixTwoGenericNorm_self]]
    exact leviForm_matrixTwoPotential_zero u v
  re_leviForm_leviForm_potential_zero U V := by
    rw [show (fun Z ↦ -Real.log (matrixTwoGenericNorm Z Z).re) = matrixTwoPotential from
      funext fun Z ↦ by simp [matrixTwoPotential_def, re_matrixTwoGenericNorm_self],
      re_leviForm_leviForm_matrixTwoPotential_zero, ← toMatrixTwo_triple,
      toMatrixTwo_symm_toMatrixTwo]
  symmetry_self A _ := matrixTwoMobius_self A
  symmetry_zero _ hA := matrixTwoMobius_zero_right hA
  isBiholomorphicOn_symmetry _ hA := isBiholomorphicOn_matrixTwoMobius hA
  leviForm_potential_symmetry _ hA _ hZ U V := by
    rw [show (fun W ↦ -Real.log (matrixTwoGenericNorm W W).re) = matrixTwoPotential from
      funext fun W ↦ by simp [matrixTwoPotential_def, re_matrixTwoGenericNorm_self]]
    exact leviForm_matrixTwoPotential_matrixTwoMobius hA hZ U V
  norm_det_fderiv_symmetry_sq := norm_det_fderiv_matrixTwoMobius_sq

@[simp] theorem matrixTwoHarishChandraDomain_jordan : matrixTwoHarishChandraDomain.jordan =
    matrixTwoJordanTriple := by rfl

@[simp] theorem matrixTwoHarishChandraDomain_domain : matrixTwoHarishChandraDomain.domain =
    matrixTwoBall := by rfl

@[simp] theorem matrixTwoHarishChandraDomain_rank : matrixTwoHarishChandraDomain.rank = 2 := by rfl

@[simp] theorem matrixTwoHarishChandraDomain_genericNorm :
    matrixTwoHarishChandraDomain.genericNorm = matrixTwoGenericNorm := by rfl

@[simp] theorem matrixTwoHarishChandraDomain_peirceDim : matrixTwoHarishChandraDomain.peirceDim = 2
    := by rfl

@[simp] theorem matrixTwoHarishChandraDomain_genus : matrixTwoHarishChandraDomain.genus = 4 := by
  rw [HarishChandraDomain.genus_def, matrixTwoHarishChandraDomain_peirceDim]

@[simp] theorem matrixTwoHarishChandraDomain_symmetry :
    matrixTwoHarishChandraDomain.symmetry = matrixTwoMobius := by rfl

private lemma vecMulVec_mul (p q r s : Fin 2 → ℂ) : Matrix.vecMulVec p q * Matrix.vecMulVec r s =
    (q ⬝ᵥ r) • Matrix.vecMulVec p s := by
  ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, dotProduct,
    smul_eq_mul, Fin.sum_univ_two]; ring

private lemma conjTranspose_vecMulVec (p q : Fin 2 → ℂ) : (Matrix.vecMulVec p q)ᴴ =
    Matrix.vecMulVec (star q) (star p) := by
  ext i j; simp [Matrix.vecMulVec_apply, mul_comm]

private lemma vecMulVec_ne_zero {p q : Fin 2 → ℂ} (hp : p ≠ 0) (hq : q ≠ 0) : Matrix.vecMulVec p q
    ≠ 0 := by
  have hep : ∃ r, p r ≠ 0 := by by_contra h; push Not at h; exact hp (funext h)
  have heq : ∃ c, q c ≠ 0 := by by_contra h; push Not at h; exact hq (funext h)
  obtain ⟨r, hr⟩ := hep; obtain ⟨c, hc⟩ := heq; intro h0
  exact mul_ne_zero hr hc (by simpa [Matrix.vecMulVec_apply] using congrFun (congrFun h0 r) c)

private lemma exists_unit_vec_of_proj {P : SqMat2} (hPH : Pᴴ = P) (hP2 : P * P = P) (htr : P.trace
    = 1) : ∃ u : Fin 2 → ℂ, P = Matrix.vecMulVec u (star u) ∧ star u ⬝ᵥ u = 1 := by
  have hex_col : ∃ c : Fin 2, (fun r ↦ P r c) ≠ 0 := by
    by_contra h; push Not at h
    have hP0 : P = 0 := Matrix.ext fun r c ↦ congrFun (h c) r
    rw [hP0, Matrix.trace_zero] at htr; exact zero_ne_one htr
  obtain ⟨c, hc⟩ := hex_col
  let xv : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (fun r ↦ P r c)
  have hxv_pos : 0 < ‖xv‖ := norm_pos_iff.mpr fun h0 ↦ hc (congrArg WithLp.ofLp h0)
  let u : Fin 2 → ℂ := fun r ↦ ((‖xv‖⁻¹ : ℝ) : ℂ) * P r c
  have hu_dot : star u ⬝ᵥ u = 1 := by
    have hnsq : ∑ r : Fin 2, ‖P r c‖ ^ 2 = ‖xv‖ ^ 2 := (EuclideanSpace.norm_sq_eq xv).symm
    simp only [u, dotProduct, Pi.star_apply, Complex.star_def, map_mul, conj_ofReal]
    calc ∑ r : Fin 2, ((‖xv‖⁻¹ : ℝ) : ℂ) * conj (P r c) * (((‖xv‖⁻¹ : ℝ) : ℂ) * P r c)
        = (((‖xv‖⁻¹ : ℝ) : ℂ) ^ 2) * ∑ r : Fin 2, ((‖P r c‖ ^ 2 : ℝ) : ℂ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
            calc ((‖xv‖⁻¹ : ℝ) : ℂ) * conj (P r c) * (((‖xv‖⁻¹ : ℝ) : ℂ) * P r c)
                = (((‖xv‖⁻¹ : ℝ) : ℂ) ^ 2) * (P r c * conj (P r c)) := by ring
              _ = (((‖xv‖⁻¹ : ℝ) : ℂ) ^ 2) * ((‖P r c‖ ^ 2 : ℝ) : ℂ) := by
                    rw [mul_conj, normSq_eq_norm_sq, ofReal_pow]
      _ = 1 := by
            rw [← ofReal_sum, hnsq, ← ofReal_pow, ← ofReal_mul, inv_pow,
              inv_mul_cancel₀ (pow_ne_zero 2 hxv_pos.ne'), ofReal_one]
  have hPu (r : Fin 2) : ∑ k : Fin 2, P r k * u k = u r := by
    have hs : ∑ k : Fin 2, P r k * u k = ((‖xv‖⁻¹ : ℝ) : ℂ) * ∑ k : Fin 2, P r k * P k c := by
      simp only [u, Fin.sum_univ_two]; ring
    rw [hs, ← Matrix.mul_apply, hP2]
  let R : SqMat2 := Matrix.vecMulVec u (star u)
  have hRH : Rᴴ = R := by rw [conjTranspose_vecMulVec, star_star]
  have hPR : P * R = R := by
    ext r s; simp only [R, Matrix.mul_apply, Matrix.vecMulVec_apply, ← mul_assoc, ← Finset.sum_mul,
      hPu]
  have hRP : R * P = R := by rw [← hRH, ← hPH, ← Matrix.conjTranspose_mul, hPR, hRH]
  have hR2 : R * R = R := by dsimp only [R]; rw [vecMulVec_mul, hu_dot, one_smul]
  have htrR : R.trace = 1 := by
    rw [Matrix.trace_fin_two]; simpa [R, Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_two,
      mul_comm] using hu_dot
  have hdiff : P - R = 0 := eq_zero_of_conj_mul_self_trace_zero <| by
    have hsq : (P - R)ᴴ * (P - R) = P - R := by
      rw [Matrix.conjTranspose_sub, hPH, hRH, sub_mul, mul_sub, mul_sub, hP2, hPR, hRP, hR2]; abel
    rw [hsq, Matrix.trace_sub, htr, htrR, sub_self]
  exact ⟨u, sub_eq_zero.mp hdiff, hu_dot⟩

private lemma rank_one_svd_of_unitTripotent {E₀ : Mat2} (hE : matrixTwoJordanTriple.IsUnitTripotent
    E₀) : ∃ u w : Fin 2 → ℂ, toMatrixTwo E₀ = Matrix.vecMulVec u w ∧ toMatrixTwo E₀ * (toMatrixTwo
    E₀)ᴴ = Matrix.vecMulVec u (star u) ∧ star u ⬝ᵥ u = 1 ∧ w ⬝ᵥ star w = 1 ∧ u ≠ 0 := by
  let A : SqMat2 := toMatrixTwo E₀; obtain ⟨hA3, htrA⟩ := mat2_tripotent_cube hE
  change A * Aᴴ * A = A at hA3
  obtain ⟨u, hPA_eq, hu⟩ := exists_unit_vec_of_proj (by simp) (by rw [← Matrix.mul_assoc, hA3]) htrA
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu
  let w : Fin 2 → ℂ := fun c ↦ ∑ r, conj (u r) * A r c
  have hA_eq : A = Matrix.vecMulVec u w := by
    rw [← hA3, hPA_eq]; ext r c; simp only [w, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, Complex.star_def, Fin.sum_univ_two]; ring
  have hw : w ⬝ᵥ star w = 1 := by
    have h : (w ⬝ᵥ star w - 1) • Matrix.vecMulVec u (star u) = 0 := by
      rw [sub_smul, one_smul, ← vecMulVec_mul, ← conjTranspose_vecMulVec, ← hA_eq, ← hPA_eq,
        sub_self]
    exact sub_eq_zero.mp
      ((smul_eq_zero.mp h).resolve_right (vecMulVec_ne_zero hu_ne (star_ne_zero.mpr hu_ne)))
  exact ⟨u, w, hA_eq, hPA_eq, hu, hw, hu_ne⟩

/-- The rank-`2` contractive matrix domain `matrixTwoHarishChandraDomain` is irreducible. -/
theorem isIrreducible_matrixTwoHarishChandraDomain : matrixTwoHarishChandraDomain.IsIrreducible :=
    by
  rw [HarishChandraDomain.isIrreducible_iff, matrixTwoHarishChandraDomain_jordan,
    matrixTwoHarishChandraDomain_rank]
  intro e he horth i k hik
  let A : SqMat2 := toMatrixTwo (e i); let B : SqMat2 := toMatrixTwo (e k)
  obtain ⟨u₁, w₁, hA_eq, hPA_eq, hu₁, hw₁, hu₁_ne⟩ := rank_one_svd_of_unitTripotent (he i)
  obtain ⟨u₂, w₂, hB_eq, hPB_eq, hu₂, hw₂, hu₂_ne⟩ := rank_one_svd_of_unitTripotent (he k)
  obtain ⟨hPAB, -, -, hBAH, hBHA, hABH, -⟩ := mat2_orthog_props (he i) (he k) (horth i k hik)
  change A * Aᴴ * B = 0 at hPAB; change B * Aᴴ = 0 at hBAH
  change Bᴴ * A = 0 at hBHA; change A * Bᴴ = 0 at hABH
  change A = Matrix.vecMulVec u₁ w₁ at hA_eq; change B = Matrix.vecMulVec u₂ w₂ at hB_eq
  change A * Aᴴ = _ at hPA_eq; change B * Bᴴ = _ at hPB_eq
  have hu₁₂ : star u₁ ⬝ᵥ u₂ = 0 := by
    have h0 : (A * Aᴴ) * (B * Bᴴ) = 0 := by rw [← Matrix.mul_assoc, hPAB, zero_mul]
    rw [hPA_eq, hPB_eq, vecMulVec_mul] at h0
    exact (smul_eq_zero.mp h0).resolve_right (vecMulVec_ne_zero hu₁_ne (star_ne_zero.mpr hu₂_ne))
  have hu₂₁ : star u₂ ⬝ᵥ u₁ = 0 := by
    have h0 : (B * Bᴴ) * (A * Aᴴ) = 0 := by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc B Bᴴ A, hBHA, mul_zero, zero_mul]
    rw [hPB_eq, hPA_eq, vecMulVec_mul] at h0
    exact (smul_eq_zero.mp h0).resolve_right (vecMulVec_ne_zero hu₂_ne (star_ne_zero.mpr hu₁_ne))
  have hw₁₂ : w₁ ⬝ᵥ star w₂ = 0 := by
    have h0 := hABH; rw [hA_eq, hB_eq, conjTranspose_vecMulVec, vecMulVec_mul] at h0
    exact (smul_eq_zero.mp h0).resolve_right (vecMulVec_ne_zero hu₁_ne (star_ne_zero.mpr hu₂_ne))
  have hw₂₁ : w₂ ⬝ᵥ star w₁ = 0 := by
    have h0 := hBAH; rw [hB_eq, hA_eq, conjTranspose_vecMulVec, vecMulVec_mul] at h0
    exact (smul_eq_zero.mp h0).resolve_right (vecMulVec_ne_zero hu₂_ne (star_ne_zero.mpr hu₁_ne))
  let U : SqMat2 := Matrix.vecMulVec u₁ w₂ + Matrix.vecMulVec u₂ w₁
  refine ⟨toMatrixTwo.symm U, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply toMatrixTwo.injective <;>
    simp only [toMatrixTwo_triple, toMatrixTwo_toMatrixTwo_symm, map_zero, map_smul] <;>
    simp only [U, A, B, hA_eq, hB_eq, Matrix.conjTranspose_add, conjTranspose_vecMulVec,
      add_mul, mul_add, vecMulVec_mul, hu₁, hu₂, hu₁₂, hu₂₁, hw₁, hw₂, hw₁₂, hw₂₁,
      one_smul, zero_smul, add_zero, zero_add] <;>
    module
end MatrixTwoHarishChandra

end Complex
end
