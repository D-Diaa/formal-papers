module

public import PaperLib.Analysis.PDE.DispersiveDivergence.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Codimension-$k$ Affine Subspace Divergence Lower Bounds

Unconditional construction (under standard Lean axioms) of physical-space Bessel-potential Sobolev
initial data `u ∈ H^{s}(EuclideanSpace ℝ (Fin n))` whose pointwise divergence set contains the
codimension-$k$ coordinate subspace
$V_{n, k} = \{x \in \mathbb{R}^n : x_i = 0 \text{ for all } 0 \le i < k\}$ whenever $1 \le k \le n$
and $s < k / 2$, yielding $\mathfrak{d}^{\mathrm{phys}}_{\psi, n}(s) \ge n - k$ for every radial
dispersion symbol $\psi$.

## Main declarations

* `PaperLib.DispersiveDivergence.exists_subspace_subset_dispersiveDivergenceSet`: existence of
  `u ∈ H^{s}(EuclideanSpace ℝ (Fin n))` whose divergence set contains the codimension-$k$
  coordinate subspace $V_{n, k}$ when $1 \le k \le n$ and $s < k / 2$.
* `PaperLib.DispersiveDivergence.sub_le_dispersiveDivergenceDim`: unconditional lower bound
  `ENNReal.ofReal ((n : ℝ) - (k : ℝ)) ≤ dispersiveDivergenceDim ψ n s` for $1 \le k \le n$ and
  $s < k / 2$.

## References

* B. E. J. Dahlberg and C. E. Kenig, *A note on the almost everywhere behavior of solutions to
  the Schrödinger equation*, Lecture Notes in Math. **908**, Springer, 1982, pp. 205–209,
  DOI `10.1007/bfb0093289`.
* L. Vega, *Schrödinger equations: pointwise convergence to the initial data*, Proc. Amer. Math.
  Soc. **102** (1988), no. 4, 874–878, DOI `10.1090/s0002-9939-1988-0934859-0`.
* J. A. Barceló, J. Bennett, A. Carbery, and K. M. Rogers, *On the dimension of divergence sets
  of dispersive equations*, Math. Ann. **349** (2011), no. 3, 599–622,
  DOI `10.1007/s00208-010-0529-z`.
* P. Mattila, *Fourier Analysis and Hausdorff Dimension*, Cambridge University Press, 2015,
  DOI `10.1017/cbo9781316227619`.
* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Princeton
  University Press, 1971, DOI `10.1515/9781400883899`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace RealInnerProductSpace
open scoped BesselPotentialSpace

namespace PaperLib.DispersiveDivergence

/-! ### Section 1: Orthogonal Coordinate Splitting and Weighted Gaussian Integrability -/

private lemma two_pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity

private lemma continuous_sobolevWeightReal (n : ℕ) (s : ℝ) :
    Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖ξ‖ ^ 2) ^ s) :=
  (continuous_const.add (continuous_norm.pow 2)).rpow_const fun ξ ↦
    Or.inl (show (1 : ℝ) + ‖ξ‖ ^ 2 ≠ 0 by positivity)

private lemma sobolevDensityReal_pos (n : ℕ) (s : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    0 < (1 + ‖ξ‖ ^ 2) ^ s / (2 * Real.pi) ^ n :=
  div_pos (Real.rpow_pos_of_pos (by positivity) s) (pow_pos two_pi_pos n)

private lemma measurable_dispersiveSobolevDensity (n : ℕ) (s : ℝ) :
    Measurable fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s / (2 * Real.pi) ^ n) :=
  ((continuous_sobolevWeightReal n s).measurable.div_const _).ennreal_ofReal

private lemma dispersiveSobolevWeightMeasure_ae_eq_iff {n : ℕ} {s : ℝ} {α : Type*}
    {f g : EuclideanSpace ℝ (Fin n) → α} :
    f =ᵐ[dispersiveSobolevWeightMeasure n s] g ↔ f =ᵐ[volume] g := by
  simp only [Filter.EventuallyEq, dispersiveSobolevWeightMeasure_def,
    ae_withDensity_iff (measurable_dispersiveSobolevDensity n s)]
  exact ⟨fun h ↦ h.mono fun ξ hξ ↦ hξ (ENNReal.ofReal_pos.mpr (sobolevDensityReal_pos n s ξ)).ne',
    fun h ↦ h.mono fun _ hξ _ ↦ hξ⟩

private lemma memLp_dispersiveSobolevWeightMeasure_iff {n : ℕ} {s : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℂ} :
    MemLp f 2 (dispersiveSobolevWeightMeasure n s) ↔
      AEStronglyMeasurable f volume ∧
        Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          (1 + ‖ξ‖ ^ 2) ^ s / (2 * Real.pi) ^ n * ‖f ξ‖ ^ 2) volume := by
  have hae : ∀ {h : EuclideanSpace ℝ (Fin n) → ℂ},
      AEStronglyMeasurable h (dispersiveSobolevWeightMeasure n s) ↔
        AEStronglyMeasurable h volume := fun {h} ↦
    ⟨fun ⟨g, hg, hfg⟩ ↦ ⟨g, hg, dispersiveSobolevWeightMeasure_ae_eq_iff.mp hfg⟩,
     fun ⟨g, hg, hfg⟩ ↦ ⟨g, hg, dispersiveSobolevWeightMeasure_ae_eq_iff.mpr hfg⟩⟩
  constructor
  · intro hf
    have hsq := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
    rw [dispersiveSobolevWeightMeasure_def, integrable_withDensity_iff
      (measurable_dispersiveSobolevDensity n s) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hsq
    refine ⟨hae.mp hf.aestronglyMeasurable, hsq.congr (ae_of_all _ fun ξ ↦ ?_)⟩
    dsimp only; rw [ENNReal.toReal_ofReal (sobolevDensityReal_pos n s ξ).le, mul_comm]
  · rintro ⟨hmeas, hint⟩
    refine (memLp_two_iff_integrable_sq_norm (hae.mpr hmeas)).mpr ?_
    rw [dispersiveSobolevWeightMeasure_def, integrable_withDensity_iff
      (measurable_dispersiveSobolevDensity n s) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine hint.congr (ae_of_all _ fun ξ ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (sobolevDensityReal_pos n s ξ).le, mul_comm]

private def joinCoords {n k : ℕ} (hk : k ≤ n)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)))) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦
    if h : i.1 < k then (WithLp.ofLp p).1 ⟨i.1, h⟩ else (WithLp.ofLp p).2 ⟨i.1 - k, by omega⟩

private def splitCoords {n k : ℕ} (hk : k ≤ n) (ξ : EuclideanSpace ℝ (Fin n)) :
    WithLp 2 (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k))) :=
  WithLp.toLp 2
    (WithLp.toLp 2 (fun j : Fin k ↦ ξ ⟨j.1, j.2.trans_le hk⟩),
     WithLp.toLp 2 (fun j : Fin (n - k) ↦ ξ ⟨j.1 + k, by omega⟩))

private lemma splitCoords_joinCoords {n k : ℕ} (hk : k ≤ n)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)))) :
    splitCoords hk (joinCoords hk p) = p := by
  rw [WithLp.ext_iff, Prod.ext_iff]
  constructor
  · ext j; simp [splitCoords, joinCoords]
  · ext j; simp [splitCoords, joinCoords]

private lemma joinCoords_splitCoords {n k : ℕ} (hk : k ≤ n)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    joinCoords hk (splitCoords hk ξ) = ξ := by
  ext i
  dsimp only [joinCoords, splitCoords, WithLp.ofLp_toLp]
  split_ifs with h
  · rfl
  · exact congrArg ξ (Fin.ext (by dsimp; omega))

private def joinCoordsLIE {n k : ℕ} (hk : k ≤ n) :
    WithLp 2 (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k))) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin n) where
  toFun := joinCoords hk
  map_add' p q := by
    ext i; dsimp only [joinCoords, PiLp.add_apply, WithLp.ofLp_toLp]; split_ifs <;> rfl
  map_smul' c p := by
    ext i
    dsimp only [RingHom.id_apply, joinCoords, PiLp.smul_apply, WithLp.ofLp_toLp]
    split_ifs <;> rfl
  invFun := splitCoords hk
  left_inv := splitCoords_joinCoords hk
  right_inv := joinCoords_splitCoords hk
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let e : Fin k ⊕ Fin (n - k) ≃ Fin n :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : (e (Sum.inl j)).1 = j.1 := rfl
      simp [joinCoords, hj, j.2]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : (e (Sum.inr j)).1 = k + j.1 := rfl
      have hnot : ¬ (k + j.1 < k) := by omega
      have hsub : k + j.1 - k = j.1 := by omega
      simp [joinCoords, hj, hnot, hsub]

private lemma measurePreserving_joinCoords {n k : ℕ} (hk : k ≤ n) :
    MeasurePreserving
      (fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) ↦
        joinCoords hk (WithLp.toLp 2 q))
      (volume.prod volume) volume :=
  (joinCoordsLIE hk).measurePreserving.comp
    (WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin (n - k))))

private lemma measurableEmbedding_joinCoords {n k : ℕ} (hk : k ≤ n) :
    MeasurableEmbedding (fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) ↦
      joinCoords hk (WithLp.toLp 2 q)) :=
  (joinCoordsLIE hk).toHomeomorph.measurableEmbedding.comp
    (MeasurableEquiv.toLp 2
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)))).measurableEmbedding

private lemma norm_sq_joinCoords {n k : ℕ} (hk : k ≤ n)
    (q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k))) :
    ‖joinCoords hk (WithLp.toLp 2 q)‖ ^ 2 = ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := by
  change ‖joinCoordsLIE hk (WithLp.toLp 2 q)‖ ^ 2 = ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2
  rw [(joinCoordsLIE hk).norm_map, WithLp.prod_norm_sq_eq_of_L2]
  rfl

private lemma inner_joinCoords_right {n k : ℕ} (hk : k ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i : Fin n, i.1 < k → x i = 0)
    (q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k))) :
    ⟪x, joinCoords hk (WithLp.toLp 2 q)⟫_ℝ =
      ⟪WithLp.toLp 2 (fun j : Fin (n - k) ↦ x ⟨j.1 + k, by omega⟩), q.2⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  let e : Fin k ⊕ Fin (n - k) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  have h1 : ∑ j : Fin k, ⟪x (e (Sum.inl j)), (joinCoords hk (WithLp.toLp 2 q)) (e (Sum.inl j))⟫_ℝ =
      0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj : (e (Sum.inl j)).1 = j.1 := rfl
    rw [hx (e (Sum.inl j)) (by rw [hj]; exact j.2), inner_zero_left]
  rw [h1, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : (e (Sum.inr j)).1 = k + j.1 := rfl
  have he : e (Sum.inr j) = ⟨j.1 + k, by omega⟩ := Fin.ext (by rw [hj]; dsimp; omega)
  rw [he]
  dsimp only [joinCoords, WithLp.ofLp_toLp]
  have hnot' : ¬ (j.1 + k < k) := by omega
  have hsub' : j.1 + k - k = j.1 := by omega
  simp [hnot', hsub']

private lemma integrable_sobolevWeight_neg_euc {k : ℕ} {α : ℝ} (hα : (k : ℝ) / 2 < α) :
    Integrable (fun y : EuclideanSpace ℝ (Fin k) ↦ (1 + ‖y‖ ^ 2) ^ (-α)) volume := by
  have hkr : (Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) : ℝ) < 2 * α := by
    rw [finrank_euclideanSpace_fin]; linarith
  have h := integrable_rpow_neg_one_add_norm_sq (E := EuclideanSpace ℝ (Fin k)) (μ := volume) hkr
  simpa only [show -(2 * α) / 2 = -α by ring] using h

private lemma integrable_rpow_mul_gaussian_euc (m : ℕ) (p : ℝ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun z : EuclideanSpace ℝ (Fin m) ↦
      (1 + ‖z‖ ^ 2) ^ p * Real.exp (-a * ‖z‖ ^ 2)) volume := by
  let r : ℕ := Nat.ceil (max p 0) + 1
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hr_ge : p ≤ (r : ℝ) := (le_max_left _ _).trans
    ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
  let C : ℝ := 1 + 2 * (r : ℝ) / a
  have hdom : Integrable (fun z : EuclideanSpace ℝ (Fin m) ↦
      C ^ r * Real.exp (-(a / 2) * ‖z‖ ^ 2)) volume := by
    have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := EuclideanSpace ℝ (Fin m)) (b := ((a / 2 : ℝ) : ℂ)) (by simpa using half_pos ha)
      0 0).norm
    refine (h.congr (ae_of_all _ fun z ↦ ?_)).const_mul (C ^ r)
    dsimp only; rw [Complex.norm_exp]; simp [← Complex.ofReal_pow]
  refine hdom.mono' (((continuous_sobolevWeightReal m p).mul
    (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)))).aestronglyMeasurable)
    (ae_of_all _ fun z ↦ ?_)
  have hpos : 0 < 1 + ‖z‖ ^ 2 := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hpos.le _) (Real.exp_pos _).le)]
  have hpow_r : (1 + ‖z‖ ^ 2) ^ p ≤ (1 + ‖z‖ ^ 2) ^ r :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖z‖]) hr_ge).trans_eq
      (Real.rpow_natCast _ r)
  have hlin : 1 + ‖z‖ ^ 2 ≤ C * Real.exp (a * ‖z‖ ^ 2 / (2 * (r : ℝ))) := by
    have h1 : 1 + ‖z‖ ^ 2 ≤ C * (1 + a * ‖z‖ ^ 2 / (2 * (r : ℝ))) := by
      have hid : C * (1 + a * ‖z‖ ^ 2 / (2 * (r : ℝ))) =
          1 + ‖z‖ ^ 2 + (2 * (r : ℝ) / a + a * ‖z‖ ^ 2 / (2 * (r : ℝ))) := by
        dsimp only [C]; field_simp [hr_pos.ne', ha.ne']; ring
      rw [hid]
      linarith [show (0 : ℝ) ≤ 2 * (r : ℝ) / a + a * ‖z‖ ^ 2 / (2 * (r : ℝ)) by positivity]
    exact h1.trans (mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp (a * ‖z‖ ^ 2 / (2 * (r : ℝ)))]) (by positivity))
  have hrp : (1 + ‖z‖ ^ 2) ^ r ≤ C ^ r * Real.exp ((a / 2) * ‖z‖ ^ 2) :=
    (pow_le_pow_left₀ hpos.le hlin r).trans_eq <| by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; field_simp [hr_pos.ne']
  calc (1 + ‖z‖ ^ 2) ^ p * Real.exp (-a * ‖z‖ ^ 2)
      ≤ (C ^ r * Real.exp ((a / 2) * ‖z‖ ^ 2)) * Real.exp (-a * ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (hpow_r.trans hrp) (Real.exp_pos _).le
    _ = C ^ r * Real.exp (-(a / 2) * ‖z‖ ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-! ### Section 2: Dyadic Cube and Gaussian Lower Bounds -/

private lemma dyadic_cube_gaussian_lower_bound {k : ℕ} (hk : 1 ≤ k) {β : ℝ}
    (h2β : 2 * β ≤ (k : ℝ)) :
    ∃ c > 0, ∀ N : ℕ, 1 ≤ N →
      c * (N : ℝ) ^ ((k : ℝ) - 2 * β) ≤
        ∫ y : EuclideanSpace ℝ (Fin k),
          Real.exp (-(‖y‖ ^ 2 / (((N + 1 : ℕ) : ℝ) ^ 2))) * (1 + ‖y‖ ^ 2) ^ (-β) := by
  let c : ℝ := Real.exp (-(k : ℝ)) *
    min (((k : ℝ) + 1) ^ (-β)) ((k : ℝ) ^ (-β) / 2 ^ (-2 * β)) * (2 : ℝ) ^ (-(k : ℝ))
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, fun N hN ↦ ?_⟩
  let M : ℝ := (N : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let Q : Set (EuclideanSpace ℝ (Fin k)) := {y | ∀ i : Fin k, y i ∈ Icc (M / 2) M}
  have hQ_meas : MeasurableSet Q := by
    have heq : Q = ⋂ i : Fin k, (fun y : EuclideanSpace ℝ (Fin k) ↦ y i) ⁻¹' Icc (M / 2) M := by
      ext y; simp [Q]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ i).measurable
  have hQ_vol : volume Q = ENNReal.ofReal ((M / 2) ^ k) := by
    have hpre : (@WithLp.toLp 2 (Fin k → ℝ)) ⁻¹' Q =
        Set.univ.pi fun _ : Fin k ↦ Icc (M / 2) M := by
      ext v
      simp only [mem_preimage, mem_ofPred_eq, pi_univ_Icc, mem_Icc, Q]
      exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩, fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩⟩
    rw [← (PiLp.volume_preserving_toLp (Fin k)).measure_preimage hQ_meas.nullMeasurableSet, hpre,
      volume_pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.volume_Icc,
      show M - M / 2 = M / 2 by ring, ← ENNReal.ofReal_pow (by positivity)]
  let h_real : EuclideanSpace ℝ (Fin k) → ℝ := fun y ↦
    Real.exp (-(‖y‖ ^ 2 / (((N + 1 : ℕ) : ℝ) ^ 2))) * (1 + ‖y‖ ^ 2) ^ (-β)
  have hint_real : Integrable h_real volume := by
    refine (integrable_rpow_mul_gaussian_euc k (-β)
      (a := (((N + 1 : ℕ) : ℝ) ^ 2)⁻¹) (by positivity)).congr (ae_of_all _ fun y ↦ ?_)
    dsimp only [h_real]; rw [mul_comm, neg_mul, inv_mul_eq_div]
  have hQ_norm_le : ∀ y ∈ Q, ‖y‖ ^ 2 ≤ (k : ℝ) * M ^ 2 := fun y hy ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin k, ‖y i‖ ^ 2
        ≤ ∑ _ : Fin k, M ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have hi := hy i; rw [Real.norm_eq_abs, sq_abs]
          exact sq_le_sq' (by linarith [hi.1, hM_pos]) hi.2
      _ = (k : ℝ) * M ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hQ_norm_ge : ∀ y ∈ Q, (k : ℝ) * (M / 2) ^ 2 ≤ ‖y‖ ^ 2 := fun y hy ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    calc (k : ℝ) * (M / 2) ^ 2
        = ∑ _ : Fin k, (M / 2) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin k, ‖y i‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have hi := hy i; rw [Real.norm_eq_abs, sq_abs]; nlinarith [hi.1, hM_pos]
  let c₀ : ℝ := Real.exp (-(k : ℝ)) *
    min (((k : ℝ) + 1) ^ (-β)) ((k : ℝ) ^ (-β) / 2 ^ (-2 * β)) * M ^ (-2 * β)
  have hc_le : ∀ y ∈ Q, c₀ ≤ h_real y := fun y hy ↦ by
    have hexp_ge : Real.exp (-(k : ℝ)) ≤ Real.exp (-(‖y‖ ^ 2 / (((N + 1 : ℕ) : ℝ) ^ 2))) := by
      rw [Real.exp_le_exp, show (((N + 1 : ℕ) : ℝ) ^ 2) = M ^ 2 by dsimp only [M]; push_cast; ring,
        neg_le_neg_iff, div_le_iff₀ (sq_pos_of_pos hM_pos)]
      exact hQ_norm_le y hy
    have hw_ge : min (((k : ℝ) + 1) ^ (-β)) ((k : ℝ) ^ (-β) / 2 ^ (-2 * β)) * M ^ (-2 * β) ≤
        (1 + ‖y‖ ^ 2) ^ (-β) := by
      rcases le_or_gt 0 β with hβ0 | hβ0
      · have h1M : (1 : ℝ) ≤ M ^ 2 := by
          have : (1 : ℝ) ≤ M := by dsimp only [M]; linarith [Nat.cast_nonneg (α := ℝ) N]
          nlinarith
        have hpow : (((k : ℝ) + 1) * M ^ 2) ^ (-β) ≤ (1 + ‖y‖ ^ 2) ^ (-β) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [hQ_norm_le y hy])
            (neg_nonpos.mpr hβ0)
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast M 2,
          ← Real.rpow_mul hM_pos.le, show ((2 : ℕ) : ℝ) * -β = -2 * β by push_cast; ring] at hpow
        exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
          (Real.rpow_nonneg hM_pos.le _)).trans hpow
      · have _hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
        have hpow : ((k : ℝ) * (M / 2) ^ 2) ^ (-β) ≤ (1 + ‖y‖ ^ 2) ^ (-β) :=
          Real.rpow_le_rpow (by positivity) (by linarith [hQ_norm_ge y hy]) (by linarith)
        rw [Real.mul_rpow (by positivity) (by positivity), div_pow,
          Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast M 2,
          ← Real.rpow_mul hM_pos.le, ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul zero_le_two,
          show ((2 : ℕ) : ℝ) * -β = -2 * β by push_cast; ring] at hpow
        calc min (((k : ℝ) + 1) ^ (-β)) ((k : ℝ) ^ (-β) / 2 ^ (-2 * β)) * M ^ (-2 * β)
            ≤ ((k : ℝ) ^ (-β) / 2 ^ (-2 * β)) * M ^ (-2 * β) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hM_pos.le _)
          _ = (k : ℝ) ^ (-β) * (M ^ (-2 * β) / 2 ^ (-2 * β)) := by ring
          _ ≤ (1 + ‖y‖ ^ 2) ^ (-β) := hpow
    simpa only [c₀, h_real, mul_assoc] using
      mul_le_mul hexp_ge hw_ge (by positivity) (Real.exp_pos _).le
  have hint_ge : c₀ * (M / 2) ^ k ≤ ∫ y, h_real y := by
    have hset : c₀ * (M / 2) ^ k ≤ ∫ y in Q, h_real y := by
      have hconst : ∫ _ in Q, c₀ = c₀ * (M / 2) ^ k := by
        rw [setIntegral_const, Measure.real, hQ_vol, ENNReal.toReal_ofReal (by positivity),
          smul_eq_mul, mul_comm]
      rw [← hconst]
      exact setIntegral_mono_on
        (integrableOn_const (hs := by rw [hQ_vol]; exact ENNReal.ofReal_ne_top))
        hint_real.integrableOn hQ_meas hc_le
    exact hset.trans (setIntegral_le_integral hint_real (ae_of_all _ fun y ↦
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by positivity) _)))
  have hpow_ge : (2 : ℝ) ^ (-(k : ℝ)) * (N : ℝ) ^ ((k : ℝ) - 2 * β) ≤
      M ^ (-2 * β) * (M / 2) ^ k := by
    have hM_split : M ^ (-2 * β) * (M / 2) ^ k =
        (2 : ℝ) ^ (-(k : ℝ)) * M ^ ((k : ℝ) - 2 * β) := by
      rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast M k, ← Real.rpow_natCast (2 : ℝ) k,
        ← Real.rpow_neg zero_le_two]
      calc M ^ (-2 * β) * (M ^ (k : ℝ) * (2 : ℝ) ^ (-(k : ℝ)))
          = (2 : ℝ) ^ (-(k : ℝ)) * (M ^ (k : ℝ) * M ^ (-2 * β)) := by ring
        _ = (2 : ℝ) ^ (-(k : ℝ)) * M ^ ((k : ℝ) - 2 * β) := by
          rw [← Real.rpow_add hM_pos]; ring_nf
    rw [hM_split]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hN_pos.le (by dsimp only [M]; linarith) (sub_nonneg.mpr h2β))
      (Real.rpow_nonneg zero_le_two _)
  calc c * (N : ℝ) ^ ((k : ℝ) - 2 * β)
      = (Real.exp (-(k : ℝ)) * min (((k : ℝ) + 1) ^ (-β)) ((k : ℝ) ^ (-β) / 2 ^ (-2 * β))) *
          ((2 : ℝ) ^ (-(k : ℝ)) * (N : ℝ) ^ ((k : ℝ) - 2 * β)) := by dsimp only [c]; ring
    _ ≤ (Real.exp (-(k : ℝ)) * min (((k : ℝ) + 1) ^ (-β)) ((k : ℝ) ^ (-β) / 2 ^ (-2 * β))) *
          (M ^ (-2 * β) * (M / 2) ^ k) := mul_le_mul_of_nonneg_left hpow_ge (by positivity)
    _ = c₀ * (M / 2) ^ k := by dsimp only [c₀]; ring
    _ ≤ ∫ y, h_real y := hint_ge

private lemma gaussian_oscillatory_integral_eq {m : ℕ} {a : ℝ} (ha : 0 < a)
    (w : EuclideanSpace ℝ (Fin m)) :
    (∫ z : EuclideanSpace ℝ (Fin m),
      Complex.exp (-(a : ℂ) * (‖z‖ : ℂ) ^ 2 + Complex.I * (⟪w, z⟫_ℝ : ℂ))) =
      (((Real.pi / a) ^ ((m : ℝ) / 2) * Real.exp (-(‖w‖ ^ 2 / (4 * a))) : ℝ) : ℂ) := by
  have hb : 0 < (a : ℂ).re := by simpa using ha
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (ι := Fin m) hb Complex.I w
  rw [Fintype.card_fin] at h
  have hm_cast : ((m : ℂ) / 2) = (((m : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
  have hcpow : (((Real.pi / a : ℝ) : ℂ) ^ ((m : ℂ) / 2)) =
      (((Real.pi / a) ^ ((m : ℝ) / 2) : ℝ) : ℂ) := by
    rw [hm_cast, ← Complex.ofReal_cpow (div_pos Real.pi_pos ha).le]
  have hexp : (-((‖w‖ : ℂ) ^ 2) / (4 * (a : ℂ))) = ((-(‖w‖ ^ 2 / (4 * a)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [h, Complex.I_sq, neg_one_mul, ← Complex.ofReal_div, hcpow, hexp, ← Complex.ofReal_exp,
    Complex.ofReal_mul]

/-! ### Section 3: Codimension-$k$ Subspace Divergence Theorems -/

/-- **Codimension-$k$ coordinate subspace divergence witness**: whenever $1 \le k \le n$ and
$s < k / 2$, for every radial symbol $\psi : \mathbb{R} \to \mathbb{R}$ there exists physical-space
Sobolev initial data `u ∈ H^{s}(EuclideanSpace ℝ (Fin n))` whose divergence set contains the
codimension-$k$ subspace $\{x \in \mathbb{R}^n : x_i = 0 \text{ for all } i < k\}$. -/
theorem exists_subspace_subset_dispersiveDivergenceSet {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {s : ℝ} (hs : s < (k : ℝ) / 2) (ψ : ℝ → ℝ) :
    ∃ u : H^{s}(EuclideanSpace ℝ (Fin n)),
      {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, i.1 < k → x i = 0} ⊆
        dispersiveDivergenceSet ψ u := by
  let β : ℝ := s / 4 + 3 * (k : ℝ) / 8
  have h2β_lt : 2 * β < (k : ℝ) := by dsimp only [β]; linarith
  have hsob_gt : (k : ℝ) / 2 < 2 * β - s := by dsimp only [β]; linarith
  let Φ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) → EuclideanSpace ℝ (Fin n) :=
    fun q ↦ joinCoords hkn (WithLp.toLp 2 q)
  have hmp : MeasurePreserving Φ (volume.prod volume) volume := measurePreserving_joinCoords hkn
  have hemb : MeasurableEmbedding Φ := measurableEmbedding_joinCoords hkn
  let g_prod : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) → ℝ :=
    fun q ↦ (1 + ‖q.1‖ ^ 2) ^ (-β) * Real.exp (-‖q.2‖ ^ 2)
  let g : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ ↦
    ((g_prod (WithLp.ofLp (splitCoords hkn ξ)) : ℝ) : ℂ)
  have hg_comp : ∀ q, g (Φ q) = ((g_prod q : ℝ) : ℂ) := fun q ↦ by
    dsimp only [g, Φ]; rw [splitCoords_joinCoords, WithLp.ofLp_toLp]
  have hg_cont : Continuous g := by
    have hc_split : Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        WithLp.ofLp (splitCoords hkn ξ)) :=
      (WithLp.homeomorphProd 2 (EuclideanSpace ℝ (Fin k))
        (EuclideanSpace ℝ (Fin (n - k)))).continuous.comp (joinCoordsLIE hkn).symm.continuous
    have hc_prod : Continuous g_prod :=
      ((continuous_sobolevWeightReal k (-β)).comp continuous_fst).mul
        (Real.continuous_exp.comp ((continuous_norm.comp continuous_snd).pow 2).neg)
    exact Complex.continuous_ofReal.comp (hc_prod.comp hc_split)
  have hg_mem : MemLp g 2 (dispersiveSobolevWeightMeasure n s) := by
    refine memLp_dispersiveSobolevWeightMeasure_iff.mpr ⟨hg_cont.aestronglyMeasurable, ?_⟩
    rw [← hmp.integrable_comp_emb hemb]
    let p_s : ℝ := max s 0
    have hint1 : Integrable (fun y : EuclideanSpace ℝ (Fin k) ↦
        (1 + ‖y‖ ^ 2) ^ (-(2 * β - s))) volume := integrable_sobolevWeight_neg_euc hsob_gt
    have hint2 : Integrable (fun z : EuclideanSpace ℝ (Fin (n - k)) ↦
        (1 + ‖z‖ ^ 2) ^ p_s * Real.exp (-2 * ‖z‖ ^ 2)) volume :=
      integrable_rpow_mul_gaussian_euc (n - k) p_s two_pos
    have hprod : Integrable (fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) ↦
        ((2 * Real.pi : ℝ) ^ n)⁻¹ * ((1 + ‖q.1‖ ^ 2) ^ (-(2 * β - s)) *
          ((1 + ‖q.2‖ ^ 2) ^ p_s * Real.exp (-2 * ‖q.2‖ ^ 2)))) (volume.prod volume) :=
      (hint1.mul_prod hint2).const_mul _
    refine hprod.mono' ((((continuous_sobolevWeightReal n s).div_const _).mul
      (hg_cont.norm.pow 2)).aestronglyMeasurable.comp_measurable hemb.measurable)
      (ae_of_all _ fun q ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [hg_comp q, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le)]
    have hpos_ξ : 0 < 1 + ‖Φ q‖ ^ 2 := by positivity
    have hpos1 : 0 < 1 + ‖q.1‖ ^ 2 := by positivity
    have hpos2 : 0 < 1 + ‖q.2‖ ^ 2 := by positivity
    rw [Real.norm_of_nonneg (mul_nonneg (sobolevDensityReal_pos n s (Φ q)).le (sq_nonneg _))]
    have hnorm_Φ : 1 + ‖Φ q‖ ^ 2 = 1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := by
      dsimp only [Φ]; rw [norm_sq_joinCoords]; ring
    have hws_le : (1 + ‖Φ q‖ ^ 2) ^ s ≤ (1 + ‖q.1‖ ^ 2) ^ s * (1 + ‖q.2‖ ^ 2) ^ p_s := by
      rcases le_or_gt 0 s with hs0 | hs0
      · have hprod_le : 1 + ‖Φ q‖ ^ 2 ≤ (1 + ‖q.1‖ ^ 2) * (1 + ‖q.2‖ ^ 2) := by
          rw [hnorm_Φ]; nlinarith [sq_nonneg ‖q.1‖, sq_nonneg ‖q.2‖]
        have hp_eq : p_s = s := max_eq_left hs0
        calc (1 + ‖Φ q‖ ^ 2) ^ s
            ≤ ((1 + ‖q.1‖ ^ 2) * (1 + ‖q.2‖ ^ 2)) ^ s := Real.rpow_le_rpow hpos_ξ.le hprod_le hs0
          _ = (1 + ‖q.1‖ ^ 2) ^ s * (1 + ‖q.2‖ ^ 2) ^ p_s := by
            rw [Real.mul_rpow hpos1.le hpos2.le, hp_eq]
      · have hge1 : 1 + ‖q.1‖ ^ 2 ≤ 1 + ‖Φ q‖ ^ 2 := by
          rw [hnorm_Φ]; linarith [sq_nonneg ‖q.2‖]
        have hp0 : p_s = 0 := max_eq_right hs0.le
        rw [hp0, Real.rpow_zero, mul_one]
        exact Real.rpow_le_rpow_of_nonpos hpos1 hge1 hs0.le
    have hgsq : g_prod q ^ 2 = (1 + ‖q.1‖ ^ 2) ^ (-2 * β) * Real.exp (-2 * ‖q.2‖ ^ 2) := by
      dsimp only [g_prod]
      rw [mul_pow, ← Real.rpow_natCast ((1 + ‖q.1‖ ^ 2) ^ (-β)) 2, ← Real.rpow_mul hpos1.le,
        ← Real.exp_nat_mul]
      congr 2 <;> push_cast <;> ring
    rw [hgsq, div_eq_mul_inv]
    calc (1 + ‖Φ q‖ ^ 2) ^ s * ((2 * Real.pi : ℝ) ^ n)⁻¹ *
          ((1 + ‖q.1‖ ^ 2) ^ (-2 * β) * Real.exp (-2 * ‖q.2‖ ^ 2))
        ≤ ((1 + ‖q.1‖ ^ 2) ^ s * (1 + ‖q.2‖ ^ 2) ^ p_s) * ((2 * Real.pi : ℝ) ^ n)⁻¹ *
            ((1 + ‖q.1‖ ^ 2) ^ (-2 * β) * Real.exp (-2 * ‖q.2‖ ^ 2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hws_le (by positivity))
            (by positivity)
      _ = ((2 * Real.pi : ℝ) ^ n)⁻¹ *
            (((1 + ‖q.1‖ ^ 2) ^ s * (1 + ‖q.1‖ ^ 2) ^ (-2 * β)) *
              ((1 + ‖q.2‖ ^ 2) ^ p_s * Real.exp (-2 * ‖q.2‖ ^ 2))) := by ring
      _ = ((2 * Real.pi : ℝ) ^ n)⁻¹ * ((1 + ‖q.1‖ ^ 2) ^ (-(2 * β - s)) *
            ((1 + ‖q.2‖ ^ 2) ^ p_s * Real.exp (-2 * ‖q.2‖ ^ 2))) := by
          rw [← Real.rpow_add hpos1]; congr 3; ring
  let f : DispersiveSobolevSpace n s := hg_mem.toLp g
  let u : H^{s}(EuclideanSpace ℝ (Fin n)) := (physFourierCLE n s).symm f
  refine ⟨u, fun x hx ↦ ?_⟩
  rw [dispersiveDivergenceSet_eq_radial, ContinuousLinearEquiv.apply_symm_apply,
    mem_radialDispersiveDivergenceSet_iff]
  rintro ⟨v, hv, -, -⟩
  have hf_ae : (f : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] g :=
    dispersiveSobolevWeightMeasure_ae_eq_iff.mp (MemLp.coeFn_toLp hg_mem)
  have h_re_tend : Tendsto (fun N : ℕ ↦ (smoothRadialDispersiveOp ψ (N + 1) 0 f x).re)
      atTop (𝓝 v.re) := (Complex.continuous_re.tendsto v).comp hv
  obtain ⟨c_y, hc_y_pos, hc_y_lb⟩ := dyadic_cube_gaussian_lower_bound hk1 h2β_lt.le
  let x'' : EuclideanSpace ℝ (Fin (n - k)) :=
    WithLp.toLp 2 fun j : Fin (n - k) ↦ x ⟨j.1 + k, by omega⟩
  let c_z : ℝ := (Real.pi / 2) ^ (((n - k : ℕ) : ℝ) / 2) * Real.exp (-(‖x''‖ ^ 2 / 4))
  have hc_z_pos : 0 < c_z := by positivity
  let K_x : ℝ := ((2 * Real.pi) ^ n)⁻¹ * c_y * c_z
  have hK_pos : 0 < K_x := by positivity
  have h_re_lb : ∀ N : ℕ, 1 ≤ N →
      K_x * (N : ℝ) ^ ((k : ℝ) - 2 * β) ≤
        (smoothRadialDispersiveOp ψ (N + 1) 0 f x).re := fun N hN ↦ by
    let M2 : ℝ := ((N + 1 : ℕ) : ℝ) ^ 2
    have hM2_ge1 : (1 : ℝ) ≤ M2 := by
      dsimp only [M2]
      have : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
      nlinarith
    have hM2_pos : 0 < M2 := by linarith
    let a_N : ℝ := 1 + M2⁻¹
    have ha_gt1 : 1 < a_N := by dsimp only [a_N]; linarith [inv_pos.mpr hM2_pos]
    have ha_le2 : a_N ≤ 2 := by
      dsimp only [a_N]; linarith [inv_le_one_of_one_le₀ hM2_ge1]
    let F_y : EuclideanSpace ℝ (Fin k) → ℝ :=
      fun y ↦ Real.exp (-(‖y‖ ^ 2 / M2)) * (1 + ‖y‖ ^ 2) ^ (-β)
    let F_z : EuclideanSpace ℝ (Fin (n - k)) → ℂ :=
      fun z ↦ Complex.exp (-(a_N : ℂ) * (‖z‖ : ℂ) ^ 2 + Complex.I * (⟪x'', z⟫_ℝ : ℂ))
    have hint_eq : (∫ ξ : EuclideanSpace ℝ (Fin n),
        (dispersiveGaussianCutoff (N + 1) ξ : ℂ) *
          Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + 0 * ψ ‖ξ‖ : ℝ) : ℂ)) * f ξ) =
        ((∫ y, F_y y : ℝ) : ℂ) * ∫ z, F_z z := by
      have hcongr1 : (∫ ξ : EuclideanSpace ℝ (Fin n),
          (dispersiveGaussianCutoff (N + 1) ξ : ℂ) *
            Complex.exp (Complex.I * ((⟪x, ξ⟫_ℝ + 0 * ψ ‖ξ‖ : ℝ) : ℂ)) * f ξ) =
          ∫ ξ : EuclideanSpace ℝ (Fin n),
            (dispersiveGaussianCutoff (N + 1) ξ : ℂ) *
              Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * g ξ := by
        refine integral_congr_ae ?_
        filter_upwards [hf_ae] with ξ hξ
        rw [hξ]; simp
      rw [hcongr1, ← hmp.integral_comp hemb]
      have hprod_eq : (∫ q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)),
          (dispersiveGaussianCutoff (N + 1) (Φ q) : ℂ) *
            Complex.exp (Complex.I * (⟪x, Φ q⟫_ℝ : ℂ)) * g (Φ q) ∂(volume.prod volume)) =
          ∫ q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)),
            (F_y q.1 : ℂ) * F_z q.2 ∂(volume.prod volume) := by
        refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
        dsimp only [Function.comp_apply, Φ]
        rw [dispersiveGaussianCutoff_apply, norm_sq_joinCoords hkn,
          inner_joinCoords_right hkn hx q]
        change (Real.exp (-((‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) / M2)) : ℂ) *
            Complex.exp (Complex.I * (⟪x'', q.2⟫_ℝ : ℂ)) * g (Φ q) =
          (F_y q.1 : ℂ) * F_z q.2
        rw [hg_comp q]
        dsimp only [g_prod, F_y, F_z, a_N]
        rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_exp,
          Complex.ofReal_exp]
        have hsplit : (-((‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) / M2) : ℝ) =
            -(‖q.1‖ ^ 2 / M2) + -(‖q.2‖ ^ 2 / M2) := by ring
        rw [hsplit, Complex.ofReal_add, Complex.exp_add]
        have hz_eq : Complex.exp (((-(‖q.2‖ ^ 2 / M2) : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (⟪x'', q.2⟫_ℝ : ℂ)) *
              Complex.exp (((-‖q.2‖ ^ 2 : ℝ) : ℂ)) =
            Complex.exp (-(((1 + M2⁻¹ : ℝ) : ℂ)) * (‖q.2‖ : ℂ) ^ 2 +
              Complex.I * (⟪x'', q.2⟫_ℝ : ℂ)) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1; push_cast; ring
        calc (Complex.exp (((-(‖q.1‖ ^ 2 / M2) : ℝ) : ℂ)) *
                Complex.exp (((-(‖q.2‖ ^ 2 / M2) : ℝ) : ℂ))) *
              Complex.exp (Complex.I * (⟪x'', q.2⟫_ℝ : ℂ)) *
              ((((1 + ‖q.1‖ ^ 2) ^ (-β) : ℝ) : ℂ) * Complex.exp (((-‖q.2‖ ^ 2 : ℝ) : ℂ)))
            = (Complex.exp (((-(‖q.1‖ ^ 2 / M2) : ℝ) : ℂ)) *
                (((1 + ‖q.1‖ ^ 2) ^ (-β) : ℝ) : ℂ)) *
              (Complex.exp (((-(‖q.2‖ ^ 2 / M2) : ℝ) : ℂ)) *
                Complex.exp (Complex.I * (⟪x'', q.2⟫_ℝ : ℂ)) *
                Complex.exp (((-‖q.2‖ ^ 2 : ℝ) : ℂ))) := by ring
          _ = (Complex.exp (((-(‖q.1‖ ^ 2 / M2) : ℝ) : ℂ)) *
                (((1 + ‖q.1‖ ^ 2) ^ (-β) : ℝ) : ℂ)) *
              Complex.exp (-(((1 + M2⁻¹ : ℝ) : ℂ)) * (‖q.2‖ : ℂ) ^ 2 +
                Complex.I * (⟪x'', q.2⟫_ℝ : ℂ)) := by rw [hz_eq]
      rw [hprod_eq, integral_prod_mul (μ := volume) (ν := volume) (fun y ↦ (F_y y : ℂ)) F_z,
        integral_complex_ofReal]
    have hFz_val : ∫ z, F_z z =
        (((Real.pi / a_N) ^ (((n - k : ℕ) : ℝ) / 2) *
          Real.exp (-(‖x''‖ ^ 2 / (4 * a_N))) : ℝ) : ℂ) :=
      gaussian_oscillatory_integral_eq (by positivity : 0 < a_N) x''
    have hre_op : (smoothRadialDispersiveOp ψ (N + 1) 0 f x).re =
        ((2 * Real.pi) ^ n)⁻¹ * (∫ y, F_y y) *
          ((Real.pi / a_N) ^ (((n - k : ℕ) : ℝ) / 2) * Real.exp (-(‖x''‖ ^ 2 / (4 * a_N)))) := by
      rw [smoothRadialDispersiveOp_apply, hint_eq, hFz_val, ← Complex.ofReal_mul,
        Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re, mul_assoc]
    rw [hre_op]
    have hFy_ge : c_y * (N : ℝ) ^ ((k : ℝ) - 2 * β) ≤ ∫ y, F_y y := hc_y_lb N hN
    have hcz_ge : c_z ≤ (Real.pi / a_N) ^ (((n - k : ℕ) : ℝ) / 2) *
        Real.exp (-(‖x''‖ ^ 2 / (4 * a_N))) := by
      have h1 : (Real.pi / 2) ^ (((n - k : ℕ) : ℝ) / 2) ≤
          (Real.pi / a_N) ^ (((n - k : ℕ) : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) ha_le2) (by positivity)
      have h2 : Real.exp (-(‖x''‖ ^ 2 / 4)) ≤ Real.exp (-(‖x''‖ ^ 2 / (4 * a_N))) := by
        rw [Real.exp_le_exp, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    calc K_x * (N : ℝ) ^ ((k : ℝ) - 2 * β)
        = ((2 * Real.pi) ^ n)⁻¹ * (c_y * (N : ℝ) ^ ((k : ℝ) - 2 * β)) * c_z := by
          dsimp only [K_x]; ring
      _ ≤ ((2 * Real.pi) ^ n)⁻¹ * (∫ y, F_y y) *
            ((Real.pi / a_N) ^ (((n - k : ℕ) : ℝ) / 2) *
              Real.exp (-(‖x''‖ ^ 2 / (4 * a_N)))) := by
          refine mul_le_mul ?_ hcz_ge hc_z_pos.le ?_
          · exact mul_le_mul_of_nonneg_left hFy_ge (by positivity)
          · exact mul_nonneg (by positivity)
              ((mul_pos hc_y_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _)).le.trans hFy_ge)
  have h_top : Tendsto (fun N : ℕ ↦ K_x * (N : ℝ) ^ ((k : ℝ) - 2 * β)) atTop atTop :=
    ((tendsto_rpow_atTop (sub_pos.mpr h2β_lt)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      hK_pos
  obtain ⟨N, hN1, hN_gt⟩ := ((eventually_ge_atTop 1).and
    (h_top.eventually (eventually_gt_atTop (v.re + 1)))).and
      (h_re_tend.eventually (gt_mem_nhds (by linarith : v.re < v.re + 1))) |>.exists
  linarith [h_re_lb N hN1.1, hN1.2, hN_gt]

/-- **Codimension-$k$ divergence-set dimension lower bound**: whenever $1 \le k \le n$ and
$s < k / 2$, for every radial symbol $\psi : \mathbb{R} \to \mathbb{R}$ one has
`ENNReal.ofReal ((n : ℝ) - (k : ℝ)) ≤ dispersiveDivergenceDim ψ n s`. -/
theorem sub_le_dispersiveDivergenceDim {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {s : ℝ} (hs : s < (k : ℝ) / 2) (ψ : ℝ → ℝ) :
    ENNReal.ofReal ((n : ℝ) - (k : ℝ)) ≤ dispersiveDivergenceDim ψ n s := by
  obtain ⟨u, hu⟩ := exists_subspace_subset_dispersiveDivergenceSet hk1 hkn hs ψ
  let ι : EuclideanSpace ℝ (Fin (n - k)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (joinCoordsLIE hkn).toLinearIsometry.comp
      ({ toFun := fun z ↦ WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin k)), z)
         map_add' := fun z₁ z₂ ↦ by rw [WithLp.ext_iff, Prod.ext_iff]; simp
         map_smul' := fun c z ↦ by rw [WithLp.ext_iff, Prod.ext_iff]; simp
         norm_map' := fun z ↦ by
           rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
           simp } :
        EuclideanSpace ℝ (Fin (n - k)) →ₗᵢ[ℝ]
          WithLp 2 (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k))))
  have hrange : range ι = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, i.1 < k → x i = 0} := by
    ext x
    simp only [mem_range, mem_ofPred_eq]
    constructor
    · rintro ⟨z, rfl⟩ i hi
      change joinCoords hkn (WithLp.toLp 2 (0, z)) i = 0
      simp [joinCoords, hi]
    · intro hx
      refine ⟨WithLp.toLp 2 (fun j : Fin (n - k) ↦ x ⟨j.1 + k, by omega⟩), ?_⟩
      ext i
      change joinCoords hkn (WithLp.toLp 2 (0, _)) i = x i
      dsimp only [joinCoords, WithLp.ofLp_toLp]
      split_ifs with hi
      · exact (hx i hi).symm
      · exact congrArg x (Fin.ext (by dsimp; omega))
  have hdim : dimH {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, i.1 < k → x i = 0} =
      ENNReal.ofReal ((n : ℝ) - (k : ℝ)) := by
    rw [← hrange, ← image_univ, ι.isometry.dimH_image, Real.dimH_univ_eq_finrank,
      finrank_euclideanSpace_fin, ← Nat.cast_sub hkn, ENNReal.ofReal_natCast]
  rw [dispersiveDivergenceDim_def, ← hdim]
  exact (dimH_mono hu).trans (le_iSup (fun v : H^{s}(EuclideanSpace ℝ (Fin n)) ↦
    dimH (dispersiveDivergenceSet ψ v)) u)

end PaperLib.DispersiveDivergence

end
