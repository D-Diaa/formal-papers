module

public import PaperLib.Analysis.NonlinearKineticDecoupling.CurvedHypersurface

import PaperLib.Analysis.NonlinearKineticDecoupling.ParabolicCaps
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Discrete Exponential-Sum Bridge and Null-Subspace Sharpness on Curved Hypersurfaces

Bridge (under standard Lean axioms) between Bourgain–Demeter $\ell^2(L^p)$ decoupling on curved
hypersurface graphs
$\{(x, \varphi(x)) : x \in [-1, 1]^m\}$ and $L^p([0, R]^{m + 1})$ moments of discrete
$L^{-1}$-separated exponential sums, supercritical $L^\infty$ Cauchy–Schwarz upgrading, full-range
($2 \le p < \infty$) discrete exponential-sum bounds for nonvanishing $C^2$ planar curves, and
null-$k$-plane sharpness refutations.

## Main declarations

* Curved-hypersurface exponential sums, box moments, and Lipschitz helpers:
  `MeasureTheory.hypersurfaceExpSum`, `MeasureTheory.hypersurfaceExpSum_def`,
  `MeasureTheory.hypersurfaceExpSum_empty`, `MeasureTheory.continuous_hypersurfaceExpSum`,
  `MeasureTheory.hypersurfaceExpSumBoxIntegral`, `MeasureTheory.hypersurfaceExpSumBoxIntegral_def`,
  `MeasureTheory.hypersurfaceExpSumBoxIntegral_nonneg`,
  `MeasureTheory.norm_hypersurfaceExpSum_le_sqrt_card_mul_l2`,
  `MeasureTheory.norm_hypersurfaceExpSum_add`,
  `MeasureTheory.HasBoundedC3NormOnUnitCube.lipschitz_unitFreqCube`,
  `MeasureTheory.IsNonvanishingC2CurveOnUnitInterval.lipschitz_unitFreqCube`.
* Wave-packet decoupling bridge and supercritical upgrade:
  `MeasureTheory.hypersurfaceExpSumBoxIntegral_le_of_decoupling`,
  `MeasureTheory.hypersurfaceExpSumBoxIntegral_supercritical_of_endpoint`.
* Curve exponential-sum corollary and null-subspace sharpness:
  `MeasureTheory.curve_c2_discrete_expSum`,
  `MeasureTheory.not_expSum_below_null_subspace_loss`.
-/

@[expose] public section

namespace MeasureTheory

section HypersurfaceExpSumBasic

open Complex Real
open scoped ENNReal ContDiff RealInnerProductSpace

/-- Discrete exponential sum
$\sum_{s \in S} a_s e^{i (\langle y, \eta_s \rangle + t \varphi(\eta_s))}$ associated with
frequency points $\eta : \iota \to \mathbb{R}^m$ on the graph of $\varphi$. -/
noncomputable def hypersurfaceExpSum {m : ℕ} {ι : Type*} (S : Finset ι)
    (η : ι → EuclideanSpace ℝ (Fin m)) (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (a : ι → ℂ) (y : EuclideanSpace ℝ (Fin m)) (t : ℝ) : ℂ :=
  ∑ s ∈ S, a s * Complex.exp (Complex.I * ((inner ℝ y (η s) : ℝ) + t * φ (η s)))

/-- Definitional unfolding of `hypersurfaceExpSum`. -/
@[grind =]
lemma hypersurfaceExpSum_def {m : ℕ} {ι : Type*} (S : Finset ι)
    (η : ι → EuclideanSpace ℝ (Fin m)) (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (a : ι → ℂ) (y : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    hypersurfaceExpSum S η φ a y t =
      ∑ s ∈ S, a s * Complex.exp (Complex.I * ((inner ℝ y (η s) : ℝ) + t * φ (η s))) := rfl

/-- The discrete exponential sum over the empty index set vanishes identically. -/
@[simp, grind =]
theorem hypersurfaceExpSum_empty {m : ℕ} {ι : Type*}
    (η : ι → EuclideanSpace ℝ (Fin m)) (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (a : ι → ℂ) (y : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    hypersurfaceExpSum (∅ : Finset ι) η φ a y t = 0 := by simp [hypersurfaceExpSum]

/-- Continuity of `hypersurfaceExpSum` along continuous space-time parameterizations. -/
@[fun_prop]
theorem continuous_hypersurfaceExpSum {m : ℕ} {ι : Type*} {X : Type*} [TopologicalSpace X]
    (S : Finset ι) (η : ι → EuclideanSpace ℝ (Fin m)) (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (a : ι → ℂ) {y : X → EuclideanSpace ℝ (Fin m)} {t : X → ℝ}
    (hy : Continuous y) (ht : Continuous t) :
    Continuous (fun q ↦ hypersurfaceExpSum S η φ a (y q) (t q)) := by
  simp_rw [hypersurfaceExpSum_def]; fun_prop

/-- Space-time $L^p$ box moment $\int_{[0, R]^{m + 1}} \lvert E(y, t) \rvert^p \, dy \, dt$ of
`hypersurfaceExpSum` over $[0, R]^{m + 1} \subset \mathbb{R}^{m + 1}$. -/
noncomputable def hypersurfaceExpSumBoxIntegral {m : ℕ} {ι : Type*} (S : Finset ι)
    (η : ι → EuclideanSpace ℝ (Fin m)) (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (a : ι → ℂ) (p R : ℝ) : ℝ :=
  ∫ z in {z : EuclideanSpace ℝ (Fin (m + 1)) | ∀ i : Fin (m + 1), z i ∈ Set.Icc (0 : ℝ) R},
    ‖hypersurfaceExpSum S η φ a (hypersurfaceHorizProj z) (z (Fin.last m))‖ ^ p

/-- Definitional unfolding of `hypersurfaceExpSumBoxIntegral`. -/
lemma hypersurfaceExpSumBoxIntegral_def {m : ℕ} {ι : Type*} (S : Finset ι)
    (η : ι → EuclideanSpace ℝ (Fin m)) (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (a : ι → ℂ) (p R : ℝ) :
    hypersurfaceExpSumBoxIntegral S η φ a p R =
      ∫ z in {z : EuclideanSpace ℝ (Fin (m + 1)) | ∀ i : Fin (m + 1), z i ∈ Set.Icc (0 : ℝ) R},
        ‖hypersurfaceExpSum S η φ a (hypersurfaceHorizProj z) (z (Fin.last m))‖ ^ p := rfl

/-- Nonnegativity of the box moment `hypersurfaceExpSumBoxIntegral`. -/
theorem hypersurfaceExpSumBoxIntegral_nonneg {m : ℕ} {ι : Type*} (S : Finset ι)
    (η : ι → EuclideanSpace ℝ (Fin m)) (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (a : ι → ℂ) (p R : ℝ) :
    0 ≤ hypersurfaceExpSumBoxIntegral S η φ a p R :=
  integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p

private lemma norm_exp_I_mul_real (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- Pointwise Cauchy–Schwarz upper bound $\lvert E(y, t) \rvert \le (\# S)^{1 / 2}
\bigl(\sum_{s \in S} \lvert a_s \rvert^2\bigr)^{1 / 2}$ for `hypersurfaceExpSum`. -/
theorem norm_hypersurfaceExpSum_le_sqrt_card_mul_l2 {m : ℕ} {ι : Type*} (S : Finset ι)
    (η : ι → EuclideanSpace ℝ (Fin m)) (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (a : ι → ℂ) (y : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    ‖hypersurfaceExpSum S η φ a y t‖ ≤
      Real.sqrt (S.card : ℝ) * Real.sqrt (∑ s ∈ S, ‖a s‖ ^ 2) := by
  have h1 : ‖hypersurfaceExpSum S η φ a y t‖ ≤ ∑ s ∈ S, (1 : ℝ) * ‖a s‖ := by
    rw [hypersurfaceExpSum_def]
    refine (norm_sum_le S _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
    have hexp : ‖Complex.exp (Complex.I * ((inner ℝ y (η s) : ℝ) + t * φ (η s)))‖ = 1 := by
      simpa using norm_exp_I_mul_real (inner ℝ y (η s) + t * φ (η s))
    rw [norm_mul, hexp, mul_one, one_mul]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun s ↦ ‖a s‖)
  simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsqrt := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ by positivity),
    Real.sqrt_mul (Nat.cast_nonneg _)] at hsqrt
  exact h1.trans hsqrt

/-- Space-time translation modulation identity for the norm of `hypersurfaceExpSum`. -/
theorem norm_hypersurfaceExpSum_add {m : ℕ} {ι : Type*} (S : Finset ι)
    (η : ι → EuclideanSpace ℝ (Fin m)) (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (a : ι → ℂ) (y₀ y : EuclideanSpace ℝ (Fin m)) (t₀ t : ℝ) :
    ‖hypersurfaceExpSum S η φ a (y₀ + y) (t₀ + t)‖ =
      ‖hypersurfaceExpSum S η φ
        (fun s ↦ a s * Complex.exp (Complex.I * ((inner ℝ y₀ (η s) : ℝ) + t₀ * φ (η s))))
        y t‖ := by
  congr 1; simp only [hypersurfaceExpSum_def, inner_add_left]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

/-- Every phase $\varphi$ satisfying `HasBoundedC3NormOnUnitCube m φ M` is $M$-Lipschitz on
$[-1, 1]^m$. -/
theorem HasBoundedC3NormOnUnitCube.lipschitz_unitFreqCube {m : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} {M : ℝ}
    (hφ : HasBoundedC3NormOnUnitCube m φ M) :
    ∀ x ∈ unitFreqCube m, ∀ y ∈ unitFreqCube m, |φ x - φ y| ≤ M * ‖x - y‖ := by
  have hdiff := (hφ.2.1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiableOn one_ne_zero
  intro x hx y hy
  simpa [Real.norm_eq_abs] using (convex_unitFreqCube m).norm_image_sub_le_of_norm_fderivWithin_le
    hdiff (fun z hz ↦ (hφ.2.2 z hz).2.1) hy hx

/-- Every curve $\eta_c$ satisfying `IsNonvanishingC2CurveOnUnitInterval η_c M c_eta` induces an
$M$-Lipschitz phase $x \mapsto \eta_c(x_0)$ on $[-1, 1]^1$. -/
theorem IsNonvanishingC2CurveOnUnitInterval.lipschitz_unitFreqCube
    {η_c : ℝ → ℝ} {M c_eta : ℝ}
    (hη : IsNonvanishingC2CurveOnUnitInterval η_c M c_eta) :
    ∀ x ∈ unitFreqCube 1, ∀ y ∈ unitFreqCube 1, |η_c (x 0) - η_c (y 0)| ≤ M * ‖x - y‖ := by
  have hdiff := (hη.2.2.1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableOn one_ne_zero
  intro x hx y hy
  have h1 : |η_c (x 0) - η_c (y 0)| ≤ M * |x 0 - y 0| := by
    simpa [Real.norm_eq_abs] using (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_derivWithin_le
      hdiff (fun t ht ↦ (hη.2.2.2 t ht).2.1) (mem_unitFreqCube_iff.mp hy 0)
      (mem_unitFreqCube_iff.mp hx 0)
  have hcoord : |x 0 - y 0| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
  exact h1.trans (mul_le_mul_of_nonneg_left hcoord hη.1)

end HypersurfaceExpSumBasic

section WavePacketDecouplingBridge

open Complex Real FourierTransform
open scoped ENNReal ContDiff SchwartzMap RealInnerProductSpace

private def euclidAxisBox {d : ℕ} (b : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {z : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, z i ∈ Set.Icc (b i) (b i + R)}

private lemma euclidAxisBox_zero {d : ℕ} (R : ℝ) :
    {z : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, z i ∈ Set.Icc (0 : ℝ) R} = euclidAxisBox 0 R := by
  ext z; simp [euclidAxisBox]

private lemma measurableSet_euclidAxisBox {d : ℕ} (b : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    MeasurableSet (euclidAxisBox b R) := by
  rw [show euclidAxisBox b R =
      ⋂ i : Fin d, (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) ⁻¹' Set.Icc (b i) (b i + R) by
    ext z; simp [euclidAxisBox]]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ i).measurable

private lemma isCompact_euclidAxisBox {d : ℕ} (b : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    IsCompact (euclidAxisBox b R) := by
  let e := (EuclideanSpace.equiv (Fin d) ℝ).symm
  rw [show euclidAxisBox b R = e '' Set.pi Set.univ (fun i : Fin d ↦ Set.Icc (b i) (b i + R)) by
    ext z; simp only [euclidAxisBox, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ,
      forall_true_left]
    exact ⟨fun hz ↦ ⟨e.symm z, hz, e.apply_symm_apply z⟩, fun ⟨y, hy, hyz⟩ ↦ hyz ▸ hy⟩]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image e.continuous

private lemma setLIntegral_biUnion_finset_le {α β : Type*} [MeasurableSpace α]
    (μ : Measure α) (F : Finset β) (A : β → Set α) (h : α → ℝ≥0∞) :
    (∫⁻ x in ⋃ k ∈ F, A k, h x ∂μ) ≤ ∑ k ∈ F, ∫⁻ x in A k, h x ∂μ := by
  classical
  induction F using Finset.induction with
  | empty => simp
  | insert b G hb ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hb]
    exact (lintegral_union_le h (A b) (⋃ k ∈ G, A k)).trans (add_le_add_right ih _)

private lemma continuous_norm_hypersurfaceExpSum_rpow {m : ℕ} {ι : Type*} (S : Finset ι)
    (η : ι → EuclideanSpace ℝ (Fin m)) (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (a : ι → ℂ) {p : ℝ} (hp : 0 ≤ p) :
    Continuous (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦
      ‖hypersurfaceExpSum S η φ a (hypersurfaceHorizProj z) (z (Fin.last m))‖ ^ p) :=
  (continuous_hypersurfaceExpSum S η φ a hypersurfaceHorizProj.continuous
    (PiLp.continuous_apply 2 _ (Fin.last m))).norm.rpow_const fun _ ↦ Or.inr hp

private lemma integrableOn_norm_hypersurfaceExpSum_rpow {m : ℕ} {ι : Type*} (S : Finset ι)
    (η : ι → EuclideanSpace ℝ (Fin m)) (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (a : ι → ℂ) {p : ℝ} (hp : 0 ≤ p) (R : ℝ) :
    IntegrableOn (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦
      ‖hypersurfaceExpSum S η φ a (hypersurfaceHorizProj z) (z (Fin.last m))‖ ^ p)
      (euclidAxisBox 0 R) volume :=
  (continuous_norm_hypersurfaceExpSum_rpow S η φ a hp).continuousOn.integrableOn_compact
    (isCompact_euclidAxisBox 0 R)

private noncomputable abbrev schwartzLpNorm {d : ℕ} (p : ℝ)
    (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : ℝ :=
  (eLpNorm (g : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume).toReal

private lemma hypersurfaceExpSumBoxIntegral_translate_cover {m : ℕ} {ι : Type*}
    (S : Finset ι) (η : ι → EuclideanSpace ℝ (Fin m)) (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (a : ι → ℂ) {p B R : ℝ} (hp : 0 ≤ p) (hB : 0 < B) (hBR : B ≤ R) :
    ∃ a_shift : (Fin (m + 1) → Fin ⌈R / B⌉₊) → ι → ℂ,
      (∀ k, ∑ s ∈ S, ‖a_shift k s‖ ^ 2 = ∑ s ∈ S, ‖a s‖ ^ 2) ∧
      (⌈R / B⌉₊ ^ (m + 1) : ℝ) * B ^ (m + 1) ≤ (2 : ℝ) ^ (m + 1) * R ^ (m + 1) ∧
      hypersurfaceExpSumBoxIntegral S η φ a p R ≤
        ∑ k : Fin (m + 1) → Fin ⌈R / B⌉₊, hypersurfaceExpSumBoxIntegral S η φ (a_shift k) p B := by
  let K : ℕ := ⌈R / B⌉₊
  have hRB_ge1 : 1 ≤ R / B := (one_le_div hB).mpr hBR
  have hK_pos : 0 < K := Nat.ceil_pos.mpr (by linarith)
  have hKB_ge : R ≤ (K : ℝ) * B := (div_le_iff₀ hB).mp (Nat.le_ceil (R / B))
  have hKB_le : (K : ℝ) * B ≤ 2 * R := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ R / B)
    exact (mul_le_mul_of_nonneg_right (by linarith : (K : ℝ) ≤ 2 * (R / B)) hB.le).trans_eq
      (by rw [mul_assoc, div_mul_cancel₀ _ hB.ne'])
  let z₀ : (Fin (m + 1) → Fin K) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun k ↦ WithLp.toLp 2 fun i ↦ (k i : ℝ) * B
  let a_shift : (Fin (m + 1) → Fin K) → ι → ℂ := fun k s ↦
    a s * Complex.exp (Complex.I *
      ((inner ℝ (hypersurfaceHorizProj (z₀ k)) (η s) : ℝ) + z₀ k (Fin.last m) * φ (η s)))
  refine ⟨a_shift, fun k ↦ Finset.sum_congr rfl fun s _ ↦ ?_, ?_, ?_⟩
  · have hexp := norm_exp_I_mul_real
      (inner ℝ (hypersurfaceHorizProj (z₀ k)) (η s) + z₀ k (Fin.last m) * φ (η s))
    push_cast at hexp; dsimp only [a_shift]; rw [norm_mul, hexp, mul_one]
  · rw [← mul_pow, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hKB_le (m + 1)
  · let g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun z ↦
      ‖hypersurfaceExpSum S η φ a (hypersurfaceHorizProj z) (z (Fin.last m))‖ ^ p
    have hcov : euclidAxisBox 0 R ⊆ ⋃ k ∈ (Finset.univ : Finset (Fin (m + 1) → Fin K)),
        euclidAxisBox (z₀ k) B := by
      intro z hz
      let k : Fin (m + 1) → Fin K := fun i ↦ ⟨min (K - 1) ⌊z i / B⌋₊, by omega⟩
      refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_univ k, fun i ↦ ?_⟩
      have hzi : 0 ≤ z i ∧ z i ≤ R := by simpa [euclidAxisBox] using hz i
      have hnn : 0 ≤ z i / B := div_nonneg hzi.1 hB.le
      have hup : z i / B ≤ (K : ℝ) := (div_le_iff₀ hB).mpr (hzi.2.trans hKB_ge)
      simp only [Set.mem_Icc, z₀, k]
      rcases lt_or_ge ⌊z i / B⌋₊ K with hlt | hge
      · rw [min_eq_right (by omega)]
        exact ⟨(le_div_iff₀ hB).mp (Nat.floor_le hnn),
          ((div_lt_iff₀ hB).mp (Nat.lt_floor_add_one (z i / B))).le.trans_eq (by ring)⟩
      · have hfl : ⌊z i / B⌋₊ = K := le_antisymm (Nat.floor_le_of_le hup) hge
        have htop : z i = (K : ℝ) * B :=
          (div_eq_iff hB.ne').mp (le_antisymm hup (hfl ▸ Nat.floor_le hnn))
        rw [min_eq_left (by omega), Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
        exact ⟨by linarith, by linarith⟩
    have hlhs : ENNReal.ofReal (hypersurfaceExpSumBoxIntegral S η φ a p R) =
        ∫⁻ z in euclidAxisBox 0 R, ENNReal.ofReal (g z) := by
      rw [hypersurfaceExpSumBoxIntegral_def, euclidAxisBox_zero]
      exact ofReal_integral_eq_lintegral_ofReal
        (integrableOn_norm_hypersurfaceExpSum_rpow S η φ a hp R)
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
    have hbox_k : ∀ k : Fin (m + 1) → Fin K,
        ∫⁻ z in euclidAxisBox (z₀ k) B, ENNReal.ofReal (g z) =
          ENNReal.ofReal (hypersurfaceExpSumBoxIntegral S η φ (a_shift k) p B) := fun k ↦ by
      let T_k := Homeomorph.addLeft (z₀ k)
      have hTk : ∀ z, T_k z = z₀ k + z := fun _ ↦ rfl
      have hmp : MeasurePreserving T_k volume volume := measurePreserving_add_left volume (z₀ k)
      have hpre : T_k ⁻¹' euclidAxisBox (z₀ k) B = euclidAxisBox 0 B := by
        ext z; simp only [Set.mem_preimage, hTk, euclidAxisBox, Set.mem_ofPred_eq, WithLp.ofLp_add,
          Pi.add_apply, WithLp.ofLp_zero, Pi.zero_apply, zero_add, Set.mem_Icc]
        exact forall_congr' fun _ ↦ ⟨fun h ↦ ⟨by linarith, by linarith⟩,
          fun h ↦ ⟨by linarith, by linarith⟩⟩
      have hg_shift : ∀ z, g (T_k z) =
          ‖hypersurfaceExpSum S η φ (a_shift k)
            (hypersurfaceHorizProj z) (z (Fin.last m))‖ ^ p := fun z ↦ by
        dsimp only [g]
        rw [hTk z, map_add, WithLp.ofLp_add, Pi.add_apply, norm_hypersurfaceExpSum_add]
      rw [← hmp.setLIntegral_comp_preimage_emb T_k.measurableEmbedding
          (fun z ↦ ENNReal.ofReal (g z)) (euclidAxisBox (z₀ k) B), hpre]
      simp_rw [hg_shift]
      rw [hypersurfaceExpSumBoxIntegral_def, euclidAxisBox_zero,
        ofReal_integral_eq_lintegral_ofReal
          (integrableOn_norm_hypersurfaceExpSum_rpow S η φ (a_shift k) hp B)
          (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
    have hle_enn : ENNReal.ofReal (hypersurfaceExpSumBoxIntegral S η φ a p R) ≤
        ENNReal.ofReal (∑ k : Fin (m + 1) → Fin K,
          hypersurfaceExpSumBoxIntegral S η φ (a_shift k) p B) := by
      rw [hlhs, ENNReal.ofReal_sum_of_nonneg
        (fun k _ ↦ hypersurfaceExpSumBoxIntegral_nonneg S η φ (a_shift k) p B)]
      exact (lintegral_mono_set hcov).trans
        ((setLIntegral_biUnion_finset_le _ _ _ _).trans_eq
          (Finset.sum_congr rfl fun k _ ↦ hbox_k k))
    exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun k _ ↦
      hypersurfaceExpSumBoxIntegral_nonneg S η φ (a_shift k) p B)).mp hle_enn

private noncomputable def orthantSign {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) : Bool :=
  decide (0 < x i)

private noncomputable def orthantShift {m : ℕ} (σ : Fin m → Bool) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ if σ i then -(1 / 2 : ℝ) else 1 / 2

private lemma norm_orthantShift_le {m : ℕ} (σ : Fin m → Bool) :
    ‖orthantShift σ‖ ≤ Real.sqrt (m : ℝ) / 2 := by
  have hsq : ‖orthantShift σ‖ ^ 2 = (m : ℝ) / 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin m, ‖orthantShift σ i‖ ^ 2 = 1 / 4 := fun i ↦ by
      simp only [orthantShift, Real.norm_eq_abs, sq_abs]; split_ifs <;> norm_num
    simp_rw [hterm]; simp [div_eq_mul_inv]
  have hrhs : (Real.sqrt (m : ℝ) / 2) ^ 2 = (m : ℝ) / 4 := by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg m)]; norm_num
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by linarith)

private lemma orthant_ball_subset_verticalNbhd {m : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} {M δ A : ℝ}
    (hM : 0 ≤ M) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hA4 : 4 ≤ A) (hAM : 1 + M * (1 + Real.sqrt (m : ℝ)) ≤ A)
    (hlip : ∀ x ∈ unitFreqCube m, ∀ y ∈ unitFreqCube m, |φ x - φ y| ≤ M * ‖x - y‖)
    {σ : Fin m → Bool} {η₀ c : EuclideanSpace ℝ (Fin m)}
    (hη_cube : η₀ ∈ unitFreqCube m) (hη_sign : orthantSign η₀ = σ)
    (hη_tile : η₀ ∈ hypersurfaceCube c (Real.sqrt δ)) :
    Metric.ball (euclidSnoc (d := m + 1) (η₀ + δ • orthantShift σ) (φ η₀)) (δ * (1 / 4 : ℝ)) ⊆
      hypersurfaceVerticalNbhd φ (A * δ)
        (unitFreqCube m ∩ hypersurfaceCube c (A * Real.sqrt δ)) := by
  intro ξ hξ
  have hdist : ‖ξ - euclidSnoc (d := m + 1) (η₀ + δ • orthantShift σ) (φ η₀)‖ < δ / 4 := by
    simpa [Metric.mem_ball, dist_eq_norm, div_eq_mul_inv] using hξ
  have hpyth := bourgainDemeterEuclidSnoc_sub_norm_sq (Nat.succ_pos m) ξ
    (η₀ + δ • orthantShift σ) (φ η₀)
  rw [show euclidInit ξ = hypersurfaceHorizProj ξ by ext i; rfl,
    show euclidLast ξ = ξ (Fin.last m) by rw [euclidLast_of_pos (Nat.succ_pos m)]; rfl] at hpyth
  set x := hypersurfaceHorizProj ξ
  have hx_lt : ‖x - (η₀ + δ • orthantShift σ)‖ < δ / 4 :=
    lt_of_le_of_lt (nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _)
      (by nlinarith [sq_nonneg |ξ (Fin.last m) - φ η₀|])) hdist
  have hlast_lt : |ξ (Fin.last m) - φ η₀| < δ / 4 :=
    lt_of_le_of_lt (nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _)
      (by nlinarith [sq_nonneg ‖x - (η₀ + δ • orthantShift σ)‖])) hdist
  have hcoord : ∀ i : Fin m, |x i - (η₀ i + δ * orthantShift σ i)| < δ / 4 := fun i ↦ by
    have h1 : |x i - (η₀ i + δ * orthantShift σ i)| ≤ ‖x - (η₀ + δ • orthantShift σ)‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - (η₀ + δ • orthantShift σ)) i
    exact lt_of_le_of_lt h1 hx_lt
  have hx_unit : x ∈ unitFreqCube m := by
    rw [mem_unitFreqCube_iff]; intro i
    have hcoord' := abs_lt.mp (hcoord i)
    have hηi := mem_unitFreqCube_iff.mp hη_cube i
    have hsign_i : decide (0 < η₀ i) = σ i := congrFun hη_sign i
    dsimp only [orthantShift] at hcoord'
    cases hσi : σ i <;> rw [hσi] at hsign_i hcoord'
    · have hle0 : η₀ i ≤ 0 := not_lt.mp (decide_eq_false_iff_not.mp hsign_i)
      simp only [Bool.false_eq_true, ↓reduceIte] at hcoord'
      exact ⟨by linarith [hηi.1], by linarith⟩
    · have hgt0 : 0 < η₀ i := of_decide_eq_true hsign_i
      simp only [↓reduceIte] at hcoord'
      exact ⟨by linarith, by linarith [hηi.2]⟩
  have hδ_le_sqrt : δ ≤ Real.sqrt δ := by
    have h1 : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ0.le
    have h2 : Real.sqrt δ ≤ 1 := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by linarith)
    nlinarith [Real.sqrt_pos.mpr hδ0]
  have hx_tile : x ∈ hypersurfaceCube c (A * Real.sqrt δ) := by
    rw [mem_hypersurfaceCube_iff]; intro i
    have h1 := hcoord i
    have h2 : |δ * orthantShift σ i| = δ / 2 := by
      rw [abs_mul, abs_of_pos hδ0]; dsimp only [orthantShift]; split_ifs <;> norm_num <;> ring
    have h3 : |η₀ i - c i| ≤ Real.sqrt δ / 2 := mem_hypersurfaceCube_iff.mp hη_tile i
    have htri : |x i - c i| ≤
        |x i - (η₀ i + δ * orthantShift σ i)| + |δ * orthantShift σ i| + |η₀ i - c i| := by
      rw [show x i - c i =
        (x i - (η₀ i + δ * orthantShift σ i)) + δ * orthantShift σ i + (η₀ i - c i) by ring]
      exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    have h4sqrt : 4 * Real.sqrt δ / 2 ≤ A * Real.sqrt δ / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hA4 (Real.sqrt_nonneg δ)) zero_le_two
    linarith
  refine ⟨⟨hx_unit, hx_tile⟩, ?_⟩
  have hxη_norm : ‖x - η₀‖ ≤ δ * (1 + Real.sqrt (m : ℝ)) := by
    calc ‖x - η₀‖ = ‖(x - (η₀ + δ • orthantShift σ)) + δ • orthantShift σ‖ := by abel_nf
      _ ≤ ‖x - (η₀ + δ • orthantShift σ)‖ + ‖δ • orthantShift σ‖ := norm_add_le _ _
      _ ≤ δ / 4 + δ * (Real.sqrt (m : ℝ) / 2) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ0]
          exact add_le_add hx_lt.le (mul_le_mul_of_nonneg_left (norm_orthantShift_le σ) hδ0.le)
      _ ≤ δ * (1 + Real.sqrt (m : ℝ)) := by nlinarith [Real.sqrt_nonneg (m : ℝ)]
  have hφ_diff : |φ x - φ η₀| ≤ M * (1 + Real.sqrt (m : ℝ)) * δ :=
    (hlip x hx_unit η₀ hη_cube).trans
      ((mul_le_mul_of_nonneg_left hxη_norm hM).trans_eq (by ring))
  have hvert : |ξ (Fin.last m) - φ x| ≤ |ξ (Fin.last m) - φ η₀| + |φ x - φ η₀| := by
    rw [show ξ (Fin.last m) - φ x = (ξ (Fin.last m) - φ η₀) - (φ x - φ η₀) by ring]
    exact abs_sub _ _
  linarith [mul_le_mul_of_nonneg_right hAM hδ0.le]

private lemma wavePacket_dom_boxIntegral {m : ℕ} {ι : Type*}
    {Φ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ}
    (hΦ : BourgainDemeterIsFreqEnvelope (m + 1) (1 / 4) Φ)
    {p L : ℝ} (hp0 : 0 < p) (hL : 1 ≤ L)
    (T : Finset ι) (η : ι → EuclideanSpace ℝ (Fin m)) (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (a : ι → ℂ) (σ : Fin m → Bool)
    {δ : ℝ} (hδ_eq : δ = (4 * L ^ 2)⁻¹) (hδ0 : 0 < δ) :
    let G : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) :=
      ∑ s ∈ T, a s • bourgainDemeterWavePacket hΦ.hasCompactSupport hΦ.contDiff hδ0
        (euclidSnoc (d := m + 1) (η s + δ • orthantShift σ) (φ (η s)))
    hypersurfaceExpSumBoxIntegral T η φ a p (L ^ 2) ≤
      (2 * Real.pi) ^ (m + 1) * schwartzLpNorm p G ^ p := by
  intro G
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hL_pos : 0 < L := by linarith
  have hpt : ∀ z ∈ euclidAxisBox (d := m + 1) 0 (L ^ 2),
      ‖hypersurfaceExpSum T η φ a (hypersurfaceHorizProj z) (z (Fin.last m))‖ ^ p ≤
        ‖G ((2 * Real.pi)⁻¹ • z)‖ ^ p := by
    intro z hz
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp0.le
    let z' : EuclideanSpace ℝ (Fin (m + 1)) := (2 * Real.pi)⁻¹ • z
    have hz'_cube : δ • z' ∈ unitFreqCube (m + 1) := by
      rw [mem_unitFreqCube_iff]; intro j
      have hzj : 0 ≤ z j ∧ z j ≤ L ^ 2 := by simpa [euclidAxisBox] using hz j
      simp only [z', smul_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Set.mem_Icc]
      have hprod_nn := mul_nonneg (mul_nonneg hδ0.le (inv_nonneg.mpr h2pi.le)) hzj.1
      have hprod_le : δ * (2 * Real.pi)⁻¹ * z j ≤ (8 * Real.pi)⁻¹ :=
        (mul_le_mul_of_nonneg_left hzj.2 (mul_nonneg hδ0.le (inv_nonneg.mpr h2pi.le))).trans_eq
          (by rw [hδ_eq]; field_simp [h2pi.ne', hL_pos.ne']; ring)
      exact ⟨by linarith, hprod_le.trans (inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi]))⟩
    have hsnoc_z' : z' = euclidSnoc (d := m + 1) (hypersurfaceHorizProj z') (z' (Fin.last m)) := by
      ext j; rw [euclidSnoc_apply]
      split_ifs with hj <;> [rfl; exact congrArg z' (Fin.ext (by dsimp; omega))]
    have hG_eq : G z' =
        hypersurfaceExpSum T η φ a (hypersurfaceHorizProj z) (z (Fin.last m)) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((δ * inner ℝ (orthantShift σ) (hypersurfaceHorizProj z') : ℝ) : ℂ)) *
          𝓕⁻ Φ (δ • z') := by
      dsimp only [G]; rw [sum_apply, hypersurfaceExpSum_def, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [smul_apply, smul_eq_mul, bourgainDemeterWavePacket_apply]
      have hiso := (bourgainDemeterEuclidSnocLIE (Nat.succ_pos m)).inner_map_map
        (WithLp.toLp 2 (η s + δ • orthantShift σ, φ (η s)))
        (WithLp.toLp 2 (hypersurfaceHorizProj z', z' (Fin.last m)))
      rw [bourgainDemeterEuclidSnocLIE_apply, bourgainDemeterEuclidSnocLIE_apply,
        WithLp.prod_inner_apply] at hiso
      change inner ℝ (euclidSnoc (d := m + 1) (η s + δ • orthantShift σ) (φ (η s)))
        (euclidSnoc (d := m + 1) (hypersurfaceHorizProj z') (z' (Fin.last m))) =
        inner ℝ (η s + δ • orthantShift σ) (hypersurfaceHorizProj z') +
          z' (Fin.last m) * φ (η s) at hiso
      rw [← hsnoc_z'] at hiso
      have hyz : (2 * Real.pi) • hypersurfaceHorizProj z' = hypersurfaceHorizProj z := by
        dsimp only [z']; rw [map_smul, smul_inv_smul₀ h2pi.ne']
      have htz : (2 * Real.pi) * z' (Fin.last m) = z (Fin.last m) :=
        mul_inv_cancel_left₀ h2pi.ne' (z (Fin.last m))
      have hphase : 2 * Real.pi *
          inner ℝ (euclidSnoc (d := m + 1) (η s + δ • orthantShift σ) (φ (η s))) z' =
          (inner ℝ (hypersurfaceHorizProj z) (η s) + z (Fin.last m) * φ (η s)) +
            2 * Real.pi * (δ * inner ℝ (orthantShift σ) (hypersurfaceHorizProj z')) := by
        rw [hiso, inner_add_left, real_inner_smul_left, ← hyz, real_inner_smul_left,
          real_inner_comm (hypersurfaceHorizProj z') (η s), ← htz]; ring
      have hphC := congrArg (fun r : ℝ ↦ (r : ℂ) * Complex.I) hphase
      push_cast at hphC
      rw [show 2 * (Real.pi : ℂ) * Complex.I *
          ((inner ℝ (euclidSnoc (d := m + 1) (η s + δ • orthantShift σ) (φ (η s))) z' : ℝ) : ℂ) =
        Complex.I * ((inner ℝ (hypersurfaceHorizProj z) (η s) : ℝ) + z (Fin.last m) * φ (η s)) +
          2 * Real.pi * Complex.I *
            ((δ * inner ℝ (orthantShift σ) (hypersurfaceHorizProj z') : ℝ) : ℂ) by
        push_cast; linear_combination hphC, Complex.exp_add]; ring
    change _ ≤ ‖G z'‖
    have hexp1 : ‖Complex.exp (2 * Real.pi * Complex.I *
        ((δ * inner ℝ (orthantShift σ) (hypersurfaceHorizProj z') : ℝ) : ℂ))‖ = 1 := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I *
          ((δ * inner ℝ (orthantShift σ) (hypersurfaceHorizProj z') : ℝ) : ℂ) =
        ((2 * Real.pi * (δ * inner ℝ (orthantShift σ) (hypersurfaceHorizProj z')) : ℝ) : ℂ) *
          Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [hG_eq, norm_mul, norm_mul, hexp1, mul_one]
    exact le_mul_of_one_le_right (norm_nonneg _) (hΦ.one_le_norm_fourierInv _ hz'_cube)
  have hint_G : Integrable (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖G y‖ ^ p) volume := by
    have h := (G.memLp (ENNReal.ofReal p) volume).integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hp0.le] at h
  have hnorm_G : schwartzLpNorm p G ^ p = ∫ y, ‖G y‖ ^ p := by
    rw [show schwartzLpNorm p G = ‖G.toLp (ENNReal.ofReal p) volume‖ from
      (Lp.norm_toLp (G : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
        (G.memLp (ENNReal.ofReal p) volume)).symm,
      SchwartzMap.norm_toLp' (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le,
      ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
      inv_mul_cancel₀ hp0.ne', Real.rpow_one]
  have hint_scaled := hint_G.comp_smul (inv_ne_zero h2pi.ne')
  have hsc := Measure.integral_comp_smul_of_nonneg (μ := volume)
    (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖G y‖ ^ p) ((2 * Real.pi)⁻¹) (hR := by positivity)
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, inv_pow, inv_inv] at hsc
  rw [hypersurfaceExpSumBoxIntegral_def, euclidAxisBox_zero]
  exact (setIntegral_mono_on
    (integrableOn_norm_hypersurfaceExpSum_rpow T η φ a hp0.le (L ^ 2))
    hint_scaled.integrableOn (measurableSet_euclidAxisBox 0 (L ^ 2)) hpt).trans
    ((setIntegral_le_integral hint_scaled
      (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)).trans_eq
      (by rw [hsc, hnorm_G]))

private lemma tile_card_le_of_separated {m : ℕ} (hm : 1 ≤ m) {ι : Type*}
    {L δ : ℝ} (hL : 1 ≤ L) (hδ_eq : δ = (4 * L ^ 2)⁻¹)
    (c : EuclideanSpace ℝ (Fin m)) {T_c : Finset ι} {η : ι → EuclideanSpace ℝ (Fin m)}
    (htile : ∀ s ∈ T_c, η s ∈ hypersurfaceCube c (Real.sqrt δ))
    (hsep : ∀ s₁ ∈ T_c, ∀ s₂ ∈ T_c, s₁ ≠ s₂ → L⁻¹ ≤ ‖η s₁ - η s₂‖) :
    T_c.card ≤ (2 * (m * (m + 1)) + 2) ^ m := by
  classical
  have hL_pos : 0 < L := by linarith
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsqrt_δ : Real.sqrt δ = (2 * L)⁻¹ := by
    rw [hδ_eq, show 4 * L ^ 2 = (2 * L) ^ 2 by ring, Real.sqrt_inv, Real.sqrt_sq (by positivity)]
  let ψ : ι → EuclideanSpace ℝ (Fin m) := fun s ↦ η s - c
  have hψ_inj : Set.InjOn ψ T_c := fun s₁ hs₁ s₂ hs₂ heq ↦ by
    by_contra hne; have h0 := hsep s₁ hs₁ s₂ hs₂ hne
    rw [sub_left_inj.mp heq, sub_self, norm_zero] at h0; linarith [inv_pos.mpr hL_pos]
  have hball : ∀ w ∈ T_c.image ψ, ‖w‖ ≤ (m : ℝ) / (2 * L) := by
    intro w hw; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hw
    have hsq : ‖ψ s‖ ^ 2 ≤ ((m : ℝ) / (2 * L)) ^ 2 := by
      dsimp only [ψ]; rw [EuclideanSpace.norm_sq_eq]
      have hcoord : ∀ i : Fin m, ‖(η s - c) i‖ ^ 2 ≤ ((2 * L)⁻¹) ^ 2 := fun i ↦ by
        have hi := hsqrt_δ ▸ mem_hypersurfaceCube_iff.mp (htile s hs) i
        rw [PiLp.sub_apply, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (hi.trans (div_le_self (by positivity) one_le_two)) 2
      calc ∑ i : Fin m, ‖(η s - c) i‖ ^ 2
          ≤ ∑ _i : Fin m, ((2 * L)⁻¹) ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
        _ = (m : ℝ) * ((2 * L)⁻¹) ^ 2 := by simp
        _ ≤ (m : ℝ) ^ 2 * ((2 * L)⁻¹) ^ 2 := by gcongr; nlinarith
        _ = ((m : ℝ) / (2 * L)) ^ 2 := by ring
    exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa [sq] using hsq)
  have hsep_img : ∀ w₁ ∈ T_c.image ψ, ∀ w₂ ∈ T_c.image ψ, w₁ ≠ w₂ → L⁻¹ ≤ ‖w₁ - w₂‖ := by
    intro w₁ hw₁ w₂ hw₂ hne
    obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp hw₁
    obtain ⟨s₂, hs₂, rfl⟩ := Finset.mem_image.mp hw₂
    simpa [ψ, sub_sub_sub_cancel_right] using hsep s₁ hs₁ s₂ hs₂ (fun h ↦ hne (congrArg ψ h))
  have hcard := card_le_of_separated (by positivity : 0 ≤ (m : ℝ) / (2 * L))
    (inv_pos.mpr hL_pos) hball hsep_img
  rwa [Finset.card_image_of_injOn hψ_inj,
    show 2 * ((m : ℝ) / (2 * L)) * ((m : ℝ) + 1) / L⁻¹ = ((m * (m + 1) : ℕ) : ℝ) by
      push_cast; field_simp [hL_pos.ne'], Nat.ceil_natCast] at hcard

private lemma rpow_sum_le_card_rpow_mul_sum_rpow {α : Type*} (F : Finset α)
    {u : α → ℝ} (hu : ∀ i ∈ F, 0 ≤ u i) {p : ℝ} (hp : 1 ≤ p) :
    (∑ i ∈ F, u i) ^ p ≤ (F.card : ℝ) ^ (p - 1) * ∑ i ∈ F, u i ^ p := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.sum_empty, Finset.sum_empty, mul_zero, Real.zero_rpow (by linarith)]
  · have hc_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
    have hconv := (convexOn_rpow hp).map_sum_le (t := F) (w := fun _ ↦ (F.card : ℝ)⁻¹) (p := u)
      (fun _ _ ↦ inv_nonneg.mpr hc_pos.le) (by simp [hc_pos.ne'])
      (fun i hi ↦ Set.mem_Ici.mpr (hu i hi))
    simp only [smul_eq_mul, ← Finset.mul_sum] at hconv
    rw [Real.mul_rpow (inv_nonneg.mpr hc_pos.le) (Finset.sum_nonneg hu),
      Real.inv_rpow hc_pos.le] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv (Real.rpow_nonneg hc_pos.le p)
    have hsub1 : (F.card : ℝ) ^ p * (F.card : ℝ)⁻¹ = (F.card : ℝ) ^ (p - 1) := by
      rw [← div_eq_mul_inv, ← Real.rpow_sub_one hc_pos.ne']
    rwa [← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hc_pos p).ne', one_mul,
      ← mul_assoc, hsub1] at hmul

private lemma orthant_boxIntegral_le_of_decoupling {m : ℕ} (hm : 1 ≤ m) {ι : Type*}
    {Φ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ}
    (hΦ : BourgainDemeterIsFreqEnvelope (m + 1) (1 / 4) Φ)
    {p β M C_dec L : ℝ} (hp2 : 2 ≤ p) (hM : 0 ≤ M) (hC_dec : 0 < C_dec) (hL : 1 ≤ L)
    (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (hlip : ∀ x ∈ unitFreqCube m, ∀ y ∈ unitFreqCube m, |φ x - φ y| ≤ M * ‖x - y‖)
    (hdec : ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∀ 𝓣, IsHypersurfaceCubeTiling m (Real.sqrt δ) 𝓣 → ∀ f,
        IsHypersurfaceDecouplingSupported φ δ
          (max 4 (1 + M * (1 + Real.sqrt (m : ℝ)))) 𝓣 f →
        HypersurfaceDecouplingBound 𝓣 f p 2 (C_dec * δ ^ (-β)))
    (T : Finset ι) (η : ι → EuclideanSpace ℝ (Fin m)) (a : ι → ℂ) (σ : Fin m → Bool)
    (hη_unit : ∀ s ∈ T, η s ∈ unitFreqCube m)
    (hη_sign : ∀ s ∈ T, orthantSign (η s) = σ)
    (hsep : ∀ s₁ ∈ T, ∀ s₂ ∈ T, s₁ ≠ s₂ → L⁻¹ ≤ ‖η s₁ - η s₂‖) :
    let P_norm : ℝ := schwartzLpNorm p
      (bourgainDemeterWavePacket hΦ.hasCompactSupport hΦ.contDiff zero_lt_one 0)
    let M_pack : ℕ := (2 * (m * (m + 1)) + 2) ^ m
    hypersurfaceExpSumBoxIntegral T η φ a p (L ^ 2) ≤
      (8 * Real.pi) ^ (m + 1) * (P_norm + 1) ^ p * (M_pack : ℝ) ^ (p / 2) *
        (4 : ℝ) ^ (β * p) * C_dec ^ p * L ^ (2 * β * p) * (L ^ 2) ^ (m + 1) *
        (∑ s ∈ T, ‖a s‖ ^ 2) ^ (p / 2) := by
  classical
  intro P_norm M_pack
  have hp0 : 0 < p := by linarith
  have hL_pos : 0 < L := by linarith
  have hp1_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr (by linarith)
  let δ : ℝ := (4 * L ^ 2)⁻¹
  have hδ0 : 0 < δ := by positivity
  have hδ4 : δ ≤ 1 / 4 := one_div (4 : ℝ) ▸ inv_anti₀ (by norm_num) (by nlinarith)
  have hδ1 : δ < 1 := by linarith
  let 𝓣 := hypersurfaceGridTiling m (Real.sqrt δ)
  have h𝓣 : IsHypersurfaceCubeTiling m (Real.sqrt δ) 𝓣 :=
    isHypersurfaceCubeTiling_hypersurfaceGridTiling m (Real.sqrt_pos.mpr hδ0)
      (Real.sqrt_one ▸ Real.sqrt_le_sqrt hδ1.le)
  let τ : ι → EuclideanSpace ℝ (Fin m) := fun s ↦
    if h : η s ∈ unitFreqCube m then Classical.choose (Set.mem_iUnion₂.mp (h𝓣.2.1 h)) else 0
  have hτ_mem : ∀ s ∈ T, τ s ∈ 𝓣 ∧ η s ∈ hypersurfaceCube (τ s) (Real.sqrt δ) := fun s hs ↦ by
    have h := hη_unit s hs; simp only [τ, h, ↓reduceDIte]
    obtain ⟨h1, h2⟩ := Classical.choose_spec (Set.mem_iUnion₂.mp (h𝓣.2.1 h)); exact ⟨h1, h2⟩
  let W : ι → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) := fun s ↦
    bourgainDemeterWavePacket hΦ.hasCompactSupport hΦ.contDiff hδ0
      (euclidSnoc (d := m + 1) (η s + δ • orthantShift σ) (φ (η s)))
  let f : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) :=
    fun c ↦ ∑ s ∈ T.filter (fun s ↦ τ s = c), a s • W s
  have hf_supp : IsHypersurfaceDecouplingSupported φ δ
      (max 4 (1 + M * (1 + Real.sqrt (m : ℝ)))) 𝓣 f := fun c _ ↦ by
    let T_c := T.filter (fun s ↦ τ s = c)
    have hF_sum : (𝓕 (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) =
        fun ξ ↦ ∑ s ∈ T_c, a s * ((𝓕 (W s) : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) ξ) := by
      ext ξ; rw [← SchwartzMap.fourier_coe]
      change ((SchwartzMap.fourierTransformCLM ℂ) (f c)) ξ = _
      dsimp only [f, T_c]; rw [map_sum, sum_apply]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [map_smul, smul_apply, smul_eq_mul]; rfl
    have hts_union : tsupport (𝓕 (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) ⊆
        ⋃ s ∈ T_c, tsupport ((𝓕 (W s) : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
          EuclideanSpace ℝ (Fin (m + 1)) → ℂ) := by
      rw [hF_sum]
      refine closure_minimal (fun ξ hξ ↦ ?_)
        (isClosed_biUnion_finset fun _ _ ↦ isClosed_tsupport _)
      by_contra hnot; simp only [Set.mem_iUnion, not_exists] at hnot
      exact hξ (Finset.sum_eq_zero fun s hs ↦ by
        simp [(notMem_tsupport_iff_eventuallyEq.mp (hnot s hs)).eq_of_nhds])
    refine hts_union.trans (Set.iUnion₂_subset fun s hs ↦ ?_)
    obtain ⟨hsT, hsc⟩ := Finset.mem_filter.mp hs
    exact (bourgainDemeterWavePacket_tsupport_fourier_subset hΦ.hasCompactSupport
      hΦ.contDiff hΦ.tsupport_subset_ball hδ0 _).trans
      (orthant_ball_subset_verticalNbhd hM hδ0 hδ4 (le_max_left _ _) (le_max_right _ _)
        hlip (hη_unit s hsT) (hη_sign s hsT) (hsc ▸ (hτ_mem s hsT).2))
  let G : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) := ∑ s ∈ T, a s • W s
  have hbound : schwartzLpNorm p G ≤
      (C_dec * δ ^ (-β)) * (∑ c ∈ 𝓣, schwartzLpNorm p (f c) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
    have hb := (hdec δ hδ0 hδ1 𝓣 h𝓣 f hf_supp).toReal_le zero_lt_two (by positivity)
    have hsum_f : (∑ c ∈ 𝓣, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) =
        (G : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) := by
      ext z; simp only [Finset.sum_apply, f, G, sum_apply]
      exact Finset.sum_fiberwise_of_maps_to (g := τ) (fun s hs ↦ (hτ_mem s hs).1) _
    rwa [hsum_f] at hb
  have hP_nn : 0 ≤ P_norm := ENNReal.toReal_nonneg
  let B_pkt : ℝ := δ ^ (-((m + 1 : ℕ) : ℝ) / p) * P_norm
  have hB_nn : 0 ≤ B_pkt := mul_nonneg (Real.rpow_nonneg hδ0.le _) hP_nn
  have hfc_sq : ∀ c ∈ 𝓣, schwartzLpNorm p (f c) ^ (2 : ℝ) ≤
      B_pkt ^ 2 * (M_pack : ℝ) * ∑ s ∈ T.filter (fun s ↦ τ s = c), ‖a s‖ ^ 2 := by
    intro c _
    let T_c := T.filter (fun s ↦ τ s = c)
    have htri : schwartzLpNorm p (f c) ≤ B_pkt * ∑ s ∈ T_c, ‖a s‖ := by
      have hcoe_sum : (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) =
          ∑ s ∈ T_c, ((a s • W s : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
            EuclideanSpace ℝ (Fin (m + 1)) → ℂ) := by
        ext z; simp [f, T_c, sum_apply]
      have hel_le : eLpNorm (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
          (ENNReal.ofReal p) volume ≤
          ∑ s ∈ T_c, eLpNorm ((a s • W s : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
            EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal p) volume := by
        rw [hcoe_sum]; exact eLpNorm_sum_le hp1_enn
      have hfin_sum := ENNReal.sum_ne_top.mpr fun (s : ι) (_ : s ∈ T_c) ↦
        ((a s • W s).memLp (ENNReal.ofReal p) volume).eLpNorm_ne_top
      refine ((ENNReal.toReal_mono hfin_sum hel_le).trans_eq
        (ENNReal.toReal_sum fun s _ ↦ ((a s • W s).memLp _ _).eLpNorm_ne_top)).trans ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s _ ↦ ?_
      have hconv_W : (eLpNorm (W s : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
          (ENNReal.ofReal p) volume).toReal = ‖(W s).toLp (ENNReal.ofReal p) volume‖ :=
        (Lp.norm_toLp (W s : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
          ((W s).memLp (ENNReal.ofReal p) volume)).symm
      let W₀ := bourgainDemeterWavePacket hΦ.hasCompactSupport hΦ.contDiff zero_lt_one 0
      have hconv_W0 : ‖W₀.toLp (ENNReal.ofReal p) volume‖ = P_norm :=
        Lp.norm_toLp (W₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
          (W₀.memLp (ENNReal.ofReal p) volume)
      change (eLpNorm (a s • (W s : EuclideanSpace ℝ (Fin (m + 1)) → ℂ))
        (ENNReal.ofReal p) volume).toReal ≤ _
      rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, hconv_W,
        bourgainDemeterWavePacket_norm_toLp hΦ.hasCompactSupport hΦ.contDiff hδ0 _ hp0, hconv_W0]
      dsimp only [B_pkt]; ring_nf; exact le_rfl
    have hcs_Tc : (∑ s ∈ T_c, ‖a s‖) ^ 2 ≤ (M_pack : ℝ) * ∑ s ∈ T_c, ‖a s‖ ^ 2 := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq T_c (fun _ ↦ (1 : ℝ)) (fun s ↦ ‖a s‖)
      simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at h1
      have hcard : (T_c.card : ℝ) ≤ (M_pack : ℝ) := by
        exact_mod_cast tile_card_le_of_separated hm hL rfl c
          (fun s hs ↦ by
            obtain ⟨hs1, hs2⟩ := Finset.mem_filter.mp hs; rw [← hs2]; exact (hτ_mem s hs1).2)
          (fun s₁ hs₁ s₂ hs₂ hne ↦
            hsep s₁ (Finset.mem_filter.mp hs₁).1 s₂ (Finset.mem_filter.mp hs₂).1 hne)
      exact h1.trans (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    rw [Real.rpow_two]
    exact (pow_le_pow_left₀ ENNReal.toReal_nonneg htri 2).trans
      ((mul_pow _ _ 2).trans_le ((mul_le_mul_of_nonneg_left hcs_Tc (sq_nonneg _)).trans_eq
        (by ring)))
  have hl2_sum : ∑ c ∈ 𝓣, schwartzLpNorm p (f c) ^ (2 : ℝ) ≤
      B_pkt ^ 2 * (M_pack : ℝ) * ∑ s ∈ T, ‖a s‖ ^ 2 :=
    (Finset.sum_le_sum hfc_sq).trans_eq (by
      rw [← Finset.mul_sum,
        Finset.sum_fiberwise_of_maps_to (g := τ) (fun s hs ↦ (hτ_mem s hs).1)])
  have hG_p : schwartzLpNorm p G ^ p ≤
      (C_dec * δ ^ (-β)) ^ p *
        ((B_pkt ^ 2) ^ (p / 2) * (M_pack : ℝ) ^ (p / 2) * (∑ s ∈ T, ‖a s‖ ^ 2) ^ (p / 2)) := by
    have hstep := hbound.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)
        hl2_sum (by positivity)) (by positivity))
    refine (Real.rpow_le_rpow ENNReal.toReal_nonneg hstep hp0.le).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), show (1 : ℝ) / 2 * p = p / 2 by ring,
      Real.mul_rpow (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.mul_rpow (sq_nonneg _) (Nat.cast_nonneg _)]
  have hBp_le : (B_pkt ^ 2) ^ (p / 2) ≤
      (4 : ℝ) ^ (m + 1) * (L ^ 2) ^ (m + 1) * (P_norm + 1) ^ p := by
    rw [← Real.rpow_natCast B_pkt 2, ← Real.rpow_mul hB_nn,
      show ((2 : ℕ) : ℝ) * (p / 2) = p by push_cast; ring]
    dsimp only [B_pkt]
    rw [Real.mul_rpow (by positivity) hP_nn, ← Real.rpow_mul hδ0.le, div_mul_cancel₀ _ hp0.ne',
      Real.rpow_neg hδ0.le, Real.rpow_natCast]
    dsimp only [δ]; rw [inv_pow, inv_inv, mul_pow]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hP_nn (by linarith) hp0.le) (by positivity)
  have hδ_beta : (C_dec * δ ^ (-β)) ^ p = C_dec ^ p * (4 : ℝ) ^ (β * p) * L ^ (2 * β * p) := by
    rw [Real.mul_rpow hC_dec.le (by positivity), ← Real.rpow_mul hδ0.le,
      show -β * p = -(β * p) by ring, Real.rpow_neg hδ0.le]
    dsimp only [δ]
    rw [Real.inv_rpow (by positivity), inv_inv, Real.mul_rpow (by norm_num) (sq_nonneg L),
      ← Real.rpow_natCast L 2, ← Real.rpow_mul hL_pos.le]; ring_nf
  refine (wavePacket_dom_boxIntegral hΦ hp0 hL T η φ a σ rfl hδ0).trans
    ((mul_le_mul_of_nonneg_left hG_p (by positivity)).trans ?_)
  rw [hδ_beta]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hBp_le (by positivity)) (by positivity)) (by positivity))
    (by positivity)).trans_eq ?_
  rw [show (8 * Real.pi) ^ (m + 1) = (2 * Real.pi) ^ (m + 1) * (4 : ℝ) ^ (m + 1) by
    rw [← mul_pow]; ring_nf]; ring

/-- **Wave-packet decoupling bridge for discrete curved-hypersurface exponential sums**:
if $\varphi : \mathbb{R}^m \to \mathbb{R}$ is $M$-Lipschitz on $[-1, 1]^m$ and satisfies
scale-$\delta$ $\ell^2(L^p)$ decoupling with aperture
$\max(4, 1 + M(1 + \sqrt{m}))$ and constant $C_{\mathrm{dec}} \delta^{-\beta}$ across all
$\delta \in (0, 1)$, then for all $L \ge 1$, $R \ge L^2$, and $L^{-1}$-separated frequencies
$\{\eta_s\}_{s \in S} \subset [-1, 1]^m$, the space-time $L^p([0, R]^{m + 1})$ moment of
`hypersurfaceExpSum` is bounded by $C_{\mathrm{br}} C_{\mathrm{dec}}^p L^{2 \beta p} R^{m + 1}
\bigl(\sum_{s \in S} \lvert a_s \rvert^2\bigr)^{p / 2}$ with $C_{\mathrm{br}} > 0$ depending only
on $(m, p, \beta)$. -/
theorem hypersurfaceExpSumBoxIntegral_le_of_decoupling {m : ℕ} (hm : 1 ≤ m)
    {p β : ℝ} (hp2 : 2 ≤ p) (hβ : 0 ≤ β) :
    ∃ C_br : ℝ, 0 < C_br ∧
      ∀ {M C_dec : ℝ}, 0 ≤ M → 0 < C_dec →
      ∀ (φ : EuclideanSpace ℝ (Fin m) → ℝ),
        (∀ x ∈ unitFreqCube m, ∀ y ∈ unitFreqCube m, |φ x - φ y| ≤ M * ‖x - y‖) →
        (∀ δ : ℝ, 0 < δ → δ < 1 →
          ∀ 𝓣, IsHypersurfaceCubeTiling m (Real.sqrt δ) 𝓣 → ∀ f,
            IsHypersurfaceDecouplingSupported φ δ
              (max 4 (1 + M * (1 + Real.sqrt (m : ℝ)))) 𝓣 f →
            HypersurfaceDecouplingBound 𝓣 f p 2 (C_dec * δ ^ (-β))) →
        ∀ {L R : ℝ}, 1 ≤ L → L ^ 2 ≤ R →
        ∀ {ι : Type*} (S : Finset ι) (η : ι → EuclideanSpace ℝ (Fin m)) (a : ι → ℂ),
          (∀ s ∈ S, η s ∈ unitFreqCube m) →
          (∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → L⁻¹ ≤ ‖η s₁ - η s₂‖) →
          hypersurfaceExpSumBoxIntegral S η φ a p R ≤
            C_br * C_dec ^ p * L ^ (2 * β * p) * R ^ (m + 1) *
              (∑ s ∈ S, ‖a s‖ ^ 2) ^ (p / 2) := by
  classical
  have hp0 : 0 < p := by linarith
  obtain ⟨Φ, hΦ⟩ := bourgainDemeterExistsFreqEnvelope (m + 1) (by positivity : (0 : ℝ) < 1 / 4)
  let P_norm : ℝ := schwartzLpNorm p
    (bourgainDemeterWavePacket hΦ.hasCompactSupport hΦ.contDiff zero_lt_one 0)
  let M_pack : ℕ := (2 * (m * (m + 1)) + 2) ^ m
  have hM_pack_pos : 0 < (M_pack : ℝ) := by dsimp only [M_pack]; positivity
  have h4β_pos : (0 : ℝ) < (4 : ℝ) ^ (β * p) :=
    zero_lt_one.trans_le (Real.one_le_rpow (by norm_num) (mul_nonneg hβ hp0.le))
  have hP_nn : 0 ≤ P_norm := ENNReal.toReal_nonneg
  let C_orth : ℝ :=
    (8 * Real.pi) ^ (m + 1) * (P_norm + 1) ^ p * (M_pack : ℝ) ^ (p / 2) * (4 : ℝ) ^ (β * p)
  have hC_orth_pos : 0 < C_orth := by dsimp only [C_orth]; positivity
  let C_unit : ℝ := ((2 ^ m : ℕ) : ℝ) ^ p * C_orth
  let C_br : ℝ := (2 : ℝ) ^ (m + 1) * C_unit
  refine ⟨C_br, by dsimp only [C_br, C_unit]; positivity,
    fun {M C_dec} hM hC_dec φ hlip hdec {L R} hL hLR {ι} S η a hη_unit hsep ↦ ?_⟩
  have hL2_pos : 0 < L ^ 2 := by positivity
  have hunit_box : ∀ a' : ι → ℂ, hypersurfaceExpSumBoxIntegral S η φ a' p (L ^ 2) ≤
      C_unit * C_dec ^ p * L ^ (2 * β * p) * (L ^ 2) ^ (m + 1) *
        (∑ s ∈ S, ‖a' s‖ ^ 2) ^ (p / 2) := fun a' ↦ by
    let S_σ : (Fin m → Bool) → Finset ι := fun σ ↦ S.filter fun s ↦ orthantSign (η s) = σ
    have hcard_bool : (Finset.univ : Finset (Fin m → Bool)).card = 2 ^ m := by
      simp [Fintype.card_pi, Fintype.card_bool]
    have hpt_sum : ∀ z : EuclideanSpace ℝ (Fin (m + 1)),
        ‖hypersurfaceExpSum S η φ a' (hypersurfaceHorizProj z) (z (Fin.last m))‖ ^ p ≤
          ((2 ^ m : ℕ) : ℝ) ^ (p - 1) * ∑ σ : Fin m → Bool,
            ‖hypersurfaceExpSum (S_σ σ) η φ a'
              (hypersurfaceHorizProj z) (z (Fin.last m))‖ ^ p := fun z ↦ by
      have heq_sum : hypersurfaceExpSum S η φ a' (hypersurfaceHorizProj z) (z (Fin.last m)) =
          ∑ σ : Fin m → Bool,
            hypersurfaceExpSum (S_σ σ) η φ a' (hypersurfaceHorizProj z) (z (Fin.last m)) := by
        simp only [hypersurfaceExpSum_def, S_σ]
        exact (Finset.sum_fiberwise_of_maps_to (g := fun s ↦ orthantSign (η s))
          (fun _ _ ↦ Finset.mem_univ _) _).symm
      have hrpow := rpow_sum_le_card_rpow_mul_sum_rpow (Finset.univ : Finset (Fin m → Bool))
        (u := fun σ ↦ ‖hypersurfaceExpSum (S_σ σ) η φ a'
          (hypersurfaceHorizProj z) (z (Fin.last m))‖)
        (fun _ _ ↦ norm_nonneg _) (by linarith : 1 ≤ p)
      rw [hcard_bool] at hrpow
      exact (Real.rpow_le_rpow (norm_nonneg _) (heq_sum ▸ norm_sum_le _ _) hp0.le).trans hrpow
    have hint_σ := fun σ ↦ integrableOn_norm_hypersurfaceExpSum_rpow (S_σ σ) η φ a' hp0.le (L ^ 2)
    have hint_sum : hypersurfaceExpSumBoxIntegral S η φ a' p (L ^ 2) ≤
        ((2 ^ m : ℕ) : ℝ) ^ (p - 1) *
          ∑ σ : Fin m → Bool, hypersurfaceExpSumBoxIntegral (S_σ σ) η φ a' p (L ^ 2) := by
      simp only [hypersurfaceExpSumBoxIntegral_def, euclidAxisBox_zero]
      exact (setIntegral_mono_on (integrableOn_norm_hypersurfaceExpSum_rpow S η φ a' hp0.le (L ^ 2))
        ((integrable_finsetSum Finset.univ fun σ _ ↦ hint_σ σ).const_mul _)
        (measurableSet_euclidAxisBox 0 (L ^ 2)) (fun z _ ↦ hpt_sum z)).trans_eq
        (by rw [integral_const_mul, integral_finsetSum Finset.univ fun σ _ ↦ hint_σ σ])
    have horth_each : ∀ σ : Fin m → Bool, hypersurfaceExpSumBoxIntegral (S_σ σ) η φ a' p (L ^ 2) ≤
        C_orth * C_dec ^ p * L ^ (2 * β * p) * (L ^ 2) ^ (m + 1) *
          (∑ s ∈ S, ‖a' s‖ ^ 2) ^ (p / 2) := fun σ ↦
      (orthant_boxIntegral_le_of_decoupling hm hΦ hp2 hM hC_dec hL φ hlip hdec (S_σ σ) η a' σ
        (fun s hs ↦ hη_unit s (Finset.mem_filter.mp hs).1)
        (fun _ hs ↦ (Finset.mem_filter.mp hs).2)
        (fun s₁ hs₁ s₂ hs₂ hne ↦
          hsep s₁ (Finset.mem_filter.mp hs₁).1 s₂ (Finset.mem_filter.mp hs₂).1 hne)).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S)
              fun _ _ _ ↦ sq_nonneg _) (by positivity)) (by positivity))
    refine (hint_sum.trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun σ _ ↦ horth_each σ) (by positivity))).trans_eq ?_
    rw [Finset.sum_const, hcard_bool, nsmul_eq_mul]
    have hpow2 : ((2 ^ m : ℕ) : ℝ) ^ (p - 1) * ((2 ^ m : ℕ) : ℝ) = ((2 ^ m : ℕ) : ℝ) ^ p := by
      rw [← Real.rpow_add_one (by positivity), sub_add_cancel]
    dsimp only [C_unit]
    linear_combination (C_orth * C_dec ^ p * L ^ (2 * β * p) * (L ^ 2) ^ (m + 1) *
      (∑ s ∈ S, ‖a' s‖ ^ 2) ^ (p / 2)) * hpow2
  obtain ⟨a_shift, ha_l2, hcov_card, hcov_le⟩ :=
    hypersurfaceExpSumBoxIntegral_translate_cover S η φ a hp0.le hL2_pos hLR
  have hcard_K : (Finset.univ : Finset (Fin (m + 1) → Fin ⌈R / L ^ 2⌉₊)).card =
      ⌈R / L ^ 2⌉₊ ^ (m + 1) := by simp [Fintype.card_pi, Fintype.card_fin]
  refine (hcov_le.trans (Finset.sum_le_sum fun k _ ↦ by
    simpa [ha_l2 k] using hunit_box (a_shift k))).trans ?_
  rw [Finset.sum_const, hcard_K, nsmul_eq_mul, Nat.cast_pow,
    show (⌈R / L ^ 2⌉₊ : ℝ) ^ (m + 1) *
        (C_unit * C_dec ^ p * L ^ (2 * β * p) * (L ^ 2) ^ (m + 1) *
          (∑ s ∈ S, ‖a s‖ ^ 2) ^ (p / 2)) =
      ((⌈R / L ^ 2⌉₊ ^ (m + 1) : ℝ) * (L ^ 2) ^ (m + 1)) *
        (C_unit * C_dec ^ p * L ^ (2 * β * p) * (∑ s ∈ S, ‖a s‖ ^ 2) ^ (p / 2)) by ring]
  exact (mul_le_mul_of_nonneg_right hcov_card (by dsimp only [C_unit]; positivity)).trans_eq
    (by dsimp only [C_br]; ring)

end WavePacketDecouplingBridge

section SupercriticalUpgrade

open Complex Real
open scoped ENNReal RealInnerProductSpace

/-- **Supercritical $L^\infty$ Cauchy–Schwarz upgrade for discrete exponential sums**:
an $L^{p_0}([0, R]^{m + 1})$ bound with loss $L^{\alpha_0}$ upgrades for any $p \ge p_0 \ge 2$ to
an $L^p([0, R]^{m + 1})$ bound with loss $L^{\alpha_0 + \frac{m}{2}(p - p_0)}$ across all
$L^{-1}$-separated configurations in $[-1, 1]^m$. -/
theorem hypersurfaceExpSumBoxIntegral_supercritical_of_endpoint {m : ℕ} (hm : 1 ≤ m)
    {p₀ p : ℝ} (hp₀ : 2 ≤ p₀) (hpp : p₀ ≤ p) :
    ∃ C_sup : ℝ, 0 < C_sup ∧
      ∀ {C₀ α₀ L R : ℝ}, 0 ≤ C₀ → 1 ≤ L → 0 ≤ R →
      ∀ {ι : Type*} (S : Finset ι) (η : ι → EuclideanSpace ℝ (Fin m))
        (φ : EuclideanSpace ℝ (Fin m) → ℝ) (a : ι → ℂ),
        (∀ s ∈ S, η s ∈ unitFreqCube m) →
        (∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → L⁻¹ ≤ ‖η s₁ - η s₂‖) →
        hypersurfaceExpSumBoxIntegral S η φ a p₀ R ≤
          C₀ * L ^ α₀ * R ^ (m + 1) * (∑ s ∈ S, ‖a s‖ ^ 2) ^ (p₀ / 2) →
        hypersurfaceExpSumBoxIntegral S η φ a p R ≤
          C_sup * C₀ * L ^ (α₀ + ((m : ℝ) / 2) * (p - p₀)) * R ^ (m + 1) *
            (∑ s ∈ S, ‖a s‖ ^ 2) ^ (p / 2) := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let B_m : ℝ := 2 * (m : ℝ) * ((m : ℝ) + 1)
  have hBm_pos : 0 < B_m := by dsimp only [B_m]; positivity
  let C_card : ℝ := (2 * B_m + 4) ^ m
  have hC_card_pos : 0 < C_card := by dsimp only [C_card]; positivity
  let C_sup : ℝ := C_card ^ ((p - p₀) / 2)
  refine ⟨C_sup, Real.rpow_pos_of_pos hC_card_pos _,
    fun {C₀ α₀ L R} hC₀ hL hR {ι} S η φ a hη_unit hsep hend ↦ ?_⟩
  have hL_pos : 0 < L := by linarith
  have hp₀_pos : 0 < p₀ := by linarith
  have hp_pos : 0 < p := by linarith
  have hdiff_nn : 0 ≤ p - p₀ := sub_nonneg.mpr hpp
  have hcard_S : (S.card : ℝ) ≤ C_card * L ^ m := by
    have hinj : Set.InjOn η S := fun s₁ hs₁ s₂ hs₂ heq ↦ by
      by_contra hne; have h0 := hsep s₁ hs₁ s₂ hs₂ hne
      rw [heq, sub_self, norm_zero] at h0; linarith [inv_pos.mpr hL_pos]
    have hball : ∀ w ∈ S.image η, ‖w‖ ≤ (m : ℝ) := fun w hw ↦ by
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hw
      exact bourgainDemeterNorm_le_of_mem_unitFreqCube (hη_unit s hs)
    have hsep_img : ∀ w₁ ∈ S.image η, ∀ w₂ ∈ S.image η, w₁ ≠ w₂ → L⁻¹ ≤ ‖w₁ - w₂‖ := by
      intro w₁ hw₁ w₂ hw₂ hne
      obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp hw₁
      obtain ⟨s₂, hs₂, rfl⟩ := Finset.mem_image.mp hw₂
      exact hsep s₁ hs₁ s₂ hs₂ (fun h ↦ hne (congrArg η h))
    have hc := card_le_of_separated (Nat.cast_nonneg m) (inv_pos.mpr hL_pos) hball hsep_img
    rw [Finset.card_image_of_injOn hinj] at hc
    have hcR : (S.card : ℝ) ≤ (((2 * ⌈B_m / L⁻¹⌉₊ + 2) ^ m : ℕ) : ℝ) := Nat.cast_le.mpr hc
    have hceil_le : (2 : ℝ) * (⌈B_m / L⁻¹⌉₊ : ℝ) + 2 ≤ (2 * B_m + 4) * L := by
      rw [div_inv_eq_mul]; nlinarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ B_m * L)]
    calc (S.card : ℝ) ≤ ((2 : ℝ) * (⌈B_m / L⁻¹⌉₊ : ℝ) + 2) ^ m := by push_cast at hcR; exact hcR
      _ ≤ ((2 * B_m + 4) * L) ^ m := pow_le_pow_left₀ (by positivity) hceil_le m
      _ = C_card * L ^ m := by dsimp only [C_card]; rw [mul_pow]
  let A : ℝ := ∑ s ∈ S, ‖a s‖ ^ 2
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let K_mult : ℝ := C_sup * L ^ (((m : ℝ) / 2) * (p - p₀)) * A ^ ((p - p₀) / 2)
  have hK_nn : 0 ≤ K_mult := by dsimp only [K_mult]; positivity
  have hpt : ∀ z : EuclideanSpace ℝ (Fin (m + 1)),
      ‖hypersurfaceExpSum S η φ a (hypersurfaceHorizProj z) (z (Fin.last m))‖ ^ p ≤
        K_mult *
          ‖hypersurfaceExpSum S η φ a (hypersurfaceHorizProj z) (z (Fin.last m))‖ ^ p₀ := fun z ↦ by
    let u := ‖hypersurfaceExpSum S η φ a (hypersurfaceHorizProj z) (z (Fin.last m))‖
    have hu_nn : 0 ≤ u := norm_nonneg _
    have hu_le : u ≤ C_card ^ ((1 : ℝ) / 2) * L ^ ((m : ℝ) / 2) * A ^ ((1 : ℝ) / 2) :=
      (norm_hypersurfaceExpSum_le_sqrt_card_mul_l2 S η φ a _ _).trans
        ((mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hcard_S) (Real.sqrt_nonneg _)).trans_eq
          (by rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
            Real.mul_rpow hC_card_pos.le (pow_nonneg hL_pos.le m),
            ← Real.rpow_natCast L m, ← Real.rpow_mul hL_pos.le,
            show (m : ℝ) * ((1 : ℝ) / 2) = (m : ℝ) / 2 by ring]))
    have hu_diff : u ^ (p - p₀) ≤ K_mult :=
      (Real.rpow_le_rpow hu_nn hu_le hdiff_nn).trans_eq (by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hC_card_pos.le, ← Real.rpow_mul hL_pos.le, ← Real.rpow_mul hA_nn,
          show (1 : ℝ) / 2 * (p - p₀) = (p - p₀) / 2 by ring])
    change u ^ p ≤ K_mult * u ^ p₀
    rcases eq_or_lt_of_le hu_nn with hu0 | hu_pos
    · rw [← hu0, Real.zero_rpow hp_pos.ne', Real.zero_rpow hp₀_pos.ne', mul_zero]
    · rw [show u ^ p = u ^ (p - p₀) * u ^ p₀ by rw [← Real.rpow_add hu_pos, sub_add_cancel]]
      exact mul_le_mul_of_nonneg_right hu_diff (Real.rpow_nonneg hu_pos.le _)
  have hint_int : hypersurfaceExpSumBoxIntegral S η φ a p R ≤
      K_mult * hypersurfaceExpSumBoxIntegral S η φ a p₀ R := by
    simp only [hypersurfaceExpSumBoxIntegral_def, euclidAxisBox_zero]; rw [← integral_const_mul]
    exact setIntegral_mono_on
      (integrableOn_norm_hypersurfaceExpSum_rpow S η φ a hp_pos.le R)
      ((integrableOn_norm_hypersurfaceExpSum_rpow S η φ a hp₀_pos.le R).const_mul _)
      (measurableSet_euclidAxisBox 0 R) (fun z _ ↦ hpt z)
  refine (hint_int.trans (mul_le_mul_of_nonneg_left hend hK_nn)).trans_eq ?_
  change C_sup * L ^ (((m : ℝ) / 2) * (p - p₀)) * A ^ ((p - p₀) / 2) *
      (C₀ * L ^ α₀ * R ^ (m + 1) * A ^ (p₀ / 2)) =
    C_sup * C₀ * L ^ (α₀ + ((m : ℝ) / 2) * (p - p₀)) * R ^ (m + 1) * A ^ (p / 2)
  have hL_comb : L ^ (((m : ℝ) / 2) * (p - p₀)) * L ^ α₀ =
      L ^ (α₀ + ((m : ℝ) / 2) * (p - p₀)) := by rw [← Real.rpow_add hL_pos, add_comm]
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · rw [← hA0, Real.zero_rpow (by positivity : p₀ / 2 ≠ 0),
      Real.zero_rpow (by positivity : p / 2 ≠ 0)]; ring
  · have hA_comb : A ^ ((p - p₀) / 2) * A ^ (p₀ / 2) = A ^ (p / 2) := by
      rw [← Real.rpow_add hA_pos]; congr 1; ring
    linear_combination
      C_sup * C₀ * R ^ (m + 1) * (A ^ ((p - p₀) / 2) * A ^ (p₀ / 2)) * hL_comb +
        C_sup * C₀ * L ^ (α₀ + ((m : ℝ) / 2) * (p - p₀)) * R ^ (m + 1) * hA_comb

end SupercriticalUpgrade

section CurvedDiscreteExpSumCorollaries

open Complex Real
open scoped ENNReal RealInnerProductSpace

private lemma curve_c2_discrete_expSum_subcritical {ε p M c_eta : ℝ}
    (hε : 0 < ε) (hp2 : 2 ≤ p) (hp6 : p ≤ 6) (hM : 0 ≤ M) (hc : 0 < c_eta) :
    ∃ C : ℝ, 0 < C ∧ ∀ (η_curve : ℝ → ℝ),
      IsNonvanishingC2CurveOnUnitInterval η_curve M c_eta →
      ∀ {L R : ℝ}, 1 ≤ L → L ^ 2 ≤ R →
      ∀ {ι : Type*} (S : Finset ι) (η : ι → EuclideanSpace ℝ (Fin 1)) (a : ι → ℂ),
        (∀ s ∈ S, η s ∈ unitFreqCube 1) →
        (∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → L⁻¹ ≤ ‖η s₁ - η s₂‖) →
        hypersurfaceExpSumBoxIntegral S η (fun x ↦ η_curve (x 0)) a p R ≤
          C * L ^ ε * R ^ 2 * (∑ s ∈ S, ‖a s‖ ^ 2) ^ (p / 2) := by
  have hp0 : 0 < p := by linarith
  let β : ℝ := ε / (2 * p)
  have hβ : 0 < β := by dsimp only [β]; positivity
  have hA1 : (1 : ℝ) ≤ max 4 (1 + M * (1 + Real.sqrt ((1 : ℕ) : ℝ))) :=
    by linarith [le_max_left (4 : ℝ) (1 + M * (1 + Real.sqrt ((1 : ℕ) : ℝ)))]
  obtain ⟨C_dec, hC_dec, hdec⟩ := bourgainDemeter_curve_c2_l2_decoupling hβ hp2 hp6 hM hc hA1
  obtain ⟨C_br, hC_br, hbr⟩ := hypersurfaceExpSumBoxIntegral_le_of_decoupling (m := 1) le_rfl hp2
    hβ.le
  refine ⟨C_br * C_dec ^ p, by positivity,
    fun η_curve hη {L R} hL hLR {ι} S η a hη_unit hsep ↦ ?_⟩
  have hb := hbr hM hC_dec (fun x ↦ η_curve (x 0)) hη.lipschitz_unitFreqCube
    (fun δ hδ0 hδ1 𝓣 h𝓣 f hf ↦ hdec δ hδ0 hδ1 η_curve hη 𝓣 h𝓣 f hf) hL hLR S η a hη_unit hsep
  have hexp : 2 * β * p = ε := by dsimp only [β]; field_simp [hp0.ne']
  rwa [hexp] at hb

/-- **Full-range ($2 \le p < \infty$) discrete exponential-sum bound for nonvanishing $C^2$
planar curves**: for any curve $\eta_{\mathrm{curve}} \in C^2([-1, 1])$ with
$c_\eta \le \lvert \eta_{\mathrm{curve}}'' \rvert \le M$, $L \ge 1$, $R \ge L^2$, and
$L^{-1}$-separated frequencies in $[-1, 1]$, the $L^p([0, R]^2)$ moment has sharp exponent
$\max(0, (1 / 2 - 3 / p) p) + \varepsilon$. -/
theorem curve_c2_discrete_expSum {ε p M c_eta : ℝ}
    (hε : 0 < ε) (hp2 : 2 ≤ p) (hM : 0 ≤ M) (hc : 0 < c_eta) :
    ∃ C : ℝ, 0 < C ∧ ∀ (η_curve : ℝ → ℝ),
      IsNonvanishingC2CurveOnUnitInterval η_curve M c_eta →
      ∀ {L R : ℝ}, 1 ≤ L → L ^ 2 ≤ R →
      ∀ {ι : Type*} (S : Finset ι) (η : ι → EuclideanSpace ℝ (Fin 1)) (a : ι → ℂ),
        (∀ s ∈ S, η s ∈ unitFreqCube 1) →
        (∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → L⁻¹ ≤ ‖η s₁ - η s₂‖) →
        hypersurfaceExpSumBoxIntegral S η (fun x ↦ η_curve (x 0)) a p R ≤
          C * L ^ (max 0 ((1 / 2 - 3 / p) * p) + ε) * R ^ 2 *
            (∑ s ∈ S, ‖a s‖ ^ 2) ^ (p / 2) := by
  have hp0 : 0 < p := by linarith
  have heq : (1 / 2 - 3 / p) * p = p / 2 - 3 := by field_simp [hp0.ne']
  rcases le_or_gt p 6 with hp6 | hp6
  · obtain ⟨C, hC, hsub⟩ := curve_c2_discrete_expSum_subcritical hε hp2 hp6 hM hc
    have hmax : max 0 ((1 / 2 - 3 / p) * p) + ε = ε := by
      rw [max_eq_left (by linarith), zero_add]
    refine ⟨C, hC, fun η_curve hη {L R} hL hLR {ι} S η a h1 h2 ↦ ?_⟩
    rw [hmax]; exact hsub η_curve hη hL hLR S η a h1 h2
  · obtain ⟨C₆, hC₆, hsub6⟩ :=
      curve_c2_discrete_expSum_subcritical hε (by norm_num : (2 : ℝ) ≤ 6) le_rfl hM hc
    obtain ⟨C_sup, hC_sup, hsup⟩ :=
      hypersurfaceExpSumBoxIntegral_supercritical_of_endpoint (m := 1) le_rfl
        (by norm_num : (2 : ℝ) ≤ 6) hp6.le
    have hmax : ε + (((1 : ℕ) : ℝ) / 2) * (p - 6) = max 0 ((1 / 2 - 3 / p) * p) + ε := by
      rw [max_eq_right (by linarith), heq]; push_cast; ring
    refine ⟨C_sup * C₆, mul_pos hC_sup hC₆, fun η_curve hη {L R} hL hLR {ι} S η a h1 h2 ↦ ?_⟩
    have hup := hsup hC₆.le hL ((sq_nonneg L).trans hLR) S η (fun x ↦ η_curve (x 0)) a h1 h2
      (hsub6 η_curve hη hL hLR S η a h1 h2)
    rwa [hmax] at hup

end CurvedDiscreteExpSumCorollaries

section NullSubspaceSharpness

open Complex Real
open scoped ENNReal RealInnerProductSpace

private lemma cos_ge_half_of_mem_Icc {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 4) :
    (1 / 2 : ℝ) ≤ Real.cos θ := by
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
    (fun x _ ↦ Real.differentiableAt_cos)
    (fun x _ ↦ by rw [Real.deriv_cos, Real.norm_eq_abs, abs_neg]; exact Real.abs_sin_le_one x)
    convex_univ (Set.mem_univ 0) (Set.mem_univ θ)
  rw [Real.cos_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0] at hlip
  linarith [(abs_le.mp hlip).1]

private noncomputable def nullPlaneGridPt {k m N : ℕ} (hkm : 2 * k ≤ m)
    (u : Fin k → Fin N) : EuclideanSpace ℝ (Fin m) :=
  ∑ j : Fin k, (((u j : ℕ) : ℝ) / (N : ℝ)) •
    (EuclideanSpace.single (⟨j.1, by omega⟩ : Fin m) (1 : ℝ) +
      EuclideanSpace.single (⟨k + j.1, by omega⟩ : Fin m) (1 : ℝ))

private lemma nullPlaneGridPt_apply_lt {k m N : ℕ} (hkm : 2 * k ≤ m)
    (u : Fin k → Fin N) (j : Fin k) :
    nullPlaneGridPt hkm u ⟨j.1, by omega⟩ = ((u j : ℕ) : ℝ) / (N : ℝ) := by
  have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt j.2)
  dsimp only [nullPlaneGridPt]; rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_add, Pi.add_apply,
    PiLp.single_apply, Fin.ext_iff]
  rw [Finset.sum_eq_single j]
  · simp [hk0]
  · intro j' _ hj'
    simp [show j.1 ≠ j'.1 from fun h ↦ hj' (Fin.ext h.symm), show j.1 ≠ k + j'.1 by omega]
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma nullPlaneGridPt_apply_mid {k m N : ℕ} (hkm : 2 * k ≤ m)
    (u : Fin k → Fin N) (j : Fin k) :
    nullPlaneGridPt hkm u ⟨k + j.1, by omega⟩ = ((u j : ℕ) : ℝ) / (N : ℝ) := by
  have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt j.2)
  dsimp only [nullPlaneGridPt]; rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_add, Pi.add_apply,
    PiLp.single_apply, Fin.ext_iff]
  rw [Finset.sum_eq_single j]
  · simp [hk0]
  · intro j' _ hj'
    simp [show k + j.1 ≠ j'.1 by omega, show j.1 ≠ j'.1 from fun h ↦ hj' (Fin.ext h.symm)]
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma nullPlaneGridPt_apply_ge {k m N : ℕ} (hkm : 2 * k ≤ m)
    (u : Fin k → Fin N) {i : Fin m} (hi : 2 * k ≤ i.1) :
    nullPlaneGridPt hkm u i = 0 := by
  dsimp only [nullPlaneGridPt]; rw [WithLp.ofLp_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun j _ ↦ by
    simp [Fin.ext_iff, show i.1 ≠ j.1 by omega, show i.1 ≠ k + j.1 by omega]

private lemma nullPlaneGridPt_injective {k m N : ℕ} (hkm : 2 * k ≤ m) (hN : 0 < N) :
    Function.Injective (nullPlaneGridPt (N := N) hkm) := fun u₁ u₂ heq ↦ by
  funext j
  have hj := congrArg (fun x : EuclideanSpace ℝ (Fin m) ↦ x ⟨j.1, by omega⟩) heq
  rw [nullPlaneGridPt_apply_lt hkm u₁ j, nullPlaneGridPt_apply_lt hkm u₂ j,
    div_left_inj₀ (Nat.cast_pos.mpr hN).ne'] at hj
  exact Fin.ext (by exact_mod_cast hj)

private lemma inner_nullPlaneGridPt {k m N : ℕ} (hkm : 2 * k ≤ m)
    (y : EuclideanSpace ℝ (Fin m)) (u : Fin k → Fin N) :
    inner ℝ y (nullPlaneGridPt hkm u) =
      ∑ j : Fin k, (y ⟨j.1, by omega⟩ + y ⟨k + j.1, by omega⟩) * (((u j : ℕ) : ℝ) / (N : ℝ)) := by
  dsimp only [nullPlaneGridPt]; rw [inner_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_right, inner_add_right, EuclideanSpace.inner_single_right,
    EuclideanSpace.inner_single_right]
  simp only [starRingEnd_apply, star_trivial]; ring

private noncomputable def nullResonantInterval {k m N : ℕ} (_hkm : 2 * k ≤ m)
    (r : Fin k → Fin (8 * k * N ^ 2)) (ℓ : Fin k → Fin N) (R : ℝ) (i : Fin (m + 1)) : Set ℝ :=
  if hi1 : i.1 < k then
    Set.Icc (((r ⟨i.1, hi1⟩ : ℕ) : ℝ) / (4 * (k : ℝ)))
      (((r ⟨i.1, hi1⟩ : ℕ) : ℝ) / (4 * (k : ℝ)) + 1 / (8 * (k : ℝ)))
  else if _hi2 : i.1 < 2 * k then
    let j : Fin k := ⟨i.1 - k, by omega⟩
    let b : ℝ := 2 * Real.pi * (N : ℝ) * ((N + (ℓ j : ℕ) : ℕ) : ℝ) - ((r j : ℕ) : ℝ) / (4 * (k : ℝ))
    Set.Icc b (b + 1 / (8 * (k : ℝ)))
  else Set.Icc (0 : ℝ) R

private def nullResonantBox {k m N : ℕ} (hkm : 2 * k ≤ m)
    (r : Fin k → Fin (8 * k * N ^ 2)) (ℓ : Fin k → Fin N) (R : ℝ) :
    Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  {z : EuclideanSpace ℝ (Fin (m + 1)) | ∀ i, z i ∈ nullResonantInterval hkm r ℓ R i}

private lemma measurableSet_nullResonantBox {k m N : ℕ} (hkm : 2 * k ≤ m)
    (r : Fin k → Fin (8 * k * N ^ 2)) (ℓ : Fin k → Fin N) (R : ℝ) :
    MeasurableSet (nullResonantBox hkm r ℓ R) := by
  rw [show nullResonantBox hkm r ℓ R = ⋂ i : Fin (m + 1),
      (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ z i) ⁻¹'
        nullResonantInterval hkm r ℓ R i by ext z; simp [nullResonantBox]]
  refine MeasurableSet.iInter fun i ↦ ?_
  have hI : MeasurableSet (nullResonantInterval hkm r ℓ R i) := by
    dsimp only [nullResonantInterval]; split_ifs <;> exact measurableSet_Icc
  exact hI.preimage (PiLp.continuous_apply 2 _ i).measurable

private lemma nullResonantBox_subset {k m N : ℕ} (hk : 1 ≤ k) (hkm : 2 * k ≤ m)
    (hN : 2 ≤ N) (r : Fin k → Fin (8 * k * N ^ 2)) (ℓ : Fin k → Fin N) :
    let R : ℝ := 4 * Real.pi * (N : ℝ) ^ 2
    nullResonantBox hkm r ℓ R ⊆ euclidAxisBox 0 R := by
  intro R z hz i
  simp only [WithLp.ofLp_zero, Pi.zero_apply, zero_add]
  have hzi := hz i
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpi := Real.two_le_pi
  dsimp only [nullResonantInterval] at hzi
  split_ifs at hzi with hi1 hi2
  · obtain ⟨hlo, hhi⟩ := hzi
    have hr_lt : ((r ⟨i.1, hi1⟩ : ℕ) : ℝ) + 1 ≤ 8 * (k : ℝ) * (N : ℝ) ^ 2 := by
      exact_mod_cast (r ⟨i.1, hi1⟩).isLt
    have hup : ((r ⟨i.1, hi1⟩ : ℕ) : ℝ) / (4 * (k : ℝ)) + 1 / (8 * (k : ℝ)) ≤ 2 * (N : ℝ) ^ 2 := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_iff₀ (by positivity)]; nlinarith
    exact ⟨le_trans (by positivity) hlo, hhi.trans (by dsimp only [R]; nlinarith)⟩
  · set j : Fin k := ⟨i.1 - k, by omega⟩
    obtain ⟨hlo, hhi⟩ := hzi
    have hr_lt : ((r j : ℕ) : ℝ) + 1 ≤ 8 * (k : ℝ) * (N : ℝ) ^ 2 := by exact_mod_cast (r j).isLt
    have hr_div : ((r j : ℕ) : ℝ) / (4 * (k : ℝ)) ≤ 2 * (N : ℝ) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hℓ_lt : ((ℓ j : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (ℓ j).isLt
    have hNℓ_ge : (N : ℝ) ≤ ((N + (ℓ j : ℕ) : ℕ) : ℝ) := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) (ℓ j : ℕ)]
    have hNℓ_le : ((N + (ℓ j : ℕ) : ℕ) : ℝ) ≤ 2 * (N : ℝ) - 1 := by push_cast; linarith
    have hprod_ge : 4 * (N : ℝ) ^ 2 ≤ 2 * Real.pi * (N : ℝ) * ((N + (ℓ j : ℕ) : ℕ) : ℝ) :=
      calc 4 * (N : ℝ) ^ 2 = 2 * 2 * ((N : ℝ) * (N : ℝ)) := by ring
        _ ≤ 2 * Real.pi * ((N : ℝ) * ((N + (ℓ j : ℕ) : ℕ) : ℝ)) :=
            mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hNℓ_ge (by positivity))
              (by positivity) (by positivity)
        _ = 2 * Real.pi * (N : ℝ) * ((N + (ℓ j : ℕ) : ℕ) : ℝ) := by ring
    have hprod_le : 2 * Real.pi * (N : ℝ) * ((N + (ℓ j : ℕ) : ℕ) : ℝ) ≤
        R - 2 * Real.pi * (N : ℝ) :=
      (mul_le_mul_of_nonneg_left hNℓ_le (by positivity)).trans_eq (by dsimp only [R]; ring)
    have hw_le : 1 / (8 * (k : ℝ)) ≤ 1 / 8 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    have hr_nn : 0 ≤ ((r j : ℕ) : ℝ) / (4 * (k : ℝ)) := by positivity
    exact ⟨by nlinarith, by nlinarith⟩
  · exact hzi

private lemma pairwiseDisjoint_nullResonantBox {k m N : ℕ} (hk : 1 ≤ k) (hkm : 2 * k ≤ m)
    (hN : 2 ≤ N) (R : ℝ) :
    Set.PairwiseDisjoint
      (Set.univ : Set ((Fin k → Fin (8 * k * N ^ 2)) × (Fin k → Fin N)))
      (fun q ↦ nullResonantBox hkm q.1 q.2 R) := by
  intro q₁ _ q₂ _ hne
  rw [Function.onFun, Set.disjoint_left]; intro z hz1 hz2
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpi := Real.two_le_pi
  have hr_gap : ∀ a b : ℕ, a < b →
      (a : ℝ) / (4 * (k : ℝ)) + 1 / (8 * (k : ℝ)) < (b : ℝ) / (4 * (k : ℝ)) := fun a b hab ↦ by
    have hle : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
    rw [show (a : ℝ) / (4 * (k : ℝ)) + 1 / (8 * (k : ℝ)) =
        (2 * (a : ℝ) + 1) / (8 * (k : ℝ)) by field_simp [hk_pos.ne']; ring,
      show (b : ℝ) / (4 * (k : ℝ)) = (2 * (b : ℝ)) / (8 * (k : ℝ)) by
        field_simp [hk_pos.ne']; ring]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  have hr_eq : q₁.1 = q₂.1 := by
    funext j; by_contra hj_ne
    have h1 := hz1 ⟨j.1, by omega⟩; have h2 := hz2 ⟨j.1, by omega⟩
    have hi1 : (⟨j.1, by omega⟩ : Fin (m + 1)).1 < k := j.2
    dsimp only [nullResonantInterval] at h1 h2; simp only [hi1, ↓reduceDIte] at h1 h2
    have hj_idx : (⟨j.1, hi1⟩ : Fin k) = j := Fin.ext rfl
    rw [hj_idx] at h1 h2
    rcases lt_or_gt_of_ne hj_ne with hlt | hgt
    · linarith [h1.2, h2.1, hr_gap _ _ hlt]
    · linarith [h2.2, h1.1, hr_gap _ _ hgt]
  have hℓ_gap : ∀ a b : ℕ, a < b →
      2 * Real.pi * (N : ℝ) * ((N + a : ℕ) : ℝ) + 1 / (8 * (k : ℝ)) <
        2 * Real.pi * (N : ℝ) * ((N + b : ℕ) : ℝ) := fun a b hab ↦ by
    have hle : ((N + a : ℕ) : ℝ) + 1 ≤ ((N + b : ℕ) : ℝ) :=
      by exact_mod_cast Nat.add_lt_add_left hab N
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * Real.pi * (N : ℝ))
    have hw1 : 1 / (8 * (k : ℝ)) ≤ 1 / 8 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    linarith [show 1 / (8 : ℝ) < 2 * Real.pi * (N : ℝ) by nlinarith]
  have hℓ_eq : q₁.2 = q₂.2 := by
    funext j; by_contra hj_ne
    have h1 := hz1 ⟨k + j.1, by omega⟩; have h2 := hz2 ⟨k + j.1, by omega⟩
    have hi1 : ¬ (⟨k + j.1, by omega⟩ : Fin (m + 1)).1 < k := by dsimp; omega
    have hi2 : (⟨k + j.1, by omega⟩ : Fin (m + 1)).1 < 2 * k := by dsimp; omega
    dsimp only [nullResonantInterval] at h1 h2; simp only [hi1, hi2, ↓reduceDIte] at h1 h2
    have hj_idx : (⟨(⟨k + j.1, by omega⟩ : Fin (m + 1)).1 - k, by omega⟩ : Fin k) = j :=
      Fin.ext (by simp)
    rw [hj_idx, hr_eq] at h1; rw [hj_idx] at h2
    rcases lt_or_gt_of_ne hj_ne with hlt | hgt
    · linarith [h1.2, h2.1, hℓ_gap (q₁.2 j) (q₂.2 j) hlt]
    · linarith [h2.2, h1.1, hℓ_gap (q₂.2 j) (q₁.2 j) hgt]
  exact hne (Prod.ext hr_eq hℓ_eq)

private lemma volume_nullResonantBox {k m N : ℕ} (hk : 1 ≤ k) (hkm : 2 * k ≤ m)
    (r : Fin k → Fin (8 * k * N ^ 2)) (ℓ : Fin k → Fin N) {R : ℝ} (hR : 0 ≤ R) :
    volume (nullResonantBox hkm r ℓ R) =
      ENNReal.ofReal ((1 / (8 * (k : ℝ))) ^ (2 * k) * R ^ ((m + 1) - 2 * k)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let w : ℝ := 1 / (8 * (k : ℝ))
  have hw_nn : 0 ≤ w := by dsimp only [w]; positivity
  rw [← (PiLp.volume_preserving_toLp (Fin (m + 1))).measure_preimage
      (measurableSet_nullResonantBox hkm r ℓ R).nullMeasurableSet,
    show (@WithLp.toLp 2 (Fin (m + 1) → ℝ)) ⁻¹' nullResonantBox hkm r ℓ R =
      Set.univ.pi (nullResonantInterval hkm r ℓ R) by ext z; simp [nullResonantBox], volume_pi_pi]
  have hvol_i : ∀ i : Fin (m + 1), volume (nullResonantInterval hkm r ℓ R i) =
      if i.1 < 2 * k then ENNReal.ofReal w else ENNReal.ofReal R := fun i ↦ by
    dsimp only [nullResonantInterval]; split_ifs with hi1 hi2 hi3
    · rw [Real.volume_Icc]; congr 1; dsimp only [w]; ring
    · omega
    · rw [Real.volume_Icc]; congr 1; dsimp only [w]; ring
    · rw [Real.volume_Icc, sub_zero]
  simp_rw [hvol_i]; rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hcard_lt : (Finset.univ.filter fun i : Fin (m + 1) ↦ i.1 < 2 * k).card = 2 * k :=
    (Finset.card_bij (fun i _ ↦ i.1) (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun n hn ↦ ⟨⟨n, by have := Finset.mem_range.mp hn; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩)).trans
      (Finset.card_range (2 * k))
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (m + 1)))) (fun i : Fin (m + 1) ↦ i.1 < 2 * k)
  rw [hcard_lt, Finset.card_univ, Fintype.card_fin] at htot
  rw [hcard_lt, show (Finset.univ.filter fun i : Fin (m + 1) ↦ ¬ i.1 < 2 * k).card =
      (m + 1) - 2 * k by omega, ← ENNReal.ofReal_pow hw_nn, ← ENNReal.ofReal_pow hR,
    ← ENNReal.ofReal_mul (pow_nonneg hw_nn _)]

private lemma norm_expSum_ge_on_nullResonantBox {k m N : ℕ} (hk : 1 ≤ k) (hkm : 2 * k ≤ m)
    (hN : 2 ≤ N) {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : ∀ x : EuclideanSpace ℝ (Fin m),
      (∀ j : Fin k, x ⟨k + j.1, by omega⟩ = x ⟨j.1, by omega⟩) →
      (∀ i : Fin m, 2 * k ≤ i.1 → x i = 0) → φ x = 0)
    (r : Fin k → Fin (8 * k * N ^ 2)) (ℓ : Fin k → Fin N) (R : ℝ)
    {z : EuclideanSpace ℝ (Fin (m + 1))} (hz : z ∈ nullResonantBox hkm r ℓ R) :
    ((N : ℝ) ^ k) / 2 ≤
      ‖hypersurfaceExpSum (Finset.univ.image (nullPlaneGridPt (N := N) hkm)) id φ
        (fun _ ↦ 1) (hypersurfaceHorizProj z) (z (Fin.last m))‖ := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hN0 : 0 < N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hinj := nullPlaneGridPt_injective (N := N) hkm hN0
  have hφ_zero : ∀ u : Fin k → Fin N, φ (nullPlaneGridPt hkm u) = 0 := fun u ↦
    hφ _ (fun j ↦ (nullPlaneGridPt_apply_mid hkm u j).trans (nullPlaneGridPt_apply_lt hkm u j).symm)
      (fun _ hi ↦ nullPlaneGridPt_apply_ge hkm u hi)
  set y := hypersurfaceHorizProj z
  have hsum_eq : hypersurfaceExpSum (Finset.univ.image (nullPlaneGridPt (N := N) hkm)) id φ
      (fun _ ↦ 1) y (z (Fin.last m)) = ∑ u : Fin k → Fin N,
        Complex.exp (Complex.I * ((inner ℝ y (nullPlaneGridPt hkm u) : ℝ) : ℂ)) := by
    rw [hypersurfaceExpSum_def, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
    exact Finset.sum_congr rfl fun u _ ↦ by simp [hφ_zero u]
  have hre_ge : ∀ u : Fin k → Fin N, (1 / 2 : ℝ) ≤
      (Complex.exp (Complex.I * ((inner ℝ y (nullPlaneGridPt hkm u) : ℝ) : ℂ))).re := fun u ↦ by
    let δ_j : Fin k → ℝ := fun j ↦
      (y ⟨j.1, by omega⟩ + y ⟨k + j.1, by omega⟩) -
        2 * Real.pi * (N : ℝ) * ((N + (ℓ j : ℕ) : ℕ) : ℝ)
    have hδ_bnd : ∀ j : Fin k, 0 ≤ δ_j j ∧ δ_j j ≤ 1 / (4 * (k : ℝ)) := fun j ↦ by
      have hz_lt := hz ⟨j.1, by omega⟩; have hz_mid := hz ⟨k + j.1, by omega⟩
      have hi1 : (⟨j.1, by omega⟩ : Fin (m + 1)).1 < k := j.2
      have hi2_not : ¬ (⟨k + j.1, by omega⟩ : Fin (m + 1)).1 < k := by dsimp; omega
      have hi2 : (⟨k + j.1, by omega⟩ : Fin (m + 1)).1 < 2 * k := by dsimp; omega
      dsimp only [nullResonantInterval] at hz_lt hz_mid
      simp only [hi1, ↓reduceDIte] at hz_lt; simp only [hi2_not, hi2, ↓reduceDIte] at hz_mid
      rw [show (⟨j.1, hi1⟩ : Fin k) = j from Fin.ext rfl] at hz_lt
      rw [show (⟨(⟨k + j.1, by omega⟩ : Fin (m + 1)).1 - k, by omega⟩ : Fin k) = j from
        Fin.ext (by simp)] at hz_mid
      have h18 : 1 / (8 * (k : ℝ)) + 1 / (8 * (k : ℝ)) = 1 / (4 * (k : ℝ)) := by
        field_simp [hk_pos.ne']; ring
      change 0 ≤ z ⟨j.1, by omega⟩ + z ⟨k + j.1, by omega⟩ - _ ∧
        z ⟨j.1, by omega⟩ + z ⟨k + j.1, by omega⟩ - _ ≤ _
      exact ⟨by linarith [hz_lt.1, hz_mid.1], by linarith [hz_lt.2, hz_mid.2, h18]⟩
    let M_int : ℕ := ∑ j : Fin k, (u j : ℕ) * (N + (ℓ j : ℕ))
    let θ_u : ℝ := ∑ j : Fin k, (((u j : ℕ) : ℝ) / (N : ℝ)) * δ_j j
    have hinner_eq : inner ℝ y (nullPlaneGridPt hkm u) = 2 * Real.pi * (M_int : ℝ) + θ_u := by
      rw [inner_nullPlaneGridPt]; dsimp only [M_int, θ_u, δ_j]; push_cast
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hN_pos.ne']; ring
    have hθ_nn : 0 ≤ θ_u := Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (hδ_bnd j).1
    have hθ_le : θ_u ≤ 1 / 4 := (Finset.sum_le_sum fun j _ ↦
      mul_le_mul ((div_le_one hN_pos).mpr (by exact_mod_cast (u j).isLt.le))
        (hδ_bnd j).2 (hδ_bnd j).1 zero_le_one).trans_eq (by
      simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hk_pos.ne'])
    rw [hinner_eq, show Complex.I * (((2 * Real.pi * (M_int : ℝ) + θ_u : ℝ)) : ℂ) =
        ((M_int : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + (θ_u : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul,
      Complex.exp_ofReal_mul_I_re]
    exact cos_ge_half_of_mem_Icc hθ_nn hθ_le
  refine (?_ : ((N : ℝ) ^ k) / 2 = ∑ _u : Fin k → Fin N, (1 / 2 : ℝ)).trans_le
    ((Finset.sum_le_sum fun u _ ↦ hre_ge u).trans
      ((by rw [hsum_eq, Complex.re_sum] : _ = _).trans_le (Complex.re_le_norm _)))
  simp [Finset.sum_const, Fintype.card_pi, nsmul_eq_mul]; ring

/-- **Null-subspace sharpness counterexample**: if $1 \le k$, $2k \le m$, $p > 2$,
$\beta < k (p / 2 - 1)$, and $\varphi : \mathbb{R}^m \to \mathbb{R}$ vanishes along the diagonal
null $k$-plane $\{x \in \mathbb{R}^m : x_{k + j} = x_j \text{ for } 0 \le j < k,\; x_i = 0
\text{ for } i \ge 2k\}$, then no constant $C > 0$ can bound the discrete exponential-sum box
moment $I_{p, R}$ by $C L^\beta R^{m + 1} \bigl(\sum_{\xi \in S} \lvert a_\xi \rvert^2\bigr)^{p/2}$
uniformly across all $L \ge 1$, $R \ge L^2$, and $L^{-1}$-separated configurations in
$[-1, 1]^m$. -/
theorem not_expSum_below_null_subspace_loss {k m : ℕ} (hk : 1 ≤ k) (hkm : 2 * k ≤ m)
    {p β : ℝ} (hp : 2 < p) (hβ : β < (k : ℝ) * (p / 2 - 1))
    {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : ∀ x : EuclideanSpace ℝ (Fin m),
      (∀ j : Fin k, x ⟨k + j.1, by omega⟩ = x ⟨j.1, by omega⟩) →
      (∀ i : Fin m, 2 * k ≤ i.1 → x i = 0) → φ x = 0) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ (L R : ℝ), 1 ≤ L → L ^ 2 ≤ R →
      ∀ (S : Finset (EuclideanSpace ℝ (Fin m))) (a : EuclideanSpace ℝ (Fin m) → ℂ),
        (∀ ξ ∈ S, ξ ∈ unitFreqCube m) →
        (∀ ξ₁ ∈ S, ∀ ξ₂ ∈ S, ξ₁ ≠ ξ₂ → L⁻¹ ≤ ‖ξ₁ - ξ₂‖) →
        hypersurfaceExpSumBoxIntegral S id φ a p R ≤
          C * L ^ β * R ^ (m + 1) * (∑ ξ ∈ S, ‖a ξ‖ ^ 2) ^ (p / 2) := by
  classical
  rintro ⟨C, hC, hall⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hp0 : 0 < p := by linarith
  let w : ℝ := 1 / (8 * (k : ℝ))
  have hw_pos : 0 < w := by dsimp only [w]; positivity
  let c₀ : ℝ := ((8 * (k : ℝ)) ^ k * w ^ (2 * k) / (4 * Real.pi) ^ (2 * k)) * (2 : ℝ) ^ (-p)
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  let γ : ℝ := (k : ℝ) * (p / 2 - 1) - β
  have hγ_pos : 0 < γ := sub_pos.mpr hβ
  let N : ℕ := max 2 (⌈((C + 1) / c₀) ^ (1 / γ)⌉₊ + 1)
  have hN2 : 2 ≤ N := le_max_left _ _
  have hN0 : 0 < N := by omega
  have hN_gt_ceil : ⌈((C + 1) / c₀) ^ (1 / γ)⌉₊ < N :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  let L : ℝ := (N : ℝ)
  let R : ℝ := 4 * Real.pi * (N : ℝ) ^ 2
  have hL1 : 1 ≤ L := by dsimp only [L]; exact_mod_cast (show 1 ≤ N by omega)
  have hLR : L ^ 2 ≤ R := by dsimp only [L, R]; nlinarith [Real.two_le_pi, sq_nonneg (N : ℝ)]
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  let S : Finset (EuclideanSpace ℝ (Fin m)) := Finset.univ.image (nullPlaneGridPt (N := N) hkm)
  have hinj := nullPlaneGridPt_injective (N := N) hkm hN0
  have hS_unit : ∀ ξ ∈ S, ξ ∈ unitFreqCube m := by
    intro ξ hξ; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hξ
    rw [mem_unitFreqCube_iff]; intro i
    by_cases hi1 : i.1 < k
    · rw [show i = ⟨(⟨i.1, hi1⟩ : Fin k).1, by omega⟩ from Fin.ext rfl,
        nullPlaneGridPt_apply_lt hkm u ⟨i.1, hi1⟩]
      exact ⟨by linarith [show 0 ≤ ((u ⟨i.1, hi1⟩ : ℕ) : ℝ) / (N : ℝ) by positivity],
        (div_le_one hN_pos).mpr (by exact_mod_cast (u ⟨i.1, hi1⟩).isLt.le)⟩
    · by_cases hi2 : i.1 < 2 * k
      · let j : Fin k := ⟨i.1 - k, by omega⟩
        rw [show i = ⟨k + j.1, by omega⟩ from Fin.ext (by dsimp [j]; omega),
          nullPlaneGridPt_apply_mid hkm u j]
        exact ⟨by linarith [show 0 ≤ ((u j : ℕ) : ℝ) / (N : ℝ) by positivity],
          (div_le_one hN_pos).mpr (by exact_mod_cast (u j).isLt.le)⟩
      · rw [nullPlaneGridPt_apply_ge hkm u (by omega)]; exact ⟨by norm_num, by norm_num⟩
  have hS_sep : ∀ ξ₁ ∈ S, ∀ ξ₂ ∈ S, ξ₁ ≠ ξ₂ → L⁻¹ ≤ ‖ξ₁ - ξ₂‖ := by
    intro ξ₁ hξ₁ ξ₂ hξ₂ hne
    obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hξ₁; obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp hξ₂
    have hex_j : ∃ j : Fin k, u₁ j ≠ u₂ j := by
      by_contra hall_j; push Not at hall_j; exact hne (congrArg _ (funext hall_j))
    obtain ⟨j, hj_ne⟩ := hex_j
    have hdiff1 : (1 : ℝ) ≤ |((u₁ j : ℕ) : ℝ) - ((u₂ j : ℕ) : ℝ)| := by
      rcases lt_or_gt_of_ne (fun h ↦ hj_ne (Fin.ext h) : (u₁ j : ℕ) ≠ (u₂ j : ℕ)) with h | h
      · have hle : ((u₁ j : ℕ) : ℝ) + 1 ≤ ((u₂ j : ℕ) : ℝ) := by exact_mod_cast h
        rw [abs_of_neg (by linarith)]; linarith
      · have hle : ((u₂ j : ℕ) : ℝ) + 1 ≤ ((u₁ j : ℕ) : ℝ) := by exact_mod_cast h
        rw [abs_of_pos (by linarith)]; linarith
    let idx : Fin m := ⟨j.1, by omega⟩
    have hcoord : L⁻¹ ≤ |(nullPlaneGridPt hkm u₁ - nullPlaneGridPt hkm u₂) idx| := by
      rw [PiLp.sub_apply, nullPlaneGridPt_apply_lt hkm u₁ j, nullPlaneGridPt_apply_lt hkm u₂ j,
        ← sub_div, abs_div, abs_of_pos hN_pos]
      dsimp only [L]; rw [← one_div]; exact div_le_div_of_nonneg_right hdiff1 hN_pos.le
    have hle_norm : |(nullPlaneGridPt hkm u₁ - nullPlaneGridPt hkm u₂) idx| ≤
        ‖nullPlaneGridPt hkm u₁ - nullPlaneGridPt hkm u₂‖ := by
      simpa [Real.norm_eq_abs] using
        PiLp.norm_apply_le (nullPlaneGridPt hkm u₁ - nullPlaneGridPt hkm u₂) idx
    exact hcoord.trans hle_norm
  have hS_card : S.card = N ^ k := by
    dsimp only [S]; simp [Finset.card_image_of_injective _ hinj, Fintype.card_pi]
  have hupper := hall L R hL1 hLR S (fun _ ↦ 1) hS_unit hS_sep
  rw [show (∑ _ξ ∈ S, ‖(1 : ℂ)‖ ^ 2) ^ (p / 2) = (N : ℝ) ^ ((k : ℝ) * (p / 2)) by
    simp only [norm_one, one_pow, Finset.sum_const, hS_card, nsmul_eq_mul, mul_one,
      Nat.cast_pow, ← Real.rpow_natCast (N : ℝ) k, ← Real.rpow_mul hN_pos.le]] at hupper
  let IdxBox := (Fin k → Fin (8 * k * N ^ 2)) × (Fin k → Fin N)
  let g_int : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun z ↦
    ‖hypersurfaceExpSum S id φ (fun _ ↦ 1) (hypersurfaceHorizProj z) (z (Fin.last m))‖ ^ p
  have hunion_sub : (⋃ q ∈ (Finset.univ : Finset IdxBox), nullResonantBox hkm q.1 q.2 R) ⊆
      euclidAxisBox 0 R := Set.iUnion₂_subset fun q _ ↦ nullResonantBox_subset hk hkm hN2 q.1 q.2
  have hdisj_fin : (↑(Finset.univ : Finset IdxBox) : Set IdxBox).PairwiseDisjoint
      (fun q : IdxBox ↦ nullResonantBox hkm q.1 q.2 R) := by
    simpa using pairwiseDisjoint_nullResonantBox hk hkm hN2 R
  have hlow_val : ∀ q : IdxBox, ENNReal.ofReal ((2 : ℝ) ^ (-p) * (N : ℝ) ^ ((k : ℝ) * p) *
      (w ^ (2 * k) * R ^ ((m + 1) - 2 * k))) ≤
      ∫⁻ z in nullResonantBox hkm q.1 q.2 R, ENNReal.ofReal (g_int z) := fun q ↦ by
    rw [ENNReal.ofReal_mul (by positivity), ← volume_nullResonantBox hk hkm q.1 q.2 hR_pos.le,
      ← setLIntegral_const]
    refine setLIntegral_mono' (measurableSet_nullResonantBox hkm q.1 q.2 R) fun z hz ↦
      ENNReal.ofReal_le_ofReal ?_
    have hp_pow := Real.rpow_le_rpow (by positivity)
      (norm_expSum_ge_on_nullResonantBox hk hkm hN2 hφ q.1 q.2 R hz) hp0.le
    rwa [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow zero_le_two,
      ← Real.rpow_neg zero_le_two, ← Real.rpow_natCast (N : ℝ) k, ← Real.rpow_mul hN_pos.le,
      mul_comm] at hp_pow
  have hcard_Idx : ((Finset.univ : Finset IdxBox).card : ℝ) =
      (8 * (k : ℝ)) ^ k * (N : ℝ) ^ (3 * k) := by
    simp only [IdxBox, Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Finset.prod_const,
      Fintype.card_fin]
    push_cast; rw [mul_pow, ← pow_mul, mul_assoc ((8 * (k : ℝ)) ^ k), ← pow_add,
      show 2 * k + k = 3 * k by omega]
  have hlow_enn : ENNReal.ofReal (((Finset.univ : Finset IdxBox).card : ℝ) *
      ((2 : ℝ) ^ (-p) * (N : ℝ) ^ ((k : ℝ) * p) * (w ^ (2 * k) * R ^ ((m + 1) - 2 * k)))) ≤
      ENNReal.ofReal (hypersurfaceExpSumBoxIntegral S id φ (fun _ ↦ 1) p R) := by
    rw [hypersurfaceExpSumBoxIntegral_def, euclidAxisBox_zero,
      ofReal_integral_eq_lintegral_ofReal
        (integrableOn_norm_hypersurfaceExpSum_rpow S id φ (fun _ ↦ 1) hp0.le R)
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← nsmul_eq_mul,
      ← Finset.sum_const]
    exact (Finset.sum_le_sum fun q _ ↦ hlow_val q).trans
      (((lintegral_biUnion_finset hdisj_fin
        (fun q _ ↦ measurableSet_nullResonantBox hkm q.1 q.2 R) _).symm).trans_le
        (lintegral_mono_set hunion_sub))
  have hlow_real : c₀ * (N : ℝ) ^ ((k : ℝ) * (p - 1)) * R ^ (m + 1) ≤
      hypersurfaceExpSumBoxIntegral S id φ (fun _ ↦ 1) p R := by
    have hraw := (ENNReal.ofReal_le_ofReal_iff
      (hypersurfaceExpSumBoxIntegral_nonneg S id φ (fun _ ↦ 1) p R)).mp hlow_enn
    rw [hcard_Idx] at hraw
    have hR_split : R ^ (m + 1) = (4 * Real.pi) ^ (2 * k) * (N : ℝ) ^ (4 * k) *
        R ^ ((m + 1) - 2 * k) := by
      conv_lhs => rw [show m + 1 = 2 * k + ((m + 1) - 2 * k) by omega, pow_add]
      congr 1; dsimp only [R]; rw [mul_pow, ← pow_mul, show 2 * (2 * k) = 4 * k by omega]
    have hN_alg : (N : ℝ) ^ (3 * k) * (N : ℝ) ^ ((k : ℝ) * p) =
        (N : ℝ) ^ (4 * k) * (N : ℝ) ^ ((k : ℝ) * (p - 1)) := by
      rw [← Real.rpow_natCast (N : ℝ) (3 * k), ← Real.rpow_natCast (N : ℝ) (4 * k),
        ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
      congr 1; push_cast; ring
    refine (?_ : c₀ * (N : ℝ) ^ ((k : ℝ) * (p - 1)) * R ^ (m + 1) = _).trans_le hraw
    dsimp only [c₀]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_eq_iff (by positivity : (4 * Real.pi) ^ (2 * k) ≠ 0), hR_split]
    linear_combination (4 * Real.pi) ^ (2 * k) * (8 * (k : ℝ)) ^ k * w ^ (2 * k) *
      (2 : ℝ) ^ (-p) * R ^ ((m + 1) - 2 * k) * hN_alg.symm
  have hcomb : c₀ * (N : ℝ) ^ ((k : ℝ) * (p - 1)) * R ^ (m + 1) ≤
      C * (N : ℝ) ^ (β + (k : ℝ) * (p / 2)) * R ^ (m + 1) :=
    hlow_real.trans (hupper.trans_eq (by
      dsimp only [L]; rw [mul_right_comm _ (R ^ (m + 1)), mul_assoc C, ← Real.rpow_add hN_pos]))
  have hcancel_R := le_of_mul_le_mul_right hcomb (pow_pos hR_pos (m + 1))
  rw [show (k : ℝ) * (p - 1) = γ + (β + (k : ℝ) * (p / 2)) by dsimp only [γ]; ring,
    Real.rpow_add hN_pos, ← mul_assoc] at hcancel_R
  have hN_gamma := le_of_mul_le_mul_right hcancel_R (Real.rpow_pos_of_pos hN_pos _)
  have hN_gt : ((C + 1) / c₀) ^ (1 / γ) < (N : ℝ) :=
    lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hN_gt_ceil)
  have h1 := Real.rpow_lt_rpow (by positivity) hN_gt hγ_pos
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ_pos.ne', Real.rpow_one] at h1
  linarith [(div_lt_iff₀ hc₀_pos).mp h1]

end NullSubspaceSharpness

end MeasureTheory
