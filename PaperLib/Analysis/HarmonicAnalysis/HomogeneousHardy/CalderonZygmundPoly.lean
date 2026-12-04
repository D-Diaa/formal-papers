module

public import PaperLib.Analysis.HarmonicAnalysis.HomogeneousHardy.ApproxIdentityL2
public import PaperLib.Analysis.HarmonicAnalysis.HomogeneousHardy.TaylorDerivBound
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Grand Maximal Level Sets and Local Calderón–Zygmund Polynomials on $\mathbb{H}^n$

This module constructs the grand maximal superlevel sets and the local moment-matching polynomials
needed for the Calderón–Zygmund decomposition and atomic decomposition of $H^p(\mathbb{H}^n)$
(Folland–Stein 1982, Theorem 3.30, pp. 104–114):

1. **Grand maximal superlevel sets** $\Omega_\lambda = \{x \in \mathbb{H}^n : M_N f(x) > \lambda\}$:
   openness, antitonicity in $\lambda$, Chebyshev measure bound
   $V(\Omega_\lambda) \le \|f\|_{H^p}^p \lambda^{-p} < \infty$, and nonemptiness of
   $\Omega_\lambda^c$.
2. **Smoothness, conjugation, and derivative-to-$L^2$ bounds** on the finite-dimensional
   homogeneous polynomial space $\mathcal{P}_s(\mathbb{H}^n)$: every $P \in \mathcal{P}_s$ has
   $\overline{P} \in \mathcal{P}_s$ and smooth Euclidean representation, and its Euclidean jets up
   to order $N$ on $\overline{B}(1, 2)$ are uniformly controlled by $\|P\|_{L^2(\tilde\eta_i)}$.
3. **Weighted $L^2(\eta_i\,dV)$ Riesz representation** on $\mathcal{P}_s(\mathbb{H}^n)$ via
   nondegeneracy of the $\mathbb{C}$-bilinear pairing $(P, Q) \mapsto \int P Q \eta_i\,dV$.
4. **Local Calderón–Zygmund polynomials** $P_i = \mathrm{czPoly}$ with uniform $L^\infty$ bounds
   $C(n,s,N)\lambda$ on $\overline{B}(x_i, 2 r_i)$.

## References

* G. B. Folland and E. M. Stein, *Hardy Spaces on Homogeneous Groups*, Mathematical Notes,
  Vol. 28, Princeton University Press, Princeton, NJ, 1982, Chapter 3, Theorem 3.30, pp. 104–114.
  ISBN: 978-0-691-08295-0; DOI: `10.1515/9780691222455`.

## Tags

Heisenberg group, Hardy space, Calderon-Zygmund decomposition, homogeneous polynomials,
Whitney partition of unity
-/

public noncomputable section

open Complex CRHeisenberg Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise SchwartzMap

namespace PaperLib.CRHeisenberg

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin (2 * n + 1))

/-! ### 1. Grand Maximal Superlevel Sets -/

section GrandLevelSet

/-- The superlevel set $\Omega_\lambda = \{x \in \mathbb{H}^n : M_N f(x) > \lambda\}$ of the
grand maximal function `grandMaximalFn n N f`. -/
def grandLevelSet (n N : ℕ) (f : TemperedDist n) (lam : ℝ) : Set (CRHeisenberg n) :=
  {x : CRHeisenberg n | ENNReal.ofReal lam < grandMaximalFn n N f x}

@[simp]
theorem mem_grandLevelSet_iff {n N : ℕ} {f : TemperedDist n} {lam : ℝ} {x : CRHeisenberg n} :
    x ∈ grandLevelSet n N f lam ↔ ENNReal.ofReal lam < grandMaximalFn n N f x :=
  Iff.rfl

theorem isOpen_grandLevelSet (n N : ℕ) (f : TemperedDist n) (lam : ℝ) :
    IsOpen (grandLevelSet n N f lam) :=
  (lowerSemicontinuous_grandMaximalFn n N f).isOpen_preimage (ENNReal.ofReal lam)

theorem grandLevelSet_antitone {n N : ℕ} (f : TemperedDist n) {lam₁ lam₂ : ℝ}
    (h : lam₁ ≤ lam₂) :
    grandLevelSet n N f lam₂ ⊆ grandLevelSet n N f lam₁ := fun _ hx ↦
  lt_of_le_of_lt (ENNReal.ofReal_le_ofReal h) hx

theorem measure_grandLevelSet_le {n : ℕ} {p : ℝ} {f : TemperedDist n}
    (hf : MemHardySpace n p f) {lam : ℝ} (hlam : 0 < lam) :
    HomogeneousGroup.haarMeasure (CRHeisenberg n)
        (grandLevelSet n (hardySchwartzOrder n p) f lam) ≤
      ENNReal.ofReal (hardyQuasiNorm n p f ^ p / lam ^ p) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let N := hardySchwartzOrder n p
  let Ω := grandLevelSet n N f lam
  have hp0 : 0 < p := hf.p_pos
  have hlam_p_pos : 0 < lam ^ p := Real.rpow_pos_of_pos hlam p
  have hlam_ne0 : ENNReal.ofReal (lam ^ p) ≠ 0 := (ENNReal.ofReal_pos.mpr hlam_p_pos).ne'
  have hlam_top : ENNReal.ofReal (lam ^ p) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hΩ_meas : MeasurableSet Ω := (isOpen_grandLevelSet n N f lam).measurableSet
  have hmul : ENNReal.ofReal (lam ^ p) * μ Ω ≤
      ENNReal.ofReal (hardyQuasiNorm n p f ^ p) := by
    calc ENNReal.ofReal (lam ^ p) * μ Ω
        = ∫⁻ _ in Ω, ENNReal.ofReal (lam ^ p) ∂μ := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in Ω, grandMaximalFn n N f x ^ p ∂μ := by
          refine setLIntegral_mono' hΩ_meas fun x hx ↦ ?_
          rw [← ENNReal.ofReal_rpow_of_pos hlam]
          exact ENNReal.rpow_le_rpow (le_of_lt hx) hp0.le
      _ ≤ ∫⁻ x, grandMaximalFn n N f x ^ p ∂μ := setLIntegral_le_lintegral Ω _
      _ = ENNReal.ofReal (hardyQuasiNorm n p f ^ p) := (hardyQuasiNorm_rpow_p hf).symm
  calc μ Ω
      ≤ ENNReal.ofReal (hardyQuasiNorm n p f ^ p) / ENNReal.ofReal (lam ^ p) :=
        (ENNReal.le_div_iff_mul_le (Or.inl hlam_ne0) (Or.inl hlam_top)).mpr
          (mul_comm (μ Ω) _ ▸ hmul)
    _ = ENNReal.ofReal (hardyQuasiNorm n p f ^ p / lam ^ p) :=
        (ENNReal.ofReal_div_of_pos hlam_p_pos).symm

theorem measure_grandLevelSet_lt_top {n : ℕ} {p : ℝ} {f : TemperedDist n}
    (hf : MemHardySpace n p f) {lam : ℝ} (hlam : 0 < lam) :
    HomogeneousGroup.haarMeasure (CRHeisenberg n)
      (grandLevelSet n (hardySchwartzOrder n p) f lam) < ⊤ :=
  (measure_grandLevelSet_le hf hlam).trans_lt ENNReal.ofReal_lt_top

theorem compl_grandLevelSet_nonempty {n : ℕ} {p : ℝ} {f : TemperedDist n}
    (hf : MemHardySpace n p f) {lam : ℝ} (hlam : 0 < lam) :
    (grandLevelSet n (hardySchwartzOrder n p) f lam)ᶜ.Nonempty := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let Ω := grandLevelSet n (hardySchwartzOrder n p) f lam
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hne
  have h1pos : 0 < μ (Metric.ball (1 : CRHeisenberg n) 1) :=
    Metric.isOpen_ball.measure_pos _ ⟨1, Metric.mem_ball_self zero_lt_one⟩
  have h1ne_top : μ (Metric.ball (1 : CRHeisenberg n) 1) ≠ ⊤ :=
    ((measure_mono Metric.ball_subset_closedBall).trans_lt
      (haarMeasure_closedBall_one_pos_and_ne_top n).2.lt_top).ne
  have hfin : μ Ω < ⊤ := measure_grandLevelSet_lt_top hf hlam
  let R : ℝ := max 1 ((μ Ω).toReal / (μ (Metric.ball (1 : CRHeisenberg n) 1)).toReal + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  have hball_le : μ (Metric.ball (1 : CRHeisenberg n) R) ≤ μ Ω := by
    change μ (Metric.ball (1 : CRHeisenberg n) R) ≤
      μ (grandLevelSet n (hardySchwartzOrder n p) f lam)
    rw [hne]; exact measure_mono (Set.subset_univ _)
  rw [haarMeasure_ball (1 : CRHeisenberg n) hR_pos] at hball_le
  have hQ_ge1 : 1 ≤ homogDim n := by rw [homogDim_def]; omega
  have hR_pow : R ≤ R ^ homogDim n := le_self_pow₀ hR_ge1 (by omega)
  have h1toReal_pos : 0 < (μ (Metric.ball (1 : CRHeisenberg n) 1)).toReal :=
    ENNReal.toReal_pos h1pos.ne' h1ne_top
  have hlt : μ Ω < ENNReal.ofReal (R ^ homogDim n) * μ (Metric.ball (1 : CRHeisenberg n) 1) := by
    rw [← ENNReal.ofReal_toReal hfin.ne, ← ENNReal.ofReal_toReal h1ne_top,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr ?_
    have hgt : (μ Ω).toReal / (μ (Metric.ball (1 : CRHeisenberg n) 1)).toReal < R :=
      lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have hgt2 := (div_lt_iff₀ h1toReal_pos).mp (hgt.trans_le hR_pow)
    linarith
  exact not_lt_of_ge hball_le hlt

end GrandLevelSet

/-! ### 2. Conjugation, Smoothness, and Derivative Bounds on $\mathcal{P}_s(\mathbb{H}^n)$ -/

section HomogPolyProps

private lemma euclidCoords_inv {n : ℕ} (u : CRHeisenberg n) :
    euclidCoords n u⁻¹ = -euclidCoords n u := by
  ext i; simp only [euclidCoords_apply, PiLp.neg_apply]
  generalize h : (coordIdxEquiv n).symm i = idx
  have hi := (Equiv.symm_apply_eq _).mp h; subst hi
  rcases idx with (j | j) | ⟨⟩
  · simp [coords_re]
  · simp [coords_im]
  · rw [coords_vert, coords_vert]; rfl

private lemma star_homogMonomial {n : ℕ} (J : HomogMultiIndex n) (p : CRHeisenberg n) :
    star (homogMonomial J p) = homogMonomial ⟨J.anti, J.hol, J.vert⟩ p := by
  simp only [homogMonomial_def, Complex.star_def, map_mul, map_pow, map_prod,
    Complex.conj_conj, Complex.conj_ofReal]
  ring

/-- Complex conjugation preserves $\mathcal{P}_s(\mathbb{H}^n)$. -/
theorem star_mem_homogPolySubmodule {n s : ℕ} {P : CRHeisenberg n → ℂ}
    (hP : P ∈ homogPolySubmodule n s) :
    (fun x ↦ star (P x)) ∈ homogPolySubmodule n s := by
  rw [homogPolySubmodule_def] at hP ⊢
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
  · rintro _ ⟨J, hJ, rfl⟩
    have hfun : (fun x ↦ star (homogMonomial J x)) = homogMonomial ⟨J.anti, J.hol, J.vert⟩ :=
      funext (star_homogMonomial J)
    rw [hfun]
    refine Submodule.subset_span ⟨⟨J.anti, J.hol, J.vert⟩, ?_, rfl⟩
    change (∑ k, J.anti k) + (∑ k, J.hol k) + 2 * J.vert ≤ s
    have hJ' : (∑ k, J.hol k) + (∑ k, J.anti k) + 2 * J.vert ≤ s := hJ
    omega
  · have h0 : (fun x : CRHeisenberg n ↦ star ((0 : CRHeisenberg n → ℂ) x)) = 0 :=
      funext fun _ ↦ by simp
    rw [h0]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    have hfun : (fun p ↦ star ((x + y) p)) = (fun p ↦ star (x p)) + (fun p ↦ star (y p)) :=
      funext fun p ↦ by simp
    rw [hfun]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    have hfun : (fun p ↦ star ((c • x) p)) = star c • (fun p ↦ star (x p)) :=
      funext fun p ↦ by simp
    rw [hfun]; exact Submodule.smul_mem _ (star c) hx

private lemma contDiff_horiz_comp_symm (n : ℕ) (k : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (fun v : Euc n ↦ ((euclidCoords n).symm v).horiz k) := by
  let iRe := coordIdxEquiv n (Sum.inl (Sum.inl k))
  let iIm := coordIdxEquiv n (Sum.inl (Sum.inr k))
  have heq : (fun v : Euc n ↦ ((euclidCoords n).symm v).horiz k) =
      fun v ↦ (Complex.ofRealCLM (EuclideanSpace.proj (𝕜 := ℝ) iRe v)) +
        (Complex.ofRealCLM (EuclideanSpace.proj (𝕜 := ℝ) iIm v)) * Complex.I := by
    funext v
    have hre : (((euclidCoords n).symm v).horiz k).re = v iRe := by
      have := euclidCoords_apply ((euclidCoords n).symm v) iRe
      rw [(euclidCoords n).apply_symm_apply] at this
      rw [this]; exact (coords_re _ _).symm
    have him : (((euclidCoords n).symm v).horiz k).im = v iIm := by
      have := euclidCoords_apply ((euclidCoords n).symm v) iIm
      rw [(euclidCoords n).apply_symm_apply] at this
      rw [this]; exact (coords_im _ _).symm
    apply Complex.ext
    · simpa using hre
    · simpa using him
  rw [heq]
  exact (Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) iRe).contDiff).add
    ((Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) iIm).contDiff).mul
      contDiff_const)

private lemma contDiff_vert_comp_symm (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun v : Euc n ↦ (((euclidCoords n).symm v).vert : ℂ)) := by
  let iV := coordIdxEquiv n (Sum.inr ())
  have heq : (fun v : Euc n ↦ (((euclidCoords n).symm v).vert : ℂ)) =
      fun v ↦ Complex.ofRealCLM (EuclideanSpace.proj (𝕜 := ℝ) iV v) := by
    funext v
    have hv : ((euclidCoords n).symm v).vert = v iV := by
      have := euclidCoords_apply ((euclidCoords n).symm v) iV
      rw [(euclidCoords n).apply_symm_apply] at this
      rw [this]; exact (coords_vert _).symm
    change (((euclidCoords n).symm v).vert : ℂ) = (v iV : ℂ)
    rw [hv]
  rw [heq]
  exact Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) iV).contDiff

/-- Every polynomial $P \in \mathcal{P}_s(\mathbb{H}^n)$ is $C^\infty$ in Euclidean coordinates. -/
theorem contDiff_of_mem_homogPolySubmodule {n s : ℕ} {P : CRHeisenberg n → ℂ}
    (hP : P ∈ homogPolySubmodule n s) :
    ContDiff ℝ (⊤ : ℕ∞) (P ∘ (euclidCoords n).symm) := by
  rw [homogPolySubmodule_def] at hP
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
  · rintro _ ⟨J, _, rfl⟩
    have hfun : homogMonomial J ∘ (euclidCoords n).symm = fun v : Euc n ↦
        (∏ k : Fin n, ((euclidCoords n).symm v).horiz k ^ J.hol k) *
        (∏ k : Fin n, Complex.conjCLE (((euclidCoords n).symm v).horiz k) ^ J.anti k) *
        ((((euclidCoords n).symm v).vert : ℂ) ^ J.vert) :=
      funext fun v ↦ homogMonomial_def J ((euclidCoords n).symm v)
    rw [hfun]
    refine ((contDiff_prod fun k _ ↦ (contDiff_horiz_comp_symm n k).pow _).mul
      (contDiff_prod fun k _ ↦
        (Complex.conjCLE.contDiff.comp (contDiff_horiz_comp_symm n k)).pow _)).mul
      ((contDiff_vert_comp_symm n).pow _)
  · exact contDiff_const
  · intro x y _ _ hx hy; exact hx.add hy
  · intro c x _ hx; exact contDiff_const.mul hx

private lemma finite_homogPolySubmodule (n s : ℕ) :
    Module.Finite ℂ (homogPolySubmodule n s) := by
  rw [homogPolySubmodule_def]
  have hfin : ((fun J : HomogMultiIndex n ↦ homogMonomial J) ''
      {J : HomogMultiIndex n | J.homogDegree ≤ s}).Finite :=
    (finite_homogMultiIndex_le n s).image _
  exact Module.Finite.span_of_finite ℂ hfin

theorem isCompact_koranyiClosedBall (n : ℕ) (R : ℝ) :
    IsCompact {u : CRHeisenberg n | koranyiNorm u ≤ R} := by
  have hclosed : IsClosed {u : CRHeisenberg n | koranyiNorm u ≤ R} := by
    have heq : {u : CRHeisenberg n | koranyiNorm u ≤ R} = Metric.closedBall 1 R := by
      ext u; simp [Metric.mem_closedBall, dist_one_right]
    rw [heq]; exact Metric.isClosed_closedBall
  have hsub : euclidCoords n '' {u : CRHeisenberg n | koranyiNorm u ≤ R} ⊆
      Metric.closedBall (0 : Euc n) ((1 + max R 0) ^ 2) := by
    rintro _ ⟨u, hu, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hu' : koranyiNorm u ≤ max R 0 := le_trans hu (le_max_left R 0)
    exact (norm_euclidCoords_le_sq_one_add_koranyiNorm u).trans
      (pow_le_pow_left₀ (by linarith [koranyiNorm_nonneg u]) (by linarith) 2)
  have hcomp : IsCompact (euclidCoords n '' {u : CRHeisenberg n | koranyiNorm u ≤ R}) :=
    (isCompact_closedBall (0 : Euc n) _).of_isClosed_subset
      ((euclidCoords n).isClosedMap _ hclosed) hsub
  simpa [Set.preimage_image_eq _ (euclidCoords n).injective] using
    hcomp.image (euclidCoords n).symm.continuous

private lemma homogPoly_eq_zero_of_eq_zero_on_closedBall {n s : ℕ} {P : CRHeisenberg n → ℂ}
    (hP : P ∈ homogPolySubmodule n s)
    (hzero : ∀ u : CRHeisenberg n, koranyiNorm u ≤ 2 → P u = 0) : P = 0 := by
  funext x
  let C₀ : ℝ := max 2 (koranyiNorm x)
  obtain ⟨A₁, _, hA₁, _, hequiv⟩ :=
    uniform_weighted_l2_norm_equiv_homogPoly n s (c := 1) (C₀ := C₀) zero_lt_one
      (le_trans (by norm_num) (le_max_left 2 (koranyiNorm x)))
  let w : CRHeisenberg n → ℝ := (Metric.ball (1 : CRHeisenberg n) 1).indicator (fun _ ↦ 1)
  have hw_meas : Measurable w := measurable_const.indicator Metric.isOpen_ball.measurableSet
  have hw_bnd : ∀ y, 0 ≤ w y ∧ w y ≤ 1 := fun y ↦ by
    by_cases hy : y ∈ Metric.ball (1 : CRHeisenberg n) 1 <;> simp [w, hy]
  have hw_supp : ∀ y, C₀ < koranyiNorm y → w y = 0 := fun y hy ↦ by
    have hnot : y ∉ Metric.ball (1 : CRHeisenberg n) 1 := by
      simp only [Metric.mem_ball, dist_one_right, not_lt]
      linarith [le_max_left 2 (koranyiNorm x)]
    simp [w, hnot]
  have hw_low : ∀ y, koranyiNorm y < 1 → (1 : ℝ) ≤ w y := fun y hy ↦ by
    have hmem : y ∈ Metric.ball (1 : CRHeisenberg n) 1 := by
      simpa [Metric.mem_ball, dist_one_right] using hy
    simp [w, hmem]
  have hle := (hequiv w hw_meas hw_bnd hw_supp hw_low P hP).1 x (le_max_right 2 _)
  have hint0 : ∫ y : CRHeisenberg n, ‖P y‖ ^ 2 * w y
      ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) = 0 := by
    refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
    dsimp only
    by_cases hy : koranyiNorm y < 1
    · rw [Pi.zero_apply, hzero y (by linarith), norm_zero]; ring
    · have hnot : y ∉ Metric.ball (1 : CRHeisenberg n) 1 := by
        simpa [Metric.mem_ball, CRHeisenberg.dist_one_right] using hy
      simp [w, hnot]
  rw [hint0, Real.sqrt_zero, mul_zero] at hle
  exact norm_le_zero_iff.mp hle

private lemma iteratedFDeriv_zero_apply {n : ℕ} (k : ℕ) (v : Euc n) :
    iteratedFDeriv ℝ k (fun _ : Euc n ↦ (0 : ℂ)) v = 0 := by
  cases k with
  | zero => ext _; simp
  | succ k => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply]

private lemma exists_homogPoly_deriv_bound_of_sup_ball (n s N : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ P ∈ homogPolySubmodule n s, ∀ k : ℕ, k ≤ N →
        ∀ u : CRHeisenberg n, koranyiNorm u ≤ 2 →
          ‖iteratedFDeriv ℝ k (P ∘ (euclidCoords n).symm) (euclidCoords n u)‖ ≤
            C * sSup ((fun y ↦ ‖P y‖) '' {y : CRHeisenberg n | koranyiNorm y ≤ 2}) := by
  have : Module.Finite ℂ (homogPolySubmodule n s) := finite_homogPolySubmodule n s
  let B₂ : Set (CRHeisenberg n) := {y : CRHeisenberg n | koranyiNorm y ≤ 2}
  have hB₂_comp : IsCompact B₂ := isCompact_koranyiClosedBall n 2
  have hB₂_ne : B₂.Nonempty := ⟨1, by change koranyiNorm (1 : CRHeisenberg n) ≤ 2; simp⟩
  let b := Module.finBasis ℂ (homogPolySubmodule n s)
  let ι := Fin (Module.finrank ℂ (homogPolySubmodule n s))
  -- Bound derivatives of each basis polynomial on `B₂`.
  have hbasis_bnd : ∀ (j : ι) (k : ℕ), ∃ M : ℝ, 0 ≤ M ∧
      ∀ u ∈ B₂, ‖iteratedFDeriv ℝ k (((b j : homogPolySubmodule n s).1) ∘
        (euclidCoords n).symm) (euclidCoords n u)‖ ≤ M := fun j k ↦ by
    have hcont : Continuous fun u : CRHeisenberg n ↦
        ‖iteratedFDeriv ℝ k (((b j : homogPolySubmodule n s).1) ∘
          (euclidCoords n).symm) (euclidCoords n u)‖ :=
      ((((contDiff_of_mem_homogPolySubmodule (b j).2).continuous_iteratedFDeriv
        (m := k) (by simp)).comp (euclidCoords n).continuous).norm)
    obtain ⟨u₀, _, hu₀⟩ := hB₂_comp.exists_isMaxOn hB₂_ne hcont.continuousOn
    exact ⟨_, norm_nonneg _, fun u hu ↦ hu₀ hu⟩
  choose Mbasis hMbasis_nn hMbasis using hbasis_bnd
  let Mmax : ℝ := 1 + ∑ j : ι, ∑ k ∈ Finset.range (N + 1), Mbasis j k
  have hMmax_pos : 0 < Mmax := by
    dsimp [Mmax]
    have hsum_nn : 0 ≤ ∑ j : ι, ∑ k ∈ Finset.range (N + 1), Mbasis j k :=
      Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ hMbasis_nn j k
    linarith
  -- Compare coordinate `ℓ¹` norm with `sup_{B₂} ‖P‖` on the unit sphere `{c | ∑ ‖c j‖ = 1}`.
  let evalC : (ι → ℂ) → (CRHeisenberg n → ℂ) :=
    fun c y ↦ ∑ j : ι, c j * (b j : homogPolySubmodule n s).1 y
  have hevalC_mem : ∀ c : ι → ℂ, evalC c ∈ homogPolySubmodule n s := fun c ↦ by
    have : evalC c =
        ((∑ j : ι, c j • b j : homogPolySubmodule n s) : CRHeisenberg n → ℂ) := by
      funext y; simp [evalC, Finset.sum_apply]
    rw [this]; exact (∑ j : ι, c j • b j).2
  have hbasis_sup : ∀ j : ι, ∃ K : ℝ, 0 ≤ K ∧
      ∀ u ∈ B₂, ‖(b j : homogPolySubmodule n s).1 u‖ ≤ K := fun j ↦ by
    obtain ⟨u₀, _, hu₀⟩ := hB₂_comp.exists_isMaxOn hB₂_ne
      ((continuous_of_mem_homogPolySubmodule (b j).2).norm).continuousOn
    exact ⟨_, norm_nonneg _, fun u hu ↦ hu₀ hu⟩
  choose Kbasis hKbasis_nn hKbasis using hbasis_sup
  let Ksum : ℝ := 1 + ∑ j : ι, Kbasis j
  have hKsum_pos : 0 < Ksum := by
    have : 0 ≤ ∑ j : ι, Kbasis j := Finset.sum_nonneg fun j _ ↦ hKbasis_nn j
    linarith
  let supNorm : (ι → ℂ) → ℝ := fun c ↦ sSup ((fun y ↦ ‖evalC c y‖) '' B₂)
  have hsupNorm_bdd : ∀ c : ι → ℂ, BddAbove ((fun y ↦ ‖evalC c y‖) '' B₂) := fun c ↦
    (hB₂_comp.image (continuous_of_mem_homogPolySubmodule (hevalC_mem c)).norm).bddAbove
  have hsupNorm_le : ∀ c₁ c₂ : ι → ℂ, |supNorm c₁ - supNorm c₂| ≤
      Ksum * ∑ j : ι, ‖c₁ j - c₂ j‖ := by
    have hsub : ∀ c₁ c₂ : ι → ℂ,
        supNorm c₁ - supNorm c₂ ≤ Ksum * ∑ j : ι, ‖c₁ j - c₂ j‖ := by
      intro c₁ c₂
      rw [sub_le_iff_le_add]
      refine csSup_le (hB₂_ne.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      have hdiff : ‖evalC c₁ y - evalC c₂ y‖ ≤ Ksum * ∑ j : ι, ‖c₁ j - c₂ j‖ := by
        have h1 : evalC c₁ y - evalC c₂ y =
            ∑ j : ι, (c₁ j - c₂ j) * (b j : homogPolySubmodule n s).1 y := by
          simp only [evalC, ← Finset.sum_sub_distrib, sub_mul]
        rw [h1]
        calc ‖∑ j : ι, (c₁ j - c₂ j) * (b j : homogPolySubmodule n s).1 y‖
            ≤ ∑ j : ι, ‖(c₁ j - c₂ j) * (b j : homogPolySubmodule n s).1 y‖ :=
              norm_sum_le _ _
          _ ≤ ∑ j : ι, ‖c₁ j - c₂ j‖ * Ksum := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [norm_mul]
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              have hj : Kbasis j ≤ ∑ i : ι, Kbasis i :=
                Finset.single_le_sum (fun i _ ↦ hKbasis_nn i) (Finset.mem_univ j)
              linarith [hKbasis j y hy]
          _ = Ksum * ∑ j : ι, ‖c₁ j - c₂ j‖ := by rw [← Finset.sum_mul, mul_comm]
      have htri : ‖evalC c₁ y‖ ≤ ‖evalC c₁ y - evalC c₂ y‖ + ‖evalC c₂ y‖ := by
        simpa [sub_add_cancel] using norm_add_le (evalC c₁ y - evalC c₂ y) (evalC c₂ y)
      have hle2 : ‖evalC c₂ y‖ ≤ supNorm c₂ :=
        le_csSup (hsupNorm_bdd c₂) ⟨y, hy, rfl⟩
      linarith
    intro c₁ c₂
    rw [abs_le]
    refine ⟨?_, hsub c₁ c₂⟩
    have h2 := hsub c₂ c₁
    have hsym : ∑ j : ι, ‖c₂ j - c₁ j‖ = ∑ j : ι, ‖c₁ j - c₂ j‖ :=
      Finset.sum_congr rfl fun j _ ↦ norm_sub_rev _ _
    rw [hsym] at h2
    linarith
  have hsupNorm_cont : Continuous supNorm := by
    rw [Metric.continuous_iff]
    intro c ε hε
    let d : ℝ := (Fintype.card ι : ℝ) + 1
    have hd_pos : 0 < d := by positivity
    refine ⟨ε / (Ksum * d), by positivity, fun c' hc' ↦ ?_⟩
    rw [Real.dist_eq]
    have hsum_le : ∑ j : ι, ‖c' j - c j‖ ≤ (Fintype.card ι : ℝ) * dist c' c := by
      calc ∑ j : ι, ‖c' j - c j‖
          ≤ ∑ _j : ι, dist c' c := Finset.sum_le_sum fun j _ ↦ by
            rw [← dist_eq_norm]; exact dist_le_pi_dist c' c j
        _ = (Fintype.card ι : ℝ) * dist c' c := by simp
    have hlt : Ksum * ∑ j : ι, ‖c' j - c j‖ < ε := by
      calc Ksum * ∑ j : ι, ‖c' j - c j‖
          ≤ Ksum * ((Fintype.card ι : ℝ) * dist c' c) :=
            mul_le_mul_of_nonneg_left hsum_le hKsum_pos.le
        _ ≤ Ksum * (d * dist c' c) := by
            gcongr; linarith
        _ < Ksum * (d * (ε / (Ksum * d))) := by
            gcongr
        _ = ε := by field_simp [hKsum_pos.ne', hd_pos.ne']
    exact (hsupNorm_le c' c).trans_lt hlt
  -- Obtain positive lower bound `δ` of `supNorm` on the compact sphere `{c | ∑ ‖c j‖ = 1}`.
  let S : Set (ι → ℂ) := {c : ι → ℂ | ∑ j : ι, ‖c j‖ = 1}
  have hS_comp : IsCompact S := by
    have hclosed : IsClosed S :=
      isClosed_eq (by fun_prop) continuous_const
    refine (isCompact_closedBall (0 : ι → ℂ) 1).of_isClosed_subset hclosed fun c hc ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    have h1 : ‖c j‖ ≤ ∑ i : ι, ‖c i‖ :=
      Finset.single_le_sum (fun i _ ↦ norm_nonneg (c i)) (Finset.mem_univ j)
    linarith [show ∑ i : ι, ‖c i‖ = 1 from hc]
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ c : ι → ℂ, δ * ∑ j : ι, ‖c j‖ ≤ supNorm c := by
    by_cases hSne : S.Nonempty
    · obtain ⟨c₀, hc₀_mem, hc₀_min⟩ :=
        hS_comp.exists_isMinOn hSne hsupNorm_cont.continuousOn
      have hpos : 0 < supNorm c₀ := by
        have h1mem : (1 : CRHeisenberg n) ∈ B₂ := by
          change koranyiNorm (1 : CRHeisenberg n) ≤ 2; simp
        have hnn : 0 ≤ supNorm c₀ :=
          le_trans (norm_nonneg _) (le_csSup (hsupNorm_bdd c₀) ⟨1, h1mem, rfl⟩)
        refine lt_of_le_of_ne hnn fun h0 ↦ ?_
        have hzero : ∀ y ∈ B₂, evalC c₀ y = 0 := fun y hy ↦ by
          have hle : ‖evalC c₀ y‖ ≤ supNorm c₀ :=
            le_csSup (hsupNorm_bdd c₀) ⟨y, hy, rfl⟩
          rw [← h0] at hle; exact norm_le_zero_iff.mp hle
        have heval0 : evalC c₀ = 0 :=
          homogPoly_eq_zero_of_eq_zero_on_closedBall (hevalC_mem c₀) hzero
        have hlin : (∑ j : ι, c₀ j • b j : homogPolySubmodule n s) = 0 := by
          ext y
          have hy := congrFun heval0 y
          simpa [evalC, Finset.sum_apply] using hy
        have hc₀_zero : ∀ j : ι, c₀ j = 0 := fun j ↦ by
          have h := congrArg (b.repr · j) hlin
          simpa [map_sum, map_smul, Module.Basis.repr_self, Finsupp.single_apply] using h
        have hsum0 : ∑ j : ι, ‖c₀ j‖ = 0 := by simp [hc₀_zero]
        have hsum1 : ∑ j : ι, ‖c₀ j‖ = 1 := hc₀_mem
        linarith
      refine ⟨supNorm c₀, hpos, fun c ↦ ?_⟩
      by_cases hsum0 : ∑ j : ι, ‖c j‖ = 0
      · rw [hsum0, mul_zero]
        exact le_trans (norm_nonneg _) (le_csSup (hsupNorm_bdd c)
          ⟨1, by change koranyiNorm (1 : CRHeisenberg n) ≤ 2; simp, rfl⟩)
      · have hsum_pos : 0 < ∑ j : ι, ‖c j‖ :=
          lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Ne.symm hsum0)
        let r := ∑ j : ι, ‖c j‖
        have hr_pos : 0 < r := hsum_pos
        let c' : ι → ℂ := fun j ↦ ((r⁻¹ : ℝ) : ℂ) * c j
        have hc'_mem : c' ∈ S := by
          change ∑ j : ι, ‖((r⁻¹ : ℝ) : ℂ) * c j‖ = 1
          simp_rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
          rw [← Finset.mul_sum, inv_mul_cancel₀ hr_pos.ne']
        have hmin : supNorm c₀ ≤ supNorm c' := hc₀_min hc'_mem
        have hscale : supNorm c' = r⁻¹ * supNorm c := by
          have hne_im : ((fun y ↦ ‖evalC c y‖) '' B₂).Nonempty := hB₂_ne.image _
          refine le_antisymm ?_ ?_
          · refine csSup_le (hB₂_ne.image _) ?_
            rintro _ ⟨y, hy, rfl⟩
            dsimp only
            have heq : evalC c' y = ((r⁻¹ : ℝ) : ℂ) * evalC c y := by
              simp only [evalC, c', Finset.mul_sum, mul_assoc]
            rw [heq, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
            exact mul_le_mul_of_nonneg_left (le_csSup (hsupNorm_bdd c) ⟨y, hy, rfl⟩)
              (inv_nonneg.mpr hr_pos.le)
          · rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ hr_pos]
            refine csSup_le hne_im ?_
            rintro _ ⟨y, hy, rfl⟩
            have heq : ‖evalC c' y‖ = r⁻¹ * ‖evalC c y‖ := by
              have : evalC c' y = ((r⁻¹ : ℝ) : ℂ) * evalC c y := by
                simp only [evalC, c', Finset.mul_sum, mul_assoc]
              rw [this, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
            have hle : ‖evalC c' y‖ ≤ supNorm c' :=
              le_csSup (hsupNorm_bdd c') ⟨y, hy, rfl⟩
            rw [heq] at hle
            have := mul_le_mul_of_nonneg_right hle hr_pos.le
            rwa [mul_comm r⁻¹, mul_assoc, inv_mul_cancel₀ hr_pos.ne', mul_one] at this
        rw [hscale] at hmin
        have := mul_le_mul_of_nonneg_right hmin hr_pos.le
        rwa [inv_mul_eq_div, div_mul_cancel₀ _ hr_pos.ne'] at this
    · refine ⟨1, zero_lt_one, fun c ↦ ?_⟩
      have hcard0 : IsEmpty ι := by
        by_contra hne_i
        rw [not_isEmpty_iff] at hne_i
        obtain ⟨j₀⟩ := hne_i
        refine hSne ⟨Pi.single (M := fun _ : ι ↦ ℂ) j₀ (1 : ℂ), ?_⟩
        change ∑ j : ι, ‖Pi.single (M := fun _ : ι ↦ ℂ) j₀ (1 : ℂ) j‖ = 1
        simp [Pi.single_apply, apply_ite]
      have hsum0 : ∑ j : ι, ‖c j‖ = 0 := by simp
      rw [hsum0, mul_zero]
      exact le_trans (norm_nonneg _) (le_csSup (hsupNorm_bdd c)
        ⟨1, by change koranyiNorm (1 : CRHeisenberg n) ≤ 2; simp, rfl⟩)
  obtain ⟨δ, hδ_pos, hδ⟩ := hδ_ex
  refine ⟨Mmax / δ, by positivity, fun P hP k hk u hu ↦ ?_⟩
  let c : ι → ℂ := fun j ↦ b.repr ⟨P, hP⟩ j
  have hP_eq : P = evalC c := by
    funext y
    have hy : (∑ x : ι, b.repr ⟨P, hP⟩ x • b x : homogPolySubmodule n s).1 y = P y :=
      congrArg (fun f : homogPolySubmodule n s ↦ f.1 y) (b.sum_repr ⟨P, hP⟩)
    rw [← hy]
    simp only [evalC, c, Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
  have hcomp_eq : P ∘ (euclidCoords n).symm =
      ∑ j : ι, (fun v : Euc n ↦ c j • ((b j : homogPolySubmodule n s).1 ∘
        (euclidCoords n).symm) v) := by
    funext v; rw [hP_eq]; simp [evalC, Finset.sum_apply]
  have hderiv_eq : iteratedFDeriv ℝ k (P ∘ (euclidCoords n).symm) (euclidCoords n u) =
      ∑ j : ι, c j • iteratedFDeriv ℝ k (((b j : homogPolySubmodule n s).1) ∘
        (euclidCoords n).symm) (euclidCoords n u) := by
    rw [hcomp_eq]
    have hsmul_cd : ∀ j : ι, ContDiffAt ℝ k (fun v : Euc n ↦ c j •
        ((b j : homogPolySubmodule n s).1 ∘ (euclidCoords n).symm) v) (euclidCoords n u) :=
      fun j ↦ ((contDiff_const (c := c j)).smul
        (contDiff_of_mem_homogPolySubmodule (b j).2)).contDiffAt.of_le (by simp)
    have hsum_step : ∀ F : Finset ι,
        iteratedFDeriv ℝ k (∑ j ∈ F, fun v : Euc n ↦ c j •
          ((b j : homogPolySubmodule n s).1 ∘ (euclidCoords n).symm) v) (euclidCoords n u) =
        ∑ j ∈ F, iteratedFDeriv ℝ k (fun v : Euc n ↦ c j •
          ((b j : homogPolySubmodule n s).1 ∘ (euclidCoords n).symm) v) (euclidCoords n u) := by
      intro F
      induction F using Finset.induction_on with
      | empty =>
          have h0 : (∑ j ∈ (∅ : Finset ι), fun v : Euc n ↦ c j •
              ((b j : homogPolySubmodule n s).1 ∘ (euclidCoords n).symm) v) =
              (fun _ : Euc n ↦ (0 : ℂ)) := by funext v; simp
          rw [h0, iteratedFDeriv_zero_apply, Finset.sum_empty]
      | insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          have ht_cd : ContDiffAt ℝ k (∑ j ∈ t, fun v : Euc n ↦ c j •
              ((b j : homogPolySubmodule n s).1 ∘ (euclidCoords n).symm) v)
              (euclidCoords n u) := by
            clear ih ha
            induction t using Finset.induction_on with
            | empty =>
                have : (∑ j ∈ (∅ : Finset ι), fun v : Euc n ↦ c j •
                    ((b j : homogPolySubmodule n s).1 ∘ (euclidCoords n).symm) v) = 0 := by simp
                rw [this]; exact contDiffAt_const
            | insert x s' hx ih' =>
                rw [Finset.sum_insert hx]
                exact (hsmul_cd x).add ih'
          rw [iteratedFDeriv_add_apply (hsmul_cd a) ht_cd, ih]
    rw [hsum_step Finset.univ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcdj : ContDiffAt ℝ k (((b j : homogPolySubmodule n s).1) ∘ (euclidCoords n).symm)
        (euclidCoords n u) :=
      (contDiff_of_mem_homogPolySubmodule (b j).2).contDiffAt.of_le (by simp)
    exact iteratedFDeriv_const_smul_apply (a := c j) hcdj
  rw [hderiv_eq]
  have hnorm_le : ‖∑ j : ι, c j • iteratedFDeriv ℝ k (((b j : homogPolySubmodule n s).1) ∘
        (euclidCoords n).symm) (euclidCoords n u)‖ ≤ Mmax * ∑ j : ι, ‖c j‖ := by
    calc ‖∑ j : ι, c j • iteratedFDeriv ℝ k (((b j : homogPolySubmodule n s).1) ∘
            (euclidCoords n).symm) (euclidCoords n u)‖
        ≤ ∑ j : ι, ‖c j • iteratedFDeriv ℝ k (((b j : homogPolySubmodule n s).1) ∘
            (euclidCoords n).symm) (euclidCoords n u)‖ := norm_sum_le _ _
      _ ≤ ∑ j : ι, ‖c j‖ * Mmax := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_smul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have hjk : Mbasis j k ≤ ∑ j' : ι, ∑ k' ∈ Finset.range (N + 1), Mbasis j' k' := by
            have h1 : Mbasis j k ≤ ∑ k' ∈ Finset.range (N + 1), Mbasis j k' :=
              Finset.single_le_sum (fun k' _ ↦ hMbasis_nn j k')
                (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
            have h2 : ∑ k' ∈ Finset.range (N + 1), Mbasis j k' ≤
                ∑ j' : ι, ∑ k' ∈ Finset.range (N + 1), Mbasis j' k' :=
              Finset.single_le_sum (fun j' _ ↦ Finset.sum_nonneg fun k' _ ↦ hMbasis_nn j' k')
                (Finset.mem_univ j)
            exact h1.trans h2
          linarith [hMbasis j k u hu]
      _ = Mmax * ∑ j : ι, ‖c j‖ := by rw [← Finset.sum_mul, mul_comm]
  have hδc : ∑ j : ι, ‖c j‖ ≤ supNorm c / δ :=
    (le_div_iff₀ hδ_pos).mpr (by linarith [hδ c])
  have hsup_eq : supNorm c = sSup ((fun y ↦ ‖P y‖) '' B₂) := by
    simp only [supNorm, ← hP_eq]
  calc ‖∑ j : ι, c j • iteratedFDeriv ℝ k (((b j : homogPolySubmodule n s).1) ∘
          (euclidCoords n).symm) (euclidCoords n u)‖
      ≤ Mmax * ∑ j : ι, ‖c j‖ := hnorm_le
    _ ≤ Mmax * (supNorm c / δ) := mul_le_mul_of_nonneg_left hδc hMmax_pos.le
    _ = (Mmax / δ) * sSup ((fun y ↦ ‖P y‖) '' B₂) := by rw [hsup_eq]; ring

/-- Uniform derivative-to-$L^2(\tilde\eta_i)$ bound on $\mathcal{P}_s(\mathbb{H}^n)$:
every Euclidean derivative of order $k \le N$ of $P \in \mathcal{P}_s(\mathbb{H}^n)$ on
$\overline{B}(1, 2)$ is uniformly bounded by $C(n, s, N)\,\|P\|_{L^2(\tilde\eta_i\,dV)}$. -/
theorem exists_homogPoly_deriv_bound_of_weighted_l2 (n s N : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Set (CRHeisenberg n)} (W : WhitneyCover n Ω) (i : W.idx)
        (P : CRHeisenberg n → ℂ), P ∈ homogPolySubmodule n s →
        ∀ k : ℕ, k ≤ N → ∀ u : CRHeisenberg n, koranyiNorm u ≤ 2 →
          ‖iteratedFDeriv ℝ k (P ∘ (euclidCoords n).symm) (euclidCoords n u)‖ ≤
            C * Real.sqrt (∫ y : CRHeisenberg n, ‖P y‖ ^ 2 * W.rescaledPou i y
              ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) := by
  obtain ⟨C₁, hC₁, hderiv⟩ := exists_homogPoly_deriv_bound_of_sup_ball n s N
  let c0 : ℝ := (whitneyOverlapBound n : ℝ)⁻¹
  have hc0 : 0 < c0 := inv_pos.mpr (Nat.cast_pos.mpr (whitneyOverlapBound_pos n))
  obtain ⟨A₁, _, hA₁, _, hequiv⟩ :=
    uniform_weighted_l2_norm_equiv_homogPoly n s (c := c0) (C₀ := 2) hc0 (by norm_num)
  refine ⟨C₁ * A₁, mul_pos hC₁ hA₁, fun {Ω} W i P hP k hk u hu ↦ ?_⟩
  have hpt := (hequiv (W.rescaledPou i) (W.measurable_rescaledPou i) (W.rescaledPou_bounds i)
    (fun y hy ↦ W.rescaledPou_eq_zero_of_two_lt i hy)
    (fun y hy ↦ W.rescaledPou_ge_of_lt_one i hy) P hP).1
  have hsup_le : sSup ((fun y ↦ ‖P y‖) '' {y : CRHeisenberg n | koranyiNorm y ≤ 2}) ≤
      A₁ * Real.sqrt (∫ y : CRHeisenberg n, ‖P y‖ ^ 2 * W.rescaledPou i y
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) := by
    refine csSup_le ⟨‖P 1‖, 1,
      by change koranyiNorm (1 : CRHeisenberg n) ≤ 2; simp, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hpt y hy
  calc ‖iteratedFDeriv ℝ k (P ∘ (euclidCoords n).symm) (euclidCoords n u)‖
      ≤ C₁ * sSup ((fun y ↦ ‖P y‖) '' {y : CRHeisenberg n | koranyiNorm y ≤ 2}) :=
        hderiv P hP k hk u hu
    _ ≤ C₁ * (A₁ * Real.sqrt (∫ y : CRHeisenberg n, ‖P y‖ ^ 2 * W.rescaledPou i y
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n))) :=
        mul_le_mul_of_nonneg_left hsup_le hC₁.le
    _ = (C₁ * A₁) * Real.sqrt (∫ y : CRHeisenberg n, ‖P y‖ ^ 2 * W.rescaledPou i y
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) := by ring

/-- Bundle $Q \cdot \eta_i$ as a Schwartz function for smooth $Q : \mathbb{H}^n \to \mathbb{C}$. -/
def schwartzMulPou {n : ℕ} {Ω : Set (CRHeisenberg n)} (W : WhitneyCover n Ω) (i : W.idx)
    (Q : CRHeisenberg n → ℂ) (hQ : ContDiff ℝ (⊤ : ℕ∞) (Q ∘ (euclidCoords n).symm)) :
    SchwartzSpace n :=
  schwartzOfContDiffCompact (fun x ↦ Q x * (W.pou i x : ℂ))
    (hQ.mul (Complex.ofRealCLM.contDiff.comp (W.contDiff_pou i)))
    (by
      have hsupp_pou : HasCompactSupport (W.pou i ∘ (euclidCoords n).symm) := by
        let R := (1 + koranyiNorm (W.center i) + 2 * W.radius i) ^ 2
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall (0 : Euc n) R) ?_
        intro v hv
        rw [Function.mem_support, Function.comp_apply] at hv
        rw [Metric.mem_closedBall, dist_zero_right]
        let x := (euclidCoords n).symm v
        have hx_ball : x ∈ Metric.ball (W.center i) (2 * W.radius i) := by
          by_contra hnot
          exact hv (W.pou_eq_zero_of_notMem i hnot)
        have hdist : dist x (W.center i) < 2 * W.radius i := Metric.mem_ball.mp hx_ball
        have hKx : koranyiNorm x ≤ koranyiNorm (W.center i) + 2 * W.radius i := by
          rw [dist_comm, dist_def] at hdist
          calc koranyiNorm x = koranyiNorm (W.center i * ((W.center i)⁻¹ * x)) := by simp
            _ ≤ koranyiNorm (W.center i) + koranyiNorm ((W.center i)⁻¹ * x) :=
                koranyiNorm_mul_le _ _
            _ ≤ koranyiNorm (W.center i) + 2 * W.radius i := by linarith
        have hv_eq : v = euclidCoords n x := ((euclidCoords n).apply_symm_apply v).symm
        rw [hv_eq]
        exact (norm_euclidCoords_le_sq_one_add_koranyiNorm x).trans
          (pow_le_pow_left₀ (by linarith [koranyiNorm_nonneg x]) (by linarith) 2)
      have hsupp_c : HasCompactSupport
          (fun v : Euc n ↦ ((W.pou i ∘ (euclidCoords n).symm) v : ℂ)) :=
        hsupp_pou.comp_left Complex.ofReal_zero
      exact hsupp_c.mul_left)

theorem schwartzEval_schwartzMulPou {n : ℕ} {Ω : Set (CRHeisenberg n)} (W : WhitneyCover n Ω)
    (i : W.idx) (Q : CRHeisenberg n → ℂ)
    (hQ : ContDiff ℝ (⊤ : ℕ∞) (Q ∘ (euclidCoords n).symm))
    (x : CRHeisenberg n) :
    schwartzEval (schwartzMulPou W i Q hQ) x = Q x * (W.pou i x : ℂ) :=
  schwartzEval_schwartzOfContDiffCompact _ _ _ x

end HomogPolyProps

/-! ### 3. Weighted $L^2(\eta_i\,dV)$ Riesz Representation on $\mathcal{P}_s(\mathbb{H}^n)$ -/

section WeightedL2Riesz

private lemma integral_pou_change_of_vars {n : ℕ} {Ω : Set (CRHeisenberg n)}
    (W : WhitneyCover n Ω) (i : W.idx) (F : CRHeisenberg n → ℝ) :
    ∫ x : CRHeisenberg n, F x * W.pou i x
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) =
      W.radius i ^ homogDim n *
        ∫ u : CRHeisenberg n, F (W.center i * dilation (W.radius i) u) * W.rescaledPou i u
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let r := W.radius i
  have hr : 0 < r := W.radius_pos i
  rw [← integral_mul_left_eq_self (μ := μ) (fun x ↦ F x * W.pou i x) (W.center i)]
  have hdil := HomogeneousGroup.integral_comp_dilation (G := CRHeisenberg n) hr
    (fun y ↦ F (W.center i * y) * W.pou i (W.center i * y))
  simp_rw [homogeneousGroup_dilation_eq hr.le, homDim_eq, smul_eq_mul] at hdil
  have hinv : r ^ (homogDim n : ℝ) * r ^ (-(homogDim n : ℝ)) = 1 := by
    rw [← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero]
  have h1 : ∫ y, F (W.center i * y) * W.pou i (W.center i * y) ∂μ =
      r ^ homogDim n * ∫ u, F (W.center i * dilation r u) * W.rescaledPou i u ∂μ := by
    have h2 := congrArg (r ^ (homogDim n : ℝ) * ·) hdil
    rw [← mul_assoc, hinv, one_mul, Real.rpow_natCast] at h2
    exact h2.symm.trans (by
      congr 1
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      dsimp only
      rw [W.rescaledPou_def])
  exact h1

/-- Uniform $L^\infty(\overline{B}(x_i, 2 r_i))$ bound in terms of the weighted $L^2(\eta_i\,dV)$
norm on $\mathcal{P}_s(\mathbb{H}^n)$. -/
theorem exists_norm_le_of_weighted_l2_pou (n s : ℕ) :
    ∃ A : ℝ, 0 < A ∧
      ∀ {Ω : Set (CRHeisenberg n)} (W : WhitneyCover n Ω) (i : W.idx)
        (P : CRHeisenberg n → ℂ), P ∈ homogPolySubmodule n s →
        ∀ x : CRHeisenberg n, dist x (W.center i) ≤ 2 * W.radius i →
          ‖P x‖ ≤ A * (W.radius i) ^ (-(homogDim n : ℝ) / 2) *
            Real.sqrt (∫ y : CRHeisenberg n, ‖P y‖ ^ 2 * W.pou i y
              ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) := by
  let c0 : ℝ := (whitneyOverlapBound n : ℝ)⁻¹
  have hc0 : 0 < c0 := inv_pos.mpr (Nat.cast_pos.mpr (whitneyOverlapBound_pos n))
  obtain ⟨A₁, _, hA₁, _, hequiv⟩ :=
    uniform_weighted_l2_norm_equiv_homogPoly n s (c := c0) (C₀ := 2) hc0 (by norm_num)
  refine ⟨A₁, hA₁, fun {Ω} W i P hP x hx ↦ ?_⟩
  let r := W.radius i
  have hr : 0 < r := W.radius_pos i
  let P₀ : CRHeisenberg n → ℂ := fun u ↦ P (W.center i * dilation r u)
  have hP₀ : P₀ ∈ homogPolySubmodule n s :=
    dilation_mem_homogPolySubmodule (leftTranslate_mem_homogPolySubmodule hP (W.center i)) r
  let u : CRHeisenberg n := dilation r⁻¹ ((W.center i)⁻¹ * x)
  have hu_eq : W.center i * dilation r u = x := by
    simp only [u, dilation_dilation, mul_inv_cancel₀ hr.ne', dilation_one, MonoidHom.id_apply,
      mul_inv_cancel_left]
  have hu_norm : koranyiNorm u ≤ 2 := by
    rw [koranyiNorm_dilation, abs_of_pos (inv_pos.mpr hr)]
    have hdist : koranyiNorm ((W.center i)⁻¹ * x) ≤ 2 * r := by
      rwa [dist_comm, dist_def] at hx
    calc r⁻¹ * koranyiNorm ((W.center i)⁻¹ * x)
        ≤ r⁻¹ * (2 * r) := mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr hr.le)
      _ = 2 := by field_simp [hr.ne']
  have hle := (hequiv (W.rescaledPou i) (W.measurable_rescaledPou i) (W.rescaledPou_bounds i)
    (fun y hy ↦ W.rescaledPou_eq_zero_of_two_lt i hy)
    (fun y hy ↦ W.rescaledPou_ge_of_lt_one i hy) P₀ hP₀).1 u hu_norm
  have hcov := integral_pou_change_of_vars W i (fun y ↦ ‖P y‖ ^ 2)
  have hsqrt : Real.sqrt (∫ y : CRHeisenberg n, ‖P₀ y‖ ^ 2 * W.rescaledPou i y
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) =
      r ^ (-(homogDim n : ℝ) / 2) *
        Real.sqrt (∫ y : CRHeisenberg n, ‖P y‖ ^ 2 * W.pou i y
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) := by
    rw [hcov, Real.sqrt_mul (pow_nonneg hr.le _), ← mul_assoc]
    have hr_sq : r ^ (-(homogDim n : ℝ) / 2) * Real.sqrt (r ^ homogDim n) = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast r (homogDim n), ← Real.rpow_mul hr.le,
        ← Real.rpow_add hr]
      have h0 : -(homogDim n : ℝ) / 2 + (homogDim n : ℝ) * (1 / 2) = 0 := by ring
      rw [h0, Real.rpow_zero]
    rw [hr_sq, one_mul]
  have hPx : P x = P₀ u := by simp [P₀, hu_eq]
  rw [← hPx, hsqrt] at hle
  linarith [mul_assoc A₁ (r ^ (-(homogDim n : ℝ) / 2))
    (Real.sqrt (∫ y, ‖P y‖ ^ 2 * W.pou i y ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)))]

/-- Continuity of a Whitney partition-of-unity function `W.pou i`. -/
theorem continuous_pou {n : ℕ} {Ω : Set (CRHeisenberg n)} (W : WhitneyCover n Ω) (i : W.idx) :
    Continuous (W.pou i) := by
  have hfun : W.pou i = (W.pou i ∘ (euclidCoords n).symm) ∘ euclidCoords n := by
    funext x; simp
  rw [hfun]
  exact (W.contDiff_pou i).continuous.comp (euclidCoords n).continuous

/-- Haar integrability of `x ↦ f x * (W.pou i x : ℂ)` for any continuous `f`. -/
theorem integrable_mul_pou {n : ℕ} {Ω : Set (CRHeisenberg n)} (W : WhitneyCover n Ω)
    (i : W.idx) {f : CRHeisenberg n → ℂ} (hf : Continuous f) :
    Integrable (fun x ↦ f x * (W.pou i x : ℂ))
      (HomogeneousGroup.haarMeasure (CRHeisenberg n)) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  have hcont : Continuous (fun x ↦ f x * (W.pou i x : ℂ)) :=
    hf.mul (Complex.continuous_ofReal.comp (continuous_pou W i))
  let B := Metric.closedBall (W.center i) (2 * W.radius i)
  have hB_comp : IsCompact B := by
    have hcomp1 := isCompact_koranyiClosedBall n (2 * W.radius i)
    have himg : B = (fun u ↦ W.center i * u) '' {u | koranyiNorm u ≤ 2 * W.radius i} := by
      ext x; constructor
      · intro hx
        refine ⟨(W.center i)⁻¹ * x, ?_, by simp⟩
        change koranyiNorm ((W.center i)⁻¹ * x) ≤ 2 * W.radius i
        rw [Metric.mem_closedBall, dist_comm, dist_def] at hx
        exact hx
      · rintro ⟨u, hu, rfl⟩
        rw [Metric.mem_closedBall, dist_comm, dist_def, inv_mul_cancel_left]
        exact hu
    rw [himg]; exact hcomp1.image (continuous_const.mul continuous_id)
  refine (integrableOn_iff_integrable_of_support_subset (s := B) ?_).mp
    (hcont.continuousOn.integrableOn_compact hB_comp)
  intro x hx
  rw [Function.mem_support] at hx
  have hmem : x ∈ Metric.ball (W.center i) (2 * W.radius i) := by
    by_contra hnot
    exact hx (by rw [W.pou_eq_zero_of_notMem i hnot, Complex.ofReal_zero, mul_zero])
  exact Metric.ball_subset_closedBall hmem

/-- **Weighted $L^2(\eta_i\,dV)$ Riesz representation on $\mathcal{P}_s(\mathbb{H}^n)$**:
for every Whitney covering `W`, index `i`, and `ℂ`-linear functional
`ℓ : homogPolySubmodule n s →ₗ[ℂ] ℂ`, there exists a unique `P ∈ homogPolySubmodule n s` such
that `∫ x, P x * Q x * (W.pou i x : ℂ) ∂μ = ℓ Q` for all `Q ∈ homogPolySubmodule n s`. -/
theorem existsUnique_weighted_l2_rep_homogPoly {n s : ℕ} {Ω : Set (CRHeisenberg n)}
    (W : WhitneyCover n Ω) (i : W.idx) (ℓ : homogPolySubmodule n s →ₗ[ℂ] ℂ) :
    ∃! P : homogPolySubmodule n s,
      ∀ Q : homogPolySubmodule n s,
        ∫ x : CRHeisenberg n, P.1 x * Q.1 x * (W.pou i x : ℂ)
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) = ℓ Q := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  have : Module.Finite ℂ (homogPolySubmodule n s) := finite_homogPolySubmodule n s
  let Φ : homogPolySubmodule n s →ₗ[ℂ] Module.Dual ℂ (homogPolySubmodule n s) :=
    { toFun := fun P ↦
        { toFun := fun Q ↦ ∫ x : CRHeisenberg n, P.1 x * Q.1 x * (W.pou i x : ℂ) ∂μ
          map_add' := fun Q₁ Q₂ ↦ by
            have h1 : Integrable (fun x ↦ P.1 x * Q₁.1 x * (W.pou i x : ℂ)) μ :=
              integrable_mul_pou W i
                ((continuous_of_mem_homogPolySubmodule P.2).mul
                  (continuous_of_mem_homogPolySubmodule Q₁.2))
            have h2 : Integrable (fun x ↦ P.1 x * Q₂.1 x * (W.pou i x : ℂ)) μ :=
              integrable_mul_pou W i
                ((continuous_of_mem_homogPolySubmodule P.2).mul
                  (continuous_of_mem_homogPolySubmodule Q₂.2))
            rw [← integral_add h1 h2]
            exact integral_congr_ae (.of_forall fun x ↦ by
              simp only [Submodule.coe_add, Pi.add_apply]; ring)
          map_smul' := fun c Q ↦ by
            simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
            exact integral_congr_ae (.of_forall fun x ↦ by
              simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul]; ring) }
      map_add' := fun P₁ P₂ ↦ by
        ext Q
        have h1 : Integrable (fun x ↦ P₁.1 x * Q.1 x * (W.pou i x : ℂ)) μ :=
          integrable_mul_pou W i
            ((continuous_of_mem_homogPolySubmodule P₁.2).mul
              (continuous_of_mem_homogPolySubmodule Q.2))
        have h2 : Integrable (fun x ↦ P₂.1 x * Q.1 x * (W.pou i x : ℂ)) μ :=
          integrable_mul_pou W i
            ((continuous_of_mem_homogPolySubmodule P₂.2).mul
              (continuous_of_mem_homogPolySubmodule Q.2))
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [← integral_add h1 h2]
        exact integral_congr_ae (.of_forall fun x ↦ by
          simp only [Submodule.coe_add, Pi.add_apply]; ring)
      map_smul' := fun c P ↦ by
        ext Q
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
          smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae (.of_forall fun x ↦ by
          simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul]; ring) }
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro P hP0
    let Pstar : homogPolySubmodule n s :=
      ⟨fun x ↦ star (P.1 x), star_mem_homogPolySubmodule P.2⟩
    have h0 : Φ P Pstar = 0 := by rw [hP0]; rfl
    have hre_eq : Φ P Pstar =
        ((∫ x : CRHeisenberg n, ‖P.1 x‖ ^ 2 * W.pou i x ∂μ : ℝ) : ℂ) := by
      change ∫ x, P.1 x * star (P.1 x) * (W.pou i x : ℂ) ∂μ = _
      refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans
        (integral_ofReal (𝕜 := ℂ) (μ := μ) (f := fun x ↦ ‖P.1 x‖ ^ 2 * W.pou i x))
      rw [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.star_def, Complex.mul_conj']
    rw [hre_eq, Complex.ofReal_eq_zero] at h0
    obtain ⟨A, _, hA⟩ := exists_norm_le_of_weighted_l2_pou n s
    have hzero_ball : ∀ x, dist x (W.center i) ≤ 2 * W.radius i → P.1 x = 0 := fun x hx ↦ by
      have hle := hA W i P.1 P.2 x hx
      rw [h0, Real.sqrt_zero, mul_zero] at hle
      exact norm_le_zero_iff.mp hle
    let P₀ : CRHeisenberg n → ℂ := fun u ↦ P.1 (W.center i * dilation (W.radius i) u)
    have hP₀ : P₀ ∈ homogPolySubmodule n s :=
      dilation_mem_homogPolySubmodule (leftTranslate_mem_homogPolySubmodule P.2 (W.center i))
        (W.radius i)
    have hP₀_zero : P₀ = 0 := homogPoly_eq_zero_of_eq_zero_on_closedBall hP₀ fun u hu ↦ by
      apply hzero_ball
      rw [dist_comm, dist_def, inv_mul_cancel_left, koranyiNorm_dilation,
        abs_of_pos (W.radius_pos i)]
      nlinarith [W.radius_pos i]
    ext x
    let u := dilation (W.radius i)⁻¹ ((W.center i)⁻¹ * x)
    have hu_eq : W.center i * dilation (W.radius i) u = x := by
      simp [u, dilation_dilation, mul_inv_cancel₀ (W.radius_pos i).ne']
    have := congrFun hP₀_zero u
    simpa [P₀, hu_eq] using this
  have hbij : Function.Bijective Φ := by
    have hrank : Module.finrank ℂ (homogPolySubmodule n s) =
        Module.finrank ℂ (Module.Dual ℂ (homogPolySubmodule n s)) :=
      (Subspace.dual_finrank_eq (K := ℂ) (V := homogPolySubmodule n s)).symm
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hinj⟩
  obtain ⟨P, hP⟩ := hbij.2 ℓ
  refine ⟨P, fun Q ↦ ?_, fun P' hP' ↦ hbij.1 ?_⟩
  · exact congrArg (fun f : Module.Dual ℂ (homogPolySubmodule n s) ↦ f Q) hP
  · ext Q
    exact (hP' Q).trans
      (congrArg (fun f : Module.Dual ℂ (homogPolySubmodule n s) ↦ f Q) hP).symm

/-- Weighted $L^2(\eta_i\,dV)$ norm estimate from a dual bound on `ℓ`. -/
theorem sqrt_weighted_l2_le_of_bound {n s : ℕ} {Ω : Set (CRHeisenberg n)}
    (W : WhitneyCover n Ω) (i : W.idx) {P : CRHeisenberg n → ℂ}
    (hP : P ∈ homogPolySubmodule n s) {ℓ : homogPolySubmodule n s →ₗ[ℂ] ℂ}
    (hrep : ∀ Q : homogPolySubmodule n s,
      ∫ x : CRHeisenberg n, P x * Q.1 x * (W.pou i x : ℂ)
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) = ℓ Q)
    {M : ℝ} (hM : 0 ≤ M)
    (hbnd : ∀ Q : homogPolySubmodule n s,
      ‖ℓ Q‖ ≤ M * Real.sqrt (∫ x : CRHeisenberg n, ‖Q.1 x‖ ^ 2 * W.pou i x
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n))) :
    Real.sqrt (∫ x : CRHeisenberg n, ‖P x‖ ^ 2 * W.pou i x
      ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) ≤ M := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let Pstar : homogPolySubmodule n s := ⟨fun x ↦ star (P x), star_mem_homogPolySubmodule hP⟩
  let I : ℝ := ∫ x : CRHeisenberg n, ‖P x‖ ^ 2 * W.pou i x ∂μ
  have hI_nn : 0 ≤ I := integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (W.pou_nonneg i x)
  have hI_eq : ℓ Pstar = (I : ℂ) := by
    rw [← hrep Pstar]
    change ∫ x, P x * star (P x) * (W.pou i x : ℂ) ∂μ = _
    refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans
      (integral_ofReal (𝕜 := ℂ) (μ := μ) (f := fun x ↦ ‖P x‖ ^ 2 * W.pou i x))
    rw [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.star_def, Complex.mul_conj']
  have hI_le : I ≤ M * Real.sqrt I := by
    have h1 := hbnd Pstar
    have hnorm_star : ∫ x : CRHeisenberg n, ‖Pstar.1 x‖ ^ 2 * W.pou i x ∂μ = I :=
      integral_congr_ae (.of_forall fun x ↦ by simp [Pstar])
    rw [hI_eq, hnorm_star, Complex.norm_real, Real.norm_of_nonneg hI_nn] at h1
    exact h1
  by_cases h0 : Real.sqrt I = 0
  · linarith
  · have hpos : 0 < Real.sqrt I := lt_of_le_of_ne (Real.sqrt_nonneg I) (Ne.symm h0)
    have hsq : Real.sqrt I * Real.sqrt I = I := Real.mul_self_sqrt hI_nn
    nlinarith

end WeightedL2Riesz

/-! ### 4. Re-centered Schwartz Bound and Local Calderón–Zygmund Polynomials -/

section CZPolynomials

/-- Derivative norm bound under precomposition with an affine map `w ↦ L w + b`. -/
theorem norm_iteratedFDeriv_comp_affine_le {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : EuclideanSpace ℝ (Fin (2 * n + 1)) → E}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (L : EuclideanSpace ℝ (Fin (2 * n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n + 1)))
    (b : EuclideanSpace ℝ (Fin (2 * n + 1))) (k : ℕ)
    (v : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    ‖iteratedFDeriv ℝ k (fun w ↦ f (L w + b)) v‖ ≤
      ‖iteratedFDeriv ℝ k f (L v + b)‖ * ‖L‖ ^ k := by
  have htr : ContDiff ℝ k (fun u ↦ f (u + b)) :=
    (hf.comp (contDiff_id.add contDiff_const)).of_le (by simp)
  have h1 : (fun w ↦ f (L w + b)) = (fun u ↦ f (u + b)) ∘ L := rfl
  rw [h1, L.iteratedFDeriv_comp_right htr v (i := k) le_rfl]
  calc ‖(iteratedFDeriv ℝ k (fun u ↦ f (u + b)) (L v)).compContinuousLinearMap (fun _ ↦ L)‖
      ≤ ‖iteratedFDeriv ℝ k (fun u ↦ f (u + b)) (L v)‖ * ∏ _i : Fin k, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖iteratedFDeriv ℝ k f (L v + b)‖ * ‖L‖ ^ k := by
        rw [iteratedFDeriv_comp_add_right k b (L v), Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]

/-- Re-centering Schwartz norm bound for a compactly supported smooth function supported in
$B(x_0, 2 r)$ evaluated around a nearby point $x_*$ with $d(x_0, x_*) < 11 r$: if all Euclidean
derivatives of order $\le N$ of $g(w) = \psi(x_0 \cdot \delta_r w)$ on $\overline{B}(1, 2)$ are
bounded by $B$, then
`heisenbergSchwartzNorm n N (recenterSchwartz x_star hr ψ) ≤ C(n, N) * B`. -/
theorem exists_heisenbergSchwartzNorm_recenter_bound (n N : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x₀ x_star : CRHeisenberg n) {r : ℝ} (hr : 0 < r),
        dist x₀ x_star < 11 * r →
        ∀ (ψ : SchwartzSpace n),
          (∀ y : CRHeisenberg n, 2 * r ≤ dist y x₀ → schwartzEval ψ y = 0) →
          ∀ {B : ℝ}, 0 ≤ B →
            (∀ k : ℕ, k ≤ N → ∀ w : CRHeisenberg n, koranyiNorm w ≤ 2 →
              ‖iteratedFDeriv ℝ k (fun v : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
                schwartzEval ψ (x₀ * dilation r ((euclidCoords n).symm v)))
                (euclidCoords n w)‖ ≤ B) →
            heisenbergSchwartzNorm n N (recenterSchwartz x_star hr ψ) ≤ C * B := by
  let Lbnd : ℝ := 1 + (2 * n + 1 : ℝ) * (1 + 11 : ℝ) ^ 2
  let C : ℝ := (14 : ℝ) ^ N * Lbnd ^ N
  have hLbnd_ge1 : 1 ≤ Lbnd := by
    dsimp [Lbnd]
    linarith [show (0 : ℝ) ≤ (2 * n + 1 : ℝ) * (1 + 11 : ℝ) ^ 2 by positivity]
  refine ⟨C, by dsimp [C, Lbnd]; positivity,
    fun x₀ x_star {r} hr hdist ψ hsupp {B} hB hderiv ↦ ?_⟩
  let a : CRHeisenberg n := dilation r⁻¹ (x₀⁻¹ * x_star)
  have ha_norm : koranyiNorm a < 11 := by
    rw [koranyiNorm_dilation, abs_of_pos (inv_pos.mpr hr)]
    have h1 : koranyiNorm (x₀⁻¹ * x_star) < 11 * r := by rwa [dist_def] at hdist
    calc r⁻¹ * koranyiNorm (x₀⁻¹ * x_star)
        < r⁻¹ * (11 * r) := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hr)
      _ = 11 := by field_simp [hr.ne']
  let g : Euc n → ℂ := fun v ↦ schwartzEval ψ (x₀ * dilation r ((euclidCoords n).symm v))
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := by
    have hfun : g = (ψ : Euc n → ℂ) ∘ fun v ↦
        (leftMulCLM x₀ ∘L dilationCLM n r) v + euclidCoords n x₀ := by
      funext v; simp only [g, Function.comp_apply, schwartzEval_def]
      congr 1
      rw [euclidCoords_mul_left, euclidCoords_dilation, (euclidCoords n).apply_symm_apply]
      rfl
    rw [hfun]
    exact (ψ.smooth ⊤).comp
      (((leftMulCLM x₀).comp (dilationCLM n r)).contDiff.add contDiff_const)
  have hφ_eq : (schwartzEval (recenterSchwartz x_star hr ψ) ∘ (euclidCoords n).symm) =
      fun v : Euc n ↦ g ((-leftMulCLM a) v + euclidCoords n a) := by
    funext v
    simp only [Function.comp_apply, schwartzEval_recenterSchwartz, g]
    congr 1
    let u := (euclidCoords n).symm v
    have harg : x_star * (dilation r u)⁻¹ = x₀ * dilation r (a * u⁻¹) := by
      dsimp only [a]
      rw [map_mul, map_inv, ← mul_assoc, dilation_dilation, mul_inv_cancel₀ hr.ne', dilation_one,
        MonoidHom.id_apply, mul_inv_cancel_left]
    rw [harg]; congr 2
    have hcoord : euclidCoords n (a * u⁻¹) = (-leftMulCLM a) v + euclidCoords n a := by
      rw [euclidCoords_mul_left, euclidCoords_inv, neg_apply, map_neg,
        (euclidCoords n).apply_symm_apply]
    rw [← hcoord, (euclidCoords n).symm_apply_apply]
  have hL_norm : ‖-leftMulCLM a‖ ≤ Lbnd := by
    rw [norm_neg]
    refine (norm_leftMulCLM_le a).trans ?_
    dsimp [Lbnd]
    have hsq : (1 + koranyiNorm a) ^ 2 ≤ (1 + 11 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith [koranyiNorm_nonneg a]) (by linarith) 2
    nlinarith [Nat.cast_nonneg (α := ℝ) (2 * n + 1)]
  rw [heisenbergSchwartzNorm_def]
  refine ciSup_le fun k ↦ ciSup_le fun u ↦ ?_
  have hk_le : (k : ℕ) ≤ N := Nat.le_of_lt_succ k.isLt
  by_cases hu : koranyiNorm (a * u⁻¹) ≤ 2
  · have hu_norm : koranyiNorm u < 13 := by
      have h1 : koranyiNorm u = koranyiNorm u⁻¹ := (koranyiNorm_inv u).symm
      have h2 : u⁻¹ = a⁻¹ * (a * u⁻¹) := by group
      rw [h1, h2]
      calc koranyiNorm (a⁻¹ * (a * u⁻¹))
          ≤ koranyiNorm a⁻¹ + koranyiNorm (a * u⁻¹) := koranyiNorm_mul_le _ _
        _ = koranyiNorm a + koranyiNorm (a * u⁻¹) := by rw [koranyiNorm_inv]
        _ < 11 + 2 := add_lt_add_of_lt_of_le ha_norm hu
        _ = 13 := by norm_num
    have hpt : (-leftMulCLM a) (euclidCoords n u) + euclidCoords n a =
        euclidCoords n (a * u⁻¹) := by
      rw [euclidCoords_mul_left, euclidCoords_inv, neg_apply, map_neg]
    have hd1 := norm_iteratedFDeriv_comp_affine_le hg_cd (-leftMulCLM a) (euclidCoords n a)
      (k : ℕ) (euclidCoords n u)
    rw [← hφ_eq, hpt] at hd1
    have hd2 : ‖iteratedFDeriv ℝ (k : ℕ) g (euclidCoords n (a * u⁻¹))‖ ≤ B :=
      hderiv (k : ℕ) hk_le (a * u⁻¹) hu
    have hLk : ‖-leftMulCLM a‖ ^ (k : ℕ) ≤ Lbnd ^ N :=
      (pow_le_pow_left₀ (norm_nonneg _) hL_norm (k : ℕ)).trans
        (pow_le_pow_right₀ hLbnd_ge1 hk_le)
    have hwt : (1 + koranyiNorm u) ^ N ≤ (14 : ℝ) ^ N :=
      pow_le_pow_left₀ (by linarith [koranyiNorm_nonneg u]) (by linarith) N
    calc (1 + koranyiNorm u) ^ N *
            ‖iteratedFDeriv ℝ (k : ℕ)
              (schwartzEval (recenterSchwartz x_star hr ψ) ∘ (euclidCoords n).symm)
              (euclidCoords n u)‖
        ≤ (14 : ℝ) ^ N * (B * Lbnd ^ N) := by
          refine mul_le_mul hwt (hd1.trans ?_) (norm_nonneg _) (by positivity)
          exact mul_le_mul hd2 hLk (pow_nonneg (norm_nonneg _) _) hB
      _ = C * B := by dsimp [C]; ring
  · have hgt : 2 < koranyiNorm (a * u⁻¹) := not_le.mp hu
    have hopen : IsOpen {v : Euc n | 2 < koranyiNorm (a * ((euclidCoords n).symm v)⁻¹)} := by
      have hkn_cont : Continuous (koranyiNorm : CRHeisenberg n → ℝ) := by
        have hfun : (koranyiNorm : CRHeisenberg n → ℝ) = fun y ↦ dist y 1 :=
          funext fun y ↦ (CRHeisenberg.dist_one_right y).symm
        rw [hfun]; exact continuous_id.dist continuous_const
      have hcont : Continuous (fun v : Euc n ↦
          koranyiNorm (a * ((euclidCoords n).symm v)⁻¹)) :=
        hkn_cont.comp (continuous_const.mul (euclidCoords n).symm.continuous.inv)
      exact isOpen_lt continuous_const hcont
    have hmem_u : euclidCoords n u ∈
        {v : Euc n | 2 < koranyiNorm (a * ((euclidCoords n).symm v)⁻¹)} := by
      change 2 < koranyiNorm (a * ((euclidCoords n).symm (euclidCoords n u))⁻¹)
      rw [(euclidCoords n).symm_apply_apply]
      exact hgt
    have hzero_evt : (schwartzEval (recenterSchwartz x_star hr ψ) ∘ (euclidCoords n).symm) =ᶠ[
        𝓝 (euclidCoords n u)] 0 := by
      refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hopen.mem_nhds hmem_u, fun v hv ↦ ?_⟩
      simp only [Function.comp_apply, schwartzEval_recenterSchwartz, Pi.zero_apply]
      have harg : x_star * (dilation r ((euclidCoords n).symm v))⁻¹ =
          x₀ * dilation r (a * ((euclidCoords n).symm v)⁻¹) := by
        dsimp only [a]
        rw [map_mul, map_inv, ← mul_assoc, dilation_dilation, mul_inv_cancel₀ hr.ne', dilation_one,
          MonoidHom.id_apply, mul_inv_cancel_left]
      rw [harg]
      refine hsupp _ ?_
      rw [dist_comm, dist_def, inv_mul_cancel_left, koranyiNorm_dilation, abs_of_pos hr]
      nlinarith [show 2 < koranyiNorm (a * ((euclidCoords n).symm v)⁻¹) from hv]
    have hderiv0 : iteratedFDeriv ℝ (k : ℕ)
        (schwartzEval (recenterSchwartz x_star hr ψ) ∘ (euclidCoords n).symm)
        (euclidCoords n u) = 0 := by
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hzero_evt (k : ℕ)).eq_of_nhds]
      exact iteratedFDeriv_zero_apply (k : ℕ) (euclidCoords n u)
    rw [hderiv0, norm_zero, mul_zero]
    positivity

/-- Uniform pairing bound for `f (Q * χ * η_i)` in terms of the rescaled jet bound `Mχ` of `χ`
and the weighted $L^2(\eta_i\,dV)$ norm of `Q ∈ homogPolySubmodule n s`. -/
theorem enorm_apply_mul_pou_le_of_factor_bound (n s N : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {f : TemperedDist n} {lam : ℝ}, 0 < lam →
        ∀ (W : WhitneyCover n (grandLevelSet n N f lam)) (i : W.idx)
          (χ : CRHeisenberg n → ℝ)
          (hχ_cd : ContDiff ℝ (⊤ : ℕ∞) (χ ∘ (euclidCoords n).symm))
          {Mχ : ℝ}, 0 ≤ Mχ →
          (∀ m : ℕ, m ≤ N → ∀ w : CRHeisenberg n, koranyiNorm w ≤ 2 →
            ‖iteratedFDeriv ℝ m (fun v : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
              χ (W.center i * dilation (W.radius i) ((euclidCoords n).symm v)))
              (euclidCoords n w)‖ ≤ Mχ) →
          ∀ Q : homogPolySubmodule n s,
            ‖f (schwartzMulPou W i (fun x ↦ Q.1 x * (χ x : ℂ))
              ((contDiff_of_mem_homogPolySubmodule Q.2).mul
                (Complex.ofRealCLM.contDiff.comp hχ_cd)))‖ ≤
              C * Mχ * lam * (W.radius i) ^ ((homogDim n : ℝ) / 2) *
                Real.sqrt (∫ x : CRHeisenberg n, ‖Q.1 x‖ ^ 2 * W.pou i x
                  ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) := by
  obtain ⟨Crec, hCrec, hrec⟩ := exists_heisenbergSchwartzNorm_recenter_bound n N
  obtain ⟨Cpoly, hCpoly, hpoly⟩ := exists_homogPoly_deriv_bound_of_weighted_l2 n s N
  obtain ⟨Cpou, hCpou, hpou⟩ := WhitneyCover.exists_rescaledPou_deriv_bound n N
  let C : ℝ := Crec * ((2 : ℝ) ^ N * (2 : ℝ) ^ N * Cpoly * Cpou)
  refine ⟨C, by dsimp [C]; positivity,
    fun {f} {lam} hlam W i χ hχ_cd {Mχ} hMχ hχ_bnd Q ↦ ?_⟩
  let r := W.radius i
  have hr : 0 < r := W.radius_pos i
  obtain ⟨x_star, hx_star_not, hx_star_dist⟩ := W.exists_compl_near i
  have hM_le : grandMaximalFn n N f x_star ≤ ENNReal.ofReal lam :=
    not_lt.mp hx_star_not
  let ψ : SchwartzSpace n :=
    schwartzMulPou W i (fun x ↦ Q.1 x * (χ x : ℂ))
      ((contDiff_of_mem_homogPolySubmodule Q.2).mul (Complex.ofRealCLM.contDiff.comp hχ_cd))
  let Q₀ : CRHeisenberg n → ℂ := fun u ↦ Q.1 (W.center i * dilation r u)
  have hQ₀_mem : Q₀ ∈ homogPolySubmodule n s :=
    dilation_mem_homogPolySubmodule (leftTranslate_mem_homogPolySubmodule Q.2 (W.center i)) r
  let normQ₀ : ℝ := Real.sqrt (∫ y : CRHeisenberg n, ‖Q₀ y‖ ^ 2 * W.rescaledPou i y
    ∂HomogeneousGroup.haarMeasure (CRHeisenberg n))
  have hnormQ₀_nn : 0 ≤ normQ₀ := Real.sqrt_nonneg _
  have hsupp : ∀ y : CRHeisenberg n, 2 * r ≤ dist y (W.center i) → schwartzEval ψ y = 0 := by
    intro y hy
    rw [schwartzEval_schwartzMulPou]
    have hnot : y ∉ Metric.ball (W.center i) (2 * r) := by
      simpa [Metric.mem_ball, not_lt] using hy
    rw [W.pou_eq_zero_of_notMem i hnot, Complex.ofReal_zero, mul_zero]
  let f₁ : Euc n → ℂ := Q₀ ∘ (euclidCoords n).symm
  let f₂ : Euc n → ℂ := fun v ↦
    ((χ (W.center i * dilation r ((euclidCoords n).symm v)) : ℝ) : ℂ)
  let f₃ : Euc n → ℂ := fun v ↦ ((W.rescaledPou i ((euclidCoords n).symm v) : ℝ) : ℂ)
  have hf₁_cd : ContDiff ℝ (⊤ : ℕ∞) f₁ := contDiff_of_mem_homogPolySubmodule hQ₀_mem
  have hf₂_cd : ContDiff ℝ (⊤ : ℕ∞) f₂ := by
    have haff : ContDiff ℝ (⊤ : ℕ∞) (fun v : Euc n ↦
        (leftMulCLM (W.center i) ∘L dilationCLM n r) v + euclidCoords n (W.center i)) :=
      ((leftMulCLM (W.center i)).comp (dilationCLM n r)).contDiff.add contDiff_const
    have hcomp : f₂ = Complex.ofRealCLM ∘ (χ ∘ (euclidCoords n).symm) ∘
        fun v : Euc n ↦ (leftMulCLM (W.center i) ∘L dilationCLM n r) v +
          euclidCoords n (W.center i) := by
      funext v; simp only [f₂, Function.comp_apply, Complex.ofRealCLM_apply]
      congr 2
      have hc : (leftMulCLM (W.center i) ∘L dilationCLM n r) v + euclidCoords n (W.center i) =
          euclidCoords n (W.center i * dilation r ((euclidCoords n).symm v)) := by
        rw [euclidCoords_mul_left, euclidCoords_dilation, (euclidCoords n).apply_symm_apply]
        rfl
      rw [hc, (euclidCoords n).symm_apply_apply]
    rw [hcomp]; exact Complex.ofRealCLM.contDiff.comp (hχ_cd.comp haff)
  have hf₃_cd : ContDiff ℝ (⊤ : ℕ∞) f₃ :=
    Complex.ofRealCLM.contDiff.comp (W.contDiff_rescaledPou i)
  have hfun_eq : (fun v : Euc n ↦
        schwartzEval ψ (W.center i * dilation r ((euclidCoords n).symm v))) =
      (f₁ * f₂) * f₃ := by
    funext v
    simp only [ψ, schwartzEval_schwartzMulPou, Pi.mul_apply, f₁, f₂, f₃, Q₀,
      Function.comp_apply]
    rw [W.rescaledPou_def]
  let B : ℝ := (2 : ℝ) ^ N * (2 : ℝ) ^ N * Cpoly * Cpou * Mχ * normQ₀
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  have hderiv_bnd : ∀ k : ℕ, k ≤ N → ∀ w : CRHeisenberg n, koranyiNorm w ≤ 2 →
      ‖iteratedFDeriv ℝ k (fun v : Euc n ↦
        schwartzEval ψ (W.center i * dilation r ((euclidCoords n).symm v)))
        (euclidCoords n w)‖ ≤ B := by
    intro k hk w hw
    rw [hfun_eq]
    have h12 : ∀ m : ℕ, m ≤ k →
        ‖iteratedFDeriv ℝ m (f₁ * f₂) (euclidCoords n w)‖ ≤
          (2 : ℝ) ^ m * (Cpoly * normQ₀ * Mχ) := by
      intro m hm
      have hleib := norm_iteratedFDeriv_mul_le hf₁_cd hf₂_cd (euclidCoords n w) (n := m) (by simp)
      calc ‖iteratedFDeriv ℝ m (f₁ * f₂) (euclidCoords n w)‖
          ≤ ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) *
              ‖iteratedFDeriv ℝ j f₁ (euclidCoords n w)‖ *
              ‖iteratedFDeriv ℝ (m - j) f₂ (euclidCoords n w)‖ := hleib
        _ ≤ ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) *
              (Cpoly * normQ₀) * Mχ := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have h1 := hpoly W i Q₀ hQ₀_mem j (hj_le.trans (hm.trans hk)) w hw
            have h2 : ‖iteratedFDeriv ℝ (m - j) f₂ (euclidCoords n w)‖ ≤ Mχ := by
              have hcomp2 : f₂ = Complex.ofRealCLM ∘ fun v : Euc n ↦
                  χ (W.center i * dilation r ((euclidCoords n).symm v)) := rfl
              have hf2_cd_real : ContDiff ℝ (⊤ : ℕ∞) (fun v : Euc n ↦
                  χ (W.center i * dilation r ((euclidCoords n).symm v))) := by
                have haff : ContDiff ℝ (⊤ : ℕ∞) (fun v : Euc n ↦
                    (leftMulCLM (W.center i) ∘L dilationCLM n r) v +
                      euclidCoords n (W.center i)) :=
                  ((leftMulCLM (W.center i)).comp (dilationCLM n r)).contDiff.add
                    contDiff_const
                have heq2 : (fun v : Euc n ↦
                      χ (W.center i * dilation r ((euclidCoords n).symm v))) =
                    (χ ∘ (euclidCoords n).symm) ∘ fun v : Euc n ↦
                      (leftMulCLM (W.center i) ∘L dilationCLM n r) v +
                        euclidCoords n (W.center i) := by
                  funext v; simp only [Function.comp_apply]
                  congr 1
                  have hc : (leftMulCLM (W.center i) ∘L dilationCLM n r) v +
                      euclidCoords n (W.center i) =
                      euclidCoords n (W.center i * dilation r ((euclidCoords n).symm v)) := by
                    rw [euclidCoords_mul_left, euclidCoords_dilation,
                      (euclidCoords n).apply_symm_apply]
                    rfl
                  rw [hc, (euclidCoords n).symm_apply_apply]
                rw [heq2]; exact hχ_cd.comp haff
              have hofReal_norm : ‖Complex.ofRealCLM‖ ≤ 1 := by
                refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ by simp
              calc ‖iteratedFDeriv ℝ (m - j) f₂ (euclidCoords n w)‖
                  ≤ ‖Complex.ofRealCLM‖ *
                      ‖iteratedFDeriv ℝ (m - j) (fun v : Euc n ↦
                        χ (W.center i * dilation r ((euclidCoords n).symm v)))
                        (euclidCoords n w)‖ := by
                    rw [hcomp2]
                    exact Complex.ofRealCLM.norm_iteratedFDeriv_comp_left
                      hf2_cd_real.contDiffAt (by simp)
                _ ≤ 1 * Mχ := mul_le_mul hofReal_norm
                      (hχ_bnd (m - j) (by omega) w hw) (norm_nonneg _) zero_le_one
                _ = Mχ := one_mul _
            have hmul12 : ‖iteratedFDeriv ℝ j f₁ (euclidCoords n w)‖ *
                ‖iteratedFDeriv ℝ (m - j) f₂ (euclidCoords n w)‖ ≤
                  (Cpoly * normQ₀) * Mχ :=
              mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hCpoly.le hnormQ₀_nn)
            have hch_nn : (0 : ℝ) ≤ (m.choose j : ℝ) := Nat.cast_nonneg _
            nlinarith
        _ = (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ)) * (Cpoly * normQ₀ * Mχ) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (2 : ℝ) ^ m * (Cpoly * normQ₀ * Mχ) := by
            rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    have hleib2 := norm_iteratedFDeriv_mul_le (hf₁_cd.mul hf₂_cd) hf₃_cd (euclidCoords n w)
      (n := k) (by simp)
    have h3 : ∀ j : ℕ, j ≤ N →
        ‖iteratedFDeriv ℝ j f₃ (euclidCoords n w)‖ ≤ Cpou := fun j hj ↦ by
      have hcomp3 : f₃ = Complex.ofRealCLM ∘ (W.rescaledPou i ∘ (euclidCoords n).symm) := rfl
      have hofReal_norm : ‖Complex.ofRealCLM‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ by simp
      calc ‖iteratedFDeriv ℝ j f₃ (euclidCoords n w)‖
          ≤ ‖Complex.ofRealCLM‖ *
              ‖iteratedFDeriv ℝ j (W.rescaledPou i ∘ (euclidCoords n).symm)
                (euclidCoords n w)‖ := by
            rw [hcomp3]
            exact Complex.ofRealCLM.norm_iteratedFDeriv_comp_left
              (W.contDiff_rescaledPou i).contDiffAt (by simp)
        _ ≤ 1 * Cpou :=
            mul_le_mul hofReal_norm (hpou _ W i j hj _) (norm_nonneg _) zero_le_one
        _ = Cpou := one_mul _
    calc ‖iteratedFDeriv ℝ k ((f₁ * f₂) * f₃) (euclidCoords n w)‖
        ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
            ‖iteratedFDeriv ℝ j (f₁ * f₂) (euclidCoords n w)‖ *
            ‖iteratedFDeriv ℝ (k - j) f₃ (euclidCoords n w)‖ := hleib2
      _ ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
            ((2 : ℝ) ^ N * (Cpoly * normQ₀ * Mχ)) * Cpou := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hpow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ N :=
            pow_le_pow_right₀ (by norm_num) (hj_le.trans hk)
          have h12' : ‖iteratedFDeriv ℝ j (f₁ * f₂) (euclidCoords n w)‖ ≤
              (2 : ℝ) ^ N * (Cpoly * normQ₀ * Mχ) :=
            (h12 j hj_le).trans (mul_le_mul_of_nonneg_right hpow (by positivity))
          have h3' := h3 (k - j) (by omega)
          have hmul : ‖iteratedFDeriv ℝ j (f₁ * f₂) (euclidCoords n w)‖ *
              ‖iteratedFDeriv ℝ (k - j) f₃ (euclidCoords n w)‖ ≤
              ((2 : ℝ) ^ N * (Cpoly * normQ₀ * Mχ)) * Cpou :=
            mul_le_mul h12' h3' (norm_nonneg _) (by positivity)
          have hch_nn : (0 : ℝ) ≤ (k.choose j : ℝ) := Nat.cast_nonneg _
          nlinarith
      _ = (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ)) *
            ((2 : ℝ) ^ N * (Cpoly * normQ₀ * Mχ) * Cpou) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (2 : ℝ) ^ k * ((2 : ℝ) ^ N * (Cpoly * normQ₀ * Mχ) * Cpou) := by
          rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ (2 : ℝ) ^ N * ((2 : ℝ) ^ N * (Cpoly * normQ₀ * Mχ) * Cpou) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (by positivity)
      _ = B := by dsimp [B]; ring
  have hsn := hrec (W.center i) x_star hr hx_star_dist ψ hsupp hB_nn hderiv_bnd
  have hpair := enorm_apply_le_grandMaximalFn N f x_star hr ψ
  have hle_e : ‖f ψ‖ₑ ≤ ENNReal.ofReal (r ^ homogDim n * (Crec * B) * lam) := by
    calc ‖f ψ‖ₑ
        ≤ ENNReal.ofReal (r ^ homogDim n *
              heisenbergSchwartzNorm n N (recenterSchwartz x_star hr ψ)) *
            grandMaximalFn n N f x_star := hpair
      _ ≤ ENNReal.ofReal (r ^ homogDim n * (Crec * B)) * ENNReal.ofReal lam := by
          gcongr
      _ = ENNReal.ofReal (r ^ homogDim n * (Crec * B) * lam) :=
          (ENNReal.ofReal_mul (by positivity)).symm
  rw [← ofReal_norm] at hle_e
  have hle_r := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_e
  have hcov := integral_pou_change_of_vars W i (fun y ↦ ‖Q.1 y‖ ^ 2)
  have hnormQ₀_eq : r ^ homogDim n * normQ₀ =
      r ^ ((homogDim n : ℝ) / 2) *
        Real.sqrt (∫ x : CRHeisenberg n, ‖Q.1 x‖ ^ 2 * W.pou i x
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) := by
    rw [hcov, Real.sqrt_mul (pow_nonneg hr.le _)]
    have hpow : r ^ homogDim n = r ^ ((homogDim n : ℝ) / 2) * Real.sqrt (r ^ homogDim n) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast r (homogDim n), ← Real.rpow_mul hr.le,
        ← Real.rpow_add hr]
      congr 1; ring
    conv_lhs => rw [hpow]
    ring
  calc ‖f ψ‖
      ≤ r ^ homogDim n * (Crec * B) * lam := hle_r
    _ = C * Mχ * lam * (r ^ homogDim n * normQ₀) := by dsimp [C, B]; ring
    _ = C * Mχ * lam * (r ^ ((homogDim n : ℝ) / 2) *
          Real.sqrt (∫ x : CRHeisenberg n, ‖Q.1 x‖ ^ 2 * W.pou i x
            ∂HomogeneousGroup.haarMeasure (CRHeisenberg n))) := by rw [hnormQ₀_eq]
    _ = C * Mχ * lam * r ^ ((homogDim n : ℝ) / 2) *
          Real.sqrt (∫ x : CRHeisenberg n, ‖Q.1 x‖ ^ 2 * W.pou i x
            ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) := by ring

/-- The local Calderón–Zygmund moment polynomial $P_i \in \mathcal{P}_s(\mathbb{H}^n)$ associated
to `f : TemperedDist n` on the $i$-th Whitney ball of `W`, uniquely determined by
$\int P_i Q \eta_i\,dV = f(Q \eta_i)$ for all $Q \in \mathcal{P}_s(\mathbb{H}^n)$. -/
def czPoly (n s : ℕ) {Ω : Set (CRHeisenberg n)} (W : WhitneyCover n Ω)
    (f : TemperedDist n) (i : W.idx) : CRHeisenberg n → ℂ :=
  (existsUnique_weighted_l2_rep_homogPoly W i
    { toFun := fun Q : homogPolySubmodule n s ↦
        f (schwartzMulPou W i Q.1 (contDiff_of_mem_homogPolySubmodule Q.2))
      map_add' := fun Q₁ Q₂ ↦ by
        have heq : schwartzMulPou W i (Q₁ + Q₂).1
              (contDiff_of_mem_homogPolySubmodule (Q₁ + Q₂).2) =
            schwartzMulPou W i Q₁.1 (contDiff_of_mem_homogPolySubmodule Q₁.2) +
              schwartzMulPou W i Q₂.1 (contDiff_of_mem_homogPolySubmodule Q₂.2) := by
          apply schwartzEval_injective; funext x
          simp only [schwartzEval_add, schwartzEval_schwartzMulPou, Submodule.coe_add,
            Pi.add_apply]; ring
        rw [heq, map_add]
      map_smul' := fun c Q ↦ by
        have heq : schwartzMulPou W i (c • Q).1
              (contDiff_of_mem_homogPolySubmodule (c • Q).2) =
            c • schwartzMulPou W i Q.1 (contDiff_of_mem_homogPolySubmodule Q.2) := by
          apply schwartzEval_injective; funext x
          simp only [schwartzEval_smul, schwartzEval_schwartzMulPou, SetLike.val_smul,
            Pi.smul_apply, smul_eq_mul]; ring
        rw [heq, map_smul]; rfl }).choose.1

theorem czPoly_mem (n s : ℕ) {Ω : Set (CRHeisenberg n)} (W : WhitneyCover n Ω)
    (f : TemperedDist n) (i : W.idx) :
    czPoly n s W f i ∈ homogPolySubmodule n s :=
  (existsUnique_weighted_l2_rep_homogPoly W i _).choose.2

theorem integral_czPoly_mul_pou (n s : ℕ) {Ω : Set (CRHeisenberg n)} (W : WhitneyCover n Ω)
    (f : TemperedDist n) (i : W.idx) {Q : CRHeisenberg n → ℂ}
    (hQ : Q ∈ homogPolySubmodule n s) :
    ∫ x : CRHeisenberg n, czPoly n s W f i x * Q x * (W.pou i x : ℂ)
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) =
      f (schwartzMulPou W i Q (contDiff_of_mem_homogPolySubmodule hQ)) :=
  (existsUnique_weighted_l2_rep_homogPoly W i _).choose_spec.1 ⟨Q, hQ⟩

/-- Uniform $L^\infty$ bound on the local Calderón–Zygmund polynomials:
$\|P_i\|_{L^\infty(\overline{B}(x_i, 2 r_i))} \le C(n, s, N)\,\lambda$. -/
theorem exists_czPoly_norm_bound (n s N : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {f : TemperedDist n} {lam : ℝ}, 0 < lam →
        ∀ (W : WhitneyCover n (grandLevelSet n N f lam)) (i : W.idx) (x : CRHeisenberg n),
          dist x (W.center i) ≤ 2 * W.radius i →
            ‖czPoly n s W f i x‖ ≤ C * lam := by
  obtain ⟨A, hA, hA_bnd⟩ := exists_norm_le_of_weighted_l2_pou n s
  obtain ⟨C₁, hC₁, hC₁_bnd⟩ := enorm_apply_mul_pou_le_of_factor_bound n s N
  refine ⟨A * C₁, mul_pos hA hC₁, fun {f} {lam} hlam W i x hx ↦ ?_⟩
  let r := W.radius i
  have hr : 0 < r := W.radius_pos i
  let ℓ : homogPolySubmodule n s →ₗ[ℂ] ℂ :=
    { toFun := fun Q ↦ f (schwartzMulPou W i Q.1 (contDiff_of_mem_homogPolySubmodule Q.2))
      map_add' := fun Q₁ Q₂ ↦ by
        have heq : schwartzMulPou W i (Q₁ + Q₂).1
              (contDiff_of_mem_homogPolySubmodule (Q₁ + Q₂).2) =
            schwartzMulPou W i Q₁.1 (contDiff_of_mem_homogPolySubmodule Q₁.2) +
              schwartzMulPou W i Q₂.1 (contDiff_of_mem_homogPolySubmodule Q₂.2) := by
          apply schwartzEval_injective; funext y
          simp only [schwartzEval_add, schwartzEval_schwartzMulPou, Submodule.coe_add,
            Pi.add_apply]; ring
        rw [heq, map_add]
      map_smul' := fun c Q ↦ by
        have heq : schwartzMulPou W i (c • Q).1
              (contDiff_of_mem_homogPolySubmodule (c • Q).2) =
            c • schwartzMulPou W i Q.1 (contDiff_of_mem_homogPolySubmodule Q.2) := by
          apply schwartzEval_injective; funext y
          simp only [schwartzEval_smul, schwartzEval_schwartzMulPou, SetLike.val_smul,
            Pi.smul_apply, smul_eq_mul]; ring
        rw [heq, map_smul]; rfl }
  have hℓ_bnd : ∀ Q : homogPolySubmodule n s,
      ‖ℓ Q‖ ≤ (C₁ * lam * r ^ ((homogDim n : ℝ) / 2)) *
        Real.sqrt (∫ y : CRHeisenberg n, ‖Q.1 y‖ ^ 2 * W.pou i y
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) := fun Q ↦ by
    have h1 := hC₁_bnd hlam W i (fun _ ↦ 1) contDiff_const (Mχ := 1) zero_le_one
      (fun m _ w _ ↦ by
        cases m with
        | zero => simp
        | succ m =>
            rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m), Pi.zero_apply, norm_zero]
            exact zero_le_one) Q
    have hpsi : schwartzMulPou W i (fun y ↦ Q.1 y * ((1 : ℝ) : ℂ))
          ((contDiff_of_mem_homogPolySubmodule Q.2).mul
            (Complex.ofRealCLM.contDiff.comp contDiff_const)) =
        schwartzMulPou W i Q.1 (contDiff_of_mem_homogPolySubmodule Q.2) := by
      apply schwartzEval_injective; funext y
      simp only [schwartzEval_schwartzMulPou, Complex.ofReal_one, mul_one]
    rw [hpsi, mul_one] at h1
    exact h1
  have hl2 := sqrt_weighted_l2_le_of_bound W i (czPoly_mem n s W f i)
    (fun Q ↦ integral_czPoly_mul_pou n s W f i Q.2) (by positivity) hℓ_bnd
  have hlinf := hA_bnd W i (czPoly n s W f i) (czPoly_mem n s W f i) x hx
  have hr_cancel : r ^ (-(homogDim n : ℝ) / 2) * r ^ ((homogDim n : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hr]
    have h0 : -(homogDim n : ℝ) / 2 + (homogDim n : ℝ) / 2 = 0 := by ring
    rw [h0, Real.rpow_zero]
  calc ‖czPoly n s W f i x‖
      ≤ A * r ^ (-(homogDim n : ℝ) / 2) *
          Real.sqrt (∫ y, ‖czPoly n s W f i y‖ ^ 2 * W.pou i y
            ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) := hlinf
    _ ≤ A * r ^ (-(homogDim n : ℝ) / 2) * (C₁ * lam * r ^ ((homogDim n : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hl2 (by positivity)
    _ = A * C₁ * lam * (r ^ (-(homogDim n : ℝ) / 2) * r ^ ((homogDim n : ℝ) / 2)) := by ring
    _ = (A * C₁) * lam := by rw [hr_cancel, mul_one]

end CZPolynomials

end PaperLib.CRHeisenberg
