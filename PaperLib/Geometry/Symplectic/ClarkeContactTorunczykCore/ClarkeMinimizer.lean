module

public import PaperLib.Geometry.Symplectic.ClarkeContactTorunczykCore.SmoothConvexGauge
public import PaperLib.Geometry.SymplecticFloer.ClarkeDualAction

import PaperLib.Geometry.Symplectic.ClarkeContactTorunczykCore.ClarkeGalerkin
import PaperLib.Geometry.SymplecticFloer.ComplexCalculus
import PaperLib.Geometry.SymplecticFloer.FourierGalerkin
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Clarke's Dual Action Principle for Smooth Strictly Convex Bodies

Proves Clarke's dual action principle for every smooth strictly convex body
$K \subseteq \mathbb{R}^n \times \mathbb{R}^n$ (`SmoothConvexGauge n`, $n \ge 1$) by passing to
the $N \to \infty$ limit of the finite-dimensional Clarke--Galerkin minimizers constructed in
`ClarkeGalerkin` via Fenchel--Young strong convexity and weak Fourier regularity, entirely under
standard Lean axioms.

## Main results

- `exists_clarke_minimizing_characteristic`: existence of a $C^1$ $1$-periodic closed
  characteristic $z$ on $\partial K$ with $(-J \dot z)(t) = 2 c_{\mathrm{EHZ}}(K) \nabla H(z(t))$
  and symplectic action $c_{\mathrm{EHZ}}(K)$.
- `exists_clarkeLoop_achieving_ehzCapacity`: existence of a constant-speed Clarke loop $\eta$
  attaining the infimum defining $c_{\mathrm{EHZ}}(K)$.
- `clarke_dual_action_eq_ehzCapacity`: equality between $c_{\mathrm{EHZ}}(K)$ and the minimum of
  Clarke's quadratic dual action functional $\frac{1}{2} \int_0^1 H^*(-J \dot\gamma)\,dt$ over
  Clarke loops.
- `exists_clarke_minimizing_characteristic_unitBall`: explicit witness on the Euclidean unit ball
  $B^{2n}(1)$ attaining $c_{\mathrm{EHZ}}(B^{2n}(1)) = \pi$.

## References

- F. H. Clarke, *Periodic solutions to Hamiltonian inclusions*, J. Differential Equations 40
  (1981), 1--6.
- I. Ekeland and H. Hofer, *Symplectic topology and Hamiltonian dynamics*, Math. Z. 200 (1989),
  355--378.
- H. Hofer and E. Zehnder, *Symplectic Invariants and Hamiltonian Dynamics*, Birkhäuser, 1994.
-/

public section

open Filter Function Metric Set TauCeti Topology intervalIntegral
open MeasureTheory (volume)
open scoped BigOperators ContDiff ENNReal InnerProductSpace Interval NNReal

namespace PaperLib.SymplecticFloer.ClarkeContactTorunczykCore

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev Phase (n : ℕ) := E n × E n

private abbrev CSpace (n : ℕ) := EuclideanSpace ℂ (Fin n)

private abbrev IccZ (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) N

private lemma int_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : ℝ → F}
    (hf : Continuous f) (hg : Continuous g) :
    ∫ t in (0 : ℝ)..1, (f t + g t) = (∫ t in (0 : ℝ)..1, f t) + ∫ t in (0 : ℝ)..1, g t :=
  integral_add (hf.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1)

private lemma int_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : ℝ → F}
    (hf : Continuous f) (hg : Continuous g) :
    ∫ t in (0 : ℝ)..1, (f t - g t) = (∫ t in (0 : ℝ)..1, f t) - ∫ t in (0 : ℝ)..1, g t :=
  integral_sub (hf.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1)

private lemma int_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, f t ≤ g t) : ∫ t in (0 : ℝ)..1, f t ≤ ∫ t in (0 : ℝ)..1, g t :=
  integral_mono_on zero_le_one (hf.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1) h

private lemma cont_fe {n : ℕ} (k : ℤ) {f : ℝ → CSpace n} (hf : Continuous f) :
    Continuous (fun t ↦ fourierExp k t • f t) := (continuous_fourierExp k).fun_smul hf

private lemma int_inner_left {n : ℕ} (a : CSpace n) {f : ℝ → CSpace n} (hf : Continuous f) :
    ∫ t in (0 : ℝ)..1, realInnerC a (f t) = realInnerC a (∫ t in (0 : ℝ)..1, f t) := by
  simpa [realInnerCLM_apply] using ContinuousLinearMap.intervalIntegral_comp_comm
    (realInnerCLM a) (f := f) (hf.intervalIntegrable (μ := volume) 0 1)

private lemma int_sum {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι)
    {f : ι → ℝ → F} (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ t in (0 : ℝ)..1, (∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in (0 : ℝ)..1, f i t := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [int_add (hf i (Finset.mem_insert_self i s))
      (continuous_finsetSum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma int_fe_poly {n : ℕ} (N : ℕ) (a : ℤ → CSpace n) {k : ℤ} (hk : k ∈ IccZ N) :
    ∫ t in (0 : ℝ)..1, fourierExp (-k) t • (∑ l ∈ IccZ N, fourierExp l t • a l) = a k := by
  have hsum (t : ℝ) : fourierExp (-k) t • (∑ l ∈ IccZ N, fourierExp l t • a l) =
      ∑ l ∈ IccZ N, fourierExp (l - k) t • a l := by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by
      rw [smul_smul, fourierExp_mul_fourierExp, show -k + l = l - k by omega]
  rw [integral_congr fun t _ ↦ hsum t, int_sum _ fun l _ ↦ cont_fe _ continuous_const,
    Finset.sum_eq_single k (fun l _ hlk ↦ by
      rw [integral_fourierExp_smul_const,
        ite_eq_right_iff.mpr fun h ↦ absurd (sub_eq_zero.mp h) hlk]) (fun h ↦ absurd hk h)]
  simp

private lemma cont_inner {n : ℕ} {X : Type*} [TopologicalSpace X] {f g : X → CSpace n}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x ↦ realInnerC (f x) (g x)) := by
  simp_rw [realInnerC_eq_sum]
  exact continuous_finsetSum _ fun j _ ↦
    ((Complex.continuous_re.comp ((EuclideanSpace.proj j).continuous.comp hf)).mul
      (Complex.continuous_re.comp ((EuclideanSpace.proj j).continuous.comp hg))).add
      ((Complex.continuous_im.comp ((EuclideanSpace.proj j).continuous.comp hf)).mul
        (Complex.continuous_im.comp ((EuclideanSpace.proj j).continuous.comp hg)))

private lemma rotPhase_smul {n : ℕ} (s : ℝ) (v : Phase n) :
    ((s • v).2, -(s • v).1) = s • (v.2, -v.1) := by ext <;> simp

private lemma sq_integral_le_integral_sq {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ t in (0 : ℝ)..1, f t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, (f t) ^ 2 := by
  set I : ℝ := ∫ t in (0 : ℝ)..1, f t
  have h0 : 0 ≤ ∫ t in (0 : ℝ)..1, (f t - I) ^ 2 :=
    integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hexp : ∀ t, (f t - I) ^ 2 = (f t) ^ 2 - 2 * I * f t + I ^ 2 := fun t ↦ by ring
  simp_rw [hexp] at h0
  rw [int_add (f := fun t ↦ (f t) ^ 2 - 2 * I * f t) (g := fun _ ↦ I ^ 2)
      ((hf.pow 2).sub (continuous_const.mul hf)) continuous_const,
    int_sub (f := fun t ↦ (f t) ^ 2) (g := fun t ↦ 2 * I * f t)
      (hf.pow 2) (continuous_const.mul hf), integral_const_mul, integral_const] at h0
  simp only [sub_zero, one_smul] at h0; nlinarith

private lemma periodic_sub_floor {α : Type*} {f : ℝ → α} (hper : Function.Periodic f 1) (t : ℝ) :
    f (t - (⌊t⌋ : ℤ)) = f t := by
  simpa [sub_add_cancel] using (hper.int_mul ⌊t⌋ (t - (⌊t⌋ : ℤ))).symm

/-! ### 5. Compactness, Fenchel--Young strong convergence, and Clarke's dual action principle -/

private lemma embed_galerkin {n N M : ℕ} (G : SmoothConvexGauge n) (hNM : N ≤
    M) (c : ClarkeGalerkinSpace n N) :
    ∃ c' : ClarkeGalerkinSpace n M, clarkeGalerkinQuad c' = clarkeGalerkinQuad c ∧
      clarkeGalerkinDual G c' = clarkeGalerkinDual G c := by
  let c' : ClarkeGalerkinSpace n M := fun k ↦ clarkeExtCoeff c k.1
  have hsubI : IccZ N ⊆ IccZ M := fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega
  have hext (k : ℤ) : clarkeExtCoeff c' k = clarkeExtCoeff c k := by
    simp only [clarkeExtCoeff_apply, c']
    by_cases hM : k ∈ (IccZ M).erase 0
    · simp only [hM, ↓reduceDIte]
    · have hN : k ∉ (IccZ N).erase 0 := fun h ↦ hM <|
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h).1, hsubI (Finset.mem_erase.mp h).2⟩
      simp only [hM, hN, ↓reduceDIte]
  refine ⟨c', ?_, ?_⟩
  · rw [clarkeGalerkinQuad_eq_sum_extCoeff, clarkeGalerkinQuad_eq_sum_extCoeff,
    ← Finset.sum_subset hsubI
      (fun k _ hk ↦ by rw [hext k]; simp [clarkeExtCoeff_apply, hk])]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hext k]
  · simp only [clarkeGalerkinDual_apply]; congr 1
    refine integral_congr fun t _ ↦ congrArg (complexGaugeHStar G) ?_
    rw [clarkeRotDerivLoop_eq_sum_extCoeff, clarkeRotDerivLoop_eq_sum_extCoeff,
      ← Finset.sum_subset hsubI
      (fun k _ hk ↦ by rw [hext k]; simp [clarkeExtCoeff_apply, hk])]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hext k]

private lemma weak_l2_inner_tendsto_zero {n : ℕ} {g : ℝ → CSpace n} (hg_cont : Continuous g)
    (hg_per : Function.Periodic g 1) {ySeq zSeq : ℕ → ℝ → CSpace n} {zStar : ℝ → CSpace n}
    {ρ : ℕ → ℕ} {B : ℝ} (hy_cont : ∀ j, Continuous (ySeq j)) (hz_cont : ∀ j, Continuous (zSeq j))
    (hzStar_cont : Continuous zStar) (hρ_mono : StrictMono ρ)
    (hy_L1 : ∀ j, ∫ t in (0 : ℝ)..1, ‖ySeq j t‖ ≤ B)
    (hunif_z : ∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ t : ℝ, ‖zSeq j t - zStar t‖ < ε)
    (hfourier : ∀ j (k : ℤ), k ∈ IccZ (ρ j + 1) →
      ∫ t in (0 : ℝ)..1, fourierExp (-k) t • ySeq j t =
        ∫ t in (0 : ℝ)..1, fourierExp (-k) t • zSeq j t) :
    Tendsto (fun j ↦ ∫ t in (0 : ℝ)..1, realInnerC (g t) (ySeq j t - zStar t)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨Rz, hRz⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hzStar_cont.continuousOn
  let K₀ : ℝ := max B 0 + max Rz 0 + 1
  have _hK₀ : 0 < K₀ := by dsimp [K₀]; linarith [le_max_right B 0, le_max_right Rz 0]
  obtain ⟨M, a, ha⟩ := exists_trigPoly_approx hg_cont hg_per (show 0 < ε / (2 * K₀) by positivity)
  let p : ℝ → CSpace n := fun t ↦ ∑ k ∈ IccZ M, fourierExp k t • a k
  have hp_cont : Continuous p := continuous_finsetSum _ fun k _ ↦ cont_fe k continuous_const
  obtain ⟨Rp, hRp⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hp_cont.continuousOn
  obtain ⟨J1, hJ1⟩ := hunif_z (ε / (2 * (max Rp 0 + 1))) (by positivity)
  refine ⟨max M J1, fun j hj ↦ ?_⟩
  rw [dist_zero_right, Real.norm_eq_abs]
  have hsplit : ∫ t in (0 : ℝ)..1, realInnerC (g t) (ySeq j t - zStar t) =
      (∫ t in (0 : ℝ)..1, realInnerC (g t - p t) (ySeq j t - zStar t)) +
      ∫ t in (0 : ℝ)..1, realInnerC (p t) (ySeq j t - zStar t) := by
    rw [← int_add (f := fun t ↦ realInnerC (g t - p t) (ySeq j t - zStar t))
      (g := fun t ↦ realInnerC (p t) (ySeq j t - zStar t))
      (cont_inner (hg_cont.sub hp_cont) ((hy_cont j).sub hzStar_cont))
      (cont_inner hp_cont ((hy_cont j).sub hzStar_cont))]
    exact integral_congr fun t _ ↦ by rw [realInnerC_sub_left]; ring
  have hproj : ∫ t in (0 : ℝ)..1, realInnerC (p t) (ySeq j t - zStar t) =
      ∫ t in (0 : ℝ)..1, realInnerC (p t) (zSeq j t - zStar t) := by
    have hMle : M ≤ ρ j + 1 :=
      (le_of_max_le_left hj).trans ((hρ_mono.id_le j).trans (Nat.le_succ _))
    have heq_f (f : ℝ → CSpace n) (hf : Continuous f) :
        ∫ t in (0 : ℝ)..1, realInnerC (p t) (f t) =
          ∑ k ∈ IccZ M, realInnerC (a k) (∫ t in (0 : ℝ)..1, fourierExp (-k) t • f t) := by
      rw [integral_congr fun t _ ↦ show realInnerC (p t) (f t) =
            ∑ k ∈ IccZ M, realInnerC (a k) (fourierExp (-k) t • f t) by
          rw [realInnerC_comm, realInnerC_sum_right]
          exact Finset.sum_congr rfl fun k _ ↦ by
            rw [realInnerC_comm, realInnerC_comm (fourierExp k t • a k), realInnerC_smul_unit,
              star_fourierExp, realInnerC_comm],
        int_sum _ fun k _ ↦ cont_inner continuous_const (cont_fe (-k) hf)]
      exact Finset.sum_congr rfl fun k _ ↦ int_inner_left (a k) (cont_fe (-k) hf)
    rw [heq_f (fun t ↦ ySeq j t - zStar t) ((hy_cont j).sub hzStar_cont),
      heq_f (fun t ↦ zSeq j t - zStar t) ((hz_cont j).sub hzStar_cont)]
    refine Finset.sum_congr rfl fun k hk ↦ congrArg (realInnerC (a k)) ?_
    have hkm : k ∈ IccZ (ρ j + 1) := by rw [Finset.mem_Icc] at hk ⊢; omega
    have hsub (f : ℝ → CSpace n) (hf : Continuous f) :
        ∫ t in (0 : ℝ)..1, fourierExp (-k) t • (f t - zStar t) =
          (∫ t in (0 : ℝ)..1, fourierExp (-k) t • f t) -
            ∫ t in (0 : ℝ)..1, fourierExp (-k) t • zStar t := by
      simp_rw [smul_sub]; exact int_sub (cont_fe (-k) hf) (cont_fe (-k) hzStar_cont)
    rw [hsub _ (hy_cont j), hsub _ (hz_cont j), hfourier j k hkm]
  have hterm1 : |∫ t in (0 : ℝ)..1, realInnerC (g t - p t) (ySeq j t - zStar t)| < ε / 2 := by
    have h1 := (abs_integral_le_integral_abs zero_le_one).trans <|
      int_mono (f := fun t ↦ |realInnerC (g t - p t) (ySeq j t - zStar t)|)
        (g := fun t ↦ (ε / (2 * K₀)) * (‖ySeq j t‖ + max Rz 0))
        (cont_inner (hg_cont.sub hp_cont) ((hy_cont j).sub hzStar_cont)).abs
        (continuous_const.mul ((hy_cont j).norm.add continuous_const)) fun t ht ↦
          (abs_realInnerC_le _ _).trans <| mul_le_mul (by rw [norm_sub_rev]; exact (ha t).le)
            (by linarith [norm_sub_le (ySeq j t) (zStar t), hRz t ht, le_max_left Rz 0])
            (norm_nonneg _) (by positivity)
    rw [integral_const_mul, int_add (f := fun t ↦ ‖ySeq j t‖) (g := fun _ ↦ max Rz 0)
      (hy_cont j).norm continuous_const, integral_const] at h1
    simp only [sub_zero, one_smul] at h1
    have h2 : (ε / (2 * K₀)) * (max B 0 + max Rz 0) < ε / 2 := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) zero_lt_two]; dsimp [K₀]; nlinarith
    have h3 : (ε / (2 * K₀)) * ((∫ t in (0 : ℝ)..1, ‖ySeq j t‖) + max Rz 0) ≤
        (ε / (2 * K₀)) * (max B 0 + max Rz 0) :=
      mul_le_mul_of_nonneg_left (by linarith [hy_L1 j, le_max_left B 0]) (by positivity)
    linarith
  have hterm2 : |∫ t in (0 : ℝ)..1, realInnerC (p t) (zSeq j t - zStar t)| < ε / 2 := by
    have hle := norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := max Rp 0 * (ε / (2 * (max Rp 0 + 1)))) fun t ht ↦ by
        rw [Set.uIoc_of_le zero_le_one] at ht; rw [Real.norm_eq_abs]
        exact (abs_realInnerC_le _ _).trans (mul_le_mul
          ((hRp t ⟨ht.1.le, ht.2⟩).trans (le_max_left _ _))
          (hJ1 j (le_of_max_le_right hj) t).le (norm_nonneg _) (le_max_right _ _))
    rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hle
    exact hle.trans_lt (by rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) zero_lt_two]
                           nlinarith [le_max_right Rp 0])
  rw [hsplit, hproj]; exact (abs_add_le _ _).trans_lt (by linarith)

private lemma gradHC_fourier_tendsto_of_l2 {n : ℕ} (G : SmoothConvexGauge n)
    {ySeq : ℕ → ℝ → CSpace n} {zStar : ℝ → CSpace n} (hy_cont : ∀ j, Continuous (ySeq j))
    (hzStar_cont : Continuous zStar)
    (hE_tend : Tendsto (fun j ↦ ∫ t in (0 : ℝ)..1, ‖ySeq j t - zStar t‖ ^ 2) atTop (𝓝 0)) (k : ℤ) :
    Tendsto (fun j ↦ ∫ t in (0 : ℝ)..1, fourierExp (-k) t • complexGradH G (ySeq j t))
      atTop (𝓝 (∫ t in (0 : ℝ)..1, fourierExp (-k) t • complexGradH G (zStar t))) := by
  obtain ⟨M, hM0, hM⟩ := exists_linear_bound_complexGradH G
  obtain ⟨Rz, hRz⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hzStar_cont.continuousOn
  let R : ℝ := max Rz 0 + 1; have hR_pos : 0 < R := by dsimp [R]; linarith [le_max_right Rz 0]
  have huc := Metric.uniformContinuousOn_iff.mp <|
    (isCompact_closedBall (0 : CSpace n) (R + 1)).uniformContinuousOn_of_continuous
      (continuous_complexGradH G).continuousOn
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := huc (ε / 2) (by positivity)
  let δ : ℝ := min δ₀ 1; have hδ_pos : 0 < δ := lt_min hδ₀_pos zero_lt_one
  let C : ℝ := M * (1 + 2 * R / δ) / δ; have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hE_tend (ε / (2 * (C + 1))) (by positivity)
  refine ⟨J, fun j hj ↦ ?_⟩
  rw [dist_eq_norm, ← int_sub (f := fun t ↦ fourierExp (-k) t • complexGradH G (ySeq j t))
    (g := fun t ↦ fourierExp (-k) t • complexGradH G (zStar t))
    (cont_fe (-k) ((continuous_complexGradH G).comp (hy_cont j)))
      (cont_fe (-k) ((continuous_complexGradH G).comp hzStar_cont))]
  have hpt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖fourierExp (-k) t • complexGradH G (ySeq j t) -
        fourierExp (-k) t • complexGradH G (zStar t)‖ ≤
        ε / 2 + C * ‖ySeq j t - zStar t‖ ^ 2 := by
    rw [← smul_sub, norm_smul, norm_fourierExp, one_mul]
    have hz_R : ‖zStar t‖ ≤ R := (hRz t ht).trans (by dsimp [R]; linarith [le_max_left Rz 0])
    have htri := norm_add_le (ySeq j t - zStar t) (zStar t); rw [sub_add_cancel] at htri
    by_cases hlt : ‖ySeq j t - zStar t‖ < δ
    · have hd := hδ₀ (ySeq j t)
        (mem_closedBall_zero_iff.mpr (by linarith [hlt.trans_le (min_le_right δ₀ 1)]))
        (zStar t) (mem_closedBall_zero_iff.mpr (by linarith))
        (by rw [dist_eq_norm]; exact hlt.trans_le (min_le_left δ₀ 1))
      rw [dist_eq_norm] at hd; linarith [mul_nonneg hC_nn (sq_nonneg ‖ySeq j t - zStar t‖)]
    · push Not at hlt
      have h2R : 2 * R ≤ (2 * R / δ) * ‖ySeq j t - zStar t‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ_pos]; nlinarith
      have h1 := mul_le_mul_of_nonneg_left ((one_le_div hδ_pos).mpr hlt)
        (show 0 ≤ (1 + 2 * R / δ) * ‖ySeq j t - zStar t‖ by positivity)
      have hquad : (1 + 2 * R / δ) * ‖ySeq j t - zStar t‖ ≤
          (1 + 2 * R / δ) / δ * ‖ySeq j t - zStar t‖ ^ 2 := by
        linarith [show (1 + 2 * R / δ) * ‖ySeq j t - zStar t‖ * (‖ySeq j t - zStar t‖ / δ) =
          (1 + 2 * R / δ) / δ * ‖ySeq j t - zStar t‖ ^ 2 by ring]
      have h1' := (norm_sub_le _ _).trans (add_le_add (hM (ySeq j t)) (hM (zStar t)))
      have h3 := mul_le_mul_of_nonneg_left (show ‖ySeq j t - zStar t‖ + 2 * R ≤
        (1 + 2 * R / δ) / δ * ‖ySeq j t - zStar t‖ ^ 2 by linarith) hM0
      have : M * ((1 + 2 * R / δ) / δ * ‖ySeq j t - zStar t‖ ^ 2) =
          C * ‖ySeq j t - zStar t‖ ^ 2 := by dsimp [C]; ring
      nlinarith
  have hle := (norm_integral_le_integral_norm zero_le_one).trans <|
    int_mono (f := fun t ↦ ‖fourierExp (-k) t • complexGradH G (ySeq j t) -
        fourierExp (-k) t • complexGradH G (zStar t)‖)
      (g := fun t ↦ ε / 2 + C * ‖ySeq j t - zStar t‖ ^ 2)
      ((cont_fe (-k) ((continuous_complexGradH G).comp (hy_cont j))).sub
        (cont_fe (-k) ((continuous_complexGradH G).comp hzStar_cont))).norm
      (continuous_const.add (continuous_const.mul (((hy_cont j).sub hzStar_cont).norm.pow 2))) hpt
  rw [int_add (f := fun _ ↦ ε / 2) (g := fun t ↦ C * ‖ySeq j t - zStar t‖ ^ 2) continuous_const
      (continuous_const.mul (((hy_cont j).sub hzStar_cont).norm.pow 2)),
    integral_const, integral_const_mul] at hle
  simp only [sub_zero, one_smul] at hle
  have hEj : ∫ t in (0 : ℝ)..1, ‖ySeq j t - zStar t‖ ^ 2 < ε / (2 * (C + 1)) := by
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, ‖ySeq j t - zStar t‖ ^ 2 :=
      integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
    simpa [Real.dist_eq, abs_of_nonneg hnn] using hJ j hj
  have : C * (ε / (2 * (C + 1))) < ε / 2 := by
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) zero_lt_two]; nlinarith
  linarith [mul_le_mul_of_nonneg_left hEj.le hC_nn]

/-- **Clarke's Dual Action Principle:** for every smooth strictly convex body
$K \subseteq \mathbb{R}^n \times \mathbb{R}^n$ ($n \ge 1$) with EHZ capacity
$c_K = c_{\mathrm{EHZ}}(K) \in (0, \infty)$, there exists a $C^1$ $1$-periodic closed
characteristic $z$ on $\partial K$ satisfying
$(-J \dot z)(t) = 2 c_K \nabla H(z(t))$ and $\mathcal{A}(z) = c_K$. -/
theorem exists_clarke_minimizing_characteristic {n : ℕ} [NeZero n] (G : SmoothConvexGauge n) :
    ∃ z : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      ContDiff ℝ 1 z ∧ Function.Periodic z 1 ∧ (∀ t, G.j (z t) = 1) ∧
      (∀ t, ((deriv z t).2, -(deriv z t).1) = (2 * (ehzCapacity G.K).toReal) • G.gradH (z t)) ∧
      symplecticLoopAction z = (ehzCapacity G.K).toReal := by
  set cK : ℝ := (ehzCapacity G.K).toReal
  have hcap := ehzCapacity_pos_and_ne_top_of_smoothConvexGauge G
  have hcK_pos : 0 < cK := ENNReal.toReal_pos hcap.1.ne' hcap.2
  choose cMin hcMin_quad hcMin_opt hcMin_el using fun N : ℕ ↦
    exists_clarkeGalerkin_minimizer G (Nat.succ_pos N)
  let μ : ℕ → ℝ := fun N ↦ clarkeGalerkinDual G (cMin N)
  have hμ_ge (N : ℕ) : cK ≤ μ N := by
    have hle := ehzCapacity_toReal_le_dualAction G
      (isClarkeLoop_of_clarkeGalerkinQuad_eq_one (hcMin_quad N))
    have heq : (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1,
        G.HStar ((deriv (fun t ↦ (phaseComplexEquiv n).symm (clarkeTrigLoop (cMin N) t)) t).2,
          -(deriv (fun t ↦ (phaseComplexEquiv n).symm (clarkeTrigLoop (cMin N) t)) t).1) = μ N := by
      simp only [μ, clarkeGalerkinDual_apply]; congr 1; refine integral_congr fun t _ ↦ ?_
      have hd : HasDerivAt (fun s ↦ (phaseComplexEquiv n).symm (clarkeTrigLoop (cMin N) s))
          ((phaseComplexEquiv n).symm (Complex.I • clarkeRotDerivLoop (cMin N) t)) t :=
        (phaseComplexEquiv n).symm.hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_clarkeTrigLoop (cMin N) t)
      rw [hd.deriv, rot_phaseComplexEquiv_symm_I_smul, complexGaugeHStar_apply]
    linarith
  have hμ_anti : Antitone μ := fun N M hNM ↦ by
    obtain ⟨c', hc'_q, hc'_d⟩ := embed_galerkin G (Nat.add_le_add_right hNM 1) (cMin N)
    exact (hcMin_opt M c' (hc'_q.trans (hcMin_quad N))).trans_eq hc'_d
  have hμ_tend : Tendsto μ atTop (𝓝 cK) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₀, c₀, _, hc₀_q, hc₀_lt⟩ := exists_clarkeGalerkin_near_ehzCapacity G hε
    refine ⟨N₀, fun N hN ↦ ?_⟩
    obtain ⟨c', hc'_q, hc'_d⟩ := embed_galerkin G (by omega : N₀ ≤ N + 1) c₀
    have hle : μ N ≤ clarkeGalerkinDual G c₀ := (hcMin_opt N c' (hc'_q.trans hc₀_q)).trans_eq hc'_d
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hμ_ge N))]; linarith
  obtain ⟨α₁, hα₁, hlo⟩ := exists_complexGaugeHStar_lower_bound G
  let C₁ : ℝ := Real.sqrt ((2 / α₁) * μ 0); have hμ0_pos : 0 < μ 0 := hcK_pos.trans_le (hμ_ge 0)
  let cSeq : ℕ → ℤ → CSpace n := fun N k ↦ if _ : 1 ≤ N then clarkeExtCoeff (cMin (N - 1)) k else 0
  have hsupp (N : ℕ) (k : ℤ) (hk : (N : ℤ) < |k|) : cSeq N k = 0 := by
    dsimp [cSeq]; split_ifs with hN
    · have hnot : k ∉ (IccZ (N - 1 + 1)).erase 0 := by
        rw [Finset.mem_erase, Finset.mem_Icc]; intro ⟨_, h1, h2⟩
        have : |k| ≤ (N : ℤ) := abs_le.mpr ⟨by omega, by omega⟩; omega
      simp only [clarkeExtCoeff_apply, hnot, ↓reduceDIte]
    · rfl
  have hH1 (N : ℕ) : ∑ k ∈ IccZ N, (1 + |(k : ℝ)|) ^ 2 * ‖cSeq N k‖ ^ 2 ≤ C₁ ^ 2 := by
    by_cases hN : 1 ≤ N
    · have hIcc : IccZ N = IccZ (N - 1 + 1) := by congr 1; omega
      have hsum : ∑ k ∈ IccZ (N - 1 + 1), (1 + |(k : ℝ)|) ^ 2 * ‖cSeq N k‖ ^ 2 =
          ∑ k ∈ IccZ (N - 1 + 1), (1 + |(k : ℝ)|) ^ 2 * ‖clarkeExtCoeff (cMin (N - 1)) k‖ ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ by simp [cSeq, hN]
      rw [hIcc, hsum]
      exact (h1_bound_of_clarkeGalerkinDual G hα₁ hlo (cMin (N - 1))).trans <| by
        rw [Real.sq_sqrt (by positivity)]
        exact mul_le_mul_of_nonneg_left (hμ_anti (Nat.zero_le _)) (by positivity)
    · have : N = 0 := by omega
      subst this; simp [cSeq, sq_nonneg]
  obtain ⟨σ₀, cStar, hσ₀_mono, _, _, hcoeff_tend, hxStar_cont, hxStar_per, hxStar_coeff,
    hunif_x₀, _⟩ := exists_subseq_h1_convergent (Real.sqrt_nonneg _) cSeq hsupp hH1
  let σ : ℕ → ℕ := fun j ↦ σ₀ (j + 1) - 1
  have hσ_pos (j : ℕ) : 1 ≤ σ₀ (j + 1) := (Nat.succ_pos j).trans_le (hσ₀_mono.id_le (j + 1))
  have hσ_succ (j : ℕ) : σ j + 1 = σ₀ (j + 1) := by have := hσ_pos j; dsimp [σ]; omega
  have hσ_mono : StrictMono σ := fun a b hab ↦ by
    have := hσ₀_mono (Nat.add_lt_add_right hab 1); have := hσ_succ a; have := hσ_succ b; omega
  let xStar : ℝ → CSpace n := fun t ↦ ∑' k : ℤ, fourierExp k t • cStar k
  have hxStar_per' : Function.Periodic xStar 1 := fun t ↦ hxStar_per t
  let wSeq : ℕ → ℝ → CSpace n := fun j t ↦ clarkeRotDerivLoop (cMin (σ j)) t
  let ySeq : ℕ → ℝ → CSpace n := fun j t ↦ complexGradHStar G (wSeq j t)
  let aSeq : ℕ → CSpace n := fun j ↦ ∫ t in (0 : ℝ)..1, ySeq j t
  have hw_L1 (j : ℕ) : ∫ t in (0 : ℝ)..1, ‖wSeq j t‖ ≤ C₁ := by
    have h1 := int_mono (f := fun t ↦ α₁ * ‖wSeq j t‖ ^ 2) (g :=
      fun t ↦ complexGaugeHStar G (wSeq j t))
      (continuous_const.mul ((continuous_clarkeRotDerivLoop _).norm.pow 2))
        ((continuous_complexGaugeHStar G).comp (continuous_clarkeRotDerivLoop _))
      fun t _ ↦ hlo (wSeq j t)
    rw [integral_const_mul] at h1
    have h2 : ∫ t in (0 : ℝ)..1, complexGaugeHStar G (wSeq j t) = 2 * μ (σ j) := by
      simp only [μ, clarkeGalerkinDual_apply, wSeq]; ring
    exact Real.le_sqrt_of_sq_le
      ((sq_integral_le_integral_sq (continuous_clarkeRotDerivLoop _).norm).trans <| by
      have := hμ_anti (Nat.zero_le (σ j)); rw [div_mul_eq_mul_div, le_div_iff₀' hα₁]; linarith)
  have hy_L1 (j : ℕ) : ∫ t in (0 : ℝ)..1, ‖ySeq j t‖ ≤ G.strongConvexConst⁻¹ * C₁ := by
    have h1 := int_mono (f := fun t ↦ ‖ySeq j t‖) (g := fun t ↦ G.strongConvexConst⁻¹ * ‖wSeq j t‖)
      ((continuous_complexGradHStar G).comp (continuous_clarkeRotDerivLoop _)).norm
      (continuous_const.mul (continuous_clarkeRotDerivLoop _).norm)
      fun t _ ↦ by simpa [ySeq,
        complexGradHStar_zero] using norm_complexGradHStar_sub_le G (wSeq j t) 0
    rw [integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hw_L1 j) (inv_nonneg.mpr G.strongConvexConst_pos.le))
  obtain ⟨aStar, _, τ, hτ_mono, ha_tend⟩ :=
    (isCompact_closedBall (0 : CSpace n) (G.strongConvexConst⁻¹ * C₁)).tendsto_subseq fun j ↦
      mem_closedBall_zero_iff.mpr ((norm_integral_le_integral_norm zero_le_one).trans (hy_L1 j))
  let ρ : ℕ → ℕ := σ ∘ τ
  have hρ_mono : StrictMono ρ := hσ_mono.comp hτ_mono
  have hμρ_tend : Tendsto (fun j ↦ μ (ρ j)) atTop (𝓝 cK) := hμ_tend.comp hρ_mono.tendsto_atTop
  have hunif_x (ε : ℝ) (hε : 0 < ε) : ∃ J : ℕ, ∀ j ≥ J, ∀ t : ℝ,
      ‖clarkeTrigLoop (cMin (ρ j)) t - xStar t‖ < ε := by
    obtain ⟨J, hJ⟩ := hunif_x₀ ε hε; refine ⟨J, fun j hj t ↦ ?_⟩
    have h1 := hJ (τ j + 1) (hj.trans ((hτ_mono.id_le j).trans (Nat.le_succ _))) t
    have hpos := hσ_pos (τ j)
    rwa [show (∑ k ∈ IccZ (σ₀ (τ j + 1)), fourierExp k t • cSeq (σ₀ (τ j + 1)) k) =
        clarkeTrigLoop (cMin (ρ j)) t by
      dsimp only [ρ, Function.comp_apply]; rw [clarkeTrigLoop_eq_sum_extCoeff]
      exact Finset.sum_congr (by rw [Nat.succ_eq_add_one, hσ_succ (τ j)]) fun k _ ↦ by
        simp [cSeq, hpos, σ] ] at h1
  let zSeq : ℕ → ℝ → CSpace n :=
    fun j t ↦ aSeq (τ j) + (2 * μ (ρ j)) • clarkeTrigLoop (cMin (ρ j)) t
  let zStar : ℝ → CSpace n := fun t ↦ aStar + (2 * cK) • xStar t
  have hzSeq_cont (j : ℕ) : Continuous (zSeq j) :=
    continuous_const.add (continuous_const.fun_smul (continuous_clarkeTrigLoop (cMin (ρ j))))
  have hzStar_cont : Continuous zStar :=
    continuous_const.add (continuous_const.fun_smul hxStar_cont)
  have hzStar_per : Function.Periodic zStar 1 := fun t ↦ by dsimp [zStar]; rw [hxStar_per' t]
  have hunif_z (ε : ℝ) (hε : 0 < ε) : ∃ J : ℕ, ∀ j ≥ J, ∀ t : ℝ, ‖zSeq j t - zStar t‖ < ε := by
    obtain ⟨Rx, hRx⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hxStar_cont.continuousOn
    have hx_all (t : ℝ) : ‖xStar t‖ ≤ max Rx 0 := by
      rw [← periodic_sub_floor hxStar_per' t]
      exact (hRx _ ⟨sub_nonneg.mpr (Int.floor_le t),
        (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t)).le⟩).trans (le_max_left _ _)
    obtain ⟨J1, hJ1⟩ := Metric.tendsto_atTop.mp ha_tend (ε / 3) (by positivity)
    obtain ⟨J2, hJ2⟩ := Metric.tendsto_atTop.mp hμρ_tend (ε / (6 * (max Rx 0 + 1))) (by positivity)
    obtain ⟨J3, hJ3⟩ := hunif_x (ε / (6 * (μ 0 + 1))) (by positivity)
    refine ⟨max J1 (max J2 J3), fun j hj t ↦ ?_⟩
    rw [show zSeq j t - zStar t = (aSeq (τ j) - aStar) +
        (2 * μ (ρ j)) • (clarkeTrigLoop (cMin (ρ j)) t - xStar t) +
        (2 * (μ (ρ j) - cK)) • xStar t by dsimp [zSeq, zStar]; module]
    have h1 : ‖aSeq (τ j) - aStar‖ < ε / 3 := by
      simpa [dist_eq_norm] using hJ1 j (le_of_max_le_left hj)
    have h2 : ‖(2 * μ (ρ j)) • (clarkeTrigLoop (cMin (ρ j)) t - xStar t)‖ < ε / 3 := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hμ_ge (ρ j)])]
      have := hμ_anti (Nat.zero_le (ρ j))
      have := hJ3 j (le_of_max_le_right (le_of_max_le_right hj)) t
      have : 2 * (μ 0 + 1) * (ε / (6 * (μ 0 + 1))) = ε / 3 := by field_simp; ring
      nlinarith [norm_nonneg (clarkeTrigLoop (cMin (ρ j)) t - xStar t), hμ_ge (ρ j)]
    have h3 : ‖(2 * (μ (ρ j) - cK)) • xStar t‖ < ε / 3 := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
      have : |μ (ρ j) - cK| < ε / (6 * (max Rx 0 + 1)) := by
        simpa [Real.dist_eq] using hJ2 j (le_of_max_le_left (le_of_max_le_right hj))
      have hp : (0 : ℝ) < max Rx 0 + 1 := by positivity
      have : 2 * (ε / (6 * (max Rx 0 + 1))) * (max Rx 0 + 1) = ε / 3 := by field_simp [hp.ne']; ring
      nlinarith [hx_all t, abs_nonneg (μ (ρ j) - cK), norm_nonneg (xStar t)]
    linarith [norm_add_le ((aSeq (τ j) - aStar) +
      (2 * μ (ρ j)) • (clarkeTrigLoop (cMin (ρ j)) t - xStar t))
        ((2 * (μ (ρ j) - cK)) • xStar t),
      norm_add_le (aSeq (τ j) - aStar) ((2 * μ (ρ j)) • (clarkeTrigLoop (cMin (ρ j)) t - xStar t))]
  have hpair_tend : Tendsto (fun j ↦ ∫ t in (0 : ℝ)..1,
      realInnerC (zStar t) (wSeq (τ j) t)) atTop (𝓝 (4 * cK)) := by
    have hz_pair (j : ℕ) : ∫ t in (0 : ℝ)..1, realInnerC (zSeq j t) (wSeq (τ j) t) =
        4 * μ (ρ j) := by
      have hcongr (t : ℝ) : realInnerC (zSeq j t) (wSeq (τ j) t) =
          realInnerC (aSeq (τ j)) (wSeq (τ j) t) +
            (2 * μ (ρ j)) * realInnerC (clarkeTrigLoop (cMin (ρ j)) t) (wSeq (τ j) t) := by
        dsimp [zSeq]; rw [realInnerC_add_left, realInnerC_real_smul_left]
      rw [integral_congr fun t _ ↦ hcongr t,
        int_add (f := fun t ↦ realInnerC (aSeq (τ j)) (wSeq (τ j) t))
          (g := fun t ↦ (2 * μ (ρ j)) * realInnerC (clarkeTrigLoop (cMin (ρ j)) t) (wSeq (τ j) t))
          (cont_inner continuous_const (continuous_clarkeRotDerivLoop _))
          (continuous_const.mul
            (cont_inner (continuous_clarkeTrigLoop _) (continuous_clarkeRotDerivLoop _))),
        int_inner_left _ (continuous_clarkeRotDerivLoop _), integral_clarkeRotDerivLoop_eq_zero,
          realInnerC_zero_right, zero_add,
        integral_const_mul]
      dsimp only [wSeq, ρ,
        Function.comp_apply]; rw [integral_realInnerC_clarkeTrigLoop_rotDerivLoop, hcMin_quad]; ring
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨J1, hJ1⟩ := Metric.tendsto_atTop.mp (hμρ_tend.const_mul 4) (ε / 2) (by positivity)
    obtain ⟨J2, hJ2⟩ := hunif_z (ε / (2 * (C₁ + 1))) (by positivity)
    refine ⟨max J1 J2, fun j hj ↦ ?_⟩
    have hdiff : (∫ t in (0 : ℝ)..1, realInnerC (zStar t) (wSeq (τ j) t)) - 4 * μ (ρ j) =
        ∫ t in (0 : ℝ)..1, realInnerC (zStar t - zSeq j t) (wSeq (τ j) t) := by
      rw [← hz_pair j, ← int_sub (cont_inner hzStar_cont (continuous_clarkeRotDerivLoop _))
        (cont_inner (hzSeq_cont j) (continuous_clarkeRotDerivLoop _))]
      exact integral_congr fun t _ ↦ (realInnerC_sub_left _ _ _).symm
    have hdiff_le := (abs_integral_le_integral_abs zero_le_one).trans <|
      int_mono (f := fun t ↦ |realInnerC (zStar t - zSeq j t) (wSeq (τ j) t)|)
        (g := fun t ↦ (ε / (2 * (C₁ + 1))) * ‖wSeq (τ j) t‖)
        (cont_inner (hzStar_cont.sub (hzSeq_cont j)) (continuous_clarkeRotDerivLoop _)).abs
        (continuous_const.mul (continuous_clarkeRotDerivLoop _).norm) fun t _ ↦
          (abs_realInnerC_le _ _).trans (mul_le_mul_of_nonneg_right
            (by rw [norm_sub_rev]; exact (hJ2 j (le_of_max_le_right hj) t).le) (norm_nonneg _))
    rw [integral_const_mul] at hdiff_le
    have h1 := hJ1 j (le_of_max_le_left hj); rw [Real.dist_eq] at h1 ⊢
    have h2 : ε / (2 * (C₁ + 1)) * C₁ < ε / 2 := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) zero_lt_two]
      nlinarith [Real.sqrt_nonneg ((2 / α₁) * μ 0)]
    have htri := abs_add_le ((∫ t in (0 : ℝ)..1,
      realInnerC (zStar t) (wSeq (τ j) t)) - 4 * μ (ρ j)) (4 * μ (ρ j) - 4 * cK)
    rw [sub_add_sub_cancel, hdiff] at htri
    linarith [mul_le_mul_of_nonneg_left (hw_L1 (τ j)) (show 0 ≤ ε / (2 * (C₁ + 1)) by positivity)]
  have hfourier_yz (j : ℕ) (k : ℤ) (hk : k ∈ IccZ (ρ j + 1)) :
      ∫ t in (0 : ℝ)..1, fourierExp (-k) t • ySeq (τ j) t =
        ∫ t in (0 : ℝ)..1, fourierExp (-k) t • zSeq j t := by
    have hcongr (t : ℝ) : fourierExp (-k) t • zSeq j t = fourierExp (-k) t • aSeq (τ j) +
        (2 * μ (ρ j)) • (fourierExp (-k) t • clarkeTrigLoop (cMin (ρ j)) t) := by
      dsimp [zSeq]; rw [smul_add, smul_comm]
    have hcongr2 (t : ℝ) : fourierExp (-k) t • clarkeTrigLoop (cMin (ρ j)) t =
        fourierExp (-k) t • ∑ l ∈ IccZ (ρ j +
          1), fourierExp l t • clarkeExtCoeff (cMin (ρ j)) l := by
      rw [clarkeTrigLoop_eq_sum_extCoeff]
    have hz_coeff : ∫ t in (0 : ℝ)..1, fourierExp (-k) t • zSeq j t =
        (if k = 0 then aSeq (τ j) else 0) + (2 * μ (ρ j)) • clarkeExtCoeff (cMin (ρ j)) k := by
      rw [integral_congr fun t _ ↦ hcongr t,
        int_add (f := fun t ↦ fourierExp (-k) t • aSeq (τ j))
          (g := fun t ↦ (2 * μ (ρ j)) • (fourierExp (-k) t • clarkeTrigLoop (cMin (ρ j)) t))
          (cont_fe (-k) continuous_const)
            (continuous_const.fun_smul (cont_fe (-k) (continuous_clarkeTrigLoop _))),
        integral_fourierExp_smul_const, integral_smul, integral_congr fun t _ ↦ hcongr2 t,
        int_fe_poly _ _ hk]
      by_cases hk0 : k = 0 <;> simp [hk0]
    rw [hz_coeff]
    by_cases hk0 : k = 0
    · subst hk0; simp [aSeq, clarkeExtCoeff_zero]
    · have hkm : k ∈ (IccZ (ρ j + 1)).erase 0 := Finset.mem_erase.mpr ⟨hk0, hk⟩
      simp only [hk0, ↓reduceIte, zero_add, clarkeExtCoeff_apply, hkm,
        ↓reduceDIte]; exact hcMin_el (ρ j) ⟨k, hkm⟩
  have hweak_tend : Tendsto (fun j ↦ ∫ t in (0 : ℝ)..1,
      realInnerC (complexGradH G (zStar t)) (ySeq (τ j) t - zStar t)) atTop (𝓝 0) :=
    weak_l2_inner_tendsto_zero ((continuous_complexGradH G).comp hzStar_cont)
      (fun t ↦ by simp [hzStar_per t])
      (fun j ↦ (continuous_complexGradHStar G).comp (continuous_clarkeRotDerivLoop (cMin (ρ j))))
      hzSeq_cont hzStar_cont hρ_mono
      (fun j ↦ hy_L1 (τ j)) hunif_z hfourier_yz
  let Eseq : ℕ → ℝ := fun j ↦ ∫ t in (0 : ℝ)..1, ‖ySeq (τ j) t - zStar t‖ ^ 2
  have hHc (j : ℕ) : ∫ t in (0 : ℝ)..1, complexGaugeHStar G (wSeq (τ j) t) = 2 * μ (ρ j) := by
    simp only [μ, clarkeGalerkinDual_apply, wSeq, ρ, Function.comp_apply]; ring
  have hcE (j : ℕ) : Continuous fun t ↦ (G.strongConvexConst / 2) * ‖ySeq (τ j) t - zStar t‖ ^ 2 :=
    continuous_const.mul ((((continuous_complexGradHStar G).comp
      (continuous_clarkeRotDerivLoop (cMin (ρ j)))).sub
      hzStar_cont).norm.pow 2)
  have hA (j : ℕ) : (∫ t in (0 : ℝ)..1, complexGaugeH G (zStar t)) +
      (∫ t in (0 : ℝ)..1, realInnerC (complexGradH G (zStar t)) (ySeq (τ j) t - zStar t)) +
      (G.strongConvexConst / 2) * Eseq j ≤ 2 * μ (ρ j) := by
    have hc1 : Continuous fun t ↦ complexGaugeH G (zStar t) :=
      (continuous_complexGaugeH G).comp hzStar_cont
    have hc2 : Continuous fun t ↦ realInnerC (complexGradH G (zStar t)) (ySeq (τ j) t - zStar t) :=
      cont_inner ((continuous_complexGradH G).comp hzStar_cont)
        (((continuous_complexGradHStar G).comp
          (continuous_clarkeRotDerivLoop (cMin (ρ j)))).sub hzStar_cont)
    have hmono := int_mono (f := fun t ↦ (complexGaugeH G (zStar t) +
        realInnerC (complexGradH G (zStar t)) (ySeq (τ j) t - zStar t)) +
        (G.strongConvexConst / 2) * ‖ySeq (τ j) t - zStar t‖ ^ 2)
      (g := fun t ↦ complexGaugeHStar G (wSeq (τ j) t)) ((hc1.fun_add hc2).fun_add (hcE j))
      ((continuous_complexGaugeHStar G).comp (continuous_clarkeRotDerivLoop (cMin (ρ j))))
      fun t _ ↦ by
        simpa [ySeq, complexGaugeH_complexGradHStar] using complexGaugeH_ge_strong G (ySeq (τ j) t)
          (zStar t)
    rw [int_add (hc1.fun_add hc2) (hcE j), int_add hc1 hc2, integral_const_mul, hHc j] at hmono
    linarith
  have hB (j : ℕ) : (∫ t in (0 : ℝ)..1, realInnerC (zStar t) (wSeq (τ j) t)) +
      (G.strongConvexConst / 2) * Eseq j ≤
        (∫ t in (0 : ℝ)..1, complexGaugeH G (zStar t)) + 2 * μ (ρ j) := by
    have hc1 : Continuous fun t ↦ realInnerC (zStar t) (wSeq (τ j) t) :=
      cont_inner hzStar_cont (continuous_clarkeRotDerivLoop (cMin (ρ j)))
    have hc3 : Continuous fun t ↦ complexGaugeH G (zStar t) :=
      (continuous_complexGaugeH G).comp hzStar_cont
    have hc4 : Continuous fun t ↦ complexGaugeHStar G (wSeq (τ j) t) :=
      (continuous_complexGaugeHStar G).comp (continuous_clarkeRotDerivLoop (cMin (ρ j)))
    have hmono := int_mono (f := fun t ↦ realInnerC (zStar t) (wSeq (τ j) t) +
        (G.strongConvexConst / 2) * ‖ySeq (τ j) t - zStar t‖ ^ 2)
      (g := fun t ↦ complexGaugeH G (zStar t) +
        complexGaugeHStar G (wSeq (τ j) t)) (hc1.add (hcE j)) (hc3.add hc4)
      fun t _ ↦ by
        have := fenchel_young_strong_complex G (zStar t) (wSeq (τ j) t); rwa [norm_sub_rev] at this
    rw [int_add hc1 (hcE j), int_add hc3 hc4, integral_const_mul, hHc j] at hmono; linarith
  have hE_tend : Tendsto Eseq atTop (𝓝 0) := by
    have hupper : Tendsto (fun j ↦ G.strongConvexConst⁻¹ * (4 * μ (ρ j) -
        (∫ t in (0 : ℝ)..1, realInnerC (zStar t) (wSeq (τ j) t)) -
        ∫ t in (0 : ℝ)..1, realInnerC (complexGradH G (zStar t)) (ySeq (τ j) t - zStar t)))
        atTop (𝓝 0) := by
      simpa using (((hμρ_tend.const_mul 4).sub hpair_tend).sub hweak_tend).const_mul
        G.strongConvexConst⁻¹
    exact squeeze_zero (fun j ↦ integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)
      (fun j ↦ by rw [inv_mul_eq_div, le_div_iff₀' G.strongConvexConst_pos]; linarith [hA j, hB j])
      hupper
  have hint_HC : ∫ t in (0 : ℝ)..1, complexGaugeH G (zStar t) = 2 * cK := by
    have hle1 := le_of_tendsto_of_tendsto
      (by simpa using (tendsto_const_nhds.add hweak_tend).add (hE_tend.const_mul _))
      (hμρ_tend.const_mul 2) (Eventually.of_forall hA)
    have hle2 := le_of_tendsto_of_tendsto (by simpa using hpair_tend.add (hE_tend.const_mul _))
      (tendsto_const_nhds.add (hμρ_tend.const_mul 2)) (Eventually.of_forall hB)
    linarith
  have hgrad_fourier (k : ℤ) : ∫ t in (0 : ℝ)..1, fourierExp (-k) t • complexGradH G (zStar t) =
      (2 * Real.pi * (k : ℝ)) • cStar k := by
    have htend1 : Tendsto (fun j ↦ ∫ t in (0 : ℝ)..1, fourierExp (-k) t • wSeq (τ j) t)
        atTop (𝓝 (∫ t in (0 : ℝ)..1, fourierExp (-k) t • complexGradH G (zStar t))) :=
      (gradHC_fourier_tendsto_of_l2 G
        (fun j ↦ (continuous_complexGradHStar G).comp (continuous_clarkeRotDerivLoop (cMin (ρ j))))
        hzStar_cont hE_tend k).congr fun j ↦ integral_congr fun t _ ↦ by
          simp [complexGradH_complexGradHStar]; rfl
    have htend2 : Tendsto (fun j ↦ ∫ t in (0 : ℝ)..1, fourierExp (-k) t • wSeq (τ j) t)
        atTop (𝓝 ((2 * Real.pi * (k : ℝ)) • cStar k)) := by
      refine (((hcoeff_tend k).comp (hτ_mono.add_const 1).tendsto_atTop).const_smul _).congr' ?_
      filter_upwards [eventually_ge_atTop k.natAbs] with j hj
      have hkm : k ∈ IccZ (ρ j + 1) := by
        have := hj.trans ((hρ_mono.id_le j).trans (Nat.le_succ _)); rw [Finset.mem_Icc]; omega
      have hpos := hσ_pos (τ j)
      have hw_eq (t : ℝ) : fourierExp (-k) t • wSeq (τ j) t = fourierExp (-k) t •
          ∑ l ∈ IccZ (ρ j + 1),
            fourierExp l t • ((2 * Real.pi * (l : ℝ)) • clarkeExtCoeff (cMin (ρ j)) l) := by
        dsimp [wSeq, ρ]; rw [clarkeRotDerivLoop_eq_sum_extCoeff]
      dsimp only [Function.comp_apply]
      rw [show cSeq (σ₀ (τ j + 1)) k = clarkeExtCoeff (cMin (ρ j)) k by simp [cSeq, hpos, ρ, σ],
        integral_congr fun t _ ↦ hw_eq t, int_fe_poly _ _ hkm]
    exact tendsto_nhds_unique htend1 htend2
  have hzStar_deriv : ∀ t : ℝ,
    HasDerivAt zStar (Complex.I • ((2 * cK) • complexGradH G (zStar t))) t :=
    hasDerivAt_of_weak_fourier_eq hzStar_cont hzStar_per
      (continuous_const.fun_smul ((continuous_complexGradH G).comp hzStar_cont))
        (fun t ↦ by simp [hzStar_per t])
      (cStar := fun k ↦ (if k = 0 then aStar else 0) + (2 * cK) • cStar k)
      (fun k ↦ by
        have hcongr (t : ℝ) : fourierExp (-k) t • zStar t = fourierExp (-k) t • aStar +
            (2 * cK) • (fourierExp (-k) t • xStar t) := by dsimp [zStar]; rw [smul_add, smul_comm]
        rw [integral_congr fun t _ ↦ hcongr t,
          int_add (f := fun t ↦ fourierExp (-k) t • aStar)
            (g := fun t ↦ (2 * cK) • (fourierExp (-k) t • xStar t))
            (cont_fe (-k) continuous_const) (continuous_const.fun_smul (cont_fe (-k) hxStar_cont)),
          integral_fourierExp_smul_const, integral_smul, hxStar_coeff k]; simp [neg_eq_zero])
      (fun k ↦ by
        rw [integral_congr fun t _ ↦ by rw [smul_comm], integral_smul, hgrad_fourier k]
        by_cases hk0 : k = 0
        · subst hk0; simp
        · simp only [hk0, ↓reduceIte, zero_add]; rw [smul_comm])
  have hHC_const (t : ℝ) : complexGaugeH G (zStar t) = 2 * cK := by
    have hderiv0 (s : ℝ) : HasDerivAt (fun u ↦ complexGaugeH G (zStar u)) 0 s :=
      ((hasFDerivAt_complexGaugeH G (zStar s)).comp_hasDerivAt s (hzStar_deriv s)).congr_deriv <| by
        rw [realInnerCLM_apply, ← smul_comm (2 * cK) Complex.I, realInnerC_real_smul_right,
          realInnerC_comm, realInnerC_I_smul_self, mul_zero]
    have hconst (s : ℝ) : complexGaugeH G (zStar s) = complexGaugeH G (zStar 0) :=
      is_const_of_deriv_eq_zero (fun u ↦ (hderiv0 u).differentiableAt)
        (fun u ↦ (hderiv0 u).deriv) s 0
    have hval0 : complexGaugeH G (zStar 0) = 2 * cK := by
      have h := hint_HC; simp_rw [hconst] at h; simpa using h
    rw [hconst t, hval0]
  have hj_zStar (t : ℝ) : G.j ((phaseComplexEquiv n).symm (zStar t)) = 2 * Real.sqrt cK := by
    have h1 := hHC_const t; rw [complexGaugeH_apply, G.H_apply] at h1
    have : (G.j ((phaseComplexEquiv n).symm (zStar t))) ^ 2 = (2 * Real.sqrt cK) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hcK_pos.le]; linarith
    nlinarith [G.j_nonneg ((phaseComplexEquiv n).symm (zStar t)), Real.sqrt_nonneg cK]
  let α : ℝ := (2 * Real.sqrt cK)⁻¹; have hα_pos : 0 < α := by positivity
  let z : ℝ → Phase n := fun t ↦ α • (phaseComplexEquiv n).symm (zStar t)
  have hz_deriv (t : ℝ) : HasDerivAt z
      ((phaseComplexEquiv n).symm (Complex.I • ((2 * cK) • complexGradH G (α • zStar t)))) t :=
    (((phaseComplexEquiv n).symm.hasFDerivAt.comp_hasDerivAt t
      (hzStar_deriv t)).const_smul α).congr_deriv <| by
      change α • (phaseComplexEquiv n).symm _ = _
      rw [← map_smul, smul_comm α Complex.I, smul_comm α (2 * cK), ← complexGradH_smul G hα_pos.le]
  have hz_c1 : ContDiff ℝ 1 z := contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hz_deriv t).differentiableAt,
    by rw [show deriv z = _ from funext fun t ↦ (hz_deriv t).deriv]
       exact (phaseComplexEquiv n).symm.continuous.comp (continuous_const.fun_smul
         (continuous_const.fun_smul
           ((continuous_complexGradH G).comp (continuous_const.fun_smul hzStar_cont))))⟩
  have hz_j (t : ℝ) : G.j (z t) = 1 := by
    dsimp [z]; rw [G.j_smul _ hα_pos.le, hj_zStar t]; dsimp [α]; field_simp
  have hz_ode (t : ℝ) : ((deriv z t).2, -(deriv z t).1) = (2 * cK) • G.gradH (z t) := by
    rw [(hz_deriv t).deriv, rot_phaseComplexEquiv_symm_I_smul, map_smul]; congr 1
    rw [complexGradH_apply]; dsimp [z]; rw [map_smul, (phaseComplexEquiv n).symm_apply_apply]
  have hz_act : symplecticLoopAction z = cK := by
    rw [symplecticLoopAction_def,
      integral_congr fun t _ ↦ show stdSymplecticForm (z t) (deriv z t) =
        2 * cK by
      rw [stdSymplecticForm_eq_symplecticInner, hz_ode t, symplecticInner_smul_right,
        symplecticInner_comm, G.symplecticInner_gradH_self, hz_j t]; ring]; simp
  exact ⟨z, hz_c1, fun t ↦ by simp [z, hzStar_per t], hz_j, hz_ode, hz_act⟩

/-! ### 6. Corollaries and explicit unit-ball witness -/

/-- Existence of a constant-speed Clarke loop $\eta$ achieving the infimum defining
$c_{\mathrm{EHZ}}(K)$. -/
theorem exists_clarkeLoop_achieving_ehzCapacity {n : ℕ} [NeZero n] (G : SmoothConvexGauge n) :
    ∃ η : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      IsClarkeLoop η ∧
      ENNReal.ofReal ((1 / 4 : ℝ) *
        (∫ t in (0 : ℝ)..1, symplecticSupportFun G.K ((deriv η t).2, -(deriv η t).1)) ^ 2) =
        ehzCapacity G.K ∧
      ∀ t, symplecticSupportFun G.K ((deriv η t).2, -(deriv η t).1) =
        2 * Real.sqrt (ehzCapacity G.K).toReal := by
  set cK : ℝ := (ehzCapacity G.K).toReal
  have hcap := ehzCapacity_pos_and_ne_top_of_smoothConvexGauge G
  have hcK_pos : 0 < cK := ENNReal.toReal_pos hcap.1.ne' hcap.2
  obtain ⟨z, hz_c1, hz_per, hz_j, hz_ode, hz_act⟩ := exists_clarke_minimizing_characteristic G
  let s : ℝ := (Real.sqrt cK)⁻¹; have _hs_pos : 0 < s := by positivity
  let η : ℝ → Phase n := fun t ↦ s • z t
  have hη_deriv (t : ℝ) : deriv η t = s • deriv z t :=
    (((hz_c1.differentiable (by simp)) t).hasDerivAt.const_smul s).deriv
  have hη_act : symplecticLoopAction η = 1 := by
    rw [symplecticLoopAction_def,
      integral_congr fun t _ ↦ show stdSymplecticForm (η t) (deriv η t) =
        s ^ 2 * stdSymplecticForm (z t) (deriv z t) by
      rw [hη_deriv, stdSymplecticForm_eq_symplecticInner, stdSymplecticForm_eq_symplecticInner,
        rotPhase_smul, symplecticInner_smul_left, symplecticInner_smul_right]; ring,
      integral_const_mul, show (1 / 2 : ℝ) * (s ^ 2 * ∫ t in (0 : ℝ)..1,
        stdSymplecticForm (z t) (deriv z t)) = s ^ 2 * symplecticLoopAction z by
        rw [symplecticLoopAction_def]; ring, hz_act]
    dsimp [s]; rw [inv_pow, Real.sq_sqrt hcK_pos.le, inv_mul_cancel₀ hcK_pos.ne']
  have hspeed (t : ℝ) : symplecticSupportFun G.K ((deriv η t).2, -(deriv η t).1) =
      2 * Real.sqrt cK := by
    rw [hη_deriv, rotPhase_smul, hz_ode, smul_smul,
      symplecticSupportFun_smul_right G.nonempty_K G.isBounded_K (by positivity),
      G.symplecticSupportFun_gradH, hz_j, mul_one]
    dsimp [s]; field_simp [Real.sqrt_ne_zero'.mpr hcK_pos]; rw [Real.sq_sqrt hcK_pos.le]
  refine ⟨η, ⟨hz_c1.const_smul s, fun t ↦ by simp [η, hz_per t], hη_act⟩, ?_, hspeed⟩
  rw [integral_congr fun t _ ↦ hspeed t]
  simp only [integral_const, sub_zero, smul_eq_mul, one_mul]
  rw [mul_pow, Real.sq_sqrt hcK_pos.le, show (1 / 4 : ℝ) * (2 ^ 2 * cK) = cK by ring]
  exact ENNReal.ofReal_toReal hcap.2

/-- Clarke's quadratic dual action functional $\frac{1}{2} \int_0^1 H^*(-J \dot\gamma)\,dt$
is bounded below by $c_{\mathrm{EHZ}}(K)$ on all Clarke loops and attains this minimum. -/
theorem clarke_dual_action_eq_ehzCapacity {n : ℕ} [NeZero n] (G : SmoothConvexGauge n) :
    (∀ γ, IsClarkeLoop γ →
      (ehzCapacity G.K).toReal ≤
        (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, G.HStar ((deriv γ t).2, -(deriv γ t).1)) ∧
    ∃ η, IsClarkeLoop η ∧
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, G.HStar ((deriv η t).2, -(deriv η t).1) =
        (ehzCapacity G.K).toReal := by
  refine ⟨fun γ hγ ↦ ehzCapacity_toReal_le_dualAction G hγ, ?_⟩
  obtain ⟨η, hη, _, hspeed⟩ := exists_clarkeLoop_achieving_ehzCapacity G
  refine ⟨η, hη, ?_⟩
  rw [integral_congr fun t _ ↦ show G.HStar ((deriv η t).2, -(deriv η t).1) =
      2 * (ehzCapacity G.K).toReal by
    rw [G.HStar_apply, hspeed t, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]; ring]; simp

/-- Non-degenerate witness on the Euclidean unit ball $B^{2n}(1)$ ($n \ge 1$):
$c_{\mathrm{EHZ}}(B^{2n}(1)) = \pi$ and there exists a $1$-periodic closed characteristic
satisfying all conclusions of Clarke's dual action principle. -/
theorem exists_clarke_minimizing_characteristic_unitBall (n : ℕ) [NeZero n] :
    ∃ (G : SmoothConvexGauge n) (z : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      G.K = {w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | symplecticInner w w ≤ 1} ∧
      ehzCapacity G.K = ENNReal.ofReal Real.pi ∧
      ContDiff ℝ 1 z ∧ Function.Periodic z 1 ∧ (∀ t, G.j (z t) = 1) ∧
      (∀ t, ((deriv z t).2, -(deriv z t).1) = (2 * Real.pi) • G.gradH (z t)) ∧
      symplecticLoopAction z = Real.pi := by
  obtain ⟨G, hGK, _⟩ := exists_smoothConvexGauge_unitBall n
  have hK_eq : G.K = closure (symplecticBall n 1) := by
    rw [hGK]
    refine subset_antisymm ?_ ((hGK ▸ G.isClosed_K).closure_subset_iff.mpr fun x hx ↦ by
      have := (mem_symplecticBall_iff_sq zero_lt_one).mp hx
      rw [mem_ofPred_eq, symplecticInner_apply, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq]; linarith)
    intro x hx; rw [Metric.mem_closure_iff]; intro ε hε
    let r : ℝ := max 0 (1 - ε / (‖x‖ + 2))
    have hr_nn : 0 ≤ r := le_max_left _ _
    have hr_lt : r < 1 := max_lt zero_lt_one (sub_lt_self 1 (by positivity))
    refine ⟨r • x, (mem_symplecticBall_iff_sq zero_lt_one).mpr (by
      have h1 : ‖(r • x).1‖ ^ 2 + ‖(r • x).2‖ ^ 2 = r ^ 2 * symplecticInner x x := by
        rw [Prod.smul_fst, Prod.smul_snd, norm_smul, norm_smul, Real.norm_of_nonneg hr_nn,
          symplecticInner_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
      have hnn : 0 ≤ symplecticInner x x := norm_sq_phaseComplexEquiv x ▸ sq_nonneg _
      have hx1 : symplecticInner x x ≤ 1 := hx
      nlinarith [hnn, hx1]), ?_⟩
    rw [dist_eq_norm, show x - r • x = (1 - r) • x by module, norm_smul,
      Real.norm_of_nonneg (by linarith)]
    have h1r : 1 - r ≤ ε / (‖x‖ + 2) := by linarith [le_max_right 0 (1 - ε / (‖x‖ + 2))]
    exact (mul_le_mul_of_nonneg_right h1r (norm_nonneg x)).trans_lt (by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg x])
  have hcap_eq : ehzCapacity G.K = ENNReal.ofReal Real.pi := by
    rw [hK_eq, ehzCapacity_closure ⟨0, zero_mem_symplecticBall zero_lt_one⟩
      (isBounded_symplecticBall n zero_lt_one), ehzCapacity_symplecticBall zero_lt_one]; simp
  obtain ⟨z, h1, h2, h3, h4, h5⟩ := exists_clarke_minimizing_characteristic G
  rw [hcap_eq, ENNReal.toReal_ofReal Real.pi_pos.le] at h4 h5
  exact ⟨G, z, hGK, hcap_eq, h1, h2, h3, h4, h5⟩

end PaperLib.SymplecticFloer.ClarkeContactTorunczykCore
