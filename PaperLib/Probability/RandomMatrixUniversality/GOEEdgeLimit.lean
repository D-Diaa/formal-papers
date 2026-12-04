module

public import PaperLib.Probability.RandomMatrixUniversality.WignerEnsemble
public import PaperLib.Probability.RandomMatrixUniversality.GOEFredholm
public import PaperLib.Probability.RandomMatrixUniversality.AiryFredholm

/-!
# GOE Tracy--Widom Edge Law (All `N`, under standard Lean axioms)

This module completes the pure-proof under standard Lean axioms of the GOE Tracy--Widom edge law
for the largest
eigenvalue of the `N × N` Gaussian Orthogonal Ensemble (`β = 1`):

1. **Affine scaling + gauge-conjugated soft-edge limit (`tendsto_goe_even_cdf_sq_edge` and
   `tendsto_goe_even_cdf_edge`)**: starting from the exact finite-`N = 2m` matrix Fredholm
   determinant identity `GOEFredholm.goe_even_cdf_sq_eq_fredholmDet`, we perform the affine
   change of variables `x = hermiteEdgePt (2 * (m + 1)) ξ`, conjugate by the diagonal gauge
   `q(ξ, 0) = exp (ξ / 8)`, `q(ξ, 1) = (hermiteEdgeScale (2 * (m + 1)))⁻¹ * exp (-ξ / 8)`,
   pass to the limit `m → ∞` via `FredholmDet.tendsto_measureFredholmDet_of_dominated` using
   the uniform exponential right-tail bounds of `HermiteKernel`, and take the positive square
   root via `AiryFredholm.sqrt_goeAiryFredholmDet_eq_airyHankelCdf`.
2. **Cauchy interlacing bridge (`goe_unscaled_cdf_antitone`)**: restricting `goeRealMatrix (N + 1)`
   to its top-left `N × N` principal submatrix preserves `gaussianMatrixMeasure` and decreases
   the largest eigenvalue by the Rayleigh quotient inequality, yielding antitone unscaled CDFs.
3. **All-`N` GOE Tracy--Widom edge law (`goe_tracy_widom_edge_law_zfc`)**: squeezing odd
   `N = 2m + 1` between `2m` and `2(m + 1)` via `goe_unscaled_cdf_antitone` and continuity of
   `airyHankelCdf` (`AiryFredholmCore.continuous_airyHankelCdf`) establishes convergence for all
   `N → ∞` with zero custom axioms.
-/

public section
noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal Matrix

namespace ProbabilityTheory

/-! ### Part 1: Edge-scaling equivalence and affine rescaling of `twBlockMeas₁` Fredholm dets -/

private lemma fin2_cases_edge (c : Fin 2) : c = 0 ∨ c = 1 := by omega

private lemma goe_edge_event_iff {N : ℕ} (hN : 1 ≤ N) (g : Fin N × Fin N → ℝ) (s : ℝ) :
    ((N : ℝ) ^ ((2 : ℝ) / 3)) *
        ((isHermitian_gaussianEnsemble 1 N g).eigenvalues₀ ⟨0, by simp; omega⟩ - 2) ≤ s ↔
      goeOrderedEigenvalues N g ⟨0, by omega⟩ ≤ hermiteEdgePt N s := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow_pos : (0 : ℝ) < (N : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hNpos _
  have hsqrt_pos : (0 : ℝ) < Real.sqrt ((N : ℝ) / 2) := Real.sqrt_pos.mpr (by positivity)
  have heig : goeOrderedEigenvalues N g ⟨0, by omega⟩ =
      Real.sqrt ((N : ℝ) / 2) *
        (isHermitian_gaussianEnsemble 1 N g).eigenvalues₀ ⟨0, by simp; omega⟩ := by
    rw [goeOrderedEigenvalues_def, eigenvalues₀_goeRealMatrix_eq]
    rfl
  have h2 : Real.sqrt ((N : ℝ) / 2) * 2 = Real.sqrt (2 * (N : ℝ)) := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    calc Real.sqrt ((N : ℝ) / 2) * 2
        = Real.sqrt ((N : ℝ) / 2) * Real.sqrt 4 := by rw [← h4]
      _ = Real.sqrt (((N : ℝ) / 2) * 4) := (Real.sqrt_mul (by positivity) 4).symm
      _ = Real.sqrt (2 * (N : ℝ)) := by congr 1; ring
  have hsc : Real.sqrt ((N : ℝ) / 2) / (N : ℝ) ^ ((2 : ℝ) / 3) =
      (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))⁻¹ := by
    rw [Real.sqrt_div hNpos.le, Real.sqrt_eq_rpow, div_div, mul_inv,
      show (N : ℝ) ^ ((1 : ℝ) / 2) / (Real.sqrt 2 * (N : ℝ) ^ ((2 : ℝ) / 3)) =
        (Real.sqrt 2)⁻¹ * ((N : ℝ) ^ ((1 : ℝ) / 2) / (N : ℝ) ^ ((2 : ℝ) / 3)) by ring,
      ← Real.rpow_sub hNpos, show (1 : ℝ) / 2 - 2 / 3 = -((1 : ℝ) / 6) by norm_num,
      Real.rpow_neg hNpos.le]
  rw [heig, hermiteEdgePt_def]
  constructor <;> intro h
  · have h1 : (isHermitian_gaussianEnsemble 1 N g).eigenvalues₀ ⟨0, by simp; omega⟩ ≤
        2 + s / (N : ℝ) ^ ((2 : ℝ) / 3) := by
      have := (le_div_iff₀' hpow_pos).mpr h; linarith
    have hmul := mul_le_mul_of_nonneg_left h1 hsqrt_pos.le
    rw [mul_add, h2, mul_div_left_comm, hsc, ← div_eq_mul_inv] at hmul
    exact hmul
  · have h1 : Real.sqrt ((N : ℝ) / 2) *
        (isHermitian_gaussianEnsemble 1 N g).eigenvalues₀ ⟨0, by simp; omega⟩ ≤
        Real.sqrt ((N : ℝ) / 2) * (2 + s / (N : ℝ) ^ ((2 : ℝ) / 3)) := by
      rw [mul_add, h2, mul_div_left_comm, hsc, ← div_eq_mul_inv]; exact h
    have h2' := le_of_mul_le_mul_left h1 hsqrt_pos
    exact (le_div_iff₀' hpow_pos).mp (by linarith)

private lemma measurePreserving_affine_Ioi {a : ℝ} (ha : 0 < a) (b s : ℝ) :
    let φ : ℝ ≃ᵐ ℝ := (MeasurableEquiv.mulLeft₀ a ha.ne').trans (MeasurableEquiv.addRight b)
    MeasurePreserving φ (ENNReal.ofReal a • volume.restrict (Ioi s))
      (volume.restrict (Ioi (a * s + b))) := by
  intro φ
  refine ⟨φ.measurable, Measure.ext fun A hA ↦ ?_⟩
  rw [Measure.map_apply φ.measurable hA, smul_apply, smul_eq_mul,
    Measure.restrict_apply (φ.measurable hA), Measure.restrict_apply hA]
  have hpre : φ ⁻¹' A ∩ Ioi s = (fun x : ℝ ↦ a • x) ⁻¹' ((fun y : ℝ ↦ y + b) ⁻¹'
      (A ∩ Ioi (a * s + b))) := by
    ext x
    simp only [φ, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_mulLeft₀,
      MeasurableEquiv.coe_addRight, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi,
      smul_eq_mul]
    constructor
    · rintro ⟨hxA, hxs⟩; exact ⟨hxA, by nlinarith⟩
    · rintro ⟨hxA, hxs⟩; exact ⟨hxA, by nlinarith⟩
  rw [hpre, Measure.addHaar_preimage_smul volume ha.ne', measure_preimage_add_right,
    Module.finrank_self, pow_one, abs_of_pos (inv_pos.mpr ha), ← mul_assoc,
    ← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne', ENNReal.ofReal_one, one_mul]

private lemma measurePreserving_affine_block {a : ℝ} (ha : 0 < a) (b s : ℝ) :
    let φ : ℝ ≃ᵐ ℝ := (MeasurableEquiv.mulLeft₀ a ha.ne').trans (MeasurableEquiv.addRight b)
    let e : (ℝ × Fin 2) ≃ᵐ (ℝ × Fin 2) := φ.prodCongr (MeasurableEquiv.refl _)
    MeasurePreserving e (ENNReal.ofReal a • twBlockMeas₁ s) (twBlockMeas₁ (a * s + b)) := by
  intro φ e
  refine ⟨e.measurable, ?_⟩
  rw [twBlockMeas_def₁, twBlockMeas_def₁, ← Measure.prod_smul_left]
  exact ((measurePreserving_affine_Ioi ha b s).prod (MeasurePreserving.id Measure.count)).map_eq

private lemma measureFredholmDet_blockMeasure_affine {a : ℝ} (ha : 0 < a) (b s : ℝ)
    (K : (ℝ × Fin 2) → (ℝ × Fin 2) → ℝ) :
    measureFredholmDet (twBlockMeas₁ (a * s + b)) K =
      measureFredholmDet (twBlockMeas₁ s)
        (fun p q ↦ a * K (a * p.1 + b, p.2) (a * q.1 + b, q.2)) := by
  rw [measureFredholmDet_def, measureFredholmDet_def]
  congr 1; funext k; congr 1
  rw [measureFredholmTerm_def, measureFredholmTerm_def]
  let φ : ℝ ≃ᵐ ℝ := (MeasurableEquiv.mulLeft₀ a ha.ne').trans (MeasurableEquiv.addRight b)
  let e1 : (ℝ × Fin 2) ≃ᵐ (ℝ × Fin 2) := φ.prodCongr (MeasurableEquiv.refl _)
  let e : (Fin k → ℝ × Fin 2) ≃ᵐ (Fin k → ℝ × Fin 2) := MeasurableEquiv.piCongrRight fun _ ↦ e1
  have hmp : MeasurePreserving e
      ((ENNReal.ofReal a ^ k) • Measure.pi (fun _ : Fin k ↦ twBlockMeas₁ s))
      (Measure.pi (fun _ : Fin k ↦ twBlockMeas₁ (a * s + b))) := by
    refine ⟨e.measurable, (Measure.pi_eq fun t ht ↦ ?_).symm⟩
    rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi ht), smul_apply, smul_eq_mul]
    have hpre : e ⁻¹' Set.univ.pi t = Set.univ.pi (fun i ↦ e1 ⁻¹' (t i)) := by
      ext x; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]; rfl
    rw [hpre, Measure.pi_pi,
      show ENNReal.ofReal a ^ k = ∏ _i : Fin k, ENNReal.ofReal a by simp,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hmap := congrArg (fun μ ↦ μ (t i)) (measurePreserving_affine_block ha b s).map_eq
    rw [Measure.map_apply e1.measurable (ht i), smul_apply, smul_eq_mul] at hmap
    exact hmap
  rw [← hmp.integral_comp' (fun x ↦ (Matrix.of fun i j ↦ K (x i) (x j)).det),
    integral_smul_measure, ENNReal.toReal_pow, ENNReal.toReal_ofReal ha.le, smul_eq_mul,
    ← integral_const_mul]
  congr 1; funext x
  have hex : ∀ i : Fin k, e x i = (a * (x i).1 + b, (x i).2) := fun _ ↦ rfl
  have hsmul : (Matrix.of fun i j : Fin k ↦ a * K (a * (x i).1 + b, (x i).2)
      (a * (x j).1 + b, (x j).2)) =
      a • (Matrix.of fun i j : Fin k ↦ K (e x i) (e x j)) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hex]
  rw [hsmul, Matrix.det_smul, Fintype.card_fin]

private lemma measureFredholmDet_congr_block_Ici {s : ℝ}
    {A B : (ℝ × Fin 2) → (ℝ × Fin 2) → ℝ}
    (h : ∀ p q : ℝ × Fin 2, s ≤ p.1 → s ≤ q.1 → A p q = B p q) :
    measureFredholmDet (twBlockMeas₁ s) A = measureFredholmDet (twBlockMeas₁ s) B := by
  have hshift := measureFredholmDet_blockMeasure_affine (a := 1) zero_lt_one s 0
  have hA : measureFredholmDet (twBlockMeas₁ s) A =
      measureFredholmDet (twBlockMeas₁ 0) (fun p q ↦ A (p.1 + s, p.2) (q.1 + s, q.2)) := by
    simpa only [mul_zero, zero_add, one_mul] using hshift A
  have hB : measureFredholmDet (twBlockMeas₁ s) B =
      measureFredholmDet (twBlockMeas₁ 0) (fun p q ↦ B (p.1 + s, p.2) (q.1 + s, q.2)) := by
    simpa only [mul_zero, zero_add, one_mul] using hshift B
  rw [hA, hB]
  exact measureFredholmDet_congr_ae_block fun p q hp hq ↦ h _ _ (by linarith) (by linarith)

private lemma measurable_uncurry_block {K : (ℝ × Fin 2) → (ℝ × Fin 2) → ℝ}
    (h : ∀ c d : Fin 2, Measurable (fun p : ℝ × ℝ ↦ K (p.1, c) (p.2, d))) :
    Measurable (Function.uncurry K) := by
  let g : Fin 2 → Fin 2 → ((ℝ × Fin 2) × (ℝ × Fin 2)) → ℝ := fun c d pq ↦
    if pq.1.2 = c ∧ pq.2.2 = d then K (pq.1.1, c) (pq.2.1, d) else 0
  have hgm : ∀ c d : Fin 2, Measurable (g c d) := fun c d ↦ by
    have hset : MeasurableSet {pq : (ℝ × Fin 2) × (ℝ × Fin 2) | pq.1.2 = c ∧ pq.2.2 = d} :=
      ((measurable_snd.comp measurable_fst) (measurableSet_singleton c)).inter
        ((measurable_snd.comp measurable_snd) (measurableSet_singleton d))
    have hcomp : Measurable (fun pq : (ℝ × Fin 2) × (ℝ × Fin 2) ↦ K (pq.1.1, c) (pq.2.1, d)) :=
      (h c d).comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_fst.comp measurable_snd))
    exact Measurable.ite hset hcomp measurable_const
  have heq : Function.uncurry K = fun pq ↦ ∑ c : Fin 2, ∑ d : Fin 2, g c d pq := by
    funext ⟨⟨x, c⟩, ⟨y, d⟩⟩
    simp only [Function.uncurry, g, Fin.sum_univ_two]
    rcases fin2_cases_edge c with rfl | rfl <;> rcases fin2_cases_edge d with rfl | rfl <;> simp
  rw [heq]
  exact Finset.measurable_sum _ fun c _ ↦ Finset.measurable_sum _ fun d _ ↦ hgm c d

private lemma measurable_skewSign_edge : Measurable skewSign := by
  have h : skewSign = fun x : ℝ ↦
      if 0 < x then (1 / 2 : ℝ) else if x < 0 then -(1 / 2 : ℝ) else 0 :=
    funext skewSign_def
  rw [h]
  exact Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

private lemma continuous_deriv_hermiteFunction_edge (n : ℕ) :
    Continuous (deriv (TauCeti.hermiteFunction n)) := by
  have h : deriv (TauCeti.hermiteFunction n) = fun x ↦
      Real.sqrt ((n : ℝ) / 2) * TauCeti.hermiteFunction (n - 1) x -
      Real.sqrt (((n : ℝ) + 1) / 2) * TauCeti.hermiteFunction (n + 1) x :=
    funext (TauCeti.deriv_hermiteFunction n)
  rw [h]
  exact (continuous_const.mul (TauCeti.continuous_hermiteFunction _)).sub
    (continuous_const.mul (TauCeti.continuous_hermiteFunction _))

private lemma continuous_hermiteEps_edge (n : ℕ) : Continuous (hermiteEps n) := by
  have h : hermiteEps n = skewEps (TauCeti.hermiteFunction n) := funext (hermiteEps_def n)
  rw [h]
  exact continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_skewEps (TauCeti.continuous_hermiteFunction n)
      (TauCeti.integrable_hermiteFunction n) x).continuousAt

private lemma measurable_goeHermiteS (m : ℕ) : Measurable (Function.uncurry (goeHermiteS m)) := by
  have hcont : Continuous (Function.uncurry (goeHermiteS m)) := by
    have hfun : Function.uncurry (goeHermiteS m) = fun p : ℝ × ℝ ↦
        ∑ j ∈ Finset.range m,
          (TauCeti.hermiteFunction (2 * j) p.1 * TauCeti.hermiteFunction (2 * j) p.2 -
            deriv (TauCeti.hermiteFunction (2 * j)) p.1 * hermiteEps (2 * j) p.2) :=
      funext fun ⟨x, y⟩ ↦ goeHermiteS_def m x y
    rw [hfun]
    exact continuous_finsetSum _ fun j _ ↦
      (((TauCeti.continuous_hermiteFunction _).comp continuous_fst).mul
        ((TauCeti.continuous_hermiteFunction _).comp continuous_snd)).sub
        (((continuous_deriv_hermiteFunction_edge _).comp continuous_fst).mul
          ((continuous_hermiteEps_edge _).comp continuous_snd))
  exact hcont.measurable

private lemma measurable_goeHermiteD (m : ℕ) : Measurable (Function.uncurry (goeHermiteD m)) := by
  have hcont : Continuous (Function.uncurry (goeHermiteD m)) := by
    have hfun : Function.uncurry (goeHermiteD m) = fun p : ℝ × ℝ ↦
        ∑ j ∈ Finset.range m,
          (deriv (TauCeti.hermiteFunction (2 * j)) p.1 * TauCeti.hermiteFunction (2 * j) p.2 -
            TauCeti.hermiteFunction (2 * j) p.1 * deriv (TauCeti.hermiteFunction (2 * j)) p.2) :=
      funext fun ⟨x, y⟩ ↦ goeHermiteD_def m x y
    rw [hfun]
    exact continuous_finsetSum _ fun j _ ↦
      (((continuous_deriv_hermiteFunction_edge _).comp continuous_fst).mul
        ((TauCeti.continuous_hermiteFunction _).comp continuous_snd)).sub
        (((TauCeti.continuous_hermiteFunction _).comp continuous_fst).mul
          ((continuous_deriv_hermiteFunction_edge _).comp continuous_snd))
  exact hcont.measurable

private lemma measurable_goeHermiteI (m : ℕ) : Measurable (Function.uncurry (goeHermiteI m)) := by
  have hfun : Function.uncurry (goeHermiteI m) = fun p : ℝ × ℝ ↦
      (∑ j ∈ Finset.range m,
        (hermiteEps (2 * j) p.1 * TauCeti.hermiteFunction (2 * j) p.2 -
          TauCeti.hermiteFunction (2 * j) p.1 * hermiteEps (2 * j) p.2)) -
        skewSign (p.1 - p.2) :=
    funext fun ⟨x, y⟩ ↦ by rw [Function.uncurry, goeHermiteI_def, goeHermiteISmooth_def]
  rw [hfun]
  have hsm : Continuous fun p : ℝ × ℝ ↦ ∑ j ∈ Finset.range m,
      (hermiteEps (2 * j) p.1 * TauCeti.hermiteFunction (2 * j) p.2 -
        TauCeti.hermiteFunction (2 * j) p.1 * hermiteEps (2 * j) p.2) :=
    continuous_finsetSum _ fun j _ ↦
      (((continuous_hermiteEps_edge _).comp continuous_fst).mul
        ((TauCeti.continuous_hermiteFunction _).comp continuous_snd)).sub
        (((TauCeti.continuous_hermiteFunction _).comp continuous_fst).mul
          ((continuous_hermiteEps_edge _).comp continuous_snd))
  exact hsm.measurable.sub (measurable_skewSign_edge.comp (measurable_fst.sub measurable_snd))

/-! ### Part 2: Even-`N = 2(m+1)` soft-edge convergence to `goeAiryFredholmDet` & `airyHankelCdf` -/

/-- **Even-`N` GOE soft-edge limit (squared CDF)**: the squared edge-scaled CDF of the largest
eigenvalue of `gaussianEnsemble 1 (2 * (m + 1))` converges to `goeAiryFredholmDet s`. -/
theorem tendsto_goe_even_cdf_sq_edge (s : ℝ) :
    Tendsto (fun m : ℕ ↦ ((gaussianMatrixMeasure (2 * (m + 1))).real {g |
        ((2 * (m + 1) : ℝ) ^ ((2 : ℝ) / 3)) *
          ((isHermitian_gaussianEnsemble 1 (2 * (m + 1)) g).eigenvalues₀ ⟨0, by simp⟩ - 2) ≤
          s}) ^ 2)
      atTop (𝓝 (goeAiryFredholmDet s)) := by
  let q0 : ℝ × Fin 2 → ℝ := fun p ↦ if p.2 = 0 then Real.exp (p.1 / 8) else Real.exp (-p.1 / 8)
  have hq0_ne : ∀ p : ℝ × Fin 2, q0 p ≠ 0 := fun p ↦ by
    dsimp only [q0]; split_ifs <;> exact (Real.exp_pos _).ne'
  let qm : ℕ → ℝ × Fin 2 → ℝ := fun m p ↦
    if p.2 = 0 then Real.exp (p.1 / 8)
    else (hermiteEdgeScale (2 * (m + 1)))⁻¹ * Real.exp (-p.1 / 8)
  have hqm_ne : ∀ m p, qm m p ≠ 0 := fun m p ↦ by
    dsimp only [qm]; split_ifs
    · exact (Real.exp_pos _).ne'
    · exact mul_ne_zero (inv_ne_zero (hermiteEdgeScale_pos (by omega)).ne') (Real.exp_pos _).ne'
  let Kraw : ℕ → (ℝ × Fin 2) → (ℝ × Fin 2) → ℝ := fun m p q ↦
    hermiteEdgeScale (2 * (m + 1)) *
      blockKernel2 (goeHermiteS (m + 1)) (goeHermiteD (m + 1)) (goeHermiteI (m + 1))
        (hermiteEdgePt (2 * (m + 1)) p.1, p.2) (hermiteEdgePt (2 * (m + 1)) q.1, q.2)
  let Km : ℕ → (ℝ × Fin 2) → (ℝ × Fin 2) → ℝ := fun m p q ↦
    if s ≤ p.1 ∧ s ≤ q.1 then qm m p * Kraw m p q * (qm m q)⁻¹ else 0
  let K0 : (ℝ × Fin 2) → (ℝ × Fin 2) → ℝ := fun p q ↦
    if s ≤ p.1 ∧ s ≤ q.1 then q0 p * goeAiryKernel2 p q * (q0 q)⁻¹ else 0
  have hdet_eq : ∀ m : ℕ,
      ((gaussianMatrixMeasure (2 * (m + 1))).real {g |
          ((2 * (m + 1) : ℝ) ^ ((2 : ℝ) / 3)) *
            ((isHermitian_gaussianEnsemble 1 (2 * (m + 1)) g).eigenvalues₀ ⟨0, by simp⟩ - 2) ≤
            s}) ^ 2 =
        measureFredholmDet (twBlockMeas₁ s) (Km m) := fun m ↦ by
    have hset : {g : Fin (2 * (m + 1)) × Fin (2 * (m + 1)) → ℝ |
          ((2 * (m + 1) : ℝ) ^ ((2 : ℝ) / 3)) *
            ((isHermitian_gaussianEnsemble 1 (2 * (m + 1)) g).eigenvalues₀ ⟨0, by simp⟩ - 2) ≤
            s} =
        {g | goeOrderedEigenvalues (2 * (m + 1)) g ⟨0, by omega⟩ ≤
          hermiteEdgePt (2 * (m + 1)) s} := by
      ext g
      have hev := goe_edge_event_iff (N := 2 * (m + 1)) (by omega) g s
      simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using hev
    rw [hset, goe_even_cdf_sq_eq_fredholmDet (Nat.succ_pos m)]
    have hpt : hermiteEdgePt (2 * (m + 1)) s =
        hermiteEdgeScale (2 * (m + 1)) * s + Real.sqrt (2 * ((2 * (m + 1) : ℕ) : ℝ)) := by
      rw [hermiteEdgePt_def, hermiteEdgeScale_def]; ring
    rw [hpt, measureFredholmDet_blockMeasure_affine (hermiteEdgeScale_pos (by omega))]
    have hKraw_eq : (fun p q : ℝ × Fin 2 ↦ hermiteEdgeScale (2 * (m + 1)) *
        blockKernel2 (goeHermiteS (m + 1)) (goeHermiteD (m + 1)) (goeHermiteI (m + 1))
          (hermiteEdgeScale (2 * (m + 1)) * p.1 +
            Real.sqrt (2 * ((2 * (m + 1) : ℕ) : ℝ)), p.2)
          (hermiteEdgeScale (2 * (m + 1)) * q.1 +
            Real.sqrt (2 * ((2 * (m + 1) : ℕ) : ℝ)), q.2)) = Kraw m := by
      funext p q
      have h1 : hermiteEdgeScale (2 * (m + 1)) * p.1 +
          Real.sqrt (2 * ((2 * (m + 1) : ℕ) : ℝ)) = hermiteEdgePt (2 * (m + 1)) p.1 := by
        rw [hermiteEdgePt_def, hermiteEdgeScale_def]; ring
      have h2 : hermiteEdgeScale (2 * (m + 1)) * q.1 +
          Real.sqrt (2 * ((2 * (m + 1) : ℕ) : ℝ)) = hermiteEdgePt (2 * (m + 1)) q.1 := by
        rw [hermiteEdgePt_def, hermiteEdgeScale_def]; ring
      dsimp only [Kraw]; rw [h1, h2]
    rw [hKraw_eq, ← measureFredholmDet_conj (twBlockMeas₁ s) (hqm_ne m) (Kraw m)]
    exact measureFredholmDet_congr_block_Ici fun p q hp hq ↦ by simp [Km, hp, hq]
  have hdet0_eq : goeAiryFredholmDet s = measureFredholmDet (twBlockMeas₁ s) K0 := by
    rw [goeAiryFredholmDet_def, ← measureFredholmDet_conj (twBlockMeas₁ s) hq0_ne goeAiryKernel2]
    exact measureFredholmDet_congr_block_Ici fun p q hp hq ↦ by simp [K0, hp, hq]
  obtain ⟨CS, hCS, hbdS⟩ := abs_goeHermiteS_edge_le s
  obtain ⟨CD, hCD, hbdD⟩ := abs_goeHermiteD_edge_le s
  obtain ⟨CI, hCI, hbdI⟩ := abs_goeHermiteI_edge_le s
  let Ctot : ℝ := max (CS * Real.exp (-s / 4)) (max CD CI)
  have hCtot_nn : 0 ≤ Ctot := le_trans (le_trans hCI.le (le_max_right CD CI)) (le_max_right _ _)
  let w₁ : ℝ × Fin 2 → ℝ := fun p ↦ Ctot * Real.exp (-p.1 / 8)
  let w₂ : ℝ × Fin 2 → ℝ := fun q ↦ Real.exp (-q.1 / 8)
  have hw₁_nn : ∀ p, 0 ≤ w₁ p := fun p ↦ mul_nonneg hCtot_nn (Real.exp_pos _).le
  have hw₂_nn : ∀ q, 0 ≤ w₂ q := fun q ↦ (Real.exp_pos _).le
  have hint_w : Integrable (fun p ↦ w₁ p * w₂ p) (twBlockMeas₁ s) := by
    have hfun : (fun p : ℝ × Fin 2 ↦ w₁ p * w₂ p) =
        fun p ↦ (Ctot * Real.exp (-(1 / 4 : ℝ) * p.1)) * (1 : ℝ) := funext fun ⟨x, _⟩ ↦ by
      dsimp only [w₁, w₂]
      rw [mul_one, mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hfun, twBlockMeas_def₁]
    exact ((integrableOn_exp_mul_Ioi (a := -(1 / 4 : ℝ)) (by norm_num) s).const_mul Ctot).mul_prod
      (integrable_const (1 : ℝ))
  have hKm_meas : ∀ m, Measurable (Function.uncurry (Km m)) := fun m ↦ by
    refine measurable_uncurry_block fun c d ↦ ?_
    have hcond : MeasurableSet {p : ℝ × ℝ | s ≤ p.1 ∧ s ≤ p.2} :=
      (measurable_fst measurableSet_Ici).inter (measurable_snd measurableSet_Ici)
    refine Measurable.ite hcond ?_ measurable_const
    have hptm : Measurable fun x : ℝ ↦ hermiteEdgePt (2 * (m + 1)) x := by
      have h : (fun x : ℝ ↦ hermiteEdgePt (2 * (m + 1)) x) = fun x ↦
          Real.sqrt (2 * ((2 * (m + 1) : ℕ) : ℝ)) +
            x / (Real.sqrt 2 * ((2 * (m + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 6)) :=
        funext (hermiteEdgePt_def _)
      rw [h]; exact (continuous_const.add (continuous_id.div_const _)).measurable
    have hpair : Measurable fun p : ℝ × ℝ ↦
        (hermiteEdgePt (2 * (m + 1)) p.1, hermiteEdgePt (2 * (m + 1)) p.2) :=
      (hptm.comp measurable_fst).prodMk (hptm.comp measurable_snd)
    have hq1 : Measurable fun p : ℝ × ℝ ↦ qm m (p.1, c) := by
      dsimp only [qm]; split_ifs
      · exact ((Real.continuous_exp.comp
          (continuous_id.div_const 8)).comp continuous_fst).measurable
      · exact (continuous_const.mul ((Real.continuous_exp.comp
          (continuous_neg.div_const 8)).comp continuous_fst)).measurable
    have hq2 : Measurable fun p : ℝ × ℝ ↦ (qm m (p.2, d))⁻¹ := by
      dsimp only [qm]; split_ifs
      · exact (((Real.continuous_exp.comp (continuous_id.div_const 8)).comp
          continuous_snd).inv₀ fun _ ↦ (Real.exp_pos _).ne').measurable
      · exact ((continuous_const.mul ((Real.continuous_exp.comp
          (continuous_neg.div_const 8)).comp continuous_snd)).inv₀ fun _ ↦
            mul_ne_zero (inv_ne_zero (hermiteEdgeScale_pos (by omega)).ne')
              (Real.exp_pos _).ne').measurable
    have hker : Measurable fun p : ℝ × ℝ ↦ Kraw m (p.1, c) (p.2, d) := by
      dsimp only [Kraw]
      refine measurable_const.mul ?_
      rcases fin2_cases_edge c with rfl | rfl <;> rcases fin2_cases_edge d with rfl | rfl
      · simp_rw [blockKernel2_zero_zero]
        exact (measurable_goeHermiteS (m + 1)).comp hpair
      · simp_rw [blockKernel2_zero_one]
        exact (measurable_goeHermiteD (m + 1)).comp hpair
      · simp_rw [blockKernel2_one_zero]
        exact (measurable_goeHermiteI (m + 1)).comp hpair
      · simp_rw [blockKernel2_one_one]
        exact (measurable_goeHermiteS (m + 1)).comp (measurable_swap.comp hpair)
    exact (hq1.mul hker).mul hq2
  have hKm_bd : ∀ m p q, |Km m p q| ≤ w₁ p * w₂ q := fun m ⟨ξ, c⟩ ⟨η, d⟩ ↦ by
    dsimp only [Km]
    split_ifs with h
    · rcases h with ⟨hξ, hη⟩
      have hsc_pos := hermiteEdgeScale_pos (show 1 ≤ 2 * (m + 1) by omega)
      rcases fin2_cases_edge c with rfl | rfl <;> rcases fin2_cases_edge d with rfl | rfl
      · simp only [qm, Kraw, blockKernel2_zero_zero, ↓reduceIte]
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_pos (inv_pos.mpr (Real.exp_pos _)), ← Real.exp_neg]
        have h1 := hbdS m ξ η hξ hη
        have h2 : Real.exp (ξ / 8) * Real.exp (-(1 / 2) * ξ) * Real.exp (-(η / 8)) ≤
            Real.exp (-s / 4) * Real.exp (-ξ / 8) * Real.exp (-η / 8) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
        have h3 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1 (Real.exp_pos (ξ / 8)).le) (Real.exp_pos (-(η / 8))).le
        have h4 : Real.exp (ξ / 8) * (CS * Real.exp (-(1 / 2) * ξ)) * Real.exp (-(η / 8)) =
            CS * (Real.exp (ξ / 8) * Real.exp (-(1 / 2) * ξ) * Real.exp (-(η / 8))) := by ring
        rw [h4] at h3
        have h5 : CS * (Real.exp (-s / 4) * Real.exp (-ξ / 8) * Real.exp (-η / 8)) =
            (CS * Real.exp (-s / 4)) * (Real.exp (-ξ / 8) * Real.exp (-η / 8)) := by ring
        have h6 : (CS * Real.exp (-s / 4)) * (Real.exp (-ξ / 8) * Real.exp (-η / 8)) ≤
            Ctot * (Real.exp (-ξ / 8) * Real.exp (-η / 8)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        have h7 : Real.exp (ξ / 8) * |hermiteEdgeScale (2 * (m + 1)) *
              goeHermiteS (m + 1) (hermiteEdgePt (2 * (m + 1)) ξ)
                (hermiteEdgePt (2 * (m + 1)) η)| * Real.exp (-(η / 8)) ≤
            Ctot * (Real.exp (-ξ / 8) * Real.exp (-η / 8)) :=
          h3.trans ((mul_le_mul_of_nonneg_left h2 hCS.le).trans (by rw [h5]; exact h6))
        simpa only [w₁, w₂, mul_assoc] using h7
      · simp only [qm, Kraw, blockKernel2_zero_one, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
          ↓reduceIte]
        have hrew : Real.exp (ξ / 8) * (hermiteEdgeScale (2 * (m + 1)) *
            goeHermiteD (m + 1) (hermiteEdgePt (2 * (m + 1)) ξ)
              (hermiteEdgePt (2 * (m + 1)) η)) *
            ((hermiteEdgeScale (2 * (m + 1)))⁻¹ * Real.exp (-η / 8))⁻¹ =
            Real.exp (ξ / 8) * (hermiteEdgeScale (2 * (m + 1)) ^ 2 *
              goeHermiteD (m + 1) (hermiteEdgePt (2 * (m + 1)) ξ)
                (hermiteEdgePt (2 * (m + 1)) η)) * Real.exp (η / 8) := by
          rw [mul_inv, inv_inv, ← Real.exp_neg, show -(-η / 8) = η / 8 by ring]; ring
        rw [hrew, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        have h1 := hbdD m ξ η hξ hη
        have h3 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1 (Real.exp_pos (ξ / 8)).le) (Real.exp_pos (η / 8)).le
        have h4 : Real.exp (ξ / 8) * (CD * Real.exp (-(1 / 4) * (ξ + η))) * Real.exp (η / 8) =
            CD * (Real.exp (-ξ / 8) * Real.exp (-η / 8)) := by
          rw [show Real.exp (ξ / 8) * (CD * Real.exp (-(1 / 4) * (ξ + η))) * Real.exp (η / 8) =
            CD * (Real.exp (ξ / 8) * Real.exp (-(1 / 4) * (ξ + η)) * Real.exp (η / 8)) by ring,
            ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 2; ring
        rw [h4] at h3
        have hC : CD ≤ Ctot := le_trans (le_max_left CD CI) (le_max_right _ _)
        exact h3.trans (by
          simpa only [w₁, w₂, mul_assoc] using
            mul_le_mul_of_nonneg_right hC (mul_nonneg (Real.exp_pos (-ξ / 8)).le
              (Real.exp_pos (-η / 8)).le))
      · simp only [qm, Kraw, blockKernel2_one_zero, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
          ↓reduceIte]
        have hrew : ((hermiteEdgeScale (2 * (m + 1)))⁻¹ * Real.exp (-ξ / 8)) *
            (hermiteEdgeScale (2 * (m + 1)) *
              goeHermiteI (m + 1) (hermiteEdgePt (2 * (m + 1)) ξ)
                (hermiteEdgePt (2 * (m + 1)) η)) * (Real.exp (η / 8))⁻¹ =
            Real.exp (-ξ / 8) *
              goeHermiteI (m + 1) (hermiteEdgePt (2 * (m + 1)) ξ)
                (hermiteEdgePt (2 * (m + 1)) η) * Real.exp (-η / 8) := by
          rw [← Real.exp_neg, ← neg_div]
          field_simp [hsc_pos.ne']
        rw [hrew, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        have h1 := hbdI m ξ η hξ hη
        have h3 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-ξ / 8)).le) (Real.exp_pos (-η / 8)).le
        have hC : CI ≤ Ctot := le_trans (le_max_right CD CI) (le_max_right _ _)
        calc Real.exp (-ξ / 8) * |goeHermiteI (m + 1) (hermiteEdgePt (2 * (m + 1)) ξ)
              (hermiteEdgePt (2 * (m + 1)) η)| * Real.exp (-η / 8)
            ≤ CI * (Real.exp (-ξ / 8) * Real.exp (-η / 8)) := by linarith
          _ ≤ w₁ (ξ, 1) * w₂ (η, 0) := by
              simpa only [w₁, w₂, mul_assoc] using
                mul_le_mul_of_nonneg_right hC (mul_nonneg (Real.exp_pos (-ξ / 8)).le
                  (Real.exp_pos (-η / 8)).le)
      · simp only [qm, Kraw, blockKernel2_one_one, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
          ↓reduceIte]
        have hrew : ((hermiteEdgeScale (2 * (m + 1)))⁻¹ * Real.exp (-ξ / 8)) *
            (hermiteEdgeScale (2 * (m + 1)) *
              goeHermiteS (m + 1) (hermiteEdgePt (2 * (m + 1)) η)
                (hermiteEdgePt (2 * (m + 1)) ξ)) *
            ((hermiteEdgeScale (2 * (m + 1)))⁻¹ * Real.exp (-η / 8))⁻¹ =
            Real.exp (-ξ / 8) * (hermiteEdgeScale (2 * (m + 1)) *
              goeHermiteS (m + 1) (hermiteEdgePt (2 * (m + 1)) η)
                (hermiteEdgePt (2 * (m + 1)) ξ)) * Real.exp (η / 8) := by
          rw [mul_inv, inv_inv, ← Real.exp_neg, show -(-η / 8) = η / 8 by ring]
          field_simp [hsc_pos.ne']
        rw [hrew, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        have h1 := hbdS m η ξ hη hξ
        have h2 : Real.exp (-ξ / 8) * Real.exp (-(1 / 2) * η) * Real.exp (η / 8) ≤
            Real.exp (-s / 4) * Real.exp (-ξ / 8) * Real.exp (-η / 8) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
        have h3 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-ξ / 8)).le) (Real.exp_pos (η / 8)).le
        have h4 : Real.exp (-ξ / 8) * (CS * Real.exp (-(1 / 2) * η)) * Real.exp (η / 8) =
            CS * (Real.exp (-ξ / 8) * Real.exp (-(1 / 2) * η) * Real.exp (η / 8)) := by ring
        rw [h4] at h3
        have h5 : CS * (Real.exp (-s / 4) * Real.exp (-ξ / 8) * Real.exp (-η / 8)) =
            (CS * Real.exp (-s / 4)) * (Real.exp (-ξ / 8) * Real.exp (-η / 8)) := by ring
        have h6 : (CS * Real.exp (-s / 4)) * (Real.exp (-ξ / 8) * Real.exp (-η / 8)) ≤
            Ctot * (Real.exp (-ξ / 8) * Real.exp (-η / 8)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        have h7 : Real.exp (-ξ / 8) * |hermiteEdgeScale (2 * (m + 1)) *
              goeHermiteS (m + 1) (hermiteEdgePt (2 * (m + 1)) η)
                (hermiteEdgePt (2 * (m + 1)) ξ)| * Real.exp (η / 8) ≤
            Ctot * (Real.exp (-ξ / 8) * Real.exp (-η / 8)) :=
          h3.trans ((mul_le_mul_of_nonneg_left h2 hCS.le).trans (by rw [h5]; exact h6))
        simpa only [w₁, w₂, mul_assoc] using h7
    · rw [abs_zero]; exact mul_nonneg (hw₁_nn _) (hw₂_nn _)
  have hKm_lim : ∀ p q, Tendsto (fun m ↦ Km m p q) atTop (𝓝 (K0 p q)) := fun ⟨ξ, c⟩ ⟨η, d⟩ ↦ by
    dsimp only [Km, K0]
    split_ifs with h
    · rcases fin2_cases_edge c with rfl | rfl <;> rcases fin2_cases_edge d with rfl | rfl
      · simp only [qm, q0, Kraw, goeAiryKernel2_def, blockKernel2_zero_zero, ↓reduceIte]
        exact ((tendsto_const_nhds.mul (tendsto_goeHermiteS_edge ξ η)).mul tendsto_const_nhds)
      · simp only [qm, q0, Kraw, goeAiryKernel2_def, blockKernel2_zero_one, Fin.one_eq_zero_iff,
          OfNat.ofNat_ne_one, ↓reduceIte]
        refine ((tendsto_const_nhds.mul (tendsto_goeHermiteD_edge ξ η)).mul
          tendsto_const_nhds).congr fun m ↦ ?_
        rw [mul_inv, inv_inv]; ring
      · simp only [qm, q0, Kraw, goeAiryKernel2_def, blockKernel2_one_zero, Fin.one_eq_zero_iff,
          OfNat.ofNat_ne_one, ↓reduceIte]
        refine ((tendsto_const_nhds.mul (tendsto_goeHermiteI_edge ξ η)).mul
          tendsto_const_nhds).congr fun m ↦ ?_
        have hsc := (hermiteEdgeScale_pos (show 1 ≤ 2 * (m + 1) by omega)).ne'
        field_simp [hsc]
      · simp only [qm, q0, Kraw, goeAiryKernel2_def, blockKernel2_one_one, Fin.one_eq_zero_iff,
          OfNat.ofNat_ne_one, ↓reduceIte]
        refine ((tendsto_const_nhds.mul (tendsto_goeHermiteS_edge η ξ)).mul
          tendsto_const_nhds).congr fun m ↦ ?_
        have hsc := (hermiteEdgeScale_pos (show 1 ≤ 2 * (m + 1) by omega)).ne'
        rw [mul_inv, inv_inv]; field_simp [hsc]
    · exact tendsto_const_nhds
  rw [hdet0_eq]
  exact (tendsto_measureFredholmDet_of_dominated hKm_meas hw₁_nn hw₂_nn hKm_bd hint_w hKm_lim).congr
    fun m ↦ (hdet_eq m).symm

/-- **Even-`N` GOE soft-edge limit**: the edge-scaled CDF of the largest eigenvalue of
`gaussianEnsemble 1 (2 * (m + 1))` converges to `airyHankelCdf s`. -/
theorem tendsto_goe_even_cdf_edge (s : ℝ) :
    Tendsto (fun m : ℕ ↦ (gaussianMatrixMeasure (2 * (m + 1))).real {g |
        ((2 * (m + 1) : ℝ) ^ ((2 : ℝ) / 3)) *
          ((isHermitian_gaussianEnsemble 1 (2 * (m + 1)) g).eigenvalues₀ ⟨0, by simp⟩ - 2) ≤ s})
      atTop (𝓝 (airyHankelCdf s)) := by
  have hsq := (Real.continuous_sqrt.continuousAt.tendsto).comp (tendsto_goe_even_cdf_sq_edge s)
  rw [sqrt_goeAiryFredholmDet_eq_airyHankelCdf] at hsq
  exact hsq.congr fun m ↦ Real.sqrt_sq measureReal_nonneg

/-! ### Part 3: Cauchy interlacing bridge for unscaled GOE CDFs -/

private def restrictG (N : ℕ) (g : Fin (N + 1) × Fin (N + 1) → ℝ) : Fin N × Fin N → ℝ :=
  fun p ↦ g (p.1.castSucc, p.2.castSucc)

private lemma measurePreserving_restrictG (N : ℕ) :
    MeasurePreserving (restrictG N) (gaussianMatrixMeasure (N + 1)) (gaussianMatrixMeasure N) := by
  have hm : Measurable (restrictG N) :=
    measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (p.1.castSucc, p.2.castSucc)
  rw [gaussianMatrixMeasure_def, gaussianMatrixMeasure_def]
  refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  let s' : Fin (N + 1) × Fin (N + 1) → Set ℝ := fun p ↦
    if h : p.1.val < N ∧ p.2.val < N then s (⟨p.1.val, h.1⟩, ⟨p.2.val, h.2⟩) else Set.univ
  have hpre : restrictG N ⁻¹' Set.univ.pi s = Set.univ.pi s' := by
    ext g
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, restrictG, s']
    constructor
    · intro hg ⟨i, j⟩
      split_ifs with h
      · exact hg (⟨i.val, h.1⟩, ⟨j.val, h.2⟩)
      · exact Set.mem_univ _
    · intro hg ⟨i, j⟩
      have h := hg (i.castSucc, j.castSucc)
      simp only [Fin.val_castSucc, i.isLt, j.isLt, and_self, ↓reduceDIte] at h
      exact h
  rw [hpre, Measure.pi_pi]
  let S : Finset (Fin (N + 1) × Fin (N + 1)) :=
    Finset.univ.image fun p : Fin N × Fin N ↦ (p.1.castSucc, p.2.castSucc)
  have hsub : ∏ p : Fin (N + 1) × Fin (N + 1), gaussianReal 0 1 (s' p) =
      ∏ p ∈ S, gaussianReal 0 1 (s' p) := by
    refine (Finset.prod_subset (Finset.subset_univ S) fun p _ hp ↦ ?_).symm
    have hnot : ¬ (p.1.val < N ∧ p.2.val < N) := fun h ↦ hp (Finset.mem_image.mpr
      ⟨(⟨p.1.val, h.1⟩, ⟨p.2.val, h.2⟩), Finset.mem_univ _, Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩)
    simp only [s', hnot, ↓reduceDIte, measure_univ]
  rw [hsub, Finset.prod_image]
  · refine Finset.prod_congr rfl fun ⟨i, j⟩ _ ↦ ?_
    simp [s', i.isLt, j.isLt]
  · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
    have h1 := congrArg (fun p : Fin (N + 1) × Fin (N + 1) ↦ p.1.val) heq
    have h2 := congrArg (fun p : Fin (N + 1) × Fin (N + 1) ↦ p.2.val) heq
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)

private lemma goeRealMatrix_submatrix_eq (N : ℕ) (g : Fin (N + 1) × Fin (N + 1) → ℝ)
    (i j : Fin N) :
    goeRealMatrix (N + 1) g i.castSucc j.castSucc = goeRealMatrix N (restrictG N g) i j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hij' : i.castSucc < j.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hij
    rw [goeRealMatrix_apply_of_lt g hij', goeRealMatrix_apply_of_lt _ hij]; rfl
  · rw [goeRealMatrix_apply_self, goeRealMatrix_apply_self]; rfl
  · have hji' : j.castSucc < i.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hji
    rw [goeRealMatrix_apply_of_gt g hji', goeRealMatrix_apply_of_gt _ hji]; rfl

private lemma top_eigenvalue_principal_submatrix_le {N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {B : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hsub : ∀ i j : Fin N, A i.castSucc j.castSucc = B i j) :
    hB.eigenvalues₀ ⟨0, by simp; omega⟩ ≤ hA.eigenvalues₀ ⟨0, by simp⟩ := by
  let i₀ : Fin N :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))) ⟨0, by simp; omega⟩
  have hμ_eq : hB.eigenvalues i₀ = hB.eigenvalues₀ ⟨0, by simp; omega⟩ := by
    simp [Matrix.IsHermitian.eigenvalues, i₀]
  let v : EuclideanSpace ℝ (Fin N) := hB.eigenvectorBasis i₀
  have hv_norm : ‖v‖ = 1 := hB.eigenvectorBasis.orthonormal.1 i₀
  have hv_sq : ∑ i : Fin N, (v i) ^ 2 = 1 := by
    have h := congrArg (fun r : ℝ ↦ r ^ 2) hv_norm
    rw [EuclideanSpace.norm_sq_eq] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  let w : EuclideanSpace ℝ (Fin (N + 1)) :=
    (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm fun i ↦
      if h : i.val < N then v ⟨i.val, h⟩ else 0
  have hw_cast : ∀ i : Fin N, w i.castSucc = v i := fun i ↦ by
    simp [w, i.isLt]
  have hw_last : w (Fin.last N) = 0 := by simp [w]
  have hw_sq : ‖w‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, hw_last]
    simp only [Real.norm_eq_abs, sq_abs, hw_cast, zero_pow two_ne_zero, add_zero]
    exact hv_sq
  have hquad_eq : dotProduct (⇑w) (A *ᵥ ⇑w) = hB.eigenvalues₀ ⟨0, by simp; omega⟩ := by
    have hlhs : dotProduct (⇑w) (A *ᵥ ⇑w) = dotProduct (⇑v) (B *ᵥ ⇑v) := by
      simp only [dotProduct, mulVec, Fin.sum_univ_castSucc, hw_last, zero_mul, mul_zero,
        add_zero, hw_cast]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ by rw [hsub i j]
    rw [hlhs, hB.mulVec_eigenvectorBasis i₀, dotProduct_smul, smul_eq_mul, hμ_eq]
    have hvv : dotProduct (⇑v) (⇑v) = 1 := by
      simp only [dotProduct, ← sq]; exact hv_sq
    rw [hvv, mul_one]
  let U := hA.eigenvectorBasis
  have hdecomp : ⇑w = ∑ k : Fin (N + 1), inner ℝ (U k) w • ⇑(U k) := by
    have h := (U.sum_repr' w).symm
    ext i
    have hi := congrArg (fun u : EuclideanSpace ℝ (Fin (N + 1)) ↦ u i) h
    simpa using hi
  have hAw : A *ᵥ ⇑w = ∑ k : Fin (N + 1), (inner ℝ (U k) w * hA.eigenvalues k) • ⇑(U k) := by
    rw [hdecomp, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis k, smul_smul]
  have hquad_spec : dotProduct (⇑w) (A *ᵥ ⇑w) =
      ∑ k : Fin (N + 1), hA.eigenvalues k * (inner ℝ (U k) w) ^ 2 := by
    rw [hAw, dotProduct_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul]
    have hdot : dotProduct (⇑w) (⇑(U k)) = inner ℝ (U k) w := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp
    rw [hdot]; ring
  have hbound : ∑ k : Fin (N + 1), hA.eigenvalues k * (inner ℝ (U k) w) ^ 2 ≤
      hA.eigenvalues₀ ⟨0, by simp⟩ * ∑ k : Fin (N + 1), (inner ℝ (U k) w) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk : hA.eigenvalues k ≤ hA.eigenvalues₀ ⟨0, by simp⟩ := by
      rw [Matrix.IsHermitian.eigenvalues]
      exact hA.eigenvalues₀_antitone (Fin.le_def.mpr (Nat.zero_le _))
    exact mul_le_mul_of_nonneg_right hk (sq_nonneg _)
  have hparseval : ∑ k : Fin (N + 1), (inner ℝ (U k) w) ^ 2 = 1 := by
    have hp := U.sum_sq_norm_inner_right w
    simpa only [Real.norm_eq_abs, sq_abs, hw_sq] using hp
  rw [hquad_spec] at hquad_eq
  rw [hparseval, mul_one] at hbound
  linarith

/-- **Cauchy interlacing bridge**: the unscaled GOE largest-eigenvalue CDF is antitone in the
matrix dimension `N ≥ 1`. -/
theorem goe_unscaled_cdf_antitone {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    (gaussianMatrixMeasure (N + 1)).real
        {g | goeOrderedEigenvalues (N + 1) g ⟨0, by omega⟩ ≤ t} ≤
      (gaussianMatrixMeasure N).real
        {g | goeOrderedEigenvalues N g ⟨0, by omega⟩ ≤ t} := by
  let A : Set (Fin (N + 1) × Fin (N + 1) → ℝ) :=
    {g | goeOrderedEigenvalues (N + 1) g ⟨0, by omega⟩ ≤ t}
  let B : Set (Fin N × Fin N → ℝ) :=
    {g | goeOrderedEigenvalues N g ⟨0, by omega⟩ ≤ t}
  have hBm : MeasurableSet B := by
    have hBeq : B = ((fun f : Fin N → ℝ ↦ f ⟨0, by omega⟩) ∘ goeOrderedEigenvalues N) ⁻¹' Iic t :=
      rfl
    rw [hBeq]
    exact ((measurable_pi_apply ⟨0, by omega⟩).comp (measurable_goeOrderedEigenvalues N))
      measurableSet_Iic
  have hsub : A ⊆ restrictG N ⁻¹' B := fun g hg ↦ by
    simp only [Set.mem_preimage, B, Set.mem_ofPred_eq]
    have hle := top_eigenvalue_principal_submatrix_le hN
      (isHermitian_goeRealMatrix (N + 1) g)
      (isHermitian_goeRealMatrix N (restrictG N g))
      (goeRealMatrix_submatrix_eq N g)
    have h1 : goeOrderedEigenvalues N (restrictG N g) ⟨0, by omega⟩ =
        (isHermitian_goeRealMatrix N (restrictG N g)).eigenvalues₀ ⟨0, by simp; omega⟩ := by
      rw [goeOrderedEigenvalues_def]; rfl
    have h2 : goeOrderedEigenvalues (N + 1) g ⟨0, by omega⟩ =
        (isHermitian_goeRealMatrix (N + 1) g).eigenvalues₀ ⟨0, by simp⟩ := by
      rw [goeOrderedEigenvalues_def]; rfl
    rw [h1]; exact hle.trans (h2 ▸ hg)
  have hpre_eq : (gaussianMatrixMeasure (N + 1)).real (restrictG N ⁻¹' B) =
      (gaussianMatrixMeasure N).real B := by
    rw [Measure.real, Measure.real,
      (measurePreserving_restrictG N).measure_preimage hBm.nullMeasurableSet]
  rw [← hpre_eq]
  exact measureReal_mono hsub

/-! ### Part 4: All-`N` (under standard Lean axioms) GOE Tracy--Widom Edge Law -/

private lemma tendsto_mul_sqrt_sub_sqrt_add (c : ℝ) :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) ^ ((1 : ℝ) / 6)) *
        (Real.sqrt (2 * (n + 1 : ℝ)) - Real.sqrt (2 * (n + 1 : ℝ) + c)))
      atTop (𝓝 0) := by
  have hzero : Tendsto (fun n : ℕ ↦ |c| / Real.sqrt 2 * ((n + 1 : ℝ) ^ (-((1 : ℝ) / 3))))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ (-((1 : ℝ) / 3))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)
    have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h3 := (h1.comp h2).const_mul (|c| / Real.sqrt 2)
    rw [mul_zero] at h3
    exact h3
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [eventually_ge_atTop (Nat.ceil |c| + 1)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hc_le : |c| ≤ (n : ℝ) := by
    have : (Nat.ceil |c| : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show Nat.ceil |c| ≤ n by omega)
    exact (Nat.le_ceil |c|).trans this
  have h2_pos : 0 < 2 * ((n : ℝ) + 1) + c := by linarith [neg_abs_le c]
  have hden_pos : 0 < Real.sqrt (2 * ((n : ℝ) + 1)) + Real.sqrt (2 * ((n : ℝ) + 1) + c) :=
    add_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr h2_pos)
  have hrat : Real.sqrt (2 * ((n : ℝ) + 1)) - Real.sqrt (2 * ((n : ℝ) + 1) + c) =
      -c / (Real.sqrt (2 * ((n : ℝ) + 1)) + Real.sqrt (2 * ((n : ℝ) + 1) + c)) := by
    rw [eq_div_iff hden_pos.ne']
    have hs1 : Real.sqrt (2 * ((n : ℝ) + 1)) ^ 2 = 2 * ((n : ℝ) + 1) :=
      Real.sq_sqrt (by positivity)
    have hs2 : Real.sqrt (2 * ((n : ℝ) + 1) + c) ^ 2 = 2 * ((n : ℝ) + 1) + c :=
      Real.sq_sqrt h2_pos.le
    nlinarith
  rw [Real.norm_eq_abs, hrat, abs_mul, abs_div, abs_neg,
    abs_of_pos (Real.rpow_pos_of_pos hn_pos _), abs_of_pos hden_pos]
  have hden_ge : Real.sqrt (2 * ((n : ℝ) + 1)) ≤
      Real.sqrt (2 * ((n : ℝ) + 1)) + Real.sqrt (2 * ((n : ℝ) + 1) + c) :=
    le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hdiv_le : |c| / (Real.sqrt (2 * ((n : ℝ) + 1)) + Real.sqrt (2 * ((n : ℝ) + 1) + c)) ≤
      |c| / Real.sqrt (2 * ((n : ℝ) + 1)) :=
    div_le_div_of_nonneg_left (abs_nonneg c) (Real.sqrt_pos.mpr (by positivity)) hden_ge
  calc ((n : ℝ) + 1) ^ ((1 : ℝ) / 6) *
        (|c| / (Real.sqrt (2 * ((n : ℝ) + 1)) + Real.sqrt (2 * ((n : ℝ) + 1) + c)))
      ≤ ((n : ℝ) + 1) ^ ((1 : ℝ) / 6) * (|c| / Real.sqrt (2 * ((n : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hdiv_le (Real.rpow_pos_of_pos hn_pos _).le
    _ = |c| / Real.sqrt 2 * ((n + 1 : ℝ) ^ (-((1 : ℝ) / 3))) := by
        rw [Real.sqrt_mul zero_le_two, Real.sqrt_eq_rpow ((n : ℝ) + 1)]
        have hpow : ((n : ℝ) + 1) ^ ((1 : ℝ) / 6) / ((n : ℝ) + 1) ^ ((1 : ℝ) / 2) =
            ((n : ℝ) + 1) ^ (-((1 : ℝ) / 3)) := by
          rw [← Real.rpow_sub hn_pos]; congr 1; norm_num
        rw [← hpow]; ring

private lemma eventually_hermiteEdgePt_odd_le_even_prev (s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      hermiteEdgePt (2 * (m + 1) + 1) s ≤ hermiteEdgePt (2 * (m + 1)) (s + ε) := by
  have hsqrt : Tendsto (fun m : ℕ ↦ Real.sqrt 2 * (((2 * (m + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 6)) *
      (Real.sqrt (2 * ((2 * (m + 1) : ℕ) : ℝ)) -
        Real.sqrt (2 * ((2 * (m + 1) + 1 : ℕ) : ℝ)))) atTop (𝓝 0) := by
    have hsub : Tendsto (fun m : ℕ ↦ 2 * m + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩
    have h1 := ((tendsto_mul_sqrt_sub_sqrt_add 2).comp hsub).const_mul (Real.sqrt 2)
    rw [mul_zero] at h1
    refine h1.congr fun m ↦ ?_
    dsimp only [Function.comp_def]
    have hcast1 : ((2 * (m + 1) : ℕ) : ℝ) = ((2 * m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    have hcast2 : 2 * ((2 * (m + 1) + 1 : ℕ) : ℝ) =
        2 * (((2 * m + 1 : ℕ) : ℝ) + 1) + 2 := by push_cast; ring
    rw [hcast1, hcast2]; ring
  have hratio : Tendsto (fun m : ℕ ↦
      (((2 * (m + 1) : ℕ) : ℝ) / ((2 * (m + 1) + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 6)) atTop (𝓝 1) := by
    have hq : Tendsto (fun m : ℕ ↦
        ((2 * (m + 1) : ℕ) : ℝ) / ((2 * (m + 1) + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun m : ℕ ↦ 1 - 1 / ((2 * (m + 1) + 1 : ℕ) : ℝ)) atTop (𝓝 (1 - 0)) := by
        refine tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop ?_)
        exact tendsto_natCast_atTop_atTop.comp
          (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩)
      rw [sub_zero] at h1
      refine h1.congr fun m ↦ ?_
      have hne : ((2 * (m + 1) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne]; push_cast; ring
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ ((1 : ℝ) / 6)) 1 :=
      Real.continuousAt_rpow_const 1 _ (Or.inl one_ne_zero)
    simpa [Function.comp_def, Real.one_rpow] using hcont.tendsto.comp hq
  have htot : Tendsto (fun m : ℕ ↦
      Real.sqrt 2 * (((2 * (m + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 6)) *
        (hermiteEdgePt (2 * (m + 1)) (s + ε) - hermiteEdgePt (2 * (m + 1) + 1) s))
      atTop (𝓝 ε) := by
    have hlim := (hsqrt.add ((tendsto_const_nhds (x := (1 : ℝ)) |>.sub hratio).const_mul s)).add
      (tendsto_const_nhds (x := ε))
    simp only [sub_self, mul_zero, zero_add] at hlim
    refine hlim.congr fun m ↦ ?_
    have h1 : (0 : ℝ) < ((2 * (m + 1) : ℕ) : ℝ) := by positivity
    have h2 : (0 : ℝ) < ((2 * (m + 1) + 1 : ℕ) : ℝ) := by positivity
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hp1 : ((2 * (m + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 6) ≠ 0 := (Real.rpow_pos_of_pos h1 _).ne'
    have hp2 : ((2 * (m + 1) + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6) ≠ 0 := (Real.rpow_pos_of_pos h2 _).ne'
    rw [hermiteEdgePt_def, hermiteEdgePt_def, Real.div_rpow h1.le h2.le]
    field_simp [hsq2, hp1, hp2]; ring
  filter_upwards [htot.eventually (Ioi_mem_nhds hε)] with m hm
  have hfac : 0 < Real.sqrt 2 * (((2 * (m + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 6)) :=
    mul_pos (Real.sqrt_pos.mpr zero_lt_two) (Real.rpow_pos_of_pos (by positivity) _)
  have hdiff : 0 < hermiteEdgePt (2 * (m + 1)) (s + ε) - hermiteEdgePt (2 * (m + 1) + 1) s :=
    pos_of_mul_pos_right hm hfac.le
  linarith

private lemma eventually_hermiteEdgePt_even_next_le_odd (s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      hermiteEdgePt (2 * (m + 2)) (s - ε) ≤ hermiteEdgePt (2 * (m + 1) + 1) s := by
  have hsqrt : Tendsto (fun m : ℕ ↦ Real.sqrt 2 * (((2 * (m + 2) : ℕ) : ℝ) ^ ((1 : ℝ) / 6)) *
      (Real.sqrt (2 * ((2 * (m + 1) + 1 : ℕ) : ℝ)) -
        Real.sqrt (2 * ((2 * (m + 2) : ℕ) : ℝ)))) atTop (𝓝 0) := by
    have hsub : Tendsto (fun m : ℕ ↦ 2 * m + 3) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩
    have h1 := ((tendsto_mul_sqrt_sub_sqrt_add (-2)).comp hsub).const_mul (-Real.sqrt 2)
    rw [mul_zero] at h1
    refine h1.congr fun m ↦ ?_
    dsimp only [Function.comp_def]
    have hcast1 : ((2 * (m + 2) : ℕ) : ℝ) = ((2 * m + 3 : ℕ) : ℝ) + 1 := by push_cast; ring
    have hcast2 : 2 * ((2 * (m + 1) + 1 : ℕ) : ℝ) =
        2 * (((2 * m + 3 : ℕ) : ℝ) + 1) + (-2) := by push_cast; ring
    rw [hcast1, hcast2]; ring
  have hratio : Tendsto (fun m : ℕ ↦
      (((2 * (m + 2) : ℕ) : ℝ) / ((2 * (m + 1) + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 6)) atTop (𝓝 1) := by
    have hq : Tendsto (fun m : ℕ ↦
        ((2 * (m + 2) : ℕ) : ℝ) / ((2 * (m + 1) + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun m : ℕ ↦ 1 + 1 / ((2 * (m + 1) + 1 : ℕ) : ℝ)) atTop (𝓝 (1 + 0)) := by
        refine tendsto_const_nhds.add (tendsto_const_nhds.div_atTop ?_)
        exact tendsto_natCast_atTop_atTop.comp
          (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩)
      rw [add_zero] at h1
      refine h1.congr fun m ↦ ?_
      have hne : ((2 * (m + 1) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne]; push_cast; ring
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ ((1 : ℝ) / 6)) 1 :=
      Real.continuousAt_rpow_const 1 _ (Or.inl one_ne_zero)
    simpa [Function.comp_def, Real.one_rpow] using hcont.tendsto.comp hq
  have htot : Tendsto (fun m : ℕ ↦
      Real.sqrt 2 * (((2 * (m + 2) : ℕ) : ℝ) ^ ((1 : ℝ) / 6)) *
        (hermiteEdgePt (2 * (m + 1) + 1) s - hermiteEdgePt (2 * (m + 2)) (s - ε)))
      atTop (𝓝 ε) := by
    have hlim := (hsqrt.add ((hratio.sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul s)).add
      (tendsto_const_nhds (x := ε))
    simp only [sub_self, mul_zero, zero_add] at hlim
    refine hlim.congr fun m ↦ ?_
    have h1 : (0 : ℝ) < ((2 * (m + 2) : ℕ) : ℝ) := by positivity
    have h2 : (0 : ℝ) < ((2 * (m + 1) + 1 : ℕ) : ℝ) := by positivity
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hp1 : ((2 * (m + 2) : ℕ) : ℝ) ^ ((1 : ℝ) / 6) ≠ 0 := (Real.rpow_pos_of_pos h1 _).ne'
    have hp2 : ((2 * (m + 1) + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6) ≠ 0 := (Real.rpow_pos_of_pos h2 _).ne'
    rw [hermiteEdgePt_def, hermiteEdgePt_def, Real.div_rpow h1.le h2.le]
    field_simp [hsq2, hp1, hp2]; ring
  filter_upwards [htot.eventually (Ioi_mem_nhds hε)] with m hm
  have hfac : 0 < Real.sqrt 2 * (((2 * (m + 2) : ℕ) : ℝ) ^ ((1 : ℝ) / 6)) :=
    mul_pos (Real.sqrt_pos.mpr zero_lt_two) (Real.rpow_pos_of_pos (by positivity) _)
  have hdiff : 0 < hermiteEdgePt (2 * (m + 1) + 1) s - hermiteEdgePt (2 * (m + 2)) (s - ε) :=
    pos_of_mul_pos_right hm hfac.le
  linarith

private def goeEdgeCdf (N : ℕ) (hN : 1 ≤ N) (s : ℝ) : ℝ :=
  (gaussianMatrixMeasure N).real
    {g | goeOrderedEigenvalues N g ⟨0, by omega⟩ ≤ hermiteEdgePt N s}

private lemma goeEdgeCdf_eq_scaled {N : ℕ} (hN : 1 ≤ N) (s : ℝ) :
    goeEdgeCdf N hN s = (gaussianMatrixMeasure N).real {g |
      ((N : ℝ) ^ ((2 : ℝ) / 3)) *
        ((isHermitian_gaussianEnsemble 1 N g).eigenvalues₀ ⟨0, by simp; omega⟩ - 2) ≤ s} := by
  dsimp only [goeEdgeCdf]
  congr 1; ext g
  exact (goe_edge_event_iff hN g s).symm

private lemma tendsto_goeEdgeCdf_even (s : ℝ) :
    Tendsto (fun m : ℕ ↦ goeEdgeCdf (2 * (m + 1)) (by omega) s) atTop (𝓝 (airyHankelCdf s)) := by
  refine (tendsto_goe_even_cdf_edge s).congr fun m ↦ ?_
  rw [goeEdgeCdf_eq_scaled]
  congr 1; ext g
  simp [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]

private lemma tendsto_goeEdgeCdf_odd (s : ℝ) :
    Tendsto (fun m : ℕ ↦ goeEdgeCdf (2 * (m + 1) + 1) (by omega) s)
      atTop (𝓝 (airyHankelCdf s)) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨ε, hε_pos, hε_cont⟩ :=
    Metric.continuousAt_iff.mp continuous_airyHankelCdf.continuousAt (δ / 2) (half_pos hδ)
  have hF_plus : |airyHankelCdf (s + ε / 2) - airyHankelCdf s| < δ / 2 := by
    have h := hε_cont (x := s + ε / 2) (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε_pos)]; linarith)
    simpa [Real.dist_eq] using h
  have hF_minus : |airyHankelCdf (s - ε / 2) - airyHankelCdf s| < δ / 2 := by
    have h := hε_cont (x := s - ε / 2) (by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε_pos)]; linarith)
    simpa [Real.dist_eq] using h
  have hev_hi := eventually_hermiteEdgePt_odd_le_even_prev s (half_pos hε_pos)
  have hev_lo := eventually_hermiteEdgePt_even_next_le_odd s (half_pos hε_pos)
  have hlim_hi := (tendsto_goeEdgeCdf_even (s + ε / 2)).eventually
    (Metric.ball_mem_nhds _ (half_pos hδ))
  have hlim_lo := ((tendsto_goeEdgeCdf_even (s - ε / 2)).comp (tendsto_add_atTop_nat 1)).eventually
    (Metric.ball_mem_nhds _ (half_pos hδ))
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hev_hi.and (hev_lo.and (hlim_hi.and hlim_lo)))
  refine ⟨M, fun m hm ↦ ?_⟩
  rcases hM m hm with ⟨hpt_hi, hpt_lo, hball_hi, hball_lo⟩
  have hupper : goeEdgeCdf (2 * (m + 1) + 1) (by omega) s ≤
      goeEdgeCdf (2 * (m + 1)) (by omega) (s + ε / 2) := by
    dsimp only [goeEdgeCdf]
    exact (goe_unscaled_cdf_antitone (N := 2 * (m + 1)) (by omega) _).trans
      (measureReal_mono fun g hg ↦ Set.mem_ofPred_eq.mpr ((Set.mem_ofPred_eq.mp hg).trans hpt_hi))
  have hlower : goeEdgeCdf (2 * (m + 2)) (by omega) (s - ε / 2) ≤
      goeEdgeCdf (2 * (m + 1) + 1) (by omega) s := by
    have hanti := goe_unscaled_cdf_antitone (N := 2 * (m + 1) + 1) (by omega)
      (hermiteEdgePt (2 * (m + 1) + 1) s)
    have hmon : goeEdgeCdf (2 * (m + 2)) (by omega) (s - ε / 2) ≤
        (gaussianMatrixMeasure (2 * (m + 2))).real
          {g | goeOrderedEigenvalues (2 * (m + 2)) g ⟨0, by omega⟩ ≤
            hermiteEdgePt (2 * (m + 1) + 1) s} :=
      measureReal_mono fun g hg ↦ Set.mem_ofPred_eq.mpr ((Set.mem_ofPred_eq.mp hg).trans hpt_lo)
    have hcast : 2 * (m + 1) + 1 + 1 = 2 * (m + 2) := by omega
    have hanti' : (gaussianMatrixMeasure (2 * (m + 2))).real
        {g | goeOrderedEigenvalues (2 * (m + 2)) g ⟨0, by omega⟩ ≤
          hermiteEdgePt (2 * (m + 1) + 1) s} ≤
        goeEdgeCdf (2 * (m + 1) + 1) (by omega) s := by
      dsimp only [goeEdgeCdf]; convert hanti using 2
    exact hmon.trans hanti'
  rw [Real.dist_eq] at hball_hi
  simp only [Function.comp_def, Real.dist_eq] at hball_lo
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith [(abs_lt.mp hball_lo).1, (abs_lt.mp hF_minus).1]
  · linarith [(abs_lt.mp hball_hi).2, (abs_lt.mp hF_plus).2]

/-- **GOE Tracy--Widom Edge Law (All `N`, under standard Lean axioms)**: the edge-rescaled largest
eigenvalue
`N^{2/3} (λ_max(G_N) - 2)` of the `N × N` Gaussian Orthogonal Ensemble (`β = 1`) converges in
distribution to the GOE Tracy--Widom distribution `F₁(s) = airyHankelCdf s`. -/
theorem goe_tracy_widom_edge_law_zfc (s : ℝ) :
    Tendsto (fun n : ℕ ↦ (gaussianMatrixMeasure (n + 1)).real {g |
        ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
          ((isHermitian_gaussianEnsemble 1 (n + 1) g).eigenvalues₀ ⟨0, by simp⟩ - 2) ≤ s})
      atTop (𝓝 (airyHankelCdf s)) := by
  have hall : Tendsto (fun n : ℕ ↦ goeEdgeCdf (n + 1) (Nat.succ_pos n) s)
      atTop (𝓝 (airyHankelCdf s)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp (tendsto_goeEdgeCdf_even s) δ hδ
    obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp (tendsto_goeEdgeCdf_odd s) δ hδ
    refine ⟨2 * max M₁ M₂ + 2, fun n hn ↦ ?_⟩
    rcases Nat.even_or_odd (n + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk1 : 1 ≤ k := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
      have hnk : n + 1 = 2 * (m + 1) := by omega
      have h := hM₁ m (by omega)
      have heq : goeEdgeCdf (n + 1) (Nat.succ_pos n) s = goeEdgeCdf (2 * (m + 1)) (by omega) s := by
        congr 1
      rw [heq]; exact h
    · have hk1 : 1 ≤ k := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
      have hnk : n + 1 = 2 * (m + 1) + 1 := by omega
      have h := hM₂ m (by omega)
      have heq : goeEdgeCdf (n + 1) (Nat.succ_pos n) s =
          goeEdgeCdf (2 * (m + 1) + 1) (by omega) s := by
        congr 1
      rw [heq]; exact h
  refine hall.congr fun n ↦ ?_
  rw [goeEdgeCdf_eq_scaled]
  congr 1; ext g
  simp [Nat.cast_add, Nat.cast_one]

end ProbabilityTheory
end
