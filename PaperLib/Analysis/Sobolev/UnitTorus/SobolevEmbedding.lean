module

public import PaperLib.Analysis.Sobolev.UnitTorus.DifferentialOperators
public import TauCeti.Analysis.Fourier.Torus.Smooth

import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Lebesgue.BiUnion
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Periodic `H¹` Sobolev Embedding and Iterated Fejér Smoothing on `𝕋ⁿ`

Periodic first-order Sobolev embeddings `H¹_#(𝕋ⁿ) ↪ L^q(𝕋ⁿ)` (`n ≥ 2`) and multivariate Fejér
smoothing across `ToroidalSobolev n s`, `ToroidalSolenoidal n s`, and `ToroidalVecLp n q`.

## Main declarations

* Scalar Sobolev embedding: `UnitAddTorus.IsAdmissibleH1Target`, `UnitAddTorus.sobolevH1ToLp`,
  `UnitAddTorus.sobolevH1ToLpOfReal`, `UnitAddTorus.exists_sobolevH1ToLp_const`.
* Vector Euclidean `L^q` embedding: `UnitAddTorus.ToroidalVecLp`, `UnitAddTorus.vecToL2`,
  `UnitAddTorus.vecSobolevH1ToLp`, `UnitAddTorus.exists_vecSobolevH1ToLp_const`.
* Multivariate Fejér smoothing: `UnitAddTorus.fejerWeight`, `UnitAddTorus.fejerBox`,
  `UnitAddTorus.fejerKernel`, `UnitAddTorus.sobolevFejerSmooth`,
  `UnitAddTorus.vecSobolevFejerSmooth`, `UnitAddTorus.solenoidalFejerSmooth`,
  `UnitAddTorus.vecFejerSmooth`, `UnitAddTorus.vecFejerSmoothLp`,
  `UnitAddTorus.tendsto_vecFejerSmoothLp`,
  `UnitAddTorus.tendsto_solenoidalFejerSmooth_and_vecFejerSmoothLp`.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology TauCeti.UnitAddTorus
open scoped ComplexConjugate ContDiff Convolution ENNReal Gradient InnerProductSpace NNReal

namespace UnitAddTorus

private theorem trigSum_mem_smooth {n : ℕ} (S : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ) :
    (fun z : UnitAddTorus (Fin n) ↦ ∑ ξ ∈ S, c ξ * mFourier ξ z) ∈ smoothFunctions (Fin n) := by
  convert Submodule.sum_mem (smoothFunctions (Fin n)) (t := S)
    (fun ξ _ ↦ Submodule.smul_mem _ (c ξ) (mFourier_mem_smoothFunctions ξ)) using 1
  ext z; simp [smul_eq_mul]

private theorem mFourierCoeff_trigSum {n : ℕ} (S : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ)
    (η : Fin n → ℤ) :
    mFourierCoeff (fun z : UnitAddTorus (Fin n) ↦ ∑ ξ ∈ S, c ξ * mFourier ξ z) η =
      if η ∈ S then c η else 0 := by
  classical
  have hF : ((∑ ξ ∈ S, c ξ • mFourierSmooth ξ : smoothFunctions (Fin n)) :
      UnitAddTorus (Fin n) → ℂ) = fun z ↦ ∑ ξ ∈ S, c ξ * mFourier ξ z := by ext z; simp
  rw [← hF, ← mFourierCoeffₗ_apply]
  simp [mFourierCoeffₗ_apply, coe_mFourierSmooth, mFourierCoeff_mFourier, Pi.single_apply]

private abbrev singleCLM (n : ℕ) (j : Fin n) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single j (1 : ℝ))

/-! ### 1. Admissible Exponents and Scalar `H¹_#(𝕋ⁿ) ↪ L^q(𝕋ⁿ)` Embedding -/

section ScalarEmbedding

/-- Admissibility predicate for finite target Lebesgue exponents `q : ℝ` in `H¹_#(𝕋ⁿ) ↪ L^q(𝕋ⁿ)`
(`n ≥ 2`): every `q ≥ 1` is admissible when `n = 2`, and `1 ≤ q ≤ 2n / (n - 2)` when `n ≥ 3`. -/
def IsAdmissibleH1Target (n : ℕ) (q : ℝ) : Prop :=
  2 ≤ n ∧ 1 ≤ q ∧ (n = 2 ∨ (3 ≤ n ∧ q ≤ 2 * (n : ℝ) / ((n : ℝ) - 2)))

/-- Definition lemma for `IsAdmissibleH1Target`. -/
theorem isAdmissibleH1Target_def (n : ℕ) (q : ℝ) : IsAdmissibleH1Target n q =
    (2 ≤ n ∧ 1 ≤ q ∧ (n = 2 ∨ (3 ≤ n ∧ q ≤ 2 * (n : ℝ) / ((n : ℝ) - 2)))) := by rfl

/-- Equivalence characterization of `IsAdmissibleH1Target`. -/
@[grind =] theorem isAdmissibleH1Target_iff {n : ℕ} {q : ℝ} : IsAdmissibleH1Target n q ↔
    2 ≤ n ∧ 1 ≤ q ∧ (n = 2 ∨ (3 ≤ n ∧ q ≤ 2 * (n : ℝ) / ((n : ℝ) - 2))) := by rfl

/-- Dimension lower bound `2 ≤ n` from `IsAdmissibleH1Target n q`. -/
theorem IsAdmissibleH1Target.two_le {n : ℕ} {q : ℝ} (h : IsAdmissibleH1Target n q) : 2 ≤ n := h.1

/-- Exponent lower bound `1 ≤ q` from `IsAdmissibleH1Target n q`. -/
theorem IsAdmissibleH1Target.one_le {n : ℕ} {q : ℝ} (h : IsAdmissibleH1Target n q) : 1 ≤ q :=
  h.2.1

/-- Critical exponent disjunction on `(ENNReal.ofReal q).toReal` from `IsAdmissibleH1Target`. -/
theorem IsAdmissibleH1Target.crit_ofReal {n : ℕ} {q : ℝ} (h : IsAdmissibleH1Target n q) :
    n = 2 ∨ (ENNReal.ofReal q).toReal ≤ 2 * (n : ℝ) / ((n : ℝ) - 2) := by
  rw [ENNReal.toReal_ofReal (zero_le_one.trans h.2.1)]; exact h.2.2.imp id And.right

/-- In dimension `n = 2`, every finite exponent `q ≥ 1` is an admissible `H¹` target. -/
theorem isAdmissibleH1Target_two {q : ℝ} (hq : 1 ≤ q) : IsAdmissibleH1Target 2 q :=
  ⟨le_rfl, hq, Or.inl rfl⟩

/-- For every `n ≥ 2`, `q = 2` is an admissible `H¹` target exponent. -/
theorem isAdmissibleH1Target_self {n : ℕ} (hn : 2 ≤ n) : IsAdmissibleH1Target n 2 := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · exact ⟨le_rfl, one_le_two, Or.inl rfl⟩
  · have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    exact ⟨hn, one_le_two, Or.inr ⟨hn3, (le_div_iff₀ (by linarith)).mpr (by linarith)⟩⟩

/-- For every `n ≥ 3`, the critical exponent `2n / (n - 2)` is an admissible `H¹` target. -/
theorem isAdmissibleH1Target_critical {n : ℕ} (hn : 3 ≤ n) :
    IsAdmissibleH1Target n (2 * (n : ℝ) / ((n : ℝ) - 2)) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨by omega, (one_le_div (by linarith)).mpr (by linarith), Or.inr ⟨hn, le_rfl⟩⟩

private abbrev torusProj (n : ℕ) (y : Fin n → ℝ) : UnitAddTorus (Fin n) := fun i ↦ ↑(y i)

private theorem continuous_torusProj_ofLp (n : ℕ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ torusProj n x.ofLp) :=
  continuous_pi fun i ↦
    (AddCircle.continuous_mk' 1).comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

private def cubeOpen (n : ℕ) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
  ⟨{x | ∀ i : Fin n, x.ofLp i ∈ Set.Ioo (-1 : ℝ) 2}, by
    rw [show {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x.ofLp i ∈ Set.Ioo (-1 : ℝ) 2} =
      ⋂ i : Fin n, EuclideanSpace.proj (𝕜 := ℝ) i ⁻¹' Set.Ioo (-1 : ℝ) 2 by ext; simp]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous⟩

private def fundCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, x.ofLp i ∈ Set.Ioc 0 1}

private def closedBox (n : ℕ) (a b : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm '' Set.univ.pi (fun _ ↦ Set.Icc a b)

private theorem isCompact_closedBox (n : ℕ) (a b : ℝ) : IsCompact (closedBox n a b) :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous

private theorem mem_closedBox {n : ℕ} {a b : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ closedBox n a b ↔ ∀ i : Fin n, x.ofLp i ∈ Set.Icc a b :=
  ⟨by rintro ⟨y, hy, rfl⟩ i; exact hy i (Set.mem_univ i), fun hx ↦ ⟨x.ofLp, fun i _ ↦ hx i, rfl⟩⟩

private theorem closure_fundCube_sub (n : ℕ) : closure (fundCube n) ⊆ closedBox n 0 1 :=
  closure_minimal (fun _ hx ↦ mem_closedBox.mpr fun i ↦ Set.Ioc_subset_Icc_self (hx i))
    (isCompact_closedBox n 0 1).isClosed

private theorem isCompact_closure_fundCube (n : ℕ) : IsCompact (closure (fundCube n)) :=
  (isCompact_closedBox n 0 1).of_isClosed_subset isClosed_closure (closure_fundCube_sub n)

private theorem closure_fundCube_subset_cubeOpen (n : ℕ) :
    closure (fundCube n) ⊆ (cubeOpen n : Set (EuclideanSpace ℝ (Fin n))) :=
  (closure_fundCube_sub n).trans fun _ hx i ↦ by
    have hi := mem_closedBox.mp hx i; exact ⟨by linarith [hi.1], by linarith [hi.2]⟩

private theorem lintegral_preimage_euclid_shift {n : ℕ} (g : UnitAddTorus (Fin n) → ℝ≥0∞)
    (a : Fin n → ℝ) :
    ∫⁻ x in {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x.ofLp i ∈ Set.Ioc (a i) (a i + 1)},
      g (torusProj n x.ofLp) ∂volume = ∫⁻ z : UnitAddTorus (Fin n), g z := by
  have h1 : ∫⁻ y in {y : Fin n → ℝ | ∀ i, y i ∈ Set.Ioc (a i) (a i + 1)}, g (torusProj n y) =
      ∫⁻ z : UnitAddTorus (Fin n), g z := by
    rw [volume_eq_pi_haarAddCircle]; exact (UnitAddTorus.lintegral_preimage g a).symm
  exact ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n))
    |>.setLIntegral_comp_preimage_emb (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding
    (fun y ↦ g (torusProj n y)) _).trans h1

private theorem lintegral_cubeOpen_le {n : ℕ} (g : UnitAddTorus (Fin n) → ℝ≥0∞) :
    ∫⁻ x in (cubeOpen n : Set (EuclideanSpace ℝ (Fin n))), g (torusProj n x.ofLp) ∂volume ≤
      (3 : ℝ≥0∞) ^ n * ∫⁻ z : UnitAddTorus (Fin n), g z := by
  classical
  let I3 : Finset ℤ := {-1, 0, 1}
  let T : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n ↦ I3
  let tile (k : Fin n → ℤ) : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | ∀ i : Fin n, x.ofLp i ∈ Set.Ioc (k i : ℝ) ((k i : ℝ) + 1)}
  have hsub : (cubeOpen n : Set (EuclideanSpace ℝ (Fin n))) ⊆ ⋃ k ∈ T, tile k := fun x hx ↦ by
    have hcoord (i : Fin n) : ∃ m ∈ I3, x.ofLp i ∈ Set.Ioc (m : ℝ) ((m : ℝ) + 1) := by
      by_cases h0 : x.ofLp i ≤ 0
      · refine ⟨-1, by simp [I3], ?_, ?_⟩ <;> norm_num <;> linarith [(hx i).1]
      · by_cases h1 : x.ofLp i ≤ 1
        · refine ⟨0, by simp [I3], ?_, ?_⟩ <;> norm_num <;> linarith
        · refine ⟨1, by simp [I3], ?_, ?_⟩ <;> norm_num <;> linarith [(hx i).2]
    choose k hk_mem hk_in using hcoord
    exact Set.mem_biUnion (Fintype.mem_piFinset.mpr hk_mem) hk_in
  have hcard : (T.card : ℝ≥0∞) ≤ (3 : ℝ≥0∞) ^ n := by
    exact_mod_cast (by simpa [T, Fintype.card_piFinset_const] using
      Nat.pow_le_pow_left (by decide : I3.card ≤ 3) n : T.card ≤ 3 ^ n)
  refine (lintegral_mono_set hsub).trans ((TauCeti.lintegral_biUnion_finset_le T tile _).trans ?_)
  rw [Finset.sum_congr rfl fun k _ ↦ lintegral_preimage_euclid_shift g (fun i ↦ (k i : ℝ)),
    Finset.sum_const, nsmul_eq_mul]; gcongr

private theorem setIntegral_cubeOpen_le {n : ℕ} {ψ : UnitAddTorus (Fin n) → ℝ}
    (hψ_cont : Continuous ψ) (hψ_nn : ∀ z, 0 ≤ ψ z) :
    ∫ x in (cubeOpen n : Set (EuclideanSpace ℝ (Fin n))), ψ (torusProj n x.ofLp) ∂volume ≤
      (3 : ℝ) ^ n * ∫ z : UnitAddTorus (Fin n), ψ z := by
  have hint : Integrable ψ volume :=
    hψ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace ψ)
  have hlin := lintegral_cubeOpen_le (n := n) (fun z ↦ ENNReal.ofReal (ψ z))
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hψ_nn)] at hlin
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ hψ_nn _)
    (hψ_cont.comp (continuous_torusProj_ofLp n)).aestronglyMeasurable.restrict]
  refine (ENNReal.toReal_mono (by finiteness) hlin).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (integral_nonneg hψ_nn)]

private def ballFinset (n m : ℕ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(m : ℤ)) (m : ℤ)).filter
    fun ξ ↦ ∑ j : Fin n, ξ j ^ 2 ≤ (m : ℤ) ^ 2

private theorem mem_ballFinset {n m : ℕ} {ξ : Fin n → ℤ} :
    ξ ∈ ballFinset n m ↔ waveNormSq ξ ≤ (m : ℝ) ^ 2 := by
  have hcast : (∑ j : Fin n, ξ j ^ 2 ≤ (m : ℤ) ^ 2) ↔ waveNormSq ξ ≤ (m : ℝ) ^ 2 := by
    rw [waveNormSq_def]; exact_mod_cast Iff.rfl
  rw [ballFinset, Finset.mem_filter, Fintype.mem_piFinset, hcast]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun j ↦ Finset.mem_Icc.2 ?_, h⟩⟩; rw [waveNormSq_def] at h
  have hj := (Finset.single_le_sum (fun i _ ↦ sq_nonneg (ξ i : ℝ)) (Finset.mem_univ j)).trans h
  have habs : |(ξ j : ℝ)| ≤ (m : ℝ) := by
    simpa [abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m)] using sq_le_sq.1 hj
  exact ⟨by exact_mod_cast (abs_le.1 habs).1, by exact_mod_cast (abs_le.1 habs).2⟩

private def trigTrunc (n : ℕ) {s : ℝ} (m : ℕ) (u : ToroidalSobolev n s)
    (z : UnitAddTorus (Fin n)) : ℝ := (∑ ξ ∈ ballFinset n m, u.coeff ξ * mFourier ξ z).re

private theorem ofReal_trigTrunc (n : ℕ) {s : ℝ} (m : ℕ) (u : ToroidalSobolev n s)
    (z : UnitAddTorus (Fin n)) :
    ((trigTrunc n m u z : ℝ) : ℂ) = ∑ ξ ∈ ballFinset n m, u.coeff ξ * mFourier ξ z := by
  refine Complex.ext rfl (Complex.conj_eq_iff_im.1 ?_).symm
  exact (map_sum (starRingEnd ℂ) _ _).trans <| Finset.sum_equiv (Equiv.neg (Fin n → ℤ))
    (fun ξ ↦ by simp [mem_ballFinset, waveNormSq_neg])
    fun ξ _ ↦ by simp [u.hermitian ξ, mFourier_neg]

private theorem trigTrunc_mem_smoothFunctions (n : ℕ) {s : ℝ} (m : ℕ) (u : ToroidalSobolev n s) :
    (fun z ↦ (trigTrunc n m u z : ℂ)) ∈ smoothFunctions (Fin n) := by
  simpa only [ofReal_trigTrunc] using trigSum_mem_smooth (ballFinset n m) u.coeff

private theorem continuous_trigTrunc (n : ℕ) {s : ℝ} (m : ℕ) (u : ToroidalSobolev n s) :
    Continuous (trigTrunc n m u) := by
  simpa only [Function.comp_def, Complex.ofReal_re] using Complex.continuous_re.comp
    (continuous_of_mem_smoothFunctions (trigTrunc_mem_smoothFunctions n m u))

private theorem mFourierCoeff_trigTrunc (n : ℕ) {s : ℝ} (m : ℕ) (u : ToroidalSobolev n s)
    (η : Fin n → ℤ) :
    mFourierCoeff (fun z ↦ (trigTrunc n m u z : ℂ)) η = (freqTrunc n s m u).coeff η := by
  simp only [ofReal_trigTrunc, mFourierCoeff_trigSum, mem_ballFinset, freqTrunc_coeff]

private theorem toL2_freqTrunc_ae (n m : ℕ) (v : ToroidalSobolev n 0) :
    (toL2 n (freqTrunc n 0 m v) : UnitAddTorus (Fin n) → ℝ) =ᵐ[volume] trigTrunc n m v := by
  let c : C(UnitAddTorus (Fin n), ℝ) := ⟨trigTrunc n m v, continuous_trigTrunc n m v⟩
  let g := ContinuousMap.toLp 2 volume ℝ c
  have hg : (g : UnitAddTorus (Fin n) → ℝ) =ᵐ[volume] c := ContinuousMap.coeFn_toLp volume c
  have hsymm : (toL2 n).symm g = freqTrunc n 0 m v := by
    ext η; rw [toL2_symm_coeff, ← mFourierCoeff_trigTrunc n m v η,
      mFourierCoeff_eq_integral_volume, mFourierCoeff_eq_integral_volume]
    exact integral_congr_ae (hg.mono fun _ hz ↦ by simp [c, hz])
  exact (hsymm ▸ LinearIsometryEquiv.apply_symm_apply (toL2 n) g) ▸ hg

private theorem integral_trigTrunc_sq (n m : ℕ) (v : ToroidalSobolev n 0) :
    ∫ z : UnitAddTorus (Fin n), (trigTrunc n m v z) ^ 2 = ‖freqTrunc n 0 m v‖ ^ 2 := by
  rw [← norm_toL2 n (freqTrunc n 0 m v), ← Lp.integral_norm_sq_eq_norm_sq]
  exact integral_congr_ae ((toL2_freqTrunc_ae n m v).mono fun _ hz ↦ by
    dsimp only; rw [hz, Real.norm_eq_abs, sq_abs])

private theorem gradient_trigTrunc_lift (n m : ℕ) (u : ToroidalSobolev n 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun z : EuclideanSpace ℝ (Fin n) ↦ trigTrunc n m u (torusProj n z.ofLp)) x =
      WithLp.toLp 2 fun j : Fin n ↦
        trigTrunc n m (partDerivSobolev n 1 j u) (torusProj n x.ofLp) := by
  let g : (Fin n → ℝ) → ℝ := fun y ↦ trigTrunc n m u (torusProj n y)
  have hgc_sm := mem_smoothFunctions.1 (trigTrunc_mem_smoothFunctions n m u)
  have hgc_diff := (hgc_sm.differentiable (by simp)) x.ofLp
  have hg_diff : DifferentiableAt ℝ g x.ofLp :=
    ((Complex.reCLM.contDiff.comp hgc_sm).differentiable (by simp)) x.ofLp
  have hcoord (j : Fin n) : fderiv ℝ g x.ofLp (Pi.single j 1) =
      trigTrunc n m (partDerivSobolev n 1 j u) (torusProj n x.ofLp) := by
    have hld_eq : lineDeriv (fun z ↦ (trigTrunc n m u z : ℂ)) (Pi.single j 1) =
        fun z ↦ (trigTrunc n m (partDerivSobolev n 1 j u) z : ℂ) := by
      refine eq_of_mFourierCoeff_eq
        (lineDeriv_mem_smoothFunctions (trigTrunc_mem_smoothFunctions n m u) _)
        (trigTrunc_mem_smoothFunctions n m _) fun η ↦ ?_
      rw [mFourierCoeff_lineDeriv (trigTrunc_mem_smoothFunctions n m u), mFourierCoeff_trigTrunc,
        mFourierCoeff_trigTrunc, freqTrunc_coeff, freqTrunc_coeff, partDerivSobolev_coeff]
      rw [Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb]) (by simp)]; split_ifs <;> simp
    have hfderiv_re : fderiv ℝ g x.ofLp =
        Complex.reCLM.comp (fderiv ℝ (fun y ↦ (trigTrunc n m u (torusProj n y) : ℂ)) x.ofLp) :=
      (Complex.reCLM.hasFDerivAt.comp x.ofLp hgc_diff.hasFDerivAt).fderiv
    have hval := congrArg Complex.re (congrFun hld_eq (torusProj n x.ofLp))
    simp only [Complex.ofReal_re] at hval
    rw [← hval, lineDeriv_coe (f := fun z ↦ (trigTrunc n m u z : ℂ)) x.ofLp (Pi.single j 1)
      hgc_diff, hfderiv_re, ContinuousLinearMap.comp_apply, Complex.reCLM_apply]
  apply HasGradientAt.gradient; rw [hasGradientAt_iff_hasFDerivAt]
  refine (hg_diff.hasFDerivAt.comp x (EuclideanSpace.equiv (Fin n) ℝ).hasFDerivAt).congr_fderiv ?_
  ext w; have hw : ((EuclideanSpace.equiv (Fin n) ℝ : _ →L[ℝ] _) w) =
      ∑ j : Fin n, w.ofLp j • Pi.single j (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct, hw, map_sum]
  simp only [map_smul, smul_eq_mul, hcoord, dotProduct, star_trivial]

private theorem w1p_norm_trigTrunc_le {n m : ℕ} (u : ToroidalSobolev n 1) :
    ∃ v : TauCeti.W1p volume (cubeOpen n) 2,
      TauCeti.W1p.value v =ᵐ[volume.restrict (cubeOpen n)]
        (fun x : EuclideanSpace ℝ (Fin n) ↦ trigTrunc n m u (torusProj n x.ofLp)) ∧
      ‖v‖ ≤ Real.sqrt ((3 : ℝ) ^ n * (1 + 4 * Real.pi ^ 2)) * ‖freqTrunc n 1 m u‖ := by
  let P : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ trigTrunc n m u (torusProj n x.ofLp)
  have hP : ContDiff ℝ 1 P :=
    ((Complex.reCLM.contDiff.comp (mem_smoothFunctions.1
      (trigTrunc_mem_smoothFunctions n m u))).comp
        (EuclideanSpace.equiv (Fin n) ℝ).contDiff).of_le (by simp)
  obtain ⟨v, hv_val, hv_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := cubeOpen n) (p := 2) isOpen_univ hP.contDiffOn
      (isCompact_closedBox n (-1) 2)
      (fun _ hx ↦ mem_closedBox.mpr fun i ↦ Set.Ioo_subset_Icc_self (hx i)) (Set.subset_univ _)
  refine ⟨v, hv_val, ?_⟩
  let u₀ := inclusion zero_le_one u
  have hval_sq : ‖TauCeti.W1p.value v‖ ^ 2 ≤ (3 : ℝ) ^ n * ‖freqTrunc n 1 m u‖ ^ 2 := by
    rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq,
      integral_congr_ae (hv_val.mono fun _ hx ↦ by rw [hx])]
    refine (setIntegral_cubeOpen_le (ψ := fun z ↦ (trigTrunc n m u z) ^ 2)
      ((continuous_trigTrunc n m u).pow 2) (fun _ ↦ sq_nonneg _)).trans ?_
    rw [show (fun z ↦ (trigTrunc n m u z) ^ 2) = fun z ↦ (trigTrunc n m u₀ z) ^ 2 by
        ext z; simp [trigTrunc, u₀],
      integral_trigTrunc_sq, show freqTrunc n 0 m u₀ =
        inclusion zero_le_one (freqTrunc n 1 m u) by ext ξ; simp [u₀, freqTrunc_coeff]]
    gcongr; exact norm_inclusion_le zero_le_one _
  have hgrad_sq : ‖TauCeti.W1p.gradient v‖ ^ 2 ≤
      (3 : ℝ) ^ n * (4 * Real.pi ^ 2 * ‖freqTrunc n 1 m u‖ ^ 2) := by
    rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    let d_u (j : Fin n) := recast (sub_self 1) (partDerivSobolev n 1 j u)
    let ψ : UnitAddTorus (Fin n) → ℝ := fun z ↦ ∑ j : Fin n, (trigTrunc n m (d_u j) z) ^ 2
    have hc_j (j : Fin n) : Continuous fun z ↦ (trigTrunc n m (d_u j) z) ^ 2 :=
      (continuous_trigTrunc n m (d_u j)).pow 2
    have hae : (fun x ↦ ‖TauCeti.W1p.gradient v x‖ ^ 2) =ᵐ[volume.restrict (cubeOpen n)]
        fun x ↦ ψ (torusProj n x.ofLp) := hv_grad.mono fun x hx ↦ by
      dsimp only [ψ]; rw [hx, gradient_trigTrunc_lift, PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]; simp [trigTrunc, d_u]
    rw [integral_congr_ae hae]
    refine (setIntegral_cubeOpen_le (ψ := ψ) (by dsimp [ψ]; fun_prop)
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans ?_; dsimp only [ψ]
    rw [integral_finsetSum Finset.univ (f := fun j z ↦ (trigTrunc n m (d_u j) z) ^ 2)
      fun j _ ↦ (hc_j j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
      show (∑ j : Fin n, ∫ z : UnitAddTorus (Fin n), (trigTrunc n m (d_u j) z) ^ 2) =
        ‖sobolevGrad n 1 (freqTrunc n 1 m u)‖ ^ 2 by
        rw [PiLp.norm_sq_eq_of_L2]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_trigTrunc_sq, sobolevGrad_apply, ← ToroidalZeroMean.norm_subtype,
          partDeriv_freqTrunc, show freqTrunc n 0 m (d_u j) =
            recast (sub_self 1) (freqTrunc n (1 - 1) m (partDeriv n 1 j u)) by
            ext ξ; simp [d_u, freqTrunc_coeff], LinearIsometryEquiv.norm_map]]
    gcongr
    nlinarith [norm_sobolevGrad_le n 1 (freqTrunc n 1 m u),
      norm_nonneg (sobolevGrad n 1 (freqTrunc n 1 m u)),
      norm_nonneg (freqTrunc n 1 m u), Real.pi_pos]
  refine (sq_le_sq₀ (norm_nonneg v) (by positivity)).mp ?_
  rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, mul_pow,
    Real.sq_sqrt (by positivity)]; linarith

private theorem exists_eLpNorm_trigTrunc_le {n : ℕ} {q : ℝ≥0∞} (hn : 2 ≤ n)
    (hq_top : q ≠ ⊤) (hq_crit : n = 2 ∨ q.toReal ≤ 2 * (n : ℝ) / ((n : ℝ) - 2)) :
    ∃ C : ℝ≥0, ∀ (m : ℕ) (u : ToroidalSobolev n 1),
      eLpNorm (trigTrunc n m u) q volume ≤ C * ‖freqTrunc n 1 m u‖ₑ := by
  let r : ℝ≥0∞ := max 2 q
  have hr2 : (2 : ℝ≥0∞) ≤ r := le_max_left 2 q
  have hr_top : r ≠ ⊤ := (max_lt (by norm_num) hq_top.lt_top).ne
  have hr0 : r ≠ 0 := (zero_lt_two.trans_le hr2).ne'
  have hw1p : ∃ C₀ : ℝ≥0, ∀ v : TauCeti.W1p volume (cubeOpen n) 2,
      eLpNorm (TauCeti.W1p.value v) r (volume.restrict (fundCube n)) ≤ C₀ * ‖v‖ₑ := by
    rcases eq_or_lt_of_le hn with rfl | hn3
    · let s : ℝ≥0 := r.toNNReal
      have hs_coe : (s : ℝ≥0∞) = r := ENNReal.coe_toNNReal hr_top
      have h2s : (2 : ℝ≥0) ≤ s := by exact_mod_cast (hs_coe ▸ hr2)
      let _ : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
      have hgap : ((2 : ℝ≥0) : ℝ)⁻¹ - (s : ℝ)⁻¹ <
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ)⁻¹ := by
        rw [finrank_euclideanSpace_fin]; push_cast
        have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast h2s
        exact sub_lt_self _ (inv_pos.mpr (by linarith))
      obtain ⟨C₀, hC₀⟩ := TauCeti.W1p.exists_eLpNorm_value_le_of_subcritical_gain
        (μ := volume) (Ω := cubeOpen 2) h2s hgap (isCompact_closure_fundCube 2)
        (closure_fundCube_subset_cubeOpen 2)
      rw [hs_coe] at hC₀; exact ⟨C₀, hC₀⟩
    · have hq_le : q.toReal ≤ 2 * (n : ℝ) / ((n : ℝ) - 2) := hq_crit.resolve_left (by omega)
      have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      have hsub_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
      let pstar : ℝ≥0∞ := ENNReal.ofReal (2 * (n : ℝ) / ((n : ℝ) - 2))
      have hexp : pstar⁻¹ + (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ≥0∞)⁻¹ =
          (2 : ℝ≥0∞)⁻¹ := by
        rw [finrank_euclideanSpace_fin, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_inv_of_pos (div_pos (by positivity) hsub_pos),
          ← ENNReal.ofReal_inv_of_pos (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos zero_lt_two]
        congr 1; field_simp; ring
      have hr_le : r ≤ pstar := max_le ((ENNReal.ofReal_ofNat 2).symm.trans_le
        (ENNReal.ofReal_le_ofReal ((le_div_iff₀ hsub_pos).mpr (by linarith))))
        (ENNReal.ofReal_toReal hq_top ▸ ENNReal.ofReal_le_ofReal hq_le)
      exact TauCeti.W1p.exists_eLpNorm_value_le_of_isCompact_closure
        (mu := volume) (Omega := cubeOpen n) (p := 2) ENNReal.ofReal_ne_top hexp
        (isCompact_closure_fundCube n) (closure_fundCube_subset_cubeOpen n) hr_le
  obtain ⟨C₀, hC₀⟩ := hw1p
  let K : ℝ≥0 := ⟨Real.sqrt ((3 : ℝ) ^ n * (1 + 4 * Real.pi ^ 2)), by positivity⟩
  refine ⟨C₀ * K, fun m u ↦ ?_⟩
  obtain ⟨v, hv_val, hv_norm⟩ := w1p_norm_trigTrunc_le (m := m) u
  have hv_fund := ae_restrict_of_ae_restrict_of_subset
    (subset_closure.trans (closure_fundCube_subset_cubeOpen n)) hv_val
  have heq_r : eLpNorm (trigTrunc n m u) r volume =
      eLpNorm (TauCeti.W1p.value v) r (volume.restrict (fundCube n)) := by
    have hc_lift : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
        trigTrunc n m u (torusProj n x.ofLp) :=
      (continuous_trigTrunc n m u).comp (continuous_torusProj_ofLp n)
    rw [eLpNorm_congr_ae hv_fund,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr_top
        (continuous_trigTrunc n m u).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr_top hc_lift.aestronglyMeasurable.restrict]
    congr 1; simpa [fundCube] using (lintegral_preimage_euclid_shift
      (fun z ↦ ‖trigTrunc n m u z‖ₑ ^ r.toReal) 0).symm
  have hvn : ‖v‖ₑ ≤ K * ‖freqTrunc n 1 m u‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg K)]; exact ENNReal.ofReal_le_ofReal hv_norm
  refine (eLpNorm_le_eLpNorm_of_exponent_le (le_max_right 2 q)).trans ?_
  rw [heq_r, ENNReal.coe_mul, mul_assoc]; exact (hC₀ v).trans (by gcongr)

private theorem freqTrunc_idem_of_le {n : ℕ} {s : ℝ} {m M : ℕ} (h : m ≤ M)
    (u : ToroidalSobolev n s) : freqTrunc n s M (freqTrunc n s m u) = freqTrunc n s m u := by
  have hm : (m : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg m) (by exact_mod_cast h) 2
  ext ξ; simp only [freqTrunc_coeff]; split_ifs with h1 h2 <;> [rfl; rfl; linarith; rfl]

private theorem trigTrunc_freqTrunc_of_le {n : ℕ} {s : ℝ} {m M : ℕ} (h : m ≤ M)
    (u : ToroidalSobolev n s) : trigTrunc n M (freqTrunc n s m u) = trigTrunc n m u := by
  have hm : (m : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg m) (by exact_mod_cast h) 2
  have hsub : ballFinset n m ⊆ ballFinset n M := fun _ hξ ↦
    mem_ballFinset.mpr ((mem_ballFinset.mp hξ).trans hm)
  ext z; dsimp [trigTrunc]; congr 1
  exact (Finset.sum_subset hsub fun _ _ hnot ↦ by
    simp [freqTrunc_coeff, mem_ballFinset.not.mp hnot]).symm.trans
    (Finset.sum_congr rfl fun _ hξ ↦ by simp [freqTrunc_coeff, mem_ballFinset.mp hξ])

private theorem exists_memLp_and_eLpNorm_toL2_inclusion_le {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hn : 2 ≤ n) (hq_top : q ≠ ⊤) (hq_crit : n = 2 ∨ q.toReal ≤ 2 * (n : ℝ) / ((n : ℝ) - 2)) :
    ∃ C : ℝ≥0, ∀ u : ToroidalSobolev n 1,
      MemLp (toL2 n (inclusion zero_le_one u)) q (volume : Measure (UnitAddTorus (Fin n))) ∧
      eLpNorm (toL2 n (inclusion zero_le_one u)) q volume ≤ C * ‖u‖ₑ := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_trigTrunc_le (q := q) hn hq_top hq_crit
  refine ⟨C, fun u ↦ ?_⟩
  let g_seq (m : ℕ) : Lp ℝ q (volume : Measure (UnitAddTorus (Fin n))) :=
    ContinuousMap.toLp q volume ℝ ⟨trigTrunc n m u, continuous_trigTrunc n m u⟩
  have hdiff (m k : ℕ) :
      ‖g_seq m - g_seq k‖ ≤ (C : ℝ) * ‖freqTrunc n 1 m u - freqTrunc n 1 k u‖ := by
    let w := freqTrunc n 1 m u - freqTrunc n 1 k u
    let M := max m k
    have htr_w : trigTrunc n M w = fun z ↦ trigTrunc n m u z - trigTrunc n k u z := by
      rw [← trigTrunc_freqTrunc_of_le (le_max_left m k) u,
        ← trigTrunc_freqTrunc_of_le (le_max_right m k) u]
      ext z; simp [trigTrunc, w, M, sub_mul, Finset.sum_sub_distrib]
    have hft_w : freqTrunc n 1 M w = w := by
      dsimp [w]; rw [map_sub, freqTrunc_idem_of_le (le_max_left m k),
        freqTrunc_idem_of_le (le_max_right m k)]
    have hcoe : g_seq m - g_seq k =
        ContinuousMap.toLp q volume ℝ ⟨trigTrunc n M w, continuous_trigTrunc n M w⟩ := by
      rw [← map_sub]; congr 1; ext z; exact (congrFun htr_w z).symm
    have heLp : ‖g_seq m - g_seq k‖ₑ ≤ C * ‖w‖ₑ := by
      rw [hcoe, Lp.eNorm_def]
      exact (eLpNorm_congr_ae (ContinuousMap.coeFn_toLp volume _)).trans_le
        (by simpa [hft_w] using hC M w)
    simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono (by finiteness) heLp
  have hcauchy : CauchySeq g_seq := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (tendsto_freqTrunc u).cauchySeq
      (ε / ((C : ℝ) + 1)) (div_pos hε (by positivity))
    refine ⟨N, fun m hm k hk ↦ ?_⟩; rw [dist_eq_norm]
    refine (hdiff m k).trans_lt (lt_of_le_of_lt ?_
      ((mul_lt_mul_of_pos_left (hN m hm k hk) (by positivity)).trans_eq
        (mul_div_cancel₀ ε (by positivity))))
    rw [dist_eq_norm]; nlinarith [norm_nonneg (freqTrunc n 1 m u - freqTrunc n 1 k u)]
  obtain ⟨g, hg_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  let f₀ := toL2 n (inclusion zero_le_one u)
  have h1q : (1 : ℝ≥0∞) ≤ q := Fact.out
  have hg_f₀_ae : (g : UnitAddTorus (Fin n) → ℝ) =ᵐ[volume] f₀ := by
    let tm (m : ℕ) := toL2 n (freqTrunc n 0 m (inclusion zero_le_one u))
    have h_l2 : Tendsto tm atTop (𝓝 f₀) :=
      (toL2 n).continuous.tendsto _ |>.comp (tendsto_freqTrunc (inclusion zero_le_one u))
    have h_ae_m (m : ℕ) : (g_seq m : UnitAddTorus (Fin n) → ℝ) =ᵐ[volume] tm m := by
      refine (ContinuousMap.coeFn_toLp volume _).trans ?_
      have hinc : trigTrunc n m u = trigTrunc n m (inclusion zero_le_one u) := by
        ext z; simp [trigTrunc]
      dsimp only [ContinuousMap.coe_mk]; rw [hinc]
      exact (toL2_freqTrunc_ae n m (inclusion zero_le_one u)).symm
    have h_zero : eLpNorm ((g : UnitAddTorus (Fin n) → ℝ) - (f₀ : UnitAddTorus (Fin n) → ℝ)) 1
        volume = 0 := by
      have ht_sum : Tendsto (fun m ↦ ‖g - g_seq m‖ₑ + ‖tm m - f₀‖ₑ) atTop (𝓝 0) := by
        simpa [Function.comp_def] using
          ((continuous_eNorm.tendsto _).comp ((tendsto_const_nhds (x := g)).sub hg_lim)).add
            ((continuous_eNorm.tendsto _).comp (h_l2.sub (tendsto_const_nhds (x := f₀))))
      refine nonpos_iff_eq_zero.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds ht_sum fun m ↦ ?_)
      have hsub_eq : ((g : UnitAddTorus (Fin n) → ℝ) - (f₀ : UnitAddTorus (Fin n) → ℝ))
          =ᵐ[volume] ((g : UnitAddTorus (Fin n) → ℝ) - (g_seq m : UnitAddTorus (Fin n) → ℝ)) +
            ((tm m : UnitAddTorus (Fin n) → ℝ) - (f₀ : UnitAddTorus (Fin n) → ℝ)) :=
        (h_ae_m m).mono fun _ hz ↦ by simp [Pi.sub_apply, Pi.add_apply, hz]
      rw [eLpNorm_congr_ae hsub_eq]
      refine (eLpNorm_add_le le_rfl).trans ?_
      gcongr
      · exact (eLpNorm_congr_ae (Lp.coeFn_sub g (g_seq m)).symm).trans_le
          ((eLpNorm_le_eLpNorm_of_exponent_le h1q).trans_eq (Lp.eNorm_def _).symm)
      · exact (eLpNorm_congr_ae (Lp.coeFn_sub (tm m) f₀).symm).trans_le
          ((eLpNorm_le_eLpNorm_of_exponent_le one_le_two).trans_eq (Lp.eNorm_def _).symm)
    filter_upwards [(eLpNorm_eq_zero_iff one_ne_zero).mp h_zero] with _ hz using sub_eq_zero.mp hz
  refine ⟨(Lp.memLp g).ae_eq hg_f₀_ae, ?_⟩
  rw [← eLpNorm_congr_ae hg_f₀_ae, ← Lp.eNorm_def]
  have hnorm_m (m : ℕ) : ‖g_seq m‖ ≤ (C : ℝ) * ‖u‖ := by
    have he : ‖g_seq m‖ₑ ≤ C * ‖u‖ₑ := by
      rw [Lp.eNorm_def]
      refine (eLpNorm_congr_ae (ContinuousMap.coeFn_toLp volume _)).trans_le ((hC m u).trans ?_)
      gcongr; rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (norm_freqTrunc_le n 1 m u)
    simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono (by finiteness) he
  have hg_le := le_of_tendsto (continuous_norm.tendsto g |>.comp hg_lim)
    (Eventually.of_forall hnorm_m)
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg C)]
  exact ENNReal.ofReal_le_ofReal hg_le

/-- For `n ≥ 2` and admissible `1 ≤ q < ∞`, `toL2 n (inclusion zero_le_one u)` is in `L^q(𝕋ⁿ)`. -/
theorem memLp_toL2_inclusion {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (hn : 2 ≤ n) (hq_top : q ≠ ⊤)
    (hq_crit : n = 2 ∨ q.toReal ≤ 2 * (n : ℝ) / ((n : ℝ) - 2)) (u : ToroidalSobolev n 1) :
    MemLp (toL2 n (inclusion zero_le_one u)) q (volume : Measure (UnitAddTorus (Fin n))) :=
  (exists_memLp_and_eLpNorm_toL2_inclusion_le hn hq_top hq_crit).choose_spec u |>.1

/-- Periodic first-order Sobolev embedding `H¹_#(𝕋ⁿ) →L[ℝ] L^q(𝕋ⁿ)` (`n ≥ 2`, `1 ≤ q < ∞`). -/
def sobolevH1ToLp {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (hn : 2 ≤ n) (hq_top : q ≠ ⊤)
    (hq_crit : n = 2 ∨ q.toReal ≤ 2 * (n : ℝ) / ((n : ℝ) - 2)) :
    ToroidalSobolev n 1 →L[ℝ] Lp ℝ q (volume : Measure (UnitAddTorus (Fin n))) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_toL2_inclusion hn hq_top hq_crit u).toLp
        (toL2 n (inclusion zero_le_one u))
      map_add' := fun u v ↦ by
        rw [← MemLp.toLp_add]; refine MemLp.toLp_congr _ _ ?_; rw [map_add, map_add]
        exact Lp.coeFn_add (toL2 n (inclusion zero_le_one u)) (toL2 n (inclusion zero_le_one v))
      map_smul' := fun r u ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; refine MemLp.toLp_congr _ _ ?_
        rw [map_smul, map_smul]; exact Lp.coeFn_smul r (toL2 n (inclusion zero_le_one u)) }
    ((exists_memLp_and_eLpNorm_toL2_inclusion_le (q := q) hn hq_top hq_crit).choose : ℝ)
    fun u ↦ by
      have heq : ‖(memLp_toL2_inclusion hn hq_top hq_crit u).toLp
          (toL2 n (inclusion zero_le_one u))‖ₑ =
          eLpNorm (toL2 n (inclusion zero_le_one u)) q volume :=
        (Lp.eNorm_def _).trans
          (eLpNorm_congr_ae (memLp_toL2_inclusion hn hq_top hq_crit u).coeFn_toLp)
      simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono (by finiteness) (heq.trans_le
        ((exists_memLp_and_eLpNorm_toL2_inclusion_le (q := q) hn hq_top hq_crit).choose_spec u).2)

/-- Definition lemma for `sobolevH1ToLp`. -/
theorem sobolevH1ToLp_def {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (hn : 2 ≤ n) (hq_top : q ≠ ⊤)
    (hq_crit : n = 2 ∨ q.toReal ≤ 2 * (n : ℝ) / ((n : ℝ) - 2)) :
    (sobolevH1ToLp hn hq_top hq_crit :
      ToroidalSobolev n 1 → Lp ℝ q (volume : Measure (UnitAddTorus (Fin n)))) =
      fun u ↦ (memLp_toL2_inclusion hn hq_top hq_crit u).toLp
        (toL2 n (inclusion zero_le_one u)) := by rfl

/-- Evaluation formula for `sobolevH1ToLp`. -/
@[grind =] theorem sobolevH1ToLp_apply {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (hn : 2 ≤ n)
    (hq_top : q ≠ ⊤) (hq_crit : n = 2 ∨ q.toReal ≤ 2 * (n : ℝ) / ((n : ℝ) - 2))
    (u : ToroidalSobolev n 1) : sobolevH1ToLp hn hq_top hq_crit u =
      (memLp_toL2_inclusion hn hq_top hq_crit u).toLp (toL2 n (inclusion zero_le_one u)) := by rfl

/-- `sobolevH1ToLp` agrees almost everywhere on `𝕋ⁿ` with `toL2 n (inclusion zero_le_one u)`. -/
theorem coeFn_sobolevH1ToLp {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (hn : 2 ≤ n) (hq_top : q ≠ ⊤)
    (hq_crit : n = 2 ∨ q.toReal ≤ 2 * (n : ℝ) / ((n : ℝ) - 2)) (u : ToroidalSobolev n 1) :
    (sobolevH1ToLp hn hq_top hq_crit u : UnitAddTorus (Fin n) → ℝ) =ᵐ[volume]
      toL2 n (inclusion zero_le_one u) := (memLp_toL2_inclusion hn hq_top hq_crit u).coeFn_toLp

/-- The Haar Fourier coefficients of `sobolevH1ToLp ... u` recover `u.coeff`. -/
@[simp] theorem mFourierCoeff_sobolevH1ToLp {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (hn : 2 ≤ n)
    (hq_top : q ≠ ⊤) (hq_crit : n = 2 ∨ q.toReal ≤ 2 * (n : ℝ) / ((n : ℝ) - 2))
    (u : ToroidalSobolev n 1) (ξ : Fin n → ℤ) :
    mFourierCoeff (fun z ↦ (sobolevH1ToLp hn hq_top hq_crit u z : ℂ)) ξ = u.coeff ξ := by
  rw [mFourierCoeff_eq_integral_volume, ← inclusion_coeff zero_le_one u ξ,
    ← mFourierCoeff_toL2 n (inclusion zero_le_one u) ξ, mFourierCoeff_eq_integral_volume]
  exact integral_congr_ae ((coeFn_sobolevH1ToLp hn hq_top hq_crit u).mono fun _ hz ↦ by simp [hz])

/-- `sobolevH1ToLp` is injective. -/
theorem sobolevH1ToLp_injective {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (hn : 2 ≤ n) (hq_top : q ≠ ⊤)
    (hq_crit : n = 2 ∨ q.toReal ≤ 2 * (n : ℝ) / ((n : ℝ) - 2)) :
    Function.Injective (sobolevH1ToLp hn hq_top hq_crit) := fun u v huv ↦ by
  ext ξ; rw [← mFourierCoeff_sobolevH1ToLp hn hq_top hq_crit u ξ, huv,
    mFourierCoeff_sobolevH1ToLp hn hq_top hq_crit v ξ]

/-- Positive-constant periodic `H¹ ↪ L^q` Sobolev embedding bound. -/
theorem exists_sobolevH1ToLp_const {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (hn : 2 ≤ n) (hq_top : q ≠ ⊤)
    (hq_crit : n = 2 ∨ q.toReal ≤ 2 * (n : ℝ) / ((n : ℝ) - 2)) :
    ∃ C > 0, ∀ u : ToroidalSobolev n 1, ‖sobolevH1ToLp hn hq_top hq_crit u‖ ≤ C * ‖u‖ :=
  ⟨max 1 ‖sobolevH1ToLp hn hq_top hq_crit‖, by positivity, fun u ↦
    ((sobolevH1ToLp hn hq_top hq_crit).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 _) (norm_nonneg u))⟩

/-- Real-exponent continuous linear Sobolev embedding under `IsAdmissibleH1Target n q`. -/
def sobolevH1ToLpOfReal {n : ℕ} {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    (hq : IsAdmissibleH1Target n q) :
    ToroidalSobolev n 1 →L[ℝ] Lp ℝ (ENNReal.ofReal q) (volume : Measure (UnitAddTorus (Fin n))) :=
  sobolevH1ToLp hq.two_le ENNReal.ofReal_ne_top hq.crit_ofReal

/-- Definition lemma for `sobolevH1ToLpOfReal`. -/
theorem sobolevH1ToLpOfReal_def {n : ℕ} {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    (hq : IsAdmissibleH1Target n q) :
    sobolevH1ToLpOfReal hq =
      sobolevH1ToLp hq.two_le ENNReal.ofReal_ne_top hq.crit_ofReal := by rfl

/-- Evaluation formula for `sobolevH1ToLpOfReal`. -/
@[simp, grind =] theorem sobolevH1ToLpOfReal_apply {n : ℕ} {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    (hq : IsAdmissibleH1Target n q) (u : ToroidalSobolev n 1) :
    sobolevH1ToLpOfReal hq u =
      sobolevH1ToLp hq.two_le ENNReal.ofReal_ne_top hq.crit_ofReal u := by rfl

/-- `sobolevH1ToLpOfReal` agrees almost everywhere with `toL2 n (inclusion zero_le_one u)`. -/
theorem coeFn_sobolevH1ToLpOfReal {n : ℕ} {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    (hq : IsAdmissibleH1Target n q) (u : ToroidalSobolev n 1) :
    (sobolevH1ToLpOfReal hq u : UnitAddTorus (Fin n) → ℝ) =ᵐ[volume]
      toL2 n (inclusion zero_le_one u) :=
  coeFn_sobolevH1ToLp hq.two_le ENNReal.ofReal_ne_top hq.crit_ofReal u

/-- Real-exponent periodic `H¹ ↪ L^q` norm estimate without an ambient `Fact` instance. -/
theorem exists_eLpNorm_toL2_le_of_isAdmissibleH1Target {n : ℕ} {q : ℝ}
    (hq : IsAdmissibleH1Target n q) :
    ∃ C > 0, ∀ u : ToroidalSobolev n 1,
      (eLpNorm (toL2 n (inclusion zero_le_one u)) (ENNReal.ofReal q)
        (volume : Measure (UnitAddTorus (Fin n)))).toReal ≤ C * ‖u‖ := by
  let _ : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq.one_le⟩
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_sobolevH1ToLp_const hq.two_le ENNReal.ofReal_ne_top hq.crit_ofReal
  refine ⟨C, hC_pos, fun u ↦ ?_⟩
  rw [← eLpNorm_congr_ae (coeFn_sobolevH1ToLpOfReal hq u), ← Lp.norm_def]; exact hC u

end ScalarEmbedding

/-! ### 2. Vector Euclidean `L^q` Space and Vector `H¹` Sobolev Embedding -/

section VectorEmbedding

/-- Canonical Bochner `L^q` space of `EuclideanSpace ℝ (Fin n)`-valued vector fields on `𝕋ⁿ`. -/
abbrev ToroidalVecLp (n : ℕ) (q : ℝ≥0∞) :=
  Lp (EuclideanSpace ℝ (Fin n)) q (volume : Measure (UnitAddTorus (Fin n)))

private theorem memLp_vecToL2_aux (n : ℕ) (v : ToroidalVec n 0) :
    MemLp (fun z : UnitAddTorus (Fin n) ↦ WithLp.toLp 2 fun j : Fin n ↦ toL2 n (v j) z) 2
      (volume : Measure (UnitAddTorus (Fin n))) :=
  memLp_piLp_iff.mpr fun j ↦ Lp.memLp (toL2 n (v j))

/-- Isometric real linear equivalence between `ToroidalVec n 0` and `ToroidalVecLp n 2`. -/
def vecToL2 (n : ℕ) : ToroidalVec n 0 ≃ₗᵢ[ℝ] ToroidalVecLp n 2 where
  toFun v := (memLp_vecToL2_aux n v).toLp (fun z ↦ WithLp.toLp 2 fun j ↦ toL2 n (v j) z)
  map_add' u v := by
    rw [← MemLp.toLp_add]; refine MemLp.toLp_congr _ _ ?_
    filter_upwards [eventually_all.mpr fun j ↦
      map_add (toL2 n) (u j) (v j) ▸ Lp.coeFn_add (toL2 n (u j)) (toL2 n (v j))] with _ hz
    ext j; exact hz j
  map_smul' r v := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; refine MemLp.toLp_congr _ _ ?_
    filter_upwards [eventually_all.mpr fun j ↦
      map_smul (toL2 n) r (v j) ▸ Lp.coeFn_smul r (toL2 n (v j))] with _ hz
    ext j; exact hz j
  invFun f := WithLp.toLp 2 fun j ↦
    (toL2 n).symm ((EuclideanSpace.proj (𝕜 := ℝ) j).compLpL 2 volume f)
  left_inv v := by
    ext j ξ
    let gv := (memLp_vecToL2_aux n v).toLp (fun z ↦ WithLp.toLp 2 fun i ↦ toL2 n (v i) z)
    have hproj : (EuclideanSpace.proj (𝕜 := ℝ) j).compLpL 2 volume gv = toL2 n (v j) := by
      rw [Lp.ext_iff]
      filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) j).coeFn_compLpL gv,
        (memLp_vecToL2_aux n v).coeFn_toLp] with _ h1 h2; rw [h1, h2]; rfl
    simp [gv, hproj]
  right_inv f := by
    let w : ToroidalVec n 0 := WithLp.toLp 2 fun j ↦
      (toL2 n).symm ((EuclideanSpace.proj (𝕜 := ℝ) j).compLpL 2 volume f)
    change (memLp_vecToL2_aux n w).toLp _ = f; rw [Lp.ext_iff]
    have hall : ∀ᵐ z ∂volume, ∀ j : Fin n,
        ((EuclideanSpace.proj (𝕜 := ℝ) j).compLpL 2 volume f) z = (f z).ofLp j :=
      eventually_all.mpr fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).coeFn_compLpL f
    filter_upwards [(memLp_vecToL2_aux n w).coeFn_toLp, hall] with _ h1 h2
    rw [h1]; ext j; simpa [w] using h2 j
  norm_map' v := by
    change ‖(memLp_vecToL2_aux n v).toLp (fun z ↦ WithLp.toLp 2 fun j ↦ toL2 n (v j) z)‖ = ‖v‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [(memLp_vecToL2_aux n v).norm_toLp_sq, PiLp.norm_sq_eq_of_L2]
    have hfun : (fun z : UnitAddTorus (Fin n) ↦
        ‖WithLp.toLp 2 (fun j : Fin n ↦ toL2 n (v j) z)‖ ^ 2) =
        fun z ↦ ∑ j : Fin n, ‖toL2 n (v j) z‖ ^ 2 := by ext z; rw [PiLp.norm_sq_eq_of_L2]
    rw [hfun, integral_finsetSum _ fun j _ ↦
      (memLp_two_iff_integrable_sq_norm (Lp.memLp (toL2 n (v j))).aestronglyMeasurable).mp
        (Lp.memLp (toL2 n (v j)))]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Lp.integral_norm_sq_eq_norm_sq, norm_toL2]

/-- `vecToL2` agrees almost everywhere with componentwise `toL2`. -/
theorem coeFn_vecToL2 (n : ℕ) (v : ToroidalVec n 0) :
    (vecToL2 n v : UnitAddTorus (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume]
      fun z ↦ WithLp.toLp 2 fun j ↦ toL2 n (v j) z := (memLp_vecToL2_aux n v).coeFn_toLp

/-- `vecToL2` preserves the Hilbert norm. -/
theorem norm_vecToL2 (n : ℕ) (v : ToroidalVec n 0) : ‖vecToL2 n v‖ = ‖v‖ :=
  (vecToL2 n).norm_map v

/-- Vector periodic Sobolev embedding `(H¹_#(𝕋ⁿ))ⁿ →L[ℝ] L^q(𝕋ⁿ; ℝⁿ)` (`n ≥ 2`, `1 ≤ q < ∞`). -/
def vecSobolevH1ToLp {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (hn : 2 ≤ n) (hq_top : q ≠ ⊤)
    (hq_crit : n = 2 ∨ q.toReal ≤ 2 * (n : ℝ) / ((n : ℝ) - 2)) :
    ToroidalVec n 1 →L[ℝ] ToroidalVecLp n q :=
  ∑ j : Fin n,
    ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single j (1 : ℝ))).compLpL
      q volume).comp ((sobolevH1ToLp hn hq_top hq_crit).comp
      (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin n ↦ ToroidalSobolev n 1) j))

/-- Definition lemma for `vecSobolevH1ToLp`. -/
theorem vecSobolevH1ToLp_def {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (hn : 2 ≤ n) (hq_top : q ≠ ⊤)
    (hq_crit : n = 2 ∨ q.toReal ≤ 2 * (n : ℝ) / ((n : ℝ) - 2)) :
    vecSobolevH1ToLp hn hq_top hq_crit = ∑ j : Fin n,
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single j (1 : ℝ))).compLpL
        q volume).comp ((sobolevH1ToLp hn hq_top hq_crit).comp
        (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin n ↦ ToroidalSobolev n 1) j)) := by rfl

/-- Evaluation formula for `vecSobolevH1ToLp`. -/
@[grind =] theorem vecSobolevH1ToLp_apply {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (hn : 2 ≤ n)
    (hq_top : q ≠ ⊤) (hq_crit : n = 2 ∨ q.toReal ≤ 2 * (n : ℝ) / ((n : ℝ) - 2))
    (v : ToroidalVec n 1) : vecSobolevH1ToLp hn hq_top hq_crit v = ∑ j : Fin n,
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single j (1 : ℝ))).compLpL
        q volume (sobolevH1ToLp hn hq_top hq_crit (v j)) := by
  simp [vecSobolevH1ToLp_def]

/-- `vecSobolevH1ToLp` agrees almost everywhere with componentwise `toL2 ∘ inclusion`. -/
theorem coeFn_vecSobolevH1ToLp {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (hn : 2 ≤ n) (hq_top : q ≠ ⊤)
    (hq_crit : n = 2 ∨ q.toReal ≤ 2 * (n : ℝ) / ((n : ℝ) - 2)) (v : ToroidalVec n 1) :
    (vecSobolevH1ToLp hn hq_top hq_crit v : UnitAddTorus (Fin n) → EuclideanSpace ℝ (Fin n))
      =ᵐ[volume] fun z ↦ WithLp.toLp 2 fun j ↦ toL2 n (inclusion zero_le_one (v j)) z := by
  let S (j : Fin n) := (singleCLM n j).compLpL q volume (sobolevH1ToLp hn hq_top hq_crit (v j))
  have hterm : ∀ᵐ z ∂volume, ∀ j : Fin n,
      S j z = toL2 n (inclusion zero_le_one (v j)) z • EuclideanSpace.single j (1 : ℝ) :=
    eventually_all.mpr fun j ↦ by
      filter_upwards [(singleCLM n j).coeFn_compLpL (sobolevH1ToLp hn hq_top hq_crit (v j)),
        coeFn_sobolevH1ToLp hn hq_top hq_crit (v j)] with _ h1 h2; rw [h1, h2]; simp [singleCLM]
  rw [vecSobolevH1ToLp_apply hn hq_top hq_crit v]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ S, hterm] with z hz1 hz2
  rw [hz1, Finset.sum_apply]; ext i; simp [hz2, Pi.single_apply]

/-- Componentwise Haar Fourier coefficients of `vecSobolevH1ToLp ... v` recover `(v j).coeff`. -/
@[simp] theorem mFourierCoeff_vecSobolevH1ToLp {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (hn : 2 ≤ n)
    (hq_top : q ≠ ⊤) (hq_crit : n = 2 ∨ q.toReal ≤ 2 * (n : ℝ) / ((n : ℝ) - 2))
    (v : ToroidalVec n 1) (j : Fin n) (ξ : Fin n → ℤ) :
    mFourierCoeff (fun z ↦ (((vecSobolevH1ToLp hn hq_top hq_crit v z).ofLp j : ℝ) : ℂ)) ξ =
      (v j).coeff ξ := by
  rw [mFourierCoeff_eq_integral_volume, ← inclusion_coeff zero_le_one (v j) ξ,
    ← mFourierCoeff_toL2 n (inclusion zero_le_one (v j)) ξ, mFourierCoeff_eq_integral_volume]
  exact integral_congr_ae ((coeFn_vecSobolevH1ToLp hn hq_top hq_crit v).mono fun _ hz ↦ by
    simp [hz])

/-- `vecSobolevH1ToLp` is injective. -/
theorem vecSobolevH1ToLp_injective {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (hn : 2 ≤ n) (hq_top : q ≠ ⊤)
    (hq_crit : n = 2 ∨ q.toReal ≤ 2 * (n : ℝ) / ((n : ℝ) - 2)) :
    Function.Injective (vecSobolevH1ToLp hn hq_top hq_crit) := fun u v huv ↦ by
  ext j ξ; rw [← mFourierCoeff_vecSobolevH1ToLp hn hq_top hq_crit u j ξ, huv,
    mFourierCoeff_vecSobolevH1ToLp hn hq_top hq_crit v j ξ]

/-- Positive-constant vector periodic `H¹ ↪ L^q` Sobolev embedding bound. -/
theorem exists_vecSobolevH1ToLp_const {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (hn : 2 ≤ n)
    (hq_top : q ≠ ⊤) (hq_crit : n = 2 ∨ q.toReal ≤ 2 * (n : ℝ) / ((n : ℝ) - 2)) :
    ∃ C > 0, ∀ v : ToroidalVec n 1, ‖vecSobolevH1ToLp hn hq_top hq_crit v‖ ≤ C * ‖v‖ :=
  ⟨max 1 ‖vecSobolevH1ToLp hn hq_top hq_crit‖, by positivity, fun v ↦
    ((vecSobolevH1ToLp hn hq_top hq_crit).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 _) (norm_nonneg v))⟩

end VectorEmbedding

/-! ### 3. Multivariate Fejér Kernel and Iterated Fejér Smoothing -/

section FejerSmoothing

/-- Multivariate Cesàro–Fejér Fourier multiplier weight of order `N : ℕ` on `ℤⁿ`. -/
def fejerWeight {n : ℕ} (N : ℕ) (ξ : Fin n → ℤ) : ℝ :=
  ∏ j : Fin n, max (0 : ℝ) (1 - |(ξ j : ℝ)| / ((N : ℝ) + 1))

/-- Definition lemma for `fejerWeight`. -/
theorem fejerWeight_def {n : ℕ} (N : ℕ) (ξ : Fin n → ℤ) :
    fejerWeight N ξ = ∏ j : Fin n, max (0 : ℝ) (1 - |(ξ j : ℝ)| / ((N : ℝ) + 1)) := by rfl

/-- `fejerWeight N ξ` is nonnegative for all `N` and `ξ`. -/
theorem fejerWeight_nonneg {n : ℕ} (N : ℕ) (ξ : Fin n → ℤ) : 0 ≤ fejerWeight N ξ :=
  Finset.prod_nonneg fun _ _ ↦ le_max_left 0 _

/-- `fejerWeight N ξ ≤ 1` for all `N` and `ξ`. -/
theorem fejerWeight_le_one {n : ℕ} (N : ℕ) (ξ : Fin n → ℤ) : fejerWeight N ξ ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ ↦ le_max_left 0 _) fun _ _ ↦
    max_le zero_le_one (sub_le_self 1 (div_nonneg (abs_nonneg _) (by positivity)))

/-- At the zero wavevector `ξ = 0`, `fejerWeight N 0 = 1`. -/
@[simp, grind =] theorem fejerWeight_zero {n : ℕ} (N : ℕ) :
    fejerWeight N (0 : Fin n → ℤ) = 1 := by simp [fejerWeight_def]

/-- `fejerWeight` is even: `fejerWeight N (-ξ) = fejerWeight N ξ`. -/
@[simp, grind =] theorem fejerWeight_neg {n : ℕ} (N : ℕ) (ξ : Fin n → ℤ) :
    fejerWeight N (-ξ) = fejerWeight N ξ := by simp [fejerWeight_def]

/-- Finite integer wavevector cube `[-N, N]^n` supporting `fejerWeight N`. -/
def fejerBox (n N : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)

/-- Definition lemma for `fejerBox`. -/
theorem fejerBox_def (n N : ℕ) :
    fejerBox n N = Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(N : ℤ)) (N : ℤ) := by rfl

/-- Membership characterization of `fejerBox`. -/
@[simp, grind =] theorem mem_fejerBox {n N : ℕ} {ξ : Fin n → ℤ} :
    ξ ∈ fejerBox n N ↔ ∀ j : Fin n, |ξ j| ≤ (N : ℤ) := by simp [fejerBox_def, abs_le]

private theorem fejerWeight_eq_zero_of_notMem_fejerBox {n N : ℕ} {ξ : Fin n → ℤ}
    (h : ξ ∉ fejerBox n N) : fejerWeight N ξ = 0 := by
  rw [mem_fejerBox] at h; push Not at h; obtain ⟨j, hj⟩ := h
  rw [fejerWeight_def]; refine Finset.prod_eq_zero (Finset.mem_univ j) (max_eq_left ?_)
  rw [sub_nonpos, one_le_div (by positivity)]; exact_mod_cast Int.add_one_le_iff.mpr hj

/-- Mode-by-mode convergence `fejerWeight N ξ → 1` as `N → ∞`. -/
theorem tendsto_fejerWeight {n : ℕ} (ξ : Fin n → ℤ) :
    Tendsto (fun N : ℕ ↦ fejerWeight N ξ) atTop (𝓝 1) := by
  suffices h : ∀ s : Finset (Fin n),
      Tendsto (fun N : ℕ ↦ ∏ j ∈ s, max (0 : ℝ) (1 - |(ξ j : ℝ)| / ((N : ℝ) + 1))) atTop (𝓝 1)
      from h Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simp_rw [Finset.prod_insert hj]
    have hdiv : Tendsto (fun N : ℕ ↦ |(ξ j : ℝ)| / ((N : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    simpa using ((tendsto_const_nhds (x := (0 : ℝ))).max
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv)).mul ih

private theorem mFourier_sub_apply {n : ℕ} (ξ : Fin n → ℤ) (z w : UnitAddTorus (Fin n)) :
    mFourier ξ (z - w) = mFourier ξ z * mFourier (-ξ) w := by
  simp only [mFourier, ContinuousMap.coe_mk, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Pi.sub_apply, Pi.neg_apply, fourier_apply, fourier_apply, fourier_apply, smul_sub,
    sub_eq_add_neg, ← neg_smul, AddCircle.toCircle_add, Circle.coe_mul]

/-- Multivariate periodic Fejér kernel of order `N : ℕ` on `UnitAddTorus (Fin n)`. -/
def fejerKernel (n N : ℕ) (z : UnitAddTorus (Fin n)) : ℝ :=
  ∑ ξ ∈ fejerBox n N, fejerWeight N ξ * (UnitAddTorus.mFourier ξ z).re

/-- Definition lemma for `fejerKernel`. -/
theorem fejerKernel_def (n N : ℕ) : fejerKernel n N =
    fun z ↦ ∑ ξ ∈ fejerBox n N, fejerWeight N ξ * (UnitAddTorus.mFourier ξ z).re := by rfl

/-- Evaluation formula for `fejerKernel`. -/
@[grind =] theorem fejerKernel_apply (n N : ℕ) (z : UnitAddTorus (Fin n)) : fejerKernel n N z =
    ∑ ξ ∈ fejerBox n N, fejerWeight N ξ * (UnitAddTorus.mFourier ξ z).re := by rfl

private theorem ofReal_fejerKernel_eq_sum (n N : ℕ) (z : UnitAddTorus (Fin n)) :
    ((fejerKernel n N z : ℝ) : ℂ) =
      ∑ ξ ∈ fejerBox n N, (fejerWeight N ξ : ℂ) * UnitAddTorus.mFourier ξ z := by
  let S : ℂ := ∑ ξ ∈ fejerBox n N, (fejerWeight N ξ : ℂ) * UnitAddTorus.mFourier ξ z
  have hconj : starRingEnd ℂ S = S := (map_sum (starRingEnd ℂ) _ _).trans <|
    Finset.sum_equiv (Equiv.neg (Fin n → ℤ)) (fun ξ ↦ by simp [mem_fejerBox]) fun ξ _ ↦ by
      simp [fejerWeight_neg, mFourier_neg]
  exact (Complex.ext (by dsimp [S]; simp [fejerKernel_apply, Complex.mul_re])
    (Complex.conj_eq_iff_im.1 hconj)).symm

private theorem fejer_sum_1d_aux (N : ℕ) (t : UnitAddCircle) :
    (∑ m ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1), fourier ((m : ℤ) - (l : ℤ)) t) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((N + 1 - k.natAbs : ℕ) : ℂ) * fourier k t := by
  induction N with
  | zero => simp
  | succ N ih =>
    let R := Finset.range (N + 1)
    change (∑ m ∈ Finset.range (N + 1 + 1), ∑ l ∈ Finset.range (N + 1 + 1),
      fourier ((m : ℤ) - (l : ℤ)) t) = _
    rw [Finset.sum_range_succ (n := N + 1), show (∑ m ∈ R, ∑ l ∈ Finset.range (N + 1 + 1),
        fourier ((m : ℤ) - (l : ℤ)) t) = (∑ m ∈ R, ∑ l ∈ R, fourier ((m : ℤ) - (l : ℤ)) t) +
        ∑ m ∈ R, fourier ((m : ℤ) - ((N + 1 : ℕ) : ℤ)) t by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_range_succ _ _,
      Finset.sum_range_succ _ (N + 1), ih]
    have h1 : (∑ x ∈ R, fourier ((x : ℤ) - ((N + 1 : ℕ) : ℤ)) t) =
        ∑ k ∈ Finset.Icc (-(N + 1 : ℤ)) (-1), fourier k t :=
      Finset.sum_nbij' (fun m ↦ (m : ℤ) - (N + 1 : ℤ)) (fun k ↦ (k + (N + 1 : ℤ)).toNat)
        (fun _ hm ↦ by simp only [R, Finset.mem_range, Finset.mem_Icc] at hm ⊢; omega)
        (fun _ hk ↦ by simp only [R, Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega)
        (fun _ hm ↦ by simp only [R, Finset.mem_range] at hm; omega)
        (fun _ hk ↦ by simp only [Finset.mem_Icc] at hk; omega) (fun _ _ ↦ by push_cast; rfl)
    have h2 : (∑ x ∈ R, fourier (((N + 1 : ℕ) : ℤ) - (x : ℤ)) t) +
        fourier (((N + 1 : ℕ) : ℤ) - ((N + 1 : ℕ) : ℤ)) t =
        ∑ k ∈ Finset.Icc (0 : ℤ) (N + 1 : ℤ), fourier k t := by
      rw [← Finset.sum_range_succ]
      exact Finset.sum_nbij' (fun l ↦ (N + 1 : ℤ) - (l : ℤ)) (fun k ↦ ((N + 1 : ℤ) - k).toNat)
        (fun _ hl ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hl ⊢; omega)
        (fun _ hk ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega)
        (fun _ hl ↦ by simp only [Finset.mem_range] at hl; omega)
        (fun _ hk ↦ by simp only [Finset.mem_Icc] at hk; omega) (fun _ _ ↦ by push_cast; rfl)
    have hdisj : Disjoint (Finset.Icc (-(N + 1 : ℤ)) (-1)) (Finset.Icc (0 : ℤ) (N + 1 : ℤ)) :=
      Finset.disjoint_left.mpr fun _ hk1 hk2 ↦ by rw [Finset.mem_Icc] at hk1 hk2; omega
    rw [add_assoc, h1, h2, ← Finset.sum_union hdisj,
      show Finset.Icc (-(N + 1 : ℤ)) (-1) ∪ Finset.Icc (0 : ℤ) (N + 1 : ℤ) =
        Finset.Icc (-(N + 1 : ℤ)) (N + 1 : ℤ) by
        ext; simp only [Finset.mem_union, Finset.mem_Icc]; omega,
      Finset.sum_subset (s₁ := Finset.Icc (-(N : ℤ)) (N : ℤ))
        (s₂ := Finset.Icc (-(N + 1 : ℤ)) (N + 1 : ℤ))
        (fun _ hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega) (fun k hk1 hk2 ↦ by
          rw [Finset.mem_Icc] at hk1 hk2
          simp [Nat.sub_eq_zero_of_le (by omega : N + 1 ≤ k.natAbs)]),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_Icc] at hk
    have hnat : (N + 1 - k.natAbs) + 1 = N + 1 + 1 - k.natAbs := by omega
    push_cast [← hnat]; ring

/-- Explicit factored squared-Dirichlet-sum representation of `fejerKernel`. -/
theorem fejerKernel_eq_prod_norm_sq (n N : ℕ) (z : UnitAddTorus (Fin n)) :
    fejerKernel n N z = ∏ j : Fin n,
      (((N : ℝ) + 1)⁻¹ * ‖∑ m ∈ Finset.range (N + 1), fourier (m : ℤ) (z j)‖ ^ 2) := by
  have h1d (t : UnitAddCircle) :
      (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ((max (0 : ℝ) (1 - |(k : ℝ)| / ((N : ℝ) + 1)) : ℝ) : ℂ) * fourier k t) =
      ((((N : ℝ) + 1)⁻¹ * ‖∑ m ∈ Finset.range (N + 1), fourier (m : ℤ) t‖ ^ 2 : ℝ) : ℂ) := by
    let D : ℂ := ∑ m ∈ Finset.range (N + 1), fourier (m : ℤ) t
    have hnorm : ((‖D‖ ^ 2 : ℝ) : ℂ) = ∑ m ∈ Finset.range (N + 1),
        ∑ l ∈ Finset.range (N + 1), fourier ((m : ℤ) - (l : ℤ)) t := by
      rw [Complex.ofReal_pow, ← Complex.mul_conj']; dsimp only [D]; rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [← fourier_neg, ← fourier_add, sub_eq_add_neg]
    rw [Complex.ofReal_mul, hnorm, fejer_sum_1d_aux, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_Icc] at hk
    have hna : (k.natAbs : ℝ) ≤ N := by exact_mod_cast (by omega : k.natAbs ≤ N)
    have hk_abs : |(k : ℝ)| = (k.natAbs : ℝ) := by
      rw [← Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs]
    have hpos : (0 : ℝ) ≤ 1 - |(k : ℝ)| / ((N : ℝ) + 1) := by
      rw [hk_abs, sub_nonneg, div_le_one (by positivity)]; linarith
    rw [max_eq_right hpos, hk_abs, show (1 : ℝ) - (k.natAbs : ℝ) / ((N : ℝ) + 1) =
        ((N : ℝ) + 1)⁻¹ * ((N + 1 - k.natAbs : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; field_simp,
      Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]
  apply Complex.ofReal_injective; rw [ofReal_fejerKernel_eq_sum, Complex.ofReal_prod]
  simp_rw [← h1d]; rw [Finset.prod_univ_sum, ← fejerBox_def]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [fejerWeight_def, Complex.ofReal_prod, mFourier]; simp [Finset.prod_mul_distrib]

/-- Pointwise nonnegativity of the multivariate Fejér kernel: `0 ≤ fejerKernel n N z`. -/
theorem fejerKernel_nonneg (n N : ℕ) (z : UnitAddTorus (Fin n)) : 0 ≤ fejerKernel n N z := by
  rw [fejerKernel_eq_prod_norm_sq]; exact Finset.prod_nonneg fun _ _ ↦ by positivity

/-- `fejerKernel n N` belongs to `TauCeti.UnitAddTorus.smoothFunctions (Fin n)`. -/
theorem fejerKernel_mem_smoothFunctions (n N : ℕ) :
    (fun z ↦ (fejerKernel n N z : ℂ)) ∈ smoothFunctions (Fin n) := by
  simpa only [ofReal_fejerKernel_eq_sum] using
    trigSum_mem_smooth (fejerBox n N) (fun ξ ↦ (fejerWeight N ξ : ℂ))

/-- `fejerKernel n N` is continuous on `UnitAddTorus (Fin n)`. -/
theorem continuous_fejerKernel (n N : ℕ) : Continuous (fejerKernel n N) := by
  simpa only [Function.comp_def, Complex.ofReal_re] using Complex.continuous_re.comp
    (continuous_of_mem_smoothFunctions (fejerKernel_mem_smoothFunctions n N))

/-- The `ξ`-th Fourier coefficient of `fejerKernel n N` equals `fejerWeight N ξ`. -/
@[simp] theorem mFourierCoeff_fejerKernel (n N : ℕ) (ξ : Fin n → ℤ) :
    mFourierCoeff (fun z ↦ (fejerKernel n N z : ℂ)) ξ = (fejerWeight N ξ : ℂ) := by
  simp only [ofReal_fejerKernel_eq_sum, mFourierCoeff_trigSum]
  split_ifs with h
  · rfl
  · exact (congrArg Complex.ofReal (fejerWeight_eq_zero_of_notMem_fejerBox h)).symm

/-- `fejerKernel n N` has unit Haar integral: `∫ z, fejerKernel n N z = 1`. -/
@[simp, grind =] theorem integral_fejerKernel (n N : ℕ) :
    ∫ z : UnitAddTorus (Fin n), fejerKernel n N z = 1 := by
  have hc := mFourierCoeff_fejerKernel n N 0
  rw [mFourierCoeff_eq_integral_volume, fejerWeight_zero, Complex.ofReal_one, neg_zero,
    mFourier_zero] at hc
  have hint : Integrable (fejerKernel n N) volume :=
    (continuous_fejerKernel n N).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace (fejerKernel n N))
  refine Complex.ofReal_injective ((Complex.ofRealCLM.integral_comp_comm hint).symm.trans ?_)
  exact (integral_congr_ae (Eventually.of_forall fun _ ↦ by simp)).trans hc

private theorem eLpNorm_fejerKernel_one (n N : ℕ) :
    eLpNorm (fejerKernel n N) 1 (volume : Measure (UnitAddTorus (Fin n))) = 1 := by
  have hint : Integrable (fejerKernel n N) volume :=
    (continuous_fejerKernel n N).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace (fejerKernel n N))
  rw [eLpNorm_one_eq_lintegral_eNorm (continuous_fejerKernel n N).aestronglyMeasurable,
    show (∫⁻ z : UnitAddTorus (Fin n), ‖fejerKernel n N z‖ₑ) =
      ENNReal.ofReal (∫ z : UnitAddTorus (Fin n), fejerKernel n N z) by
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall (fejerKernel_nonneg n N))]
      exact lintegral_congr fun z ↦ Real.eNorm_eq_ofReal (fejerKernel_nonneg n N z),
    integral_fejerKernel, ENNReal.ofReal_one]

private theorem fejer_bessel_le {n : ℕ} (s : ℝ) (N : ℕ) (u : ToroidalSobolev n s)
    (ξ : Fin n → ℤ) : besselWeight s ξ * ‖(fejerWeight N ξ : ℂ) * u.coeff ξ‖ ≤
      1 * (besselWeight s ξ * ‖u.coeff ξ‖) := by
  rw [one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (fejerWeight_nonneg N ξ),
    ← mul_assoc, mul_comm (besselWeight s ξ), mul_assoc]
  exact mul_le_of_le_one_left (mul_nonneg (besselWeight_nonneg s ξ) (norm_nonneg _))
    (fejerWeight_le_one N ξ)

/-- Spectral Fejér multiplier on `ToroidalSobolev n s` multiplying mode `ξ` by `fejerWeight`. -/
def sobolevFejerSmooth (n : ℕ) (s : ℝ) (N : ℕ) :
    ToroidalSobolev n s →L[ℝ] ToroidalSobolev n s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        { coeff := fun ξ ↦ (fejerWeight N ξ : ℂ) * u.coeff ξ
          hermitian := fun ξ ↦ by simp [fejerWeight_neg, u.hermitian ξ]
          memℓp := memℓp_of_forall_le zero_le_one (fejer_bessel_le s N u) }
      map_add' := fun _ _ ↦ by ext ξ; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext ξ; simp [smul_coeff]; ring }
    1 fun u ↦ by simpa only [one_mul] using norm_le_of_forall_le zero_le_one (fejer_bessel_le s N u)

/-- Definition lemma for `sobolevFejerSmooth`. -/
theorem sobolevFejerSmooth_def (n : ℕ) (s : ℝ) (N : ℕ) (u : ToroidalSobolev n s) (ξ : Fin n → ℤ) :
    (sobolevFejerSmooth n s N u).coeff ξ = (fejerWeight N ξ : ℂ) * u.coeff ξ := by rfl

/-- Fourier coefficient formula for `sobolevFejerSmooth`. -/
@[simp, grind =] theorem sobolevFejerSmooth_coeff (n : ℕ) (s : ℝ) (N : ℕ)
    (u : ToroidalSobolev n s) (ξ : Fin n → ℤ) :
    (sobolevFejerSmooth n s N u).coeff ξ = (fejerWeight N ξ : ℂ) * u.coeff ξ := by rfl

/-- `sobolevFejerSmooth` is a contraction: `‖sobolevFejerSmooth n s N u‖ ≤ ‖u‖`. -/
theorem norm_sobolevFejerSmooth_le (n : ℕ) (s : ℝ) (N : ℕ) (u : ToroidalSobolev n s) :
    ‖sobolevFejerSmooth n s N u‖ ≤ ‖u‖ := by
  simpa only [one_mul] using
    (sobolevFejerSmooth n s N).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ zero_le_one _) u

/-- `sobolevFejerSmooth n s N u → u` in `ToroidalSobolev n s` as `N → ∞`. -/
theorem tendsto_sobolevFejerSmooth {n : ℕ} {s : ℝ} (u : ToroidalSobolev n s) :
    Tendsto (fun N : ℕ ↦ sobolevFejerSmooth n s N u) atTop (𝓝 u) := by
  refine tendsto_of_tendsto_coeff (bound := fun ξ ↦ (besselWeight s ξ * ‖u.coeff ξ‖) ^ 2)
    (hasSum_sq_besselWeight_mul_norm_coeff u).summable
    (fun ξ ↦ by
      simpa using (Complex.continuous_ofReal.tendsto 1 |>.comp (tendsto_fejerWeight ξ)).mul
        tendsto_const_nhds)
    (Eventually.of_forall fun N ξ ↦ ?_)
  have hdiff : (sobolevFejerSmooth n s N u).coeff ξ - u.coeff ξ =
      ((fejerWeight N ξ - 1 : ℝ) : ℂ) * u.coeff ξ := by
    rw [sobolevFejerSmooth_coeff, Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
  have habs : |fejerWeight N ξ - 1| ≤ 1 :=
    abs_le.mpr ⟨by linarith [fejerWeight_nonneg N ξ], by linarith [fejerWeight_le_one N ξ]⟩
  rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (mul_nonneg (besselWeight_nonneg s ξ) (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) habs)
      (besselWeight_nonneg s ξ)) 2

/-- Componentwise spectral Fejér multiplier on `ToroidalVec n s`. -/
def vecSobolevFejerSmooth (n : ℕ) (s : ℝ) (N : ℕ) : ToroidalVec n s →L[ℝ] ToroidalVec n s :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 fun j ↦ sobolevFejerSmooth n s N (v j)
      map_add' := fun _ _ ↦ by ext j; simp
      map_smul' := fun _ _ ↦ by ext j; simp }
    1 fun v ↦ by
      rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_le_sum fun j _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (norm_sobolevFejerSmooth_le n s N (v j)) 2

/-- Definition lemma for `vecSobolevFejerSmooth`. -/
theorem vecSobolevFejerSmooth_def (n : ℕ) (s : ℝ) (N : ℕ) (v : ToroidalVec n s) :
    vecSobolevFejerSmooth n s N v = WithLp.toLp 2 fun j ↦ sobolevFejerSmooth n s N (v j) := by rfl

/-- Componentwise evaluation of `vecSobolevFejerSmooth`. -/
@[simp, grind =] theorem vecSobolevFejerSmooth_apply (n : ℕ) (s : ℝ) (N : ℕ)
    (v : ToroidalVec n s) (j : Fin n) :
    vecSobolevFejerSmooth n s N v j = sobolevFejerSmooth n s N (v j) := by rfl

/-- `vecSobolevFejerSmooth n s N v → v` in `ToroidalVec n s` as `N → ∞`. -/
theorem tendsto_vecSobolevFejerSmooth {n : ℕ} {s : ℝ} (v : ToroidalVec n s) :
    Tendsto (fun N : ℕ ↦ vecSobolevFejerSmooth n s N v) atTop (𝓝 v) :=
  (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin n ↦ ToroidalSobolev n s)).tendsto v.ofLp
    |>.comp (tendsto_pi_nhds.mpr fun j ↦ tendsto_sobolevFejerSmooth (v j))

/-- Solenoidal zero-mean spectral Fejér multiplier on `ToroidalSolenoidal n s`. -/
def solenoidalFejerSmooth (n : ℕ) (s : ℝ) (N : ℕ) :
    ToroidalSolenoidal n s →L[ℝ] ToroidalSolenoidal n s :=
  LinearMap.mkContinuous
    { toFun := fun w ↦
        ⟨WithLp.toLp 2 fun j ↦ ⟨sobolevFejerSmooth n s N (w.1 j : ToroidalSobolev n s), by
            rw [mem_toroidalZeroMeanSubmodule, sobolevFejerSmooth_coeff,
              coeff_zero_eq_zero (w.1 j), mul_zero]⟩, by
          rw [mem_toroidalSolenoidalSubmodule_iff]; intro ξ
          have hsum : (∑ j : Fin n, (ξ j : ℂ) *
              (fejerWeight N ξ * (w.1 j : ToroidalSobolev n s).coeff ξ)) =
              (fejerWeight N ξ : ℂ) *
                ∑ j : Fin n, (ξ j : ℂ) * (w.1 j : ToroidalSobolev n s).coeff ξ := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          simpa [WithLp.ofLp_toLp, hsum] using
            congrArg ((fejerWeight N ξ : ℂ) * ·) ((mem_toroidalSolenoidalSubmodule_iff.mp w.2) ξ)⟩
      map_add' := fun _ _ ↦ by apply Subtype.ext; ext j; simp
      map_smul' := fun _ _ ↦ by apply Subtype.ext; ext j; simp [smul_coeff] }
    1 fun w ↦ by
      rw [one_mul]; change ‖(WithLp.toLp 2 _ : ToroidalVecZeroMean n s)‖ ≤ ‖w.1‖
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]; refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← ToroidalZeroMean.norm_subtype, ← ToroidalZeroMean.norm_subtype]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_sobolevFejerSmooth_le n s N (w.1 j)) 2

/-- Definition lemma for `solenoidalFejerSmooth`. -/
theorem solenoidalFejerSmooth_def (n : ℕ) (s : ℝ) (N : ℕ) (w : ToroidalSolenoidal n s) :
    ToroidalSolenoidal.toVecCLM n s (solenoidalFejerSmooth n s N w) =
      vecSobolevFejerSmooth n s N (ToroidalSolenoidal.toVecCLM n s w) := by
  ext j ξ; simp [solenoidalFejerSmooth]

/-- Intertwining of `solenoidalFejerSmooth` with `ToroidalSolenoidal.toVecCLM`. -/
@[simp, grind =] theorem solenoidalFejerSmooth_toVecCLM (n : ℕ) (s : ℝ) (N : ℕ)
    (w : ToroidalSolenoidal n s) :
    ToroidalSolenoidal.toVecCLM n s (solenoidalFejerSmooth n s N w) =
      vecSobolevFejerSmooth n s N (ToroidalSolenoidal.toVecCLM n s w) :=
  solenoidalFejerSmooth_def n s N w

/-- `solenoidalFejerSmooth n s N w → w` in `ToroidalSolenoidal n s` as `N → ∞`. -/
theorem tendsto_solenoidalFejerSmooth {n : ℕ} {s : ℝ} (w : ToroidalSolenoidal n s) :
    Tendsto (fun N : ℕ ↦ solenoidalFejerSmooth n s N w) atTop (𝓝 w) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <| (tendsto_iff_norm_sub_tendsto_zero.mp
    (tendsto_vecSobolevFejerSmooth (ToroidalSolenoidal.toVecCLM n s w))).congr fun N ↦ ?_
  rw [← solenoidalFejerSmooth_toVecCLM, ← (ToroidalSolenoidal.toVecCLM n s).map_sub,
    ToroidalSolenoidal.toVecCLM_def, ContinuousLinearMap.comp_apply, norm_toVecCLM,
    ToroidalSolenoidal.toVecZeroMeanCLM_apply]; rfl

/-- Iterated Fejér convolution smoothing of a Bochner vector field `f : ToroidalVecLp n q`:
`z ↦ ∫ y, fejerKernel n N y • f (z - y)`. -/
def vecFejerSmooth (n : ℕ) (q : ℝ≥0∞) (N : ℕ) (f : ToroidalVecLp n q)
    (z : UnitAddTorus (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ∫ y : UnitAddTorus (Fin n), fejerKernel n N y • f (z - y)

/-- Definition lemma for `vecFejerSmooth`. -/
theorem vecFejerSmooth_def (n : ℕ) (q : ℝ≥0∞) (N : ℕ) (f : ToroidalVecLp n q) :
    vecFejerSmooth n q N f =
      fun z ↦ ∫ y : UnitAddTorus (Fin n), fejerKernel n N y • f (z - y) := by rfl

/-- Evaluation formula for `vecFejerSmooth`. -/
@[grind =] theorem vecFejerSmooth_apply (n : ℕ) (q : ℝ≥0∞) (N : ℕ)
    (f : ToroidalVecLp n q) (z : UnitAddTorus (Fin n)) :
    vecFejerSmooth n q N f z =
      ∫ y : UnitAddTorus (Fin n), fejerKernel n N y • f (z - y) := by rfl

private theorem integrable_fejer_smul_sub {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (N : ℕ)
    (f : ToroidalVecLp n q) (z : UnitAddTorus (Fin n)) :
    Integrable (fun y : UnitAddTorus (Fin n) ↦ fejerKernel n N y • f (z - y)) volume := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_fejerKernel n N).continuousOn
  exact (((Lp.memLp f).integrable Fact.out).comp_sub_left z).bdd_smul M
    (continuous_fejerKernel n N).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ hM y (Set.mem_univ y))

private theorem ofReal_vecFejerSmooth_eq_sum (n : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] (N : ℕ)
    (f : ToroidalVecLp n q) (j : Fin n) (z : UnitAddTorus (Fin n)) :
    (((vecFejerSmooth n q N f z).ofLp j : ℝ) : ℂ) = ∑ ξ ∈ fejerBox n N,
      ((fejerWeight N ξ : ℂ) * mFourierCoeff (fun w ↦ (((f w).ofLp j : ℝ) : ℂ)) ξ) *
        mFourier ξ z := by
  have hint_prod : Integrable
      (fun y : UnitAddTorus (Fin n) ↦ fejerKernel n N y * (f (z - y)).ofLp j) volume :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp (integrable_fejer_smul_sub N f z)
  have hproj : (vecFejerSmooth n q N f z).ofLp j =
      ∫ y : UnitAddTorus (Fin n), fejerKernel n N y * (f (z - y)).ofLp j :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm (integrable_fejer_smul_sub N f z)).symm
  have hint_j : Integrable (fun y : UnitAddTorus (Fin n) ↦ (((f (z - y)).ofLp j : ℝ) : ℂ))
      volume := (Complex.ofRealCLM.integrable_comp
    ((EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp ((Lp.memLp f).integrable Fact.out)))
      |>.comp_sub_left z
  have hint_term (ξ : Fin n → ℤ) : Integrable (fun y : UnitAddTorus (Fin n) ↦
      (fejerWeight N ξ : ℂ) * mFourier ξ y * (((f (z - y)).ofLp j : ℝ) : ℂ)) volume :=
    hint_j.bdd_mul (c := |fejerWeight N ξ|)
      (continuous_const.mul (mFourier ξ).continuous).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _)
          ((ContinuousMap.norm_coe_le_norm (mFourier ξ) y).trans_eq mFourier_norm))
  rw [hproj, ← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hint_prod,
    show (fun y : UnitAddTorus (Fin n) ↦
      Complex.ofRealCLM (fejerKernel n N y * (f (z - y)).ofLp j)) =
      fun y ↦ ∑ ξ ∈ fejerBox n N,
        (fejerWeight N ξ : ℂ) * mFourier ξ y * (((f (z - y)).ofLp j : ℝ) : ℂ) by
      ext y; rw [Complex.ofRealCLM_apply, Complex.ofReal_mul, ofReal_fejerKernel_eq_sum,
        Finset.sum_mul],
    integral_finsetSum _ fun ξ _ ↦ hint_term ξ]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  have hsub := integral_sub_left_eq_self (fun w : UnitAddTorus (Fin n) ↦
    (fejerWeight N ξ : ℂ) * mFourier ξ (z - w) * (((f w).ofLp j : ℝ) : ℂ)) volume z
  simp only [sub_sub_cancel] at hsub; rw [hsub]
  have hchar : (∫ w : UnitAddTorus (Fin n),
      (fejerWeight N ξ : ℂ) * mFourier ξ (z - w) * (((f w).ofLp j : ℝ) : ℂ)) =
      (fejerWeight N ξ : ℂ) * mFourier ξ z *
        ∫ w : UnitAddTorus (Fin n), mFourier (-ξ) w • (((f w).ofLp j : ℝ) : ℂ) := by
    rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only; rw [mFourier_sub_apply, smul_eq_mul]; ring
  rw [hchar, ← mFourierCoeff_eq_integral_volume]; ring

/-- Each coordinate component of `vecFejerSmooth n q N f` is smooth (`C^∞`) on `𝕋ⁿ`. -/
theorem vecFejerSmooth_mem_smoothFunctions (n : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] (N : ℕ)
    (f : ToroidalVecLp n q) (j : Fin n) :
    (fun z ↦ (((vecFejerSmooth n q N f z).ofLp j : ℝ) : ℂ)) ∈ smoothFunctions (Fin n) := by
  simpa only [ofReal_vecFejerSmooth_eq_sum] using trigSum_mem_smooth (fejerBox n N)
    (fun ξ ↦ (fejerWeight N ξ : ℂ) * mFourierCoeff (fun w ↦ (((f w).ofLp j : ℝ) : ℂ)) ξ)

/-- Fourier coefficients of the `j`-th component of `vecFejerSmooth n q N f`. -/
@[simp] theorem mFourierCoeff_vecFejerSmooth (n : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] (N : ℕ)
    (f : ToroidalVecLp n q) (j : Fin n) (ξ : Fin n → ℤ) :
    mFourierCoeff (fun z ↦ (((vecFejerSmooth n q N f z).ofLp j : ℝ) : ℂ)) ξ =
      fejerWeight N ξ • mFourierCoeff (fun z ↦ (((f z).ofLp j : ℝ) : ℂ)) ξ := by
  simp only [ofReal_vecFejerSmooth_eq_sum, mFourierCoeff_trigSum]
  split_ifs with h
  · simp [Complex.real_smul]
  · simp [fejerWeight_eq_zero_of_notMem_fejerBox h]

/-- `vecFejerSmooth` preserves zero mean of each coordinate component for every `N : ℕ`. -/
theorem mFourierCoeff_vecFejerSmooth_zero_of_eq_zero {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (N : ℕ)
    {f : ToroidalVecLp n q} {j : Fin n}
    (hz : mFourierCoeff (fun z ↦ (((f z).ofLp j : ℝ) : ℂ)) 0 = 0) :
    mFourierCoeff (fun z ↦ (((vecFejerSmooth n q N f z).ofLp j : ℝ) : ℂ)) 0 = 0 := by
  rw [mFourierCoeff_vecFejerSmooth, hz, smul_zero]

/-- `vecFejerSmooth` preserves vanishing distributional divergence mode-by-mode for every `N`. -/
theorem sum_mul_mFourierCoeff_vecFejerSmooth_eq_zero {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (N : ℕ)
    {f : ToroidalVecLp n q} {ξ : Fin n → ℤ}
    (hdiv : ∑ j : Fin n, (ξ j : ℂ) * mFourierCoeff (fun z ↦ (((f z).ofLp j : ℝ) : ℂ)) ξ = 0) :
    ∑ j : Fin n, (ξ j : ℂ) *
      mFourierCoeff (fun z ↦ (((vecFejerSmooth n q N f z).ofLp j : ℝ) : ℂ)) ξ = 0 := by
  simp_rw [mFourierCoeff_vecFejerSmooth, Complex.real_smul]
  have hfactor : (∑ j : Fin n, (ξ j : ℂ) *
      ((fejerWeight N ξ : ℂ) * mFourierCoeff (fun z ↦ (((f z).ofLp j : ℝ) : ℂ)) ξ)) =
      (fejerWeight N ξ : ℂ) *
        ∑ j : Fin n, (ξ j : ℂ) * mFourierCoeff (fun z ↦ (((f z).ofLp j : ℝ) : ℂ)) ξ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfactor, hdiv, mul_zero]

private theorem eLpNorm_vecFejerSmooth_le (n : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] (N : ℕ)
    (f : ToroidalVecLp n q) :
    eLpNorm (vecFejerSmooth n q N f) q (volume : Measure (UnitAddTorus (Fin n))) ≤ ‖f‖ₑ := by
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin n))
  have hy := MeasureTheory.eLpNorm_convolution_le L
    (continuous_fejerKernel n N).aestronglyMeasurable (Lp.memLp f).aestronglyMeasurable
    (Fact.out : 1 ≤ q)
  have hL : ‖L‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal ContinuousLinearMap.opNorm_lsmul_le).trans_eq
      ENNReal.ofReal_one
  refine (show vecFejerSmooth n q N f = (fejerKernel n N ⋆[L, volume] f) from rfl) ▸ hy.trans ?_
  rw [eLpNorm_fejerKernel_one, mul_one, ← Lp.eNorm_def]
  exact mul_le_of_le_one_left zero_le hL

/-- `vecFejerSmooth n q N f` belongs to `MemLp _ q volume` for all `1 ≤ q ≤ ∞`. -/
theorem memLp_vecFejerSmooth (n : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] (N : ℕ) (f : ToroidalVecLp n q) :
    MemLp (vecFejerSmooth n q N f) q (volume : Measure (UnitAddTorus (Fin n))) :=
  memLp_iff.mpr ((eLpNorm_vecFejerSmooth_le n q N f).trans_lt (Lp.eNorm_def f ▸ Lp.memLp f))

/-- Bundled contractive continuous linear Fejér convolution operator on `ToroidalVecLp n q`. -/
def vecFejerSmoothLp (n : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] (N : ℕ) :
    ToroidalVecLp n q →L[ℝ] ToroidalVecLp n q :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_vecFejerSmooth n q N f).toLp (vecFejerSmooth n q N f)
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add]; refine MemLp.toLp_congr _ _ (Eventually.of_forall fun z ↦ ?_)
        rw [Pi.add_apply, vecFejerSmooth_apply, vecFejerSmooth_apply, vecFejerSmooth_apply,
          ← integral_add (integrable_fejer_smul_sub N f z) (integrable_fejer_smul_sub N g z)]
        exact integral_congr_ae (((Measure.measurePreserving_sub_left volume z)
          |>.quasiMeasurePreserving.ae (Lp.coeFn_add f g)).mono fun _ hy ↦ by
            dsimp only; rw [hy, Pi.add_apply, smul_add])
      map_smul' := fun r f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (Eventually.of_forall fun z ↦ ?_)
        rw [Pi.smul_apply, vecFejerSmooth_apply, vecFejerSmooth_apply, ← integral_smul]
        exact integral_congr_ae (((Measure.measurePreserving_sub_left volume z)
          |>.quasiMeasurePreserving.ae (Lp.coeFn_smul r f)).mono fun _ hy ↦ by
            dsimp only; rw [hy, Pi.smul_apply, smul_comm]) }
    1 fun f ↦ by
      simpa using ENNReal.toReal_mono (by finiteness)
        ((Lp.eNorm_def _).trans_le ((eLpNorm_congr_ae
          (memLp_vecFejerSmooth n q N f).coeFn_toLp).trans_le (eLpNorm_vecFejerSmooth_le n q N f)))

/-- Definition lemma for `vecFejerSmoothLp`. -/
theorem vecFejerSmoothLp_def (n : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] (N : ℕ) :
    (vecFejerSmoothLp n q N : ToroidalVecLp n q → ToroidalVecLp n q) =
      fun f ↦ (memLp_vecFejerSmooth n q N f).toLp (vecFejerSmooth n q N f) := by rfl

/-- Evaluation formula for `vecFejerSmoothLp`. -/
@[grind =] theorem vecFejerSmoothLp_apply (n : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] (N : ℕ)
    (f : ToroidalVecLp n q) : vecFejerSmoothLp n q N f =
      (memLp_vecFejerSmooth n q N f).toLp (vecFejerSmooth n q N f) := by rfl

/-- `vecFejerSmoothLp n q N f` agrees almost everywhere with `vecFejerSmooth n q N f`. -/
theorem coeFn_vecFejerSmoothLp (n : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] (N : ℕ)
    (f : ToroidalVecLp n q) :
    (vecFejerSmoothLp n q N f : UnitAddTorus (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume]
      vecFejerSmooth n q N f := (memLp_vecFejerSmooth n q N f).coeFn_toLp

/-- `vecFejerSmoothLp` is a contraction on `ToroidalVecLp n q`. -/
theorem norm_vecFejerSmoothLp_le (n : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] (N : ℕ)
    (f : ToroidalVecLp n q) : ‖vecFejerSmoothLp n q N f‖ ≤ ‖f‖ := by
  simpa only [one_mul] using (vecFejerSmoothLp n q N).le_of_opNorm_le
    (LinearMap.mkContinuous_norm_le _ zero_le_one _) f

private theorem tendsto_vecFejerSmoothLp_single_mode {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (c : ℂ) (ξ : Fin n → ℤ) (j : Fin n) :
    let g : C(UnitAddTorus (Fin n), EuclideanSpace ℝ (Fin n)) :=
      ⟨fun z ↦ (c * mFourier ξ z).re • EuclideanSpace.single j (1 : ℝ),
        ((Complex.continuous_re.comp (continuous_const.mul (mFourier ξ).continuous)).smul
          continuous_const)⟩
    Tendsto (fun N : ℕ ↦ vecFejerSmoothLp n q N (ContinuousMap.toLp q volume ℝ g))
      atTop (𝓝 (ContinuousMap.toLp q volume ℝ g)) := by
  intro g; let gLp : ToroidalVecLp n q := ContinuousMap.toLp q volume ℝ g
  have h_eq (N : ℕ) : vecFejerSmoothLp n q N gLp = fejerWeight N ξ • gLp := by
    have hpt (z : UnitAddTorus (Fin n)) : vecFejerSmooth n q N gLp z = fejerWeight N ξ • g z := by
      have hae : (fun y ↦ fejerKernel n N y • gLp (z - y)) =ᵐ[volume]
          fun y ↦ (fejerKernel n N y * (c * mFourier ξ (z - y)).re) •
            EuclideanSpace.single j (1 : ℝ) :=
        ((Measure.measurePreserving_sub_left volume z).quasiMeasurePreserving.ae
          (ContinuousMap.coeFn_toLp (p := q) (𝕜 := ℝ) volume g)).mono fun y hy ↦ by
            change fejerKernel n N y • gLp (z - y) = _; rw [hy]; simp [g, mul_smul]
      rw [vecFejerSmooth_apply, integral_congr_ae hae, integral_smul_const]
      dsimp only [g, ContinuousMap.coe_mk]; rw [smul_smul]; congr 1
      have hint : Integrable (fun y : UnitAddTorus (Fin n) ↦
          (c * mFourier ξ z) * (mFourier (-ξ) y • (fejerKernel n N y : ℂ))) volume :=
        ((continuous_const.mul ((mFourier (-ξ)).continuous.smul
          (Complex.continuous_ofReal.comp (continuous_fejerKernel n N))))
            |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      have hre : (∫ y : UnitAddTorus (Fin n), fejerKernel n N y * (c * mFourier ξ (z - y)).re) =
          Complex.reCLM (∫ y : UnitAddTorus (Fin n),
            (c * mFourier ξ z) * (mFourier (-ξ) y • (fejerKernel n N y : ℂ))) := by
        rw [← Complex.reCLM.integral_comp_comm hint]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only [Function.comp_def]; rw [mFourier_sub_apply, smul_eq_mul, Complex.reCLM_apply]
        rw [show (c * mFourier ξ z) * (mFourier (-ξ) y * (fejerKernel n N y : ℂ)) =
          (fejerKernel n N y : ℂ) * (c * (mFourier ξ z * mFourier (-ξ) y)) by ring,
          Complex.re_ofReal_mul]
      rw [hre, Complex.reCLM_apply, integral_const_mul, ← mFourierCoeff_eq_integral_volume,
        mFourierCoeff_fejerKernel, mul_comm (c * mFourier ξ z), Complex.re_ofReal_mul]
    rw [Lp.ext_iff]
    filter_upwards [coeFn_vecFejerSmoothLp n q N gLp, Lp.coeFn_smul (fejerWeight N ξ) gLp,
      ContinuousMap.coeFn_toLp (p := q) (𝕜 := ℝ) volume g] with z h1 h2 h3
    rw [h1, hpt, h2, Pi.smul_apply, h3]
  change Tendsto (fun N : ℕ ↦ vecFejerSmoothLp n q N gLp) atTop (𝓝 gLp)
  simpa [Function.comp_def, h_eq] using
    ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) gLp).continuous.tendsto 1).comp
      (tendsto_fejerWeight ξ)

private theorem mem_closure_toLp_span_mFourier {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq_top : q ≠ ⊤)
    (μ : Measure (UnitAddTorus (Fin n)))
    (hμ : μ = Measure.pi fun _ : Fin n ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle))
    [IsFiniteMeasure μ] (ψ : Lp ℂ q μ) :
    ψ ∈ closure ((ContinuousMap.toLp q μ ℂ) ''
      ((Submodule.span ℂ (Set.range (mFourier (d := Fin n))) :
        Submodule ℂ C(UnitAddTorus (Fin n), ℂ)) : Set C(UnitAddTorus (Fin n), ℂ))) := by
  subst hμ; let μ₀ := Measure.pi fun _ : Fin n ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)
  have hspan_eq : (ContinuousMap.toLp q μ₀ ℂ) ''
      ((Submodule.span ℂ (Set.range (mFourier (d := Fin n))) :
        Submodule ℂ C(UnitAddTorus (Fin n), ℂ)) : Set C(UnitAddTorus (Fin n), ℂ)) =
      ((Submodule.span ℂ (Set.range (mFourierLp (d := Fin n) q)) :
        Submodule ℂ (Lp ℂ q μ₀)) : Set (Lp ℂ q μ₀)) := by
    change Set.image (ContinuousMap.toLp q μ₀ ℂ).toLinearMap _ = _
    rw [← Submodule.map_coe, LinearMap.map_span, ← Set.range_comp]; rfl
  rw [hspan_eq, ← Submodule.topologicalClosure_coe, span_mFourierLp_closure_eq_top hq_top]; trivial

/-- Strong `L^q` convergence of iterated Fejér smoothing (`1 ≤ q < ∞`). -/
theorem tendsto_vecFejerSmoothLp {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq_top : q ≠ ⊤)
    (f : ToroidalVecLp n q) : Tendsto (fun N : ℕ ↦ vecFejerSmoothLp n q N f) atTop (𝓝 f) := by
  let S : Submodule ℝ (ToroidalVecLp n q) :=
    { carrier := {g | Tendsto (fun N : ℕ ↦ vecFejerSmoothLp n q N g) atTop (𝓝 g)}
      zero_mem' := by simp
      add_mem' := fun h₁ h₂ ↦ by simpa [map_add] using h₁.add h₂
      smul_mem' := fun r _ hg ↦ by simpa [map_smul] using hg.const_smul r }
  have hclosed : IsClosed (S : Set (ToroidalVecLp n q)) := by
    refine isClosed_of_closure_subset fun g hg ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨p, hpS, hp_dist⟩ := Metric.mem_closure_iff.mp hg (ε / 3) (by positivity)
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hpS (ε / 3) (by positivity)
    refine eventually_atTop.mpr ⟨M, fun N hN ↦ ?_⟩; rw [dist_eq_norm] at hp_dist ⊢
    have h1 : ‖vecFejerSmoothLp n q N g - vecFejerSmoothLp n q N p‖ ≤ ‖g - p‖ := by
      rw [← (vecFejerSmoothLp n q N).map_sub]; exact norm_vecFejerSmoothLp_le n q N (g - p)
    have h2 : ‖vecFejerSmoothLp n q N p - p‖ < ε / 3 := by simpa [dist_eq_norm] using hM N hN
    calc ‖vecFejerSmoothLp n q N g - g‖
        = ‖(vecFejerSmoothLp n q N g - vecFejerSmoothLp n q N p) +
            (vecFejerSmoothLp n q N p - p) + (p - g)‖ := by abel_nf
      _ ≤ _ := norm_add₃_le
      _ < ε := by rw [norm_sub_rev p g]; linarith
  suffices hmem_all : ∀ h : ToroidalVecLp n q, h ∈ S from hmem_all f
  intro h
  let term (j : Fin n) :=
    (singleCLM n j).compLpL q volume ((EuclideanSpace.proj (𝕜 := ℝ) j).compLpL q volume h)
  have hsum_id : h = ∑ j : Fin n, term j := by
    rw [Lp.ext_iff]
    have ht : ∀ᵐ z ∂volume, ∀ j : Fin n,
        term j z = (h z).ofLp j • EuclideanSpace.single j (1 : ℝ) :=
      eventually_all.mpr fun j ↦ by
        filter_upwards [(singleCLM n j).coeFn_compLpL
          ((EuclideanSpace.proj (𝕜 := ℝ) j).compLpL q volume h),
          (EuclideanSpace.proj (𝕜 := ℝ) j).coeFn_compLpL h] with _ h1 h2
        rw [h1, h2]; simp [singleCLM]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ term, ht] with z hz1 hz2
    rw [hz1, Finset.sum_apply]; ext i; simp [hz2, Pi.single_apply]
  rw [hsum_id]; refine S.sum_mem fun j _ ↦ ?_
  let cψ : Lp ℂ q (volume : Measure (UnitAddTorus (Fin n))) :=
    Complex.ofRealCLM.compLpL q volume ((EuclideanSpace.proj (𝕜 := ℝ) j).compLpL q volume h)
  let liftL : Lp ℂ q (volume : Measure (UnitAddTorus (Fin n))) →L[ℝ] ToroidalVecLp n q :=
    ((singleCLM n j).compLpL q volume).comp (Complex.reCLM.compLpL q volume)
  have h_eq_lift : liftL cψ = term j := by
    simp only [liftL, term, ContinuousLinearMap.comp_apply]; congr 1; rw [Lp.ext_iff]
    filter_upwards [Complex.reCLM.coeFn_compLpL cψ,
      Complex.ofRealCLM.coeFn_compLpL ((EuclideanSpace.proj (𝕜 := ℝ) j).compLpL q volume h)]
      with _ hz1 hz2; rw [hz1, hz2]; simp
  rw [← h_eq_lift]
  have hspan_mem : ∀ P ∈ Submodule.span ℂ (Set.range (mFourier (d := Fin n))),
      ∀ c : ℂ, liftL (ContinuousMap.toLp q volume ℂ (c • P)) ∈ S := by
    intro P hP; refine Submodule.span_induction ?_ (fun _ ↦ by simp)
      (fun x y _ _ hx hy c ↦ by
        rw [show c • (x + y) = c • x + c • y by ext; simp, map_add, map_add]
        exact S.add_mem (hx c) (hy c))
      (fun d x _ hx c ↦ by
        rw [show c • (d • x) = (c * d) • x by ext; simp [mul_assoc]]; exact hx (c * d)) hP
    rintro _ ⟨ξ, rfl⟩ c
    let g_mode : C(UnitAddTorus (Fin n), EuclideanSpace ℝ (Fin n)) :=
      ⟨fun z ↦ (c * mFourier ξ z).re • EuclideanSpace.single j (1 : ℝ),
        ((Complex.continuous_re.comp (continuous_const.mul (mFourier ξ).continuous)).smul
          continuous_const)⟩
    have hl : liftL (ContinuousMap.toLp q volume ℂ (c • mFourier ξ)) =
        ContinuousMap.toLp q volume ℝ g_mode := by
      rw [Lp.ext_iff]
      filter_upwards [(singleCLM n j).coeFn_compLpL
          (Complex.reCLM.compLpL q volume (ContinuousMap.toLp q volume ℂ (c • mFourier ξ))),
        Complex.reCLM.coeFn_compLpL (ContinuousMap.toLp q volume ℂ (c • mFourier ξ)),
        ContinuousMap.coeFn_toLp (p := q) (𝕜 := ℂ) volume (c • mFourier ξ),
        ContinuousMap.coeFn_toLp (p := q) (𝕜 := ℝ) volume g_mode] with _ h1 h2 h3 h4
      dsimp only [liftL, ContinuousLinearMap.comp_apply] at h1 ⊢
      rw [h1, h2, Complex.reCLM_apply, h3, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, h4]
      simp [singleCLM, g_mode]
    rw [hl]; exact tendsto_vecFejerSmoothLp_single_mode c ξ j
  have hsub_span : (ContinuousMap.toLp q volume ℂ) ''
      ((Submodule.span ℂ (Set.range (mFourier (d := Fin n))) :
        Submodule ℂ C(UnitAddTorus (Fin n), ℂ)) : Set C(UnitAddTorus (Fin n), ℂ)) ⊆
      liftL ⁻¹' (S : Set (ToroidalVecLp n q)) := by
    rintro _ ⟨P, hP, rfl⟩
    simpa only [Set.mem_preimage, SetLike.mem_coe, one_smul] using hspan_mem P hP 1
  exact closure_minimal hsub_span (hclosed.preimage liftL.continuous)
    (mem_closure_toLp_span_mFourier hq_top volume (volume_eq_pi_haarAddCircle (d := Fin n)) cψ)

/-- Fourier uniqueness in `ToroidalVecLp n q` (`1 ≤ q ≤ ∞`). -/
theorem toroidalVecLp_ext_mFourierCoeff {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {f g : ToroidalVecLp n q}
    (h : ∀ (j : Fin n) (ξ : Fin n → ℤ),
      mFourierCoeff (fun z ↦ (((f z).ofLp j : ℝ) : ℂ)) ξ =
        mFourierCoeff (fun z ↦ (((g z).ofLp j : ℝ) : ℂ)) ξ) : f = g := by
  have hf1 := (Lp.memLp f).mono_exponent (Fact.out : 1 ≤ q)
  have hg1 := (Lp.memLp g).mono_exponent (Fact.out : 1 ≤ q)
  let f₁ := hf1.toLp f; let g₁ := hg1.toLp g
  have hfg₁ (N : ℕ) : vecFejerSmoothLp n 1 N f₁ = vecFejerSmoothLp n 1 N g₁ := by
    have hpt : vecFejerSmooth n 1 N f₁ = vecFejerSmooth n 1 N g₁ := by
      ext z j; apply Complex.ofReal_injective
      rw [ofReal_vecFejerSmooth_eq_sum, ofReal_vecFejerSmooth_eq_sum]
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      have hc {u : ToroidalVecLp n q} (hu : MemLp u 1 volume) :
          mFourierCoeff (fun w ↦ (((hu.toLp u w).ofLp j : ℝ) : ℂ)) ξ =
            mFourierCoeff (fun w ↦ (((u w).ofLp j : ℝ) : ℂ)) ξ := by
        rw [mFourierCoeff_eq_integral_volume, mFourierCoeff_eq_integral_volume]
        exact integral_congr_ae (hu.coeFn_toLp.mono fun _ hw ↦ by dsimp only; rw [hw])
      rw [hc hf1, hc hg1, h j ξ]
    rw [Lp.ext_iff]
    exact (coeFn_vecFejerSmoothLp n 1 N f₁).trans (hpt ▸ (coeFn_vecFejerSmoothLp n 1 N g₁).symm)
  have heq₁ : f₁ = g₁ := tendsto_nhds_unique (tendsto_vecFejerSmoothLp ENNReal.one_ne_top f₁)
    (by simpa only [← hfg₁] using tendsto_vecFejerSmoothLp ENNReal.one_ne_top g₁)
  rw [Lp.ext_iff]; exact hf1.coeFn_toLp.symm.trans ((Lp.ext_iff.mp heq₁).trans hg1.coeFn_toLp)

/-- Intertwining of `vecFejerSmoothLp` and `vecSobolevFejerSmooth` along `vecSobolevH1ToLp`. -/
theorem vecFejerSmoothLp_vecSobolevH1ToLp {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (hn : 2 ≤ n)
    (hq_top : q ≠ ⊤) (hq_crit : n = 2 ∨ q.toReal ≤ 2 * (n : ℝ) / ((n : ℝ) - 2)) (N : ℕ)
    (v : ToroidalVec n 1) :
    vecFejerSmoothLp n q N (vecSobolevH1ToLp hn hq_top hq_crit v) =
      vecSobolevH1ToLp hn hq_top hq_crit (vecSobolevFejerSmooth n 1 N v) := by
  apply toroidalVecLp_ext_mFourierCoeff; intro j ξ
  let fv := vecSobolevH1ToLp hn hq_top hq_crit v
  change mFourierCoeff (fun z ↦ (((vecFejerSmoothLp n q N fv z).ofLp j : ℝ) : ℂ)) ξ = _
  rw [show mFourierCoeff (fun z ↦ (((vecFejerSmoothLp n q N fv z).ofLp j : ℝ) : ℂ)) ξ =
      mFourierCoeff (fun z ↦ (((vecFejerSmooth n q N fv z).ofLp j : ℝ) : ℂ)) ξ by
      rw [mFourierCoeff_eq_integral_volume, mFourierCoeff_eq_integral_volume]
      exact integral_congr_ae ((coeFn_vecFejerSmoothLp n q N fv).mono fun _ hz ↦ by
        dsimp only; rw [hz]),
    mFourierCoeff_vecFejerSmooth, mFourierCoeff_vecSobolevH1ToLp, mFourierCoeff_vecSobolevH1ToLp,
    vecSobolevFejerSmooth_apply, sobolevFejerSmooth_coeff, Complex.real_smul]

/-- Simultaneous smooth solenoidal Fejér approximation in `ToroidalSolenoidal n 1` and
`ToroidalVecLp n q` (`1 ≤ q < ∞` admissible). -/
theorem tendsto_solenoidalFejerSmooth_and_vecFejerSmoothLp {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hn : 2 ≤ n) (hq_top : q ≠ ⊤) (hq_crit : n = 2 ∨ q.toReal ≤ 2 * (n : ℝ) / ((n : ℝ) - 2))
    (w : ToroidalSolenoidal n 1) :
    let f := vecSobolevH1ToLp hn hq_top hq_crit (ToroidalSolenoidal.toVecCLM n 1 w)
    (∀ (N : ℕ) (j : Fin n),
      (fun z ↦ (((vecFejerSmooth n q N f z).ofLp j : ℝ) : ℂ)) ∈ smoothFunctions (Fin n)) ∧
    (∀ (N : ℕ) (ξ : Fin n → ℤ),
      ∑ j : Fin n, (ξ j : ℂ) *
        mFourierCoeff (fun z ↦ (((vecFejerSmooth n q N f z).ofLp j : ℝ) : ℂ)) ξ = 0) ∧
    (∀ N : ℕ, vecFejerSmoothLp n q N f =
      vecSobolevH1ToLp hn hq_top hq_crit
        (ToroidalSolenoidal.toVecCLM n 1 (solenoidalFejerSmooth n 1 N w))) ∧
    Tendsto (fun N : ℕ ↦ solenoidalFejerSmooth n 1 N w) atTop (𝓝 w) ∧
    Tendsto (fun N : ℕ ↦ vecFejerSmoothLp n q N f) atTop (𝓝 f) := by
  intro f
  refine ⟨fun N j ↦ vecFejerSmooth_mem_smoothFunctions n q N f j, fun N ξ ↦ ?_, fun N ↦ ?_,
    tendsto_solenoidalFejerSmooth w, tendsto_vecFejerSmoothLp hq_top f⟩
  · refine sum_mul_mFourierCoeff_vecFejerSmooth_eq_zero N ?_
    simp_rw [f, mFourierCoeff_vecSobolevH1ToLp, ToroidalSolenoidal.toVecCLM_apply]
    exact (mem_toroidalSolenoidalSubmodule_iff.mp w.2) ξ
  · rw [solenoidalFejerSmooth_toVecCLM, ← vecFejerSmoothLp_vecSobolevH1ToLp]

end FejerSmoothing

end UnitAddTorus
