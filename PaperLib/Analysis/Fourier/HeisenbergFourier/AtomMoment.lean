module

public import PaperLib.Analysis.Fourier.HeisenbergFourier.FourierTransform
public import PaperLib.Analysis.Fourier.HeisenbergFourier.TaylorRemainder
public import PaperLib.Analysis.HomogeneousHardy.Atom

/-!
# Circle Rotation Symmetry and Atomic Bargmann–Taylor Moment Decay

This module develops unitary $U(1)^n$ circle rotation operators
`PaperLib.CRHeisenberg.bargmannCircleRotate` on `PaperLib.CRHeisenberg.bargmannSpace lam n`,
proves that the Heisenberg group Fourier transform of any circle-invariant integrable kernel is
diagonal in the orthonormal monomial basis `PaperLib.CRHeisenberg.bargmannBasis lam hlam n`, and
establishes the quantitative Bargmann–Taylor moment bound for $(p, q, s)$-atoms on
`CRHeisenberg n`.

All results in this module are formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.CRHeisenberg.bargmannCircleRotate`, `PaperLib.CRHeisenberg.bargmannCircleRotate_apply`,
  `PaperLib.CRHeisenberg.bargmannCircleRotate_basis`,
  `PaperLib.CRHeisenberg.bargmannCircleRotate_intertwine`:
  unitary $U(1)^n$ circle rotation symmetry on `bargmannSpace lam n` and its intertwining law
  with `PaperLib.CRHeisenberg.bargmannRep`.
- `PaperLib.CRHeisenberg.heisenbergFourierTransform_apply_basis_diag_of_circleInvariant`:
  diagonalization in the monomial basis of the Heisenberg group Fourier transform of any
  Haar-integrable $U(1)^n$-invariant kernel.
- `PaperLib.CRHeisenberg.norm_heisenbergFourierTransform_atom_basis_le`:
  quantitative Bargmann–Taylor moment estimate for
  `‖heisenbergFourierTransform lam n a (bargmannBasis lam hlam n α)‖` on any $(p, q, s)$-atom
  `a` with `(J : ℤ) ≤ s`.
-/

public noncomputable section

open Complex CRHeisenberg Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal lp

namespace PaperLib.CRHeisenberg

section CircleRotationAndAtom

private lemma integrable_smul_bargmannRep' {lam : ℝ} {n : ℕ} {f : CRHeisenberg n → ℂ}
    (hf : Integrable f (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    (v : bargmannSpace lam n) :
    Integrable (fun x : CRHeisenberg n ↦ f x • bargmannRep lam n x v)
      (HomogeneousGroup.haarMeasure (CRHeisenberg n)) := by
  have := HomogeneousGroup.secondCountableTopology (CRHeisenberg n)
  have hcont : Continuous (fun x : CRHeisenberg n ↦ bargmannRep lam n x v) :=
    (bargmannRep_isStronglyContinuousUnitary lam n).continuous_apply v
  refine (hf.norm.mul_const ‖v‖).mono' (hf.aestronglyMeasurable.smul hcont.aestronglyMeasurable)
    (.of_forall fun x ↦ ?_)
  rw [norm_smul, norm_bargmannRep_apply]

private noncomputable def complexRotLIE (c : ℂ) (hc : ‖c‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun w := c * w
  invFun w := conj c * w
  left_inv w := by
    dsimp only
    have hmul : conj c * c = 1 := by rw [Complex.conj_mul', hc]; norm_num
    rw [← mul_assoc, hmul, one_mul]
  right_inv w := by
    dsimp only
    have hmul : c * conj c = 1 := by rw [Complex.mul_conj', hc]; norm_num
    rw [← mul_assoc, hmul, one_mul]
  map_add' _ _ := mul_add _ _ _
  map_smul' r w := by simp [Complex.real_smul]; ring
  norm_map' w := by change ‖c * w‖ = ‖w‖; rw [norm_mul, hc, one_mul]

private lemma measurePreserving_mul_unit_gaussianPlanarMeasure {α : ℝ} (_hα : 0 < α)
    {c : ℂ} (hc : ‖c‖ = 1) :
    MeasurePreserving (fun w : ℂ ↦ c * w) (gaussianPlanarMeasure α) (gaussianPlanarMeasure α) := by
  let R := complexRotLIE c hc
  have hR_meas : Measurable R := R.continuous.measurable
  refine ⟨hR_meas, ?_⟩
  ext s hs
  change (Measure.map R (gaussianPlanarMeasure α)) s = gaussianPlanarMeasure α s
  rw [Measure.map_apply hR_meas hs, ← setLIntegral_one (μ := gaussianPlanarMeasure α) (R ⁻¹' s),
    ← setLIntegral_one (μ := gaussianPlanarMeasure α) s,
    setLIntegral_gaussianPlanarMeasure α _ (hR_meas hs),
    setLIntegral_gaussianPlanarMeasure α _ hs, ← lintegral_indicator (hR_meas hs),
    ← lintegral_indicator hs]
  have hind : ∀ w : ℂ,
      (R ⁻¹' s).indicator (fun w ↦ gaussianPlanarDensity α w * 1) w =
        s.indicator (fun η ↦ gaussianPlanarDensity α η * 1) (R w) := fun w ↦ by
    have hdens : gaussianPlanarDensity α (R w) = gaussianPlanarDensity α w := by
      rw [gaussianPlanarDensity_apply, gaussianPlanarDensity_apply, R.norm_map w]
    by_cases hw : w ∈ R ⁻¹' s
    · rw [Set.indicator_of_mem hw, Set.indicator_of_mem (Set.mem_preimage.mp hw), hdens]
    · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem (Set.mem_preimage.not.mp hw)]
  simp_rw [hind]
  have hmeas_s : Measurable (s.indicator (fun η ↦ gaussianPlanarDensity α η * 1)) :=
    ((measurable_gaussianPlanarDensity α).mul measurable_const).indicator hs
  exact R.measurePreserving.lintegral_comp hmeas_s

private lemma measurePreserving_mul_unit_gaussianPiMeasure {α : ℝ} (hα : 0 < α) {n : ℕ}
    {c : Fin n → ℂ} (hc : ∀ j, ‖c j‖ = 1) :
    MeasurePreserving (fun ζ : Fin n → ℂ ↦ fun j ↦ c j * ζ j)
      (gaussianPiMeasure α n) (gaussianPiMeasure α n) := by
  have : Fact (0 < α) := ⟨hα⟩
  rw [gaussianPiMeasure_def]
  exact measurePreserving_pi _ _ fun j ↦
    measurePreserving_mul_unit_gaussianPlanarMeasure hα (hc j)

private def circleRotCoeff (lam : ℝ) {n : ℕ} (u : Fin n → ℂ) : Fin n → ℂ :=
  fun j ↦ if 0 < lam then u j else conj (u j)

private lemma norm_circleRotCoeff {lam : ℝ} {n : ℕ} {u : Fin n → ℂ} (hu : ∀ j, ‖u j‖ = 1)
    (j : Fin n) : ‖circleRotCoeff lam u j‖ = 1 := by
  by_cases h : 0 < lam <;> simp [circleRotCoeff, h, hu j]

private lemma circleRot_memLp {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ} {c : Fin n → ℂ}
    (hc : ∀ j, ‖c j‖ = 1) (F : bargmannSpace lam n) :
    MemLp (fun ζ : Fin n → ℂ ↦ F (fun j ↦ c j * ζ j)) 2 (gaussianPiMeasure (2 * |lam|) n) := by
  have hmp := measurePreserving_mul_unit_gaussianPiMeasure (n := n)
    (by positivity : 0 < 2 * |lam|) hc
  exact (hmp.map_eq.symm ▸ F.memLp).comp_of_map hmp.aemeasurable

private lemma circleRot_diff {lam : ℝ} {n : ℕ} (c : Fin n → ℂ) (F : bargmannSpace lam n) :
    Differentiable ℂ (fun ζ : Fin n → ℂ ↦ F (fun j ↦ c j * ζ j)) :=
  F.differentiable.comp (differentiable_pi.mpr fun j ↦ (differentiable_apply j).const_mul (c j))

/-- Unitary circle rotation operator $U_u$ on `bargmannSpace lam n` for `u : Fin n → ℂ` with
`∀ j, ‖u j‖ = 1`, acting by `F ζ ↦ F (fun j ↦ (if 0 < lam then u j else conj (u j)) * ζ j)`. -/
def bargmannCircleRotate (lam : ℝ) (hlam : lam ≠ 0) {n : ℕ} (u : Fin n → ℂ)
    (hu : ∀ j, ‖u j‖ = 1) :
    bargmannSpace lam n ≃ₗᵢ[ℂ] bargmannSpace lam n :=
  have : Fact (0 < 2 * |lam|) := ⟨by positivity⟩
  let σ := circleRotCoeff lam u
  let σ' : Fin n → ℂ := fun j ↦ conj (σ j)
  have hσ : ∀ j, ‖σ j‖ = 1 := norm_circleRotCoeff hu
  have hσ' : ∀ j, ‖σ' j‖ = 1 := fun j ↦ by simp [σ', hσ j]
  { toFun := fun F ↦
      MultiBargmannFockSpace.ofEntire (circleRot_diff σ F) (circleRot_memLp hlam hσ F)
    invFun := fun G ↦
      MultiBargmannFockSpace.ofEntire (circleRot_diff σ' G) (circleRot_memLp hlam hσ' G)
    map_add' := fun _ _ ↦ by ext ζ; simp [MultiBargmannFockSpace.ofEntire_apply]
    map_smul' := fun _ _ ↦ by ext ζ; simp [MultiBargmannFockSpace.ofEntire_apply]
    left_inv := fun F ↦ by
      ext ζ
      simp only [MultiBargmannFockSpace.ofEntire_apply]
      congr 1
      ext j
      have hmul : σ j * σ' j = 1 := by
        dsimp [σ']; rw [Complex.mul_conj', hσ j]; norm_num
      rw [← mul_assoc, hmul, one_mul]
    right_inv := fun G ↦ by
      ext ζ
      simp only [MultiBargmannFockSpace.ofEntire_apply]
      congr 1
      ext j
      have hmul : σ' j * σ j = 1 := by
        dsimp [σ']; rw [Complex.conj_mul', hσ j]; norm_num
      rw [← mul_assoc, hmul, one_mul]
    norm_map' := fun F ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [MultiBargmannFockSpace.norm_sq_eq_integral, MultiBargmannFockSpace.norm_sq_eq_integral]
      change (∫ ζ : Fin n → ℂ,
          ‖(MultiBargmannFockSpace.ofEntire (circleRot_diff σ F)
            (circleRot_memLp hlam hσ F)) ζ‖ ^ 2
          ∂gaussianPiMeasure (2 * |lam|) n) = _
      simp_rw [MultiBargmannFockSpace.ofEntire_apply]
      have hmp := measurePreserving_mul_unit_gaussianPiMeasure (n := n)
        (by positivity : 0 < 2 * |lam|) hσ
      have hcont : Continuous (fun ζ : Fin n → ℂ ↦ fun j ↦ σ j * ζ j) :=
        continuous_pi fun j ↦ continuous_const.mul (continuous_apply j)
      have hmeas := hcont.measurable
      have hg_aesm : AEStronglyMeasurable (fun η : Fin n → ℂ ↦ ‖F η‖ ^ 2)
          (Measure.map (fun ζ j ↦ σ j * ζ j) (gaussianPiMeasure (2 * |lam|) n)) := by
        rw [hmp.map_eq]
        exact (F.differentiable.continuous.norm.pow 2).aestronglyMeasurable
      have hmap := integral_map hmeas.aemeasurable hg_aesm
      rw [hmp.map_eq] at hmap
      exact hmap.symm }

/-- Pointwise evaluation of `PaperLib.CRHeisenberg.bargmannCircleRotate`. -/
@[simp]
theorem bargmannCircleRotate_apply {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ} (u : Fin n → ℂ)
    (hu : ∀ j, ‖u j‖ = 1) (F : bargmannSpace lam n) (ζ : Fin n → ℂ) :
    bargmannCircleRotate lam hlam u hu F ζ =
      F (fun j ↦ (if 0 < lam then u j else conj (u j)) * ζ j) := by
  have : Fact (0 < 2 * |lam|) := ⟨by positivity⟩
  change (MultiBargmannFockSpace.ofEntire (circleRot_diff (circleRotCoeff lam u) F)
    (circleRot_memLp hlam (norm_circleRotCoeff hu) F)) ζ = _
  rw [MultiBargmannFockSpace.ofEntire_apply]
  rfl

/-- Pointwise evaluation of the inverse of `PaperLib.CRHeisenberg.bargmannCircleRotate`. -/
@[simp]
theorem bargmannCircleRotate_symm_apply {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ} (u : Fin n → ℂ)
    (hu : ∀ j, ‖u j‖ = 1) (G : bargmannSpace lam n) (ζ : Fin n → ℂ) :
    (bargmannCircleRotate lam hlam u hu).symm G ζ =
      G (fun j ↦ (if 0 < lam then conj (u j) else u j) * ζ j) := by
  have : Fact (0 < 2 * |lam|) := ⟨by positivity⟩
  let σ := circleRotCoeff lam u
  let σ' : Fin n → ℂ := fun j ↦ conj (σ j)
  have hσ' : ∀ j, ‖σ' j‖ = 1 := fun j ↦ by
    change ‖conj (σ j)‖ = 1
    rw [Complex.norm_conj]
    exact norm_circleRotCoeff hu j
  change (MultiBargmannFockSpace.ofEntire (circleRot_diff σ' G)
    (circleRot_memLp hlam hσ' G)) ζ = _
  rw [MultiBargmannFockSpace.ofEntire_apply]
  congr 1
  ext j
  by_cases h : 0 < lam <;> simp [σ', σ, circleRotCoeff, h]

/-- Action of `PaperLib.CRHeisenberg.bargmannCircleRotate` on a monomial basis element. -/
@[simp]
theorem bargmannCircleRotate_basis {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ} (u : Fin n → ℂ)
    (hu : ∀ j, ‖u j‖ = 1) (α : Fin n → ℕ) :
    bargmannCircleRotate lam hlam u hu (bargmannBasis lam hlam n α) =
      (∏ j : Fin n, (if 0 < lam then u j else conj (u j)) ^ α j) •
        bargmannBasis lam hlam n α := by
  have : Fact (0 < 2 * |lam|) := ⟨by positivity⟩
  ext ζ
  rw [bargmannCircleRotate_apply, MultiBargmannFockSpace.smul_apply,
    bargmannBasis_apply hlam, bargmannBasis_apply hlam]
  simp only [mul_pow, Finset.prod_mul_distrib]
  ring

/-- Intertwining of `PaperLib.CRHeisenberg.bargmannCircleRotate` with horizontal circle rotations in
`PaperLib.CRHeisenberg.bargmannRep`. -/
theorem bargmannCircleRotate_intertwine {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ} (u : Fin n → ℂ)
    (hu : ∀ j, ‖u j‖ = 1) (p : CRHeisenberg n) :
    (bargmannCircleRotate lam hlam u hu).symm.toLinearIsometry.toContinuousLinearMap ∘L
        bargmannRep lam n ⟨WithLp.toLp 2 (fun j ↦ u j * p.horiz j), p.vert⟩ ∘L
        (bargmannCircleRotate lam hlam u hu).toLinearIsometry.toContinuousLinearMap =
      bargmannRep lam n p := by
  ext F ζ
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, bargmannCircleRotate_symm_apply,
    bargmannRep_apply hlam, bargmannCircleRotate_apply]
  congr 1
  let σ : Fin n → ℂ := fun j ↦ if 0 < lam then u j else conj (u j)
  let σ' : Fin n → ℂ := fun j ↦ if 0 < lam then conj (u j) else u j
  have hσ_conj : ∀ j : Fin n, σ' j = conj (σ j) := fun j ↦ by
    by_cases h : 0 < lam <;> simp [σ, σ', h]
  have hσ_mul : ∀ j : Fin n, σ j * σ' j = 1 := fun j ↦ by
    rw [hσ_conj, Complex.mul_conj']
    have hnorm : ‖σ j‖ = 1 := by by_cases h : 0 < lam <;> simp [σ, h, hu j]
    rw [hnorm]; norm_num
  have hw_eq : ∀ j : Fin n,
      (if 0 < lam then -conj ((WithLp.toLp 2 fun k ↦ u k * p.horiz k) j)
        else (WithLp.toLp 2 fun k ↦ u k * p.horiz k) j) =
      σ' j * (if 0 < lam then -conj (p.horiz j) else p.horiz j) := fun j ↦ by
    by_cases h : 0 < lam
    · simp only [h, ↓reduceIte, map_mul, σ']; ring
    · simp only [h, ↓reduceIte, σ']
  have hF_arg : (fun j : Fin n ↦ σ j * ((fun k ↦ σ' k * ζ k) -
      fun k ↦ if 0 < lam then -conj ((WithLp.toLp 2 fun m ↦ u m * p.horiz m) k)
        else (WithLp.toLp 2 fun m ↦ u m * p.horiz m) k) j) =
      ζ - fun j ↦ if 0 < lam then -conj (p.horiz j) else p.horiz j := by
    ext j
    simp only [Pi.sub_apply, hw_eq j]
    calc σ j * (σ' j * ζ j - σ' j * if 0 < lam then -conj (p.horiz j) else p.horiz j)
        = (σ j * σ' j) * (ζ j - if 0 < lam then -conj (p.horiz j) else p.horiz j) := by ring
      _ = ζ j - if 0 < lam then -conj (p.horiz j) else p.horiz j := by rw [hσ_mul j, one_mul]
  have hsum1 : (∑ j : Fin n, conj (if 0 < lam then
        -conj ((WithLp.toLp 2 fun k ↦ u k * p.horiz k) j)
        else (WithLp.toLp 2 fun k ↦ u k * p.horiz k) j) * (σ' j * ζ j)) =
      ∑ j : Fin n, conj (if 0 < lam then -conj (p.horiz j) else p.horiz j) * ζ j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hw_eq j, map_mul, hσ_conj j, Complex.conj_conj]
    calc (σ j * conj (if 0 < lam then -conj (p.horiz j) else p.horiz j)) * (conj (σ j) * ζ j)
        = (σ j * conj (σ j)) * (conj (if 0 < lam then -conj (p.horiz j) else p.horiz j) * ζ j) :=
          by ring
      _ = conj (if 0 < lam then -conj (p.horiz j) else p.horiz j) * ζ j := by
          rw [← hσ_conj j, hσ_mul j, one_mul]
  have hsum2 : (∑ j : Fin n, ‖(WithLp.toLp 2 fun k ↦ u k * p.horiz k) j‖ ^ 2) =
      ∑ j : Fin n, ‖p.horiz j‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ‖u j * p.horiz j‖ ^ 2 = ‖p.horiz j‖ ^ 2
    rw [norm_mul, hu j, one_mul]
  congr 1
  · exact congrArg F hF_arg
  · rw [hsum1, hsum2]

private noncomputable def circleRotHeisenberg (n : ℕ) (u : Fin n → ℂ) :
    CRHeisenberg n → CRHeisenberg n :=
  fun x ↦ ⟨WithLp.toLp 2 (fun j ↦ u j * x.horiz j), x.vert⟩

private lemma euclidCoords_circleRot_linear {n : ℕ} (u : Fin n → ℂ) (hu : ∀ j, ‖u j‖ = 1) :
    ∃ T : EuclideanSpace ℝ (Fin (2 * n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * n + 1)),
      ∀ x : CRHeisenberg n, T (euclidCoords n x) = euclidCoords n (circleRotHeisenberg n u x) := by
  let f : EuclideanSpace ℝ (Fin (2 * n + 1)) → EuclideanSpace ℝ (Fin (2 * n + 1)) :=
    fun v ↦ euclidCoords n (circleRotHeisenberg n u ((euclidCoords n).symm v))
  let finv : EuclideanSpace ℝ (Fin (2 * n + 1)) → EuclideanSpace ℝ (Fin (2 * n + 1)) :=
    fun v ↦ euclidCoords n (circleRotHeisenberg n (fun j ↦ conj (u j)) ((euclidCoords n).symm v))
  have hadd_symm : ∀ (v w : EuclideanSpace ℝ (Fin (2 * n + 1))) (j : Fin n),
      ((euclidCoords n).symm (v + w)).horiz j =
        ((euclidCoords n).symm v).horiz j + ((euclidCoords n).symm w).horiz j := fun v w j ↦ by
    apply Complex.ext <;>
      simp [euclidCoords_symm_apply, coords_symm_horiz]
  have hadd_vert : ∀ v w : EuclideanSpace ℝ (Fin (2 * n + 1)),
      ((euclidCoords n).symm (v + w)).vert =
        ((euclidCoords n).symm v).vert + ((euclidCoords n).symm w).vert := fun v w ↦ by
    simp [euclidCoords_symm_apply, coords_symm_vert]
  have hsmul_symm : ∀ (c : ℝ) (v : EuclideanSpace ℝ (Fin (2 * n + 1))) (j : Fin n),
      ((euclidCoords n).symm (c • v)).horiz j =
        (c : ℂ) * ((euclidCoords n).symm v).horiz j := fun c v j ↦ by
    apply Complex.ext <;>
      simp [euclidCoords_symm_apply, coords_symm_horiz]
  have hsmul_vert : ∀ (c : ℝ) (v : EuclideanSpace ℝ (Fin (2 * n + 1))),
      ((euclidCoords n).symm (c • v)).vert = c * ((euclidCoords n).symm v).vert := fun c v ↦ by
    simp [euclidCoords_symm_apply, coords_symm_vert]
  have hleft : ∀ x : CRHeisenberg n,
      circleRotHeisenberg n (fun j ↦ conj (u j)) (circleRotHeisenberg n u x) = x := fun x ↦ by
    ext j
    · change conj (u j) * (u j * x.horiz j) = x.horiz j
      have hmul : conj (u j) * u j = 1 := by rw [Complex.conj_mul', hu j]; norm_num
      rw [← mul_assoc, hmul, one_mul]
    · rfl
  have hright : ∀ x : CRHeisenberg n,
      circleRotHeisenberg n u (circleRotHeisenberg n (fun j ↦ conj (u j)) x) = x := fun x ↦ by
    ext j
    · change u j * (conj (u j) * x.horiz j) = x.horiz j
      have hmul : u j * conj (u j) = 1 := by rw [Complex.mul_conj', hu j]; norm_num
      rw [← mul_assoc, hmul, one_mul]
    · rfl
  let T : EuclideanSpace ℝ (Fin (2 * n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * n + 1)) :=
    { toFun := f
      invFun := finv
      left_inv := fun v ↦ by
        dsimp only [f, finv]
        rw [(euclidCoords n).symm_apply_apply, hleft, (euclidCoords n).apply_symm_apply]
      right_inv := fun v ↦ by
        dsimp only [f, finv]
        rw [(euclidCoords n).symm_apply_apply, hright, (euclidCoords n).apply_symm_apply]
      map_add' := fun v w ↦ by
        dsimp only [f]
        ext i
        rw [PiLp.add_apply, euclidCoords_apply, euclidCoords_apply, euclidCoords_apply]
        generalize h : (coordIdxEquiv n).symm i = idx
        have hi := (Equiv.symm_apply_eq _).mp h; subst hi
        rcases idx with (j | j) | u0
        · simp only [coords_re, circleRotHeisenberg, hadd_symm, mul_add, Complex.add_re]
        · simp only [coords_im, circleRotHeisenberg, hadd_symm, mul_add, Complex.add_im]
        · cases u0
          simp only [coords_vert, circleRotHeisenberg, hadd_vert]
      map_smul' := fun c v ↦ by
        dsimp only [f]
        ext i
        rw [PiLp.smul_apply, smul_eq_mul, euclidCoords_apply, euclidCoords_apply]
        generalize h : (coordIdxEquiv n).symm i = idx
        have hi := (Equiv.symm_apply_eq _).mp h; subst hi
        rcases idx with (j | j) | u0
        · simp only [coords_re, circleRotHeisenberg, hsmul_symm, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, RingHom.id_apply]
          ring
        · simp only [coords_im, circleRotHeisenberg, hsmul_symm, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, RingHom.id_apply]
          ring
        · cases u0
          simp only [coords_vert, circleRotHeisenberg, hsmul_vert, RingHom.id_apply]
      norm_map' := fun v ↦ by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        change ‖f v‖ ^ 2 = ‖v‖ ^ 2
        dsimp only [f]
        rw [norm_euclidCoords_sq]
        conv_rhs => rw [← (euclidCoords n).apply_symm_apply v, norm_euclidCoords_sq]
        congr 1
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change ‖u j * ((euclidCoords n).symm v).horiz j‖ ^ 2 =
          ‖((euclidCoords n).symm v).horiz j‖ ^ 2
        rw [norm_mul, hu j, one_mul] }
  refine ⟨T, fun x ↦ ?_⟩
  change f (euclidCoords n x) = euclidCoords n (circleRotHeisenberg n u x)
  dsimp only [f]
  rw [(euclidCoords n).symm_apply_apply]

private lemma measurePreserving_circleRotHeisenberg {n : ℕ} (u : Fin n → ℂ)
    (hu : ∀ j, ‖u j‖ = 1) :
    MeasurePreserving (circleRotHeisenberg n u)
      (HomogeneousGroup.haarMeasure (CRHeisenberg n))
      (HomogeneousGroup.haarMeasure (CRHeisenberg n)) := by
  obtain ⟨T, hT⟩ := euclidCoords_circleRot_linear u hu
  have hcomp : circleRotHeisenberg n u ∘ (euclidCoords n).symm = (euclidCoords n).symm ∘ T := by
    funext v
    dsimp only [Function.comp_apply]
    rw [← (euclidCoords n).symm_apply_apply (circleRotHeisenberg n u ((euclidCoords n).symm v)),
      ← hT, (euclidCoords n).apply_symm_apply]
  have hcont : Continuous (circleRotHeisenberg n u) := by
    have hfun : circleRotHeisenberg n u = (euclidCoords n).symm ∘ T ∘ euclidCoords n := by
      funext x
      dsimp only [Function.comp_apply]
      rw [← (euclidCoords n).symm_apply_apply (circleRotHeisenberg n u x), ← hT]
    rw [hfun]
    exact (euclidCoords n).symm.continuous.comp (T.continuous.comp (euclidCoords n).continuous)
  refine ⟨hcont.measurable, ?_⟩
  rw [← map_euclidCoords_symm_volume n,
    Measure.map_map hcont.measurable (euclidCoords n).symm.continuous.measurable,
    hcomp, ← Measure.map_map (euclidCoords n).symm.continuous.measurable T.continuous.measurable,
    T.measurePreserving.map_eq]

/-- A Haar-integrable function invariant under coordinatewise $U(1)^n$ horizontal rotations has
diagonal Bargmann–Fock Fourier transform in the monomial basis `bargmannBasis lam hlam n`. -/
theorem heisenbergFourierTransform_apply_basis_diag_of_circleInvariant {lam : ℝ} (hlam : lam ≠ 0)
    {n : ℕ} {g : CRHeisenberg n → ℂ}
    (hg : Integrable g (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    (hinv : ∀ (u : Fin n → ℂ) (_ : ∀ j, ‖u j‖ = 1) (z : EuclideanSpace ℂ (Fin n)) (t : ℝ),
      g ⟨WithLp.toLp 2 (fun j ↦ u j * z j), t⟩ = g ⟨z, t⟩)
    (α : Fin n → ℕ) :
    heisenbergFourierTransform lam n g (bargmannBasis lam hlam n α) =
      ⟪bargmannBasis lam hlam n α,
        heisenbergFourierTransform lam n g (bargmannBasis lam hlam n α)⟫_ℂ •
          bargmannBasis lam hlam n α := by
  let b := bargmannBasis lam hlam n
  have hcomm : ∀ (u : Fin n → ℂ) (hu : ∀ j, ‖u j‖ = 1),
      (bargmannCircleRotate lam hlam u hu).symm.toLinearIsometry.toContinuousLinearMap ∘L
          heisenbergFourierTransform lam n g ∘L
          (bargmannCircleRotate lam hlam u hu).toLinearIsometry.toContinuousLinearMap =
        heisenbergFourierTransform lam n g := by
    intro u hu
    let U := (bargmannCircleRotate lam hlam u hu).toLinearIsometry.toContinuousLinearMap
    let Uinv := (bargmannCircleRotate lam hlam u hu).symm.toLinearIsometry.toContinuousLinearMap
    apply ContinuousLinearMap.ext
    intro v
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      heisenbergFourierTransform_apply hg (U v), heisenbergFourierTransform_apply hg v,
      ← ContinuousLinearMap.integral_comp_comm Uinv (integrable_smul_bargmannRep' hg (U v))]
    have hmp := measurePreserving_circleRotHeisenberg u hu
    have hg_aesm : AEStronglyMeasurable
        (fun x : CRHeisenberg n ↦ Uinv (g x • bargmannRep lam n x (U v)))
        (HomogeneousGroup.haarMeasure (CRHeisenberg n)) := by
      have := HomogeneousGroup.secondCountableTopology (CRHeisenberg n)
      have hcont : Continuous (fun x : CRHeisenberg n ↦ bargmannRep lam n x (U v)) :=
        (bargmannRep_isStronglyContinuousUnitary lam n).continuous_apply (U v)
      exact Uinv.continuous.comp_aestronglyMeasurable
        (hg.aestronglyMeasurable.smul hcont.aestronglyMeasurable)
    have hint_rot : ∫ x : CRHeisenberg n, Uinv (g (circleRotHeisenberg n u x) •
        bargmannRep lam n (circleRotHeisenberg n u x) (U v))
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) =
        ∫ x : CRHeisenberg n, Uinv (g x • bargmannRep lam n x (U v))
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) := by
      have h := integral_map hmp.measurable.aemeasurable
        (f := fun x : CRHeisenberg n ↦ Uinv (g x • bargmannRep lam n x (U v)))
        (by rw [hmp.map_eq]; exact hg_aesm)
      rw [hmp.map_eq] at h
      exact h.symm
    rw [← hint_rot]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [map_smul, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply]
    dsimp only [U, Uinv, circleRotHeisenberg]
    rw [ContinuousLinearMap.comp_assoc, bargmannCircleRotate_intertwine hlam u hu x]
    exact congrArg (· • bargmannRep lam n x v) (hinv u hu x.horiz x.vert)
  have horth : ∀ β : Fin n → ℕ, β ≠ α →
      ⟪b β, heisenbergFourierTransform lam n g (b α)⟫_ℂ = 0 := fun β hβα ↦ by
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, β j₀ ≠ α j₀ := by
      by_contra h
      push Not at h
      exact hβα (funext h)
    let k : ℕ := Int.natAbs ((β j₀ : ℤ) - (α j₀ : ℤ))
    have hk_pos : 0 < k := Int.natAbs_pos.mpr (sub_ne_zero.mpr (Int.ofNat_injective.ne hj₀))
    let c : ℂ := Complex.exp (Complex.I * ((Real.pi / (k : ℝ) : ℝ) : ℂ))
    have hc_norm : ‖c‖ = 1 := by
      dsimp [c]
      rw [Complex.norm_exp]
      simp [Complex.mul_re]
    let u : Fin n → ℂ := fun j ↦ if j = j₀ then c else 1
    have hu : ∀ j, ‖u j‖ = 1 := fun j ↦ by
      by_cases h : j = j₀ <;> simp [u, h, hc_norm]
    let cβ : ℂ := ∏ j : Fin n, (if 0 < lam then u j else conj (u j)) ^ β j
    let cα : ℂ := ∏ j : Fin n, (if 0 < lam then u j else conj (u j)) ^ α j
    have hcβ_eq : cβ = (if 0 < lam then c else conj c) ^ β j₀ := by
      dsimp [cβ]
      rw [Finset.prod_eq_single j₀]
      · simp [u]
      · intro j _ hj; simp [u, hj]
      · intro hnot; exact (hnot (Finset.mem_univ j₀)).elim
    have hcα_eq : cα = (if 0 < lam then c else conj c) ^ α j₀ := by
      dsimp [cα]
      rw [Finset.prod_eq_single j₀]
      · simp [u]
      · intro j _ hj; simp [u, hj]
      · intro hnot; exact (hnot (Finset.mem_univ j₀)).elim
    have hpow_ne : cβ ≠ cα := by
      intro heq
      rw [hcβ_eq, hcα_eq] at heq
      let ω : ℂ := if 0 < lam then c else conj c
      have hω_norm : ‖ω‖ = 1 := by by_cases h : 0 < lam <;> simp [ω, h, hc_norm]
      have hω_ne : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω_norm]; exact one_ne_zero)
      have hω_k : ω ^ k = -1 := by
        have hck : c ^ k = -1 := by
          dsimp [c]
          rw [← Complex.exp_nat_mul]
          have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
          have harg : (k : ℂ) * (Complex.I * ((Real.pi / (k : ℝ) : ℝ) : ℂ)) =
              (Real.pi : ℂ) * Complex.I := by
            push_cast
            field_simp [hk_ne]
          rw [harg, Complex.exp_pi_mul_I]
        by_cases h : 0 < lam
        · simpa [ω, h] using hck
        · simp only [ω, h, ↓reduceIte, ← map_pow, hck, map_neg, map_one]
      have hpow_1 : ω ^ k = 1 := by
        rcases lt_or_gt_of_ne hj₀ with hlt | hgt
        · have hk_eq : α j₀ = β j₀ + k := by
            have hk_sub : (k : ℤ) = (α j₀ : ℤ) - (β j₀ : ℤ) := by
              dsimp [k]
              rw [← Int.abs_eq_natAbs, abs_of_nonpos (sub_nonpos.mpr (Int.ofNat_le.mpr hlt.le))]
              ring
            omega
          have heq' : ω ^ β j₀ * 1 = ω ^ β j₀ * ω ^ k := by
            rw [mul_one, ← pow_add, ← hk_eq]
            exact heq
          exact (mul_left_cancel₀ (pow_ne_zero _ hω_ne) heq').symm
        · have hk_eq : β j₀ = α j₀ + k := by
            have hk_sub : (k : ℤ) = (β j₀ : ℤ) - (α j₀ : ℤ) := by
              dsimp [k]
              rw [← Int.abs_eq_natAbs, abs_of_nonneg (sub_nonneg.mpr (Int.ofNat_le.mpr hgt.le))]
            omega
          have heq' : ω ^ α j₀ * ω ^ k = ω ^ α j₀ * 1 := by
            rw [mul_one, ← pow_add, ← hk_eq]
            exact heq
          exact mul_left_cancel₀ (pow_ne_zero _ hω_ne) heq'
      rw [hω_k] at hpow_1
      norm_num at hpow_1
    have hcβ_norm : ‖cβ‖ = 1 := by
      dsimp [cβ]
      rw [norm_prod]
      refine Finset.prod_eq_one fun j _ ↦ ?_
      rw [norm_pow]
      have h1 : ‖if 0 < lam then u j else conj (u j)‖ = 1 := by
        by_cases h : 0 < lam <;> simp [h, hu j]
      rw [h1, one_pow]
    have hrot : ⟪b β, heisenbergFourierTransform lam n g (b α)⟫_ℂ =
        (conj cβ * cα) * ⟪b β, heisenbergFourierTransform lam n g (b α)⟫_ℂ := by
      let U := bargmannCircleRotate lam hlam u hu
      have hU_eq := congrArg (fun T ↦ ⟪b β, T (b α)⟫_ℂ) (hcomm u hu)
      dsimp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry] at hU_eq
      have hsymm_inner : ∀ w : bargmannSpace lam n,
          ⟪b β, U.symm w⟫_ℂ = ⟪U (b β), w⟫_ℂ := fun w ↦ by
        rw [← U.inner_map_map (b β) (U.symm w), U.apply_symm_apply]
      rw [hsymm_inner] at hU_eq
      change ⟪U (b β), heisenbergFourierTransform lam n g (U (b α))⟫_ℂ = _ at hU_eq
      rw [bargmannCircleRotate_basis, bargmannCircleRotate_basis, inner_smul_left,
        map_smul, inner_smul_right, ← mul_assoc] at hU_eq
      exact hU_eq.symm
    have hfactor_ne : conj cβ * cα - 1 ≠ 0 := by
      intro h0
      have hmul1 : conj cβ * cα = 1 := sub_eq_zero.mp h0
      have hmul_cβ : cβ * conj cβ = 1 := by
        rw [Complex.mul_conj', hcβ_norm]; norm_num
      apply hpow_ne
      calc cβ = cβ * 1 := (mul_one _).symm
        _ = cβ * (conj cβ * cα) := by rw [hmul1]
        _ = (cβ * conj cβ) * cα := by ring
        _ = cα := by rw [hmul_cβ, one_mul]
    have hzero_prod :
        (conj cβ * cα - 1) * ⟪b β, heisenbergFourierTransform lam n g (b α)⟫_ℂ = 0 := by
      linear_combination -hrot
    exact (mul_eq_zero.mp hzero_prod).resolve_left hfactor_ne
  apply b.repr.injective
  ext β
  rw [b.repr_apply_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, b.repr_apply_apply]
  by_cases h : β = α
  · subst h
    change ⟪b β, heisenbergFourierTransform lam n g (b β)⟫_ℂ =
      ⟪b β, heisenbergFourierTransform lam n g (b β)⟫_ℂ * ⟪b β, b β⟫_ℂ
    rw [(orthonormal_iff_ite.mp b.orthonormal β β)]
    simp
  · change ⟪b β, heisenbergFourierTransform lam n g (b α)⟫_ℂ =
      ⟪b α, heisenbergFourierTransform lam n g (b α)⟫_ℂ * ⟪b β, b α⟫_ℂ
    rw [horth β h, b.orthonormal.2 h, mul_zero]

/-- Quantitative Bargmann–Taylor moment estimate for the Fourier transform of a $(p, q, s)$-atom
evaluated on a monomial basis vector `bargmannBasis lam hlam n α`. -/
theorem norm_heisenbergFourierTransform_atom_basis_le {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ}
    (hn : 1 ≤ n) {p : ℝ} {q : ℝ≥0∞} {s : ℤ} {x₀ : CRHeisenberg n} {R : ℝ}
    {a : CRHeisenberg n → ℂ} (ha : IsAtom n p q s x₀ R a) {J : ℕ} (hJ : (J : ℤ) ≤ s)
    (α : Fin n → ℕ) :
    ‖heisenbergFourierTransform lam n a (bargmannBasis lam hlam n α)‖ ≤
      2 ^ (((J + 1 : ℕ) : ℝ) / 2) * bargmannTaylorConst n J *
        (HomogeneousGroup.haarMeasure (CRHeisenberg n)
          (Metric.ball (1 : CRHeisenberg n) 1)).toReal ^ (1 - p⁻¹) *
        R ^ ((homogDim n : ℝ) * (1 - p⁻¹) + (J + 1 : ℕ)) *
        (((2 * ∑ j : Fin n, α j + n : ℕ) : ℝ) * |lam|) ^ (((J + 1 : ℕ) : ℝ) / 2) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let bFun : CRHeisenberg n → ℂ := fun x ↦ a (x₀ * x)
  have hb : IsAtom n p q s (1 : CRHeisenberg n) R bFun := by
    simpa only [inv_mul_cancel, inv_inv] using ha.leftTranslate x₀⁻¹
  let Fα : bargmannSpace lam n := bargmannBasis lam hlam n α
  let v : bargmannSpace lam n := heisenbergFourierTransform lam n bFun Fα
  have hv_norm_eq : ‖v‖ = ‖heisenbergFourierTransform lam n a Fα‖ := by
    have htr : heisenbergFourierTransform lam n bFun =
        bargmannRep lam n x₀⁻¹ ∘L heisenbergFourierTransform lam n a := by
      simpa only [inv_inv] using heisenbergFourierTransform_leftTranslate lam n x₀⁻¹ ha.integrable
    dsimp [v]
    rw [htr, ContinuousLinearMap.comp_apply, norm_bargmannRep_apply]
  rw [← hv_norm_eq]
  let P : CRHeisenberg n → ℂ := fun x ↦ ⟪v, bargmannTaylorVec lam hlam J x α⟫_ℂ
  have hP_mem_J : P ∈ homogPolySubmodule n J :=
    inner_bargmannTaylorVec_mem_homogPolySubmodule hlam J α v
  have hJ_nat : J ≤ s.toNat := by
    have hs_nn : 0 ≤ s := hb.admissible.s_nonneg
    omega
  have hP_mem_s : P ∈ homogPolySubmodule n s.toNat :=
    homogPolySubmodule_mono hJ_nat hP_mem_J
  have hint_P_zero : ∫ x : CRHeisenberg n, bFun x * P x ∂μ = 0 :=
    hb.integral_mul_poly_eq_zero hP_mem_s
  have hint_bPi :
      Integrable (fun x : CRHeisenberg n ↦ bFun x * ⟪v, bargmannRep lam n x Fα⟫_ℂ) μ := by
    have hcont : Continuous (fun x : CRHeisenberg n ↦ ⟪v, bargmannRep lam n x Fα⟫_ℂ) :=
      continuous_const.inner ((bargmannRep_isStronglyContinuousUnitary lam n).continuous_apply Fα)
    refine (hb.integrable.norm.mul_const ‖v‖).mono'
      (hb.aestronglyMeasurable.mul hcont.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (bFun x))
    calc ‖⟪v, bargmannRep lam n x Fα⟫_ℂ‖
        ≤ ‖v‖ * ‖bargmannRep lam n x Fα‖ := norm_inner_le_norm _ _
      _ = ‖v‖ * ‖Fα‖ := by rw [norm_bargmannRep_apply]
      _ = ‖v‖ := by rw [show Fα = bargmannBasis lam hlam n α from rfl,
          (bargmannBasis lam hlam n).orthonormal.1 α, mul_one]
  have hint_bP : Integrable (fun x : CRHeisenberg n ↦ bFun x * P x) μ := by
    obtain ⟨CP, hCP, hbP⟩ := norm_le_of_mem_homogPolySubmodule hP_mem_J
    have hP_cont : Continuous P := continuous_of_mem_homogPolySubmodule hP_mem_J
    refine (hb.integrable.norm.mul_const (CP * (1 + R) ^ J)).mono'
      (hb.aestronglyMeasurable.mul hP_cont.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Metric.ball (1 : CRHeisenberg n) R
    · have hKx : koranyiNorm x < R := by
        simpa [Metric.mem_ball, dist_one_right] using hx
      have h1K : (1 + koranyiNorm x) ^ J ≤ (1 + R) ^ J :=
        pow_le_pow_left₀ (by linarith [koranyiNorm_nonneg x]) (by linarith) J
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (bFun x))
      exact (hbP x).trans (mul_le_mul_of_nonneg_left h1K hCP)
    · rw [hb.eq_zero_of_notMem hx, zero_mul, norm_zero]
      have h1R : 0 ≤ 1 + R := by linarith [hb.radius_pos]
      positivity
  have hinner_eq : ⟪v, v⟫_ℂ =
      ∫ x : CRHeisenberg n,
        bFun x * ⟪v, bargmannRep lam n x Fα - bargmannTaylorVec lam hlam J x α⟫_ℂ ∂μ := by
    have hv_int : v = ∫ x : CRHeisenberg n, bFun x • bargmannRep lam n x Fα ∂μ :=
      heisenbergFourierTransform_apply hb.integrable Fα
    calc ⟪v, v⟫_ℂ
        = ⟪v, ∫ x : CRHeisenberg n, bFun x • bargmannRep lam n x Fα ∂μ⟫_ℂ := by
            rw [← hv_int]
      _ = ∫ x : CRHeisenberg n, ⟪v, bFun x • bargmannRep lam n x Fα⟫_ℂ ∂μ :=
            (integral_inner (integrable_smul_bargmannRep' hb.integrable Fα) v).symm
      _ = ∫ x : CRHeisenberg n, bFun x * ⟪v, bargmannRep lam n x Fα⟫_ℂ ∂μ := by
            refine integral_congr_ae (.of_forall fun x ↦ ?_)
            exact inner_smul_right v (bargmannRep lam n x Fα) (bFun x)
      _ = (∫ x : CRHeisenberg n, bFun x * ⟪v, bargmannRep lam n x Fα⟫_ℂ ∂μ) -
            (∫ x : CRHeisenberg n, bFun x * P x ∂μ) := by rw [hint_P_zero, sub_zero]
      _ = ∫ x : CRHeisenberg n, (bFun x * ⟪v, bargmannRep lam n x Fα⟫_ℂ - bFun x * P x) ∂μ :=
            (integral_sub hint_bPi hint_bP).symm
      _ = ∫ x : CRHeisenberg n,
            bFun x * ⟪v, bargmannRep lam n x Fα - bargmannTaylorVec lam hlam J x α⟫_ℂ ∂μ := by
            refine integral_congr_ae (.of_forall fun x ↦ ?_)
            dsimp only [P]
            rw [inner_sub_right, mul_sub]
  let M : ℝ :=
    2 ^ (((J + 1 : ℕ) : ℝ) / 2) * bargmannTaylorConst n J *
      (μ (Metric.ball (1 : CRHeisenberg n) 1)).toReal ^ (1 - p⁻¹) *
      R ^ ((homogDim n : ℝ) * (1 - p⁻¹) + (J + 1 : ℕ)) *
      (((2 * ∑ j : Fin n, α j + n : ℕ) : ℝ) * |lam|) ^ (((J + 1 : ℕ) : ℝ) / 2)
  have hM_nn : 0 ≤ M := by
    have hK := (bargmannTaylorConst_pos n J).le
    have hR := hb.radius_pos.le
    positivity
  let Tconst : ℝ :=
    2 ^ (((J + 1 : ℕ) : ℝ) / 2) * bargmannTaylorConst n J *
      R ^ (J + 1) *
      (((2 * ∑ j : Fin n, α j + n : ℕ) : ℝ) * |lam|) ^ (((J + 1 : ℕ) : ℝ) / 2)
  have hTconst_nn : 0 ≤ Tconst := by
    have hK := (bargmannTaylorConst_pos n J).le
    have hR := hb.radius_pos.le
    positivity
  have hpt : ∀ x : CRHeisenberg n,
      ‖bFun x * ⟪v, bargmannRep lam n x Fα - bargmannTaylorVec lam hlam J x α⟫_ℂ‖ ≤
        ‖bFun x‖ * (‖v‖ * Tconst) := fun x ↦ by
    by_cases hx : x ∈ Metric.ball (1 : CRHeisenberg n) R
    · have hKx : koranyiNorm x ≤ R := by
        have hlt : dist x (1 : CRHeisenberg n) < R := Metric.mem_ball.mp hx
        rw [dist_one_right] at hlt
        exact hlt.le
      have h4_le : ‖x.horiz‖ ^ 4 + 4 * x.vert ^ 2 ≤ 4 * koranyiNorm x ^ 4 := by
        have h4K : koranyiNorm x ^ 4 = ‖x.horiz‖ ^ 4 + x.vert ^ 2 := by
          rw [show koranyiNorm x ^ 4 = (koranyiNorm x ^ 2) ^ 2 by ring,
            koranyiNorm_def, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
        rw [h4K]
        linarith [pow_nonneg (norm_nonneg x.horiz) 4]
      have hpow_le :
          (‖x.horiz‖ ^ 4 + 4 * x.vert ^ 2) ^ (((J + 1 : ℕ) : ℝ) / 4) ≤
            2 ^ (((J + 1 : ℕ) : ℝ) / 2) * R ^ (J + 1) := by
        have h1 : (‖x.horiz‖ ^ 4 + 4 * x.vert ^ 2) ^ (((J + 1 : ℕ) : ℝ) / 4) ≤
            (4 * koranyiNorm x ^ 4) ^ (((J + 1 : ℕ) : ℝ) / 4) :=
          Real.rpow_le_rpow (by positivity) h4_le (by positivity)
        have h2 : (4 * koranyiNorm x ^ 4) ^ (((J + 1 : ℕ) : ℝ) / 4) =
            2 ^ (((J + 1 : ℕ) : ℝ) / 2) * koranyiNorm x ^ (J + 1) := by
          rw [Real.mul_rpow (by norm_num) (by positivity)]
          congr 1
          · rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
            congr 1; ring
          · have hexp : ((4 : ℕ) : ℝ) * (((J + 1 : ℕ) : ℝ) / 4) = ((J + 1 : ℕ) : ℝ) := by
              norm_num; ring
            rw [← Real.rpow_natCast (koranyiNorm x) 4,
              ← Real.rpow_mul (koranyiNorm_nonneg x), hexp, Real.rpow_natCast]
        have h3 : koranyiNorm x ^ (J + 1) ≤ R ^ (J + 1) :=
          pow_le_pow_left₀ (koranyiNorm_nonneg x) hKx (J + 1)
        exact h1.trans (h2.symm ▸ mul_le_mul_of_nonneg_left h3 (by positivity))
      have hrem := norm_bargmannRep_sub_bargmannTaylorVec_le hlam hn J x α
      have hrem' : ‖bargmannRep lam n x Fα - bargmannTaylorVec lam hlam J x α‖ ≤ Tconst := by
        have hK := (bargmannTaylorConst_pos n J).le
        calc ‖bargmannRep lam n x Fα - bargmannTaylorVec lam hlam J x α‖
            ≤ bargmannTaylorConst n J *
                (((2 * ∑ j : Fin n, α j + n : ℕ) : ℝ) * |lam|) ^ (((J + 1 : ℕ) : ℝ) / 2) *
                (‖x.horiz‖ ^ 4 + 4 * x.vert ^ 2) ^ (((J + 1 : ℕ) : ℝ) / 4) := hrem
          _ ≤ bargmannTaylorConst n J *
                (((2 * ∑ j : Fin n, α j + n : ℕ) : ℝ) * |lam|) ^ (((J + 1 : ℕ) : ℝ) / 2) *
                (2 ^ (((J + 1 : ℕ) : ℝ) / 2) * R ^ (J + 1)) := by
              exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
          _ = Tconst := by dsimp [Tconst]; ring
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (bFun x))
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hrem' (norm_nonneg v))
    · rw [hb.eq_zero_of_notMem hx, zero_mul, norm_zero]
      positivity
  have hsq_le : ‖v‖ ^ 2 ≤ ‖v‖ * M := by
    have hnorm_sq : ‖v‖ ^ 2 = ‖⟪v, v⟫_ℂ‖ := by
      simp [inner_self_eq_norm_sq_to_K]
    have hcomb_R : R ^ (J + 1) * R ^ ((homogDim n : ℝ) * (1 - p⁻¹)) =
        R ^ ((homogDim n : ℝ) * (1 - p⁻¹) + (J + 1 : ℕ)) := by
      rw [← Real.rpow_natCast R (J + 1), ← Real.rpow_add hb.radius_pos, add_comm]
    calc ‖v‖ ^ 2
        = ‖⟪v, v⟫_ℂ‖ := hnorm_sq
      _ = ‖∫ x : CRHeisenberg n,
            bFun x * ⟪v, bargmannRep lam n x Fα - bargmannTaylorVec lam hlam J x α⟫_ℂ ∂μ‖ := by
          rw [hinner_eq]
      _ ≤ ∫ x : CRHeisenberg n,
            ‖bFun x * ⟪v, bargmannRep lam n x Fα - bargmannTaylorVec lam hlam J x α⟫_ℂ‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x : CRHeisenberg n, ‖bFun x‖ * (‖v‖ * Tconst) ∂μ :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (hb.integrable.norm.mul_const _) (ae_of_all _ hpt)
      _ = (∫ x : CRHeisenberg n, ‖bFun x‖ ∂μ) * (‖v‖ * Tconst) :=
          integral_mul_const _ _
      _ ≤ ((μ (Metric.ball (1 : CRHeisenberg n) 1)).toReal ^ (1 - p⁻¹) *
            R ^ ((homogDim n : ℝ) * (1 - p⁻¹))) * (‖v‖ * Tconst) :=
          mul_le_mul_of_nonneg_right hb.integral_norm_le (mul_nonneg (norm_nonneg v) hTconst_nn)
      _ = ‖v‖ * M := by
          dsimp [M, Tconst]
          rw [← hcomb_R]
          ring
  by_cases hv0 : ‖v‖ = 0
  · exact hv0.le.trans hM_nn
  · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
    rw [pow_two] at hsq_le
    exact le_of_mul_le_mul_left hsq_le hv_pos

/-- Concrete non-vacuity witness for `norm_heisenbergFourierTransform_atom_basis_le` using
`CRHeisenberg.simpleStepAtom 1` and `J = 0`. -/
theorem simpleStepAtom_fourierTransform_basis_le {lam : ℝ} (hlam : lam ≠ 0)
    (α : Fin 1 → ℕ) :
    ‖heisenbergFourierTransform lam 1 (simpleStepAtom 1) (bargmannBasis lam hlam 1 α)‖ ≤
      2 ^ ((1 : ℝ) / 2) * bargmannTaylorConst 1 0 *
        (((2 * ∑ j : Fin 1, α j + 1 : ℕ) : ℝ) * |lam|) ^ ((1 : ℝ) / 2) := by
  have h := norm_heisenbergFourierTransform_atom_basis_le hlam (n := 1) le_rfl
    (isAtom_simpleStepAtom 1) (J := 0) le_rfl α
  simpa using h

end CircleRotationAndAtom

end PaperLib.CRHeisenberg
