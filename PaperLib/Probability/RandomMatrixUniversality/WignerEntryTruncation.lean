module
public import PaperLib.Probability.RandomMatrixUniversality.StochasticDomination
public import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
public import TauCeti.Probability.Moments.SubGaussian.Matrix
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Moments
/-!
# Entry Truncation, Variance Normalization, and Sub-Gaussian Wigner--GUE Interpolation
Under standard Lean axioms, entry-level truncation, recentering, variance normalization,
high-probability
operator-norm/Weyl closeness, and continuous Wigner--GUE interpolation with sub-Gaussian
`ℓ²` operator-norm tails for complex Hermitian standard Wigner ensembles.
-/
public section
noncomputable section
open Complex Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Matrix NNReal
namespace ProbabilityTheory
/-! ### Real coordinates of complex Hermitian matrices -/
section RealCoords
variable {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) (x : Fin N × Fin N → ℝ)
/-- Real coordinates of a complex `N × N` matrix (`re` on/above diag, `im` below). -/
def wignerRealCoord (p : Fin N × Fin N) : ℝ :=
  if p.1 = p.2 then (A p.1 p.1).re else if p.1 < p.2 then (A p.1 p.2).re else (A p.2 p.1).im

/-- Definitional expansion of `ProbabilityTheory.wignerRealCoord`. -/
theorem wignerRealCoord_def (p : Fin N × Fin N) : wignerRealCoord A p =
    if p.1 = p.2 then (A p.1 p.1).re else if p.1 < p.2 then (A p.1 p.2).re
    else (A p.2 p.1).im := (rfl)

/-- On the diagonal, `wignerRealCoord A (i, i)` is `(A i i).re`. -/
@[simp] theorem wignerRealCoord_diag (i : Fin N) :
    wignerRealCoord A (i, i) = (A i i).re := by simp [wignerRealCoord_def]

/-- Strictly above the diagonal, `wignerRealCoord A (i, j)` is `(A i j).re`. -/
@[simp] theorem wignerRealCoord_of_lt {i j : Fin N} (h : i < j) :
    wignerRealCoord A (i, j) = (A i j).re := by simp [wignerRealCoord_def, h.ne, h]

/-- Strictly below the diagonal, `wignerRealCoord A (i, j)` is `(A j i).im`. -/
@[simp] theorem wignerRealCoord_of_gt {i j : Fin N} (h : j < i) :
    wignerRealCoord A (i, j) = (A j i).im := by simp [wignerRealCoord_def, h.ne', h.not_gt]

/-- Additivity of `ProbabilityTheory.wignerRealCoord`. -/
@[simp] theorem wignerRealCoord_add (p : Fin N × Fin N) :
    wignerRealCoord (A + B) p = wignerRealCoord A p + wignerRealCoord B p := by
  simp only [wignerRealCoord_def]; split_ifs <;> simp

/-- Subtractivity of `ProbabilityTheory.wignerRealCoord`. -/
@[simp] theorem wignerRealCoord_sub (p : Fin N × Fin N) :
    wignerRealCoord (A - B) p = wignerRealCoord A p - wignerRealCoord B p := by
  simp only [wignerRealCoord_def]; split_ifs <;> simp

/-- Real scalar homogeneity of `ProbabilityTheory.wignerRealCoord`. -/
theorem wignerRealCoord_real_smul (c : ℝ) (p : Fin N × Fin N) :
    wignerRealCoord ((c : ℂ) • A) p = c * wignerRealCoord A p := by
  simp only [wignerRealCoord_def]; split_ifs <;> simp

/-- Reconstruct a complex Hermitian `N × N` matrix from its `N²` real coordinates. -/
def hermitianOfRealCoord : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ if i = j then (x (i, i) : ℂ)
    else if i < j then (x (i, j) : ℂ) + Complex.I * (x (j, i) : ℂ)
    else (x (j, i) : ℂ) - Complex.I * (x (i, j) : ℂ)

/-- Definitional expansion of `ProbabilityTheory.hermitianOfRealCoord`. -/
theorem hermitianOfRealCoord_def (i j : Fin N) : hermitianOfRealCoord x i j =
    if i = j then (x (i, i) : ℂ)
    else if i < j then (x (i, j) : ℂ) + Complex.I * (x (j, i) : ℂ)
    else (x (j, i) : ℂ) - Complex.I * (x (i, j) : ℂ) := (rfl)

/-- Diagonal entry of `ProbabilityTheory.hermitianOfRealCoord`. -/
@[simp] theorem hermitianOfRealCoord_diag (i : Fin N) :
    hermitianOfRealCoord x i i = (x (i, i) : ℂ) := by simp [hermitianOfRealCoord_def]

/-- Strictly upper-triangular entry of `ProbabilityTheory.hermitianOfRealCoord`. -/
@[simp] theorem hermitianOfRealCoord_of_lt {i j : Fin N} (h : i < j) :
    hermitianOfRealCoord x i j = (x (i, j) : ℂ) + Complex.I * (x (j, i) : ℂ) := by
  simp [hermitianOfRealCoord_def, h.ne, h]

/-- Strictly lower-triangular entry of `ProbabilityTheory.hermitianOfRealCoord`. -/
@[simp] theorem hermitianOfRealCoord_of_gt {i j : Fin N} (h : j < i) :
    hermitianOfRealCoord x i j = (x (j, i) : ℂ) - Complex.I * (x (i, j) : ℂ) := by
  simp [hermitianOfRealCoord_def, h.ne', h.not_gt]

/-- Every matrix reconstructed by `ProbabilityTheory.hermitianOfRealCoord` is Hermitian. -/
theorem isHermitian_hermitianOfRealCoord : (hermitianOfRealCoord x).IsHermitian := by
  ext i j; rw [Matrix.conjTranspose_apply]; rcases lt_trichotomy i j with h | rfl | h
  · rw [hermitianOfRealCoord_of_gt x h, hermitianOfRealCoord_of_lt x h]; simp [sub_eq_add_neg]
  · simp
  · rw [hermitianOfRealCoord_of_lt x h, hermitianOfRealCoord_of_gt x h]; simp [sub_eq_add_neg]

/-- `wignerRealCoord` is a left inverse to `hermitianOfRealCoord`. -/
@[simp] theorem wignerRealCoord_hermitianOfRealCoord (p : Fin N × Fin N) :
    wignerRealCoord (hermitianOfRealCoord x) p = x p := by
  rcases p with ⟨i, j⟩; rcases lt_trichotomy i j with h | rfl | h <;> simp [*]

/-- `hermitianOfRealCoord` recovers every Hermitian matrix from its real coordinates. -/
theorem hermitianOfRealCoord_wignerRealCoord {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) :
    hermitianOfRealCoord (wignerRealCoord A) = A := by
  ext i j; rcases lt_trichotomy i j with hij | rfl | hji
  · rw [hermitianOfRealCoord_of_lt _ hij, wignerRealCoord_of_lt _ hij,
      wignerRealCoord_of_gt _ hij, mul_comm Complex.I]; exact Complex.re_add_im (A i j)
  · have h := congr_arg Complex.im (congr_fun (congr_fun hA i) i)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
    have him : (A i i).im = 0 := by linarith
    rw [hermitianOfRealCoord_diag, wignerRealCoord_diag]; apply Complex.ext <;> simp [him]
  · have hconj : A i j = star (A j i) := by
      simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hA i) j).symm
    rw [hermitianOfRealCoord_of_gt _ hji, wignerRealCoord_of_lt _ hji,
      wignerRealCoord_of_gt _ hji, hconj]; apply Complex.ext <;> simp

/-- Exact coordinate formula for the GUE (`β = 2`). -/
theorem wignerRealCoord_gaussianEnsemble_two (N : ℕ) (g : Fin N × Fin N → ℝ) (p : Fin N × Fin N) :
    wignerRealCoord (gaussianEnsemble 2 N g) p =
      (if p.1 = p.2 then (Real.sqrt N)⁻¹ else (Real.sqrt (2 * (N : ℝ)))⁻¹) * g p := by
  rcases p with ⟨i, j⟩; have h2 : (2 : ℕ) ≠ 1 := by decide
  have hsqrt : (Real.sqrt N)⁻¹ / Real.sqrt 2 = (Real.sqrt (2 * (N : ℝ)))⁻¹ := by
    rw [Real.sqrt_mul zero_le_two, mul_inv, div_eq_mul_inv, mul_comm]
  have hsplit (a b : ℝ) : ((Real.sqrt N)⁻¹ : ℂ) *
      (((a : ℂ) + Complex.I * (b : ℂ)) / (Real.sqrt 2 : ℝ)) =
      (((Real.sqrt N)⁻¹ / Real.sqrt 2 * a : ℝ) : ℂ) +
        Complex.I * (((Real.sqrt N)⁻¹ / Real.sqrt 2 * b : ℝ) : ℂ) := by push_cast; ring
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [wignerRealCoord_of_lt _ hij, ite_eq_right hij.ne,
      gaussianEnsemble_apply_of_lt_of_ne_one g h2 hij, hsplit, ← hsqrt]
    simp only [Complex.add_re, Complex.mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring
  · rw [wignerRealCoord_diag, ite_eq_left rfl, gaussianEnsemble_apply_self_of_ne_one g h2 i,
      ← Complex.ofReal_inv]; simp only [Complex.mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  · rw [wignerRealCoord_of_gt _ hji, ite_eq_right hji.ne',
      gaussianEnsemble_apply_of_lt_of_ne_one g h2 hji, hsplit, ← hsqrt]
    simp only [Complex.add_im, Complex.mul_im, ofReal_re, ofReal_im, I_re, I_im, zero_mul, one_mul,
      zero_add]

/-- Each real coordinate of a Hermitian matrix is bounded by the corresponding entry norm. -/
theorem abs_wignerRealCoord_le_norm_of_isHermitian {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (p : Fin N × Fin N) : |wignerRealCoord A p| ≤ ‖A p.1 p.2‖ := by
  rcases p with ⟨i, j⟩; rcases lt_trichotomy i j with hij | rfl | hji
  · rw [wignerRealCoord_of_lt _ hij]; exact Complex.abs_re_le_norm (A i j)
  · rw [wignerRealCoord_diag]; exact Complex.abs_re_le_norm (A i i)
  · have hnorm : ‖A j i‖ = ‖A i j‖ := by
      have h := congr_fun (congr_fun hA i) j
      rw [Matrix.conjTranspose_apply] at h; rw [← h, norm_star]
    rw [wignerRealCoord_of_gt _ hji, ← hnorm]; exact Complex.abs_im_le_norm (A j i)

/-- Entrywise norm bound for `hermitianOfRealCoord` in terms of its real coordinates. -/
theorem norm_hermitianOfRealCoord_le (i j : Fin N) :
    ‖hermitianOfRealCoord x i j‖ ≤ if i = j then |x (i, i)| else |x (i, j)| + |x (j, i)| := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [hermitianOfRealCoord_of_lt x hij, ite_eq_right hij.ne]
    exact (norm_add_le _ _).trans_eq (by simp)
  · simp
  · rw [hermitianOfRealCoord_of_gt x hji, ite_eq_right hji.ne']
    exact (norm_sub_le _ _).trans_eq (by simp [add_comm])
end RealCoords
section CoordMeas
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
/-- Entrywise measurability of `H` implies measurability of each real coordinate. -/
theorem measurable_wignerRealCoord_apply {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j) (p : Fin N × Fin N) :
    Measurable fun ω ↦ wignerRealCoord (H ω) p := by
  rcases p with ⟨i, j⟩; rcases lt_trichotomy i j with hij | rfl | hji
  · simp_rw [wignerRealCoord_of_lt _ hij]; exact Complex.measurable_re.comp (hmeas i j)
  · simp_rw [wignerRealCoord_diag]; exact Complex.measurable_re.comp (hmeas i i)
  · simp_rw [wignerRealCoord_of_gt _ hji]; exact Complex.measurable_im.comp (hmeas j i)

/-- Measurability of all coordinates implies entrywise measurability of `hermitianOfRealCoord`. -/
theorem measurable_hermitianOfRealCoord_apply {X : Fin N × Fin N → Ω → ℝ}
    (hmeas : ∀ p : Fin N × Fin N, Measurable (X p)) (i j : Fin N) :
    Measurable fun ω ↦ hermitianOfRealCoord (fun p ↦ X p ω) i j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp_rw [hermitianOfRealCoord_of_lt _ hij]; fun_prop
  · simp_rw [hermitianOfRealCoord_diag]; fun_prop
  · simp_rw [hermitianOfRealCoord_of_gt _ hji]; fun_prop

/-- Measurability of all coordinates implies measurability of `hermitianOfRealCoord`. -/
theorem measurable_hermitianOfRealCoord {X : Fin N × Fin N → Ω → ℝ}
    (hmeas : ∀ p : Fin N × Fin N, Measurable (X p)) :
    Measurable fun ω ↦ hermitianOfRealCoord (fun p ↦ X p ω) :=
  Matrix.measurable_iff.mpr fun i j ↦ measurable_hermitianOfRealCoord_apply hmeas i j

/-! ### Mutual independence and second-moment identities for real coordinates -/

private def coordPairBlock (u : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) : Finset (Fin N × Fin N) :=
  if u.1.1 = u.1.2 then {u.1} else {u.1, (u.1.2, u.1.1)}

private lemma mem_coordPairBlock_iff (u : {ij : Fin N × Fin N // ij.1 ≤ ij.2})
    (p : Fin N × Fin N) : p ∈ coordPairBlock u ↔ p = u.1 ∨ p = (u.1.2, u.1.1) := by
  unfold coordPairBlock; split_ifs with h
  · simp [show (u.1.2, u.1.1) = u.1 from Prod.ext h.symm h]
  · simp

private lemma pairwise_disjoint_coordPairBlock :
    Pairwise (Disjoint on (coordPairBlock (N := N))) := by
  rintro ⟨⟨i, j⟩, hij⟩ ⟨⟨a, b⟩, hab⟩ hne
  rw [Function.onFun, Finset.disjoint_left]; intro p hpu hpv
  rw [mem_coordPairBlock_iff] at hpu hpv; apply hne; apply Subtype.ext
  dsimp only at hij hab hpu hpv ⊢
  rcases hpu with rfl | rfl <;> rcases hpv with h | h <;> rcases Prod.mk.inj h with ⟨h1, h2⟩
  · exact Prod.ext h1 h2
  · have : i = j := le_antisymm hij (by rw [h1, h2]; exact hab); subst this; exact Prod.ext h2 h1
  · have : i = j := le_antisymm hij (by rw [h1, h2]; exact hab); subst this; exact Prod.ext h1 h2
  · exact Prod.ext h2 h1

private lemma biUnion_coordPairBlock_eq_univ :
    (Finset.univ : Finset {ij : Fin N × Fin N // ij.1 ≤ ij.2}).biUnion coordPairBlock =
      Finset.univ := by
  ext ⟨i, j⟩; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true,
    mem_coordPairBlock_iff]
  rcases le_total i j with hij | hji
  · exact ⟨⟨(i, j), hij⟩, Or.inl rfl⟩
  · exact ⟨⟨(j, i), hji⟩, Or.inr rfl⟩
section WignerCoords
variable {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} {c₂ : ℝ}
/-- The `N²` real coordinates of a complex Hermitian standard Wigner matrix are independent. -/
theorem iIndepFun_wignerRealCoord [IsProbabilityMeasure P] (hW : IsStandardWignerMatrix H P c₂)
    (hsym : IsComplexHermitianEnsemble H P) :
    iIndepFun (fun p : Fin N × Fin N ↦ fun ω ↦ wignerRealCoord (H ω) p) P := by
  rcases (isAsymptoticWignerMatrix_def H P 1 c₂ c₂).mp ((isStandardWignerMatrix_def H P c₂).mp hW).1
    with ⟨_, _, _, _, hmeas, hind, _, _, _, _, _⟩
  let X : Fin N × Fin N → Ω → ℝ := fun p ω ↦ wignerRealCoord (H ω) p
  have hXm : ∀ p, Measurable (X p) := fun p ↦ measurable_wignerRealCoord_apply hmeas p
  refine (iIndepFun_iff_map_fun_eq_pi_map (fun p ↦ (hXm p).aemeasurable)).mpr
    (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (Measurable.of_eval hXm) (MeasurableSet.univ_pi hs),
    show (fun ω p ↦ X p ω) ⁻¹' Set.univ.pi s = ⋂ p : Fin N × Fin N, X p ⁻¹' s p by ext ω; simp]
  let t : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Set ℂ := fun u ↦
    if u.1.1 = u.1.2 then Complex.re ⁻¹' s (u.1.1, u.1.1)
    else (Complex.re ⁻¹' s u.1) ∩ (Complex.im ⁻¹' s (u.1.2, u.1.1))
  have hinter : (⋂ p : Fin N × Fin N, X p ⁻¹' s p) =
      ⋂ u : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, (fun ω ↦ H ω u.1.1 u.1.2) ⁻¹' t u := by
    ext ω; simp only [mem_iInter, mem_preimage]
    refine ⟨fun hω ⟨⟨i, j⟩, hij⟩ ↦ ?_, fun hω ⟨i, j⟩ ↦ ?_⟩
    · dsimp only [t]; split_ifs with heq
      · subst heq; simpa [X] using hω (i, i)
      · have hlt : i < j := lt_of_le_of_ne hij heq
        exact ⟨by simpa [X, hlt] using hω (i, j), by simpa [X, hlt] using hω (j, i)⟩
    · rcases lt_trichotomy i j with hij | rfl | hji
      · have hu := hω ⟨(i, j), hij.le⟩; dsimp only [t] at hu; rw [ite_eq_right hij.ne] at hu
        simpa [X, hij] using hu.1
      · have hu := hω ⟨(i, i), le_rfl⟩; dsimp only [t] at hu; rw [ite_eq_left rfl] at hu
        simpa [X] using hu
      · have hu := hω ⟨(j, i), hji.le⟩; dsimp only [t] at hu; rw [ite_eq_right hji.ne] at hu
        simpa [X, hji] using hu.2
  have hind_all := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind) Finset.univ (sets := t)
    fun u _ ↦ by
      dsimp only [t]; split_ifs
      · exact Complex.measurable_re (hs _)
      · exact (Complex.measurable_re (hs _)).inter (Complex.measurable_im (hs _))
  simp only [Finset.mem_univ, iInter_true] at hind_all
  have hmap (p) := Measure.map_apply (μ := P) (hXm p) (hs p)
  rw [hinter, hind_all, show ∏ p : Fin N × Fin N, P.map (X p) (s p) =
      ∏ u : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, ∏ p ∈ coordPairBlock u, P (X p ⁻¹' s p) by
    simp_rw [hmap]; conv_lhs => rw [← biUnion_coordPairBlock_eq_univ (N := N)]
    exact Finset.prod_biUnion fun u _ v _ huv ↦ pairwise_disjoint_coordPairBlock huv]
  refine Finset.prod_congr rfl fun ⟨⟨i, j⟩, hij⟩ _ ↦ ?_
  dsimp only at hij; rcases eq_or_lt_of_le hij with rfl | hlt
  · simp only [t, coordPairBlock, X, ↓reduceIte, Finset.prod_singleton, wignerRealCoord_diag]; rfl
  · rw [show coordPairBlock ⟨(i, j), hij⟩ = {(i, j), (j, i)} by simp [coordPairBlock, hlt.ne],
      Finset.prod_pair (fun h ↦ hlt.ne (Prod.mk.inj h).1)]
    dsimp only [t]; rw [ite_eq_right hlt.ne]
    change P ((fun ω ↦ (H ω i j).re) ⁻¹' s (i, j) ∩ (fun ω ↦ (H ω i j).im) ⁻¹' s (j, i)) = _
    rw [((isComplexHermitianEnsemble_def H P).mp hsym i j hlt).1.measure_inter_preimage_eq_mul
      _ _ (hs (i, j)) (hs (j, i))]; simp [X, hlt]

/-- Every real coordinate of a standard Wigner matrix has mean zero. -/
theorem integral_wignerRealCoord_eq_zero [IsProbabilityMeasure P]
    (hW : IsStandardWignerMatrix H P c₂) (p : Fin N × Fin N) :
    ∫ ω, wignerRealCoord (H ω) p ∂P = 0 := by
  rcases (isAsymptoticWignerMatrix_def H P 1 c₂ c₂).mp ((isStandardWignerMatrix_def H P c₂).mp hW).1
    with ⟨_, _, _, _, _, _, hlp, hmean, _, _, _⟩
  rcases p with ⟨i, j⟩; rcases lt_trichotomy i j with hij | rfl | hji
  · simp_rw [wignerRealCoord_of_lt _ hij]
    simpa [hmean i j] using Complex.reCLM.integral_comp_comm ((hlp i j).integrable one_le_two)
  · simp_rw [wignerRealCoord_diag]
    simpa [hmean i i] using Complex.reCLM.integral_comp_comm ((hlp i i).integrable one_le_two)
  · simp_rw [wignerRealCoord_of_gt _ hji]
    simpa [hmean j i] using Complex.imCLM.integral_comp_comm ((hlp j i).integrable one_le_two)

/-- Off-diagonal real coordinates of a complex Hermitian Wigner matrix have variance `(2N)⁻¹`. -/
theorem integral_sq_wignerRealCoord_offDiag (hW : IsStandardWignerMatrix H P c₂)
    (hsym : IsComplexHermitianEnsemble H P) {p : Fin N × Fin N} (hp : p.1 ≠ p.2) :
    ∫ ω, (wignerRealCoord (H ω) p) ^ 2 ∂P = (2 * (N : ℝ))⁻¹ := by
  rcases (isStandardWignerMatrix_def H P c₂).mp hW with ⟨hA, hoff⟩
  rcases (isAsymptoticWignerMatrix_def H P 1 c₂ c₂).mp hA with ⟨_, _, _, _, _, _, hlp, _, _, _, _⟩
  have hre_im (a b : Fin N) (hab : a < b) :
      ∫ ω, (H ω a b).re ^ 2 ∂P = (2 * (N : ℝ))⁻¹ ∧ ∫ ω, (H ω a b).im ^ 2 ∂P = (2 * (N : ℝ))⁻¹ := by
    have hsum : ∫ ω, (H ω a b).re ^ 2 ∂P + ∫ ω, (H ω a b).im ^ 2 ∂P = (N : ℝ)⁻¹ := by
      rw [← integral_add
        (show Integrable (fun ω ↦ (H ω a b).re ^ 2) P from
          (Complex.reCLM.comp_memLp' (hlp a b)).integrable_sq)
        (show Integrable (fun ω ↦ (H ω a b).im ^ 2) P from
          (Complex.imCLM.comp_memLp' (hlp a b)).integrable_sq)]
      refine (integral_congr_ae (.of_forall fun ω ↦ ?_)).trans (hoff a b hab.ne)
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have heq := ((isComplexHermitianEnsemble_def H P).mp hsym a b hab).2
    rw [mul_inv]; exact ⟨by linarith, by linarith⟩
  rcases p with ⟨i, j⟩; rcases lt_or_gt_of_ne hp with hij | hji
  · simp_rw [wignerRealCoord_of_lt _ hij]; exact (hre_im i j hij).1
  · simp_rw [wignerRealCoord_of_gt _ hji]; exact (hre_im j i hji).2

/-- Every diagonal real coordinate of a standard Wigner matrix has second moment `≤ c₂ / N`. -/
theorem integral_sq_wignerRealCoord_diag_le (hW : IsStandardWignerMatrix H P c₂) (i : Fin N) :
    ∫ ω, (wignerRealCoord (H ω) (i, i)) ^ 2 ∂P ≤ c₂ / (N : ℝ) := by
  rcases (isAsymptoticWignerMatrix_def H P 1 c₂ c₂).mp ((isStandardWignerMatrix_def H P c₂).mp hW).1
    with ⟨_, _, _, _, _, _, hlp, _, _, _, hhi⟩
  simp_rw [wignerRealCoord_diag]
  exact (integral_mono (Complex.reCLM.comp_memLp' (hlp i i)).integrable_sq
    (hlp i i).norm.integrable_sq fun ω ↦ by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2).trans
    (hhi i i)
end WignerCoords
/-! ### Entry truncation, recentering, and off-diagonal variance rescaling -/
section TruncCore
variable (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (τ : ℝ)
/-- Truncated, recentered, and variance-normalized real coordinate `p` at cutoff `N^(-1/2 + τ)`. -/
def truncCoord (p : Fin N × Fin N) (ω : Ω) : ℝ :=
  let raw := fun ω' ↦ if |wignerRealCoord (H ω') p| ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + τ)
    then wignerRealCoord (H ω') p else 0
  let c := fun ω' ↦ raw ω' - ∫ ω'', raw ω'' ∂P
  if p.1 = p.2 then c ω else (Real.sqrt (2 * (N : ℝ) * ∫ ω', c ω' ^ 2 ∂P))⁻¹ * c ω

/-- Definitional expansion of `ProbabilityTheory.truncCoord`. -/
theorem truncCoord_def (p : Fin N × Fin N) (ω : Ω) : truncCoord H P τ p ω =
    let raw := fun ω' ↦ if |wignerRealCoord (H ω') p| ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + τ)
      then wignerRealCoord (H ω') p else 0
    let c := fun ω' ↦ raw ω' - ∫ ω'', raw ω'' ∂P
    if p.1 = p.2 then c ω else (Real.sqrt (2 * (N : ℝ) * ∫ ω', c ω' ^ 2 ∂P))⁻¹ * c ω := (rfl)

/-- Truncated, recentered, and variance-normalized Hermitian Wigner matrix at `N^(-1/2 + τ)`. -/
def truncWignerMatrix (ω : Ω) : Matrix (Fin N) (Fin N) ℂ :=
  hermitianOfRealCoord (fun p ↦ truncCoord H P τ p ω)

/-- Definitional expansion of `ProbabilityTheory.truncWignerMatrix`. -/
theorem truncWignerMatrix_def (ω : Ω) :
    truncWignerMatrix H P τ ω = hermitianOfRealCoord (fun p ↦ truncCoord H P τ p ω) := (rfl)

/-- `ProbabilityTheory.truncWignerMatrix` is pointwise Hermitian. -/
theorem isHermitian_truncWignerMatrix (ω : Ω) : (truncWignerMatrix H P τ ω).IsHermitian :=
  isHermitian_hermitianOfRealCoord _

/-- Real coordinates of `truncWignerMatrix` recover `truncCoord`. -/
@[simp] theorem wignerRealCoord_truncWignerMatrix (ω : Ω) (p : Fin N × Fin N) :
    wignerRealCoord (truncWignerMatrix H P τ ω) p = truncCoord H P τ p ω :=
  wignerRealCoord_hermitianOfRealCoord _ p

private def rawTrunc (p : Fin N × Fin N) (ω : Ω) : ℝ :=
  if |wignerRealCoord (H ω) p| ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + τ) then wignerRealCoord (H ω) p else 0

private def rawTruncMean (p : Fin N × Fin N) : ℝ := ∫ ω, rawTrunc H τ p ω ∂P

private def rawTruncVar (p : Fin N × Fin N) : ℝ :=
  ∫ ω, (rawTrunc H τ p ω - rawTruncMean H P τ p) ^ 2 ∂P

private def truncScale (p : Fin N × Fin N) : ℝ :=
  if p.1 = p.2 then 1 else (Real.sqrt (2 * (N : ℝ) * rawTruncVar H P τ p))⁻¹

private lemma truncCoord_eq_scale_mul (p : Fin N × Fin N) (ω : Ω) :
    truncCoord H P τ p ω = truncScale H P τ p * (rawTrunc H τ p ω - rawTruncMean H P τ p) := by
  rw [truncCoord_def]; dsimp only [truncScale, rawTrunc, rawTruncMean, rawTruncVar]
  split_ifs <;> simp

omit [MeasurableSpace Ω] in
private lemma abs_rawTrunc_le (p : Fin N × Fin N) (ω : Ω) :
    |rawTrunc H τ p ω| ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + τ) := by
  unfold rawTrunc; split_ifs with hle
  exacts [hle, by simpa using Real.rpow_nonneg (Nat.cast_nonneg N) _]
end TruncCore
private def truncCoordMap (L m s x : ℝ) : ℝ := s * ((if |x| ≤ L then x else 0) - m)

private lemma measurable_truncCoordMap (L m s : ℝ) : Measurable (truncCoordMap L m s) :=
  measurable_const.mul ((Measurable.ite (measurableSet_le continuous_abs.measurable
    measurable_const) measurable_id measurable_const).sub measurable_const)

private lemma integral_sub_mean_sq {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf : Integrable f P) (hf2 : Integrable (fun ω ↦ f ω ^ 2) P) :
    ∫ ω, (f ω - ∫ ω', f ω' ∂P) ^ 2 ∂P = ∫ ω, f ω ^ 2 ∂P - (∫ ω, f ω ∂P) ^ 2 := by
  set m : ℝ := ∫ ω', f ω' ∂P; have hlin := hf.const_mul (2 * m)
  have hsub : Integrable (fun ω ↦ f ω ^ 2 - (2 * m) * f ω) P := hf2.sub hlin
  rw [show (fun ω ↦ (f ω - m) ^ 2) = fun ω ↦ (f ω ^ 2 - (2 * m) * f ω) + m ^ 2 from
      funext fun _ ↦ by ring, integral_add hsub (integrable_const _),
    integral_sub hf2 hlin, integral_const_mul, integral_const, probReal_univ (μ := P),
    one_smul]; ring
section TruncProps
variable {H : Ω → Matrix (Fin N) (Fin N) ℂ}
/-- Each truncated coordinate is measurable whenever `H` is entrywise measurable. -/
theorem measurable_truncCoord (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j)
    (P : Measure Ω) (τ : ℝ) (p : Fin N × Fin N) : Measurable (truncCoord H P τ p) := by
  rw [show truncCoord H P τ p = (truncCoordMap ((N : ℝ) ^ (-(1 / 2 : ℝ) + τ))
    (rawTruncMean H P τ p) (truncScale H P τ p)) ∘ (fun ω ↦ wignerRealCoord (H ω) p) from
    funext fun ω ↦ truncCoord_eq_scale_mul H P τ p ω]
  exact (measurable_truncCoordMap _ _ _).comp (measurable_wignerRealCoord_apply hmeas p)

/-- Each entry of `truncWignerMatrix` is measurable whenever `H` is entrywise measurable. -/
theorem measurable_truncWignerMatrix_apply (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j)
    (P : Measure Ω) (τ : ℝ) (i j : Fin N) : Measurable fun ω ↦ truncWignerMatrix H P τ ω i j :=
  measurable_hermitianOfRealCoord_apply (fun p ↦ measurable_truncCoord hmeas P τ p) i j

/-- `truncWignerMatrix` is matrix-valued measurable whenever `H` is entrywise measurable. -/
theorem measurable_truncWignerMatrix (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j)
    (P : Measure Ω) (τ : ℝ) : Measurable (truncWignerMatrix H P τ) :=
  measurable_hermitianOfRealCoord (fun p ↦ measurable_truncCoord hmeas P τ p)

/-- The `N²` real coordinates of `truncWignerMatrix` are mutually independent. -/
theorem iIndepFun_wignerRealCoord_truncWignerMatrix {P : Measure Ω} [IsProbabilityMeasure P]
    {c₂ : ℝ} (hW : IsStandardWignerMatrix H P c₂) (hsym : IsComplexHermitianEnsemble H P) (τ : ℝ) :
    iIndepFun (fun p : Fin N × Fin N ↦ fun ω ↦ wignerRealCoord (truncWignerMatrix H P τ ω) p) P :=
  by simp_rw [wignerRealCoord_truncWignerMatrix]
     exact ((iIndepFun_wignerRealCoord hW hsym).comp (fun p ↦ truncCoordMap
         ((N : ℝ) ^ (-(1 / 2 : ℝ) + τ)) (rawTruncMean H P τ p) (truncScale H P τ p))
       (fun p ↦ measurable_truncCoordMap _ _ _)).congr fun p ↦ .of_forall fun ω ↦
         (truncCoord_eq_scale_mul H P τ p ω).symm

private lemma integrable_rawTrunc {P : Measure Ω} [IsProbabilityMeasure P]
    (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j) (τ : ℝ) (p : Fin N × Fin N) :
    Integrable (rawTrunc H τ p) P :=
  Integrable.of_bound (Measurable.ite (measurableSet_le (continuous_abs.measurable.comp
      (measurable_wignerRealCoord_apply hmeas p)) measurable_const)
      (measurable_wignerRealCoord_apply hmeas p) measurable_const).aestronglyMeasurable
    ((N : ℝ) ^ (-(1 / 2 : ℝ) + τ))
    (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_rawTrunc_le H τ p ω)

/-- Every real coordinate of `truncWignerMatrix` has exact mean zero. -/
theorem integral_wignerRealCoord_truncWignerMatrix {P : Measure Ω} [IsProbabilityMeasure P]
    (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j) (τ : ℝ) (p : Fin N × Fin N) :
    ∫ ω, wignerRealCoord (truncWignerMatrix H P τ ω) p ∂P = 0 := by
  simp_rw [wignerRealCoord_truncWignerMatrix, truncCoord_eq_scale_mul]
  rw [integral_const_mul, integral_sub (integrable_rawTrunc (P := P) hmeas τ p)
    (integrable_const _), integral_const, probReal_univ (μ := P), one_smul]; simp [rawTruncMean]

/-- Every diagonal real coordinate of `truncWignerMatrix` has variance at most `c₂ / N`. -/
theorem integral_sq_diag_truncWignerMatrix_le {P : Measure Ω} [IsProbabilityMeasure P] {c₂ : ℝ}
    (hW : IsStandardWignerMatrix H P c₂) (τ : ℝ) (i : Fin N) :
    ∫ ω, (wignerRealCoord (truncWignerMatrix H P τ ω) (i, i)) ^ 2 ∂P ≤ c₂ / (N : ℝ) := by
  rcases (isAsymptoticWignerMatrix_def H P 1 c₂ c₂).mp ((isStandardWignerMatrix_def H P c₂).mp hW).1
    with ⟨_, _, _, _, hmeas, _, hlp, _, _, _, _⟩
  have hraw := integrable_rawTrunc (P := P) hmeas τ (i, i)
  have hraw2 : Integrable (fun ω ↦ rawTrunc H τ (i, i) ω ^ 2) P :=
    Integrable.of_bound (hraw.aestronglyMeasurable.pow 2) (((N : ℝ) ^ (-(1 / 2 : ℝ) + τ)) ^ 2)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_rawTrunc_le H τ (i, i) ω) 2)
  have htr : ∫ ω, (wignerRealCoord (truncWignerMatrix H P τ ω) (i, i)) ^ 2 ∂P =
      ∫ ω, (rawTrunc H τ (i, i) ω - rawTruncMean H P τ (i, i)) ^ 2 ∂P :=
    integral_congr_ae (.of_forall fun ω ↦ by
      dsimp only
      rw [wignerRealCoord_truncWignerMatrix, truncCoord_eq_scale_mul]; simp [truncScale])
  have hmono : ∫ ω, rawTrunc H τ (i, i) ω ^ 2 ∂P ≤ ∫ ω, wignerRealCoord (H ω) (i, i) ^ 2 ∂P :=
    integral_mono hraw2 (by simpa [wignerRealCoord_diag] using
      (Complex.reCLM.comp_memLp' (hlp i i)).integrable_sq) fun ω ↦ by
        unfold rawTrunc; split_ifs <;> simp [sq_nonneg]
  rw [htr, rawTruncMean, integral_sub_mean_sq hraw hraw2]
  linarith [sq_nonneg (∫ ω, rawTrunc H τ (i, i) ω ∂P), hmono,
    integral_sq_wignerRealCoord_diag_le hW i]
end TruncProps
/-- Normalization and entry-boundedness of a truncated complex Hermitian Wigner ensemble. -/
structure IsNormalizedTruncWigner (A : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω)
    (c₂ τ : ℝ) : Prop where
  isHermitian : ∀ ω, (A ω).IsHermitian
  measurable_apply : ∀ i j : Fin N, Measurable fun ω ↦ A ω i j
  iIndepFun_coord : iIndepFun (fun p : Fin N × Fin N ↦ fun ω ↦ wignerRealCoord (A ω) p) P
  integral_coord : ∀ p : Fin N × Fin N, ∫ ω, wignerRealCoord (A ω) p ∂P = 0
  integral_sq_offDiag : ∀ p : Fin N × Fin N, p.1 ≠ p.2 →
    ∫ ω, (wignerRealCoord (A ω) p) ^ 2 ∂P = (2 * (N : ℝ))⁻¹
  integral_sq_diag_le : ∀ i : Fin N, ∫ ω, (wignerRealCoord (A ω) (i, i)) ^ 2 ∂P ≤ c₂ / (N : ℝ)
  abs_coord_le : ∀ ω (p : Fin N × Fin N),
    |wignerRealCoord (A ω) p| ≤ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ) + τ)
  norm_entry_le : ∀ ω (i j : Fin N), ‖A ω i j‖ ≤ 4 * (N : ℝ) ^ (-(1 / 2 : ℝ) + τ)
end CoordMeas
/-! #### Quantitative moment and truncation tail estimates -/
private lemma add_pow_le_two_pow_mul_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (q : ℕ) :
    (a + b) ^ q ≤ 2 ^ q * (a ^ q + b ^ q) := by
  rcases le_total a b with hab | hba
  · exact ((pow_le_pow_left₀ (by linarith) (by linarith) q).trans_eq (mul_pow 2 b q)).trans
      (by gcongr; linarith [pow_nonneg ha q])
  · exact ((pow_le_pow_left₀ (by linarith) (by linarith) q).trans_eq (mul_pow 2 a q)).trans
      (by gcongr; linarith [pow_nonneg hb q])

private lemma inv_sqrt_mul_rpow_eq {N : ℕ} (hN : 1 ≤ N) (τ : ℝ) :
    (Real.sqrt N)⁻¹ * (N : ℝ) ^ τ = (N : ℝ) ^ (-(1 / 2 : ℝ) + τ) := by
  have h : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h.le, ← Real.rpow_add h]

private lemma sqrt_mul_rpow_neg_half_add {N : ℕ} (hN : 1 ≤ N) (τ : ℝ) :
    Real.sqrt N * (N : ℝ) ^ (-(1 / 2 : ℝ) + τ) = (N : ℝ) ^ τ := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add (Nat.cast_pos.mpr hN)]; ring_nf

private lemma exists_nat_rpow_ge {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → C ≤ (N : ℝ) ^ α := by
  obtain ⟨k, hk⟩ := exists_nat_gt (C ^ α⁻¹); refine ⟨max 1 k, le_max_left _ _, fun N hN ↦ ?_⟩
  have h := Real.rpow_le_rpow (Real.rpow_nonneg hC _)
    (hk.le.trans (Nat.cast_le.mpr ((le_max_right 1 k).trans hN))) hα.le
  rwa [← Real.rpow_mul hC, inv_mul_cancel₀ hα.ne', Real.rpow_one] at h

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_le_card_mul_of_forall_norm_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    {M : ℝ} (hM : 0 ≤ M) (hA : ∀ i j : Fin N, ‖A i j‖ ≤ M) : ‖A‖ ≤ (N : ℝ) * M := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg N) hM) fun x ↦ ?_
  have hcs : (∑ j : Fin N, ‖x j‖) ^ 2 ≤ (N : ℝ) * ‖x‖ ^ 2 := by
    simpa [EuclideanSpace.norm_sq_eq x, Finset.card_univ, Fintype.card_fin] using
      sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N))) (f := fun j ↦ ‖x j‖)
  have hrow (i : Fin N) : ‖(A *ᵥ x.ofLp) i‖ ^ 2 ≤ (N : ℝ) * M ^ 2 * ‖x‖ ^ 2 := by
    have hi : ‖(A *ᵥ x.ofLp) i‖ ≤ M * ∑ j : Fin N, ‖x j‖ := by
      rw [Finset.mul_sum]
      refine (norm_sum_le (Finset.univ : Finset (Fin N)) (fun j ↦ A i j * x j)).trans
        (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hA i j) (norm_nonneg _)
    exact ((pow_le_pow_left₀ (norm_nonneg _) hi 2).trans_eq (mul_pow _ _ _)).trans
      ((mul_le_mul_of_nonneg_left hcs (sq_nonneg M)).trans_eq (by ring))
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_; rw [EuclideanSpace.norm_sq_eq]
  exact ((Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.toLpLin_apply]).trans_le
    (Finset.sum_le_sum fun i _ ↦ hrow i)).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
section TruncationAsymptotics
variable {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
variable {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {P : ∀ N, Measure (Ω N)} {c₂ : ℝ} {μ : ℕ → ℝ}
private lemma coord_memLp_and_moment_le (hW : ∀ N, 1 ≤ N → IsStandardWignerMatrix (H N) (P N) c₂)
    (hmom : HasUniformMoments H P μ) {N : ℕ} (hN : 1 ≤ N) (p : Fin N × Fin N) {q : ℕ} (hq : 1 ≤ q) :
    MemLp (fun ω ↦ Real.sqrt N * wignerRealCoord (H N ω) p) q (P N) ∧
    Integrable (fun ω ↦ |Real.sqrt N * wignerRealCoord (H N ω) p| ^ q) (P N) ∧
    ∫ ω, |Real.sqrt N * wignerRealCoord (H N ω) p| ^ q ∂(P N) ≤ μ q := by
  have hW' := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp
    ((isStandardWignerMatrix_def _ _ _).mp (hW N hN)).1
  have hm := ((hasUniformMoments_def H P μ).mp hmom q hq).2 N hN p.1 p.2
  have hle (ω : Ω N) : ‖Real.sqrt N * wignerRealCoord (H N ω) p‖ ≤
      ‖((Real.sqrt N : ℝ) : ℂ) * H N ω p.1 p.2‖ := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (abs_wignerRealCoord_le_norm_of_isHermitian (hW'.2.2.2.1 ω) p) (Real.sqrt_nonneg _)
  have hmem : MemLp (fun ω ↦ Real.sqrt N * wignerRealCoord (H N ω) p) q (P N) := hm.1.mono
    (measurable_const.mul (measurable_wignerRealCoord_apply hW'.2.2.2.2.1 p)).aestronglyMeasurable
    (.of_forall hle)
  have hint_q : Integrable (fun ω ↦ |Real.sqrt N * wignerRealCoord (H N ω) p| ^ q) (P N) := by
    simpa only [Real.norm_eq_abs] using hmem.integrable_norm_pow (by omega)
  exact ⟨hmem, hint_q, (integral_mono hint_q (hm.1.integrable_norm_pow (by omega)) fun ω ↦
    pow_le_pow_left₀ (abs_nonneg _) (by simpa only [Real.norm_eq_abs] using hle ω) q).trans hm.2⟩

private lemma truncCoord_moment_le_of_scale [∀ N, IsProbabilityMeasure (P N)]
    (hW : ∀ N, 1 ≤ N → IsStandardWignerMatrix (H N) (P N) c₂)
    (hmom : HasUniformMoments H P μ) {τ : ℝ} {N : ℕ} (hN : 1 ≤ N) (p : Fin N × Fin N)
    (hs0 : 0 ≤ truncScale (H N) (P N) τ p) (hs43 : truncScale (H N) (P N) τ p ≤ 4 / 3)
    {q : ℕ} (hq : 1 ≤ q) :
    Integrable (fun ω ↦
      |Real.sqrt N * wignerRealCoord (truncWignerMatrix (H N) (P N) τ ω) p| ^ q) (P N) ∧
    ∫ ω, |Real.sqrt N * wignerRealCoord (truncWignerMatrix (H N) (P N) τ ω) p| ^ q ∂(P N) ≤
      (8 / 3 : ℝ) ^ q * (μ q + (μ 1) ^ q) := by
  have hμ1 := ((hasUniformMoments_def H P μ).mp hmom 1 le_rfl).1
  have hmeas := ((isAsymptoticWignerMatrix_def _ _ _ _ _).mp
    ((isStandardWignerMatrix_def _ _ _).mp (hW N hN)).1).2.2.2.2.1
  have hmq := coord_memLp_and_moment_le hW hmom hN p hq
  have hm1 := coord_memLp_and_moment_le hW hmom hN p le_rfl
  set A := truncWignerMatrix (H N) (P N) τ
  have hraw (ω : Ω N) : |Real.sqrt N * rawTrunc (H N) τ p ω| ≤
      |Real.sqrt N * wignerRealCoord (H N ω) p| := by
    unfold rawTrunc; split_ifs; exacts [le_rfl, by rw [mul_zero, abs_zero]; exact abs_nonneg _]
  have hmμ1 : |Real.sqrt N * rawTruncMean (H N) (P N) τ p| ≤ μ 1 := by
    rw [rawTruncMean, ← integral_const_mul]
    exact abs_integral_le_integral_abs.trans ((integral_mono
      ((integrable_rawTrunc hmeas τ p).const_mul _).abs
      (by simpa only [pow_one] using hm1.2.1) hraw).trans (by simpa only [pow_one] using hm1.2.2))
  have hpt (ω : Ω N) : |Real.sqrt N * wignerRealCoord (A ω) p| ^ q ≤
      (8 / 3 : ℝ) ^ q * (|Real.sqrt N * wignerRealCoord (H N ω) p| ^ q + (μ 1) ^ q) := by
    have hbase : |Real.sqrt N * wignerRealCoord (A ω) p| ≤
        (4 / 3 : ℝ) * (|Real.sqrt N * wignerRealCoord (H N ω) p| + μ 1) := by
      rw [show Real.sqrt N * wignerRealCoord (A ω) p = truncScale (H N) (P N) τ p *
          (Real.sqrt N * rawTrunc (H N) τ p ω - Real.sqrt N * rawTruncMean (H N) (P N) τ p) by
          rw [wignerRealCoord_truncWignerMatrix, truncCoord_eq_scale_mul]; ring,
        abs_mul, abs_of_nonneg hs0]
      exact mul_le_mul hs43 ((abs_sub _ _).trans (by linarith [hraw ω, hmμ1]))
        (abs_nonneg _) (by norm_num)
    exact ((pow_le_pow_left₀ (abs_nonneg _) hbase q).trans_eq (mul_pow _ _ _)).trans
      ((mul_le_mul_of_nonneg_left (add_pow_le_two_pow_mul_add (abs_nonneg _) hμ1.le q)
        (by positivity)).trans_eq (by rw [← mul_assoc, ← mul_pow]; norm_num))
  have hsum : Integrable (fun ω ↦
      |Real.sqrt N * wignerRealCoord (H N ω) p| ^ q + (μ 1) ^ q) (P N) :=
    hmq.2.1.add (integrable_const _)
  have hint : Integrable (fun ω ↦ |Real.sqrt N * wignerRealCoord (A ω) p| ^ q) (P N) :=
    (hsum.const_mul ((8 / 3 : ℝ) ^ q)).mono'
      ((continuous_abs.measurable.comp (measurable_const.mul (measurable_wignerRealCoord_apply
        (measurable_truncWignerMatrix_apply hmeas (P N) τ) p))).pow_const q).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) q)]; exact hpt ω)
  refine ⟨hint, (integral_mono hint (hsum.const_mul _) hpt).trans ?_⟩
  rw [integral_const_mul, integral_add hmq.2.1 (integrable_const _), integral_const,
    probReal_univ (μ := P N), one_smul]; gcongr; exact hmq.2.2
section TruncAsympHyp
variable [∀ N, IsProbabilityMeasure (P N)]
variable (hW : ∀ N, 1 ≤ N → IsStandardWignerMatrix (H N) (P N) c₂)
variable (hsym : ∀ N, 1 ≤ N → IsComplexHermitianEnsemble (H N) (P N))
variable (hmom : HasUniformMoments H P μ)
include hW hsym hmom
private lemma rawTrunc_tail_bounds {τ : ℝ} {N : ℕ} (hN : 1 ≤ N) (p : Fin N × Fin N)
    {q : ℕ} (hq : 3 ≤ q) :
    (P N).real {ω | (N : ℝ) ^ (-(1 / 2 : ℝ) + τ) < |wignerRealCoord (H N ω) p|} ≤
      μ q / ((N : ℝ) ^ τ) ^ q ∧
    Real.sqrt N * |rawTruncMean (H N) (P N) τ p| ≤ μ q / ((N : ℝ) ^ τ) ^ (q - 1) ∧
    (p.1 ≠ p.2 → 0 ≤ 1 - 2 * (N : ℝ) * rawTruncVar (H N) (P N) τ p ∧
      1 - 2 * (N : ℝ) * rawTruncVar (H N) (P N) τ p ≤
        2 * (μ q / ((N : ℝ) ^ τ) ^ (q - 2) + (μ q / ((N : ℝ) ^ τ) ^ (q - 1)) ^ 2)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; have hsqpos := Real.sqrt_pos.mpr hNpos
  set L : ℝ := (N : ℝ) ^ (-(1 / 2 : ℝ) + τ); set T : ℝ := (N : ℝ) ^ τ
  set μ₀ := rawTruncMean (H N) (P N) τ p; set v := rawTruncVar (H N) (P N) τ p
  have hTpos : 0 < T := Real.rpow_pos_of_pos hNpos τ
  have hmeas := ((isAsymptoticWignerMatrix_def _ _ _ _ _).mp
    ((isStandardWignerMatrix_def _ _ _).mp (hW N hN)).1).2.2.2.2.1
  have hmq := coord_memLp_and_moment_le hW hmom hN p (by omega : 1 ≤ q)
  set Z : Ω N → ℝ := fun ω ↦ Real.sqrt N * wignerRealCoord (H N ω) p
  set rawZ : Ω N → ℝ := fun ω ↦ if |Z ω| ≤ T then Z ω else 0
  have hZ_eq (ω : Ω N) : |wignerRealCoord (H N ω) p| ≤ L ↔ |Z ω| ≤ T := by
    dsimp only [Z]; rw [abs_mul, abs_of_pos hsqpos, ← le_div_iff₀' hsqpos, div_eq_inv_mul,
      inv_sqrt_mul_rpow_eq hN τ]
  have hrawZ (ω : Ω N) : rawZ ω = Real.sqrt N * rawTrunc (H N) τ p ω := by
    dsimp only [rawZ, rawTrunc, Z]; by_cases hle : |wignerRealCoord (H N ω) p| ≤ L
    · rw [ite_eq_left ((hZ_eq ω).mp hle), ite_eq_left hle]
    · rw [ite_eq_right (mt (hZ_eq ω).mpr hle), ite_eq_right hle, mul_zero]
  have hmZ : ∫ ω, rawZ ω ∂(P N) = Real.sqrt N * μ₀ := by
    simp_rw [hrawZ]; exact integral_const_mul _ _
  have hZ_int : Integrable Z (P N) := hmq.1.integrable (by exact_mod_cast (by omega : 1 ≤ q))
  have hrawZ_int : Integrable rawZ (P N) :=
    ((integrable_rawTrunc hmeas τ p).const_mul _).congr (.of_forall fun ω ↦ (hrawZ ω).symm)
  have hpow {k : ℕ} (hk : k ≤ q) {ω : Ω N} (hle : ¬|Z ω| ≤ T) :
      |Z ω| ^ k ≤ |Z ω| ^ q / T ^ (q - k) := by
    rw [le_div_iff₀ (pow_pos hTpos (q - k))]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hTpos.le (lt_of_not_ge hle).le _)
      (pow_nonneg (abs_nonneg _) k)).trans_eq (by rw [← pow_add, show k + (q - k) = q by omega])
  have hmean : Real.sqrt N * |μ₀| ≤ μ q / T ^ (q - 1) := by
    have hZ0 : ∫ ω, Z ω ∂(P N) = 0 := by
      dsimp only [Z]
      rw [integral_const_mul, integral_wignerRealCoord_eq_zero (hW N hN) p, mul_zero]
    rw [← abs_of_pos hsqpos, ← abs_mul, ← hmZ, ← sub_zero (∫ ω, rawZ ω ∂(P N)), ← hZ0,
      ← integral_sub hrawZ_int hZ_int]
    refine abs_integral_le_integral_abs.trans ((integral_mono (hrawZ_int.sub hZ_int).abs
      (hmq.2.1.div_const (T ^ (q - 1))) fun ω ↦ by
        dsimp only [rawZ, Pi.sub_apply]; split_ifs with hle
        · rw [sub_self, abs_zero]; positivity
        · simpa only [zero_sub, abs_neg, pow_one] using hpow (k := 1) (by omega) hle).trans
      (by rw [integral_div]; exact div_le_div_of_nonneg_right hmq.2.2 (pow_nonneg hTpos.le _)))
  refine ⟨(le_div_iff₀' (pow_pos hTpos q)).mpr <| (mul_le_mul_of_nonneg_left (measureReal_mono
      fun ω hω ↦ pow_le_pow_left₀ hTpos.le (lt_of_not_ge (mt (hZ_eq ω).mpr (not_le.mpr hω))).le q)
      (pow_nonneg hTpos.le q)).trans ((mul_meas_ge_le_integral_of_nonneg
        (ae_of_all (P N) fun ω ↦ pow_nonneg (abs_nonneg (Z ω)) q) hmq.2.1 (T ^ q)).trans
        hmq.2.2), hmean, fun hp ↦ ?_⟩
  have hZ2 : Integrable (fun ω ↦ Z ω ^ 2) (P N) :=
    (hmq.1.mono_exponent (by exact_mod_cast (by omega : 2 ≤ q))).integrable_sq
  have hr2 : Integrable (fun ω ↦ rawZ ω ^ 2) (P N) :=
    Integrable.of_bound (hrawZ_int.aestronglyMeasurable.pow 2) (T ^ 2) (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (by dsimp only [rawZ]; split_ifs with hle; exacts [hle, by simpa using hTpos.le]) 2)
  have hZ2m : ∫ ω, Z ω ^ 2 ∂(P N) = 1 / 2 := by
    rw [show (fun ω ↦ Z ω ^ 2) = fun ω ↦ (N : ℝ) * wignerRealCoord (H N ω) p ^ 2 from
        funext fun ω ↦ by dsimp only [Z]; rw [mul_pow, Real.sq_sqrt hNpos.le],
      integral_const_mul, integral_sq_wignerRealCoord_offDiag (hW N hN) (hsym N hN) hp]
    field_simp [hNpos.ne']
  have hNv : (N : ℝ) * v = ∫ ω, rawZ ω ^ 2 ∂(P N) - (Real.sqrt N * μ₀) ^ 2 := by
    rw [show v = ∫ ω, (rawTrunc (H N) τ p ω - μ₀) ^ 2 ∂(P N) from rfl, ← integral_const_mul,
      show (fun ω ↦ (N : ℝ) * (rawTrunc (H N) τ p ω - μ₀) ^ 2) =
        fun ω ↦ (rawZ ω - ∫ ω', rawZ ω' ∂(P N)) ^ 2 from
        funext fun ω ↦ by rw [hmZ, hrawZ ω, ← mul_sub, mul_pow, Real.sq_sqrt hNpos.le],
      integral_sub_mean_sq hrawZ_int hr2, hmZ]
  have hdn : 0 ≤ ∫ ω, (Z ω ^ 2 - rawZ ω ^ 2) ∂(P N) :=
    integral_nonneg fun ω ↦ by dsimp only [rawZ]; split_ifs <;> simp [sq_nonneg]
  have hdl : ∫ ω, (Z ω ^ 2 - rawZ ω ^ 2) ∂(P N) ≤ μ q / T ^ (q - 2) :=
    (integral_mono (hZ2.sub hr2) (hmq.2.1.div_const (T ^ (q - 2))) fun ω ↦ by
      dsimp only [rawZ, Pi.sub_apply]; split_ifs with hle
      · rw [sub_self]; positivity
      · simpa only [zero_pow two_ne_zero, sub_zero, sq_abs] using
          hpow (k := 2) (by omega) hle).trans
      (by rw [integral_div]; exact div_le_div_of_nonneg_right hmq.2.2 (pow_nonneg hTpos.le _))
  have hm2 : (Real.sqrt N * μ₀) ^ 2 ≤ (μ q / T ^ (q - 1)) ^ 2 := by
    rw [← sq_abs, abs_mul, abs_of_pos hsqpos]; exact pow_le_pow_left₀ (by positivity) hmean 2
  rw [show 1 - 2 * (N : ℝ) * v =
      2 * (∫ ω, (Z ω ^ 2 - rawZ ω ^ 2) ∂(P N) + (Real.sqrt N * μ₀) ^ 2) by
    rw [integral_sub hZ2 hr2, hZ2m, mul_assoc, hNv]; ring]
  exact ⟨by positivity, by linarith⟩

private lemma rawTrunc_good_bounds {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (hN : 1 ≤ N)
    (hT : max (2 * μ 3) (8 * (μ 3 + (μ 3) ^ 2)) ≤ (N : ℝ) ^ τ) (p : Fin N × Fin N) :
    |rawTruncMean (H N) (P N) τ p| ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + τ) / 2 ∧
    0 ≤ truncScale (H N) (P N) τ p ∧ truncScale (H N) (P N) τ p ≤ 4 / 3 ∧
    (p.1 ≠ p.2 → 9 / 16 ≤ 2 * (N : ℝ) * rawTruncVar (H N) (P N) τ p ∧
      2 * (N : ℝ) * rawTruncVar (H N) (P N) τ p ≤ 1 ∧ 1 ≤ truncScale (H N) (P N) τ p ∧
      truncScale (H N) (P N) τ p - 1 ≤ 1 - 2 * (N : ℝ) * rawTruncVar (H N) (P N) τ p) := by
  have hsqpos := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  set T : ℝ := (N : ℝ) ^ τ; set v := rawTruncVar (H N) (P N) τ p
  set s := truncScale (H N) (P N) τ p
  have hTge1 : 1 ≤ T := Real.one_le_rpow (by exact_mod_cast hN) hτ.le
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hTge1
  have htb := rawTrunc_tail_bounds hW hsym hmom hN p (τ := τ) (q := 3) le_rfl
  have hm_le : |rawTruncMean (H N) (P N) τ p| ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + τ) / 2 := by
    have h3 : |rawTruncMean (H N) (P N) τ p| ≤ (Real.sqrt N)⁻¹ * (T / 2) := by
      rw [inv_mul_eq_div, le_div_iff₀' hsqpos]
      refine (show Real.sqrt N * |rawTruncMean (H N) (P N) τ p| ≤ μ 3 / T ^ 2 by
        simpa [T] using htb.2.1).trans ?_
      rw [div_le_div_iff₀ (pow_pos hTpos 2) zero_lt_two]
      nlinarith [(le_max_left (2 * μ 3) _).trans hT, show T ≤ T ^ 3 by nlinarith]
    rw [← inv_sqrt_mul_rpow_eq hN τ]; linarith
  have hoff (hp : p.1 ≠ p.2) : 9 / 16 ≤ 2 * (N : ℝ) * v ∧ 2 * (N : ℝ) * v ≤ 1 ∧
      1 ≤ s ∧ s ≤ 4 / 3 ∧ s - 1 ≤ 1 - 2 * (N : ℝ) * v := by
    have hv := htb.2.2 hp
    have hdef : 1 - 2 * N * v ≤ 2 * (μ 3 / T + (μ 3 / T ^ 2) ^ 2) := by simpa [T, v] using hv.2
    have hT2 : (μ 3 / T ^ 2) ^ 2 ≤ (μ 3) ^ 2 / T := by
      rw [div_pow, div_le_div_iff₀ (pow_pos (pow_pos hTpos 2) 2) hTpos]
      have hT4 : T ≤ (T ^ 2) ^ 2 := by
        simpa [← pow_mul] using pow_le_pow_right₀ hTge1 (by omega : 1 ≤ 4)
      nlinarith [sq_nonneg (μ 3)]
    have hdiv : (μ 3 + (μ 3) ^ 2) / T ≤ 1 / 8 := by
      rw [div_le_div_iff₀ hTpos (by norm_num : (0 : ℝ) < 8)]
      linarith [(le_max_right (2 * μ 3) _).trans hT]
    have h916 : 9 / 16 ≤ 2 * (N : ℝ) * v := by rw [add_div] at hdiv; linarith
    have hle1 : 2 * (N : ℝ) * v ≤ 1 := by linarith [hv.1]
    set r := Real.sqrt (2 * (N : ℝ) * v)
    have hr34 : (3 / 4 : ℝ) ≤ r := by
      rw [show (3 / 4 : ℝ) = Real.sqrt ((3 / 4) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by linarith)
    have hr1 : r ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hle1
    rw [show s = r⁻¹ by simp [s, truncScale, hp, r, v]]
    refine ⟨h916, hle1, (one_le_inv₀ (by linarith)).mpr hr1,
      (inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith), ?_⟩
    have hprod : (r⁻¹ - 1) * (r * (1 + r)) = 1 - 2 * (N : ℝ) * v := by
      have hsq : r ^ 2 = 2 * (N : ℝ) * v := Real.sq_sqrt (by linarith)
      field_simp [(by linarith : (0 : ℝ) < r).ne']; nlinarith
    nlinarith [show 1 ≤ r * (1 + r) by nlinarith,
      show 0 ≤ r⁻¹ - 1 from sub_nonneg.mpr ((one_le_inv₀ (by linarith)).mpr hr1)]
  refine ⟨hm_le, by dsimp only [s, truncScale]; split_ifs <;> positivity, ?_,
    fun hp ↦ let ⟨h1, h2, h3, _, h5⟩ := hoff hp; ⟨h1, h2, h3, h5⟩⟩
  by_cases hp : p.1 = p.2
  · rw [show s = 1 by simp [s, truncScale, hp]]; norm_num
  · exact (hoff hp).2.2.2.1

/-- For all sufficiently large `N ≥ N₀`, `truncWignerMatrix` satisfies `IsNormalizedTruncWigner`
along with explicit uniform `L^q` moment bounds on both its real coordinates and complex entries. -/
theorem exists_isNormalizedTruncWigner {τ : ℝ} (hτ : 0 < τ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      (∀ N : ℕ, N₀ ≤ N →
        IsNormalizedTruncWigner (truncWignerMatrix (H N) (P N) τ) (P N) c₂ τ) ∧
      (∀ q : ℕ, 1 ≤ q → ∀ N : ℕ, N₀ ≤ N → ∀ p : Fin N × Fin N,
        ∫ ω, |Real.sqrt N * wignerRealCoord (truncWignerMatrix (H N) (P N) τ ω) p| ^ q ∂(P N) ≤
          (8 / 3 : ℝ) ^ q * (μ q + (μ 1) ^ q)) ∧
      (∀ q : ℕ, 1 ≤ q → ∀ N : ℕ, N₀ ≤ N → ∀ i j : Fin N,
        ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * truncWignerMatrix (H N) (P N) τ ω i j‖ ^ q ∂(P N) ≤
          2 * (16 / 3 : ℝ) ^ q * (μ q + (μ 1) ^ q)) := by
  have hμ3 := ((hasUniformMoments_def H P μ).mp hmom 3 (by norm_num)).1
  obtain ⟨N₀, hN₀1, hN₀⟩ := exists_nat_rpow_ge
    (le_trans (by positivity : (0 : ℝ) ≤ 2 * μ 3) (le_max_left _ (8 * (μ 3 + (μ 3) ^ 2)))) hτ
  have hmeas_of {N} (hN : 1 ≤ N) := ((isAsymptoticWignerMatrix_def _ _ _ _ _).mp
    ((isStandardWignerMatrix_def _ _ _).mp (hW N hN)).1).2.2.2.2.1
  refine ⟨N₀, hN₀1, fun N hN ↦ ?_, fun q hq N hN p ↦ ?_, fun q hq N hN i j ↦ ?_⟩
  · have hN1 : 1 ≤ N := hN₀1.trans hN; have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have habs (ω : Ω N) (p : Fin N × Fin N) :
        |wignerRealCoord (truncWignerMatrix (H N) (P N) τ ω) p| ≤
          2 * (N : ℝ) ^ (-(1 / 2 : ℝ) + τ) := by
      have hg := rawTrunc_good_bounds hW hsym hmom hτ hN1 (hN₀ N hN) p
      rw [wignerRealCoord_truncWignerMatrix, truncCoord_eq_scale_mul, abs_mul, abs_of_nonneg hg.2.1]
      exact (mul_le_mul hg.2.2.1 (show |rawTrunc (H N) τ p ω - rawTruncMean (H N) (P N) τ p| ≤
          3 / 2 * (N : ℝ) ^ (-(1 / 2 : ℝ) + τ) from
          (abs_sub _ _).trans (by linarith [abs_rawTrunc_le (H N) τ p ω, hg.1]))
        (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    refine ⟨isHermitian_truncWignerMatrix _ _ _,
      measurable_truncWignerMatrix_apply (hmeas_of hN1) _ _,
      iIndepFun_wignerRealCoord_truncWignerMatrix (hW N hN1) (hsym N hN1) τ,
      integral_wignerRealCoord_truncWignerMatrix (hmeas_of hN1) τ, fun p hp ↦ ?_,
      integral_sq_diag_truncWignerMatrix_le (hW N hN1) τ, habs, fun ω i j ↦ ?_⟩
    · have hg := (rawTrunc_good_bounds hW hsym hmom hτ hN1 (hN₀ N hN) p).2.2.2 hp
      set v := rawTruncVar (H N) (P N) τ p
      have hv_pos : 0 < 2 * (N : ℝ) * v := by linarith [hg.1]
      have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv_pos
      simp_rw [wignerRealCoord_truncWignerMatrix, truncCoord_eq_scale_mul, mul_pow]
      rw [integral_const_mul, show truncScale (H N) (P N) τ p = (Real.sqrt (2 * (N : ℝ) * v))⁻¹
        by simp [truncScale, hp, v], inv_pow, Real.sq_sqrt hv_pos.le]
      change (2 * (N : ℝ) * v)⁻¹ * v = _; field_simp [hNpos.ne', hv_ne]
    · have hL := Real.rpow_nonneg (Nat.cast_nonneg N) (-(1 / 2 : ℝ) + τ)
      have habs' (p) := by simpa only [wignerRealCoord_truncWignerMatrix] using habs ω p
      refine (norm_hermitianOfRealCoord_le (fun p ↦ truncCoord (H N) (P N) τ p ω) i j).trans ?_
      split_ifs <;> linarith [habs' (i, i), habs' (i, j), habs' (j, i)]
  · have hg := rawTrunc_good_bounds hW hsym hmom hτ (hN₀1.trans hN) (hN₀ N hN) p
    exact (truncCoord_moment_le_of_scale hW hmom (hN₀1.trans hN) p hg.2.1 hg.2.2.1 hq).2
  · have hN1 : 1 ≤ N := hN₀1.trans hN; set A := truncWignerMatrix (H N) (P N) τ
    have hcm (p) := let hg := rawTrunc_good_bounds hW hsym hmom hτ hN1 (hN₀ N hN) p
      truncCoord_moment_le_of_scale hW hmom hN1 p hg.2.1 hg.2.2.1 hq
    have hpt (ω : Ω N) : ‖((Real.sqrt N : ℝ) : ℂ) * A ω i j‖ ^ q ≤ 2 ^ q *
        (|Real.sqrt N * wignerRealCoord (A ω) (i, j)| ^ q +
         |Real.sqrt N * wignerRealCoord (A ω) (j, i)| ^ q) :=
      (pow_le_pow_left₀ (norm_nonneg _) (by
        simp_rw [A, wignerRealCoord_truncWignerMatrix, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ← mul_add]
        exact mul_le_mul_of_nonneg_left ((norm_hermitianOfRealCoord_le (fun p ↦
          truncCoord (H N) (P N) τ p ω) i j).trans (by
            split_ifs with h
            · subst h; linarith [abs_nonneg (truncCoord (H N) (P N) τ (i, i) ω)]
            · exact le_rfl)) (Real.sqrt_nonneg _)) q).trans
        (add_pow_le_two_pow_mul_add (abs_nonneg _) (abs_nonneg _) q)
    have hsum_ij : Integrable (fun ω ↦
        |Real.sqrt N * wignerRealCoord (A ω) (i, j)| ^ q +
        |Real.sqrt N * wignerRealCoord (A ω) (j, i)| ^ q) (P N) := (hcm (i, j)).1.add (hcm (j, i)).1
    refine ((integral_mono ((hsum_ij.const_mul ((2 : ℝ) ^ q)).mono' ((measurable_const.mul
      (measurable_truncWignerMatrix_apply (hmeas_of hN1) (P N) τ i j)).norm.pow_const
        q).aestronglyMeasurable (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) q)]; exact hpt ω))
      (hsum_ij.const_mul _) hpt).trans_eq
      (by rw [integral_const_mul, integral_add (hcm (i, j)).1 (hcm (j, i)).1])).trans
      ((mul_le_mul_of_nonneg_left (add_le_add (hcm (i, j)).2 (hcm (j, i)).2)
        (by positivity)).trans_eq (by
        rw [show (16 / 3 : ℝ) ^ q = 2 ^ q * (8 / 3 : ℝ) ^ q by rw [← mul_pow]; norm_num]; ring))

/-- Uniform coordinate moment bounds for `truncWignerMatrix` for all `q ≥ 1`. -/
theorem truncWignerMatrix_uniform_coord_moments {τ : ℝ} (hτ : 0 < τ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ q : ℕ, 1 ≤ q → ∃ M : ℝ, 0 < M ∧ ∀ N : ℕ, N₀ ≤ N → ∀ p : Fin N × Fin N,
      ∫ ω, |Real.sqrt N * wignerRealCoord (truncWignerMatrix (H N) (P N) τ ω) p| ^ q ∂(P N) ≤ M :=
  let ⟨N₀, hN₀1, _, hcm, _⟩ := exists_isNormalizedTruncWigner hW hsym hmom hτ
  ⟨N₀, hN₀1, fun q hq ↦ ⟨(8 / 3 : ℝ) ^ q * (μ q + (μ 1) ^ q), by
    have := ((hasUniformMoments_def H P μ).mp hmom 1 le_rfl).1
    have := ((hasUniformMoments_def H P μ).mp hmom q hq).1; positivity,
    fun N hN p ↦ hcm q hq N hN p⟩⟩

/-- Uniform complex-entry moment bounds for `truncWignerMatrix` for all `q ≥ 1`. -/
theorem truncWignerMatrix_uniform_entry_moments {τ : ℝ} (hτ : 0 < τ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ q : ℕ, 1 ≤ q → ∃ M : ℝ, 0 < M ∧ ∀ N : ℕ, N₀ ≤ N → ∀ i j : Fin N,
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * truncWignerMatrix (H N) (P N) τ ω i j‖ ^ q ∂(P N) ≤ M :=
  let ⟨N₀, hN₀1, _, _, hem⟩ := exists_isNormalizedTruncWigner hW hsym hmom hτ
  ⟨N₀, hN₀1, fun q hq ↦ ⟨2 * (16 / 3 : ℝ) ^ q * (μ q + (μ 1) ^ q), by
    have := ((hasUniformMoments_def H P μ).mp hmom 1 le_rfl).1
    have := ((hasUniformMoments_def H P μ).mp hmom q hq).1; positivity,
    fun N hN i j ↦ hem q hq N hN i j⟩⟩

/-! ### High-probability operator-norm closeness and Weyl eigenvalue sandwich -/

private lemma coord_diff_le_on_good {τ D : ℝ} (hτ : 0 < τ) {q N : ℕ} (hq3 : 3 ≤ q)
    (hq_exp : D + τ + 3 ≤ ((q - 2 : ℕ) : ℝ) * τ) (hN2 : 2 ≤ N)
    (hT3 : max (2 * μ 3) (8 * (μ 3 + (μ 3) ^ 2)) ≤ (N : ℝ) ^ τ)
    (hCN : 4 * (μ q + (μ q) ^ 2) + 3 * μ q ≤ (N : ℝ)) {ω : Ω N} {p : Fin N × Fin N}
    (hgood : |wignerRealCoord (H N ω) p| ≤ (N : ℝ) ^ (-(1 / 2 : ℝ) + τ)) :
    |wignerRealCoord (H N ω - truncWignerMatrix (H N) (P N) τ ω) p| ≤
      (N : ℝ) ^ (-D) / (2 * (N : ℝ)) := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1; have hNge1 : (1 : ℝ) ≤ N := by norm_cast
  have hNge2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hμq := ((hasUniformMoments_def H P μ).mp hmom q (by omega)).1
  set T : ℝ := (N : ℝ) ^ τ; set s := truncScale (H N) (P N) τ p
  set m := rawTruncMean (H N) (P N) τ p
  have htbq := rawTrunc_tail_bounds hW hsym hmom hN1 p (τ := τ) hq3
  have hgb := rawTrunc_good_bounds hW hsym hmom hτ hN1 hT3 p
  have hdiv_T {a : ℝ} (ha : 0 ≤ a) {k : ℕ} (hk : q - 2 ≤ k) :
      a / T ^ k ≤ a * (N : ℝ) ^ (-(D + τ + 3)) := by
    rw [div_eq_mul_inv, Real.rpow_neg hNpos.le]
    refine mul_le_mul_of_nonneg_left (inv_anti₀ (Real.rpow_pos_of_pos hNpos _) ?_) ha
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, mul_comm]
    exact (Real.rpow_le_rpow_of_exponent_le hNge1 hq_exp).trans (Real.rpow_le_rpow_of_exponent_le
      hNge1 (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hτ.le))
  have hm_le : |m| ≤ μ q * (N : ℝ) ^ (-(D + τ + 3)) := (le_mul_of_one_le_left (abs_nonneg _)
    (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hNge1)).trans
    (htbq.2.1.trans (hdiv_T hμq.le (by omega)))
  have hscale_end : (4 * (μ q + (μ q) ^ 2) + 3 * μ q) * (N : ℝ) ^ (-(D + 3)) ≤
      (N : ℝ) ^ (-D) / (2 * (N : ℝ)) := by
    rw [show (N : ℝ) ^ (-(D + 3)) = (N : ℝ) ^ (-D) * ((N : ℝ) ^ (3 : ℕ))⁻¹ by
        rw [Real.rpow_neg hNpos.le, Real.rpow_add hNpos, mul_inv, Real.rpow_neg hNpos.le,
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast], div_eq_mul_inv]
    refine (mul_le_mul_of_nonneg_right hCN (by positivity)).trans ?_
    rw [show (N : ℝ) * ((N : ℝ) ^ (-D) * ((N : ℝ) ^ 3)⁻¹) =
      (N : ℝ) ^ (-D) * ((N : ℝ) * ((N : ℝ) ^ 3)⁻¹) by ring]
    gcongr; rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos hNpos 3),
      show (2 * (N : ℝ))⁻¹ * (N : ℝ) ^ 3 = (N : ℝ) ^ 2 / 2 by field_simp [hNpos.ne']]; nlinarith
  rw [wignerRealCoord_sub, wignerRealCoord_truncWignerMatrix, truncCoord_eq_scale_mul,
    show rawTrunc (H N) τ p ω = wignerRealCoord (H N ω) p from ite_eq_left hgood,
    show wignerRealCoord (H N ω) p - s * (wignerRealCoord (H N ω) p - m) =
      -(s - 1) * wignerRealCoord (H N ω) p + s * m by ring]
  have htermB : |s * m| ≤ 3 * μ q * (N : ℝ) ^ (-(D + 3)) := by
    rw [abs_mul, abs_of_nonneg hgb.2.1]
    have h1 := (mul_le_mul hgb.2.2.1 hm_le (abs_nonneg _) (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hNge1 (z := -(D + 3)) (by linarith)) hμq.le)
        (by norm_num))
    linarith [show (0 : ℝ) ≤ μ q * (N : ℝ) ^ (-(D + 3)) by positivity]
  have htermA : |-(s - 1) * wignerRealCoord (H N ω) p| ≤
      2 * (μ q + (μ q) ^ 2) * (N : ℝ) ^ (-(D + 3)) := by
    by_cases hp : p.1 = p.2
    · rw [show s = 1 by simp [s, truncScale, hp], sub_self, neg_zero, zero_mul, abs_zero]
      positivity
    · have hoff := hgb.2.2.2 hp; have hvq := (htbq.2.2 hp).2
      have hterm1 := hdiv_T hμq.le (k := q - 2) le_rfl
      have hterm2 : (μ q / T ^ (q - 1)) ^ 2 ≤ (μ q) ^ 2 * (N : ℝ) ^ (-(D + τ + 3)) := by
        rw [div_pow, ← pow_mul]; exact hdiv_T (sq_nonneg _) (by omega)
      have hs_sub : s - 1 ≤ 2 * (μ q + μ q ^ 2) * N ^ (-(D + τ + 3)) := by linarith [hoff.2.2.2]
      rw [abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr hoff.2.2.1)]
      exact (mul_le_mul hs_sub (hgood.trans (Real.rpow_le_rpow_of_exponent_le hNge1 (z := τ)
        (by linarith))) (abs_nonneg _) (by positivity)).trans_eq
        (by rw [mul_assoc, ← Real.rpow_add hNpos]; congr 2; ring)
  exact ((abs_add_le _ _).trans (add_le_add htermA htermB)).trans
    (by linarith [show (0 : ℝ) ≤ (μ q + (μ q) ^ 2) * (N : ℝ) ^ (-(D + 3)) by positivity])

open scoped Matrix.Norms.L2Operator in
/-- High-probability `ℓ²` operator-norm closeness between `H` and `truncWignerMatrix`. -/
theorem truncWignerMatrix_l2_opNorm_sub_tail {τ : ℝ} (hτ : 0 < τ) {D : ℝ} (hD : 0 < D) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
      (P N).real {ω | (N : ℝ) ^ (-D) < ‖H N ω - truncWignerMatrix (H N) (P N) τ ω‖} ≤
        (N : ℝ) ^ (-D) := by
  let q : ℕ := Nat.ceil ((D + τ + 3) / τ) + 2
  have hq3 : 3 ≤ q := by
    have : 1 ≤ Nat.ceil ((D + τ + 3) / τ) := Nat.ceil_pos.mpr (div_pos (by linarith) hτ); omega
  have hq_exp : D + τ + 3 ≤ ((q - 2 : ℕ) : ℝ) * τ := by
    rw [show q - 2 = Nat.ceil ((D + τ + 3) / τ) by omega]; exact (div_le_iff₀ hτ).mp (Nat.le_ceil _)
  have hμq := ((hasUniformMoments_def H P μ).mp hmom q (by omega)).1
  have hμ3 := ((hasUniformMoments_def H P μ).mp hmom 3 (by norm_num)).1
  obtain ⟨N_v, _, hNv⟩ := exists_nat_rpow_ge
    (le_trans (by positivity : (0 : ℝ) ≤ 2 * μ 3) (le_max_left _ (8 * (μ 3 + (μ 3) ^ 2)))) hτ
  obtain ⟨N_c, hNc⟩ := exists_nat_gt (max (μ q) (4 * (μ q + (μ q) ^ 2) + 3 * μ q))
  refine ⟨max 2 (max N_v N_c), fun N hN ↦ ?_⟩
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN; have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1; have hNge1 : (1 : ℝ) ≤ N := by norm_cast
  have hT3 := hNv N (((le_max_left _ _).trans (le_max_right _ _)).trans hN)
  have hCN : max (μ q) (4 * (μ q + (μ q) ^ 2) + 3 * μ q) ≤ (N : ℝ) :=
    hNc.le.trans (Nat.cast_le.mpr (((le_max_right _ _).trans (le_max_right _ _)).trans hN))
  set L : ℝ := (N : ℝ) ^ (-(1 / 2 : ℝ) + τ)
  have hsub_union : {ω | (N : ℝ) ^ (-D) < ‖H N ω - truncWignerMatrix (H N) (P N) τ ω‖} ⊆
      ⋃ p : Fin N × Fin N, {ω | L < |wignerRealCoord (H N ω) p|} := by
    intro ω hω; by_contra hnot
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_lt] at hnot
    have hHerm := ((hW N hN1).isHermitian ω).sub (isHermitian_truncWignerMatrix (H N) (P N) τ ω)
    have hop := l2_opNorm_le_card_mul_of_forall_norm_le
      (A := H N ω - truncWignerMatrix (H N) (P N) τ ω) (M := (N : ℝ) ^ (-D) / (N : ℝ))
      (by positivity) fun i j ↦ by
        have hcd (p) := coord_diff_le_on_good hW hsym hmom hτ hq3 hq_exp hN2 hT3
          ((le_max_right _ _).trans hCN) (hnot p)
        have h2x : (N : ℝ) ^ (-D) / (N : ℝ) = 2 * ((N : ℝ) ^ (-D) / (2 * (N : ℝ))) := by
          field_simp [hNpos.ne']
        rw [← hermitianOfRealCoord_wignerRealCoord hHerm]
        refine (norm_hermitianOfRealCoord_le _ i j).trans ?_
        have hnn : 0 ≤ (N : ℝ) ^ (-D) / (2 * (N : ℝ)) := by positivity
        split_ifs <;> linarith [hcd (i, i), hcd (i, j), hcd (j, i)]
    rw [mul_div_cancel₀ _ hNpos.ne'] at hop; exact not_lt.mpr hop hω
  have hTpow_q : (N : ℝ) ^ (D + 3) ≤ ((N : ℝ) ^ τ) ^ q := by
    have h1 : ((q - 2 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q 2
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, mul_comm]
    exact Real.rpow_le_rpow_of_exponent_le hNge1 (by nlinarith [hq_exp, hτ])
  calc (P N).real {ω | (N : ℝ) ^ (-D) < ‖H N ω - truncWignerMatrix (H N) (P N) τ ω‖}
      ≤ ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)),
          (P N).real {ω | L < |wignerRealCoord (H N ω) p|} :=
        (measureReal_mono hsub_union).trans (by
          simpa only [Finset.mem_univ, iUnion_true] using
            measureReal_biUnion_finset_le (μ := P N) (Finset.univ : Finset (Fin N × Fin N))
              (fun p ↦ {ω | L < |wignerRealCoord (H N ω) p|}))
    _ ≤ ((N : ℝ) ^ 2) * (μ q / ((N : ℝ) ^ τ) ^ q) :=
        (Finset.sum_le_sum fun p _ ↦
          (rawTrunc_tail_bounds hW hsym hmom hN1 p (τ := τ) hq3).1).trans_eq (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul, sq])
    _ ≤ ((N : ℝ) ^ 2) * ((N : ℝ) * (N : ℝ) ^ (-(D + 3))) := by
        gcongr
        refine (show μ q / ((N : ℝ) ^ τ) ^ q ≤ μ q * (N : ℝ) ^ (-(D + 3)) by
          rw [div_eq_mul_inv, Real.rpow_neg hNpos.le]
          exact mul_le_mul_of_nonneg_left
            (inv_anti₀ (Real.rpow_pos_of_pos hNpos _) hTpow_q) hμq.le).trans ?_
        gcongr; exact (le_max_left _ _).trans hCN
    _ = (N : ℝ) ^ (-D) := by
        rw [show (N : ℝ) ^ 2 * ((N : ℝ) * (N : ℝ) ^ (-(D + 3))) =
            (N : ℝ) ^ (3 : ℝ) * (N : ℝ) ^ (-(D + 3)) by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring,
          ← Real.rpow_add hNpos]; congr 1; ring

/-- High-probability Weyl closeness of ordered eigenvalues between `H` and `truncWignerMatrix`. -/
theorem truncWignerMatrix_eigenvalues₀_sub_tail {τ : ℝ} (hτ : 0 < τ) {D : ℝ} (hD : 0 < D) :
    ∃ N₁ : ℕ, ∃ hN₁1 : 1 ≤ N₁, ∀ N : ℕ, (hN : N₁ ≤ N) →
      (P N).real {ω | ∃ k : Fin (Fintype.card (Fin N)),
        (N : ℝ) ^ (-D) < |((hW N (hN₁1.trans hN)).isHermitian ω).eigenvalues₀ k -
          (isHermitian_truncWignerMatrix (H N) (P N) τ ω).eigenvalues₀ k|} ≤ (N : ℝ) ^ (-D) := by
  obtain ⟨N₁, hN₁⟩ := truncWignerMatrix_l2_opNorm_sub_tail hW hsym hmom hτ hD
  refine ⟨max 1 N₁, le_max_left _ _, fun N hN ↦ (measureReal_mono ?_).trans
    (hN₁ N ((le_max_right 1 N₁).trans hN))⟩
  rintro ω ⟨k, hk⟩
  exact hk.trans_le
    (((hW N ((le_max_left 1 N₁).trans hN)).isHermitian ω).abs_eigenvalues₀_sub_le_norm
      (isHermitian_truncWignerMatrix (H N) (P N) τ ω) k)
end TruncAsympHyp
end TruncationAsymptotics
open scoped Matrix.Norms.L2Operator in
/-- **Weyl probability sandwich** for joint ordered-eigenvalue distribution functions. -/
theorem weyl_eigenvalues₀_prob_sandwich {Ω : Type*} [MeasurableSpace Ω] {N m : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P] {A B : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hA : ∀ ω, (A ω).IsHermitian) (hB : ∀ ω, (B ω).IsHermitian)
    (idx : Fin m → Fin (Fintype.card (Fin N))) (s : Fin m → ℝ) (δ : ℝ) :
    P.real {ω | ∀ j : Fin m, (hB ω).eigenvalues₀ (idx j) ≤ s j - δ} -
        P.real {ω | δ < ‖A ω - B ω‖} ≤
      P.real {ω | ∀ j : Fin m, (hA ω).eigenvalues₀ (idx j) ≤ s j} ∧
    P.real {ω | ∀ j : Fin m, (hA ω).eigenvalues₀ (idx j) ≤ s j} ≤
      P.real {ω | ∀ j : Fin m, (hB ω).eigenvalues₀ (idx j) ≤ s j + δ} +
        P.real {ω | δ < ‖A ω - B ω‖} := by
  have hupper {X Y : Ω → Matrix (Fin N) (Fin N) ℂ} (hX : ∀ ω, (X ω).IsHermitian)
      (hY : ∀ ω, (Y ω).IsHermitian) (t : Fin m → ℝ) :
      P.real {ω | ∀ j : Fin m, (hX ω).eigenvalues₀ (idx j) ≤ t j} ≤
        P.real {ω | ∀ j : Fin m, (hY ω).eigenvalues₀ (idx j) ≤ t j + δ} +
          P.real {ω | δ < ‖X ω - Y ω‖} :=
    (measureReal_mono fun ω hω ↦ by
      by_cases hgt : δ < ‖X ω - Y ω‖
      · exact Or.inr hgt
      · exact Or.inl fun j ↦ by
          linarith [(abs_le.mp (((hX ω).abs_eigenvalues₀_sub_le_norm (hY ω) (idx j)).trans
            (not_lt.mp hgt))).1, hω j]).trans (measureReal_union_le _ _)
  refine ⟨?_, hupper hA hB s⟩
  have hlow := hupper hB hA (fun j ↦ s j - δ); simp only [sub_add_cancel] at hlow
  rw [show {ω | δ < ‖B ω - A ω‖} = {ω | δ < ‖A ω - B ω‖} by
    ext ω; simp only [mem_ofPred_eq, norm_sub_rev]] at hlow; linarith
/-! ### Continuous Wigner--GUE interpolation and exponential operator-norm tail -/
section Interp
variable {Ω : Type*} {N : ℕ} (A : Ω → Matrix (Fin N) (Fin N) ℂ)
/-- Continuous trigonometric interpolation between `A` and an independent GUE matrix. -/
def interpWignerGue (θ : ℝ) (p : Ω × (Fin N × Fin N → ℝ)) : Matrix (Fin N) (Fin N) ℂ :=
  ((Real.cos θ : ℝ) : ℂ) • A p.1 + ((Real.sin θ : ℝ) : ℂ) • gaussianEnsemble 2 N p.2

/-- Definitional expansion of `ProbabilityTheory.interpWignerGue`. -/
theorem interpWignerGue_def (θ : ℝ) (p : Ω × (Fin N × Fin N → ℝ)) : interpWignerGue A θ p =
    ((Real.cos θ : ℝ) : ℂ) • A p.1 + ((Real.sin θ : ℝ) : ℂ) • gaussianEnsemble 2 N p.2 := (rfl)

/-- At `θ = 0`, `interpWignerGue A 0` recovers `A`. -/
@[simp] theorem interpWignerGue_zero (p : Ω × (Fin N × Fin N → ℝ)) :
    interpWignerGue A 0 p = A p.1 := by simp [interpWignerGue_def]

/-- At `θ = π / 2`, `interpWignerGue A (π / 2)` recovers `gaussianEnsemble 2 N`. -/
@[simp] theorem interpWignerGue_pi_div_two (p : Ω × (Fin N × Fin N → ℝ)) :
    interpWignerGue A (Real.pi / 2) p = gaussianEnsemble 2 N p.2 := by simp [interpWignerGue_def]

/-- `interpWignerGue` is pointwise Hermitian whenever `A` is pointwise Hermitian. -/
theorem isHermitian_interpWignerGue {A : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hA : ∀ ω, (A ω).IsHermitian) (θ : ℝ) (p : Ω × (Fin N × Fin N → ℝ)) :
    (interpWignerGue A θ p).IsHermitian :=
  ((hA p.1).smul (Complex.conj_ofReal _)).add
    ((isHermitian_gaussianEnsemble 2 N p.2).smul (Complex.conj_ofReal _))

/-- Real-coordinate expansion of `interpWignerGue`. -/
theorem wignerRealCoord_interpWignerGue (θ : ℝ) (p : Ω × (Fin N × Fin N → ℝ)) (q : Fin N × Fin N) :
    wignerRealCoord (interpWignerGue A θ p) q = Real.cos θ * wignerRealCoord (A p.1) q +
      Real.sin θ * ((if q.1 = q.2 then (Real.sqrt N)⁻¹ else (Real.sqrt (2 * (N : ℝ)))⁻¹) * p.2 q) :=
  by rw [interpWignerGue_def, wignerRealCoord_add, wignerRealCoord_real_smul,
    wignerRealCoord_real_smul, wignerRealCoord_gaussianEnsemble_two]

private lemma measurable_gaussianEnsemble_two_apply (N : ℕ) (i j : Fin N) :
    Measurable fun g : Fin N × Fin N → ℝ ↦ gaussianEnsemble 2 N g i j := by
  have h2 : (2 : ℕ) ≠ 1 := by decide
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp_rw [gaussianEnsemble_apply_of_lt_of_ne_one _ h2 hij]; fun_prop
  · simp_rw [gaussianEnsemble_apply_self_of_ne_one _ h2 i]; fun_prop
  · simp_rw [gaussianEnsemble_apply_of_gt_of_ne_one _ h2 hji]; fun_prop
variable [MeasurableSpace Ω] {A : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω}
/-- Entrywise measurability of `interpWignerGue`. -/
theorem measurable_interpWignerGue_apply (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ A ω i j)
    (θ : ℝ) (i j : Fin N) :
    Measurable fun p : Ω × (Fin N × Fin N → ℝ) ↦ interpWignerGue A θ p i j := by
  simp_rw [interpWignerGue_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact (measurable_const.mul ((hmeas i j).comp measurable_fst)).add
    (measurable_const.mul ((measurable_gaussianEnsemble_two_apply N i j).comp measurable_snd))

/-- Matrix-valued measurability of `interpWignerGue`. -/
theorem measurable_interpWignerGue (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ A ω i j) (θ : ℝ) :
    Measurable (interpWignerGue A θ) :=
  Matrix.measurable_iff.mpr fun i j ↦ measurable_interpWignerGue_apply hmeas θ i j
variable [IsProbabilityMeasure P]
/-- The `N²` real coordinates of `interpWignerGue A θ` are mutually independent. -/
theorem iIndepFun_wignerRealCoord_interpWignerGue
    (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ A ω i j)
    (hind : iIndepFun (fun p : Fin N × Fin N ↦ fun ω ↦ wignerRealCoord (A ω) p) P) (θ : ℝ) :
    iIndepFun (fun q : Fin N × Fin N ↦ fun p : Ω × (Fin N × Fin N → ℝ) ↦
      wignerRealCoord (interpWignerGue A θ p) q) (P.prod (gaussianMatrixMeasure N)) := by
  let X : Fin N × Fin N → Ω → ℝ := fun q ω ↦ wignerRealCoord (A ω) q
  let Y : Fin N × Fin N → (Fin N × Fin N → ℝ) → ℝ := fun q g ↦ g q
  have hXm : ∀ q, Measurable (X q) := fun q ↦ measurable_wignerRealCoord_apply hmeas q
  have hYm : ∀ q, Measurable (Y q) := fun q ↦ measurable_pi_apply q
  have hpair : iIndepFun (fun q (p : Ω × (Fin N × Fin N → ℝ)) ↦ (X q p.1, Y q p.2))
      (P.prod (gaussianMatrixMeasure N)) := by
    refine (iIndepFun_iff_map_fun_eq_pi_map fun q ↦
      (((hXm q).comp measurable_fst).prodMk ((hYm q).comp measurable_snd)).aemeasurable).mpr ?_
    let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin N × Fin N)
    have hmX := Measurable.of_eval hXm; have hmY := Measurable.of_eval hYm
    change ((P.prod (gaussianMatrixMeasure N)).map
      (e.symm ∘ Prod.map (fun ω q ↦ X q ω) (fun g q ↦ Y q g))) = _
    rw [← Measure.map_map e.symm.measurable (hmX.prodMap hmY),
      ← Measure.map_prod_map P (gaussianMatrixMeasure N) hmX hmY,
      hind.map_fun_eq_pi_map (fun q ↦ (hXm q).aemeasurable),
      (iIndepFun_eval_gaussianMatrixMeasure N).map_fun_eq_pi_map (fun q ↦ (hYm q).aemeasurable),
      (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin N × Fin N)
        (fun q ↦ P.map (X q)) (fun q ↦ (gaussianMatrixMeasure N).map (Y q))).symm.map_eq]
    congr 1; funext q; exact Measure.map_prod_map P (gaussianMatrixMeasure N) (hXm q) (hYm q)
  let σ : Fin N × Fin N → ℝ := fun q ↦
    if q.1 = q.2 then (Real.sqrt N)⁻¹ else (Real.sqrt (2 * (N : ℝ)))⁻¹
  exact (hpair.comp (fun q (u : ℝ × ℝ) ↦ Real.cos θ * u.1 + Real.sin θ * (σ q * u.2))
    fun q ↦ by fun_prop).congr fun q ↦ .of_forall fun p ↦
      (wignerRealCoord_interpWignerGue A θ p q).symm

/-- Every real coordinate of `interpWignerGue A θ` has exact mean zero. -/
theorem integral_wignerRealCoord_interpWignerGue
    (hA_int : ∀ q : Fin N × Fin N, Integrable (fun ω ↦ wignerRealCoord (A ω) q) P)
    (hA_mean : ∀ q : Fin N × Fin N, ∫ ω, wignerRealCoord (A ω) q ∂P = 0)
    (θ : ℝ) (q : Fin N × Fin N) :
    ∫ p, wignerRealCoord (interpWignerGue A θ p) q ∂(P.prod (gaussianMatrixMeasure N)) = 0 := by
  simp_rw [wignerRealCoord_interpWignerGue]; set μp := P.prod (gaussianMatrixMeasure N)
  set σ : ℝ := if q.1 = q.2 then (Real.sqrt N)⁻¹ else (Real.sqrt (2 * (N : ℝ)))⁻¹
  have h1 : Integrable (fun p : Ω × (Fin N × Fin N → ℝ) ↦
      Real.cos θ * wignerRealCoord (A p.1) q) μp :=
    ((measurePreserving_fst (μ := P)
      (ν := gaussianMatrixMeasure N)).integrable_comp_of_integrable (hA_int q)).const_mul _
  have h2 : Integrable (fun p : Ω × (Fin N × Fin N → ℝ) ↦ Real.sin θ * (σ * p.2 q)) μp :=
    (((measurePreserving_snd (μ := P) (ν := gaussianMatrixMeasure N)).integrable_comp_of_integrable
      (((hasLaw_eval_gaussianMatrixMeasure N q).memLp
        (memLp_id_gaussianReal 1)).integrable le_rfl)).const_mul σ).const_mul _
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_fun_fst (fun ω ↦ wignerRealCoord (A ω) q),
    integral_fun_snd (fun g : Fin N × Fin N → ℝ ↦ g q),
    hA_mean q, (hasLaw_eval_gaussianMatrixMeasure N q).integral_eq, integral_id_gaussianReal]; simp

private lemma integral_sq_coord_interpWignerGue_eq {q : Fin N × Fin N}
    (hA_lp : MemLp (fun ω ↦ wignerRealCoord (A ω) q) 2 P)
    (hA_mean : ∫ ω, wignerRealCoord (A ω) q ∂P = 0) (θ : ℝ) :
    ∫ p, (wignerRealCoord (interpWignerGue A θ p) q) ^ 2 ∂(P.prod (gaussianMatrixMeasure N)) =
      Real.cos θ ^ 2 * ∫ ω, (wignerRealCoord (A ω) q) ^ 2 ∂P +
        Real.sin θ ^ 2 * (if q.1 = q.2 then (N : ℝ)⁻¹ else (2 * (N : ℝ))⁻¹) := by
  simp_rw [wignerRealCoord_interpWignerGue]; set μp := P.prod (gaussianMatrixMeasure N)
  set σ : ℝ := if q.1 = q.2 then (Real.sqrt N)⁻¹ else (Real.sqrt (2 * (N : ℝ)))⁻¹
  have hG_lp := (hasLaw_eval_gaussianMatrixMeasure N q).memLp (memLp_id_gaussianReal 2)
  have hG_sq : ∫ g, g q ^ 2 ∂(gaussianMatrixMeasure N) = 1 :=
    ((hasLaw_eval_gaussianMatrixMeasure N q).integral_comp (f := fun x : ℝ ↦ x ^ 2)
      (measurable_id.pow_const 2).aestronglyMeasurable).trans
      (by rw [integral_sq_gaussianReal]; simp)
  let f1 : Ω × (Fin N × Fin N → ℝ) → ℝ := fun p ↦ Real.cos θ ^ 2 * wignerRealCoord (A p.1) q ^ 2
  let f2 : Ω × (Fin N × Fin N → ℝ) → ℝ := fun p ↦
    (2 * Real.cos θ * Real.sin θ * σ) * (wignerRealCoord (A p.1) q * p.2 q)
  let f3 : Ω × (Fin N × Fin N → ℝ) → ℝ := fun p ↦ (Real.sin θ ^ 2 * σ ^ 2) * p.2 q ^ 2
  have h1 : Integrable f1 μp := ((measurePreserving_fst (μ := P)
    (ν := gaussianMatrixMeasure N)).integrable_comp_of_integrable hA_lp.integrable_sq).const_mul _
  have h2 : Integrable f2 μp :=
    ((hA_lp.integrable one_le_two).mul_prod (hG_lp.integrable one_le_two)).const_mul _
  have h3 : Integrable f3 μp := ((measurePreserving_snd (μ := P)
    (ν := gaussianMatrixMeasure N)).integrable_comp_of_integrable hG_lp.integrable_sq).const_mul _
  rw [show (fun p : Ω × (Fin N × Fin N → ℝ) ↦
        (Real.cos θ * wignerRealCoord (A p.1) q + Real.sin θ * (σ * p.2 q)) ^ 2) =
        fun p ↦ (f1 p + f2 p) + f3 p from funext fun _ ↦ by dsimp only [f1, f2, f3]; ring,
    integral_add (show Integrable (fun p ↦ f1 p + f2 p) μp from h1.add h2) h3,
    integral_add h1 h2]
  simp only [μp, f1, f2, f3, integral_const_mul,
    integral_fun_fst (fun ω ↦ wignerRealCoord (A ω) q ^ 2),
    integral_prod_mul (fun ω ↦ wignerRealCoord (A ω) q) (fun g : Fin N × Fin N → ℝ ↦ g q),
    integral_fun_snd (fun g : Fin N × Fin N → ℝ ↦ g q ^ 2), probReal_univ, one_smul, hA_mean,
    (hasLaw_eval_gaussianMatrixMeasure N q).integral_eq, integral_id_gaussianReal, hG_sq]
  rw [show σ ^ 2 = if q.1 = q.2 then (N : ℝ)⁻¹ else (2 * (N : ℝ))⁻¹ by
    dsimp only [σ]; split_ifs <;> rw [inv_pow, Real.sq_sqrt (by positivity)]]; ring

/-- Every off-diagonal real coordinate of `interpWignerGue A θ` has exact variance `(2 N)⁻¹`. -/
theorem integral_sq_offDiag_interpWignerGue {q : Fin N × Fin N} (hq : q.1 ≠ q.2)
    (hA_lp : MemLp (fun ω ↦ wignerRealCoord (A ω) q) 2 P)
    (hA_mean : ∫ ω, wignerRealCoord (A ω) q ∂P = 0)
    (hA_var : ∫ ω, (wignerRealCoord (A ω) q) ^ 2 ∂P = (2 * (N : ℝ))⁻¹) (θ : ℝ) :
    ∫ p, (wignerRealCoord (interpWignerGue A θ p) q) ^ 2 ∂(P.prod (gaussianMatrixMeasure N)) =
      (2 * (N : ℝ))⁻¹ := by
  rw [integral_sq_coord_interpWignerGue_eq hA_lp hA_mean θ, hA_var, ite_eq_right hq, ← add_mul,
    Real.cos_sq_add_sin_sq, one_mul]

/-- Every diagonal real coordinate of `interpWignerGue A θ` has variance at most `max c₂ 1 / N`. -/
theorem integral_sq_diag_interpWignerGue_le {c₂ : ℝ} (i : Fin N)
    (hA_lp : MemLp (fun ω ↦ wignerRealCoord (A ω) (i, i)) 2 P)
    (hA_mean : ∫ ω, wignerRealCoord (A ω) (i, i) ∂P = 0)
    (hA_var : ∫ ω, (wignerRealCoord (A ω) (i, i)) ^ 2 ∂P ≤ c₂ / (N : ℝ)) (θ : ℝ) :
    ∫ p, (wignerRealCoord (interpWignerGue A θ p) (i, i)) ^ 2
        ∂(P.prod (gaussianMatrixMeasure N)) ≤ max c₂ 1 / (N : ℝ) := by
  rw [integral_sq_coord_interpWignerGue_eq hA_lp hA_mean θ, ite_eq_left rfl]
  refine (add_le_add (mul_le_mul_of_nonneg_left (hA_var.trans
      (div_le_div_of_nonneg_right (le_max_left c₂ 1) (Nat.cast_nonneg N))) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (show (N : ℝ)⁻¹ ≤ max c₂ 1 / (N : ℝ) by
      rw [← one_div]; exact div_le_div_of_nonneg_right (le_max_right c₂ 1) (Nat.cast_nonneg N))
      (sq_nonneg _))).trans_eq (by rw [← add_mul, Real.cos_sq_add_sin_sq, one_mul])

/-- Explicit `θ`-uniform `L^k` moment bound for rescaled real coordinates of `interpWignerGue`. -/
theorem integral_abs_sqrt_mul_coord_pow_interpWignerGue_le (hN : 1 ≤ N)
    (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ A ω i j) {k : ℕ} (q : Fin N × Fin N) {M : ℝ}
    (hA_int : Integrable (fun ω ↦ |Real.sqrt N * wignerRealCoord (A ω) q| ^ k) P)
    (hA_mom : ∫ ω, |Real.sqrt N * wignerRealCoord (A ω) q| ^ k ∂P ≤ M) (θ : ℝ) :
    ∫ p, |Real.sqrt N * wignerRealCoord (interpWignerGue A θ p) q| ^ k
        ∂(P.prod (gaussianMatrixMeasure N)) ≤
      2 ^ k *
        (M + (2 : ℝ) ^ ((k : ℝ) / 2) * Real.Gamma (((k : ℝ) + 1) / 2) / Real.sqrt Real.pi) := by
  have hsqpos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  set μp := P.prod (gaussianMatrixMeasure N)
  set σ : ℝ := if q.1 = q.2 then (Real.sqrt N)⁻¹ else (Real.sqrt (2 * (N : ℝ)))⁻¹
  have hsqσ_le : Real.sqrt N * σ ≤ 1 := by
    dsimp only [σ]; split_ifs
    · rw [mul_inv_cancel₀ hsqpos.ne']
    · rw [Real.sqrt_mul zero_le_two, mul_inv, ← mul_assoc, mul_comm (Real.sqrt N), mul_assoc,
        mul_inv_cancel₀ hsqpos.ne', mul_one]
      exact inv_le_one_of_one_le₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))
  have hsqσ_nn : 0 ≤ Real.sqrt N * σ := by dsimp only [σ]; split_ifs <;> positivity
  have hpt (p : Ω × (Fin N × Fin N → ℝ)) :
      |Real.sqrt N * wignerRealCoord (interpWignerGue A θ p) q| ^ k ≤
        2 ^ k * (|Real.sqrt N * wignerRealCoord (A p.1) q| ^ k + |p.2 q| ^ k) :=
    (pow_le_pow_left₀ (abs_nonneg _) (by
      rw [wignerRealCoord_interpWignerGue, mul_add]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [show Real.sqrt N * (Real.cos θ * wignerRealCoord (A p.1) q) =
            Real.cos θ * (Real.sqrt N * wignerRealCoord (A p.1) q) by ring, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ)
      · rw [show Real.sqrt N * (Real.sin θ * (σ * p.2 q)) =
            (Real.sin θ * (Real.sqrt N * σ)) * p.2 q by ring, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (by
          rw [abs_mul, abs_of_nonneg hsqσ_nn]
          exact (mul_le_mul (Real.abs_sin_le_one θ) hsqσ_le hsqσ_nn zero_le_one).trans_eq
            (one_mul 1))) k).trans (add_pow_le_two_pow_mul_add (abs_nonneg _) (abs_nonneg _) k)
  have hG_int : Integrable (fun g : Fin N × Fin N → ℝ ↦ |g q| ^ k) (gaussianMatrixMeasure N) := by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · simpa only [Real.norm_eq_abs] using ((hasLaw_eval_gaussianMatrixMeasure N q).memLp
        (memLp_id_gaussianReal k)).integrable_norm_pow hk0
  have hG_mom : ∫ g, |g q| ^ k ∂(gaussianMatrixMeasure N) =
      (2 : ℝ) ^ ((k : ℝ) / 2) * Real.Gamma (((k : ℝ) + 1) / 2) / Real.sqrt Real.pi :=
    ((hasLaw_eval_gaussianMatrixMeasure N q).integral_comp (f := fun x : ℝ ↦ |x| ^ k)
      (continuous_abs.measurable.pow_const k).aestronglyMeasurable).trans
      (by simpa using integral_abs_sub_pow_gaussianReal 0 1 k)
  have hfst : Integrable (fun p : Ω × (Fin N × Fin N → ℝ) ↦
      |Real.sqrt N * wignerRealCoord (A p.1) q| ^ k) μp := (measurePreserving_fst (μ := P)
        (ν := gaussianMatrixMeasure N)).integrable_comp_of_integrable hA_int
  have hsnd : Integrable (fun p : Ω × (Fin N × Fin N → ℝ) ↦ |p.2 q| ^ k) μp :=
    (measurePreserving_snd (μ := P)
      (ν := gaussianMatrixMeasure N)).integrable_comp_of_integrable hG_int
  have hle : ∫ p, |Real.sqrt N * wignerRealCoord (interpWignerGue A θ p) q| ^ k ∂μp ≤
      2 ^ k * (∫ ω, |Real.sqrt N * wignerRealCoord (A ω) q| ^ k ∂P +
        ∫ g, |g q| ^ k ∂(gaussianMatrixMeasure N)) := by
    refine (integral_mono (((hfst.add hsnd).const_mul _).mono' ((continuous_abs.measurable.comp
      (measurable_const.mul (measurable_wignerRealCoord_apply
        (measurable_interpWignerGue_apply hmeas θ) q))).pow_const k).aestronglyMeasurable
      (.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) k)]; exact hpt p))
      ((hfst.add hsnd).const_mul _) hpt).trans_eq ?_
    rw [integral_const_mul]; simp only [Pi.add_apply]; rw [integral_add hfst hsnd,
      integral_fun_fst (fun ω ↦ |Real.sqrt N * wignerRealCoord (A ω) q| ^ k),
      integral_fun_snd (fun g : Fin N × Fin N → ℝ ↦ |g q| ^ k)]; simp
  refine hle.trans ?_; rw [hG_mom]; gcongr
end Interp
/-- Uniform coordinate moment bounds for `interpWignerGue (truncWignerMatrix ...)` in `θ, N`. -/
theorem interpWignerGue_uniform_coord_moments {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {P : ∀ N, Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] {c₂ : ℝ} {μ : ℕ → ℝ}
    (hW : ∀ N, 1 ≤ N → IsStandardWignerMatrix (H N) (P N) c₂)
    (hsym : ∀ N, 1 ≤ N → IsComplexHermitianEnsemble (H N) (P N))
    (hmom : HasUniformMoments H P μ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ k : ℕ, 1 ≤ k → ∃ M : ℝ, 0 < M ∧
      ∀ N : ℕ, N₀ ≤ N → ∀ (θ : ℝ) (q : Fin N × Fin N),
        ∫ p, |Real.sqrt N *
            wignerRealCoord (interpWignerGue (truncWignerMatrix (H N) (P N) τ) θ p) q| ^ k
          ∂((P N).prod (gaussianMatrixMeasure N)) ≤ M := by
  obtain ⟨N₀, hN₀1, hnorm, hcm, _⟩ := exists_isNormalizedTruncWigner hW hsym hmom hτ
  refine ⟨N₀, hN₀1, fun k hk ↦ ⟨2 ^ k * ((8 / 3 : ℝ) ^ k * (μ k + (μ 1) ^ k) +
      (2 : ℝ) ^ ((k : ℝ) / 2) * Real.Gamma (((k : ℝ) + 1) / 2) / Real.sqrt Real.pi), by
    have := ((hasUniformMoments_def H P μ).mp hmom 1 le_rfl).1
    have := ((hasUniformMoments_def H P μ).mp hmom k hk).1
    have := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) + 1) / 2)
    have := Real.sqrt_pos.mpr Real.pi_pos; positivity, fun N hN θ q ↦ ?_⟩⟩
  have hnN := hnorm N hN
  refine integral_abs_sqrt_mul_coord_pow_interpWignerGue_le (hN₀1.trans hN) hnN.measurable_apply q
    (Integrable.of_bound ((continuous_abs.measurable.comp (measurable_const.mul
      (measurable_wignerRealCoord_apply hnN.measurable_apply q))).pow_const k).aestronglyMeasurable
      ((Real.sqrt N * (2 * (N : ℝ) ^ (-(1 / 2 : ℝ) + τ))) ^ k) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) k)]
        exact pow_le_pow_left₀ (abs_nonneg _) (by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hnN.abs_coord_le ω q) (Real.sqrt_nonneg _)) k))
    (hcm k hk N hN q) θ

/-! ### Sub-Gaussian MGF and exponential `ℓ²` operator-norm tails -/

private lemma hasSubgaussianMGF_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {c₁ c₂ : ℝ≥0} (h : HasSubgaussianMGF X c₁ μ) (hle : c₁ ≤ c₂) :
    HasSubgaussianMGF X c₂ μ where
  integrable_exp_mul := h.integrable_exp_mul
  mgf_le t := (h.mgf_le t).trans (Real.exp_le_exp.mpr (by
    have : (c₁ : ℝ) ≤ (c₂ : ℝ) := hle; nlinarith [sq_nonneg t]))

private lemma hasSubgaussianMGF_id_gaussianReal_zero_one :
    HasSubgaussianMGF (id : ℝ → ℝ) 1 (gaussianReal 0 1) where
  integrable_exp_mul t := by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t
  mgf_le t := by rw [mgf_gaussianReal (HasLaw.id (μ := gaussianReal 0 1)) t]; simp
section SubGaussianHermitianOpNorm
open scoped Matrix.Norms.L2Operator
private lemma l2_opNorm_map_ofReal_le {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ) :
    ‖R.map (Complex.ofReal : ℝ → ℂ)‖ ≤ ‖R‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg R) fun z ↦ ?_
  let x : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun j ↦ (z j).re)
  let y : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun j ↦ (z j).im)
  have hz_sq : ‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    simp_rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [x, y, sq]
  have hout_sq :
      ‖((Matrix.toEuclideanLin (𝕜 := ℂ) ≪≫ₗ LinearMap.toContinuousLinearMap)
          (R.map Complex.ofReal)) z‖ ^ 2 =
        ‖(EuclideanSpace.equiv (Fin N) ℝ).symm (R *ᵥ x)‖ ^ 2 +
          ‖(EuclideanSpace.equiv (Fin N) ℝ).symm (R *ᵥ y)‖ ^ 2 := by
    simp_rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLpLin_apply, Real.norm_eq_abs, sq_abs]
    change ‖((R.map Complex.ofReal) *ᵥ z.ofLp) i‖ ^ 2 = (R *ᵥ x.ofLp) i ^ 2 + (R *ᵥ y.ofLp) i ^ 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Matrix.mulVec, dotProduct, x, y, sq]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg R) (norm_nonneg z))).mp ?_
  rw [hout_sq, mul_pow, hz_sq, mul_add]
  exact add_le_add ((pow_le_pow_left₀ (norm_nonneg _) (R.l2_opNorm_mulVec x) 2).trans_eq
    (mul_pow _ _ _)) ((pow_le_pow_left₀ (norm_nonneg _) (R.l2_opNorm_mulVec y) 2).trans_eq
    (mul_pow _ _ _))

private lemma l2_opNorm_hermitian_le_three_real {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : M.IsHermitian) :
    ‖M‖ ≤ ‖(Matrix.of fun i j ↦ if i ≤ j then wignerRealCoord M (i, j) else 0)‖ +
      ‖(Matrix.of fun i j ↦ if i < j then wignerRealCoord M (i, j) else 0)‖ +
      2 * ‖(Matrix.of fun i j ↦ if i < j then wignerRealCoord M (j, i) else 0)‖ := by
  set U := Matrix.of fun i j ↦ if i ≤ j then wignerRealCoord M (i, j) else 0
  set U₀ := Matrix.of fun i j ↦ if i < j then wignerRealCoord M (i, j) else 0
  set V := Matrix.of fun i j ↦ if i < j then wignerRealCoord M (j, i) else 0
  set R := M.map Complex.re; set Iₘ := M.map Complex.im
  have hM_split : M = R.map Complex.ofReal + Complex.I • Iₘ.map Complex.ofReal := by
    ext i j; simp only [R, Iₘ, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      mul_comm Complex.I]; exact (Complex.re_add_im (M i j)).symm
  have hR_split : R = U + U₀ᵀ := by
    ext i j; simp only [R, U, U₀, Matrix.map_apply, Matrix.add_apply, Matrix.transpose_apply,
      Matrix.of_apply]; rcases lt_trichotomy i j with hij | rfl | hji
    · rw [ite_eq_left hij.le, ite_eq_right hij.not_gt, add_zero, wignerRealCoord_of_lt M hij]
    · rw [ite_eq_left le_rfl, ite_eq_right (lt_irrefl i), add_zero, wignerRealCoord_diag]
    · rw [ite_eq_right hji.not_ge, ite_eq_left hji, zero_add, wignerRealCoord_of_lt M hji]
      simpa [Matrix.conjTranspose_apply, Complex.star_def] using
        (congr_arg Complex.re (congr_fun (congr_fun hM i) j)).symm
  have hI_split : Iₘ = V - Vᵀ := by
    ext i j; simp only [Iₘ, V, Matrix.map_apply, Matrix.sub_apply, Matrix.transpose_apply,
      Matrix.of_apply]; rcases lt_trichotomy i j with hij | rfl | hji
    · rw [ite_eq_left hij, ite_eq_right hij.not_gt, sub_zero, wignerRealCoord_of_gt M hij]
    · rw [ite_eq_right (lt_irrefl i), sub_self]
      have h := congr_arg Complex.im (congr_fun (congr_fun hM i) i)
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h; linarith
    · rw [ite_eq_right hji.not_gt, ite_eq_left hji, zero_sub, wignerRealCoord_of_gt M hji]
      simpa [Matrix.conjTranspose_apply, Complex.star_def] using
        (congr_arg Complex.im (congr_fun (congr_fun hM i) j)).symm
  have hT (B : Matrix (Fin N) (Fin N) ℝ) : ‖Bᵀ‖ = ‖B‖ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
  have hR_le : ‖R‖ ≤ ‖U‖ + ‖U₀‖ := by rw [hR_split, ← hT U₀]; exact norm_add_le U U₀ᵀ
  have hI_le : ‖Iₘ‖ ≤ 2 * ‖V‖ := by rw [hI_split]; linarith [norm_sub_le V Vᵀ, hT V]
  have hadd : ‖M‖ ≤ ‖R.map Complex.ofReal‖ + ‖Iₘ.map Complex.ofReal‖ := by
    rw [hM_split]
    simpa [norm_smul] using norm_add_le (R.map Complex.ofReal) (Complex.I • Iₘ.map Complex.ofReal)
  linarith [l2_opNorm_map_ofReal_le R, l2_opNorm_map_ofReal_le Iₘ]
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
/-- Sub-Gaussian `ℓ²` operator-norm tail for complex Hermitian matrices with independent coords. -/
theorem measureReal_hermitian_l2_opNorm_gt_le {M : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hH : ∀ ω, (M ω).IsHermitian)
    (hind : iIndepFun (fun p : Fin N × Fin N ↦ fun ω ↦ wignerRealCoord (M ω) p) P) {K : ℝ≥0}
    (hsub : ∀ p : Fin N × Fin N, HasSubgaussianMGF (fun ω ↦ wignerRealCoord (M ω) p) (K ^ 2) P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | 32 * (K : ℝ) * (2 * Real.sqrt N + t) < ‖M ω‖} ≤ 6 * Real.exp (-(t ^ 2)) := by
  set s : ℝ := 8 * (K : ℝ) * (2 * Real.sqrt N + t)
  have htail {A : Ω → Matrix (Fin N) (Fin N) ℝ}
      (hi : iIndepFun (fun (p : Fin N × Fin N) ω ↦ A ω p.1 p.2) P)
      (hs : ∀ i j, HasSubgaussianMGF (fun ω ↦ A ω i j) (K ^ 2) P) :
      P.real {ω | s < ‖A ω‖} ≤ 2 * Real.exp (-(t ^ 2)) := by
    simpa only [s, Fintype.card_fin, two_mul] using hi.measureReal_matrix_l2_opNorm_gt_le hs ht
  have hite {q : Prop} [Decidable q] {X : Ω → ℝ} (hX : HasSubgaussianMGF X (K ^ 2) P) :
      HasSubgaussianMGF (fun ω ↦ if q then X ω else 0) (K ^ 2) P := by
    split_ifs; exacts [hX, hasSubgaussianMGF_mono HasSubgaussianMGF.fun_zero zero_le]
  let U : Ω → Matrix (Fin N) (Fin N) ℝ := fun ω ↦
    Matrix.of fun i j ↦ if i ≤ j then wignerRealCoord (M ω) (i, j) else 0
  let U₀ : Ω → Matrix (Fin N) (Fin N) ℝ := fun ω ↦
    Matrix.of fun i j ↦ if i < j then wignerRealCoord (M ω) (i, j) else 0
  let V : Ω → Matrix (Fin N) (Fin N) ℝ := fun ω ↦
    Matrix.of fun i j ↦ if i < j then wignerRealCoord (M ω) (j, i) else 0
  have htailU := htail (A := U) (hind.comp (fun p x ↦ if p.1 ≤ p.2 then x else 0)
    (fun p ↦ by split_ifs <;> fun_prop)) fun i j ↦ hite (hsub (i, j))
  have htailU₀ := htail (A := U₀) (hind.comp (fun p x ↦ if p.1 < p.2 then x else 0)
    (fun p ↦ by split_ifs <;> fun_prop)) fun i j ↦ hite (hsub (i, j))
  have htailV := htail (A := V) ((hind.precomp Prod.swap_injective).comp
    (fun p x ↦ if p.1 < p.2 then x else 0) (fun p ↦ by split_ifs <;> fun_prop))
    fun i j ↦ hite (hsub (j, i))
  have hsub_ev : {ω | 32 * (K : ℝ) * (2 * Real.sqrt N + t) < ‖M ω‖} ⊆
      ({ω | s < ‖U ω‖} ∪ {ω | s < ‖U₀ ω‖}) ∪ {ω | s < ‖V ω‖} := by
    intro ω hω; by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnot hω
    have hle := l2_opNorm_hermitian_le_three_real (hH ω)
    have h4s : 4 * s = 32 * (K : ℝ) * (2 * Real.sqrt N + t) := by dsimp only [s]; ring
    linarith [hnot.1.1, hnot.1.2, hnot.2]
  exact (((measureReal_mono hsub_ev).trans (measureReal_union_le _ _)).trans
    (add_le_add (measureReal_union_le _ _) le_rfl)).trans (by linarith)

/-- Sub-Gaussian MGF for every real coordinate of `interpWignerGue A θ`. -/
theorem hasSubgaussianMGF_wignerRealCoord_interpWignerGue (hN : 1 ≤ N)
    {A : Ω → Matrix (Fin N) (Fin N) ℂ} {τ : ℝ} (hτ : 0 < τ)
    (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ A ω i j)
    (hmean : ∀ q : Fin N × Fin N, ∫ ω, wignerRealCoord (A ω) q ∂P = 0)
    (hbound : ∀ ω (q : Fin N × Fin N),
      |wignerRealCoord (A ω) q| ≤ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ) + τ))
    (θ : ℝ) (q : Fin N × Fin N) :
    HasSubgaussianMGF
      (fun p : Ω × (Fin N × Fin N → ℝ) ↦ wignerRealCoord (interpWignerGue A θ p) q)
      (⟨(5 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ) + τ), by positivity⟩ ^ 2)
      (P.prod (gaussianMatrixMeasure N)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; have hNge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set L : ℝ := (N : ℝ) ^ (-(1 / 2 : ℝ) + τ); have hL : 0 ≤ L := Real.rpow_nonneg hNpos.le _
  set μp := P.prod (gaussianMatrixMeasure N)
  have hA_sg : HasSubgaussianMGF (fun ω ↦ wignerRealCoord (A ω) q) (⟨(2 * L) ^ 2, sq_nonneg _⟩) P :=
    hasSubgaussianMGF_mono (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (X := fun ω ↦ wignerRealCoord (A ω) q) (a := -(2 * L)) (b := 2 * L)
      (measurable_wignerRealCoord_apply hmeas q).aemeasurable
      (.of_forall fun ω ↦ abs_le.mp (hbound ω q)) (hmean q)) (by
      change (((‖2 * L - -(2 * L)‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) ≤ (2 * L) ^ 2
      simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, NNReal.coe_ofNat, Real.norm_eq_abs,
        sub_neg_eq_add, show 2 * L + 2 * L = 4 * L by ring,
        abs_of_nonneg (by positivity : 0 ≤ 4 * L)]; ring_nf; exact le_rfl)
  have h1 : HasSubgaussianMGF (fun p : Ω × (Fin N × Fin N → ℝ) ↦
      Real.cos θ * wignerRealCoord (A p.1) q) (⟨4 * L ^ 2, by positivity⟩) μp :=
    hasSubgaussianMGF_mono ((HasSubgaussianMGF.of_map measurable_fst.aemeasurable
      ((measurePreserving_fst (μ := P)
        (ν := gaussianMatrixMeasure N)).map_eq.symm ▸ hA_sg)).const_mul (Real.cos θ)) (by
      change Real.cos θ ^ 2 * (2 * L) ^ 2 ≤ 4 * L ^ 2
      nlinarith [Real.cos_sq_le_one θ, sq_nonneg L])
  set σ : ℝ := if q.1 = q.2 then (Real.sqrt N)⁻¹ else (Real.sqrt (2 * (N : ℝ)))⁻¹
  have h2_snd : HasSubgaussianMGF (fun p : Ω × (Fin N × Fin N → ℝ) ↦ p.2 q) 1 μp :=
    HasSubgaussianMGF.of_map measurable_snd.aemeasurable ((measurePreserving_snd (μ := P)
      (ν := gaussianMatrixMeasure N)).map_eq.symm ▸ HasSubgaussianMGF.of_map (X := id)
        (measurable_pi_apply q).aemeasurable ((hasLaw_eval_gaussianMatrixMeasure N q).map_eq.symm ▸
          hasSubgaussianMGF_id_gaussianReal_zero_one))
  have h2 : HasSubgaussianMGF (fun p : Ω × (Fin N × Fin N → ℝ) ↦ Real.sin θ * (σ * p.2 q))
      (⟨L ^ 2, sq_nonneg L⟩) μp :=
    hasSubgaussianMGF_mono ((h2_snd.const_mul (Real.sin θ * σ)).congr (.of_forall fun p ↦ by ring))
      (by
        change (Real.sin θ * σ) ^ 2 * (1 : ℝ) ≤ L ^ 2; rw [mul_one, mul_pow]
        have hLsq : (N : ℝ)⁻¹ ≤ L ^ 2 := by
          rw [show L ^ 2 = (N : ℝ)⁻¹ * (N : ℝ) ^ (2 * τ) by
            dsimp only [L]; rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le,
              ← Real.rpow_neg_one (N : ℝ), ← Real.rpow_add hNpos]; congr 1; push_cast; ring]
          exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hNge1 (by positivity))
        have hσsq : σ ^ 2 ≤ (N : ℝ)⁻¹ := by
          dsimp only [σ]; split_ifs
          · rw [inv_pow, Real.sq_sqrt hNpos.le]
          · rw [inv_pow, Real.sq_sqrt (by positivity)]; exact inv_anti₀ hNpos (by linarith)
        exact ((mul_le_mul_of_nonneg_right (Real.sin_sq_le_one θ) (sq_nonneg σ)).trans_eq
          (one_mul _)).trans (hσsq.trans hLsq))
  refine hasSubgaussianMGF_mono ((h1.add_of_indepFun h2
    (indepFun_prod (measurable_const.mul (measurable_wignerRealCoord_apply hmeas q))
      (measurable_const.mul (measurable_const.mul (measurable_pi_apply q))))).congr
    (.of_forall fun p ↦ (wignerRealCoord_interpWignerGue A θ p q).symm)) ?_
  change (4 * L ^ 2 + L ^ 2 : ℝ) ≤ ((5 / 2 : ℝ) * L) ^ 2; nlinarith [sq_nonneg L]

/-- Exponential `ℓ²` operator-norm tail `32 exp (-N)` for `interpWignerGue` above `300 N^τ`. -/
theorem measureReal_interpWignerGue_l2_opNorm_gt_le (hN : 1 ≤ N)
    {A : Ω → Matrix (Fin N) (Fin N) ℂ} {τ : ℝ} (hτ : 0 < τ) (hH : ∀ ω, (A ω).IsHermitian)
    (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ A ω i j)
    (hind : iIndepFun (fun q : Fin N × Fin N ↦ fun ω ↦ wignerRealCoord (A ω) q) P)
    (hmean : ∀ q : Fin N × Fin N, ∫ ω, wignerRealCoord (A ω) q ∂P = 0)
    (hbound : ∀ ω (q : Fin N × Fin N),
      |wignerRealCoord (A ω) q| ≤ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ) + τ)) (θ : ℝ) :
    (P.prod (gaussianMatrixMeasure N)).real
        {p | 300 * (N : ℝ) ^ τ < ‖interpWignerGue A θ p‖} ≤ 32 * Real.exp (-(N : ℝ)) := by
  let K : ℝ≥0 := ⟨(5 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ) + τ), by positivity⟩
  have htail := measureReal_hermitian_l2_opNorm_gt_le
    (P := P.prod (gaussianMatrixMeasure N)) (M := interpWignerGue A θ)
    (isHermitian_interpWignerGue hH θ) (iIndepFun_wignerRealCoord_interpWignerGue hmeas hind θ)
    (K := K) (fun q ↦ hasSubgaussianMGF_wignerRealCoord_interpWignerGue hN hτ hmeas hmean
      hbound θ q) (t := Real.sqrt N) (Real.sqrt_nonneg N)
  rw [show 32 * (K : ℝ) * (2 * Real.sqrt N + Real.sqrt N) = 240 * (N : ℝ) ^ τ by
      rw [show (K : ℝ) = (5 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ) + τ) from rfl,
        show 32 * ((5 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ) + τ)) * (2 * Real.sqrt N + Real.sqrt N) =
          240 * (Real.sqrt N * (N : ℝ) ^ (-(1 / 2 : ℝ) + τ)) by ring,
        sqrt_mul_rpow_neg_half_add hN τ], Real.sq_sqrt (Nat.cast_nonneg N)] at htail
  have hsub : {p : Ω × (Fin N × Fin N → ℝ) | 300 * (N : ℝ) ^ τ < ‖interpWignerGue A θ p‖} ⊆
      {p : Ω × (Fin N × Fin N → ℝ) | 240 * (N : ℝ) ^ τ < ‖interpWignerGue A θ p‖} := fun p hp ↦ by
    have := Real.rpow_nonneg (Nat.cast_nonneg N) τ; simp only [mem_ofPred_eq] at hp ⊢; linarith
  exact ((measureReal_mono hsub).trans htail).trans (by linarith [Real.exp_pos (-(N : ℝ))])

/-- Exponential `ℓ²` operator-norm tail for `interpWignerGue` on `IsNormalizedTruncWigner`. -/
theorem IsNormalizedTruncWigner.measureReal_interpWignerGue_l2_opNorm_gt_le (hN : 1 ≤ N)
    {A : Ω → Matrix (Fin N) (Fin N) ℂ} {c₂ τ : ℝ} (hτ : 0 < τ)
    (hA : IsNormalizedTruncWigner A P c₂ τ) (θ : ℝ) : (P.prod (gaussianMatrixMeasure N)).real
      {p | 300 * (N : ℝ) ^ τ < ‖interpWignerGue A θ p‖} ≤ 32 * Real.exp (-(N : ℝ)) :=
  ProbabilityTheory.measureReal_interpWignerGue_l2_opNorm_gt_le hN hτ hA.isHermitian
    hA.measurable_apply hA.iIndepFun_coord hA.integral_coord hA.abs_coord_le θ
end SubGaussianHermitianOpNorm
end ProbabilityTheory
