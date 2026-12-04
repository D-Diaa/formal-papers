module

public import PaperLib.MeasureTheory.Group.UnitaryHaar
public import PaperLib.Probability.RandomMatrixUniversality.UnitaryWeylCayley

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

/-!
# Weyl Integration Formula on $\mathfrak{u}(d)$

Establishes the Weyl integration formula on the Lie algebra of complex skew-Hermitian matrices
$\mathfrak{u}(d)$ (represented via `SkewHermCoord d`) under standard Lean axioms:
1. Skew-Hermitian eigenvalue maps (`isHermitian_neg_I_smul`, `skewHermEigenvalues`,
   `skewHermIncreasingEigenvalues`), continuity via `Matrix.continuous_eigenvalues₀`, unitary
   diagonalization, and full Lebesgue measure of simple spectra (`unitaryWeylChamber d`) via the
   characteristic polynomial resultant and `MvPolynomial.volume_setOfPred_eval_eq_zero`.
2. Constant Haar fiber measure `weylComplexHaarFiberConst d` of the unitary Weyl chart cover over
   every simple-spectrum matrix, using $\sigma$-compactness of the torus-Cayley fiber set and
   positivity on the open identity neighborhood `unitaryCayleyOpenNbhd d`.
3. Ordered and symmetrized Weyl integration formulas `weylIntegration_chamber_lintegral`,
   `weylIntegration_lintegral`, `weylIntegration_integrable_iff`, and `weylIntegration_integral`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Matrix Pointwise Polynomial

namespace ProbabilityTheory

/-! ### 1. Skew-Hermitian eigenvalues, diagonalization, and simple-spectrum full measure -/

/-- Multiplying a skew-Hermitian matrix `B` (`Bᴴ = -B`) by `-Complex.I` yields a Hermitian
matrix. -/
theorem isHermitian_neg_I_smul {d : ℕ} {B : Matrix (Fin d) (Fin d) ℂ} (hB : Bᴴ = -B) :
    ((-Complex.I) • B).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hB]; simp

/-- Any imaginary diagonal matrix `Matrix.diagonal (fun i ↦ (x i : ℂ) * Complex.I)` is
skew-Hermitian. -/
theorem isSkewHermitian_diagonal_I {d : ℕ} (x : Fin d → ℝ) :
    (Matrix.diagonal (fun i ↦ (x i : ℂ) * Complex.I))ᴴ =
      -Matrix.diagonal (fun i ↦ (x i : ℂ) * Complex.I) := by
  ext i j; by_cases hij : i = j <;> simp [hij, Ne.symm]

/-- Eigenvalues of a skew-Hermitian matrix `B` (divided by `i`, i.e., eigenvalues of `(-i) B`),
ordered nonincreasingly as given by `Matrix.IsHermitian.eigenvalues`. -/
def skewHermEigenvalues {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ) (hB : Bᴴ = -B) : Fin d → ℝ :=
  (isHermitian_neg_I_smul hB).eigenvalues

/-- Definitional expansion of `ProbabilityTheory.skewHermEigenvalues`. -/
theorem skewHermEigenvalues_def {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ) (hB : Bᴴ = -B) :
    skewHermEigenvalues B hB = (isHermitian_neg_I_smul hB).eigenvalues := (rfl)

/-- Eigenvalues of a skew-Hermitian matrix `B` (divided by `i`, i.e., eigenvalues of `(-i) B`) in
nondecreasing order `ω₀ ≤ ω₁ ≤ ⋯ ≤ ω_{d-1}`. -/
def skewHermIncreasingEigenvalues {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ) (hB : Bᴴ = -B) :
    Fin d → ℝ :=
  fun i ↦ (isHermitian_neg_I_smul hB).eigenvalues₀ (i.rev.cast (Fintype.card_fin d).symm)

/-- Definitional expansion of `ProbabilityTheory.skewHermIncreasingEigenvalues`. -/
theorem skewHermIncreasingEigenvalues_def {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ) (hB : Bᴴ = -B) :
    skewHermIncreasingEigenvalues B hB = fun i ↦
      (isHermitian_neg_I_smul hB).eigenvalues₀ (i.rev.cast (Fintype.card_fin d).symm) := (rfl)

/-- `skewHermIncreasingEigenvalues B hB` is nondecreasing on `Fin d`. -/
theorem monotone_skewHermIncreasingEigenvalues {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)
    (hB : Bᴴ = -B) : Monotone (skewHermIncreasingEigenvalues B hB) := fun _ _ hij ↦
  (isHermitian_neg_I_smul hB).eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)

/-- Continuity of `c ↦ skewHermOfCoord c` from `SkewHermCoord d` to complex matrices. -/
theorem continuous_skewHermOfCoord (d : ℕ) : Continuous (skewHermOfCoord (d := d)) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  rw [show (fun c : SkewHermCoord d ↦ skewHermOfCoord c i j) =
      if hij : i = j then fun c ↦ (c.1 i : ℂ) * Complex.I
      else if hlt : i < j then fun c ↦ c.2 ⟨(i, j), hlt⟩
      else fun c ↦
        -star (c.2 ⟨(j, i), lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hij)⟩) from
    funext fun c ↦ by rw [skewHermOfCoord_def, Matrix.of_apply]; split_ifs <;> rfl]
  split_ifs
  · exact (Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_fst)).mul
      continuous_const
  · exact (continuous_apply _).comp continuous_snd
  · exact ((continuous_apply _).comp continuous_snd).star.neg

/-- Continuity of `c ↦ skewHermIncreasingEigenvalues (skewHermOfCoord c) ...`. -/
theorem continuous_skewHermIncreasingEigenvalues (d : ℕ) :
    Continuous (fun c : SkewHermCoord d ↦
      skewHermIncreasingEigenvalues (skewHermOfCoord c) (skewHermOfCoord_conjTranspose c)) := by
  have hsub : Continuous (fun c : SkewHermCoord d ↦
      (⟨(-Complex.I : ℂ) • skewHermOfCoord c,
        isHermitian_neg_I_smul (skewHermOfCoord_conjTranspose c)⟩ :
        {A : Matrix (Fin d) (Fin d) ℂ // A.IsHermitian})) :=
    (Continuous.smul (continuous_const (y := (-Complex.I : ℂ)))
      (continuous_skewHermOfCoord d)).subtype_mk _
  exact continuous_pi fun i ↦ ((continuous_apply (i.rev.cast (Fintype.card_fin d).symm)).comp
    (Matrix.continuous_eigenvalues₀ (n := Fin d) (𝕜 := ℂ))).comp hsub

/-- Unitary conjugation preserves `skewHermIncreasingEigenvalues`. -/
theorem skewHermIncreasingEigenvalues_conj {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ) (hB : Bᴴ = -B)
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    skewHermIncreasingEigenvalues (U.1 * B * U.1ᴴ) (conj_unitary_skewHerm hB U) =
      skewHermIncreasingEigenvalues B hB := by
  have hUhU : U.1ᴴ * U.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  have hchar : ((-Complex.I) • (U.1 * B * U.1ᴴ)).charpoly = ((-Complex.I) • B).charpoly := by
    rw [show (-Complex.I) • (U.1 * B * U.1ᴴ) = U.1 * ((-Complex.I) • B) * U.1ᴴ by
      rw [← Matrix.smul_mul, Matrix.mul_smul], Matrix.charpoly_mul_comm,
      ← Matrix.mul_assoc, hUhU, one_mul]
  have heig : (isHermitian_neg_I_smul (conj_unitary_skewHerm hB U)).eigenvalues₀ =
      (isHermitian_neg_I_smul hB).eigenvalues₀ := List.ofFn_inj.mp <| by
    rw [← (isHermitian_neg_I_smul (conj_unitary_skewHerm hB U)).sort_roots_charpoly_eq_eigenvalues₀,
      ← (isHermitian_neg_I_smul hB).sort_roots_charpoly_eq_eigenvalues₀, hchar]
  funext i; rw [skewHermIncreasingEigenvalues_def, skewHermIncreasingEigenvalues_def, heig]

private lemma neg_I_smul_diagonal_I {d : ℕ} (x : Fin d → ℝ) :
    (-Complex.I) • Matrix.diagonal (fun i ↦ (x i : ℂ) * Complex.I) =
      Matrix.diagonal (fun i ↦ (x i : ℂ)) := by
  ext i j; by_cases hij : i = j <;> simp [hij, smul_eq_mul, mul_comm, ← mul_assoc]

/-- For nondecreasing `x : Fin d → ℝ`, `skewHermIncreasingEigenvalues (i diag(x))` equals `x`. -/
theorem skewHermIncreasingEigenvalues_diagonal {d : ℕ} {x : Fin d → ℝ} (hx : Monotone x) :
    skewHermIncreasingEigenvalues (Matrix.diagonal fun i ↦ (x i : ℂ) * Complex.I)
        (isSkewHermitian_diagonal_I x) = x := by
  let μ : Fin (Fintype.card (Fin d)) → ℝ := fun k ↦ x (k.cast (Fintype.card_fin d)).rev
  let e : Fin d ≃ Fin (Fintype.card (Fin d)) :=
    Fin.revPerm.trans (Fin.castOrderIso (Fintype.card_fin d).symm).toEquiv
  have hroots : ((-Complex.I) • Matrix.diagonal (fun i ↦ (x i : ℂ) * Complex.I)).charpoly.roots =
      Multiset.map (fun k ↦ (μ k : ℂ)) Finset.univ.val := by
    rw [neg_I_smul_diagonal_I, Matrix.charpoly_diagonal, Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    rw [show Multiset.map (fun i ↦ (x i : ℂ)) Finset.univ.val =
        Multiset.map (fun k ↦ (μ k : ℂ)) (Multiset.map e Finset.univ.val) by
      rw [Multiset.map_map]; congr 1; ext j
      have hje : ((e j).cast (Fintype.card_fin d)).rev = j := by simp [e]
      simp [μ, hje]]
    exact congr_arg _ (congr_arg Finset.val (Finset.map_univ_equiv e))
  have heig : (isHermitian_neg_I_smul (isSkewHermitian_diagonal_I x)).eigenvalues₀ = μ := by
    have hsort :=
      (isHermitian_neg_I_smul (isSkewHermitian_diagonal_I x)).sort_roots_charpoly_eq_eigenvalues₀
    rw [hroots, Multiset.map_map,
      show (RCLike.re ∘ fun k ↦ (μ k : ℂ)) = μ from funext fun _ ↦ rfl] at hsort
    refine List.ofFn_inj.mp (hsort.symm.trans ?_); rw [Fin.univ_val_map, Multiset.coe_sort]
    exact List.mergeSort_of_pairwise (List.pairwise_ofFn.mpr fun _ _ hij ↦
      decide_eq_true (hx (Fin.rev_le_rev.mpr hij.le)))
  funext i; rw [skewHermIncreasingEigenvalues_def, heig]; simp [μ]

/-- `skewHermIncreasingEigenvalues B hB` agrees with `(isHermitian_neg_I_smul hB).eigenvalues`
up to a permutation of `Fin d`. -/
theorem skewHermIncreasingEigenvalues_eq_eigenvalues_comp {d : ℕ}
    (B : Matrix (Fin d) (Fin d) ℂ) (hB : Bᴴ = -B) :
    ∃ e : Fin d ≃ Fin d, ∀ i : Fin d,
      skewHermIncreasingEigenvalues B hB i = (isHermitian_neg_I_smul hB).eigenvalues (e i) := by
  let e : Fin d ≃ Fin d := Fin.revPerm.trans
    ((Fin.castOrderIso (Fintype.card_fin d).symm).toEquiv.trans
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))))
  exact ⟨e, fun i ↦ by
    rw [skewHermIncreasingEigenvalues_def, Matrix.IsHermitian.eigenvalues]
    simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply]; rfl⟩

/-- Every complex skew-Hermitian matrix `B` is unitarily conjugate to
`Matrix.diagonal (fun i ↦ (skewHermIncreasingEigenvalues B hB i : ℂ) * Complex.I)`. -/
theorem exists_unitary_diag_skewHermIncreasingEigenvalues {d : ℕ}
    (B : Matrix (Fin d) (Fin d) ℂ) (hB : Bᴴ = -B) :
    ∃ V : Matrix.unitaryGroup (Fin d) ℂ,
      B = V.1 *
        Matrix.diagonal (fun i ↦ (skewHermIncreasingEigenvalues B hB i : ℂ) * Complex.I) *
        V.1ᴴ := by
  set hH := isHermitian_neg_I_smul hB
  obtain ⟨e, he⟩ := skewHermIncreasingEigenvalues_eq_eigenvalues_comp B hB
  let P : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i k ↦ if i = e k then 1 else 0
  have hP_mem : P ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]; ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, P, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e.symm i)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
      by_cases hij : i = j <;> simp [hij, Ne.symm]
    · exact fun k _ hk ↦ by
        simp [show i ≠ e k from fun h ↦ hk (by rw [h, Equiv.symm_apply_apply])]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  refine ⟨hH.eigenvectorUnitary * ⟨P, hP_mem⟩, ?_⟩
  have hspec : (-Complex.I) • B = hH.eigenvectorUnitary.1 *
      Matrix.diagonal (fun j ↦ (hH.eigenvalues j : ℂ)) * hH.eigenvectorUnitary.1ᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hH.spectral_theorem
  have hPdiag : P * Matrix.diagonal (fun i ↦ (skewHermIncreasingEigenvalues B hB i : ℂ)) * Pᴴ =
      Matrix.diagonal (fun j ↦ (hH.eigenvalues j : ℂ)) := by
    ext i j; rw [Matrix.mul_apply]; simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, P,
      Matrix.of_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single (e.symm i)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
      by_cases hij : i = j <;> simp [hij, Ne.symm, he]
    · exact fun k _ hk ↦ by
        simp [show i ≠ e k from fun h ↦ hk (by rw [h, Equiv.symm_apply_apply])]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hH_eq : (-Complex.I) • B = (hH.eigenvectorUnitary.1 * P) *
      Matrix.diagonal (fun i ↦ (skewHermIncreasingEigenvalues B hB i : ℂ)) *
      (hH.eigenvectorUnitary.1 * P)ᴴ := by
    rw [Matrix.conjTranspose_mul]
    calc (-Complex.I) • B
        = hH.eigenvectorUnitary.1 *
            (P * Matrix.diagonal (fun i ↦ (skewHermIncreasingEigenvalues B hB i : ℂ)) * Pᴴ) *
            hH.eigenvectorUnitary.1ᴴ := by rw [hPdiag]; exact hspec
      _ = _ := by simp only [Matrix.mul_assoc]
  calc B = Complex.I • ((-Complex.I) • B) := by rw [smul_smul]; simp
    _ = (hH.eigenvectorUnitary * ⟨P, hP_mem⟩).1 *
          Matrix.diagonal (fun i ↦ (skewHermIncreasingEigenvalues B hB i : ℂ) * Complex.I) *
          (hH.eigenvectorUnitary * ⟨P, hP_mem⟩).1ᴴ := by
        conv_lhs => rw [hH_eq]
        rw [← Matrix.smul_mul, ← Matrix.mul_smul]; congr 2; ext i j
        by_cases hij : i = j <;> simp [hij, mul_comm]

private def skewCoordCLE (d : ℕ) :
    SkewHermCoord d ≃L[ℝ] (Fin d ⊕ ({ij : Fin d × Fin d // ij.1 < ij.2} × Fin 2) → ℝ) where
  toFun c := Sum.elim c.1 (fun pk ↦ if pk.2 = 0 then (c.2 pk.1).re else (c.2 pk.1).im)
  invFun z := (fun i ↦ z (Sum.inl i),
    fun p ↦ (z (Sum.inr (p, 0)) : ℂ) + (z (Sum.inr (p, 1)) : ℂ) * Complex.I)
  map_add' _ _ := funext fun α ↦ match α with
    | Sum.inl _ => rfl | Sum.inr (_, k) => by fin_cases k <;> rfl
  map_smul' _ _ := funext fun α ↦ match α with
    | Sum.inl _ => rfl | Sum.inr (_, k) => by fin_cases k <;> simp [Complex.real_smul]
  left_inv c := Prod.ext rfl (funext fun p ↦ Complex.re_add_im _)
  right_inv z := funext fun α ↦ match α with
    | Sum.inl _ => rfl | Sum.inr (_, k) => by fin_cases k <;> simp
  continuous_toFun := continuous_pi fun α ↦ match α with
    | Sum.inl i => (continuous_apply i).comp continuous_fst
    | Sum.inr (p, k) => (by
        fin_cases k
        · exact Complex.continuous_re.comp ((continuous_apply p).comp continuous_snd)
        · exact Complex.continuous_im.comp ((continuous_apply p).comp continuous_snd))
  continuous_invFun := (continuous_pi fun i ↦ continuous_apply (Sum.inl i)).prodMk
    (continuous_pi fun p ↦ (Complex.continuous_ofReal.comp
      (continuous_apply (Sum.inr (p, 0)))).add
      ((Complex.continuous_ofReal.comp (continuous_apply (Sum.inr (p, 1)))).mul continuous_const))

private lemma measurePreserving_skewCoordCLE_volume (d : ℕ) :
    MeasurePreserving (skewCoordCLE d).toHomeomorph.toMeasurableEquiv volume volume := by
  let eProd : ((Fin d → ℝ) × ({ij : Fin d × Fin d // ij.1 < ij.2} → (Fin 2 → ℝ))) ≃ᵐ
      (Fin d ⊕ ({ij : Fin d × Fin d // ij.1 < ij.2} × Fin 2) → ℝ) :=
    { toFun := fun c ↦ Sum.elim c.1 (fun pk ↦ c.2 pk.1 pk.2)
      invFun := fun z ↦ (fun i ↦ z (Sum.inl i), fun p k ↦ z (Sum.inr (p, k)))
      left_inv := fun _ ↦ Prod.ext rfl rfl
      right_inv := fun _ ↦ funext fun α ↦ by rcases α with i | ⟨p, k⟩ <;> rfl
      measurable_toFun := measurable_pi_iff.mpr fun α ↦ by
        rcases α with i | ⟨p, k⟩
        · exact (measurable_pi_apply i).comp measurable_fst
        · exact (measurable_pi_apply k).comp ((measurable_pi_apply p).comp measurable_snd)
      measurable_invFun := (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _).prodMk
        (measurable_pi_iff.mpr fun p ↦ measurable_pi_iff.mpr fun k ↦ measurable_pi_apply _) }
  have heProd_mp : MeasurePreserving eProd volume volume := ⟨eProd.measurable, Eq.symm <|
    Measure.pi_eq fun s hs ↦ by
      rw [Measure.map_apply eProd.measurable (MeasurableSet.univ_pi hs),
        show eProd ⁻¹' Set.univ.pi s = (Set.univ.pi fun i ↦ s (Sum.inl i)) ×ˢ
          (Set.univ.pi fun p ↦ Set.univ.pi fun k ↦ s (Sum.inr (p, k))) by
        ext ⟨x, y⟩; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
          Set.mem_prod, eProd, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
        exact ⟨fun h ↦ ⟨fun i ↦ h _, fun p k ↦ h _⟩,
          fun ⟨h1, h2⟩ α ↦ by rcases α with i | ⟨p, k⟩; exacts [h1 i, h2 p k]⟩]
      change ((volume : Measure (Fin d → ℝ)).prod
          (volume : Measure ({ij : Fin d × Fin d // ij.1 < ij.2} → (Fin 2 → ℝ)))) _ = _
      rw [Measure.prod_prod, volume_pi_pi, volume_pi_pi]; simp_rw [volume_pi_pi]
      rw [Fintype.prod_sum_type, Fintype.prod_prod_type]⟩
  rw [show ⇑(skewCoordCLE d).toHomeomorph.toMeasurableEquiv =
      eProd ∘ Prod.map id (MeasurableEquiv.piCongrRight fun _ ↦ Complex.measurableEquivPi) by
    funext c; ext α; rcases α with i | ⟨p, k⟩
    · rfl
    · change (skewCoordCLE d) c (Sum.inr (p, k)) = Complex.measurableEquivPi (c.2 p) k
      rw [Complex.measurableEquivPi_apply]; fin_cases k <;> rfl]
  exact heProd_mp.comp ((MeasurePreserving.id volume).prod
    (MeasureTheory.volume_preserving_pi fun _ ↦ Complex.volume_preserving_equiv_pi))

/-- Lebesgue measure `volume` on `SkewHermCoord d` is an additive Haar measure. -/
theorem isAddHaarMeasure_skewHermCoord (d : ℕ) :
    (volume : Measure (SkewHermCoord d)).IsAddHaarMeasure := by
  rw [(measurePreserving_skewCoordCLE_volume d).symm.map_eq.symm]
  exact (skewCoordCLE d).symm.isAddHaarMeasure_map volume

private def skewHermPolyMatrix (d : ℕ) :
    Matrix (Fin d) (Fin d)
      (MvPolynomial (Fin d ⊕ ({ij : Fin d × Fin d // ij.1 < ij.2} × Fin 2)) ℂ) :=
  Matrix.of fun i j ↦
    if hij : i = j then MvPolynomial.X (Sum.inl i)
    else if hlt : i < j then
      MvPolynomial.X (Sum.inr (⟨(i, j), hlt⟩, 1)) -
        MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inr (⟨(i, j), hlt⟩, 0))
    else
      MvPolynomial.X (Sum.inr (⟨(j, i), lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij)⟩, 1)) +
        MvPolynomial.C Complex.I *
          MvPolynomial.X (Sum.inr (⟨(j, i), lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij)⟩, 0))

private def skewDiscPoly (d : ℕ) :
    MvPolynomial (Fin d ⊕ ({ij : Fin d × Fin d // ij.1 < ij.2} × Fin 2)) ℂ :=
  Polynomial.resultant (skewHermPolyMatrix d).charpoly
    (Polynomial.derivative (skewHermPolyMatrix d).charpoly) d (d - 1)

private lemma eval_skewDiscPoly {d : ℕ} (c : SkewHermCoord d) :
    MvPolynomial.eval (fun α ↦ (skewCoordCLE d c α : ℂ)) (skewDiscPoly d) =
      ∏ i : Fin d, ∏ j ∈ Finset.univ.erase i,
        (((isHermitian_neg_I_smul (skewHermOfCoord_conjTranspose c)).eigenvalues i : ℂ) -
          ((isHermitian_neg_I_smul (skewHermOfCoord_conjTranspose c)).eigenvalues j : ℂ)) := by
  set φ : MvPolynomial (Fin d ⊕ ({ij : Fin d × Fin d // ij.1 < ij.2} × Fin 2)) ℂ →+* ℂ :=
    MvPolynomial.eval (fun α ↦ (skewCoordCLE d c α : ℂ))
  set A : Matrix (Fin d) (Fin d) ℂ := (-Complex.I) • skewHermOfCoord c
  set hA := isHermitian_neg_I_smul (skewHermOfCoord_conjTranspose c)
  have hmap : (skewHermPolyMatrix d).map φ = A := by
    ext i j; simp only [Matrix.map_apply, skewHermPolyMatrix, Matrix.of_apply, A,
      Matrix.smul_apply, smul_eq_mul, skewHermOfCoord_def]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp only [hlt.ne, hlt, ↓reduceDIte, map_sub, map_mul, MvPolynomial.eval_X,
        MvPolynomial.eval_C, φ]; apply Complex.ext <;> simp [skewCoordCLE]
    · simp only [↓reduceDIte, MvPolynomial.eval_X, φ]; apply Complex.ext <;> simp [skewCoordCLE]
    · simp only [hgt.ne', not_lt.mpr hgt.le, ↓reduceDIte, map_add, map_mul, MvPolynomial.eval_X,
        MvPolynomial.eval_C, φ]; apply Complex.ext <;> simp [skewCoordCLE]
  have hdeg : A.charpoly.natDegree = d := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hres : φ (skewDiscPoly d) = Polynomial.resultant A.charpoly
      (Polynomial.derivative A.charpoly) A.charpoly.natDegree (d - 1) := by
    rw [skewDiscPoly, ← Polynomial.resultant_map_map, ← Polynomial.derivative_map,
      ← Matrix.charpoly_map, hmap, hdeg]
  rw [show MvPolynomial.eval (fun α ↦ (skewCoordCLE d c α : ℂ)) (skewDiscPoly d) =
        φ (skewDiscPoly d) from rfl, hres, Polynomial.resultant_eq_prod_eval _ _ _
      ((Polynomial.natDegree_derivative_le _).trans (by rw [hdeg])) hA.splits_charpoly,
    (Matrix.charpoly_monic A).leadingCoeff, one_pow, one_mul, hA.roots_charpoly_eq_eigenvalues]
  simp only [Multiset.map_map, Function.comp_def]
  change ∏ i : Fin d, (Polynomial.derivative A.charpoly).eval (hA.eigenvalues i : ℂ) = _
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [hA.charpoly_eq, Polynomial.derivative_prod_finset]
  change Polynomial.evalRingHom (hA.eigenvalues i : ℂ) _ = _
  rw [map_sum, Finset.sum_eq_single i]
  · simp
  · intro a _ hai; simp only [map_mul, map_prod, Polynomial.coe_evalRingHom]
    change (∏ x ∈ Finset.univ.erase a,
        (Polynomial.X - Polynomial.C (hA.eigenvalues x : ℂ)).eval (hA.eigenvalues i : ℂ)) * _ = 0
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hai.symm, Finset.mem_univ i⟩) (by simp),
      zero_mul]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

private lemma volume_mvPolynomial_complex_real_eval_eq_zero {ι : Type*} [Fintype ι]
    (P : MvPolynomial ι ℂ) (hP : P ≠ 0) :
    volume {z : ι → ℝ | MvPolynomial.eval (fun i ↦ (z i : ℂ)) P = 0} = 0 := by
  classical
  let Pre : MvPolynomial ι ℝ := ∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m).re
  let Pim : MvPolynomial ι ℝ := ∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m).im
  have heval (z : ι → ℝ) : MvPolynomial.eval (fun i ↦ (z i : ℂ)) P =
      (MvPolynomial.eval z Pre : ℂ) + (MvPolynomial.eval z Pim : ℂ) * Complex.I := by
    simp only [MvPolynomial.eval_eq']
    have hcre (m : ι →₀ ℕ) : Pre.coeff m = if m ∈ P.support then (P.coeff m).re else 0 := by
      simp [Pre]
    have hcim (m : ι →₀ ℕ) : Pim.coeff m = if m ∈ P.support then (P.coeff m).im else 0 := by
      simp [Pim]
    have hsub_re : Pre.support ⊆ P.support := fun m hm ↦ by
      rw [MvPolynomial.mem_support_iff] at hm; by_contra h; simp [hcre m, h] at hm
    have hsub_im : Pim.support ⊆ P.support := fun m hm ↦ by
      rw [MvPolynomial.mem_support_iff] at hm; by_contra h; simp [hcim m, h] at hm
    rw [Finset.sum_subset hsub_re
        (fun m _ hm ↦ by rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]),
      Finset.sum_subset hsub_im
        (fun m _ hm ↦ by rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul])]
    simp only [Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_; rw [hcre m, hcim m]; split_ifs
    rw [show (∏ i : ι, (z i : ℂ) ^ m i) = ((∏ i : ι, z i ^ m i : ℝ) : ℂ) by push_cast; rfl]
    apply Complex.ext <;> simp [sub_eq_add_neg]
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hP
  have hcm : P.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  by_cases hre : (P.coeff m).re = 0
  · have hPim : Pim ≠ 0 := fun h0 ↦ hcm (Complex.ext hre <| by
      have h := congr_arg (fun q : MvPolynomial ι ℝ ↦ q.coeff m) h0
      simpa [Pim, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
        AddMonoidAlgebra.coeff_zero, hm] using h)
    exact measure_mono_null (fun z hz ↦ by
      simpa using (congr_arg Complex.im (hz.symm.trans (heval z))).symm)
      (MvPolynomial.volume_setOfPred_eval_eq_zero Pim hPim)
  · have hPre : Pre ≠ 0 := fun h0 ↦ hre <| by
      have h := congr_arg (fun q : MvPolynomial ι ℝ ↦ q.coeff m) h0
      simpa [Pre, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
        AddMonoidAlgebra.coeff_zero, hm] using h
    exact measure_mono_null (fun z hz ↦ by
      simpa using (congr_arg Complex.re (hz.symm.trans (heval z))).symm)
      (MvPolynomial.volume_setOfPred_eval_eq_zero Pre hPre)

/-- The set of skew-Hermitian matrices with repeated eigenvalues has Lebesgue measure zero. -/
theorem volume_skewHermIncreasingEigenvalues_not_mem_chamber (d : ℕ) :
    volume {c : SkewHermCoord d |
      skewHermIncreasingEigenvalues (skewHermOfCoord c) (skewHermOfCoord_conjTranspose c) ∉
        unitaryWeylChamber d} = 0 := by
  by_cases hd2 : 2 ≤ d
  · have hne : skewDiscPoly d ≠ 0 := fun h0 ↦ by
      let c₀ : SkewHermCoord d := (fun i : Fin d ↦ (i : ℝ), 0)
      have hev := eval_skewDiscPoly c₀; rw [h0, map_zero] at hev
      have hmono : StrictMono (fun i : Fin d ↦ (i : ℝ)) := fun _ _ h ↦ Nat.cast_lt.mpr h
      obtain ⟨e, he⟩ := skewHermIncreasingEigenvalues_eq_eigenvalues_comp
        (skewHermOfCoord c₀) (skewHermOfCoord_conjTranspose c₀)
      have hre : skewHermIncreasingEigenvalues (skewHermOfCoord c₀)
          (skewHermOfCoord_conjTranspose c₀) = fun i : Fin d ↦ (i : ℝ) := by
        have h1 := skewHermIncreasingEigenvalues_diagonal hmono.monotone
        convert h1 using 2; ext i j
        simp [c₀, skewHermOfCoord_def, Matrix.diagonal_apply]
      have hinj : Function.Injective
          (isHermitian_neg_I_smul (skewHermOfCoord_conjTranspose c₀)).eigenvalues := fun a b hab ↦
        e.symm.injective (hmono.injective (by
          rw [← congr_fun hre (e.symm a), ← congr_fun hre (e.symm b), he, he,
            Equiv.apply_symm_apply, Equiv.apply_symm_apply, hab]))
      exact (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
        sub_ne_zero.mpr (Complex.ofReal_injective.ne (hinj.ne (Finset.ne_of_mem_erase hj).symm)))
        hev.symm
    have hsub : {c : SkewHermCoord d |
        skewHermIncreasingEigenvalues (skewHermOfCoord c) (skewHermOfCoord_conjTranspose c) ∉
          unitaryWeylChamber d} ⊆
        (skewCoordCLE d).toHomeomorph.toMeasurableEquiv ⁻¹'
          {z | MvPolynomial.eval (fun α ↦ (z α : ℂ)) (skewDiscPoly d) = 0} := fun c hc ↦ by
      change MvPolynomial.eval (fun α ↦ (skewCoordCLE d c α : ℂ)) (skewDiscPoly d) = 0
      rw [eval_skewDiscPoly]
      have hnot : ¬ StrictMono (skewHermIncreasingEigenvalues (skewHermOfCoord c)
          (skewHermOfCoord_conjTranspose c)) := fun h ↦ hc (mem_unitaryWeylChamber_iff.mpr h)
      rw [StrictMono] at hnot; push Not at hnot; obtain ⟨a, b, hab, hge⟩ := hnot
      obtain ⟨e, he⟩ := skewHermIncreasingEigenvalues_eq_eigenvalues_comp
        (skewHermOfCoord c) (skewHermOfCoord_conjTranspose c)
      refine Finset.prod_eq_zero (Finset.mem_univ (e a)) (Finset.prod_eq_zero
        (Finset.mem_erase.mpr ⟨e.injective.ne hab.ne', Finset.mem_univ (e b)⟩) ?_)
      rw [← he a, ← he b, le_antisymm (monotone_skewHermIncreasingEigenvalues (skewHermOfCoord c)
        (skewHermOfCoord_conjTranspose c) hab.le) hge, sub_self]
    refine measure_mono_null hsub ?_
    rw [(measurePreserving_skewCoordCLE_volume d).measure_preimage_equiv]
    exact volume_mvPolynomial_complex_real_eval_eq_zero (skewDiscPoly d) hne
  · rw [show {c : SkewHermCoord d | skewHermIncreasingEigenvalues (skewHermOfCoord c)
        (skewHermOfCoord_conjTranspose c) ∉ unitaryWeylChamber d} = ∅ by
      ext c; simp only [Set.mem_empty_iff_false, iff_false, not_not, Set.mem_ofPred_eq,
        mem_unitaryWeylChamber_iff]; intro i j hij; omega, measure_empty]

/-! ### 2. Chart fiber Haar measure `weylComplexHaarFiberConst` -/

/-- Image of `unitaryWeylChamber d ×ˢ complexCayleyBall d` under `unitaryWeylChart U`. -/
def unitaryWeylChartImage {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) : Set (SkewHermCoord d) :=
  unitaryWeylChart U '' (unitaryWeylChamber d ×ˢ complexCayleyBall d)

/-- Definitional expansion of `ProbabilityTheory.unitaryWeylChartImage`. -/
theorem unitaryWeylChartImage_def {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    unitaryWeylChartImage U =
      unitaryWeylChart U '' (unitaryWeylChamber d ×ˢ complexCayleyBall d) := (rfl)

/-- Equivariance of `unitaryWeylChartImage`:
`c ∈ unitaryWeylChartImage U ↔ adSkewCLM U⁻¹ c ∈ unitaryWeylChartImage 1`. -/
theorem mem_unitaryWeylChartImage_iff_adSkewCLM {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (c : SkewHermCoord d) :
    c ∈ unitaryWeylChartImage U ↔ adSkewCLM U⁻¹ c ∈ unitaryWeylChartImage 1 := by
  rw [unitaryWeylChartImage_def, unitaryWeylChartImage_def]; constructor
  · rintro ⟨xk, hxk, rfl⟩
    exact ⟨xk, hxk, by rw [unitaryWeylChart_eq_adSkewCLM U xk, unitaryWeylChart_eq_adSkewCLM 1 xk,
      adSkewCLM_inv_apply, adSkewCLM_one]⟩
  · rintro ⟨xk, hxk, h⟩
    rw [unitaryWeylChart_eq_adSkewCLM 1 xk, adSkewCLM_one] at h
    exact ⟨xk, hxk, by rw [unitaryWeylChart_eq_adSkewCLM U xk, h, adSkewCLM_apply_inv]⟩

/-- `unitaryWeylChartImage U` is Borel measurable. -/
theorem measurableSet_unitaryWeylChartImage (d : ℕ) (U : Matrix.unitaryGroup (Fin d) ℂ) :
    MeasurableSet (unitaryWeylChartImage U) :=
  measurable_image_of_fderivWithin
    ((isOpen_unitaryWeylChamber d).measurableSet.prod (isOpen_complexCayleyBall d).measurableSet)
    (fun p _ ↦ (hasFDerivAt_unitaryWeylChart U p).hasFDerivWithinAt) (injOn_unitaryWeylChart U)

/-- Joint continuity of `(U, c) ↦ adSkewCLM U⁻¹ c`. -/
theorem continuous_adSkew_inv_uncurry (d : ℕ) :
    Continuous (fun p : Matrix.unitaryGroup (Fin d) ℂ × SkewHermCoord d ↦
      adSkewCLM p.1⁻¹ p.2) := by
  have hU : Continuous (fun p : Matrix.unitaryGroup (Fin d) ℂ × SkewHermCoord d ↦ p.1.1) :=
    continuous_subtype_val.comp continuous_fst
  have hUh : Continuous (fun p : Matrix.unitaryGroup (Fin d) ℂ × SkewHermCoord d ↦ p.1.1ᴴ) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      continuous_star.comp ((continuous_apply i).comp ((continuous_apply j).comp hU))
  have hmat := (hUh.mul ((continuous_skewHermOfCoord d).comp continuous_snd)).mul hU
  rw [show (fun p : Matrix.unitaryGroup (Fin d) ℂ × SkewHermCoord d ↦ adSkewCLM p.1⁻¹ p.2) =
      fun p ↦ (fun i : Fin d ↦ ((p.1.1ᴴ * skewHermOfCoord p.2 * p.1.1) i i).im,
        fun q : {ij : Fin d × Fin d // ij.1 < ij.2} ↦
          (p.1.1ᴴ * skewHermOfCoord p.2 * p.1.1) q.1.1 q.1.2) by
    funext ⟨U, c⟩; rw [adSkewCLM_def, coordOfSkewHerm_def,
      show (U⁻¹).1 = U.1ᴴ from Matrix.star_eq_conjTranspose U.1,
      Matrix.conjTranspose_conjTranspose]]
  exact (continuous_pi fun i ↦ Complex.continuous_im.comp
      ((continuous_apply i).comp ((continuous_apply i).comp hmat))).prodMk
    (continuous_pi fun q : {ij : Fin d × Fin d // ij.1 < ij.2} ↦
      (continuous_apply q.1.2).comp ((continuous_apply q.1.1).comp hmat))

private lemma measurableSet_unitaryWeylChartImage_uncurry (d : ℕ) :
    MeasurableSet {p : Matrix.unitaryGroup (Fin d) ℂ × SkewHermCoord d |
      p.2 ∈ unitaryWeylChartImage p.1} := by
  rw [show {p : Matrix.unitaryGroup (Fin d) ℂ × SkewHermCoord d |
      p.2 ∈ unitaryWeylChartImage p.1} = (fun p ↦ adSkewCLM p.1⁻¹ p.2) ⁻¹' unitaryWeylChartImage 1
    from Set.ext fun ⟨U, c⟩ ↦ mem_unitaryWeylChartImage_iff_adSkewCLM U c]
  exact (continuous_adSkew_inv_uncurry d).measurable (measurableSet_unitaryWeylChartImage d 1)

/-- Fiber set `unitaryTorus (Fin d) * (cayleyUnitaryComplex '' complexCayleyBall d)⁻¹` in `U(d)`.
-/
def unitaryCayleyFiberSet (d : ℕ) : Set (Matrix.unitaryGroup (Fin d) ℂ) :=
  (TauCeti.unitaryTorus (Fin d) : Set (Matrix.unitaryGroup (Fin d) ℂ)) *
    (cayleyUnitaryComplex '' complexCayleyBall d)⁻¹

/-- Definitional expansion of `ProbabilityTheory.unitaryCayleyFiberSet`. -/
theorem unitaryCayleyFiberSet_def (d : ℕ) :
    unitaryCayleyFiberSet d =
      (TauCeti.unitaryTorus (Fin d) : Set (Matrix.unitaryGroup (Fin d) ℂ)) *
        (cayleyUnitaryComplex '' complexCayleyBall d)⁻¹ := (rfl)

/-- The diagonal unitary torus `TauCeti.unitaryTorus (Fin d)` is compact in `U(d)`. -/
theorem isCompact_unitaryTorus (d : ℕ) :
    IsCompact (TauCeti.unitaryTorus (Fin d) : Set (Matrix.unitaryGroup (Fin d) ℂ)) := by
  rw [show (TauCeti.unitaryTorus (Fin d) : Set (Matrix.unitaryGroup (Fin d) ℂ)) =
      Set.range (TauCeti.unitaryTorusHom (Fin d)) by
    ext U; simp [TauCeti.mem_unitaryTorus_iff_exists_unitaryTorusHom, eq_comm]]
  exact isCompact_range TauCeti.continuous_unitaryTorusHom

/-- `unitaryCayleyFiberSet d` is $\sigma$-compact, hence Borel measurable in `U(d)`. -/
theorem measurableSet_unitaryCayleyFiberSet (d : ℕ) :
    MeasurableSet (unitaryCayleyFiberSet d) := by
  let r : ℝ := (2 * ((d : ℝ) + 1))⁻¹; have hr_pos : 0 < r := by positivity
  let B : ℕ → Set ({ij : Fin d × Fin d // ij.1 < ij.2} → ℂ) :=
    fun n ↦ Metric.closedBall 0 (r * ((n : ℝ) / ((n : ℝ) + 1)))
  have hball_eq : complexCayleyBall d = ⋃ n : ℕ, B n := by
    ext k; simp only [mem_complexCayleyBall_iff, Set.mem_iUnion, B, Metric.mem_closedBall,
      dist_zero_right]; constructor
    · intro hk
      have hnorm_lt : ‖k‖ < r := by
        by_cases hne : Nonempty {ij : Fin d × Fin d // ij.1 < ij.2}
        · obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr hne)
            (fun q ↦ ‖k q‖)
          exact ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun q ↦
            hp ▸ Finset.le_sup' (fun q ↦ ‖k q‖) (Finset.mem_univ q)).trans_lt (hk p)
        · have : IsEmpty {ij : Fin d × Fin d // ij.1 < ij.2} := not_nonempty_iff.mp hne
          rw [Pi.norm_def]; simp [hr_pos]
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hnorm_lt) hr_pos)
      refine ⟨n, ?_⟩; rw [one_div, lt_div_iff₀ hr_pos] at hn
      have h1 : r / ((n : ℝ) + 1) < r - ‖k‖ := by rw [div_eq_mul_inv, mul_comm]; exact hn
      calc ‖k‖ ≤ r - r / ((n : ℝ) + 1) := by linarith
        _ = r * ((n : ℝ) / ((n : ℝ) + 1)) := by field_simp; ring
    · rintro ⟨n, hn⟩ p; exact (norm_le_pi_norm k p).trans_lt (hn.trans_lt (by
        rw [mul_lt_iff_lt_one_right hr_pos, div_lt_one (by positivity)]; linarith))
  rw [unitaryCayleyFiberSet_def, hball_eq, Set.image_iUnion,
    show (⋃ n : ℕ, cayleyUnitaryComplex '' B n)⁻¹ = ⋃ n : ℕ, (cayleyUnitaryComplex '' B n)⁻¹ by
      ext x; simp, Set.mul_iUnion]
  exact MeasurableSet.iUnion fun n ↦ ((isCompact_unitaryTorus d).mul
    ((isCompact_closedBall 0 _).image
      (continuous_cayleyUnitaryComplex d)).inv).isClosed.measurableSet

/-- Constant Haar fiber measure `haarProbMeasure d (unitaryCayleyFiberSet d)` of the unitary
Weyl chart cover over every simple-spectrum matrix. -/
def weylComplexHaarFiberConst (d : ℕ) : ℝ≥0∞ :=
  Matrix.UnitaryGroup.haarProbMeasure d (unitaryCayleyFiberSet d)

/-- Definitional expansion of `ProbabilityTheory.weylComplexHaarFiberConst`. -/
theorem weylComplexHaarFiberConst_def (d : ℕ) :
    weylComplexHaarFiberConst d =
      Matrix.UnitaryGroup.haarProbMeasure d (unitaryCayleyFiberSet d) := (rfl)

/-- `weylComplexHaarFiberConst d` is strictly positive and finite for every `d : ℕ`. -/
theorem weylComplexHaarFiberConst_pos_and_ne_top (d : ℕ) :
    0 < weylComplexHaarFiberConst d ∧ weylComplexHaarFiberConst d ≠ ⊤ := by
  rw [weylComplexHaarFiberConst_def]
  obtain ⟨W, hW_open, h1W, hW_sub⟩ := exists_open_nhd_one_subset_torus_mul_inv_cayley d
  exact ⟨(hW_open.measure_pos _ ⟨1, h1W⟩).trans_le (measure_mono hW_sub), measure_ne_top _ _⟩

/-- For every simple-spectrum skew-Hermitian matrix `c`, the Haar measure of unitary frames `U`
for which `c ∈ unitaryWeylChartImage U` equals `weylComplexHaarFiberConst d`. -/
theorem lintegral_haar_indicator_unitaryWeylChartImage {d : ℕ} {c : SkewHermCoord d}
    (hc : skewHermIncreasingEigenvalues (skewHermOfCoord c) (skewHermOfCoord_conjTranspose c) ∈
      unitaryWeylChamber d) :
    ∫⁻ U : Matrix.unitaryGroup (Fin d) ℂ,
      (unitaryWeylChartImage U).indicator (fun _ ↦ (1 : ℝ≥0∞)) c
        ∂(Matrix.UnitaryGroup.haarProbMeasure d) = weylComplexHaarFiberConst d := by
  set x := skewHermIncreasingEigenvalues (skewHermOfCoord c) (skewHermOfCoord_conjTranspose c)
  obtain ⟨V₀, hV₀⟩ := exists_unitary_diag_skewHermIncreasingEigenvalues
    (skewHermOfCoord c) (skewHermOfCoord_conjTranspose c)
  have hfiber : {U : Matrix.unitaryGroup (Fin d) ℂ | c ∈ unitaryWeylChartImage U} =
      (fun U ↦ V₀⁻¹ * U) ⁻¹' unitaryCayleyFiberSet d := by
    ext U; change c ∈ unitaryWeylChartImage U ↔ V₀⁻¹ * U ∈ unitaryCayleyFiberSet d
    rw [unitaryWeylChartImage_def, unitaryCayleyFiberSet_def]; constructor
    · rintro ⟨⟨x', k⟩, ⟨hx', hk⟩, hEq⟩
      have hmat := congr_arg skewHermOfCoord hEq; rw [skewHermOfCoord_unitaryWeylChart] at hmat
      have hxx' : x' = x := by
        have h1 := skewHermIncreasingEigenvalues_conj
          (Matrix.diagonal fun i ↦ (x' i : ℂ) * Complex.I)
          (isSkewHermitian_diagonal_I x') (U * cayleyUnitaryComplex k)
        rw [skewHermIncreasingEigenvalues_diagonal
          (mem_unitaryWeylChamber_iff.mp hx').monotone] at h1
        exact h1.symm.trans (by congr 1)
      subst hxx'; set Q := cayleyUnitaryComplex k; set W := V₀⁻¹ * (U * Q)
      have hV0h : V₀.1ᴴ * V₀.1 = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp V₀.2
      have hUQh : (U * Q).1ᴴ * (U * Q).1 = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (U * Q).2
      have hWval : W.1 = V₀.1ᴴ * (U * Q).1 := by
        change (V₀⁻¹).1 * (U * Q).1 = _
        rw [show (V₀⁻¹).1 = V₀.1ᴴ from Matrix.star_eq_conjTranspose V₀.1]
      have hcomm : W.1 * Matrix.diagonal (fun i ↦ (x i : ℂ) * Complex.I) =
          Matrix.diagonal (fun i ↦ (x i : ℂ) * Complex.I) * W.1 := by
        have hconj := congr_arg (fun M ↦ V₀.1ᴴ * M * (U * Q).1) (hmat.trans hV₀)
        dsimp only at hconj
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hUQh, Matrix.mul_one] at hconj
        calc W.1 * Matrix.diagonal (fun i ↦ (x i : ℂ) * Complex.I)
            = V₀.1ᴴ * ((U * Q).1 * Matrix.diagonal (fun i ↦ (x i : ℂ) * Complex.I)) := by
              rw [hWval]; simp only [Matrix.mul_assoc]
          _ = (V₀.1ᴴ * V₀.1) * Matrix.diagonal (fun i ↦ (x i : ℂ) * Complex.I) *
                (V₀.1ᴴ * (U * Q).1) := by simpa [Matrix.mul_assoc] using hconj
          _ = _ := by rw [hV0h, one_mul, hWval]
      have hW_torus : W ∈ TauCeti.unitaryTorus (Fin d) := by
        rw [TauCeti.mem_unitaryTorus_iff]; intro i j hij
        have h := congr_fun (congr_fun hcomm i) j
        simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at h
        have hne : ((x j : ℂ) - (x i : ℂ)) * Complex.I ≠ 0 := mul_ne_zero
          (sub_ne_zero.mpr (Complex.ofReal_injective.ne
            ((mem_unitaryWeylChamber_iff.mp hc).injective.ne hij).symm)) Complex.I_ne_zero
        exact (mul_eq_zero.mp (show (((x j : ℂ) - (x i : ℂ)) * Complex.I) * W.1 i j = 0 by
          calc _ = W.1 i j * ((x j : ℂ) * Complex.I) -
                ((x i : ℂ) * Complex.I) * W.1 i j := by ring
            _ = 0 := sub_eq_zero.mpr h)).resolve_left hne
      exact ⟨W, hW_torus, Q⁻¹, Set.mem_inv.mpr ⟨k, hk, by simp [Q]⟩,
        by change W * Q⁻¹ = V₀⁻¹ * U; dsimp only [W]; group⟩
    · rintro ⟨t, ht, q, hq, hEq⟩; obtain ⟨k, hk, hkq⟩ := Set.mem_inv.mp hq
      have hUQ : U * cayleyUnitaryComplex k = V₀ * t := by
        rw [hkq]; calc U * q⁻¹ = V₀ * (V₀⁻¹ * U) * q⁻¹ := by group
          _ = V₀ * (t * q) * q⁻¹ := by rw [← hEq]
          _ = V₀ * t := by group
      obtain ⟨z, hz⟩ := TauCeti.mem_unitaryTorus_iff_exists_unitaryTorusHom.mp ht
      have ht_diag : t.1 * Matrix.diagonal (fun i ↦ (x i : ℂ) * Complex.I) * t.1ᴴ =
          Matrix.diagonal (fun i ↦ (x i : ℂ) * Complex.I) := by
        rw [← hz, TauCeti.coe_unitaryTorusHom, Matrix.diagonal_conjTranspose,
          Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        congr 1; funext i
        have hzz : ((z i : ℂ) * star (z i : ℂ)) = 1 := by
          rw [mul_comm, Complex.star_def, Complex.conj_mul', Circle.norm_coe]; simp
        calc (z i : ℂ) * ((x i : ℂ) * Complex.I) * star (z i : ℂ)
            = ((z i : ℂ) * star (z i : ℂ)) * ((x i : ℂ) * Complex.I) := by ring
          _ = _ := by rw [hzz, one_mul]
      have hmat : skewHermOfCoord (unitaryWeylChart U (x, k)) = skewHermOfCoord c := by
        rw [skewHermOfCoord_unitaryWeylChart, hUQ, hV₀]
        change (V₀.1 * t.1) * Matrix.diagonal (fun i ↦ (x i : ℂ) * Complex.I) *
            (V₀.1 * t.1)ᴴ = _
        rw [Matrix.conjTranspose_mul, show V₀.1 * t.1 *
            Matrix.diagonal (fun i ↦ (x i : ℂ) * Complex.I) * (t.1ᴴ * V₀.1ᴴ) =
            V₀.1 * (t.1 * Matrix.diagonal (fun i ↦ (x i : ℂ) * Complex.I) * t.1ᴴ) * V₀.1ᴴ by
              simp only [Matrix.mul_assoc], ht_diag]
      refine ⟨(x, k), ⟨hc, hk⟩, ?_⟩
      have := congr_arg coordOfSkewHerm hmat
      rwa [coordOfSkewHerm_skewHermOfCoord, coordOfSkewHerm_skewHermOfCoord] at this
  have hind : (fun U : Matrix.unitaryGroup (Fin d) ℂ ↦
      (unitaryWeylChartImage U).indicator (fun _ ↦ (1 : ℝ≥0∞)) c) =
      ((V₀⁻¹ * ·) ⁻¹' unitaryCayleyFiberSet d).indicator 1 := funext fun U ↦ by
    have hiff : c ∈ unitaryWeylChartImage U ↔
        U ∈ (V₀⁻¹ * ·) ⁻¹' unitaryCayleyFiberSet d := by rw [← hfiber]; rfl
    by_cases hU : c ∈ unitaryWeylChartImage U
    · rw [Set.indicator_of_mem hU, Set.indicator_of_mem (hiff.mp hU)]; rfl
    · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem (fun h ↦ hU (hiff.mpr h))]
  rw [hind, lintegral_indicator_one ((show Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ ↦
      V₀⁻¹ * U) from continuous_const.mul continuous_id).measurable
      (measurableSet_unitaryCayleyFiberSet d)), weylComplexHaarFiberConst_def]
  exact measure_preimage_mul (Matrix.UnitaryGroup.haarProbMeasure d) V₀⁻¹
    (unitaryCayleyFiberSet d)

/-! ### 3. Cayley Jacobian integral and Weyl integration formulas on $\mathfrak{u}(d)$ -/

/-- Integral of `|cayleyComplexJacDet k|` over `complexCayleyBall d`. -/
def cayleyComplexJacIntegral (d : ℕ) : ℝ≥0∞ :=
  ∫⁻ k in complexCayleyBall d, ENNReal.ofReal |cayleyComplexJacDet k| ∂volume

/-- Definitional expansion of `ProbabilityTheory.cayleyComplexJacIntegral`. -/
theorem cayleyComplexJacIntegral_def (d : ℕ) :
    cayleyComplexJacIntegral d =
      ∫⁻ k in complexCayleyBall d, ENNReal.ofReal |cayleyComplexJacDet k| ∂volume := (rfl)

/-- `cayleyComplexJacIntegral d` is strictly positive and finite for every `d : ℕ`. -/
theorem cayleyComplexJacIntegral_pos_and_ne_top (d : ℕ) :
    0 < cayleyComplexJacIntegral d ∧ cayleyComplexJacIntegral d ≠ ⊤ := by
  rw [cayleyComplexJacIntegral_def]; constructor
  · set ε : ℝ := |cayleyComplexJacDet (0 : {ij : Fin d × Fin d // ij.1 < ij.2} → ℂ)| / 2
    have hpos0 : 0 < |cayleyComplexJacDet (0 : {ij : Fin d × Fin d // ij.1 < ij.2} → ℂ)| :=
      abs_pos.mpr (cayleyComplexJacDet_zero_pos d).ne'
    let U : Set ({ij : Fin d × Fin d // ij.1 < ij.2} → ℂ) :=
      complexCayleyBall d ∩ {k | ε < |cayleyComplexJacDet k|}
    have hU_open : IsOpen U := (isOpen_complexCayleyBall d).inter
      (isOpen_lt continuous_const (continuous_abs.comp (continuous_cayleyComplexJacDet d)))
    calc (0 : ℝ≥0∞) < ENNReal.ofReal ε * volume U := ENNReal.mul_pos
          (ENNReal.ofReal_pos.mpr (by positivity)).ne'
          (hU_open.measure_pos _ ⟨0, zero_mem_complexCayleyBall d, by
            change ε < |cayleyComplexJacDet 0|; dsimp [ε]; linarith⟩).ne'
      _ = ∫⁻ _ in U, ENNReal.ofReal ε ∂volume := by rw [setLIntegral_const]
      _ ≤ ∫⁻ k in U, ENNReal.ofReal |cayleyComplexJacDet k| ∂volume :=
          setLIntegral_mono' hU_open.measurableSet fun k hk ↦ ENNReal.ofReal_le_ofReal hk.2.le
      _ ≤ _ := lintegral_mono_set Set.inter_subset_left
  · let K : Set ({ij : Fin d × Fin d // ij.1 < ij.2} → ℂ) :=
      Set.univ.pi fun _ ↦ Metric.closedBall (0 : ℂ) (2 * ((d : ℝ) + 1))⁻¹
    have hsub : complexCayleyBall d ⊆ K := fun k hk p _ ↦ by
      rw [mem_complexCayleyBall_iff] at hk
      simpa [Metric.mem_closedBall, dist_zero_right] using (hk p).le
    have hK_cpt : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 _
    obtain ⟨M, hM⟩ := hK_cpt.exists_bound_of_continuousOn
      (continuous_cayleyComplexJacDet d).continuousOn
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK_cpt.measure_lt_top.ne)
      <| calc _ ≤ ∫⁻ k in K, ENNReal.ofReal |cayleyComplexJacDet k| ∂volume :=
          lintegral_mono_set hsub
      _ ≤ ∫⁻ _ in K, ENNReal.ofReal (max M 0) ∂volume := setLIntegral_mono' hK_cpt.measurableSet
          fun k hk ↦ ENNReal.ofReal_le_ofReal ((hM k hk).trans (le_max_left _ _))
      _ = ENNReal.ofReal (max M 0) * volume K := by rw [setLIntegral_const]

/-- Extended nonnegative Weyl normalization constant
`cayleyComplexJacIntegral d / (weylComplexHaarFiberConst d * d!)`. -/
def weylUnitaryConstENN (d : ℕ) : ℝ≥0∞ :=
  cayleyComplexJacIntegral d * (weylComplexHaarFiberConst d)⁻¹ * (d.factorial : ℝ≥0∞)⁻¹

/-- Definitional expansion of `ProbabilityTheory.weylUnitaryConstENN`. -/
theorem weylUnitaryConstENN_def (d : ℕ) :
    weylUnitaryConstENN d =
      cayleyComplexJacIntegral d * (weylComplexHaarFiberConst d)⁻¹ *
        (d.factorial : ℝ≥0∞)⁻¹ := (rfl)

/-- `weylUnitaryConstENN d` is strictly positive and finite for every `d : ℕ`. -/
theorem weylUnitaryConstENN_pos_and_ne_top (d : ℕ) :
    0 < weylUnitaryConstENN d ∧ weylUnitaryConstENN d ≠ ⊤ := by
  obtain ⟨hH_pos, hH_ne⟩ := weylComplexHaarFiberConst_pos_and_ne_top d
  obtain ⟨hJ_pos, hJ_ne⟩ := cayleyComplexJacIntegral_pos_and_ne_top d
  have hf_pos : (0 : ℝ≥0∞) < d.factorial := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have hf_ne : (d.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [weylUnitaryConstENN_def]
  exact ⟨ENNReal.mul_pos (ENNReal.mul_pos hJ_pos.ne' (ENNReal.inv_ne_zero.mpr hH_ne)).ne'
      (ENNReal.inv_ne_zero.mpr hf_ne),
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hJ_ne (ENNReal.inv_ne_top.mpr hH_pos.ne'))
      (ENNReal.inv_ne_top.mpr hf_pos.ne')⟩

/-- Real Weyl normalization constant `C_d > 0` for `weylIntegration_integral`. -/
def weylUnitaryConst (d : ℕ) : ℝ := (weylUnitaryConstENN d).toReal

/-- Definitional expansion of `ProbabilityTheory.weylUnitaryConst`. -/
theorem weylUnitaryConst_def (d : ℕ) :
    weylUnitaryConst d = (weylUnitaryConstENN d).toReal := (rfl)

/-- `weylUnitaryConst d` is strictly positive for every `d : ℕ`. -/
theorem weylUnitaryConst_pos (d : ℕ) : 0 < weylUnitaryConst d :=
  ENNReal.toReal_pos (weylUnitaryConstENN_pos_and_ne_top d).1.ne'
    (weylUnitaryConstENN_pos_and_ne_top d).2

/-- `ENNReal.ofReal (weylUnitaryConst d) = weylUnitaryConstENN d`. -/
@[simp]
theorem ofReal_weylUnitaryConst (d : ℕ) :
    ENNReal.ofReal (weylUnitaryConst d) = weylUnitaryConstENN d :=
  ENNReal.ofReal_toReal (weylUnitaryConstENN_pos_and_ne_top d).2

/-- `skewHermOfCoord (ω, 0)` is the imaginary diagonal matrix `i diag(ω)`. -/
@[simp]
theorem skewHermOfCoord_pair_zero {d : ℕ} (ω : Fin d → ℝ) :
    skewHermOfCoord (ω, (0 : {ij : Fin d × Fin d // ij.1 < ij.2} → ℂ)) =
      Matrix.diagonal (fun i ↦ (ω i : ℂ) * Complex.I) := by
  ext i j; simp only [skewHermOfCoord_def, Matrix.of_apply, Pi.zero_apply, star_zero, neg_zero,
    Matrix.diagonal_apply]
  split_ifs <;> rfl

/-- Core Tonelli + Jacobian Weyl identity relating unitarily invariant integrals on
`SkewHermCoord d` to the Weyl chamber `unitaryWeylChamber d`. -/
theorem weylComplexHaarFiberConst_mul_lintegral_skewHermCoord {d : ℕ}
    {g : SkewHermCoord d → ℝ≥0∞} (hg : Measurable g)
    (hinv : ∀ (U : Matrix.unitaryGroup (Fin d) ℂ) (c : SkewHermCoord d),
      g (adSkewCLM U c) = g c) :
    weylComplexHaarFiberConst d * ∫⁻ c, g c ∂volume =
      cayleyComplexJacIntegral d *
        ∫⁻ ω in unitaryWeylChamber d,
          g (ω, 0) * ENNReal.ofReal
            (∏ p : {ij : Fin d × Fin d // ij.1 < ij.2}, (ω p.1.2 - ω p.1.1) ^ 2) ∂volume := by
  have : (volume : Measure (SkewHermCoord d)).IsAddHaarMeasure :=
    isAddHaarMeasure_skewHermCoord d
  let F : Matrix.unitaryGroup (Fin d) ℂ → SkewHermCoord d → ℝ≥0∞ :=
    fun U c ↦ (unitaryWeylChartImage U).indicator g c
  have hF_meas : Measurable (Function.uncurry F) := by
    rw [show Function.uncurry F =
        {p : Matrix.unitaryGroup (Fin d) ℂ × SkewHermCoord d |
          p.2 ∈ unitaryWeylChartImage p.1}.indicator (fun p ↦ g p.2) from funext fun ⟨U, c⟩ ↦ by
      change (unitaryWeylChartImage U).indicator g c = _
      by_cases hc : c ∈ unitaryWeylChartImage U
      · rw [Set.indicator_of_mem hc, Set.indicator_of_mem (show (U, c) ∈ _ from hc)]
      · rw [Set.indicator_of_notMem hc, Set.indicator_of_notMem (show (U, c) ∉ _ from hc)]]
    exact (hg.comp measurable_snd).indicator (measurableSet_unitaryWeylChartImage_uncurry d)
  have hLHS : ∫⁻ U, ∫⁻ c, F U c ∂volume ∂(Matrix.UnitaryGroup.haarProbMeasure d) =
      weylComplexHaarFiberConst d * ∫⁻ c, g c ∂volume := by
    rw [lintegral_lintegral_swap hF_meas.aemeasurable, ← lintegral_const_mul _ hg]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_iff.mpr (volume_skewHermIncreasingEigenvalues_not_mem_chamber d)] with c hc
    rw [show (fun U ↦ F U c) = fun U ↦
          (unitaryWeylChartImage U).indicator (fun _ ↦ (1 : ℝ≥0∞)) c * g c from funext fun U ↦ by
        change (unitaryWeylChartImage U).indicator g c = _
        by_cases hU : c ∈ unitaryWeylChartImage U
        · rw [Set.indicator_of_mem hU, Set.indicator_of_mem hU, one_mul]
        · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem hU, zero_mul],
      lintegral_mul_const _ (by
        rw [show (fun U : Matrix.unitaryGroup (Fin d) ℂ ↦
            (unitaryWeylChartImage U).indicator (fun _ ↦ (1 : ℝ≥0∞)) c) =
            {U | c ∈ unitaryWeylChartImage U}.indicator (fun _ ↦ 1) from funext fun U ↦ by
          by_cases hU : c ∈ unitaryWeylChartImage U
          · rw [Set.indicator_of_mem hU, Set.indicator_of_mem (show U ∈ _ from hU)]
          · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem (show U ∉ _ from hU)]]
        exact measurable_const.indicator
          ((measurableSet_unitaryWeylChartImage_uncurry d).preimage
            (measurable_id.prodMk measurable_const))),
      lintegral_haar_indicator_unitaryWeylChartImage hc]
  have hinner : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      ∫⁻ c, F U c ∂volume = cayleyComplexJacIntegral d *
        ∫⁻ ω in unitaryWeylChamber d, g (ω, 0) * ENNReal.ofReal
          (∏ p : {ij : Fin d × Fin d // ij.1 < ij.2}, (ω p.1.2 - ω p.1.1) ^ 2) ∂volume := by
    intro U; change ∫⁻ c, (unitaryWeylChartImage U).indicator g c ∂volume = _
    rw [lintegral_indicator (measurableSet_unitaryWeylChartImage d U), unitaryWeylChartImage_def,
      lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure (SkewHermCoord d))
        ((isOpen_unitaryWeylChamber d).measurableSet.prod
          (isOpen_complexCayleyBall d).measurableSet)
        (fun p _ ↦ (hasFDerivAt_unitaryWeylChart U p).hasFDerivWithinAt)
        (injOn_unitaryWeylChart U) g]
    have hcongr : ∫⁻ p in unitaryWeylChamber d ×ˢ complexCayleyBall d,
          ENNReal.ofReal |(unitaryWeylChartFDeriv U p).det| * g (unitaryWeylChart U p)
          ∂(volume : Measure (SkewHermCoord d)) =
        ∫⁻ p in unitaryWeylChamber d ×ˢ complexCayleyBall d,
          (g (p.1, 0) * ENNReal.ofReal
            (∏ q : {ij : Fin d × Fin d // ij.1 < ij.2}, (p.1 q.1.2 - p.1 q.1.1) ^ 2)) *
            ENNReal.ofReal |cayleyComplexJacDet p.2| ∂(volume : Measure (SkewHermCoord d)) := by
      refine setLIntegral_congr_fun ((isOpen_unitaryWeylChamber d).measurableSet.prod
        (isOpen_complexCayleyBall d).measurableSet) fun ⟨ω, k⟩ _ ↦ ?_
      rw [abs_det_unitaryWeylChartFDeriv, show g (unitaryWeylChart U (ω, k)) = g (ω, 0) by
        rw [show unitaryWeylChart U (ω, k) = adSkewCLM (U * cayleyUnitaryComplex k) (ω, 0) by
          rw [unitaryWeylChart_def, adSkewCLM_def, skewHermOfCoord_pair_zero], hinv],
        ENNReal.ofReal_mul (abs_nonneg _)]; ring
    rw [hcongr]; change ∫⁻ p in unitaryWeylChamber d ×ˢ complexCayleyBall d, _
        ∂((volume : Measure (Fin d → ℝ)).prod
          (volume : Measure ({ij : Fin d × Fin d // ij.1 < ij.2} → ℂ))) = _
    rw [← Measure.prod_restrict, lintegral_prod_mul
      (f := fun ω : Fin d → ℝ ↦ g (ω, 0) * ENNReal.ofReal
        (∏ q : {ij : Fin d × Fin d // ij.1 < ij.2}, (ω q.1.2 - ω q.1.1) ^ 2))
      (g := fun k : {ij : Fin d × Fin d // ij.1 < ij.2} → ℂ ↦
        ENNReal.ofReal |cayleyComplexJacDet k|)
      ((hg.comp (measurable_id.prodMk measurable_const)).mul
        (ENNReal.continuous_ofReal.measurable.comp (continuous_finsetProd _
          fun (q : {ij : Fin d × Fin d // ij.1 < ij.2}) _ ↦
            ((continuous_apply q.1.2).sub (continuous_apply q.1.1)).pow 2).measurable)).aemeasurable
      (ENNReal.continuous_ofReal.measurable.comp
        (continuous_abs.comp (continuous_cayleyComplexJacDet d)).measurable).aemeasurable,
      ← cayleyComplexJacIntegral_def, mul_comm]
  rw [← hLHS]; simp_rw [hinner]; rw [lintegral_const, measure_univ, mul_one]

/-- Ordered Weyl integration formula on `unitaryWeylChamber d` (`lintegral` version). -/
theorem weylIntegration_chamber_lintegral {d : ℕ} {g : SkewHermCoord d → ℝ≥0∞}
    (hg : Measurable g)
    (hinv : ∀ (U : Matrix.unitaryGroup (Fin d) ℂ) (c : SkewHermCoord d),
      g (adSkewCLM U c) = g c) :
    ∫⁻ c, g c ∂volume =
      cayleyComplexJacIntegral d * (weylComplexHaarFiberConst d)⁻¹ *
        ∫⁻ ω in unitaryWeylChamber d,
          g (ω, 0) * ENNReal.ofReal
            (∏ p : {ij : Fin d × Fin d // ij.1 < ij.2}, (ω p.1.2 - ω p.1.1) ^ 2) ∂volume := by
  obtain ⟨hH_pos, hH_ne⟩ := weylComplexHaarFiberConst_pos_and_ne_top d
  have hmul := congr_arg ((weylComplexHaarFiberConst d)⁻¹ * ·)
    (weylComplexHaarFiberConst_mul_lintegral_skewHermCoord hg hinv)
  rw [← mul_assoc, ENNReal.inv_mul_cancel hH_pos.ne' hH_ne, one_mul] at hmul; rw [hmul]; ring

private lemma vandermonde_sq_comp_perm {d : ℕ} (ω : Fin d → ℝ) (σ : Equiv.Perm (Fin d)) :
    ∏ p : {ij : Fin d × Fin d // ij.1 < ij.2}, (ω (σ p.1.2) - ω (σ p.1.1)) ^ 2 =
      ∏ p : {ij : Fin d × Fin d // ij.1 < ij.2}, (ω p.1.2 - ω p.1.1) ^ 2 := by
  let f : {ij : Fin d × Fin d // ij.1 < ij.2} → {ij : Fin d × Fin d // ij.1 < ij.2} :=
    fun p ↦ if h : σ p.1.1 < σ p.1.2 then ⟨(σ p.1.1, σ p.1.2), h⟩
      else ⟨(σ p.1.2, σ p.1.1), lt_of_le_of_ne (not_lt.mp h) (σ.injective.ne p.2.ne).symm⟩
  refine Finset.prod_bij (fun p _ ↦ f p) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    (fun p _ ↦ by dsimp only [f]; split_ifs; exacts [rfl, by ring])
  · intro p₁ _ p₂ _ heq; dsimp only [f] at heq; split_ifs at heq
    · exact Subtype.ext (Prod.ext (σ.injective (congr_arg (fun q ↦ q.1.1) heq))
        (σ.injective (congr_arg (fun q ↦ q.1.2) heq)))
    · have hp := p₁.2; rw [σ.injective (congr_arg (fun q ↦ q.1.1) heq),
        σ.injective (congr_arg (fun q ↦ q.1.2) heq)] at hp; exact absurd hp p₂.2.asymm
    · have hp := p₂.2; rw [σ.injective (congr_arg (fun q ↦ q.1.1) heq).symm,
        σ.injective (congr_arg (fun q ↦ q.1.2) heq).symm] at hp; exact absurd hp p₁.2.asymm
    · exact Subtype.ext (Prod.ext (σ.injective (congr_arg (fun q ↦ q.1.2) heq))
        (σ.injective (congr_arg (fun q ↦ q.1.1) heq)))
  · intro q _; by_cases hlt : σ⁻¹ q.1.1 < σ⁻¹ q.1.2
    · refine ⟨⟨(σ⁻¹ q.1.1, σ⁻¹ q.1.2), hlt⟩, Finset.mem_univ _, ?_⟩
      dsimp only [f]; split_ifs with h; exacts [by ext <;> simp,
        absurd (by simpa using q.2 : σ (σ⁻¹ q.1.1) < σ (σ⁻¹ q.1.2)) h]
    · refine ⟨⟨(σ⁻¹ q.1.2, σ⁻¹ q.1.1),
        lt_of_le_of_ne (not_lt.mp hlt) (σ⁻¹.injective.ne q.2.ne).symm⟩, Finset.mem_univ _, ?_⟩
      dsimp only [f]; split_ifs with h
      · exact absurd (by simpa using h : q.1.2 < q.1.1) q.2.asymm
      · ext <;> simp

private lemma diag_comp_perm_eq_adSkewCLM {d : ℕ} (ω : Fin d → ℝ) (σ : Equiv.Perm (Fin d)) :
    (ω ∘ σ, (0 : {ij : Fin d × Fin d // ij.1 < ij.2} → ℂ)) =
      adSkewCLM (Matrix.permutationUnitary σ⁻¹) (ω, 0) := by
  rw [adSkewCLM_def, skewHermOfCoord_pair_zero]; refine Prod.ext (funext fun i ↦ ?_)
    (funext fun p ↦ ?_)
  · rw [coordOfSkewHerm_def]; simp only [Function.comp_apply]
    rw [show (((Matrix.permutationUnitary σ⁻¹).1 *
        Matrix.diagonal (fun j ↦ (ω j : ℂ) * Complex.I) *
        (Matrix.permutationUnitary σ⁻¹).1ᴴ : Matrix (Fin d) (Fin d) ℂ)) i i =
        (ω (σ i) : ℂ) * Complex.I by
      rw [Matrix.mul_apply]; simp only [Matrix.coe_permutationUnitary, Matrix.conjTranspose_apply,
        PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq,
        Matrix.mul_diagonal]
      rw [Finset.sum_eq_single (σ i)]; · simp
      · exact fun b _ hb ↦ by simp [hb.symm]
      · exact fun h ↦ absurd (Finset.mem_univ (σ i)) h]; simp
  · rw [coordOfSkewHerm_def]; symm; dsimp only; rw [Matrix.mul_apply]
    simp only [Matrix.coe_permutationUnitary, Matrix.conjTranspose_apply, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, Matrix.mul_diagonal]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases h1 : σ p.1.1 = b
    · have h2 : σ p.1.2 ≠ b := fun h ↦ p.2.ne (σ.injective (h1.trans h.symm)); simp [h2]
    · simp [h1]

private lemma strictMono_comp_perm_injOn {d : ℕ} {ω : Fin d → ℝ}
    {σ₁ σ₂ : Equiv.Perm (Fin d)} (h1 : StrictMono (ω ∘ σ₁)) (h2 : StrictMono (ω ∘ σ₂)) :
    σ₁ = σ₂ := by
  have hinj : Function.Injective ω := fun a b hab ↦ σ₁⁻¹.injective (h1.injective (by
    change ω (σ₁ (σ₁⁻¹ a)) = ω (σ₁ (σ₁⁻¹ b)); simp [hab]))
  have hsort (σ : Equiv.Perm (Fin d)) (hσ : StrictMono (ω ∘ σ)) :
      (Multiset.map ω Finset.univ.val).sort (· ≤ ·) = List.ofFn (ω ∘ σ) := by
    rw [show Multiset.map ω Finset.univ.val = Multiset.map (ω ∘ σ) Finset.univ.val by
      rw [← Multiset.map_map]
      exact congr_arg _ (congr_arg Finset.val (Finset.map_univ_equiv σ)).symm,
      Fin.univ_val_map, Multiset.coe_sort]
    exact List.mergeSort_of_pairwise
      (List.pairwise_ofFn.mpr fun _ _ hij ↦ decide_eq_true (hσ.monotone hij.le))
  exact Equiv.ext fun i ↦
    hinj (congr_fun (List.ofFn_inj.mp ((hsort σ₁ h1).symm.trans (hsort σ₂ h2))) i)

private lemma exists_perm_strictMono_of_injective {d : ℕ} {ω : Fin d → ℝ}
    (hω : Function.Injective ω) : ∃ σ : Equiv.Perm (Fin d), StrictMono (ω ∘ σ) := by
  let s : Finset ℝ := Finset.univ.image ω
  let e : Fin d ≃o s := s.orderIsoOfFin (by
    rw [Finset.card_image_of_injective _ hω, Finset.card_univ, Fintype.card_fin])
  have hbij : ∀ i : Fin d, ∃ j : Fin d, ω j = (e i : ℝ) := fun i ↦ by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (e i).2; exact ⟨j, hj⟩
  choose f hf using hbij
  have hf_inj : Function.Injective f := fun i₁ i₂ heq ↦
    e.injective (Subtype.ext ((hf i₁).symm.trans (heq ▸ hf i₂)))
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩),
    fun i j hij ↦ ?_⟩
  change ω (f i) < ω (f j); rw [hf i, hf j]; exact e.strictMono hij

/-- The set of non-injective vectors `ω : Fin d → ℝ` has Lebesgue measure zero. -/
theorem volume_not_injective_fin_eq_zero (d : ℕ) :
    volume {ω : Fin d → ℝ | ¬ Function.Injective ω} = 0 := by
  have hsub : {ω : Fin d → ℝ | ¬ Function.Injective ω} ⊆
      ⋃ p : {ij : Fin d × Fin d // ij.1 < ij.2}, {ω : Fin d → ℝ | ω p.1.1 = ω p.1.2} := by
    intro ω hω; dsimp [Function.Injective] at hω; push Not at hω; obtain ⟨i, j, heq, hij⟩ := hω
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact Set.mem_iUnion.mpr ⟨⟨(i, j), hlt⟩, heq⟩
    · exact absurd rfl hij
    · exact Set.mem_iUnion.mpr ⟨⟨(j, i), hgt⟩, heq.symm⟩
  refine measure_mono_null hsub (measure_iUnion_null fun p ↦ ?_)
  let P : MvPolynomial (Fin d) ℝ := MvPolynomial.X p.1.1 - MvPolynomial.X p.1.2
  have hP : P ≠ 0 := fun h0 ↦ by
    have h := congr_arg (MvPolynomial.eval (fun i : Fin d ↦ if i = p.1.1 then (1 : ℝ) else 0)) h0
    simp [P, p.2.ne'] at h
  rw [show {ω : Fin d → ℝ | ω p.1.1 = ω p.1.2} = {ω : Fin d → ℝ | MvPolynomial.eval ω P = 0} by
    ext ω; simp [P, sub_eq_zero]]
  exact MvPolynomial.volume_setOfPred_eval_eq_zero P hP

/-- Symmetrized Weyl integration formula on `Fin d → ℝ` (`lintegral` version). -/
theorem weylIntegration_lintegral {d : ℕ} {g : SkewHermCoord d → ℝ≥0∞} (hg : Measurable g)
    (hinv : ∀ (U : Matrix.unitaryGroup (Fin d) ℂ) (c : SkewHermCoord d), g (adSkewCLM U c) = g c) :
    ∫⁻ c, g c ∂volume =
      ENNReal.ofReal (weylUnitaryConst d) *
        ∫⁻ ω : Fin d → ℝ,
          g (ω, 0) * ENNReal.ofReal
            (∏ p : {ij : Fin d × Fin d // ij.1 < ij.2}, (ω p.1.2 - ω p.1.1) ^ 2) ∂volume := by
  let h : (Fin d → ℝ) → ℝ≥0∞ := fun ω ↦ g (ω, 0) * ENNReal.ofReal
    (∏ p : {ij : Fin d × Fin d // ij.1 < ij.2}, (ω p.1.2 - ω p.1.1) ^ 2)
  let C : Equiv.Perm (Fin d) → Set (Fin d → ℝ) := fun σ ↦ {ω | StrictMono (ω ∘ σ)}
  have he_apply (σ : Equiv.Perm (Fin d)) (ω : Fin d → ℝ) :
      MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) σ⁻¹ ω = ω ∘ σ := funext fun i ↦ by
    change Equiv.piCongrLeft (fun _ ↦ ℝ) σ⁻¹ ω i = ω (σ i)
    simpa [σ.symm_apply_apply i] using
      Equiv.piCongrLeft_apply_apply (fun _ : Fin d ↦ ℝ) σ⁻¹ ω (σ i)
  have hC_eq (σ : Equiv.Perm (Fin d)) :
      C σ = (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) σ⁻¹) ⁻¹' unitaryWeylChamber d := by
    ext ω; change StrictMono (ω ∘ σ) ↔ _
    rw [Set.mem_preimage, he_apply, mem_unitaryWeylChamber_iff]
  have hC_meas (σ : Equiv.Perm (Fin d)) : MeasurableSet (C σ) :=
    hC_eq σ ▸ (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) σ⁻¹).measurable
      (isOpen_unitaryWeylChamber d).measurableSet
  have hUnion : {ω : Fin d → ℝ | Function.Injective ω} = ⋃ σ : Equiv.Perm (Fin d), C σ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, C]
    exact ⟨exists_perm_strictMono_of_injective, fun ⟨σ, hσ⟩ a b hab ↦
      σ⁻¹.injective (hσ.injective (by change ω (σ (σ⁻¹ a)) = ω (σ (σ⁻¹ b)); simp [hab]))⟩
  have hperm_int (σ : Equiv.Perm (Fin d)) :
      ∫⁻ ω in C σ, h ω ∂volume = ∫⁻ ω in unitaryWeylChamber d, h ω ∂volume := by
    let e := MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) σ⁻¹
    have hh_comp (ω : Fin d → ℝ) : h (e ω) = h ω := by
      dsimp only [h]; rw [he_apply, diag_comp_perm_eq_adSkewCLM, hinv]
      simp only [Function.comp_apply]; rw [vandermonde_sq_comp_perm]
    rw [← lintegral_indicator (isOpen_unitaryWeylChamber d).measurableSet,
      ← lintegral_indicator (hC_meas σ), hC_eq σ, ← (volume_measurePreserving_piCongrLeft
        (fun _ : Fin d ↦ ℝ) σ⁻¹).lintegral_comp_emb e.measurableEmbedding
        ((unitaryWeylChamber d).indicator h)]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : e ω ∈ unitaryWeylChamber d
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (Set.mem_preimage.mpr hω), hh_comp]
    · rw [Set.indicator_of_notMem hω,
        Set.indicator_of_notMem (show ω ∉ e ⁻¹' unitaryWeylChamber d from hω)]
  have hsum : ∫⁻ ω, h ω ∂volume =
      (d.factorial : ℝ≥0∞) * ∫⁻ ω in unitaryWeylChamber d, h ω ∂volume := by
    have hsplit := lintegral_add_compl (μ := (volume : Measure (Fin d → ℝ))) h
      (MeasurableSet.iUnion hC_meas)
    rw [setLIntegral_measure_zero (⋃ σ : Equiv.Perm (Fin d), C σ)ᶜ h (by
        rw [show (⋃ σ : Equiv.Perm (Fin d), C σ)ᶜ = {ω : Fin d → ℝ | ¬ Function.Injective ω} by
          rw [← hUnion]; rfl]
        exact volume_not_injective_fin_eq_zero d), add_zero] at hsplit
    rw [← hsplit, lintegral_iUnion hC_meas (fun σ₁ σ₂ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
        hne (strictMono_comp_perm_injOn h1 h2)) _,
      tsum_fintype, Finset.sum_congr rfl (fun σ _ ↦ hperm_int σ), Finset.sum_const,
      Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [weylIntegration_chamber_lintegral hg hinv, ofReal_weylUnitaryConst, weylUnitaryConstENN_def]
  change _ = _ * ∫⁻ ω, h ω ∂volume; rw [hsum]
  have hf_pos : (0 : ℝ≥0∞) < d.factorial := Nat.cast_pos.mpr (Nat.factorial_pos d)
  rw [mul_assoc (cayleyComplexJacIntegral d * (weylComplexHaarFiberConst d)⁻¹),
    ← mul_assoc (d.factorial : ℝ≥0∞)⁻¹,
    ENNReal.inv_mul_cancel hf_pos.ne' (ENNReal.natCast_ne_top _), one_mul]

/-- Integrability equivalence in the symmetrized Weyl integration formula. -/
theorem weylIntegration_integrable_iff {d : ℕ} {g : SkewHermCoord d → ℝ} (hg : Measurable g)
    (hinv : ∀ (U : Matrix.unitaryGroup (Fin d) ℂ) (c : SkewHermCoord d), g (adSkewCLM U c) = g c) :
    Integrable g volume ↔
      Integrable (fun ω : Fin d → ℝ ↦
        g (ω, 0) * ∏ p : {ij : Fin d × Fin d // ij.1 < ij.2}, (ω p.1.2 - ω p.1.1) ^ 2)
        volume := by
  have hlint := weylIntegration_lintegral (g := fun c ↦ ENNReal.ofReal |g c|)
    (ENNReal.continuous_ofReal.measurable.comp (continuous_abs.measurable.comp hg))
    (fun U c ↦ by rw [hinv])
  rw [show (∫⁻ ω : Fin d → ℝ, ENNReal.ofReal |g (ω, 0)| * ENNReal.ofReal
        (∏ p : {ij : Fin d × Fin d // ij.1 < ij.2}, (ω p.1.2 - ω p.1.1) ^ 2) ∂volume) =
      ∫⁻ ω : Fin d → ℝ, ENNReal.ofReal |g (ω, 0) *
        ∏ p : {ij : Fin d × Fin d // ij.1 < ij.2}, (ω p.1.2 - ω p.1.1) ^ 2| ∂volume from
    lintegral_congr fun ω ↦ by
      rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_mul,
        show |∏ p : {ij : Fin d × Fin d // ij.1 < ij.2}, (ω p.1.2 - ω p.1.1) ^ 2| =
          ∏ p : {ij : Fin d × Fin d // ij.1 < ij.2}, (ω p.1.2 - ω p.1.1) ^ 2 from
          abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)]] at hlint
  have hmeas_rhs : Measurable (fun ω : Fin d → ℝ ↦
      g (ω, 0) * ∏ p : {ij : Fin d × Fin d // ij.1 < ij.2}, (ω p.1.2 - ω p.1.1) ^ 2) :=
    (hg.comp (measurable_id.prodMk measurable_const)).mul (continuous_finsetProd _ fun p _ ↦
      ((continuous_apply p.1.2).sub (continuous_apply p.1.1)).pow 2).measurable
  have hC_pos : ENNReal.ofReal (weylUnitaryConst d) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (weylUnitaryConst_pos d)).ne'
  rw [Integrable, Integrable, and_iff_right hg.aestronglyMeasurable,
    and_iff_right hmeas_rhs.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm,
    hasFiniteIntegral_iff_eNorm, lintegral_congr (fun c ↦ Real.eNorm_eq_ofReal_abs (g c)),
    lintegral_congr (fun ω ↦ Real.eNorm_eq_ofReal_abs _), hlint, ENNReal.mul_lt_top_iff]
  exact ⟨fun h ↦ h.elim And.right (fun h0 ↦ h0.elim (absurd · hC_pos)
      (fun h ↦ by rw [h]; exact ENNReal.zero_lt_top)),
    fun h ↦ Or.inl ⟨ENNReal.ofReal_lt_top, h⟩⟩

/-- Bochner Weyl integration formula on `SkewHermCoord d`:
`∫ c, g c ∂volume = weylUnitaryConst d * ∫ ω, g (ω, 0) * ∏_{i < j} (ω_j - ω_i)^2 ∂volume`. -/
theorem weylIntegration_integral {d : ℕ} {g : SkewHermCoord d → ℝ} (hg : Measurable g)
    (hinv : ∀ (U : Matrix.unitaryGroup (Fin d) ℂ) (c : SkewHermCoord d), g (adSkewCLM U c) = g c) :
    ∫ c, g c ∂volume =
      weylUnitaryConst d *
        ∫ ω : Fin d → ℝ,
          g (ω, 0) * ∏ p : {ij : Fin d × Fin d // ij.1 < ij.2}, (ω p.1.2 - ω p.1.1) ^ 2
          ∂volume := by
  by_cases hint : Integrable g volume
  · have hnonneg {h : SkewHermCoord d → ℝ} (hh : Measurable h) (hh_nn : ∀ c, 0 ≤ h c)
        (hh_inv : ∀ (U : Matrix.unitaryGroup (Fin d) ℂ) (c : SkewHermCoord d),
          h (adSkewCLM U c) = h c) (hh_int : Integrable h volume) :
        ∫ c, h c ∂volume = weylUnitaryConst d * ∫ ω : Fin d → ℝ, h (ω, 0) *
          ∏ p : {ij : Fin d × Fin d // ij.1 < ij.2}, (ω p.1.2 - ω p.1.1) ^ 2 ∂volume := by
      have hl := weylIntegration_lintegral (g := fun c ↦ ENNReal.ofReal (h c))
        (ENNReal.continuous_ofReal.measurable.comp hh) (fun U c ↦ by rw [hh_inv])
      have hprod_nn (ω : Fin d → ℝ) :
          0 ≤ ∏ p : {ij : Fin d × Fin d // ij.1 < ij.2}, (ω p.1.2 - ω p.1.1) ^ 2 :=
        Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
      rw [(ofReal_integral_eq_lintegral_ofReal hh_int (ae_of_all _ hh_nn)).symm,
        show ∫⁻ ω, ENNReal.ofReal (h (ω, 0)) * ENNReal.ofReal
            (∏ p : {ij : Fin d × Fin d // ij.1 < ij.2}, (ω p.1.2 - ω p.1.1) ^ 2) ∂volume =
          ENNReal.ofReal (∫ ω, h (ω, 0) *
            ∏ p : {ij : Fin d × Fin d // ij.1 < ij.2}, (ω p.1.2 - ω p.1.1) ^ 2 ∂volume) by
          rw [ofReal_integral_eq_lintegral_ofReal ((weylIntegration_integrable_iff hh hh_inv).mp
            hh_int) (ae_of_all _ fun ω ↦ mul_nonneg (hh_nn _) (hprod_nn ω))]
          exact lintegral_congr fun ω ↦ (ENNReal.ofReal_mul (hh_nn _)).symm,
        ← ENNReal.ofReal_mul (weylUnitaryConst_pos d).le] at hl
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hh_nn) (mul_nonneg
        (weylUnitaryConst_pos d).le (integral_nonneg fun ω ↦ mul_nonneg (hh_nn _)
          (hprod_nn ω)))).mp hl
    let gp : SkewHermCoord d → ℝ := fun c ↦ max (g c) 0
    let gm : SkewHermCoord d → ℝ := fun c ↦ max (-g c) 0
    have hgp_m : Measurable gp := hg.max measurable_const
    have hgm_m : Measurable gm := hg.neg.max measurable_const
    rw [show g = fun c ↦ gp c - gm c from
        funext fun c ↦ (max_zero_sub_max_neg_zero_eq_self (g c)).symm,
      integral_sub hint.pos_part hint.neg_part,
      show (fun ω : Fin d → ℝ ↦ (gp (ω, 0) - gm (ω, 0)) *
          ∏ p : {ij : Fin d × Fin d // ij.1 < ij.2}, (ω p.1.2 - ω p.1.1) ^ 2) =
        fun ω ↦ gp (ω, 0) * ∏ p : {ij : Fin d × Fin d // ij.1 < ij.2}, (ω p.1.2 - ω p.1.1) ^ 2 -
          gm (ω, 0) * ∏ p : {ij : Fin d × Fin d // ij.1 < ij.2}, (ω p.1.2 - ω p.1.1) ^ 2 from
        funext fun ω ↦ sub_mul _ _ _,
      integral_sub ((weylIntegration_integrable_iff hgp_m
        (fun U c ↦ by dsimp only [gp]; rw [hinv])).mp hint.pos_part)
        ((weylIntegration_integrable_iff hgm_m
          (fun U c ↦ by dsimp only [gm]; rw [hinv])).mp hint.neg_part),
      hnonneg hgp_m (fun _ ↦ le_max_right _ _) (fun U c ↦ by dsimp only [gp]; rw [hinv])
        hint.pos_part,
      hnonneg hgm_m (fun _ ↦ le_max_right _ _) (fun U c ↦ by dsimp only [gm]; rw [hinv])
        hint.neg_part]; ring
  · rw [integral_undef hint,
      integral_undef (fun h ↦ hint ((weylIntegration_integrable_iff hg hinv).mpr h)), mul_zero]

end ProbabilityTheory
