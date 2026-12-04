module

public import PaperLib.Analysis.CStarAlgebra.ModelTheory.MatrixCommutators

import PaperLib.Combinatorics.SpectralGraph.GabberGalil
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.Bertrand
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Unique Tracial State and Uniform Spectral Gap for Matrix Ultraproducts

This module proves two structural results for any unital $C^*$-algebra $B_0$ elementarily
equivalent to a nonprincipal matrix ultraproduct $\prod_\omega M_{n+1}(\mathbb{C})$:

1. **Unique tracial state and infinite-dimensional GNS space**
   (`CStarAlgebra.existsUnique_tracialState_of_elementarilyEquivalent_matrixUltraproduct`):
   $B_0$ admits a unique tracial state $\tau$, and $L^2(B_0, \tau)$ is infinite-dimensional.
2. **Uniform quantum spectral gap**
   (`CStarAlgebra.not_approxCentral_contraction_of_elementarilyEquivalent_matrixUltraproduct`):
   combining 3D Fourier, clock, and $\mathrm{SL}_3$ transvection unitaries on $(\mathbb{Z}/p)^3$,
   the Margulis–Gabber–Galil spectral gap on $(\mathbb{Z}/p)^2$, and cyclic block shifts
   ($p \ge 13$ prime, $p^3 \le N < 8 p^3$, $N \ge 10648$) yields a $17$-unitary spectral gap in
   $M_N(\mathbb{C})$ transferring via continuous logic to refute approximately central
   contractions in $B_0$.

## Main declarations

- `CStarAlgebra.existsUnique_tracialState_of_elementarilyEquivalent_matrixUltraproduct`
- `CStarAlgebra.not_approxCentral_contraction_of_elementarilyEquivalent_matrixUltraproduct`
-/

public section
noncomputable section

open Filter Finset PaperLib.CStarAlgebra
open scoped ComplexOrder CStarAlgebra InnerProductSpace Matrix

namespace CStarAlgebra

/-! ### 1. Unique Tracial State and Infinite-Dimensional GNS Space -/

section UniqueTracialState

private def unitRad {B : Type*} [Norm B] (x : B) : ℝ := max ‖x‖ 1

private lemma norm_inv_rad_smul_le_one {B : Type*} [CStarAlgebra B] (x : B) {r : ℝ}
    (hr : 1 ≤ r) (hxr : ‖x‖ ≤ r) : ‖((r : ℂ)⁻¹) • x‖ ≤ 1 := by
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  exact inv_mul_le_one_of_le₀ hxr (by linarith)

private lemma norm_mul_le_one {A : Type*} [CStarAlgebra A] {x y : A}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 :=
  (norm_mul_le x y).trans ((mul_le_mul hx hy (norm_nonneg y) zero_le_one).trans_eq (one_mul 1))

private lemma norm_add_sq_le {E : Type*} [NormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private def extendUnitState {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (τ₀ : B → ℂ)
    (hscale : ∀ (c : ℂ), ‖c‖ ≤ 1 → ∀ x : B, ‖x‖ ≤ 1 → τ₀ (c • x) = c * τ₀ x)
    (hadd : ∀ x y : B, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      τ₀ (((1 / 2 : ℂ)) • (x + y)) = (1 / 2 : ℂ) * (τ₀ x + τ₀ y))
    (hpos : ∀ x : B, ‖x‖ ≤ 1 → 0 ≤ τ₀ (star x * x)) :
    { τ : B →ₚ[ℂ] ℂ // ∀ x : B, ∀ r : ℝ, 1 ≤ r → ‖x‖ ≤ r →
        (r : ℂ) * τ₀ (((r : ℂ)⁻¹) • x) = τ x } := by
  let extF (x : B) : ℂ := (unitRad x : ℂ) * τ₀ (((unitRad x : ℂ)⁻¹) • x)
  have hresc : ∀ x : B, ∀ r : ℝ, 1 ≤ r → ‖x‖ ≤ r →
      (r : ℂ) * τ₀ (((r : ℂ)⁻¹) • x) = extF x := fun x r hr hxr ↦ by
    let M : ℝ := max r (unitRad x)
    have hstep : ∀ s : ℝ, 1 ≤ s → ‖x‖ ≤ s → s ≤ M →
        (s : ℂ) * τ₀ (((s : ℂ)⁻¹) • x) = (M : ℂ) * τ₀ (((M : ℂ)⁻¹) • x) :=
      fun s hs hxs hsM ↦ by
        have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
        have hM0 : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
        have hc : ‖((s / M : ℝ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith))]
          exact (div_le_one (by linarith)).mpr hsM
        rw [show ((M : ℂ)⁻¹) • x = ((s / M : ℝ) : ℂ) • (((s : ℂ)⁻¹) • x) by
            rw [smul_smul]; congr 1; push_cast; field_simp,
          hscale _ hc _ (norm_inv_rad_smul_le_one x hs hxs)]; push_cast; field_simp
    exact (hstep r hr hxr (le_max_left _ _)).trans
      (hstep (unitRad x) (le_max_right _ _) (le_max_left _ _) (le_max_right _ _)).symm
  refine ⟨PositiveLinearMap.mk₀
    { toFun := extF
      map_add' := fun x y ↦ by
        let R : ℝ := 2 * max (unitRad x) (unitRad y)
        have hmx : 1 ≤ max (unitRad x) (unitRad y) :=
          (le_max_right ‖x‖ 1).trans (le_max_left _ _)
        have hRx : ‖x‖ ≤ R / 2 := (le_max_left ‖x‖ 1).trans
          ((le_max_left (unitRad x) (unitRad y)).trans (by dsimp [R]; linarith))
        have hRy : ‖y‖ ≤ R / 2 := (le_max_left ‖y‖ 1).trans
          ((le_max_right (unitRad x) (unitRad y)).trans (by dsimp [R]; linarith))
        have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp [R]; linarith)
        rw [← hresc (x + y) R (by dsimp [R]; linarith) ((norm_add_le x y).trans (by linarith)),
          ← hresc x (R / 2) (by dsimp [R]; linarith) hRx,
          ← hresc y (R / 2) (by dsimp [R]; linarith) hRy,
          show ((R : ℂ)⁻¹) • (x + y) = ((1 / 2 : ℂ)) •
            ((((R / 2 : ℝ) : ℂ)⁻¹) • x + (((R / 2 : ℝ) : ℂ)⁻¹) • y) by
            rw [smul_add, smul_add, smul_smul, smul_smul,
              show ((1 / 2 : ℂ)) * (((R / 2 : ℝ) : ℂ)⁻¹) = (R : ℂ)⁻¹ by push_cast; field_simp],
          hadd _ _ (norm_inv_rad_smul_le_one x (by dsimp [R]; linarith) hRx)
            (norm_inv_rad_smul_le_one y (by dsimp [R]; linarith) hRy)]
        push_cast; ring
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply]
        by_cases hc0 : c = 0
        · subst hc0; have hz : τ₀ 0 = 0 := by simpa using hscale 0 (by simp) 0 (by simp)
          simp [show extF 0 = 0 by simpa [hz] using (hresc 0 1 le_rfl (by simp)).symm]
        · let R : ℝ := max (‖c‖ * unitRad x) (unitRad x)
          have hu1 : 1 ≤ unitRad x := le_max_right _ _
          have hR1 : 1 ≤ R := hu1.trans (le_max_right _ _)
          have hr0 : (unitRad x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
          have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
          have hsc : ‖c * ((unitRad x : ℂ) / (R : ℂ))‖ ≤ 1 := by
            rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith),
              mul_div_assoc', div_le_one (by linarith)]
            exact le_max_left _ _
          rw [← hresc (c • x) R hR1 ((norm_smul c x).le.trans
              ((mul_le_mul_of_nonneg_left (le_max_left _ 1) (norm_nonneg c)).trans
                (le_max_left _ _))),
            show ((R : ℂ)⁻¹) • (c • x) =
              (c * ((unitRad x : ℂ) / (R : ℂ))) • (((unitRad x : ℂ)⁻¹) • x) by
              rw [smul_smul, smul_smul]; congr 1; field_simp,
            hscale _ hsc _ (norm_inv_rad_smul_le_one x hu1 (le_max_left _ _))]
          dsimp [extF]; field_simp }
    (fun x hx ↦ by
      obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
      let r : ℝ := unitRad y; have hr1 : 1 ≤ r := le_max_right _ _
      change 0 ≤ extF (star y * y)
      rw [← hresc (star y * y) (r ^ 2) (by nlinarith) (by
        rw [CStarRing.norm_star_mul_self, ← sq]
        exact pow_le_pow_left₀ (norm_nonneg y) (le_max_left _ 1) 2),
        show (((r ^ 2 : ℝ) : ℂ)⁻¹) • (star y * y) =
          star (((r : ℂ)⁻¹) • y) * (((r : ℂ)⁻¹) • y) by
          rw [star_smul, smul_mul_smul_comm, Complex.star_def, Complex.conj_inv,
            Complex.conj_ofReal]; congr 1; push_cast; ring]
      exact mul_nonneg (by exact_mod_cast (sq_nonneg r))
        (hpos _ (norm_inv_rad_smul_le_one y hr1 (le_max_left _ _)))), hresc⟩

private lemma not_finiteDimensional_gns_of_orthoProj {B₀ : Type*} [CStarAlgebra B₀]
    [PartialOrder B₀] [StarOrderedRing B₀] (τ : B₀ →ₚ[ℂ] ℂ) (hτ_isTr : τ.IsTracialState)
    (hτ_unit : ∀ x : B₀, ‖x‖ ≤ 1 →
      τ x = ⟨(trReOf (.var 0)).eval B₀ ![x], (trImOf (.var 0)).eval B₀ ![x]⟩)
    (k : ℕ) (hk1 : 1 ≤ k)
    (hortho : (orthoProjSentence k (1 / (2 * (k : ℝ))) ((k : ℝ) ^ 2)).eval B₀ = 0)
    [FiniteDimensional ℂ τ.GNS] (hcard_lt : Module.finrank ℂ τ.GNS < k) : False := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  obtain ⟨u, hu_norm, hdiag_tr, hoff_norm⟩ :=
    exists_quasiOrtho_of_orthoProjSentence_eq_zero k hk1 (sq_nonneg _)
      (by positivity : (0 : ℝ) < 1 / (4 * (k : ℝ))) hortho
  have hdiag_lb : ∀ i : Fin k, 1 / (4 * (k : ℝ)) ≤ ‖τ.toGNS (u i)‖ ^ 2 := fun i ↦ by
    rw [norm_toGNS_sq, hτ_unit _ (norm_mul_le_one (by simpa [norm_star] using hu_norm i)
      (hu_norm i))]
    linarith [hdiag_tr i, show 1 / (2 * (k : ℝ)) - 1 / (4 * (k : ℝ)) = 1 / (4 * (k : ℝ)) by ring]
  have hoff_ub : ∀ i j : Fin k, i ≠ j →
      ‖inner ℂ (τ.toGNS (u i)) (τ.toGNS (u j))‖ ≤ 1 / (4 * (k : ℝ) ^ 3) := fun i j hij ↦ by
    rw [show inner ℂ (τ.toGNS (u i)) (τ.toGNS (u j)) = τ (star (u i) * u j) by
      rw [PositiveLinearMap.toGNS_apply, PositiveLinearMap.toGNS_apply,
        UniformSpace.Completion.inner_coe, PositiveLinearMap.preGNS_inner_def]; rfl]
    exact (norm_apply_le_of_isTracialState hτ_isTr _).trans
      (le_of_mul_le_mul_left ((hoff_norm i j hij).trans_eq (by field_simp))
        (by positivity : (0 : ℝ) < (k : ℝ) ^ 2))
  have hli : LinearIndependent ℂ (fun i : Fin k ↦ τ.toGNS (u i)) := by
    rw [Fintype.linearIndependent_iff]; intro c hc; by_contra hne; push Not at hne
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin k ↦ ‖c i‖)
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hc0 : 0 < ‖c i₀‖ := by
      obtain ⟨j, hj⟩ := hne; exact (norm_pos_iff.mpr hj).trans_le (hi₀ j (Finset.mem_univ j))
    have h0 := congrArg (inner ℂ (τ.toGNS (u i₀))) hc
    rw [inner_zero_right, inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      inner_smul_right, inner_self_eq_norm_sq_to_K] at h0
    have heq : c i₀ * ((‖τ.toGNS (u i₀)‖ ^ 2 : ℝ) : ℂ) =
        -(∑ j ∈ Finset.univ.erase i₀, c j * inner ℂ (τ.toGNS (u i₀)) (τ.toGNS (u j))) := by
      simp only [inner_smul_right] at h0
      rw [show ((‖τ.toGNS (u i₀)‖ ^ 2 : ℝ) : ℂ) = (↑‖τ.toGNS (u i₀)‖ : ℂ) ^ 2 by push_cast; ring]
      exact eq_neg_of_add_eq_zero_left h0
    have hlhs : ‖c i₀‖ * (1 / (4 * (k : ℝ))) ≤
        ‖c i₀ * ((‖τ.toGNS (u i₀)‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hdiag_lb i₀) hc0.le
    have hrhs : ‖-(∑ j ∈ Finset.univ.erase i₀,
        c j * inner ℂ (τ.toGNS (u i₀)) (τ.toGNS (u j)))‖ ≤
        ((k : ℝ) - 1) * (‖c i₀‖ * (1 / (4 * (k : ℝ) ^ 3))) := by
      rw [norm_neg]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
        (g := fun _ ↦ ‖c i₀‖ * (1 / (4 * (k : ℝ) ^ 3))) fun j hj ↦ ?_).trans_eq ?_)
      · rw [norm_mul]; exact mul_le_mul (hi₀ j (Finset.mem_univ j))
          (hoff_ub i₀ j (Finset.ne_of_mem_erase hj).symm) (norm_nonneg _) hc0.le
      · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i₀),
          Finset.card_univ, Fintype.card_fin, Nat.cast_sub hk1, Nat.cast_one]
    rw [heq] at hlhs
    have hk_gt : ((k : ℝ) - 1) * (1 / (4 * (k : ℝ) ^ 3)) < 1 / (4 * (k : ℝ)) :=
      (mul_lt_mul_of_pos_right (by nlinarith [sq_nonneg ((k : ℝ) - 1), hkpos] :
        (k : ℝ) - 1 < (k : ℝ) ^ 2) (by positivity)).trans_eq (by field_simp)
    nlinarith [hlhs.trans hrhs]
  have hcard := hli.fintype_card_le_finrank; rw [Fintype.card_fin] at hcard; omega

private lemma existsUnique_tracialState_with_unit_eval
    (ω : Ultrafilter ℕ) (hω : IsNonprincipal ω)
    {B₀ : Type*} [CStarAlgebra B₀] [PartialOrder B₀] [StarOrderedRing B₀]
    (hAB : ElementarilyEquivalent (MatrixUltraproduct ω) B₀) :
    ∃ (τ : B₀ →ₚ[ℂ] ℂ), τ.IsTracialState ∧
      (∀ x : B₀, ‖x‖ ≤ 1 →
        τ x = ⟨(trReOf (.var 0)).eval B₀ ![x], (trImOf (.var 0)).eval B₀ ![x]⟩) ∧
      (∀ φ : B₀ →ₚ[ℂ] ℂ, φ.IsTracialState → φ = τ) ∧ ¬ FiniteDimensional ℂ τ.GNS := by
  let τ₀ : B₀ → ℂ := fun x ↦ ⟨(trReOf (.var 0)).eval B₀ ![x], (trImOf (.var 0)).eval B₀ ![x]⟩
  obtain ⟨τ, hτ_resc⟩ := extendUnitState τ₀
    (fun c hc x hx ↦ by
      obtain ⟨hre, him⟩ := eval_scaleSentence_apply c
        (cstarSentence_eval_eq_zero_of_forall_cstarMatrix hAB _ fun n ↦
          scaleSentence_eval_cstarMatrix n c hc) hx
      exact Complex.ext (by dsimp [τ₀]; rw [hre, Complex.mul_re])
        (by dsimp [τ₀]; rw [him, Complex.mul_im]))
    (fun x y hx hy ↦ by
      obtain ⟨hre, him⟩ := eval_addSentence_apply
        (cstarSentence_eval_eq_zero_of_forall_cstarMatrix hAB _ addSentence_eval_cstarMatrix)
        hx hy
      exact Complex.ext (by dsimp [τ₀]; rw [hre]; simp [Complex.mul_re])
        (by dsimp [τ₀]; rw [him]; simp [Complex.mul_im]))
    (fun x hx ↦ by
      obtain ⟨hre, him⟩ := eval_posSentence_apply
        (cstarSentence_eval_eq_zero_of_forall_cstarMatrix hAB _ posSentence_eval_cstarMatrix) hx
      exact Complex.le_def.mpr ⟨by simpa [τ₀] using hre, by simpa [τ₀] using him.symm⟩)
  have hτ_unit : ∀ x : B₀, ‖x‖ ≤ 1 → τ x = τ₀ x := fun x hx ↦ by
    simpa using (hτ_resc x 1 le_rfl hx).symm
  have hτ₀_one : τ₀ 1 = 1 := by
    obtain ⟨hre, him⟩ := eval_oneSentence_apply
      (cstarSentence_eval_eq_zero_of_forall_cstarMatrix hAB _ oneSentence_eval_cstarMatrix)
    exact Complex.ext (by simpa [τ₀] using hre) (by simpa [τ₀] using him)
  have hτ₀_tr : ∀ x y : B₀, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → τ₀ (x * y) = τ₀ (y * x) := fun x y hx hy ↦ by
    obtain ⟨hre, him⟩ := eval_tracialSentence_apply
      (cstarSentence_eval_eq_zero_of_forall_cstarMatrix hAB _ tracialSentence_eval_cstarMatrix)
      hx hy
    exact Complex.ext hre him
  have h1_norm : ‖(1 : B₀)‖ ≤ 1 := by
    rcases subsingleton_or_nontrivial B₀ with _ | _
    · simp [Subsingleton.elim (1 : B₀) 0]
    · exact norm_one.le
  have hτ_isTr : τ.IsTracialState := by
    rw [PositiveLinearMap.isTracialState_iff]
    refine ⟨by rw [hτ_unit 1 h1_norm, hτ₀_one], fun x y ↦ ?_⟩
    let R : ℝ := unitRad x * unitRad y
    have hux : 1 ≤ unitRad x := le_max_right _ _; have huy : 1 ≤ unitRad y := le_max_right _ _
    have hR1 : 1 ≤ R := one_le_mul_of_one_le_of_one_le hux huy
    have hxy : ‖x * y‖ ≤ R := (norm_mul_le x y).trans
      (mul_le_mul (le_max_left _ 1) (le_max_left _ 1) (norm_nonneg y) ((zero_le_one).trans hux))
    have hyx : ‖y * x‖ ≤ R := (norm_mul_le y x).trans ((mul_le_mul (le_max_left _ 1)
      (le_max_left _ 1) (norm_nonneg x) ((zero_le_one).trans huy)).trans_eq (mul_comm _ _))
    rw [← hτ_resc (x * y) R hR1 hxy, ← hτ_resc (y * x) R hR1 hyx,
      show ((R : ℂ)⁻¹) • (x * y) = (((unitRad x : ℂ)⁻¹) • x) * (((unitRad y : ℂ)⁻¹) • y) by
        rw [smul_mul_smul_comm]; congr 1; dsimp [R]; push_cast; rw [mul_inv],
      show ((R : ℂ)⁻¹) • (y * x) = (((unitRad y : ℂ)⁻¹) • y) * (((unitRad x : ℂ)⁻¹) • x) by
        rw [smul_mul_smul_comm]; congr 1; dsimp [R]; push_cast; rw [mul_inv, mul_comm]]
    congr 1; exact hτ₀_tr _ _ (norm_inv_rad_smul_le_one x hux (le_max_left _ 1))
      (norm_inv_rad_smul_le_one y huy (le_max_left _ 1))
  refine ⟨τ, hτ_isTr, hτ_unit, fun φ hφ ↦ ?_, fun hfd ↦ ?_⟩
  · ext x
    have hunit : ∀ z : B₀, ‖z‖ ≤ 1 → φ z = τ z := fun z hz ↦ by
      have hle := eval_commExactSentence_apply (τ z)
        (cstarSentence_eval_eq_zero_of_forall_cstarMatrix hAB _ fun n ↦
          commExactSentence_eval_cstarMatrix n (τ z)
            ((norm_apply_le_of_isTracialState hτ_isTr z).trans hz)) hz
      have hτz : τ z = τ₀ z := hτ_unit z hz
      rw [show (trReOf (.var 0)).eval B₀ ![z] = (τ z).re by simp [τ₀, hτz],
        show (trImOf (.var 0)).eval B₀ ![z] = (τ z).im by simp [τ₀, hτz],
        sub_self, abs_zero, sub_self, abs_zero, add_zero] at hle
      refine eq_of_forall_dist_le fun ε hε ↦ ?_
      obtain ⟨w, _, hlt⟩ := exists_commSum_lt_of_commDistFormula_lt B₀ _ z
        ((le_antisymm hle (commDistFormula_eval_nonneg B₀ _ z)).trans_lt hε)
      simp only [CStarTerm.eval_add, CStarTerm.eval_var, Matrix.cons_val_zero, CStarTerm.eval_neg,
        CStarTerm.eval_smul, CStarTerm.eval_one, ← sub_eq_add_neg] at hlt
      set C : B₀ := ∑ j : Fin 2, (w (Fin.castAdd 2 j) * w (Fin.natAdd 2 j) -
        w (Fin.natAdd 2 j) * w (Fin.castAdd 2 j))
      have hφC : φ C = 0 := (map_sum φ _ _).trans
        (Finset.sum_eq_zero fun j _ ↦ by rw [map_sub, hφ.map_mul_comm, sub_self])
      have hφdiff : φ ((z - (τ z) • (1 : B₀)) - (4 : ℂ) • C) = φ z - τ z := by
        rw [map_sub, map_sub, map_smul, map_smul, hφ.map_one, hφC]; simp [smul_eq_mul]
      rw [Complex.dist_eq, ← hφdiff]; exact (norm_apply_le_of_isTracialState hφ _).trans hlt.le
    have hrad0 : (unitRad x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (by have : 1 ≤ unitRad x := le_max_right _ _; linarith)
    have h1 := hunit (((unitRad x : ℂ)⁻¹) • x)
      (norm_inv_rad_smul_le_one x (le_max_right _ _) (le_max_left _ 1))
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1
    exact mul_left_cancel₀ (inv_ne_zero hrad0) h1
  · set d : ℕ := Module.finrank ℂ τ.GNS
    have hcof : {n : ℕ | 2 * (d + 1) ≤ n + 1}ᶜ.Finite := (Set.finite_lt_nat (2 * (d + 1))).subset
      fun n hn ↦ by
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hn
        change n < 2 * (d + 1); omega
    let lb : ℝ := 1 / (2 * ((d + 1 : ℕ) : ℝ))
    let w : ℝ := ((d + 1 : ℕ) : ℝ) ^ 2
    have hortho : (orthoProjSentence (d + 1) lb w).eval B₀ = 0 := by
      rw [← elementarilyEquivalent_iff.mp hAB (orthoProjSentence (d + 1) lb w)]
      refine cstarSentence_eval_zero_of_eventually
        (Filter.mem_of_superset (isNonprincipal_iff_le_cofinite.mp hω hcof) fun n hn ↦ ?_)
      refine orthoProjSentence_eval_cstarMatrix n (d + 1) (sq_nonneg _) (by omega)
        (by dsimp at hn; omega) ?_
      have hn' : 2 * (d + 1) ≤ n + 1 := hn
      let m : ℕ := (n + 1) / (d + 1)
      have hlt : n + 1 < (d + 1) * (m + 1) := Nat.lt_mul_div_succ (n + 1) (by omega)
      have hm2 : 2 ≤ m := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
      have hle1 : ((n + 1 : ℕ) : ℝ) ≤ (2 * ((d + 1 : ℕ) : ℝ)) * (m : ℝ) := by
        have : n + 1 ≤ 2 * (d + 1) * m := by nlinarith
        exact_mod_cast this
      dsimp only [lb]
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      linarith
    exact not_finiteDimensional_gns_of_orthoProj τ hτ_isTr hτ_unit
      (d + 1) (by omega) hortho (Nat.lt_succ_self d)

/-- Every unital $C^*$-algebra elementarily equivalent to a nonprincipal matrix ultraproduct
$\prod_\omega M_{n+1}(\mathbb{C})$ admits a unique tracial state $\tau$, and its GNS Hilbert
space is infinite-dimensional. -/
theorem existsUnique_tracialState_of_elementarilyEquivalent_matrixUltraproduct
    (ω : Ultrafilter ℕ) (hω : IsNonprincipal ω)
    {B₀ : Type*} [CStarAlgebra B₀] [PartialOrder B₀] [StarOrderedRing B₀]
    (hAB : ElementarilyEquivalent (MatrixUltraproduct ω) B₀) :
    ∃ (τ : B₀ →ₚ[ℂ] ℂ), τ.IsTracialState ∧
      (∀ φ : B₀ →ₚ[ℂ] ℂ, φ.IsTracialState → φ = τ) ∧ ¬ FiniteDimensional ℂ τ.GNS := by
  obtain ⟨τ, h1, _, h2, h3⟩ := existsUnique_tracialState_with_unit_eval ω hω hAB
  exact ⟨τ, h1, h2, h3⟩

end UniqueTracialState

/-! ### 2. Hilbert–Schmidt Norm, 3D Diagonal-Weyl Decomposition, and Gabber–Galil Gap -/

section MatrixSpectralGap

private def hsSq {n : Type*} [Fintype n] (A : CStarMatrix n n ℂ) : ℝ :=
  ∑ i : n, ∑ j : n, ‖A i j‖ ^ 2

private lemma hsSq_nonneg {n : Type*} [Fintype n] (A : CStarMatrix n n ℂ) : 0 ≤ hsSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma hsSq_diag_le {n : Type*} [Fintype n] (A : CStarMatrix n n ℂ) :
    ∑ x : n, ‖A x x‖ ^ 2 ≤ hsSq A :=
  Finset.sum_le_sum fun x _ ↦
    Finset.single_le_sum (f := fun j ↦ ‖A x j‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ x)

private lemma hsSq_eq_trace_mul_star {n : Type*} [Fintype n] (A : CStarMatrix n n ℂ) :
    (hsSq A : ℂ) = Matrix.trace (CStarMatrix.ofMatrix.symm (A * star A)) := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, CStarMatrix.ofMatrix_symm_apply, CStarMatrix.mul_apply,
    CStarMatrix.star_apply, hsSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma hsSq_eq_trace_star_mul {n : Type*} [Fintype n] (A : CStarMatrix n n ℂ) :
    (hsSq A : ℂ) = Matrix.trace (CStarMatrix.ofMatrix.symm (star A * A)) := by
  rw [hsSq_eq_trace_mul_star, CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_mul,
    Matrix.trace_mul_comm]

private lemma star_mul_eq_one_of_mul_star {n : Type*} [Fintype n] [DecidableEq n]
    {U : CStarMatrix n n ℂ} (hU : U * star U = 1) : star U * U = 1 := by
  apply CStarMatrix.ofMatrix.symm.injective
  have h := congrArg CStarMatrix.ofMatrix.symm hU
  simp only [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star] at h ⊢
  exact mul_eq_one_comm.mp h

private lemma hsSq_conj_sub {n : Type*} [Fintype n] [DecidableEq n] (A U : CStarMatrix n n ℂ)
    (hU : U * star U = 1) : hsSq (U * A * star U - A) = hsSq (A * U - U * A) := by
  have h1 : U * A * star U - A = -((A * U - U * A) * star U) := by
    rw [sub_mul, mul_assoc A U (star U), hU, mul_one, mul_assoc U A (star U)]; abel
  rw [h1, show hsSq (-((A * U - U * A) * star U)) = hsSq ((A * U - U * A) * star U) by
    simp [hsSq]]
  apply Complex.ofReal_injective; rw [hsSq_eq_trace_mul_star, hsSq_eq_trace_mul_star]
  rw [show ((A * U - U * A) * star U) * star ((A * U - U * A) * star U) =
      (A * U - U * A) * star (A * U - U * A) by
    rw [star_mul, star_star, mul_assoc (A * U - U * A) (star U) (U * star (A * U - U * A)),
      ← mul_assoc (star U) U (star (A * U - U * A)), star_mul_eq_one_of_mul_star hU, one_mul]]

private lemma norm_toGNS_cstarMatrix_sq (N : ℕ) (A : CStarMatrix (Fin N) (Fin N) ℂ) :
    ‖(matrixNormTrace N).toGNS A‖ ^ 2 = ((N : ℝ)⁻¹) * hsSq A := by
  rw [norm_toGNS_sq, matrixNormTrace_apply, ← hsSq_eq_trace_star_mul,
    ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma hsSq_sub_trace_le {N : ℕ} [NeZero N] (X : CStarMatrix (Fin N) (Fin N) ℂ) (c : ℂ) :
    hsSq (X - (matrixNormTrace N X) • 1) ≤ hsSq (X - c • 1) := by
  let m : ℂ := matrixNormTrace N X
  have hsplit : ∀ a : ℂ, hsSq (X - a • 1) =
      (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ‖X i j‖ ^ 2) +
        ∑ i : Fin N, ‖X i i - a‖ ^ 2 := fun a ↦ by
    simp only [hsSq, CStarMatrix.sub_apply, CStarMatrix.smul_apply, smul_eq_mul]
    rw [add_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), CStarMatrix.one_apply_eq, mul_one]
    exact congrArg _ (Finset.sum_congr rfl fun j hj ↦ by
      rw [CStarMatrix.one_apply_ne (Finset.ne_of_mem_erase hj).symm, mul_zero, sub_zero])
  rw [hsplit m, hsplit c]; refine add_le_add le_rfl ?_
  have hsum0 : ∑ i : Fin N, (X i i - m) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, show m = ((N : ℂ)⁻¹) * ∑ i : Fin N, X i i by
        simp [m, matrixNormTrace_apply, Matrix.trace],
      ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)), one_mul, sub_self]
  have hid : ∑ i : Fin N, ‖X i i - c‖ ^ 2 =
      ∑ i : Fin N, ‖X i i - m‖ ^ 2 + (N : ℝ) * ‖m - c‖ ^ 2 := by
    simp_rw [show ∀ i : Fin N, ‖X i i - c‖ ^ 2 =
        ‖X i i - m‖ ^ 2 + 2 * ((X i i - m) * star (m - c)).re + ‖m - c‖ ^ 2 from fun i ↦ by
      rw [show X i i - c = (X i i - m) + (m - c) by ring]
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
        Complex.add_im, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, ← Complex.re_sum, ← Finset.sum_mul, hsum0, zero_mul,
      Complex.zero_re, mul_zero, add_zero]
  rw [hid]; exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg N) (sq_nonneg _))

private abbrev V3 (p : ℕ) : Type := ZMod p × ZMod p × ZMod p

private def dot3 {p : ℕ} (u v : V3 p) : ZMod p := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

private def zetaInt (p : ℕ) (z : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (p : ℂ))

private def zetaPow (p : ℕ) (a : ZMod p) : ℂ := zetaInt p (a.val : ℤ)

private lemma zetaInt_add (p : ℕ) (a b : ℤ) : zetaInt p (a + b) = zetaInt p a * zetaInt p b := by
  simp only [zetaInt, ← Complex.exp_add]; congr 1; push_cast; ring

private lemma zetaInt_neg (p : ℕ) (a : ℤ) : zetaInt p (-a) = star (zetaInt p a) := by
  rw [zetaInt, zetaInt, Complex.star_def, ← Complex.exp_conj]; congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_intCast, map_natCast]; push_cast; ring

private lemma zetaPow_eq_zetaInt {p : ℕ} [NeZero p] (z : ℤ) :
    zetaPow p (z : ZMod p) = zetaInt p z := by
  have h : ((z : ZMod p).val : ℤ) ≡ z [ZMOD p] := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]
  obtain ⟨k, hk⟩ := h.symm.dvd
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [zetaPow, show ((z : ZMod p).val : ℤ) = z + (p : ℤ) * k by linarith, zetaInt_add,
    show zetaInt p ((p : ℤ) * k) = 1 by
      rw [zetaInt, show (2 : ℂ) * Real.pi * Complex.I * (((p : ℤ) * k : ℤ) : ℂ) / (p : ℂ) =
        (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hp0],
        Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow], mul_one]

private lemma zetaPow_zero (p : ℕ) : zetaPow p 0 = 1 := by simp [zetaPow, zetaInt]

private lemma zetaPow_add {p : ℕ} [NeZero p] (a b : ZMod p) :
    zetaPow p (a + b) = zetaPow p a * zetaPow p b := by
  have ha : a = (((a.val : ℤ) : ZMod p)) := by simp
  have hb : b = (((b.val : ℤ) : ZMod p)) := by simp
  conv_lhs => rw [ha, hb, ← Int.cast_add, zetaPow_eq_zetaInt, zetaInt_add,
    ← zetaPow_eq_zetaInt, ← zetaPow_eq_zetaInt, ← ha, ← hb]

private lemma zetaPow_neg {p : ℕ} [NeZero p] (a : ZMod p) :
    zetaPow p (-a) = star (zetaPow p a) := by
  rw [show (-a : ZMod p) = ((-(a.val : ℤ) : ℤ) : ZMod p) by simp, zetaPow_eq_zetaInt,
    zetaInt_neg, zetaPow]

private lemma sum_zetaPow_zmod {p : ℕ} [NeZero p] (a : ZMod p) :
    ∑ x : ZMod p, zetaPow p (a * x) = if a = 0 then (p : ℂ) else 0 := by
  split_ifs with ha
  · subst ha; simp [zetaPow_zero, ZMod.card]
  · let e : Fin p ≃ ZMod p :=
      { toFun := fun k ↦ (k : ZMod p), invFun := fun u ↦ ⟨u.val, ZMod.val_lt u⟩,
        left_inv := fun k ↦ Fin.ext (ZMod.val_natCast_of_lt k.2),
        right_inv := fun u ↦ ZMod.natCast_zmod_val u }
    rw [← Equiv.sum_comp e]
    simp_rw [show ∀ k : Fin p, zetaPow p (a * e k) = (zetaPow p a) ^ (k : ℕ) from fun k ↦ by
      rw [show a * e k = (((a.val * k.1 : ℕ) : ℤ) : ZMod p) by simp [e],
        zetaPow_eq_zetaInt, zetaPow, zetaInt, zetaInt, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring, Fin.sum_univ_eq_sum_range _ p]
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
    have hr1 : zetaPow p a ≠ 1 := by
      intro h1; rw [zetaPow, zetaInt, Complex.exp_eq_one_iff] at h1; rcases h1 with ⟨k, hk⟩
      have hre : 2 * Real.pi * (a.val : ℝ) / p = (k : ℝ) * (2 * Real.pi) := by
        rw [show (2 : ℂ) * Real.pi * Complex.I * ((a.val : ℤ) : ℂ) / (p : ℂ) =
            ((2 * Real.pi * (a.val : ℝ) / p : ℝ) : ℂ) * Complex.I by push_cast; ring,
          show (k : ℂ) * (2 * Real.pi * Complex.I) =
            (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring] at hk
        simpa using congrArg Complex.im hk
      have haint : (a.val : ℤ) = k * (p : ℤ) := by
        exact_mod_cast (by field_simp [hp_pos.ne', Real.pi_pos.ne'] at hre ⊢; linarith :
          (a.val : ℝ) = (k : ℝ) * p)
      have hk0 : k = 0 := by
        nlinarith [Int.natCast_nonneg a.val, Int.ofNat_lt.mpr (ZMod.val_lt a)]
      subst hk0; simp only [zero_mul, Int.natCast_eq_zero] at haint
      exact ha ((ZMod.val_eq_zero a).mp haint)
    rw [geom_sum_eq hr1, show (zetaPow p a) ^ p = 1 by
      rw [zetaPow, zetaInt, ← Complex.exp_nat_mul, show (p : ℂ) *
          (2 * Real.pi * Complex.I * ((a.val : ℤ) : ℂ) / (p : ℂ)) =
          ((a.val : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
            field_simp [Nat.cast_ne_zero.mpr (NeZero.ne p)],
        Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow], sub_self, zero_div]

private lemma sum_zetaPow_dot3 {p : ℕ} [NeZero p] (a : V3 p) :
    ∑ x : V3 p, zetaPow p (dot3 a x) = if a = 0 then (p : ℂ) ^ 3 else 0 := by
  have hprod : ∑ x : V3 p, zetaPow p (dot3 a x) =
      (∑ x₁ : ZMod p, zetaPow p (a.1 * x₁)) *
      ((∑ x₂ : ZMod p, zetaPow p (a.2.1 * x₂)) * (∑ x₃ : ZMod p, zetaPow p (a.2.2 * x₃))) := by
    simp_rw [dot3, zetaPow_add, mul_assoc, Fintype.sum_prod_type, ← Finset.mul_sum,
      ← Finset.sum_mul]
  rw [hprod, sum_zetaPow_zmod a.1, sum_zetaPow_zmod a.2.1, sum_zetaPow_zmod a.2.2]
  by_cases ha : a = 0
  · subst ha; simp [pow_three]
  · have hne : a.1 ≠ 0 ∨ a.2.1 ≠ 0 ∨ a.2.2 ≠ 0 := by
      by_contra h; push Not at h; exact ha (Prod.ext h.1 (Prod.ext h.2.1 h.2.2))
    rcases hne with h | h | h <;> simp [ha, h]

private def clock3 (p : ℕ) (w : V3 p) : CStarMatrix (V3 p) (V3 p) ℂ :=
  CStarMatrix.ofMatrix (Matrix.diagonal fun x ↦ zetaPow p (dot3 w x))

private lemma clock3_apply (p : ℕ) (w x y : V3 p) :
    clock3 p w x y = if x = y then zetaPow p (dot3 w x) else 0 := by
  simp [clock3, Matrix.diagonal_apply]

private lemma clock3_mul_star {p : ℕ} [NeZero p] (w : V3 p) :
    clock3 p w * star (clock3 p w) = 1 := by
  ext x y; simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, clock3_apply,
    CStarMatrix.one_apply]
  rw [Finset.sum_eq_single x (fun k _ hk ↦ by simp [Ne.symm hk]) (by simp)]
  by_cases hxy : x = y
  · subst hxy; simp [← zetaPow_neg, ← zetaPow_add, zetaPow_zero]
  · simp [hxy, Ne.symm hxy]

private lemma star_clock3_mul {p : ℕ} [NeZero p] (w : V3 p) :
    star (clock3 p w) * clock3 p w = 1 := star_mul_eq_one_of_mul_star (clock3_mul_star w)

private def fourier3 (p : ℕ) : CStarMatrix (V3 p) (V3 p) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun x y : V3 p ↦
    (((Real.sqrt ((p : ℝ) ^ 3))⁻¹ : ℝ) : ℂ) * zetaPow p (dot3 x y))

private lemma fourier3_mul_star {p : ℕ} [NeZero p] : fourier3 p * star (fourier3 p) = 1 := by
  have hp0 : (p : ℂ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.mpr (NeZero.ne p))
  have hsq : (((Real.sqrt ((p : ℝ) ^ 3))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt ((p : ℝ) ^ 3))⁻¹ : ℝ) : ℂ) = ((p : ℂ) ^ 3)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
  have hterm : ∀ x z y : V3 p, fourier3 p x y * star (fourier3 p z y) =
      ((p : ℂ) ^ 3)⁻¹ * zetaPow p (dot3 (x - z) y) := fun x z y ↦ by
    simp only [fourier3, CStarMatrix.ofMatrix_apply, Matrix.of_apply, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.star_def, ← zetaPow_neg, mul_mul_mul_comm, hsq, ← zetaPow_add]
    congr 2; simp [dot3]; ring
  ext x z; simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.one_apply,
    hterm, ← Finset.mul_sum, sum_zetaPow_dot3]
  by_cases hxz : x = z
  · subst hxz; simp [hp0]
  · simp [hxz, sub_ne_zero.mpr hxz]

private lemma star_fourier3_mul {p : ℕ} [NeZero p] : star (fourier3 p) * fourier3 p = 1 :=
  star_mul_eq_one_of_mul_star fourier3_mul_star

private lemma sum_norm_diff_sq_ge_sqrt_diff_sq {ι : Type*} [Fintype ι] (a b : ι → ℂ) :
    (Real.sqrt (∑ w : ι, ‖a w‖ ^ 2) - Real.sqrt (∑ w : ι, ‖b w‖ ^ 2)) ^ 2 ≤
      ∑ w : ι, ‖a w - b w‖ ^ 2 := by
  let Sa := Real.sqrt (∑ w : ι, ‖a w‖ ^ 2); let Sb := Real.sqrt (∑ w : ι, ‖b w‖ ^ 2)
  have hcs : ∑ w : ι, ‖a w‖ * ‖b w‖ ≤ Sa * Sb := by
    dsimp [Sa, Sb]; rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq _ (fun w ↦ ‖a w‖) (fun w ↦ ‖b w‖))
  have h1 : (Sa - Sb) ^ 2 ≤ ∑ w : ι, (‖a w‖ - ‖b w‖) ^ 2 := by
    have hid2 : ∑ w : ι, (‖a w‖ - ‖b w‖) ^ 2 =
        (∑ w : ι, ‖a w‖ ^ 2) + (∑ w : ι, ‖b w‖ ^ 2) - 2 * ∑ w : ι, ‖a w‖ * ‖b w‖ := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc,
        ← Finset.mul_sum]; ring
    rw [sub_sq, hid2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; linarith
  refine h1.trans (Finset.sum_le_sum fun w _ ↦ (sq_abs (‖a w‖ - ‖b w‖)).symm.trans_le ?_)
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le (a w) (b w)) 2

private def balResZ (p : ℕ) (u : ZMod p) : ℤ :=
  if 2 * u.val ≤ p then (u.val : ℤ) else (u.val : ℤ) - p

private lemma balResZ_abs_le {p : ℕ} [NeZero p] (u : ZMod p) : 2 * |balResZ p u| ≤ (p : ℤ) := by
  have hlt : (u.val : ℤ) < p := Int.ofNat_lt.mpr (ZMod.val_lt u)
  dsimp [balResZ]; split_ifs
  · rw [abs_of_nonneg (Int.natCast_nonneg _)]; omega
  · rw [abs_of_neg (by omega)]; omega

private lemma balResZ_mod_eq {p : ℕ} [NeZero p] (u : ZMod p) :
    ((balResZ p u : ℤ) : ZMod p) = u := by
  dsimp [balResZ]; split_ifs <;> simp

private lemma norm_zetaPow_sub_one_sq_ge {p : ℕ} [NeZero p] (u : ZMod p)
    (hu : (p : ℤ) < 8 * |balResZ p u|) : 1 / 4 ≤ ‖zetaPow p (-u) - 1‖ ^ 2 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  let k : ℤ := balResZ p u; let θ : ℝ := 2 * Real.pi * (k : ℝ) / p
  have hnorm : ‖zetaInt p (-k) - 1‖ = 2 * |Real.sin (θ / 2)| := by
    have h1 : zetaInt p (-k) - 1 = Complex.exp ((-(θ / 2) : ℝ) * Complex.I) *
        (Complex.exp ((-(θ / 2) : ℝ) * Complex.I) - Complex.exp ((θ / 2 : ℝ) * Complex.I)) := by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add,
        show ((-(θ / 2) : ℝ) : ℂ) * Complex.I + ((-(θ / 2) : ℝ) : ℂ) * Complex.I =
          (2 : ℂ) * Real.pi * Complex.I * ((-k : ℤ) : ℂ) / (p : ℂ) by
            simp only [θ]; push_cast; field_simp [hp_pos.ne']; ring,
        show ((-(θ / 2) : ℝ) : ℂ) * Complex.I + ((θ / 2 : ℝ) : ℂ) * Complex.I = 0 by
          push_cast; ring, Complex.exp_zero, zetaInt]
    have hsin : Complex.exp ((-(θ / 2) : ℝ) * Complex.I) - Complex.exp ((θ / 2 : ℝ) * Complex.I) =
        ((-2 * Real.sin (θ / 2) : ℝ) : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I]; push_cast
      rw [Complex.cos_neg, Complex.sin_neg]; ring
    rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hsin, norm_mul, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have habs : |θ / 2| = Real.pi * (|k| : ℝ) / p := by
    simp only [θ, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos Real.pi_pos, abs_of_pos hp_pos]; ring
  have hle_pi : |θ / 2| ≤ Real.pi / 2 := by
    have hkR : 2 * (|k| : ℝ) ≤ p := by exact_mod_cast balResZ_abs_le u
    rw [habs, div_le_div_iff₀ hp_pos two_pos]; nlinarith [Real.pi_pos]
  have hge_pi : Real.pi / 8 < |θ / 2| := by
    have hkR : (p : ℝ) < 8 * (|k| : ℝ) := by exact_mod_cast hu
    rw [habs, div_lt_div_iff₀ (by norm_num) hp_pos]; nlinarith [Real.pi_pos]
  have hhalf : 1 / 2 < 2 * |Real.sin (θ / 2)| := by
    linarith [Real.mul_abs_le_abs_sin hle_pi,
      (by field_simp [Real.pi_pos.ne']; ring :
        (1 / 4 : ℝ) = (2 / Real.pi) * (Real.pi / 8)).trans_lt
        (mul_lt_mul_of_pos_left hge_pi (by positivity))]
  rw [← balResZ_mod_eq u, ← Int.cast_neg, zetaPow_eq_zetaInt, hnorm]
  exact (by norm_num : (1 / 4 : ℝ) = (1 / 2) ^ 2).trans_le (by gcongr)

private lemma card_smallBox_le (p : ℕ) [NeZero p] (hp12 : 12 ≤ p) :
    (#(Finset.univ.filter fun q : ZMod p × ZMod p ↦
        8 * |balResZ p q.1| ≤ (p : ℤ) ∧ 8 * |balResZ p q.2| ≤ (p : ℤ)) : ℝ) ≤
      (p : ℝ) ^ 2 / 9 := by
  let S : Finset (ZMod p) := Finset.univ.filter fun x : ZMod p ↦ 8 * |balResZ p x| ≤ (p : ℤ)
  have hcardS : #S ≤ p / 4 + 1 := by
    let k : ℤ := (p / 8 : ℕ)
    have hsub : S.image (balResZ p) ⊆ Finset.Icc (-k) k := fun z hz ↦ by
      rw [Finset.mem_image] at hz; obtain ⟨x, hx, rfl⟩ := hz
      have hx' := (Finset.mem_filter.mp hx).2
      exact Finset.mem_Icc.mpr (abs_le.mp (by dsimp [k]; omega))
    have hinj : Function.Injective (balResZ p) := fun a b hab ↦ by
      have := congrArg (Int.cast : ℤ → ZMod p) hab; rwa [balResZ_mod_eq, balResZ_mod_eq] at this
    exact (Finset.card_image_of_injective S hinj).symm.trans_le
      ((Finset.card_le_card hsub).trans (by rw [Int.card_Icc]; dsimp [k]; omega))
  have hcard_prod : #(Finset.univ.filter fun q : ZMod p × ZMod p ↦
      8 * |balResZ p q.1| ≤ (p : ℤ) ∧ 8 * |balResZ p q.2| ≤ (p : ℤ)) = #S * #S := by
    rw [← Finset.card_product]; congr 1; ext ⟨a, b⟩; simp [S]
  have h3R : 3 * (#S : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 * #S ≤ p)
  rw [hcard_prod, Nat.cast_mul]; nlinarith

private lemma gg_slice_bound {p : ℕ} [Fact p.Prime] (hp13 : 13 ≤ p) (A : V3 p → ℝ)
    (t : ZMod p) (ht : t ≠ 0) :
    (7 / 9 : ℝ) * ∑ q : ZMod p × ZMod p, A (q.1, q.2, t) ^ 2 ≤
      (25 / 2 : ℝ) * ∑ i : Fin 8, ∑ q : ZMod p × ZMod p,
        (A (t * (SimpleGraph.ggPerm p i q).1, t * (SimpleGraph.ggPerm p i q).2, t) -
          A (t * q.1, t * q.2, t)) ^ 2 +
      8 * ∑ q : ZMod p × ZMod p,
        (‖zetaPow p (-q.1) - 1‖ ^ 2 + ‖zetaPow p (-q.2) - 1‖ ^ 2) * A (q.1, q.2, t) ^ 2 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hp2 : (p : ℝ) ^ 2 ≠ 0 := by positivity
  let B₂ : Finset (ZMod p × ZMod p) := Finset.univ.filter fun q : ZMod p × ZMod p ↦
    8 * |balResZ p q.1| ≤ (p : ℤ) ∧ 8 * |balResZ p q.2| ≤ (p : ℤ)
  let mulT : ZMod p × ZMod p ≃ ZMod p × ZMod p :=
    Equiv.prodCongr (Equiv.mulLeft₀ t ht) (Equiv.mulLeft₀ t ht)
  let at_ : ZMod p × ZMod p → ℝ := fun q ↦ A (t * q.1, t * q.2, t)
  have hat_sq : ∑ q : ZMod p × ZMod p, at_ q ^ 2 = ∑ q : ZMod p × ZMod p, A (q.1, q.2, t) ^ 2 :=
    Equiv.sum_comp mulT (fun q ↦ A (q.1, q.2, t) ^ 2)
  let Bt : Finset (ZMod p × ZMod p) := B₂.preimage mulT (mulT.injective.injOn)
  have hBt_card : (#Bt : ℝ) ≤ (p : ℝ) ^ 2 / 9 :=
    (Nat.cast_le.mpr (Finset.card_le_card_of_injOn mulT
      (fun _ hx ↦ Finset.mem_preimage.mp hx) mulT.injective.injOn)).trans
      (card_smallBox_le p (by omega))
  let St : ℝ := ∑ q : ZMod p × ZMod p, at_ q; let μt : ℝ := St / (p : ℝ) ^ 2
  let ft : ZMod p × ZMod p → ℂ := fun q ↦ ((at_ q - μt : ℝ) : ℂ)
  have hcardU : (#(Finset.univ : Finset (ZMod p × ZMod p)) : ℝ) = (p : ℝ) ^ 2 := by
    simp [ZMod.card, sq]
  have hft_sum : ∑ q : ZMod p × ZMod p, ft q = 0 := by
    rw [← Complex.ofReal_sum, ← Complex.ofReal_zero]; congr 1
    simp only [μt, St, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcardU]
    field_simp [hp2]; ring
  have hnorm_ft : ∀ q, ‖ft q‖ ^ 2 = (at_ q - μt) ^ 2 := fun q ↦ by
    dsimp [ft]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hdiff_gg : (2 / 25 : ℝ) * ∑ q : ZMod p × ZMod p, ‖ft q‖ ^ 2 ≤
      ∑ i : Fin 8, ∑ q : ZMod p × ZMod p, (at_ (SimpleGraph.ggPerm p i q) - at_ q) ^ 2 := by
    have hid1 : ∀ i : Fin 8, ∑ q : ZMod p × ZMod p,
        (at_ (SimpleGraph.ggPerm p i q) - at_ q) ^ 2 =
        2 * ∑ q : ZMod p × ZMod p, ‖ft q‖ ^ 2 -
          2 * ∑ q : ZMod p × ZMod p, (at_ q - μt) * (at_ (SimpleGraph.ggPerm p i q) - μt) :=
      fun i ↦ by
        simp_rw [show ∀ q, (at_ (SimpleGraph.ggPerm p i q) - at_ q) ^ 2 =
            (at_ (SimpleGraph.ggPerm p i q) - μt) ^ 2 + (at_ q - μt) ^ 2 -
              2 * ((at_ q - μt) * (at_ (SimpleGraph.ggPerm p i q) - μt)) from fun q ↦ by ring,
          Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          Equiv.sum_comp (SimpleGraph.ggPerm p i) (fun q ↦ (at_ q - μt) ^ 2), hnorm_ft]; ring
    have hre_eq : (∑ q : ZMod p × ZMod p, star (ft q) * SimpleGraph.ggOp p ft q).re =
        ∑ i : Fin 8, ∑ q : ZMod p × ZMod p,
          (at_ q - μt) * (at_ (SimpleGraph.ggPerm p i q) - μt) := by
      rw [Complex.re_sum, Finset.sum_comm]
      simp only [SimpleGraph.ggOp_def, Finset.mul_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun q _ ↦ by simp [ft]
    simp_rw [hid1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    linarith [(Complex.re_le_norm _).trans (SimpleGraph.ggOp_inner_abs_le hft_sum)]
  have hvar_eq : ∑ q : ZMod p × ZMod p, ‖ft q‖ ^ 2 =
      ∑ q : ZMod p × ZMod p, at_ q ^ 2 - St ^ 2 / (p : ℝ) ^ 2 := by
    simp_rw [show ∀ q, ‖ft q‖ ^ 2 = at_ q ^ 2 - 2 * μt * at_ q + μt ^ 2 by
      intro q; rw [hnorm_ft]; ring, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hcardU]
    dsimp [μt, St]; field_simp [hp2]; ring
  have hSt_div : St ^ 2 / (p : ℝ) ^ 2 ≤
      (2 / 9 : ℝ) * ∑ q : ZMod p × ZMod p, at_ q ^ 2 + 2 * ∑ q ∈ Finset.univ \ Bt, at_ q ^ 2 := by
    have hsum1 : (#Bt : ℝ) * ∑ q ∈ Bt, at_ q ^ 2 ≤
        (1 / 9 * ∑ q : ZMod p × ZMod p, at_ q ^ 2) * (p : ℝ) ^ 2 :=
      (mul_le_mul hBt_card (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Bt)
          fun _ _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)).trans_eq (by ring)
    have hsum2 : (#(Finset.univ \ Bt) : ℝ) * ∑ q ∈ Finset.univ \ Bt, at_ q ^ 2 ≤
        (∑ q ∈ Finset.univ \ Bt, at_ q ^ 2) * (p : ℝ) ^ 2 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast
        (Finset.card_le_univ (Finset.univ \ Bt)).trans_eq (by simp [ZMod.card, sq]) :
        (#(Finset.univ \ Bt) : ℝ) ≤ (p : ℝ) ^ 2)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq (mul_comm _ _)
    have hcs1 : (∑ q ∈ Bt, at_ q) ^ 2 ≤ (#Bt : ℝ) * ∑ q ∈ Bt, at_ q ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hcs2 : (∑ q ∈ Finset.univ \ Bt, at_ q) ^ 2 ≤
        (#(Finset.univ \ Bt) : ℝ) * ∑ q ∈ Finset.univ \ Bt, at_ q ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have h2 : St ^ 2 ≤ 2 * (∑ q ∈ Bt, at_ q) ^ 2 + 2 * (∑ q ∈ Finset.univ \ Bt, at_ q) ^ 2 := by
      rw [show St = (∑ q ∈ Bt, at_ q) + ∑ q ∈ Finset.univ \ Bt, at_ q by
        rw [← Finset.sum_union disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset (Finset.subset_univ _)]]
      nlinarith [sq_nonneg ((∑ q ∈ Bt, at_ q) - ∑ q ∈ Finset.univ \ Bt, at_ q)]
    rw [div_le_iff₀ (sq_pos_of_pos hp_pos)]; linarith
  have hout_le : ∑ q ∈ Finset.univ \ Bt, at_ q ^ 2 ≤ 4 * ∑ q : ZMod p × ZMod p,
      (‖zetaPow p (-q.1) - 1‖ ^ 2 + ‖zetaPow p (-q.2) - 1‖ ^ 2) * A (q.1, q.2, t) ^ 2 := by
    rw [show Finset.univ \ Bt = Finset.univ.filter (· ∉ Bt) by ext; simp, Finset.sum_filter]
    simp only [Bt, Finset.mem_preimage]
    have hrew : (∑ x : ZMod p × ZMod p, if mulT x ∉ B₂ then at_ x ^ 2 else 0) =
        ∑ q : ZMod p × ZMod p, if q ∉ B₂ then A (q.1, q.2, t) ^ 2 else 0 :=
      Equiv.sum_comp mulT (fun q ↦ if q ∉ B₂ then A (q.1, q.2, t) ^ 2 else 0)
    rw [hrew, Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    by_cases hq : q ∈ B₂
    · simp only [hq, not_true_eq_false, ↓reduceIte]; positivity
    · simp only [hq, not_false_eq_true, ↓reduceIte]
      simp only [B₂, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_le] at hq
      have hge : 1 / 4 ≤ ‖zetaPow p (-q.1) - 1‖ ^ 2 + ‖zetaPow p (-q.2) - 1‖ ^ 2 := by
        by_cases h1 : (p : ℤ) < 8 * |balResZ p q.1|
        · linarith [norm_zetaPow_sub_one_sq_ge q.1 h1, sq_nonneg ‖zetaPow p (-q.2) - 1‖]
        · linarith [norm_zetaPow_sub_one_sq_ge q.2 (hq (not_lt.mp h1)),
            sq_nonneg ‖zetaPow p (-q.1) - 1‖]
      rw [← mul_assoc]; nlinarith [sq_nonneg (A (q.1, q.2, t))]
  rw [hat_sq] at hvar_eq hSt_div; linarith

private lemma permCStarMatrix_conj_apply {n : Type*} [Fintype n] [DecidableEq n]
    (σ : Equiv.Perm n) (X : CStarMatrix n n ℂ) (i j : n) :
    (permCStarMatrix σ * X * star (permCStarMatrix σ)) i j = X (σ i) (σ j) := by
  simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, permCStarMatrix_apply]
  rw [Finset.sum_eq_single (σ j) (fun l _ hl ↦ by simp [Ne.symm hl]) (by simp),
    Finset.sum_eq_single (σ i) (fun k _ hk ↦ by simp [Ne.symm hk]) (by simp)]; simp

private lemma v3_clock_comm_sq {p : ℕ} [NeZero p] (Y₀ : CStarMatrix (V3 p) (V3 p) ℂ) (e : V3 p) :
    ∑ u : V3 p, ‖zetaPow p (-dot3 e u) - 1‖ ^ 2 * (∑ x : V3 p, ‖Y₀ x (x + u)‖ ^ 2) =
      hsSq (Y₀ * clock3 p e - clock3 p e * Y₀) := by
  rw [← hsSq_conj_sub Y₀ (clock3 p e) (clock3_mul_star e), hsSq]
  have hrow : ∀ x : V3 p, ∑ y : V3 p, ‖(clock3 p e * Y₀ * star (clock3 p e) - Y₀) x y‖ ^ 2 =
      ∑ u : V3 p, ‖zetaPow p (-dot3 e u) - 1‖ ^ 2 * ‖Y₀ x (x + u)‖ ^ 2 := fun x ↦ by
    rw [← Equiv.sum_comp (Equiv.addLeft x)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hentry : (clock3 p e * Y₀ * star (clock3 p e)) x (x + u) - Y₀ x (x + u) =
        (zetaPow p (-dot3 e u) - 1) * Y₀ x (x + u) := by
      simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, clock3_apply]
      rw [Finset.sum_eq_single (x + u) (fun k _ hk ↦ by simp [Ne.symm hk]) (by simp),
        Finset.sum_eq_single x (fun k _ hk ↦ by simp [Ne.symm hk]) (by simp)]
      simp only [↓reduceIte, ← zetaPow_neg]
      rw [sub_mul, one_mul, mul_assoc, mul_comm (Y₀ x (x + u)), ← mul_assoc, ← zetaPow_add,
        show dot3 e x + -dot3 e (x + u) = -dot3 e u by simp [dot3]; ring]
    dsimp; rw [hentry, norm_mul, mul_pow]
  simp_rw [hrow]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [← Finset.mul_sum]

private lemma v3_perm_comm_sq {p : ℕ} [NeZero p] (Y₀ : CStarMatrix (V3 p) (V3 p) ℂ)
    (A : V3 p → ℝ) (hA_nn : ∀ u, 0 ≤ A u)
    (hA_sq : ∀ u, A u ^ 2 = ∑ x : V3 p, ‖Y₀ x (x + u)‖ ^ 2)
    (σ : Equiv.Perm (V3 p)) (hσ_add : ∀ x u : V3 p, σ (x + u) = σ x + σ u) :
    ∑ u : V3 p, (A (σ u) - A u) ^ 2 ≤
      hsSq (Y₀ * permCStarMatrix σ - permCStarMatrix σ * Y₀) := by
  rw [← hsSq_conj_sub Y₀ (permCStarMatrix σ) (permCStarMatrix_mul_star σ), hsSq]
  have h1 : ∀ x : V3 p, ∑ y : V3 p,
      ‖(permCStarMatrix σ * Y₀ * star (permCStarMatrix σ) - Y₀) x y‖ ^ 2 =
      ∑ u : V3 p, ‖Y₀ (σ x) (σ x + σ u) - Y₀ x (x + u)‖ ^ 2 := fun x ↦ by
    rw [← Equiv.sum_comp (Equiv.addLeft x)]
    exact Finset.sum_congr rfl fun u _ ↦ by dsimp; rw [permCStarMatrix_conj_apply, hσ_add]
  simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_le_sum fun u _ ↦ ?_
  have h := sum_norm_diff_sq_ge_sqrt_diff_sq (fun x ↦ Y₀ (σ x) (σ x + σ u)) (fun x ↦ Y₀ x (x + u))
  have heq : ∑ x : V3 p, ‖Y₀ (σ x) (σ x + σ u)‖ ^ 2 = ∑ x : V3 p, ‖Y₀ x (x + σ u)‖ ^ 2 :=
    Equiv.sum_comp σ (fun x ↦ ‖Y₀ x (x + σ u)‖ ^ 2)
  rwa [heq, ← hA_sq (σ u), ← hA_sq u, Real.sqrt_sq (hA_nn _), Real.sqrt_sq (hA_nn _)] at h

private lemma v3_fourier_diag_le {p : ℕ} [NeZero p] (Y₀ : CStarMatrix (V3 p) (V3 p) ℂ)
    (htrY₀ : Matrix.trace (CStarMatrix.ofMatrix.symm Y₀) = 0)
    (A : V3 p → ℝ) (hA_sq : ∀ u, A u ^ 2 = ∑ x : V3 p, ‖Y₀ x (x + u)‖ ^ 2) :
    A 0 ^ 2 ≤ 2 * hsSq (Y₀ * fourier3 p - fourier3 p * Y₀) +
      2 * ∑ u ∈ Finset.univ.erase 0, A u ^ 2 := by
  let D : CStarMatrix (V3 p) (V3 p) ℂ := CStarMatrix.ofMatrix (Matrix.diagonal fun x ↦ Y₀ x x)
  let R : CStarMatrix (V3 p) (V3 p) ℂ := Y₀ - D
  have hD_diag : ∀ x : V3 p, (fourier3 p * D * star (fourier3 p)) x x = 0 := fun x ↦ by
    have hsq : (((Real.sqrt ((p : ℝ) ^ 3))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt ((p : ℝ) ^ 3))⁻¹ : ℝ) : ℂ) = ((p : ℂ) ^ 3)⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
    have hterm : ∀ a : V3 p, (∑ b : V3 p, fourier3 p x b * D b a) * star (fourier3 p x a) =
        ((p : ℂ) ^ 3)⁻¹ * Y₀ a a := fun a ↦ by
      simp only [D, CStarMatrix.ofMatrix_apply, Matrix.diagonal_apply, fourier3, Matrix.of_apply]
      rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [hb]) (by simp)]
      simp only [↓reduceIte, star_mul', Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.star_def, ← zetaPow_neg, mul_assoc, mul_comm (Y₀ a a), ← mul_assoc,
        mul_mul_mul_comm, hsq, ← zetaPow_add, add_neg_cancel, zetaPow_zero, mul_one]
    simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, hterm, ← Finset.mul_sum]
    rw [show ∑ a : V3 p, Y₀ a a = 0 by simpa [Matrix.trace] using htrY₀, mul_zero]
  have hFR_hs : hsSq (fourier3 p * R * star (fourier3 p)) = hsSq R := by
    apply Complex.ofReal_injective; rw [hsSq_eq_trace_mul_star, hsSq_eq_trace_mul_star]
    rw [show (fourier3 p * R * star (fourier3 p)) * star (fourier3 p * R * star (fourier3 p)) =
        fourier3 p * (R * star R) * star (fourier3 p) by
      simp only [star_mul, star_star, mul_assoc]
      rw [← mul_assoc (star (fourier3 p)) (fourier3 p), star_fourier3_mul, one_mul],
      CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_mul, Matrix.trace_mul_cycle,
      ← CStarMatrix.ofMatrix_symm_mul, star_fourier3_mul,
      show CStarMatrix.ofMatrix.symm (1 : CStarMatrix (V3 p) (V3 p) ℂ) = 1 from rfl, one_mul]
  have hR_hs : hsSq R = ∑ u ∈ Finset.univ.erase 0, A u ^ 2 := by
    have hrow : ∀ x : V3 p, ∑ y : V3 p, ‖R x y‖ ^ 2 =
        ∑ u ∈ Finset.univ.erase 0, ‖Y₀ x (x + u)‖ ^ 2 := fun x ↦ by
      rw [← Equiv.sum_comp (Equiv.addLeft x),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : V3 p)),
        show R x (Equiv.addLeft x 0) = 0 by simp [R, D], norm_zero, sq, mul_zero, zero_add]
      exact Finset.sum_congr rfl fun u hu ↦ by
        simp [R, D, show x ≠ x + u from fun h ↦ Finset.ne_of_mem_erase hu (by simpa using h.symm)]
    rw [hsSq]; simp_rw [hrow]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ ↦ (hA_sq u).symm
  have hpt : ∀ x : V3 p, ‖Y₀ x x‖ ^ 2 ≤
      2 * ‖(fourier3 p * Y₀ * star (fourier3 p) - Y₀) x x‖ ^ 2 +
      2 * ‖(fourier3 p * R * star (fourier3 p)) x x‖ ^ 2 := fun x ↦ by
    have hm : fourier3 p * Y₀ * star (fourier3 p) =
        fourier3 p * D * star (fourier3 p) + fourier3 p * R * star (fourier3 p) := by
      conv_lhs => rw [show Y₀ = D + R by simp [R], mul_add, add_mul]
    rw [show Y₀ x x = -((fourier3 p * Y₀ * star (fourier3 p) - Y₀) x x) +
        (fourier3 p * R * star (fourier3 p)) x x by
      simp only [CStarMatrix.sub_apply, hm, CStarMatrix.add_apply, hD_diag x, zero_add]; ring]
    exact (norm_add_sq_le _ _).trans_eq (by rw [norm_neg])
  have hsum_pt := (Finset.sum_le_sum (s := Finset.univ) fun x _ ↦ hpt x).trans_eq
    (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum])
  rw [show A 0 ^ 2 = ∑ x : V3 p, ‖Y₀ x x‖ ^ 2 by simp [hA_sq 0]]
  linarith [(hsSq_diag_le (fourier3 p * Y₀ * star (fourier3 p) - Y₀)).trans_eq
    (hsSq_conj_sub Y₀ (fourier3 p) fourier3_mul_star),
    (hsSq_diag_le (fourier3 p * R * star (fourier3 p))).trans_eq hFR_hs]

private lemma v3_s3_sum_eq {p : ℕ} [NeZero p] (F : V3 p → ℝ) :
    ∑ u ∈ Finset.univ.filter (fun u : V3 p ↦ u.2.2 ≠ 0), F u =
      ∑ t ∈ Finset.univ.erase (0 : ZMod p), ∑ q : ZMod p × ZMod p, F (q.1, q.2, t) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun u _ ↦ (u.2.2, (u.1, u.2.1)))
    (fun u hu ↦ Finset.mem_product.mpr ⟨Finset.mem_erase.mpr
      ⟨(Finset.mem_filter.mp hu).2, Finset.mem_univ _⟩, Finset.mem_univ _⟩)
    (fun a _ b _ h ↦ Prod.ext (congrArg (Prod.fst ∘ Prod.snd) h)
      (Prod.ext (congrArg (Prod.snd ∘ Prod.snd) h) (congrArg Prod.fst h)))
    (fun ⟨t, ⟨u₁, u₂⟩⟩ hp ↦ ⟨(u₁, u₂, t), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.ne_of_mem_erase (Finset.mem_product.mp hp).1⟩, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma v3_s3_pair_le {p : ℕ} [Fact p.Prime] (A : V3 p → ℝ) (i₀ i₁ : Fin 8)
    (σ : Equiv.Perm (V3 p)) (hinv : SimpleGraph.ggPerm p i₁ = (SimpleGraph.ggPerm p i₀)⁻¹)
    (heq : ∀ (t : ZMod p) (q : ZMod p × ZMod p),
      (t * (SimpleGraph.ggPerm p i₀ q).1, t * (SimpleGraph.ggPerm p i₀ q).2, t) =
        σ (t * q.1, t * q.2, t)) :
    ∑ t ∈ Finset.univ.erase (0 : ZMod p),
      (∑ q : ZMod p × ZMod p,
        (A (t * (SimpleGraph.ggPerm p i₀ q).1, t * (SimpleGraph.ggPerm p i₀ q).2, t) -
          A (t * q.1, t * q.2, t)) ^ 2 +
      ∑ q : ZMod p × ZMod p,
        (A (t * (SimpleGraph.ggPerm p i₁ q).1, t * (SimpleGraph.ggPerm p i₁ q).2, t) -
          A (t * q.1, t * q.2, t)) ^ 2) ≤ 2 * ∑ u : V3 p, (A (σ u) - A u) ^ 2 := by
  have hterm : ∑ t ∈ Finset.univ.erase (0 : ZMod p),
      ∑ q : ZMod p × ZMod p, (A (σ (q.1, q.2, t)) - A (q.1, q.2, t)) ^ 2 ≤
      ∑ u : V3 p, (A (σ u) - A u) ^ 2 := by
    rw [← v3_s3_sum_eq fun u ↦ (A (σ u) - A u) ^ 2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _)
  have hsum_eq : ∑ t ∈ Finset.univ.erase (0 : ZMod p),
        (∑ q : ZMod p × ZMod p,
          (A (t * (SimpleGraph.ggPerm p i₀ q).1, t * (SimpleGraph.ggPerm p i₀ q).2, t) -
            A (t * q.1, t * q.2, t)) ^ 2 +
        ∑ q : ZMod p × ZMod p,
          (A (t * (SimpleGraph.ggPerm p i₁ q).1, t * (SimpleGraph.ggPerm p i₁ q).2, t) -
            A (t * q.1, t * q.2, t)) ^ 2) =
      2 * ∑ t ∈ Finset.univ.erase (0 : ZMod p),
        ∑ q : ZMod p × ZMod p, (A (σ (q.1, q.2, t)) - A (q.1, q.2, t)) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hbwd : ∑ q : ZMod p × ZMod p,
        (A (t * (SimpleGraph.ggPerm p i₁ q).1, t * (SimpleGraph.ggPerm p i₁ q).2, t) -
          A (t * q.1, t * q.2, t)) ^ 2 = ∑ q : ZMod p × ZMod p,
        (A (t * (SimpleGraph.ggPerm p i₀ q).1, t * (SimpleGraph.ggPerm p i₀ q).2, t) -
          A (t * q.1, t * q.2, t)) ^ 2 := by
      rw [hinv, ← Equiv.sum_comp (SimpleGraph.ggPerm p i₀)]
      exact Finset.sum_congr rfl fun q _ ↦ by
        simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]; ring
    let mulT := Equiv.prodCongr (Equiv.mulLeft₀ t (Finset.ne_of_mem_erase ht))
      (Equiv.mulLeft₀ t (Finset.ne_of_mem_erase ht))
    have hfwd := (Equiv.sum_comp mulT (fun q ↦ (A (σ (q.1, q.2, t)) - A (q.1, q.2, t)) ^ 2)).symm
    rw [hbwd, hfwd, two_mul]
    congr 1 <;> exact Finset.sum_congr rfl fun q _ ↦ by
      have hm : mulT q = (t * q.1, t * q.2) := rfl; rw [hm, ← heq t q]
  linarith

private def v3CyclePerm (p : ℕ) : Equiv.Perm (V3 p) :=
  { toFun := fun q ↦ (q.2.1, q.2.2, q.1), invFun := fun q ↦ (q.2.2, q.1, q.2.1),
    left_inv := fun ⟨_, _, _⟩ ↦ rfl, right_inv := fun ⟨_, _, _⟩ ↦ rfl }

private def shearXPerm (p : ℕ) (c : ZMod p) : Equiv.Perm (V3 p) :=
  { toFun := fun q ↦ (q.1 + 2 * q.2.1 + c * q.2.2, q.2.1, q.2.2),
    invFun := fun q ↦ (q.1 - 2 * q.2.1 - c * q.2.2, q.2.1, q.2.2),
    left_inv := fun ⟨_, _, _⟩ ↦ by ext <;> [ring; rfl; rfl],
    right_inv := fun ⟨_, _, _⟩ ↦ by ext <;> [ring; rfl; rfl] }

private def shearYPerm (p : ℕ) (c : ZMod p) : Equiv.Perm (V3 p) :=
  { toFun := fun q ↦ (q.1, q.2.1 + 2 * q.1 + c * q.2.2, q.2.2),
    invFun := fun q ↦ (q.1, q.2.1 - 2 * q.1 - c * q.2.2, q.2.2),
    left_inv := fun ⟨_, _, _⟩ ↦ by ext <;> [rfl; ring; rfl],
    right_inv := fun ⟨_, _, _⟩ ↦ by ext <;> [rfl; ring; rfl] }

private lemma sum_union_sq_le {α : Type*} [DecidableEq α] (S T : Finset α) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ S ∪ T, f x ≤ ∑ x ∈ S, f x + ∑ x ∈ T, f x := by
  linarith [Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := f),
    Finset.sum_nonneg (s := S ∩ T) fun x _ ↦ hf x]

private lemma v3_nz_le_s3 {p : ℕ} [NeZero p] (A : V3 p → ℝ) :
    ∑ u ∈ Finset.univ.erase (0 : V3 p), A u ^ 2 ≤
      8 * (∑ u : V3 p, (A (v3CyclePerm p u) - A u) ^ 2) +
      7 * ∑ v ∈ Finset.univ.filter (fun u : V3 p ↦ u.2.2 ≠ 0), A v ^ 2 := by
  let σC := v3CyclePerm p; let S3 : Finset (V3 p) := Finset.univ.filter fun u : V3 p ↦ u.2.2 ≠ 0
  let S1 : Finset (V3 p) := Finset.univ.filter fun u : V3 p ↦ u.1 ≠ 0
  let S2 : Finset (V3 p) := Finset.univ.filter fun u : V3 p ↦ u.2.1 ≠ 0
  have hnz_sub : Finset.univ.erase (0 : V3 p) ⊆ S3 ∪ S1 ∪ S2 := fun u hu ↦ by
    have hco : u.2.2 ≠ 0 ∨ u.1 ≠ 0 ∨ u.2.1 ≠ 0 := by
      by_contra h; push Not at h
      exact Finset.ne_of_mem_erase hu (Prod.ext h.2.1 (Prod.ext h.2.2 h.1))
    rcases hco with h3 | h1 | h2 <;> [simp [S3, h3]; simp [S1, h1]; simp [S2, h2]]
  have hC_step : ∀ S T : Finset (V3 p), (∀ u ∈ S, σC u ∈ T) →
      ∑ u ∈ S, A u ^ 2 ≤
        2 * (∑ u : V3 p, (A (σC u) - A u) ^ 2) + 2 * ∑ v ∈ T, A v ^ 2 := fun S T hST ↦ by
    have h1 : ∑ u ∈ S, A u ^ 2 ≤
        2 * ∑ u ∈ S, (A (σC u) - A u) ^ 2 + 2 * ∑ u ∈ S, A (σC u) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun u _ ↦ by nlinarith [sq_nonneg (2 * A (σC u) - A u)]
    have h3 : ∑ u ∈ S, A (σC u) ^ 2 ≤ ∑ v ∈ T, A v ^ 2 :=
      (Finset.sum_image (f := fun v ↦ A v ^ 2) fun a _ b _ h ↦ σC.injective h).symm.trans_le
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hST)
          fun _ _ _ ↦ sq_nonneg _)
    linarith [Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (f := fun u ↦ (A (σC u) - A u) ^ 2) (fun _ _ _ ↦ sq_nonneg _)]
  have hS1 := hC_step S1 S3 fun u hu ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
  have hS2 := hC_step S2 S1 fun u hu ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hnz_sub (f := fun u ↦ A u ^ 2)
    (fun _ _ _ ↦ sq_nonneg _)
  change _ ≤ _ + 7 * ∑ v ∈ S3, A v ^ 2
  linarith [sum_union_sq_le (S3 ∪ S1) S2 (fun u ↦ A u ^ 2) (fun _ ↦ sq_nonneg _),
    sum_union_sq_le S3 S1 (fun u ↦ A u ^ 2) (fun _ ↦ sq_nonneg _)]

private lemma v3_spectral_gap {p : ℕ} [Fact p.Prime] (hp13 : 13 ≤ p) :
    ∃ U : Fin 8 → CStarMatrix (V3 p) (V3 p) ℂ, (∀ r, star (U r) * U r = 1) ∧
      ∀ Y : CStarMatrix (V3 p) (V3 p) ℂ,
        hsSq (Y - (((p : ℂ) ^ 3)⁻¹ * Matrix.trace (CStarMatrix.ofMatrix.symm Y)) • 1) ≤
          675 * ∑ r : Fin 8, hsSq (Y * U r - U r * Y) := by
  let U : Fin 8 → CStarMatrix (V3 p) (V3 p) ℂ :=
    ![fourier3 p, permCStarMatrix (v3CyclePerm p), clock3 p (1, 0, 0), clock3 p (0, 1, 0),
      permCStarMatrix (shearXPerm p 0), permCStarMatrix (shearXPerm p 1),
      permCStarMatrix (shearYPerm p 0), permCStarMatrix (shearYPerm p 1)]
  refine ⟨U, fun r ↦ ?_, fun Y ↦ ?_⟩
  · fin_cases r
    exacts [star_fourier3_mul, star_permCStarMatrix_mul _, star_clock3_mul _, star_clock3_mul _,
      star_permCStarMatrix_mul _, star_permCStarMatrix_mul _, star_permCStarMatrix_mul _,
      star_permCStarMatrix_mul _]
  · let trY : ℂ := ((p : ℂ) ^ 3)⁻¹ * Matrix.trace (CStarMatrix.ofMatrix.symm Y)
    let Y₀ : CStarMatrix (V3 p) (V3 p) ℂ := Y - trY • 1
    have htrY₀ : Matrix.trace (CStarMatrix.ofMatrix.symm Y₀) = 0 := by
      have hp0 : (p : ℂ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.mpr (NeZero.ne p))
      have htr1 : Matrix.trace (CStarMatrix.ofMatrix.symm (1 : CStarMatrix (V3 p) (V3 p) ℂ)) =
          (p : ℂ) ^ 3 := by
        change Matrix.trace (1 : Matrix (V3 p) (V3 p) ℂ) = _
        rw [Matrix.trace_one, Fintype.card_prod, Fintype.card_prod, ZMod.card]; push_cast; ring
      rw [show CStarMatrix.ofMatrix.symm Y₀ = CStarMatrix.ofMatrix.symm Y -
        trY • CStarMatrix.ofMatrix.symm 1 from rfl, Matrix.trace_sub, Matrix.trace_smul,
        smul_eq_mul, htr1]
      dsimp [trY]; field_simp [hp0]; ring
    have hcomm_eq : ∀ U₀ : CStarMatrix (V3 p) (V3 p) ℂ,
        Y₀ * U₀ - U₀ * Y₀ = Y * U₀ - U₀ * Y := fun U₀ ↦ by simp [Y₀, sub_mul, mul_sub]
    let A : V3 p → ℝ := fun u ↦ Real.sqrt (∑ x : V3 p, ‖Y₀ x (x + u)‖ ^ 2)
    have hA_sq : ∀ u : V3 p, A u ^ 2 = ∑ x : V3 p, ‖Y₀ x (x + u)‖ ^ 2 := fun u ↦
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hY₀_hs : hsSq Y₀ = ∑ u : V3 p, A u ^ 2 := by
      simp only [hsSq, hA_sq]
      rw [show (∑ x : V3 p, ∑ y : V3 p, ‖Y₀ x y‖ ^ 2) =
          ∑ x : V3 p, ∑ u : V3 p, ‖Y₀ x (x + u)‖ ^ 2 from
        Finset.sum_congr rfl fun x _ ↦ (Equiv.sum_comp (Equiv.addLeft x) _).symm, Finset.sum_comm]
    let ePerm (σ : Equiv.Perm (V3 p)) : ℝ := ∑ u : V3 p, (A (σ u) - A u) ^ 2
    have hPerm_bd : ∀ (k : Fin 8) (σ : Equiv.Perm (V3 p)),
        U k = permCStarMatrix σ → (∀ x u : V3 p, σ (x + u) = σ x + σ u) →
        ePerm σ ≤ hsSq (Y * U k - U k * Y) := fun k σ hUk hσ ↦ by
      rw [hUk, ← hcomm_eq]; exact v3_perm_comm_sq Y₀ A (fun _ ↦ Real.sqrt_nonneg _) hA_sq σ hσ
    have hZ1_bd : ∑ u : V3 p, ‖zetaPow p (-u.1) - 1‖ ^ 2 * A u ^ 2 =
        hsSq (Y * U 2 - U 2 * Y) := by
      simpa [U, dot3, ← hA_sq, hcomm_eq] using v3_clock_comm_sq Y₀ (1, 0, 0)
    have hZ2_bd : ∑ u : V3 p, ‖zetaPow p (-u.2.1) - 1‖ ^ 2 * A u ^ 2 =
        hsSq (Y * U 3 - U 3 * Y) := by
      simpa [U, dot3, ← hA_sq, hcomm_eq] using v3_clock_comm_sq Y₀ (0, 1, 0)
    have hC_bd := hPerm_bd 1 (v3CyclePerm p) rfl fun _ _ ↦ by simp [v3CyclePerm]
    have hg0_bd := hPerm_bd 4 (shearXPerm p 0) rfl fun _ _ ↦ by simp [shearXPerm]; ring
    have hg2_bd := hPerm_bd 5 (shearXPerm p 1) rfl fun _ _ ↦ by simp [shearXPerm]; ring
    have hg4_bd := hPerm_bd 6 (shearYPerm p 0) rfl fun _ _ ↦ by simp [shearYPerm]; ring
    have hg6_bd := hPerm_bd 7 (shearYPerm p 1) rfl fun _ _ ↦ by simp [shearYPerm]; ring
    have hA0_le : A 0 ^ 2 ≤
        2 * hsSq (Y * U 0 - U 0 * Y) + 2 * ∑ u ∈ Finset.univ.erase 0, A u ^ 2 := by
      simpa [U, hcomm_eq] using v3_fourier_diag_le Y₀ htrY₀ A hA_sq
    have hnz_le := v3_nz_le_s3 A
    have hp0 := v3_s3_pair_le A 0 1 (shearXPerm p 0) rfl fun t q ↦ by
      change (t * (q.1 + 2 * q.2), t * q.2, t) = _; dsimp [shearXPerm]; ext <;> [ring; rfl; rfl]
    have hp2 := v3_s3_pair_le A 2 3 (shearXPerm p 1) rfl fun t q ↦ by
      change (t * (q.1 + 2 * q.2 + 1), t * q.2, t) = _
      dsimp [shearXPerm]; ext <;> [ring; rfl; rfl]
    have hp4 := v3_s3_pair_le A 4 5 (shearYPerm p 0) rfl fun t q ↦ by
      change (t * q.1, t * (q.2 + 2 * q.1), t) = _; dsimp [shearYPerm]; ext <;> [rfl; ring; rfl]
    have hp6 := v3_s3_pair_le A 6 7 (shearYPerm p 1) rfl fun t q ↦ by
      change (t * q.1, t * (q.2 + 2 * q.1 + 1), t) = _
      dsimp [shearYPerm]; ext <;> [rfl; ring; rfl]
    have hgg_sum : ∑ t ∈ Finset.univ.erase (0 : ZMod p), ∑ i : Fin 8, ∑ q : ZMod p × ZMod p,
          (A (t * (SimpleGraph.ggPerm p i q).1, t * (SimpleGraph.ggPerm p i q).2, t) -
            A (t * q.1, t * q.2, t)) ^ 2 ≤
        2 * (ePerm (shearXPerm p 0) + ePerm (shearXPerm p 1) +
          ePerm (shearYPerm p 0) + ePerm (shearYPerm p 1)) := by
      simp_rw [Fin.sum_univ_eight, Finset.sum_add_distrib] at hp0 hp2 hp4 hp6 ⊢; linarith
    have hZ_sum : ∑ t ∈ Finset.univ.erase (0 : ZMod p), ∑ q : ZMod p × ZMod p,
          (‖zetaPow p (-q.1) - 1‖ ^ 2 + ‖zetaPow p (-q.2) - 1‖ ^ 2) * A (q.1, q.2, t) ^ 2 ≤
        (∑ u : V3 p, ‖zetaPow p (-u.1) - 1‖ ^ 2 * A u ^ 2) +
          ∑ u : V3 p, ‖zetaPow p (-u.2.1) - 1‖ ^ 2 * A u ^ 2 := by
      rw [← v3_s3_sum_eq fun u : V3 p ↦
        (‖zetaPow p (-u.1) - 1‖ ^ 2 + ‖zetaPow p (-u.2.1) - 1‖ ^ 2) * A u ^ 2]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ ↦ by positivity)).trans_eq (by simp_rw [add_mul, Finset.sum_add_distrib])
    have hS3_le : (7 / 9 : ℝ) * ∑ v ∈ Finset.univ.filter (fun u : V3 p ↦ u.2.2 ≠ 0), A v ^ 2 ≤
        25 * (ePerm (shearXPerm p 0) + ePerm (shearXPerm p 1) +
          ePerm (shearYPerm p 0) + ePerm (shearYPerm p 1)) +
          8 * ((∑ u : V3 p, ‖zetaPow p (-u.1) - 1‖ ^ 2 * A u ^ 2) +
            ∑ u : V3 p, ‖zetaPow p (-u.2.1) - 1‖ ^ 2 * A u ^ 2) := by
      have hsum_sl := Finset.sum_le_sum fun t (ht : t ∈ Finset.univ.erase (0 : ZMod p)) ↦
        gg_slice_bound hp13 A t (Finset.ne_of_mem_erase ht)
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← v3_s3_sum_eq (fun u ↦ A u ^ 2)]
        at hsum_sl; linarith
    rw [hY₀_hs, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : V3 p)), Fin.sum_univ_eight]
    have hnn : ∀ r : Fin 8, 0 ≤ hsSq (Y * U r - U r * Y) := fun r ↦ hsSq_nonneg _
    linarith [hnn 0, hnn 1, hnn 2, hnn 3, hnn 4, hnn 5, hnn 6, hnn 7]

private def embBlock {α β γ : Type*} [DecidableEq β] (e : α ⊕ β ≃ γ)
    (U : CStarMatrix α α ℂ) : CStarMatrix γ γ ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun i j ↦ match e.symm i, e.symm j with
    | .inl a, .inl b => U a b
    | .inr x, .inr y => if x = y then 1 else 0
    | _, _ => 0)

private def restrBlock {α β γ : Type*} (e : α ⊕ β ≃ γ) (X : CStarMatrix γ γ ℂ) :
    CStarMatrix α α ℂ := CStarMatrix.ofMatrix (Matrix.of fun a b ↦ X (e (.inl a)) (e (.inl b)))

private lemma embBlock_star_mul {α β γ : Type*} [Fintype α] [Finite β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (e : α ⊕ β ≃ γ) {U : CStarMatrix α α ℂ} (hU : star U * U = 1) :
    star (embBlock e U) * embBlock e U = 1 := by
  have : Fintype β := Fintype.ofFinite β
  ext i j; simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, embBlock,
    CStarMatrix.ofMatrix_apply, Matrix.of_apply]
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  cases hi : e.symm i <;> cases hj : e.symm j
  · rename_i a b
    simp only [Equiv.symm_apply_apply, Finset.sum_const_zero, add_zero, zero_mul, star_zero]
    have hij : i = j ↔ a = b := by rw [← e.symm.apply_eq_iff_eq, hi, hj]; simp
    simpa [CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.one_apply, hij] using
      congrArg (fun M : CStarMatrix α α ℂ ↦ M a b) hU
  · simp [show i ≠ j from fun h ↦ by rw [h, hj] at hi; cases hi]
  · simp [show i ≠ j from fun h ↦ by rw [h, hj] at hi; cases hi]
  · rename_i x y
    simp only [Equiv.symm_apply_apply, mul_zero, star_zero, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single x (fun k _ hk ↦ by simp [hk]) (by simp)]
    have hij : i = j ↔ x = y := by rw [← e.symm.apply_eq_iff_eq, hi, hj]; simp
    by_cases hxy : x = y <;> simp [CStarMatrix.one_apply, hxy, hij]

private lemma restrBlock_comm {α β γ : Type*} [Fintype α] [Finite β] [Fintype γ]
    [DecidableEq β] (e : α ⊕ β ≃ γ) (X : CStarMatrix γ γ ℂ) (U : CStarMatrix α α ℂ) :
    restrBlock e (X * embBlock e U - embBlock e U * X) =
      restrBlock e X * U - U * restrBlock e X := by
  have : Fintype β := Fintype.ofFinite β
  ext a b
  simp only [restrBlock, CStarMatrix.sub_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
    CStarMatrix.mul_apply, embBlock]
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type, ← Equiv.sum_comp e, Fintype.sum_sum_type]
  simp only [Equiv.symm_apply_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]

private lemma hsSq_restrBlock_le {α β γ : Type*} [Fintype α] [Finite β] [Fintype γ]
    (e : α ⊕ β ≃ γ) (A : CStarMatrix γ γ ℂ) : hsSq (restrBlock e A) ≤ hsSq A := by
  have : Fintype β := Fintype.ofFinite β
  simp only [hsSq, restrBlock, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun a _ ↦ ?_) (by positivity)
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  exact le_add_of_le_of_nonneg le_rfl (by positivity)

private def rotPerm {N : ℕ} (hN : 0 < N) (s : ℕ) (hs : s < N) : Equiv.Perm (Fin N) where
  toFun i := ⟨(i.1 + s) % N, Nat.mod_lt _ hN⟩
  invFun i := ⟨(i.1 + (N - s)) % N, Nat.mod_lt _ hN⟩
  left_inv i := by ext; dsimp; rw [Nat.mod_add_mod,
    show i.1 + s + (N - s) = i.1 + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  right_inv i := by ext; dsimp; rw [Nat.mod_add_mod,
    show i.1 + (N - s) + s = i.1 + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

private lemma exists_prime_cube_window {N : ℕ} (hN : 10648 ≤ N) :
    ∃ p : ℕ, p.Prime ∧ 13 ≤ p ∧ p ^ 3 ≤ N ∧ N < 8 * p ^ 3 := by
  let S : Finset ℕ := (Finset.range (N + 1)).filter fun k ↦ (2 * k) ^ 3 ≤ N
  have h11 : 11 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by norm_num; omega⟩
  let k := S.max' ⟨11, h11⟩; have hk11 : 11 ≤ k := Finset.le_max' S 11 h11
  have hk_le : (2 * k) ^ 3 ≤ N := (Finset.mem_filter.mp (Finset.max'_mem S ⟨11, h11⟩)).2
  have hk_lt : N < (2 * (k + 1)) ^ 3 := by
    by_contra hcon; push Not at hcon
    have hpow : k + 1 ≤ (2 * (k + 1)) ^ 3 :=
      (by omega : k + 1 ≤ 2 * (k + 1)).trans (Nat.le_self_pow (by decide) _)
    have := Finset.le_max' S (k + 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcon⟩); omega
  obtain ⟨p, hp_pr, hkp, hp2k⟩ := Nat.exists_prime_lt_and_le_two_mul k (by omega)
  have hp13 : 13 ≤ p := by
    by_contra hcon
    have : p = 12 := by omega
    subst this; exact absurd hp_pr (by decide)
  refine ⟨p, hp_pr, hp13, (Nat.pow_le_pow_left hp2k 3).trans hk_le,
    hk_lt.trans_le ((Nat.pow_le_pow_left (by omega : 2 * (k + 1) ≤ 2 * p) 3).trans_eq (by ring))⟩

private lemma cstarMatrix_offdiag_R0_bd {N d p : ℕ} [NeZero p]
    (e : V3 p ⊕ Fin (N - d) ≃ Fin N)
    (he_lt : ∀ v : V3 p, (e (.inl v)).1 < d) (he_ge : ∀ y : Fin (N - d), ¬ (e (.inr y)).1 < d)
    (X : CStarMatrix (Fin N) (Fin N) ℂ) :
    let R₀ : CStarMatrix (Fin N) (Fin N) ℂ :=
      CStarMatrix.ofMatrix (Matrix.diagonal fun i : Fin N ↦ if i.1 < d then (1 : ℂ) else -1)
    ∑ v : V3 p, ∑ y : Fin (N - d), ‖X (e (.inl v)) (e (.inr y))‖ ^ 2 ≤
      (1 / 4 : ℝ) * hsSq (X * R₀ - R₀ * X) := by
  intro R₀
  have hpt : ∀ (v : V3 p) (y : Fin (N - d)),
      4 * ‖X (e (.inl v)) (e (.inr y))‖ ^ 2 =
        ‖(X * R₀ - R₀ * X) (e (.inl v)) (e (.inr y))‖ ^ 2 := fun v y ↦ by
    simp only [CStarMatrix.sub_apply, CStarMatrix.mul_apply, R₀, CStarMatrix.ofMatrix_apply,
      Matrix.diagonal_apply]
    rw [Finset.sum_eq_single (e (.inr y)) (fun k _ hk ↦ by simp [hk]) (by simp),
      Finset.sum_eq_single (e (.inl v)) (fun k _ hk ↦ by simp [Ne.symm hk]) (by simp)]
    simp only [he_lt v, ↓reduceIte, he_ge y, mul_neg, mul_one, one_mul]
    rw [show -X (e (.inl v)) (e (.inr y)) - X (e (.inl v)) (e (.inr y)) =
      (-2 : ℂ) * X (e (.inl v)) (e (.inr y)) by ring, norm_mul,
      show ‖(-2 : ℂ)‖ = 2 by norm_num]; ring
  have hsum : 4 * ∑ v : V3 p, ∑ y : Fin (N - d), ‖X (e (.inl v)) (e (.inr y))‖ ^ 2 ≤
      hsSq (X * R₀ - R₀ * X) := by
    rw [Finset.mul_sum]; simp_rw [Finset.mul_sum, hpt]
    rw [hsSq, ← Equiv.sum_comp e]; simp_rw [← Equiv.sum_comp e]; rw [Fintype.sum_sum_type]
    refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun v _ ↦ ?_) (by positivity)
    rw [Fintype.sum_sum_type]; exact le_add_of_nonneg_of_le (by positivity) le_rfl
  linarith

private lemma cstarMatrix_row_bd {N d p : ℕ} [NeZero p]
    (e : V3 p ⊕ Fin (N - d) ≃ Fin N) (σr : Equiv.Perm (Fin N))
    (X : CStarMatrix (Fin N) (Fin N) ℂ) (μ₀ : ℂ) (k : Fin N) (ak : V3 p)
    (hσk : σr (e (.inl ak)) = k) :
    let Pr : CStarMatrix (Fin N) (Fin N) ℂ := permCStarMatrix σr
    let Δr : CStarMatrix (Fin N) (Fin N) ℂ := Pr * X * star Pr - X
    let Y₀ : CStarMatrix (V3 p) (V3 p) ℂ := restrBlock e X - μ₀ • 1
    ∑ l : Fin N, ‖(X - μ₀ • 1) k l‖ ^ 2 ≤
      2 * (∑ b : Fin N, ‖Δr (e (.inl ak)) b‖ ^ 2) + 2 * (∑ c : V3 p, ‖Y₀ ak c‖ ^ 2) +
      2 * ∑ y : Fin (N - d), ‖X (e (.inl ak)) (e (.inr y))‖ ^ 2 := by
  intro Pr Δr Y₀
  have hcomp : ∑ l : Fin N, ‖(X - μ₀ • 1) k l‖ ^ 2 = ∑ b : V3 p ⊕ Fin (N - d),
      ‖(X - μ₀ • 1) (σr (e (.inl ak))) (σr (e b))‖ ^ 2 := by
    rw [← Equiv.sum_comp σr, ← Equiv.sum_comp e]; exact Finset.sum_congr rfl fun b _ ↦ by rw [hσk]
  rw [hcomp, Fintype.sum_sum_type]
  have h1 : ∑ c : V3 p, ‖(X - μ₀ • 1) (σr (e (.inl ak))) (σr (e (.inl c)))‖ ^ 2 ≤
      2 * ∑ c : V3 p, ‖Δr (e (.inl ak)) (e (.inl c))‖ ^ 2 + 2 * ∑ c : V3 p, ‖Y₀ ak c‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    rw [show (X - μ₀ • 1) (σr (e (.inl ak))) (σr (e (.inl c))) =
        Δr (e (.inl ak)) (e (.inl c)) + Y₀ ak c by
      simp only [Δr, Pr, Y₀, restrBlock, CStarMatrix.sub_apply, CStarMatrix.smul_apply,
        smul_eq_mul, permCStarMatrix_conj_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
        CStarMatrix.one_apply, σr.apply_eq_iff_eq, e.apply_eq_iff_eq, Sum.inl.injEq]
      by_cases hc : ak = c <;> simp [hc]]
    exact norm_add_sq_le _ _
  have h2 : ∑ y : Fin (N - d), ‖(X - μ₀ • 1) (σr (e (.inl ak))) (σr (e (.inr y)))‖ ^ 2 ≤
      2 * ∑ y : Fin (N - d), ‖Δr (e (.inl ak)) (e (.inr y))‖ ^ 2 +
      2 * ∑ y : Fin (N - d), ‖X (e (.inl ak)) (e (.inr y))‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    rw [show (X - μ₀ • 1) (σr (e (.inl ak))) (σr (e (.inr y))) =
        Δr (e (.inl ak)) (e (.inr y)) + X (e (.inl ak)) (e (.inr y)) by
      have hne : e (.inl ak) ≠ e (.inr y) := by simp [e.apply_eq_iff_eq]
      simp only [Δr, Pr, CStarMatrix.sub_apply, CStarMatrix.smul_apply, smul_eq_mul,
        permCStarMatrix_conj_apply, CStarMatrix.one_apply, σr.apply_eq_iff_eq, hne, ↓reduceIte,
        mul_zero, sub_zero]; ring]
    exact norm_add_sq_le _ _
  linarith [show ∑ c : V3 p, ‖Δr (e (.inl ak)) (e (.inl c))‖ ^ 2 +
      ∑ y : Fin (N - d), ‖Δr (e (.inl ak)) (e (.inr y))‖ ^ 2 =
      ∑ b : Fin N, ‖Δr (e (.inl ak)) b‖ ^ 2 by
    rw [← Equiv.sum_comp e (fun b ↦ ‖Δr (e (.inl ak)) b‖ ^ 2), Fintype.sum_sum_type]]

private lemma cstarMatrix_spectral_gap (N : ℕ) (hN : 10648 ≤ N) :
    ∃ U : Fin 17 → CStarMatrix (Fin N) (Fin N) ℂ, (∀ r, ‖U r‖ ≤ 1) ∧
      ∀ X : CStarMatrix (Fin N) (Fin N) ℂ,
        (1 / 10800 : ℝ) * ‖(matrixNormTrace N).toGNS (X - (matrixNormTrace N X) • 1)‖ ^ 2 ≤
          ∑ r : Fin 17, ‖(matrixNormTrace N).toGNS (X * U r - U r * X)‖ ^ 2 := by
  have hNe : NeZero N := ⟨by omega⟩
  obtain ⟨p, hp_pr, hp13, hd_le, hN_lt⟩ := exists_prime_cube_window hN; let d : ℕ := p ^ 3
  have hd_pos : 0 < d := by have : 13 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp13 3; omega
  have hpfact : Fact p.Prime := ⟨hp_pr⟩
  obtain ⟨U_v3, hU_v3_unit, hU_v3_gap⟩ := v3_spectral_gap (p := p) hp13
  let eV : V3 p ≃ Fin d := (Fintype.equivFin (V3 p)).trans
    (finCongr (by simp [V3, ZMod.card, d]; ring))
  let e : V3 p ⊕ Fin (N - d) ≃ Fin N := (Equiv.sumCongr eV (Equiv.refl _)).trans
    { toFun := Sum.elim (fun a ↦ ⟨a.1, by omega⟩) (fun b ↦ ⟨d + b.1, by omega⟩),
      invFun := fun i ↦ if hi : i.1 < d then .inl ⟨i.1, hi⟩ else .inr ⟨i.1 - d, by omega⟩,
      left_inv := fun s ↦ by cases s with | inl a => simp [a.2] | inr b => simp,
      right_inv := fun i ↦ by
        by_cases hi : i.1 < d <;> [simp only [hi, ↓reduceDIte, Sum.elim_inl];
          (simp only [hi, ↓reduceDIte, Sum.elim_inr]; ext; dsimp; omega)] }
  let R₀ : CStarMatrix (Fin N) (Fin N) ℂ :=
    CStarMatrix.ofMatrix (Matrix.diagonal fun i : Fin N ↦ if i.1 < d then (1 : ℂ) else -1)
  have hR₀_unit : star R₀ * R₀ = 1 := by
    ext i j; simp only [R₀, CStarMatrix.mul_apply, CStarMatrix.star_apply,
      CStarMatrix.ofMatrix_apply, Matrix.diagonal_apply, CStarMatrix.one_apply]
    rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (by simp)]
    by_cases hij : i = j <;> [(subst hij; split_ifs <;> simp); simp [hij]]
  let s (r : Fin 8) : ℕ := min (r.1 * d) (N - d)
  let σ (r : Fin 8) : Equiv.Perm (Fin N) := rotPerm (by omega) (s r) (by dsimp [s]; omega)
  let P (r : Fin 8) : CStarMatrix (Fin N) (Fin N) ℂ := permCStarMatrix (σ r)
  let U : Fin 17 → CStarMatrix (Fin N) (Fin N) ℂ := fun k ↦
    if h8 : k.1 < 8 then embBlock e (U_v3 ⟨k.1, h8⟩)
    else if _h9 : k.1 = 8 then R₀ else P ⟨k.1 - 9, by omega⟩
  refine ⟨U, fun k ↦ norm_le_one_of_star_mul_self_eq_one ?_, fun X ↦ ?_⟩
  · by_cases h8 : k.1 < 8
    · simp only [U, h8, ↓reduceDIte]; exact embBlock_star_mul e (hU_v3_unit _)
    · by_cases h9 : k.1 = 8 <;> simp only [U, h8, h9, ↓reduceDIte]
      exacts [hR₀_unit, star_permCStarMatrix_mul _]
  · let X₀ : CStarMatrix (V3 p) (V3 p) ℂ := restrBlock e X
    let μ₀ : ℂ := ((p : ℂ) ^ 3)⁻¹ * Matrix.trace (CStarMatrix.ofMatrix.symm X₀)
    let Y₀ : CStarMatrix (V3 p) (V3 p) ℂ := X₀ - μ₀ • 1
    let Δ (r : Fin 8) : CStarMatrix (Fin N) (Fin N) ℂ := P r * X * star (P r) - X
    have hR₀_bd := cstarMatrix_offdiag_R0_bd e (fun v ↦ by simp [e]) (fun y ↦ by simp [e]) X
    let r₀ (k : Fin N) : Fin 8 :=
      if h : k.1 < N - d then ⟨k.1 / d, (Nat.div_lt_iff_lt_mul hd_pos).mpr (by omega)⟩ else 7
    have hr₀_cov : ∀ k : Fin N, s (r₀ k) ≤ k.1 ∧ k.1 < s (r₀ k) + d := fun k ↦ by
      by_cases h : k.1 < N - d
      · rw [show s (r₀ k) = (k.1 / d) * d by
          have := Nat.div_mul_le_self k.1 d
          simp only [r₀, s, h, ↓reduceDIte]; exact min_eq_left (by omega)]
        exact ⟨Nat.div_mul_le_self k.1 d, by rw [mul_comm]; exact Nat.lt_mul_div_succ k.1 hd_pos⟩
      · have hs7 : s (r₀ k) = N - d := by
          simp only [r₀, s, h, ↓reduceDIte]; exact min_eq_right (by change N - d ≤ 7 * d; omega)
        rw [hs7]; omega
    let aV (k : Fin N) : V3 p := eV.symm ⟨k.1 - s (r₀ k), by have := (hr₀_cov k).2; omega⟩
    have hσ_aV : ∀ k : Fin N, σ (r₀ k) (e (.inl (aV k))) = k := fun k ↦ by
      have := hr₀_cov k; ext; dsimp [σ, rotPerm]
      rw [show (e (.inl (aV k))).1 = k.1 - s (r₀ k) by simp [e, aV],
        show k.1 - s (r₀ k) + s (r₀ k) = k.1 by omega, Nat.mod_eq_of_lt k.2]
    have hsum_inj : ∀ g : Fin 8 → V3 p → ℝ, (∀ r v, 0 ≤ g r v) →
        ∑ k : Fin N, g (r₀ k) (aV k) ≤ ∑ r : Fin 8, ∑ v : V3 p, g r v := fun g hg ↦ by
      have himg : ∑ k : Fin N, g (r₀ k) (aV k) =
          ∑ q ∈ Finset.univ.image (fun k : Fin N ↦ (r₀ k, aV k)), g q.1 q.2 := by
        rw [Finset.sum_image]; intro k₁ _ k₂ _ heq; have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq; dsimp at h1 h2; rw [← hσ_aV k₁, ← hσ_aV k₂, h1, h2]
      rw [himg]; exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ ↦ hg _ _)).trans_eq (Fintype.sum_prod_type _)
    have hsum_Δ : ∑ k : Fin N, ∑ b : Fin N, ‖Δ (r₀ k) (e (.inl (aV k))) b‖ ^ 2 ≤
        ∑ r : Fin 8, hsSq (X * P r - P r * X) := by
      refine (hsum_inj (fun r v ↦ ∑ b : Fin N, ‖Δ r (e (.inl v)) b‖ ^ 2)
        (fun _ _ ↦ by positivity)).trans (Finset.sum_le_sum fun r _ ↦ ?_)
      rw [← hsSq_conj_sub X (P r) (permCStarMatrix_mul_star (σ r)), hsSq, ← Equiv.sum_comp e,
        Fintype.sum_sum_type]
      exact le_add_of_le_of_nonneg le_rfl (by positivity)
    have hsum_Y₀ : ∑ k : Fin N, ∑ c : V3 p, ‖Y₀ (aV k) c‖ ^ 2 ≤ 8 * hsSq Y₀ :=
      (hsum_inj (fun _ v ↦ ∑ c : V3 p, ‖Y₀ v c‖ ^ 2) (fun _ _ ↦ by positivity)).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl)
    have hsum_Xoff : ∑ k : Fin N, ∑ y : Fin (N - d), ‖X (e (.inl (aV k))) (e (.inr y))‖ ^ 2 ≤
        2 * hsSq (X * R₀ - R₀ * X) := by
      have h1 := hsum_inj (fun _ v ↦ ∑ y : Fin (N - d), ‖X (e (.inl v)) (e (.inr y))‖ ^ 2)
        (fun _ _ ↦ by positivity)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat] at h1; linarith
    have hY₀_bd : hsSq Y₀ ≤
        675 * ∑ j : Fin 8, hsSq (X * embBlock e (U_v3 j) - embBlock e (U_v3 j) * X) := by
      refine (hU_v3_gap X₀).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
        (by norm_num)); rw [← restrBlock_comm e X (U_v3 j)]; exact hsSq_restrBlock_le e _
    have hsum_U : ∑ k : Fin 17, hsSq (X * U k - U k * X) =
        (∑ j : Fin 8, hsSq (X * embBlock e (U_v3 j) - embBlock e (U_v3 j) * X)) +
        hsSq (X * R₀ - R₀ * X) + ∑ r : Fin 8, hsSq (X * P r - P r * X) := by
      change ∑ k : Fin ((8 + 1) + 8), hsSq (X * U k - U k * X) = _
      rw [Fin.sum_univ_add, Fin.sum_univ_castSucc]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ by simp [U])
        (by simp [U])) (Finset.sum_congr rfl fun r _ ↦ by
        simp [U, show ¬ (9 + r.1 < 8) by omega, show 9 + r.1 ≠ 8 by omega])
    have htotal : hsSq (X - (matrixNormTrace N X) • 1) ≤
        10800 * ∑ k : Fin 17, hsSq (X * U k - U k * X) := by
      have hr := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦
        cstarMatrix_row_bd e (σ (r₀ k)) X μ₀ k (aV k) (hσ_aV k)
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hr
      change hsSq (X - μ₀ • 1) ≤
        2 * (∑ k : Fin N, ∑ b : Fin N, ‖Δ (r₀ k) (e (.inl (aV k))) b‖ ^ 2) +
        2 * (∑ k : Fin N, ∑ c : V3 p, ‖Y₀ (aV k) c‖ ^ 2) +
        2 * ∑ k : Fin N, ∑ y : Fin (N - d), ‖X (e (.inl (aV k))) (e (.inr y))‖ ^ 2 at hr
      linarith [hsSq_sub_trace_le X μ₀,
        Finset.sum_nonneg (s := Finset.univ) fun r _ ↦ hsSq_nonneg (X * P r - P r * X),
        hsSq_nonneg (X * R₀ - R₀ * X)]
    simp_rw [norm_toGNS_cstarMatrix_sq]; rw [← Finset.mul_sum, mul_left_comm]
    refine mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (by positivity))

end MatrixSpectralGap

/-! ### 3. Continuous-Logic Transfer of the Spectral Gap -/

section ContinuousLogicTransfer

private def halfCommTerm (r : Fin 17) : CStarTerm ((0 + 17) + 1) :=
  let ur : CStarTerm ((0 + 17) + 1) := .var (Fin.succ (Fin.cast (Nat.zero_add 17).symm r))
  let x : CStarTerm ((0 + 17) + 1) := .var 0
  .smul (1 / 2 : ℂ) (.add (.mul x ur) (.neg (.mul ur x)))

private lemma norm_halfCommTerm_le_one {A : Type*} [CStarAlgebra A]
    {ρ : Fin ((0 + 17) + 1) → A} (hρ : ∀ i, ‖ρ i‖ ≤ 1) (r : Fin 17) :
    ‖(halfCommTerm r).eval A ρ‖ ≤ 1 := by
  let ur : Fin ((0 + 17) + 1) := Fin.succ (Fin.cast (Nat.zero_add 17).symm r)
  simp only [halfCommTerm, CStarTerm.eval_smul, CStarTerm.eval_add, CStarTerm.eval_mul,
    CStarTerm.eval_neg, CStarTerm.eval_var]
  rw [norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  have hsub := (norm_add_le (ρ 0 * ρ ur) (-(ρ ur * ρ 0))).trans
    (add_le_add (norm_mul_le_one (hρ 0) (hρ ur))
      ((norm_neg _).trans_le (norm_mul_le_one (hρ ur) (hρ 0))))
  linarith

private def gapBodyFormula : CStarFormula ((0 + 17) + 1) :=
  CStarFormula.connective (fun x : Fin (3 + 17) → ℝ ↦
    max 0 ((1 / 10800 : ℝ) * (x 0 - (x 1 ^ 2 + x 2 ^ 2)) -
      ∑ r : Fin 17, 4 * x (Fin.natAdd 3 r))) (by fun_prop)
    (Fin.addCases
      (fun | 0 => trReOf (.mul (.star (.var 0)) (.var 0))
           | 1 => trReOf (.var 0)
           | 2 => trImOf (.var 0))
      (fun r ↦ trReOf (.mul (.star (halfCommTerm r)) (halfCommTerm r))))

private def gapSentence : CStarSentence :=
  CStarFormula.sInfMany 17 (CStarFormula.sSup gapBodyFormula)

private lemma norm_toGNS_sub_smul_one_sq {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (τ : B →ₚ[ℂ] ℂ) (hτ1 : τ 1 = 1) (b : B) :
    ‖τ.toGNS (b - (τ b) • 1)‖ ^ 2 = ‖τ.toGNS b‖ ^ 2 - ‖τ b‖ ^ 2 := by
  have hlin : τ.toGNS (b - (τ b) • 1) = τ.toGNS b - (τ b) • τ.gnsVector := by
    rw [map_sub, map_smul]
    simp_rw [PositiveLinearMap.toGNS_apply, PositiveLinearMap.gnsVector_def]
  have hinn : inner ℂ (τ.toGNS b) ((τ b) • τ.gnsVector) = (‖τ b‖ ^ 2 : ℂ) := by
    rw [inner_smul_right, ← inner_conj_symm, PositiveLinearMap.toGNS_apply,
      τ.inner_gnsVector_coe, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hlin, norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, hinn, ← Complex.ofReal_pow,
    Complex.ofReal_re, norm_smul, τ.norm_gnsVector hτ1, mul_one]; ring

private lemma gapBodyFormula_eval_eq {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (τ : B →ₚ[ℂ] ℂ) (hτ1 : τ 1 = 1)
    (hτ_unit : ∀ x : B, ‖x‖ ≤ 1 →
      τ x = ⟨(trReOf (.var 0)).eval B ![x], (trImOf (.var 0)).eval B ![x]⟩)
    {b : B} (hb : ‖b‖ ≤ 1) {u : Fin 17 → B} (hu : ∀ r, ‖u r‖ ≤ 1) :
    gapBodyFormula.eval B (Fin.cons b (CStarFormula.prependFin u Fin.elim0)) =
      max 0 ((1 / 10800 : ℝ) * ‖τ.toGNS (b - (τ b) • 1)‖ ^ 2 -
        ∑ r : Fin 17, ‖τ.toGNS (b * u r - u r * b)‖ ^ 2) := by
  let ρ : Fin ((0 + 17) + 1) → B := Fin.cons b (CStarFormula.prependFin u Fin.elim0)
  have hρ : ∀ i, ‖ρ i‖ ≤ 1 :=
    CStarFormula.norm_finCons_le (fun j ↦ by
      rw [CStarFormula.prependFin_elim0_apply]; exact hu _) hb
  have hbb : ‖(CStarTerm.mul (.star (.var 0)) (.var 0)).eval B ρ‖ ≤ 1 :=
    norm_mul_le_one (by simpa [ρ, norm_star] using hb) (by simpa [ρ] using hb)
  have hhc : ∀ r : Fin 17,
      ‖(CStarTerm.mul (.star (halfCommTerm r)) (halfCommTerm r)).eval B ρ‖ ≤ 1 :=
    fun r ↦ norm_mul_le_one (by simpa [norm_star] using norm_halfCommTerm_le_one hρ r)
      (norm_halfCommTerm_le_one hρ r)
  have hre {t : CStarTerm ((0 + 17) + 1)} (ht : ‖t.eval B ρ‖ ≤ 1) :
      (trReOf t).eval B ρ = (τ (t.eval B ρ)).re := by
    rw [trReOf_eval_subst, hτ_unit _ ht]
  have him : (trImOf (.var 0)).eval B ρ = (τ b).im := by
    rw [trImOf_eval_subst, CStarTerm.eval_var]; simp [ρ, hτ_unit _ hb]
  rw [gapBodyFormula, CStarFormula.eval_connective]; dsimp only
  rw [show (0 : Fin (3 + 17)) = Fin.castAdd 17 0 from rfl,
    show (1 : Fin (3 + 17)) = Fin.castAdd 17 1 from rfl,
    show (2 : Fin (3 + 17)) = Fin.castAdd 17 2 from rfl]
  simp only [Fin.addCases_left, Fin.addCases_right]
  have hsum : ∑ r : Fin 17, 4 * (trReOf (.mul (.star (halfCommTerm r))
        (halfCommTerm r))).eval B ρ =
      ∑ r : Fin 17, ‖τ.toGNS (b * u r - u r * b)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hre (hhc r)]; simp only [CStarTerm.eval_mul, CStarTerm.eval_star]
    rw [← norm_toGNS_sq τ, show (halfCommTerm r).eval B ρ =
        ((1 / 2 : ℂ)) • (b * u r - u r * b) by
        simp [halfCommTerm, ρ, CStarFormula.prependFin_elim0_apply, sub_eq_add_neg],
      map_smul, norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, mul_pow]; ring
  have hb' : ‖(CStarTerm.var (0 : Fin ((0 + 17) + 1))).eval B ρ‖ ≤ 1 := by
    simpa [ρ] using hb
  rw [hre hbb, hre hb', him, hsum]
  simp only [CStarTerm.eval_mul, CStarTerm.eval_star, CStarTerm.eval_var, ρ, Fin.cons_zero]
  rw [← norm_toGNS_sq τ b, show (τ b).re ^ 2 + (τ b).im ^ 2 = ‖τ b‖ ^ 2 by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring,
    ← norm_toGNS_sub_smul_one_sq τ hτ1 b]

private lemma gapSentence_eval_cstarMatrix (n : ℕ) (hn : 10648 ≤ n + 1) :
    gapSentence.eval (CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = 0 := by
  let M := CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ
  let τ := matrixNormTrace (n + 1)
  have hτ_unit : ∀ x : M, ‖x‖ ≤ 1 →
      τ x = ⟨(trReOf (.var 0)).eval M ![x], (trImOf (.var 0)).eval M ![x]⟩ := fun x hx ↦ by
    rw [trReOf_eval_cstarMatrix n (.var 0) ![x] (by simpa using hx),
      trImOf_eval_cstarMatrix n (.var 0) ![x] (by simpa using hx)]; rfl
  obtain ⟨u, hu_norm, hu_gap⟩ := cstarMatrix_spectral_gap (n + 1) hn
  rw [CStarSentence.eval_def, gapSentence]; refine le_antisymm ?_ ?_
  · refine (CStarFormula.sInfMany_eval_le _ (fun i ↦ i.elim0) hu_norm).trans_eq ?_
    refine eval_sSup_eq_zero_of_nonneg _
      (fun j ↦ by rw [CStarFormula.prependFin_elim0_apply]; exact hu_norm _) fun X hX ↦ ?_
    rw [gapBodyFormula_eval_eq τ (isTracialState_matrixNormTrace (n + 1)).map_one
      hτ_unit hX hu_norm, max_eq_left_iff, sub_nonpos]; exact hu_gap X
  · refine CStarFormula.le_sInfMany_eval _ fun v hv ↦ ?_; rw [CStarFormula.eval_sSup]
    refine (by rw [gapBodyFormula, CStarFormula.eval_connective]; exact le_max_left 0 _ :
      0 ≤ gapBodyFormula.eval M (Fin.cons 0 (CStarFormula.prependFin v Fin.elim0))).trans
      (le_csSup (gapBodyFormula.bddAbove_image_unitBall M
        (fun j ↦ by rw [CStarFormula.prependFin_elim0_apply]; exact hv _))
        (Set.mem_image_of_mem _ (by simp)))

/-- Every unital $C^*$-algebra $B_0$ elementarily equivalent to a nonprincipal matrix ultraproduct
$\prod_\omega M_{n+1}(\mathbb{C})$ admits a unique tracial state $\tau$, an infinite-dimensional
GNS Hilbert space $\mathcal{H}_\tau$, and a finite subset $F \subseteq B_0$ with $\varepsilon > 0$
such that no unit-ball contraction $b \in B_0$ with $\|b\|_{2,\tau} > 1 - \varepsilon$ and
$|\tau(b)| < \varepsilon$ can commute within $\varepsilon$ in $L^2(\tau)$ with all $x \in F$. -/
theorem not_approxCentral_contraction_of_elementarilyEquivalent_matrixUltraproduct
    (ω : Ultrafilter ℕ) (hω : IsNonprincipal ω)
    {B₀ : Type*} [CStarAlgebra B₀] [PartialOrder B₀] [StarOrderedRing B₀]
    (hAB : ElementarilyEquivalent (MatrixUltraproduct ω) B₀) :
    ∃ (τ : B₀ →ₚ[ℂ] ℂ), τ.IsTracialState ∧
      (∀ φ : B₀ →ₚ[ℂ] ℂ, φ.IsTracialState → φ = τ) ∧ (¬ FiniteDimensional ℂ τ.GNS) ∧
      ∃ (F : Finset B₀) (ε : ℝ), 0 < ε ∧
        ∀ b : B₀, ‖b‖ ≤ 1 → 1 - ε < ‖τ.toGNS b‖ → ‖τ b‖ < ε →
          ∃ x ∈ F, ε ≤ ‖τ.toGNS (b * x - x * b)‖ := by
  classical
  obtain ⟨τ, hτ_isTr, hτ_unit, hτ_uniq, hτ_inf⟩ :=
    existsUnique_tracialState_with_unit_eval ω hω hAB
  have hcof : {n : ℕ | 10648 ≤ n + 1}ᶜ.Finite := (Set.finite_lt_nat 10648).subset fun n hn ↦ by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hn; change n < 10648; omega
  have hgap : gapSentence.eval B₀ = 0 := by
    rw [← elementarilyEquivalent_iff.mp hAB gapSentence]
    exact cstarSentence_eval_zero_of_eventually
      (Filter.mem_of_superset (isNonprincipal_iff_le_cofinite.mp hω hcof)
        fun n hn ↦ gapSentence_eval_cstarMatrix n hn)
  rw [CStarSentence.eval_def, gapSentence] at hgap
  obtain ⟨u, hu_norm, hsup_lt⟩ :=
    CStarFormula.exists_lt_of_sInfMany_eval_lt _ (hgap.trans_lt (by norm_num : (0 : ℝ) < 1 / 43200))
  refine ⟨τ, hτ_isTr, hτ_uniq, hτ_inf, Finset.univ.image u, (1 / 1000 : ℝ), by norm_num, ?_⟩
  intro b hb hb_gns hb_tr; by_contra hnone; push Not at hnone
  have hsum_comm : ∑ r : Fin 17, ‖τ.toGNS (b * u r - u r * b)‖ ^ 2 ≤ 17 * (1 / 1000 : ℝ) ^ 2 :=
    (Finset.sum_le_sum fun r _ ↦ pow_le_pow_left₀ (norm_nonneg _)
      (hnone (u r) (Finset.mem_image_of_mem _ (Finset.mem_univ r))).le 2).trans_eq (by simp)
  have hb_eval : gapBodyFormula.eval B₀ (Fin.cons b (CStarFormula.prependFin u Fin.elim0)) <
      1 / 43200 := by
    rw [CStarFormula.eval_sSup] at hsup_lt
    exact (le_csSup (gapBodyFormula.bddAbove_image_unitBall B₀
      (fun j ↦ by rw [CStarFormula.prependFin_elim0_apply]; exact hu_norm _))
      (Set.mem_image_of_mem _ hb)).trans_lt hsup_lt
  rw [gapBodyFormula_eval_eq τ hτ_isTr.map_one hτ_unit hb hu_norm,
    norm_toGNS_sub_smul_one_sq τ hτ_isTr.map_one b] at hb_eval
  have h1 : (1 - 1 / 1000 : ℝ) ^ 2 < ‖τ.toGNS b‖ ^ 2 := by nlinarith
  have h2 : ‖τ b‖ ^ 2 < (1 / 1000 : ℝ) ^ 2 := by nlinarith [norm_nonneg (τ b)]
  linarith [(le_max_right 0 _).trans_lt hb_eval]

end ContinuousLogicTransfer

end CStarAlgebra
