module

public import PaperLib.Analysis.BanachLocalTheory.BlockConcentration
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.Projection

/-!
# Greedy Subspace Extraction and Equal-Norm Gaussian Cotype

Greedy subspace extraction and equal-norm Gaussian cotype `q` (`q > 2`).
-/

public section

noncomputable section

open scoped Real RealInnerProductSpace
open MeasureTheory ProbabilityTheory Real Finset

namespace TauCeti

theorem sqrt_pi_div_two_le_two : √(π / 2) ≤ 2 := by
  rw [Real.sqrt_le_iff]
  exact ⟨by norm_num, by linarith [Real.pi_lt_four]⟩

theorem coordLinOp_basisFun {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} (y : Fin n → X) (i : Fin n) :
    coordLinOp y (EuclideanSpace.basisFun (Fin n) ℝ i) = y i := by
  simp [coordLinOp_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.single]

theorem norm_le_opNorm_coordLinOp {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} (y : Fin n → X) (i : Fin n) : ‖y i‖ ≤ ‖coordLinOp y‖ := by
  simpa [coordLinOp_basisFun, (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 i] using
    (coordLinOp y).le_opNorm (EuclideanSpace.basisFun (Fin n) ℝ i)

private lemma opNorm_le_two_mul_mom {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} (u : EuclideanSpace ℝ (Fin m) →L[ℝ] X) {q : ℝ} (hq : 1 ≤ q) :
    ‖u‖ ≤ 2 * (∫ g, ‖u g‖ ^ q ∂stdGaussian (EuclideanSpace ℝ (Fin m))) ^ (1 / q) :=
  (opNorm_le_sqrt_pi_div_two_mul_gaussianMoment u hq).trans <|
    mul_le_mul_of_nonneg_right sqrt_pi_div_two_le_two
      (rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _)

private lemma equal_norm_block_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {q A : ℝ} (hq : 2 < q) (hA : 0 ≤ A)
    (hsum : ∀ (m : ℕ) (x : Fin m → X),
      (∑ i : Fin m, ‖x i‖ ^ q) ^ (1 / q) ≤
        A * Finset.univ.sup' Finset.univ_nonempty (fun ε : Fin m → ℤˣ ↦ ‖∑ i, ε i • x i‖))
    (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m : ℕ} (y : Fin m → X) {c : ℝ}, 0 ≤ c → (∀ j, c ≤ ‖y j‖) →
      c * (m : ℝ) ^ (1 / q) ≤ 2 * (C * ((∫ g : EuclideanSpace ℝ (Fin m), ‖coordLinOp y g‖ ^ q
        ∂stdGaussian (EuclideanSpace ℝ (Fin m))) ^ (1 / q) +
        (m : ℝ) ^ blockExp q k * ‖coordLinOp y‖)) := by
  obtain ⟨C, hC0, hC⟩ := block_concentration_gaussian_rpow hq hA hsum k
  refine ⟨C, hC0, fun {m} y {c} hc hy ↦ le_trans ?_
    (mul_le_mul_of_nonneg_left (hC m m (fun i ↦ i) y) (by norm_num))⟩
  have hq0 : 0 < q := by linarith
  let z (j i : Fin m) := if i = j then y i else 0
  have hnn (j) : 0 ≤ ∫ g : EuclideanSpace ℝ (Fin m), ‖coordLinOp (z j) g‖ ^ q
      ∂stdGaussian (EuclideanSpace ℝ (Fin m)) := integral_nonneg fun _ ↦ by positivity
  have hS := sum_nonneg (s := univ) fun j _ ↦ hnn j
  have hpq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (a * b ^ (1 / q)) ^ q = a ^ q * b := by
    rw [mul_rpow ha (by positivity), one_div, rpow_inv_rpow hb hq0.ne']
  rw [← rpow_le_rpow_iff (by positivity) (by positivity) hq0, hpq hc (Nat.cast_nonneg _),
    hpq (by norm_num) hS]
  calc c ^ q * (m : ℝ) = ∑ _ : Fin m, c ^ q := by simp [mul_comm]
    _ ≤ ∑ j, 2 ^ q * _ := sum_le_sum fun j _ ↦ (rpow_le_rpow hc ((hy j).trans <| le_trans
        (by simpa [z] using norm_le_opNorm_coordLinOp (z j) j)
        (opNorm_le_two_mul_mom (coordLinOp (z j)) (by linarith))) hq0.le).trans_eq
        (hpq (by norm_num) (hnn j))
    _ = _ := (mul_sum ..).symm

private def orthoEmbed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} {v : Fin k → E} (hv : Orthonormal ℝ v) : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] E where
  toLinearMap := (coordLinOp v).toLinearMap
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      EuclideanSpace.norm_sq_eq]
    change ⟪coordLinOp v z, coordLinOp v z⟫ = _
    rw [coordLinOp_apply, sum_inner]
    simp [inner_sum, real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.1 hv, sq]

private lemma integral_linearIsometry_eq_starProjection {E₁ E₂ X : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (L : E₁ →ₗᵢ[ℝ] E₂) (W : Submodule ℝ E₂) (hW : LinearMap.range L.toLinearMap = W)
    (u : E₂ →L[ℝ] X) {q : ℝ} (hq : 0 ≤ q) :
    ∫ g, ‖u (L g)‖ ^ q ∂stdGaussian E₁ =
      ∫ x, ‖u (W.starProjection x)‖ ^ q ∂stdGaussian E₂ := by
  let T := L.toContinuousLinearMap.adjoint
  rw [← map_coisometry_stdGaussian T (fun z ↦ by simp [T]),
    integral_map (by fun_prop) (by fun_prop)]
  congr 1 with x
  rw [show L (T x) = W.starProjection x from
    (W.eq_starProjection_of_mem_of_inner_eq_zero (hW ▸ ⟨T x, rfl⟩) fun w hw ↦ by
      obtain ⟨z, hz⟩ : w ∈ LinearMap.range L.toLinearMap := hW.symm ▸ hw
      rw [← hz, inner_sub_left]; simp only [LinearIsometry.coe_toLinearMap]
      rw [L.inner_map_map, ContinuousLinearMap.adjoint_inner_left]; exact sub_self _).symm]

theorem integral_coordLinOp_orthonormal_rpow_le {E X : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {k : ℕ} (u : E →L[ℝ] X) {v : Fin k → E} (hv : Orthonormal ℝ v) {q : ℝ} (hq : 1 ≤ q) :
    ∫ g : EuclideanSpace ℝ (Fin k), ‖coordLinOp (fun j ↦ u (v j)) g‖ ^ q
      ∂stdGaussian (EuclideanSpace ℝ (Fin k)) ≤
      ∫ x : E, ‖u x‖ ^ q ∂stdGaussian E := by
  calc _ = ∫ g, ‖u (orthoEmbed hv g)‖ ^ q ∂stdGaussian (EuclideanSpace ℝ (Fin k)) := by
        congr 1 with g; change ‖coordLinOp _ g‖ ^ q = ‖u (coordLinOp v g)‖ ^ q
        simp [coordLinOp_apply, map_sum, map_smul]
    _ = _ := integral_linearIsometry_eq_starProjection (orthoEmbed hv) _ rfl u (by linarith)
    _ ≤ _ := integral_norm_comp_starProjection_rpow_le u _ hq

/-- Coordinate isometric embedding of `EuclideanSpace ℝ (Fin I.card)` along `e : Fin I.card ≃ I`. -/
def subsetEmbed {n : ℕ} (I : Finset (Fin n)) (e : Fin I.card ≃ I) :
    EuclideanSpace ℝ (Fin I.card) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  orthoEmbed (v := fun j ↦ EuclideanSpace.basisFun (Fin n) ℝ (e j).1) <|
    (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.comp _
      (Subtype.val_injective.comp e.injective)

theorem coordLinOp_subsetEmbed {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} (y : Fin n → X) (I : Finset (Fin n)) (e : Fin I.card ≃ I)
    (z : EuclideanSpace ℝ (Fin I.card)) :
    coordLinOp y (subsetEmbed I e z) = coordLinOp (fun j ↦ y (e j).1) z := by
  change coordLinOp y (coordLinOp _ z) = _
  simp [coordLinOp_apply, map_sum, map_smul]

theorem subsetEmbed_inner_eq_zero_of_disjoint {n : ℕ} {I₁ I₂ : Finset (Fin n)}
    (hdisj : Disjoint I₁ I₂) (e₁ : Fin I₁.card ≃ I₁) (e₂ : Fin I₂.card ≃ I₂)
    (z₁ : EuclideanSpace ℝ (Fin I₁.card)) (z₂ : EuclideanSpace ℝ (Fin I₂.card)) :
    ⟪subsetEmbed I₁ e₁ z₁, subsetEmbed I₂ e₂ z₂⟫ = 0 := by
  change ⟪coordLinOp _ z₁, coordLinOp _ z₂⟫ = 0
  simp only [coordLinOp_apply, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  refine sum_eq_zero fun j _ ↦ sum_eq_zero fun l _ ↦ ?_
  rw [(EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.2
    (ne_of_mem_of_not_mem (e₁ l).2 (disjoint_right.1 hdisj (e₂ j).2)), mul_zero, mul_zero]

theorem opNorm_map_linearIsometry_eq {E₁ E₂ X : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (ι : E₁ →ₗᵢ[ℝ] E₂) (u : E₂ →L[ℝ] X) (S : Submodule ℝ E₁) :
    ‖u.comp (S.map ι.toLinearMap).subtypeL‖ =
      ‖(u.comp ι.toContinuousLinearMap).comp S.subtypeL‖ := by
  refine le_antisymm ?_ ?_ <;>
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
  · obtain ⟨s, hs, hsw⟩ := w.2
    simpa [← hsw, ι.norm_map] using
      ((u.comp ι.toContinuousLinearMap).comp S.subtypeL).le_opNorm ⟨s, hs⟩
  · simpa [ι.norm_map] using
      (u.comp (S.map ι.toLinearMap).subtypeL).le_opNorm ⟨ι w.1, Submodule.mem_map_of_mem w.2⟩

theorem integral_starProjection_map_linearIsometry_eq {E₁ E₂ X : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (ι : E₁ →ₗᵢ[ℝ] E₂) (u : E₂ →L[ℝ] X) (S : Submodule ℝ E₁) {q : ℝ} (hq : 0 ≤ q) :
    ∫ x, ‖u ((S.map ι.toLinearMap).starProjection x)‖ ^ q ∂stdGaussian E₂ =
      ∫ y, ‖u (ι (S.starProjection y))‖ ^ q ∂stdGaussian E₁ := by
  rw [← integral_linearIsometry_eq_starProjection (ι.comp S.subtypeₗᵢ) _ (by ext; simp) u hq,
    ← S.map_orthogonalProjectionOnto_stdGaussian, integral_map (by fun_prop) (by fun_prop)]
  rfl

theorem sum_norm_starProjection_basis_sq {m : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin m))) :
    ∑ i : Fin m, ‖W.starProjection (EuclideanSpace.basisFun (Fin m) ℝ i)‖ ^ 2 =
      (Module.finrank ℝ W : ℝ) := by
  let b := stdOrthonormalBasis ℝ W
  let e := EuclideanSpace.basisFun (Fin m) ℝ
  calc _ = ∑ i, ∑ a, ⟪e i, (b a : _)⟫ ^ 2 :=
        sum_congr rfl fun i _ ↦ (b.sum_sq_inner_right (W.orthogonalProjectionOnto _)).symm.trans <|
          sum_congr rfl fun a _ ↦ congrArg (· ^ 2) <| by
            change ⟪(b a : EuclideanSpace ℝ (Fin m)), W.starProjection _⟫ = _
            rw [← Submodule.inner_starProjection_left_eq_right,
              W.starProjection_eq_self_iff.2 (b a).2, real_inner_comm]
    _ = ∑ a, ∑ i, ⟪e i, (b a : _)⟫ ^ 2 := sum_comm
    _ = _ := by
        simp_rw [e.sum_sq_inner_right]
        exact (sum_congr rfl fun a _ ↦ congrArg (· ^ 2) (b.orthonormal.1 a)).trans (by simp)

/-- Greedy orthogonal subspace extraction with operator-norm decay `k ^ (-(1 / (2 * q)))`. -/
theorem exists_greedy_subspace_opNorm_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {q A : ℝ} (hq : 2 < q) (hA : 0 ≤ A)
    (hsum : ∀ (m : ℕ) (x : Fin m → X),
      (∑ i : Fin m, ‖x i‖ ^ q) ^ (1 / q) ≤
        A * Finset.univ.sup' Finset.univ_nonempty (fun ε : Fin m → ℤˣ ↦ ‖∑ i, ε i • x i‖)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m k : ℕ), 1 ≤ k → k ≤ m →
      ∀ (u : EuclideanSpace ℝ (Fin m) →L[ℝ] X),
      ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin m)),
        Module.finrank ℝ W = k ∧
        ‖u.comp Wᗮ.subtypeL‖ ≤
          C * (k : ℝ) ^ (-(1 / (2 * q))) *
            (∫ x : EuclideanSpace ℝ (Fin m), ‖u x‖ ^ q
              ∂stdGaussian (EuclideanSpace ℝ (Fin m))) ^ (1 / q) := by
  obtain ⟨k₀, hk₀⟩ := exists_blockExp_le hq (η := 1 / (2 * q)) (by positivity)
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := equal_norm_block_bound hq hA hsum k₀
  refine ⟨6 * C₀ + 1, by positivity, fun m k hk1 hkm u ↦ ?_⟩
  have hgr : ∀ r ≤ m, ∃ v : Fin r → EuclideanSpace ℝ (Fin m), Orthonormal ℝ v ∧
      ∀ j, ∀ w ∈ (Submodule.span ℝ (Set.range v))ᗮ, ‖u w‖ ≤ ‖u (v j)‖ * ‖w‖ := by
    intro r
    induction r with
    | zero => exact fun _ ↦ ⟨Fin.elim0, by simp, fun j ↦ j.elim0⟩
    | succ r ih =>
      intro hr
      obtain ⟨v, hv, hmax⟩ := ih (Nat.le_of_succ_le hr)
      let W := Submodule.span ℝ (Set.range v)
      have : Nontrivial Wᗮ := (Module.finrank_pos_iff (R := ℝ)).1 <| by
        have := W.finrank_add_finrank_orthogonal
        rw [finrank_span_eq_card hv.linearIndependent] at this
        simp [finrank_euclideanSpace] at this; omega
      obtain ⟨z₀, hz₀, hz₀m⟩ := (isCompact_sphere (0 : Wᗮ) 1).exists_isMaxOn
        (NormedSpace.sphere_nonempty.2 zero_le_one)
        (u.comp Wᗮ.subtypeL).continuous.norm.continuousOn
      have hz₀o (i) : ⟪(z₀ : EuclideanSpace ℝ (Fin m)), v i⟫ = 0 := (real_inner_comm _ _).trans <|
        (Submodule.mem_orthogonal _ _).1 z₀.2 _ (Submodule.subset_span ⟨i, rfl⟩)
      refine ⟨Fin.cons (z₀ : _) v, by
          simp [orthonormal_iff_ite, Fin.forall_fin_succ,
            show ‖(z₀ : EuclideanSpace ℝ (Fin m))‖ = 1 from mem_sphere_zero_iff_norm.1 hz₀,
            hz₀o, fun i ↦ (real_inner_comm _ _).trans (hz₀o i), orthonormal_iff_ite.1 hv,
            fun i ↦ (Fin.succ_ne_zero i).symm],
        fun j w hw ↦ ?_⟩
      have hwW : w ∈ Wᗮ := Submodule.orthogonal_le (Submodule.span_le.2 <| by
        rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨i.succ, rfl⟩) hw
      refine Fin.cases ?_ (fun j₀ ↦ hmax j₀ w hwW) j
      rcases eq_or_ne w 0 with rfl | hw0
      · simp
      · have h1 : ‖u (‖w‖⁻¹ • w)‖ ≤ ‖u z₀‖ :=
          hz₀m (a := ‖w‖⁻¹ • (⟨w, hwW⟩ : Wᗮ)) (by simp [norm_smul, hw0])
        rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity)] at h1
        exact ((inv_mul_le_iff₀ (norm_pos_iff.2 hw0)).1 h1).trans_eq (mul_comm _ _)
  obtain ⟨v, hv, hmax⟩ := hgr k hkm
  let W := Submodule.span ℝ (Set.range v)
  refine ⟨W, by simpa [W] using finrank_span_eq_card hv.linearIndependent, ?_⟩
  let y (j) := u (v j)
  set R := (∫ g : EuclideanSpace ℝ (Fin k), ‖coordLinOp y g‖ ^ q
    ∂stdGaussian (EuclideanSpace ℝ (Fin k))) ^ (1 / q)
  have hR : 0 ≤ R := rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _
  have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  set p := (k : ℝ) ^ (1 / (2 * q))
  have h1 := hC₀ y (norm_nonneg _) fun j ↦
    ContinuousLinearMap.opNorm_le_bound (u.comp Wᗮ.subtypeL) (norm_nonneg _) fun z ↦ hmax j z z.2
  rw [show (k : ℝ) ^ (1 / q) = p * p by rw [← rpow_add (by positivity)]; congr 1; ring] at h1
  change _ ≤ 2 * (C₀ * (R + _)) at h1
  have h3 : (k : ℝ) ^ blockExp q k₀ * ‖coordLinOp y‖ ≤ p * (2 * R) :=
    mul_le_mul (rpow_le_rpow_of_exponent_le hk1R hk₀)
      (opNorm_le_two_mul_mom _ (by linarith)) (norm_nonneg _) (by positivity)
  have h4 : 1 * R ≤ p * R := mul_le_mul_of_nonneg_right (one_le_rpow hk1R (by positivity)) hR
  have h2 : ‖u.comp Wᗮ.subtypeL‖ * p ≤ (6 * C₀ + 1) * R :=
    le_of_mul_le_mul_right (by nlinarith) (by positivity : 0 < p)
  rw [rpow_neg (by positivity), mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact h2.trans <| mul_le_mul_of_nonneg_left (rpow_le_rpow (integral_nonneg fun _ ↦ by positivity)
    (integral_coordLinOp_orthonormal_rpow_le u hv (by linarith)) (by positivity)) (by positivity)

/-- Sharp equal-norm Gaussian cotype `q` (`q > 2`). -/
theorem equal_norm_gaussian_cotype {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {q A : ℝ} (hq : 2 < q) (hA : 0 ≤ A)
    (hsum : ∀ (m : ℕ) (x : Fin m → X),
      (∑ i : Fin m, ‖x i‖ ^ q) ^ (1 / q) ≤
        A * Finset.univ.sup' Finset.univ_nonempty (fun ε : Fin m → ℤˣ ↦ ‖∑ i, ε i • x i‖)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (x : Fin m → X) (c : ℝ), 0 ≤ c →
      (∀ i : Fin m, c ≤ ‖x i‖) →
      c * (m : ℝ) ^ (1 / q) ≤
        C * (∫ g : EuclideanSpace ℝ (Fin m), ‖coordLinOp x g‖ ^ q
          ∂stdGaussian (EuclideanSpace ℝ (Fin m))) ^ (1 / q) := by
  have hq1 : 1 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  obtain ⟨Cg, hCg, hgr⟩ := exists_greedy_subspace_opNorm_le hq hA hsum
  set η := (1 - 2 / q) / (2 * q)
  obtain ⟨k₀, hk₀⟩ := exists_blockExp_le hq
    (div_pos (sub_pos.2 ((div_lt_one hq0).2 hq)) (by positivity) : 0 < η)
  obtain ⟨Cb, hCb, hbc⟩ := equal_norm_block_bound hq hA hsum k₀
  set C := max 8 (8 * Cb * (1 + 64 * Cg))
  have hC : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hpow {a b : ℝ} (ha : 1 ≤ a) (hb : b ≤ 1) : a ^ b ≤ a :=
    (rpow_le_rpow_of_exponent_le ha hb).trans_eq (rpow_one a)
  refine ⟨C, hC, fun m x c hc hx ↦ ?_⟩
  set u := coordLinOp x
  set R := (∫ g : EuclideanSpace ℝ (Fin m), ‖u g‖ ^ q
    ∂stdGaussian (EuclideanSpace ℝ (Fin m))) ^ (1 / q)
  have hR : 0 ≤ R := rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _
  rcases eq_or_lt_of_le hc with rfl | hcp
  · rw [zero_mul]; exact mul_nonneg hC.le hR
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.cast_zero, zero_rpow (one_div_ne_zero hq0.ne'), mul_zero]; exact mul_nonneg hC.le hR
  rw [← le_div_iff₀' hcp, mul_div_assoc]
  set s := R / c
  have hcs : c * s = R := mul_div_cancel₀ R hcp.ne'
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmp : (0 : ℝ) < m := by positivity
  have hop : ‖u‖ ≤ 2 * (c * s) := hcs.symm ▸ opNorm_le_two_mul_mom u hq1
  have h1s : 1 ≤ 2 * s := by
    have := (hx ⟨0, hm⟩).trans ((norm_le_opNorm_coordLinOp x ⟨0, hm⟩).trans hop); nlinarith
  have hsp : 0 < s := by linarith
  rcases lt_or_ge (m : ℝ) (32 * s ^ 2) with h1 | h1
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hsp.le)
    calc (m : ℝ) ^ (1 / q) ≤ ((8 * s) ^ 2) ^ (1 / q) :=
          rpow_le_rpow hmp.le (by nlinarith) (by positivity)
      _ = (8 * s) ^ (2 / q) := by rw [← rpow_two, ← rpow_mul (by positivity)]; ring_nf
      _ ≤ 8 * s := hpow (by linarith) (by rw [div_le_one hq0]; linarith)
  rcases le_or_gt ((m : ℝ) ^ (1 / q)) s with h2 | h2
  · exact h2.trans (by nlinarith [show (8 : ℝ) ≤ C from le_max_left _ _])
  set t := (m : ℝ) / (32 * s ^ 2)
  set k := ⌊t⌋₊
  have hk1 : 1 ≤ k := Nat.le_floor <| by simpa using (one_le_div (by positivity)).2 h1
  have hkt : (k : ℝ) ≤ t := Nat.floor_le (by positivity)
  have ht2 : t / 2 ≤ k := by
    linarith [show t < k + 1 from Nat.lt_floor_add_one t, show (1 : ℝ) ≤ k by exact_mod_cast hk1]
  have hkm : k ≤ m := by
    exact_mod_cast hkt.trans (div_le_self hmp.le (by nlinarith : (1 : ℝ) ≤ 32 * s ^ 2))
  obtain ⟨W, hdimW, hW⟩ := hgr m k hk1 hkm u
  change ‖u.comp Wᗮ.subtypeL‖ ≤ Cg * (k : ℝ) ^ (-(1 / (2 * q))) * R at hW
  let e := EuclideanSpace.basisFun (Fin m) ℝ
  let E := univ.filter fun i : Fin m ↦ c / 2 < ‖u (W.starProjection (e i))‖
  have hE : (E.card : ℝ) ≤ (m : ℝ) / 2 := calc
    (E.card : ℝ) = ∑ _ ∈ E, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ E, 16 * s ^ 2 * ‖W.starProjection (e i)‖ ^ 2 := sum_le_sum fun i hi ↦ by
        have := (mem_filter.1 hi).2.le.trans ((u.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hop (norm_nonneg _)))
        nlinarith [show 1 ≤ 4 * s * ‖W.starProjection (e i)‖ by nlinarith]
    _ = 16 * s ^ 2 * ∑ i ∈ E, ‖W.starProjection (e i)‖ ^ 2 := (mul_sum ..).symm
    _ ≤ 16 * s ^ 2 * t := mul_le_mul_of_nonneg_left
        (((sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans_eq
          (by rw [sum_norm_starProjection_basis_sq, hdimW])).trans hkt) (by positivity)
    _ = (m : ℝ) / 2 := by dsimp only [t]; field_simp; ring
  let G := Eᶜ
  have hGl : (m : ℝ) / 2 ≤ G.card := by
    linarith [show (E.card : ℝ) + G.card = m by exact_mod_cast (by simp [G] : E.card + G.card = m)]
  let eG := G.equivFin.symm
  let vG (j : Fin G.card) := u (Wᗮ.starProjection (e (eG j).1))
  have hvGl (j) : c / 2 ≤ ‖vG j‖ := by
    have hle : ‖u (W.starProjection (e (eG j).1))‖ ≤ c / 2 := by simpa [E, G] using (eG j).2
    have htri := norm_add_le (u (W.starProjection (e (eG j).1))) (vG j)
    rw [← map_add, Submodule.starProjection_add_starProjection_orthogonal, coordLinOp_basisFun]
      at htri
    linarith [hx (eG j).1]
  have hvGo : ‖coordLinOp vG‖ ≤ ‖u.comp Wᗮ.subtypeL‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ by
      rw [show coordLinOp vG z =
          (u.comp Wᗮ.subtypeL) (Wᗮ.orthogonalProjectionOnto (subsetEmbed G eG z)) by
        change coordLinOp vG z = u (Wᗮ.starProjection (coordLinOp _ z))
        simp only [vG, e, coordLinOp_apply, map_sum, map_smul]]
      refine ((u.comp Wᗮ.subtypeL).le_opNorm _).trans ?_
      gcongr; exact (Wᗮ.norm_orthogonalProjectionOnto_apply_le _).trans_eq
        ((subsetEmbed G eG).norm_map z)
  have hGk : (G.card : ℝ) ^ blockExp q k₀ * (k : ℝ) ^ (-(1 / (2 * q))) ≤ 64 := by
    have hs2 : s ^ 2 ≤ (m : ℝ) ^ (2 / q) := by
      rw [show (2 / q : ℝ) = 1 / q * 2 by ring, rpow_mul hmp.le, rpow_two]; nlinarith
    have hmk : (m : ℝ) ^ (1 - 2 / q) ≤ 64 * k := by
      rw [rpow_sub hmp, rpow_one]
      exact (div_le_div_of_nonneg_left hmp.le (by positivity) hs2).trans <| by
        rw [show (m : ℝ) / s ^ 2 = 32 * t by dsimp only [t]; field_simp]; linarith
    rw [rpow_neg (Nat.cast_nonneg _), ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    calc (G.card : ℝ) ^ blockExp q k₀
        ≤ (m : ℝ) ^ blockExp q k₀ := rpow_le_rpow (Nat.cast_nonneg _)
          (Nat.cast_le.2 (by simpa using card_le_univ G)) (blockExp_pos hq k₀).le
      _ ≤ (m : ℝ) ^ η := rpow_le_rpow_of_exponent_le hm1 hk₀
      _ ≤ (64 * k) ^ (1 / (2 * q)) := by
          rw [show η = (1 - 2 / q) * (1 / (2 * q)) by dsimp only [η]; ring, rpow_mul hmp.le]
          exact rpow_le_rpow (by positivity) hmk (by positivity)
      _ ≤ 64 * (k : ℝ) ^ (1 / (2 * q)) := by
          rw [mul_rpow (by norm_num) (Nat.cast_nonneg _)]
          gcongr; exact hpow (by norm_num) (by rw [div_le_one (by positivity)]; linarith)
  have hGb : c / 2 * (G.card : ℝ) ^ (1 / q) ≤ 2 * (Cb * (R + 64 * Cg * R)) :=
    (hbc vG (by positivity) hvGl).trans <|
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add
        (rpow_le_rpow (integral_nonneg fun _ ↦ by positivity)
          ((integral_coordLinOp_orthonormal_rpow_le (u.comp Wᗮ.starProjection)
            (e.orthonormal.comp _ (Subtype.val_injective.comp eG.injective)) hq1).trans
            (integral_norm_comp_starProjection_rpow_le u Wᗮ hq1)) (by positivity))
        ((mul_le_mul_of_nonneg_left (hvGo.trans hW) (by positivity)).trans <| by
          linarith [mul_le_mul_of_nonneg_right hGk (mul_nonneg hCg.le hR)]))
        hCb) (by norm_num)
  rw [← hcs] at hGb
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hsp.le)
  calc (m : ℝ) ^ (1 / q) = (2 : ℝ) ^ (1 / q) * ((m : ℝ) / 2) ^ (1 / q) := by
        rw [← mul_rpow (by norm_num) (by positivity)]; ring_nf
    _ ≤ 2 * (G.card : ℝ) ^ (1 / q) := by
        gcongr; exact hpow (by norm_num) (by rw [div_le_one hq0]; linarith)
    _ ≤ 8 * Cb * (1 + 64 * Cg) * s := le_of_mul_le_mul_left (by linarith) hcp

end TauCeti

end
