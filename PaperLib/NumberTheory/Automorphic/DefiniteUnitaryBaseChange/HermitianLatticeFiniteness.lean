/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.Defs
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.LocalHermitianDiscriminant
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.ArthurParameterWeights
public import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Hermite–Minkowski Finiteness of Hermitian Lattice Classes and Polynomial Weyl Dimension Bounds

Unconditional finiteness and polynomial growth results for definite unitary groups under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. Euclidean Hermite–Minkowski reduction (`exists_bounded_zbasis_euclidean`).
2. Hermitian lattice-class finiteness (`finite_hermitianLatticeIsometryClass`) and witnesses
   (`exists_standardHermitianLattice_mem_bounded`, `isPrincipalIdealRing_cyclotomicField_four`,
   `gaussianRat_unimodular_rankOne_classNumber_eq_one`).
3. Polynomial $\mathrm{U}(n)$ Weyl dimension bounds and sharpness (`weightSpread`,
   `weylDimension_le_spread_add_one_pow`, `weylDimRat_le_spread_div_barnes`,
   `weylDimension_staircaseWeight`).
-/
public noncomputable section
open Complex MeasureTheory Matrix Module NumberField Submodule
open scoped BigOperators ComplexConjugate ComplexOrder MatrixGroups NumberField Real
namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

/-! ### 1. Euclidean Hermite–Minkowski Reduced Basis Theorem -/
section EuclideanReduction

/-- Every real number lies within distance $\frac{1}{2}$ of an integer. -/
lemma exists_int_abs_sub_le_half (r : ℝ) : ∃ k : ℤ, |r - (k : ℝ)| ≤ 1 / 2 := by
  by_cases h : r - (⌊r⌋ : ℝ) ≤ 1 / 2
  · exact ⟨⌊r⌋, by rwa [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le r))]⟩
  · push Not at h; have := Int.lt_floor_add_one r
    exact ⟨⌊r⌋ + 1, by rw [Int.cast_add, Int.cast_one, abs_of_neg (by linarith)]; linarith⟩
private lemma sq_le_dotProduct_self {d : ℕ} (v : Fin d → ℝ) (i : Fin d) : (v i) ^ 2 ≤ v ⬝ᵥ v :=
  sq (v i) ▸ Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i)
private lemma dotProduct_self_pos_of_ne_zero {d : ℕ} {v : Fin d → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v := by
  have ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hi) (sq_le_dotProduct_self v i)
private lemma dotProduct_self_le_card_mul_sq {d : ℕ} (v : Fin d → ℝ) {R : ℝ} (hR : ‖v‖ ≤ R) :
    v ⬝ᵥ v ≤ (d : ℝ) * R ^ 2 := by
  have h1 : ∑ i : Fin d, v i * v i ≤ ∑ _i : Fin d, R ^ 2 := Finset.sum_le_sum fun i _ ↦ by
    rw [show v i * v i = |v i| ^ 2 by rw [sq_abs, sq]]
    exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm v i).trans hR) 2
  simpa [dotProduct, nsmul_eq_mul] using h1
private lemma det_of_basis_ne_zero {d : ℕ} (b : Basis (Fin d) ℝ (Fin d → ℝ)) :
    (Matrix.of b).det ≠ 0 := by
  have h := ((Pi.basisFun ℝ (Fin d)).is_basis_iff_det.mp ⟨b.linearIndependent, b.span_eq⟩).ne_zero
  rwa [Basis.det_apply, ← Matrix.det_transpose] at h
private lemma abs_det_of_basis_eq_of_span_eq {d : ℕ} (b₁ b₂ : Basis (Fin d) ℝ (Fin d → ℝ))
    (hspan : Submodule.span ℤ (Set.range b₁) = Submodule.span ℤ (Set.range b₂)) :
    |(Matrix.of b₁).det| = |(Matrix.of b₂).det| := by
  have _ : Countable (Submodule.span ℤ (Set.range b₁)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range b₁)))
  have hvol := ((ZSpan.isAddFundamentalDomain' b₁ volume).covolume_eq_volume volume).symm.trans
    ((hspan ▸ ZSpan.isAddFundamentalDomain' b₂ volume).covolume_eq_volume volume)
  rw [ZSpan.volume_fundamentalDomain, ZSpan.volume_fundamentalDomain] at hvol
  exact (ENNReal.ofReal_eq_ofReal_iff (abs_nonneg _) (abs_nonneg _)).mp hvol
/-- **Minkowski Short-Vector Bound in $\mathbb{R}^d$**: every full $\mathbb{Z}$-lattice ($d \ge 1$)
contains $w \ne 0$ with $w \cdot w \le d \cdot |\det b_0|^{2 / d}$. -/
theorem exists_ne_zero_mem_zspan_dotProduct_le {d : ℕ} (hd : 0 < d)
    (b₀ : Basis (Fin d) ℝ (Fin d → ℝ)) :
    ∃ w ∈ Submodule.span ℤ (Set.range b₀),
      w ≠ 0 ∧ w ⬝ᵥ w ≤ (d : ℝ) * |(Matrix.of b₀).det| ^ ((2 : ℝ) / (d : ℝ)) := by
  have hdet_pos : 0 < |(Matrix.of b₀).det| := abs_pos.mpr (det_of_basis_ne_zero b₀)
  let R : ℝ := |(Matrix.of b₀).det| ^ ((1 : ℝ) / (d : ℝ))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hdet_pos _
  have hR_pow : R ^ d = |(Matrix.of b₀).det| := by
    dsimp only [R]; rw [← Real.rpow_natCast, ← Real.rpow_mul hdet_pos.le,
      one_div_mul_cancel (Nat.cast_pos.mpr hd).ne', Real.rpow_one]
  have _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have _ : Countable (Submodule.span ℤ (Set.range b₀)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range b₀)))
  have hvol_le : volume (ZSpan.fundamentalDomain b₀) * 2 ^ Module.finrank ℝ (Fin d → ℝ) ≤
      volume (Metric.closedBall (0 : Fin d → ℝ) R) := by
    rw [ZSpan.volume_fundamentalDomain, Module.finrank_fin_fun,
      Real.volume_pi_closedBall 0 hR_pos.le, Fintype.card_fin, mul_pow, hR_pow,
      ENNReal.ofReal_mul (by positivity), mul_comm,
      show ENNReal.ofReal ((2 : ℝ) ^ d) = (2 : ENNReal) ^ d by
        rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]]
  obtain ⟨⟨w, hw⟩, hw_ne, hw_ball⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
      (ZSpan.isAddFundamentalDomain' b₀ volume) (fun x hx ↦ by simpa using hx)
      (convex_closedBall 0 R) (isCompact_closedBall 0 R) hvol_le
  refine ⟨w, hw, fun h ↦ hw_ne (Subtype.ext h), (dotProduct_self_le_card_mul_sq w
    (by simpa using hw_ball)).trans_eq ?_⟩
  congr 1; dsimp only [R]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hdet_pos.le]; congr 1; push_cast; ring
/-- **Shortest Primitive Lattice Vector**: every full $\mathbb{Z}$-lattice in $\mathbb{R}^d$
($d \ge 1$) has a shortest nonzero vector achieving the Minkowski bound and primitivity. -/
theorem exists_shortest_primitive_mem_zspan {d : ℕ} (hd : 0 < d)
    (b₀ : Basis (Fin d) ℝ (Fin d → ℝ)) :
    ∃ v₁ ∈ Submodule.span ℤ (Set.range b₀),
      v₁ ≠ 0 ∧ v₁ ⬝ᵥ v₁ ≤ (d : ℝ) * |(Matrix.of b₀).det| ^ ((2 : ℝ) / (d : ℝ)) ∧
      (∀ w ∈ Submodule.span ℤ (Set.range b₀), w ≠ 0 → v₁ ⬝ᵥ v₁ ≤ w ⬝ᵥ w) ∧
      (∀ r : ℝ, r • v₁ ∈ Submodule.span ℤ (Set.range b₀) → ∃ k : ℤ, r = (k : ℝ)) := by
  obtain ⟨w₀, hw₀_mem, hw₀_ne, hw₀_le⟩ := exists_ne_zero_mem_zspan_dotProduct_le hd b₀
  let S : Set (Fin d → ℝ) := {w | w ∈ Submodule.span ℤ (Set.range b₀) ∧ w ≠ 0 ∧ w ⬝ᵥ w ≤ w₀ ⬝ᵥ w₀}
  have hS_fin : S.Finite := (ZSpan.setFinite_inter b₀
    (Metric.isBounded_closedBall (x := 0) (r := √(w₀ ⬝ᵥ w₀)))).subset fun w hw ↦ ⟨by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro i; rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt ((sq_le_dotProduct_self w i).trans hw.2.2), hw.1⟩
  obtain ⟨v₁, hv₁_fin, hv₁_min⟩ := Finset.exists_min_image hS_fin.toFinset (fun w ↦ w ⬝ᵥ w)
    ⟨w₀, hS_fin.mem_toFinset.mpr ⟨hw₀_mem, hw₀_ne, le_rfl⟩⟩
  obtain ⟨hv₁_lat, hv₁_ne, hv₁_le⟩ := hS_fin.mem_toFinset.mp hv₁_fin
  have hmin : ∀ w ∈ Submodule.span ℤ (Set.range b₀), w ≠ 0 → v₁ ⬝ᵥ v₁ ≤ w ⬝ᵥ w := fun w hw hne ↦ by
    by_cases hle : w ⬝ᵥ w ≤ w₀ ⬝ᵥ w₀
    · exact hv₁_min w (hS_fin.mem_toFinset.mpr ⟨hw, hne, hle⟩)
    · push Not at hle; exact hv₁_le.trans hle.le
  refine ⟨v₁, hv₁_lat, hv₁_ne, hv₁_le.trans hw₀_le, hmin, fun r hr ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_int_abs_sub_le_half r; refine ⟨k, ?_⟩; by_contra hne
  have hge := hmin ((r - (k : ℝ)) • v₁) (by
      rw [sub_smul, Int.cast_smul_eq_zsmul]
      exact Submodule.sub_mem _ hr (Submodule.smul_mem _ k hv₁_lat))
    (smul_ne_zero (sub_ne_zero.mpr hne) hv₁_ne)
  have hdot : ((r - (k : ℝ)) • v₁) ⬝ᵥ ((r - (k : ℝ)) • v₁) = (r - (k : ℝ)) ^ 2 * (v₁ ⬝ᵥ v₁) := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  have hsq : (r - (k : ℝ)) ^ 2 ≤ (1 : ℝ) / 4 :=
    sq_abs (r - k) ▸ (pow_le_pow_left₀ (abs_nonneg _) hk 2).trans_eq (by norm_num)
  nlinarith [dotProduct_self_pos_of_ne_zero hv₁_ne, hdot, hge, hsq]

private def orthoProj {d : ℕ} (Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun x k := (Q *ᵥ x) k.succ
  map_add' x y := by ext k; simp [Matrix.mulVec_add]
  map_smul' r x := by ext k; simp [Matrix.mulVec_smul]

private lemma exists_ortho_matrix_row_zero {d : ℕ} {v₁ : Fin (d + 1) → ℝ} (hv₁ : v₁ ≠ 0) :
    ∃ Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ,
      Q * Qᵀ = 1 ∧ Qᵀ * Q = 1 ∧ Q 0 = ((√(v₁ ⬝ᵥ v₁))⁻¹) • v₁ ∧
      Q *ᵥ v₁ = Pi.single 0 (√(v₁ ⬝ᵥ v₁)) := by
  have hv_pos : 0 < v₁ ⬝ᵥ v₁ := dotProduct_self_pos_of_ne_zero hv₁
  let e₀ : EuclideanSpace ℝ (Fin (d + 1)) := (√(v₁ ⬝ᵥ v₁))⁻¹ • WithLp.toLp 2 v₁
  have he₀_dot : (WithLp.ofLp e₀) ⬝ᵥ (WithLp.ofLp e₀) = 1 := by
    change ((√(v₁ ⬝ᵥ v₁))⁻¹ • v₁) ⬝ᵥ ((√(v₁ ⬝ᵥ v₁))⁻¹ • v₁) = 1
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hv_pos.le, inv_mul_cancel₀ hv_pos.ne']
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
    have : (WithLp.ofLp e₀) ⬝ᵥ (WithLp.ofLp e₀) = 0 := by rw [h0]; simp
    linarith
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))) := (Submodule.span ℝ {e₀})ᗮ
  have hfinW : Module.finrank ℝ W = d := by
    have hadd := (Submodule.span ℝ {e₀}).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton he₀_ne, finrank_euclideanSpace_fin] at hadd
    change Module.finrank ℝ (Submodule.span ℝ {e₀})ᗮ = d; omega
  let u : OrthonormalBasis (Fin d) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr hfinW)
  let Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.of (Fin.cases (WithLp.ofLp e₀) fun j ↦
    WithLp.ofLp (u j : EuclideanSpace ℝ (Fin (d + 1))))
  have hQ0 : Q 0 = WithLp.ofLp e₀ := rfl
  have hQs : ∀ j : Fin d, Q j.succ = (u j : EuclideanSpace ℝ (Fin (d + 1))).ofLp := fun _ ↦ rfl
  have horth : ∀ j : Fin d, Q j.succ ⬝ᵥ Q 0 = 0 := fun j ↦ by
    have h := (Submodule.mem_orthogonal _ _).mp (u j).2 e₀ (Submodule.subset_span rfl)
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h; simpa [hQ0, hQs] using h
  have hQ_mul : Q * Qᵀ = 1 := Matrix.ext fun i j ↦ by
    change Q i ⬝ᵥ Q j = (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · exact he₀_dot.trans (Matrix.one_apply_eq 0).symm
    · rw [Matrix.one_apply_ne (Fin.succ_ne_zero j').symm, dotProduct_comm]; exact horth j'
    · rw [Matrix.one_apply_ne (Fin.succ_ne_zero i')]; exact horth i'
    · rw [hQs, hQs]; by_cases hij : i' = j'
      · subst hij; rw [Matrix.one_apply_eq]
        have h1 : @inner ℝ _ _ (u i' : EuclideanSpace ℝ (Fin (d + 1))) (u i') = 1 := by
          rw [real_inner_self_eq_norm_sq, show ‖(u i' : EuclideanSpace ℝ (Fin (d + 1)))‖ = ‖u i'‖
            from rfl, u.orthonormal.1 i', one_pow]
        rwa [EuclideanSpace.inner_eq_star_dotProduct] at h1
      · rw [Matrix.one_apply_ne (fun h ↦ hij (Fin.succ_inj.mp h))]
        have h0 : @inner ℝ _ _ (u i' : EuclideanSpace ℝ (Fin (d + 1))) (u j') = 0 :=
          u.orthonormal.2 hij
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h0; simpa using h0
  have hU : IsUnit Q.det := isUnit_iff_ne_zero.mpr fun h0 ↦ by
    have h1 := congrArg Matrix.det hQ_mul; rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  refine ⟨Q, hQ_mul, ?_, rfl, funext fun i ↦ ?_⟩
  · rw [← show Q⁻¹ = Qᵀ by
      rw [← Matrix.mul_one Q⁻¹, ← hQ_mul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul Q hU,
        Matrix.one_mul], Matrix.nonsing_inv_mul Q hU]
  · conv_lhs => rw [show v₁ = √(v₁ ⬝ᵥ v₁) • Q 0 by
      change v₁ = √(v₁ ⬝ᵥ v₁) • ((√(v₁ ⬝ᵥ v₁))⁻¹ • v₁)
      rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hv_pos).ne', one_smul]]
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]; change √(v₁ ⬝ᵥ v₁) * (Q * Qᵀ) i 0 = _
    rw [hQ_mul]; refine Fin.cases (by simp) (fun j ↦ by simp [Fin.succ_ne_zero]) i

private lemma lifted_basis_from_proj {d : ℕ}
    {Λ : Submodule ℤ (Fin (d + 1) → ℝ)} {v₁ : Fin (d + 1) → ℝ}
    (hv₁ : v₁ ∈ Λ) (hv₁_ne : v₁ ≠ 0) (hprim : ∀ r : ℝ, r • v₁ ∈ Λ → ∃ k : ℤ, r = (k : ℝ))
    {Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hQv₁ : Q *ᵥ v₁ = Pi.single 0 (√(v₁ ⬝ᵥ v₁)))
    (c : Basis (Fin d) ℝ (Fin d → ℝ)) (w : Fin d → (Fin (d + 1) → ℝ))
    (hw_mem : ∀ j, w j ∈ Λ) (hw_proj : ∀ j, orthoProj Q (w j) = c j)
    (hspan_proj : Submodule.span ℤ (Set.range c) = Λ.map ((orthoProj Q).restrictScalars ℤ)) :
    ∃ B : Basis (Fin (d + 1)) ℝ (Fin (d + 1) → ℝ),
      B 0 = v₁ ∧ (∀ j, B j.succ = w j) ∧ Submodule.span ℤ (Set.range B) = Λ ∧
      |(Matrix.of B).det| = √(v₁ ⬝ᵥ v₁) * |(Matrix.of c).det| := by
  have hv_pos : 0 < v₁ ⬝ᵥ v₁ := dotProduct_self_pos_of_ne_zero hv₁_ne
  have hproj_v₁ : orthoProj Q v₁ = 0 := funext fun k ↦ by
    change (Q *ᵥ v₁) k.succ = 0; rw [hQv₁, Pi.single_eq_of_ne (Fin.succ_ne_zero k)]
  have hker : ∀ x, orthoProj Q x = 0 → ∃ r : ℝ, x = r • v₁ := fun x hx ↦ ⟨(Q *ᵥ x) 0 /
    √(v₁ ⬝ᵥ v₁), by
    have hmul := congrArg (Qᵀ *ᵥ ·) (show Q *ᵥ x = ((Q *ᵥ x) 0 / √(v₁ ⬝ᵥ v₁)) • (Q *ᵥ v₁) from
      funext fun i ↦ by
        rw [Pi.smul_apply, smul_eq_mul, hQv₁]
        refine Fin.cases (by simp [div_mul_cancel₀ _ (Real.sqrt_pos.mpr hv_pos).ne'])
          (fun j ↦ by simp [Fin.succ_ne_zero, show (Q *ᵥ x) j.succ = 0 from congrFun hx j]) i)
    rwa [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hQ2,
      Matrix.one_mulVec, Matrix.one_mulVec] at hmul⟩
  let f : Fin (d + 1) → (Fin (d + 1) → ℝ) := Fin.cases v₁ w
  have hf_indep : LinearIndependent ℝ f := Fintype.linearIndependent_iff.mpr fun g hg ↦ by
    have hsucc := Fintype.linearIndependent_iff.mp c.linearIndependent (fun j ↦ g j.succ) <| by
      have h1 := congrArg (orthoProj Q) hg; rw [map_zero, map_sum, Fin.sum_univ_succ] at h1
      simp only [map_smul, f, Fin.cases_zero, Fin.cases_succ, hproj_v₁, smul_zero, zero_add] at h1
      simpa [hw_proj] using h1
    have h0 : g 0 = 0 := by
      rw [Fin.sum_univ_succ, Finset.sum_eq_zero (fun j _ ↦ by rw [hsucc j, zero_smul]),
        add_zero] at hg
      exact (smul_eq_zero.mp hg).resolve_right hv₁_ne
    exact Fin.cases h0 hsucc
  let B : Basis (Fin (d + 1)) ℝ (Fin (d + 1) → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank hf_indep (by simp)
  have hB0 : B 0 = v₁ := by simp [B, f]
  have hBs : ∀ j, B j.succ = w j := fun j ↦ by simp [B, f]
  refine ⟨B, hB0, hBs, le_antisymm (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦
    hi ▸ Fin.cases (hB0 ▸ hv₁) (fun j ↦ hBs j ▸ hw_mem j) i) fun x hx ↦ ?_, ?_⟩
  · have hrep := (c.mem_span_iff_repr_mem ℤ _).mp
      ((SetLike.ext_iff.mp hspan_proj _).mpr ⟨x, hx, rfl⟩)
    let m : Fin d → ℤ := fun j ↦ (hrep j).choose
    have hm_eq : ∀ j, (m j : ℝ) = c.repr (orthoProj Q x) j := fun j ↦ (hrep j).choose_spec
    obtain ⟨r, hr⟩ := hker (x - ∑ j : Fin d, m j • w j) (by
      rw [map_sub, map_sum, (Finset.sum_congr rfl fun j _ ↦ by
        rw [← Int.cast_smul_eq_zsmul ℝ, map_smul, hw_proj j, hm_eq j]).trans (c.sum_repr _),
        sub_self])
    obtain ⟨k, rfl⟩ := hprim r (hr ▸ Submodule.sub_mem _ hx
      (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hw_mem j)))
    rw [show x = k • B 0 + ∑ j : Fin d, m j • B j.succ by
      rw [hB0]; simp only [hBs]
      exact eq_add_of_sub_eq (by rw [← Int.cast_smul_eq_zsmul ℝ]; exact hr)]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.succ, rfl⟩))
  · let M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.of B * Qᵀ
    have hM0 : ∀ j, M 0 j = if j = 0 then √(v₁ ⬝ᵥ v₁) else 0 := fun j ↦ by
      rw [show M 0 j = (Q *ᵥ v₁) j by change B 0 ⬝ᵥ Q j = Q j ⬝ᵥ v₁; rw [hB0, dotProduct_comm],
        hQv₁]; by_cases hj : j = 0 <;> simp [hj]
    have hMdet : M.det = √(v₁ ⬝ᵥ v₁) * (Matrix.of c).det := by
      have hsub : M.submatrix Fin.succ (0 : Fin (d + 1)).succAbove = Matrix.of c :=
        Matrix.ext fun i j ↦ (show M i.succ j.succ = (Q *ᵥ w i) j.succ by
          change B i.succ ⬝ᵥ Q j.succ = Q j.succ ⬝ᵥ w i; rw [hBs, dotProduct_comm]).trans
          (congrFun (hw_proj i) j)
      rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (0 : Fin (d + 1))]
      · rw [hM0 0, ite_eq_left rfl, hsub]; simp
      · intro j _ hj; rw [hM0 j, ite_eq_right hj]; simp
      · exact fun h ↦ absurd (Finset.mem_univ 0) h
    have hQdet : |Qᵀ.det| = 1 := by
      have h1 := congrArg Matrix.det hQ1; rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one]
        at h1; rw [Matrix.det_transpose]; nlinarith [abs_nonneg Q.det, sq_abs Q.det]
    have hmul : |M.det| = |(Matrix.of B).det| * |Qᵀ.det| := by rw [Matrix.det_mul, abs_mul]
    rw [hQdet, mul_one, hMdet, abs_mul, abs_of_pos (Real.sqrt_pos.mpr hv_pos)] at hmul
    exact hmul.symm

/-- **Unconditional Inductive Hermite–Minkowski Reduced Basis Theorem in $\mathbb{R}^d$**:
every full $\mathbb{Z}$-lattice in $\mathbb{R}^d$ of covolume $\le \Delta$ and denominator $q \ge 1$
admits a $\mathbb{Z}$-basis with uniformly bounded squared norms. -/
theorem exists_bounded_zbasis_euclidean (d : ℕ) :
    ∀ (q : ℕ), 0 < q → ∀ (Δ : ℝ), 0 < Δ →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (b₀ : Basis (Fin d) ℝ (Fin d → ℝ)), |(Matrix.of b₀).det| ≤ Δ →
          (∀ x ∈ Submodule.span ℤ (Set.range b₀), ∀ y ∈ Submodule.span ℤ (Set.range b₀),
            ∃ k : ℤ, (q : ℝ) * (x ⬝ᵥ y) = (k : ℝ)) →
          ∃ b : Basis (Fin d) ℝ (Fin d → ℝ),
            Submodule.span ℤ (Set.range b) = Submodule.span ℤ (Set.range b₀) ∧
            ∀ i : Fin d, b i ⬝ᵥ b i ≤ C := by
  induction d with
  | zero => intro _ _ _ _; exact ⟨0, le_rfl, fun b₀ _ _ ↦ ⟨b₀, rfl, fun i ↦ i.elim0⟩⟩
  | succ d ih =>
    intro q hq Δ hΔ; let M₁ : ℝ := ((d + 1 : ℕ) : ℝ) * Δ ^ ((2 : ℝ) / ((d + 1 : ℕ) : ℝ))
    let Qmax : ℕ := max 1 (Nat.ceil ((q : ℝ) * M₁)); let Δ' : ℝ := Δ * √(q : ℝ)
    have hΔ'_pos : 0 < Δ' := by positivity
    let Cfun : ℕ → ℝ := fun N ↦
      if hN : 0 < N then (ih (q * N) (Nat.mul_pos hq hN) Δ' hΔ'_pos).choose else 0
    let C' : ℝ := ∑ N ∈ Finset.Icc 1 Qmax, Cfun N
    refine ⟨max M₁ (C' + M₁ / 4), le_trans (by positivity : (0 : ℝ) ≤ M₁) (le_max_left _ _),
      fun b₀ hdet_le hint ↦ ?_⟩
    set Λ : Submodule ℤ (Fin (d + 1) → ℝ) := Submodule.span ℤ (Set.range b₀)
    obtain ⟨v₁, hv₁_mem, hv₁_ne, hv₁_mink, _, hv₁_prim⟩ :=
      exists_shortest_primitive_mem_zspan (Nat.succ_pos d) b₀
    have hv₁_pos : 0 < v₁ ⬝ᵥ v₁ := dotProduct_self_pos_of_ne_zero hv₁_ne
    have hv₁_le_M₁ : v₁ ⬝ᵥ v₁ ≤ M₁ := hv₁_mink.trans (by dsimp only [M₁]; gcongr)
    obtain ⟨k₁, hk₁⟩ := hint v₁ hv₁_mem v₁ hv₁_mem
    have hk₁_pos : (0 : ℤ) < k₁ := by exact_mod_cast (show (0 : ℝ) < k₁ by rw [← hk₁]; positivity)
    let N₁ : ℕ := k₁.toNat; have hN₁_pos : 0 < N₁ := by dsimp only [N₁]; omega
    have hN₁_cast : (N₁ : ℝ) = (q : ℝ) * (v₁ ⬝ᵥ v₁) := by
      rw [← Int.cast_natCast, show (N₁ : ℤ) = k₁ from Int.toNat_of_nonneg hk₁_pos.le, hk₁]
    have hN₁_le : N₁ ≤ Qmax := le_trans (Nat.cast_le.mp <|
      (show (N₁ : ℝ) ≤ (q : ℝ) * M₁ by rw [hN₁_cast]; gcongr).trans (Nat.le_ceil _))
      (le_max_right 1 _)
    have hv₁_ge : (1 : ℝ) / (q : ℝ) ≤ v₁ ⬝ᵥ v₁ := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hq), mul_comm, ← hN₁_cast]; exact_mod_cast hN₁_pos
    obtain ⟨Q, hQ1, hQ2, hQ0, hQv₁⟩ := exists_ortho_matrix_row_zero hv₁_ne; let proj := orthoProj Q
    have hproj_v₁ : proj v₁ = 0 := funext fun k ↦ by
      change (Q *ᵥ v₁) k.succ = 0; rw [hQv₁, Pi.single_eq_of_ne (Fin.succ_ne_zero k)]
    have hparseval : ∀ x y,
        x ⬝ᵥ y = (x ⬝ᵥ v₁) * (y ⬝ᵥ v₁) / (v₁ ⬝ᵥ v₁) + proj x ⬝ᵥ proj y := fun x y ↦ by
      rw [← show (Q *ᵥ x) ⬝ᵥ (Q *ᵥ y) = x ⬝ᵥ y by
        rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hQ2,
          Matrix.one_mulVec], dotProduct, Fin.sum_univ_succ]; congr 1
      have h0 : ∀ z, (Q *ᵥ z) 0 = (z ⬝ᵥ v₁) / √(v₁ ⬝ᵥ v₁) := fun z ↦ by
        change Q 0 ⬝ᵥ z = _; rw [hQ0, smul_dotProduct, smul_eq_mul, inv_mul_eq_div, dotProduct_comm]
      rw [h0 x, h0 y, div_mul_div_comm, Real.mul_self_sqrt hv₁_pos.le]
    let Λ' : Submodule ℤ (Fin d → ℝ) := Λ.map (proj.restrictScalars ℤ)
    have hint' : ∀ x' ∈ Λ', ∀ y' ∈ Λ', ∃ k : ℤ, ((q * N₁ : ℕ) : ℝ) * (x' ⬝ᵥ y') = (k : ℝ) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      obtain ⟨kxy, hkxy⟩ := hint x hx y hy; obtain ⟨kxv, hkxv⟩ := hint x hx v₁ hv₁_mem
      obtain ⟨kyv, hkyv⟩ := hint y hy v₁ hv₁_mem; refine ⟨(N₁ : ℤ) * kxy - kxv * kyv, ?_⟩
      change ((q * N₁ : ℕ) : ℝ) * (proj x ⬝ᵥ proj y) = _
      rw [show ((q * N₁ : ℕ) : ℝ) * (proj x ⬝ᵥ proj y) =
          (N₁ : ℝ) * ((q : ℝ) * (x ⬝ᵥ y)) - ((q : ℝ) * (x ⬝ᵥ v₁)) * ((q : ℝ) * (y ⬝ᵥ v₁)) by
        rw [show proj x ⬝ᵥ proj y = x ⬝ᵥ y - (x ⬝ᵥ v₁) * (y ⬝ᵥ v₁) / (v₁ ⬝ᵥ v₁) by
          linarith [hparseval x y], Nat.cast_mul]; field_simp [hv₁_pos.ne']; rw [hN₁_cast]; ring,
        hkxy, hkxv, hkyv]; push_cast; ring
    have hΛ'_disc : DiscreteTopology Λ' := discreteTopology_iff_isOpen_singleton_zero.mpr
      ⟨Metric.ball 0 (1 / √(((d + 1 : ℕ) : ℝ) * ((q * N₁ : ℕ) : ℝ))), Metric.isOpen_ball, by
        ext ⟨y, hy⟩
        simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Set.mem_singleton_iff,
          Subtype.ext_iff, ZeroMemClass.coe_zero]
        refine ⟨fun hlt ↦ by_contra fun hy_ne ↦ ?_, fun h0 ↦ by rw [h0, norm_zero]; positivity⟩
        obtain ⟨ky, hky⟩ := hint' y hy y hy
        have hy_pos := dotProduct_self_pos_of_ne_zero hy_ne
        have hqN_pos : (0 : ℝ) < ((q * N₁ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hq hN₁_pos)
        have hy_ge : 1 / ((q * N₁ : ℕ) : ℝ) ≤ y ⬝ᵥ y := by
          rw [div_le_iff₀ hqN_pos, mul_comm, hky]
          exact_mod_cast (show (0 : ℤ) < ky by exact_mod_cast (show (0 : ℝ) < ky by
            rw [← hky]; positivity))
        have hy_lt : y ⬝ᵥ y < 1 / ((q * N₁ : ℕ) : ℝ) :=
          ((dotProduct_self_le_card_mul_sq y le_rfl).trans (mul_le_mul_of_nonneg_right
            (show (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) by push_cast; linarith) (sq_nonneg _))).trans_lt
            ((mul_lt_mul_of_pos_left ((pow_lt_pow_left₀ hlt (norm_nonneg y) two_ne_zero).trans_eq
              (by rw [div_pow, one_pow, Real.sq_sqrt (by positivity)])) (by positivity)).trans_eq
              (by field_simp))
        linarith⟩
    have hΛ'_lat : IsZLattice ℝ Λ' := ⟨by
      rw [← show Submodule.map proj (Submodule.span ℝ (Λ : Set _)) = ⊤ by
        rw [ZSpan.span_top b₀, Submodule.map_top, LinearMap.range_eq_top.mpr fun y ↦
          ⟨Qᵀ *ᵥ Fin.cases 0 y, funext fun k ↦ by
            change (Q *ᵥ (Qᵀ *ᵥ Fin.cases 0 y)) k.succ = y k
            rw [Matrix.mulVec_mulVec, hQ1, Matrix.one_mulVec]; rfl⟩], Submodule.map_span]; congr 1⟩
    let b'₀ : Basis (Fin d) ℝ (Fin d → ℝ) := (IsZLattice.basis Λ').ofZLatticeBasis ℝ Λ'
    have hb'₀_span := (IsZLattice.basis Λ').ofZLatticeBasis_span ℝ Λ'
    have hw₀_ex : ∀ j, ∃ w ∈ Λ, proj w = b'₀ j := fun j ↦
      (SetLike.ext_iff.mp hb'₀_span (b'₀ j)).mp (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨B₀, _, _, hB₀_span, hB₀_det⟩ := lifted_basis_from_proj hv₁_mem hv₁_ne hv₁_prim
      hQ1 hQ2 hQv₁ b'₀ (fun j ↦ (hw₀_ex j).choose) (fun j ↦ (hw₀_ex j).choose_spec.1)
      (fun j ↦ (hw₀_ex j).choose_spec.2) hb'₀_span
    have hdet_b'₀ : |(Matrix.of b'₀).det| ≤ Δ' := by
      have heq := hB₀_det ▸ abs_det_of_basis_eq_of_span_eq B₀ b₀ hB₀_span
      have hmul := (mul_le_mul_of_nonneg_right (show 1 / √(q : ℝ) ≤ √(v₁ ⬝ᵥ v₁) by
        rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one]; exact Real.sqrt_le_sqrt hv₁_ge)
        (abs_nonneg _)).trans (heq.trans_le hdet_le)
      dsimp only [Δ']; rwa [one_div, inv_mul_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq)),
        mul_comm] at hmul
    obtain ⟨c, hc_span, hc_le⟩ := (ih (q * N₁) (Nat.mul_pos hq hN₁_pos) Δ' hΔ'_pos).choose_spec.2
      b'₀ hdet_b'₀ (fun x hx y hy ↦ hint' x (hb'₀_span ▸ hx) y (hb'₀_span ▸ hy))
    have hw_ex : ∀ j, ∃ w ∈ Λ, proj w = c j ∧ |w ⬝ᵥ v₁| ≤ (1 / 2) * (v₁ ⬝ᵥ v₁) := fun j ↦ by
      obtain ⟨u, hu_mem, hu_proj⟩ := (SetLike.ext_iff.mp (hc_span.trans hb'₀_span) (c j)).mp
        (Submodule.subset_span ⟨j, rfl⟩)
      obtain ⟨m, hm⟩ := exists_int_abs_sub_le_half ((u ⬝ᵥ v₁) / (v₁ ⬝ᵥ v₁))
      exact ⟨u - m • v₁, Submodule.sub_mem _ hu_mem (Submodule.smul_mem _ m hv₁_mem), by
        rw [map_sub, ← Int.cast_smul_eq_zsmul ℝ, map_smul, hproj_v₁, smul_zero, sub_zero]
        exact hu_proj, by
        rw [sub_dotProduct, ← Int.cast_smul_eq_zsmul ℝ, smul_dotProduct, smul_eq_mul,
          show u ⬝ᵥ v₁ - (m : ℝ) * (v₁ ⬝ᵥ v₁) = ((u ⬝ᵥ v₁) / (v₁ ⬝ᵥ v₁) - (m : ℝ)) * (v₁ ⬝ᵥ v₁)
            by field_simp [hv₁_pos.ne'], abs_mul, abs_of_pos hv₁_pos]
        exact mul_le_mul_of_nonneg_right hm hv₁_pos.le⟩
    obtain ⟨B, hB0, hBs, hB_span, _⟩ := lifted_basis_from_proj hv₁_mem hv₁_ne hv₁_prim
      hQ1 hQ2 hQv₁ c (fun j ↦ (hw_ex j).choose) (fun j ↦ (hw_ex j).choose_spec.1)
      (fun j ↦ (hw_ex j).choose_spec.2.1) (hc_span.trans hb'₀_span)
    refine ⟨B, hB_span, fun i ↦ Fin.cases (hB0.symm ▸ hv₁_le_M₁.trans (le_max_left _ _))
      (fun j ↦ ?_) i⟩
    rw [hBs j, hparseval _ _, (hw_ex j).choose_spec.2.1]
    have hdiv : ((hw_ex j).choose ⬝ᵥ v₁) * ((hw_ex j).choose ⬝ᵥ v₁) / (v₁ ⬝ᵥ v₁) ≤ M₁ / 4 := by
      have hsq : |(hw_ex j).choose ⬝ᵥ v₁| ^ 2 ≤ (1 / 4) * (v₁ ⬝ᵥ v₁) ^ 2 :=
        (pow_le_pow_left₀ (abs_nonneg _) (hw_ex j).choose_spec.2.2 2).trans_eq (by ring)
      rw [div_le_iff₀ hv₁_pos]; nlinarith [sq_abs ((hw_ex j).choose ⬝ᵥ v₁)]
    have hcC : c j ⬝ᵥ c j ≤ C' := (hc_le j).trans <| by
      rw [← show Cfun N₁ = _ from dite_eq_left hN₁_pos]
      refine Finset.single_le_sum (f := Cfun) (fun N _ ↦ ?_) (Finset.mem_Icc.mpr ⟨hN₁_pos, hN₁_le⟩)
      dsimp only [Cfun]; split_ifs with hN
      · exact (ih (q * N) (Nat.mul_pos hq hN) Δ' hΔ'_pos).choose_spec.1
      · exact le_rfl
    exact (add_le_add hdiv hcC).trans (by linarith [le_max_right M₁ (C' + M₁ / 4)])
end EuclideanReduction

/-! ### 2. Hermitian Forms, Unitary Action, and Isometric Real Embedding -/
section HermitianForms
variable (K : Type*) [Field K] [CharZero K] [IsCMField K] [Algebra.IsIntegral ℚ K]
/-- Canonical Hermitian pairing $h_J(v, w) = \sum_{i, j} v_i J_{i, j} \overline{w_j}$ on $K^n$. -/
@[expose] def hermitianForm {n : ℕ} (J : Matrix (Fin n) (Fin n) K) (v w : Fin n → K) : K :=
  ∑ i : Fin n, ∑ j : Fin n, v i * J i j * IsCMField.complexConj K (w j)
variable {K}
/-- Dot-product form of `hermitianForm`: $h_J(v, w) = v \cdot (J (\bar{w}))$. -/
theorem hermitianForm_eq_dotProduct {n : ℕ} (J : Matrix (Fin n) (Fin n) K) (v w : Fin n → K) :
    hermitianForm K J v w = v ⬝ᵥ (J *ᵥ (fun j ↦ IsCMField.complexConj K (w j))) := by
  unfold hermitianForm; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
/-- Left additivity of `hermitianForm`. -/
theorem hermitianForm_add_left {n : ℕ} (J : Matrix (Fin n) (Fin n) K) (u v w : Fin n → K) :
    hermitianForm K J (u + v) w = hermitianForm K J u w + hermitianForm K J v w := by
  simp only [hermitianForm_eq_dotProduct, add_dotProduct]
/-- Left $K$-linearity of `hermitianForm`. -/
theorem hermitianForm_smul_left {n : ℕ} (J : Matrix (Fin n) (Fin n) K) (a : K) (v w : Fin n → K) :
    hermitianForm K J (a • v) w = a * hermitianForm K J v w := by
  simp only [hermitianForm_eq_dotProduct, smul_dotProduct, smul_eq_mul]
/-- Conjugate symmetry of `hermitianForm` for a CM-Hermitian matrix ($J^{\mathsf{H}} = J$). -/
theorem hermitianForm_conj_symm {n : ℕ} {J : Matrix (Fin n) (Fin n) K} (hJ : Jᴴ = J)
    (v w : Fin n → K) :
    IsCMField.complexConj K (hermitianForm K J v w) = hermitianForm K J w v := by
  unfold hermitianForm; rw [map_sum]; simp_rw [map_sum, map_mul, IsCMField.complexConj_apply_apply]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show IsCMField.complexConj K (J j i) = J i j from congrFun (congrFun hJ i) j]; ring
/-- Every $\gamma \in \mathrm{U}(J)(K)$ preserves `hermitianForm K J` under $v \mapsto v\gamma$. -/
theorem hermitianForm_vecMul_unitary {n : ℕ} {J : Matrix (Fin n) (Fin n) K}
    (γ : UnitarySimilitude.U J) (v w : Fin n → K) :
    hermitianForm K J (v ᵥ* γ.1.val) (w ᵥ* γ.1.val) = hermitianForm K J v w := by
  have hγ : γ.1.val * J * γ.1.valᴴ = J := UnitarySimilitude.mem_U_iff.mp γ.2
  have hconj : (fun j ↦ IsCMField.complexConj K ((w ᵥ* γ.1.val) j)) =
      γ.1.valᴴ *ᵥ (fun b ↦ IsCMField.complexConj K (w b)) := funext fun j ↦ by
    simp only [Matrix.vecMul, dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, map_sum,
      map_mul]
    exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
  rw [hermitianForm_eq_dotProduct, hermitianForm_eq_dotProduct, hconj, Matrix.mulVec_mulVec,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hγ]
variable (K) in
/-- $K$-linear automorphism $v \mapsto v \gamma$ of $K^n$ for $\gamma \in \mathrm{U}(J)(K)$. -/
@[expose] def unitaryRowLinearEquiv {n : ℕ} (J : Matrix (Fin n) (Fin n) K)
    (γ : UnitarySimilitude.U J) : (Fin n → K) ≃ₗ[K] (Fin n → K) where
  toFun v := v ᵥ* γ.1.val
  invFun v := v ᵥ* (γ⁻¹).1.val
  map_add' u v := Matrix.add_vecMul γ.1.val u v
  map_smul' a v := by ext j; simp [Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc]
  left_inv v := by
    dsimp only; rw [Matrix.vecMul_vecMul, Subgroup.coe_inv, Units.mul_inv, Matrix.vecMul_one]
  right_inv v := by
    dsimp only; rw [Matrix.vecMul_vecMul, Subgroup.coe_inv, Units.inv_mul, Matrix.vecMul_one]
/-- Evaluation of `unitaryRowLinearEquiv`. -/
@[simp] theorem unitaryRowLinearEquiv_apply {n : ℕ} (J : Matrix (Fin n) (Fin n) K)
    (γ : UnitarySimilitude.U J) (v : Fin n → K) :
    unitaryRowLinearEquiv K J γ v = v ᵥ* γ.1.val := rfl
/-- `unitaryRowLinearEquiv` at the identity is `LinearEquiv.refl`. -/
@[simp] theorem unitaryRowLinearEquiv_one {n : ℕ} (J : Matrix (Fin n) (Fin n) K) :
    unitaryRowLinearEquiv K J 1 = LinearEquiv.refl K (Fin n → K) := by ext v i; simp
/-- Composition law for `unitaryRowLinearEquiv`. -/
theorem unitaryRowLinearEquiv_mul {n : ℕ} (J : Matrix (Fin n) (Fin n) K)
    (γ₁ γ₂ : UnitarySimilitude.U J) (v : Fin n → K) :
    unitaryRowLinearEquiv K J (γ₁ * γ₂) v =
      unitaryRowLinearEquiv K J γ₂ (unitaryRowLinearEquiv K J γ₁ v) := by
  simp [Matrix.vecMul_vecMul]
/-- Under $\tau : K \to+* \mathbb{C}$, $\tau(h_J(v, w)) = \bar{z}_v^{\mathsf{T}} J_\tau z_w$. -/
theorem map_hermitianForm_eq_star_dotProduct {n : ℕ} (J : Matrix (Fin n) (Fin n) K)
    (τ : K →+* ℂ) (v w : Fin n → K) :
    τ (hermitianForm K J v w) =
      star (fun i ↦ conj (τ (v i))) ⬝ᵥ ((J.map τ) *ᵥ (fun j ↦ conj (τ (w j)))) := by
  unfold hermitianForm; rw [map_sum]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, starRingEnd_self_apply,
    Matrix.map_apply, Finset.mul_sum, map_sum, map_mul, IsCMField.complexEmbedding_complexConj]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
/-- For `(J.map τ).PosDef` and $v \ne 0$, $\tau(h_J(v, v))$ is strictly positive real. -/
theorem hermitianForm_map_pos_of_posDef {n : ℕ} {J : Matrix (Fin n) (Fin n) K}
    {τ : K →+* ℂ} (hpos : (J.map τ).PosDef) {v : Fin n → K} (hv : v ≠ 0) :
    0 < (τ (hermitianForm K J v v)).re ∧ (τ (hermitianForm K J v v)).im = 0 := by
  have hz : (fun i ↦ conj (τ (v i))) ≠ 0 := fun h0 ↦ hv <| funext fun i ↦
    τ.injective (by simpa using congrArg conj (congrFun h0 i))
  have hlt := hpos.dotProduct_mulVec_pos hz
  rw [← map_hermitianForm_eq_star_dotProduct, Complex.lt_def] at hlt; exact ⟨hlt.1, hlt.2.symm⟩
/-- For `(J.map τ).PosDef`, $\|\tau(h_J(v, v))\| = \mathrm{Re}(\tau(h_J(v, v)))$. -/
theorem norm_map_hermitianForm_self_eq_re {n : ℕ} {J : Matrix (Fin n) (Fin n) K}
    {τ : K →+* ℂ} (hpos : (J.map τ).PosDef) (v : Fin n → K) :
    ‖τ (hermitianForm K J v v)‖ = (τ (hermitianForm K J v v)).re := by
  by_cases hv : v = 0
  · subst hv; simp [hermitianForm]
  · obtain ⟨hre, him⟩ := hermitianForm_map_pos_of_posDef hpos hv
    conv_lhs => rw [show τ (hermitianForm K J v v) = ((τ (hermitianForm K J v v)).re : ℂ) from
      Complex.ext rfl (by simp [him])]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hre]
private lemma exists_spectral_sqrt_factor {n : ℕ} {J : Matrix (Fin n) (Fin n) K}
    {τ : K →+* ℂ} (hpos : (J.map τ).PosDef) :
    ∃ A : Matrix (Fin n) (Fin n) ℂ, IsUnit A.det ∧ Aᴴ * A = J.map τ ∧
      ∀ v w : Fin n → K, τ (hermitianForm K J v w) =
        ∑ k : Fin n, star ((A *ᵥ (fun i ↦ conj (τ (v i)))) k) *
          (A *ᵥ (fun j ↦ conj (τ (w j)))) k := by
  let U := hpos.isHermitian.eigenvectorUnitary.1
  let Dsqrt : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal fun i ↦ ((√(hpos.isHermitian.eigenvalues i) : ℝ) : ℂ)
  let A : Matrix (Fin n) (Fin n) ℂ := Dsqrt * Uᴴ
  have hAA : Aᴴ * A = J.map τ := by
    have hD : Dsqrtᴴ = Dsqrt := Matrix.ext fun i j ↦ by
      by_cases hij : i = j <;> simp [Dsqrt, Matrix.conjTranspose_apply, hij, Ne.symm]
    have hsq : Dsqrt * Dsqrt = Matrix.diagonal (RCLike.ofReal ∘ hpos.isHermitian.eigenvalues) := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i
      change ((√(hpos.isHermitian.eigenvalues i) : ℝ) : ℂ) * _ = _
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hpos.eigenvalues_pos i).le]; rfl
    have hsp := hpos.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hsp
    dsimp only [A]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD,
      Matrix.mul_assoc, ← Matrix.mul_assoc Dsqrt, hsq, ← Matrix.mul_assoc]; exact hsp.symm
  refine ⟨A, isUnit_iff_ne_zero.mpr fun h0 ↦ ?_, hAA, fun v w ↦ ?_⟩
  · have h1 := congrArg Matrix.det hAA; rw [Matrix.det_mul, h0, mul_zero] at h1
    have hre := (re_det_map_pos_and_im_eq_zero_of_posDef hpos).1
    rw [show τ J.det = (J.map τ).det by
      simpa only [RingHom.mapMatrix_apply] using RingHom.map_det τ J, ← h1, Complex.zero_re] at hre
    exact lt_irrefl 0 hre
  · let xv : Fin n → ℂ := fun i ↦ conj (τ (v i)); let xw : Fin n → ℂ := fun j ↦ conj (τ (w j))
    rw [map_hermitianForm_eq_star_dotProduct]
    change star xv ⬝ᵥ ((J.map τ) *ᵥ xw) = star (A *ᵥ xv) ⬝ᵥ (A *ᵥ xw)
    rw [← hAA, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]; congr 1; ext k
    simp only [Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, star_sum, star_mul,
      Matrix.conjTranspose_apply]
/-- **Cauchy–Schwarz Inequality for Positive-Definite Hermitian Forms**. -/
theorem norm_hermitianForm_le_sqrt_mul_sqrt {n : ℕ} {J : Matrix (Fin n) (Fin n) K}
    {τ : K →+* ℂ} (hpos : (J.map τ).PosDef) (v w : Fin n → K) :
    ‖τ (hermitianForm K J v w)‖ ≤
      √((τ (hermitianForm K J v v)).re) * √((τ (hermitianForm K J w w)).re) := by
  obtain ⟨A, _, _, hA⟩ := exists_spectral_sqrt_factor hpos
  let p : (Fin n → K) → EuclideanSpace ℂ (Fin n) :=
    fun u ↦ WithLp.toLp 2 (A *ᵥ (fun i ↦ conj (τ (u i))))
  have hin : ∀ u₁ u₂, @inner ℂ _ _ (p u₁) (p u₂) = τ (hermitianForm K J u₁ u₂) := fun u₁ u₂ ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, hA u₁ u₂]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hn : ∀ u, ‖p u‖ = √((τ (hermitianForm K J u u)).re) := fun u ↦ by
    have h1 : (@inner ℂ _ _ (p u) (p u)).re = ‖p u‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [← (h1.symm.trans (congrArg Complex.re (hin u u))), Real.sqrt_sq (norm_nonneg (p u))]
  rw [← hin v w, ← hn v, ← hn w]; exact norm_inner_le_norm (p v) (p w)
/-- Real Euclidean Gram matrix $(\mathrm{Re}(\tau(h_J(b_i, b_j))))_{i, j}$. -/
@[expose] def hermitianRealGram {n : ℕ} (J : Matrix (Fin n) (Fin n) K) (τ : K →+* ℂ)
    (b : Fin (2 * n) → Fin n → K) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.of fun i j ↦ (τ (hermitianForm K J (b i) (b j))).re
/-- Unitary row-action invariance of `hermitianRealGram`. -/
@[simp] theorem hermitianRealGram_vecMul_unitary {n : ℕ} {J : Matrix (Fin n) (Fin n) K}
    (τ : K →+* ℂ) (γ : UnitarySimilitude.U J) (b : Fin (2 * n) → Fin n → K) :
    hermitianRealGram J τ (fun i ↦ b i ᵥ* γ.1.val) = hermitianRealGram J τ b := by
  ext i j; simp [hermitianRealGram, hermitianForm_vecMul_unitary]
/-- **Isometric Real Euclidean Embedding**: intertwines $\mathrm{Re}(\tau(h_J(v, w)))$ with the
dot product on $\mathbb{R}^{2n}$ via an $\mathbb{R}$-linear isomorphism $\Phi_{\mathbb{C}}$. -/
theorem exists_real_isometric_embed {n : ℕ} {J : Matrix (Fin n) (Fin n) K}
    {τ : K →+* ℂ} (hpos : (J.map τ).PosDef) :
    ∃ (Φℂ : (Fin n → ℂ) ≃ₗ[ℝ] (Fin (2 * n) → ℝ)) (Φ : (Fin n → K) →ₗ[ℚ] (Fin (2 * n) → ℝ)),
      (∀ v : Fin n → K, Φ v = Φℂ (τ ∘ v)) ∧ Function.Injective Φ ∧
      (∀ v w : Fin n → K, Φ v ⬝ᵥ Φ w = (τ (hermitianForm K J v w)).re) ∧
      ∀ b : Fin (2 * n) → Fin n → K,
        hermitianRealGram J τ b = Matrix.of (Φ ∘ b) * (Matrix.of (Φ ∘ b))ᵀ := by
  obtain ⟨A, hA_unit, _, hA⟩ := exists_spectral_sqrt_factor hpos
  let gA : GL (Fin n) ℂ := glOfDetIsUnit A hA_unit
  let e : Fin (2 * n) ≃ Fin n × Fin 2 := (finCongr (mul_comm 2 n)).trans finProdFinEquiv.symm
  let Φℂ : (Fin n → ℂ) ≃ₗ[ℝ] (Fin (2 * n) → ℝ) :=
    { toFun := fun z r ↦ let u := (A *ᵥ (fun i ↦ conj (z i))) (e r).1
        if (e r).2 = 0 then u.re else u.im
      invFun := fun x i ↦ conj (((gA⁻¹).1 *ᵥ (fun k ↦ ⟨x (e.symm (k, 0)), x (e.symm (k, 1))⟩)) i)
      map_add' := fun z₁ z₂ ↦ funext fun r ↦ by
        have hmul : A *ᵥ (fun i ↦ conj (z₁ i + z₂ i)) =
            A *ᵥ (fun i ↦ conj (z₁ i)) + A *ᵥ (fun i ↦ conj (z₂ i)) := by
          rw [← Matrix.mulVec_add]; congr 1; ext i; simp
        dsimp only [Pi.add_apply]; rw [hmul, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c z ↦ funext fun r ↦ by
        have hmul : A *ᵥ (fun i ↦ conj (c • z i)) = (c : ℂ) • (A *ᵥ (fun i ↦ conj (z i))) := by
          rw [← Matrix.mulVec_smul]; congr 1; ext i; simp [Complex.real_smul]
        dsimp only [Pi.smul_apply, RingHom.id_apply]
        rw [hmul, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp [smul_eq_mul]
      left_inv := fun z ↦ funext fun i ↦ by
        dsimp only; set w := A *ᵥ (fun j ↦ conj (z j))
        have hw : (fun k ↦ (⟨if (e (e.symm (k, 0))).2 = 0 then (w (e (e.symm (k, 0))).1).re
              else (w (e (e.symm (k, 0))).1).im,
            if (e (e.symm (k, 1))).2 = 0 then (w (e (e.symm (k, 1))).1).re
              else (w (e (e.symm (k, 1))).1).im⟩ : ℂ)) = w :=
          funext fun k ↦ by simp only [Equiv.apply_symm_apply, ↓reduceIte, Fin.one_eq_zero_iff]; rfl
        rw [hw, Matrix.mulVec_mulVec, show (gA⁻¹).1 * A = 1 from Units.inv_mul gA,
          Matrix.one_mulVec, starRingEnd_self_apply]
      right_inv := fun x ↦ funext fun r ↦ by
        dsimp only
        rw [show (fun i ↦ conj (conj (((gA⁻¹).1 *ᵥ
            (fun k ↦ (⟨x (e.symm (k, 0)), x (e.symm (k, 1))⟩ : ℂ))) i))) =
            (gA⁻¹).1 *ᵥ (fun k ↦ ⟨x (e.symm (k, 0)), x (e.symm (k, 1))⟩) from
          funext fun _ ↦ starRingEnd_self_apply _, Matrix.mulVec_mulVec,
          show A * (gA⁻¹).1 = 1 from Units.mul_inv gA, Matrix.one_mulVec]
        have hr : ∀ t : Fin 2, (e r).2 = t → e.symm ((e r).1, t) = r := fun t ht ↦
          e.injective (by rw [Equiv.apply_symm_apply]; exact Prod.ext rfl ht.symm)
        match h2 : (e r).2 with
        | ⟨0, _⟩ => simp [hr 0 h2]
        | ⟨1, _⟩ => simp [hr 1 h2] }
  let Φ : (Fin n → K) →ₗ[ℚ] (Fin (2 * n) → ℝ) :=
    { toFun := fun v ↦ Φℂ (τ ∘ v)
      map_add' := fun v w ↦ by
        rw [show τ ∘ (v + w) = (τ ∘ v) + (τ ∘ w) from funext fun _ ↦ map_add τ _ _, Φℂ.map_add]
      map_smul' := fun q v ↦ by
        rw [show τ ∘ (q • v) = (q : ℝ) • (τ ∘ v) from funext fun _ ↦ by
          simp [Rat.smul_def, Complex.real_smul], Φℂ.map_smul, Rat.cast_smul_eq_qsmul ℝ]; rfl }
  have hdot : ∀ v w : Fin n → K, Φ v ⬝ᵥ Φ w = (τ (hermitianForm K J v w)).re := fun v w ↦ by
    rw [hA v w, Complex.re_sum]; change ∑ r : Fin (2 * n), Φℂ (τ ∘ v) r * Φℂ (τ ∘ w) r = _
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Fin.sum_univ_two]
    simp only [Φℂ, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Equiv.apply_symm_apply,
      ↓reduceIte, Function.comp_apply, RCLike.star_def, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, show (1 : Fin 2) ≠ 0 by simp]; ring
  refine ⟨Φℂ, Φ, fun _ ↦ rfl, fun _ _ h ↦ funext fun i ↦ τ.injective (congrFun (Φℂ.injective h) i),
    hdot, fun b ↦ Matrix.ext fun i j ↦ (hdot (b i) (b j)).symm⟩
/-- **Basis-Independence of the Real Gram Determinant**. -/
theorem det_hermitianRealGram_eq_of_span_eq {n : ℕ} {J : Matrix (Fin n) (Fin n) K}
    {τ : K →+* ℂ} (hpos : (J.map τ).PosDef) {b₁ b₂ : Fin (2 * n) → Fin n → K}
    (hspan : Submodule.span ℤ (Set.range b₁) = Submodule.span ℤ (Set.range b₂))
    (hd₁ : 0 < (hermitianRealGram J τ b₁).det) (hd₂ : 0 < (hermitianRealGram J τ b₂).det) :
    (hermitianRealGram J τ b₁).det = (hermitianRealGram J τ b₂).det := by
  obtain ⟨_, Φ, _, _, _, hgram⟩ := exists_real_isometric_embed hpos
  have hM : ∀ b, (hermitianRealGram J τ b).det = (Matrix.of (Φ ∘ b)).det ^ 2 := fun b ↦ by
    rw [hgram b, Matrix.det_mul, Matrix.det_transpose, sq]
  let mkB : ∀ b, 0 < (hermitianRealGram J τ b).det → Basis (Fin (2 * n)) ℝ (Fin (2 * n) → ℝ) :=
    fun b hd ↦
      have hne : (Matrix.of (Φ ∘ b)).det ≠ 0 := fun h0 ↦ by
        rw [hM b, h0, zero_pow two_ne_zero] at hd; exact lt_irrefl 0 hd
      have hbi := (Pi.basisFun ℝ (Fin (2 * n))).is_basis_iff_det.mpr <| by
        rw [Basis.det_apply, ← Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hne
      Basis.mk hbi.1 (le_of_eq hbi.2.symm)
  have h1 : ∀ b hd, Submodule.span ℤ (Set.range (mkB b hd)) =
      (Submodule.span ℤ (Set.range b)).map (Φ.restrictScalars ℤ) := fun b hd ↦ by
    rw [Submodule.map_span, ← Set.range_comp]; congr 1; ext x; simp [mkB]
  have hcoe : ∀ b hd, Matrix.of (mkB b hd) = Matrix.of (Φ ∘ b) :=
    fun b hd ↦ Matrix.ext fun _ _ ↦ by simp [mkB]
  rw [hM b₁, hM b₂, ← hcoe b₁ hd₁, ← hcoe b₂ hd₂, ← sq_abs (Matrix.of (mkB b₁ hd₁)).det,
    abs_det_of_basis_eq_of_span_eq (mkB b₁ hd₁) (mkB b₂ hd₂)
      (by rw [h1 b₁ hd₁, h1 b₂ hd₂, hspan]), sq_abs]

end HermitianForms

/-! ### 3. Imaginary Quadratic Arithmetic and Gram-Matrix Isometry Uniqueness -/
section ImaginaryQuadratic
variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
/-- For $[K : \mathbb{Q}] = 2$, any $\varphi : K \to+* \mathbb{C}$ is $\tau$ or $\bar{\tau}$. -/
theorem complexEmbedding_eq_or_conj_of_finrank_two (hdeg : Module.finrank ℚ K = 2)
    (τ φ : K →+* ℂ) : φ = τ ∨ φ = (starRingEnd ℂ).comp τ := by
  classical
  have hne : τ ≠ (starRingEnd ℂ).comp τ := fun heq ↦
    NumberField.IsTotallyComplex.complexEmbedding_not_isReal τ
      ((NumberField.ComplexEmbedding.isReal_iff).mpr heq.symm)
  have hpair : ({τ, (starRingEnd ℂ).comp τ} : Finset (K →+* ℂ)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair hne, NumberField.Embeddings.card K ℂ, hdeg])
  simpa using (hpair ▸ Finset.mem_univ φ : φ ∈ ({τ, (starRingEnd ℂ).comp τ} : Finset (K →+* ℂ)))
/-- For $[K : \mathbb{Q}] = 2$, $\mathrm{Re}(\tau(x))$ and $\|\tau(x)\|$ are $\tau$-independent. -/
theorem re_and_norm_embedding_eq_of_finrank_two (hdeg : Module.finrank ℚ K = 2)
    (τ₁ τ₂ : K →+* ℂ) (x : K) : (τ₁ x).re = (τ₂ x).re ∧ ‖τ₁ x‖ = ‖τ₂ x‖ := by
  rcases complexEmbedding_eq_or_conj_of_finrank_two hdeg τ₂ τ₁ with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · simp
/-- Over an imaginary quadratic field, `hermitianRealGram` is independent of $\tau$. -/
theorem hermitianRealGram_eq_of_finrank_two (hdeg : Module.finrank ℚ K = 2)
    {n : ℕ} (J : Matrix (Fin n) (Fin n) K) (τ₁ τ₂ : K →+* ℂ) (b : Fin (2 * n) → Fin n → K) :
    hermitianRealGram J τ₁ b = hermitianRealGram J τ₂ b :=
  Matrix.ext fun _ _ ↦ (re_and_norm_embedding_eq_of_finrank_two hdeg τ₁ τ₂ _).1
/-- For $[K : \mathbb{Q}] = 2$, any conjugation-fixed $x \in \mathcal{O}_K$ is in $\mathbb{Z}$. -/
theorem exists_int_of_complexConj_eq_self (hdeg : Module.finrank ℚ K = 2)
    (x : 𝓞 K) (hx : IsCMField.complexConj K (x : K) = (x : K)) :
    ∃ k : ℤ, (x : K) = (k : K) := by
  have hfr : Module.finrank ℚ (maximalRealSubfield K) = 1 := by
    have hmul := Module.finrank_mul_finrank ℚ (maximalRealSubfield K) K
    rw [Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield K) K, hdeg] at hmul; omega
  have hspan1 : Submodule.span ℚ ({(1 : maximalRealSubfield K)} : Set _) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_singleton (one_ne_zero : (1 : maximalRealSubfield K) ≠ 0), hfr])
  obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp (hspan1.symm ▸ Submodule.mem_top :
    (⟨(x : K), (IsCMField.complexConj_eq_self_iff K (x : K)).mp hx⟩ : maximalRealSubfield K) ∈ _)
  have hxq : (x : K) = algebraMap ℚ K q := by
    simpa [Algebra.smul_def] using (congrArg Subtype.val hq).symm
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp <|
    isIntegral_algebraMap_iff.mp (hxq ▸ x.2 : IsIntegral ℤ (algebraMap ℚ K q))
  exact ⟨k, by rw [hxq, ← hk]; simp⟩
/-- For $[K : \mathbb{Q}] = 2$, $2\,\mathrm{Re}(\tau(c)) \in \mathbb{Z}$ for all $c$. -/
theorem exists_int_two_mul_re_of_mem_ringOfIntegers (hdeg : Module.finrank ℚ K = 2)
    (τ : K →+* ℂ) (c : 𝓞 K) : ∃ k : ℤ, 2 * (τ (c : K)).re = (k : ℝ) := by
  let s : 𝓞 K := c + IsCMField.ringOfIntegersComplexConj K c
  have hs : (s : K) = (c : K) + IsCMField.complexConj K (c : K) := rfl
  obtain ⟨k, hk⟩ := exists_int_of_complexConj_eq_self hdeg s (by
    rw [hs, map_add, IsCMField.complexConj_apply_apply, add_comm])
  have hτ : τ (s : K) = ((2 * (τ (c : K)).re : ℝ) : ℂ) := by
    rw [hs, map_add, IsCMField.complexEmbedding_complexConj, Complex.add_conj]
  rw [hk, map_intCast] at hτ
  exact ⟨k, (by simpa using congrArg Complex.re hτ : (k : ℝ) = 2 * (τ (c : K)).re).symm⟩
/-- For $[K : \mathbb{Q}] = 2$, $\{c \in \mathcal{O}_K \mid \|\tau(c)\| \le B\}$ is finite. -/
theorem finite_ringOfIntegers_norm_le_of_finrank_two (hdeg : Module.finrank ℚ K = 2)
    (τ : K →+* ℂ) (B : ℝ) : {c : 𝓞 K | ‖τ (c : K)‖ ≤ B}.Finite :=
  ((NumberField.Embeddings.finite_of_norm_le K ℂ B).preimage Subtype.val_injective.injOn).subset
    fun c hc ↦ ⟨c.2, fun φ ↦ by
      rw [(re_and_norm_embedding_eq_of_finrank_two hdeg φ τ (c : K)).2]; exact hc⟩
/-- **Gram-Matrix Uniqueness**: matching $2n \times 2n$ Hermitian Gram matrices with positive real
Gram determinant are intertwined by some $\gamma \in \mathrm{U}(J)(K)$. -/
theorem exists_unitary_vecMul_eq_of_hermitianForm_eq (hdeg : Module.finrank ℚ K = 2)
    {n : ℕ} {J : Matrix (Fin n) (Fin n) K} {τ : K →+* ℂ} (hpos : (J.map τ).PosDef)
    {b₁ b₂ : Fin (2 * n) → Fin n → K} (hdet : 0 < (hermitianRealGram J τ b₁).det)
    (hgram : ∀ r s : Fin (2 * n),
      hermitianForm K J (b₁ r) (b₁ s) = hermitianForm K J (b₂ r) (b₂ s)) :
    ∃ γ : UnitarySimilitude.U J, ∀ r : Fin (2 * n), b₁ r ᵥ* γ.1.val = b₂ r := by
  obtain ⟨_, Φ, _, _, _, hΦ_gram⟩ := exists_real_isometric_embed hpos
  have hMne : (Matrix.of (Φ ∘ b₁)).det ≠ 0 := fun h0 ↦ by
    rw [hΦ_gram b₁, Matrix.det_mul, Matrix.det_transpose, h0, mul_zero] at hdet
    exact lt_irrefl 0 hdet
  have hb₁_indep_rat : LinearIndependent ℚ b₁ := by
    have hR : LinearIndependent ℝ (Φ ∘ b₁) :=
      ((Pi.basisFun ℝ (Fin (2 * n))).is_basis_iff_det.mpr <| by
        rw [Basis.det_apply, ← Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hMne).1
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hΦg : ∑ i : Fin (2 * n), (g i : ℝ) • (Φ ∘ b₁) i = 0 := by
      have h1 := congrArg Φ hg; rw [map_zero, map_sum] at h1
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h1
      rw [Function.comp_apply, Rat.cast_smul_eq_qsmul ℝ, map_smul]
    intro i; simpa using Fintype.linearIndependent_iff.mp hR (fun j ↦ (g j : ℝ)) hΦg i
  have hb₁_span_K : Submodule.span K (Set.range b₁) = ⊤ :=
    eq_top_iff.mpr fun _ _ ↦ Submodule.span_subset_span ℚ K _
      ((Submodule.eq_top_of_finrank_eq (by
        rw [finrank_span_eq_card hb₁_indep_rat, Fintype.card_fin, Module.finrank_pi_fintype,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hdeg, mul_comm])) ▸
        Submodule.mem_top)
  obtain ⟨I, hI_sub, hI_span, hI_indep⟩ := exists_linearIndependent K (Set.range b₁)
  let _ : Fintype I := ((Set.finite_range b₁).subset hI_sub).fintype
  let eI : Fin n ≃ I := Fintype.equivOfCardEq (by
    have h1 := finrank_span_set_eq_card (R := K) hI_indep
    rw [hI_span.trans hb₁_span_K, finrank_top, Module.finrank_fin_fun] at h1
    simpa [Set.toFinset_card] using h1)
  let idx : Fin n → Fin (2 * n) := fun a ↦ (hI_sub (eI a).2).choose
  have he₁_indep : LinearIndependent K (b₁ ∘ idx) := by
    rw [show b₁ ∘ idx = Subtype.val ∘ eI from funext fun a ↦ (hI_sub (eI a).2).choose_spec]
    exact hI_indep.comp eI eI.injective
  let P₁ := Matrix.of (b₁ ∘ idx); let P₂ := Matrix.of (b₂ ∘ idx)
  have hP₁_unit : IsUnit P₁.det := by
    have hbi := (Pi.basisFun K (Fin n)).is_basis_iff_det.mp
      ⟨he₁_indep, Submodule.eq_top_of_finrank_eq
        (by rw [finrank_span_eq_card he₁_indep, Fintype.card_fin, Module.finrank_fin_fun])⟩
    rwa [Basis.det_apply, ← Matrix.det_transpose] at hbi
  have hP_cong : P₁ * J * P₁ᴴ = P₂ * J * P₂ᴴ := Matrix.ext fun a c ↦ by
    have hcalc : ∀ b : Fin (2 * n) → Fin n → K,
        (Matrix.of (b ∘ idx) * J * (Matrix.of (b ∘ idx))ᴴ) a c =
          hermitianForm K J (b (idx a)) (b (idx c)) := fun b ↦ by
      unfold hermitianForm; simp only [Matrix.mul_apply, Matrix.of_apply,
        Matrix.conjTranspose_apply, Function.comp_apply, Finset.sum_mul]; rw [Finset.sum_comm]; rfl
    rw [hcalc b₁, hcalc b₂, hgram]
  have hJ_unit : IsUnit J.det := (isCMHermitian_and_isUnit_det_of_posDef_map hpos).2
  have hP₂_unit : IsUnit P₂.det := by
    have hdet_H : ∀ P : Matrix (Fin n) (Fin n) K,
        (P * J * Pᴴ).det = P.det * IsCMField.complexConj K P.det * J.det := fun P ↦ by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
      change P.det * J.det * IsCMField.complexConj K P.det = _; ring
    have hdet_eq := congrArg Matrix.det hP_cong; rw [hdet_H P₁, hdet_H P₂] at hdet_eq
    have hne := hdet_eq ▸ mul_ne_zero (mul_ne_zero hP₁_unit.ne_zero
      ((map_ne_zero_iff _ (IsCMField.complexConj K).injective).mpr hP₁_unit.ne_zero))
      hJ_unit.ne_zero
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
  let g₁ := glOfDetIsUnit P₁ hP₁_unit; let g₂ := glOfDetIsUnit P₂ hP₂_unit
  let γ : UnitarySimilitude.U J := ⟨g₁⁻¹ * g₂, by
    rw [UnitarySimilitude.mem_U_iff]; have hinv : (g₁⁻¹).val * P₁ = 1 := Units.inv_mul g₁
    have hH : P₁ᴴ * ((g₁⁻¹).val)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hinv, Matrix.conjTranspose_one]
    change ((g₁⁻¹).val * P₂) * J * ((g₁⁻¹).val * P₂)ᴴ = J
    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P₂, ← Matrix.mul_assoc (P₂ * J), ← hP_cong]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (g₁⁻¹).val P₁, hinv, Matrix.one_mul, hH,
      Matrix.mul_one]⟩
  refine ⟨γ, fun r ↦ ?_⟩
  have hidx_map : ∀ a, b₁ (idx a) ᵥ* γ.1.val = b₂ (idx a) := fun a ↦ funext fun j ↦ by
    have hP₁g : P₁ * γ.1.val = P₂ := by
      change g₁.val * ((g₁⁻¹).val * g₂.val) = g₂.val
      rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
    simpa [P₁, P₂, Matrix.mul_apply, Matrix.vecMul, dotProduct] using congrFun (congrFun hP₁g a) j
  let d : Fin n → K := (b₁ r ᵥ* γ.1.val) - b₂ r
  have hd_orth : d ᵥ* (J * P₂ᴴ) = 0 := funext fun a ↦ by
    have hform : hermitianForm K J d (b₂ (idx a)) = 0 := by
      have h1 : hermitianForm K J (b₁ r ᵥ* γ.1.val) (b₂ (idx a)) =
          hermitianForm K J (b₂ r) (b₂ (idx a)) := by
        rw [← hidx_map a, hermitianForm_vecMul_unitary γ, hgram r (idx a), ← hidx_map a]
      dsimp only [d]; rw [sub_eq_add_neg, hermitianForm_add_left,
        show -(b₂ r) = (-1 : K) • b₂ r by ext i; simp, hermitianForm_smul_left, h1]; ring
    rw [show (d ᵥ* (J * P₂ᴴ)) a = hermitianForm K J d (b₂ (idx a)) by
      unfold hermitianForm; simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        change d i * (J i j * IsCMField.complexConj K (b₂ (idx a) j)) = _; ring, hform]; rfl
  let M : GL (Fin n) K := glOfDetIsUnit (J * P₂ᴴ) (by
    rw [Matrix.det_mul, Matrix.det_conjTranspose]
    exact hJ_unit.mul (hP₂_unit.map (IsCMField.complexConj K).toRingHom))
  have hmul := congrArg (· ᵥ* (M⁻¹).1) hd_orth
  rw [Matrix.zero_vecMul, Matrix.vecMul_vecMul, show (J * P₂ᴴ) * (M⁻¹).1 = 1 from Units.mul_inv M,
    Matrix.vecMul_one] at hmul
  exact sub_eq_zero.mp hmul

end ImaginaryQuadratic

/-! ### 4. Bounded Hermitian Lattices and Unconditional Hermite–Minkowski Finiteness -/
section BoundedHermitianLattices
variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
/-- Full-rank $\mathcal{O}_K$-lattice $L \subset K^n$ of covolume $\le D$ and denominator $m$. -/
@[expose] def IsBoundedHermitianLattice {n : ℕ} (J : Matrix (Fin n) (Fin n) K) (τ : K →+* ℂ)
    (m : ℕ) (D : ℝ) (L : Submodule (𝓞 K) (Fin n → K)) : Prop :=
  (∃ b : Fin (2 * n) → Fin n → K, Submodule.span ℤ (Set.range b) = L.restrictScalars ℤ ∧
    0 < (hermitianRealGram J τ b).det ∧ √((hermitianRealGram J τ b).det) ≤ D) ∧
  ∀ v ∈ L, ∀ w ∈ L, ∃ c : 𝓞 K, (m : K) * hermitianForm K J v w = algebraMap (𝓞 K) K c
/-- Type of bounded Hermitian $\mathcal{O}_K$-lattices in $(K^n, h_J)$. -/
@[expose] def BoundedHermitianLattice {n : ℕ} (J : Matrix (Fin n) (Fin n) K) (τ : K →+* ℂ)
    (m : ℕ) (D : ℝ) : Type _ :=
  {L : Submodule (𝓞 K) (Fin n → K) // IsBoundedHermitianLattice J τ m D L}
variable (K) in
/-- $\mathrm{U}(J)(K)$-isometry equivalence $L_1 \gamma = L_2$ on $\mathcal{O}_K$-lattices. -/
@[expose] def IsHermitianLatticeIsometric {n : ℕ} (J : Matrix (Fin n) (Fin n) K)
    (L₁ L₂ : Submodule (𝓞 K) (Fin n → K)) : Prop :=
  ∃ γ : UnitarySimilitude.U J,
    L₁.map ((unitaryRowLinearEquiv K J γ).toLinearMap.restrictScalars (𝓞 K)) = L₂
/-- `IsHermitianLatticeIsometric` is an equivalence relation. -/
theorem isHermitianLatticeIsometric_equivalence {n : ℕ} (J : Matrix (Fin n) (Fin n) K) :
    Equivalence (IsHermitianLatticeIsometric K J) where
  refl L := ⟨1, by ext v; simp⟩
  symm := fun ⟨γ, h⟩ ↦ ⟨γ⁻¹, h ▸ Submodule.ext fun v ↦ by
    simp only [Submodule.mem_map, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe,
      unitaryRowLinearEquiv_apply]
    exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, h⟩ ↦ by
        rw [Matrix.vecMul_vecMul, Subgroup.coe_inv, Units.mul_inv, Matrix.vecMul_one] at h
        rwa [← h],
      fun hv ↦ ⟨v ᵥ* γ.1.val, ⟨v, hv, rfl⟩, by
        rw [Matrix.vecMul_vecMul, Subgroup.coe_inv, Units.mul_inv, Matrix.vecMul_one]⟩⟩⟩
  trans := fun ⟨γ₁, h₁⟩ ⟨γ₂, h₂⟩ ↦ ⟨γ₁ * γ₂, by
    subst h₁ h₂; ext v
    simp only [Submodule.mem_map, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe,
      unitaryRowLinearEquiv_mul, exists_exists_and_eq_and]⟩
/-- `Setoid` on `BoundedHermitianLattice J τ m D` given by $\mathrm{U}(J)(K)$-isometry. -/
@[expose] def hermitianLatticeIsometrySetoid {n : ℕ} (J : Matrix (Fin n) (Fin n) K) (τ : K →+* ℂ)
    (m : ℕ) (D : ℝ) : Setoid (BoundedHermitianLattice J τ m D) :=
  ⟨fun L₁ L₂ ↦ IsHermitianLatticeIsometric K J L₁.1 L₂.1,
    ⟨fun L ↦ (isHermitianLatticeIsometric_equivalence J).refl L.1,
      fun h ↦ (isHermitianLatticeIsometric_equivalence J).symm h,
      fun h₁ h₂ ↦ (isHermitianLatticeIsometric_equivalence J).trans h₁ h₂⟩⟩
/-- Quotient of `BoundedHermitianLattice J τ m D` by $\mathrm{U}(J)(K)$-isometry. -/
@[expose] def HermitianLatticeIsometryClass {n : ℕ} (J : Matrix (Fin n) (Fin n) K) (τ : K →+* ℂ)
    (m : ℕ) (D : ℝ) : Type _ :=
  Quotient (hermitianLatticeIsometrySetoid J τ m D)
/-- **Uniform Hermite–Minkowski Reduced $\mathbb{Z}$-Basis for Bounded Hermitian Lattices**. -/
theorem exists_bounded_zbasis_of_boundedHermitianLattice (hdeg : Module.finrank ℚ K = 2)
    {n : ℕ} {J : Matrix (Fin n) (Fin n) K} {τ : K →+* ℂ} (hpos : (J.map τ).PosDef)
    {m : ℕ} (hm : 0 < m) {D : ℝ} (hD : 0 < D) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ L : BoundedHermitianLattice J τ m D,
        ∃ b : Fin (2 * n) → Fin n → K,
          Submodule.span ℤ (Set.range b) = L.1.restrictScalars ℤ ∧
          0 < (hermitianRealGram J τ b).det ∧
          ∀ r : Fin (2 * n), ‖τ (hermitianForm K J (b r) (b r))‖ ≤ B := by
  obtain ⟨B, hB0, hEucl⟩ :=
    exists_bounded_zbasis_euclidean (2 * n) (2 * m) (Nat.mul_pos zero_lt_two hm) D hD
  obtain ⟨_, Φ, _, hΦ_inj, hΦ_dot, hΦ_gram⟩ := exists_real_isometric_embed hpos
  refine ⟨B, hB0, fun L ↦ ?_⟩
  obtain ⟨⟨b₀, hb₀_span, hb₀_det, hb₀_cov⟩, hL_int⟩ := L.2
  have hM₀_sq : (hermitianRealGram J τ b₀).det = (Matrix.of (Φ ∘ b₀)).det ^ 2 := by
    rw [hΦ_gram b₀, Matrix.det_mul, Matrix.det_transpose, sq]
  have hM₀_ne : (Matrix.of (Φ ∘ b₀)).det ≠ 0 := fun h0 ↦ by
    rw [hM₀_sq, h0, zero_pow two_ne_zero] at hb₀_det; exact lt_irrefl 0 hb₀_det
  have hbi₀ := (Pi.basisFun ℝ (Fin (2 * n))).is_basis_iff_det.mpr <| by
    rw [Basis.det_apply, ← Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hM₀_ne
  let B₀ : Basis (Fin (2 * n)) ℝ (Fin (2 * n) → ℝ) := Basis.mk hbi₀.1 (le_of_eq hbi₀.2.symm)
  have hB₀_det : |(Matrix.of B₀).det| ≤ D := by
    rw [show Matrix.of B₀ = Matrix.of (Φ ∘ b₀) from Matrix.ext fun i j ↦ by simp [B₀],
      ← Real.sqrt_sq_eq_abs, ← hM₀_sq]; exact hb₀_cov
  have hB₀_span_map : Submodule.span ℤ (Set.range B₀) =
      (L.1.restrictScalars ℤ).map (Φ.restrictScalars ℤ) := by
    rw [← hb₀_span, Submodule.map_span, ← Set.range_comp]; congr 1; ext x; simp [B₀]
  have hB₀_int : ∀ x ∈ Submodule.span ℤ (Set.range B₀), ∀ y ∈ Submodule.span ℤ (Set.range B₀),
      ∃ k : ℤ, ((2 * m : ℕ) : ℝ) * (x ⬝ᵥ y) = (k : ℝ) := by
    intro x hx y hy; rw [hB₀_span_map] at hx hy
    obtain ⟨v, hv, rfl⟩ := hx; obtain ⟨w, hw, rfl⟩ := hy; obtain ⟨c, hc⟩ := hL_int v hv w hw
    obtain ⟨k, hk⟩ := exists_int_two_mul_re_of_mem_ringOfIntegers hdeg τ c
    refine ⟨k, ?_⟩; change ((2 * m : ℕ) : ℝ) * (Φ v ⬝ᵥ Φ w) = (k : ℝ)
    rw [← hk, hΦ_dot v w, Nat.cast_mul, Nat.cast_ofNat]
    have hre : (m : ℝ) * (τ (hermitianForm K J v w)).re = (τ (c : K)).re := by
      simpa using congrArg Complex.re (congrArg τ hc)
    linarith
  obtain ⟨B₁, hB₁_span, hB₁_le⟩ := hEucl B₀ hB₀_det hB₀_int
  have hlift : ∀ r, ∃ v ∈ L.1, Φ v = B₁ r := fun r ↦
    (SetLike.ext_iff.mp (hB₁_span.trans hB₀_span_map) (B₁ r)).mp (Submodule.subset_span ⟨r, rfl⟩)
  let b : Fin (2 * n) → Fin n → K := fun r ↦ (hlift r).choose
  refine ⟨b, le_antisymm (Submodule.span_le.mpr fun _ ⟨r, hr⟩ ↦ hr ▸ (hlift r).choose_spec.1)
    fun v hv ↦ ?_, ?_, fun r ↦ ?_⟩
  · have hrep := (B₁.mem_span_iff_repr_mem ℤ _).mp
      ((SetLike.ext_iff.mp (hB₁_span.trans hB₀_span_map) (Φ v)).mpr ⟨v, hv, rfl⟩)
    let coeff : Fin (2 * n) → ℤ := fun r ↦ (hrep r).choose
    rw [hΦ_inj (show Φ v = Φ (∑ r : Fin (2 * n), coeff r • b r) by
      rw [map_sum]; exact (B₁.sum_repr (Φ v)).symm.trans (Finset.sum_congr rfl fun r _ ↦ by
        rw [(hrep r).choose_spec.symm, ← (hlift r).choose_spec.2, eq_intCast,
          Int.cast_smul_eq_zsmul ℝ, map_zsmul]))]
    exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  · rw [hΦ_gram b, Matrix.det_mul, Matrix.det_transpose, ← sq,
      show Matrix.of (Φ ∘ b) = Matrix.of B₁ from Matrix.ext fun r j ↦ by
        change Φ (b r) j = B₁ r j; rw [(hlift r).choose_spec.2]]
    exact sq_pos_of_ne_zero (det_of_basis_ne_zero B₁)
  · rw [norm_map_hermitianForm_self_eq_re hpos, ← hΦ_dot, (hlift r).choose_spec.2]; exact hB₁_le r
/-- **Unconditional Hermite–Minkowski Finiteness of Hermitian Lattice Isometry Classes**. -/
theorem finite_hermitianLatticeIsometryClass (hdeg : Module.finrank ℚ K = 2)
    {n : ℕ} {J : Matrix (Fin n) (Fin n) K} {τ : K →+* ℂ} (hpos : (J.map τ).PosDef)
    {m : ℕ} (hm : 0 < m) {D : ℝ} (hD : 0 < D) :
    Finite (HermitianLatticeIsometryClass J τ m D) := by
  obtain ⟨B, hB0, hred⟩ := exists_bounded_zbasis_of_boundedHermitianLattice hdeg hpos hm hD
  let S : Set (𝓞 K) := {c : 𝓞 K | ‖τ (c : K)‖ ≤ (m : ℝ) * B}
  have _ : Finite S :=
    (finite_ringOfIntegers_norm_le_of_finrank_two hdeg τ ((m : ℝ) * B)).to_subtype
  have _ : Finite (Matrix (Fin (2 * n)) (Fin (2 * n)) S) := Pi.finite
  have hmem_red : ∀ (L : BoundedHermitianLattice J τ m D) r, (hred L).choose r ∈ L.1 := fun L r ↦
    (SetLike.ext_iff.mp (hred L).choose_spec.1 _).mp (Submodule.subset_span ⟨r, rfl⟩)
  let gramRep : HermitianLatticeIsometryClass J τ m D → Matrix (Fin (2 * n)) (Fin (2 * n)) S :=
    fun q ↦ let L := Quotient.out q; let b := (hred L).choose
      Matrix.of fun r s ↦ let hmem := L.2.2 (b r) (hmem_red L r) (b s) (hmem_red L s)
        ⟨hmem.choose, by
          change ‖τ (algebraMap (𝓞 K) K hmem.choose)‖ ≤ (m : ℝ) * B
          rw [← hmem.choose_spec, map_mul, map_natCast, norm_mul, Complex.norm_natCast]
          have hre : ∀ t, (τ (hermitianForm K J (b t) (b t))).re ≤ B := fun t ↦ by
            rw [← norm_map_hermitianForm_self_eq_re hpos]; exact (hred L).choose_spec.2.2 t
          exact mul_le_mul_of_nonneg_left
            ((norm_hermitianForm_le_sqrt_mul_sqrt hpos (b r) (b s)).trans
              ((mul_le_mul (Real.sqrt_le_sqrt (hre r)) (Real.sqrt_le_sqrt (hre s))
                (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hB0)))
            (Nat.cast_nonneg m)⟩
  refine Finite.of_injective gramRep fun q₁ q₂ heq ↦ ?_
  let L₁ := Quotient.out q₁; let L₂ := Quotient.out q₂
  let b₁ := (hred L₁).choose; let b₂ := (hred L₂).choose
  obtain ⟨γ, hγ⟩ := exists_unitary_vecMul_eq_of_hermitianForm_eq hdeg hpos (hred L₁).choose_spec.2.1
    fun r s ↦ mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm.ne') <|
      (L₁.2.2 (b₁ r) (hmem_red L₁ r) (b₁ s) (hmem_red L₁ s)).choose_spec.trans <|
        (congrArg (fun M : Matrix (Fin (2 * n)) (Fin (2 * n)) S ↦ ((M r s).1 : K)) heq).trans
          (L₂.2.2 (b₂ r) (hmem_red L₂ r) (b₂ s) (hmem_red L₂ s)).choose_spec.symm
  rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
  refine Quotient.sound ⟨γ, Submodule.ext fun v ↦ ?_⟩
  let fO := (unitaryRowLinearEquiv K J γ).toLinearMap.restrictScalars (𝓞 K)
  let fZ := (unitaryRowLinearEquiv K J γ).toLinearMap.restrictScalars ℤ
  have hZ : (L₁.1.map fO).restrictScalars ℤ = L₂.1.restrictScalars ℤ := by
    rw [show (L₁.1.map fO).restrictScalars ℤ = (L₁.1.restrictScalars ℤ).map fZ by
      ext x; simp [fO, fZ], ← (hred L₁).choose_spec.1, Submodule.map_span, ← Set.range_comp,
      ← (hred L₂).choose_spec.1]; congr 1; ext x; simp [fZ, hγ, b₂]
  exact SetLike.ext_iff.mp hZ v
/-- Totally positive-definite wrapper for `finite_hermitianLatticeIsometryClass`. -/
theorem finite_hermitianLatticeIsometryClass_of_isTotallyDefinite
    (hdeg : Module.finrank ℚ K = 2) {n : ℕ} {J : Matrix (Fin n) (Fin n) K}
    (hJ : IsTotallyDefiniteHermitianMatrix J) (τ : K →+* ℂ)
    {m : ℕ} (hm : 0 < m) {D : ℝ} (hD : 0 < D) :
    Finite (HermitianLatticeIsometryClass J τ m D) :=
  finite_hermitianLatticeIsometryClass hdeg (hJ.2.2.2 τ) hm hD
end BoundedHermitianLattices

/-! ### 5. Standard Lattice Non-Emptiness and Gaussian Rank-1 Class-Number-One Witness -/
section ConcreteWitnesses
/-- Standard full $\mathcal{O}_K$-lattice $\mathcal{O}_K^n \subset K^n$. -/
@[expose] def standardHermitianLattice (K : Type*) [Field K] (n : ℕ) :
    Submodule (𝓞 K) (Fin n → K) where
  carrier := {v : Fin n → K | ∀ i : Fin n, ∃ c : 𝓞 K, v i = algebraMap (𝓞 K) K c}
  zero_mem' _ := ⟨0, by simp⟩
  add_mem' hu hv i := let ⟨cu, hcu⟩ := hu i; let ⟨cv, hcv⟩ := hv i; ⟨cu + cv, by simp [hcu, hcv]⟩
  smul_mem' a _ hv i := let ⟨cv, hcv⟩ := hv i; ⟨a * cv, by simp [hcv, Algebra.smul_def]⟩
/-- Membership characterization for `standardHermitianLattice K n`. -/
theorem mem_standardHermitianLattice_iff (K : Type*) [Field K] {n : ℕ} (v : Fin n → K) :
    v ∈ standardHermitianLattice K n ↔ ∀ i : Fin n, ∃ c : 𝓞 K, v i = algebraMap (𝓞 K) K c :=
  Iff.rfl
/-- **Non-Emptiness**: $\mathcal{O}_K^n$ is a bounded Hermitian lattice for some $m, D > 0$. -/
theorem exists_standardHermitianLattice_mem_bounded {K : Type*} [Field K] [NumberField K]
    [IsCMField K] (hdeg : Module.finrank ℚ K = 2)
    {n : ℕ} {J : Matrix (Fin n) (Fin n) K} {τ : K →+* ℂ} (hpos : (J.map τ).PosDef) :
    ∃ (m : ℕ) (D : ℝ), 0 < m ∧ 0 < D ∧
      IsBoundedHermitianLattice J τ m D (standardHermitianLattice K n) := by
  let eO : Fin 2 ≃ Module.Free.ChooseBasisIndex ℤ (𝓞 K) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, ← Module.finrank_eq_card_chooseBasisIndex,
      NumberField.RingOfIntegers.rank, hdeg])
  let e : Fin (2 * n) ≃ Fin n × Fin 2 := (finCongr (mul_comm 2 n)).trans finProdFinEquiv.symm
  let ω : Fin 2 → K := fun t ↦ NumberField.integralBasis K (eO t)
  let b : Fin (2 * n) → Fin n → K := fun r ↦ Pi.single (e r).1 (ω (e r).2)
  have hb_span : Submodule.span ℤ (Set.range b) =
      (standardHermitianLattice K n).restrictScalars ℤ :=
    le_antisymm (Submodule.span_le.mpr fun _ ⟨r, hr⟩ i ↦ hr ▸ by
      by_cases hi : i = (e r).1
      · subst hi; exact ⟨NumberField.RingOfIntegers.basis K (eO (e r).2), by
          simp [b, ω, NumberField.integralBasis_apply]⟩
      · exact ⟨0, by simp [b, Pi.single_eq_of_ne hi]⟩) fun v hv ↦ by
    rw [(Finset.univ_sum_single v).symm]; refine Submodule.sum_mem _ fun i _ ↦ ?_
    obtain ⟨c, hc⟩ := hv i
    have hrep := ((NumberField.integralBasis K).mem_span_iff_repr_mem ℤ _).mp
      (by rw [NumberField.mem_span_integralBasis]; exact ⟨c, hc.symm⟩)
    let coeff : Fin 2 → ℤ := fun t ↦ (hrep (eO t)).choose
    rw [show Pi.single i (v i) = ∑ t : Fin 2, coeff t • b (e.symm (i, t)) by
      have hvi : v i = ∑ t : Fin 2, coeff t • ω t :=
        ((NumberField.integralBasis K).sum_repr (v i)).symm.trans <|
          (Equiv.sum_comp eO _).symm.trans (Finset.sum_congr rfl fun t _ ↦ by
            rw [(hrep (eO t)).choose_spec.symm, eq_intCast, Int.cast_smul_eq_zsmul ℚ])
      ext k; rw [Finset.sum_apply]; by_cases hki : k = i
      · subst hki; rw [Pi.single_eq_same, hvi]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [b]
      · rw [Pi.single_eq_of_ne hki]
        exact (Finset.sum_eq_zero fun _ _ ↦ by simp [b, Pi.single_eq_of_ne hki]).symm]
    exact Submodule.sum_mem _ fun _ _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  obtain ⟨Φℂ, Φ, hΦ_eq, _, _, hΦ_gram⟩ := exists_real_isometric_embed hpos
  have hω_R : LinearIndependent ℝ (fun t : Fin 2 ↦ τ (ω t)) := by
    have ⟨α, hα⟩ : ∃ α : K, (τ α).im ≠ 0 := by
      by_contra hall; push Not at hall
      exact NumberField.IsTotallyComplex.complexEmbedding_not_isReal τ
        (NumberField.ComplexEmbedding.isReal_iff.mpr (RingHom.ext fun x ↦
          Complex.ext (by simp) (by simp [hall x])))
    have hmem : ∀ x : K, τ x ∈ Submodule.span ℝ (Set.range (fun t : Fin 2 ↦ τ (ω t))) := fun x ↦ by
      rw [((NumberField.integralBasis K).sum_repr x).symm.trans (Equiv.sum_comp eO _).symm, map_sum]
      exact Submodule.sum_mem _ fun t _ ↦ by
        rw [Rat.smul_def, map_mul, map_ratCast, ← Complex.ofReal_ratCast, ← Complex.real_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
    exact linearIndependent_of_top_le_span_of_card_eq_finrank (fun z _ ↦ by
      rw [show z = (z.re - z.im * (τ α).re / (τ α).im) • τ 1 + (z.im / (τ α).im) • τ α by
        rw [map_one]; exact Complex.ext (by simp [Complex.real_smul]; field_simp [hα]; ring)
          (by simp [Complex.real_smul]; field_simp [hα])]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hmem 1)) (Submodule.smul_mem _ _ (hmem α)))
      (by rw [Fintype.card_fin, Complex.finrank_real_complex])
  have hb_det_pos : 0 < (hermitianRealGram J τ b).det := by
    have hb_R : LinearIndependent ℝ (Φ ∘ b) := by
      rw [show Φ ∘ b = Φℂ ∘ (fun r ↦ τ ∘ b r) from funext fun r ↦ hΦ_eq (b r)]
      refine (Φℂ.toLinearMap.linearIndependent_iff (LinearEquiv.ker Φℂ)).mpr
        (Fintype.linearIndependent_iff.mpr fun g hg r ↦ ?_)
      have hcoord := congrFun hg (e r).1
      rw [Finset.sum_apply, Pi.zero_apply, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type,
        Finset.sum_eq_single (e r).1 (fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [b, Function.comp_apply, Pi.single_eq_of_ne (Ne.symm ha)])
          (fun h ↦ absurd (Finset.mem_univ _) h)] at hcoord
      simpa using Fintype.linearIndependent_iff.mp hω_R (fun t ↦ g (e.symm ((e r).1, t)))
        (by simpa [b, Function.comp_apply] using hcoord) (e r).2
    rw [hΦ_gram b, Matrix.det_mul, Matrix.det_transpose, ← sq]
    have hbi := (Pi.basisFun ℝ (Fin (2 * n))).is_basis_iff_det.mp
      ⟨hb_R, Submodule.eq_top_of_finrank_eq
        (by rw [finrank_span_eq_card hb_R, Fintype.card_fin, Module.finrank_fin_fun])⟩
    rw [Basis.det_apply, ← Matrix.det_transpose] at hbi; exact sq_pos_of_ne_zero hbi.ne_zero
  have hent : ∀ p : Fin n × Fin n, ∃ m : ℕ, 0 < m ∧ ∃ c : 𝓞 K,
      (m : K) * J p.1 p.2 = algebraMap (𝓞 K) K c := fun p ↦ by
    obtain ⟨a, d, hd, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (J p.1 p.2)
    let d' : 𝓞 K := d * IsCMField.ringOfIntegersComplexConj K d
    have hd' : (d' : K) = (d : K) * IsCMField.complexConj K (d : K) := rfl
    obtain ⟨k, hk⟩ := exists_int_of_complexConj_eq_self hdeg d' (by
      rw [hd', map_mul, IsCMField.complexConj_apply_apply, mul_comm])
    have hdK_ne : (d : K) ≠ 0 := (map_ne_zero_iff (algebraMap (𝓞 K) K)
      (IsFractionRing.injective (𝓞 K) K)).mpr (nonZeroDivisors.ne_zero hd)
    have hk_pos : 0 < k := by
      have hre := (re_embedding_cmNormReal_pos τ hdK_ne).1
      rw [show (cmNormReal (d : K) : K) = (k : K) from (coe_cmNormReal _).trans hk,
        map_intCast, Complex.intCast_re] at hre; exact_mod_cast hre
    refine ⟨k.toNat, by omega, a * IsCMField.ringOfIntegersComplexConj K d, ?_⟩
    rw [show ((k.toNat : ℕ) : K) = (d : K) * IsCMField.complexConj K (d : K) by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hk_pos.le, ← hk]; rfl, ← hab]
    change ((d : K) * IsCMField.complexConj K (d : K)) * ((a : K) / (d : K)) = _
    field_simp [hdK_ne]; rw [map_mul, mul_comm]; rfl
  let m : ℕ := ∏ p : Fin n × Fin n, (hent p).choose
  have hmJ : ∀ i j, ∃ c : 𝓞 K, (m : K) * J i j = algebraMap (𝓞 K) K c := fun i j ↦ by
    obtain ⟨c, hc⟩ := (hent (i, j)).choose_spec.2
    obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem (fun p ↦ (hent p).choose) (Finset.mem_univ (i, j))
    exact ⟨(t : 𝓞 K) * c, by
      change (m : K) * J i j = (t : K) * (c : K)
      rw [show (m : K) = ((hent (i, j)).choose : K) * (t : K) by exact_mod_cast ht,
        mul_comm ((hent (i, j)).choose : K), mul_assoc, hc]⟩
  refine ⟨m, √((hermitianRealGram J τ b).det), Finset.prod_pos fun p _ ↦ (hent p).choose_spec.1,
    Real.sqrt_pos.mpr hb_det_pos, ⟨b, hb_span, hb_det_pos, le_rfl⟩, fun v hv w hw ↦ ?_⟩
  choose cv hcv using hv; choose cw hcw using hw; choose cJ hcJ using hmJ
  refine ⟨∑ i, ∑ j, cv i * cJ i j * IsCMField.ringOfIntegersComplexConj K (cw j), ?_⟩
  unfold hermitianForm; simp only [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hcv i, hcw j, map_mul, map_mul]
  change (m : K) * ((cv i : K) * J i j * IsCMField.complexConj K (cw j : K)) =
    (cv i : K) * (cJ i j : K) * IsCMField.complexConj K (cw j : K)
  linear_combination (cv i : K) * IsCMField.complexConj K (cw j : K) * hcJ i j
private lemma totient_four : Nat.totient 4 = 2 := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.totient_prime_pow Nat.prime_two (by norm_num)]; norm_num
private lemma finrank_cyclotomicField_four : Module.finrank ℚ (CyclotomicField 4 ℚ) = 2 := by
  have _ : NeZero (4 : ℚ) := ⟨by norm_num⟩
  have _ : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  rw [IsCyclotomicExtension.finrank (n := 4) (CyclotomicField 4 ℚ)
    (Polynomial.cyclotomic.irreducible_rat (by norm_num)), totient_four]
/-- **Gaussian Integers PID**: $\mathcal{O}_{\mathbb{Q}(i)}$ is a principal ideal domain. -/
theorem isPrincipalIdealRing_cyclotomicField_four :
    IsPrincipalIdealRing (𝓞 (CyclotomicField 4 ℚ)) := by
  have _ : NeZero (4 : ℚ) := ⟨by norm_num⟩; have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : IsCyclotomicExtension {2 ^ 2} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  have _ : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt
  rw [show NumberField.discr (CyclotomicField 4 ℚ) = -4 by
      rw [IsCyclotomicExtension.Rat.discr_prime_pow 2 2 (CyclotomicField 4 ℚ),
        show (2 ^ 2 : ℕ) = 4 by norm_num, totient_four]; norm_num,
    finrank_cyclotomicField_four, IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 4,
    totient_four]
  simp only [abs_neg, Int.cast_abs, Int.cast_ofNat, Nat.factorial_two]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three; nlinarith
private lemma gaussianRat_rankOne_aux (K : Type*) [Field K] [NumberField K] [IsCMField K]
    [IsCyclotomicExtension {2 ^ 2} ℚ K] [IsPrincipalIdealRing (𝓞 K)]
    (hdeg : Module.finrank ℚ K = 2) :
    let J : Matrix (Fin 1) (Fin 1) K := 1
    IsTotallyDefiniteHermitianMatrix J ∧
    ∀ τ : K →+* ℂ, IsBoundedHermitianLattice J τ 1 1 (standardHermitianLattice K 1) ∧
      (∀ L : BoundedHermitianLattice J τ 1 1,
        IsHermitianLatticeIsometric K J (standardHermitianLattice K 1) L.1) ∧
      Nat.card (HermitianLatticeIsometryClass J τ 1 1) = 1 := by
  extract_lets J; have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hJ_td : IsTotallyDefiniteHermitianMatrix J := ⟨le_rfl, Matrix.conjTranspose_one, by simp [J],
    fun τ ↦ by
      rw [show J.map τ = Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℂ)) from
        Matrix.ext fun i j ↦ by fin_cases i; fin_cases j; simp [J]]
      exact Matrix.PosDef.diagonal fun _ ↦ zero_lt_one⟩
  refine ⟨hJ_td, fun τ ↦ ?_⟩
  let ζ : K := IsCyclotomicExtension.zeta 4 ℚ K
  have hζ : IsPrimitiveRoot ζ (2 ^ 2) := IsCyclotomicExtension.zeta_spec 4 ℚ K
  have hτζ_sq : (τ ζ) ^ 2 = -1 := by
    have hne : ζ ^ 2 ≠ 1 := fun h ↦ by have := hζ.dvd_of_pow_eq_one 2 h; norm_num at this
    rw [← map_pow, (mul_eq_zero.mp (by linear_combination hζ.pow_eq_one :
      (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = 0)).elim (fun h ↦ absurd (sub_eq_zero.mp h) hne)
      eq_neg_of_add_eq_zero_left, map_neg, map_one]
  have hτζ_re : (τ ζ).re = 0 := by
    have him := congrArg Complex.im hτζ_sq; have hre := congrArg Complex.re hτζ_sq
    simp only [sq, Complex.mul_im, Complex.mul_re, Complex.neg_im, Complex.one_im, neg_zero,
      Complex.neg_re, Complex.one_re] at him hre; nlinarith
  have hτζ_norm : ‖τ ζ‖ = 1 := by
    have h1 := congrArg norm hτζ_sq; rw [norm_pow, norm_neg, norm_one] at h1
    nlinarith [norm_nonneg (τ ζ)]
  let pb := hζ.integralPowerBasisOfPrimePow
  let bO : Basis (Fin 2) ℤ (𝓞 K) := pb.basis.reindex (finCongr (by
    dsimp only [pb]; rw [IsPrimitiveRoot.integralPowerBasisOfPrimePow_dim,
      show (2 ^ 2 : ℕ) = 4 by norm_num, totient_four]))
  have hgram_alpha : ∀ α : K,
      (hermitianRealGram J τ ![fun _ ↦ α, fun _ ↦ ζ * α]).det = ‖τ α‖ ^ 4 := fun α ↦ by
    rw [Matrix.det_fin_two]
    have hmul : ∀ z : ℂ, (z * (τ α * conj (τ α))).re = z.re * ‖τ α‖ ^ 2 := fun z ↦ by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm, Complex.re_ofReal_mul, mul_comm]
    simp only [hermitianRealGram, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      hermitianForm, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, J,
      Matrix.one_apply_eq, mul_one, map_mul, IsCMField.complexEmbedding_complexConj]
    rw [show τ ζ * τ α * (conj (τ ζ) * conj (τ α)) = (τ ζ * conj (τ ζ)) * (τ α * conj (τ α)) by
        ring, show τ α * (conj (τ ζ) * conj (τ α)) = conj (τ ζ) * (τ α * conj (τ α)) by ring,
      show τ ζ * τ α * conj (τ α) = τ ζ * (τ α * conj (τ α)) by ring, hmul, hmul, hmul,
      Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re, Complex.ofReal_re, hτζ_norm, one_pow, Complex.conj_re, hτζ_re]; ring
  have hspan_alpha : ∀ α : K,
      Submodule.span ℤ (Set.range (![fun _ : Fin 1 ↦ α, fun _ : Fin 1 ↦ ζ * α])) =
        (Submodule.span (𝓞 K) {fun _ : Fin 1 ↦ α}).restrictScalars ℤ := fun α ↦
    le_antisymm (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ by
      fin_cases i
      · exact Submodule.subset_span rfl
      · exact Submodule.smul_mem _ hζ.toInteger (Submodule.subset_span rfl)) fun v hv ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
      have hc : c = bO.repr c 0 • bO 0 + bO.repr c 1 • bO 1 := by
        simpa [Fin.sum_univ_two] using (bO.sum_repr c).symm
      rw [show c • (fun _ : Fin 1 ↦ α) =
          bO.repr c 0 • (fun _ : Fin 1 ↦ α) + bO.repr c 1 • (fun _ : Fin 1 ↦ ζ * α) from
        funext fun _ ↦ by
          have hb0 : (bO 0 : K) = 1 := by simp [bO, pb, PowerBasis.coe_basis]
          have hb1 : (bO 1 : K) = ζ := by
            simp [bO, pb, PowerBasis.coe_basis, IsPrimitiveRoot.integralPowerBasisOfPrimePow_gen]
            rfl
          have hck : (c : K) = (bO.repr c 0 : K) + (bO.repr c 1 : K) * ζ := by
            simpa [hb0, hb1, Algebra.smul_def] using congrArg (algebraMap (𝓞 K) K) hc
          change (c : K) * α = (bO.repr c 0 : ℤ) • α + (bO.repr c 1 : ℤ) • (ζ * α)
          rw [hck, zsmul_eq_mul, zsmul_eq_mul]; ring]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have hstd_eq : standardHermitianLattice K 1 = Submodule.span (𝓞 K) {fun _ : Fin 1 ↦ (1 : K)} := by
    ext v; rw [mem_standardHermitianLattice_iff, Submodule.mem_span_singleton]
    exact ⟨fun h ↦ let ⟨c, hc⟩ := h 0;
        ⟨c, funext fun i ↦ by fin_cases i; simp [hc, Algebra.smul_def]⟩,
      fun ⟨c, hc⟩ i ↦ ⟨c, by rw [← hc]; simp [Algebra.smul_def]⟩⟩
  have hstd_bdd : IsBoundedHermitianLattice J τ 1 1 (standardHermitianLattice K 1) :=
    ⟨⟨![fun _ ↦ (1 : K), fun _ ↦ ζ * 1], hstd_eq.symm ▸ hspan_alpha 1,
      by rw [hgram_alpha 1, map_one, norm_one, one_pow]; norm_num,
      by rw [hgram_alpha 1, map_one, norm_one, one_pow, Real.sqrt_one]⟩,
      fun v hv w hw ↦ let ⟨cv, hcv⟩ := hv 0; let ⟨cw, hcw⟩ := hw 0;
        ⟨cv * IsCMField.ringOfIntegersComplexConj K cw, by simp [hermitianForm, J, hcv, hcw]⟩⟩
  have hall_isom : ∀ L : BoundedHermitianLattice J τ 1 1,
      IsHermitianLatticeIsometric K J (standardHermitianLattice K 1) L.1 := fun L ↦ by
    obtain ⟨⟨b, hb_span, hb_det, hb_cov⟩, hL_int⟩ := L.2
    obtain ⟨a₀, d₁, hd₁, hb0⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (b 0 0)
    obtain ⟨a₁, d₂, hd₂, hb1⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (b 1 0)
    have hd₁K : (d₁ : K) ≠ 0 := (map_ne_zero_iff (algebraMap (𝓞 K) K)
      (IsFractionRing.injective (𝓞 K) K)).mpr (nonZeroDivisors.ne_zero hd₁)
    have hd₂K : (d₂ : K) ≠ 0 := (map_ne_zero_iff (algebraMap (𝓞 K) K)
      (IsFractionRing.injective (𝓞 K) K)).mpr (nonZeroDivisors.ne_zero hd₂)
    let d₀ : 𝓞 K := d₁ * d₂
    have hd₀K_ne : (d₀ : K) ≠ 0 := by dsimp only [d₀]; push_cast; exact mul_ne_zero hd₁K hd₂K
    have hclear : ∀ v ∈ L.1, ∃ a : 𝓞 K, (d₀ : K) * v 0 = (a : K) := fun v hv ↦
      Submodule.span_induction (fun _ ⟨r, hr⟩ ↦ hr ▸ by
        fin_cases r
        · exact ⟨a₀ * d₂, by
            change (d₁ : K) * (d₂ : K) * b 0 0 = (a₀ : K) * (d₂ : K); rw [← hb0]; field_simp [hd₁K]⟩
        · exact ⟨d₁ * a₁, by
            change (d₁ : K) * (d₂ : K) * b 1 0 = (d₁ : K) * (a₁ : K)
            rw [← hb1]; field_simp [hd₂K]⟩)
        ⟨0, by simp⟩ (fun _ _ _ _ ⟨ax, hax⟩ ⟨ay, hay⟩ ↦ ⟨ax + ay, by simp [mul_add, hax, hay]⟩)
        (fun k x _ ⟨ax, hax⟩ ↦ ⟨k • ax, by
          change (d₀ : K) * (k • x 0) = algebraMap (𝓞 K) K (k • ax)
          rw [map_zsmul, zsmul_eq_mul, zsmul_eq_mul]; linear_combination (k : K) * hax⟩)
        ((SetLike.ext_iff.mp hb_span v).mpr hv)
    let φ : 𝓞 K →ₗ[𝓞 K] (Fin 1 → K) :=
      { toFun := fun a _ ↦ (a : K) / (d₀ : K)
        map_add' := fun a c ↦ funext fun _ ↦ by simp only [Pi.add_apply, map_add, add_div]
        map_smul' := fun r a ↦ funext fun _ ↦ by simp [Algebra.smul_def, mul_div_assoc] }
    obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal (L.1.comap φ); let α : K := (g : K) / (d₀ : K)
    have hL_eq : L.1 = Submodule.span (𝓞 K) {fun _ : Fin 1 ↦ α} := Submodule.ext fun v ↦ by
      rw [Submodule.mem_span_singleton]
      refine ⟨fun hv ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ L.1.smul_mem c
        ((SetLike.ext_iff.mp hg g).mpr (Ideal.subset_span rfl))⟩
      obtain ⟨a, ha⟩ := hclear v hv
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp <| (SetLike.ext_iff.mp hg a).mp <| by
        change (fun _ : Fin 1 ↦ (a : K) / (d₀ : K)) ∈ L.1
        rwa [show (fun _ : Fin 1 ↦ (a : K) / (d₀ : K)) = v from funext fun i ↦ by
          fin_cases i; dsimp only; rw [← ha, mul_div_cancel_left₀ _ hd₀K_ne]; rfl]
      exact ⟨c, funext fun i ↦ by
        fin_cases i; change (c : K) * ((g : K) / (d₀ : K)) = v 0
        field_simp [hd₀K_ne]; linear_combination -(by simpa [map_mul] using ha :
          (d₀ : K) * v 0 = (g : K) * (c : K))⟩
    have hα_ne : α ≠ 0 := fun h0 ↦ by
      have hb0' : b 0 = 0 := by
        have hm := (SetLike.ext_iff.mp hb_span (b 0)).mp (Submodule.subset_span ⟨0, rfl⟩)
        rw [hL_eq, show (fun _ : Fin 1 ↦ α) = 0 from funext fun _ ↦ h0,
          Submodule.span_zero_singleton] at hm; simpa using hm
      have : (hermitianRealGram J τ b).det = 0 := by
        rw [Matrix.det_fin_two]; simp [hermitianRealGram, hb0', hermitianForm]
      linarith
    have hτα_pos : 0 < ‖τ α‖ := norm_pos_iff.mpr ((map_ne_zero_iff τ τ.injective).mpr hα_ne)
    obtain ⟨cα, hcα⟩ := hL_int _ (hL_eq ▸ Submodule.subset_span rfl) _
      (hL_eq ▸ Submodule.subset_span rfl)
    have hnorm_ge : (1 : ℝ) ≤ ‖τ α‖ ^ 2 := by
      have h1 : (cα : K) = α * IsCMField.complexConj K α := by
        simpa [hermitianForm, J] using hcα.symm
      obtain ⟨k, hk⟩ := exists_int_of_complexConj_eq_self hdeg cα (by
        rw [h1, map_mul, IsCMField.complexConj_apply_apply, mul_comm])
      have hk_eq : (k : ℝ) = ‖τ α‖ ^ 2 := by
        have h2 := congrArg Complex.re (congrArg τ (hk.symm.trans h1))
        rw [map_intCast, map_mul, IsCMField.complexEmbedding_complexConj, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Complex.ofReal_re, Complex.intCast_re] at h2; exact h2
      have hk_pos : (0 : ℤ) < k := by
        exact_mod_cast (show (0 : ℝ) < k by rw [hk_eq]; exact sq_pos_of_pos hτα_pos)
      rw [← hk_eq]; exact_mod_cast hk_pos
    have hdet_eq := det_hermitianRealGram_eq_of_span_eq (hJ_td.2.2.2 τ)
      (by rw [hspan_alpha α, ← hL_eq, hb_span]) (by rw [hgram_alpha α]; exact pow_pos hτα_pos 4)
      hb_det
    have hnorm_one : ‖τ α‖ ^ 2 = 1 := le_antisymm (by
      rwa [← show √((hermitianRealGram J τ b).det) = ‖τ α‖ ^ 2 by
        rw [← hdet_eq, hgram_alpha α, show ‖τ α‖ ^ 4 = (‖τ α‖ ^ 2) ^ 2 by ring,
          Real.sqrt_sq (sq_nonneg _)]]) hnorm_ge
    let M : Matrix (Fin 1) (Fin 1) K := Matrix.of fun _ _ ↦ α
    refine ⟨⟨glOfDetIsUnit M (by rw [Matrix.det_fin_one]; exact isUnit_iff_ne_zero.mpr hα_ne), by
      rw [UnitarySimilitude.mem_U_iff]; ext i j; fin_cases i; fin_cases j
      change (M * (1 : Matrix (Fin 1) (Fin 1) K) * Mᴴ) 0 0 = 1
      simp only [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, mul_one, Matrix.of_apply]
      exact τ.injective (by
        change τ (α * IsCMField.complexConj K α) = τ 1
        rw [map_mul, map_one, IsCMField.complexEmbedding_complexConj, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, hnorm_one, Complex.ofReal_one])⟩, ?_⟩
    rw [hstd_eq, hL_eq, Submodule.map_span, Set.image_singleton]; congr 2; ext i; fin_cases i
    change ((fun _ : Fin 1 ↦ (1 : K)) ᵥ* M) 0 = α; simp [M, Matrix.vecMul, dotProduct]
  refine ⟨hstd_bdd, hall_isom, ?_⟩
  let _ : Unique (HermitianLatticeIsometryClass J τ 1 1) :=
    ⟨⟨Quotient.mk _ ⟨standardHermitianLattice K 1, hstd_bdd⟩⟩, fun q ↦ by
      obtain ⟨L, rfl⟩ := Quotient.exists_rep q
      exact Quotient.sound ((isHermitianLatticeIsometric_equivalence J).symm (hall_isom L))⟩
  exact Nat.card_unique
/-- **Concrete Gaussian Rank-1 Witness**: over $\mathbb{Q}(i)$ with $J = I_1$, every unimodular
rank-$1$ Hermitian $\mathbb{Z}[i]$-lattice is isometric to $\mathbb{Z}[i]$ (class number $1$). -/
theorem gaussianRat_unimodular_rankOne_classNumber_eq_one :
    let _ : IsCMField (CyclotomicField 4 ℚ) :=
      have _ : NeZero (4 : ℚ) := ⟨by norm_num⟩
      let _ : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
        CyclotomicField.isCyclotomicExtension 4 ℚ
      IsCyclotomicExtension.Rat.isCMField (CyclotomicField 4 ℚ) (S := {4})
        ⟨4, Set.mem_singleton 4, by omega⟩
    let J : Matrix (Fin 1) (Fin 1) (CyclotomicField 4 ℚ) := 1
    IsTotallyDefiniteHermitianMatrix J ∧
    ∀ τ : CyclotomicField 4 ℚ →+* ℂ,
      IsBoundedHermitianLattice J τ 1 1 (standardHermitianLattice (CyclotomicField 4 ℚ) 1) ∧
      (∀ L : BoundedHermitianLattice J τ 1 1,
        IsHermitianLatticeIsometric (CyclotomicField 4 ℚ) J
          (standardHermitianLattice (CyclotomicField 4 ℚ) 1) L.1) ∧
      Nat.card (HermitianLatticeIsometryClass J τ 1 1) = 1 := by
  extract_lets instCM J; let _ : IsCMField (CyclotomicField 4 ℚ) := instCM
  have _ : IsCyclotomicExtension {2 ^ 2} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  have _ : IsPrincipalIdealRing (𝓞 (CyclotomicField 4 ℚ)) :=
    isPrincipalIdealRing_cyclotomicField_four
  exact gaussianRat_rankOne_aux (CyclotomicField 4 ℚ) finrank_cyclotomicField_four
end ConcreteWitnesses

/-! ### 6. Explicit Polynomial Upper Bounds on Weyl Dimension and Degree Sharpness -/
section WeylDimensionBounds
/-- Weight spread $d_0 - d_{n - 1} \in \mathbb{N}$ of a dominant weight $d$ of $\mathrm{U}(n)$. -/
@[expose] def weightSpread {n : ℕ} (d : TauCeti.DominantWeight n) : ℕ :=
  if h : 0 < n then (d.1 ⟨0, h⟩ - d.1 ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩).toNat else 0
/-- Exact integer identity for `weightSpread` when $n > 0$. -/
theorem weightSpread_cast_int {n : ℕ} (h : 0 < n) (d : TauCeti.DominantWeight n) :
    (weightSpread d : ℤ) = d.1 ⟨0, h⟩ - d.1 ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩ := by
  unfold weightSpread; rw [dite_eq_left h]
  exact Int.toNat_of_nonneg (sub_nonneg.mpr (d.antitone (Nat.zero_le _)))
/-- Every pairwise difference $d_i - d_j$ is bounded above by `weightSpread d`. -/
theorem sub_le_weightSpread {n : ℕ} (d : TauCeti.DominantWeight n) (i j : Fin n) :
    d.1 i - d.1 j ≤ (weightSpread d : ℤ) := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.2; rw [weightSpread_cast_int hn d]
  have hi : d.1 i ≤ d.1 ⟨0, hn⟩ := d.antitone (Nat.zero_le i.1)
  have hj : d.1 ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ d.1 j :=
    d.antitone (show j.1 ≤ n - 1 by have := j.2; omega)
  linarith
/-- The zero weight has spread $0$. -/
@[simp] theorem weightSpread_zero (n : ℕ) : weightSpread (0 : TauCeti.DominantWeight n) = 0 := by
  unfold weightSpread; split_ifs <;> simp
/-- Determinant shifts preserve `weightSpread`. -/
@[simp] theorem weightSpread_shift {n : ℕ} (d : TauCeti.DominantWeight n) (c : ℤ) :
    weightSpread (d.shift c) = weightSpread d := by
  unfold weightSpread; split_ifs <;> simp [TauCeti.DominantWeight.shift_apply]
/-- Contragredient duality preserves `weightSpread`. -/
@[simp] theorem weightSpread_dual {n : ℕ} (d : TauCeti.DominantWeight n) :
    weightSpread d.dual = weightSpread d := by
  unfold weightSpread; split_ifs with h
  · congr 1; simp only [TauCeti.DominantWeight.dual_apply]
    rw [show Fin.rev (⟨0, h⟩ : Fin n) = ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩ from
        Fin.ext (by simp [Fin.val_rev]),
      show Fin.rev (⟨n - 1, Nat.sub_lt h Nat.one_pos⟩ : Fin n) = ⟨0, h⟩ from
        Fin.ext (by simp [Fin.val_rev]; omega)]; ring
  · rfl
/-- Total number of strictly ordered pairs $0 \le i < j < n$ equals $\binom{n}{2}$. -/
theorem sum_card_Ioi_fin (n : ℕ) : (∑ i : Fin n, (Finset.Ioi i).card) = n.choose 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    have h0 : (Finset.Ioi (0 : Fin (m + 1))).card = m := by
      rw [show Finset.Ioi (0 : Fin (m + 1)) = Finset.univ.erase 0 from Finset.ext fun j ↦ by
        simp only [Finset.mem_Ioi, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne (Fin.zero_le j) h.symm⟩,
        Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]; omega
    have hsucc : ∀ i : Fin m, (Finset.Ioi i.succ).card = (Finset.Ioi i).card := fun i ↦ by
      rw [← Finset.card_map ⟨Fin.succ, Fin.succ_injective m⟩]; congr 1; ext j
      simp only [Finset.mem_Ioi, Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun hj ↦ ⟨j.pred (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hj)),
        Fin.succ_lt_succ_iff.mp (by simpa using hj), by simp⟩,
        fun ⟨k, hk, hkj⟩ ↦ hkj ▸ Fin.succ_lt_succ_iff.mpr hk⟩
    simp_rw [hsucc]; rw [h0, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
private lemma weyl_num_nn {n : ℕ} (d : TauCeti.DominantWeight n) (i : Fin n) {j : Fin n}
    (hj : j ∈ Finset.Ioi i) : 0 ≤ (d.1 i : ℚ) - (d.1 j : ℚ) + ((j.1 : ℚ) - (i.1 : ℚ)) := by
  have hij : i < j := Finset.mem_Ioi.mp hj
  have h1 : (d.1 j : ℚ) ≤ (d.1 i : ℚ) := Int.cast_le.mpr (d.antitone hij.le)
  have h2 : (i.1 : ℚ) < (j.1 : ℚ) := Nat.cast_lt.mpr hij; linarith
/-- **Polynomial Upper Bound**: $\dim V_d \le (\mathrm{weightSpread}(d) + 1)^{\binom{n}{2}}$. -/
theorem weylDimension_le_spread_add_one_pow {n : ℕ} (d : TauCeti.DominantWeight n) :
    TauCeti.weylDimension d ≤ (weightSpread d + 1) ^ (n.choose 2) := by
  have hnn : ∀ i : Fin n, ∀ j ∈ Finset.Ioi i,
      0 ≤ ((d.1 i : ℚ) - (d.1 j : ℚ) + ((j.1 : ℚ) - (i.1 : ℚ))) / ((j.1 : ℚ) - (i.1 : ℚ)) :=
    fun i j hj ↦ div_nonneg (weyl_num_nn d i hj) (by
      have hij : i < j := Finset.mem_Ioi.mp hj
      have : (i.1 : ℚ) < (j.1 : ℚ) := Nat.cast_lt.mpr hij; linarith)
  exact_mod_cast (show (TauCeti.weylDimension d : ℚ) ≤ (((weightSpread d + 1) ^ (n.choose 2) : ℕ)
      : ℚ) by
    rw [TauCeti.weylDimension_eq_prod_prod_div]
    have hle : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        ((d.1 i : ℚ) - (d.1 j : ℚ) + ((j.1 : ℚ) - (i.1 : ℚ))) / ((j.1 : ℚ) - (i.1 : ℚ))) ≤
        ∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, ((weightSpread d + 1 : ℕ) : ℚ) :=
      Finset.prod_le_prod₀ (fun i _ ↦ Finset.prod_nonneg (hnn i)) fun i _ ↦
        Finset.prod_le_prod₀ (hnn i) fun j hj ↦ by
          have hij : i < j := Finset.mem_Ioi.mp hj
          have hden : (1 : ℚ) ≤ (j.1 : ℚ) - (i.1 : ℚ) := by
            have h : ((i.1 + 1 : ℕ) : ℚ) ≤ (j.1 : ℚ) := Nat.cast_le.mpr hij; push_cast at h
            linarith
          have hdiff : (d.1 i : ℚ) - (d.1 j : ℚ) ≤ (weightSpread d : ℚ) := by
            exact_mod_cast sub_le_weightSpread d i j
          rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one hden)]; push_cast; nlinarith
    exact hle.trans_eq (by
      simp only [Finset.prod_const, Finset.prod_pow_eq_pow_sum, sum_card_Ioi_fin, Nat.cast_pow]))
/-- **Barnes / Vandermonde Denominator Refinement** for $n \ge 1$. -/
theorem weylDimRat_le_spread_div_barnes {n : ℕ} (_hn : 0 < n) (d : TauCeti.DominantWeight n) :
    weylDimRat d ≤
      ((weightSpread d + n - 1 : ℚ) ^ (n.choose 2)) /
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((j.1 - i.1 : ℕ) : ℚ) := by
  rw [weylDimRat_eq_weylDimension, TauCeti.weylDimension_eq_prod_prod_div]
  simp only [Finset.prod_div_distrib]
  rw [show (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((j.1 : ℚ) - (i.1 : ℚ))) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((j.1 - i.1 : ℕ) : ℚ) from
    Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun j hj ↦
      (Nat.cast_sub (Finset.mem_Ioi.mp hj).le).symm]
  have hnum : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      ((d.1 i : ℚ) - (d.1 j : ℚ) + ((j.1 : ℚ) - (i.1 : ℚ)))) ≤
      ∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, ((weightSpread d : ℚ) + (n : ℚ) - 1) :=
    Finset.prod_le_prod₀ (fun i _ ↦ Finset.prod_nonneg fun j hj ↦ weyl_num_nn d i hj) fun i _ ↦
      Finset.prod_le_prod₀ (fun j hj ↦ weyl_num_nn d i hj) fun j _ ↦ by
        have hdiff : (d.1 i : ℚ) - (d.1 j : ℚ) ≤ (weightSpread d : ℚ) := by
          exact_mod_cast sub_le_weightSpread d i j
        have hj_le : ((j.1 + 1 : ℕ) : ℚ) ≤ (n : ℚ) := Nat.cast_le.mpr j.2; push_cast at hj_le
        linarith [show (0 : ℚ) ≤ (i.1 : ℚ) from Nat.cast_nonneg _]
  exact div_le_div_of_nonneg_right (hnum.trans_eq (by
    simp only [Finset.prod_const, Finset.prod_pow_eq_pow_sum, sum_card_Ioi_fin]))
    (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
/-- Superfactorial form of `weylDimRat_le_spread_div_barnes`. -/
theorem weylDimRat_le_spread_div_superFactorial {n : ℕ} (hn : 0 < n)
    (d : TauCeti.DominantWeight n) :
    weylDimRat d ≤
      ((weightSpread d + n - 1 : ℚ) ^ (n.choose 2)) / ((n - 1).superFactorial : ℚ) := by
  rw [← show (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((j.1 - i.1 : ℕ) : ℚ)) =
      ((n - 1).superFactorial : ℚ) by
    rw [← TauCeti.prod_Ioi_sub_eq_superFactorial ℚ n]
    exact Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ hj ↦
      Nat.cast_sub (Finset.mem_Ioi.mp hj).le]
  exact weylDimRat_le_spread_div_barnes hn d
/-- **Entrywise Box Bound**: $|d_i| \le M$ implies $\dim V_d \le (2 M + 1)^{\binom{n}{2}}$. -/
theorem weylDimension_le_of_abs_le {n : ℕ} (d : TauCeti.DominantWeight n) {M : ℕ}
    (hM : ∀ i : Fin n, |d.1 i| ≤ (M : ℤ)) :
    TauCeti.weylDimension d ≤ (2 * M + 1) ^ (n.choose 2) :=
  (weylDimension_le_spread_add_one_pow d).trans <| Nat.pow_le_pow_left (Nat.add_le_add_right (by
    by_cases hn : 0 < n
    · have h0 := abs_le.mp (hM ⟨0, hn⟩)
      have hl := abs_le.mp (hM ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
      exact_mod_cast (show (weightSpread d : ℤ) ≤ (2 * M : ℤ) by
        rw [weightSpread_cast_int hn d]; linarith)
    · unfold weightSpread; rw [dite_eq_right hn]; exact Nat.zero_le _) 1) _
/-- **Exact Rank-3 Weyl Dimension Identity** in $\mathbb{N}$. -/
theorem two_mul_weylDimension_fin_three (d : TauCeti.DominantWeight 3) :
    2 * TauCeti.weylDimension d =
      (d.1 0 - d.1 1 + 1).toNat * (d.1 1 - d.1 2 + 1).toNat * (d.1 0 - d.1 2 + 2).toNat := by
  have h01 : 0 ≤ d.1 0 - d.1 1 + 1 := by have := d.antitone (Fin.zero_le (1 : Fin 3)); linarith
  have h12 : 0 ≤ d.1 1 - d.1 2 + 1 := by
    have := d.antitone (show (1 : Fin 3) ≤ 2 from by simp [Fin.le_def]); linarith
  have h02 : 0 ≤ d.1 0 - d.1 2 + 2 := by have := d.antitone (Fin.zero_le (2 : Fin 3)); linarith
  exact_mod_cast (show ((2 * TauCeti.weylDimension d : ℕ) : ℚ) =
      (((d.1 0 - d.1 1 + 1).toNat * (d.1 1 - d.1 2 + 1).toNat *
        (d.1 0 - d.1 2 + 2).toNat : ℕ) : ℚ) by
    have h3 := weylDimRat_fin_three d; rw [weylDimRat_eq_weylDimension] at h3
    have hc : ∀ x : ℤ, 0 ≤ x → ((x.toNat : ℕ) : ℚ) = (x : ℚ) := fun x hx ↦ by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hx]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    rw [hc _ h01, hc _ h12, hc _ h02]; push_cast; linarith)
/-- **Explicit Rank-3 Cubic Upper Bound**: $\dim V_d \le (\mathrm{weightSpread}(d) + 1)^3$. -/
theorem weylDimension_fin_three_le (d : TauCeti.DominantWeight 3) :
    TauCeti.weylDimension d ≤ (weightSpread d + 1) ^ 3 := by
  simpa using weylDimension_le_spread_add_one_pow d
/-- **Doubled Rank-3 Cubic Upper Bound**: $2 \dim V_d \le (\mathrm{weightSpread}(d) + 2)^3$. -/
theorem two_mul_weylDimension_fin_three_le (d : TauCeti.DominantWeight 3) :
    2 * TauCeti.weylDimension d ≤ (weightSpread d + 2) ^ 3 := by
  rw [two_mul_weylDimension_fin_three, show (weightSpread d + 2) ^ 3 =
    (weightSpread d + 2) * (weightSpread d + 2) * (weightSpread d + 2) by ring]
  have h01 := sub_le_weightSpread d 0 1; have h12 := sub_le_weightSpread d 1 2
  have h02 := sub_le_weightSpread d 0 2
  exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
/-- Staircase dominant weight $k \cdot \rho_n$ with entries $i \mapsto k (n - 1 - i)$. -/
@[expose] def staircaseWeight (n k : ℕ) : TauCeti.DominantWeight n :=
  ⟨fun i ↦ (k : ℤ) * ((n : ℤ) - 1 - (i.1 : ℤ)), fun i j hij ↦ by
    have hle : (i.1 : ℤ) ≤ (j.1 : ℤ) := Int.ofNat_le.mpr hij
    nlinarith [Nat.cast_nonneg (α := ℤ) k]⟩
/-- Spread of the staircase weight $k \cdot \rho_n$ is $k (n - 1)$ for $n \ge 1$. -/
theorem weightSpread_staircaseWeight {n : ℕ} (hn : 0 < n) (k : ℕ) :
    weightSpread (staircaseWeight n k) = k * (n - 1) := by
  exact_mod_cast (show (weightSpread (staircaseWeight n k) : ℤ) = ((k * (n - 1) : ℕ) : ℤ) by
    rw [weightSpread_cast_int hn]
    simp only [staircaseWeight, Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]; ring)
/-- Exact rational Weyl dimension: $D_{\mathbb{Q}}(k \cdot \rho_n) = (k + 1)^{\binom{n}{2}}$. -/
theorem weylDimRat_staircaseWeight (n k : ℕ) :
    weylDimRat (staircaseWeight n k) = ((k + 1 : ℚ)) ^ (n.choose 2) := by
  rw [weylDimRat_eq_weylDimension, TauCeti.weylDimension_eq_prod_prod_div]
  exact (Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦ by
    have hij : i < j := Finset.mem_Ioi.mp hj
    have hden : (j.1 : ℚ) - (i.1 : ℚ) ≠ 0 := by
      have : (i.1 : ℚ) < (j.1 : ℚ) := Nat.cast_lt.mpr hij; linarith
    dsimp only [staircaseWeight]; push_cast; field_simp [hden]; ring :
    _ = ∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, ((k + 1 : ℚ))).trans (by
      simp only [Finset.prod_const, Finset.prod_pow_eq_pow_sum, sum_card_Ioi_fin])
/-- **Degree Sharpness**: $\dim V_{k \cdot \rho_n} = (k + 1)^{\binom{n}{2}}$. -/
theorem weylDimension_staircaseWeight (n k : ℕ) :
    TauCeti.weylDimension (staircaseWeight n k) = (k + 1) ^ (n.choose 2) := by
  exact_mod_cast (show (TauCeti.weylDimension (staircaseWeight n k) : ℚ) =
      (((k + 1) ^ (n.choose 2) : ℕ) : ℚ) by
    rw [← weylDimRat_eq_weylDimension, weylDimRat_staircaseWeight]; push_cast; rfl)

end WeylDimensionBounds

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
