module

public import PaperLib.GroupTheory.ArithmeticHypergeometric.HeisenbergTransvections

import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Orthogonal Symplectic Transvections and Finite-Index Arithmeticity Criterion

This module develops the general commutator and commutation calculus for symplectic transvections
along $\Omega$-orthogonal vectors, proves the Bajpai–Dona–Nitsche finite-index criterion for
Zariski-dense subgroups of integral symplectic groups containing two transvections along linearly
independent $\Omega$-orthogonal directions, and supplies non-vacuity and low-rank sharpness
witnesses:

- **Parameterized transvection commutators and range**:
  `Matrix.commutator_formTransvectionGL_param`, `Matrix.commute_formTransvectionGL_of_orth`, and
  `Matrix.range_formTransvection_sub_one_mulVecLin`.
- **Two-transvection arithmeticity criterion (Bajpai–Dona–Nitsche, Lemma 1)**:
  `Matrix.isFormArithmetic_of_two_orthogonal_transvections`,
  `Matrix.exists_two_orthogonal_transvections_of_isFormArithmetic`, and
  `Matrix.isFormArithmetic_iff_exists_two_orthogonal_transvections`.
- **Non-vacuity and rank-one sharpness witnesses**:
  `Matrix.isZariskiDenseIn_formIsometrySubgroup_JFin_rat`,
  `Matrix.isFormArithmetic_JFin_two_two_orthogonal_transvections`, and
  `Matrix.not_exists_two_orthogonal_vectors_fin_two`.
-/

public section

open Matrix Finset
open scoped commutatorElement Pointwise

namespace Matrix

/-! ### 1. Parameterized transvection commutator, commutation, and range -/

section TransvectionCalculus

variable {n : ℕ}

/-- **Parameterized four-element transvection commutator identity**: over any commutative ring `R`,
for alternating `Q` and `x, y, z` with `x ⬝ᵥ (Q *ᵥ y) = 0`, `x ⬝ᵥ (Q *ᵥ z) = c`, and
`y ⬝ᵥ (Q *ᵥ z) = -c`, the commutator of `τ_x(s) * τ_y(-s)` and
`τ_z(μ) * τ_x(t) * τ_y(-t) * τ_z(-μ)` equals `τ_{x + y}(-2 * μ * c ^ 2 * s * t)`. -/
theorem commutator_formTransvectionGL_param {R : Type*} [CommRing R]
    {Q : Matrix (Fin n) (Fin n) R} (hQ : (Matrix.toBilin' Q).IsAlt)
    {x y z : Fin n → R} {c : R}
    (hxy : x ⬝ᵥ (Q *ᵥ y) = 0) (hxz : x ⬝ᵥ (Q *ᵥ z) = c) (hyz : y ⬝ᵥ (Q *ᵥ z) = -c)
    (s t μ : R) :
    ⁅formTransvectionGL Q hQ x s * formTransvectionGL Q hQ y (-s),
      formTransvectionGL Q hQ z μ * formTransvectionGL Q hQ x t *
        formTransvectionGL Q hQ y (-t) * formTransvectionGL Q hQ z (-μ)⁆ =
      formTransvectionGL Q hQ (x + y) (-2 * μ * c ^ 2 * s * t) := by
  have hyx : y ⬝ᵥ (Q *ᵥ x) = 0 := dotProduct_mulVec_eq_zero_symm_of_isAlt hQ hxy
  have hzx : z ⬝ᵥ (Q *ᵥ x) = -c := by
    rw [dotProduct_mulVec_antisymm_of_isAlt hQ, hxz]
  have hzy : z ⬝ᵥ (Q *ᵥ y) = c := by
    rw [dotProduct_mulVec_antisymm_of_isAlt hQ, hyz, neg_neg]
  set τ := formTransvectionGL Q hQ; set g₁ := τ x s * τ y (-s)
  set g₂ := τ z μ * τ x t * τ y (-t) * τ z (-μ)
  have hg₁_mem := mul_mem (formTransvectionGL_mem_formIsometrySubgroup Q hQ x s)
    (formTransvectionGL_mem_formIsometrySubgroup Q hQ y (-s))
  have hz_mem := formTransvectionGL_mem_formIsometrySubgroup Q hQ z μ
  set x' := x - (μ * c) • z; set y' := y + (μ * c) • z
  set v := x + y; set α := s * μ * c ^ 2
  have hg₂_eq : g₂ = τ x' t * τ y' (-t) := by
    rw [show g₂ = (τ z μ * τ x t * (τ z μ)⁻¹) * (τ z μ * τ y (-t) * (τ z μ)⁻¹) by
        rw [show g₂ = τ z μ * τ x t * τ y (-t) * (τ z μ)⁻¹ by rw [formTransvectionGL_inv]]
        group,
      conj_formTransvectionGL_of_mem_formIsometrySubgroup hQ hz_mem,
      conj_formTransvectionGL_of_mem_formIsometrySubgroup hQ hz_mem,
      show (τ z μ : Matrix _ _ R) *ᵥ x = x' by
        rw [coe_formTransvectionGL, formTransvection_mulVec, hzx, mul_neg, neg_smul,
          ← sub_eq_add_neg],
      show (τ z μ : Matrix _ _ R) *ᵥ y = y' by
        rw [coe_formTransvectionGL, formTransvection_mulVec, hzy]]
  have hg₁_mv : ∀ w, (g₁ : Matrix _ _ R) *ᵥ w =
      w + (s * (x ⬝ᵥ (Q *ᵥ w))) • x - (s * (y ⬝ᵥ (Q *ᵥ w))) • y := fun w ↦ by
    rw [show (g₁ : Matrix _ _ R) = formTransvection Q x s * formTransvection Q y (-s) by
        simp [g₁, τ, coe_formTransvectionGL],
      ← mulVec_mulVec, formTransvection_mulVec, formTransvection_mulVec, mulVec_add, mulVec_smul,
      dotProduct_add, dotProduct_smul, hxy, smul_zero, add_zero, neg_mul, neg_smul,
      sub_eq_add_neg, add_right_comm]
  have hconj : g₁ * g₂ * g₁⁻¹ = τ (x' - α • v) t * τ (y' + α • v) (-t) := by
    rw [hg₂_eq, show g₁ * (τ x' t * τ y' (-t)) * g₁⁻¹ =
        (g₁ * τ x' t * g₁⁻¹) * (g₁ * τ y' (-t) * g₁⁻¹) by group,
      conj_formTransvectionGL_of_mem_formIsometrySubgroup hQ hg₁_mem,
      conj_formTransvectionGL_of_mem_formIsometrySubgroup hQ hg₁_mem,
      show (g₁ : Matrix _ _ R) *ᵥ x' = x' - α • v by
        rw [hg₁_mv]; ext i; simp only [x', mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul,
          dotProduct_mulVec_self_of_isAlt hQ, hxz, hyx, hyz, Pi.sub_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, α, v]; ring,
      show (g₁ : Matrix _ _ R) *ᵥ y' = y' + α • v by
        rw [hg₁_mv]; ext i; simp only [y', mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul,
          dotProduct_mulVec_self_of_isAlt hQ, hxy, hxz, hyz, Pi.sub_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, α, v]; ring]
  have hxy'_o : x' ⬝ᵥ (Q *ᵥ y') = 0 := by
    simp only [x', y', mulVec_add, mulVec_smul, sub_dotProduct, smul_dotProduct, dotProduct_add,
      dotProduct_smul, hxy, hxz, hzy, dotProduct_mulVec_self_of_isAlt hQ, smul_eq_mul, mul_zero,
      sub_zero]; ring
  have hyx'_o : y' ⬝ᵥ (Q *ᵥ x') = 0 := dotProduct_mulVec_eq_zero_symm_of_isAlt hQ hxy'_o
  have hsum_v : x' + y' = v := by ext i; simp [x', y', v]
  have hv_x' : v ⬝ᵥ (Q *ᵥ x') = 0 := by
    rw [← hsum_v, add_dotProduct, dotProduct_mulVec_self_of_isAlt hQ, hyx'_o, add_zero]
  have hv_y' : v ⬝ᵥ (Q *ᵥ y') = 0 := by
    rw [← hsum_v, add_dotProduct, hxy'_o, dotProduct_mulVec_self_of_isAlt hQ, add_zero]
  have hx'_v : x' ⬝ᵥ (Q *ᵥ v) = 0 := dotProduct_mulVec_eq_zero_symm_of_isAlt hQ hv_x'
  rw [show ⁅g₁, g₂⁆ = τ (x' - α • v) t * τ (y' + α • v) (-t) * τ y' t * τ x' (-t) by
    change g₁ * g₂ * g₁⁻¹ * g₂⁻¹ = _
    rw [hconj, hg₂_eq, _root_.mul_inv_rev, formTransvectionGL_inv, formTransvectionGL_inv,
      neg_neg]; group; rfl]
  refine Units.ext <| Matrix.ext fun i j ↦ ?_
  suffices hmv : ∀ w, ((τ (x' - α • v) t * τ (y' + α • v) (-t) * τ y' t * τ x' (-t) :
      GL (Fin n) R) : Matrix (Fin n) (Fin n) R) *ᵥ w =
      (τ v (-2 * μ * c ^ 2 * s * t) : Matrix (Fin n) (Fin n) R) *ᵥ w by
    have hij := congrFun (hmv (Pi.single j 1)) i; rwa [mulVec_single_one, mulVec_single_one] at hij
  intro w; simp only [τ, Units.val_mul, coe_formTransvectionGL, ← mulVec_mulVec]
  set a := x' ⬝ᵥ (Q *ᵥ w); set b := y' ⬝ᵥ (Q *ᵥ w); set u₁ := w + (-t * a) • x' + (t * b) • y'
  have h2 : formTransvection Q y' t *ᵥ (formTransvection Q x' (-t) *ᵥ w) = u₁ := by
    rw [formTransvection_mulVec, formTransvection_mulVec, mulVec_add, mulVec_smul, dotProduct_add,
      dotProduct_smul, hyx'_o, smul_zero, add_zero]
  have h3 : formTransvection Q (y' + α • v) (-t) *ᵥ u₁ =
      u₁ + (-t * (b + α * (v ⬝ᵥ (Q *ᵥ w)))) • (y' + α • v) := by
    rw [formTransvection_mulVec, show (y' + α • v) ⬝ᵥ (Q *ᵥ u₁) = b + α * (v ⬝ᵥ (Q *ᵥ w)) by
      simp only [u₁, mulVec_add, mulVec_smul, add_dotProduct, smul_dotProduct, dotProduct_add,
        dotProduct_smul, hyx'_o, dotProduct_mulVec_self_of_isAlt hQ, hv_x', hv_y', smul_eq_mul,
        mul_zero, add_zero, b]]
  rw [h2, h3, formTransvection_mulVec, formTransvection_mulVec,
    show (x' - α • v) ⬝ᵥ (Q *ᵥ (u₁ + (-t * (b + α * (v ⬝ᵥ (Q *ᵥ w)))) • (y' + α • v))) =
        a - α * (v ⬝ᵥ (Q *ᵥ w)) by
      simp only [u₁, mulVec_add, mulVec_smul, sub_dotProduct, smul_dotProduct, dotProduct_add,
        dotProduct_smul, dotProduct_mulVec_self_of_isAlt hQ, hxy'_o, hx'_v, hv_x', hv_y',
        smul_eq_mul, mul_zero, a]; ring]
  have hr : v ⬝ᵥ (Q *ᵥ w) = a + b := by rw [← hsum_v, add_dotProduct]
  ext k; have hvk : v k = x' k + y' k := by rw [← hsum_v, Pi.add_apply]
  simp only [u₁, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, α, hr, hvk]; ring

/-- Symplectic transvections along `Q`-orthogonal vectors commute over any commutative ring `R`. -/
theorem commute_formTransvectionGL_of_orth {R : Type*} [CommRing R]
    {Q : Matrix (Fin n) (Fin n) R} (hQ : (Matrix.toBilin' Q).IsAlt)
    {x y : Fin n → R} (hxy : x ⬝ᵥ (Q *ᵥ y) = 0) (a b : R) :
    Commute (formTransvectionGL Q hQ x a) (formTransvectionGL Q hQ y b) := by
  have hconj := conj_formTransvectionGL_of_mem_formIsometrySubgroup hQ
    (formTransvectionGL_mem_formIsometrySubgroup Q hQ x a) y b
  rw [coe_formTransvectionGL, formTransvection_mulVec, hxy, mul_zero, zero_smul, add_zero] at hconj
  exact mul_inv_eq_iff_eq_mul.mp hconj

/-- Over any field `K`, if `Q.det ≠ 0`, `v ≠ 0`, and `c ≠ 0`, then the image of
`formTransvection Q v c - 1` is the line `Submodule.span K {v}`. -/
theorem range_formTransvection_sub_one_mulVecLin {K : Type*} [Field K]
    {Q : Matrix (Fin n) (Fin n) K} (hdet : Q.det ≠ 0) {v : Fin n → K} (hv : v ≠ 0)
    {c : K} (hc : c ≠ 0) :
    LinearMap.range ((formTransvection Q v c - 1).mulVecLin) = Submodule.span K {v} := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    rw [mulVecLin_apply, sub_mulVec, one_mulVec, formTransvection_mulVec, add_sub_cancel_left]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_singleton_le_iff_mem]
    have hnd := LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr hdet
    obtain ⟨w, hw⟩ : ∃ w : Fin n → K, v ⬝ᵥ (Q *ᵥ w) ≠ 0 := by
      by_contra! h; exact hv (hnd.1 v fun y ↦ by rw [Matrix.toBilin'_apply']; exact h y)
    refine ⟨(c * (v ⬝ᵥ (Q *ᵥ w)))⁻¹ • w, ?_⟩
    rw [mulVecLin_apply, sub_mulVec, one_mulVec, formTransvection_mulVec, add_sub_cancel_left,
      mulVec_smul, dotProduct_smul, smul_eq_mul,
      show c * ((c * (v ⬝ᵥ (Q *ᵥ w)))⁻¹ * (v ⬝ᵥ (Q *ᵥ w))) = 1 by field_simp [hc, hw], one_smul]

end TransvectionCalculus

/-! ### 2. Bajpai–Dona–Nitsche finite-index criterion -/

section FiniteIndexCriterion

private lemma pos_natAbs_num {q : ℚ} (hq : q ≠ 0) : 0 < q.num.natAbs :=
  Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hq)

private lemma exists_zmul_eq_natCast {q : ℚ} {N : ℕ} (hdvd : q.num.natAbs ∣ N) :
    ∃ t : ℤ, (t : ℚ) * q = (N : ℚ) := by
  obtain ⟨k, rfl⟩ := hdvd; let s : ℤ := if 0 ≤ q.num then 1 else -1
  have hs : (s : ℚ) * (q.num : ℚ) = (q.num.natAbs : ℚ) := by
    have hz : s * q.num = (q.num.natAbs : ℤ) := by dsimp [s]; split_ifs <;> omega
    rw [← Int.cast_mul, hz, Int.cast_natCast]
  have hmul : (q.num : ℚ) = q * (q.den : ℚ) :=
    (div_eq_iff (Nat.cast_ne_zero.mpr q.den_nz)).mp (Rat.num_div_den q)
  refine ⟨s * (k : ℤ) * (q.den : ℤ), ?_⟩
  push_cast; linear_combination -(s : ℚ) * (k : ℚ) * hmul + (k : ℚ) * hs

private lemma transv_natCast_mem {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℚ}
    (hQ : (Matrix.toBilin' Q).IsAlt) {H : Subgroup (GL (Fin n) ℚ)} {v : Fin n → ℚ} {q : ℚ}
    (hmem : formTransvectionGL Q hQ v q ∈ H) (N : ℕ) (hdvd : q.num.natAbs ∣ N) :
    formTransvectionGL Q hQ v (N : ℚ) ∈ H := by
  obtain ⟨k, hk⟩ := exists_zmul_eq_natCast hdvd
  rw [← hk, ← formTransvectionGL_zpow]; exact zpow_mem hmem k

private lemma pairTransv_natCast_mem {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℚ}
    (hQ : (Matrix.toBilin' Q).IsAlt) {H : Subgroup (GL (Fin n) ℚ)} {u w : Fin n → ℚ}
    (huw : u ⬝ᵥ (Q *ᵥ w) = 0) {q : ℚ} (hmem : formPairTransv Q hQ u w q ∈ H)
    (N : ℕ) (hdvd : q.num.natAbs ∣ N) : formPairTransv Q hQ u w (N : ℚ) ∈ H := by
  obtain ⟨k, hk⟩ := exists_zmul_eq_natCast hdvd
  rw [← hk, ← formPairTransv_zpow hQ huw]; exact zpow_mem hmem k

private lemma clear_central_part {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℚ}
    (hQ : (Matrix.toBilin' Q).IsAlt) {H : Subgroup (GL (Fin n) ℚ)}
    {e₀ v : Fin n → ℚ} (hev : e₀ ⬝ᵥ (Q *ᵥ v) = 0) {a₀ c : ℚ} (ha₀ : a₀ ≠ 0) (hc : c ≠ 0)
    (t : ℚ) (hZ : formTransvectionGL Q hQ e₀ a₀ ∈ H)
    (hP : formPairTransv Q hQ e₀ v c * formTransvectionGL Q hQ e₀ t ∈ H) :
    ∃ c' : ℚ, c' ≠ 0 ∧ formPairTransv Q hQ e₀ v c' ∈ H := by
  set r : ℚ := t / a₀; set k : ℤ := (r.den : ℤ); set l : ℤ := -r.num
  have hkt : (k : ℚ) * t + (l : ℚ) * a₀ = 0 := by
    have h1 := (div_eq_iff (Nat.cast_ne_zero.mpr r.den_nz)).mp (Rat.num_div_den r)
    simp only [k, l, Int.cast_natCast, Int.cast_neg, h1, r]; field_simp [ha₀]; ring
  have hmem := mul_mem (zpow_mem hP k) (zpow_mem hZ l)
  rw [(commute_formPairTransv_formTransvectionGL hQ hev c t).mul_zpow, formPairTransv_zpow hQ hev,
    formTransvectionGL_zpow, formTransvectionGL_zpow, mul_assoc, formTransvectionGL_mul, hkt,
    formTransvectionGL_zero_right, mul_one] at hmem
  exact ⟨(k : ℚ) * c, mul_ne_zero (by simp [k, r.den_nz]) hc, hmem⟩

private lemma eq_smul_of_forall_orth_eq_zero {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℚ}
    (hdet : Q.det ≠ 0) {e₀ f₀ d : Fin n → ℚ} (hef : e₀ ⬝ᵥ (Q *ᵥ f₀) = -1)
    (hd : ∀ y, e₀ ⬝ᵥ (Q *ᵥ y) = 0 → d ⬝ᵥ (Q *ᵥ y) = 0) : d = (-(d ⬝ᵥ (Q *ᵥ f₀))) • e₀ := by
  have hzero : d + (d ⬝ᵥ (Q *ᵥ f₀)) • e₀ = 0 :=
    (LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr hdet).1 _ fun z ↦ by
      have hdy := hd (z + (e₀ ⬝ᵥ (Q *ᵥ z)) • f₀) (by
        simp only [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, hef, smul_eq_mul]
        ring)
      simp only [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul] at hdy
      rw [Matrix.toBilin'_apply', add_dotProduct, smul_dotProduct, smul_eq_mul]
      linear_combination hdy
  exact (eq_neg_of_add_eq_zero_left hzero).trans (neg_smul _ _).symm

private noncomputable def mvOmega {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℚ) (u w : Fin n → ℚ) :
    MvPolynomial (Fin n × Fin n) ℚ :=
  ∑ i : Fin n, ∑ j : Fin n, MvPolynomial.C ((u ᵥ* Q) i * w j) * MvPolynomial.X (i, j)

private lemma eval_mvOmega {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℚ) (u w : Fin n → ℚ)
    (M : Matrix (Fin n) (Fin n) ℚ) :
    MvPolynomial.eval (fun ij ↦ M ij.1 ij.2) (mvOmega Q u w) = u ⬝ᵥ (Q *ᵥ (M *ᵥ w)) := by
  rw [dotProduct_mulVec]
  simp only [mvOmega, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, dotProduct,
    mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Bajpai–Dona–Nitsche Lemma 1 (Sufficiency)**: for $m \ge 2$, a nondegenerate integral
symplectic form $Q \in M_{2m}(\mathbb{Z})$, and a subgroup
$\Gamma \le \mathrm{Isom}_{\mathbb{Z}}(Q)$ whose rational image is Zariski-dense in
$\mathrm{Isom}_{\mathbb{Q}}(Q_{\mathbb{Q}})$, if $\Gamma$ contains two transvections
$T_{x_1}(t_1), T_{x_2}(t_2)$ ($t_1, t_2 \ne 0$) whose directions $x_1, x_2 \in \mathbb{Q}^{2m}$
are linearly independent and $Q$-orthogonal, then $\Gamma$ is form-arithmetic relative to $Q$. -/
theorem isFormArithmetic_of_two_orthogonal_transvections {m : ℕ} (hm : 2 ≤ m)
    {Q : Matrix (Fin (m + m)) (Fin (m + m)) ℤ}
    (hQ_alt : (Matrix.toBilin' (Q.map (Int.castRingHom ℚ))).IsAlt)
    (hQ_det : Q.det ≠ 0)
    {Γ : Subgroup (GL (Fin (m + m)) ℤ)} (hΓ : Γ ≤ GeneralLinearGroup.formIsometrySubgroup Q)
    (hdense : IsZariskiDenseIn
      (Units.val '' (Γ.map (GeneralLinearGroup.map (Int.castRingHom ℚ)) :
        Set (GL (Fin (m + m)) ℚ)))
      (Units.val '' (GeneralLinearGroup.formIsometrySubgroup (Q.map (Int.castRingHom ℚ)) :
        Set (GL (Fin (m + m)) ℚ))))
    {x₁ x₂ : Fin (m + m) → ℚ} {t₁ t₂ : ℚ} (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0)
    (hli : LinearIndependent ℚ ![x₁, x₂])
    (horth : x₁ ⬝ᵥ (Q.map (Int.castRingHom ℚ) *ᵥ x₂) = 0)
    (hT₁ : formTransvectionGL (Q.map (Int.castRingHom ℚ)) hQ_alt x₁ t₁ ∈
      Γ.map (GeneralLinearGroup.map (Int.castRingHom ℚ)))
    (hT₂ : formTransvectionGL (Q.map (Int.castRingHom ℚ)) hQ_alt x₂ t₂ ∈
      Γ.map (GeneralLinearGroup.map (Int.castRingHom ℚ))) :
    GeneralLinearGroup.IsFormArithmetic Q Γ := by
  classical
  set Qℚ := Q.map (Int.castRingHom ℚ); set Γℚ := Γ.map (GeneralLinearGroup.map (Int.castRingHom ℚ))
  have hQ_detℚ : Qℚ.det ≠ 0 := by
    rw [show Qℚ = (Int.castRingHom ℚ).mapMatrix Q from rfl, ← RingHom.map_det]
    exact Int.cast_ne_zero.mpr hQ_det
  have hnd := LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr hQ_detℚ
  have hΓℚ : Γℚ ≤ GeneralLinearGroup.formIsometrySubgroup Qℚ := by
    rintro _ ⟨g, hg, rfl⟩; exact GeneralLinearGroup.map_mem_formIsometrySubgroup _ (hΓ hg)
  have hcomm : ∀ {x y : GL (Fin (m + m)) ℚ}, x ∈ Γℚ → y ∈ Γℚ → ⁅x, y⁆ ∈ Γℚ := fun hx hy ↦ by
    rw [commutatorElement_def]; exact mul_mem (mul_mem (mul_mem hx hy) (inv_mem hx)) (inv_mem hy)
  -- Step 1: use Zariski density + Witt extension to find `z₀ = γ₀ *ᵥ x₁` pairing nontrivially
  -- with both `x₁` and `x₂`.
  have h0_lt : 0 < m := by omega
  obtain ⟨P₀, hP₀J, hP₀1, hP₀2⟩ :=
    exists_gl_symplecticBasis_isotropic_pair hm hQ_alt hQ_detℚ hli horth
  set w := (P₀ : Matrix (Fin (m + m)) (Fin (m + m)) ℚ) *ᵥ
    (Pi.single (TauCeti.GLSymplecticFin.inrIdx m ⟨0, h0_lt⟩) 1 +
      Pi.single (TauCeti.GLSymplecticFin.inrIdx m ⟨1, by omega⟩) 1)
  have hx₁_w : x₁ ⬝ᵥ (Qℚ *ᵥ w) = -1 := by
    dsimp only [w]
    rw [← hP₀1, mulVec_add, mulVec_add, dotProduct_add,
      dotProduct_mulVec_single_eq_zero_of_congr_JFin hP₀J _ _
        (JFin_inlIdx_inrIdx (i := ⟨0, h0_lt⟩) (j := ⟨1, by omega⟩) (by simp)),
      add_zero, dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, ← dotProduct_mulVec,
      mulVec_mulVec, hP₀J, mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply,
      TauCeti.JFin_eq_submatrix, submatrix_apply,
      TauCeti.GLSymplecticFin.finSumFinEquiv_symm_inlIdx,
      TauCeti.GLSymplecticFin.finSumFinEquiv_symm_inrIdx]
    simp [Matrix.J]
  have hx₂_w : x₂ ⬝ᵥ (Qℚ *ᵥ w) = -1 := by
    dsimp only [w]
    rw [← hP₀2, mulVec_add, mulVec_add, dotProduct_add,
      dotProduct_mulVec_single_eq_zero_of_congr_JFin hP₀J _ _
        (JFin_inlIdx_inrIdx (i := ⟨1, by omega⟩) (j := ⟨0, h0_lt⟩) (by simp)),
      zero_add, dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, ← dotProduct_mulVec,
      mulVec_mulVec, hP₀J, mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply,
      TauCeti.JFin_eq_submatrix, submatrix_apply,
      TauCeti.GLSymplecticFin.finSumFinEquiv_symm_inlIdx,
      TauCeti.GLSymplecticFin.finSumFinEquiv_symm_inrIdx]
    simp [Matrix.J]
  have hx₁_ne : x₁ ≠ 0 := hli.ne_zero 0
  have hx₂_ne : x₂ ≠ 0 := hli.ne_zero 1
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    rw [h0, mulVec_zero, dotProduct_zero] at hx₁_w; norm_num at hx₁_w
  obtain ⟨f₀_raw, hf₀_w⟩ : ∃ f₀ : Fin (m + m) → ℚ, w ⬝ᵥ (Qℚ *ᵥ f₀) = -1 := by
    obtain ⟨u, hu⟩ : ∃ u, w ⬝ᵥ (Qℚ *ᵥ u) ≠ 0 := by
      by_contra! h; exact hw_ne (hnd.1 w fun y ↦ by rw [Matrix.toBilin'_apply']; exact h y)
    exact ⟨(- (w ⬝ᵥ (Qℚ *ᵥ u))⁻¹) • u, by
      rw [mulVec_smul, dotProduct_smul, smul_eq_mul, neg_mul, inv_mul_cancel₀ hu]⟩
  obtain ⟨P_x, hP_xJ, hP_xe, _⟩ := exists_gl_symplecticBasis_pair h0_lt hQ_alt hQ_detℚ
    (e₀ := x₁) (f₀ := w) hx₁_w
  obtain ⟨P_w, hP_wJ, hP_we, _⟩ := exists_gl_symplecticBasis_pair h0_lt hQ_alt hQ_detℚ
    (e₀ := w) (f₀ := f₀_raw) hf₀_w
  have hPw_x : ((P_w * P_x⁻¹ : GL _ ℚ) : Matrix _ _ ℚ) *ᵥ x₁ = w := by
    rw [Units.val_mul, ← hP_xe, mulVec_mulVec, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one,
      hP_we]
  obtain ⟨γ₀, hγ₀, hγ₀_eval⟩ :=
    GeneralLinearGroup.exists_mem_eval_ne_zero_of_isZariskiDenseIn_formIsometrySubgroup hdense
      (mul_inv_mem_formIsometrySubgroup_of_congr hP_xJ hP_wJ)
      (P := mvOmega Qℚ x₁ x₁ * mvOmega Qℚ x₂ x₁)
      (by rw [map_mul, eval_mvOmega, eval_mvOmega, hPw_x, hx₁_w, hx₂_w]; norm_num)
  rw [map_mul, eval_mvOmega, eval_mvOmega] at hγ₀_eval
  set z₀ : Fin (m + m) → ℚ := (γ₀ : Matrix _ _ ℚ) *ᵥ x₁
  set c₁ : ℚ := x₁ ⬝ᵥ (Qℚ *ᵥ z₀); set c₂ : ℚ := x₂ ⬝ᵥ (Qℚ *ᵥ z₀)
  have hc₁ : c₁ ≠ 0 := left_ne_zero_of_mul hγ₀_eval
  have hc₂ : c₂ ≠ 0 := right_ne_zero_of_mul hγ₀_eval
  have hTz₀ : formTransvectionGL Qℚ hQ_alt z₀ t₁ ∈ Γℚ := by
    rw [← conj_formTransvectionGL_of_mem_formIsometrySubgroup hQ_alt (hΓℚ hγ₀)]
    exact mul_mem (mul_mem hγ₀ hT₁) (inv_mem hγ₀)
  -- Step 2: construct `formPairTransv Qℚ hQ_alt x₁ x₂ d₁ ∈ Γℚ` (`d₁ ≠ 0`).
  set r : ℚ := (c₂ / c₁) ^ 2 * (-t₂ / t₁)
  have hr_ne : r ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (div_ne_zero hc₂ hc₁)) (div_ne_zero (neg_ne_zero.mpr ht₂) ht₁)
  set k₁ : ℤ := r.num; set k₂ : ℤ := (r.den : ℤ)
  have hk₁ : (k₁ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr hr_ne)
  have hk₂ : (k₂ : ℚ) ≠ 0 := by simp [k₂, r.den_nz]
  set s : ℚ := (k₁ : ℚ) * t₁ / c₂ ^ 2
  have hs_ne : s ≠ 0 := div_ne_zero (mul_ne_zero hk₁ ht₁) (pow_ne_zero 2 hc₂)
  have hs₁ : c₂ ^ 2 * s = (k₁ : ℚ) * t₁ := by dsimp only [s]; field_simp [hc₂]
  have hs₂ : -c₁ ^ 2 * s = (k₂ : ℚ) * t₂ := by
    have hnum := (div_eq_iff (Nat.cast_ne_zero.mpr r.den_nz)).mp (Rat.num_div_den r)
    change (k₁ : ℚ) = r * (k₂ : ℚ) at hnum
    have hnum' : (k₁ : ℚ) * t₁ * c₁ ^ 2 = -((k₂ : ℚ) * t₂ * c₂ ^ 2) := by
      calc (k₁ : ℚ) * t₁ * c₁ ^ 2 = (r * (k₂ : ℚ)) * t₁ * c₁ ^ 2 := by rw [hnum]
        _ = -((k₂ : ℚ) * t₂ * c₂ ^ 2) := by dsimp only [r]; field_simp [hc₁, ht₁]
    dsimp only [s]; field_simp [hc₂]; linear_combination -hnum'
  have hg₁_mem : formTransvectionGL Qℚ hQ_alt (c₂ • x₁) s *
      formTransvectionGL Qℚ hQ_alt ((-c₁) • x₂) (-s) ∈ Γℚ := by
    rw [formTransvectionGL_smul_left, formTransvectionGL_smul_left, hs₁,
      show (-c₁) ^ 2 * -s = -c₁ ^ 2 * s by ring, hs₂,
      ← formTransvectionGL_zpow, ← formTransvectionGL_zpow]
    exact mul_mem (zpow_mem hT₁ k₁) (zpow_mem hT₂ k₂)
  set ν' : ℚ := -2 * t₁ * (c₁ * c₂) ^ 2 * s * s
  have hν' : ν' ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ht₁)
      (pow_ne_zero 2 (mul_ne_zero hc₁ hc₂))) hs_ne) hs_ne
  have hT_comb : formTransvectionGL Qℚ hQ_alt (c₂ • x₁ + (-c₁) • x₂) ν' ∈ Γℚ := by
    have hcomm_p := commutator_formTransvectionGL_param hQ_alt (x := c₂ • x₁) (y := (-c₁) • x₂)
      (z := z₀) (c := c₁ * c₂)
      (by rw [smul_dotProduct, mulVec_smul, dotProduct_smul, horth, smul_zero, smul_zero])
      (by rw [smul_dotProduct, smul_eq_mul, mul_comm c₂ c₁])
      (by rw [smul_dotProduct, smul_eq_mul, neg_mul]) s s t₁
    rw [← hcomm_p]
    refine hcomm hg₁_mem ?_
    have hinv_z : formTransvectionGL Qℚ hQ_alt z₀ (-t₁) =
        (formTransvectionGL Qℚ hQ_alt z₀ t₁)⁻¹ := (formTransvectionGL_inv Qℚ hQ_alt z₀ t₁).symm
    rw [show formTransvectionGL Qℚ hQ_alt z₀ t₁ * formTransvectionGL Qℚ hQ_alt (c₂ • x₁) s *
        formTransvectionGL Qℚ hQ_alt ((-c₁) • x₂) (-s) *
        formTransvectionGL Qℚ hQ_alt z₀ (-t₁) =
      formTransvectionGL Qℚ hQ_alt z₀ t₁ *
        (formTransvectionGL Qℚ hQ_alt (c₂ • x₁) s *
          formTransvectionGL Qℚ hQ_alt ((-c₁) • x₂) (-s)) *
        (formTransvectionGL Qℚ hQ_alt z₀ t₁)⁻¹ by rw [hinv_z]; group]
    exact mul_mem (mul_mem hTz₀ hg₁_mem) (inv_mem hTz₀)
  set q₁ : ℚ := -c₂ ^ 2 * ν' / t₁; set q₂ : ℚ := -c₁ ^ 2 * ν' / t₂
  set M_pair : ℕ := q₁.den * q₂.den
  have hM_pair_ne : (M_pair : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos q₁.pos q₂.pos).ne'
  have hq₁_eq : (M_pair : ℚ) * (-c₂ ^ 2 * ν') = ((q₁.num * (q₂.den : ℤ) : ℤ) : ℚ) * t₁ := by
    have h1 : (q₁.num : ℚ) = q₁ * (q₁.den : ℚ) :=
      (div_eq_iff (Nat.cast_ne_zero.mpr q₁.den_nz)).mp (Rat.num_div_den q₁)
    dsimp only [M_pair, q₁] at *; push_cast; rw [h1]; field_simp [ht₁]
  have hq₂_eq : (M_pair : ℚ) * (-c₁ ^ 2 * ν') = ((q₂.num * (q₁.den : ℤ) : ℤ) : ℚ) * t₂ := by
    have h2 : (q₂.num : ℚ) = q₂ * (q₂.den : ℚ) :=
      (div_eq_iff (Nat.cast_ne_zero.mpr q₂.den_nz)).mp (Rat.num_div_den q₂)
    dsimp only [M_pair, q₂] at *; push_cast; rw [h2]; field_simp [ht₂]
  have hP_scaled : formPairTransv Qℚ hQ_alt (c₂ • x₁) ((-c₁) • x₂) ((M_pair : ℚ) * ν') ∈ Γℚ := by
    rw [formPairTransv_def, show formTransvectionGL Qℚ hQ_alt (c₂ • x₁ + (-c₁) • x₂)
        ((M_pair : ℚ) * ν') = formTransvectionGL Qℚ hQ_alt (c₂ • x₁ + (-c₁) • x₂) ν' ^
          (M_pair : ℤ) by rw [formTransvectionGL_zpow]; simp,
      formTransvectionGL_smul_left, formTransvectionGL_smul_left,
      show c₂ ^ 2 * -((M_pair : ℚ) * ν') = (M_pair : ℚ) * (-c₂ ^ 2 * ν') by ring, hq₁_eq,
      show (-c₁) ^ 2 * -((M_pair : ℚ) * ν') = (M_pair : ℚ) * (-c₁ ^ 2 * ν') by ring, hq₂_eq,
      ← formTransvectionGL_zpow, ← formTransvectionGL_zpow]
    exact mul_mem (mul_mem (zpow_mem hT_comb _) (zpow_mem hT₁ _)) (zpow_mem hT₂ _)
  have hscaled_eq : formPairTransv Qℚ hQ_alt (c₂ • x₁) ((-c₁) • x₂) ((M_pair : ℚ) * ν') =
      formPairTransv Qℚ hQ_alt x₁ x₂ (c₂ * (-c₁ * ((M_pair : ℚ) * ν'))) := by
    rw [formPairTransv_smul_left hQ_alt (by rw [mulVec_smul, dotProduct_smul, horth, smul_zero]),
      formPairTransv_smul_right hQ_alt horth, mul_left_comm]
  set d₁ : ℚ := c₂ * (-c₁ * ((M_pair : ℚ) * ν'))
  have hd₁ : d₁ ≠ 0 :=
    mul_ne_zero hc₂ (mul_ne_zero (neg_ne_zero.mpr hc₁) (mul_ne_zero hM_pair_ne hν'))
  have hPx₁₂ : formPairTransv Qℚ hQ_alt x₁ x₂ d₁ ∈ Γℚ := hscaled_eq ▸ hP_scaled
  -- Step 3: run the Heisenberg radical submodule argument with `e₀ = x₁`, `wA = x₂`.
  set e₀ := x₁; set wA := x₂
  set a₀ := t₁; set cA := t₂
  set N₁ : ℕ := a₀.num.natAbs * cA.num.natAbs * d₁.num.natAbs
  have hN₁_ne : (N₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.mul_pos (Nat.mul_pos (pos_natAbs_num ht₁) (pos_natAbs_num ht₂))
      (pos_natAbs_num hd₁)).ne'
  have hTe_N₁ := transv_natCast_mem hQ_alt hT₁ N₁ (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have hTwA_N₁ := transv_natCast_mem hQ_alt hT₂ N₁ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hPewA_N₁ := pairTransv_natCast_mem hQ_alt horth hPx₁₂ N₁ (dvd_mul_left _ _)
  have hplane_transv : ∀ p q : ℤ,
      formTransvectionGL Qℚ hQ_alt ((p : ℚ) • e₀ + (q : ℚ) • wA) (N₁ : ℚ) ∈ Γℚ := fun p q ↦ by
    rw [show formTransvectionGL Qℚ hQ_alt ((p : ℚ) • e₀ + (q : ℚ) • wA) (N₁ : ℚ) =
        formPairTransv Qℚ hQ_alt ((p : ℚ) • e₀) ((q : ℚ) • wA) (N₁ : ℚ) *
          formTransvectionGL Qℚ hQ_alt ((q : ℚ) • wA) (N₁ : ℚ) *
          formTransvectionGL Qℚ hQ_alt ((p : ℚ) • e₀) (N₁ : ℚ) by
        rw [formPairTransv_def, ← formTransvectionGL_inv, ← formTransvectionGL_inv]; group,
      formPairTransv_smul_right hQ_alt (by rw [smul_dotProduct, horth, smul_zero]),
      formPairTransv_smul_left hQ_alt horth, formTransvectionGL_smul_left,
      formTransvectionGL_smul_left,
      show (p : ℚ) * ((q : ℚ) * (N₁ : ℚ)) = ((p * q : ℤ) : ℚ) * (N₁ : ℚ) by push_cast; ring,
      show (q : ℚ) ^ 2 * (N₁ : ℚ) = ((q ^ 2 : ℤ) : ℚ) * (N₁ : ℚ) by push_cast; ring,
      show (p : ℚ) ^ 2 * (N₁ : ℚ) = ((p ^ 2 : ℤ) : ℚ) * (N₁ : ℚ) by push_cast; ring,
      ← formPairTransv_zpow hQ_alt horth, ← formTransvectionGL_zpow, ← formTransvectionGL_zpow]
    exact mul_mem (mul_mem (zpow_mem hPewA_N₁ _) (zpow_mem hTwA_N₁ _)) (zpow_mem hTe_N₁ _)
  let Good : Submodule ℚ (Fin (m + m) → ℚ) :=
    { carrier :=
        {z | e₀ ⬝ᵥ (Qℚ *ᵥ z) = 0 ∧ ∃ b : ℚ, b ≠ 0 ∧ formPairTransv Qℚ hQ_alt e₀ z b ∈ Γℚ}
      zero_mem' := ⟨by simp, 1, one_ne_zero, by simp [one_mem]⟩
      add_mem' := fun {z₁ z₂} ⟨hz₁, b₁, hb₁, hP₁⟩ ⟨hz₂, b₂, hb₂, hP₂⟩ ↦ by
        have hz12 : e₀ ⬝ᵥ (Qℚ *ᵥ (z₁ + z₂)) = 0 := by
          rw [mulVec_add, dotProduct_add, hz₁, hz₂, add_zero]
        set M : ℕ := b₁.num.natAbs * b₂.num.natAbs
        have hprod := formPairTransv_mul_same_left hQ_alt hz₁ hz₂ 1 1 (M : ℚ)
        simp only [mul_one, one_smul] at hprod
        exact ⟨hz12, clear_central_part hQ_alt hz12 ht₁ (Nat.cast_ne_zero.mpr
          (Nat.mul_pos (pos_natAbs_num hb₁) (pos_natAbs_num hb₂)).ne') _ hT₁ (hprod ▸ mul_mem
            (pairTransv_natCast_mem hQ_alt hz₁ hP₁ M (dvd_mul_right _ _))
            (pairTransv_natCast_mem hQ_alt hz₂ hP₂ M (dvd_mul_left _ _)))⟩
      smul_mem' := fun c z ⟨hz, b, hb, hP⟩ ↦ ⟨by rw [mulVec_smul, dotProduct_smul, hz, smul_zero],
        if hc0 : c = 0 then ⟨1, one_ne_zero, by simp [hc0, one_mem]⟩
        else ⟨c⁻¹ * b, mul_ne_zero (inv_ne_zero hc0) hb, by
          rwa [formPairTransv_smul_right hQ_alt hz, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]⟩⟩ }
  have he_Good : e₀ ∈ Good :=
    ⟨dotProduct_mulVec_self_of_isAlt hQ_alt e₀, a₀ / 2, div_ne_zero ht₁ (by norm_num), by
      rwa [show formPairTransv Qℚ hQ_alt e₀ e₀ (a₀ / 2) = formTransvectionGL Qℚ hQ_alt e₀ a₀ by
        rw [formPairTransv_def, show e₀ + e₀ = (2 : ℚ) • e₀ by module, formTransvectionGL_smul_left,
          formTransvectionGL_mul, formTransvectionGL_mul]; congr 1; ring]⟩
  have hwA_Good : wA ∈ Good := ⟨horth, d₁, hd₁, hPx₁₂⟩
  have hy_Good : ∀ γ ∈ Γℚ,
      let y := (e₀ ⬝ᵥ (Qℚ *ᵥ ((γ : Matrix _ _ ℚ) *ᵥ wA))) • ((γ : Matrix _ _ ℚ) *ᵥ e₀) -
        (e₀ ⬝ᵥ (Qℚ *ᵥ ((γ : Matrix _ _ ℚ) *ᵥ e₀))) • ((γ : Matrix _ _ ℚ) *ᵥ wA)
      y ⬝ᵥ (Qℚ *ᵥ wA) ≠ 0 → y ∈ Good := by
    intro γ hγ y hyw
    have hey : e₀ ⬝ᵥ (Qℚ *ᵥ y) = 0 := by
      simp only [y, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring
    set r₁ := e₀ ⬝ᵥ (Qℚ *ᵥ ((γ : Matrix _ _ ℚ) *ᵥ wA))
    set r₂ := -(e₀ ⬝ᵥ (Qℚ *ᵥ ((γ : Matrix _ _ ℚ) *ᵥ e₀)))
    set D : ℕ := r₁.den * r₂.den
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos r₁.pos r₂.pos).ne'
    set p : ℤ := r₁.num * (r₂.den : ℤ); set q : ℤ := r₂.num * (r₁.den : ℤ)
    have hDy : (D : ℚ) • y = (γ : Matrix _ _ ℚ) *ᵥ ((p : ℚ) • e₀ + (q : ℚ) • wA) := by
      have h1 := (div_eq_iff (Nat.cast_ne_zero.mpr r₁.den_nz)).mp (Rat.num_div_den r₁)
      have h2 := (div_eq_iff (Nat.cast_ne_zero.mpr r₂.den_nz)).mp (Rat.num_div_den r₂)
      rw [mulVec_add, mulVec_smul, mulVec_smul, show (p : ℚ) = (D : ℚ) * r₁ by
          simp only [p, D, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, h1]; ring,
        show (q : ℚ) = (D : ℚ) * r₂ by
          simp only [q, D, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, h2]; ring,
        ← smul_smul, ← smul_smul, ← smul_add]; congr 1; simp [y, r₁, r₂, sub_eq_add_neg]
    have hTy : formTransvectionGL Qℚ hQ_alt y ((D : ℚ) ^ 2 * (N₁ : ℚ)) ∈ Γℚ := by
      rw [← formTransvectionGL_smul_left, hDy,
        ← conj_formTransvectionGL_of_mem_formIsometrySubgroup hQ_alt (hΓℚ hγ)]
      exact mul_mem (mul_mem hγ (hplane_transv p q)) (inv_mem hγ)
    have hcomm_y := commutator_formTransvectionGL_formPairTransv_mul hQ_alt hey horth
      ((D : ℚ) ^ 2 * (N₁ : ℚ)) d₁ 0
    simp only [formTransvectionGL_zero_right, mul_one] at hcomm_y
    exact ⟨hey, clear_central_part hQ_alt hey ht₁
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hD_ne) hN₁_ne) hd₁) hyw)
      _ hT₁ (hcomm_y ▸ hcomm hTy hPx₁₂)⟩
  obtain ⟨f_raw, hf_raw⟩ : ∃ f, e₀ ⬝ᵥ (Qℚ *ᵥ f) ≠ 0 := by
    by_contra! hall; exact hx₁_ne (hnd.1 e₀ fun y ↦ by rw [Matrix.toBilin'_apply']; exact hall y)
  set f₀ := (-(e₀ ⬝ᵥ (Qℚ *ᵥ f_raw))⁻¹) • f_raw
  have hef₀ : e₀ ⬝ᵥ (Qℚ *ᵥ f₀) = -1 := by
    simp only [f₀, mulVec_smul, dotProduct_smul, smul_eq_mul, neg_mul, inv_mul_cancel₀ hf_raw]
  have hGood_all : ∀ z : Fin (m + m) → ℚ, e₀ ⬝ᵥ (Qℚ *ᵥ z) = 0 → z ∈ Good := by
    by_contra! hnot; obtain ⟨z_out, hz_out_o, hz_out_n⟩ := hnot
    have hGood_lt : Good < (Matrix.toBilin' Qℚ).orthogonal (Submodule.span ℚ {e₀}) :=
      lt_of_le_of_ne
        (fun z hz ↦ LinearMap.BilinForm.mem_orthogonal_iff.mpr fun x hx ↦ by
          obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
          simp [Matrix.toBilin'_apply', hz.1])
        (fun heq ↦ hz_out_n (heq ▸ LinearMap.BilinForm.mem_orthogonal_iff.mpr fun x hx ↦ by
          obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
          simp [Matrix.toBilin'_apply', hz_out_o]))
    have hfin_G := LinearMap.BilinForm.finrank_add_finrank_orthogonal hQ_alt.isRefl Good
    have hfin_e := LinearMap.BilinForm.finrank_add_finrank_orthogonal hQ_alt.isRefl
      (Submodule.span ℚ ({e₀} : Set (Fin (m + m) → ℚ)))
    rw [LinearMap.BilinForm.orthogonal_top_eq_bot hnd, inf_bot_eq, finrank_bot, add_zero]
      at hfin_G hfin_e
    have := Submodule.finrank_lt_finrank_of_lt hGood_lt
    have := finrank_span_singleton (K := ℚ) hx₁_ne
    obtain ⟨ξ, hξ_mem, hξ_not⟩ : ∃ ξ ∈ (Matrix.toBilin' Qℚ).orthogonal Good,
        ξ ∉ Submodule.span ℚ ({e₀} : Set (Fin (m + m) → ℚ)) := by
      by_contra! hsub; have := Submodule.finrank_mono hsub; omega
    have heξ : e₀ ⬝ᵥ (Qℚ *ᵥ ξ) = 0 := by
      simpa [Matrix.toBilin'_apply'] using
        (LinearMap.BilinForm.mem_orthogonal_iff.mp hξ_mem) e₀ he_Good
    have hwAξ : wA ⬝ᵥ (Qℚ *ᵥ ξ) = 0 := by
      simpa [Matrix.toBilin'_apply'] using
        (LinearMap.BilinForm.mem_orthogonal_iff.mp hξ_mem) wA hwA_Good
    obtain ⟨z₁, hz₁_o, hz₁_ξ⟩ : ∃ z₁, e₀ ⬝ᵥ (Qℚ *ᵥ z₁) = 0 ∧ z₁ ⬝ᵥ (Qℚ *ᵥ ξ) ≠ 0 := by
      by_contra! hall
      exact hξ_not ((eq_smul_of_forall_orth_eq_zero hQ_detℚ hef₀ fun y hy ↦ by
        rw [dotProduct_mulVec_antisymm_of_isAlt hQ_alt y ξ, hall y hy, neg_zero]) ▸
          Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    obtain ⟨z₂, hz₂_o, hz₂_wA⟩ : ∃ z₂, e₀ ⬝ᵥ (Qℚ *ᵥ z₂) = 0 ∧ z₂ ⬝ᵥ (Qℚ *ᵥ wA) ≠ 0 := by
      by_contra! hall
      have hdep := eq_smul_of_forall_orth_eq_zero hQ_detℚ hef₀ fun y hy ↦ by
        rw [dotProduct_mulVec_antisymm_of_isAlt hQ_alt y wA, hall y hy, neg_zero]
      have hpair := (LinearIndependent.pair_iff.mp hli) (-(wA ⬝ᵥ (Qℚ *ᵥ f₀))) (-1) (by
        rw [← hdep, neg_one_smul, add_neg_cancel])
      exact neg_ne_zero.mpr one_ne_zero hpair.2
    have hfe₀ : f₀ ⬝ᵥ (Qℚ *ᵥ e₀) = 1 := by
      rw [dotProduct_mulVec_antisymm_of_isAlt hQ_alt e₀ f₀, hef₀, neg_neg]
    have hproj : ∀ x, e₀ ⬝ᵥ (Qℚ *ᵥ x) = 0 →
        e₀ ⬝ᵥ (Qℚ *ᵥ (x - (f₀ ⬝ᵥ (Qℚ *ᵥ x)) • e₀)) = 0 ∧
        f₀ ⬝ᵥ (Qℚ *ᵥ (x - (f₀ ⬝ᵥ (Qℚ *ᵥ x)) • e₀)) = 0 := fun x hx ↦
      ⟨by simp [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, hx,
          dotProduct_mulVec_self_of_isAlt hQ_alt],
       by simp [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, hfe₀]⟩
    set z₁' := z₁ - (f₀ ⬝ᵥ (Qℚ *ᵥ z₁)) • e₀
    set z₂' := z₂ - (f₀ ⬝ᵥ (Qℚ *ᵥ z₂)) • e₀
    have hz₁'_o := hproj z₁ hz₁_o; have hz₂'_o := hproj z₂ hz₂_o
    have hz₁'_ξ : z₁' ⬝ᵥ (Qℚ *ᵥ ξ) ≠ 0 := by
      simpa [z₁', sub_dotProduct, smul_dotProduct, heξ] using hz₁_ξ
    have hz₂'_wA : z₂' ⬝ᵥ (Qℚ *ᵥ wA) ≠ 0 := by
      simpa [z₂', sub_dotProduct, smul_dotProduct, horth] using hz₂_wA
    obtain ⟨z, hze, hzf, hzw, hzξ⟩ : ∃ z, e₀ ⬝ᵥ (Qℚ *ᵥ z) = 0 ∧ f₀ ⬝ᵥ (Qℚ *ᵥ z) = 0 ∧
        z ⬝ᵥ (Qℚ *ᵥ wA) ≠ 0 ∧ z ⬝ᵥ (Qℚ *ᵥ ξ) ≠ 0 := by
      by_cases h1 : z₁' ⬝ᵥ (Qℚ *ᵥ wA) ≠ 0
      · exact ⟨z₁', hz₁'_o.1, hz₁'_o.2, h1, hz₁'_ξ⟩
      · by_cases h2 : z₂' ⬝ᵥ (Qℚ *ᵥ ξ) ≠ 0
        · exact ⟨z₂', hz₂'_o.1, hz₂'_o.2, hz₂'_wA, h2⟩
        · push Not at h1 h2
          exact ⟨z₁' + z₂', by rw [mulVec_add, dotProduct_add, hz₁'_o.1, hz₂'_o.1, add_zero],
            by rw [mulVec_add, dotProduct_add, hz₁'_o.2, hz₂'_o.2, add_zero],
            by rw [add_dotProduct, h1, zero_add]; exact hz₂'_wA,
            by rw [add_dotProduct, h2, add_zero]; exact hz₁'_ξ⟩
    have hli_fz : LinearIndependent ℚ ![f₀, z] := LinearIndependent.pair_iff.mpr fun a b hab ↦ by
      have ha0 : a = 0 := by
        simpa [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, hef₀, hze] using
          congrArg (fun x ↦ e₀ ⬝ᵥ (Qℚ *ᵥ x)) hab
      subst ha0; simp only [zero_smul, zero_add, smul_eq_zero] at hab
      exact ⟨rfl, hab.resolve_right fun hz0 ↦ hzw (by rw [hz0, zero_dotProduct])⟩
    obtain ⟨g, hg_Sp, hge, hgw⟩ :=
      exists_mem_formIsometrySubgroup_mulVec_pair hm hQ_alt hQ_detℚ hli horth hli_fz hzf
    have heval_y : ∀ (M : Matrix (Fin (m + m)) (Fin (m + m)) ℚ) (u' : Fin (m + m) → ℚ),
        MvPolynomial.eval (fun ij ↦ M ij.1 ij.2)
          (mvOmega Qℚ e₀ e₀ * mvOmega Qℚ u' wA - mvOmega Qℚ e₀ wA * mvOmega Qℚ u' e₀) =
        ((e₀ ⬝ᵥ (Qℚ *ᵥ (M *ᵥ wA))) • (M *ᵥ e₀) - (e₀ ⬝ᵥ (Qℚ *ᵥ (M *ᵥ e₀))) • (M *ᵥ wA)) ⬝ᵥ
          (Qℚ *ᵥ u') := fun M u' ↦ by
      simp only [map_sub, map_mul, eval_mvOmega, sub_dotProduct, smul_dotProduct, smul_eq_mul,
        dotProduct_mulVec_antisymm_of_isAlt hQ_alt u' (M *ᵥ e₀),
        dotProduct_mulVec_antisymm_of_isAlt hQ_alt u' (M *ᵥ wA)]; ring
    obtain ⟨γ, hγ, hPγ⟩ :=
      GeneralLinearGroup.exists_mem_eval_ne_zero_of_isZariskiDenseIn_formIsometrySubgroup hdense
        hg_Sp (P := (mvOmega Qℚ e₀ e₀ * mvOmega Qℚ wA wA - mvOmega Qℚ e₀ wA * mvOmega Qℚ wA e₀) *
          (mvOmega Qℚ e₀ e₀ * mvOmega Qℚ ξ wA - mvOmega Qℚ e₀ wA * mvOmega Qℚ ξ e₀)) (by
        rw [map_mul, heval_y, heval_y, hge, hgw, hze, hef₀, zero_smul, zero_sub, neg_one_smul,
          neg_neg]; exact mul_ne_zero hzw hzξ)
    rw [map_mul, heval_y, heval_y] at hPγ
    have h0 := (LinearMap.BilinForm.mem_orthogonal_iff.mp hξ_mem) _
      (hy_Good γ hγ (left_ne_zero_of_mul hPγ))
    rw [Matrix.toBilin'_apply'] at h0; exact right_ne_zero_of_mul hPγ h0
  -- Step 4: pass to `posHeisenbergPowerSubgroup` and `negHeisenbergPowerSubgroup` at `N` and
  -- apply Tits–Mennicke + rational conjugation transfer.
  obtain ⟨P₁, hP₁J, hP₁e, _⟩ := exists_gl_symplecticBasis_pair h0_lt hQ_alt hQ_detℚ hef₀
  obtain ⟨P₂, hP₂J, hP₂e, _⟩ := exists_gl_symplecticBasis_pair h0_lt hQ_alt hQ_detℚ (e₀ := f₀)
    (f₀ := -e₀) (by rw [mulVec_neg, dotProduct_neg, dotProduct_mulVec_antisymm_of_isAlt hQ_alt
      e₀ f₀, hef₀, neg_neg])
  have hP21 : ((P₂ * P₁⁻¹ : GL _ ℚ) : Matrix _ _ ℚ) *ᵥ e₀ = f₀ := by
    rw [Units.val_mul, ← hP₁e, mulVec_mulVec, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one, hP₂e]
  obtain ⟨δ, hδ, hδ_ne⟩ :=
    GeneralLinearGroup.exists_mem_eval_ne_zero_of_isZariskiDenseIn_formIsometrySubgroup hdense
      (mul_inv_mem_formIsometrySubgroup_of_congr hP₁J hP₂J) (P := mvOmega Qℚ e₀ e₀)
      (by rw [eval_mvOmega, hP21, hef₀]; norm_num)
  rw [eval_mvOmega] at hδ_ne
  set s₀ : ℚ := -(e₀ ⬝ᵥ (Qℚ *ᵥ ((δ : Matrix _ _ ℚ) *ᵥ e₀)))⁻¹
  have hs₀_ne : s₀ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hδ_ne)
  set f₀' : Fin (m + m) → ℚ := s₀ • ((δ : Matrix (Fin (m + m)) (Fin (m + m)) ℚ) *ᵥ e₀)
  have hef' : e₀ ⬝ᵥ (Qℚ *ᵥ f₀') = -1 := by
    simp only [f₀', s₀, mulVec_smul, dotProduct_smul, smul_eq_mul, neg_mul, inv_mul_cancel₀ hδ_ne]
  have hδe : (δ : Matrix _ _ ℚ) *ᵥ e₀ = s₀⁻¹ • f₀' := by
    simp [f₀', smul_smul, inv_mul_cancel₀ hs₀_ne]
  obtain ⟨P, hPJ, hPe₀, hPf₀⟩ := exists_gl_symplecticBasis_pair h0_lt hQ_alt hQ_detℚ hef'
  let eB : Fin m → Fin (m + m) → ℚ :=
    fun j ↦ (P : Matrix _ _ ℚ) *ᵥ Pi.single (TauCeti.GLSymplecticFin.inlIdx m j) 1
  let fB : Fin m → Fin (m + m) → ℚ :=
    fun j ↦ (P : Matrix _ _ ℚ) *ᵥ Pi.single (TauCeti.GLSymplecticFin.inrIdx m j) 1
  have heB_orth : ∀ j : Fin m, ⟨0, h0_lt⟩ ≠ j → e₀ ⬝ᵥ (Qℚ *ᵥ eB j) = 0 ∧
      e₀ ⬝ᵥ (Qℚ *ᵥ fB j) = 0 ∧ f₀' ⬝ᵥ (Qℚ *ᵥ eB j) = 0 ∧ f₀' ⬝ᵥ (Qℚ *ᵥ fB j) = 0 := fun j hj ↦ by
    rw [← hPe₀, ← hPf₀]
    exact ⟨dotProduct_mulVec_single_eq_zero_of_congr_JFin hPJ _ _ (JFin_inlIdx_inlIdx _ _),
      dotProduct_mulVec_single_eq_zero_of_congr_JFin hPJ _ _ (JFin_inlIdx_inrIdx hj),
      dotProduct_mulVec_eq_zero_symm_of_isAlt hQ_alt
        (dotProduct_mulVec_single_eq_zero_of_congr_JFin hPJ _ _ (JFin_inlIdx_inrIdx hj.symm)),
      dotProduct_mulVec_single_eq_zero_of_congr_JFin hPJ _ _ (JFin_inrIdx_inrIdx _ _)⟩
  have hTf₀' : formTransvectionGL Qℚ hQ_alt f₀' (s₀⁻¹ ^ 2 * a₀) ∈ Γℚ := by
    have hconj := conj_formTransvectionGL_of_mem_formIsometrySubgroup hQ_alt (hΓℚ hδ) e₀ a₀
    rw [hδe, formTransvectionGL_smul_left] at hconj
    exact hconj ▸ mul_mem (mul_mem hδ hT₁) (inv_mem hδ)
  have hneg_pair : ∀ z : Fin (m + m) → ℚ, f₀' ⬝ᵥ (Qℚ *ᵥ z) = 0 →
      ∃ b : ℚ, b ≠ 0 ∧ formPairTransv Qℚ hQ_alt f₀' z b ∈ Γℚ := fun z hz ↦ by
    set δi : Matrix _ _ ℚ := (δ⁻¹ : GL (Fin (m + m)) ℚ).val
    have hδi : (δ : Matrix _ _ ℚ) *ᵥ (δi *ᵥ z) = z := by
      rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
    have hδz : e₀ ⬝ᵥ (Qℚ *ᵥ (δi *ᵥ z)) = 0 := by
      have hiso : ((δ : Matrix _ _ ℚ) *ᵥ e₀) ⬝ᵥ (Qℚ *ᵥ ((δ : Matrix _ _ ℚ) *ᵥ (δi *ᵥ z))) =
          e₀ ⬝ᵥ (Qℚ *ᵥ (δi *ᵥ z)) := by
        rw [dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, ← dotProduct_mulVec,
          mulVec_mulVec, GeneralLinearGroup.mem_formIsometrySubgroup_iff.mp (hΓℚ hδ)]
      rw [← hiso, hδi]
      exact (mul_eq_zero.mp (by simpa [f₀', smul_dotProduct, smul_eq_mul] using hz)).resolve_left
        hs₀_ne
    obtain ⟨b, hb, hPb⟩ := (hGood_all (δi *ᵥ z) hδz).2
    have hconj := conj_formPairTransv_of_mem_formIsometrySubgroup hQ_alt (hΓℚ hδ) e₀ (δi *ᵥ z) b
    rw [hδi, hδe, formPairTransv_smul_left hQ_alt hz] at hconj
    exact ⟨s₀⁻¹ * b, mul_ne_zero (inv_ne_zero hs₀_ne) hb,
      hconj ▸ mul_mem (mul_mem hδ hPb) (inv_mem hδ)⟩
  have hq4 : ∀ j : Fin m, ∃ b : Fin 4 → ℚ, (∀ k, b k ≠ 0) ∧ (⟨0, h0_lt⟩ ≠ j →
      formPairTransv Qℚ hQ_alt e₀ (eB j) (b 0) ∈ Γℚ ∧
      formPairTransv Qℚ hQ_alt e₀ (fB j) (b 1) ∈ Γℚ ∧
      formPairTransv Qℚ hQ_alt f₀' (eB j) (b 2) ∈ Γℚ ∧
      formPairTransv Qℚ hQ_alt f₀' (fB j) (b 3) ∈ Γℚ) := by
    intro j; by_cases hj : ⟨0, h0_lt⟩ ≠ j
    · obtain ⟨o1, o2, o3, o4⟩ := heB_orth j hj
      obtain ⟨b0, hb0, h0⟩ := (hGood_all _ o1).2; obtain ⟨b1, hb1, h1⟩ := (hGood_all _ o2).2
      obtain ⟨b2, hb2, h2⟩ := hneg_pair _ o3; obtain ⟨b3, hb3, h3⟩ := hneg_pair _ o4
      exact ⟨![b0, b1, b2, b3], fun k ↦ by fin_cases k <;> assumption, fun _ ↦ ⟨h0, h1, h2, h3⟩⟩
    · exact ⟨fun _ ↦ 1, fun _ ↦ one_ne_zero, fun h ↦ absurd h hj⟩
  choose b hb hbm using hq4
  set N : ℕ := a₀.num.natAbs * (s₀⁻¹ ^ 2 * a₀).num.natAbs *
    ∏ j : Fin m, ∏ k : Fin 4, (b j k).num.natAbs
  have hN_pos : 0 < N := Nat.mul_pos (Nat.mul_pos (pos_natAbs_num ht₁)
    (pos_natAbs_num (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hs₀_ne)) ht₁)))
    (Finset.prod_pos fun j _ ↦ Finset.prod_pos fun k _ ↦ pos_natAbs_num (hb j k))
  have hdvd : ∀ j k, (b j k).num.natAbs ∣ N := fun j k ↦ dvd_mul_of_dvd_right
    (dvd_trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ k))
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))) _
  have hpos_le := posHeisenbergPowerSubgroup_le_comap_of_mem (N := N) hQ_alt P hPJ (H := Γℚ)
    (fun _ ↦ hPe₀.symm ▸
      transv_natCast_mem hQ_alt hT₁ N (dvd_mul_of_dvd_left (dvd_mul_right _ _) _))
    (fun _ j hj ↦ hPe₀.symm ▸ pairTransv_natCast_mem hQ_alt (heB_orth j hj).2.1
      (hbm j hj).2.1 N (hdvd j 1))
    (fun _ j hj ↦ hPe₀.symm ▸ pairTransv_natCast_mem hQ_alt (heB_orth j hj).1
      (hbm j hj).1 N (hdvd j 0))
  have hneg_le := negHeisenbergPowerSubgroup_le_comap_of_mem (N := N) hQ_alt P hPJ (H := Γℚ)
    (fun _ ↦ hPf₀.symm ▸ transv_natCast_mem hQ_alt hTf₀' N
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))
    (fun _ j hj ↦ hPf₀.symm ▸ pairTransv_natCast_mem hQ_alt (heB_orth j hj.symm).2.2.1
      (hbm j hj.symm).2.2.1 N (hdvd j 2))
    (fun _ j hj ↦ hPf₀.symm ▸ pairTransv_natCast_mem hQ_alt (heB_orth j hj).2.2.2
      (hbm j hj).2.2.2 N (hdvd j 3))
  have := TauCeti.GLSymplecticFin.finiteIndex_sup_heisenbergPowerSubgroup hm hN_pos
  exact GeneralLinearGroup.isFormArithmetic_of_rat_conj_finiteIndex hΓ P hPJ
    (Subgroup.finiteIndex_of_le (sup_le hpos_le hneg_le))

private lemma clear_rat_vec_denoms {n : ℕ} (u : Fin n → ℚ) :
    ∃ (D : ℕ) (v : Fin n → ℤ), 0 < D ∧ (fun i ↦ (v i : ℚ)) = (D : ℚ) • u := by
  set D : ℕ := ∏ i : Fin n, (u i).den
  have hD : 0 < D := Finset.prod_pos fun i _ ↦ (u i).pos
  refine ⟨D, fun i ↦ (u i).num * (∏ j ∈ Finset.univ.erase i, (u j).den : ℤ), hD, funext fun i ↦ ?_⟩
  have hprod : (D : ℚ) = ((u i).den : ℚ) * ∏ j ∈ Finset.univ.erase i, ((u j).den : ℚ) := by
    simp only [D, Nat.cast_prod]; exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have hnum := (div_eq_iff (Nat.cast_ne_zero.mpr (u i).den_nz)).mp (Rat.num_div_den (u i))
  simp only [Int.cast_mul, Int.cast_prod, Int.cast_natCast, Pi.smul_apply, smul_eq_mul, hprod]
  rw [hnum]; ring

private lemma map_formTransvectionGL_int {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {Q' : Matrix (Fin n) (Fin n) ℚ} (hQQ' : Q.map (Int.castRingHom ℚ) = Q')
    (hQℤ : (Matrix.toBilin' Q).IsAlt) (hQ' : (Matrix.toBilin' Q').IsAlt)
    (v : Fin n → ℤ) (c : ℤ) :
    GeneralLinearGroup.map (Int.castRingHom ℚ) (formTransvectionGL Q hQℤ v c) =
      formTransvectionGL Q' hQ' (fun i ↦ (v i : ℚ)) (c : ℚ) := by
  refine Units.ext <| Matrix.ext fun i j ↦ ?_
  simp only [GeneralLinearGroup.map_apply, coe_formTransvectionGL, formTransvection_def,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, vecMul, dotProduct,
    ← hQQ', Matrix.map_apply, Int.coe_castRingHom, Int.cast_add, Int.cast_mul, Int.cast_sum]
  rw [Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- **Bajpai–Dona–Nitsche Lemma 1 (Necessity)**: for $m \ge 2$ and any nondegenerate integral
symplectic form $Q \in M_{2m}(\mathbb{Z})$, every form-arithmetic subgroup
$\Gamma \le \mathrm{Isom}_{\mathbb{Z}}(Q)$ contains two rational transvections
$T_{x_1}(t_1), T_{x_2}(t_2)$ ($t_1, t_2 \ne 0$) along linearly independent
$Q$-orthogonal directions $x_1, x_2 \in \mathbb{Q}^{2m}$. -/
theorem exists_two_orthogonal_transvections_of_isFormArithmetic {m : ℕ} (hm : 2 ≤ m)
    {Q : Matrix (Fin (m + m)) (Fin (m + m)) ℤ}
    (hQ_alt : (Matrix.toBilin' (Q.map (Int.castRingHom ℚ))).IsAlt)
    (hQ_det : Q.det ≠ 0)
    {Γ : Subgroup (GL (Fin (m + m)) ℤ)}
    (hΓ_arith : GeneralLinearGroup.IsFormArithmetic Q Γ) :
    ∃ (x₁ x₂ : Fin (m + m) → ℚ) (t₁ t₂ : ℚ),
      t₁ ≠ 0 ∧ t₂ ≠ 0 ∧ LinearIndependent ℚ ![x₁, x₂] ∧
      x₁ ⬝ᵥ (Q.map (Int.castRingHom ℚ) *ᵥ x₂) = 0 ∧
      formTransvectionGL (Q.map (Int.castRingHom ℚ)) hQ_alt x₁ t₁ ∈
        Γ.map (GeneralLinearGroup.map (Int.castRingHom ℚ)) ∧
      formTransvectionGL (Q.map (Int.castRingHom ℚ)) hQ_alt x₂ t₂ ∈
        Γ.map (GeneralLinearGroup.map (Int.castRingHom ℚ)) := by
  set Qℚ := Q.map (Int.castRingHom ℚ)
  have hQ_altℤ : (Matrix.toBilin' Q).IsAlt := fun v ↦ Int.cast_injective (α := ℚ) <| by
    have h := hQ_alt (fun i ↦ (v i : ℚ))
    simpa [Matrix.toBilin'_apply, dotProduct, mulVec, Qℚ] using h
  have hQ_detℚ : Qℚ.det ≠ 0 := by
    rw [show Qℚ = (Int.castRingHom ℚ).mapMatrix Q from rfl, ← RingHom.map_det]
    exact Int.cast_ne_zero.mpr hQ_det
  have hnd := LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr hQ_detℚ
  obtain ⟨r, b, hb⟩ := hQ_alt.exists_basis_toMatrix_eq_J hnd
  have hr_eq : r = m := by
    have hcard := Module.finrank_eq_card_basis b
    rw [Module.finrank_fin_fun, Fintype.card_sum, Fintype.card_fin] at hcard; omega
  subst r
  set u₁ := b (Sum.inl ⟨0, by omega⟩); set u₂ := b (Sum.inl ⟨1, by omega⟩)
  have hu_li : LinearIndependent ℚ ![u₁, u₂] := by
    rw [LinearIndependent.pair_iff]; intro c₁ c₂ hc
    have h01 : (Sum.inl ⟨0, by omega⟩ : Fin m ⊕ Fin m) ≠ Sum.inl ⟨1, by omega⟩ := by
      intro h; injection h with h'; simp [Fin.ext_iff] at h'
    have hc' : ∑ x : Fin m ⊕ Fin m,
        (if x = Sum.inl ⟨0, by omega⟩ then c₁
          else if x = Sum.inl ⟨1, by omega⟩ then c₂ else 0) • b x = 0 := by
      rw [Fintype.sum_eq_add _ _ h01]
      · simpa [u₁, u₂, h01.symm] using hc
      · rintro x ⟨hx1, hx2⟩; simp [hx1, hx2]
    have hcoeff := Fintype.linearIndependent_iff.mp b.linearIndependent _ hc'
    exact ⟨by simpa using hcoeff (Sum.inl ⟨0, by omega⟩),
      by simpa [h01.symm] using hcoeff (Sum.inl ⟨1, by omega⟩)⟩
  have hu_orth : u₁ ⬝ᵥ (Qℚ *ᵥ u₂) = 0 := by
    rw [← Matrix.toBilin'_apply', show Matrix.toBilin' Qℚ u₁ u₂ =
      LinearMap.BilinForm.toMatrix b (Matrix.toBilin' Qℚ)
        (Sum.inl ⟨0, by omega⟩) (Sum.inl ⟨1, by omega⟩) by
      rw [LinearMap.BilinForm.toMatrix_apply], hb]
    rfl
  obtain ⟨D₁, v₁, hD₁, hv₁_eq⟩ := clear_rat_vec_denoms u₁
  obtain ⟨D₂, v₂, hD₂, hv₂_eq⟩ := clear_rat_vec_denoms u₂
  set x₁ : Fin (m + m) → ℚ := fun i ↦ (v₁ i : ℚ)
  set x₂ : Fin (m + m) → ℚ := fun i ↦ (v₂ i : ℚ)
  have hx_li : LinearIndependent ℚ ![x₁, x₂] := by
    rw [LinearIndependent.pair_iff]; intro a b hab
    have hcomb := (LinearIndependent.pair_iff.mp hu_li) (a * (D₁ : ℚ)) (b * (D₂ : ℚ)) (by
      rw [← smul_eq_mul, smul_assoc, ← hv₁_eq, ← smul_eq_mul, smul_assoc, ← hv₂_eq]; exact hab)
    exact ⟨mul_eq_zero.mp hcomb.1 |>.resolve_right (Nat.cast_ne_zero.mpr hD₁.ne'),
      mul_eq_zero.mp hcomb.2 |>.resolve_right (Nat.cast_ne_zero.mpr hD₂.ne')⟩
  have hx_orth : x₁ ⬝ᵥ (Qℚ *ᵥ x₂) = 0 := by
    rw [hv₁_eq, hv₂_eq, smul_dotProduct, mulVec_smul, dotProduct_smul, hu_orth, smul_zero,
      smul_zero]
  have : (Γ.subgroupOf (GeneralLinearGroup.formIsometrySubgroup Q)).FiniteIndex :=
    (GeneralLinearGroup.isFormArithmetic_iff.mp hΓ_arith).2
  have hpow_mem : ∀ v : Fin (m + m) → ℤ, ∃ k : ℤ, k ≠ 0 ∧
      formTransvectionGL Qℚ hQ_alt (fun i ↦ (v i : ℚ)) (k : ℚ) ∈
        Γ.map (GeneralLinearGroup.map (Int.castRingHom ℚ)) := fun v ↦ by
    let T : GeneralLinearGroup.formIsometrySubgroup Q :=
      ⟨formTransvectionGL Q hQ_altℤ v 1, formTransvectionGL_mem_formIsometrySubgroup Q hQ_altℤ v 1⟩
    obtain ⟨a, b, hab, hq⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun k : ℤ ↦ (QuotientGroup.mk (T ^ k) :
        GeneralLinearGroup.formIsometrySubgroup Q ⧸
          Γ.subgroupOf (GeneralLinearGroup.formIsometrySubgroup Q)))
    have hmem_sub : T ^ (b - a) ∈ Γ.subgroupOf (GeneralLinearGroup.formIsometrySubgroup Q) := by
      have hdiv := QuotientGroup.eq.mp hq
      rwa [sub_eq_neg_add, _root_.zpow_add, _root_.zpow_neg]
    have hmem_Γ : formTransvectionGL Q hQ_altℤ v (b - a) ∈ Γ := by
      have h' : (T : GL (Fin (m + m)) ℤ) ^ (b - a) ∈ Γ := by
        rw [← Subgroup.coe_zpow]; exact Subgroup.mem_subgroupOf.mp hmem_sub
      rwa [show (T : GL (Fin (m + m)) ℤ) = formTransvectionGL Q hQ_altℤ v 1 from rfl,
        formTransvectionGL_zpow, Int.cast_id, mul_one] at h'
    exact ⟨b - a, sub_ne_zero.mpr hab.symm,
      ⟨formTransvectionGL Q hQ_altℤ v (b - a), hmem_Γ,
        map_formTransvectionGL_int rfl hQ_altℤ hQ_alt v (b - a)⟩⟩
  obtain ⟨k₁, hk₁, hk₁_mem⟩ := hpow_mem v₁
  obtain ⟨k₂, hk₂, hk₂_mem⟩ := hpow_mem v₂
  exact ⟨x₁, x₂, (k₁ : ℚ), (k₂ : ℚ), Int.cast_ne_zero.mpr hk₁, Int.cast_ne_zero.mpr hk₂,
    hx_li, hx_orth, hk₁_mem, hk₂_mem⟩

/-- **Bajpai–Dona–Nitsche Lemma 1**: for $m \ge 2$, a nondegenerate integral symplectic form
$Q \in M_{2m}(\mathbb{Z})$, and a Zariski-dense subgroup $\Gamma \le \mathrm{Isom}_{\mathbb{Z}}(Q)$,
$\Gamma$ is form-arithmetic relative to $Q$ if and only if $\Gamma$ contains two nontrivial
transvections along linearly independent $Q$-orthogonal rational directions. -/
theorem isFormArithmetic_iff_exists_two_orthogonal_transvections {m : ℕ} (hm : 2 ≤ m)
    {Q : Matrix (Fin (m + m)) (Fin (m + m)) ℤ}
    (hQ_alt : (Matrix.toBilin' (Q.map (Int.castRingHom ℚ))).IsAlt)
    (hQ_det : Q.det ≠ 0)
    {Γ : Subgroup (GL (Fin (m + m)) ℤ)} (hΓ : Γ ≤ GeneralLinearGroup.formIsometrySubgroup Q)
    (hdense : IsZariskiDenseIn
      (Units.val '' (Γ.map (GeneralLinearGroup.map (Int.castRingHom ℚ)) :
        Set (GL (Fin (m + m)) ℚ)))
      (Units.val '' (GeneralLinearGroup.formIsometrySubgroup (Q.map (Int.castRingHom ℚ)) :
        Set (GL (Fin (m + m)) ℚ)))) :
    GeneralLinearGroup.IsFormArithmetic Q Γ ↔
      ∃ (x₁ x₂ : Fin (m + m) → ℚ) (t₁ t₂ : ℚ),
        t₁ ≠ 0 ∧ t₂ ≠ 0 ∧ LinearIndependent ℚ ![x₁, x₂] ∧
        x₁ ⬝ᵥ (Q.map (Int.castRingHom ℚ) *ᵥ x₂) = 0 ∧
        formTransvectionGL (Q.map (Int.castRingHom ℚ)) hQ_alt x₁ t₁ ∈
          Γ.map (GeneralLinearGroup.map (Int.castRingHom ℚ)) ∧
        formTransvectionGL (Q.map (Int.castRingHom ℚ)) hQ_alt x₂ t₂ ∈
          Γ.map (GeneralLinearGroup.map (Int.castRingHom ℚ)) :=
  ⟨fun h ↦ exists_two_orthogonal_transvections_of_isFormArithmetic hm hQ_alt hQ_det h,
   fun ⟨_, _, _, _, ht₁, ht₂, hli, horth, hT₁, hT₂⟩ ↦
     isFormArithmetic_of_two_orthogonal_transvections hm hQ_alt hQ_det hΓ hdense ht₁ ht₂ hli horth
       hT₁ hT₂⟩

end FiniteIndexCriterion

/-! ### 3. Non-vacuity and low-rank sharpness witnesses -/

section Witnesses

private def glToLinEquiv (n : ℕ) : GL (Fin n) ℚ ≃* ((Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ)) :=
  GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv ℚ (Fin n → ℚ))

private lemma glToLinEquiv_apply (n : ℕ) (g : GL (Fin n) ℚ) (x : Fin n → ℚ) :
    glToLinEquiv n g x = (g : Matrix (Fin n) (Fin n) ℚ) *ᵥ x := rfl

private lemma mem_formIsometrySubgroup_iff_glToLinEquiv {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℚ} {g : GL (Fin n) ℚ} :
    g ∈ GeneralLinearGroup.formIsometrySubgroup Q ↔
      glToLinEquiv n g ∈ (Matrix.toBilin' Q).isometryGroup := by
  rw [GeneralLinearGroup.mem_formIsometrySubgroup_iff, LinearMap.BilinForm.mem_isometryGroup_iff]
  have hmul : ∀ x y : Fin n → ℚ, ((g : Matrix _ _ ℚ) *ᵥ x) ⬝ᵥ (Q *ᵥ ((g : Matrix _ _ ℚ) *ᵥ y)) =
      x ⬝ᵥ (((g : Matrix _ _ ℚ)ᵀ * Q * (g : Matrix _ _ ℚ)) *ᵥ y) := fun x y ↦ by
    rw [dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, ← dotProduct_mulVec, mulVec_mulVec]
  refine ⟨fun h x y ↦ by simp only [glToLinEquiv_apply, toBilin'_apply', hmul, h],
    fun h ↦ Matrix.ext fun i j ↦ ?_⟩
  have hij := h (Pi.single i 1) (Pi.single j 1)
  rw [glToLinEquiv_apply, glToLinEquiv_apply, toBilin'_apply', toBilin'_apply', hmul] at hij
  simpa [mulVec_single_one, single_dotProduct] using hij

private lemma glToLinEquiv_formTransvectionGL {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℚ}
    (hQ : (Matrix.toBilin' Q).IsAlt) (v : Fin n → ℚ) (c : ℚ) :
    glToLinEquiv n (formTransvectionGL Q hQ v c) = hQ.symplecticTransvection v c := by
  ext x; rw [glToLinEquiv_apply, coe_formTransvectionGL, formTransvection_mulVec,
    LinearMap.BilinForm.symplecticTransvection_apply, Matrix.toBilin'_apply']

/-- For every rank $m \in \mathbb{N}$, the integral symplectic group
`formIsometrySubgroup (TauCeti.JFin m ℤ)` is Zariski-dense in
`formIsometrySubgroup (TauCeti.JFin m ℚ)`. -/
theorem isZariskiDenseIn_formIsometrySubgroup_JFin_rat (m : ℕ) :
    IsZariskiDenseIn
      (Units.val '' ((GeneralLinearGroup.formIsometrySubgroup (TauCeti.JFin m ℤ)).map
        (GeneralLinearGroup.map (Int.castRingHom ℚ)) : Set (GL (Fin (m + m)) ℚ)))
      (Units.val '' (GeneralLinearGroup.formIsometrySubgroup (TauCeti.JFin m ℚ) :
        Set (GL (Fin (m + m)) ℚ))) := by
  have hJ_map : (TauCeti.JFin m ℤ).map (Int.castRingHom ℚ) = TauCeti.JFin m ℚ :=
    TauCeti.JFin_map m (Int.castRingHom ℚ)
  have hJℚ_alt : (Matrix.toBilin' (TauCeti.JFin m ℚ)).IsAlt :=
    isAlt_toBilin'_of_transpose_eq_neg (TauCeti.JFin_transpose m ℚ)
  have hJℤ_alt : (Matrix.toBilin' (TauCeti.JFin m ℤ)).IsAlt := fun v ↦ by
    rw [Matrix.toBilin'_apply']; exact TauCeti.dotProduct_JFin_mulVec_self v
  have hJ_unit : IsUnit (TauCeti.JFin m ℚ) := TauCeti.isUnit_JFin m ℚ
  have hJ_nd : (Matrix.toBilin' (TauCeti.JFin m ℚ)).Nondegenerate :=
    Matrix.nondegenerate_toBilin'_iff.mpr (TauCeti.nondegenerate_JFin (m := m) (R := ℚ))
  set Γℚ := (GeneralLinearGroup.formIsometrySubgroup (TauCeti.JFin m ℤ)).map
    (GeneralLinearGroup.map (Int.castRingHom ℚ))
  have hΓℚ : Γℚ ≤ GeneralLinearGroup.formIsometrySubgroup (TauCeti.JFin m ℚ) := by
    rintro _ ⟨g, hg, rfl⟩
    rw [← hJ_map]
    exact GeneralLinearGroup.map_mem_formIsometrySubgroup _ hg
  rw [← GeneralLinearGroup.formZariskiClosure_eq_formIsometrySubgroup_iff_isZariskiDenseIn
    (TauCeti.JFin m ℚ) hJ_unit Γℚ hΓℚ]
  refine le_antisymm (GeneralLinearGroup.formZariskiClosure_le_formIsometrySubgroup _ _ _ _)
    fun γ hγ ↦ ?_
  have htr : ∀ (v : Fin (m + m) → ℚ) (t : ℚ),
      formTransvectionGL (TauCeti.JFin m ℚ) hJℚ_alt v t ∈
        GeneralLinearGroup.formZariskiClosure (TauCeti.JFin m ℚ) hJ_unit Γℚ hΓℚ := fun v t ↦ by
    obtain ⟨D, vℤ, hD, hv_eq⟩ := clear_rat_vec_denoms v
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    have hvℤ_mem : formTransvectionGL (TauCeti.JFin m ℚ) hJℚ_alt (fun i ↦ (vℤ i : ℚ)) 1 ∈ Γℚ := by
      refine ⟨formTransvectionGL (TauCeti.JFin m ℤ) hJℤ_alt vℤ 1,
        formTransvectionGL_mem_formIsometrySubgroup _ hJℤ_alt vℤ 1, ?_⟩
      simpa only [Int.cast_one] using map_formTransvectionGL_int hJ_map hJℤ_alt hJℚ_alt vℤ 1
    have hclos := GeneralLinearGroup.formTransvectionGL_mem_formZariskiClosure_of_mem hJ_unit
      hJℚ_alt hΓℚ one_ne_zero hvℤ_mem ((D : ℚ)⁻¹ ^ 2 * t)
    have hv_inv : (D : ℚ)⁻¹ • (fun i ↦ (vℤ i : ℚ)) = v := (inv_smul_eq_iff₀ hD_ne).mpr hv_eq
    rwa [← formTransvectionGL_smul_left, hv_inv] at hclos
  have htr_le : hJℚ_alt.transvectionSubgroup ≤
      (GeneralLinearGroup.formZariskiClosure (TauCeti.JFin m ℚ) hJ_unit Γℚ hΓℚ).map
        (glToLinEquiv (m + m)).toMonoidHom := by
    rw [LinearMap.BilinForm.transvectionSubgroup_def, Subgroup.closure_le]
    rintro _ ⟨v, c, rfl⟩
    exact ⟨formTransvectionGL (TauCeti.JFin m ℚ) hJℚ_alt v c, htr v c,
      glToLinEquiv_formTransvectionGL hJℚ_alt v c⟩
  have hγ_iso := mem_formIsometrySubgroup_iff_glToLinEquiv.mp hγ
  rw [← LinearMap.BilinForm.transvectionSubgroup_eq_isometryGroup hJℚ_alt hJ_nd] at hγ_iso
  obtain ⟨γ', hγ'_mem, hγ'_eq⟩ := htr_le hγ_iso
  exact (glToLinEquiv (m + m)).injective hγ'_eq ▸ hγ'_mem

/-- **Positive non-vacuity witness ($m = 2$)**: `TauCeti.JFin 2 ℤ` and
`formIsometrySubgroup (TauCeti.JFin 2 ℤ)` satisfy all hypotheses of
`Matrix.isFormArithmetic_iff_exists_two_orthogonal_transvections`, with explicit orthogonal
transvection witnesses along `eVec 2 0` and `eVec 2 1`. -/
theorem isFormArithmetic_JFin_two_two_orthogonal_transvections :
    let Q := TauCeti.JFin 2 ℤ
    let Γ := GeneralLinearGroup.formIsometrySubgroup Q
    have hQ_alt : (Matrix.toBilin' (Q.map (Int.castRingHom ℚ))).IsAlt := by
      rw [TauCeti.JFin_map]
      exact isAlt_toBilin'_of_transpose_eq_neg (TauCeti.JFin_transpose 2 ℚ)
    Q.det ≠ 0 ∧
      IsZariskiDenseIn
        (Units.val '' (Γ.map (GeneralLinearGroup.map (Int.castRingHom ℚ)) :
          Set (GL (Fin (2 + 2)) ℚ)))
        (Units.val '' (GeneralLinearGroup.formIsometrySubgroup (Q.map (Int.castRingHom ℚ)) :
          Set (GL (Fin (2 + 2)) ℚ))) ∧
      GeneralLinearGroup.IsFormArithmetic Q Γ ∧
      ∃ (x₁ x₂ : Fin (2 + 2) → ℚ) (t₁ t₂ : ℚ),
        t₁ ≠ 0 ∧ t₂ ≠ 0 ∧ LinearIndependent ℚ ![x₁, x₂] ∧
        x₁ ⬝ᵥ (Q.map (Int.castRingHom ℚ) *ᵥ x₂) = 0 ∧
        formTransvectionGL (Q.map (Int.castRingHom ℚ)) hQ_alt x₁ t₁ ∈
          Γ.map (GeneralLinearGroup.map (Int.castRingHom ℚ)) ∧
        formTransvectionGL (Q.map (Int.castRingHom ℚ)) hQ_alt x₂ t₂ ∈
          Γ.map (GeneralLinearGroup.map (Int.castRingHom ℚ)) := by
  intro Q Γ hQ_alt
  have hQ_altℤ : (Matrix.toBilin' Q).IsAlt := fun v ↦ by
    rw [Matrix.toBilin'_apply']; exact TauCeti.dotProduct_JFin_mulVec_self v
  have hQ_det : Q.det ≠ 0 := by
    dsimp only [Q]
    rw [TauCeti.JFin_eq_submatrix, Matrix.det_submatrix_equiv_self]
    exact (Matrix.isUnit_det_J (Fin 2) ℤ).ne_zero
  have hdense : IsZariskiDenseIn
      (Units.val '' (Γ.map (GeneralLinearGroup.map (Int.castRingHom ℚ)) :
        Set (GL (Fin (2 + 2)) ℚ)))
      (Units.val '' (GeneralLinearGroup.formIsometrySubgroup (Q.map (Int.castRingHom ℚ)) :
        Set (GL (Fin (2 + 2)) ℚ))) := by
    rw [TauCeti.JFin_map]
    exact isZariskiDenseIn_formIsometrySubgroup_JFin_rat 2
  exact ⟨hQ_det, hdense,
    isFormArithmetic_of_two_orthogonal_transvections (by decide : 2 ≤ 2) hQ_alt hQ_det le_rfl
      hdense one_ne_zero one_ne_zero
      (x₁ := fun i ↦ ((TauCeti.GLSymplecticFin.eVec 2 0 i : ℤ) : ℚ))
      (x₂ := fun i ↦ ((TauCeti.GLSymplecticFin.eVec 2 1 i : ℤ) : ℚ))
      (LinearIndependent.pair_iff.mpr fun a b hab ↦ by
        have h0 := congrFun hab (TauCeti.GLSymplecticFin.inlIdx 2 0)
        have h1 := congrFun hab (TauCeti.GLSymplecticFin.inlIdx 2 1)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          TauCeti.GLSymplecticFin.eVec_inl] at h0 h1
        have h01 : (0 : Fin 2) ≠ 1 := by decide
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [ite_true, h01, h10, ite_false, Int.cast_one, Int.cast_zero, mul_one, mul_zero,
          add_zero, zero_add] at h0 h1
        exact ⟨h0, h1⟩)
      (by
        have h0 := congrArg (Int.cast (R := ℚ)) <|
          (TauCeti.GLSymplecticFin.sympForm_def (TauCeti.GLSymplecticFin.eVec 2 0)
            (TauCeti.GLSymplecticFin.eVec 2 1)).symm.trans
            (TauCeti.GLSymplecticFin.sympForm_eVec_eVec (m := 2) 0 1)
        simpa [Q, dotProduct, mulVec, Int.cast_sum, Int.cast_mul] using h0)
      ⟨formTransvectionGL Q hQ_altℤ (TauCeti.GLSymplecticFin.eVec 2 0) 1,
        formTransvectionGL_mem_formIsometrySubgroup Q hQ_altℤ _ 1,
        by simpa only [Int.cast_one] using map_formTransvectionGL_int rfl hQ_altℤ hQ_alt _ 1⟩
      ⟨formTransvectionGL Q hQ_altℤ (TauCeti.GLSymplecticFin.eVec 2 1) 1,
        formTransvectionGL_mem_formIsometrySubgroup Q hQ_altℤ _ 1,
        by simpa only [Int.cast_one] using map_formTransvectionGL_int rfl hQ_altℤ hQ_alt _ 1⟩,
    exists_two_orthogonal_transvections_of_isFormArithmetic (by decide : 2 ≤ 2) hQ_alt hQ_det
      (GeneralLinearGroup.isFormArithmetic_self Q)⟩

/-- **Rank-one sharpness witness ($m = 1$)**: over any field `K`, for any nondegenerate alternating
form `Q : Matrix (Fin 2) (Fin 2) K`, there do not exist two linearly independent `Q`-orthogonal
vectors `x₁, x₂ : Fin 2 → K`. Hence the hypothesis `2 ≤ m` in
`Matrix.isFormArithmetic_iff_exists_two_orthogonal_transvections` is sharp. -/
theorem not_exists_two_orthogonal_vectors_fin_two {K : Type*} [Field K]
    {Q : Matrix (Fin 2) (Fin 2) K} (hQ_alt : (Matrix.toBilin' Q).IsAlt) (hQ_det : Q.det ≠ 0) :
    ¬ ∃ x₁ x₂ : Fin 2 → K, LinearIndependent K ![x₁, x₂] ∧ x₁ ⬝ᵥ (Q *ᵥ x₂) = 0 := by
  rintro ⟨x₁, x₂, hli, horth⟩
  have hspan : Submodule.span K (Set.range ![x₁, x₂]) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, Module.finrank_fin_fun])
  have hnd := LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr hQ_det
  refine hli.ne_zero 0 (hnd.1 x₁ fun y ↦ ?_)
  have hy : y ∈ Submodule.span K (Set.range ![x₁, x₂]) := hspan ▸ Submodule.mem_top
  rw [Matrix.range_cons_cons_empty] at hy
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hy
  rw [Matrix.toBilin'_apply', mulVec_add, mulVec_smul, mulVec_smul, dotProduct_add,
    dotProduct_smul, dotProduct_smul, dotProduct_mulVec_self_of_isAlt hQ_alt, horth, smul_zero,
    smul_zero, add_zero]

end Witnesses

end Matrix
