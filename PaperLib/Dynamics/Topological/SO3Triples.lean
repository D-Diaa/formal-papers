module

public import PaperLib.Dynamics.Topological.UnitaryLieSubgroups
public import Mathlib.Analysis.Normed.Algebra.QuaternionExponential
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Unit Quaternions and $\mathfrak{so}(3)$-Triples in Unitary Subgroups

Basic Lie-theoretic properties of the unit Hamilton quaternions $\mathcal{U}(\mathbb{H}) \simeq
\mathrm{SU}(2)$ and skew-adjoint $\mathfrak{so}(3)$-triples on a finite-dimensional complex
Hilbert space $V$:

1. **Unit quaternions**: surjectivity of $\exp$ from pure imaginary quaternions onto
   $\mathcal{U}(\mathbb{H})$, connectedness and non-commutativity of $\mathcal{U}(\mathbb{H})$,
   and the standard $\mathfrak{so}(3)$-basis $q_1 = \frac{1}{2} i, q_2 = \frac{1}{2} j,
   q_3 = \frac{1}{2} k$.
2. **Existence of $\mathfrak{so}(3)$-triples**: every non-abelian closed connected subgroup
   $L \le \mathcal{U}(V)$ contains a nonzero skew-adjoint $\mathfrak{so}(3)$-triple
   $e_1, e_2, e_3 \in \mathfrak{l}(L)$.
3. **Highest-weight ladder and operator-norm bound**: every $\mathfrak{so}(3)$-triple on $V$
   admits a finite highest-weight ladder of length $m + 1 \le \dim_{\mathbb{C}} V$ and satisfies
   $\|e_1\| \le \frac{1}{2}\dim_{\mathbb{C}} V$.

All results in this module are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Dynamics.Topological.qBasis₁`, `qBasis₂`, `qBasis₃`
- `PaperLib.Dynamics.Topological.IsSO3Triple`

## Main results

- `PaperLib.Dynamics.Topological.connectedSpace_unitary_quaternion`
- `PaperLib.Dynamics.Topological.exists_not_comm_unitary_quaternion`
- `PaperLib.Dynamics.Topological.exists_isSO3Triple_of_not_comm_closedSubgroup`
- `PaperLib.Dynamics.Topological.exists_highestWeight_ladder_of_isSO3Triple`
- `PaperLib.Dynamics.Topological.norm_le_finrank_div_two_of_isSO3Triple`

## References

- B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, 2nd ed., Graduate Texts in
  Mathematics **222**, Springer, 2015, Chapters 4--6, DOI: `10.1007/978-3-319-13467-3`.
- K. H. Hofmann and S. A. Morris, *The Structure of Compact Groups*, 4th ed., de Gruyter Studies
  in Mathematics **25**, De Gruyter, 2020, Chapters 6 and 9, DOI: `10.1515/9783110695991`.
-/

public section

open Filter Function Set Topology NormedSpace
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix Real

namespace PaperLib.Dynamics.Topological

/-! ### Section 1: Unit Quaternions $\mathcal{U}(\mathbb{H})$ -/

section UnitQuaternions

/-- First standard $\mathfrak{so}(3)$-basis element $q_1 = \frac{1}{2} i \in \mathbb{H}$. -/
noncomputable def qBasis₁ : Quaternion ℝ := ⟨0, 1 / 2, 0, 0⟩

/-- Second standard $\mathfrak{so}(3)$-basis element $q_2 = \frac{1}{2} j \in \mathbb{H}$. -/
noncomputable def qBasis₂ : Quaternion ℝ := ⟨0, 0, 1 / 2, 0⟩

/-- Third standard $\mathfrak{so}(3)$-basis element $q_3 = \frac{1}{2} k \in \mathbb{H}$. -/
noncomputable def qBasis₃ : Quaternion ℝ := ⟨0, 0, 0, 1 / 2⟩

/-- The real part of `qBasis₁` is zero. -/
@[simp]
theorem qBasis₁_re : qBasis₁.re = 0 := by simp [qBasis₁]

/-- The real part of `qBasis₂` is zero. -/
@[simp]
theorem qBasis₂_re : qBasis₂.re = 0 := by simp [qBasis₂]

/-- The real part of `qBasis₃` is zero. -/
@[simp]
theorem qBasis₃_re : qBasis₃.re = 0 := by simp [qBasis₃]

/-- The exponential of any pure imaginary quaternion lies in $\mathcal{U}(\mathbb{H})$. -/
@[simp]
theorem exp_mem_unitary_quaternion_of_re_eq_zero {v : Quaternion ℝ} (hv : v.re = 0) :
    NormedSpace.exp v ∈ unitary (Quaternion ℝ) := by
  have hns : Quaternion.normSq (NormedSpace.exp v) = 1 := by
    rw [Quaternion.normSq_exp, hv, NormedSpace.exp_zero, one_pow]
  have h1 : star (NormedSpace.exp v) * NormedSpace.exp v = 1 := by
    rw [Quaternion.star_mul_self, hns]; simp
  have h2 : NormedSpace.exp v * star (NormedSpace.exp v) = 1 := by
    rw [Quaternion.self_mul_star, hns]; simp
  exact ⟨h1, h2⟩

private lemma normSq_eq_one_of_mem_unitary (q : unitary (Quaternion ℝ)) :
    Quaternion.normSq (q : Quaternion ℝ) = 1 := by
  have h := q.2.2
  rw [Quaternion.self_mul_star] at h
  simpa using congrArg QuaternionAlgebra.re h

private lemma re_mem_Icc_of_mem_unitary (q : unitary (Quaternion ℝ)) :
    (q : Quaternion ℝ).re ∈ Icc (-1 : ℝ) 1 := by
  have h := normSq_eq_one_of_mem_unitary q
  rw [Quaternion.normSq_def'] at h
  have hsq : (q : Quaternion ℝ).re ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (q : Quaternion ℝ).imI,
      sq_nonneg (q : Quaternion ℝ).imJ, sq_nonneg (q : Quaternion ℝ).imK]
  exact ⟨by nlinarith, by nlinarith⟩

private lemma norm_im_eq_sqrt_of_mem_unitary (q : unitary (Quaternion ℝ)) :
    ‖(q : Quaternion ℝ).im‖ = Real.sqrt (1 - (q : Quaternion ℝ).re ^ 2) := by
  have h := normSq_eq_one_of_mem_unitary q
  have him : Quaternion.normSq (q : Quaternion ℝ).im = 1 - (q : Quaternion ℝ).re ^ 2 := by
    simp only [Quaternion.normSq_def', Quaternion.re_im, Quaternion.imI_im,
      Quaternion.imJ_im, Quaternion.imK_im] at h ⊢
    linarith
  have h2 := Quaternion.normSq_eq_norm_mul_self (q : Quaternion ℝ).im
  rw [him] at h2
  rw [← Real.sqrt_sq (norm_nonneg (q : Quaternion ℝ).im)]
  congr 1
  linarith

/-- Every unit quaternion is the exponential of a pure imaginary quaternion of norm
$\arccos(\mathrm{Re}\, q) \in [0, \pi]$. -/
theorem exists_re_eq_zero_exp_eq_of_mem_unitary (q : unitary (Quaternion ℝ)) :
    ∃ v : Quaternion ℝ,
      v.re = 0 ∧ ‖v‖ = Real.arccos (q : Quaternion ℝ).re ∧
      NormedSpace.exp v = (q : Quaternion ℝ) := by
  have hIcc := re_mem_Icc_of_mem_unitary q
  by_cases him : (q : Quaternion ℝ).im = 0
  · have hre_sq : (q : Quaternion ℝ).re ^ 2 = 1 := by
      have h := norm_im_eq_sqrt_of_mem_unitary q
      rw [him, norm_zero] at h
      have hnonneg : 0 ≤ 1 - (q : Quaternion ℝ).re ^ 2 := by nlinarith [hIcc.1, hIcc.2]
      have h0 : 1 - (q : Quaternion ℝ).re ^ 2 = 0 := (Real.sqrt_eq_zero hnonneg).mp h.symm
      linarith
    have hcases : (q : Quaternion ℝ).re = 1 ∨ (q : Quaternion ℝ).re = -1 := by
      have : ((q : Quaternion ℝ).re - 1) * ((q : Quaternion ℝ).re + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h2 <;> [left; right] <;> linarith
    have himI : (q : Quaternion ℝ).imI = 0 := by simpa using congrArg QuaternionAlgebra.imI him
    have himJ : (q : Quaternion ℝ).imJ = 0 := by simpa using congrArg QuaternionAlgebra.imJ him
    have himK : (q : Quaternion ℝ).imK = 0 := by simpa using congrArg QuaternionAlgebra.imK him
    rcases hcases with h1 | hm1
    · refine ⟨0, rfl, ?_, ?_⟩
      · rw [norm_zero, h1, Real.arccos_one]
      · rw [NormedSpace.exp_zero]
        ext <;> simp [h1, himI, himJ, himK]
    · let v : Quaternion ℝ := Real.pi • ⟨0, 1, 0, 0⟩
      have hvre : v.re = 0 := by simp [v]
      have hvnorm : ‖v‖ = Real.pi := by
        have h1norm : ‖(⟨0, 1, 0, 0⟩ : Quaternion ℝ)‖ = 1 := by
          have hns : Quaternion.normSq (⟨0, 1, 0, 0⟩ : Quaternion ℝ) = 1 := by
            simp [Quaternion.normSq_def']
          have h2 := Quaternion.normSq_eq_norm_mul_self (⟨0, 1, 0, 0⟩ : Quaternion ℝ)
          rw [hns] at h2
          nlinarith [norm_nonneg (⟨0, 1, 0, 0⟩ : Quaternion ℝ)]
        rw [norm_smul, Real.norm_of_nonneg Real.pi_pos.le, h1norm, mul_one]
      refine ⟨v, hvre, ?_, ?_⟩
      · rw [hvnorm, hm1, Real.arccos_neg_one]
      · rw [Quaternion.exp_of_re_eq_zero v hvre, hvnorm, Real.cos_pi, Real.sin_pi, zero_div,
          zero_smul, add_zero]
        ext <;> simp [hm1, himI, himJ, himK]
  · set θ : ℝ := Real.arccos (q : Quaternion ℝ).re
    have him_pos : 0 < ‖(q : Quaternion ℝ).im‖ := norm_pos_iff.mpr him
    have hθ_nonneg : 0 ≤ θ := Real.arccos_nonneg _
    have hθ_pos : 0 < θ := by
      rw [Real.arccos_pos]
      by_contra hge
      push Not at hge
      have h1 : (q : Quaternion ℝ).re = 1 := le_antisymm hIcc.2 hge
      have h0 := norm_im_eq_sqrt_of_mem_unitary q
      rw [h1] at h0
      simp only [one_pow, sub_self, Real.sqrt_zero, norm_eq_zero] at h0
      exact him h0
    let v : Quaternion ℝ := (θ / ‖(q : Quaternion ℝ).im‖) • (q : Quaternion ℝ).im
    have hvre : v.re = 0 := by simp [v]
    have hvnorm : ‖v‖ = θ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hθ_nonneg him_pos.le),
        div_mul_cancel₀ _ him_pos.ne']
    refine ⟨v, hvre, hvnorm, ?_⟩
    rw [Quaternion.exp_of_re_eq_zero v hvre, hvnorm, Real.cos_arccos hIcc.1 hIcc.2,
      Real.sin_arccos, ← norm_im_eq_sqrt_of_mem_unitary q]
    have hsmul : (‖(q : Quaternion ℝ).im‖ / θ) • v = (q : Quaternion ℝ).im := by
      dsimp only [v]
      rw [smul_smul]
      have h1 : ‖(q : Quaternion ℝ).im‖ / θ * (θ / ‖(q : Quaternion ℝ).im‖) = 1 := by
        field_simp [hθ_pos.ne', him_pos.ne']
      rw [h1, one_smul]
    rw [hsmul]
    ext <;> simp

/-- The unit quaternion group $\mathcal{U}(\mathbb{H})$ is connected. -/
theorem connectedSpace_unitary_quaternion : ConnectedSpace (unitary (Quaternion ℝ)) := by
  let _ : NormedAlgebra ℚ (Quaternion ℝ) := NormedAlgebra.restrictScalars ℚ ℝ (Quaternion ℝ)
  let S : Set (Quaternion ℝ) := {v : Quaternion ℝ | v.re = 0}
  have hS_conv : Convex ℝ S := by
    intro u hu v hv a b _ _ _
    simp only [S, mem_ofPred_eq] at hu hv ⊢
    simp [hu, hv]
  have hS_conn : IsConnected S := ⟨⟨0, rfl⟩, hS_conv.isPreconnected⟩
  let imLin : Quaternion ℝ →ₗ[ℝ] Quaternion ℝ :=
    { toFun := fun v ↦ v.im
      map_add' := fun u v ↦ Quaternion.im_add u v
      map_smul' := fun c v ↦ Quaternion.im_smul v c }
  let f : Quaternion ℝ → unitary (Quaternion ℝ) := fun v ↦
    ⟨NormedSpace.exp v.im, exp_mem_unitary_quaternion_of_re_eq_zero (Quaternion.re_im v)⟩
  have hf_cont : Continuous f :=
    Continuous.subtype_mk
      (NormedSpace.exp_continuous.comp (LinearMap.continuous_of_finiteDimensional imLin)) _
  have hf_surj : f '' S = univ := by
    ext q
    simp only [mem_image, mem_univ, iff_true]
    obtain ⟨v, hvre, _, hexp⟩ := exists_re_eq_zero_exp_eq_of_mem_unitary q
    refine ⟨v, hvre, Subtype.ext ?_⟩
    have hvim : v.im = v := by ext <;> simp [hvre]
    simp [f, hvim, hexp]
  have huniv : IsConnected (univ : Set (unitary (Quaternion ℝ))) :=
    hf_surj ▸ hS_conn.image f hf_cont.continuousOn
  exact connectedSpace_iff_univ.mpr huniv

/-- The unit quaternion group $\mathcal{U}(\mathbb{H})$ is non-abelian. -/
theorem exists_not_comm_unitary_quaternion :
    ∃ a b : unitary (Quaternion ℝ), a * b ≠ b * a := by
  let qi : Quaternion ℝ := ⟨0, 1, 0, 0⟩
  let qj : Quaternion ℝ := ⟨0, 0, 1, 0⟩
  have hnsi : Quaternion.normSq qi = 1 := by simp [Quaternion.normSq_def', qi]
  have hnsj : Quaternion.normSq qj = 1 := by simp [Quaternion.normSq_def', qj]
  have hi : qi ∈ unitary (Quaternion ℝ) :=
    ⟨by rw [Quaternion.star_mul_self, hnsi]; simp, by rw [Quaternion.self_mul_star, hnsi]; simp⟩
  have hj : qj ∈ unitary (Quaternion ℝ) :=
    ⟨by rw [Quaternion.star_mul_self, hnsj]; simp, by rw [Quaternion.self_mul_star, hnsj]; simp⟩
  refine ⟨⟨qi, hi⟩, ⟨qj, hj⟩, fun h ↦ ?_⟩
  have hk := congrArg (fun u : unitary (Quaternion ℝ) ↦ (u : Quaternion ℝ).imK) h
  norm_num [qi, qj, Submonoid.coe_mul] at hk

private lemma exp_pure_norm_half {q : Quaternion ℝ} (hre : q.re = 0)
    (hns : Quaternion.normSq q = (1 / 2) ^ 2) (t : ℝ) :
    NormedSpace.exp (t • q) = (Real.cos (t / 2) : Quaternion ℝ) + (2 * Real.sin (t / 2)) • q := by
  have htre : (t • q).re = 0 := by simp [hre]
  have hnorm_q : ‖q‖ = 1 / 2 := by
    have h2 := Quaternion.normSq_eq_norm_mul_self q
    rw [hns] at h2
    nlinarith [norm_nonneg q]
  have hnorm : ‖t • q‖ = |t / 2| := by
    rw [norm_smul, Real.norm_eq_abs, hnorm_q, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  rw [Quaternion.exp_of_re_eq_zero _ htre, hnorm, Real.cos_abs]
  by_cases ht : t = 0
  · subst ht; ext <;> simp
  · have hdiv : Real.sin |t / 2| / |t / 2| * t = 2 * Real.sin (t / 2) := by
      rcases lt_or_gt_of_ne ht with hlt | hgt
      · have hneg : t / 2 < 0 := by linarith
        rw [abs_of_neg hneg, Real.sin_neg]
        field_simp [hneg.ne]
      · have hpos : 0 < t / 2 := by linarith
        rw [abs_of_pos hpos]
        field_simp [hpos.ne']
    rw [smul_smul, hdiv]

private lemma exp_qBasis₁ (t : ℝ) :
    NormedSpace.exp (t • qBasis₁) =
      ⟨Real.cos (t / 2), Real.sin (t / 2), 0, 0⟩ := by
  rw [exp_pure_norm_half qBasis₁_re (by simp [Quaternion.normSq_def', qBasis₁])]
  ext <;> simp [qBasis₁]
  ring

private lemma exp_qBasis₂ (t : ℝ) :
    NormedSpace.exp (t • qBasis₂) =
      ⟨Real.cos (t / 2), 0, Real.sin (t / 2), 0⟩ := by
  rw [exp_pure_norm_half qBasis₂_re (by simp [Quaternion.normSq_def', qBasis₂])]
  ext <;> simp [qBasis₂]
  ring

private lemma exp_qBasis₃ (t : ℝ) :
    NormedSpace.exp (t • qBasis₃) =
      ⟨Real.cos (t / 2), 0, 0, Real.sin (t / 2)⟩ := by
  rw [exp_pure_norm_half qBasis₃_re (by simp [Quaternion.normSq_def', qBasis₃])]
  ext <;> simp [qBasis₃]
  ring

private lemma cos_eq_cos_half_sq_sub_sin_half_sq (t : ℝ) :
    Real.cos t = Real.cos (t / 2) ^ 2 - Real.sin (t / 2) ^ 2 := by
  have := Real.cos_two_mul (t / 2)
  have h2 : 2 * (t / 2) = t := by ring
  rw [h2] at this
  have hcs := Real.sin_sq_add_cos_sq (t / 2)
  linarith

private lemma sin_eq_two_sin_half_cos_half (t : ℝ) :
    Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
  have := Real.sin_two_mul (t / 2)
  have h2 : 2 * (t / 2) = t := by ring
  rwa [h2] at this

/-- Conjugation of $q_2$ by $\exp(t q_1)$. -/
theorem conj_qBasis₁_qBasis₂ (t : ℝ) :
    NormedSpace.exp (t • qBasis₁) * qBasis₂ * NormedSpace.exp ((-t) • qBasis₁) =
      Real.cos t • qBasis₂ + Real.sin t • qBasis₃ := by
  rw [exp_qBasis₁, exp_qBasis₁, cos_eq_cos_half_sq_sub_sin_half_sq t,
    sin_eq_two_sin_half_cos_half t]
  ext <;> simp [qBasis₂, qBasis₃, neg_div, Real.cos_neg, Real.sin_neg] <;> ring

/-- Conjugation of $q_3$ by $\exp(t q_2)$. -/
theorem conj_qBasis₂_qBasis₃ (t : ℝ) :
    NormedSpace.exp (t • qBasis₂) * qBasis₃ * NormedSpace.exp ((-t) • qBasis₂) =
      Real.cos t • qBasis₃ + Real.sin t • qBasis₁ := by
  rw [exp_qBasis₂, exp_qBasis₂, cos_eq_cos_half_sq_sub_sin_half_sq t,
    sin_eq_two_sin_half_cos_half t]
  ext <;> simp [qBasis₁, qBasis₃, neg_div, Real.cos_neg, Real.sin_neg] <;> ring

/-- Conjugation of $q_1$ by $\exp(t q_3)$. -/
theorem conj_qBasis₃_qBasis₁ (t : ℝ) :
    NormedSpace.exp (t • qBasis₃) * qBasis₁ * NormedSpace.exp ((-t) • qBasis₃) =
      Real.cos t • qBasis₁ + Real.sin t • qBasis₂ := by
  rw [exp_qBasis₃, exp_qBasis₃, cos_eq_cos_half_sq_sub_sin_half_sq t,
    sin_eq_two_sin_half_cos_half t]
  ext <;> simp [qBasis₁, qBasis₂, neg_div, Real.cos_neg, Real.sin_neg] <;> ring

/-- Expansion of a pure imaginary quaternion in the $\mathfrak{so}(3)$-basis. -/
theorem qBasis_decomp (v : Quaternion ℝ) (hv : v.re = 0) :
    v = (2 * v.imI) • qBasis₁ + (2 * v.imJ) • qBasis₂ + (2 * v.imK) • qBasis₃ := by
  ext <;> simp [qBasis₁, qBasis₂, qBasis₃, hv] <;> ring

end UnitQuaternions

/-! ### Section 2: $\mathfrak{so}(3)$-Triples in Non-Abelian Closed Connected Subgroups -/

section SO3Triples

/-- A triple of skew-adjoint bounded operators on a complex inner product space $V$ satisfying the
$\mathfrak{so}(3)$ Lie bracket relations $[e_1, e_2] = e_3$, $[e_2, e_3] = e_1$,
$[e_3, e_1] = e_2$. -/
structure IsSO3Triple {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (e₁ e₂ e₃ : V →L[ℂ] V) : Prop where
  skew₁ : star e₁ = -e₁
  skew₂ : star e₂ = -e₂
  skew₃ : star e₃ = -e₃
  bracket₁₂ : e₁ * e₂ - e₂ * e₁ = e₃
  bracket₂₃ : e₂ * e₃ - e₃ * e₂ = e₁
  bracket₃₁ : e₃ * e₁ - e₁ * e₃ = e₂

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [CompleteSpace V]

omit [FiniteDimensional ℂ V] in
/-- Cyclic permutation of an $\mathfrak{so}(3)$-triple. -/
theorem isSO3Triple_cyclic {e₁ e₂ e₃ : V →L[ℂ] V} (h : IsSO3Triple e₁ e₂ e₃) :
    IsSO3Triple e₂ e₃ e₁ :=
  ⟨h.skew₂, h.skew₃, h.skew₁, h.bracket₂₃, h.bracket₃₁, h.bracket₁₂⟩

omit [FiniteDimensional ℂ V] in
/-- Sign reversal of the first two elements of an $\mathfrak{so}(3)$-triple. -/
theorem isSO3Triple_neg_fst {e₁ e₂ e₃ : V →L[ℂ] V} (h : IsSO3Triple e₁ e₂ e₃) :
    IsSO3Triple (-e₁) (-e₂) e₃ := by
  refine ⟨by rw [star_neg, h.skew₁], by rw [star_neg, h.skew₂], h.skew₃, ?_, ?_, ?_⟩
  · simpa [neg_mul, mul_neg, neg_neg] using h.bracket₁₂
  · rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, h.bracket₂₃]
  · rw [mul_neg, neg_mul, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, h.bracket₃₁]

omit [CompleteSpace V] in
private noncomputable def hsMap :
    (V →L[ℂ] V) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V) × Fin 2) where
  toFun A := WithLp.toLp 2 fun p ↦
    let b := stdOrthonormalBasis ℂ V
    match p.2.2 with
    | 0 => (⟪b p.1, A (b p.2.1)⟫_ℂ).re
    | 1 => (⟪b p.1, A (b p.2.1)⟫_ℂ).im
  map_add' A B := by
    ext ⟨i, j, k⟩
    fin_cases k <;> simp [inner_add_right]
  map_smul' c A := by
    ext ⟨i, j, k⟩
    have hsmul : (c • A) (stdOrthonormalBasis ℂ V j) = (c : ℂ) • A (stdOrthonormalBasis ℂ V j) :=
      rfl
    fin_cases k
    · change (⟪stdOrthonormalBasis ℂ V i, (c • A) (stdOrthonormalBasis ℂ V j)⟫_ℂ).re =
        c * (⟪stdOrthonormalBasis ℂ V i, A (stdOrthonormalBasis ℂ V j)⟫_ℂ).re
      rw [hsmul, inner_smul_right, Complex.re_ofReal_mul]
    · change (⟪stdOrthonormalBasis ℂ V i, (c • A) (stdOrthonormalBasis ℂ V j)⟫_ℂ).im =
        c * (⟪stdOrthonormalBasis ℂ V i, A (stdOrthonormalBasis ℂ V j)⟫_ℂ).im
      rw [hsmul, inner_smul_right, Complex.im_ofReal_mul]

private lemma hsMap_inner (A B : V →L[ℂ] V) :
    ⟪hsMap A, hsMap B⟫_ℝ = opRealInner A B := by
  let b := stdOrthonormalBasis ℂ V
  rw [opRealInner_eq_sum_stdOrthonormalBasis A B]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [star_trivial]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change ∑ i : Fin (Module.finrank ℂ V), ∑ k : Fin 2, _ = (⟪A (b j), B (b j)⟫_ℂ).re
  rw [← b.sum_inner_mul_inner (A (b j)) (B (b j)), Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_two]
  simp only [hsMap, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
  have hconj : ⟪A (b j), b i⟫_ℂ = conj ⟪b i, A (b j)⟫_ℂ := (inner_conj_symm _ _).symm
  rw [hconj, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma hsMap_injective : Function.Injective (hsMap (V := V)) := by
  intro A B h
  have h0 : hsMap (A - B) = 0 := by rw [map_sub, h, sub_self]
  have hi : opRealInner (A - B) (A - B) = 0 := by
    rw [← hsMap_inner, h0, inner_zero_left]
  exact sub_eq_zero.mp ((opRealInner_self_eq_zero_iff (A - B)).mp hi)

private lemma exists_eigenvalue_of_opRealInner_symm {W : Submodule ℝ (V →L[ℂ] V)}
    (hW : W ≠ ⊥) (S : W →ₗ[ℝ] W)
    (hS : ∀ x y : W, opRealInner (S x).1 y.1 = opRealInner x.1 (S y).1) :
    ∃ μ : ℝ, ∃ x : W, x ≠ 0 ∧ S x = μ • x := by
  let E := EuclideanSpace ℝ (Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V) × Fin 2)
  let W' : Submodule ℝ E := W.map (hsMap (V := V))
  let fW : W →ₗ[ℝ] W' :=
    { toFun := fun x ↦ ⟨hsMap x.1, Submodule.mem_map_of_mem x.2⟩
      map_add' := fun x y ↦ Subtype.ext (map_add hsMap x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul hsMap c x.1) }
  have hfW_bij : Function.Bijective fW := by
    refine ⟨fun x y hxy ↦ Subtype.ext (hsMap_injective (congrArg Subtype.val hxy)), ?_⟩
    rintro ⟨y, x, hxW, rfl⟩
    exact ⟨⟨x, hxW⟩, rfl⟩
  let e : W ≃ₗ[ℝ] W' := LinearEquiv.ofBijective fW hfW_bij
  have he_inner : ∀ x y : W, ⟪(e x : E), (e y : E)⟫_ℝ = opRealInner x.1 y.1 := fun x y ↦
    hsMap_inner x.1 y.1
  let S' : W' →ₗ[ℝ] W' := e.toLinearMap.comp (S.comp e.symm.toLinearMap)
  have hS'_symm : S'.IsSymmetric := by
    intro u v
    change ⟪(e (S (e.symm u)) : E), (v : E)⟫_ℝ = ⟪(u : E), (e (S (e.symm v)) : E)⟫_ℝ
    have hv : (v : E) = (e (e.symm v) : E) := by simp
    have hu : (u : E) = (e (e.symm u) : E) := by simp
    rw [hv, he_inner, hS, ← he_inner, ← hu]
  have hW'_ne : W' ≠ ⊥ := by
    intro hbot
    apply hW
    rw [Submodule.eq_bot_iff]
    intro x hx
    have : hsMap x ∈ (⊥ : Submodule ℝ E) := hbot ▸ Submodule.mem_map_of_mem hx
    rw [Submodule.mem_bot] at this
    exact hsMap_injective (this.trans (map_zero _).symm)
  have hfin_pos : 0 < Module.finrank ℝ W' := by
    have : Nontrivial W' := Submodule.nontrivial_iff_ne_bot.mpr hW'_ne
    exact Module.finrank_pos
  let μ := hS'_symm.eigenvalues rfl ⟨0, hfin_pos⟩
  let u := hS'_symm.eigenvectorBasis rfl ⟨0, hfin_pos⟩
  have hu_ne : (u : W') ≠ 0 := (hS'_symm.eigenvectorBasis rfl).toBasis.ne_zero ⟨0, hfin_pos⟩
  have hu_eig : S' u = μ • u := hS'_symm.apply_eigenvectorBasis rfl ⟨0, hfin_pos⟩
  refine ⟨μ, e.symm u, fun h0 ↦ hu_ne (by simpa using congrArg e h0), ?_⟩
  apply e.injective
  have : e (S (e.symm u)) = S' u := rfl
  rw [this, hu_eig, map_smul, e.apply_symm_apply]

private lemma exists_so3_in_invariant_orth
    {𝔏 𝔱 : Submodule ℝ (V →L[ℂ] V)}
    (h𝔏_skew : ∀ A ∈ 𝔏, star A = -A)
    (h𝔏_br : ∀ A ∈ 𝔏, ∀ B ∈ 𝔏, A * B - B * A ∈ 𝔏)
    (h𝔱_le : 𝔱 ≤ 𝔏)
    (h𝔱_comm : ∀ A ∈ 𝔱, ∀ B ∈ 𝔱, A * B = B * A)
    (h𝔱_max : ∀ X ∈ 𝔏, (∀ H ∈ 𝔱, H * X = X * H) → X ∈ 𝔱)
    {W : Submodule ℝ (V →L[ℂ] V)}
    (hW_le : W ≤ opOrthComp 𝔱 𝔏)
    (hW_ne : W ≠ ⊥)
    (hW_inv : ∀ H ∈ 𝔱, ∀ X ∈ W, H * X - X * H ∈ W) :
    ∃ e₁ e₂ e₃ : V →L[ℂ] V,
      e₁ ∈ 𝔏 ∧ e₂ ∈ 𝔏 ∧ e₃ ∈ 𝔏 ∧ IsSO3Triple e₁ e₂ e₃ ∧ e₁ ≠ 0 := by
  have _ : FiniteDimensional ℝ (V →L[ℂ] V) := FiniteDimensional.trans ℝ ℂ (V →L[ℂ] V)
  induction hdim : Module.finrank ℝ W using Nat.strong_induction_on generalizing W with
  | ind d ih =>
    have hW_in_𝔏 : W ≤ 𝔏 := hW_le.trans fun _ hx ↦ (mem_opOrthComp_iff.mp hx).1
    let adT (H : 𝔱) : W →ₗ[ℝ] W :=
      { toFun := fun X ↦ ⟨H.1 * X.1 - X.1 * H.1, hW_inv H.1 H.2 X.1 X.2⟩
        map_add' := fun X Y ↦ Subtype.ext (by simp [mul_add, add_mul]; abel)
        map_smul' := fun c X ↦ Subtype.ext (by simp [smul_sub]) }
    have hadT_skew : ∀ (H : 𝔱) (X Y : W),
        opRealInner (adT H X).1 Y.1 = -opRealInner X.1 (adT H Y).1 := by
      intro H X Y
      have h1 := opRealInner_commutator_skew (C := Y.1)
        (h𝔏_skew _ (h𝔱_le H.2)) (h𝔏_skew _ (hW_in_𝔏 X.2))
      change opRealInner (H.1 * X.1 - X.1 * H.1) Y.1 = -opRealInner X.1 (H.1 * Y.1 - Y.1 * H.1)
      linarith
    have hadT_comm : ∀ (H₁ H₂ : 𝔱) (X : W), adT H₁ (adT H₂ X) = adT H₂ (adT H₁ X) := by
      intro H₁ H₂ X
      apply Subtype.ext
      change H₁.1 * (H₂.1 * X.1 - X.1 * H₂.1) - (H₂.1 * X.1 - X.1 * H₂.1) * H₁.1 =
        H₂.1 * (H₁.1 * X.1 - X.1 * H₁.1) - (H₁.1 * X.1 - X.1 * H₁.1) * H₂.1
      have hc := h𝔱_comm H₁.1 H₁.2 H₂.1 H₂.2
      calc H₁.1 * (H₂.1 * X.1 - X.1 * H₂.1) - (H₂.1 * X.1 - X.1 * H₂.1) * H₁.1
          = (H₁.1 * H₂.1) * X.1 - H₁.1 * X.1 * H₂.1 - H₂.1 * X.1 * H₁.1 + X.1 * (H₂.1 * H₁.1) := by
            noncomm_ring
        _ = (H₂.1 * H₁.1) * X.1 - H₁.1 * X.1 * H₂.1 - H₂.1 * X.1 * H₁.1 + X.1 * (H₁.1 * H₂.1) := by
            rw [hc]
        _ = H₂.1 * (H₁.1 * X.1 - X.1 * H₁.1) - (H₁.1 * X.1 - X.1 * H₁.1) * H₂.1 := by
            noncomm_ring
    let sqT (H : 𝔱) : W →ₗ[ℝ] W := -(adT H).comp (adT H)
    have hsqT_symm : ∀ (H : 𝔱) (X Y : W),
        opRealInner (sqT H X).1 Y.1 = opRealInner X.1 (sqT H Y).1 := by
      intro H X Y
      have hneg : ∀ Z : W, (-(Z : W)).1 = (-1 : ℝ) • Z.1 := fun _ ↦ by simp
      change opRealInner (-adT H (adT H X)).1 Y.1 = opRealInner X.1 (-adT H (adT H Y)).1
      rw [hneg, opRealInner_symm, opRealInner_smul_right, opRealInner_symm, hadT_skew, hadT_skew]
      rw [hneg, opRealInner_smul_right]
      ring
    by_cases hscal : ∀ H : 𝔱, ∃ c : ℝ, sqT H = c • LinearMap.id
    · choose c hc using hscal
      have hT2 : ∀ (H : 𝔱) (X : W), adT H (adT H X) = (-c H) • X := by
        intro H X
        have h := LinearMap.congr_fun (hc H) X
        change -(adT H (adT H X)) = c H • X at h
        rw [neg_smul, ← h, neg_neg]
      have hc_nonneg : ∀ H : 𝔱, 0 ≤ c H := by
        intro H
        obtain ⟨X, hX_mem, hX_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
        let Xw : W := ⟨X, hX_mem⟩
        have hpos : 0 < opRealInner Xw.1 Xw.1 :=
          lt_of_le_of_ne (opRealInner_self_nonneg _)
            (Ne.symm (mt (opRealInner_self_eq_zero_iff _).mp hX_ne))
        have h1 : opRealInner (sqT H Xw).1 Xw.1 = c H * opRealInner Xw.1 Xw.1 := by
          rw [hc H, LinearMap.smul_apply, LinearMap.id_apply, Submodule.coe_smul_of_tower,
            opRealInner_symm, opRealInner_smul_right, opRealInner_symm]
        have h2 : opRealInner (sqT H Xw).1 Xw.1 = opRealInner (adT H Xw).1 (adT H Xw).1 := by
          change opRealInner (-adT H (adT H Xw)).1 Xw.1 = _
          rw [show (-adT H (adT H Xw)).1 = (-1 : ℝ) • (adT H (adT H Xw)).1 by simp,
            opRealInner_symm, opRealInner_smul_right, opRealInner_symm, hadT_skew]
          ring
        have h3 : 0 ≤ c H * opRealInner Xw.1 Xw.1 := h1 ▸ h2 ▸ opRealInner_self_nonneg _
        exact nonneg_of_mul_nonneg_left h3 hpos
      have hex_pos : ∃ H₁ : 𝔱, 0 < c H₁ := by
        by_contra hall
        push Not at hall
        obtain ⟨X, hX_mem, hX_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
        let Xw : W := ⟨X, hX_mem⟩
        have hX_in_𝔱 : X ∈ 𝔱 := by
          refine h𝔱_max X (hW_in_𝔏 hX_mem) fun H hH ↦ ?_
          have hc0 : c ⟨H, hH⟩ = 0 := le_antisymm (hall ⟨H, hH⟩) (hc_nonneg ⟨H, hH⟩)
          have h0 : opRealInner (adT ⟨H, hH⟩ Xw).1 (adT ⟨H, hH⟩ Xw).1 = 0 := by
            have h2 : opRealInner (sqT ⟨H, hH⟩ Xw).1 Xw.1 =
                opRealInner (adT ⟨H, hH⟩ Xw).1 (adT ⟨H, hH⟩ Xw).1 := by
              change opRealInner (-adT ⟨H, hH⟩ (adT ⟨H, hH⟩ Xw)).1 Xw.1 = _
              rw [show (-adT ⟨H, hH⟩ (adT ⟨H, hH⟩ Xw)).1 =
                  (-1 : ℝ) • (adT ⟨H, hH⟩ (adT ⟨H, hH⟩ Xw)).1 by simp,
                opRealInner_symm, opRealInner_smul_right, opRealInner_symm, hadT_skew]
              ring
            rw [← h2, hc ⟨H, hH⟩, hc0, zero_smul, LinearMap.zero_apply, Submodule.coe_zero,
              opRealInner_symm, show (0 : V →L[ℂ] V) = (0 : ℝ) • (0 : V →L[ℂ] V) by simp,
              opRealInner_smul_right, zero_mul]
          exact sub_eq_zero.mp ((opRealInner_self_eq_zero_iff _).mp h0)
        have hbot : X ∈ 𝔱 ⊓ opOrthComp 𝔱 𝔏 := ⟨hX_in_𝔱, hW_le hX_mem⟩
        rw [inf_opOrthComp_eq_bot, Submodule.mem_bot] at hbot
        exact hX_ne hbot
      obtain ⟨H₁, hH₁_pos⟩ := hex_pos
      set s₁ : ℝ := Real.sqrt (c H₁)
      have hs₁_pos : 0 < s₁ := Real.sqrt_pos.mpr hH₁_pos
      have hs₁_sq : s₁ ^ 2 = c H₁ := Real.sq_sqrt hH₁_pos.le
      let J : W →ₗ[ℝ] W := s₁⁻¹ • adT H₁
      have hJ2 : ∀ X : W, J (J X) = -X := by
        intro X
        simp only [J, LinearMap.smul_apply, map_smul, hT2, smul_smul]
        have hval : s₁⁻¹ * (s₁⁻¹ * -c H₁) = -1 := by
          rw [← hs₁_sq]; field_simp [hs₁_pos.ne']
        rw [hval, neg_one_smul]
      have hTJ : ∀ H : 𝔱, ∃ α : ℝ, ∀ X : W, adT H X = α • J X := by
        intro H
        let H' : 𝔱 := H + s₁⁻¹ • H₁
        have hadd : ∀ X : W, adT H' X = adT H X + J X := fun X ↦ by
          apply Subtype.ext
          change (H.1 + s₁⁻¹ • H₁.1) * X.1 - X.1 * (H.1 + s₁⁻¹ • H₁.1) =
            (H.1 * X.1 - X.1 * H.1) + s₁⁻¹ • (H₁.1 * X.1 - X.1 * H₁.1)
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]
          abel
        have hcommJ : ∀ X : W, adT H (J X) = J (adT H X) := fun X ↦ by
          dsimp only [J]
          rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hadT_comm]
        let α : ℝ := (c H' - c H - 1) / 2
        refine ⟨α, fun X ↦ ?_⟩
        have h1 : adT H' (adT H' X) = (-c H') • X := hT2 H' X
        have h2 : adT H' (adT H' X) = (-c H) • X + (2 : ℝ) • adT H (J X) + (-X) := by
          rw [hadd (adT H' X), hadd X, map_add, map_add, hT2, hcommJ, hJ2, two_smul]
          abel
        have h3 : (2 : ℝ) • adT H (J X) = (c H + 1 - c H') • X := by
          have hsub : (-c H') • X = (-c H) • X + (2 : ℝ) • adT H (J X) + (-X) := h1.symm.trans h2
          calc (2 : ℝ) • adT H (J X)
              = (-c H') • X - (-c H) • X - (-X) := by rw [hsub]; abel
            _ = (c H + 1 - c H') • X := by
                rw [neg_smul, neg_smul, sub_neg_eq_add, sub_neg_eq_add,
                  show -(c H' • X) + c H • X + X = (-c H' + c H + 1) • X by
                    rw [add_smul, add_smul, neg_smul, one_smul]]
                congr 1; ring
        have h4 : adT H (J X) = (-α) • X := by
          have := congrArg ((2 : ℝ)⁻¹ • ·) h3
          rw [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul, smul_smul] at this
          rw [this]
          congr 1
          dsimp only [α]
          ring
        have h5 := congrArg (adT H) (hJ2 X)
        rw [hcommJ, h4, map_smul, map_neg] at h5
        have h6 : adT H X = -((-α) • J X) := by rw [h5, neg_neg]
        rw [h6, neg_smul, neg_neg]
      choose α hα using hTJ
      obtain ⟨X₀, hX₀_mem, hX₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
      let Xw : W := ⟨X₀, hX₀_mem⟩
      let Yw : W := J Xw
      let H₀ : V →L[ℂ] V := Xw.1 * Yw.1 - Yw.1 * Xw.1
      have hH₀_in_𝔏 : H₀ ∈ 𝔏 := h𝔏_br Xw.1 (hW_in_𝔏 Xw.2) Yw.1 (hW_in_𝔏 Yw.2)
      have hH₀_in_𝔱 : H₀ ∈ 𝔱 := by
        refine h𝔱_max H₀ hH₀_in_𝔏 fun H hH ↦ ?_
        have hHX : H * Xw.1 - Xw.1 * H = α ⟨H, hH⟩ • Yw.1 :=
          congrArg Subtype.val (hα ⟨H, hH⟩ Xw)
        have hHY : H * Yw.1 - Yw.1 * H = (-α ⟨H, hH⟩) • Xw.1 := by
          have h := congrArg Subtype.val (hα ⟨H, hH⟩ Yw)
          change H * Yw.1 - Yw.1 * H = (α ⟨H, hH⟩ • J Yw).1 at h
          rw [h, show J Yw = -Xw from hJ2 Xw]
          simp [smul_neg, neg_smul]
        have hjac : H * H₀ - H₀ * H =
            ((H * Xw.1 - Xw.1 * H) * Yw.1 - Yw.1 * (H * Xw.1 - Xw.1 * H)) +
            (Xw.1 * (H * Yw.1 - Yw.1 * H) - (H * Yw.1 - Yw.1 * H) * Xw.1) := by
          dsimp only [H₀]; noncomm_ring
        rw [hHX, hHY] at hjac
        have h0 : H * H₀ - H₀ * H = 0 := by
          rw [hjac]
          simp only [smul_mul_assoc, mul_smul_comm, sub_self, add_zero]
        exact sub_eq_zero.mp h0
      have hYY_eq_XX : opRealInner Yw.1 Yw.1 = opRealInner Xw.1 Xw.1 := by
        have hJskew : ∀ A B : W, opRealInner (J A).1 B.1 = -opRealInner A.1 (J B).1 := fun A B ↦ by
          simp only [J, LinearMap.smul_apply, Submodule.coe_smul_of_tower]
          rw [opRealInner_symm, opRealInner_smul_right, opRealInner_symm, hadT_skew,
            opRealInner_smul_right]
          ring
        rw [hJskew, show J Yw = -Xw from hJ2 Xw,
          show (-Xw).1 = (-1 : ℝ) • Xw.1 by simp, opRealInner_smul_right]
        ring
      have hXX_pos : 0 < opRealInner Xw.1 Xw.1 :=
        lt_of_le_of_ne (opRealInner_self_nonneg _)
          (Ne.symm (mt (opRealInner_self_eq_zero_iff _).mp hX₀_ne))
      have hH₀_inner : ∀ H : 𝔱, opRealInner H₀ H.1 = α H * opRealInner Xw.1 Xw.1 := by
        intro H
        have h1 := opRealInner_commutator_skew (C := H.1)
          (h𝔏_skew _ (hW_in_𝔏 Xw.2)) (h𝔏_skew _ (hW_in_𝔏 Yw.2))
        have hHX : H.1 * Xw.1 - Xw.1 * H.1 = α H • Yw.1 := congrArg Subtype.val (hα H Xw)
        have hneg : Xw.1 * H.1 - H.1 * Xw.1 = (-α H) • Yw.1 := by
          rw [← neg_sub, hHX, neg_smul]
        rw [hneg, opRealInner_smul_right, hYY_eq_XX] at h1
        linarith
      have hα_H₁ : α H₁ = s₁ := by
        have h1 : adT H₁ Xw = s₁ • Yw := by
          simp only [Yw, J, LinearMap.smul_apply, smul_smul,
            mul_inv_cancel₀ hs₁_pos.ne', one_smul]
        have h2 : adT H₁ Xw = α H₁ • Yw := hα H₁ Xw
        have hsub : (α H₁ - s₁) • Yw = 0 := by rw [sub_smul, ← h2, ← h1, sub_self]
        have hYw_ne : Yw ≠ 0 := by
          intro h0
          have := hJ2 Xw
          rw [show J Xw = Yw from rfl, h0, map_zero] at this
          exact hX₀_ne (congrArg Subtype.val (neg_eq_zero.mp this.symm))
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hYw_ne)
      have hH₀_ne : H₀ ≠ 0 := by
        intro h0
        have := hH₀_inner H₁
        rw [h0, opRealInner_symm, show (0 : V →L[ℂ] V) = (0 : ℝ) • (0 : V →L[ℂ] V) by simp,
          opRealInner_smul_right, zero_mul, hα_H₁] at this
        linarith [mul_pos hs₁_pos hXX_pos]
      have hH₀_pos : 0 < opRealInner H₀ H₀ :=
        lt_of_le_of_ne (opRealInner_self_nonneg _)
          (Ne.symm (mt (opRealInner_self_eq_zero_iff _).mp hH₀_ne))
      set c₀ : ℝ := α ⟨H₀, hH₀_in_𝔱⟩
      have hc₀_pos : 0 < c₀ := by
        have h := hH₀_inner ⟨H₀, hH₀_in_𝔱⟩
        exact pos_of_mul_pos_left (h ▸ hH₀_pos) hXX_pos.le
      set r₀ : ℝ := Real.sqrt c₀
      have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr hc₀_pos
      have hr₀_sq : r₀ ^ 2 = c₀ := Real.sq_sqrt hc₀_pos.le
      let e₁ : V →L[ℂ] V := r₀⁻¹ • Xw.1
      let e₂ : V →L[ℂ] V := r₀⁻¹ • Yw.1
      let e₃ : V →L[ℂ] V := c₀⁻¹ • H₀
      have he₁_mem : e₁ ∈ 𝔏 := 𝔏.smul_mem _ (hW_in_𝔏 Xw.2)
      have he₂_mem : e₂ ∈ 𝔏 := 𝔏.smul_mem _ (hW_in_𝔏 Yw.2)
      have he₃_mem : e₃ ∈ 𝔏 := 𝔏.smul_mem _ hH₀_in_𝔏
      have hH₀X : H₀ * Xw.1 - Xw.1 * H₀ = c₀ • Yw.1 :=
        congrArg Subtype.val (hα ⟨H₀, hH₀_in_𝔱⟩ Xw)
      have hH₀Y : H₀ * Yw.1 - Yw.1 * H₀ = (-c₀) • Xw.1 := by
        have h := congrArg Subtype.val (hα ⟨H₀, hH₀_in_𝔱⟩ Yw)
        change H₀ * Yw.1 - Yw.1 * H₀ = (c₀ • J Yw).1 at h
        rw [h, show J Yw = -Xw from hJ2 Xw]
        simp [smul_neg, neg_smul]
      refine ⟨e₁, e₂, e₃, he₁_mem, he₂_mem, he₃_mem, ?_, ?_⟩
      · refine ⟨h𝔏_skew _ he₁_mem, h𝔏_skew _ he₂_mem, h𝔏_skew _ he₃_mem, ?_, ?_, ?_⟩
        · simp only [e₁, e₂, e₃, smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_smul]
          congr 1
          rw [← hr₀_sq]; field_simp [hr₀_pos.ne']
        · simp only [e₁, e₂, e₃, smul_mul_assoc, mul_smul_comm, smul_smul]
          rw [mul_comm r₀⁻¹ c₀⁻¹, ← smul_sub]
          have hYH₀ : Yw.1 * H₀ - H₀ * Yw.1 = c₀ • Xw.1 := by
            rw [← neg_sub, hH₀Y, neg_smul, neg_neg]
          rw [hYH₀, smul_smul]
          congr 1
          field_simp [hc₀_pos.ne']
        · simp only [e₁, e₂, e₃, smul_mul_assoc, mul_smul_comm, smul_smul]
          rw [mul_comm r₀⁻¹ c₀⁻¹, ← smul_sub, hH₀X, smul_smul]
          congr 1
          field_simp [hc₀_pos.ne']
      · exact smul_ne_zero (inv_ne_zero hr₀_pos.ne') hX₀_ne
    · push Not at hscal
      obtain ⟨H, hH_not_scal⟩ := hscal
      obtain ⟨μ, x, hx_ne, hx_eig⟩ :=
        exists_eigenvalue_of_opRealInner_symm hW_ne (sqT H) (hsqT_symm H)
      let K : Submodule ℝ W := LinearMap.ker (sqT H - μ • LinearMap.id)
      let W' : Submodule ℝ (V →L[ℂ] V) := K.map W.subtype
      have hW'_le_W : W' ≤ W := by
        rintro _ ⟨y, _, rfl⟩; exact y.2
      have hW'_ne : W' ≠ ⊥ := by
        intro hbot
        have hxK : x ∈ K := by
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
            hx_eig, sub_self]
        have hxW' : (x : V →L[ℂ] V) ∈ (⊥ : Submodule ℝ (V →L[ℂ] V)) :=
          hbot ▸ Submodule.mem_map_of_mem hxK
        rw [Submodule.mem_bot] at hxW'
        exact hx_ne (Subtype.ext hxW')
      have hW'_lt_W : W' < W := by
        refine lt_of_le_of_ne hW'_le_W fun heq ↦ hH_not_scal μ ?_
        refine LinearMap.ext fun y ↦ ?_
        have hyW' : (y : V →L[ℂ] V) ∈ W' := heq.symm ▸ y.2
        obtain ⟨z, hzK, hzy⟩ := hyW'
        have hzeq : z = y := Subtype.ext hzy
        rw [hzeq] at hzK
        change y ∈ LinearMap.ker (sqT H - μ • LinearMap.id) at hzK
        rw [LinearMap.mem_ker, LinearMap.sub_apply] at hzK
        exact sub_eq_zero.mp hzK
      have hW'_inv : ∀ H' ∈ 𝔱, ∀ X ∈ W', H' * X - X * H' ∈ W' := by
        rintro H' hH' _ ⟨y, hyK, rfl⟩
        refine ⟨adT ⟨H', hH'⟩ y, ?_, rfl⟩
        change y ∈ LinearMap.ker (sqT H - μ • LinearMap.id) at hyK
        change adT ⟨H', hH'⟩ y ∈ LinearMap.ker (sqT H - μ • LinearMap.id)
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
          LinearMap.id_apply] at hyK ⊢
        have hy_eq : sqT H y = μ • y := sub_eq_zero.mp hyK
        have hcomm : sqT H (adT ⟨H', hH'⟩ y) = adT ⟨H', hH'⟩ (sqT H y) := by
          change -(adT H (adT H (adT ⟨H', hH'⟩ y))) = adT ⟨H', hH'⟩ (-(adT H (adT H y)))
          rw [map_neg, hadT_comm H ⟨H', hH'⟩, hadT_comm H ⟨H', hH'⟩]
        rw [hcomm, hy_eq, map_smul, sub_self]
      have hlt : Module.finrank ℝ W' < d := hdim ▸ Submodule.finrank_lt_finrank_of_lt hW'_lt_W
      exact ih (Module.finrank ℝ W') hlt (hW'_le_W.trans hW_le) hW'_ne hW'_inv rfl

/-- Every non-abelian closed connected subgroup $L \le \mathcal{U}(V)$ contains a nonzero
skew-adjoint $\mathfrak{so}(3)$-triple in its Lie algebra $\mathfrak{l}(L)$. -/
theorem exists_isSO3Triple_of_not_comm_closedSubgroup
    (L : Subgroup (unitary (V →L[ℂ] V)))
    (hL : IsClosed (L : Set (unitary (V →L[ℂ] V))))
    (hconn : IsConnected (L : Set (unitary (V →L[ℂ] V))))
    (hnc : ∃ a ∈ L, ∃ b ∈ L, a * b ≠ b * a) :
    ∃ e₁ e₂ e₃ : V →L[ℂ] V,
      e₁ ∈ closedSubgroupLieSubmodule L hL ∧
      e₂ ∈ closedSubgroupLieSubmodule L hL ∧
      e₃ ∈ closedSubgroupLieSubmodule L hL ∧
      IsSO3Triple e₁ e₂ e₃ ∧ e₁ ≠ 0 := by
  let _ : NormedAlgebra ℚ (V →L[ℂ] V) := NormedAlgebra.restrictScalars ℚ ℝ (V →L[ℂ] V)
  have _ : FiniteDimensional ℝ (V →L[ℂ] V) := FiniteDimensional.trans ℝ ℂ (V →L[ℂ] V)
  let 𝔏 := closedSubgroupLieSubmodule L hL
  have h𝔏_skew : ∀ A ∈ 𝔏, star A = -A := fun _ hA ↦
    ((mem_closedSubgroupLieSubmodule_iff hL).mp hA).1
  have h𝔏_br : ∀ A ∈ 𝔏, ∀ B ∈ 𝔏, A * B - B * A ∈ 𝔏 := fun _ hA _ hB ↦
    commutator_mem_closedSubgroupLieSubmodule hL hA hB
  -- Step 1: 𝔏 is non-abelian, since exp(𝔏) generates the connected subgroup L.
  have h𝔏_nc : ¬∀ A ∈ 𝔏, ∀ B ∈ 𝔏, A * B = B * A := by
    intro hcomm
    let S : Set L := {u : L | ∃ A ∈ 𝔏, NormedSpace.exp A = (u.1 : V →L[ℂ] V)}
    have hS_nhds : S ∈ 𝓝 (1 : L) := exp_closedSubgroupLieSubmodule_mem_nhds_one L hL
    have hS_comm : ∀ u ∈ S, ∀ v ∈ S, u * v = v * u := by
      rintro u ⟨A, hA, hu⟩ v ⟨B, hB, hv⟩
      apply Subtype.ext; apply Subtype.ext
      simp only [Submonoid.coe_mul, Subgroup.coe_mul]
      rw [← hu, ← hv]
      have hAB : Commute A B := hcomm A hA B hB
      rw [← NormedSpace.exp_add_of_commute hAB, add_comm,
        NormedSpace.exp_add_of_commute hAB.symm]
    let H : Subgroup L := Subgroup.closure S
    have hH_open : IsOpen (H : Set L) := Subgroup.isOpen_of_mem_nhds H
      (Filter.mem_of_superset hS_nhds Subgroup.subset_closure)
    have hH_clopen : IsClopen (H : Set L) := ⟨Subgroup.isClosed_of_isOpen H hH_open, hH_open⟩
    have : ConnectedSpace L := Subtype.connectedSpace hconn
    have hH_top : H = ⊤ := by
      rw [← Subgroup.coe_eq_univ]
      exact hH_clopen.eq_univ ⟨1, H.one_mem⟩
    have hall_comm : ∀ x y : L, x * y = y * x := by
      have hcentral : ∀ u ∈ S, ∀ y : L, u * y = y * u := by
        intro u hu y
        have hy : y ∈ H := hH_top ▸ Subgroup.mem_top y
        refine Subgroup.closure_induction (p := fun y _ ↦ u * y = y * u)
          (fun v hv ↦ hS_comm u hu v hv) (by simp)
          (fun a b _ _ ha hb ↦ by rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc])
          (fun a _ ha ↦ by
            have := congrArg (fun z ↦ a⁻¹ * z * a⁻¹) ha.symm
            simpa [mul_assoc] using this) hy
      intro x y
      have hx : x ∈ H := hH_top ▸ Subgroup.mem_top x
      refine Subgroup.closure_induction (p := fun x _ ↦ x * y = y * x)
        (fun u hu ↦ hcentral u hu y) (by simp)
        (fun a b _ _ ha hb ↦ by rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc])
        (fun a _ ha ↦ by
          have := congrArg (fun z ↦ a⁻¹ * z * a⁻¹) ha.symm
          simpa [mul_assoc] using this) hx
    obtain ⟨a, ha, b, hb, hne⟩ := hnc
    exact hne (congrArg Subtype.val (hall_comm ⟨a, ha⟩ ⟨b, hb⟩))
  -- Step 2: Choose a maximal abelian submodule 𝔱 ≤ 𝔏 by maximizing finrank.
  have hex_max : ∃ 𝔱 : Submodule ℝ (V →L[ℂ] V),
      𝔱 ≤ 𝔏 ∧ (∀ A ∈ 𝔱, ∀ B ∈ 𝔱, A * B = B * A) ∧
      (∀ X ∈ 𝔏, (∀ H ∈ 𝔱, H * X = X * H) → X ∈ 𝔱) := by
    let P : ℕ → Prop := fun k ↦
      ∃ 𝔱 : Submodule ℝ (V →L[ℂ] V),
        𝔱 ≤ 𝔏 ∧ (∀ A ∈ 𝔱, ∀ B ∈ 𝔱, A * B = B * A) ∧
        Module.finrank ℝ 𝔏 - Module.finrank ℝ 𝔱 = k
    have hP_ne : ∃ k, P k := ⟨Module.finrank ℝ 𝔏, ⊥, bot_le,
      fun A hA B hB ↦ by simp [(Submodule.mem_bot ℝ).mp hA, (Submodule.mem_bot ℝ).mp hB],
      by simp⟩
    let k₀ := @Nat.find P (Classical.decPred P) hP_ne
    obtain ⟨𝔱, h𝔱_le, h𝔱_comm, h𝔱_dim⟩ := @Nat.find_spec P (Classical.decPred P) hP_ne
    refine ⟨𝔱, h𝔱_le, h𝔱_comm, fun X hX hX_comm ↦ ?_⟩
    by_contra hX_not
    let 𝔱' : Submodule ℝ (V →L[ℂ] V) := 𝔱 ⊔ (ℝ ∙ X)
    have h𝔱'_le : 𝔱' ≤ 𝔏 := sup_le h𝔱_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hX))
    have h𝔱'_comm : ∀ A ∈ 𝔱', ∀ B ∈ 𝔱', A * B = B * A := by
      intro A hA B hB
      rw [Submodule.mem_sup] at hA hB
      obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := hA
      obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := hB
      rw [Submodule.mem_span_singleton] at ha₂ hb₂
      obtain ⟨r, rfl⟩ := ha₂
      obtain ⟨s, rfl⟩ := hb₂
      have h1 : a₁ * b₁ = b₁ * a₁ := h𝔱_comm a₁ ha₁ b₁ hb₁
      have h2 : a₁ * X = X * a₁ := hX_comm a₁ ha₁
      have h3 : b₁ * X = X * b₁ := hX_comm b₁ hb₁
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add,
        smul_comm r s (X * X), h1, h2, h3]
      abel
    have hlt : 𝔱 < 𝔱' := lt_of_le_of_ne le_sup_left fun heq ↦
      hX_not (heq ▸ (le_sup_right : (ℝ ∙ X) ≤ 𝔱') (Submodule.mem_span_singleton_self X))
    have hdim_lt : Module.finrank ℝ 𝔱 < Module.finrank ℝ 𝔱' :=
      Submodule.finrank_lt_finrank_of_lt hlt
    have hdim_le : Module.finrank ℝ 𝔱' ≤ Module.finrank ℝ 𝔏 :=
      Submodule.finrank_mono h𝔱'_le
    have hk_lt : Module.finrank ℝ 𝔏 - Module.finrank ℝ 𝔱' < k₀ := by
      dsimp only [k₀]; rw [← h𝔱_dim]; omega
    exact @Nat.find_min P (Classical.decPred P) hP_ne _ hk_lt ⟨𝔱', h𝔱'_le, h𝔱'_comm, rfl⟩
  obtain ⟨𝔱, h𝔱_le, h𝔱_comm, h𝔱_max⟩ := hex_max
  let 𝔪 := opOrthComp 𝔱 𝔏
  have h𝔪_ne : 𝔪 ≠ ⊥ := by
    intro hbot
    have hsup : 𝔱 = 𝔏 := by
      have h := sup_opOrthComp_eq h𝔱_le
      change 𝔱 ⊔ 𝔪 = 𝔏 at h
      rwa [hbot, sup_bot_eq] at h
    exact h𝔏_nc (hsup ▸ h𝔱_comm)
  have h𝔪_inv : ∀ H ∈ 𝔱, ∀ X ∈ 𝔪, H * X - X * H ∈ 𝔪 := by
    intro H hH X hX
    have hX' := mem_opOrthComp_iff.mp hX
    refine mem_opOrthComp_iff.mpr ⟨h𝔏_br H (h𝔱_le hH) X hX'.1, fun H' hH' ↦ ?_⟩
    have hskew := opRealInner_commutator_skew (C := H')
      (h𝔏_skew _ (h𝔱_le hH)) (h𝔏_skew _ hX'.1)
    rw [h𝔱_comm H hH H' hH', sub_self,
      show (0 : V →L[ℂ] V) = (0 : ℝ) • (0 : V →L[ℂ] V) by simp,
      opRealInner_smul_right, zero_mul, add_zero] at hskew
    rw [opRealInner_symm, hskew]
  exact exists_so3_in_invariant_orth h𝔏_skew h𝔏_br h𝔱_le h𝔱_comm h𝔱_max le_rfl h𝔪_ne h𝔪_inv

end SO3Triples

/-! ### Section 3: Highest-Weight Ladder and Operator-Norm Bound -/

section HighestWeight

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [CompleteSpace V]

omit [FiniteDimensional ℂ V] in
private lemma isSymmetric_H_of_isSO3Triple {e₁ e₂ e₃ : V →L[ℂ] V} (h : IsSO3Triple e₁ e₂ e₃) :
    (((-2 * Complex.I) • e₁).toLinearMap).IsSymmetric := by
  have hstar : star ((-2 * Complex.I) • e₁) = (-2 * Complex.I) • e₁ := by
    have hsc : star (-2 * Complex.I) = 2 * Complex.I := by simp
    rw [star_smul, h.skew₁, hsc, smul_neg, ← neg_smul, neg_mul]
  intro x y
  change ⟪((-2 * Complex.I) • e₁) x, y⟫_ℂ = ⟪x, ((-2 * Complex.I) • e₁) y⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right]
  exact congrArg (fun T : V →L[ℂ] V ↦ ⟪x, T y⟫_ℂ) hstar

omit [FiniteDimensional ℂ V] in
private lemma so3_ladder_commutators {e₁ e₂ e₃ : V →L[ℂ] V} (h : IsSO3Triple e₁ e₂ e₃) :
    let H : V →L[ℂ] V := (-2 * Complex.I) • e₁
    let E : V →L[ℂ] V := e₂ - Complex.I • e₃
    let F : V →L[ℂ] V := -e₂ - Complex.I • e₃
    H * E - E * H = (2 : ℂ) • E ∧
    H * F - F * H = (-2 : ℂ) • F ∧
    E * F - F * E = H := by
  intro H E F
  have h12 : e₁ * e₂ - e₂ * e₁ = e₃ := h.bracket₁₂
  have h23 : e₂ * e₃ - e₃ * e₂ = e₁ := h.bracket₂₃
  have h13 : e₁ * e₃ - e₃ * e₁ = -e₂ := by rw [← neg_sub, h.bracket₃₁]
  have hI : (-2 * Complex.I) * Complex.I = (2 : ℂ) := by
    rw [mul_assoc, Complex.I_mul_I]; ring
  have hI' : Complex.I * (-2 * Complex.I) = (2 : ℂ) := by rw [mul_comm, hI]
  refine ⟨?_, ?_, ?_⟩
  · have hcalc : H * E - E * H =
        (-2 * Complex.I) • (e₁ * e₂ - e₂ * e₁) - (2 : ℂ) • (e₁ * e₃ - e₃ * e₁) := by
      dsimp only [H, E]
      simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul, hI, hI']
      abel
    rw [hcalc, h12, h13, smul_neg, sub_neg_eq_add]
    dsimp only [E]
    rw [smul_sub, smul_smul, show (-2 * Complex.I) • e₃ = -((2 * Complex.I) • e₃) by
      rw [← neg_smul, neg_mul]]
    abel
  · have hcalc : H * F - F * H =
        -((-2 * Complex.I) • (e₁ * e₂ - e₂ * e₁)) - (2 : ℂ) • (e₁ * e₃ - e₃ * e₁) := by
      dsimp only [H, F]
      simp only [mul_sub, sub_mul, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm,
        smul_sub, smul_neg, smul_smul]
      have h2I : (2 * Complex.I) * Complex.I = (-2 : ℂ) := by
        rw [mul_assoc, Complex.I_mul_I]; ring
      have h2I' : Complex.I * (2 * Complex.I) = (-2 : ℂ) := by rw [mul_comm, h2I]
      simp only [h2I, h2I', neg_smul, neg_neg]
      abel
    rw [hcalc, h12, h13, smul_neg, sub_neg_eq_add]
    dsimp only [F]
    rw [smul_sub, smul_neg, smul_smul, neg_smul, neg_neg,
      show (-2 * Complex.I) • e₃ = -((2 * Complex.I) • e₃) by rw [← neg_smul, neg_mul],
      neg_neg]
    abel
  · have hcalc : E * F - F * E = (-2 * Complex.I) • (e₂ * e₃ - e₃ * e₂) := by
      dsimp only [E, F]
      simp only [mul_sub, sub_mul, mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm, smul_sub,
        smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul]
      have h1 : (2 * Complex.I) • (e₂ * e₃) = Complex.I • (e₂ * e₃) + Complex.I • (e₂ * e₃) := by
        rw [show (2 * Complex.I) = Complex.I + Complex.I by ring, add_smul]
      have h2 : (2 * Complex.I) • (e₃ * e₂) = Complex.I • (e₃ * e₂) + Complex.I • (e₃ * e₂) := by
        rw [show (2 * Complex.I) = Complex.I + Complex.I by ring, add_smul]
      simp only [neg_smul, h1, h2]
      abel
    rw [hcalc, h23]

/-- **Highest-weight ladder for an $\mathfrak{so}(3)$-triple**: on any nontrivial finite-dimensional
complex Hilbert space $V$, an $\mathfrak{so}(3)$-triple $(e_1, e_2, e_3)$ admits a highest-weight
ladder $v_0, \dots, v_m \in V$ of linearly independent vectors with every real eigenvalue of
$H = -2i e_1$ bounded above by $m$. -/
theorem exists_highestWeight_ladder_of_isSO3Triple {e₁ e₂ e₃ : V →L[ℂ] V}
    (h : IsSO3Triple e₁ e₂ e₃) (hpos : 0 < Module.finrank ℂ V) :
    ∃ (m : ℕ) (v : Fin (m + 1) → V),
      LinearIndependent ℂ v ∧
      (∀ k : Fin (m + 1),
        ((-2 * Complex.I) • e₁) (v k) = ((m - 2 * k.1 : ℝ) : ℂ) • v k) ∧
      (∀ k : Fin (m + 1),
        (-e₂ - Complex.I • e₃) (v k) =
          if hk : k.1 + 1 < m + 1 then v ⟨k.1 + 1, hk⟩ else 0) ∧
      (e₂ - Complex.I • e₃) (v ⟨0, Nat.succ_pos m⟩) = 0 ∧
      (∀ (k' : ℕ) (hk' : k' + 1 < m + 1),
        (e₂ - Complex.I • e₃) (v ⟨k' + 1, hk'⟩) =
          ((((k' + 1 : ℕ) : ℝ) * (m - k' : ℝ) : ℝ) : ℂ) • v ⟨k', by omega⟩) ∧
      (∀ μ : ℝ, Module.End.HasEigenvalue (((-2 * Complex.I) • e₁).toLinearMap) (μ : ℂ) →
        μ ≤ m) := by
  let H : V →L[ℂ] V := (-2 * Complex.I) • e₁
  let E : V →L[ℂ] V := e₂ - Complex.I • e₃
  let F : V →L[ℂ] V := -e₂ - Complex.I • e₃
  have hcomm := so3_ladder_commutators h
  have hsym := isSymmetric_H_of_isSO3Triple h
  let μ : ℝ := hsym.eigenvalues rfl ⟨0, hpos⟩
  let v₀ : V := hsym.eigenvectorBasis rfl ⟨0, hpos⟩
  have hv₀_ne : v₀ ≠ 0 := (hsym.eigenvectorBasis rfl).toBasis.ne_zero ⟨0, hpos⟩
  have hHv₀ : H v₀ = (μ : ℂ) • v₀ := hsym.apply_eigenvectorBasis rfl ⟨0, hpos⟩
  have hEv₀ : E v₀ = 0 := by
    by_contra hne
    have hHE : H (E v₀) = ((μ + 2 : ℝ) : ℂ) • (E v₀) := by
      have h1 : H (E v₀) - E (H v₀) = (2 : ℂ) • E v₀ :=
        congrArg (fun T : V →L[ℂ] V ↦ T v₀) hcomm.1
      rw [hHv₀, map_smul] at h1
      have h2 : H (E v₀) = ((μ : ℂ) + 2) • E v₀ := by rw [add_smul, ← h1]; abel
      simpa [Complex.ofReal_add] using h2
    have heig : Module.End.HasEigenvalue H.toLinearMap ((μ + 2 : ℝ) : ℂ) :=
      Module.End.hasEigenvalue_of_hasEigenvector
        ⟨by rw [Module.End.mem_eigenspace_iff]; exact hHE, hne⟩
    obtain ⟨j, hj⟩ := hsym.exists_eigenvalues_eq rfl heig
    have hj_real : hsym.eigenvalues rfl j = μ + 2 := Complex.ofReal_injective hj
    have hant : hsym.eigenvalues rfl j ≤ μ :=
      hsym.eigenvalues_antitone rfl (show (⟨0, hpos⟩ : Fin _) ≤ j from Nat.zero_le j.1)
    linarith
  let v : ℕ → V := fun k ↦ Nat.iterate F k v₀
  have hv_succ : ∀ k : ℕ, v (k + 1) = F (v k) := fun k ↦ Function.iterate_succ_apply' F k v₀
  have hHv : ∀ k : ℕ, H (v k) = ((μ - 2 * k : ℝ) : ℂ) • v k := by
    intro k
    induction k with
    | zero => simpa [v] using hHv₀
    | succ k ih =>
        rw [hv_succ k]
        have h1 : H (F (v k)) - F (H (v k)) = (-2 : ℂ) • F (v k) :=
          congrArg (fun T : V →L[ℂ] V ↦ T (v k)) hcomm.2.1
        rw [ih, map_smul] at h1
        have h2 : H (F (v k)) = (((μ - 2 * k : ℝ) : ℂ) + (-2 : ℂ)) • F (v k) := by
          rw [add_smul, ← h1]; abel
        rw [h2]; congr 1; push_cast; ring
  have hEv : ∀ k : ℕ, E (v (k + 1)) = ((((k + 1 : ℕ) : ℝ) * (μ - k) : ℝ) : ℂ) • v k := by
    intro k
    induction k with
    | zero =>
        rw [hv_succ 0]
        have h1 : E (F v₀) - F (E v₀) = H v₀ :=
          congrArg (fun T : V →L[ℂ] V ↦ T v₀) hcomm.2.2
        rw [hEv₀, map_zero, sub_zero, hHv₀] at h1
        simpa [v] using h1
    | succ k ih =>
        rw [hv_succ (k + 1)]
        have h1 : E (F (v (k + 1))) - F (E (v (k + 1))) = H (v (k + 1)) :=
          congrArg (fun T : V →L[ℂ] V ↦ T (v (k + 1))) hcomm.2.2
        rw [ih, map_smul, ← hv_succ k, hHv (k + 1)] at h1
        have h2 : E (F (v (k + 1))) =
            (((((k + 1 : ℕ) : ℝ) * (μ - k) : ℝ) : ℂ) +
              ((μ - 2 * ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ)) • v (k + 1) := by
          rw [add_smul, ← h1]; abel
        rw [h2]; congr 1; push_cast; ring
  have horth : ∀ i j : ℕ, i ≠ j → ⟪v i, v j⟫_ℂ = 0 := by
    intro i j hij
    have h1 : ⟪H (v i), v j⟫_ℂ = ⟪v i, H (v j)⟫_ℂ := hsym (v i) (v j)
    rw [hHv i, hHv j, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h1
    have hsub : (((μ - 2 * i : ℝ) : ℂ) - ((μ - 2 * j : ℝ) : ℂ)) * ⟪v i, v j⟫_ℂ = 0 := by
      rw [sub_mul, h1, sub_self]
    have hne : (((μ - 2 * i : ℝ) : ℂ) - ((μ - 2 * j : ℝ) : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_sub, Ne, Complex.ofReal_eq_zero]
      intro heq
      exact hij (Nat.cast_injective (by linarith : (i : ℝ) = (j : ℝ)))
    exact (mul_eq_zero.mp hsub).resolve_left hne
  have hex_zero : ∃ n : ℕ, v n = 0 := by
    by_contra hall
    push Not at hall
    have hlin : LinearIndependent ℂ (fun i : Fin (Module.finrank ℂ V + 1) ↦ v i.1) :=
      linearIndependent_of_ne_zero_of_inner_eq_zero
        (fun i ↦ hall i.1) (fun i j hij ↦ horth i.1 j.1 (Fin.val_ne_of_ne hij))
    have hcard := hlin.fintype_card_le_finrank
    simp at hcard
  let n₀ := @Nat.find (fun n ↦ v n = 0) (Classical.decPred _) hex_zero
  have hn₀_zero : v n₀ = 0 := @Nat.find_spec (fun n ↦ v n = 0) (Classical.decPred _) hex_zero
  have hn₀_pos : 0 < n₀ := by
    by_contra h0
    have : n₀ = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt h0)
    rw [this] at hn₀_zero
    exact hv₀_ne hn₀_zero
  let m := n₀ - 1
  have hm_succ : m + 1 = n₀ := Nat.sub_add_cancel hn₀_pos
  have hvm_ne : v m ≠ 0 :=
    @Nat.find_min (fun n ↦ v n = 0) (Classical.decPred _) hex_zero m (by omega)
  have hμ_eq : μ = m := by
    have hEm : E (v (m + 1)) = 0 := by rw [hm_succ, hn₀_zero, map_zero]
    rw [hEv m] at hEm
    have hcoeff0 : ((((m + 1 : ℕ) : ℝ) * (μ - m) : ℝ) : ℂ) = 0 :=
      (smul_eq_zero.mp hEm).resolve_right hvm_ne
    have hr : ((m + 1 : ℕ) : ℝ) * (μ - m) = 0 := Complex.ofReal_eq_zero.mp hcoeff0
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    linarith [(mul_eq_zero.mp hr).resolve_left hm1]
  have hlin : LinearIndependent ℂ (fun i : Fin (m + 1) ↦ v i.1) :=
    linearIndependent_of_ne_zero_of_inner_eq_zero
      (fun i ↦ @Nat.find_min (fun n ↦ v n = 0) (Classical.decPred _) hex_zero i.1 (by omega))
      (fun i j hij ↦ horth i.1 j.1 (Fin.val_ne_of_ne hij))
  refine ⟨m, fun k ↦ v k.1, hlin, ?_, ?_, hEv₀, ?_, ?_⟩
  · intro k; rw [← hμ_eq]; exact hHv k.1
  · intro k
    rw [← hv_succ k.1]
    split_ifs with hk
    · rfl
    · have hkeq : k.1 + 1 = n₀ := by omega
      rw [hkeq, hn₀_zero]
  · intro k' hk'
    rw [← hμ_eq]
    exact hEv k'
  · intro ν hν
    obtain ⟨j, hj⟩ := hsym.exists_eigenvalues_eq rfl hν
    have hj_real : hsym.eigenvalues rfl j = ν := Complex.ofReal_injective hj
    have hant : hsym.eigenvalues rfl j ≤ μ :=
      hsym.eigenvalues_antitone rfl (show (⟨0, hpos⟩ : Fin _) ≤ j from Nat.zero_le j.1)
    linarith

/-- Highest-weight bound: every skew-adjoint $\mathfrak{so}(3)$-triple on $V$ satisfies
$\|e_1\| \le \frac{1}{2} \dim_{\mathbb{C}} V$. -/
theorem norm_le_finrank_div_two_of_isSO3Triple {e₁ e₂ e₃ : V →L[ℂ] V}
    (h : IsSO3Triple e₁ e₂ e₃) :
    ‖e₁‖ ≤ (Module.finrank ℂ V : ℝ) / 2 := by
  by_cases hdim : Module.finrank ℂ V = 0
  · have : Subsingleton V := Module.finrank_zero_iff.mp hdim
    have h0 : e₁ = 0 := ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _
    simp [h0, hdim]
  have hpos : 0 < Module.finrank ℂ V := Nat.pos_of_ne_zero hdim
  have hmax_le : ∀ {f₁ f₂ f₃ : V →L[ℂ] V} (hf : IsSO3Triple f₁ f₂ f₃) (ν : ℝ),
      Module.End.HasEigenvalue (((-2 * Complex.I) • f₁).toLinearMap) (ν : ℂ) →
      ν ≤ (Module.finrank ℂ V : ℝ) := by
    intro f₁ f₂ f₃ hf ν hν
    obtain ⟨m, v, hv_li, _, _, _, _, hbound⟩ := exists_highestWeight_ladder_of_isSO3Triple hf hpos
    have hcard : m + 1 ≤ Module.finrank ℂ V := by
      simpa using hv_li.fintype_card_le_finrank
    have hm_le : (m : ℝ) ≤ (Module.finrank ℂ V : ℝ) := by exact_mod_cast (by omega : m ≤ _)
    exact (hbound ν hν).trans hm_le
  let H : V →L[ℂ] V := (-2 * Complex.I) • e₁
  have hsym := isSymmetric_H_of_isSO3Triple h
  have h_eig_abs : ∀ j : Fin (Module.finrank ℂ V),
      |hsym.eigenvalues rfl j| ≤ (Module.finrank ℂ V : ℝ) := by
    intro j
    rw [abs_le]
    have hpos_eig : Module.End.HasEigenvalue H.toLinearMap ((hsym.eigenvalues rfl j : ℝ) : ℂ) :=
      hsym.hasEigenvalue_eigenvalues rfl j
    refine ⟨?_, hmax_le h _ hpos_eig⟩
    have hneg_eig : Module.End.HasEigenvalue (((-2 * Complex.I) • (-e₁)).toLinearMap)
        ((-(hsym.eigenvalues rfl j) : ℝ) : ℂ) := by
      refine Module.End.hasEigenvalue_of_hasEigenvector
        ⟨?_, (hsym.eigenvectorBasis rfl).toBasis.ne_zero j⟩
      rw [Module.End.mem_eigenspace_iff]
      have hj := hsym.apply_eigenvectorBasis rfl j
      change (((-2 * Complex.I) • (-e₁)) ((hsym.eigenvectorBasis rfl) j)) =
        ((-(hsym.eigenvalues rfl j) : ℝ) : ℂ) • (hsym.eigenvectorBasis rfl) j
      rw [smul_neg, neg_apply]
      change -(((-2 * Complex.I) • e₁).toLinearMap ((hsym.eigenvectorBasis rfl) j)) = _
      rw [hj, Complex.ofReal_neg, neg_smul]
      rfl
    have hle := hmax_le (isSO3Triple_neg_fst h) _ hneg_eig
    linarith
  have hH_norm : ‖H‖ ≤ (Module.finrank ℂ V : ℝ) := by
    refine ContinuousLinearMap.opNorm_le_bound H (Nat.cast_nonneg _) fun x ↦ ?_
    let b := hsym.eigenvectorBasis rfl
    have hHx_sq : ‖H x‖ ^ 2 =
        ∑ j : Fin (Module.finrank ℂ V), |hsym.eigenvalues rfl j| ^ 2 * ‖b.repr x j‖ ^ 2 := by
      rw [← b.sum_sq_norm_inner_right (H x)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hinner : ⟪b j, H x⟫_ℂ = (hsym.eigenvalues rfl j : ℂ) * b.repr x j := by
        change ⟪b j, ((-2 * Complex.I) • e₁).toLinearMap x⟫_ℂ = _
        rw [← hsym (b j) x, hsym.apply_eigenvectorBasis rfl j, inner_smul_left,
          OrthonormalBasis.repr_apply_apply]
        simp [b]
      rw [hinner, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have hx_sq : ‖x‖ ^ 2 = ∑ j : Fin (Module.finrank ℂ V), ‖b.repr x j‖ ^ 2 := by
      rw [← b.sum_sq_norm_inner_right x]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [b.repr_apply_apply]
    have hle_sq : ‖H x‖ ^ 2 ≤ ((Module.finrank ℂ V : ℝ) * ‖x‖) ^ 2 := by
      rw [hHx_sq, mul_pow, hx_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact pow_le_pow_left₀ (abs_nonneg _) (h_eig_abs j) 2
    nlinarith [norm_nonneg (H x), mul_nonneg (Nat.cast_nonneg (α := ℝ) (Module.finrank ℂ V))
      (norm_nonneg x)]
  have he₁_eq : e₁ = (Complex.I / 2) • H := by
    dsimp only [H]
    rw [smul_smul]
    have hc : Complex.I / 2 * (-2 * Complex.I) = 1 := by
      calc Complex.I / 2 * (-2 * Complex.I) = -(Complex.I * Complex.I) := by ring
        _ = 1 := by rw [Complex.I_mul_I, neg_neg]
    rw [hc, one_smul]
  rw [he₁_eq, norm_smul, norm_div, Complex.norm_I, Complex.norm_ofNat]
  linarith

end HighestWeight

end PaperLib.Dynamics.Topological
