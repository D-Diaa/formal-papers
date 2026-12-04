module

public import PaperLib.Dynamics.Topological.UnitaryQuaternionIntegration
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Unitary Representations of $\mathcal{U}(\mathbb{H})$: Equicontinuity and Section Lifting

Two key representation-theoretic tools for continuous unitary representations of the unit Hamilton
quaternions $\mathcal{U}(\mathbb{H}) \simeq \mathrm{SU}(2)$ on a finite-dimensional complex
Hilbert space $V$:

1. **Uniform equicontinuity**: for every $\varepsilon > 0$, there is a neighborhood $U$ of $1$ in
   $\mathcal{U}(\mathbb{H})$ such that $\|\psi(q) - 1\| < \varepsilon$ for every continuous
   homomorphism $\psi \colon \mathcal{U}(\mathbb{H}) \to \mathcal{U}(V)$ and every $q \in U$.
2. **Surjective section lifting**: every surjective continuous homomorphism
   $\pi \colon E \to \mathcal{U}(\mathbb{H})$ from a closed subgroup $E \le \mathcal{U}(V)$ admits
   a continuous homomorphism section $s \colon \mathcal{U}(\mathbb{H}) \to E$ with
   $\pi \circ s = \mathrm{id}$.

All results in this module are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Dynamics.Topological.quatToOp`

## Main results

- `PaperLib.Dynamics.Topological.exists_nhds_one_unitaryQuaternion_forall_hom_norm_sub_lt`
- `PaperLib.Dynamics.Topological.exists_hom_unitaryQuaternion_section_of_surjective`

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

/-! ### Section 2: Uniform Equicontinuity of $\mathcal{U}(\mathbb{H}) \to \mathcal{U}(V)$ -/

section Equicontinuity

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

private lemma norm_exp_sub_one_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (A : 𝔸) :
    ‖NormedSpace.exp A - 1‖ ≤ Real.exp ‖A‖ - 1 := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  have hsumA := NormedSpace.expSeries_summable' (𝕂 := ℝ) A
  have hsumR := NormedSpace.expSeries_summable' (𝕂 := ℝ) ‖A‖
  have hA_eq : NormedSpace.exp A - 1 =
      ∑' n : ℕ, ((Nat.factorial (n + 1) : ℝ)⁻¹) • A ^ (n + 1) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    dsimp only
    rw [hsumA.tsum_eq_zero_add]
    simp
  have hR_eq : Real.exp ‖A‖ - 1 =
      ∑' n : ℕ, ((Nat.factorial (n + 1) : ℝ)⁻¹) * ‖A‖ ^ (n + 1) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    dsimp only
    rw [hsumR.tsum_eq_zero_add]
    simp [smul_eq_mul]
  rw [hA_eq, hR_eq]
  have hsum_norm : Summable (fun n : ℕ ↦ ((Nat.factorial (n + 1) : ℝ)⁻¹) * ‖A‖ ^ (n + 1)) := by
    have := (summable_nat_add_iff 1).mpr hsumR
    simpa [smul_eq_mul] using this
  have hle : ∀ n : ℕ, ‖((Nat.factorial (n + 1) : ℝ)⁻¹) • A ^ (n + 1)‖ ≤
      ((Nat.factorial (n + 1) : ℝ)⁻¹) * ‖A‖ ^ (n + 1) := by
    intro n
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    exact mul_le_mul_of_nonneg_left (norm_pow_le' A (Nat.succ_pos n))
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact norm_tsum_le_tsum_norm (hsum_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle) |>.trans
    (Summable.tsum_le_tsum hle (hsum_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle) hsum_norm)

private lemma eq_of_forall_exp_smul_eq {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] {A B : 𝔸} (h : ∀ t : ℝ, NormedSpace.exp (t • A) = NormedSpace.exp (t • B)) :
    A = B := by
  have hdA := hasDerivAt_exp_smul A
  have hdB := hasDerivAt_exp_smul B
  have hfun : (fun t : ℝ ↦ NormedSpace.exp (t • A)) = fun t ↦ NormedSpace.exp (t • B) :=
    funext h
  rw [hfun] at hdA
  exact hdA.unique hdB

private lemma exp_smul_conj_eq_exp_smul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (A B : 𝔸) (t s : ℝ) :
    NormedSpace.exp (t • A) * NormedSpace.exp (s • B) * NormedSpace.exp ((-t) • A) =
      NormedSpace.exp (s • (NormedSpace.exp (t • A) * B * NormedSpace.exp ((-t) • A))) := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  have h1 : NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A) = 1 := by
    rw [← NormedSpace.exp_add_of_commute ((Commute.refl A).smul_left _ |>.smul_right _),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  have h2 : NormedSpace.exp ((-t) • A) * NormedSpace.exp (t • A) = 1 := by
    rw [← NormedSpace.exp_add_of_commute ((Commute.refl A).smul_left _ |>.smul_right _),
      ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
  let u : 𝔸ˣ := ⟨NormedSpace.exp (t • A), NormedSpace.exp ((-t) • A), h1, h2⟩
  have hsmul : s • (NormedSpace.exp (t • A) * B * NormedSpace.exp ((-t) • A)) =
      (u : 𝔸) * (s • B) * (↑u⁻¹ : 𝔸) := by
    simp [u, mul_assoc]
  rw [hsmul]
  exact (NormedSpace.exp_units_conj u (s • B)).symm

private lemma hasDerivAt_conj_exp {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (A B : 𝔸) :
    HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • A) * B * NormedSpace.exp ((-t) • A))
      (A * B - B * A) 0 := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  have hd1 := hasDerivAt_exp_smul A
  have hd2 : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp ((-t) • A)) (-A) 0 := by
    simpa [neg_smul, smul_neg] using hasDerivAt_exp_smul (-A)
  have hd : HasDerivAt (fun t : ℝ ↦ (NormedSpace.exp (t • A) * B) * NormedSpace.exp ((-t) • A))
      ((A * B) * NormedSpace.exp ((-0 : ℝ) • A) + (NormedSpace.exp ((0 : ℝ) • A) * B) * (-A)) 0 :=
    (hd1.mul_const B).mul hd2
  simpa [sub_eq_add_neg, NormedSpace.exp_zero] using hd

private lemma qBasis₁_eq : qBasis₁ = ⟨0, 1 / 2, 0, 0⟩ := by
  have h := qBasis_decomp ⟨0, 1 / 2, 0, 0⟩ rfl
  simpa using h.symm

private lemma qBasis₂_eq : qBasis₂ = ⟨0, 0, 1 / 2, 0⟩ := by
  have h := qBasis_decomp ⟨0, 0, 1 / 2, 0⟩ rfl
  simpa using h.symm

private lemma qBasis₃_eq : qBasis₃ = ⟨0, 0, 0, 1 / 2⟩ := by
  have h := qBasis_decomp ⟨0, 0, 0, 1 / 2⟩ rfl
  simpa using h.symm

private lemma exists_diff_of_hom_unitaryQuaternion
    (ψ : unitary (Quaternion ℝ) →ₜ* unitary (V →L[ℂ] V)) :
    ∃ e₁ e₂ e₃ : V →L[ℂ] V,
      IsSO3Triple e₁ e₂ e₃ ∧
      ∀ v : Quaternion ℝ, (hv : v.re = 0) →
        (ψ ⟨NormedSpace.exp v, exp_mem_unitary_quaternion_of_re_eq_zero hv⟩ : V →L[ℂ] V) =
          NormedSpace.exp ((2 * v.imI) • e₁ + (2 * v.imJ) • e₂ + (2 * v.imK) • e₃) := by
  let _ : NormedAlgebra ℚ (V →L[ℂ] V) := NormedAlgebra.restrictScalars ℚ ℝ (V →L[ℂ] V)
  let _ : NormedAlgebra ℚ (Quaternion ℝ) := NormedAlgebra.restrictScalars ℚ ℝ (Quaternion ℝ)
  -- For each pure imaginary quaternion v, extract the generator dψ v.
  have hgen : ∀ v : Quaternion ℝ, (hv : v.re = 0) →
      ∃ A : V →L[ℂ] V, star A = -A ∧
        ∀ t : ℝ, (ψ ⟨NormedSpace.exp (t • v),
          exp_mem_unitary_quaternion_of_re_eq_zero (by simp [hv])⟩ : V →L[ℂ] V) =
            NormedSpace.exp (t • A) := by
    intro v hv
    let γ : Multiplicative ℝ →ₜ* unitary (V →L[ℂ] V) :=
      { toFun := fun x ↦ ψ ⟨NormedSpace.exp (Multiplicative.toAdd x • v),
          exp_mem_unitary_quaternion_of_re_eq_zero (by simp [hv])⟩
        map_one' := by
          convert map_one ψ
          simp [NormedSpace.exp_zero]
        map_mul' := fun x y ↦ by
          rw [← map_mul]; congr 1; apply Subtype.ext
          simp only [Submonoid.coe_mul, toAdd_mul, add_smul]
          exact NormedSpace.exp_add_of_commute ((Commute.refl v).smul_left _ |>.smul_right _)
        continuous_toFun := ψ.continuous.comp (Continuous.subtype_mk
          (NormedSpace.exp_continuous.comp
            ((continuous_toAdd.smul continuous_const))) _) }
    obtain ⟨A, ⟨hAskew, hAeq⟩, _⟩ := exists_eq_exp_smul_of_continuous_hom γ
    exact ⟨A, hAskew, fun t ↦ hAeq t⟩
  let dψ : {v : Quaternion ℝ // v.re = 0} → V →L[ℂ] V := fun v ↦ Classical.choose (hgen v.1 v.2)
  have hdψ_skew : ∀ v : {v : Quaternion ℝ // v.re = 0}, star (dψ v) = -dψ v := fun v ↦
    (Classical.choose_spec (hgen v.1 v.2)).1
  have hdψ_exp : ∀ (v : {v : Quaternion ℝ // v.re = 0}) (t : ℝ),
      (ψ ⟨NormedSpace.exp (t • v.1),
        exp_mem_unitary_quaternion_of_re_eq_zero (by simp [v.2])⟩ : V →L[ℂ] V) =
        NormedSpace.exp (t • dψ v) := fun v t ↦ (Classical.choose_spec (hgen v.1 v.2)).2 t
  have hdψ_smul : ∀ (c : ℝ) (v : {v : Quaternion ℝ // v.re = 0}),
      dψ ⟨c • v.1, by simp [v.2]⟩ = c • dψ v := by
    intro c v
    refine eq_of_forall_exp_smul_eq fun t ↦ ?_
    have h1 := hdψ_exp ⟨c • v.1, by simp [v.2]⟩ t
    have h2 := hdψ_exp v (t * c)
    have hq : (⟨NormedSpace.exp (t • (c • v.1)),
        exp_mem_unitary_quaternion_of_re_eq_zero (by simp [v.2])⟩ : unitary (Quaternion ℝ)) =
        ⟨NormedSpace.exp ((t * c) • v.1),
          exp_mem_unitary_quaternion_of_re_eq_zero (by simp [v.2])⟩ := by
      apply Subtype.ext
      exact congrArg NormedSpace.exp (smul_smul t c v.1)
    rw [← h1, hq, h2, smul_smul]
  have hdψ_add : ∀ u v : {v : Quaternion ℝ // v.re = 0},
      dψ ⟨u.1 + v.1, by simp [u.2, v.2]⟩ = dψ u + dψ v := by
    intro u v
    refine eq_of_forall_exp_smul_eq fun t ↦ ?_
    have hq_lim := tendsto_exp_div_mul_exp_div_pow
      (norm_one (α := Quaternion ℝ)).le (t • u.1) (t • v.1)
    have hq_unit : Tendsto
        (fun n : ℕ ↦
          (⟨NormedSpace.exp (((n : ℝ)⁻¹) • (t • u.1)),
            exp_mem_unitary_quaternion_of_re_eq_zero (by simp [u.2])⟩ *
           ⟨NormedSpace.exp (((n : ℝ)⁻¹) • (t • v.1)),
            exp_mem_unitary_quaternion_of_re_eq_zero (by simp [v.2])⟩ :
            unitary (Quaternion ℝ)) ^ n)
        atTop
        (𝓝 ⟨NormedSpace.exp (t • (u.1 + v.1)),
          exp_mem_unitary_quaternion_of_re_eq_zero (by simp [u.2, v.2])⟩) := by
      rw [tendsto_subtype_rng]
      simpa only [SubmonoidClass.coe_pow, Submonoid.coe_mul, smul_add] using hq_lim
    have hψ_lim : Tendsto
        (fun n : ℕ ↦
          (NormedSpace.exp (((n : ℝ)⁻¹) • (t • dψ u)) *
           NormedSpace.exp (((n : ℝ)⁻¹) • (t • dψ v))) ^ n)
        atTop
        (𝓝 (NormedSpace.exp (t • dψ ⟨u.1 + v.1, by simp [u.2, v.2]⟩))) := by
      have h1 : Tendsto
          (fun n : ℕ ↦
            (ψ ((⟨NormedSpace.exp (((n : ℝ)⁻¹) • (t • u.1)),
              exp_mem_unitary_quaternion_of_re_eq_zero (by simp [u.2])⟩ *
             ⟨NormedSpace.exp (((n : ℝ)⁻¹) • (t • v.1)),
              exp_mem_unitary_quaternion_of_re_eq_zero (by simp [v.2])⟩ :
              unitary (Quaternion ℝ)) ^ n) : V →L[ℂ] V))
          atTop
          (𝓝 (ψ ⟨NormedSpace.exp (t • (u.1 + v.1)),
            exp_mem_unitary_quaternion_of_re_eq_zero (by simp [u.2, v.2])⟩ : V →L[ℂ] V)) :=
        (continuous_subtype_val.comp ψ.continuous).continuousAt.tendsto.comp hq_unit
      rw [hdψ_exp ⟨u.1 + v.1, by simp [u.2, v.2]⟩ t] at h1
      refine h1.congr fun n ↦ ?_
      simp only [map_pow, map_mul, SubmonoidClass.coe_pow, Submonoid.coe_mul]
      have hu' : (ψ ⟨NormedSpace.exp (((n : ℝ)⁻¹) • (t • u.1)),
          exp_mem_unitary_quaternion_of_re_eq_zero (by simp [u.2])⟩ : V →L[ℂ] V) =
          NormedSpace.exp (((n : ℝ)⁻¹) • (t • dψ u)) := by
        have := hdψ_exp u ((n : ℝ)⁻¹ * t)
        simpa [smul_smul] using this
      have hv' : (ψ ⟨NormedSpace.exp (((n : ℝ)⁻¹) • (t • v.1)),
          exp_mem_unitary_quaternion_of_re_eq_zero (by simp [v.2])⟩ : V →L[ℂ] V) =
          NormedSpace.exp (((n : ℝ)⁻¹) • (t • dψ v)) := by
        have := hdψ_exp v ((n : ℝ)⁻¹ * t)
        simpa [smul_smul] using this
      rw [hu', hv']
    have hV_lim := tendsto_exp_div_mul_exp_div_pow
      (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := V)) (t • dψ u) (t • dψ v)
    rw [← smul_add] at hV_lim
    exact tendsto_nhds_unique hψ_lim hV_lim
  let q₁ : {v : Quaternion ℝ // v.re = 0} := ⟨qBasis₁, by simp [qBasis₁_eq]⟩
  let q₂ : {v : Quaternion ℝ // v.re = 0} := ⟨qBasis₂, by simp [qBasis₂_eq]⟩
  let q₃ : {v : Quaternion ℝ // v.re = 0} := ⟨qBasis₃, by simp [qBasis₃_eq]⟩
  let e₁ := dψ q₁
  let e₂ := dψ q₂
  let e₃ := dψ q₃
  have hbr : ∀ (a b c : {v : Quaternion ℝ // v.re = 0}),
      (∀ t : ℝ, NormedSpace.exp (t • a.1) * b.1 * NormedSpace.exp ((-t) • a.1) =
        Real.cos t • b.1 + Real.sin t • c.1) →
      dψ a * dψ b - dψ b * dψ a = dψ c := by
    intro a b c hconj
    have hconj_op : ∀ t : ℝ,
        NormedSpace.exp (t • dψ a) * dψ b * NormedSpace.exp ((-t) • dψ a) =
          Real.cos t • dψ b + Real.sin t • dψ c := by
      intro t
      refine eq_of_forall_exp_smul_eq fun s ↦ ?_
      rw [← exp_smul_conj_eq_exp_smul]
      have hlhs : NormedSpace.exp (t • dψ a) * NormedSpace.exp (s • dψ b) *
          NormedSpace.exp ((-t) • dψ a) =
          (ψ (⟨NormedSpace.exp (t • a.1),
                exp_mem_unitary_quaternion_of_re_eq_zero (by simp [a.2])⟩ *
              ⟨NormedSpace.exp (s • b.1),
                exp_mem_unitary_quaternion_of_re_eq_zero (by simp [b.2])⟩ *
              ⟨NormedSpace.exp ((-t) • a.1),
                exp_mem_unitary_quaternion_of_re_eq_zero (by simp [a.2])⟩) : V →L[ℂ] V) := by
        simp only [map_mul, Submonoid.coe_mul, hdψ_exp]
      rw [hlhs]
      let w : {v : Quaternion ℝ // v.re = 0} :=
        ⟨Real.cos t • b.1 + Real.sin t • c.1, by simp [b.2, c.2]⟩
      have harg :
          (⟨NormedSpace.exp (t • a.1), exp_mem_unitary_quaternion_of_re_eq_zero (by simp [a.2])⟩ *
           ⟨NormedSpace.exp (s • b.1), exp_mem_unitary_quaternion_of_re_eq_zero (by simp [b.2])⟩ *
           ⟨NormedSpace.exp ((-t) • a.1),
             exp_mem_unitary_quaternion_of_re_eq_zero (by simp [a.2])⟩ :
            unitary (Quaternion ℝ)) =
          ⟨NormedSpace.exp (s • w.1),
            exp_mem_unitary_quaternion_of_re_eq_zero (by simp [w.2])⟩ := by
        apply Subtype.ext
        simp only [Submonoid.coe_mul, w, ← hconj t]
        exact exp_smul_conj_eq_exp_smul a.1 b.1 t s
      rw [harg, hdψ_exp w s]
      have hdw : dψ w = Real.cos t • dψ b + Real.sin t • dψ c := by
        have h1 := hdψ_add ⟨Real.cos t • b.1, by simp [b.2]⟩ ⟨Real.sin t • c.1, by simp [c.2]⟩
        rw [hdψ_smul, hdψ_smul] at h1
        exact h1
      rw [hdw]
    have hd1 := hasDerivAt_conj_exp (dψ a) (dψ b)
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.cos t • dψ b + Real.sin t • dψ c) (dψ c) 0 := by
      have h1 := (Real.hasDerivAt_cos 0).smul_const (dψ b)
      have h2 := (Real.hasDerivAt_sin 0).smul_const (dψ c)
      convert h1.add h2 using 1
      simp
    have hfun : (fun t : ℝ ↦ NormedSpace.exp (t • dψ a) * dψ b * NormedSpace.exp ((-t) • dψ a)) =
        fun t ↦ Real.cos t • dψ b + Real.sin t • dψ c := funext hconj_op
    rw [hfun] at hd1
    exact hd1.unique hd2
  refine ⟨e₁, e₂, e₃,
    ⟨hdψ_skew q₁, hdψ_skew q₂, hdψ_skew q₃,
      hbr q₁ q₂ q₃ conj_qBasis₁_qBasis₂,
      hbr q₂ q₃ q₁ conj_qBasis₂_qBasis₃,
      hbr q₃ q₁ q₂ conj_qBasis₃_qBasis₁⟩, fun v hv ↦ ?_⟩
  have hdv : dψ ⟨v, hv⟩ = (2 * v.imI) • e₁ + (2 * v.imJ) • e₂ + (2 * v.imK) • e₃ := by
    have hv_eq : (⟨v, hv⟩ : {u : Quaternion ℝ // u.re = 0}) =
        ⟨((2 * v.imI) • q₁.1 + (2 * v.imJ) • q₂.1) + (2 * v.imK) • q₃.1,
          by simp [q₁.2, q₂.2, q₃.2]⟩ :=
      Subtype.ext (qBasis_decomp v hv)
    rw [hv_eq, hdψ_add ⟨(2 * v.imI) • q₁.1 + (2 * v.imJ) • q₂.1, by simp [q₁.2, q₂.2]⟩
        ⟨(2 * v.imK) • q₃.1, by simp [q₃.2]⟩,
      hdψ_add ⟨(2 * v.imI) • q₁.1, by simp [q₁.2]⟩ ⟨(2 * v.imJ) • q₂.1, by simp [q₂.2]⟩,
      hdψ_smul, hdψ_smul, hdψ_smul]
  have h1 := hdψ_exp ⟨v, hv⟩ 1
  simpa [one_smul, hdv] using h1

end Equicontinuity

/-- **Uniform equicontinuity of unit-quaternion representations**: for any finite-dimensional
complex Hilbert space $V$ and any $\varepsilon > 0$, there exists a neighborhood $U$ of $1$ in
$\mathcal{U}(\mathbb{H})$ such that $\|\psi(q) - 1\| < \varepsilon$ for every continuous
homomorphism $\psi \colon \mathcal{U}(\mathbb{H}) \to \mathcal{U}(V)$ and every $q \in U$. -/
theorem exists_nhds_one_unitaryQuaternion_forall_hom_norm_sub_lt
    (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [CompleteSpace V] {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 (1 : unitary (Quaternion ℝ)),
      ∀ (ψ : unitary (Quaternion ℝ) →ₜ* unitary (V →L[ℂ] V)),
        ∀ q ∈ U, ‖(ψ q : V →L[ℂ] V) - 1‖ < ε := by
  let _ : NormedAlgebra ℚ (V →L[ℂ] V) := NormedAlgebra.restrictScalars ℚ ℝ (V →L[ℂ] V)
  set C : ℝ := 3 * (Module.finrank ℂ V : ℝ) + 1
  have hC_pos : 0 < C := by positivity
  set δ : ℝ := min (Real.pi / 2) (Real.log (1 + ε) / C)
  have hlog_pos : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  have hδ_pos : 0 < δ := lt_min (by positivity) (div_pos hlog_pos hC_pos)
  have hδ_lt_pi : δ < Real.pi := (min_le_left _ _).trans_lt (by linarith [Real.pi_pos])
  let U : Set (unitary (Quaternion ℝ)) := {q | Real.cos δ < (q : Quaternion ℝ).re}
  have hU_open : IsOpen U := by
    have hre_cont : Continuous (fun q : unitary (Quaternion ℝ) ↦ (q : Quaternion ℝ).re) := by
      let L : Quaternion ℝ →ₗ[ℝ] ℝ :=
        { toFun := fun q ↦ q.re
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      exact (LinearMap.continuous_of_finiteDimensional L).comp continuous_subtype_val
    exact isOpen_lt continuous_const hre_cont
  have h1_mem : (1 : unitary (Quaternion ℝ)) ∈ U := by
    change Real.cos δ < (1 : Quaternion ℝ).re
    have hcos_lt : Real.cos δ < Real.cos 0 :=
      Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le) ⟨hδ_pos.le, hδ_lt_pi.le⟩ hδ_pos
    simpa using hcos_lt
  refine ⟨U, hU_open.mem_nhds h1_mem, fun ψ q hq ↦ ?_⟩
  obtain ⟨v, hv_re, hv_norm, hexp⟩ := exists_re_eq_zero_exp_eq_of_mem_unitary q
  obtain ⟨e₁, e₂, e₃, htriple, hψ_exp⟩ := exists_diff_of_hom_unitaryQuaternion ψ
  have hq_eq : q = ⟨NormedSpace.exp v, exp_mem_unitary_quaternion_of_re_eq_zero hv_re⟩ :=
    Subtype.ext hexp.symm
  rw [hq_eq, hψ_exp v hv_re]
  have he₁ : ‖e₁‖ ≤ (Module.finrank ℂ V : ℝ) / 2 := norm_le_finrank_div_two_of_isSO3Triple htriple
  have he₂ : ‖e₂‖ ≤ (Module.finrank ℂ V : ℝ) / 2 :=
    norm_le_finrank_div_two_of_isSO3Triple (isSO3Triple_cyclic htriple)
  have he₃ : ‖e₃‖ ≤ (Module.finrank ℂ V : ℝ) / 2 :=
    norm_le_finrank_div_two_of_isSO3Triple (isSO3Triple_cyclic (isSO3Triple_cyclic htriple))
  have hv_coords : |v.imI| ≤ ‖v‖ ∧ |v.imJ| ≤ ‖v‖ ∧ |v.imK| ≤ ‖v‖ := by
    have hns := Quaternion.normSq_eq_norm_mul_self v
    rw [Quaternion.normSq_def'] at hns
    refine ⟨?_, ?_, ?_⟩
    · have : v.imI ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [sq_nonneg v.re, sq_nonneg v.imJ, sq_nonneg v.imK]
      nlinarith [sq_abs v.imI, abs_nonneg v.imI, norm_nonneg v]
    · have : v.imJ ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [sq_nonneg v.re, sq_nonneg v.imI, sq_nonneg v.imK]
      nlinarith [sq_abs v.imJ, abs_nonneg v.imJ, norm_nonneg v]
    · have : v.imK ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [sq_nonneg v.re, sq_nonneg v.imI, sq_nonneg v.imJ]
      nlinarith [sq_abs v.imK, abs_nonneg v.imK, norm_nonneg v]
  have hA_norm :
      ‖(2 * v.imI) • e₁ + (2 * v.imJ) • e₂ + (2 * v.imK) • e₃‖ ≤
        3 * (Module.finrank ℂ V : ℝ) * ‖v‖ := by
    have h1 : ‖(2 * v.imI) • e₁‖ ≤ (Module.finrank ℂ V : ℝ) * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [hv_coords.1, he₁, norm_nonneg e₁, abs_nonneg v.imI]
    have h2 : ‖(2 * v.imJ) • e₂‖ ≤ (Module.finrank ℂ V : ℝ) * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [hv_coords.2.1, he₂, norm_nonneg e₂, abs_nonneg v.imJ]
    have h3 : ‖(2 * v.imK) • e₃‖ ≤ (Module.finrank ℂ V : ℝ) * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [hv_coords.2.2, he₃, norm_nonneg e₃, abs_nonneg v.imK]
    calc ‖(2 * v.imI) • e₁ + (2 * v.imJ) • e₂ + (2 * v.imK) • e₃‖
        ≤ ‖(2 * v.imI) • e₁ + (2 * v.imJ) • e₂‖ + ‖(2 * v.imK) • e₃‖ := norm_add_le _ _
      _ ≤ ‖(2 * v.imI) • e₁‖ + ‖(2 * v.imJ) • e₂‖ + ‖(2 * v.imK) • e₃‖ := by
          linarith [norm_add_le ((2 * v.imI) • e₁) ((2 * v.imJ) • e₂)]
      _ ≤ 3 * (Module.finrank ℂ V : ℝ) * ‖v‖ := by linarith
  have hv_lt_δ : ‖v‖ < δ := by
    rw [hv_norm]
    have hq_re : Real.cos δ < (q : Quaternion ℝ).re := hq
    by_contra hge
    push Not at hge
    have hcos_le : Real.cos (Real.arccos (q : Quaternion ℝ).re) ≤ Real.cos δ :=
      Real.strictAntiOn_cos.antitoneOn ⟨hδ_pos.le, hδ_lt_pi.le⟩
        ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ hge
    have hre_Icc : (q : Quaternion ℝ).re ∈ Icc (-1 : ℝ) 1 := by
      have h1 : (q : Quaternion ℝ).re ^ 2 ≤ 1 := by
        have hns : Quaternion.normSq (q : Quaternion ℝ) = 1 := by
          have hq2 := q.2.2
          rw [Quaternion.self_mul_star] at hq2
          simpa using congrArg QuaternionAlgebra.re hq2
        rw [Quaternion.normSq_def'] at hns
        nlinarith [sq_nonneg (q : Quaternion ℝ).imI, sq_nonneg (q : Quaternion ℝ).imJ,
          sq_nonneg (q : Quaternion ℝ).imK]
      exact ⟨by nlinarith, by nlinarith⟩
    rw [Real.cos_arccos hre_Icc.1 hre_Icc.2] at hcos_le
    linarith
  have hexp_lt : 3 * (Module.finrank ℂ V : ℝ) * ‖v‖ < Real.log (1 + ε) := by
    have hδ_le : δ ≤ Real.log (1 + ε) / C := min_le_right _ _
    have h1 : 3 * (Module.finrank ℂ V : ℝ) * ‖v‖ ≤ 3 * (Module.finrank ℂ V : ℝ) * δ :=
      mul_le_mul_of_nonneg_left hv_lt_δ.le (by positivity)
    have h2 : 3 * (Module.finrank ℂ V : ℝ) * δ < C * δ := by
      nlinarith [hδ_pos]
    have h3 : C * δ ≤ Real.log (1 + ε) := (le_div_iff₀' hC_pos).mp hδ_le
    linarith
  calc ‖NormedSpace.exp ((2 * v.imI) • e₁ + (2 * v.imJ) • e₂ + (2 * v.imK) • e₃) - 1‖
      ≤ Real.exp ‖(2 * v.imI) • e₁ + (2 * v.imJ) • e₂ + (2 * v.imK) • e₃‖ - 1 :=
        norm_exp_sub_one_le _
    _ ≤ Real.exp (3 * (Module.finrank ℂ V : ℝ) * ‖v‖) - 1 := by
        linarith [Real.exp_le_exp.mpr hA_norm]
    _ < Real.exp (Real.log (1 + ε)) - 1 := by
        linarith [Real.exp_lt_exp.mpr hexp_lt]
    _ = ε := by rw [Real.exp_log (by linarith)]; ring

/-! ### Section 3: Surjective Section Lifting $E \to \mathcal{U}(\mathbb{H})$ -/

section SurjectiveLifting

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [CompleteSpace V]

/-- The standard 2-dimensional complex unitary representation $\mathbb{H} \hookrightarrow
\mathrm{End}_{\mathbb{C}}(\mathbb{C}^2)$ mapping $q \mapsto \mathrm{quatToMat}(q)$. -/
noncomputable def quatToOp (q : Quaternion ℝ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    (Matrix.toLin (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis (quatToMat q))

lemma quatToOp_one : quatToOp 1 = 1 := by
  ext x; simp [quatToOp, quatToMat_one]

lemma quatToOp_mul (p q : Quaternion ℝ) :
    quatToOp (p * q) = quatToOp p * quatToOp q := by
  apply ContinuousLinearMap.ext; intro x
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  change Matrix.toLin b.toBasis b.toBasis (quatToMat (p * q)) x =
    Matrix.toLin b.toBasis b.toBasis (quatToMat p)
      (Matrix.toLin b.toBasis b.toBasis (quatToMat q) x)
  rw [quatToMat_mul, Matrix.toLin_mul b.toBasis b.toBasis b.toBasis, LinearMap.comp_apply]

lemma quatToOp_add (p q : Quaternion ℝ) :
    quatToOp (p + q) = quatToOp p + quatToOp q := by
  apply ContinuousLinearMap.ext; intro x
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  change Matrix.toLin b.toBasis b.toBasis (quatToMat (p + q)) x =
    Matrix.toLin b.toBasis b.toBasis (quatToMat p) x +
      Matrix.toLin b.toBasis b.toBasis (quatToMat q) x
  rw [quatToMat_add, map_add, LinearMap.add_apply]

lemma quatToOp_smul (c : ℝ) (q : Quaternion ℝ) :
    quatToOp (c • q) = c • quatToOp q := by
  apply ContinuousLinearMap.ext; intro x
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  change Matrix.toLin b.toBasis b.toBasis (quatToMat (c • q)) x =
    c • Matrix.toLin b.toBasis b.toBasis (quatToMat q) x
  rw [quatToMat_smul, map_smul, LinearMap.smul_apply, Complex.coe_smul]

lemma quatToOp_star (q : Quaternion ℝ) :
    quatToOp (star q) = star (quatToOp q) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ ?_
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  have h1 : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, ∀ u v : EuclideanSpace ℂ (Fin 2),
      ⟪Matrix.toLin b.toBasis b.toBasis M u, v⟫_ℂ =
        ∑ i : Fin 2, ∑ j : Fin 2, conj (M i j) * conj (u.ofLp j) * v.ofLp i := by
    intro M u v
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have happly : (Matrix.toLin b.toBasis b.toBasis M u).ofLp i =
        ∑ j : Fin 2, M i j * u.ofLp j := by
      fin_cases i <;> simp [b, Matrix.toLin_apply, Matrix.mulVec, dotProduct]
    change v.ofLp i * star ((Matrix.toLin b.toBasis b.toBasis M u).ofLp i) =
      ∑ j : Fin 2, star (M i j) * star (u.ofLp j) * v.ofLp i
    rw [happly, star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [star_mul']; ring
  change ⟪Matrix.toLin b.toBasis b.toBasis (quatToMat (star q)) x, y⟫_ℂ =
    ⟪x, Matrix.toLin b.toBasis b.toBasis (quatToMat q) y⟫_ℂ
  rw [h1 (quatToMat (star q)) x y, ← inner_conj_symm, h1 (quatToMat q) y x, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [quatToMat_star, Matrix.conjTranspose_apply, map_mul, starRingEnd_apply, star_star]
  ring

lemma quatToOp_injective : Function.Injective quatToOp := by
  intro p q h
  apply quatToMat_injective
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  have hlin : Matrix.toLin b.toBasis b.toBasis (quatToMat p) =
      Matrix.toLin b.toBasis b.toBasis (quatToMat q) :=
    LinearMap.ext fun x ↦ congrArg (fun T : _ →L[ℂ] _ ↦ T x) h
  exact (Matrix.toLin b.toBasis b.toBasis).injective hlin

private lemma quatToOp_exp (v : Quaternion ℝ) :
    quatToOp (NormedSpace.exp v) = NormedSpace.exp (quatToOp v) := by
  let _ : NormedAlgebra ℚ (Quaternion ℝ) := NormedAlgebra.restrictScalars ℚ ℝ (Quaternion ℝ)
  let L : Quaternion ℝ →L[ℝ] (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    LinearMap.toContinuousLinearMap
      { toFun := quatToOp
        map_add' := quatToOp_add
        map_smul' := quatToOp_smul }
  have h := eq_exp_of_continuous_monoid_hom_deriv (fun t : ℝ ↦ quatToOp (NormedSpace.exp (t • v)))
    (quatToOp v)
    (fun s t ↦ by
      rw [← quatToOp_mul, add_smul,
        NormedSpace.exp_add_of_commute ((Commute.refl v).smul_left _ |>.smul_right _)])
    (by simp [NormedSpace.exp_zero, quatToOp_one])
    (L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_exp_smul v)) 1
  simpa [one_smul] using h

private lemma exists_eq_exp_smul_of_continuous_hom_quaternion
    (γ : Multiplicative ℝ →ₜ* unitary (Quaternion ℝ)) :
    ∃ v : Quaternion ℝ, v.re = 0 ∧
      ∀ t : ℝ, (γ (Multiplicative.ofAdd t) : Quaternion ℝ) = NormedSpace.exp (t • v) := by
  let L : Quaternion ℝ →ₗ[ℝ] (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    { toFun := quatToOp
      map_add' := quatToOp_add
      map_smul' := quatToOp_smul }
  have hL_cont : Continuous quatToOp := LinearMap.continuous_of_finiteDimensional L
  let γ₂ : Multiplicative ℝ →ₜ* unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    { toFun := fun x ↦ ⟨quatToOp (γ x).1, by
        refine ⟨?_, ?_⟩
        · rw [← quatToOp_star, ← quatToOp_mul, (γ x).2.1, quatToOp_one]
        · rw [← quatToOp_star, ← quatToOp_mul, (γ x).2.2, quatToOp_one]⟩
      map_one' := Subtype.ext (by simp [map_one, quatToOp_one])
      map_mul' := fun x y ↦ Subtype.ext (by simp [map_mul, Submonoid.coe_mul, quatToOp_mul])
      continuous_toFun :=
        Continuous.subtype_mk (f := fun x ↦ quatToOp (γ x).1)
          (hL_cont.comp (continuous_subtype_val.comp γ.continuous)) fun x ↦
          ⟨by rw [← quatToOp_star, ← quatToOp_mul, (γ x).2.1, quatToOp_one],
           by rw [← quatToOp_star, ← quatToOp_mul, (γ x).2.2, quatToOp_one]⟩ }
  obtain ⟨A, ⟨hAskew, hAeq⟩, _⟩ := exists_eq_exp_smul_of_continuous_hom γ₂
  have _ : FiniteDimensional ℝ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    FiniteDimensional.trans ℝ ℂ _
  have hA_mem : A ∈ LinearMap.range L := by
    have hcl : IsClosed
        (LinearMap.range L : Set (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) :=
      Submodule.isClosed_of_finiteDimensional (LinearMap.range L)
    have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (NormedSpace.exp (t • A) - 1)) (𝓝[≠] 0) (𝓝 A) := by
      simpa [slope_def_module, NormedSpace.exp_zero] using
        (hasDerivAt_exp_smul A).tendsto_slope_zero
    refine hcl.mem_of_tendsto hslope (Eventually.of_forall fun t ↦ ?_)
    refine ⟨t⁻¹ • ((γ (Multiplicative.ofAdd t) : Quaternion ℝ) - 1), ?_⟩
    change quatToOp (t⁻¹ • ((γ (Multiplicative.ofAdd t) : Quaternion ℝ) - 1)) = _
    rw [quatToOp_smul, sub_eq_add_neg, quatToOp_add,
      show quatToOp (-1) = -1 by
        have := quatToOp_smul (-1 : ℝ) (1 : Quaternion ℝ)
        simpa [quatToOp_one] using this, ← sub_eq_add_neg]
    have ht : quatToOp (γ (Multiplicative.ofAdd t) : Quaternion ℝ) = NormedSpace.exp (t • A) :=
      hAeq t
    rw [ht]
  obtain ⟨v, hvA⟩ := hA_mem
  have hv_re : v.re = 0 := by
    have hst : quatToOp (star v) = quatToOp (-v) := by
      rw [quatToOp_star, show quatToOp v = A from hvA, hAskew,
        show quatToOp (-v) = -quatToOp v by
          have := quatToOp_smul (-1 : ℝ) v; simpa using this,
        show quatToOp v = A from hvA]
    have hsv : star v = -v := quatToOp_injective hst
    have hre := congrArg QuaternionAlgebra.re hsv
    simp at hre
    linarith
  refine ⟨v, hv_re, fun t ↦ ?_⟩
  apply quatToOp_injective
  have ht : quatToOp (γ (Multiplicative.ofAdd t) : Quaternion ℝ) = NormedSpace.exp (t • A) := hAeq t
  rw [ht, quatToOp_exp, quatToOp_smul, show quatToOp v = A from hvA]

private lemma su2_lie_subalgebra_eq_top_of_not_comm
    {W : Submodule ℝ (Quaternion ℝ)}
    (hW_im : ∀ v ∈ W, v.re = 0)
    (hW_br : ∀ u ∈ W, ∀ v ∈ W, u * v - v * u ∈ W)
    (hW_nc : ∃ u ∈ W, ∃ v ∈ W, u * v ≠ v * u) :
    ∀ v : Quaternion ℝ, v.re = 0 → v ∈ W := by
  obtain ⟨u, hu, v, hv, hne⟩ := hW_nc
  let w : Quaternion ℝ := u * v - v * u
  have hw : w ∈ W := hW_br u hu v hv
  have hw_ne : w ≠ 0 := sub_ne_zero.mpr hne
  let qDot : Quaternion ℝ → Quaternion ℝ → ℝ := fun a b ↦
    a.imI * b.imI + a.imJ * b.imJ + a.imK * b.imK
  have hdot_u : qDot u w = 0 := by
    dsimp only [qDot, w]; simp [hW_im u hu, hW_im v hv]; ring
  have hdot_v : qDot v w = 0 := by
    dsimp only [qDot, w]; simp [hW_im u hu, hW_im v hv]; ring
  have hdot_w_pos : 0 < qDot w w := by
    have hns : Quaternion.normSq w = qDot w w := by
      simp [Quaternion.normSq_def', qDot, hW_im w hw]; ring
    rw [← hns]
    exact lt_of_le_of_ne (Quaternion.normSq_nonneg)
      (Ne.symm (Quaternion.normSq_ne_zero.mpr hw_ne))
  -- Show u, v, w are ℝ-linearly independent.
  let triple : Fin 3 → Quaternion ℝ := ![u, v, w]
  have hli : LinearIndependent ℝ triple := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    have h0 : triple 0 = u := rfl
    have h1 : triple 1 = v := rfl
    have h2 : triple 2 = w := rfl
    rw [h0, h1, h2] at hg
    have hg_dot : qDot (g 0 • u + g 1 • v + g 2 • w) w = 0 := by
      rw [hg]; simp [qDot]
    have hdot_lin : qDot (g 0 • u + g 1 • v + g 2 • w) w =
        g 0 * qDot u w + g 1 * qDot v w + g 2 * qDot w w := by
      simp only [qDot, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
        Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul]
      ring
    rw [hdot_lin, hdot_u, hdot_v] at hg_dot
    have hg2 : g 2 = 0 := by nlinarith
    rw [hg2, zero_smul, add_zero] at hg
    have hg0 : g 0 = 0 := by
      by_contra h0'
      have hu_eq : u = (-(g 0)⁻¹ * g 1) • v := by
        have h1' : g 0 • u = (-g 1) • v := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hg
        have := congrArg ((g 0)⁻¹ • ·) h1'
        rw [smul_smul, inv_mul_cancel₀ h0', one_smul, smul_smul] at this
        simpa [neg_mul] using this
      apply hne
      rw [hu_eq, smul_mul_assoc, mul_smul_comm]
    have hg1 : g 1 = 0 := by
      rw [hg0, zero_smul, zero_add] at hg
      have hv_ne : v ≠ 0 := by
        intro hv0; apply hne; simp [hv0]
      exact (smul_eq_zero.mp hg).resolve_right hv_ne
    intro i; fin_cases i <;> assumption
  let ImH : Submodule ℝ (Quaternion ℝ) :=
    { carrier := {q | q.re = 0}
      zero_mem' := rfl
      add_mem' := fun {a b} ha hb ↦ by
        change a.re = 0 at ha; change b.re = 0 at hb
        change (a + b).re = 0; simp [ha, hb]
      smul_mem' := fun c {a} ha ↦ by
        change a.re = 0 at ha
        change (c • a).re = 0; simp [ha] }
  have hW_le : W ≤ ImH := hW_im
  have hImH_dim : Module.finrank ℝ ImH ≤ 3 := by
    let f : (Fin 3 → ℝ) →ₗ[ℝ] Quaternion ℝ :=
      Fintype.linearCombination ℝ ![qBasis₁, qBasis₂, qBasis₃]
    have hle_range : ImH ≤ LinearMap.range f := by
      intro q hq
      refine ⟨![2 * q.imI, 2 * q.imJ, 2 * q.imK], ?_⟩
      change ∑ i : Fin 3, (![2 * q.imI, 2 * q.imJ, 2 * q.imK] i) •
        (![qBasis₁, qBasis₂, qBasis₃] i) = q
      rw [Fin.sum_univ_three]
      exact (qBasis_decomp q hq).symm
    calc Module.finrank ℝ ImH
        ≤ Module.finrank ℝ (LinearMap.range f) := Submodule.finrank_mono hle_range
      _ ≤ Module.finrank ℝ (Fin 3 → ℝ) := LinearMap.finrank_range_le f
      _ = 3 := by simp
  have h3_le : 3 ≤ Module.finrank ℝ W := by
    let tripleW : Fin 3 → W := fun i ↦
      ⟨triple i, by fin_cases i <;> simp [triple, hu, hv, hw]⟩
    have hliW : LinearIndependent ℝ tripleW := by
      refine LinearIndependent.of_comp W.subtype ?_
      simpa [Function.comp_def, tripleW] using hli
    simpa using hliW.fintype_card_le_finrank
  have hW_eq : W = ImH := Submodule.eq_of_le_of_finrank_eq hW_le
    (le_antisymm (Submodule.finrank_mono hW_le) (hImH_dim.trans h3_le))
  intro q hq
  exact hW_eq ▸ hq

/-- **Surjective section lifting for $\mathcal{U}(\mathbb{H})$**: every surjective continuous
homomorphism $p \colon E \to \mathcal{U}(\mathbb{H})$ from a closed subgroup
$E \le \mathcal{U}(V)$ admits a continuous homomorphism section
$s \colon \mathcal{U}(\mathbb{H}) \to E$ with $p \circ s = \mathrm{id}$. -/
theorem exists_hom_unitaryQuaternion_section_of_surjective
    (E : Subgroup (unitary (V →L[ℂ] V)))
    (hE : IsClosed (E : Set (unitary (V →L[ℂ] V))))
    (p : E →ₜ* unitary (Quaternion ℝ))
    (hp : Function.Surjective p) :
    ∃ s : unitary (Quaternion ℝ) →ₜ* E, ∀ q, p (s q) = q := by
  let _ : NormedAlgebra ℚ (V →L[ℂ] V) := NormedAlgebra.restrictScalars ℚ ℝ (V →L[ℂ] V)
  let _ : NormedAlgebra ℚ (Quaternion ℝ) := NormedAlgebra.restrictScalars ℚ ℝ (Quaternion ℝ)
  have _ : FiniteDimensional ℝ (V →L[ℂ] V) := FiniteDimensional.trans ℝ ℂ (V →L[ℂ] V)
  let 𝔈 := closedSubgroupLieSubmodule E hE
  -- Helper: exp(t • A) lies in E for A ∈ 𝔈.
  have hexpE : ∀ (A : 𝔈) (t : ℝ),
      ∃ u : E, (u.1 : V →L[ℂ] V) = NormedSpace.exp (t • A.1) := by
    intro A t
    obtain ⟨w, hwE, hweq⟩ := ((mem_closedSubgroupLieSubmodule_iff hE).mp A.2).2 t
    exact ⟨⟨w, hwE⟩, hweq⟩
  let expE (A : 𝔈) (t : ℝ) : E := Classical.choose (hexpE A t)
  have hexpE_val : ∀ (A : 𝔈) (t : ℝ), (expE A t : V →L[ℂ] V) = NormedSpace.exp (t • A.1) :=
    fun A t ↦ Classical.choose_spec (hexpE A t)
  have hexpE_cont : ∀ A : 𝔈, Continuous (expE A) := by
    intro A
    rw [continuous_induced_rng, continuous_induced_rng]
    have hfun : (fun t : ℝ ↦ ((expE A t).1 : V →L[ℂ] V)) = fun t ↦ NormedSpace.exp (t • A.1) :=
      funext (hexpE_val A)
    change Continuous (fun t : ℝ ↦ ((expE A t).1 : V →L[ℂ] V))
    rw [hfun]
    exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  -- Differential dp : 𝔈 →ₗ[ℝ] Quaternion ℝ.
  have hdp_ex : ∀ A : 𝔈, ∃ v : Quaternion ℝ, v.re = 0 ∧
      ∀ t : ℝ, (p (expE A t) : Quaternion ℝ) = NormedSpace.exp (t • v) := by
    intro A
    let γ : Multiplicative ℝ →ₜ* unitary (Quaternion ℝ) :=
      { toFun := fun x ↦ p (expE A (Multiplicative.toAdd x))
        map_one' := by
          have h1 : expE A 0 = 1 := by
            apply Subtype.ext; apply Subtype.ext
            simp [hexpE_val, zero_smul, NormedSpace.exp_zero]
          simp [h1, map_one]
        map_mul' := fun x y ↦ by
          rw [← map_mul]; congr 1
          apply Subtype.ext; apply Subtype.ext
          simp only [Submonoid.coe_mul, Subgroup.coe_mul, hexpE_val, toAdd_mul, add_smul]
          exact NormedSpace.exp_add_of_commute ((Commute.refl A.1).smul_left _ |>.smul_right _)
        continuous_toFun := p.continuous.comp ((hexpE_cont A).comp continuous_toAdd) }
    exact exists_eq_exp_smul_of_continuous_hom_quaternion γ
  let dpFun : 𝔈 → Quaternion ℝ := fun A ↦ Classical.choose (hdp_ex A)
  have hdp_re : ∀ A : 𝔈, (dpFun A).re = 0 := fun A ↦ (Classical.choose_spec (hdp_ex A)).1
  have hdp_exp : ∀ (A : 𝔈) (t : ℝ),
      (p (expE A t) : Quaternion ℝ) = NormedSpace.exp (t • dpFun A) :=
    fun A t ↦ (Classical.choose_spec (hdp_ex A)).2 t
  have hdp_smul : ∀ (c : ℝ) (A : 𝔈), dpFun (c • A) = c • dpFun A := by
    intro c A
    refine eq_of_forall_exp_smul_eq fun t ↦ ?_
    rw [← hdp_exp (c • A) t, smul_smul, ← hdp_exp A (t * c)]
    congr 2; apply Subtype.ext; apply Subtype.ext
    simp [hexpE_val, smul_smul]
  have hdp_add : ∀ A B : 𝔈, dpFun (A + B) = dpFun A + dpFun B := by
    intro A B
    refine eq_of_forall_exp_smul_eq fun t ↦ ?_
    have hE_lim : Tendsto
        (fun n : ℕ ↦ (expE A ((n : ℝ)⁻¹ * t) * expE B ((n : ℝ)⁻¹ * t)) ^ n)
        atTop (𝓝 (expE (A + B) t)) := by
      rw [tendsto_subtype_rng, tendsto_subtype_rng]
      have hlt := tendsto_exp_div_mul_exp_div_pow
        (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := V)) (t • A.1) (t • B.1)
      have hfun : (fun n : ℕ ↦
          ((((expE A ((n : ℝ)⁻¹ * t) * expE B ((n : ℝ)⁻¹ * t)) ^ n : E).1 : V →L[ℂ] V))) =
          fun n : ℕ ↦ (NormedSpace.exp ((n : ℝ)⁻¹ • (t • A.1)) *
            NormedSpace.exp ((n : ℝ)⁻¹ • (t • B.1))) ^ n := by
        ext n
        simp only [SubmonoidClass.coe_pow, Submonoid.coe_mul, Subgroup.coe_mul, hexpE_val,
          smul_smul]
      change Tendsto (fun n : ℕ ↦
          ((((expE A ((n : ℝ)⁻¹ * t) * expE B ((n : ℝ)⁻¹ * t)) ^ n : E).1 : V →L[ℂ] V)))
        atTop (𝓝 ((expE (A + B) t).1 : V →L[ℂ] V))
      rw [hfun, hexpE_val, Submodule.coe_add, smul_add]
      exact hlt
    have hp_lim : Tendsto
        (fun n : ℕ ↦
          (p ((expE A ((n : ℝ)⁻¹ * t) * expE B ((n : ℝ)⁻¹ * t)) ^ n) : Quaternion ℝ))
        atTop (𝓝 (p (expE (A + B) t) : Quaternion ℝ)) :=
      (continuous_subtype_val.comp p.continuous).continuousAt.tendsto.comp hE_lim
    rw [hdp_exp (A + B) t] at hp_lim
    have hp_lim' : Tendsto
        (fun n : ℕ ↦
          (NormedSpace.exp ((n : ℝ)⁻¹ • (t • dpFun A)) *
           NormedSpace.exp ((n : ℝ)⁻¹ • (t • dpFun B))) ^ n)
        atTop (𝓝 (NormedSpace.exp (t • dpFun (A + B)))) := by
      refine hp_lim.congr fun n ↦ ?_
      simp only [map_pow, map_mul, SubmonoidClass.coe_pow, Submonoid.coe_mul,
        hdp_exp, smul_smul]
    have hQ_lim := tendsto_exp_div_mul_exp_div_pow
      (norm_one (α := Quaternion ℝ)).le (t • dpFun A) (t • dpFun B)
    rw [← smul_add] at hQ_lim
    exact tendsto_nhds_unique hp_lim' hQ_lim
  let dp : 𝔈 →ₗ[ℝ] Quaternion ℝ :=
    { toFun := dpFun
      map_add' := hdp_add
      map_smul' := hdp_smul }
  have hdp_bracket : ∀ A B : 𝔈,
      dp ⟨A.1 * B.1 - B.1 * A.1, commutator_mem_closedSubgroupLieSubmodule hE A.2 B.2⟩ =
        dp A * dp B - dp B * dp A := by
    intro A B
    have hconj_in : ∀ s : ℝ,
        NormedSpace.exp (s • A.1) * B.1 * NormedSpace.exp ((-s) • A.1) ∈ 𝔈 := by
      intro s
      rw [mem_closedSubgroupLieSubmodule_iff hE]
      have hAskew := ((mem_closedSubgroupLieSubmodule_iff hE).mp A.2).1
      have hBskew := ((mem_closedSubgroupLieSubmodule_iff hE).mp B.2).1
      refine ⟨?_, fun t ↦ ?_⟩
      · have hs1 : star (NormedSpace.exp (s • A.1)) = NormedSpace.exp ((-s) • A.1) := by
          rw [NormedSpace.star_exp, star_smul, star_trivial, hAskew, smul_neg, neg_smul]
        have hs2 : star (NormedSpace.exp ((-s) • A.1)) = NormedSpace.exp (s • A.1) := by
          rw [NormedSpace.star_exp, star_smul, star_trivial, hAskew, smul_neg, neg_smul, neg_neg]
        rw [star_mul, star_mul, hs1, hs2, hBskew]
        noncomm_ring
      · rw [← exp_smul_conj_eq_exp_smul]
        refine ⟨(expE A s * expE B t * expE A (-s)).1, (expE A s * expE B t * expE A (-s)).2, ?_⟩
        simp [Submonoid.coe_mul, Subgroup.coe_mul, hexpE_val]
    have hdp_conj : ∀ s : ℝ,
        dp ⟨NormedSpace.exp (s • A.1) * B.1 * NormedSpace.exp ((-s) • A.1), hconj_in s⟩ =
          NormedSpace.exp (s • dp A) * dp B * NormedSpace.exp ((-s) • dp A) := by
      intro s
      refine eq_of_forall_exp_smul_eq fun t ↦ ?_
      dsimp only [dp, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← exp_smul_conj_eq_exp_smul, ← hdp_exp ⟨_, hconj_in s⟩ t]
      have harg : expE ⟨_, hconj_in s⟩ t = expE A s * expE B t * expE A (-s) := by
        apply Subtype.ext; apply Subtype.ext
        simp only [Submonoid.coe_mul, Subgroup.coe_mul, hexpE_val]
        exact (exp_smul_conj_eq_exp_smul A.1 B.1 s t).symm
      rw [harg, map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul,
        hdp_exp A s, hdp_exp B t, hdp_exp A (-s)]
    -- Differentiate both sides w.r.t. s at s = 0 using continuity of dp.
    let dpL : 𝔈 →L[ℝ] Quaternion ℝ := dp.toContinuousLinearMap
    let γE : ℝ → 𝔈 := fun s ↦ ⟨NormedSpace.exp (s • A.1) * B.1 * NormedSpace.exp ((-s) • A.1),
      hconj_in s⟩
    have hγE_deriv : HasDerivAt γE
        ⟨A.1 * B.1 - B.1 * A.1, commutator_mem_closedSubgroupLieSubmodule hE A.2 B.2⟩ 0 := by
      have hd := hasDerivAt_conj_exp A.1 B.1
      rw [hasDerivAt_iff_tendsto_slope_zero] at hd ⊢
      rw [tendsto_subtype_rng]
      exact hd
    have hd1 : HasDerivAt (fun s : ℝ ↦ dp (γE s))
        (dp ⟨A.1 * B.1 - B.1 * A.1, commutator_mem_closedSubgroupLieSubmodule hE A.2 B.2⟩) 0 :=
      dpL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγE_deriv
    have hd2 := hasDerivAt_conj_exp (dp A) (dp B)
    have hfun : (fun s : ℝ ↦ dp (γE s)) =
        fun s ↦ NormedSpace.exp (s • dp A) * dp B * NormedSpace.exp ((-s) • dp A) :=
      funext hdp_conj
    rw [hfun] at hd1
    exact hd1.unique hd2
  -- Step 2: Prove dp is surjective onto {v : Quaternion ℝ | v.re = 0}.
  have hdp_surj : ∀ v : Quaternion ℝ, v.re = 0 → ∃ A : 𝔈, dp A = v := by
    let W : Submodule ℝ (Quaternion ℝ) := LinearMap.range dp
    have hW_im : ∀ v ∈ W, v.re = 0 := by rintro _ ⟨A, rfl⟩; exact hdp_re A
    have hW_br : ∀ u ∈ W, ∀ v ∈ W, u * v - v * u ∈ W := by
      rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
      exact ⟨⟨A.1 * B.1 - B.1 * A.1, commutator_mem_closedSubgroupLieSubmodule hE A.2 B.2⟩,
        hdp_bracket A B⟩
    have hW_nc : ∃ u ∈ W, ∃ v ∈ W, u * v ≠ v * u := by
      by_contra hcomm
      push Not at hcomm
      -- If W is abelian, then the closed subgroup generated by p(exp(𝔈)) has finite index.
      let S : Set E := {x : E | ∃ A ∈ 𝔈, NormedSpace.exp A = (x.1 : V →L[ℂ] V)}
      have hS_nhds : S ∈ 𝓝 (1 : E) := exp_closedSubgroupLieSubmodule_mem_nhds_one E hE
      have hpS_comm : ∀ a ∈ p '' S, ∀ b ∈ p '' S, a * b = b * a := by
        rintro _ ⟨x, ⟨A, hA, hx⟩, rfl⟩ _ ⟨y, ⟨B, hB, hy⟩, rfl⟩
        have hx' : x = expE ⟨A, hA⟩ 1 := by
          apply Subtype.ext; apply Subtype.ext; rw [hexpE_val, one_smul, hx]
        have hy' : y = expE ⟨B, hB⟩ 1 := by
          apply Subtype.ext; apply Subtype.ext; rw [hexpE_val, one_smul, hy]
        apply Subtype.ext
        rw [Submonoid.coe_mul, Submonoid.coe_mul, hx', hy', hdp_exp ⟨A, hA⟩ 1, hdp_exp ⟨B, hB⟩ 1,
          one_smul, one_smul]
        have hc : Commute (dpFun ⟨A, hA⟩) (dpFun ⟨B, hB⟩) :=
          hcomm _ ⟨⟨A, hA⟩, rfl⟩ _ ⟨⟨B, hB⟩, rfl⟩
        rw [← NormedSpace.exp_add_of_commute hc, add_comm, NormedSpace.exp_add_of_commute hc.symm]
      let K₀ : Subgroup (unitary (Quaternion ℝ)) := Subgroup.closure (p '' S)
      have hK₀_comm : ∀ a ∈ K₀, ∀ b ∈ K₀, a * b = b * a := by
        have hcent : ∀ u ∈ p '' S, ∀ b ∈ K₀, u * b = b * u := fun u hu b hb ↦
          Subgroup.closure_induction (p := fun b _ ↦ u * b = b * u)
            (fun v hv ↦ hpS_comm u hu v hv) (by simp)
            (fun x y _ _ hx hy ↦ by rw [← mul_assoc, hx, mul_assoc, hy, ← mul_assoc])
            (fun x _ hx ↦ by
              have := congrArg (fun z ↦ x⁻¹ * z * x⁻¹) hx.symm
              simpa [mul_assoc] using this) hb
        intro a ha b hb
        refine Subgroup.closure_induction (p := fun a _ ↦ a * b = b * a)
          (fun u hu ↦ hcent u hu b hb) (by simp)
          (fun x y _ _ hx hy ↦ by rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc])
          (fun x _ hx ↦ by
            have := congrArg (fun z ↦ x⁻¹ * z * x⁻¹) hx.symm
            simpa [mul_assoc] using this) ha
      let K : Subgroup (unitary (Quaternion ℝ)) := K₀.topologicalClosure
      have hK_comm : ∀ a ∈ K, ∀ b ∈ K, a * b = b * a := by
        have hcent1 : ∀ a ∈ K₀, ∀ b ∈ K, a * b = b * a := by
          intro a ha b hb
          have hcl : IsClosed {x : unitary (Quaternion ℝ) | a * x = x * a} :=
            isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
          exact hcl.closure_subset_iff.mpr (fun x hx ↦ hK₀_comm a ha x hx) hb
        intro a ha b hb
        have hcl : IsClosed {x : unitary (Quaternion ℝ) | x * b = b * x} :=
          isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
        exact hcl.closure_subset_iff.mpr (fun x hx ↦ hcent1 x hx b hb) ha
      -- E is compact, so finitely many translates of S cover E.
      have hunit_comp : CompactSpace (unitary (V →L[ℂ] V)) := by
        rw [← isCompact_univ_iff]
        have hcl : IsClosed (unitary (V →L[ℂ] V) : Set (V →L[ℂ] V)) := by
          have h1 : IsClosed {T : V →L[ℂ] V | star T * T = 1} :=
            isClosed_eq (continuous_star.mul continuous_id) continuous_const
          have h2 : IsClosed {T : V →L[ℂ] V | T * star T = 1} :=
            isClosed_eq (continuous_id.mul continuous_star) continuous_const
          exact h1.inter h2
        have hbdd : Bornology.IsBounded (unitary (V →L[ℂ] V) : Set (V →L[ℂ] V)) := by
          rw [Metric.isBounded_iff_subset_closedBall 0]
          refine ⟨1, fun T hT ↦ ?_⟩
          rw [Metric.mem_closedBall, dist_zero_right]
          refine ContinuousLinearMap.opNorm_le_bound T zero_le_one fun v ↦ ?_
          have hinner : ‖T v‖ ^ 2 = ‖v‖ ^ 2 := by
            have h1 : ⟪T v, T v⟫_ℂ = ⟪v, v⟫_ℂ := by
              rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
              change ⟪v, (star T * T) v⟫_ℂ = ⟪v, v⟫_ℂ
              rw [hT.1]; rfl
            have hre := congrArg Complex.re h1
            simp only [inner_self_eq_norm_sq_to_K, ← map_pow] at hre
            exact hre
          nlinarith [norm_nonneg (T v), norm_nonneg v]
        have hcomp : IsCompact (unitary (V →L[ℂ] V) : Set (V →L[ℂ] V)) :=
          Metric.isCompact_of_isClosed_isBounded hcl hbdd
        exact (isCompact_iff_isCompact_univ.mp hcomp)
      have hE_comp : CompactSpace E := isCompact_iff_compactSpace.mp hE.isCompact
      obtain ⟨U₀, hU₀_sub, hU₀_open, h1_U₀⟩ := mem_nhds_iff.mp hS_nhds
      have hcov : (univ : Set E) ⊆ ⋃ x : E, (fun y ↦ x * y) '' U₀ := by
        intro x _
        exact mem_iUnion.mpr ⟨x, 1, h1_U₀, mul_one x⟩
      have hopen : ∀ x : E, IsOpen ((fun y ↦ x * y) '' U₀) := fun x ↦
        (Homeomorph.mulLeft x).isOpenMap _ hU₀_open
      obtain ⟨F, hFcov⟩ := isCompact_univ.elim_finite_subcover _ hopen hcov
      -- Hence U(ℍ) is covered by finitely many closed cosets p(x) * K.
      have hK_closed : IsClosed (K : Set (unitary (Quaternion ℝ))) := K₀.isClosed_topologicalClosure
      have hcovQ : (univ : Set (unitary (Quaternion ℝ))) ⊆
          ⋃ x ∈ F, (fun y ↦ p x * y) '' (K : Set (unitary (Quaternion ℝ))) := by
        intro q _
        obtain ⟨e, rfl⟩ := hp q
        have he := hFcov (mem_univ e)
        rw [mem_iUnion₂] at he
        obtain ⟨x, hxF, y, hyU₀, rfl⟩ := he
        refine mem_iUnion₂.mpr ⟨x, hxF, p y, ?_, (map_mul p x y).symm⟩
        exact subset_closure (Subgroup.subset_closure ⟨y, hU₀_sub hyU₀, rfl⟩)
      -- Therefore Kᶜ is a finite union of closed cosets, so K is open!
      have hK_open : IsOpen (K : Set (unitary (Quaternion ℝ))) := by
        rw [← isClosed_compl_iff]
        let F' : Set E := {x : E | x ∈ F ∧ p x ∉ K}
        have hF'_fin : F'.Finite := F.finite_toSet.subset fun _ hx ↦ hx.1
        have hcompl : (K : Set (unitary (Quaternion ℝ)))ᶜ =
            ⋃ x ∈ F', (fun y ↦ p x * y) '' (K : Set (unitary (Quaternion ℝ))) := by
          ext q
          simp only [F', mem_compl_iff, SetLike.mem_coe, mem_iUnion, mem_ofPred_eq, mem_image]
          constructor
          · intro hqK
            have hq := hcovQ (mem_univ q)
            rw [mem_iUnion₂] at hq
            obtain ⟨x, hxF, y, hyK, rfl⟩ := hq
            refine ⟨x, ⟨hxF, fun hxK ↦ hqK (K.mul_mem hxK hyK)⟩, y, hyK, rfl⟩
          · rintro ⟨x, ⟨_, hxK⟩, y, hyK, rfl⟩ hxy
            exact hxK (by simpa [mul_assoc] using K.mul_mem hxy (K.inv_mem hyK))
        rw [hcompl]
        exact hF'_fin.isClosed_biUnion fun x _ ↦
          (Homeomorph.mulLeft (p x)).isClosedMap _ hK_closed
      have : ConnectedSpace (unitary (Quaternion ℝ)) := connectedSpace_unitary_quaternion
      have hK_top : (K : Set (unitary (Quaternion ℝ))) = univ :=
        IsClopen.eq_univ (s := (K : Set (unitary (Quaternion ℝ)))) ⟨hK_closed, hK_open⟩
          ⟨1, K.one_mem⟩
      obtain ⟨a, b, hne⟩ := exists_not_comm_unitary_quaternion
      have ha : a ∈ K := by rw [← SetLike.mem_coe, hK_top]; trivial
      have hb : b ∈ K := by rw [← SetLike.mem_coe, hK_top]; trivial
      exact hne (hK_comm a ha b hb)
    exact fun v hv ↦ su2_lie_subalgebra_eq_top_of_not_comm hW_im hW_br hW_nc v hv
  -- Step 3: Split 𝔈 = 𝔎 ⊕ 𝔐 using opOrthComp, where 𝔎 = ker dp.
  let 𝔎 : Submodule ℝ (V →L[ℂ] V) := (LinearMap.ker dp).map 𝔈.subtype
  have h𝔎_le : 𝔎 ≤ 𝔈 := by rintro _ ⟨A, _, rfl⟩; exact A.2
  have h𝔎_ideal : ∀ A ∈ 𝔈, ∀ B ∈ 𝔎, A * B - B * A ∈ 𝔎 := by
    rintro A hA _ ⟨B, hBker, rfl⟩
    refine ⟨⟨A * B.1 - B.1 * A, commutator_mem_closedSubgroupLieSubmodule hE hA B.2⟩, ?_, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker] at hBker ⊢
    rw [hdp_bracket ⟨A, hA⟩ B, hBker, mul_zero, zero_mul, sub_self]
  let 𝔐 : Submodule ℝ (V →L[ℂ] V) := opOrthComp 𝔎 𝔈
  have h𝔐_le : 𝔐 ≤ 𝔈 := fun _ hx ↦ (mem_opOrthComp_iff.mp hx).1
  have h𝔐_br : ∀ A ∈ 𝔐, ∀ B ∈ 𝔐, A * B - B * A ∈ 𝔐 := by
    intro A hA B hB
    have hA' := mem_opOrthComp_iff.mp hA
    have hB' := mem_opOrthComp_iff.mp hB
    refine mem_opOrthComp_iff.mpr ⟨commutator_mem_closedSubgroupLieSubmodule hE hA'.1 hB'.1,
      fun K hK ↦ ?_⟩
    have hskew := opRealInner_commutator_skew (C := K)
      ((mem_closedSubgroupLieSubmodule_iff hE).mp hA'.1).1
      ((mem_closedSubgroupLieSubmodule_iff hE).mp hB'.1).1
    have hAK : A * K - K * A ∈ 𝔎 := h𝔎_ideal A hA'.1 K hK
    have h0 : opRealInner B (A * K - K * A) = 0 := by
      rw [opRealInner_symm]; exact hB'.2 _ hAK
    rw [h0, add_zero] at hskew
    rw [opRealInner_symm, hskew]
  -- dp restricted to 𝔐 maps bijectively onto {v : Quaternion ℝ | v.re = 0}.
  have hdpM_inj : ∀ A : V →L[ℂ] V, (hA : A ∈ 𝔐) → dp ⟨A, h𝔐_le hA⟩ = 0 → A = 0 := by
    intro A hA h0
    have hA𝔎 : A ∈ 𝔎 := ⟨⟨A, h𝔐_le hA⟩, h0, rfl⟩
    have hbot : A ∈ 𝔎 ⊓ 𝔐 := ⟨hA𝔎, hA⟩
    rw [inf_opOrthComp_eq_bot, Submodule.mem_bot] at hbot
    exact hbot
  have hdpM_surj : ∀ v : Quaternion ℝ, v.re = 0 → ∃ A : 𝔐, dp ⟨A.1, h𝔐_le A.2⟩ = v := by
    intro v hv
    obtain ⟨X, hXv⟩ := hdp_surj v hv
    have hmem : X.1 ∈ 𝔎 ⊔ 𝔐 := (sup_opOrthComp_eq h𝔎_le).symm ▸ X.2
    rw [Submodule.mem_sup] at hmem
    obtain ⟨K, hK, M, hM, hKM⟩ := hmem
    obtain ⟨K', hK'ker, rfl⟩ := hK
    refine ⟨⟨M, hM⟩, ?_⟩
    have hXeq : X = K' + ⟨M, h𝔐_le hM⟩ := Subtype.ext hKM.symm
    rw [← hXv, hXeq, map_add, LinearMap.mem_ker.mp hK'ker, zero_add]
  obtain ⟨⟨e₁, he₁M⟩, hd₁⟩ := hdpM_surj qBasis₁ (by simp [qBasis₁_eq])
  obtain ⟨⟨e₂, he₂M⟩, hd₂⟩ := hdpM_surj qBasis₂ (by simp [qBasis₂_eq])
  obtain ⟨⟨e₃, he₃M⟩, hd₃⟩ := hdpM_surj qBasis₃ (by simp [qBasis₃_eq])
  have htriple : IsSO3Triple e₁ e₂ e₃ := by
    refine ⟨((mem_closedSubgroupLieSubmodule_iff hE).mp (h𝔐_le he₁M)).1,
      ((mem_closedSubgroupLieSubmodule_iff hE).mp (h𝔐_le he₂M)).1,
      ((mem_closedSubgroupLieSubmodule_iff hE).mp (h𝔐_le he₃M)).1, ?_, ?_, ?_⟩
    · apply sub_eq_zero.mp
      refine hdpM_inj _ (𝔐.sub_mem (h𝔐_br e₁ he₁M e₂ he₂M) he₃M) ?_
      have hsub : (⟨e₁ * e₂ - e₂ * e₁ - e₃, _⟩ : 𝔈) =
          ⟨e₁ * e₂ - e₂ * e₁, commutator_mem_closedSubgroupLieSubmodule hE (h𝔐_le he₁M)
            (h𝔐_le he₂M)⟩ - ⟨e₃, h𝔐_le he₃M⟩ := rfl
      rw [hsub, map_sub, hdp_bracket ⟨e₁, h𝔐_le he₁M⟩ ⟨e₂, h𝔐_le he₂M⟩, hd₁, hd₂, hd₃]
      ext <;> simp [qBasis₁_eq, qBasis₂_eq, qBasis₃_eq]; norm_num
    · apply sub_eq_zero.mp
      refine hdpM_inj _ (𝔐.sub_mem (h𝔐_br e₂ he₂M e₃ he₃M) he₁M) ?_
      have hsub : (⟨e₂ * e₃ - e₃ * e₂ - e₁, _⟩ : 𝔈) =
          ⟨e₂ * e₃ - e₃ * e₂, commutator_mem_closedSubgroupLieSubmodule hE (h𝔐_le he₂M)
            (h𝔐_le he₃M)⟩ - ⟨e₁, h𝔐_le he₁M⟩ := rfl
      rw [hsub, map_sub, hdp_bracket ⟨e₂, h𝔐_le he₂M⟩ ⟨e₃, h𝔐_le he₃M⟩, hd₂, hd₃, hd₁]
      ext <;> simp [qBasis₁_eq, qBasis₂_eq, qBasis₃_eq]; norm_num
    · apply sub_eq_zero.mp
      refine hdpM_inj _ (𝔐.sub_mem (h𝔐_br e₃ he₃M e₁ he₁M) he₂M) ?_
      have hsub : (⟨e₃ * e₁ - e₁ * e₃ - e₂, _⟩ : 𝔈) =
          ⟨e₃ * e₁ - e₁ * e₃, commutator_mem_closedSubgroupLieSubmodule hE (h𝔐_le he₃M)
            (h𝔐_le he₁M)⟩ - ⟨e₂, h𝔐_le he₂M⟩ := rfl
      rw [hsub, map_sub, hdp_bracket ⟨e₃, h𝔐_le he₃M⟩ ⟨e₁, h𝔐_le he₁M⟩, hd₃, hd₁, hd₂]
      ext <;> simp [qBasis₁_eq, qBasis₂_eq, qBasis₃_eq]; norm_num
  -- Step 4: Integrate (e₁, e₂, e₃) to ψ : U(ℍ) →ₜ* U(V), which lands in E and splits p!
  obtain ⟨ψ, hψ_exp⟩ := exists_hom_unitaryQuaternion_of_isSO3Triple htriple
  have hψ_mem : ∀ q : unitary (Quaternion ℝ), ψ q ∈ E := by
    intro q
    obtain ⟨v, hv, _, hexp⟩ := exists_re_eq_zero_exp_eq_of_mem_unitary q
    have hq : q = ⟨NormedSpace.exp v, exp_mem_unitary_quaternion_of_re_eq_zero hv⟩ :=
      Subtype.ext hexp.symm
    let A : 𝔈 := (2 * v.imI) • ⟨e₁, h𝔐_le he₁M⟩ + (2 * v.imJ) • ⟨e₂, h𝔐_le he₂M⟩ +
      (2 * v.imK) • ⟨e₃, h𝔐_le he₃M⟩
    have hval : (ψ q : V →L[ℂ] V) = NormedSpace.exp A.1 := by
      rw [hq, hψ_exp v hv]; rfl
    have heq : ψ q = (expE A 1).1 := by
      apply Subtype.ext; rw [hval, hexpE_val, one_smul]
    rw [heq]; exact (expE A 1).2
  let s : unitary (Quaternion ℝ) →ₜ* E :=
    { toFun := fun q ↦ ⟨ψ q, hψ_mem q⟩
      map_one' := Subtype.ext (map_one ψ)
      map_mul' := fun p' q' ↦ Subtype.ext (map_mul ψ p' q')
      continuous_toFun := Continuous.subtype_mk ψ.continuous _ }
  refine ⟨s, fun q ↦ ?_⟩
  obtain ⟨v, hv, _, hexp⟩ := exists_re_eq_zero_exp_eq_of_mem_unitary q
  have hq : q = ⟨NormedSpace.exp v, exp_mem_unitary_quaternion_of_re_eq_zero hv⟩ :=
    Subtype.ext hexp.symm
  let A : 𝔈 := (2 * v.imI) • ⟨e₁, h𝔐_le he₁M⟩ + (2 * v.imJ) • ⟨e₂, h𝔐_le he₂M⟩ +
    (2 * v.imK) • ⟨e₃, h𝔐_le he₃M⟩
  have hs_eq : s q = expE A 1 := by
    apply Subtype.ext; apply Subtype.ext
    change (ψ q : V →L[ℂ] V) = (expE A 1).1
    rw [hq, hψ_exp v hv, hexpE_val, one_smul]; rfl
  apply Subtype.ext
  rw [hs_eq, hdp_exp A 1, one_smul, ← hexp]
  have hdA : dpFun A = v := by
    change dp A = v
    dsimp only [A]
    rw [map_add, map_add, map_smul, map_smul, map_smul, hd₁, hd₂, hd₃]
    exact (qBasis_decomp v hv).symm
  rw [hdA]

end SurjectiveLifting

end PaperLib.Dynamics.Topological
