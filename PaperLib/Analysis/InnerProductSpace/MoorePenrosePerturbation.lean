module

public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Hilbert-Space Moore–Penrose Normal Inversion and Wedin–Stewart Perturbation

Reusable operator-perturbation and Moore–Penrose inversion theory over normed, Banach, and
complete Hilbert spaces, building directly on `PaperLib.Analysis.InnerProductSpace.MoorePenrose`
and `TauCeti.Analysis.Calculus.ContinuousLinearMapInverse`:

1. **Condition number (`PaperLib.ContinuousLinearMap.cond`)**: totalized operator condition number
   `‖T‖ * ‖T.inverse‖`, nonnegativity, vanishing at zero and non-invertible maps, normalization at
   the identity, `1 ≤ cond T` for invertible maps on nontrivial domains, nonzero scalar invariance,
   multiplicative composition bounds, and adjoint invariance on complete Hilbert spaces.
2. **Banach perturbation around the identity**: Neumann-series invertibility and norm estimate
   `‖B.inverse‖ ≤ 1 / (1 - ‖B - 1‖)` whenever `‖B - 1‖ < 1` on a Banach space, plus `1 ± T`
   perturbation forms and a condition-number relative-error criterion.
3. **Normal equations and Moore–Penrose pseudoinverse**: left-invertibility `A⁺ ∘L A = 1` and
   positivity `0 < ‖A⁺‖` for injective closed-range operators, invertibility of the normal operator
   `A† ∘L A` with exact inverse `A⁺ ∘L (A⁺)†`, and the normal-equation identities
   `(A† ∘L A).inverse ∘L A† = A⁺` and `(A† ∘L A) ∘L A⁺ = A†`.
4. **Closed-range persistence and Wedin–Stewart perturbation bounds**: persistence of injectivity
   and closed range under `‖(B - A) ∘L A⁺‖ < 1` (and `‖A⁺‖ * ‖B - A‖ < 1`), together with the
   sharp Wedin–Stewart estimates for `‖B⁺‖` and `‖B⁺ - A⁺‖`.
5. **Overdetermined real witness and boundary sharpness**: explicit verification on
   `A, B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3)` and a boundary sharpness
   witness at unit perturbation norm.

## Main declarations

* `PaperLib.ContinuousLinearMap.cond`, `PaperLib.ContinuousLinearMap.cond_def`,
  `PaperLib.ContinuousLinearMap.cond_nonneg`, `PaperLib.ContinuousLinearMap.cond_zero`,
  `PaperLib.ContinuousLinearMap.cond_eq_zero_of_not_isInvertible`,
  `PaperLib.ContinuousLinearMap.cond_one`,
  `PaperLib.ContinuousLinearMap.one_le_cond_of_isInvertible`,
  `PaperLib.ContinuousLinearMap.cond_smul`, `PaperLib.ContinuousLinearMap.norm_inverse_mul_norm`,
  `PaperLib.ContinuousLinearMap.norm_inverse_mul_le_cond`,
  `PaperLib.ContinuousLinearMap.norm_inverse_comp_self_le_cond`,
  `PaperLib.ContinuousLinearMap.norm_self_comp_inverse_le_cond`,
  `PaperLib.ContinuousLinearMap.cond_inverse`, `PaperLib.ContinuousLinearMap.cond_comp_le`.
* `PaperLib.ContinuousLinearMap.isInvertible_of_norm_sub_one_lt`,
  `PaperLib.ContinuousLinearMap.norm_inverse_le_of_norm_sub_one_lt`,
  `PaperLib.ContinuousLinearMap.isInvertible_one_add_of_norm_lt_one`,
  `PaperLib.ContinuousLinearMap.norm_inverse_one_add_le_of_norm_lt_one`,
  `PaperLib.ContinuousLinearMap.isInvertible_one_sub_of_norm_lt_one`,
  `PaperLib.ContinuousLinearMap.norm_inverse_one_sub_le_of_norm_lt_one`,
  `PaperLib.ContinuousLinearMap.isInvertible_of_cond_mul_norm_sub_lt`.
* `PaperLib.ContinuousLinearMap.moorePenrose_comp_self_eq_one`,
  `PaperLib.ContinuousLinearMap.moorePenrose_apply_self`,
  `PaperLib.ContinuousLinearMap.norm_le_norm_moorePenrose_mul_norm_apply`,
  `PaperLib.ContinuousLinearMap.one_le_norm_mul_norm_moorePenrose`,
  `PaperLib.ContinuousLinearMap.norm_moorePenrose_pos`,
  `PaperLib.ContinuousLinearMap.isInvertible_adjoint_comp_of_injective`,
  `PaperLib.ContinuousLinearMap.inverse_adjoint_comp_eq_moorePenrose_comp_adjoint`,
  `PaperLib.ContinuousLinearMap.inverse_adjoint_comp_comp_adjoint_eq_moorePenrose`,
  `PaperLib.ContinuousLinearMap.adjoint_comp_comp_moorePenrose_eq_adjoint`,
  `PaperLib.ContinuousLinearMap.inverse_adjoint`, `PaperLib.ContinuousLinearMap.cond_adjoint`,
  `PaperLib.ContinuousLinearMap.moorePenrose_eq_inverse_of_isInvertible`.
* `PaperLib.ContinuousLinearMap.injective_and_isClosed_range_of_norm_comp_moorePenrose_lt`,
  `PaperLib.ContinuousLinearMap.injective_and_isClosed_range_of_norm_moorePenrose_mul_lt`,
  `PaperLib.ContinuousLinearMap.norm_moorePenrose_le_of_norm_mul_lt`,
  `PaperLib.ContinuousLinearMap.norm_moorePenrose_sub_le_of_norm_mul_lt`.
* `PaperLib.ContinuousLinearMap.exists_moorePenrose_perturbation_sharpness_finTwo`.
-/

public section

open ContinuousLinearMap
open scoped InnerProduct InnerProductSpace

namespace PaperLib.ContinuousLinearMap

/-! ### Condition number of a continuous linear operator -/

section ConditionNumber

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The totalized **condition number** `‖T‖ * ‖T.inverse‖` of a continuous linear map
`T : E →L[𝕜] F`. When `T` is not invertible, `T.inverse = 0` so `cond T = 0`. -/
@[expose]
noncomputable def cond (T : E →L[𝕜] F) : ℝ :=
  ‖T‖ * ‖T.inverse‖

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.cond`. -/
theorem cond_def (T : E →L[𝕜] F) : cond T = ‖T‖ * ‖T.inverse‖ :=
  rfl

/-- The condition number of any continuous linear map is nonnegative. -/
theorem cond_nonneg (T : E →L[𝕜] F) : 0 ≤ cond T :=
  mul_nonneg (norm_nonneg T) (norm_nonneg T.inverse)

/-- The condition number of the zero operator is `0`. -/
@[simp]
theorem cond_zero : cond (0 : E →L[𝕜] F) = 0 := by
  simp [cond_def]

/-- The condition number of a non-invertible operator is `0` under totalized inversion. -/
theorem cond_eq_zero_of_not_isInvertible {T : E →L[𝕜] F} (hT : ¬ T.IsInvertible) :
    cond T = 0 := by
  simp [cond_def, inverse_of_not_isInvertible hT]

/-- On a nontrivial normed space, the identity operator has condition number `1`. -/
@[simp]
theorem cond_one [Nontrivial E] : cond (1 : E →L[𝕜] E) = 1 := by
  rw [cond_def, show (1 : E →L[𝕜] E) = _root_.ContinuousLinearMap.id 𝕜 E from rfl,
    inverse_id, norm_id, mul_one]

/-- On a nontrivial domain, every invertible continuous linear map has condition number at least
`1`. -/
theorem one_le_cond_of_isInvertible [Nontrivial E] {T : E →L[𝕜] F} (hT : T.IsInvertible) :
    1 ≤ cond T := by
  calc
    (1 : ℝ) = ‖_root_.ContinuousLinearMap.id 𝕜 E‖ := norm_id.symm
    _ = ‖T.inverse ∘L T‖ := by rw [hT.inverse_comp_self]
    _ ≤ ‖T.inverse‖ * ‖T‖ := opNorm_comp_le _ _
    _ = cond T := mul_comm _ _

/-- Scaling a continuous linear map by a nonzero scalar preserves its condition number. -/
@[simp]
theorem cond_smul {c : 𝕜} (hc : c ≠ 0) (T : E →L[𝕜] F) : cond (c • T) = cond T := by
  rw [cond_def, cond_def, norm_smul, inverse_smul c T, norm_smul, norm_inv]
  have hc0 : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  calc
    ‖c‖ * ‖T‖ * (‖c‖⁻¹ * ‖T.inverse‖) = ‖c‖ * ‖c‖⁻¹ * (‖T‖ * ‖T.inverse‖) := by ring
    _ = ‖T‖ * ‖T.inverse‖ := by rw [mul_inv_cancel₀ hc0, one_mul]

/-- Commuted product identity `‖T.inverse‖ * ‖T‖ = cond T`. -/
theorem norm_inverse_mul_norm (T : E →L[𝕜] F) : ‖T.inverse‖ * ‖T‖ = cond T :=
  mul_comm _ _

/-- Any scalar `r ≤ ‖T‖` satisfies `‖T.inverse‖ * r ≤ cond T`. -/
theorem norm_inverse_mul_le_cond (T : E →L[𝕜] F) {r : ℝ} (hr : r ≤ ‖T‖) :
    ‖T.inverse‖ * r ≤ cond T :=
  (mul_le_mul_of_nonneg_left hr (norm_nonneg T.inverse)).trans_eq (norm_inverse_mul_norm T)

/-- The norm of `T.inverse ∘L T` is bounded by `cond T`. -/
theorem norm_inverse_comp_self_le_cond (T : E →L[𝕜] F) : ‖T.inverse ∘L T‖ ≤ cond T :=
  (opNorm_comp_le _ _).trans_eq (norm_inverse_mul_norm T)

/-- The norm of `T ∘L T.inverse` is bounded by `cond T`. -/
theorem norm_self_comp_inverse_le_cond (T : E →L[𝕜] F) : ‖T ∘L T.inverse‖ ≤ cond T :=
  (opNorm_comp_le _ _).trans_eq (cond_def T).symm

/-- Taking totalized inverses preserves the condition number. -/
@[simp]
theorem cond_inverse (T : E →L[𝕜] F) : cond T.inverse = cond T := by
  by_cases hT : T.IsInvertible
  · rw [cond_def, cond_def, hT.inverse_inverse, mul_comm]
  · rw [inverse_of_not_isInvertible hT, cond_zero, cond_eq_zero_of_not_isInvertible hT]

/-- Submultiplicativity of the condition number under composition when at least one factor is
invertible. -/
theorem cond_comp_le {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {S : F →L[𝕜] G} {T : E →L[𝕜] F} (hST : S.IsInvertible ∨ T.IsInvertible) :
    cond (S ∘L T) ≤ cond S * cond T := by
  have hinv : (S ∘L T).inverse = T.inverse ∘L S.inverse := by
    rcases hST with hS | hT
    · exact hS.inverse_comp_of_left
    · exact hT.inverse_comp_of_right
  rw [cond_def, cond_def, cond_def, hinv]
  calc
    ‖S ∘L T‖ * ‖T.inverse ∘L S.inverse‖
        ≤ (‖S‖ * ‖T‖) * (‖T.inverse‖ * ‖S.inverse‖) :=
      mul_le_mul (opNorm_comp_le _ _) (opNorm_comp_le _ _) (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = ‖S‖ * ‖S.inverse‖ * (‖T‖ * ‖T.inverse‖) := by ring

end ConditionNumber

/-! ### Banach perturbation lemma around the identity -/

section BanachPerturbation

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private theorem isInvertible_one_clm : (1 : E →L[𝕜] E).IsInvertible :=
  isInvertible_equiv (f := ContinuousLinearEquiv.refl 𝕜 E)

private theorem norm_inverse_one_clm_le : ‖(1 : E →L[𝕜] E).inverse‖ ≤ 1 := by
  rw [show (1 : E →L[𝕜] E) = _root_.ContinuousLinearMap.id 𝕜 E from rfl, inverse_id]
  exact opNorm_le_bound _ zero_le_one fun x ↦ by simp

variable [CompleteSpace E]

/-- **Banach perturbation lemma around the identity**: on a Banach space `E`, every continuous
linear endomorphism `B` with `‖B - 1‖ < 1` is invertible. -/
theorem isInvertible_of_norm_sub_one_lt {B : E →L[𝕜] E} (hB : ‖B - 1‖ < 1) :
    B.IsInvertible :=
  (isInvertible_one_clm (𝕜 := 𝕜) (E := E)).of_mul_norm_sub_lt norm_inverse_one_clm_le
    (by simpa only [one_mul] using hB)

/-- **Banach perturbation norm bound around the identity**: if `‖B - 1‖ < 1` on a Banach space `E`,
then `‖B.inverse‖ ≤ 1 / (1 - ‖B - 1‖)`. -/
theorem norm_inverse_le_of_norm_sub_one_lt {B : E →L[𝕜] E} (hB : ‖B - 1‖ < 1) :
    ‖B.inverse‖ ≤ 1 / (1 - ‖B - 1‖) := by
  simpa only [one_mul] using
    (isInvertible_one_clm (𝕜 := 𝕜) (E := E)).norm_inverse_le_of_mul_norm_sub_lt
      norm_inverse_one_clm_le (by simpa only [one_mul] using hB)

/-- Additive perturbation form of the Banach perturbation lemma: if `‖T‖ < 1`, then `1 + T` is
invertible. -/
theorem isInvertible_one_add_of_norm_lt_one {T : E →L[𝕜] E} (hT : ‖T‖ < 1) :
    (1 + T).IsInvertible :=
  isInvertible_of_norm_sub_one_lt (by simpa only [add_sub_cancel_left] using hT)

/-- Additive perturbation norm bound: if `‖T‖ < 1`, then `‖(1 + T).inverse‖ ≤ 1 / (1 - ‖T‖)`. -/
theorem norm_inverse_one_add_le_of_norm_lt_one {T : E →L[𝕜] E} (hT : ‖T‖ < 1) :
    ‖(1 + T).inverse‖ ≤ 1 / (1 - ‖T‖) := by
  have h := norm_inverse_le_of_norm_sub_one_lt (B := 1 + T)
    (by simpa only [add_sub_cancel_left] using hT)
  simpa only [add_sub_cancel_left] using h

/-- Subtractive perturbation form of the Banach perturbation lemma: if `‖T‖ < 1`, then `1 - T` is
invertible. -/
theorem isInvertible_one_sub_of_norm_lt_one {T : E →L[𝕜] E} (hT : ‖T‖ < 1) :
    (1 - T).IsInvertible :=
  isInvertible_of_norm_sub_one_lt (by simpa only [sub_sub_cancel_left, norm_neg] using hT)

/-- Subtractive perturbation norm bound: if `‖T‖ < 1`, then `‖(1 - T).inverse‖ ≤ 1 / (1 - ‖T‖)`. -/
theorem norm_inverse_one_sub_le_of_norm_lt_one {T : E →L[𝕜] E} (hT : ‖T‖ < 1) :
    ‖(1 - T).inverse‖ ≤ 1 / (1 - ‖T‖) := by
  have h := norm_inverse_le_of_norm_sub_one_lt (B := 1 - T)
    (by simpa only [sub_sub_cancel_left, norm_neg] using hT)
  simpa only [sub_sub_cancel_left, norm_neg] using h

/-- Condition-number relative perturbation criterion: if `A : E →L[𝕜] F` is invertible on a
Banach domain `E` and `cond A * ‖B - A‖ < ‖A‖`, then `B` is invertible. -/
theorem isInvertible_of_cond_mul_norm_sub_lt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {A B : E →L[𝕜] F} (hA : A.IsInvertible)
    (hAB : cond A * ‖B - A‖ < ‖A‖) : B.IsInvertible := by
  have hA_pos : 0 < ‖A‖ := lt_of_le_of_lt (mul_nonneg (cond_nonneg A) (norm_nonneg _)) hAB
  have hmul : ‖A.inverse‖ * ‖B - A‖ < 1 := by
    rw [cond_def, mul_assoc] at hAB
    have hdiv : ‖A.inverse‖ * ‖B - A‖ < ‖A‖ / ‖A‖ :=
      (lt_div_iff₀ hA_pos).mpr (by simpa only [mul_comm ‖A‖] using hAB)
    rwa [div_self hA_pos.ne'] at hdiv
  exact hA.of_mul_norm_sub_lt le_rfl hmul

end BanachPerturbation

/-! ### Normal equations and Moore–Penrose pseudoinverses -/

section NormalEquations

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- For an injective closed-range operator `A : H₁ →L[𝕜] H₂`, `A⁺ ∘L A` equals the identity `1`. -/
theorem moorePenrose_comp_self_eq_one (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂))
    (hinj : Function.Injective A) :
    A.moorePenrose hA ∘L A = 1 := by
  ext x
  have hcomp := DFunLike.congr_fun (A.moorePenrose_comp_eq_starProjection_ker_orthogonal hA) x
  have hker : A.ker = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have horth : A.kerᗮ = ⊤ := eq_top_iff.mpr fun z _ ↦
    (A.ker.mem_orthogonal z).mpr fun u hu ↦ by
      rw [hker, Submodule.mem_bot] at hu
      simp [hu]
  have hmem : x ∈ A.kerᗮ := horth ▸ Submodule.mem_top
  rw [comp_apply, Submodule.starProjection_eq_self_iff.mpr hmem] at hcomp
  exact hcomp

/-- Pointwise left-inverse identity `A.moorePenrose hA (A x) = x` when `A` is injective with
closed range. -/
@[simp]
theorem moorePenrose_apply_self (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂))
    (hinj : Function.Injective A) (x : H₁) :
    A.moorePenrose hA (A x) = x :=
  DFunLike.congr_fun (moorePenrose_comp_self_eq_one A hA hinj) x

/-- Lower norm bound `‖x‖ ≤ ‖A.moorePenrose hA‖ * ‖A x‖` for an injective closed-range operator
`A`. -/
theorem norm_le_norm_moorePenrose_mul_norm_apply (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) (hinj : Function.Injective A) (x : H₁) :
    ‖x‖ ≤ ‖A.moorePenrose hA‖ * ‖A x‖ := by
  calc
    ‖x‖ = ‖A.moorePenrose hA (A x)‖ := by rw [moorePenrose_apply_self A hA hinj x]
    _ ≤ ‖A.moorePenrose hA‖ * ‖A x‖ := le_opNorm _ _

/-- On a nontrivial domain `H₁`, an injective closed-range operator satisfies
`1 ≤ ‖A‖ * ‖A.moorePenrose hA‖`. -/
theorem one_le_norm_mul_norm_moorePenrose [Nontrivial H₁] (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) (hinj : Function.Injective A) :
    1 ≤ ‖A‖ * ‖A.moorePenrose hA‖ := by
  calc
    (1 : ℝ) = ‖_root_.ContinuousLinearMap.id 𝕜 H₁‖ := norm_id.symm
    _ = ‖A.moorePenrose hA ∘L A‖ := by rw [moorePenrose_comp_self_eq_one A hA hinj]; rfl
    _ ≤ ‖A.moorePenrose hA‖ * ‖A‖ := opNorm_comp_le _ _
    _ = ‖A‖ * ‖A.moorePenrose hA‖ := mul_comm _ _

/-- On a nontrivial Hilbert space `H₁`, the Moore–Penrose pseudoinverse of an injective
closed-range operator has strictly positive operator norm. -/
theorem norm_moorePenrose_pos [Nontrivial H₁] (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) (hinj : Function.Injective A) :
    0 < ‖A.moorePenrose hA‖ := by
  by_contra! hle
  have h0 : ‖A.moorePenrose hA‖ = 0 := le_antisymm hle (norm_nonneg _)
  have h1 := one_le_norm_mul_norm_moorePenrose A hA hinj
  rw [h0, mul_zero] at h1
  linarith

private theorem adjoint_comp_moorePenrose_eq_self (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) :
    (A ∘L A.moorePenrose hA).adjoint = A ∘L A.moorePenrose hA := by
  have hsymm : (A ∘L A.moorePenrose hA).IsSymmetric :=
    (A.isMoorePenroseInverse_moorePenrose hA).isSymmetric_comp
  exact hsymm.clm_adjoint_eq

private theorem moorePenrose_adjoint_comp_adjoint_eq_comp_moorePenrose (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) :
    (A.moorePenrose hA).adjoint ∘L A.adjoint = A ∘L A.moorePenrose hA := by
  rw [← adjoint_comp, adjoint_comp_moorePenrose_eq_self A hA]

private theorem moorePenrose_comp_adjoint_comp_adjoint_comp_self (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) (hinj : Function.Injective A) :
    (A.moorePenrose hA ∘L (A.moorePenrose hA).adjoint) ∘L (A.adjoint ∘L A) = 1 := by
  calc
    (A.moorePenrose hA ∘L (A.moorePenrose hA).adjoint) ∘L (A.adjoint ∘L A)
        = A.moorePenrose hA ∘L ((A.moorePenrose hA).adjoint ∘L A.adjoint) ∘L A := by
      simp only [comp_assoc]
    _ = A.moorePenrose hA ∘L (A ∘L A.moorePenrose hA) ∘L A := by
      rw [moorePenrose_adjoint_comp_adjoint_eq_comp_moorePenrose A hA]
    _ = (A.moorePenrose hA ∘L A) ∘L (A.moorePenrose hA ∘L A) := by
      simp only [comp_assoc]
    _ = 1 := by
      rw [moorePenrose_comp_self_eq_one A hA hinj]
      ext x
      simp

private theorem adjoint_comp_comp_moorePenrose_comp_adjoint (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) (hinj : Function.Injective A) :
    (A.adjoint ∘L A) ∘L (A.moorePenrose hA ∘L (A.moorePenrose hA).adjoint) = 1 := by
  have hcomp_adj : A.adjoint ∘L (A.moorePenrose hA).adjoint = 1 := by
    rw [← adjoint_comp, moorePenrose_comp_self_eq_one A hA hinj, adjoint_one]
  calc
    (A.adjoint ∘L A) ∘L (A.moorePenrose hA ∘L (A.moorePenrose hA).adjoint)
        = A.adjoint ∘L (A ∘L A.moorePenrose hA) ∘L (A.moorePenrose hA).adjoint := by
      simp only [comp_assoc]
    _ = A.adjoint ∘L ((A.moorePenrose hA).adjoint ∘L A.adjoint) ∘L
          (A.moorePenrose hA).adjoint := by
      rw [moorePenrose_adjoint_comp_adjoint_eq_comp_moorePenrose A hA]
    _ = (A.adjoint ∘L (A.moorePenrose hA).adjoint) ∘L
          (A.adjoint ∘L (A.moorePenrose hA).adjoint) := by
      simp only [comp_assoc]
    _ = 1 := by
      rw [hcomp_adj]
      ext x
      simp

/-- When `A : H₁ →L[𝕜] H₂` is injective with closed range, the normal operator `A.adjoint ∘L A`
is invertible (with two-sided inverse `A⁺ ∘L (A⁺)†`). -/
theorem isInvertible_adjoint_comp_of_injective (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) (hinj : Function.Injective A) :
    (A.adjoint ∘L A).IsInvertible :=
  IsInvertible.of_inverse
    (adjoint_comp_comp_moorePenrose_comp_adjoint A hA hinj)
    (moorePenrose_comp_adjoint_comp_adjoint_comp_self A hA hinj)

/-- For an injective closed-range operator `A : H₁ →L[𝕜] H₂`, the inverse of the normal operator
`A† ∘L A` equals `A⁺ ∘L (A⁺)†`. -/
theorem inverse_adjoint_comp_eq_moorePenrose_comp_adjoint (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) (hinj : Function.Injective A) :
    (A.adjoint ∘L A).inverse = A.moorePenrose hA ∘L (A.moorePenrose hA).adjoint :=
  inverse_eq
    (adjoint_comp_comp_moorePenrose_comp_adjoint A hA hinj)
    (moorePenrose_comp_adjoint_comp_adjoint_comp_self A hA hinj)

private theorem moorePenrose_comp_adjoint_comp_adjoint (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) :
    (A.moorePenrose hA ∘L (A.moorePenrose hA).adjoint) ∘L A.adjoint = A.moorePenrose hA := by
  calc
    (A.moorePenrose hA ∘L (A.moorePenrose hA).adjoint) ∘L A.adjoint
        = A.moorePenrose hA ∘L ((A.moorePenrose hA).adjoint ∘L A.adjoint) := comp_assoc _ _ _
    _ = A.moorePenrose hA ∘L (A ∘L A.moorePenrose hA) := by
      rw [moorePenrose_adjoint_comp_adjoint_eq_comp_moorePenrose A hA]
    _ = A.moorePenrose hA := coe_injective (A.isMoorePenroseInverse_moorePenrose hA).comp_comp_self'

/-- Normal-equation representation of the Moore–Penrose pseudoinverse of an injective closed-range
operator: `(A† ∘L A).inverse ∘L A† = A⁺`. -/
theorem inverse_adjoint_comp_comp_adjoint_eq_moorePenrose (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) (hinj : Function.Injective A) :
    (A.adjoint ∘L A).inverse ∘L A.adjoint = A.moorePenrose hA := by
  rw [inverse_adjoint_comp_eq_moorePenrose_comp_adjoint A hA hinj,
    moorePenrose_comp_adjoint_comp_adjoint A hA]

/-- Normal-equation cancellation `(A† ∘L A) ∘L A⁺ = A†` for every closed-range operator `A`
(without requiring injectivity). -/
theorem adjoint_comp_comp_moorePenrose_eq_adjoint (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) :
    (A.adjoint ∘L A) ∘L A.moorePenrose hA = A.adjoint := by
  have hABA : (A ∘L A.moorePenrose hA) ∘L A = A := by
    rw [comp_assoc]
    exact coe_injective (A.isMoorePenroseInverse_moorePenrose hA).comp_comp_self
  calc
    (A.adjoint ∘L A) ∘L A.moorePenrose hA
        = A.adjoint ∘L (A ∘L A.moorePenrose hA) := comp_assoc _ _ _
    _ = A.adjoint ∘L (A ∘L A.moorePenrose hA).adjoint := by
      rw [adjoint_comp_moorePenrose_eq_self A hA]
    _ = ((A ∘L A.moorePenrose hA) ∘L A).adjoint := by rw [← adjoint_comp]
    _ = A.adjoint := by rw [hABA]

/-- On complete Hilbert spaces, totalized inversion commutes with the Hilbert-space adjoint. -/
@[simp]
theorem inverse_adjoint (A : H₁ →L[𝕜] H₂) : A.adjoint.inverse = A.inverse.adjoint := by
  by_cases hA : A.IsInvertible
  · exact inverse_eq
      (by rw [← adjoint_comp, hA.inverse_comp_self, adjoint_id])
      (by rw [← adjoint_comp, hA.self_comp_inverse, adjoint_id])
  · have hA' : ¬ A.adjoint.IsInvertible := by simpa only [isInvertible_adjoint_iff] using hA
    rw [inverse_of_not_isInvertible hA, inverse_of_not_isInvertible hA', map_zero]

/-- On complete Hilbert spaces, taking adjoints preserves the condition number. -/
@[simp]
theorem cond_adjoint (A : H₁ →L[𝕜] H₂) : cond A.adjoint = cond A := by
  rw [cond_def, cond_def, inverse_adjoint, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map]

/-- For an invertible operator between complete Hilbert spaces, `A.moorePenrose hA = A.inverse`. -/
theorem moorePenrose_eq_inverse_of_isInvertible (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) (hinv : A.IsInvertible) :
    A.moorePenrose hA = A.inverse := by
  symm
  refine (A.eq_moorePenrose_iff_isMoorePenroseInverse hA A.inverse).mp ?_
  exact LinearMap.IsMoorePenroseInverse.of_comp_eq_id
    (congrArg _root_.ContinuousLinearMap.toLinearMap hinv.inverse_comp_self)
    (congrArg _root_.ContinuousLinearMap.toLinearMap hinv.self_comp_inverse)

end NormalEquations

/-! ### Closed-range persistence and Wedin–Stewart perturbation bounds -/

section WedinStewart

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- **Closed-range persistence under operator-product smallness**: if `A : H₁ →L[𝕜] H₂` is
injective with closed range `hA` and `‖(B - A) ∘L A.moorePenrose hA‖ < 1`, then `B` is injective
and has closed range. -/
theorem injective_and_isClosed_range_of_norm_comp_moorePenrose_lt (A B : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) (hinj : Function.Injective A)
    (hE : ‖(B - A) ∘L A.moorePenrose hA‖ < 1) :
    Function.Injective B ∧ IsClosed (B.range : Set H₂) := by
  let U : H₂ →L[𝕜] H₂ := 1 + (B - A) ∘L A.moorePenrose hA
  have hU_norm : ‖U - 1‖ < 1 := by
    simpa only [U, add_sub_cancel_left] using hE
  obtain ⟨e, he⟩ := isInvertible_of_norm_sub_one_lt hU_norm
  have hUA : U ∘L A = B := by
    have hone : (1 : H₂ →L[𝕜] H₂) ∘L A = A := by ext x; simp
    have hcomp1 : (B - A) ∘L (1 : H₁ →L[𝕜] H₁) = B - A := by ext x; simp
    calc
      U ∘L A = (1 : H₂ →L[𝕜] H₂) ∘L A + ((B - A) ∘L A.moorePenrose hA) ∘L A := by
        simp only [U, add_comp]
      _ = A + (B - A) ∘L (A.moorePenrose hA ∘L A) := by rw [hone, comp_assoc]
      _ = A + (B - A) := by rw [moorePenrose_comp_self_eq_one A hA hinj, hcomp1]
      _ = B := add_sub_cancel _ _
  have heA : (B : H₁ → H₂) = fun x ↦ e (A x) := by
    funext x
    have hx := DFunLike.congr_fun hUA x
    rw [comp_apply, ← he] at hx
    exact hx.symm
  refine ⟨?_, ?_⟩
  · rw [heA]
    exact e.injective.comp hinj
  · have hrange : (B.range : Set H₂) = (e.symm : H₂ → H₂) ⁻¹' (A.range : Set H₂) := by
      ext y
      simp only [SetLike.mem_coe, LinearMap.mem_range, coe_coe, Set.mem_preimage, heA]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x, (e.symm_apply_apply (A x)).symm⟩
      · rintro ⟨x, hx⟩
        exact ⟨x, (congrArg e hx).trans (e.apply_symm_apply y)⟩
    rw [hrange]
    exact hA.preimage e.symm.continuous

/-- **Closed-range persistence under norm-product smallness**: if `A : H₁ →L[𝕜] H₂` is injective
with closed range `hA` and `‖A.moorePenrose hA‖ * ‖B - A‖ < 1`, then `B` is injective and has
closed range. -/
theorem injective_and_isClosed_range_of_norm_moorePenrose_mul_lt (A B : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) (hinj : Function.Injective A)
    (hE : ‖A.moorePenrose hA‖ * ‖B - A‖ < 1) :
    Function.Injective B ∧ IsClosed (B.range : Set H₂) := by
  refine injective_and_isClosed_range_of_norm_comp_moorePenrose_lt A B hA hinj ?_
  calc
    ‖(B - A) ∘L A.moorePenrose hA‖ ≤ ‖B - A‖ * ‖A.moorePenrose hA‖ := opNorm_comp_le _ _
    _ = ‖A.moorePenrose hA‖ * ‖B - A‖ := mul_comm _ _
    _ < 1 := hE

/-- **Wedin–Stewart pseudoinverse norm bound**: if `A : H₁ →L[𝕜] H₂` is injective with closed
range `hA`, `B` has closed range `hB`, and `‖A.moorePenrose hA‖ * ‖B - A‖ < 1` (which also forces
`B` to be injective), then
`‖B.moorePenrose hB‖ ≤ ‖A.moorePenrose hA‖ / (1 - ‖A.moorePenrose hA‖ * ‖B - A‖)`. -/
theorem norm_moorePenrose_le_of_norm_mul_lt (A B : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) (hB : IsClosed (B.range : Set H₂))
    (hinjA : Function.Injective A) (hE : ‖A.moorePenrose hA‖ * ‖B - A‖ < 1) :
    ‖B.moorePenrose hB‖ ≤ ‖A.moorePenrose hA‖ / (1 - ‖A.moorePenrose hA‖ * ‖B - A‖) := by
  have hδ : 0 < 1 - ‖A.moorePenrose hA‖ * ‖B - A‖ := sub_pos.mpr hE
  have : CompleteSpace B.range := hB.completeSpace_coe
  refine opNorm_le_bound _ (div_nonneg (norm_nonneg _) hδ.le) fun y ↦ ?_
  set x : H₁ := B.moorePenrose hB y
  have hx_id : x = A.moorePenrose hA (B x) - A.moorePenrose hA ((B - A) x) := by
    have hAx : A.moorePenrose hA (A x) = x := moorePenrose_apply_self A hA hinjA x
    have hsub : B x - (B - A) x = A x := by simp only [sub_apply, sub_sub_cancel]
    rw [← map_sub, hsub, hAx]
  have hBx : B x = B.range.starProjection y := B.apply_moorePenrose_eq_starProjection hB y
  have hBx_le : ‖B x‖ ≤ ‖y‖ := by
    rw [hBx]
    exact B.range.norm_starProjection_apply_le y
  have hx_le : ‖x‖ ≤ ‖A.moorePenrose hA‖ * ‖y‖ + ‖A.moorePenrose hA‖ * ‖B - A‖ * ‖x‖ := by
    calc
      ‖x‖ = ‖A.moorePenrose hA (B x) - A.moorePenrose hA ((B - A) x)‖ := congrArg norm hx_id
      _ ≤ ‖A.moorePenrose hA (B x)‖ + ‖A.moorePenrose hA ((B - A) x)‖ := norm_sub_le _ _
      _ ≤ ‖A.moorePenrose hA‖ * ‖B x‖ + ‖A.moorePenrose hA‖ * ‖(B - A) x‖ :=
        add_le_add (le_opNorm _ _) (le_opNorm _ _)
      _ ≤ ‖A.moorePenrose hA‖ * ‖y‖ + ‖A.moorePenrose hA‖ * (‖B - A‖ * ‖x‖) := by
        gcongr
        exact le_opNorm _ _
      _ = ‖A.moorePenrose hA‖ * ‖y‖ + ‖A.moorePenrose hA‖ * ‖B - A‖ * ‖x‖ := by ring
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
  nlinarith

/-- **Wedin–Stewart pseudoinverse perturbation bound**: if `A : H₁ →L[𝕜] H₂` is injective with
closed range `hA`, `B` has closed range `hB`, and `‖A.moorePenrose hA‖ * ‖B - A‖ < 1`, then
`‖B.moorePenrose hB - A.moorePenrose hA‖ ≤
  √2 * ‖A.moorePenrose hA‖ ^ 2 * ‖B - A‖ / (1 - ‖A.moorePenrose hA‖ * ‖B - A‖)`.
-/
theorem norm_moorePenrose_sub_le_of_norm_mul_lt (A B : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) (hB : IsClosed (B.range : Set H₂))
    (hinjA : Function.Injective A) (hE : ‖A.moorePenrose hA‖ * ‖B - A‖ < 1) :
    ‖B.moorePenrose hB - A.moorePenrose hA‖ ≤
      Real.sqrt 2 * ‖A.moorePenrose hA‖ ^ 2 * ‖B - A‖ /
        (1 - ‖A.moorePenrose hA‖ * ‖B - A‖) := by
  set δ : ℝ := 1 - ‖A.moorePenrose hA‖ * ‖B - A‖
  have hδ_pos : 0 < δ := sub_pos.mpr hE
  have hδ_le_one : δ ≤ 1 := sub_le_self _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hB_norm : ‖B.moorePenrose hB‖ ≤ ‖A.moorePenrose hA‖ / δ :=
    norm_moorePenrose_le_of_norm_mul_lt A B hA hB hinjA hE
  have : CompleteSpace B.range := hB.completeSpace_coe
  have hC_nn : 0 ≤ Real.sqrt 2 * ‖A.moorePenrose hA‖ ^ 2 * ‖B - A‖ / δ := by positivity
  refine opNorm_le_bound _ hC_nn fun y ↦ ?_
  let y₁ : H₂ := B.range.starProjection y
  let y₂ : H₂ := B.rangeᗮ.starProjection y
  have hy_split : y₁ + y₂ = y := B.range.starProjection_add_starProjection_orthogonal y
  have hy_orth : ⟪y₁, y₂⟫_𝕜 = 0 :=
    (Submodule.mem_orthogonal B.range y₂).mp (B.rangeᗮ.starProjection_apply_mem y) y₁
      (B.range.starProjection_apply_mem y)
  have hy_pyth : ‖y‖ ^ 2 = ‖y₁‖ ^ 2 + ‖y₂‖ ^ 2 := by
    have hadd := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero y₁ y₂ hy_orth
    rw [hy_split] at hadd
    simpa only [sq] using hadd
  have hy₁_mem : y₁ ∈ B.range := B.range.starProjection_apply_mem y
  have hy₂_mem : y₂ ∈ B.rangeᗮ := B.rangeᗮ.starProjection_apply_mem y
  have hpart1 : ‖(B.moorePenrose hB - A.moorePenrose hA) y₁‖ ≤
      (‖A.moorePenrose hA‖ ^ 2 * ‖B - A‖ / δ) * ‖y₁‖ := by
    have hBy₁ : B (B.moorePenrose hB y₁) = y₁ := B.apply_moorePenrose_of_mem_range hB hy₁_mem
    have hid1 : (B.moorePenrose hB - A.moorePenrose hA) y₁ =
        -(A.moorePenrose hA ((B - A) (B.moorePenrose hB y₁))) := by
      rw [sub_apply]
      calc
        B.moorePenrose hB y₁ - A.moorePenrose hA y₁
            = A.moorePenrose hA (A (B.moorePenrose hB y₁)) -
                A.moorePenrose hA (B (B.moorePenrose hB y₁)) := by
          rw [moorePenrose_apply_self A hA hinjA, hBy₁]
        _ = -(A.moorePenrose hA (B (B.moorePenrose hB y₁) - A (B.moorePenrose hB y₁))) := by
          rw [map_sub, neg_sub]
        _ = -(A.moorePenrose hA ((B - A) (B.moorePenrose hB y₁))) := by
          simp only [sub_apply]
    calc
      ‖(B.moorePenrose hB - A.moorePenrose hA) y₁‖
          = ‖A.moorePenrose hA ((B - A) (B.moorePenrose hB y₁))‖ := by rw [hid1, norm_neg]
      _ ≤ ‖A.moorePenrose hA‖ * ‖(B - A) (B.moorePenrose hB y₁)‖ := le_opNorm _ _
      _ ≤ ‖A.moorePenrose hA‖ * (‖B - A‖ * ‖B.moorePenrose hB y₁‖) := by
        gcongr; exact le_opNorm _ _
      _ ≤ ‖A.moorePenrose hA‖ * (‖B - A‖ * (‖B.moorePenrose hB‖ * ‖y₁‖)) := by
        gcongr; exact le_opNorm _ _
      _ ≤ ‖A.moorePenrose hA‖ * (‖B - A‖ * ((‖A.moorePenrose hA‖ / δ) * ‖y₁‖)) := by
        gcongr
      _ = (‖A.moorePenrose hA‖ ^ 2 * ‖B - A‖ / δ) * ‖y₁‖ := by ring
  have hpart2 : ‖(B.moorePenrose hB - A.moorePenrose hA) y₂‖ ≤
      (‖A.moorePenrose hA‖ ^ 2 * ‖B - A‖ / δ) * ‖y₂‖ := by
    have hBy₂ : B.moorePenrose hB y₂ = 0 :=
      B.moorePenrose_apply_of_mem_orthogonal_range hB hy₂_mem
    have hBadj : B.adjoint y₂ = 0 := by
      have hker : y₂ ∈ B.adjoint.ker := by simpa only [← B.orthogonal_range] using hy₂_mem
      exact LinearMap.mem_ker.mp hker
    have hAadj : A.adjoint y₂ = -((B - A).adjoint y₂) := by
      have hsub : A = B - (B - A) := (sub_sub_cancel B A).symm
      calc
        A.adjoint y₂ = (B - (B - A)).adjoint y₂ := by rw [← hsub]
        _ = B.adjoint y₂ - (B - A).adjoint y₂ := by rw [map_sub, sub_apply]
        _ = -((B - A).adjoint y₂) := by rw [hBadj, zero_sub]
    have hnorm_eq : A.moorePenrose hA y₂ =
        A.moorePenrose hA ((A.moorePenrose hA).adjoint (-((B - A).adjoint y₂))) := by
      have hfac := DFunLike.congr_fun (moorePenrose_comp_adjoint_comp_adjoint A hA) y₂
      simpa only [comp_apply, hAadj] using hfac.symm
    have hid2 : (B.moorePenrose hB - A.moorePenrose hA) y₂ =
        A.moorePenrose hA ((A.moorePenrose hA).adjoint ((B - A).adjoint y₂)) := by
      rw [sub_apply, hBy₂, zero_sub, hnorm_eq, map_neg, map_neg, neg_neg]
    have hbase : ‖A.moorePenrose hA ((A.moorePenrose hA).adjoint ((B - A).adjoint y₂))‖ ≤
        ‖A.moorePenrose hA‖ ^ 2 * ‖B - A‖ * ‖y₂‖ := by
      calc
        ‖A.moorePenrose hA ((A.moorePenrose hA).adjoint ((B - A).adjoint y₂))‖
            ≤ ‖A.moorePenrose hA‖ * ‖(A.moorePenrose hA).adjoint ((B - A).adjoint y₂)‖ :=
          le_opNorm _ _
        _ ≤ ‖A.moorePenrose hA‖ * (‖(A.moorePenrose hA).adjoint‖ * ‖(B - A).adjoint y₂‖) := by
          gcongr; exact le_opNorm _ _
        _ ≤ ‖A.moorePenrose hA‖ * (‖(A.moorePenrose hA).adjoint‖ *
              (‖(B - A).adjoint‖ * ‖y₂‖)) := by
          gcongr; exact le_opNorm _ _
        _ = ‖A.moorePenrose hA‖ ^ 2 * ‖B - A‖ * ‖y₂‖ := by
          rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
          ring
    have hdiv_le : ‖A.moorePenrose hA‖ ^ 2 * ‖B - A‖ * ‖y₂‖ ≤
        (‖A.moorePenrose hA‖ ^ 2 * ‖B - A‖ / δ) * ‖y₂‖ := by
      have hnn : 0 ≤ ‖A.moorePenrose hA‖ ^ 2 * ‖B - A‖ * ‖y₂‖ := by positivity
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ_pos]
      exact mul_le_of_le_one_right hnn hδ_le_one
    exact (congrArg norm hid2).trans_le (hbase.trans hdiv_le)
  have hsum_norm : ‖y₁‖ + ‖y₂‖ ≤ Real.sqrt 2 * ‖y‖ := by
    have hsq : (‖y₁‖ + ‖y₂‖) ^ 2 ≤ (Real.sqrt 2 * ‖y‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), hy_pyth]
      nlinarith [sq_nonneg (‖y₁‖ - ‖y₂‖)]
    exact (sq_le_sq₀ (add_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq
  calc
    ‖(B.moorePenrose hB - A.moorePenrose hA) y‖
        = ‖(B.moorePenrose hB - A.moorePenrose hA) y₁ +
            (B.moorePenrose hB - A.moorePenrose hA) y₂‖ := by
      rw [← map_add, hy_split]
    _ ≤ ‖(B.moorePenrose hB - A.moorePenrose hA) y₁‖ +
          ‖(B.moorePenrose hB - A.moorePenrose hA) y₂‖ := norm_add_le _ _
    _ ≤ (‖A.moorePenrose hA‖ ^ 2 * ‖B - A‖ / δ) * ‖y₁‖ +
          (‖A.moorePenrose hA‖ ^ 2 * ‖B - A‖ / δ) * ‖y₂‖ := add_le_add hpart1 hpart2
    _ = (‖A.moorePenrose hA‖ ^ 2 * ‖B - A‖ / δ) * (‖y₁‖ + ‖y₂‖) := by ring
    _ ≤ (‖A.moorePenrose hA‖ ^ 2 * ‖B - A‖ / δ) * (Real.sqrt 2 * ‖y‖) := by
      gcongr
    _ = (Real.sqrt 2 * ‖A.moorePenrose hA‖ ^ 2 * ‖B - A‖ / δ) * ‖y‖ := by ring

end WedinStewart

/-! ### Overdetermined real witness and boundary sharpness -/

section Witness

private noncomputable def witnessOverdeterminedA :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0, 2 * x 1, 0]
      map_add' := fun _ _ ↦ by
        ext i
        fin_cases i <;> simp [mul_add]
      map_smul' := fun c x ↦ by
        ext i
        fin_cases i <;> simp
        ring }

private noncomputable def witnessOverdeterminedB :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0, 2 * x 1, x 0 / 4]
      map_add' := fun _ _ ↦ by
        ext i
        fin_cases i <;> simp [mul_add, add_div]
      map_smul' := fun c x ↦ by
        ext i
        fin_cases i <;> simp
        · ring
        · ring }

private lemma witnessOverdeterminedA_apply (x : EuclideanSpace ℝ (Fin 2)) :
    witnessOverdeterminedA x = WithLp.toLp 2 ![x 0, 2 * x 1, 0] := rfl

private lemma witnessOverdeterminedB_apply (x : EuclideanSpace ℝ (Fin 2)) :
    witnessOverdeterminedB x = WithLp.toLp 2 ![x 0, 2 * x 1, x 0 / 4] := rfl

/-- **Overdetermined real witness**: for `A(x₀, x₁) = (x₀, 2 x₁, 0)` and
`B(x₀, x₁) = (x₀, 2 x₁, x₀ / 4)` from `EuclideanSpace ℝ (Fin 2)` to `EuclideanSpace ℝ (Fin 3)`,
`A` is injective with closed range, `‖A⁺‖ ≤ 1`, `‖B - A‖ ≤ 1 / 4`, `‖A⁺‖ * ‖B - A‖ < 1`,
`(A† ∘L A).inverse ∘L A† = A⁺`, `B` is injective with closed range, and `B` satisfies both
Wedin–Stewart perturbation bounds. -/
private theorem exists_overdetermined_perturbation_witness :
    ∃ (A B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (hA : IsClosed (A.range : Set (EuclideanSpace ℝ (Fin 3))))
      (hB : IsClosed (B.range : Set (EuclideanSpace ℝ (Fin 3)))),
      (∀ x, A x = WithLp.toLp 2 ![x 0, 2 * x 1, 0]) ∧
      (∀ x, B x = WithLp.toLp 2 ![x 0, 2 * x 1, x 0 / 4]) ∧
      Function.Injective A ∧
      ‖A.moorePenrose hA‖ ≤ 1 ∧
      ‖B - A‖ ≤ 1 / 4 ∧
      ‖A.moorePenrose hA‖ * ‖B - A‖ < 1 ∧
      (A.adjoint ∘L A).inverse ∘L A.adjoint = A.moorePenrose hA ∧
      Function.Injective B ∧
      ‖B.moorePenrose hB‖ ≤
        ‖A.moorePenrose hA‖ / (1 - ‖A.moorePenrose hA‖ * ‖B - A‖) ∧
      ‖B.moorePenrose hB - A.moorePenrose hA‖ ≤
        Real.sqrt 2 * ‖A.moorePenrose hA‖ ^ 2 * ‖B - A‖ /
          (1 - ‖A.moorePenrose hA‖ * ‖B - A‖) := by
  let A := witnessOverdeterminedA
  let B := witnessOverdeterminedB
  have hA : IsClosed (A.range : Set (EuclideanSpace ℝ (Fin 3))) :=
    Submodule.isClosed_of_finiteDimensional _
  have hnorm_lower : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ≤ ‖A x‖ := fun x ↦ by
    have hA0 : A x 0 = x 0 := rfl
    have hA1 : A x 1 = 2 * x 1 := rfl
    have hA2 : A x 2 = 0 := rfl
    have hsq : ‖x‖ ^ 2 ≤ ‖A x‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three,
        Real.norm_eq_abs, sq_abs]
      change x 0 ^ 2 + x 1 ^ 2 ≤ A x 0 ^ 2 + A x 1 ^ 2 + A x 2 ^ 2
      rw [hA0, hA1, hA2]
      nlinarith [sq_nonneg (x 1)]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hinjA : Function.Injective A := by
    refine (injective_iff_map_eq_zero A).mpr fun x hx ↦ ?_
    have hle := hnorm_lower x
    rw [hx, norm_zero] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg x))
  have hA_mp_le : ‖A.moorePenrose hA‖ ≤ 1 := by
    have : CompleteSpace A.range := hA.completeSpace_coe
    refine opNorm_le_bound _ zero_le_one fun y ↦ ?_
    rw [one_mul]
    calc
      ‖A.moorePenrose hA y‖ ≤ ‖A (A.moorePenrose hA y)‖ := hnorm_lower _
      _ = ‖A.range.starProjection y‖ := by rw [A.apply_moorePenrose_eq_starProjection hA y]
      _ ≤ ‖y‖ := A.range.norm_starProjection_apply_le y
  have hdiff_le : ‖B - A‖ ≤ 1 / 4 := by
    refine opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    have hA0 : A x 0 = x 0 := rfl
    have hA1 : A x 1 = 2 * x 1 := rfl
    have hA2 : A x 2 = 0 := rfl
    have hB0 : B x 0 = x 0 := rfl
    have hB1 : B x 1 = 2 * x 1 := rfl
    have hB2 : B x 2 = x 0 / 4 := rfl
    have hsq : ‖(B - A) x‖ ^ 2 ≤ ((1 / 4 : ℝ) * ‖x‖) ^ 2 := by
      rw [mul_pow]
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two,
        Real.norm_eq_abs, sq_abs]
      change (B x 0 - A x 0) ^ 2 + (B x 1 - A x 1) ^ 2 + (B x 2 - A x 2) ^ 2 ≤
        (1 / 4 : ℝ) ^ 2 * (x 0 ^ 2 + x 1 ^ 2)
      rw [hA0, hA1, hA2, hB0, hB1, hB2]
      nlinarith [sq_nonneg (x 1)]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg x))).mp hsq
  have hprod_lt : ‖A.moorePenrose hA‖ * ‖B - A‖ < 1 := by
    have hmul : ‖A.moorePenrose hA‖ * ‖B - A‖ ≤ 1 * (1 / 4 : ℝ) :=
      mul_le_mul hA_mp_le hdiff_le (norm_nonneg _) zero_le_one
    linarith
  obtain ⟨hinjB, hB⟩ :=
    injective_and_isClosed_range_of_norm_moorePenrose_mul_lt A B hA hinjA hprod_lt
  exact ⟨A, B, hA, hB, witnessOverdeterminedA_apply, witnessOverdeterminedB_apply, hinjA,
    hA_mp_le, hdiff_le, hprod_lt,
    inverse_adjoint_comp_comp_adjoint_eq_moorePenrose A hA hinjA, hinjB,
    norm_moorePenrose_le_of_norm_mul_lt A B hA hB hinjA hprod_lt,
    norm_moorePenrose_sub_le_of_norm_mul_lt A B hA hB hinjA hprod_lt⟩

/-- Sharpness witness on `EuclideanSpace ℝ (Fin 2)`: taking `A = 1` and `B = 0` achieves
`‖(B - A) ∘L A.moorePenrose hA‖ = 1` and `‖A.moorePenrose hA‖ * ‖B - A‖ = 1`, while `B` fails
injectivity, showing that the strict threshold `< 1` cannot be relaxed to `≤ 1`. -/
theorem exists_moorePenrose_perturbation_sharpness_finTwo :
    ∃ (A B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (hA : IsClosed (A.range : Set (EuclideanSpace ℝ (Fin 2)))),
      Function.Injective A ∧
      ‖(B - A) ∘L A.moorePenrose hA‖ = 1 ∧
      ‖A.moorePenrose hA‖ * ‖B - A‖ = 1 ∧
      ¬ Function.Injective B := by
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := 1
  let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := 0
  have hA : IsClosed (A.range : Set (EuclideanSpace ℝ (Fin 2))) :=
    Submodule.isClosed_of_finiteDimensional _
  have hA_inv : A.IsInvertible :=
    isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)))
  have hmp : A.moorePenrose hA = 1 := by
    rw [moorePenrose_eq_inverse_of_isInvertible A hA hA_inv]
    exact inverse_id
  have hnorm1 : ‖(1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ = 1 :=
    norm_id
  refine ⟨A, B, hA, Function.injective_id, ?_, ?_, ?_⟩
  · have hcomp : (B - A) ∘L A.moorePenrose hA = B - A := by
      rw [hmp]
      ext x
      simp
    rw [hcomp]
    simpa only [B, A, zero_sub, norm_neg] using hnorm1
  · rw [hmp, hnorm1, one_mul]
    simpa only [B, A, zero_sub, norm_neg] using hnorm1
  · intro hinj
    have h0 : B (EuclideanSpace.single 0 (1 : ℝ)) = B 0 := rfl
    have hne : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0 := by
      intro heq
      have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
      simp at hval
    exact hne (hinj h0)

end Witness

end PaperLib.ContinuousLinearMap
