module

public import PaperLib.RepresentationTheory.Lie.Lorentz.CentralizerWeight
public import PaperLib.RepresentationTheory.Lie.Lorentz.PrincipalLog
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Analysis.Normed.Algebra.Logarithm.Inverse

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.NormedSpace
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Local Exponential/Logarithm Diffeomorphism and Transverse Product Charts

This module develops the analytic local-chart machinery for matrix Lie algebras and specifically
for $\mathfrak{so}(n, 1; \mathbb{R})$:

1. **Uniform conjugation-invariant principal logarithm and local exponential-logarithm inverse**:
   - Via the Jordan–Chevalley principal matrix logarithm
     `PaperLib.LieAlgebra.principalRealMatrixLog`, there is a uniform constant $\delta = \pi > 0$
     independent of $g \in \mathrm{SO}(n, 1; \mathbb{R})$ (requiring no norm bound on $g$ or
     $g^{-1}$, so it applies to unbounded unipotent conjugators $g = u^s$) such that for all
     $v \in \mathfrak{so}(n, 1; \mathbb{R})$ with $\|v\| < \delta$,
     $\mathrm{Log}(g \exp(v) g^{-1}) = g v g^{-1}$, while $\mathrm{Log}$ agrees with the local
     power-series logarithm `NormedSpace.log` on the open unit ball $\|A - 1\| < 1$.
   - On `Matrix m m ℝ` (equipped with the `L∞` operator norm `Matrix.Norms.Operator`),
     `NormedSpace.exp` has strict Fréchet derivative `ContinuousLinearMap.id` at `0`, hence
     restricts via `HasStrictFDerivAt.toOpenPartialHomeomorph` to an `OpenPartialHomeomorph`
     around `0` onto an open neighborhood of `1`, agreeing with `NormedSpace.log` near `1`.
2. **Transverse subspace product chart**:
   - Given a direct-sum decomposition `IsCompl A B` of closed complementary subspaces of a
     complete normed real algebra `E`, the multiplication map `expMulExp : A × B → E`,
     `(α, β) ↦ exp α * exp β`, has strict Fréchet derivative `(dα, dβ) ↦ dα + dβ` at `(0, 0)`,
     which is a continuous linear equivalence `A × B ≃L[ℝ] E`.
   - By `HasStrictFDerivAt.toOpenPartialHomeomorph`, `expMulExp` restricts to a local
     `OpenPartialHomeomorph` around `(0, 0)` onto an open neighborhood of `1` in `E`, with
     two-sided Lipschitz comparison
     `c₁ * (‖α‖ + ‖β‖) ≤ ‖exp α * exp β - 1‖ ≤ c₂ * (‖α‖ + ‖β‖)` near `(0, 0)`.
   - Specialized to $\mathfrak{so}(d + 2, 1; \mathbb{R}) = \mathfrak{sl}_2(\mathbb{R}) \oplus
     V^\perp$: every matrix in $\mathrm{SO}(d + 2, 1; \mathbb{R})$ sufficiently close to $I$
     factors as $\exp(\alpha) \exp(\beta)$ with small $\alpha \in \mathfrak{sl}_2$ and
     $\beta \in V^\perp$.

## Main definitions

- `PaperLib.LieAlgebra.expMulExp`: the multiplication map `(α, β) ↦ exp α * exp β` on a product
  of two submodules `A × B` of a real Banach algebra `E`.
- `PaperLib.LieAlgebra.submoduleAddCLM`, `PaperLib.LieAlgebra.submoduleAddCLE`: continuous linear
  addition map and equivalence `A × B ≃L[ℝ] E` for complementary closed subspaces `IsCompl A B`.
- `PaperLib.LieAlgebra.expMulExpPartialHomeomorph`: `OpenPartialHomeomorph` realizing
  `(α, β) ↦ exp α * exp β` as a local homeomorphism near `(0, 0)` for complementary closed
  subspaces `IsCompl A B` of a complete normed real algebra.
- `PaperLib.LieAlgebra.lorentzAmbientExpPartialHomeomorph`: `OpenPartialHomeomorph` of
  `NormedSpace.exp` around `0` on `Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ`.

## Main results

- `PaperLib.LieAlgebra.hasStrictFDerivAt_expMulExp_zero`: the strict Fréchet derivative of
  `(α, β) ↦ exp α * exp β` at `(0, 0)` is `(dα, dβ) ↦ dα + dβ`.
- `PaperLib.LieAlgebra.exists_lipschitz_expMulExp_bounds`: two-sided quantitative norm equivalence
  `c₁ * (‖α‖ + ‖β‖) ≤ ‖exp α * exp β - 1‖ ≤ c₂ * (‖α‖ + ‖β‖)` on a neighborhood of `(0, 0)`.
- `PaperLib.LieAlgebra.principalRealMatrixLog_lorentzConj_exp_of_norm_lt_pi`,
  `PaperLib.LieAlgebra.exists_pos_principalRealMatrixLog_lorentzConj_exp_eq`: uniform
  conjugation-invariant logarithm inversion on $\mathrm{SO}(n, 1; \mathbb{R})$ with $\delta = \pi$
  independent of the conjugating element $g \in \mathrm{SO}(n, 1; \mathbb{R})$.
- `PaperLib.LieAlgebra.log_conj_exp_eq_of_unit`, `PaperLib.LieAlgebra.exists_pos_log_conj_exp_eq`:
  local power-series logarithm conjugation equivariance on norm-bounded sets of conjugators.
- `PaperLib.LieAlgebra.log_mem_lorentzLieAlgebra_of_mem_lorentzGroup`,
  `PaperLib.LieAlgebra.exists_lorentz_sl2_complement_factorization`: local factorization
  `g = exp α * exp β` ($\alpha \in \mathfrak{sl}_2$, $\beta \in V^\perp$) near the identity in
  $\mathrm{SO}(d + 2, 1; \mathbb{R})$ with quantitative norm control.

## References

- A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics, vol. 140,
  Birkhäuser, Boston, 2002. ISBN: 9780817642594.
- B. C. Hall, *Lie Groups, Lie Algebras, and Representations: An Elementary Introduction*, 2nd ed.,
  Graduate Texts in Mathematics, vol. 222, Springer, Cham, 2015. DOI: 10.1007/978-3-319-13467-3.
- N. J. Higham, *Functions of Matrices: Theory and Computation*, SIAM, 2008.
  DOI: 10.1137/1.9780898717778.
-/

public section

open Filter Matrix Metric NormedSpace Set Topology

namespace PaperLib.LieAlgebra

/-! ### 1. General Banach-algebra exponential-product local diffeomorphism -/

section BanachExpProduct

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]

attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-- The multiplication map `(α, β) ↦ exp α * exp β` on a product of two submodules `A × B`
of a real Banach algebra `E`. -/
noncomputable def expMulExp (A B : Submodule ℝ E) (p : A × B) : E :=
  NormedSpace.exp (p.1 : E) * NormedSpace.exp (p.2 : E)

/-- Definitional unfolding of `PaperLib.LieAlgebra.expMulExp`. -/
theorem expMulExp_def (A B : Submodule ℝ E) (p : A × B) :
    expMulExp A B p = NormedSpace.exp (p.1 : E) * NormedSpace.exp (p.2 : E) := by
  rw [expMulExp]

@[simp, grind =]
theorem expMulExp_apply (A B : Submodule ℝ E) (p : A × B) :
    expMulExp A B p = NormedSpace.exp (p.1 : E) * NormedSpace.exp (p.2 : E) := by
  rw [expMulExp]

theorem expMulExp_zero (A B : Submodule ℝ E) : expMulExp A B 0 = 1 := by
  simp [expMulExp]

/-- Continuous linear map `(dα, dβ) ↦ (dα : E) + (dβ : E)` from `A × B` to `E`. -/
noncomputable def submoduleAddCLM (A B : Submodule ℝ E) : (A × B) →L[ℝ] E :=
  A.subtypeL.comp (ContinuousLinearMap.fst ℝ A B) +
    B.subtypeL.comp (ContinuousLinearMap.snd ℝ A B)

@[simp, grind =]
theorem submoduleAddCLM_apply (A B : Submodule ℝ E) (p : A × B) :
    submoduleAddCLM A B p = (p.1 : E) + (p.2 : E) := by
  rw [submoduleAddCLM]; rfl

variable [CompleteSpace E]

/-- Strict Fréchet derivative of `expMulExp A B` at `(0, 0)` is the addition map
`(dα, dβ) ↦ dα + dβ`. -/
theorem hasStrictFDerivAt_expMulExp_zero (A B : Submodule ℝ E) :
    HasStrictFDerivAt (expMulExp A B) (submoduleAddCLM A B) (0 : A × B) := by
  have hexp0 : HasStrictFDerivAt (NormedSpace.exp : E → E) (ContinuousLinearMap.id ℝ E) 0 := by
    simpa [TauCeti.expFDeriv_zero, ContinuousLinearMap.one_def] using
      TauCeti.hasStrictFDerivAt_exp (𝕂 := ℝ) (0 : E)
  have h1 : HasStrictFDerivAt (fun p : A × B ↦ NormedSpace.exp (p.1 : E))
      (A.subtypeL.comp (ContinuousLinearMap.fst ℝ A B)) (0 : A × B) := by
    have hlin : HasStrictFDerivAt (fun p : A × B ↦ (p.1 : E))
        (A.subtypeL.comp (ContinuousLinearMap.fst ℝ A B)) (0 : A × B) :=
      (A.subtypeL.comp (ContinuousLinearMap.fst ℝ A B)).hasStrictFDerivAt
    simpa using hexp0.comp (0 : A × B) hlin
  have h2 : HasStrictFDerivAt (fun p : A × B ↦ NormedSpace.exp (p.2 : E))
      (B.subtypeL.comp (ContinuousLinearMap.snd ℝ A B)) (0 : A × B) := by
    have hlin : HasStrictFDerivAt (fun p : A × B ↦ (p.2 : E))
        (B.subtypeL.comp (ContinuousLinearMap.snd ℝ A B)) (0 : A × B) :=
      (B.subtypeL.comp (ContinuousLinearMap.snd ℝ A B)).hasStrictFDerivAt
    simpa using hexp0.comp (0 : A × B) hlin
  have hmul := h1.mul' h2
  refine hmul.congr_fderiv ?_
  ext p <;>
    simp [submoduleAddCLM, Prod.fst_zero, Prod.snd_zero, ZeroMemClass.coe_zero,
      NormedSpace.exp_zero]

/-- For closed complementary subspaces `A` and `B` of a Banach space `E`, `submoduleAddCLM A B`
is a continuous linear equivalence `A × B ≃L[ℝ] E`. -/
noncomputable def submoduleAddCLE {A B : Submodule ℝ E}
    (hA : IsClosed (A : Set E)) (hB : IsClosed (B : Set E)) (hAB : IsCompl A B) :
    (A × B) ≃L[ℝ] E := by
  have : CompleteSpace A := hA.completeSpace_coe
  have : CompleteSpace B := hB.completeSpace_coe
  refine ContinuousLinearEquiv.ofBijective (submoduleAddCLM A B) ?_ ?_
  · rw [Submodule.eq_bot_iff]
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ hker
    have hab : a + b = 0 := hker
    have ha_eq : a = -b := eq_neg_of_add_eq_zero_left hab
    have ha_mem : a ∈ A ⊓ B := ⟨ha, ha_eq ▸ B.neg_mem hb⟩
    rw [hAB.inf_eq_bot, Submodule.mem_bot] at ha_mem
    have hb_mem : b = 0 := by rw [ha_mem, zero_add] at hab; exact hab
    exact Prod.ext (Subtype.ext ha_mem) (Subtype.ext hb_mem)
  · rw [Submodule.eq_top_iff']
    intro x
    have hx : x ∈ A ⊔ B := by rw [hAB.sup_eq_top]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩

@[simp, grind =]
theorem submoduleAddCLE_apply {A B : Submodule ℝ E}
    (hA : IsClosed (A : Set E)) (hB : IsClosed (B : Set E)) (hAB : IsCompl A B) (p : A × B) :
    submoduleAddCLE hA hB hAB p = (p.1 : E) + (p.2 : E) := by
  rw [submoduleAddCLE]; rfl

/-- Inverse-function-theorem local homeomorphism for `(α, β) ↦ exp α * exp β` near `(0, 0)`
on closed complementary subspaces `A, B` of a real Banach algebra `E`. -/
noncomputable def expMulExpPartialHomeomorph {A B : Submodule ℝ E}
    (hA : IsClosed (A : Set E)) (hB : IsClosed (B : Set E)) (hAB : IsCompl A B) :
    OpenPartialHomeomorph (A × B) E :=
  let _ : CompleteSpace A := hA.completeSpace_coe
  let _ : CompleteSpace B := hB.completeSpace_coe
  (hasStrictFDerivAt_expMulExp_zero A B).toOpenPartialHomeomorph (expMulExp A B)
    (f' := submoduleAddCLE hA hB hAB)

/-- The local exponential-product chart agrees with `expMulExp` everywhere. -/
@[simp, grind =]
theorem expMulExpPartialHomeomorph_apply {A B : Submodule ℝ E}
    (hA : IsClosed (A : Set E)) (hB : IsClosed (B : Set E)) (hAB : IsCompl A B) (p : A × B) :
    expMulExpPartialHomeomorph hA hB hAB p = expMulExp A B p := by
  rw [expMulExpPartialHomeomorph]; rfl

/-- `(0, 0)` lies in the source of `expMulExpPartialHomeomorph`. -/
theorem zero_mem_expMulExpPartialHomeomorph_source {A B : Submodule ℝ E}
    (hA : IsClosed (A : Set E)) (hB : IsClosed (B : Set E)) (hAB : IsCompl A B) :
    (0 : A × B) ∈ (expMulExpPartialHomeomorph hA hB hAB).source :=
  HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source (hasStrictFDerivAt_expMulExp_zero A B)

/-- `1` lies in the target of `expMulExpPartialHomeomorph`. -/
theorem one_mem_expMulExpPartialHomeomorph_target {A B : Submodule ℝ E}
    (hA : IsClosed (A : Set E)) (hB : IsClosed (B : Set E)) (hAB : IsCompl A B) :
    (1 : E) ∈ (expMulExpPartialHomeomorph hA hB hAB).target := by
  have h := (expMulExpPartialHomeomorph hA hB hAB).map_source
    (zero_mem_expMulExpPartialHomeomorph_source hA hB hAB)
  simpa [expMulExpPartialHomeomorph_apply] using h

/-- Two-sided quantitative Lipschitz comparison for `expMulExp A B` near `(0, 0)`:
there exist `δ > 0` and `0 < c₁ ≤ c₂` such that for all `(α, β)` with `‖α‖ < δ` and `‖β‖ < δ`,
`c₁ * (‖α‖ + ‖β‖) ≤ ‖exp α * exp β - 1‖ ≤ c₂ * (‖α‖ + ‖β‖)`. -/
theorem exists_lipschitz_expMulExp_bounds {A B : Submodule ℝ E}
    (hA : IsClosed (A : Set E)) (hB : IsClosed (B : Set E)) (hAB : IsCompl A B) :
    ∃ δ > 0, ∃ c₁ > 0, ∃ c₂ > 0, ∀ (α : A) (β : B),
      ‖(α : E)‖ < δ → ‖(β : E)‖ < δ →
        c₁ * (‖(α : E)‖ + ‖(β : E)‖) ≤ ‖NormedSpace.exp (α : E) * NormedSpace.exp (β : E) - 1‖ ∧
        ‖NormedSpace.exp (α : E) * NormedSpace.exp (β : E) - 1‖ ≤
          c₂ * (‖(α : E)‖ + ‖(β : E)‖) := by
  let L := submoduleAddCLE hA hB hAB
  -- Since `L` is a continuous linear equivalence, `‖L p‖` is equivalent to `‖p‖ = max ‖p.1‖ ‖p.2‖`.
  obtain ⟨K, hKpos, hK⟩ : ∃ K > 0, ∀ p : A × B, ‖p‖ ≤ K * ‖L p‖ := by
    refine ⟨‖L.symm.toContinuousLinearMap‖ + 1, by positivity, fun p ↦ ?_⟩
    have h1 : ‖p‖ = ‖L.symm (L p)‖ := by rw [L.symm_apply_apply]
    calc ‖p‖ = ‖L.symm (L p)‖ := h1
      _ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖L p‖ := L.symm.toContinuousLinearMap.le_opNorm (L p)
      _ ≤ (‖L.symm.toContinuousLinearMap‖ + 1) * ‖L p‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hfderiv : HasFDerivAt (expMulExp A B) L.toContinuousLinearMap (0 : A × B) :=
    (hasStrictFDerivAt_expMulExp_zero A B).hasFDerivAt
  have hlittle := hfderiv.isLittleO
  rw [Asymptotics.isLittleO_iff] at hlittle
  have hε_pos : (0 : ℝ) < (2 * K)⁻¹ := inv_pos.mpr (by positivity)
  have hev := hlittle hε_pos
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδpos, hδ⟩ := hev
  refine ⟨δ, hδpos, (4 * K)⁻¹, inv_pos.mpr (by positivity), 1 + (2 * K)⁻¹, by positivity,
    fun α β hα hβ ↦ ?_⟩
  let p : A × B := (α, β)
  have hp_norm : ‖p‖ = max ‖(α : E)‖ ‖(β : E)‖ := rfl
  have hp_lt : dist p 0 < δ := by
    rw [dist_zero_right, hp_norm]
    exact max_lt hα hβ
  have herr := hδ hp_lt
  rw [expMulExp_zero, expMulExp_apply, sub_zero] at herr
  change ‖NormedSpace.exp (α : E) * NormedSpace.exp (β : E) - 1 - L p‖ ≤ (2 * K)⁻¹ * ‖p‖ at herr
  have hL_lower : K⁻¹ * ‖p‖ ≤ ‖L p‖ := by
    have h1 := hK p
    have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hKpos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hKpos.ne', one_mul] at this
  have hL_upper : ‖L p‖ ≤ ‖(α : E)‖ + ‖(β : E)‖ := by
    change ‖(α : E) + (β : E)‖ ≤ _
    exact norm_add_le _ _
  have hp_sum : ‖(α : E)‖ + ‖(β : E)‖ ≤ 2 * ‖p‖ := by
    rw [hp_norm]
    linarith [le_max_left ‖(α : E)‖ ‖(β : E)‖, le_max_right ‖(α : E)‖ ‖(β : E)‖]
  have hp_le_sum : ‖p‖ ≤ ‖(α : E)‖ + ‖(β : E)‖ := by
    rw [hp_norm]
    exact max_le (by linarith [norm_nonneg (β : E)]) (by linarith [norm_nonneg (α : E)])
  constructor
  · have htri : ‖L p‖ - ‖NormedSpace.exp (α : E) * NormedSpace.exp (β : E) - 1 - L p‖ ≤
        ‖NormedSpace.exp (α : E) * NormedSpace.exp (β : E) - 1‖ := by
      have hsub := norm_sub_norm_le (L p) (NormedSpace.exp (α : E) * NormedSpace.exp (β : E) - 1)
      rw [norm_sub_rev (L p)] at hsub
      linarith
    have hhalf : (2 * K)⁻¹ * ‖p‖ ≤ ‖NormedSpace.exp (α : E) * NormedSpace.exp (β : E) - 1‖ := by
      have hK_split : K⁻¹ = (2 * K)⁻¹ + (2 * K)⁻¹ := by
        field_simp [hKpos.ne']; ring
      nlinarith
    have h4K : (4 * K)⁻¹ * (‖(α : E)‖ + ‖(β : E)‖) ≤ (2 * K)⁻¹ * ‖p‖ := by
      have h42 : (4 * K)⁻¹ * 2 = (2 * K)⁻¹ := by field_simp [hKpos.ne']; ring
      nlinarith [mul_le_mul_of_nonneg_left hp_sum
        (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 4 * K))]
    exact h4K.trans hhalf
  · have htri : ‖NormedSpace.exp (α : E) * NormedSpace.exp (β : E) - 1‖ ≤
        ‖L p‖ + ‖NormedSpace.exp (α : E) * NormedSpace.exp (β : E) - 1 - L p‖ := by
      simpa using norm_add_le (L p) (NormedSpace.exp (α : E) * NormedSpace.exp (β : E) - 1 - L p)
    nlinarith

/-- Conjugation equivariance of `NormedSpace.log` near `1`: if `log (exp w) = w` for
`w = g * v * g⁻¹` (in particular for `‖g * v * g⁻¹‖` sufficiently small), then
`log (g * exp v * g⁻¹) = g * v * g⁻¹`. -/
theorem log_conj_exp_eq_of_unit (g : Eˣ) (v : E)
    (hlog : NormedSpace.log (NormedSpace.exp ((g : E) * v * ((g⁻¹ : Eˣ) : E))) =
      (g : E) * v * ((g⁻¹ : Eˣ) : E)) :
    NormedSpace.log ((g : E) * NormedSpace.exp v * ((g⁻¹ : Eˣ) : E)) =
      (g : E) * v * ((g⁻¹ : Eˣ) : E) := by
  rw [← NormedSpace.exp_units_conj g v]
  exact hlog

/-- Uniform local logarithm inversion on any bounded set of conjugating units:
for any `M > 0`, there exists `δ > 0` such that for every unit `g : Eˣ` with `‖(g : E)‖ ≤ M`
and `‖((g⁻¹ : Eˣ) : E)‖ ≤ M` and every `v : E` with `‖v‖ < δ`,
`NormedSpace.log (g * NormedSpace.exp v * g⁻¹) = g * v * g⁻¹`. -/
theorem exists_pos_log_conj_exp_eq (M : ℝ) (hM : 0 < M) :
    ∃ δ > 0, ∀ (g : Eˣ) (v : E), ‖(g : E)‖ ≤ M → ‖((g⁻¹ : Eˣ) : E)‖ ≤ M → ‖v‖ < δ →
      NormedSpace.log ((g : E) * NormedSpace.exp v * ((g⁻¹ : Eˣ) : E)) =
        (g : E) * v * ((g⁻¹ : Eˣ) : E) := by
  have hev := NormedSpace.eventually_log_exp E
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hrpos, hr⟩ := hev
  refine ⟨r / (M * M), div_pos hrpos (mul_pos hM hM), fun g v hg hgi hv ↦ ?_⟩
  apply log_conj_exp_eq_of_unit g v
  apply hr
  rw [dist_zero_right]
  calc ‖(g : E) * v * ((g⁻¹ : Eˣ) : E)‖
      ≤ ‖(g : E) * v‖ * ‖((g⁻¹ : Eˣ) : E)‖ := norm_mul_le _ _
    _ ≤ (‖(g : E)‖ * ‖v‖) * ‖((g⁻¹ : Eˣ) : E)‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (M * ‖v‖) * M := by
        have h1 : ‖(g : E)‖ * ‖v‖ ≤ M * ‖v‖ :=
          mul_le_mul_of_nonneg_right hg (norm_nonneg _)
        exact mul_le_mul h1 hgi (norm_nonneg _) (mul_nonneg hM.le (norm_nonneg _))
    _ = M * M * ‖v‖ := by ring
    _ < M * M * (r / (M * M)) := mul_lt_mul_of_pos_left hv (mul_pos hM hM)
    _ = r := mul_div_cancel₀ r (mul_pos hM hM).ne'

end BanachExpProduct

/-! ### 2. Specialization to $\mathfrak{so}(n, 1; \mathbb{R})$ and $\mathfrak{sl}_2 \oplus
V^\perp$ -/

section LorentzLocalCharts

open scoped Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpTopologicalSpace TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Uniform conjugation-invariant principal logarithm inversion on
$\mathrm{SO}(n, 1; \mathbb{R})$**: for EVERY $g \in \mathrm{SO}(n, 1; \mathbb{R})$ (with NO norm
bound on $g$ or $g^{-1}$, including unbounded unipotent conjugators $g = u^s$) and EVERY
$v \in \mathfrak{so}(n, 1; \mathbb{R})$ with `‖v.1‖ < Real.pi`,
`principalRealMatrixLog (g.1.1 * (lorentzExp v).1.1 * (g⁻¹).1.1) = g.1.1 * v.1 * (g⁻¹).1.1`. -/
theorem principalRealMatrixLog_lorentzConj_exp_of_norm_lt_pi {n : ℕ}
    (g : lorentzGroup n ℝ) (v : lorentzLieAlgebra n ℝ) (hv : ‖v.1‖ < Real.pi) :
    principalRealMatrixLog (g.1.1 * (lorentzExp v).1.1 * (g⁻¹).1.1) =
      g.1.1 * v.1 * (g⁻¹).1.1 := by
  let u : (Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ)ˣ :=
    { val := g.1.1
      inv := (g⁻¹).1.1
      val_inv := congrArg (fun x : lorentzGroup n ℝ ↦ x.1.1) (mul_inv_cancel g)
      inv_val := congrArg (fun x : lorentzGroup n ℝ ↦ x.1.1) (inv_mul_cancel g) }
  exact principalRealMatrixLog_conj_exp_of_norm_lt_pi u hv

/-- Existential form of **uniform** conjugation-invariant principal logarithm inversion on
$\mathrm{SO}(n, 1; \mathbb{R})$: there exists $\delta > 0$ (namely $\delta = \pi$)
independent of $g$, such that for ALL $g \in \mathrm{SO}(n, 1; \mathbb{R})$ and ALL
$v \in \mathfrak{so}(n, 1; \mathbb{R})$ with `‖v.1‖ < δ`,
`principalRealMatrixLog (g.1.1 * (lorentzExp v).1.1 * (g⁻¹).1.1) = g.1.1 * v.1 * (g⁻¹).1.1`. -/
theorem exists_pos_principalRealMatrixLog_lorentzConj_exp_eq (n : ℕ) :
    ∃ δ > 0, ∀ (g : lorentzGroup n ℝ) (v : lorentzLieAlgebra n ℝ), ‖v.1‖ < δ →
      principalRealMatrixLog (g.1.1 * (lorentzExp v).1.1 * (g⁻¹).1.1) =
        g.1.1 * v.1 * (g⁻¹).1.1 :=
  ⟨Real.pi, Real.pi_pos, fun g v hv ↦
    principalRealMatrixLog_lorentzConj_exp_of_norm_lt_pi g v hv⟩

/-- The matrix exponential on `Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ` has strict Fréchet
derivative equal to the identity at `0`. -/
theorem hasStrictFDerivAt_lorentzAmbientExp_zero (n : ℕ) :
    HasStrictFDerivAt
      (NormedSpace.exp :
        Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ → Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ)
      (ContinuousLinearEquiv.refl ℝ (Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) :
        Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ →L[ℝ] Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) 0 := by
  have h := TauCeti.hasStrictFDerivAt_exp (𝕂 := ℝ)
    (0 : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ)
  rw [TauCeti.expFDeriv_zero, ContinuousLinearMap.one_def] at h
  exact h

/-- Local `OpenPartialHomeomorph` of the matrix exponential around `0` on
`Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ`. -/
noncomputable def lorentzAmbientExpPartialHomeomorph (n : ℕ) :
    OpenPartialHomeomorph
      (Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ)
      (Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) :=
  (hasStrictFDerivAt_lorentzAmbientExp_zero n).toOpenPartialHomeomorph
    NormedSpace.exp (f' := ContinuousLinearEquiv.refl ℝ _)

@[simp, grind =]
theorem lorentzAmbientExpPartialHomeomorph_apply (n : ℕ)
    (X : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) :
    lorentzAmbientExpPartialHomeomorph n X = NormedSpace.exp X := by
  rw [lorentzAmbientExpPartialHomeomorph]; rfl

private lemma eventually_lorentz_log_exp (n : ℕ) :
    ∀ᶠ X in 𝓝 (0 : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ),
      NormedSpace.log (NormedSpace.exp X) = X :=
  NormedSpace.eventually_log_exp (Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ)

private lemma eventually_lorentz_exp_log (n : ℕ) :
    ∀ᶠ A in 𝓝 (1 : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ),
      NormedSpace.exp (NormedSpace.log A) = A :=
  NormedSpace.eventually_exp_log (Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ)

/-- Every matrix $g \in \mathrm{SO}(n, 1; \mathbb{R})$ sufficiently close to $1$ has its
logarithm in $\mathfrak{so}(n, 1; \mathbb{R})$: if $\log(g) = X$ with $\exp(X) = g$ and
$\log(\exp(J_n X^{\mathsf{T}} J_n)) = J_n X^{\mathsf{T}} J_n$, then $X \in
\mathfrak{so}(n, 1; \mathbb{R})$. -/
theorem log_mem_lorentzLieAlgebra_of_mem_lorentzGroup {n : ℕ}
    (g : lorentzGroup n ℝ)
    (hexp : NormedSpace.exp (NormedSpace.log (g.1.1 : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ)) =
      g.1.1)
    (hlog_neg : NormedSpace.log (NormedSpace.exp (-NormedSpace.log (g.1.1 : Matrix _ _ ℝ))) =
      -NormedSpace.log (g.1.1 : Matrix _ _ ℝ))
    (hlog_conj : NormedSpace.log (NormedSpace.exp
        (lorentzForm n ℝ * (NormedSpace.log (g.1.1 : Matrix _ _ ℝ))ᵀ * lorentzForm n ℝ)) =
      lorentzForm n ℝ * (NormedSpace.log (g.1.1 : Matrix _ _ ℝ))ᵀ * lorentzForm n ℝ) :
    NormedSpace.log (g.1.1 : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) ∈ lorentzLieAlgebra n ℝ := by
  set X : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ := NormedSpace.log g.1.1
  rw [mem_lorentzLieAlgebra_iff_conj]
  have hunit : IsUnit (lorentzForm n ℝ) :=
    isUnit_iff_exists_inv.mpr ⟨lorentzForm n ℝ, lorentzForm_mul_self n ℝ⟩
  have hinv_J : (lorentzForm n ℝ)⁻¹ = lorentzForm n ℝ :=
    Matrix.inv_eq_right_inv (lorentzForm_mul_self n ℝ)
  have hexp_conj : NormedSpace.exp (lorentzForm n ℝ * Xᵀ * lorentzForm n ℝ) =
      lorentzForm n ℝ * g.1.1ᵀ * lorentzForm n ℝ := by
    have h1 := Matrix.exp_conj (lorentzForm n ℝ) Xᵀ hunit
    rw [hinv_J, Matrix.exp_transpose] at h1
    exact h1.trans (by congr 2; exact congrArg Matrix.transpose hexp)
  have hinv_g : lorentzForm n ℝ * g.1.1ᵀ * lorentzForm n ℝ = (g.1⁻¹).1 :=
    (mem_lorentzGroup_iff_inv n ℝ g.1).mp g.2
  have hexp_neg : NormedSpace.exp (-X) = (g.1⁻¹).1 := by
    have hmul : g.1.1 * (g.1⁻¹).1 = 1 :=
      congrArg (fun x : Matrix.SpecialLinearGroup (Fin n ⊕ Unit) ℝ ↦ x.1) (mul_inv_cancel g.1)
    calc NormedSpace.exp (-X)
        = NormedSpace.exp (-X) * (g.1.1 * (g.1⁻¹).1) := by rw [hmul, Matrix.mul_one]
      _ = (NormedSpace.exp (-X) * NormedSpace.exp X) * (g.1⁻¹).1 := by
          rw [hexp, Matrix.mul_assoc]
      _ = (g.1⁻¹).1 := by
          rw [← NormedSpace.exp_add_of_commute (Commute.neg_left rfl), neg_add_cancel,
            NormedSpace.exp_zero, Matrix.one_mul]
  rw [← hlog_conj, hexp_conj, hinv_g, ← hexp_neg, hlog_neg]

private lemma continuous_lorentzConj (n : ℕ) :
    Continuous (fun M : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ ↦
      lorentzForm n ℝ * Mᵀ * lorentzForm n ℝ) := by
  have h1 : Continuous (fun M : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ ↦ Mᵀ) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_apply i).comp (continuous_apply j)
  exact (continuous_const.fun_mul h1).fun_mul continuous_const

private noncomputable def lorentzSkewProj (n : ℕ) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ →L[ℝ] lorentzLieAlgebra n ℝ where
  toFun M :=
    ⟨((2 : ℝ)⁻¹) • (M - lorentzForm n ℝ * Mᵀ * lorentzForm n ℝ), by
      rw [mem_lorentzLieAlgebra_iff_conj, Matrix.transpose_smul, Matrix.transpose_sub,
        Matrix.transpose_mul, Matrix.transpose_mul, lorentzForm_transpose,
        Matrix.transpose_transpose, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
        Matrix.sub_mul, ← Matrix.mul_assoc (lorentzForm n ℝ) (lorentzForm n ℝ),
        lorentzForm_mul_self, Matrix.one_mul, Matrix.mul_assoc M,
        lorentzForm_mul_self, Matrix.mul_one, ← smul_neg, neg_sub]⟩
  map_add' M N := by
    apply Subtype.ext
    change ((2 : ℝ)⁻¹) • ((M + N) - lorentzForm n ℝ * (M + N)ᵀ * lorentzForm n ℝ) =
      ((2 : ℝ)⁻¹) • (M - lorentzForm n ℝ * Mᵀ * lorentzForm n ℝ) +
      ((2 : ℝ)⁻¹) • (N - lorentzForm n ℝ * Nᵀ * lorentzForm n ℝ)
    rw [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul, ← smul_add]
    congr 1
    abel
  map_smul' r M := by
    apply Subtype.ext
    change ((2 : ℝ)⁻¹) • ((r • M) - lorentzForm n ℝ * (r • M)ᵀ * lorentzForm n ℝ) =
      r • (((2 : ℝ)⁻¹) • (M - lorentzForm n ℝ * Mᵀ * lorentzForm n ℝ))
    rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_comm]
  cont := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_id.fun_sub (continuous_lorentzConj n)).const_smul ((2 : ℝ)⁻¹)

private lemma lorentzSkewProj_apply_mem {n : ℕ} (X : lorentzLieAlgebra n ℝ) :
    lorentzSkewProj n (X : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) = X := by
  ext x y
  have hX := (mem_lorentzLieAlgebra_iff_conj n ℝ X.1).mp X.2
  change (((2 : ℝ)⁻¹) • (X.1 - lorentzForm n ℝ * X.1ᵀ * lorentzForm n ℝ)) x y = X.1 x y
  rw [hX, sub_neg_eq_add, ← two_smul ℝ, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

private noncomputable def lorentzSl2ComplementLogMap (d : ℕ)
    (p : (lorentzSl2Subalgebra d ℝ).toSubmodule × lorentzSl2Complement d ℝ) :
    lorentzLieAlgebra (d + 2) ℝ :=
  lorentzSkewProj (d + 2) (NormedSpace.log
    (NormedSpace.exp (p.1.1 : Matrix (Fin (d + 2) ⊕ Unit) (Fin (d + 2) ⊕ Unit) ℝ) *
      NormedSpace.exp (p.2.1 : Matrix (Fin (d + 2) ⊕ Unit) (Fin (d + 2) ⊕ Unit) ℝ)))

private theorem hasStrictFDerivAt_lorentzSl2ComplementLogMap (d : ℕ) :
    HasStrictFDerivAt (lorentzSl2ComplementLogMap d)
      ((lorentzSl2Subalgebra d ℝ).toSubmodule.subtypeL.comp
          (ContinuousLinearMap.fst ℝ (lorentzSl2Subalgebra d ℝ).toSubmodule
            (lorentzSl2Complement d ℝ)) +
        (lorentzSl2Complement d ℝ).subtypeL.comp
          (ContinuousLinearMap.snd ℝ (lorentzSl2Subalgebra d ℝ).toSubmodule
            (lorentzSl2Complement d ℝ)))
      0 := by
  let E := Matrix (Fin (d + 2) ⊕ Unit) (Fin (d + 2) ⊕ Unit) ℝ
  let gSub : Submodule ℝ E := (lorentzLieAlgebra (d + 2) ℝ).toSubmodule
  let A : Submodule ℝ (lorentzLieAlgebra (d + 2) ℝ) := (lorentzSl2Subalgebra d ℝ).toSubmodule
  let B : Submodule ℝ (lorentzLieAlgebra (d + 2) ℝ) := lorentzSl2Complement d ℝ
  have hlog_deriv : HasStrictFDerivAt (NormedSpace.log : E → E)
      (ContinuousLinearMap.id ℝ E) (1 : E) := by
    have hps := (NormedSpace.log_hasFPowerSeriesOnBall ℝ E).hasFPowerSeriesAt
    refine hps.hasStrictFDerivAt.congr_fderiv ?_
    ext v
    simp [continuousMultilinearCurryFin1_apply, NormedSpace.logSeries_apply]
  have hprod_deriv : HasStrictFDerivAt
      (fun p : A × B ↦ NormedSpace.exp (p.1.1 : E) * NormedSpace.exp (p.2.1 : E))
      ((gSub.subtypeL.comp A.subtypeL).comp (ContinuousLinearMap.fst ℝ A B) +
        (gSub.subtypeL.comp B.subtypeL).comp (ContinuousLinearMap.snd ℝ A B)) (0 : A × B) := by
    have hexp0 : HasStrictFDerivAt (NormedSpace.exp : E → E) (ContinuousLinearMap.id ℝ E) 0 := by
      have h := TauCeti.hasStrictFDerivAt_exp (𝕂 := ℝ) (0 : E)
      rw [TauCeti.expFDeriv_zero, ContinuousLinearMap.one_def] at h
      exact h
    have h1 := hexp0.comp (0 : A × B)
      ((gSub.subtypeL.comp A.subtypeL).comp (ContinuousLinearMap.fst ℝ A B)).hasStrictFDerivAt
    have h2 := hexp0.comp (0 : A × B)
      ((gSub.subtypeL.comp B.subtypeL).comp (ContinuousLinearMap.snd ℝ A B)).hasStrictFDerivAt
    refine (h1.mul' h2).congr_fderiv ?_
    ext p <;>
      simp [Prod.fst_zero, Prod.snd_zero, ZeroMemClass.coe_zero, NormedSpace.exp_zero]
  have hprod0 : NormedSpace.exp ((0 : A × B).1.1 : E) * NormedSpace.exp ((0 : A × B).2.1 : E) =
      (1 : E) := by simp [NormedSpace.exp_zero]
  have hlog_at : HasStrictFDerivAt (NormedSpace.log : E → E) (ContinuousLinearMap.id ℝ E)
      (NormedSpace.exp ((0 : A × B).1.1 : E) * NormedSpace.exp ((0 : A × B).2.1 : E)) :=
    hprod0.symm ▸ hlog_deriv
  have hcomp := (lorentzSkewProj (d + 2)).hasStrictFDerivAt.comp (0 : A × B)
    (hlog_at.comp (0 : A × B) hprod_deriv)
  refine hcomp.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro p
  change lorentzSkewProj (d + 2) ((p.1.1 : E) + (p.2.1 : E)) = p.1.1 + p.2.1
  exact lorentzSkewProj_apply_mem (p.1.1 + p.2.1)

private noncomputable def lorentzSl2ComplementLogChart (d : ℕ) :
    OpenPartialHomeomorph
      ((lorentzSl2Subalgebra d ℝ).toSubmodule × lorentzSl2Complement d ℝ)
      (lorentzLieAlgebra (d + 2) ℝ) := by
  let gSub : Submodule ℝ (Matrix (Fin (d + 2) ⊕ Unit) (Fin (d + 2) ⊕ Unit) ℝ) :=
    (lorentzLieAlgebra (d + 2) ℝ).toSubmodule
  let A : Submodule ℝ (lorentzLieAlgebra (d + 2) ℝ) := (lorentzSl2Subalgebra d ℝ).toSubmodule
  let B : Submodule ℝ (lorentzLieAlgebra (d + 2) ℝ) := lorentzSl2Complement d ℝ
  have hA_closed : IsClosed (A : Set (lorentzLieAlgebra (d + 2) ℝ)) :=
    Submodule.isClosed_of_finiteDimensional A
  have hB_closed : IsClosed (B : Set (lorentzLieAlgebra (d + 2) ℝ)) :=
    Submodule.isClosed_of_finiteDimensional B
  have hAB := isCompl_lorentzSl2_complement d ℝ
  have : CompleteSpace (lorentzLieAlgebra (d + 2) ℝ) :=
    (Submodule.isClosed_of_finiteDimensional gSub).completeSpace_coe
  have : CompleteSpace A := hA_closed.completeSpace_coe
  have : CompleteSpace B := hB_closed.completeSpace_coe
  let L_AB : (A × B) ≃L[ℝ] lorentzLieAlgebra (d + 2) ℝ :=
    ContinuousLinearEquiv.ofBijective
      (A.subtypeL.comp (ContinuousLinearMap.fst ℝ A B) +
        B.subtypeL.comp (ContinuousLinearMap.snd ℝ A B))
      (by
        rw [Submodule.eq_bot_iff]
        rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ hker
        have hab : a + b = 0 := hker
        have ha_mem : a ∈ A ⊓ B := ⟨ha, (eq_neg_of_add_eq_zero_left hab) ▸ B.neg_mem hb⟩
        rw [hAB.inf_eq_bot, Submodule.mem_bot] at ha_mem
        have hb_mem : b = 0 := by rw [ha_mem, zero_add] at hab; exact hab
        exact Prod.ext (Subtype.ext ha_mem) (Subtype.ext hb_mem))
      (by
        rw [Submodule.eq_top_iff']
        intro X
        have hX : X ∈ A ⊔ B := by rw [hAB.sup_eq_top]; trivial
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hX
        exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩)
  exact (hasStrictFDerivAt_lorentzSl2ComplementLogMap d).toOpenPartialHomeomorph
    (lorentzSl2ComplementLogMap d) (f' := L_AB)

/-- Local $\mathrm{SO}(2, 1) \cdot \exp(V^\perp)$ factorization near the identity in
$\mathrm{SO}(d + 2, 1; \mathbb{R})$:
for every $\varepsilon > 0$, there exists $\delta > 0$ such that every $g \in \mathrm{SO}(d + 2, 1;
\mathbb{R})$ with `‖g.1.1 - 1‖ < δ` factors as `g = lorentzExp α * lorentzExp β` with
`α ∈ lorentzSl2Subalgebra d ℝ`, `β ∈ lorentzSl2Complement d ℝ`, `‖(α : Matrix _ _ ℝ)‖ < ε`,
and `‖(β : Matrix _ _ ℝ)‖ < ε`. -/
theorem exists_lorentz_sl2_complement_factorization (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ g : lorentzGroup (d + 2) ℝ,
      ‖(g.1.1 : Matrix (Fin (d + 2) ⊕ Unit) (Fin (d + 2) ⊕ Unit) ℝ) - 1‖ < δ →
        ∃ (α β : lorentzLieAlgebra (d + 2) ℝ),
          α ∈ lorentzSl2Subalgebra d ℝ ∧ β ∈ lorentzSl2Complement d ℝ ∧
          ‖(α.1 : Matrix (Fin (d + 2) ⊕ Unit) (Fin (d + 2) ⊕ Unit) ℝ)‖ < ε ∧
          ‖(β.1 : Matrix (Fin (d + 2) ⊕ Unit) (Fin (d + 2) ⊕ Unit) ℝ)‖ < ε ∧
          g = lorentzExp α * lorentzExp β := by
  let E := Matrix (Fin (d + 2) ⊕ Unit) (Fin (d + 2) ⊕ Unit) ℝ
  let A : Submodule ℝ (lorentzLieAlgebra (d + 2) ℝ) := (lorentzSl2Subalgebra d ℝ).toSubmodule
  let B : Submodule ℝ (lorentzLieAlgebra (d + 2) ℝ) := lorentzSl2Complement d ℝ
  let skewProj : E →L[ℝ] lorentzLieAlgebra (d + 2) ℝ := lorentzSkewProj (d + 2)
  let eΦ := lorentzSl2ComplementLogChart d
  have hΦ0 : lorentzSl2ComplementLogMap d 0 = 0 := by
    simp [lorentzSl2ComplementLogMap, NormedSpace.exp_zero, NormedSpace.log_one]
  have h0_src : (0 : A × B) ∈ eΦ.source :=
    HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source
      (hasStrictFDerivAt_lorentzSl2ComplementLogMap d)
  have h0_tgt : (0 : lorentzLieAlgebra (d + 2) ℝ) ∈ eΦ.target := by
    have hmap := eΦ.map_source h0_src
    have he0 : eΦ 0 = 0 := hΦ0
    rwa [he0] at hmap
  have hsymm_0 : eΦ.symm 0 = 0 := by
    have he0 : eΦ 0 = 0 := hΦ0
    rw [← he0]
    exact eΦ.left_inv h0_src
  have hlog_mem_ev : ∀ᶠ p : A × B in 𝓝 (0 : A × B),
      ‖(p.1.1 : E)‖ < ε ∧ ‖(p.2.1 : E)‖ < ε ∧
      NormedSpace.exp (NormedSpace.log
        (NormedSpace.exp (p.1.1 : E) * NormedSpace.exp (p.2.1 : E))) =
        NormedSpace.exp (p.1.1 : E) * NormedSpace.exp (p.2.1 : E) ∧
      NormedSpace.log (NormedSpace.exp (p.1.1 : E) * NormedSpace.exp (p.2.1 : E)) ∈
        lorentzLieAlgebra (d + 2) ℝ := by
    have hcont_prod : Continuous
        (fun p : A × B ↦ NormedSpace.exp (p.1.1 : E) * NormedSpace.exp (p.2.1 : E)) := by
      have h1 : Continuous (fun p : A × B ↦ (p.1.1 : E)) :=
        continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)
      have h2 : Continuous (fun p : A × B ↦ (p.2.1 : E)) :=
        continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
      exact (NormedSpace.exp_continuous.comp h1).fun_mul (NormedSpace.exp_continuous.comp h2)
    have hprod_tendsto : Tendsto
        (fun p : A × B ↦ NormedSpace.exp (p.1.1 : E) * NormedSpace.exp (p.2.1 : E))
        (𝓝 0) (𝓝 1) := by
      simpa [NormedSpace.exp_zero] using (hcont_prod.continuousAt (x := (0 : A × B))).tendsto
    have hlog_tendsto : Tendsto
        (fun p : A × B ↦ NormedSpace.log
          (NormedSpace.exp (p.1.1 : E) * NormedSpace.exp (p.2.1 : E)))
        (𝓝 0) (𝓝 0) := by
      have h1 : Tendsto (NormedSpace.log : E → E) (𝓝 1) (𝓝 0) := by
        simpa [NormedSpace.log_one] using
          (NormedSpace.analyticAt_log_one ℝ E).continuousAt.tendsto
      exact h1.comp hprod_tendsto
    have hev1 : ∀ᶠ p : A × B in 𝓝 0, ‖(p.1.1 : E)‖ < ε := by
      filter_upwards [Metric.ball_mem_nhds (0 : A × B) hε] with p hp
      rw [Metric.mem_ball, dist_zero_right] at hp
      exact lt_of_le_of_lt (le_max_left _ _) hp
    have hev2 : ∀ᶠ p : A × B in 𝓝 0, ‖(p.2.1 : E)‖ < ε := by
      filter_upwards [Metric.ball_mem_nhds (0 : A × B) hε] with p hp
      rw [Metric.mem_ball, dist_zero_right] at hp
      exact lt_of_le_of_lt (le_max_right _ _) hp
    have hev3 : ∀ᶠ p : A × B in 𝓝 0,
        NormedSpace.exp (NormedSpace.log
          (NormedSpace.exp (p.1.1 : E) * NormedSpace.exp (p.2.1 : E))) =
          NormedSpace.exp (p.1.1 : E) * NormedSpace.exp (p.2.1 : E) :=
      hprod_tendsto.eventually (eventually_lorentz_exp_log (d + 2))
    have hev_neg : ∀ᶠ p : A × B in 𝓝 0,
        NormedSpace.log (NormedSpace.exp
          (-NormedSpace.log (NormedSpace.exp (p.1.1 : E) * NormedSpace.exp (p.2.1 : E)))) =
          -NormedSpace.log (NormedSpace.exp (p.1.1 : E) * NormedSpace.exp (p.2.1 : E)) := by
      have hneg_t : Tendsto (fun p : A × B ↦
          -NormedSpace.log (NormedSpace.exp (p.1.1 : E) * NormedSpace.exp (p.2.1 : E)))
          (𝓝 0) (𝓝 0) := by simpa using hlog_tendsto.neg
      exact hneg_t.eventually (eventually_lorentz_log_exp (d + 2))
    have hev_conj : ∀ᶠ p : A × B in 𝓝 0,
        NormedSpace.log (NormedSpace.exp
          (lorentzForm (d + 2) ℝ *
            (NormedSpace.log (NormedSpace.exp (p.1.1 : E) * NormedSpace.exp (p.2.1 : E)))ᵀ *
            lorentzForm (d + 2) ℝ)) =
          lorentzForm (d + 2) ℝ *
            (NormedSpace.log (NormedSpace.exp (p.1.1 : E) * NormedSpace.exp (p.2.1 : E)))ᵀ *
            lorentzForm (d + 2) ℝ := by
      have htr := continuous_lorentzConj (d + 2)
      have hconj_t : Tendsto (fun p : A × B ↦
          lorentzForm (d + 2) ℝ *
            (NormedSpace.log (NormedSpace.exp (p.1.1 : E) * NormedSpace.exp (p.2.1 : E)))ᵀ *
            lorentzForm (d + 2) ℝ) (𝓝 0) (𝓝 0) := by
        simpa [Function.comp_def] using (htr.continuousAt (x := 0)).tendsto.comp hlog_tendsto
      exact hconj_t.eventually (eventually_lorentz_log_exp (d + 2))
    filter_upwards [hev1, hev2, hev3, hev_neg, hev_conj] with p h1 h2 h3 h4 h5
    refine ⟨h1, h2, h3, ?_⟩
    exact log_mem_lorentzLieAlgebra_of_mem_lorentzGroup
      (lorentzExp p.1.1 * lorentzExp p.2.1) h3 h4 h5
  have hsymm_cont : ContinuousAt eΦ.symm 0 := eΦ.continuousAt_symm h0_tgt
  have hev_X : ∀ᶠ X : lorentzLieAlgebra (d + 2) ℝ in 𝓝 0,
      X ∈ eΦ.target ∧
      ‖((eΦ.symm X).1.1 : E)‖ < ε ∧ ‖((eΦ.symm X).2.1 : E)‖ < ε ∧
      NormedSpace.exp (NormedSpace.log
        (NormedSpace.exp ((eΦ.symm X).1.1 : E) * NormedSpace.exp ((eΦ.symm X).2.1 : E))) =
        NormedSpace.exp ((eΦ.symm X).1.1 : E) * NormedSpace.exp ((eΦ.symm X).2.1 : E) ∧
      NormedSpace.log (NormedSpace.exp ((eΦ.symm X).1.1 : E) *
        NormedSpace.exp ((eΦ.symm X).2.1 : E)) ∈ lorentzLieAlgebra (d + 2) ℝ := by
    have htgt : eΦ.target ∈ 𝓝 (0 : lorentzLieAlgebra (d + 2) ℝ) :=
      eΦ.open_target.mem_nhds h0_tgt
    have hpull := (hsymm_0 ▸ hsymm_cont.tendsto).eventually hlog_mem_ev
    filter_upwards [htgt, hpull] with X hXt hp
    exact ⟨hXt, hp⟩
  have hlog_cont1 : ContinuousAt (NormedSpace.log : E → E) 1 :=
    (NormedSpace.analyticAt_log_one ℝ E).continuousAt
  have hlog_t1 : Tendsto (NormedSpace.log : E → E) (𝓝 1) (𝓝 0) := by
    simpa [NormedSpace.log_one] using hlog_cont1.tendsto
  have hskew_log_t : Tendsto (fun M : E ↦ skewProj (NormedSpace.log M)) (𝓝 1) (𝓝 0) := by
    have h0 : skewProj 0 = 0 := map_zero skewProj
    have h1 : Tendsto skewProj (𝓝 0) (𝓝 0) := h0 ▸ skewProj.continuous.tendsto 0
    exact h1.comp hlog_t1
  have hev_M : ∀ᶠ M : E in 𝓝 1,
      NormedSpace.exp (NormedSpace.log M) = M ∧
      NormedSpace.log (NormedSpace.exp (-NormedSpace.log M)) = -NormedSpace.log M ∧
      NormedSpace.log (NormedSpace.exp
        (lorentzForm (d + 2) ℝ * (NormedSpace.log M)ᵀ * lorentzForm (d + 2) ℝ)) =
        lorentzForm (d + 2) ℝ * (NormedSpace.log M)ᵀ * lorentzForm (d + 2) ℝ ∧
      (skewProj (NormedSpace.log M) ∈ eΦ.target ∧
        ‖((eΦ.symm (skewProj (NormedSpace.log M))).1.1 : E)‖ < ε ∧
        ‖((eΦ.symm (skewProj (NormedSpace.log M))).2.1 : E)‖ < ε ∧
        NormedSpace.exp (NormedSpace.log
          (NormedSpace.exp ((eΦ.symm (skewProj (NormedSpace.log M))).1.1 : E) *
            NormedSpace.exp ((eΦ.symm (skewProj (NormedSpace.log M))).2.1 : E))) =
          NormedSpace.exp ((eΦ.symm (skewProj (NormedSpace.log M))).1.1 : E) *
            NormedSpace.exp ((eΦ.symm (skewProj (NormedSpace.log M))).2.1 : E) ∧
        NormedSpace.log
          (NormedSpace.exp ((eΦ.symm (skewProj (NormedSpace.log M))).1.1 : E) *
            NormedSpace.exp ((eΦ.symm (skewProj (NormedSpace.log M))).2.1 : E)) ∈
          lorentzLieAlgebra (d + 2) ℝ) := by
    have htr := continuous_lorentzConj (d + 2)
    have h1 := eventually_lorentz_exp_log (d + 2)
    have h2 := (by simpa using hlog_t1.neg :
      Tendsto (fun M : E ↦ -NormedSpace.log M) (𝓝 1) (𝓝 0)).eventually
      (eventually_lorentz_log_exp (d + 2))
    have h3 : ∀ᶠ M : E in 𝓝 1,
        NormedSpace.log (NormedSpace.exp
          (lorentzForm (d + 2) ℝ * (NormedSpace.log M)ᵀ * lorentzForm (d + 2) ℝ)) =
          lorentzForm (d + 2) ℝ * (NormedSpace.log M)ᵀ * lorentzForm (d + 2) ℝ := by
      have hconj_t : Tendsto (fun M : E ↦
          lorentzForm (d + 2) ℝ * (NormedSpace.log M)ᵀ * lorentzForm (d + 2) ℝ) (𝓝 1) (𝓝 0) := by
        simpa [Function.comp_def] using (htr.continuousAt (x := 0)).tendsto.comp hlog_t1
      exact hconj_t.eventually (eventually_lorentz_log_exp (d + 2))
    have h4 := hskew_log_t.eventually hev_X
    filter_upwards [h1, h2, h3, h4] with M hm1 hm2 hm3 hm4
    exact ⟨hm1, hm2, hm3, hm4⟩
  rw [Metric.eventually_nhds_iff] at hev_M
  obtain ⟨δ, hδpos, hδ⟩ := hev_M
  refine ⟨δ, hδpos, fun g hg ↦ ?_⟩
  have hdist : dist (g.1.1 : E) 1 < δ := by rwa [dist_eq_norm]
  obtain ⟨hexp_g, hneg_g, hconj_g, hXt, hαε, hβε, hexp_ab, hmem_ab⟩ := hδ hdist
  have hlog_g_mem : NormedSpace.log (g.1.1 : E) ∈ lorentzLieAlgebra (d + 2) ℝ :=
    log_mem_lorentzLieAlgebra_of_mem_lorentzGroup g hexp_g hneg_g hconj_g
  set X : lorentzLieAlgebra (d + 2) ℝ := skewProj (NormedSpace.log g.1.1)
  have hX_val : (X : E) = NormedSpace.log g.1.1 := by
    have h := lorentzSkewProj_apply_mem ⟨NormedSpace.log g.1.1, hlog_g_mem⟩
    exact congrArg Subtype.val h
  set p := eΦ.symm X
  refine ⟨p.1.1, p.2.1, p.1.2, p.2.2, hαε, hβε, ?_⟩
  have hΦp : lorentzSl2ComplementLogMap d p = X := eΦ.right_inv hXt
  have hlog_eq : NormedSpace.log (NormedSpace.exp (p.1.1 : E) * NormedSpace.exp (p.2.1 : E)) =
      NormedSpace.log (g.1.1 : E) := by
    have h1 := lorentzSkewProj_apply_mem ⟨NormedSpace.log (NormedSpace.exp (p.1.1 : E) *
      NormedSpace.exp (p.2.1 : E)), hmem_ab⟩
    have h2 : (lorentzSl2ComplementLogMap d p : E) =
        NormedSpace.log (NormedSpace.exp (p.1.1 : E) * NormedSpace.exp (p.2.1 : E)) :=
      congrArg Subtype.val h1
    rw [← h2, hΦp, hX_val]
  have hmat_eq : (g.1.1 : E) = NormedSpace.exp (p.1.1 : E) * NormedSpace.exp (p.2.1 : E) := by
    rw [← hexp_g, ← hlog_eq, hexp_ab]
  ext x y
  exact congrFun (congrFun hmat_eq x) y

end LorentzLocalCharts

end PaperLib.LieAlgebra
