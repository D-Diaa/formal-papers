module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ImplicitFunction.Bivariate
public import Mathlib.Analysis.InnerProductSpace.LinearMap

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Pseudo-Arclength Continuation and Keller's Fold-Regularity Theorem

This module formalizes Keller's pseudo-arclength continuation framework on `E × ℝ` for a real
Hilbert space `E` (`[NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]`), with no
finite-dimensionality restriction on the core theory, together with finite-dimensional rank-nullity
specializations and explicit fold and singular witnesses:

1. **Product pairing and pseudo-arclength augmented map**: `prodPairing`, `prodPairingCLM`, and
   `pseudoArclengthAug` defining the tangent-hyperplane augmentation
   `ds ↦ z ↦ (F z, prodPairing (z - z₀) t - ds)`.
2. **Keller's fold-regularity theorem**: `kellerAugCLM`, `bijective_kellerAugCLM`, `kellerAugEquiv`
   (with explicit inverse `kellerAugEquiv_symm_apply`), `isInvertible_kellerAugCLM`, and
   finite-dimensional rank-nullity specializations `finrank_ker_eq_one_of_surjective`,
   `ker_eq_span_of_surjective_of_mem_ker_ne_zero`, and
   `isInvertible_kellerAugCLM_of_finiteDimensional`.
3. **Smooth local pseudo-arclength branch through folds**: `pseudoArclengthBranch` constructed via
   `implicitFunctionOfBivariate`, together with `pseudoArclengthBranch_zero`,
   `eventually_pseudoArclengthBranch_sol`, `hasStrictFDerivAt_pseudoArclengthBranch`,
   `hasDerivAt_pseudoArclengthBranch_zero`, `deriv_pseudoArclengthBranch_zero`,
   `contDiffAt_pseudoArclengthBranch`, and `ContDiffAt ℝ 1` / `[FiniteDimensional ℝ E]`
   specializations.
4. **Genuine fold and singular witnesses**: private fold (`(x, p) ↦ x ^ 2 - p`) and singular
   (`(x, p) ↦ x ^ 2 + p ^ 2`) witnesses demonstrating failure of natural parameter continuation
   alongside smooth pseudo-arclength traversal at `(0, 0)` with tangent `(1, 0)`, and that
   non-surjectivity prevents invertibility of every Keller augmentation.

## Main declarations

- `PaperLib.Optimization.prodPairing`, `PaperLib.Optimization.prodPairingCLM`,
  `PaperLib.Optimization.prodPairing_self_pos_iff`, `PaperLib.Optimization.pseudoArclengthAug`.
- `PaperLib.Optimization.kellerAugCLM`, `PaperLib.Optimization.bijective_kellerAugCLM`,
  `PaperLib.Optimization.kellerAugEquiv`, `PaperLib.Optimization.kellerAugEquiv_symm_apply`,
  `PaperLib.Optimization.isInvertible_kellerAugCLM`,
  `PaperLib.Optimization.finrank_ker_eq_one_of_surjective`,
  `PaperLib.Optimization.ker_eq_span_of_surjective_of_mem_ker_ne_zero`,
  `PaperLib.Optimization.isInvertible_kellerAugCLM_of_finiteDimensional`.
- `PaperLib.Optimization.pseudoArclengthBranch`,
  `PaperLib.Optimization.pseudoArclengthBranch_zero`,
  `PaperLib.Optimization.eventually_pseudoArclengthBranch_sol`,
  `PaperLib.Optimization.hasStrictFDerivAt_pseudoArclengthBranch`,
  `PaperLib.Optimization.hasDerivAt_pseudoArclengthBranch_zero`,
  `PaperLib.Optimization.deriv_pseudoArclengthBranch_zero`,
  `PaperLib.Optimization.contDiffAt_pseudoArclengthBranch`,
  `PaperLib.Optimization.exists_pseudoArclengthBranch_of_contDiffAt`,
  `PaperLib.Optimization.exists_pseudoArclengthBranch_of_finiteDimensional`.
-/

public section

open Filter Topology
open scoped ContDiff InnerProductSpace

namespace PaperLib.Optimization

/-! ### 1. Product Pairing and Pseudo-Arclength Augmentation -/

section ProductPairing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Canonical real inner product pairing on `E × ℝ`, given by
`⟪u.1, v.1⟫_ℝ + u.2 * v.2`. -/
@[expose] def prodPairing (u v : E × ℝ) : ℝ :=
  ⟪u.1, v.1⟫_ℝ + u.2 * v.2

theorem prodPairing_def (u v : E × ℝ) :
    prodPairing u v = ⟪u.1, v.1⟫_ℝ + u.2 * v.2 := rfl

/-- Symmetry of `prodPairing`. -/
theorem prodPairing_comm (u v : E × ℝ) : prodPairing u v = prodPairing v u := by
  simp only [prodPairing_def, real_inner_comm u.1 v.1, mul_comm u.2 v.2]

@[simp]
theorem prodPairing_zero_left (v : E × ℝ) : prodPairing 0 v = 0 := by
  simp [prodPairing_def]

@[simp]
theorem prodPairing_zero_right (u : E × ℝ) : prodPairing u 0 = 0 := by
  simp [prodPairing_def]

/-- Left additivity of `prodPairing`. -/
theorem prodPairing_add_left (u₁ u₂ v : E × ℝ) :
    prodPairing (u₁ + u₂) v = prodPairing u₁ v + prodPairing u₂ v := by
  simp only [prodPairing_def, Prod.fst_add, Prod.snd_add, inner_add_left, add_mul]
  ring

/-- Right additivity of `prodPairing`. -/
theorem prodPairing_add_right (u v₁ v₂ : E × ℝ) :
    prodPairing u (v₁ + v₂) = prodPairing u v₁ + prodPairing u v₂ := by
  simp only [prodPairing_def, Prod.fst_add, Prod.snd_add, inner_add_right, mul_add]
  ring

/-- Left subtraction law for `prodPairing`. -/
theorem prodPairing_sub_left (u₁ u₂ v : E × ℝ) :
    prodPairing (u₁ - u₂) v = prodPairing u₁ v - prodPairing u₂ v := by
  simp only [prodPairing_def, Prod.fst_sub, Prod.snd_sub, inner_sub_left, sub_mul]
  ring

/-- Right subtraction law for `prodPairing`. -/
theorem prodPairing_sub_right (u v₁ v₂ : E × ℝ) :
    prodPairing u (v₁ - v₂) = prodPairing u v₁ - prodPairing u v₂ := by
  simp only [prodPairing_def, Prod.fst_sub, Prod.snd_sub, inner_sub_right, mul_sub]
  ring

@[simp]
theorem prodPairing_neg_left (u v : E × ℝ) : prodPairing (-u) v = -prodPairing u v := by
  simp [prodPairing_def]; ring

@[simp]
theorem prodPairing_neg_right (u v : E × ℝ) : prodPairing u (-v) = -prodPairing u v := by
  simp [prodPairing_def]; ring

/-- Left scalar-multiplication homogeneity of `prodPairing`. -/
theorem prodPairing_smul_left (c : ℝ) (u v : E × ℝ) :
    prodPairing (c • u) v = c * prodPairing u v := by
  simp only [prodPairing_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    real_inner_smul_left]
  ring

/-- Right scalar-multiplication homogeneity of `prodPairing`. -/
theorem prodPairing_smul_right (c : ℝ) (u v : E × ℝ) :
    prodPairing u (c • v) = c * prodPairing u v := by
  simp only [prodPairing_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    real_inner_smul_right]
  ring

/-- Nonnegativity of the quadratic pairing `prodPairing t t`. -/
theorem prodPairing_self_nonneg (t : E × ℝ) : 0 ≤ prodPairing t t :=
  add_nonneg real_inner_self_nonneg (mul_self_nonneg t.2)

/-- Positive-definiteness characterization `prodPairing t t = 0 ↔ t = 0`. -/
theorem prodPairing_self_eq_zero_iff (t : E × ℝ) : prodPairing t t = 0 ↔ t = 0 := by
  constructor
  · intro h
    have h1 : ⟪t.1, t.1⟫_ℝ = 0 :=
      le_antisymm (by linarith [mul_self_nonneg t.2, prodPairing_def t t]) real_inner_self_nonneg
    have h2 : t.2 * t.2 = 0 :=
      le_antisymm (by linarith [real_inner_self_nonneg (x := t.1), prodPairing_def t t])
        (mul_self_nonneg t.2)
    exact Prod.ext (inner_self_eq_zero.mp h1) (mul_self_eq_zero.mp h2)
  · rintro rfl
    exact prodPairing_zero_left 0

/-- Strict positivity characterization `0 < prodPairing t t ↔ t ≠ 0`. -/
theorem prodPairing_self_pos_iff (t : E × ℝ) : 0 < prodPairing t t ↔ t ≠ 0 := by
  refine ⟨fun h h0 ↦ ?_, fun hne ↦ ?_⟩
  · subst h0
    simp only [prodPairing_zero_left, lt_self_iff_false] at h
  · exact lt_of_le_of_ne (prodPairing_self_nonneg t)
      (Ne.symm (mt (prodPairing_self_eq_zero_iff t).mp hne))

/-- Continuous linear functional `u ↦ prodPairing u t` on `E × ℝ`. -/
@[expose] noncomputable def prodPairingCLM (t : E × ℝ) : E × ℝ →L[ℝ] ℝ :=
  (innerSL ℝ t.1).comp (ContinuousLinearMap.fst ℝ E ℝ) +
    t.2 • ContinuousLinearMap.snd ℝ E ℝ

theorem prodPairingCLM_def (t : E × ℝ) :
    prodPairingCLM t =
      (innerSL ℝ t.1).comp (ContinuousLinearMap.fst ℝ E ℝ) +
        t.2 • ContinuousLinearMap.snd ℝ E ℝ := rfl

@[simp, grind =]
theorem prodPairingCLM_apply (t u : E × ℝ) : prodPairingCLM t u = prodPairing u t := by
  simp only [prodPairingCLM_def, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', innerSL_apply_apply, smul_apply, ContinuousLinearMap.coe_snd',
    smul_eq_mul, prodPairing_def, real_inner_comm t.1 u.1, mul_comm t.2 u.2]

@[simp]
theorem prodPairingCLM_zero : prodPairingCLM (0 : E × ℝ) = 0 :=
  ContinuousLinearMap.ext fun u ↦ by simp

/-- The pseudo-arclength augmented map `G ds z = (F z, prodPairing (z - z₀) t - ds)` relative to
base point `z₀ : E × ℝ`, tangent vector `t : E × ℝ`, and arclength step `ds : ℝ`. -/
@[expose] def pseudoArclengthAug (F : E × ℝ → E) (z₀ t : E × ℝ) (ds : ℝ) (z : E × ℝ) : E × ℝ :=
  (F z, prodPairing (z - z₀) t - ds)

theorem pseudoArclengthAug_def (F : E × ℝ → E) (z₀ t : E × ℝ) (ds : ℝ) (z : E × ℝ) :
    pseudoArclengthAug F z₀ t ds z = (F z, prodPairing (z - z₀) t - ds) := rfl

theorem pseudoArclengthAug_apply (F : E × ℝ → E) (z₀ t : E × ℝ) (ds : ℝ) (z : E × ℝ) :
    pseudoArclengthAug F z₀ t ds z = (F z, prodPairing (z - z₀) t - ds) := rfl

theorem pseudoArclengthAug_self (F : E × ℝ → E) (z₀ t : E × ℝ) :
    pseudoArclengthAug F z₀ t 0 z₀ = (F z₀, 0) := by
  simp [pseudoArclengthAug_apply]

/-- Fréchet derivative of `ds ↦ pseudoArclengthAug F z₀ t ds z`. -/
theorem hasFDerivAt_pseudoArclengthAug_fst (F : E × ℝ → E) (z₀ t : E × ℝ)
    (ds : ℝ) (z : E × ℝ) :
    HasFDerivAt (fun s ↦ pseudoArclengthAug F z₀ t s z) (-(ContinuousLinearMap.inr ℝ E ℝ)) ds := by
  have h1 : HasFDerivAt (fun _ : ℝ ↦ F z) (0 : ℝ →L[ℝ] E) ds := hasFDerivAt_const _ _
  have h2 : HasFDerivAt (fun s : ℝ ↦ prodPairing (z - z₀) t - s)
      (-ContinuousLinearMap.id ℝ ℝ) ds := by
    have hconst : HasFDerivAt (fun _ : ℝ ↦ prodPairing (z - z₀) t) (0 : ℝ →L[ℝ] ℝ) ds :=
      hasFDerivAt_const _ _
    exact (hconst.fun_sub (hasFDerivAt_id ds)).congr_fderiv
      (ContinuousLinearMap.ext fun r ↦ by simp)
  refine (h1.prodMk h2).congr_fderiv (ContinuousLinearMap.ext fun r ↦ ?_)
  simp

/-- Global partial Fréchet derivative of `pseudoArclengthAug` in its first argument along
`𝓝 (0, z₀)`. -/
theorem eventually_hasFDerivAt_pseudoArclengthAug_fst (F : E × ℝ → E) (z₀ t : E × ℝ) :
    ∀ᶠ v : ℝ × (E × ℝ) in 𝓝 (0, z₀),
      HasFDerivAt (fun s ↦ pseudoArclengthAug F z₀ t s v.2)
        (-(ContinuousLinearMap.inr ℝ E ℝ)) v.1 :=
  Eventually.of_forall fun v ↦ hasFDerivAt_pseudoArclengthAug_fst F z₀ t v.1 v.2

end ProductPairing

/-! ### 2. Keller's Fold-Regularity Theorem -/

section KellerFoldRegularity

section GeneralInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Keller's augmented continuous linear operator `v ↦ (L v, prodPairing v t)` on `E × ℝ`. -/
@[expose] noncomputable def kellerAugCLM (L : E × ℝ →L[ℝ] E) (t : E × ℝ) : E × ℝ →L[ℝ] E × ℝ :=
  L.prod (prodPairingCLM t)

theorem kellerAugCLM_def (L : E × ℝ →L[ℝ] E) (t : E × ℝ) :
    kellerAugCLM L t = L.prod (prodPairingCLM t) := rfl

@[simp, grind =]
theorem kellerAugCLM_apply (L : E × ℝ →L[ℝ] E) (t v : E × ℝ) :
    kellerAugCLM L t v = (L v, prodPairing v t) := by
  simp [kellerAugCLM_def]

/-- Fréchet derivative of `z ↦ pseudoArclengthAug F z₀ t ds z` given `HasFDerivAt F L z`. -/
theorem hasFDerivAt_pseudoArclengthAug_snd {F : E × ℝ → E} {L : E × ℝ →L[ℝ] E}
    {z₀ t z : E × ℝ} (ds : ℝ) (hF : HasFDerivAt F L z) :
    HasFDerivAt (fun w ↦ pseudoArclengthAug F z₀ t ds w) (kellerAugCLM L t) z := by
  have hlin : HasFDerivAt (fun w : E × ℝ ↦ prodPairing (w - z₀) t - ds)
      (prodPairingCLM t) z := by
    have heq : (fun w : E × ℝ ↦ prodPairing (w - z₀) t - ds) =
        fun w : E × ℝ ↦ prodPairingCLM t w - (prodPairing z₀ t + ds) := by
      ext w
      simp only [prodPairingCLM_apply, prodPairing_sub_left]
      ring
    rw [heq]
    exact (prodPairingCLM t).hasFDerivAt.sub_const _
  simpa [pseudoArclengthAug_def, kellerAugCLM_def] using hF.prodMk hlin

/-- Neighborhood-level partial Fréchet derivative of `pseudoArclengthAug` in its second argument. -/
theorem eventually_hasFDerivAt_pseudoArclengthAug_snd {F : E × ℝ → E}
    {DF : E × ℝ → (E × ℝ →L[ℝ] E)} {z₀ t : E × ℝ}
    (hF : ∀ᶠ z in 𝓝 z₀, HasFDerivAt F (DF z) z) :
    ∀ᶠ v : ℝ × (E × ℝ) in 𝓝 (0, z₀),
      HasFDerivAt (fun w ↦ pseudoArclengthAug F z₀ t v.1 w) (kellerAugCLM (DF v.2) t) v.2 :=
  ((continuous_snd.tendsto ((0 : ℝ), z₀)).eventually hF).mono fun v hv ↦
    hasFDerivAt_pseudoArclengthAug_snd v.1 hv

/-- Continuity of `(ds, z) ↦ kellerAugCLM (DF z) t` at `(0, z₀)` from `ContinuousAt DF z₀`. -/
theorem continuousAt_kellerAugCLM_snd {DF : E × ℝ → (E × ℝ →L[ℝ] E)}
    {z₀ t : E × ℝ} (hcont : ContinuousAt DF z₀) :
    ContinuousAt (↿fun (_ : ℝ) (z : E × ℝ) ↦ kellerAugCLM (DF z) t) (0, z₀) := by
  have heq : (↿fun (_ : ℝ) (z : E × ℝ) ↦ kellerAugCLM (DF z) t) =
      fun v : ℝ × (E × ℝ) ↦
        (ContinuousLinearMap.inl ℝ E ℝ).comp (DF v.2) +
          (ContinuousLinearMap.inr ℝ E ℝ).comp (prodPairingCLM t) := by
    funext v
    refine ContinuousLinearMap.ext fun w ↦ ?_
    change kellerAugCLM (DF v.2) t w = _
    simp
  rw [heq]
  exact (continuousAt_const.clm_comp (hcont.comp continuousAt_snd)).add continuousAt_const

/-- Strict Fréchet differentiability of the uncurried pseudo-arclength augmented map at
`(0, z₀)`. -/
theorem hasStrictFDerivAt_pseudoArclengthAug (F : E × ℝ → E)
    (DF : E × ℝ → (E × ℝ →L[ℝ] E)) (z₀ t : E × ℝ)
    (hF : ∀ᶠ z in 𝓝 z₀, HasFDerivAt F (DF z) z) (hcont : ContinuousAt DF z₀) :
    HasStrictFDerivAt (↿fun ds z ↦ pseudoArclengthAug F z₀ t ds z)
      ((-(ContinuousLinearMap.inr ℝ E ℝ)).coprod (kellerAugCLM (DF z₀) t)) (0, z₀) :=
  hasStrictFDerivAt_uncurry_coprod
    (f := fun ds z ↦ pseudoArclengthAug F z₀ t ds z)
    (f₁ := fun _ _ ↦ -(ContinuousLinearMap.inr ℝ E ℝ))
    (f₂ := fun _ z ↦ kellerAugCLM (DF z) t) (u := (0, z₀))
    (eventually_hasFDerivAt_pseudoArclengthAug_fst F z₀ t)
    (eventually_hasFDerivAt_pseudoArclengthAug_snd hF)
    continuousAt_const (continuousAt_kellerAugCLM_snd hcont)

private lemma kellerAugCLM_explicit_preimage (L : E × ℝ →L[ℝ] E) {t : E × ℝ}
    (ht : t ≠ 0) (hLt : L t = 0) {y : E} (s : ℝ) {v₀ : E × ℝ} (hv₀ : L v₀ = y) :
    kellerAugCLM L t (v₀ + ((s - prodPairing v₀ t) / prodPairing t t) • t) = (y, s) := by
  have hpos : prodPairing t t ≠ 0 := (prodPairing_self_pos_iff t).mpr ht |>.ne'
  rw [kellerAugCLM_apply, map_add, map_smul, hv₀, hLt, smul_zero, add_zero,
    prodPairing_add_left, prodPairing_smul_left, div_mul_cancel₀ _ hpos]
  exact Prod.ext rfl (by ring)

/-- **Keller's fold-regularity bijection**: if `L : E × ℝ →L[ℝ] E` is surjective and `t ≠ 0`
spans `ker L`, then the augmented operator `kellerAugCLM L t` is bijective on `E × ℝ`. -/
theorem bijective_kellerAugCLM (L : E × ℝ →L[ℝ] E) {t : E × ℝ}
    (hsurj : Function.Surjective L) (ht : t ≠ 0)
    (hker : LinearMap.ker L.toLinearMap = Submodule.span ℝ {t}) :
    Function.Bijective (kellerAugCLM L t) := by
  have hLt : L t = 0 := by
    have hmem : t ∈ LinearMap.ker L.toLinearMap := by
      rw [hker]
      exact Submodule.subset_span (Set.mem_singleton t)
    exact hmem
  have hpos : prodPairing t t ≠ 0 := (prodPairing_self_pos_iff t).mpr ht |>.ne'
  refine ⟨(injective_iff_map_eq_zero (kellerAugCLM L t)).mpr fun v hv ↦ ?_, fun ⟨y, s⟩ ↦ ?_⟩
  · have hLv : L v = 0 := by simpa [kellerAugCLM_apply] using congrArg Prod.fst hv
    have hpt : prodPairing v t = 0 := by simpa [kellerAugCLM_apply] using congrArg Prod.snd hv
    have hv_span : v ∈ Submodule.span ℝ {t} := by
      rw [← hker]
      exact hLv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv_span
    rw [prodPairing_smul_left, mul_eq_zero] at hpt
    rcases hpt with hc | h0
    · simp [hc]
    · exact absurd h0 hpos
  · obtain ⟨v₀, hv₀⟩ := hsurj y
    exact ⟨v₀ + ((s - prodPairing v₀ t) / prodPairing t t) • t,
      kellerAugCLM_explicit_preimage L ht hLt s hv₀⟩

/-- Sharpness witness for `t ≠ 0`: `kellerAugCLM L 0` is never bijective. -/
theorem not_bijective_kellerAugCLM_zero (L : E × ℝ →L[ℝ] E) :
    ¬ Function.Bijective (kellerAugCLM L 0) := by
  intro hbij
  obtain ⟨v, hv⟩ := hbij.surjective (0, 1)
  have hzero : (0 : ℝ) = 1 := by simpa [kellerAugCLM_apply] using congrArg Prod.snd hv
  exact zero_ne_one hzero

end GeneralInnerProduct

section CompleteHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Keller's augmented continuous linear equivalence on `E × ℝ` when `E` is a real Hilbert space,
`L : E × ℝ →L[ℝ] E` is surjective, `t ≠ 0`, and `ker L = span ℝ {t}`. -/
@[expose] noncomputable def kellerAugEquiv (L : E × ℝ →L[ℝ] E) {t : E × ℝ}
    (hsurj : Function.Surjective L) (ht : t ≠ 0)
    (hker : LinearMap.ker L.toLinearMap = Submodule.span ℝ {t}) :
    (E × ℝ) ≃L[ℝ] (E × ℝ) :=
  ContinuousLinearEquiv.ofBijective (kellerAugCLM L t)
    (LinearMap.ker_eq_bot.mpr (bijective_kellerAugCLM L hsurj ht hker).injective)
    (LinearMap.range_eq_top.mpr (bijective_kellerAugCLM L hsurj ht hker).surjective)

theorem coe_kellerAugEquiv (L : E × ℝ →L[ℝ] E) {t : E × ℝ}
    (hsurj : Function.Surjective L) (ht : t ≠ 0)
    (hker : LinearMap.ker L.toLinearMap = Submodule.span ℝ {t}) :
    (kellerAugEquiv L hsurj ht hker : E × ℝ →L[ℝ] E × ℝ) = kellerAugCLM L t :=
  ContinuousLinearEquiv.coe_ofBijective _ _ _

@[simp, grind =]
theorem kellerAugEquiv_apply (L : E × ℝ →L[ℝ] E) {t : E × ℝ}
    (hsurj : Function.Surjective L) (ht : t ≠ 0)
    (hker : LinearMap.ker L.toLinearMap = Submodule.span ℝ {t}) (v : E × ℝ) :
    kellerAugEquiv L hsurj ht hker v = (L v, prodPairing v t) := by
  change kellerAugCLM L t v = (L v, prodPairing v t)
  simp

/-- **Explicit inverse formula for Keller's augmented operator**: for any `v₀` with `L v₀ = y`,
`A⁻¹(y, s) = v₀ + ((s - ⟪v₀, t⟫) / ⟪t, t⟫) • t`. -/
theorem kellerAugEquiv_symm_apply (L : E × ℝ →L[ℝ] E) {t : E × ℝ}
    (hsurj : Function.Surjective L) (ht : t ≠ 0)
    (hker : LinearMap.ker L.toLinearMap = Submodule.span ℝ {t})
    {y : E} (s : ℝ) {v₀ : E × ℝ} (hv₀ : L v₀ = y) :
    (kellerAugEquiv L hsurj ht hker).symm (y, s) =
      v₀ + ((s - prodPairing v₀ t) / prodPairing t t) • t := by
  have hLt : L t = 0 := by
    have hmem : t ∈ LinearMap.ker L.toLinearMap := by
      rw [hker]
      exact Submodule.subset_span (Set.mem_singleton t)
    exact hmem
  apply (kellerAugEquiv L hsurj ht hker).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change (y, s) = kellerAugCLM L t (v₀ + ((s - prodPairing v₀ t) / prodPairing t t) • t)
  exact (kellerAugCLM_explicit_preimage L ht hLt s hv₀).symm

/-- Evaluation of `(kellerAugEquiv L hsurj ht hker).symm` at `(0, 1)` equals
`(prodPairing t t)⁻¹ • t`. -/
theorem kellerAugEquiv_symm_zero_one (L : E × ℝ →L[ℝ] E) {t : E × ℝ}
    (hsurj : Function.Surjective L) (ht : t ≠ 0)
    (hker : LinearMap.ker L.toLinearMap = Submodule.span ℝ {t}) :
    (kellerAugEquiv L hsurj ht hker).symm (0, 1) = (prodPairing t t)⁻¹ • t := by
  simpa [one_div] using kellerAugEquiv_symm_apply L hsurj ht hker (1 : ℝ) (v₀ := 0) L.map_zero

/-- **Keller's fold-regularity theorem**: under surjectivity of `L` and `ker L = span ℝ {t}` with
`t ≠ 0` on a real Hilbert space `E`, `kellerAugCLM L t` is invertible (`IsInvertible`). -/
theorem isInvertible_kellerAugCLM (L : E × ℝ →L[ℝ] E) {t : E × ℝ}
    (hsurj : Function.Surjective L) (ht : t ≠ 0)
    (hker : LinearMap.ker L.toLinearMap = Submodule.span ℝ {t}) :
    (kellerAugCLM L t).IsInvertible :=
  ⟨kellerAugEquiv L hsurj ht hker, coe_kellerAugEquiv L hsurj ht hker⟩

/-- Evaluation of `(kellerAugCLM L t).inverse (0, 1)` equals `(prodPairing t t)⁻¹ • t`. -/
theorem kellerAugCLM_inverse_zero_one (L : E × ℝ →L[ℝ] E) {t : E × ℝ}
    (hsurj : Function.Surjective L) (ht : t ≠ 0)
    (hker : LinearMap.ker L.toLinearMap = Submodule.span ℝ {t}) :
    (kellerAugCLM L t).inverse (0, 1) = (prodPairing t t)⁻¹ • t := by
  rw [← coe_kellerAugEquiv L hsurj ht hker, ContinuousLinearMap.inverse_equiv]
  exact kellerAugEquiv_symm_zero_one L hsurj ht hker

end CompleteHilbert

section FiniteDimensionalRankNullity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- When `E` is finite-dimensional and `L : E × ℝ →L[ℝ] E` is surjective, the rank-nullity theorem
gives `finrank ℝ (ker L) = 1`. -/
theorem finrank_ker_eq_one_of_surjective (L : E × ℝ →L[ℝ] E)
    (hsurj : Function.Surjective L) :
    Module.finrank ℝ (LinearMap.ker L.toLinearMap) = 1 := by
  have hrk := LinearMap.finrank_range_add_finrank_ker L.toLinearMap
  have hrange : LinearMap.range L.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr hsurj
  rw [hrange, finrank_top, Module.finrank_prod, Module.finrank_self] at hrk
  omega

/-- Finite-dimensional rank-nullity kernel characterization: any nonzero `t` with `L t = 0` for a
surjective operator `L : E × ℝ →L[ℝ] E` spans `ker L`. -/
theorem ker_eq_span_of_surjective_of_mem_ker_ne_zero (L : E × ℝ →L[ℝ] E) {t : E × ℝ}
    (hsurj : Function.Surjective L) (hLt : L t = 0) (ht : t ≠ 0) :
    LinearMap.ker L.toLinearMap = Submodule.span ℝ {t} := by
  have hfin : Module.finrank ℝ (LinearMap.ker L.toLinearMap) = 1 :=
    finrank_ker_eq_one_of_surjective L hsurj
  have hle : Submodule.span ℝ {t} ≤ LinearMap.ker L.toLinearMap :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hLt)
  exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_singleton ht, hfin])).symm

/-- Finite-dimensional specialization of Keller's fold-regularity theorem: when `E` is
finite-dimensional and `L : E × ℝ →L[ℝ] E` is surjective, any nonzero `t` with `L t = 0` yields an
invertible augmented operator `kellerAugCLM L t`. -/
theorem isInvertible_kellerAugCLM_of_finiteDimensional (L : E × ℝ →L[ℝ] E) {t : E × ℝ}
    (hsurj : Function.Surjective L) (hLt : L t = 0) (ht : t ≠ 0) :
    (kellerAugCLM L t).IsInvertible := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  exact isInvertible_kellerAugCLM L hsurj ht
    (ker_eq_span_of_surjective_of_mem_ker_ne_zero L hsurj hLt ht)

end FiniteDimensionalRankNullity

end KellerFoldRegularity

/-! ### 3. Smooth Local Pseudo-Arclength Branch Through Folds -/

section PseudoArclengthBranch

section HilbertBranch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Local pseudo-arclength continuation branch `γ : ℝ → E × ℝ` through `(0, z₀)` solving
`pseudoArclengthAug F z₀ t ds (γ ds) = (F z₀, 0)` near `ds = 0`, constructed via
`implicitFunctionOfBivariate`. -/
@[expose] noncomputable def pseudoArclengthBranch (F : E × ℝ → E) (DF : E × ℝ → (E × ℝ →L[ℝ] E))
    (z₀ t : E × ℝ) (hF : ∀ᶠ z in 𝓝 z₀, HasFDerivAt F (DF z) z)
    (hcont : ContinuousAt DF z₀) (hsurj : Function.Surjective (DF z₀))
    (ht : t ≠ 0) (hker : LinearMap.ker (DF z₀).toLinearMap = Submodule.span ℝ {t}) :
    ℝ → E × ℝ :=
  implicitFunctionOfBivariate
    (f := fun ds z ↦ pseudoArclengthAug F z₀ t ds z)
    (f₁ := fun _ _ ↦ -(ContinuousLinearMap.inr ℝ E ℝ))
    (f₂ := fun _ z ↦ kellerAugCLM (DF z) t) (u := (0, z₀))
    (eventually_hasFDerivAt_pseudoArclengthAug_fst F z₀ t)
    (eventually_hasFDerivAt_pseudoArclengthAug_snd hF)
    continuousAt_const (continuousAt_kellerAugCLM_snd hcont)
    (isInvertible_kellerAugCLM (DF z₀) hsurj ht hker)

theorem pseudoArclengthBranch_def (F : E × ℝ → E) (DF : E × ℝ → (E × ℝ →L[ℝ] E))
    (z₀ t : E × ℝ) (hF : ∀ᶠ z in 𝓝 z₀, HasFDerivAt F (DF z) z)
    (hcont : ContinuousAt DF z₀) (hsurj : Function.Surjective (DF z₀))
    (ht : t ≠ 0) (hker : LinearMap.ker (DF z₀).toLinearMap = Submodule.span ℝ {t}) :
    pseudoArclengthBranch F DF z₀ t hF hcont hsurj ht hker =
      implicitFunctionOfBivariate
        (f := fun ds z ↦ pseudoArclengthAug F z₀ t ds z)
        (f₁ := fun _ _ ↦ -(ContinuousLinearMap.inr ℝ E ℝ))
        (f₂ := fun _ z ↦ kellerAugCLM (DF z) t) (u := (0, z₀))
        (eventually_hasFDerivAt_pseudoArclengthAug_fst F z₀ t)
        (eventually_hasFDerivAt_pseudoArclengthAug_snd hF)
        continuousAt_const (continuousAt_kellerAugCLM_snd hcont)
        (isInvertible_kellerAugCLM (DF z₀) hsurj ht hker) := rfl

private lemma pseudoArclengthBranch_bivariate_props (F : E × ℝ → E)
    (DF : E × ℝ → (E × ℝ →L[ℝ] E)) (z₀ t : E × ℝ)
    (hF : ∀ᶠ z in 𝓝 z₀, HasFDerivAt F (DF z) z)
    (hcont : ContinuousAt DF z₀) (hsurj : Function.Surjective (DF z₀))
    (ht : t ≠ 0) (hker : LinearMap.ker (DF z₀).toLinearMap = Submodule.span ℝ {t}) :
    Tendsto (pseudoArclengthBranch F DF z₀ t hF hcont hsurj ht hker) (𝓝 0) (𝓝 z₀) ∧
      (∀ᶠ ds in 𝓝 0,
        pseudoArclengthAug F z₀ t ds
          (pseudoArclengthBranch F DF z₀ t hF hcont hsurj ht hker ds) = (F z₀, 0)) ∧
      HasStrictFDerivAt (pseudoArclengthBranch F DF z₀ t hF hcont hsurj ht hker)
        (-(kellerAugCLM (DF z₀) t).inverse ∘L (-(ContinuousLinearMap.inr ℝ E ℝ))) 0 := by
  let df₁ := eventually_hasFDerivAt_pseudoArclengthAug_fst F z₀ t
  let df₂ := eventually_hasFDerivAt_pseudoArclengthAug_snd (t := t) hF
  let cf₁ : ContinuousAt (↿fun (_ : ℝ) (_ : E × ℝ) ↦ -(ContinuousLinearMap.inr ℝ E ℝ)) (0, z₀) :=
    continuousAt_const
  let cf₂ := continuousAt_kellerAugCLM_snd hcont (t := t)
  let if₂ := isInvertible_kellerAugCLM (DF z₀) hsurj ht hker
  refine ⟨?_, ?_, ?_⟩
  · exact tendsto_implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ if₂
  · rw [pseudoArclengthBranch_def]
    simpa [pseudoArclengthAug_self] using eventually_apply_implicitFunctionOfBivariate
      (f := fun ds z ↦ pseudoArclengthAug F z₀ t ds z)
      (f₁ := fun _ _ ↦ -(ContinuousLinearMap.inr ℝ E ℝ))
      (f₂ := fun _ z ↦ kellerAugCLM (DF z) t) (u := (0, z₀))
      (eventually_hasFDerivAt_pseudoArclengthAug_fst F z₀ t)
      (eventually_hasFDerivAt_pseudoArclengthAug_snd hF)
      continuousAt_const (continuousAt_kellerAugCLM_snd hcont)
      (isInvertible_kellerAugCLM (DF z₀) hsurj ht hker)
  · exact hasStrictFDerivAt_implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ if₂

/-- Continuity of `pseudoArclengthBranch` at `ds = 0`. -/
theorem tendsto_pseudoArclengthBranch (F : E × ℝ → E) (DF : E × ℝ → (E × ℝ →L[ℝ] E))
    (z₀ t : E × ℝ) (hF : ∀ᶠ z in 𝓝 z₀, HasFDerivAt F (DF z) z)
    (hcont : ContinuousAt DF z₀) (hsurj : Function.Surjective (DF z₀))
    (ht : t ≠ 0) (hker : LinearMap.ker (DF z₀).toLinearMap = Submodule.span ℝ {t}) :
    Tendsto (pseudoArclengthBranch F DF z₀ t hF hcont hsurj ht hker) (𝓝 0) (𝓝 z₀) :=
  (pseudoArclengthBranch_bivariate_props F DF z₀ t hF hcont hsurj ht hker).1

/-- At `ds = 0`, the pseudo-arclength branch passes through `z₀`. -/
theorem pseudoArclengthBranch_zero (F : E × ℝ → E) (DF : E × ℝ → (E × ℝ →L[ℝ] E))
    (z₀ t : E × ℝ) (hF : ∀ᶠ z in 𝓝 z₀, HasFDerivAt F (DF z) z)
    (hcont : ContinuousAt DF z₀) (hsurj : Function.Surjective (DF z₀))
    (ht : t ≠ 0) (hker : LinearMap.ker (DF z₀).toLinearMap = Submodule.span ℝ {t}) :
    pseudoArclengthBranch F DF z₀ t hF hcont hsurj ht hker 0 = z₀ :=
  eq_of_tendsto_nhds (tendsto_pseudoArclengthBranch F DF z₀ t hF hcont hsurj ht hker)

/-- For all `ds` in a neighborhood of `0`, the pseudo-arclength branch solves `F (γ ds) = 0` and
the hyperplane constraint `prodPairing (γ ds - z₀) t = ds`. -/
theorem eventually_pseudoArclengthBranch_sol (F : E × ℝ → E) (DF : E × ℝ → (E × ℝ →L[ℝ] E))
    (z₀ t : E × ℝ) (h0 : F z₀ = 0) (hF : ∀ᶠ z in 𝓝 z₀, HasFDerivAt F (DF z) z)
    (hcont : ContinuousAt DF z₀) (hsurj : Function.Surjective (DF z₀))
    (ht : t ≠ 0) (hker : LinearMap.ker (DF z₀).toLinearMap = Submodule.span ℝ {t}) :
    ∀ᶠ ds in 𝓝 0,
      F (pseudoArclengthBranch F DF z₀ t hF hcont hsurj ht hker ds) = 0 ∧
        prodPairing (pseudoArclengthBranch F DF z₀ t hF hcont hsurj ht hker ds - z₀) t = ds := by
  have hev := (pseudoArclengthBranch_bivariate_props F DF z₀ t hF hcont hsurj ht hker).2.1
  filter_upwards [hev] with ds hds
  simp only [pseudoArclengthAug_apply, h0, Prod.ext_iff] at hds
  exact ⟨hds.1, sub_eq_zero.mp hds.2⟩

/-- Strict Fréchet differentiability of `pseudoArclengthBranch` at `ds = 0`, with derivative
mapping `1` to `(prodPairing t t)⁻¹ • t`. -/
theorem hasStrictFDerivAt_pseudoArclengthBranch (F : E × ℝ → E)
    (DF : E × ℝ → (E × ℝ →L[ℝ] E)) (z₀ t : E × ℝ)
    (hF : ∀ᶠ z in 𝓝 z₀, HasFDerivAt F (DF z) z)
    (hcont : ContinuousAt DF z₀) (hsurj : Function.Surjective (DF z₀))
    (ht : t ≠ 0) (hker : LinearMap.ker (DF z₀).toLinearMap = Submodule.span ℝ {t}) :
    HasStrictFDerivAt (pseudoArclengthBranch F DF z₀ t hF hcont hsurj ht hker)
      (ContinuousLinearMap.toSpanSingleton ℝ ((prodPairing t t)⁻¹ • t)) 0 := by
  have hstrict := (pseudoArclengthBranch_bivariate_props F DF z₀ t hF hcont hsurj ht hker).2.2
  have hclm : -(kellerAugCLM (DF z₀) t).inverse ∘L (-(ContinuousLinearMap.inr ℝ E ℝ)) =
      ContinuousLinearMap.toSpanSingleton ℝ ((prodPairing t t)⁻¹ • t) := by
    refine ContinuousLinearMap.ext fun s ↦ ?_
    simp only [neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply, map_neg, neg_neg, ContinuousLinearMap.toSpanSingleton_apply]
    have hs : ((0 : E), s) = s • ((0 : E), (1 : ℝ)) := by ext <;> simp
    rw [hs, map_smul, kellerAugCLM_inverse_zero_one (DF z₀) hsurj ht hker]
  simpa only [hclm] using hstrict

/-- Strict one-dimensional derivative of `pseudoArclengthBranch` at `ds = 0`. -/
theorem hasStrictDerivAt_pseudoArclengthBranch_zero (F : E × ℝ → E)
    (DF : E × ℝ → (E × ℝ →L[ℝ] E)) (z₀ t : E × ℝ)
    (hF : ∀ᶠ z in 𝓝 z₀, HasFDerivAt F (DF z) z)
    (hcont : ContinuousAt DF z₀) (hsurj : Function.Surjective (DF z₀))
    (ht : t ≠ 0) (hker : LinearMap.ker (DF z₀).toLinearMap = Submodule.span ℝ {t}) :
    HasStrictDerivAt (pseudoArclengthBranch F DF z₀ t hF hcont hsurj ht hker)
      ((prodPairing t t)⁻¹ • t) 0 :=
  hasStrictDerivAt_iff_hasStrictFDerivAt.mpr
    (hasStrictFDerivAt_pseudoArclengthBranch F DF z₀ t hF hcont hsurj ht hker)

/-- One-dimensional derivative of `pseudoArclengthBranch` at `ds = 0`:
`z'(0) = (prodPairing t t)⁻¹ • t`. -/
theorem hasDerivAt_pseudoArclengthBranch_zero (F : E × ℝ → E)
    (DF : E × ℝ → (E × ℝ →L[ℝ] E)) (z₀ t : E × ℝ)
    (hF : ∀ᶠ z in 𝓝 z₀, HasFDerivAt F (DF z) z)
    (hcont : ContinuousAt DF z₀) (hsurj : Function.Surjective (DF z₀))
    (ht : t ≠ 0) (hker : LinearMap.ker (DF z₀).toLinearMap = Submodule.span ℝ {t}) :
    HasDerivAt (pseudoArclengthBranch F DF z₀ t hF hcont hsurj ht hker)
      ((prodPairing t t)⁻¹ • t) 0 :=
  (hasStrictDerivAt_pseudoArclengthBranch_zero F DF z₀ t hF hcont hsurj ht hker).hasDerivAt

/-- Exact value of `deriv` of `pseudoArclengthBranch` at `ds = 0`. -/
theorem deriv_pseudoArclengthBranch_zero (F : E × ℝ → E)
    (DF : E × ℝ → (E × ℝ →L[ℝ] E)) (z₀ t : E × ℝ)
    (hF : ∀ᶠ z in 𝓝 z₀, HasFDerivAt F (DF z) z)
    (hcont : ContinuousAt DF z₀) (hsurj : Function.Surjective (DF z₀))
    (ht : t ≠ 0) (hker : LinearMap.ker (DF z₀).toLinearMap = Submodule.span ℝ {t}) :
    deriv (pseudoArclengthBranch F DF z₀ t hF hcont hsurj ht hker) 0 =
      (prodPairing t t)⁻¹ • t :=
  (hasDerivAt_pseudoArclengthBranch_zero F DF z₀ t hF hcont hsurj ht hker).deriv

/-- When `F` is `C^n` (`n ≠ 0`) at `z₀`, the implicit pseudo-arclength branch is `C^n` at `0`. -/
theorem contDiffAt_pseudoArclengthBranch {n : ℕ∞ω} (hn : n ≠ 0) (F : E × ℝ → E)
    (DF : E × ℝ → (E × ℝ →L[ℝ] E)) (z₀ t : E × ℝ)
    (hcd : ContDiffAt ℝ n F z₀) (hF : ∀ᶠ z in 𝓝 z₀, HasFDerivAt F (DF z) z)
    (hcont : ContinuousAt DF z₀) (hsurj : Function.Surjective (DF z₀))
    (ht : t ≠ 0) (hker : LinearMap.ker (DF z₀).toLinearMap = Submodule.span ℝ {t}) :
    ContDiffAt ℝ n (pseudoArclengthBranch F DF z₀ t hF hcont hsurj ht hker) 0 := by
  rw [pseudoArclengthBranch_def, implicitFunctionOfBivariate_def,
    HasStrictFDerivAt.implicitFunctionOfProdDomain_def]
  set dfu := hasStrictFDerivAt_pseudoArclengthAug F DF z₀ t hF hcont
  set hinv :
      (((-(ContinuousLinearMap.inr ℝ E ℝ)).coprod (kellerAugCLM (DF z₀) t)) ∘L
        ContinuousLinearMap.inr ℝ ℝ (E × ℝ)).IsInvertible := by
    simpa using isInvertible_kellerAugCLM (DF z₀) hsurj ht hker
  set φ := dfu.implicitFunctionDataOfProdDomain hinv
  have hleft_cd : ContDiffAt ℝ n φ.leftFun φ.pt := by
    have hF_cd : ContDiffAt ℝ n (fun p : ℝ × (E × ℝ) ↦ F p.2) (0, z₀) :=
      hcd.comp (0, z₀) contDiffAt_snd
    have hlin_cd :
        ContDiffAt ℝ n (fun p : ℝ × (E × ℝ) ↦ prodPairing (p.2 - z₀) t - p.1) (0, z₀) := by
      have heq : (fun p : ℝ × (E × ℝ) ↦ prodPairing (p.2 - z₀) t - p.1) =
          fun p : ℝ × (E × ℝ) ↦
            ((prodPairingCLM t).comp (ContinuousLinearMap.snd ℝ ℝ (E × ℝ)) -
              ContinuousLinearMap.fst ℝ ℝ (E × ℝ)) p - prodPairing z₀ t := by
        ext p
        simp only [sub_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', prodPairingCLM_apply,
          prodPairing_sub_left]
        ring
      rw [heq]
      exact (ContinuousLinearMap.contDiff _).contDiffAt.sub contDiffAt_const
    have hleft_eq : φ.leftFun = fun p : ℝ × (E × ℝ) ↦ (F p.2, prodPairing (p.2 - z₀) t - p.1) := by
      rw [show φ.leftFun = ↿fun ds z ↦ pseudoArclengthAug F z₀ t ds z from
        dfu.leftFun_implicitFunctionDataOfProdDomain hinv]
      funext p
      rfl
    have hpt_eq : φ.pt = (0, z₀) := dfu.pt_implicitFunctionDataOfProdDomain hinv
    rw [hleft_eq, hpt_eq]
    exact hF_cd.prodMk hlin_cd
  have hright_cd : ContDiffAt ℝ n φ.rightFun φ.pt := by
    rw [show φ.rightFun = Prod.fst from dfu.rightFun_implicitFunctionDataOfProdDomain hinv]
    exact contDiffAt_fst
  have hφ_cd : ContDiffAt ℝ n φ.implicitFunction.uncurry (φ.prodFun φ.pt) :=
    φ.contDiffAt_implicitFunction hleft_cd hright_cd hn
  have hprod_pt : φ.prodFun φ.pt =
      ((↿fun ds z ↦ pseudoArclengthAug F z₀ t ds z) (0, z₀), (0 : ℝ)) := by
    rw [φ.prodFun_apply, show φ.leftFun = ↿fun ds z ↦ pseudoArclengthAug F z₀ t ds z from
      dfu.leftFun_implicitFunctionDataOfProdDomain hinv,
      show φ.rightFun = Prod.fst from dfu.rightFun_implicitFunctionDataOfProdDomain hinv,
      show φ.pt = (0, z₀) from dfu.pt_implicitFunctionDataOfProdDomain hinv]
  rw [hprod_pt] at hφ_cd
  have hpair : ContDiffAt ℝ n
      (fun ds : ℝ ↦ ((↿fun ds z ↦ pseudoArclengthAug F z₀ t ds z) (0, z₀), ds)) 0 :=
    contDiffAt_const.prodMk contDiffAt_id
  have hcomp : ContDiffAt ℝ n
      (fun ds : ℝ ↦ φ.implicitFunction
        ((↿fun ds z ↦ pseudoArclengthAug F z₀ t ds z) (0, z₀)) ds) 0 :=
    hφ_cd.comp 0 hpair
  exact contDiffAt_snd.comp 0 hcomp

/-- `ContDiffAt ℝ 1` specialization of smooth local pseudo-arclength branch existence on a real
Hilbert space `E`. -/
theorem exists_pseudoArclengthBranch_of_contDiffAt (F : E × ℝ → E) (z₀ t : E × ℝ)
    (h0 : F z₀ = 0) (hcd : ContDiffAt ℝ 1 F z₀)
    (hsurj : Function.Surjective (fderiv ℝ F z₀)) (ht : t ≠ 0)
    (hker : LinearMap.ker (fderiv ℝ F z₀).toLinearMap = Submodule.span ℝ {t}) :
    ∃ γ : ℝ → E × ℝ,
      γ 0 = z₀ ∧
      (∀ᶠ ds in 𝓝 0, F (γ ds) = 0 ∧ prodPairing (γ ds - z₀) t = ds) ∧
      HasStrictFDerivAt γ (ContinuousLinearMap.toSpanSingleton ℝ ((prodPairing t t)⁻¹ • t)) 0 ∧
      HasDerivAt γ ((prodPairing t t)⁻¹ • t) 0 ∧
      deriv γ 0 = (prodPairing t t)⁻¹ • t ∧
      ContDiffAt ℝ 1 γ 0 := by
  have hF : ∀ᶠ z in 𝓝 z₀, HasFDerivAt F (fderiv ℝ F z) z :=
    (hcd.eventually (by simp)).mono fun z hz ↦ (hz.differentiableAt one_ne_zero).hasFDerivAt
  have hcont : ContinuousAt (fderiv ℝ F) z₀ := hcd.continuousAt_fderiv one_ne_zero
  let γ := pseudoArclengthBranch F (fderiv ℝ F) z₀ t hF hcont hsurj ht hker
  exact ⟨γ,
    pseudoArclengthBranch_zero F (fderiv ℝ F) z₀ t hF hcont hsurj ht hker,
    eventually_pseudoArclengthBranch_sol F (fderiv ℝ F) z₀ t h0 hF hcont hsurj ht hker,
    hasStrictFDerivAt_pseudoArclengthBranch F (fderiv ℝ F) z₀ t hF hcont hsurj ht hker,
    hasDerivAt_pseudoArclengthBranch_zero F (fderiv ℝ F) z₀ t hF hcont hsurj ht hker,
    deriv_pseudoArclengthBranch_zero F (fderiv ℝ F) z₀ t hF hcont hsurj ht hker,
    contDiffAt_pseudoArclengthBranch one_ne_zero F (fderiv ℝ F) z₀ t hcd hF hcont hsurj ht hker⟩

end HilbertBranch

section FiniteDimensionalBranch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Finite-dimensional specialization of smooth local pseudo-arclength branch existence: when `E`
is finite-dimensional, `F` is `C^1` at `z₀` with `F z₀ = 0`, `fderiv ℝ F z₀` is surjective, and
`t ≠ 0` lies in `ker (fderiv ℝ F z₀)`, rank-nullity automatically supplies `ker = span {t}` and
yields a smooth local pseudo-arclength branch `γ` through `z₀`. -/
theorem exists_pseudoArclengthBranch_of_finiteDimensional (F : E × ℝ → E) (z₀ t : E × ℝ)
    (h0 : F z₀ = 0) (hcd : ContDiffAt ℝ 1 F z₀)
    (hsurj : Function.Surjective (fderiv ℝ F z₀))
    (hLt : fderiv ℝ F z₀ t = 0) (ht : t ≠ 0) :
    ∃ γ : ℝ → E × ℝ,
      γ 0 = z₀ ∧
      (∀ᶠ ds in 𝓝 0, F (γ ds) = 0 ∧ prodPairing (γ ds - z₀) t = ds) ∧
      HasStrictFDerivAt γ (ContinuousLinearMap.toSpanSingleton ℝ ((prodPairing t t)⁻¹ • t)) 0 ∧
      HasDerivAt γ ((prodPairing t t)⁻¹ • t) 0 ∧
      deriv γ 0 = (prodPairing t t)⁻¹ • t ∧
      ContDiffAt ℝ 1 γ 0 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  exact exists_pseudoArclengthBranch_of_contDiffAt F z₀ t h0 hcd hsurj ht
    (ker_eq_span_of_surjective_of_mem_ker_ne_zero (fderiv ℝ F z₀) hsurj hLt ht)

end FiniteDimensionalBranch

end PseudoArclengthBranch

/-! ### 4. Genuine Fold and Singular Witnesses -/

section Witnesses

/-- Canonical smooth quadratic fold map `(x, p) ↦ x ^ 2 - p` on `ℝ × ℝ`. -/
private def foldMapWitness (z : ℝ × ℝ) : ℝ :=
  z.1 ^ 2 - z.2

private lemma foldMapWitness_apply (z : ℝ × ℝ) : foldMapWitness z = z.1 ^ 2 - z.2 := rfl

/-- Natural continuation in `p` fails at `(0, 0)`: `foldMapWitness (x, p) = 0` has no solution
for any `p < 0`. -/
private theorem foldMapWitness_no_sol_of_neg {p : ℝ} (hp : p < 0) (x : ℝ) :
    foldMapWitness (x, p) ≠ 0 := by
  simp only [foldMapWitness_apply]
  nlinarith [sq_nonneg x]

private lemma contDiff_foldMapWitness : ContDiff ℝ 1 foldMapWitness := by
  change ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ z.1 ^ 2 - z.2)
  exact (contDiff_fst.pow 2).sub contDiff_snd

private lemma hasFDerivAt_foldMapWitness (z : ℝ × ℝ) :
    HasFDerivAt foldMapWitness
      ((2 * z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  have h1 : HasFDerivAt (fun w : ℝ × ℝ ↦ w.1 ^ 2)
      ((2 • z.1 ^ 1) • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).pow 2
  have h1' : HasFDerivAt (fun w : ℝ × ℝ ↦ w.1 ^ 2)
      ((2 * z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
    simpa [pow_one, nsmul_eq_mul] using h1
  exact h1'.sub hasFDerivAt_snd

/-- **Non-trivial fold witness**: for `foldMapWitness (x, p) = x ^ 2 - p` at `z₀ = (0, 0)`, the
state partial derivative `D_x F (0, 0)` vanishes and natural continuation in `p` fails (`p < 0`),
yet `DF (0, 0) (v, q) = -q` is surjective with tangent `t = (1, 0)`, `kellerAugCLM` is invertible,
and a smooth pseudo-arclength branch `γ` passes through `(0, 0)` with `deriv γ 0 = (1, 0)`. -/
private theorem exists_fold_pseudoArclength_regular :
    foldMapWitness (0, 0) = 0 ∧
      (∀ p < 0, ∀ x : ℝ, foldMapWitness (x, p) ≠ 0) ∧
      fderiv ℝ (fun x : ℝ ↦ foldMapWitness (x, 0)) 0 = 0 ∧
      fderiv ℝ foldMapWitness (0, 0) = -ContinuousLinearMap.snd ℝ ℝ ℝ ∧
      Function.Surjective (fderiv ℝ foldMapWitness (0, 0)) ∧
      (kellerAugCLM (fderiv ℝ foldMapWitness (0, 0)) ((1 : ℝ), (0 : ℝ))).IsInvertible ∧
      ∃ γ : ℝ → ℝ × ℝ,
        γ 0 = (0, 0) ∧
        (∀ᶠ ds in 𝓝 0,
          foldMapWitness (γ ds) = 0 ∧ prodPairing (γ ds - (0, 0)) (1, 0) = ds) ∧
        HasStrictFDerivAt γ (ContinuousLinearMap.toSpanSingleton ℝ (1, 0)) 0 ∧
        HasDerivAt γ (1, 0) 0 ∧
        deriv γ 0 = (1, 0) ∧
        ContDiffAt ℝ 1 γ 0 := by
  have h0 : foldMapWitness (0, 0) = 0 := by simp [foldMapWitness_apply]
  have hdx0 : fderiv ℝ (fun x : ℝ ↦ foldMapWitness (x, 0)) 0 = 0 := by
    have hfun : (fun x : ℝ ↦ foldMapWitness (x, 0)) = fun x : ℝ ↦ x ^ 2 := by
      ext x; simp [foldMapWitness_apply]
    rw [hfun]
    simpa using ((hasFDerivAt_id (0 : ℝ)).pow 2).fderiv
  have hf0 : fderiv ℝ foldMapWitness (0, 0) = -ContinuousLinearMap.snd ℝ ℝ ℝ := by
    simpa using (hasFDerivAt_foldMapWitness (0, 0)).fderiv
  have hsurj : Function.Surjective (fderiv ℝ foldMapWitness (0, 0)) := by
    rw [hf0]
    intro y
    exact ⟨(0, -y), by simp⟩
  have ht : ((1 : ℝ), (0 : ℝ)) ≠ 0 := by simp
  have hLt : fderiv ℝ foldMapWitness (0, 0) (1, 0) = 0 := by simp [hf0]
  have hinv : (kellerAugCLM (fderiv ℝ foldMapWitness (0, 0)) ((1 : ℝ), (0 : ℝ))).IsInvertible :=
    isInvertible_kellerAugCLM_of_finiteDimensional (fderiv ℝ foldMapWitness (0, 0)) hsurj hLt ht
  have hpair_t : prodPairing ((1 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) = 1 := by
    simp [prodPairing_def]
  obtain ⟨γ, hγ0, hsol, hstrict, hderiv, hderiv_eq, hcd_γ⟩ :=
    exists_pseudoArclengthBranch_of_finiteDimensional foldMapWitness (0, 0) (1, 0) h0
      contDiff_foldMapWitness.contDiffAt hsurj hLt ht
  rw [hpair_t, inv_one, one_smul] at hstrict hderiv hderiv_eq
  exact ⟨h0, fun _ hp x ↦ foldMapWitness_no_sol_of_neg hp x, hdx0, hf0, hsurj, hinv,
    γ, hγ0, hsol, hstrict, hderiv, hderiv_eq, hcd_γ⟩

/-- **Sharpness counterexample for surjectivity**: for `F (x, p) = x ^ 2 + p ^ 2` at `(0, 0)`,
`DF (0, 0) = 0` is not surjective and `kellerAugCLM (DF (0, 0)) t` fails bijectivity and
invertibility for every `t : ℝ × ℝ`. -/
private theorem exists_singular_not_surjective_not_bijective :
    ∃ F : ℝ × ℝ → ℝ,
      ContDiffAt ℝ 1 F (0, 0) ∧
      F (0, 0) = 0 ∧
      fderiv ℝ F (0, 0) = 0 ∧
      ¬ Function.Surjective (fderiv ℝ F (0, 0)) ∧
      ∀ t : ℝ × ℝ,
        ¬ Function.Bijective (kellerAugCLM (fderiv ℝ F (0, 0)) t) ∧
        ¬ (kellerAugCLM (fderiv ℝ F (0, 0)) t).IsInvertible := by
  let F : ℝ × ℝ → ℝ := fun z ↦ z.1 ^ 2 + z.2 ^ 2
  have hcd : ContDiffAt ℝ 1 F (0, 0) :=
    ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).contDiffAt
  have hF0 : F (0, 0) = 0 := by simp [F]
  have hf0 : fderiv ℝ F (0, 0) = 0 := by
    have h1 : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 ^ 2) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) := by
      simpa using (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0, 0))).pow 2
    have h2 : HasFDerivAt (fun z : ℝ × ℝ ↦ z.2 ^ 2) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) := by
      simpa using (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0, 0))).pow 2
    simpa [F] using (h1.fun_add h2).fderiv
  have hnot_surj : ¬ Function.Surjective (fderiv ℝ F (0, 0)) := by
    intro hsurj
    obtain ⟨v, hv⟩ := hsurj 1
    simp [hf0] at hv
  refine ⟨F, hcd, hF0, hf0, hnot_surj, fun t ↦ ?_⟩
  have hnot_bij : ¬ Function.Bijective (kellerAugCLM (fderiv ℝ F (0, 0)) t) := by
    intro hbij
    obtain ⟨v, hv⟩ := hbij.surjective (1, 0)
    have h1 : (0 : ℝ) = 1 := by simpa [kellerAugCLM_apply, hf0] using congrArg Prod.fst hv
    exact zero_ne_one h1
  exact ⟨hnot_bij, fun hinv ↦ hnot_bij hinv.bijective⟩

end Witnesses

end PaperLib.Optimization
