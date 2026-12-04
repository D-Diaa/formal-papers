/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Diffusion.FoliatedDiffusion

/-!
# Tangent-Degenerate Diffusion Operators and Homogeneous Collar Boundary Layers

Reusable PDE infrastructure for second-order Stratonovich differential operators that
degenerate normally along a boundary hypersurface, co-normal invariance under small independent
non-degenerate perturbations, Hadamard Taylor factorization in collar coordinates, homogeneous
boundary-layer scaling, and power-separated eigenvalue actions.

## Main declarations

* `TauCeti.PDE.directionalDerivOp`, `TauCeti.PDE.isLeibnizDerivationOn_directionalDerivOp`:
  directional derivation along a vector field on a normed space as a linear operator on
  `E → ℝ` satisfying `ProbabilityTheory.IsLeibnizDerivationOn` on differentiable functions.
* `TauCeti.PDE.diffusionMatrixOp`, `TauCeti.PDE.coNormalUnitVec`,
  `TauCeti.PDE.diffusionMatrixOp_eq_zero_of_orthogonal`,
  `TauCeti.PDE.diffusionMatrixOp_perturb_eq_of_orthogonal`,
  `TauCeti.PDE.inner_diffusionMatrixOp_perturb_pos`,
  `TauCeti.PDE.coNormalUnitVec_perturb_eq`: symmetric diffusion matrix operator, positive
  definiteness under spanning frames, tangent degeneracy, and `ε`-independence of the perturbed
  co-normal direction under independent noise.
* `TauCeti.PDE.collarHomogeneousOp`, `TauCeti.PDE.collarRemainderOp`,
  `TauCeti.PDE.collarHomogeneousOp_scale`, `TauCeti.PDE.collarHomogeneousOp_mul_rpow`:
  collar-coordinate homogeneous boundary-layer operator, remainder operator, exact dilation
  invariance, and exact power-separated eigenvalue identity.
* `TauCeti.PDE.hadamard_factor_one`, `TauCeti.PDE.hadamard_factor_two`,
  `TauCeti.PDE.stratonovichCollarExpansion`, `TauCeti.PDE.stratonovichDriftOperator_snd_eq`,
  `TauCeti.PDE.bilinearCarreDuChamp_snd_eq`: Hadamard Taylor factorizations and exact expansion of
  tangent-degenerate Stratonovich generators in collar coordinates.
* `TauCeti.PDE.exists_tangentDegenerate_coNormal_independent_euclid2`,
  `TauCeti.PDE.exists_collarHomogeneousOp_scale_and_rpow_witness`,
  `TauCeti.PDE.exists_stratonovichCollarExpansion_witness`,
  `TauCeti.PDE.exists_diffusionMatrixOp_ne_zero_of_non_orthogonal`,
  `TauCeti.PDE.exists_diffusionMatrixOp_correlated_perturb_ne`: `[Nontrivial]` positive witnesses
  and sharpness counterexamples.
-/

public section
noncomputable section

open scoped InnerProductSpace RealInnerProductSpace Topology ContDiff
open Set Filter MeasureTheory

namespace TauCeti.PDE

/-! ### Section 1: Directional Derivations and Symmetric Diffusion Operators -/

section DirectionalDerivations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def differentiableSubmodule : Submodule ℝ (E → ℝ) where
  carrier := {f : E → ℝ | Differentiable ℝ f}
  add_mem' hf hg := hf.add hg
  zero_mem' := differentiable_const 0
  smul_mem' c _ hf := hf.const_smul c

private def diffProj : (E → ℝ) →ₗ[ℝ] (differentiableSubmodule (E := E)) :=
  LinearMap.ofIsCompl (differentiableSubmodule (E := E)).exists_isCompl.choose_spec LinearMap.id 0

private lemma diffProj_eq_self {f : E → ℝ} (hf : Differentiable ℝ f) :
    (diffProj (E := E) f).1 = f :=
  congrArg Subtype.val <| LinearMap.ofIsCompl_apply_left
    (differentiableSubmodule (E := E)).exists_isCompl.choose_spec
    (φ := LinearMap.id) (ψ := (0 : _ →ₗ[ℝ] _)) (⟨f, hf⟩ : differentiableSubmodule)

/-- Directional derivation along a vector field `v : E → E` acting on `E → ℝ`, agreeing with
`fun f x ↦ fderiv ℝ f x (v x)` on differentiable functions and extended linearly to all of `E → ℝ`
via a fixed linear projection onto `{f | Differentiable ℝ f}`. -/
def directionalDerivOp (v : E → E) : (E → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun f x := fderiv ℝ (diffProj (E := E) f).1 x (v x)
  map_add' f g := funext fun x ↦ by
    have hf : Differentiable ℝ (diffProj (E := E) f).1 := (diffProj (E := E) f).2
    have hg : Differentiable ℝ (diffProj (E := E) g).1 := (diffProj (E := E) g).2
    simp only [map_add, Pi.add_apply]
    change fderiv ℝ ((diffProj (E := E) f).1 + (diffProj (E := E) g).1) x (v x) = _
    rw [fderiv_add (hf x) (hg x), add_apply]
  map_smul' c f := funext fun x ↦ by
    have hf : Differentiable ℝ (diffProj (E := E) f).1 := (diffProj (E := E) f).2
    simp only [map_smul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    change fderiv ℝ (c • (diffProj (E := E) f).1) x (v x) = _
    rw [fderiv_const_smul (hf x), smul_apply, smul_eq_mul]

/-- Definitional formula for `TauCeti.PDE.directionalDerivOp` on differentiable functions. -/
lemma directionalDerivOp_def (v : E → E) {f : E → ℝ} (hf : Differentiable ℝ f) :
    directionalDerivOp v f = fun x ↦ fderiv ℝ f x (v x) := by
  ext x; exact congrArg (fun g : E → ℝ ↦ fderiv ℝ g x (v x)) (diffProj_eq_self hf)

@[simp, grind =] lemma directionalDerivOp_apply (v : E → E) {f : E → ℝ}
    (hf : Differentiable ℝ f) (x : E) :
    directionalDerivOp v f x = fderiv ℝ f x (v x) := by rw [directionalDerivOp_def v hf]

@[simp] lemma directionalDerivOp_zero_field : directionalDerivOp (0 : E → E) = 0 := by
  ext f x; change fderiv ℝ (diffProj (E := E) f).1 x 0 = 0; simp

@[simp] lemma directionalDerivOp_const (v : E → E) (c : ℝ) :
    directionalDerivOp v (fun _ ↦ c) = 0 := by
  ext x; rw [directionalDerivOp_apply v (differentiable_const c) x, fderiv_const_apply]; simp

lemma directionalDerivOp_add_field (v w : E → E) :
    directionalDerivOp (v + w) = directionalDerivOp v + directionalDerivOp w := by
  ext f x
  change fderiv ℝ (diffProj (E := E) f).1 x (v x + w x) =
    fderiv ℝ (diffProj (E := E) f).1 x (v x) + fderiv ℝ (diffProj (E := E) f).1 x (w x)
  rw [map_add]

lemma directionalDerivOp_smul_field (c : ℝ) (v : E → E) :
    directionalDerivOp (c • v) = c • directionalDerivOp v := by
  ext f x
  change fderiv ℝ (diffProj (E := E) f).1 x (c • v x) =
    c * fderiv ℝ (diffProj (E := E) f).1 x (v x)
  rw [map_smul, smul_eq_mul]

lemma directionalDerivOp_fun_smul_field (a : E → ℝ) (v : E → E) (f : E → ℝ) (x : E) :
    directionalDerivOp (fun y ↦ a y • v y) f x = a x * directionalDerivOp v f x := by
  change fderiv ℝ (diffProj (E := E) f).1 x (a x • v x) =
    a x * fderiv ℝ (diffProj (E := E) f).1 x (v x)
  rw [map_smul, smul_eq_mul]

/-- `TauCeti.PDE.directionalDerivOp v` is a Leibniz derivation on `{f : E → ℝ | Differentiable ℝ f}`
in the sense of `ProbabilityTheory.IsLeibnizDerivationOn`. -/
theorem isLeibnizDerivationOn_directionalDerivOp (v : E → E) :
    ProbabilityTheory.IsLeibnizDerivationOn {f : E → ℝ | Differentiable ℝ f}
      (directionalDerivOp v) := by
  refine ⟨fun f g hf hg ↦ ?_, fun c ↦ directionalDerivOp_const v c⟩
  have hf' : Differentiable ℝ f := hf
  have hg' : Differentiable ℝ g := hg
  ext x
  rw [directionalDerivOp_apply v (hf'.mul hg') x, Pi.add_apply, Pi.mul_apply, Pi.mul_apply,
    directionalDerivOp_apply v hf' x, directionalDerivOp_apply v hg' x]
  change fderiv ℝ (fun y ↦ f y * g y) x (v x) = _
  rw [fderiv_fun_mul (hf' x) (hg' x)]
  simp only [add_apply, smul_apply, smul_eq_mul]

end DirectionalDerivations

@[expose] public section

section DiffusionMatrix

variable {d : ℕ}

/-- Symmetric diffusion matrix linear operator $w \mapsto \sum_j \langle v_j(x), w \rangle v_j(x)$
associated to a family of vector fields $v : \mathrm{Fin}\,d \to \mathbb{R}^d \to \mathbb{R}^d$ at
$x \in \mathbb{R}^d$. -/
def diffusionMatrixOp (v : Fin d → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun w := ∑ j : Fin d, ⟪v j x, w⟫_ℝ • v j x
  map_add' u w := by simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
  map_smul' c w := by simp only [inner_smul_right, RingHom.id_apply, smul_smul, Finset.smul_sum]

/-- Definitional formula for `TauCeti.PDE.diffusionMatrixOp`. -/
lemma diffusionMatrixOp_def (v : Fin d → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    ⇑(diffusionMatrixOp v x) = fun w ↦ ∑ j : Fin d, ⟪v j x, w⟫_ℝ • v j x := rfl

@[simp, grind =] lemma diffusionMatrixOp_apply
    (v : Fin d → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x w : EuclideanSpace ℝ (Fin d)) :
    diffusionMatrixOp v x w = ∑ j : Fin d, ⟪v j x, w⟫_ℝ • v j x := rfl

/-- Symmetry of `TauCeti.PDE.diffusionMatrixOp` with respect to the Euclidean inner product. -/
theorem inner_diffusionMatrixOp_comm
    (v : Fin d → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x u w : EuclideanSpace ℝ (Fin d)) :
    ⟪diffusionMatrixOp v x u, w⟫_ℝ = ⟪u, diffusionMatrixOp v x w⟫_ℝ := by
  simp only [diffusionMatrixOp_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm u (v j x), mul_comm]

/-- Quadratic form identity $\langle A(x) w, w \rangle = \sum_j \langle v_j(x), w \rangle^2$. -/
theorem inner_diffusionMatrixOp_self_eq_sum_sq
    (v : Fin d → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x w : EuclideanSpace ℝ (Fin d)) :
    ⟪diffusionMatrixOp v x w, w⟫_ℝ = ∑ j : Fin d, ⟪v j x, w⟫_ℝ ^ 2 := by
  simp [diffusionMatrixOp_apply, sum_inner, inner_smul_left, sq]

/-- Positive semidefiniteness $0 \le \langle A(x) w, w \rangle$ of
`TauCeti.PDE.diffusionMatrixOp`. -/
theorem inner_diffusionMatrixOp_self_nonneg
    (v : Fin d → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x w : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ⟪diffusionMatrixOp v x w, w⟫_ℝ := by
  rw [inner_diffusionMatrixOp_self_eq_sum_sq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Strict positive definiteness of `TauCeti.PDE.diffusionMatrixOp` when the diffusion vector
fields span $\mathbb{R}^d$. -/
theorem inner_diffusionMatrixOp_self_pos_of_span_top
    {v : Fin d → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x w : EuclideanSpace ℝ (Fin d)}
    (hspan : Submodule.span ℝ (Set.range fun j ↦ v j x) = ⊤) (hw : w ≠ 0) :
    0 < ⟪diffusionMatrixOp v x w, w⟫_ℝ := by
  refine lt_of_le_of_ne (inner_diffusionMatrixOp_self_nonneg v x w) (fun h0 ↦ hw ?_)
  rw [inner_diffusionMatrixOp_self_eq_sum_sq] at h0
  have hsum := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp h0.symm
  have horth : ∀ y ∈ Submodule.span ℝ (Set.range fun j ↦ v j x), ⟪y, w⟫_ℝ = 0 := fun y hy ↦ by
    induction hy using Submodule.span_induction with
    | mem _ hz => rcases hz with ⟨j, rfl⟩; exact sq_eq_zero_iff.mp (hsum j (Finset.mem_univ j))
    | zero => simp
    | add _ _ _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul _ _ _ ha => rw [inner_smul_left, RCLike.conj_to_real, ha, mul_zero]
  exact inner_self_eq_zero.mp (horth w (hspan ▸ Submodule.mem_top))

/-- Tangent degeneracy: if every diffusion vector field $v_j(x)$ is orthogonal to $n$, then
`diffusionMatrixOp v x n = 0`. -/
theorem diffusionMatrixOp_eq_zero_of_orthogonal
    {v : Fin d → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x n : EuclideanSpace ℝ (Fin d)} (horth : ∀ j : Fin d, ⟪v j x, n⟫_ℝ = 0) :
    diffusionMatrixOp v x n = 0 := by
  simp [diffusionMatrixOp_apply, horth]

/-- Unit co-normal vector `(1 / ‖A n‖) • A n` associated to a linear diffusion operator `A` and
normal vector `n` (equal to `0` when `A n = 0`). -/
def coNormalUnitVec (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (n : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := (1 / ‖A n‖) • A n

/-- Definitional formula for `TauCeti.PDE.coNormalUnitVec`. -/
lemma coNormalUnitVec_def (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (n : EuclideanSpace ℝ (Fin d)) : coNormalUnitVec A n = (1 / ‖A n‖) • A n := rfl

@[simp, grind =] lemma coNormalUnitVec_apply
    (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (n : EuclideanSpace ℝ (Fin d)) : coNormalUnitVec A n = (1 / ‖A n‖) • A n := rfl

lemma coNormalUnitVec_smul_pos {A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)}
    {n : EuclideanSpace ℝ (Fin d)} {c : ℝ} (hc : 0 < c) :
    coNormalUnitVec (c • A) n = coNormalUnitVec A n := by
  simp only [coNormalUnitVec_apply, LinearMap.smul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos hc, one_div, mul_inv, smul_smul]
  congr 1; field_simp [hc.ne']

lemma norm_coNormalUnitVec {A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)}
    {n : EuclideanSpace ℝ (Fin d)} (hAn : A n ≠ 0) : ‖coNormalUnitVec A n‖ = 1 := by
  simp [coNormalUnitVec_apply, norm_smul, hAn]

/-- Under tangent degeneracy `∀ j, ⟪v j x, n⟫_ℝ = 0`, the independent-noise perturbed diffusion
matrix `diffusionMatrixOp v x + ε ^ 2 • diffusionMatrixOp vTilde x` acts on `n` strictly through
the perturbation `ε ^ 2 • diffusionMatrixOp vTilde x n`. -/
theorem diffusionMatrixOp_perturb_eq_of_orthogonal
    {v vTilde : Fin d → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x n : EuclideanSpace ℝ (Fin d)} (horth : ∀ j : Fin d, ⟪v j x, n⟫_ℝ = 0) (ε : ℝ) :
    (diffusionMatrixOp v x + ε ^ 2 • diffusionMatrixOp vTilde x) n =
      ε ^ 2 • diffusionMatrixOp vTilde x n := by
  rw [LinearMap.add_apply, LinearMap.smul_apply, diffusionMatrixOp_eq_zero_of_orthogonal horth,
    zero_add]

/-- Strict positivity of the normal quadratic form for the independent-noise perturbed diffusion
operator under a spanning perturbation `vTilde`. -/
theorem inner_diffusionMatrixOp_perturb_pos
    {v vTilde : Fin d → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x n : EuclideanSpace ℝ (Fin d)} (horth : ∀ j : Fin d, ⟪v j x, n⟫_ℝ = 0)
    (hspan : Submodule.span ℝ (Set.range fun j ↦ vTilde j x) = ⊤) (hn : n ≠ 0)
    {ε : ℝ} (hε : ε ≠ 0) :
    0 < ⟪(diffusionMatrixOp v x + ε ^ 2 • diffusionMatrixOp vTilde x) n, n⟫_ℝ := by
  rw [diffusionMatrixOp_perturb_eq_of_orthogonal horth ε, inner_smul_left, RCLike.conj_to_real]
  exact mul_pos (sq_pos_of_ne_zero hε) (inner_diffusionMatrixOp_self_pos_of_span_top hspan hn)

/-- Normal quadratic form identity for the fieldwise sum `v + ε • vTilde` under tangent
degeneracy: cross terms vanish upon pairing with `n`. -/
theorem inner_diffusionMatrixOp_add_smul_self_eq
    {v vTilde : Fin d → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x n : EuclideanSpace ℝ (Fin d)} (horth : ∀ j : Fin d, ⟪v j x, n⟫_ℝ = 0) (ε : ℝ) :
    ⟪diffusionMatrixOp (fun j y ↦ v j y + ε • vTilde j y) x n, n⟫_ℝ =
      ε ^ 2 * ⟪diffusionMatrixOp vTilde x n, n⟫_ℝ := by
  simp only [inner_diffusionMatrixOp_self_eq_sum_sq, inner_add_left, inner_smul_left,
    RCLike.conj_to_real, horth, zero_add, mul_pow, ← Finset.mul_sum]

/-- Strict positivity of the normal quadratic form for the fieldwise sum `v + ε • vTilde` when
`vTilde` spans $\mathbb{R}^d$. -/
theorem inner_diffusionMatrixOp_add_smul_pos
    {v vTilde : Fin d → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x n : EuclideanSpace ℝ (Fin d)} (horth : ∀ j : Fin d, ⟪v j x, n⟫_ℝ = 0)
    (hspan : Submodule.span ℝ (Set.range fun j ↦ vTilde j x) = ⊤) (hn : n ≠ 0)
    {ε : ℝ} (hε : ε ≠ 0) :
    0 < ⟪diffusionMatrixOp (fun j y ↦ v j y + ε • vTilde j y) x n, n⟫_ℝ := by
  rw [inner_diffusionMatrixOp_add_smul_self_eq horth ε]
  exact mul_pos (sq_pos_of_ne_zero hε) (inner_diffusionMatrixOp_self_pos_of_span_top hspan hn)

/-- Exact `ε`-independence of the perturbed unit co-normal vector: when `v` is orthogonal to `n`
and `ε ≠ 0`, `coNormalUnitVec (diffusionMatrixOp v x + ε ^ 2 • diffusionMatrixOp vTilde x) n`
equals `(1 / ‖diffusionMatrixOp vTilde x n‖) • diffusionMatrixOp vTilde x n`, independent of
`ε`. -/
theorem coNormalUnitVec_perturb_eq
    {v vTilde : Fin d → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x n : EuclideanSpace ℝ (Fin d)} (horth : ∀ j : Fin d, ⟪v j x, n⟫_ℝ = 0)
    {ε : ℝ} (hε : ε ≠ 0) :
    coNormalUnitVec (diffusionMatrixOp v x + ε ^ 2 • diffusionMatrixOp vTilde x) n =
      (1 / ‖diffusionMatrixOp vTilde x n‖) • diffusionMatrixOp vTilde x n := by
  rw [← coNormalUnitVec_def (diffusionMatrixOp vTilde x) n, coNormalUnitVec_apply,
    diffusionMatrixOp_perturb_eq_of_orthogonal horth ε, ← LinearMap.smul_apply,
    ← coNormalUnitVec_apply]
  exact coNormalUnitVec_smul_pos (sq_pos_of_ne_zero hε)

/-- Under a spanning perturbation `vTilde`, the `ε`-independent perturbed co-normal vector has
unit norm. -/
theorem norm_coNormalUnitVec_perturb
    {v vTilde : Fin d → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x n : EuclideanSpace ℝ (Fin d)} (horth : ∀ j : Fin d, ⟪v j x, n⟫_ℝ = 0)
    (hspan : Submodule.span ℝ (Set.range fun j ↦ vTilde j x) = ⊤) (hn : n ≠ 0)
    {ε : ℝ} (hε : ε ≠ 0) :
    ‖coNormalUnitVec (diffusionMatrixOp v x + ε ^ 2 • diffusionMatrixOp vTilde x) n‖ = 1 := by
  rw [coNormalUnitVec_perturb_eq horth hε, ← coNormalUnitVec_def]
  refine norm_coNormalUnitVec fun h0 ↦ ?_
  have hpos := inner_diffusionMatrixOp_self_pos_of_span_top hspan hn
  rw [h0, inner_zero_left] at hpos; exact lt_irrefl 0 hpos

end DiffusionMatrix

/-! ### Section 2: Collar Homogeneous Operator, Scaling Invariance, and Power Action -/

section CollarHomogeneous

variable {F : Type*}

/-- Homogeneous boundary-layer differential operator in collar coordinates `(y, z) : F × ℝ`:
$K u(y, z) = L_y u(\cdot, z)(y) + z^2 \alpha(y) \partial_z^2 u(y, z)
  + z \beta(y) \partial_z u(y, z) + z \mathcal{D}_y (\partial_z u(\cdot, z))(y)$. -/
def collarHomogeneousOp (Ly Dy : (F → ℝ) → F → ℝ) (α β : F → ℝ)
    (u : F × ℝ → ℝ) (p : F × ℝ) : ℝ :=
  Ly (fun y ↦ u (y, p.2)) p.1 + p.2 ^ 2 * α p.1 * deriv (deriv (fun z ↦ u (p.1, z))) p.2 +
    p.2 * β p.1 * deriv (fun z ↦ u (p.1, z)) p.2 +
    p.2 * Dy (fun y ↦ deriv (fun z ↦ u (y, z)) p.2) p.1

/-- Definitional formula for `TauCeti.PDE.collarHomogeneousOp`. -/
lemma collarHomogeneousOp_def (Ly Dy : (F → ℝ) → F → ℝ) (α β : F → ℝ) (u : F × ℝ → ℝ) :
    collarHomogeneousOp Ly Dy α β u = fun p ↦
      Ly (fun y ↦ u (y, p.2)) p.1 + p.2 ^ 2 * α p.1 * deriv (deriv (fun z ↦ u (p.1, z))) p.2 +
        p.2 * β p.1 * deriv (fun z ↦ u (p.1, z)) p.2 +
        p.2 * Dy (fun y ↦ deriv (fun z ↦ u (y, z)) p.2) p.1 := rfl

@[simp, grind =] lemma collarHomogeneousOp_apply (Ly Dy : (F → ℝ) → F → ℝ) (α β : F → ℝ)
    (u : F × ℝ → ℝ) (p : F × ℝ) :
    collarHomogeneousOp Ly Dy α β u p =
      Ly (fun y ↦ u (y, p.2)) p.1 + p.2 ^ 2 * α p.1 * deriv (deriv (fun z ↦ u (p.1, z))) p.2 +
        p.2 * β p.1 * deriv (fun z ↦ u (p.1, z)) p.2 +
        p.2 * Dy (fun y ↦ deriv (fun z ↦ u (y, z)) p.2) p.1 := rfl

/-- Remainder differential operator in collar coordinates `(y, z) : F × ℝ`:
$R u(y, z) = z \mathcal{K}_y u(y, z) + z^2 \mathcal{N}_y(\partial_z u)(y, z)
  + z^3 \sigma(y, z) \partial_z^2 u(y, z)$. -/
def collarRemainderOp (Ky Ny : (F × ℝ → ℝ) → F × ℝ → ℝ) (σ : F × ℝ → ℝ)
    (u : F × ℝ → ℝ) (p : F × ℝ) : ℝ :=
  p.2 * Ky u p + p.2 ^ 2 * Ny (fun q ↦ deriv (fun z ↦ u (q.1, z)) q.2) p +
    p.2 ^ 3 * σ p * deriv (deriv (fun z ↦ u (p.1, z))) p.2

/-- Definitional formula for `TauCeti.PDE.collarRemainderOp`. -/
lemma collarRemainderOp_def (Ky Ny : (F × ℝ → ℝ) → F × ℝ → ℝ) (σ : F × ℝ → ℝ)
    (u : F × ℝ → ℝ) :
    collarRemainderOp Ky Ny σ u = fun p ↦
      p.2 * Ky u p + p.2 ^ 2 * Ny (fun q ↦ deriv (fun z ↦ u (q.1, z)) q.2) p +
        p.2 ^ 3 * σ p * deriv (deriv (fun z ↦ u (p.1, z))) p.2 := rfl

@[simp, grind =] lemma collarRemainderOp_apply (Ky Ny : (F × ℝ → ℝ) → F × ℝ → ℝ) (σ : F × ℝ → ℝ)
    (u : F × ℝ → ℝ) (p : F × ℝ) :
    collarRemainderOp Ky Ny σ u p =
      p.2 * Ky u p + p.2 ^ 2 * Ny (fun q ↦ deriv (fun z ↦ u (q.1, z)) q.2) p +
        p.2 ^ 3 * σ p * deriv (deriv (fun z ↦ u (p.1, z))) p.2 := rfl

lemma collarHomogeneousOp_add {Ly Dy : (F → ℝ) → F → ℝ} (α β : F → ℝ)
    (hLy : ∀ f g : F → ℝ, Ly (f + g) = Ly f + Ly g)
    (hDy : ∀ f g : F → ℝ, Dy (f + g) = Dy f + Dy g)
    {u v : F × ℝ → ℝ} {p : F × ℝ}
    (hu₁ : ∀ y, DifferentiableAt ℝ (fun z ↦ u (y, z)) p.2)
    (hv₁ : ∀ y, DifferentiableAt ℝ (fun z ↦ v (y, z)) p.2)
    (hu₂ : DifferentiableAt ℝ (deriv (fun z ↦ u (p.1, z))) p.2)
    (hv₂ : DifferentiableAt ℝ (deriv (fun z ↦ v (p.1, z))) p.2)
    (huv_d : (fun z ↦ deriv (fun t ↦ (u + v) (p.1, t)) z) =ᶠ[𝓝 p.2]
      (fun z ↦ deriv (fun t ↦ u (p.1, t)) z + deriv (fun t ↦ v (p.1, t)) z)) :
    collarHomogeneousOp Ly Dy α β (u + v) p =
      collarHomogeneousOp Ly Dy α β u p + collarHomogeneousOp Ly Dy α β v p := by
  simp only [collarHomogeneousOp_apply]
  have h1 : Ly (fun y ↦ (u + v) (y, p.2)) p.1 =
      Ly (fun y ↦ u (y, p.2)) p.1 + Ly (fun y ↦ v (y, p.2)) p.1 :=
    congrFun (hLy (fun y ↦ u (y, p.2)) (fun y ↦ v (y, p.2))) p.1
  have h2 : deriv (fun z ↦ (u + v) (p.1, z)) p.2 =
      deriv (fun z ↦ u (p.1, z)) p.2 + deriv (fun z ↦ v (p.1, z)) p.2 :=
    deriv_add (hu₁ p.1) (hv₁ p.1)
  have h3 : deriv (deriv (fun z ↦ (u + v) (p.1, z))) p.2 =
      deriv (deriv (fun z ↦ u (p.1, z))) p.2 + deriv (deriv (fun z ↦ v (p.1, z))) p.2 := by
    rw [Filter.EventuallyEq.deriv_eq huv_d]; exact deriv_add hu₂ hv₂
  have h4 : Dy (fun y ↦ deriv (fun z ↦ (u + v) (y, z)) p.2) p.1 =
      Dy (fun y ↦ deriv (fun z ↦ u (y, z)) p.2) p.1 +
        Dy (fun y ↦ deriv (fun z ↦ v (y, z)) p.2) p.1 := by
    rw [show (fun y ↦ deriv (fun z ↦ (u + v) (y, z)) p.2) =
      (fun y ↦ deriv (fun z ↦ u (y, z)) p.2) + (fun y ↦ deriv (fun z ↦ v (y, z)) p.2) from
      funext fun y ↦ deriv_add (hu₁ y) (hv₁ y)]
    exact congrFun (hDy _ _) p.1
  rw [h1, h2, h3, h4]; ring

lemma collarHomogeneousOp_smul {Ly Dy : (F → ℝ) → F → ℝ} (α β : F → ℝ)
    (hLy : ∀ (c : ℝ) (f : F → ℝ), Ly (c • f) = c • Ly f)
    (hDy : ∀ (c : ℝ) (f : F → ℝ), Dy (c • f) = c • Dy f)
    (c : ℝ) {u : F × ℝ → ℝ} {p : F × ℝ}
    (hu₁ : ∀ y, DifferentiableAt ℝ (fun z ↦ u (y, z)) p.2)
    (hu₂ : DifferentiableAt ℝ (deriv (fun z ↦ u (p.1, z))) p.2)
    (hcu_d : (fun z ↦ deriv (fun t ↦ (c • u) (p.1, t)) z) =ᶠ[𝓝 p.2]
      (fun z ↦ c * deriv (fun t ↦ u (p.1, t)) z)) :
    collarHomogeneousOp Ly Dy α β (c • u) p = c * collarHomogeneousOp Ly Dy α β u p := by
  simp only [collarHomogeneousOp_apply]
  have h1 : Ly (fun y ↦ (c • u) (y, p.2)) p.1 = c * Ly (fun y ↦ u (y, p.2)) p.1 := by
    change Ly (c • fun y ↦ u (y, p.2)) p.1 = _
    simpa [smul_eq_mul] using congrFun (hLy c (fun y ↦ u (y, p.2))) p.1
  have h2 : deriv (fun z ↦ (c • u) (p.1, z)) p.2 = c * deriv (fun z ↦ u (p.1, z)) p.2 :=
    deriv_const_mul c (hu₁ p.1)
  have h3 : deriv (deriv (fun z ↦ (c • u) (p.1, z))) p.2 =
      c * deriv (deriv (fun z ↦ u (p.1, z))) p.2 := by
    rw [Filter.EventuallyEq.deriv_eq hcu_d]; exact deriv_const_mul c hu₂
  have h4 : Dy (fun y ↦ deriv (fun z ↦ (c • u) (y, z)) p.2) p.1 =
      c * Dy (fun y ↦ deriv (fun z ↦ u (y, z)) p.2) p.1 := by
    rw [show (fun y ↦ deriv (fun z ↦ (c • u) (y, z)) p.2) =
      c • (fun y ↦ deriv (fun z ↦ u (y, z)) p.2) from funext fun y ↦ deriv_const_mul c (hu₁ y)]
    simpa [smul_eq_mul] using congrFun (hDy c _) p.1
  rw [h1, h2, h3, h4]; ring

lemma collarRemainderOp_add {Ky Ny : (F × ℝ → ℝ) → F × ℝ → ℝ} (σ : F × ℝ → ℝ)
    (hKy : ∀ f g : F × ℝ → ℝ, Ky (f + g) = Ky f + Ky g)
    (hNy : ∀ f g : F × ℝ → ℝ, Ny (f + g) = Ny f + Ny g)
    {u v : F × ℝ → ℝ} {p : F × ℝ}
    (hu₁ : ∀ q : F × ℝ, DifferentiableAt ℝ (fun z ↦ u (q.1, z)) q.2)
    (hv₁ : ∀ q : F × ℝ, DifferentiableAt ℝ (fun z ↦ v (q.1, z)) q.2)
    (hu₂ : DifferentiableAt ℝ (deriv (fun z ↦ u (p.1, z))) p.2)
    (hv₂ : DifferentiableAt ℝ (deriv (fun z ↦ v (p.1, z))) p.2)
    (huv_d : (fun z ↦ deriv (fun t ↦ (u + v) (p.1, t)) z) =ᶠ[𝓝 p.2]
      (fun z ↦ deriv (fun t ↦ u (p.1, t)) z + deriv (fun t ↦ v (p.1, t)) z)) :
    collarRemainderOp Ky Ny σ (u + v) p =
      collarRemainderOp Ky Ny σ u p + collarRemainderOp Ky Ny σ v p := by
  simp only [collarRemainderOp_apply]
  have h1 : Ky (u + v) p = Ky u p + Ky v p := congrFun (hKy u v) p
  have h2 : Ny (fun q ↦ deriv (fun z ↦ (u + v) (q.1, z)) q.2) p =
      Ny (fun q ↦ deriv (fun z ↦ u (q.1, z)) q.2) p +
        Ny (fun q ↦ deriv (fun z ↦ v (q.1, z)) q.2) p := by
    rw [show (fun q : F × ℝ ↦ deriv (fun z ↦ (u + v) (q.1, z)) q.2) =
      (fun q ↦ deriv (fun z ↦ u (q.1, z)) q.2) + (fun q ↦ deriv (fun z ↦ v (q.1, z)) q.2) from
      funext fun q ↦ deriv_add (hu₁ q) (hv₁ q)]
    exact congrFun (hNy _ _) p
  have h3 : deriv (deriv (fun z ↦ (u + v) (p.1, z))) p.2 =
      deriv (deriv (fun z ↦ u (p.1, z))) p.2 + deriv (deriv (fun z ↦ v (p.1, z))) p.2 := by
    rw [Filter.EventuallyEq.deriv_eq huv_d]; exact deriv_add hu₂ hv₂
  rw [h1, h2, h3]; ring

lemma collarRemainderOp_smul {Ky Ny : (F × ℝ → ℝ) → F × ℝ → ℝ} (σ : F × ℝ → ℝ)
    (hKy : ∀ (c : ℝ) (f : F × ℝ → ℝ), Ky (c • f) = c • Ky f)
    (hNy : ∀ (c : ℝ) (f : F × ℝ → ℝ), Ny (c • f) = c • Ny f)
    (c : ℝ) {u : F × ℝ → ℝ} {p : F × ℝ}
    (hu₁ : ∀ q : F × ℝ, DifferentiableAt ℝ (fun z ↦ u (q.1, z)) q.2)
    (hu₂ : DifferentiableAt ℝ (deriv (fun z ↦ u (p.1, z))) p.2)
    (hcu_d : (fun z ↦ deriv (fun t ↦ (c • u) (p.1, t)) z) =ᶠ[𝓝 p.2]
      (fun z ↦ c * deriv (fun t ↦ u (p.1, t)) z)) :
    collarRemainderOp Ky Ny σ (c • u) p = c * collarRemainderOp Ky Ny σ u p := by
  simp only [collarRemainderOp_apply]
  have h1 : Ky (c • u) p = c * Ky u p := by simpa [smul_eq_mul] using congrFun (hKy c u) p
  have h2 : Ny (fun q ↦ deriv (fun z ↦ (c • u) (q.1, z)) q.2) p =
      c * Ny (fun q ↦ deriv (fun z ↦ u (q.1, z)) q.2) p := by
    rw [show (fun q : F × ℝ ↦ deriv (fun z ↦ (c • u) (q.1, z)) q.2) =
      c • (fun q ↦ deriv (fun z ↦ u (q.1, z)) q.2) from funext fun q ↦ deriv_const_mul c (hu₁ q)]
    simpa [smul_eq_mul] using congrFun (hNy c _) p
  have h3 : deriv (deriv (fun z ↦ (c • u) (p.1, z))) p.2 =
      c * deriv (deriv (fun z ↦ u (p.1, z))) p.2 := by
    rw [Filter.EventuallyEq.deriv_eq hcu_d]; exact deriv_const_mul c hu₂
  rw [h1, h2, h3]; ring

private lemma deriv_comp_mul_const {f : ℝ → ℝ} {a t : ℝ} (hf : DifferentiableAt ℝ f (a * t)) :
    deriv (fun s ↦ f (a * s)) t = a * deriv f (a * t) := by
  have hd : HasDerivAt (fun s ↦ a * s) a t := by simpa using (hasDerivAt_id t).const_mul a
  change deriv (f ∘ fun s ↦ a * s) t = a * deriv f (a * t)
  rw [(hf.hasDerivAt.comp t hd).deriv, mul_comm]

/-- **Exact dilation invariance** of `TauCeti.PDE.collarHomogeneousOp`: under the vertical
rescaling $(y, z) \mapsto (y, a z)$, $K(u(y, a \cdot))(y, z) = (K u)(y, a z)$ whenever `Dy` is
$\mathbb{R}$-homogeneous at `y` and `u` is differentiable in `z` with second normal derivative at
`(y, a * z)`. -/
theorem collarHomogeneousOp_scale (Ly Dy : (F → ℝ) → F → ℝ) (α β : F → ℝ)
    (hDy_smul : ∀ (c : ℝ) (g : F → ℝ), Dy (fun y' ↦ c * g y') = fun y' ↦ c * Dy g y')
    {u : F × ℝ → ℝ} (hu₁ : ∀ y' t, DifferentiableAt ℝ (fun s ↦ u (y', s)) t)
    (a : ℝ) (y : F) (z : ℝ)
    (hu₂ : DifferentiableAt ℝ (deriv (fun s ↦ u (y, s))) (a * z)) :
    collarHomogeneousOp Ly Dy α β (fun q ↦ u (q.1, a * q.2)) (y, z) =
      collarHomogeneousOp Ly Dy α β u (y, a * z) := by
  simp only [collarHomogeneousOp_apply]
  have hd1 : ∀ y' t, deriv (fun s ↦ u (y', a * s)) t = a * deriv (fun s ↦ u (y', s)) (a * t) :=
    fun y' t ↦ deriv_comp_mul_const (hu₁ y' (a * t))
  have hd2 : deriv (deriv (fun s ↦ u (y, a * s))) z =
      a ^ 2 * deriv (deriv (fun s ↦ u (y, s))) (a * z) := by
    have hcomp : DifferentiableAt ℝ (fun t ↦ deriv (fun s ↦ u (y, s)) (a * t)) z :=
      hu₂.comp z ((differentiableAt_id).const_mul a)
    rw [show deriv (fun s ↦ u (y, a * s)) = fun t ↦ a * deriv (fun s ↦ u (y, s)) (a * t) from
      funext (hd1 y), deriv_const_mul a hcomp, deriv_comp_mul_const hu₂]
    ring
  have hDy : Dy (fun y' ↦ deriv (fun s ↦ u (y', a * s)) z) y =
      a * Dy (fun y' ↦ deriv (fun s ↦ u (y', s)) (a * z)) y := by
    rw [show (fun y' ↦ deriv (fun s ↦ u (y', a * s)) z) =
      fun y' ↦ a * deriv (fun s ↦ u (y', s)) (a * z) from funext fun y' ↦ hd1 y' z]
    exact congrFun (hDy_smul a _) y
  rw [hd1 y z, hd2, hDy]; ring

/-- **Exact power-separated eigenvalue action** of `TauCeti.PDE.collarHomogeneousOp`: for $z > 0$
and `Ly`, `Dy` homogeneous under scalar multiplication,
$K(\varphi(y) z^\gamma) = z^\gamma (L_y \varphi + \alpha \gamma(\gamma - 1)\varphi +
\beta \gamma \varphi + \gamma \mathcal{D}_y \varphi)$. -/
theorem collarHomogeneousOp_mul_rpow (Ly Dy : (F → ℝ) → F → ℝ) (α β : F → ℝ)
    (hLy_smul : ∀ (c : ℝ) (g : F → ℝ), Ly (fun y' ↦ c * g y') = fun y' ↦ c * Ly g y')
    (hDy_smul : ∀ (c : ℝ) (g : F → ℝ), Dy (fun y' ↦ c * g y') = fun y' ↦ c * Dy g y')
    (φ : F → ℝ) (γ : ℝ) (y : F) {z : ℝ} (hz : 0 < z) :
    collarHomogeneousOp Ly Dy α β (fun q ↦ φ q.1 * q.2 ^ γ) (y, z) =
      z ^ γ * (Ly φ y + α y * γ * (γ - 1) * φ y + β y * γ * φ y + γ * Dy φ y) := by
  simp only [collarHomogeneousOp_apply]
  have hd1 : ∀ y' {t : ℝ}, 0 < t →
      deriv (fun s ↦ φ y' * s ^ γ) t = φ y' * (γ * t ^ (γ - 1)) := fun y' t ht ↦
    ((Real.hasDerivAt_rpow_const (Or.inl ht.ne') (p := γ)).const_mul (φ y')).deriv
  have hd2 : deriv (deriv (fun s ↦ φ y * s ^ γ)) z = φ y * γ * ((γ - 1) * z ^ (γ - 2)) := by
    have hev : deriv (fun s ↦ φ y * s ^ γ) =ᶠ[𝓝 z] fun t ↦ (φ y * γ) * t ^ (γ - 1) := by
      filter_upwards [Ioi_mem_nhds hz] with t ht; rw [hd1 y ht]; ring
    rw [Filter.EventuallyEq.deriv_eq hev, show γ - 2 = γ - 1 - 1 by ring]
    simpa [mul_assoc] using
      ((Real.hasDerivAt_rpow_const (Or.inl hz.ne') (p := γ - 1)).const_mul (φ y * γ)).deriv
  have hLy : Ly (fun y' ↦ φ y' * z ^ γ) y = z ^ γ * Ly φ y := by
    simpa [mul_comm] using congrFun (hLy_smul (z ^ γ) φ) y
  have hDy : Dy (fun y' ↦ deriv (fun s ↦ φ y' * s ^ γ) z) y = (γ * z ^ (γ - 1)) * Dy φ y := by
    rw [show (fun y' ↦ deriv (fun s ↦ φ y' * s ^ γ) z) =
      fun y' ↦ (γ * z ^ (γ - 1)) * φ y' from funext fun y' ↦ by rw [hd1 y' hz]; ring]
    exact congrFun (hDy_smul (γ * z ^ (γ - 1)) φ) y
  have hz1 : z * z ^ (γ - 1) = z ^ γ := by
    calc z * z ^ (γ - 1) = z ^ (1 : ℝ) * z ^ (γ - 1) := by rw [Real.rpow_one]
      _ = z ^ (1 + (γ - 1)) := (Real.rpow_add hz 1 (γ - 1)).symm
      _ = z ^ γ := by ring_nf
  have hz2 : z ^ 2 * z ^ (γ - 2) = z ^ γ := by
    calc z ^ 2 * z ^ (γ - 2) = z ^ (2 : ℝ) * z ^ (γ - 2) := by norm_cast
      _ = z ^ (2 + (γ - 2)) := (Real.rpow_add hz 2 (γ - 2)).symm
      _ = z ^ γ := by ring_nf
  rw [hLy, hd1 y hz, hd2, hDy]
  calc z ^ γ * Ly φ y + z ^ 2 * α y * (φ y * γ * ((γ - 1) * z ^ (γ - 2))) +
        z * β y * (φ y * (γ * z ^ (γ - 1))) + z * ((γ * z ^ (γ - 1)) * Dy φ y)
      = z ^ γ * Ly φ y + (z ^ 2 * z ^ (γ - 2)) * (α y * γ * (γ - 1) * φ y) +
          (z * z ^ (γ - 1)) * (β y * γ * φ y) + (z * z ^ (γ - 1)) * (γ * Dy φ y) := by ring
    _ = z ^ γ * (Ly φ y + α y * γ * (γ - 1) * φ y + β y * γ * φ y + γ * Dy φ y) := by
          rw [hz1, hz2]; ring

/-- Kernel-annihilation corollary of `TauCeti.PDE.collarHomogeneousOp_mul_rpow`: solutions to the
nonlinear spectral equation are harmonic for `collarHomogeneousOp` on `F × (0, ∞)`. -/
theorem collarHomogeneousOp_mul_rpow_eq_zero (Ly Dy : (F → ℝ) → F → ℝ) (α β : F → ℝ)
    (hLy_smul : ∀ (c : ℝ) (g : F → ℝ), Ly (fun y' ↦ c * g y') = fun y' ↦ c * Ly g y')
    (hDy_smul : ∀ (c : ℝ) (g : F → ℝ), Dy (fun y' ↦ c * g y') = fun y' ↦ c * Dy g y')
    {φ : F → ℝ} {γ : ℝ} {y : F} {z : ℝ} (hz : 0 < z)
    (heig : Ly φ y + α y * γ * (γ - 1) * φ y + β y * γ * φ y + γ * Dy φ y = 0) :
    collarHomogeneousOp Ly Dy α β (fun q ↦ φ q.1 * q.2 ^ γ) (y, z) = 0 := by
  rw [collarHomogeneousOp_mul_rpow Ly Dy α β hLy_smul hDy_smul φ γ y hz, heig, mul_zero]

end CollarHomogeneous

/-! ### Section 3: Hadamard Factorization and Stratonovich Collar Expansion -/

section CollarExpansion

/-- First-order Hadamard factorization on a Banach space `E`: any $C^1$ function
$f : \mathbb{R} \to E$ satisfies $f(z) - f(0) = z \cdot \int_0^1 f'(s z)\,\mathrm{d}s$. -/
theorem hadamard_factor_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hf : ContDiff ℝ 1 f) (z : ℝ) :
    f z - f 0 = z • ∫ s in (0 : ℝ)..1, deriv f (s * z) := by
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ f (t * z)) (z • deriv f (s * z)) s := fun s _ ↦ by
    have hf_diff : DifferentiableAt ℝ f (s * z) := (hf.differentiable one_ne_zero) (s * z)
    have hmul : HasDerivAt (fun t : ℝ ↦ t * z) z s := by simpa using (hasDerivAt_id s).mul_const z
    exact hf_diff.hasDerivAt.scomp s hmul
  have hcont : Continuous fun s : ℝ ↦ z • deriv f (s * z) :=
    continuous_const.smul ((hf.continuous_deriv le_rfl).comp (continuous_id.mul continuous_const))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_smul] at hint
  simpa using hint.symm

/-- Second-order Hadamard factorization for scalar $C^2$ functions on $\mathbb{R}$:
$f(z) = f(0) + z f'(0) + z^2 \int_0^1 (1 - s) f''(s z)\,\mathrm{d}s$. -/
theorem hadamard_factor_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (z : ℝ) :
    f z = f 0 + z * deriv f 0 +
      z ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * deriv (deriv f) (s * z) := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf' : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have hf2 : Differentiable ℝ (deriv f) := hf'.differentiable one_ne_zero
  let F : ℝ → ℝ := fun s ↦ f (s * z) + (1 - s) * z * deriv f (s * z)
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F (z ^ 2 * ((1 - s) * deriv (deriv f) (s * z))) s := fun s _ ↦ by
    have hmul : HasDerivAt (fun t : ℝ ↦ t * z) z s := by simpa using (hasDerivAt_id s).mul_const z
    have h1 := (hf1 (s * z)).hasDerivAt.comp s hmul
    have h2a : HasDerivAt (fun t ↦ (1 - t) * z) (-z) s := by
      simpa using ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const z
    have h2b := (hf2 (s * z)).hasDerivAt.comp s hmul
    refine (h1.add (h2a.mul h2b)).congr_deriv ?_
    simp only [Function.comp_def]; ring
  have hcont : Continuous fun s : ℝ ↦ z ^ 2 * ((1 - s) * deriv (deriv f) (s * z)) :=
    continuous_const.mul ((continuous_const.sub continuous_id).mul
      ((hf'.continuous_deriv le_rfl).comp (continuous_id.mul continuous_const)))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at hint
  have hF1 : F 1 = f z := by simp [F]
  have hF0 : F 0 = f 0 + z * deriv f 0 := by simp [F]
  rw [hF1, hF0] at hint; linarith

/-- Uniform quadratic remainder bound for `TauCeti.PDE.hadamard_factor_two`: if
$\lvert f''(t) \rvert \le M$ on the segment between $0$ and $z$, then
$\lvert \int_0^1 (1 - s) f''(s z)\,\mathrm{d}s \rvert \le M / 2$. -/
theorem abs_hadamard_factor_two_rem_le {f : ℝ → ℝ} {z M : ℝ}
    (hM : ∀ t ∈ uIcc 0 z, |deriv (deriv f) t| ≤ M) :
    |∫ s in (0 : ℝ)..1, (1 - s) * deriv (deriv f) (s * z)| ≤ M / 2 := by
  have hle : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖(1 - s) * deriv (deriv f) (s * z)‖ ≤ (1 - s) * M := fun s hs ↦ by
    have hsz : s * z ∈ uIcc 0 z := by
      rcases le_total 0 z with hz | hz
      · rw [uIcc_of_le hz]; exact ⟨by nlinarith [hs.1, hz], by nlinarith [hs.2, hz]⟩
      · rw [uIcc_of_ge hz]; exact ⟨by nlinarith [hs.2, hz], by nlinarith [hs.1, hz]⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2)]
    exact mul_le_mul_of_nonneg_left (hM (s * z) hsz) (sub_nonneg.mpr hs.2)
  have hbound : ‖∫ s in (0 : ℝ)..1, (1 - s) * deriv (deriv f) (s * z)‖ ≤
      ∫ s in (0 : ℝ)..1, (1 - s) * M :=
    intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (ae_of_all _ fun s hs ↦ hle s ⟨hs.1.le, hs.2⟩)
      (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1)
  have hint : ∫ s in (0 : ℝ)..1, (1 - s) * M = M / 2 := by
    have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t ↦ -(1 - t) ^ 2 / 2 * M) ((1 - s) * M) s := fun s _ ↦ by
      have hsub : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) - t) (-1) s :=
        ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).congr_deriv (by ring)
      exact (((hsub.pow 2).neg.div_const 2).mul_const M).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1)]
    ring
  rw [Real.norm_eq_abs] at hbound
  exact hbound.trans_eq hint

section CollarCoordinateHelpers

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma hasFDerivAt_prod_inl (y : F) (z : ℝ) :
    HasFDerivAt (fun y' : F ↦ (y', z)) (ContinuousLinearMap.inl ℝ F ℝ) y := by
  refine ((hasFDerivAt_id y).prodMk (hasFDerivAt_const z y)).congr_fderiv ?_; ext <;> simp

private lemma hasFDerivAt_prod_inr (y : F) (z : ℝ) :
    HasFDerivAt (fun t : ℝ ↦ (y, t)) (ContinuousLinearMap.inr ℝ F ℝ) z := by
  refine ((hasFDerivAt_const y z).prodMk (hasFDerivAt_id z)).congr_fderiv ?_; ext <;> simp

private lemma fderiv_prod_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F × ℝ → G} {y : F} {z : ℝ} (hg : DifferentiableAt ℝ g (y, z)) (wF : F) (wz : ℝ) :
    fderiv ℝ g (y, z) (wF, wz) =
      fderiv ℝ (fun y' ↦ g (y', z)) y wF + wz • deriv (fun t ↦ g (y, t)) z := by
  have hdecomp : (wF, wz) = ContinuousLinearMap.inl ℝ F ℝ wF + wz • ((0 : F), (1 : ℝ)) := by
    ext <;> simp
  have hinl : HasFDerivAt (fun y' : F ↦ g (y', z))
      ((fderiv ℝ g (y, z)).comp (ContinuousLinearMap.inl ℝ F ℝ)) y :=
    hg.hasFDerivAt.comp y (hasFDerivAt_prod_inl y z)
  have hinr : HasDerivAt (fun t : ℝ ↦ g (y, t)) (fderiv ℝ g (y, z) ((0 : F), 1)) z := by
    simpa only [Function.comp_def, ContinuousLinearMap.inr_apply] using
      hg.hasFDerivAt.comp_hasDerivAt z (hasFDerivAt_prod_inr y z).hasDerivAt
  rw [hdecomp, map_add, map_smul, hinl.fderiv, ContinuousLinearMap.comp_apply, hinr.deriv]

private lemma directionalDerivOp_twice_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {w : E → E} (hu : ContDiff ℝ 2 u) (hw : Differentiable ℝ w) (p : E) :
    directionalDerivOp w (directionalDerivOp w u) p =
      fderiv ℝ (fderiv ℝ u) p (w p) (w p) + fderiv ℝ u p (fderiv ℝ w p (w p)) := by
  have hu1 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hu' : Differentiable ℝ (fderiv ℝ u) :=
    ((contDiff_succ_iff_fderiv.mp hu).2.2).differentiable one_ne_zero
  have hwu : Differentiable ℝ (directionalDerivOp w u) := by
    rw [directionalDerivOp_def w hu1]; exact hu'.clm_apply hw
  rw [directionalDerivOp_apply w hwu p, directionalDerivOp_def w hu1]
  change fderiv ℝ (fun q ↦ fderiv ℝ u q (w q)) p (w p) = _
  rw [fderiv_clm_apply (hu' p) (hw p)]; simp [add_comm]

private lemma snd_fderiv_prod_apply {g : F × ℝ → ℝ} {y : F} {z : ℝ}
    (hg : ContDiff ℝ 2 g) (wF : F) (wz : ℝ) :
    fderiv ℝ (fderiv ℝ g) (y, z) (wF, wz) (wF, wz) =
      fderiv ℝ (fderiv ℝ (fun y' ↦ g (y', z))) y wF wF +
        2 * wz * fderiv ℝ (fun y' ↦ deriv (fun t ↦ g (y', t)) z) y wF +
        wz ^ 2 * deriv (deriv (fun t ↦ g (y, t))) z := by
  have hsymm : fderiv ℝ (fderiv ℝ g) (y, z) (wF, 0) ((0 : F), wz) =
      fderiv ℝ (fderiv ℝ g) (y, z) ((0 : F), wz) (wF, 0) :=
    (hg.contDiffAt.isSymmSndFDerivAt (by simp)).eq (wF, 0) ((0 : F), wz)
  have hdecomp : (wF, wz) = (wF, (0 : ℝ)) + ((0 : F), wz) := by ext <;> simp
  have hfd_g : DifferentiableAt ℝ (fderiv ℝ g) (y, z) :=
    (((contDiff_succ_iff_fderiv.mp hg).2.2).differentiable one_ne_zero) (y, z)
  have h1 : fderiv ℝ (fderiv ℝ g) (y, z) (wF, 0) (wF, 0) =
      fderiv ℝ (fderiv ℝ (fun y' ↦ g (y', z))) y wF wF := by
    have hfun : (fun y' : F ↦ fderiv ℝ (fun y'' ↦ g (y'', z)) y' wF) =
        fun y' ↦ fderiv ℝ g (y', z) (wF, 0) := by
      ext y'; simpa using (fderiv_prod_apply ((hg.differentiable (by norm_num)) (y', z)) wF 0).symm
    have hpair : HasFDerivAt (fun y' : F ↦ fderiv ℝ g (y', z) (wF, 0))
        (((fderiv ℝ (fderiv ℝ g) (y, z)).comp (ContinuousLinearMap.inl ℝ F ℝ)).flip
          (wF, (0 : ℝ))) y := by
      simpa only [Function.comp_def, fderiv_const_apply, ContinuousLinearMap.comp_zero,
        zero_add] using (hfd_g.hasFDerivAt.comp y (hasFDerivAt_prod_inl y z)).clm_apply
          (hasFDerivAt_const (wF, (0 : ℝ)) y)
    have hg_y : ContDiff ℝ 2 (fun y'' : F ↦ g (y'', z)) :=
      hg.comp (contDiff_id.prodMk contDiff_const)
    have hfd_y : DifferentiableAt ℝ (fderiv ℝ (fun y'' ↦ g (y'', z))) y :=
      (((contDiff_succ_iff_fderiv.mp hg_y).2.2).differentiable one_ne_zero) y
    have hpair' : HasFDerivAt (fun y' : F ↦ fderiv ℝ (fun y'' ↦ g (y'', z)) y' wF)
        ((fderiv ℝ (fderiv ℝ (fun y'' ↦ g (y'', z))) y).flip wF) y := by
      simpa only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add] using
        hfd_y.hasFDerivAt.clm_apply (hasFDerivAt_const wF y)
    have heq := hpair.unique (by simpa only [hfun] using hpair')
    simpa using ContinuousLinearMap.ext_iff.mp heq wF
  have h2 : fderiv ℝ (fderiv ℝ g) (y, z) (wF, 0) ((0 : F), wz) =
      wz * fderiv ℝ (fun y' ↦ deriv (fun t ↦ g (y', t)) z) y wF := by
    have hfun : (fun y' : F ↦ deriv (fun t ↦ g (y', t)) z) =
        fun y' ↦ fderiv ℝ g (y', z) ((0 : F), 1) := by
      ext y'; simpa using (fderiv_prod_apply ((hg.differentiable (by norm_num)) (y', z)) 0 1).symm
    have hpair : HasFDerivAt (fun y' : F ↦ fderiv ℝ g (y', z) ((0 : F), 1))
        (((fderiv ℝ (fderiv ℝ g) (y, z)).comp (ContinuousLinearMap.inl ℝ F ℝ)).flip
          ((0 : F), (1 : ℝ))) y := by
      simpa only [Function.comp_def, fderiv_const_apply, ContinuousLinearMap.comp_zero,
        zero_add] using (hfd_g.hasFDerivAt.comp y (hasFDerivAt_prod_inl y z)).clm_apply
          (hasFDerivAt_const ((0 : F), (1 : ℝ)) y)
    rw [hfun, hpair.fderiv]
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply]
    rw [hsymm, show ((0 : F), wz) = wz • ((0 : F), (1 : ℝ)) by ext <;> simp, map_smul,
      smul_apply, smul_eq_mul]
    exact congrArg (wz * ·) ((hg.contDiffAt.isSymmSndFDerivAt (by simp)).eq ((0 : F), 1) (wF, 0))
  have h3 : fderiv ℝ (fderiv ℝ g) (y, z) ((0 : F), wz) ((0 : F), wz) =
      wz ^ 2 * deriv (deriv (fun t ↦ g (y, t))) z := by
    have hfun : deriv (fun t ↦ g (y, t)) = fun t ↦ fderiv ℝ g (y, t) ((0 : F), 1) := by
      ext t; simpa using (fderiv_prod_apply ((hg.differentiable (by norm_num)) (y, t)) 0 1).symm
    have hpair : HasFDerivAt (fun t : ℝ ↦ fderiv ℝ g (y, t) ((0 : F), 1))
        (((fderiv ℝ (fderiv ℝ g) (y, z)).comp (ContinuousLinearMap.inr ℝ F ℝ)).flip
          ((0 : F), (1 : ℝ))) z := by
      simpa only [Function.comp_def, fderiv_const_apply, ContinuousLinearMap.comp_zero,
        zero_add] using (hfd_g.hasFDerivAt.comp z (hasFDerivAt_prod_inr y z)).clm_apply
          (hasFDerivAt_const ((0 : F), (1 : ℝ)) z)
    have hd : deriv (deriv (fun t ↦ g (y, t))) z =
        fderiv ℝ (fderiv ℝ g) (y, z) ((0 : F), 1) ((0 : F), 1) := by
      rw [hfun, hpair.hasDerivAt.deriv]; simp
    rw [hd, show ((0 : F), wz) = wz • ((0 : F), (1 : ℝ)) by ext <;> simp]
    simp only [map_smul, smul_apply, smul_eq_mul]; ring
  calc fderiv ℝ (fderiv ℝ g) (y, z) (wF, wz) (wF, wz)
      = fderiv ℝ (fderiv ℝ g) (y, z) ((wF, 0) + ((0 : F), wz)) ((wF, 0) + ((0 : F), wz)) := by
        rw [← hdecomp]
    _ = fderiv ℝ (fderiv ℝ g) (y, z) (wF, 0) (wF, 0) +
          fderiv ℝ (fderiv ℝ g) (y, z) (wF, 0) ((0 : F), wz) +
          fderiv ℝ (fderiv ℝ g) (y, z) ((0 : F), wz) (wF, 0) +
          fderiv ℝ (fderiv ℝ g) (y, z) ((0 : F), wz) ((0 : F), wz) := by
        simp only [map_add, add_apply]; ring
    _ = fderiv ℝ (fderiv ℝ (fun y' ↦ g (y', z))) y wF wF +
          2 * wz * fderiv ℝ (fun y' ↦ deriv (fun t ↦ g (y', t)) z) y wF +
          wz ^ 2 * deriv (deriv (fun t ↦ g (y, t))) z := by
        rw [h1, ← hsymm, h2, h3]; ring

end CollarCoordinateHelpers

section StratonovichCollar

/-- Leading normal diffusion coefficient
$\alpha(y) = \frac{1}{2} \sum_i (\partial_z v_i^z(y, 0))^2 \ge 0$. -/
def collarAlpha {F ι : Type*} [Fintype ι] (v : ι → F × ℝ → F × ℝ) (y : F) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : ι, deriv (fun t ↦ (v i (y, t)).2) 0 ^ 2

/-- Definitional formula for `TauCeti.PDE.collarAlpha`. -/
lemma collarAlpha_def {F ι : Type*} [Fintype ι] (v : ι → F × ℝ → F × ℝ) (y : F) :
    collarAlpha v y = (1 / 2 : ℝ) * ∑ i : ι, deriv (fun t ↦ (v i (y, t)).2) 0 ^ 2 := rfl

lemma collarAlpha_nonneg {F ι : Type*} [Fintype ι] (v : ι → F × ℝ → F × ℝ) (y : F) :
    0 ≤ collarAlpha v y := by rw [collarAlpha]; positivity

/-- Hadamard normal Taylor remainder $\int_0^1 (1 - s) \partial_z^2 w^z(y, s z)\,\mathrm{d}s$
associated to a vector field `w : F × ℝ → F × ℝ`. -/
def collarNormalRem {F : Type*} (w : F × ℝ → F × ℝ) (p : F × ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, (1 - s) * deriv (deriv (fun t ↦ (w (p.1, t)).2)) (s * p.2)

/-- Definitional formula for `TauCeti.PDE.collarNormalRem`. -/
lemma collarNormalRem_def {F : Type*} (w : F × ℝ → F × ℝ) (p : F × ℝ) :
    collarNormalRem w p =
      ∫ s in (0 : ℝ)..1, (1 - s) * deriv (deriv (fun t ↦ (w (p.1, t)).2)) (s * p.2) := rfl

/-- Hadamard normal Taylor remainder for the second-order acceleration field $D w \cdot w$ of
`w : F × ℝ → F × ℝ`. -/
def collarAccelNormalRem {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w : F × ℝ → F × ℝ) (p : F × ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1,
    (1 - s) * deriv (deriv (fun t ↦ (fderiv ℝ w (p.1, t) (w (p.1, t))).2)) (s * p.2)

/-- Definitional formula for `TauCeti.PDE.collarAccelNormalRem`. -/
lemma collarAccelNormalRem_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w : F × ℝ → F × ℝ) (p : F × ℝ) :
    collarAccelNormalRem w p = ∫ s in (0 : ℝ)..1,
      (1 - s) * deriv (deriv (fun t ↦ (fderiv ℝ w (p.1, t) (w (p.1, t))).2)) (s * p.2) := rfl

variable {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

/-- Tangential boundary-restriction operator $L_y$ associated to vector fields `v₀` and `v` on
`F × ℝ`, restricted to the boundary fiber `F × {0}`. -/
def collarTangentialOp (v₀ : F × ℝ → F × ℝ) (v : ι → F × ℝ → F × ℝ) :
    (F → ℝ) →ₗ[ℝ] (F → ℝ) where
  toFun := ProbabilityTheory.stratonovichDriftOperator
    (directionalDerivOp fun y ↦ (v₀ (y, 0)).1)
    (fun i ↦ directionalDerivOp fun y ↦ (v i (y, 0)).1)
  map_add' f g := funext fun y ↦ ProbabilityTheory.stratonovichDriftOperator_add _ _ f g y
  map_smul' c f := funext fun y ↦ ProbabilityTheory.stratonovichDriftOperator_smul _ _ c f y

/-- Definitional formula for `TauCeti.PDE.collarTangentialOp`. -/
lemma collarTangentialOp_def (v₀ : F × ℝ → F × ℝ) (v : ι → F × ℝ → F × ℝ) :
    ⇑(collarTangentialOp v₀ v) = ProbabilityTheory.stratonovichDriftOperator
      (directionalDerivOp fun y ↦ (v₀ (y, 0)).1)
      (fun i ↦ directionalDerivOp fun y ↦ (v i (y, 0)).1) := rfl

@[simp, grind =] lemma collarTangentialOp_apply (v₀ : F × ℝ → F × ℝ) (v : ι → F × ℝ → F × ℝ)
    (g : F → ℝ) (y : F) :
    collarTangentialOp v₀ v g y = ProbabilityTheory.stratonovichDriftOperator
      (directionalDerivOp fun y' ↦ (v₀ (y', 0)).1)
      (fun i ↦ directionalDerivOp fun y' ↦ (v i (y', 0)).1) g y := rfl

/-- First-order tangential cross operator $\mathcal{D}_y$ associated to `v` along `F × {0}`. -/
def collarCrossOp (v : ι → F × ℝ → F × ℝ) : (F → ℝ) →ₗ[ℝ] (F → ℝ) where
  toFun g y := ∑ i : ι, deriv (fun t ↦ (v i (y, t)).2) 0 *
    directionalDerivOp (fun y' ↦ (v i (y', 0)).1) g y
  map_add' f g := funext fun y ↦
    by simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := funext fun y ↦ by
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Definitional formula for `TauCeti.PDE.collarCrossOp`. -/
lemma collarCrossOp_def (v : ι → F × ℝ → F × ℝ) (g : F → ℝ) :
    collarCrossOp v g = fun y ↦ ∑ i : ι, deriv (fun t ↦ (v i (y, t)).2) 0 *
      directionalDerivOp (fun y' ↦ (v i (y', 0)).1) g y := rfl

@[simp, grind =] lemma collarCrossOp_apply (v : ι → F × ℝ → F × ℝ) (g : F → ℝ) (y : F) :
    collarCrossOp v g y = ∑ i : ι, deriv (fun t ↦ (v i (y, t)).2) 0 *
      directionalDerivOp (fun y' ↦ (v i (y', 0)).1) g y := rfl

/-- Leading normal drift coefficient $\beta(y)$ in collar coordinates. -/
def collarBeta (v₀ : F × ℝ → F × ℝ) (v : ι → F × ℝ → F × ℝ) (y : F) : ℝ :=
  deriv (fun t ↦ (v₀ (y, t)).2) 0 + (1 / 2 : ℝ) * ∑ i : ι,
    (fderiv ℝ (fun y' ↦ deriv (fun t ↦ (v i (y', t)).2) 0) y (v i (y, 0)).1 +
      deriv (fun t ↦ (v i (y, t)).2) 0 ^ 2)

/-- Definitional formula for `TauCeti.PDE.collarBeta`. -/
lemma collarBeta_def (v₀ : F × ℝ → F × ℝ) (v : ι → F × ℝ → F × ℝ) (y : F) :
    collarBeta v₀ v y = deriv (fun t ↦ (v₀ (y, t)).2) 0 + (1 / 2 : ℝ) * ∑ i : ι,
      (fderiv ℝ (fun y' ↦ deriv (fun t ↦ (v i (y', t)).2) 0) y (v i (y, 0)).1 +
        deriv (fun t ↦ (v i (y, t)).2) 0 ^ 2) := rfl

private def fieldRemF (w : F × ℝ → F × ℝ) (p : F × ℝ) : F :=
  ∫ s in (0 : ℝ)..1, deriv (fun t ↦ (w (p.1, t)).1) (s * p.2)

private def fieldAccel (w : F × ℝ → F × ℝ) (p : F × ℝ) : F × ℝ := fderiv ℝ w p (w p)

private def fieldAccelRemF (w : F × ℝ → F × ℝ) (p : F × ℝ) : F :=
  ∫ s in (0 : ℝ)..1, deriv (fun t ↦ (fieldAccel w (p.1, t)).1) (s * p.2)

private lemma hadamard_fieldF [CompleteSpace F] {w : F × ℝ → F × ℝ} (hw : ContDiff ℝ 1 w)
    (y : F) (z : ℝ) : (w (y, z)).1 = (w (y, 0)).1 + z • fieldRemF w (y, z) := by
  have hwF : ContDiff ℝ 1 (fun t : ℝ ↦ (w (y, t)).1) :=
    (contDiff_fst.comp hw).comp (contDiff_const.prodMk contDiff_id)
  exact eq_add_of_sub_eq' (by simpa [fieldRemF] using hadamard_factor_one hwF z)

private lemma hadamard_fieldZ {w : F × ℝ → F × ℝ} (hw : ContDiff ℝ 2 w)
    (hwtan : ∀ y, (w (y, 0)).2 = 0) (y : F) (z : ℝ) :
    (w (y, z)).2 = z * deriv (fun t ↦ (w (y, t)).2) 0 + z ^ 2 * collarNormalRem w (y, z) := by
  have hwZ : ContDiff ℝ 2 (fun t ↦ (w (y, t)).2) :=
    (contDiff_snd.comp hw).comp (contDiff_const.prodMk contDiff_id)
  simpa [collarNormalRem, hwtan y] using hadamard_factor_two hwZ z

private lemma fderiv_fst_comp {w : F × ℝ → F × ℝ} (hw : Differentiable ℝ w) (p u : F × ℝ) :
    (fderiv ℝ w p u).1 = fderiv ℝ (fun q ↦ (w q).1) p u :=
  (congrArg (fun L ↦ L u) ((ContinuousLinearMap.fst ℝ F ℝ).hasFDerivAt.comp p
    (hw p).hasFDerivAt).fderiv).symm

private lemma fderiv_snd_comp {w : F × ℝ → F × ℝ} (hw : Differentiable ℝ w) (p u : F × ℝ) :
    (fderiv ℝ w p u).2 = fderiv ℝ (fun q ↦ (w q).2) p u :=
  (congrArg (fun L ↦ L u) ((ContinuousLinearMap.snd ℝ F ℝ).hasFDerivAt.comp p
    (hw p).hasFDerivAt).fderiv).symm

private lemma fieldAccel_fst_at_zero {w : F × ℝ → F × ℝ} (hw : ContDiff ℝ 2 w)
    (hwtan : ∀ y, (w (y, 0)).2 = 0) (y : F) :
    (fieldAccel w (y, 0)).1 = fderiv ℝ (fun y' ↦ (w (y', 0)).1) y (w (y, 0)).1 := by
  have hwF1 : Differentiable ℝ (fun p : F × ℝ ↦ (w p).1) :=
    (contDiff_fst.comp hw).differentiable (by norm_num)
  rw [fieldAccel, fderiv_fst_comp (hw.differentiable (by norm_num)),
    fderiv_prod_apply (hwF1 (y, 0)), hwtan y, zero_smul, add_zero]

private lemma fieldAccel_snd_at_zero {w : F × ℝ → F × ℝ} (hw : ContDiff ℝ 2 w)
    (hwtan : ∀ y, (w (y, 0)).2 = 0) (y : F) : (fieldAccel w (y, 0)).2 = 0 := by
  have hwZ1 : Differentiable ℝ (fun p : F × ℝ ↦ (w p).2) :=
    (contDiff_snd.comp hw).differentiable (by norm_num)
  rw [fieldAccel, fderiv_snd_comp (hw.differentiable (by norm_num)),
    fderiv_prod_apply (hwZ1 (y, 0)), hwtan y, zero_smul, add_zero,
    show (fun y' : F ↦ (w (y', 0)).2) = 0 from funext hwtan]
  simp

private lemma fieldAccel_snd_deriv_zero {w : F × ℝ → F × ℝ} (hw : ContDiff ℝ 2 w)
    (hwtan : ∀ y, (w (y, 0)).2 = 0) (y : F) :
    deriv (fun t ↦ (fieldAccel w (y, t)).2) 0 =
      fderiv ℝ (fun y' ↦ deriv (fun t ↦ (w (y', t)).2) 0) y (w (y, 0)).1 +
        deriv (fun t ↦ (w (y, t)).2) 0 ^ 2 := by
  have hw1 : Differentiable ℝ w := hw.differentiable (by norm_num)
  have hwZ : ContDiff ℝ 2 (fun p : F × ℝ ↦ (w p).2) := contDiff_snd.comp hw
  have hwZ1 : Differentiable ℝ (fun p : F × ℝ ↦ (w p).2) := hwZ.differentiable (by norm_num)
  have hwF : ContDiff ℝ 2 (fun p : F × ℝ ↦ (w p).1) := contDiff_fst.comp hw
  have haz : ∀ t, (fieldAccel w (y, t)).2 =
      fderiv ℝ (fun y' ↦ (w (y', t)).2) y (w (y, t)).1 +
        (w (y, t)).2 * deriv (fun s ↦ (w (y, s)).2) t := fun t ↦ by
    rw [fieldAccel, fderiv_snd_comp hw1, fderiv_prod_apply (hwZ1 (y, t)), smul_eq_mul]
  simp_rw [haz]
  have ht1 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ (fun y' ↦ (w (y', t)).2) y (w (y, t)).1)
      (fderiv ℝ (fun y' ↦ deriv (fun t ↦ (w (y', t)).2) 0) y (w (y, 0)).1) 0 := by
    have hfd_wZ : Differentiable ℝ (fderiv ℝ (fun p : F × ℝ ↦ (w p).2)) :=
      ((contDiff_succ_iff_fderiv.mp hwZ).2.2).differentiable one_ne_zero
    have hfun : ∀ t : ℝ, fderiv ℝ (fun y' ↦ (w (y', t)).2) y (w (y, t)).1 =
        fderiv ℝ (fun p : F × ℝ ↦ (w p).2) (y, t) ((w (y, t)).1, 0) := fun t ↦ by
      symm; simpa using fderiv_prod_apply (hwZ1 (y, t)) (w (y, t)).1 0
    simp_rw [hfun]
    have hinr : HasDerivAt (fun t : ℝ ↦ (y, t)) ((0 : F), (1 : ℝ)) 0 := by
      simpa using (hasFDerivAt_prod_inr y 0).hasDerivAt
    have hpair : HasDerivAt (fun t : ℝ ↦ fderiv ℝ (fun p : F × ℝ ↦ (w p).2) (y, t))
        (fderiv ℝ (fderiv ℝ (fun p : F × ℝ ↦ (w p).2)) (y, 0) ((0 : F), (1 : ℝ))) 0 :=
      (hfd_wZ (y, 0)).hasFDerivAt.comp_hasDerivAt 0 hinr
    have hwFt : DifferentiableAt ℝ (fun t : ℝ ↦ (w (y, t)).1) 0 :=
      ((hwF.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)) 0
    have hvec : HasDerivAt (fun t : ℝ ↦ ((w (y, t)).1, (0 : ℝ)))
        (deriv (fun t ↦ (w (y, t)).1) 0, (0 : ℝ)) 0 := by
      simpa only [Function.comp_def, ContinuousLinearMap.inl_apply] using
        ((ContinuousLinearMap.inl ℝ F ℝ).hasFDerivAt.comp_hasDerivAt 0 hwFt.hasDerivAt)
    have hclm := hpair.clm_apply hvec
    have hzero_vec : fderiv ℝ (fun p : F × ℝ ↦ (w p).2) (y, 0)
        (deriv (fun t ↦ (w (y, t)).1) 0, (0 : ℝ)) = 0 := by
      rw [fderiv_prod_apply (hwZ1 (y, 0)), show (fun y' : F ↦ (w (y', 0)).2) = 0 from funext hwtan]
      simp
    have hcross : fderiv ℝ (fderiv ℝ (fun p : F × ℝ ↦ (w p).2)) (y, 0)
        ((0 : F), (1 : ℝ)) ((w (y, 0)).1, (0 : ℝ)) =
        fderiv ℝ (fun y' ↦ deriv (fun t ↦ (w (y', t)).2) 0) y (w (y, 0)).1 := by
      rw [(hwZ.contDiffAt.isSymmSndFDerivAt (by simp)).eq ((0 : F), 1) ((w (y, 0)).1, 0)]
      have hfun' : (fun y' : F ↦ deriv (fun t ↦ (w (y', t)).2) 0) =
          fun y' ↦ fderiv ℝ (fun p : F × ℝ ↦ (w p).2) (y', 0) ((0 : F), 1) := by
        ext y'; symm; simpa using fderiv_prod_apply (hwZ1 (y', 0)) 0 1
      have hpair' :
          HasFDerivAt (fun y' : F ↦ fderiv ℝ (fun p : F × ℝ ↦ (w p).2) (y', 0) ((0 : F), 1))
            (((fderiv ℝ (fderiv ℝ (fun p : F × ℝ ↦ (w p).2)) (y, 0)).comp
              (ContinuousLinearMap.inl ℝ F ℝ)).flip ((0 : F), (1 : ℝ))) y := by
        simpa only [Function.comp_def, fderiv_const_apply, ContinuousLinearMap.comp_zero,
          zero_add] using ((hfd_wZ (y, 0)).hasFDerivAt.comp y (hasFDerivAt_prod_inl y 0)).clm_apply
            (hasFDerivAt_const ((0 : F), (1 : ℝ)) y)
      rw [hfun', hpair'.fderiv]; simp
    refine hclm.congr_deriv ?_; rw [hcross, hzero_vec, add_zero]
  have ht2 : HasDerivAt (fun t : ℝ ↦ (w (y, t)).2 * deriv (fun s ↦ (w (y, s)).2) t)
      (deriv (fun t ↦ (w (y, t)).2) 0 ^ 2) 0 := by
    have h1d : ContDiff ℝ 2 (fun s : ℝ ↦ (w (y, s)).2) :=
      hwZ.comp (contDiff_const.prodMk contDiff_id)
    have hZt := (h1d.differentiable (by norm_num)) 0
    have hZt2 := ((contDiff_succ_iff_deriv.mp h1d).2.2.differentiable one_ne_zero) 0
    refine (hZt.hasDerivAt.mul hZt2.hasDerivAt).congr_deriv ?_
    rw [hwtan y, zero_mul, add_zero, sq]
  exact (ht1.add ht2).deriv

private lemma contDiff_fieldAccel {w : F × ℝ → F × ℝ} (hw : ContDiff ℝ 3 w) :
    ContDiff ℝ 2 (fieldAccel w) := by
  have hw2 : ContDiff ℝ 2 w := hw.of_le (by norm_num)
  have hfd : ContDiff ℝ 2 (fderiv ℝ w) := (contDiff_succ_iff_fderiv.mp hw).2.2
  exact hfd.clm_apply hw2

private lemma fieldAccel_hadamard_fst [CompleteSpace F] {w : F × ℝ → F × ℝ}
    (hw : ContDiff ℝ 3 w) (hwtan : ∀ y, (w (y, 0)).2 = 0) (y : F) (z : ℝ) :
    (fieldAccel w (y, z)).1 =
      fderiv ℝ (fun y' ↦ (w (y', 0)).1) y (w (y, 0)).1 + z • fieldAccelRemF w (y, z) := by
  have hw2 : ContDiff ℝ 2 w := hw.of_le (by norm_num)
  rw [← fieldAccel_fst_at_zero hw2 hwtan y]
  have haF : ContDiff ℝ 1 (fun t : ℝ ↦ (fieldAccel w (y, t)).1) :=
    (contDiff_fst.comp ((contDiff_fieldAccel hw).of_le (by norm_num))).comp
      (contDiff_const.prodMk contDiff_id)
  exact eq_add_of_sub_eq' (by simpa [fieldAccelRemF] using hadamard_factor_one haF z)

private lemma fieldAccel_hadamard_snd {w : F × ℝ → F × ℝ}
    (hw : ContDiff ℝ 3 w) (hwtan : ∀ y, (w (y, 0)).2 = 0) (y : F) (z : ℝ) :
    (fieldAccel w (y, z)).2 =
      z * (fderiv ℝ (fun y' ↦ deriv (fun t ↦ (w (y', t)).2) 0) y (w (y, 0)).1 +
        deriv (fun t ↦ (w (y, t)).2) 0 ^ 2) + z ^ 2 * collarAccelNormalRem w (y, z) := by
  have hw2 : ContDiff ℝ 2 w := hw.of_le (by norm_num)
  have haZ : ContDiff ℝ 2 (fun t : ℝ ↦ (fieldAccel w (y, t)).2) :=
    (contDiff_snd.comp (contDiff_fieldAccel hw)).comp (contDiff_const.prodMk contDiff_id)
  have h2 := hadamard_factor_two haZ z
  rw [fieldAccel_snd_at_zero hw2 hwtan y, fieldAccel_snd_deriv_zero hw2 hwtan y, zero_add] at h2
  have hrem : collarAccelNormalRem w (y, z) =
      ∫ s in (0 : ℝ)..1, (1 - s) * deriv (deriv (fun t ↦ (fieldAccel w (y, t)).2)) (s * z) := by
    simp only [collarAccelNormalRem_def, fieldAccel]
  rwa [← hrem] at h2

private lemma stratonovich_single_alg
    (uyy uy_r0 uy_rr uy_00 uy_af dyz_0 dyz_r dyz_w uzz uz wz' rZ raZ wz_acc z : ℝ) :
    (uyy + 2 * z * uy_r0 + z ^ 2 * uy_rr +
        2 * (z * wz' * dyz_0 + z ^ 2 * (wz' * dyz_r + rZ * dyz_w)) +
        (z * wz' + z ^ 2 * rZ) ^ 2 * uzz) +
        ((uy_00 + z * uy_af) + (z * wz_acc + z ^ 2 * raZ) * uz) =
      (uyy + uy_00) + z ^ 2 * wz' ^ 2 * uzz + z * wz_acc * uz + 2 * z * (wz' * dyz_0) +
        z * (2 * uy_r0 + z * uy_rr + uy_af) +
        z ^ 2 * (2 * (wz' * dyz_r + rZ * dyz_w) + raZ * uz) +
        z ^ 3 * (2 * wz' * rZ + z * rZ ^ 2) * uzz := by ring

private lemma stratonovich_single_lhs {w : F × ℝ → F × ℝ} [CompleteSpace F]
    (hw : ContDiff ℝ 3 w) (hwtan : ∀ y, (w (y, 0)).2 = 0)
    {u : F × ℝ → ℝ} (hu : ContDiff ℝ 2 u) (y : F) (z : ℝ) :
    directionalDerivOp w (directionalDerivOp w u) (y, z) =
      (fderiv ℝ (fderiv ℝ (fun y' ↦ u (y', z))) y (w (y, z)).1 (w (y, z)).1 +
        2 * (w (y, z)).2 * fderiv ℝ (fun y' ↦ deriv (fun t ↦ u (y', t)) z) y (w (y, z)).1 +
        (w (y, z)).2 ^ 2 * deriv (deriv (fun t ↦ u (y, t))) z) +
      ((fderiv ℝ (fun y' ↦ u (y', z)) y (fderiv ℝ (fun y' ↦ (w (y', 0)).1) y (w (y, 0)).1) +
        z * fderiv ℝ (fun y' ↦ u (y', z)) y (fieldAccelRemF w (y, z))) +
      (z * (fderiv ℝ (fun y' ↦ deriv (fun t ↦ (w (y', t)).2) 0) y (w (y, 0)).1 +
          deriv (fun t ↦ (w (y, t)).2) 0 ^ 2) + z ^ 2 * collarAccelNormalRem w (y, z)) *
        deriv (fun t ↦ u (y, t)) z) := by
  have hu1 : Differentiable ℝ u := hu.differentiable (by norm_num)
  rw [directionalDerivOp_twice_apply hu (hw.differentiable (by norm_num)) (y, z),
    snd_fderiv_prod_apply hu (w (y, z)).1 (w (y, z)).2]
  change _ + fderiv ℝ u (y, z) (fieldAccel w (y, z)) = _
  rw [fderiv_prod_apply (hu1 (y, z)) (fieldAccel w (y, z)).1 (fieldAccel w (y, z)).2,
    smul_eq_mul, fieldAccel_hadamard_fst hw hwtan y z, fieldAccel_hadamard_snd hw hwtan y z,
    map_add, map_smul, smul_eq_mul]

private lemma stratonovich_single_quadF [CompleteSpace F] {w : F × ℝ → F × ℝ}
    (hw : ContDiff ℝ 1 w) {u : F × ℝ → ℝ} (hu : ContDiff ℝ 2 u) (y : F) (z : ℝ) :
    fderiv ℝ (fderiv ℝ (fun y' ↦ u (y', z))) y (w (y, z)).1 (w (y, z)).1 =
      fderiv ℝ (fderiv ℝ (fun y' ↦ u (y', z))) y (w (y, 0)).1 (w (y, 0)).1 +
        2 * z * fderiv ℝ (fderiv ℝ (fun y' ↦ u (y', z))) y (w (y, 0)).1 (fieldRemF w (y, z)) +
        z ^ 2 * fderiv ℝ (fderiv ℝ (fun y' ↦ u (y', z))) y (fieldRemF w (y, z))
          (fieldRemF w (y, z)) := by
  have hu_y : ContDiff ℝ 2 (fun y' ↦ u (y', z)) := hu.comp (contDiff_id.prodMk contDiff_const)
  have hsymm_y := ((hu_y.contDiffAt (x := y)).isSymmSndFDerivAt (by simp)).eq
    (fieldRemF w (y, z)) (w (y, 0)).1
  have hF := hadamard_fieldF hw y z
  simp only [hF, map_add, add_apply, map_smul, smul_apply, smul_eq_mul, hsymm_y]; ring

private lemma stratonovich_single_crossF [CompleteSpace F] {w : F × ℝ → F × ℝ}
    (hw : ContDiff ℝ 2 w) (hwtan : ∀ y, (w (y, 0)).2 = 0)
    (u : F × ℝ → ℝ) (y : F) (z : ℝ) :
    (w (y, z)).2 * fderiv ℝ (fun y' ↦ deriv (fun t ↦ u (y', t)) z) y (w (y, z)).1 =
      z * deriv (fun t ↦ (w (y, t)).2) 0 *
          fderiv ℝ (fun y' ↦ deriv (fun t ↦ u (y', t)) z) y (w (y, 0)).1 +
        z ^ 2 * (deriv (fun t ↦ (w (y, t)).2) 0 *
            fderiv ℝ (fun y' ↦ deriv (fun t ↦ u (y', t)) z) y (fieldRemF w (y, z)) +
          collarNormalRem w (y, z) *
            fderiv ℝ (fun y' ↦ deriv (fun t ↦ u (y', t)) z) y (w (y, z)).1) := by
  have hF := hadamard_fieldF (hw.of_le (by norm_num)) y z
  have hZ := hadamard_fieldZ hw hwtan y z
  have hdz1 : fderiv ℝ (fun y' ↦ deriv (fun t ↦ u (y', t)) z) y (w (y, z)).1 =
      fderiv ℝ (fun y' ↦ deriv (fun t ↦ u (y', t)) z) y (w (y, 0)).1 +
        z * fderiv ℝ (fun y' ↦ deriv (fun t ↦ u (y', t)) z) y (fieldRemF w (y, z)) := by
    conv_lhs => rw [hF]
    rw [map_add, map_smul, smul_eq_mul]
  rw [hZ]
  calc (z * deriv (fun t ↦ (w (y, t)).2) 0 + z ^ 2 * collarNormalRem w (y, z)) *
        fderiv ℝ (fun y' ↦ deriv (fun t ↦ u (y', t)) z) y (w (y, z)).1
      = z * deriv (fun t ↦ (w (y, t)).2) 0 *
          fderiv ℝ (fun y' ↦ deriv (fun t ↦ u (y', t)) z) y (w (y, z)).1 +
        z ^ 2 * collarNormalRem w (y, z) *
          fderiv ℝ (fun y' ↦ deriv (fun t ↦ u (y', t)) z) y (w (y, z)).1 := by ring
    _ = _ := by rw [hdz1]; ring

private lemma stratonovich_single_expansion [CompleteSpace F]
    {w : F × ℝ → F × ℝ} (hw : ContDiff ℝ 3 w) (hwtan : ∀ y, (w (y, 0)).2 = 0)
    {u : F × ℝ → ℝ} (hu : ContDiff ℝ 2 u) (y : F) (z : ℝ) :
    directionalDerivOp w (directionalDerivOp w u) (y, z) =
      directionalDerivOp (fun y' ↦ (w (y', 0)).1)
        (directionalDerivOp (fun y' ↦ (w (y', 0)).1) (fun y' ↦ u (y', z))) y +
        z ^ 2 * (deriv (fun t ↦ (w (y, t)).2) 0 ^ 2) * deriv (deriv (fun t ↦ u (y, t))) z +
        z * (fderiv ℝ (fun y' ↦ deriv (fun t ↦ (w (y', t)).2) 0) y (w (y, 0)).1 +
          deriv (fun t ↦ (w (y, t)).2) 0 ^ 2) * deriv (fun t ↦ u (y, t)) z +
        2 * z * (deriv (fun t ↦ (w (y, t)).2) 0 *
          directionalDerivOp (fun y' ↦ (w (y', 0)).1)
            (fun y' ↦ deriv (fun t ↦ u (y', t)) z) y) +
        z * (2 * fderiv ℝ (fderiv ℝ (fun y' ↦ u (y', z))) y (w (y, 0)).1 (fieldRemF w (y, z)) +
          z * fderiv ℝ (fderiv ℝ (fun y' ↦ u (y', z))) y (fieldRemF w (y, z))
            (fieldRemF w (y, z)) +
          fderiv ℝ (fun y' ↦ u (y', z)) y (fieldAccelRemF w (y, z))) +
        z ^ 2 * (2 * (deriv (fun t ↦ (w (y, t)).2) 0 *
            fderiv ℝ (fun y' ↦ deriv (fun t ↦ u (y', t)) z) y (fieldRemF w (y, z)) +
          collarNormalRem w (y, z) *
            fderiv ℝ (fun y' ↦ deriv (fun t ↦ u (y', t)) z) y (w (y, z)).1) +
          collarAccelNormalRem w (y, z) * deriv (fun t ↦ u (y, t)) z) +
        z ^ 3 * (2 * deriv (fun t ↦ (w (y, t)).2) 0 * collarNormalRem w (y, z) +
          z * collarNormalRem w (y, z) ^ 2) * deriv (deriv (fun t ↦ u (y, t))) z := by
  have hw2 : ContDiff ℝ 2 w := hw.of_le (by norm_num)
  have hu1 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hu_y : ContDiff ℝ 2 (fun y' ↦ u (y', z)) := hu.comp (contDiff_id.prodMk contDiff_const)
  have hder_y : Differentiable ℝ (fun y' ↦ deriv (fun t ↦ u (y', t)) z) := by
    have hfun : (fun y' ↦ deriv (fun t ↦ u (y', t)) z) = fun y' ↦ fderiv ℝ u (y', z) (0, 1) := by
      ext y'; symm; simpa using fderiv_prod_apply (hu1 (y', z)) 0 1
    rw [hfun]
    have hfd_u : Differentiable ℝ (fderiv ℝ u) :=
      ((contDiff_succ_iff_fderiv.mp hu).2.2).differentiable one_ne_zero
    exact (hfd_u.comp (differentiable_id.prodMk (differentiable_const z))).clm_apply
      (differentiable_const (0, 1))
  have hly : directionalDerivOp (fun y' ↦ (w (y', 0)).1)
      (directionalDerivOp (fun y' ↦ (w (y', 0)).1) (fun y' ↦ u (y', z))) y =
      fderiv ℝ (fderiv ℝ (fun y' ↦ u (y', z))) y (w (y, 0)).1 (w (y, 0)).1 +
        fderiv ℝ (fun y' ↦ u (y', z)) y (fderiv ℝ (fun y' ↦ (w (y', 0)).1) y (w (y, 0)).1) :=
    directionalDerivOp_twice_apply hu_y
      (((contDiff_fst.comp hw2).comp (contDiff_id.prodMk contDiff_const)).differentiable
        (by norm_num)) y
  rw [stratonovich_single_lhs hw hwtan hu y z,
    stratonovich_single_quadF (hw2.of_le (by norm_num)) hu y z,
    mul_assoc 2 (w (y, z)).2,
    stratonovich_single_crossF hw2 hwtan u y z,
    hadamard_fieldZ hw2 hwtan y z,
    directionalDerivOp_apply _ hder_y y, hly]
  exact stratonovich_single_alg
    (fderiv ℝ (fderiv ℝ (fun y' ↦ u (y', z))) y (w (y, 0)).1 (w (y, 0)).1)
    (fderiv ℝ (fderiv ℝ (fun y' ↦ u (y', z))) y (w (y, 0)).1 (fieldRemF w (y, z)))
    (fderiv ℝ (fderiv ℝ (fun y' ↦ u (y', z))) y (fieldRemF w (y, z)) (fieldRemF w (y, z)))
    (fderiv ℝ (fun y' ↦ u (y', z)) y (fderiv ℝ (fun y' ↦ (w (y', 0)).1) y (w (y, 0)).1))
    (fderiv ℝ (fun y' ↦ u (y', z)) y (fieldAccelRemF w (y, z)))
    (fderiv ℝ (fun y' ↦ deriv (fun t ↦ u (y', t)) z) y (w (y, 0)).1)
    (fderiv ℝ (fun y' ↦ deriv (fun t ↦ u (y', t)) z) y (fieldRemF w (y, z)))
    (fderiv ℝ (fun y' ↦ deriv (fun t ↦ u (y', t)) z) y (w (y, z)).1)
    (deriv (deriv (fun t ↦ u (y, t))) z)
    (deriv (fun t ↦ u (y, t)) z)
    (deriv (fun t ↦ (w (y, t)).2) 0)
    (collarNormalRem w (y, z))
    (collarAccelNormalRem w (y, z))
    (fderiv ℝ (fun y' ↦ deriv (fun t ↦ (w (y', t)).2) 0) y (w (y, 0)).1 +
      deriv (fun t ↦ (w (y, t)).2) 0 ^ 2)
    z

private def collarRemKy (v₀ : F × ℝ → F × ℝ) (v : ι → F × ℝ → F × ℝ)
    (u : F × ℝ → ℝ) (p : F × ℝ) : ℝ :=
  fderiv ℝ (fun y' ↦ u (y', p.2)) p.1 (fieldRemF v₀ p) +
    (1 / 2 : ℝ) * ∑ i : ι,
      (2 * fderiv ℝ (fderiv ℝ (fun y' ↦ u (y', p.2))) p.1 (v i (p.1, 0)).1 (fieldRemF (v i) p) +
        p.2 * fderiv ℝ (fderiv ℝ (fun y' ↦ u (y', p.2))) p.1 (fieldRemF (v i) p)
          (fieldRemF (v i) p) +
        fderiv ℝ (fun y' ↦ u (y', p.2)) p.1 (fieldAccelRemF (v i) p))

private def collarRemNy (v₀ : F × ℝ → F × ℝ) (v : ι → F × ℝ → F × ℝ)
    (g : F × ℝ → ℝ) (p : F × ℝ) : ℝ :=
  collarNormalRem v₀ p * g p +
    (1 / 2 : ℝ) * ∑ i : ι,
      (2 * (deriv (fun t ↦ (v i (p.1, t)).2) 0 *
          fderiv ℝ (fun y' ↦ g (y', p.2)) p.1 (fieldRemF (v i) p) +
        collarNormalRem (v i) p * fderiv ℝ (fun y' ↦ g (y', p.2)) p.1 (v i p).1) +
        collarAccelNormalRem (v i) p * g p)

private def collarRemSigma (v : ι → F × ℝ → F × ℝ) (p : F × ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : ι,
    (2 * deriv (fun t ↦ (v i (p.1, t)).2) 0 * collarNormalRem (v i) p +
      p.2 * collarNormalRem (v i) p ^ 2)

/-- **Tangent-degenerate Stratonovich collar expansion**: any Stratonovich generator
$L = V_0 + \frac{1}{2} \sum_i X_i^2$ whose vector fields are $C^3$ and tangent to $F \times \{0\}$
decomposes on $C^2(F \times \mathbb{R})$ as `collarHomogeneousOp (collarTangentialOp v₀ v)
(collarCrossOp v) (collarAlpha v) (collarBeta v₀ v) u p + collarRemainderOp Ky Ny σ u p`
with explicit tangential differential remainder operators `Ky`, `Ny` and coefficient `σ`. -/
theorem stratonovichCollarExpansion [CompleteSpace F]
    {v₀ : F × ℝ → F × ℝ} {v : ι → F × ℝ → F × ℝ}
    (hv₀ : ContDiff ℝ 3 v₀) (hv : ∀ i, ContDiff ℝ 3 (v i))
    (hv₀_tan : ∀ y, (v₀ (y, 0)).2 = 0) (hv_tan : ∀ i y, (v i (y, 0)).2 = 0) :
    ∃ (Ky Ny : (F × ℝ → ℝ) → F × ℝ → ℝ) (σ : F × ℝ → ℝ),
      ∀ (u : F × ℝ → ℝ), ContDiff ℝ 2 u → ∀ p : F × ℝ,
        ProbabilityTheory.stratonovichDriftOperator (directionalDerivOp v₀)
            (fun i ↦ directionalDerivOp (v i)) u p =
          collarHomogeneousOp (collarTangentialOp v₀ v) (collarCrossOp v)
            (collarAlpha v) (collarBeta v₀ v) u p +
          collarRemainderOp Ky Ny σ u p := by
  refine ⟨collarRemKy v₀ v, collarRemNy v₀ v, collarRemSigma v, fun u hu ⟨y, z⟩ ↦ ?_⟩
  have hu1 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hu_y : Differentiable ℝ (fun y' ↦ u (y', z)) :=
    (hu.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num)
  have hv₀_drift : directionalDerivOp v₀ u (y, z) =
      directionalDerivOp (fun y' ↦ (v₀ (y', 0)).1) (fun y' ↦ u (y', z)) y +
        z * deriv (fun t ↦ (v₀ (y, t)).2) 0 * deriv (fun t ↦ u (y, t)) z +
        z * fderiv ℝ (fun y' ↦ u (y', z)) y (fieldRemF v₀ (y, z)) +
        z ^ 2 * collarNormalRem v₀ (y, z) * deriv (fun t ↦ u (y, t)) z := by
    rw [directionalDerivOp_apply _ hu1 (y, z), fderiv_prod_apply (hu1 (y, z)),
      directionalDerivOp_apply _ hu_y y, hadamard_fieldF (hv₀.of_le (by norm_num)) y z,
      hadamard_fieldZ (hv₀.of_le (by norm_num)) hv₀_tan y z, map_add, map_smul, smul_eq_mul,
      smul_eq_mul]
    ring
  rw [ProbabilityTheory.stratonovichDriftOperator_apply, hv₀_drift]
  simp_rw [fun i ↦ stratonovich_single_expansion (hv i) (hv_tan i) hu y z]
  rw [Finset.mul_sum]
  symm
  calc collarHomogeneousOp (collarTangentialOp v₀ v) (collarCrossOp v)
        (collarAlpha v) (collarBeta v₀ v) u (y, z) +
      collarRemainderOp (collarRemKy v₀ v) (collarRemNy v₀ v) (collarRemSigma v) u (y, z)
      = (directionalDerivOp (fun y' ↦ (v₀ (y', 0)).1) (fun y' ↦ u (y', z)) y +
            z * deriv (fun t ↦ (v₀ (y, t)).2) 0 * deriv (fun t ↦ u (y, t)) z +
            z * fderiv ℝ (fun y' ↦ u (y', z)) y (fieldRemF v₀ (y, z)) +
            z ^ 2 * collarNormalRem v₀ (y, z) * deriv (fun t ↦ u (y, t)) z) +
          ((1 / 2 : ℝ) * ∑ i : ι, directionalDerivOp (fun y' ↦ (v i (y', 0)).1)
              (directionalDerivOp (fun y' ↦ (v i (y', 0)).1) (fun y' ↦ u (y', z))) y +
            z ^ 2 * ((1 / 2 : ℝ) * ∑ i : ι, deriv (fun t ↦ (v i (y, t)).2) 0 ^ 2) *
              deriv (deriv (fun t ↦ u (y, t))) z +
            z * ((1 / 2 : ℝ) * ∑ i : ι,
              (fderiv ℝ (fun y' ↦ deriv (fun t ↦ (v i (y', t)).2) 0) y (v i (y, 0)).1 +
                deriv (fun t ↦ (v i (y, t)).2) 0 ^ 2)) * deriv (fun t ↦ u (y, t)) z +
            z * (∑ i : ι, deriv (fun t ↦ (v i (y, t)).2) 0 *
              directionalDerivOp (fun y' ↦ (v i (y', 0)).1)
                (fun y' ↦ deriv (fun t ↦ u (y', t)) z) y) +
            z * ((1 / 2 : ℝ) * ∑ i : ι,
              (2 * fderiv ℝ (fderiv ℝ (fun y' ↦ u (y', z))) y (v i (y, 0)).1
                  (fieldRemF (v i) (y, z)) +
                z * fderiv ℝ (fderiv ℝ (fun y' ↦ u (y', z))) y (fieldRemF (v i) (y, z))
                  (fieldRemF (v i) (y, z)) +
                fderiv ℝ (fun y' ↦ u (y', z)) y (fieldAccelRemF (v i) (y, z)))) +
            z ^ 2 * ((1 / 2 : ℝ) * ∑ i : ι,
              (2 * (deriv (fun t ↦ (v i (y, t)).2) 0 *
                  fderiv ℝ (fun y' ↦ deriv (fun t ↦ u (y', t)) z) y (fieldRemF (v i) (y, z)) +
                collarNormalRem (v i) (y, z) *
                  fderiv ℝ (fun y' ↦ deriv (fun t ↦ u (y', t)) z) y (v i (y, z)).1) +
                collarAccelNormalRem (v i) (y, z) * deriv (fun t ↦ u (y, t)) z)) +
            z ^ 3 * ((1 / 2 : ℝ) * ∑ i : ι,
              (2 * deriv (fun t ↦ (v i (y, t)).2) 0 * collarNormalRem (v i) (y, z) +
                z * collarNormalRem (v i) (y, z) ^ 2)) *
              deriv (deriv (fun t ↦ u (y, t))) z) := by
        simp only [collarHomogeneousOp_apply, collarRemainderOp_apply, collarTangentialOp,
          LinearMap.coe_mk, AddHom.coe_mk, ProbabilityTheory.stratonovichDriftOperator_apply,
          collarCrossOp, collarAlpha, collarBeta, collarRemKy, collarRemNy, collarRemSigma]
        ring
    _ = (directionalDerivOp (fun y' ↦ (v₀ (y', 0)).1) (fun y' ↦ u (y', z)) y +
            z * deriv (fun t ↦ (v₀ (y, t)).2) 0 * deriv (fun t ↦ u (y, t)) z +
            z * fderiv ℝ (fun y' ↦ u (y', z)) y (fieldRemF v₀ (y, z)) +
            z ^ 2 * collarNormalRem v₀ (y, z) * deriv (fun t ↦ u (y, t)) z) +
          ∑ i : ι, (1 / 2 : ℝ) * _ := by
        congr 1
        simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Normal linear-coordinate expansion: $L(z)(y, z) = z \beta(y) + O(z^2)$. -/
theorem stratonovichDriftOperator_snd_eq [CompleteSpace F]
    {v₀ : F × ℝ → F × ℝ} {v : ι → F × ℝ → F × ℝ}
    (hv₀ : ContDiff ℝ 3 v₀) (hv : ∀ i, ContDiff ℝ 3 (v i))
    (hv₀_tan : ∀ y, (v₀ (y, 0)).2 = 0) (hv_tan : ∀ i y, (v i (y, 0)).2 = 0)
    (y : F) (z : ℝ) :
    ProbabilityTheory.stratonovichDriftOperator (directionalDerivOp v₀)
        (fun i ↦ directionalDerivOp (v i)) (fun p : F × ℝ ↦ p.2) (y, z) =
      z * collarBeta v₀ v y +
        z ^ 2 * (collarNormalRem v₀ (y, z) +
          (1 / 2 : ℝ) * ∑ i : ι, collarAccelNormalRem (v i) (y, z)) := by
  have hv₀_drift : directionalDerivOp v₀ (fun p : F × ℝ ↦ p.2) (y, z) =
      z * deriv (fun t ↦ (v₀ (y, t)).2) 0 + z ^ 2 * collarNormalRem v₀ (y, z) := by
    rw [directionalDerivOp_apply _ differentiable_snd (y, z),
      fderiv_prod_apply (differentiable_snd (y, z))]
    simpa using hadamard_fieldZ (hv₀.of_le (by norm_num)) hv₀_tan y z
  have hsingle : ∀ i, directionalDerivOp (v i) (directionalDerivOp (v i) (fun p : F × ℝ ↦ p.2))
      (y, z) =
      z * (fderiv ℝ (fun y' ↦ deriv (fun t ↦ (v i (y', t)).2) 0) y (v i (y, 0)).1 +
          deriv (fun t ↦ (v i (y, t)).2) 0 ^ 2) +
        z ^ 2 * collarAccelNormalRem (v i) (y, z) := fun i ↦ by
    simpa [directionalDerivOp_const] using stratonovich_single_expansion (hv i) (hv_tan i)
      contDiff_snd y z
  rw [ProbabilityTheory.stratonovichDriftOperator_apply, hv₀_drift]
  simp_rw [hsingle, collarBeta]
  symm
  calc z * (deriv (fun t ↦ (v₀ (y, t)).2) 0 + (1 / 2 : ℝ) * ∑ i : ι,
          (fderiv ℝ (fun y' ↦ deriv (fun t ↦ (v i (y', t)).2) 0) y (v i (y, 0)).1 +
            deriv (fun t ↦ (v i (y, t)).2) 0 ^ 2)) +
        z ^ 2 * (collarNormalRem v₀ (y, z) +
          (1 / 2 : ℝ) * ∑ i : ι, collarAccelNormalRem (v i) (y, z))
      = (z * deriv (fun t ↦ (v₀ (y, t)).2) 0 + z ^ 2 * collarNormalRem v₀ (y, z)) +
          ((1 / 2 : ℝ) * (z * ∑ i : ι,
            (fderiv ℝ (fun y' ↦ deriv (fun t ↦ (v i (y', t)).2) 0) y (v i (y, 0)).1 +
              deriv (fun t ↦ (v i (y, t)).2) 0 ^ 2)) +
            (1 / 2 : ℝ) * (z ^ 2 * ∑ i : ι, collarAccelNormalRem (v i) (y, z))) := by ring
    _ = (z * deriv (fun t ↦ (v₀ (y, t)).2) 0 + z ^ 2 * collarNormalRem v₀ (y, z)) +
          (1 / 2 : ℝ) * ∑ i : ι, _ := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Normal quadratic carré du champ expansion: $\Gamma_L(z, z)(y, z) = z^2 \alpha(y) + O(z^3)$. -/
theorem bilinearCarreDuChamp_snd_eq
    {v₀ : F × ℝ → F × ℝ} {v : ι → F × ℝ → F × ℝ}
    (hv : ∀ i, ContDiff ℝ 2 (v i)) (hv_tan : ∀ i y, (v i (y, 0)).2 = 0)
    (y : F) (z : ℝ) :
    ProbabilityTheory.bilinearCarreDuChamp
        (ProbabilityTheory.stratonovichDriftOperator (directionalDerivOp v₀)
          (fun i ↦ directionalDerivOp (v i)))
        (fun p : F × ℝ ↦ p.2) (fun p : F × ℝ ↦ p.2) (y, z) =
      z ^ 2 * collarAlpha v y +
        z ^ 3 * ((1 / 2 : ℝ) * ∑ i : ι,
          (2 * deriv (fun t ↦ (v i (y, t)).2) 0 * collarNormalRem (v i) (y, z) +
            z * collarNormalRem (v i) (y, z) ^ 2)) := by
  have hX : ∀ i, directionalDerivOp (v i) (fun p : F × ℝ ↦ p.2) ∈
      {f : F × ℝ → ℝ | Differentiable ℝ f} := fun i ↦ by
    rw [directionalDerivOp_def (v i) differentiable_snd]
    have hfun : (fun p : F × ℝ ↦ fderiv ℝ Prod.snd p (v i p)) = fun p ↦ (v i p).2 := by
      ext p; rw [fderiv_snd]; rfl
    rw [hfun]; exact (contDiff_snd.comp (hv i)).differentiable (by norm_num)
  rw [ProbabilityTheory.bilinearCarreDuChamp_stratonovichDriftOperator_self
    (isLeibnizDerivationOn_directionalDerivOp v₀)
    (fun i ↦ isLeibnizDerivationOn_directionalDerivOp (v i)) differentiable_snd hX (y, z)]
  have hterm : ∀ i, directionalDerivOp (v i) (fun p : F × ℝ ↦ p.2) (y, z) ^ 2 =
      z ^ 2 * deriv (fun t ↦ (v i (y, t)).2) 0 ^ 2 +
        z ^ 3 * (2 * deriv (fun t ↦ (v i (y, t)).2) 0 * collarNormalRem (v i) (y, z) +
          z * collarNormalRem (v i) (y, z) ^ 2) := fun i ↦ by
    rw [directionalDerivOp_apply _ differentiable_snd (y, z), fderiv_snd]
    change ((v i (y, z)).2) ^ 2 = _
    rw [hadamard_fieldZ (hv i) (hv_tan i) y z]; ring
  simp_rw [hterm, collarAlpha]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end StratonovichCollar

end CollarExpansion

/-! ### Section 4: Concrete `[Nontrivial]` Witnesses and Sharpness Counterexamples -/

section NontrivialWitnesses

/-- Positive witness on `[Nontrivial (EuclideanSpace ℝ (Fin 2))]`: the vector field
`!₂[x 1, 0]` is orthogonal to the unit normal `!₂[0, 1]`, so `diffusionMatrixOp` vanishes on `n`,
whereas under the identity frame perturbation `vTilde` every `ε ≠ 0` gives strictly positive
normal quadratic form and `ε`-independent unit co-normal `!₂[0, 1]`. -/
theorem exists_tangentDegenerate_coNormal_independent_euclid2 :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
    ∃ (v vTilde : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x n : EuclideanSpace ℝ (Fin 2)),
      (∀ j, ⟪v j x, n⟫_ℝ = 0) ∧
      Submodule.span ℝ (Set.range fun j ↦ vTilde j x) = ⊤ ∧
      n ≠ 0 ∧ diffusionMatrixOp v x n = 0 ∧
      (∀ ε : ℝ, ε ≠ 0 →
        0 < ⟪(diffusionMatrixOp v x + ε ^ 2 • diffusionMatrixOp vTilde x) n, n⟫_ℝ ∧
        coNormalUnitVec (diffusionMatrixOp v x + ε ^ 2 • diffusionMatrixOp vTilde x) n = n) := by
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ x ↦ !₂[x 1, 0]
  let vTilde : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun j _ ↦ EuclideanSpace.single j (1 : ℝ)
  let x : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  let n : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have horth : ∀ j, ⟪v j x, n⟫_ℝ = 0 := fun j ↦ by
    simp [v, x, n, PiLp.inner_apply, Fin.sum_univ_two]
  have hspan : Submodule.span ℝ (Set.range fun j ↦ vTilde j x) = ⊤ := by
    rw [eq_top_iff]; intro w _
    have hw : w = w 0 • vTilde 0 x + w 1 • vTilde 1 x := by
      ext i; fin_cases i <;> simp [vTilde]
    rw [hw]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have hn : n ≠ 0 := fun h0 ↦ by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h0; simp [n] at this
  have hnorm_n : ‖n‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [n, Fin.sum_univ_two]
  have hvtilde_n : diffusionMatrixOp vTilde x n = n := by
    ext i
    fin_cases i <;>
      simp [diffusionMatrixOp_apply, vTilde, n, Fin.sum_univ_two, PiLp.inner_apply]
  refine ⟨⟨⟨n, 0, hn⟩⟩, v, vTilde, x, n, horth, hspan, hn,
    diffusionMatrixOp_eq_zero_of_orthogonal horth, fun ε hε ↦ ⟨?_, ?_⟩⟩
  · exact inner_diffusionMatrixOp_perturb_pos horth hspan hn hε
  · rw [coNormalUnitVec_perturb_eq horth hε, hvtilde_n, hnorm_n]; simp

/-- Active witness on `[Nontrivial ℝ]` for `collarHomogeneousOp_scale`,
`collarHomogeneousOp_mul_rpow`, and `collarHomogeneousOp_mul_rpow_eq_zero`. -/
theorem exists_collarHomogeneousOp_scale_and_rpow_witness :
    Nontrivial ℝ ∧
    ∃ (Ly Dy : (ℝ → ℝ) → ℝ → ℝ) (α β φ : ℝ → ℝ) (γ a y z : ℝ),
      0 < z ∧ 0 < a ∧
      collarHomogeneousOp Ly Dy α β (fun q ↦ (φ q.1 * q.2 ^ γ)) (y, a * z) =
        collarHomogeneousOp Ly Dy α β (fun q ↦ φ q.1 * (a * q.2) ^ γ) (y, z) ∧
      collarHomogeneousOp Ly Dy α β (fun q ↦ φ q.1 * q.2 ^ γ) (y, z) = 0 ∧
      collarHomogeneousOp Ly Dy α β (fun q ↦ φ q.1 * q.2 ^ (γ + 1)) (y, z) ≠ 0 := by
  let Ly : (ℝ → ℝ) → ℝ → ℝ := fun g y ↦ deriv (deriv g) y
  let Dy : (ℝ → ℝ) → ℝ → ℝ := fun g y ↦ deriv g y
  let α : ℝ → ℝ := fun _ ↦ 1
  let β : ℝ → ℝ := fun _ ↦ -1
  let φ : ℝ → ℝ := fun _ ↦ 1
  have hLy_smul : ∀ (c : ℝ) (g : ℝ → ℝ), Ly (fun y' ↦ c * g y') = fun y' ↦ c * Ly g y' :=
    fun c g ↦ funext fun y' ↦ by
      simp only [Ly]
      rw [show (fun y'' ↦ c * g y'') = fun y'' ↦ c • g y'' from rfl]
      simp [deriv_const_mul_field]
  have hDy_smul : ∀ (c : ℝ) (g : ℝ → ℝ), Dy (fun y' ↦ c * g y') = fun y' ↦ c * Dy g y' :=
    fun c g ↦ funext fun y' ↦ deriv_const_mul_field c
  refine ⟨inferInstance, Ly, Dy, α, β, φ, 2, 3, 0, 2, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · have hu1 : ∀ y' t, DifferentiableAt ℝ (fun s : ℝ ↦ φ y' * s ^ (2 : ℝ)) t := fun y' t ↦ by
      rw [show (fun s : ℝ ↦ φ y' * s ^ (2 : ℝ)) = fun s ↦ s ^ (2 : ℕ) from by ext s; simp [φ]]
      fun_prop
    have hu2 : DifferentiableAt ℝ (deriv (fun s : ℝ ↦ φ 0 * s ^ (2 : ℝ))) (3 * 2) := by
      rw [show (fun s : ℝ ↦ φ 0 * s ^ (2 : ℝ)) = fun s ↦ s ^ (2 : ℕ) from by ext s; simp [φ],
        show deriv (fun s : ℝ ↦ s ^ (2 : ℕ)) = fun s ↦ 2 * s from by ext s; simp]
      fun_prop
    exact (collarHomogeneousOp_scale Ly Dy α β hDy_smul hu1 3 0 2 hu2).symm
  · refine collarHomogeneousOp_mul_rpow_eq_zero Ly Dy α β hLy_smul hDy_smul (by norm_num) ?_
    simp [Ly, Dy, α, β, φ]; norm_num
  · rw [collarHomogeneousOp_mul_rpow Ly Dy α β hLy_smul hDy_smul φ (2 + 1) 0 (by norm_num)]
    simp [Ly, Dy, α, β, φ]; norm_num

/-- Active witness on `ℝ × ℝ` verifying `stratonovichCollarExpansion` and the normal quadratic
carré du champ expansion on an explicit tangent-degenerate vector field. -/
theorem exists_stratonovichCollarExpansion_witness :
    ∃ (v₀ : ℝ × ℝ → ℝ × ℝ) (v : Fin 1 → ℝ × ℝ → ℝ × ℝ),
      ContDiff ℝ 3 v₀ ∧ (∀ i, ContDiff ℝ 3 (v i)) ∧
      (∀ y, (v₀ (y, 0)).2 = 0) ∧ (∀ i y, (v i (y, 0)).2 = 0) ∧
      0 < collarAlpha v 0 ∧
      ProbabilityTheory.bilinearCarreDuChamp
        (ProbabilityTheory.stratonovichDriftOperator (directionalDerivOp v₀)
          (fun i ↦ directionalDerivOp (v i)))
        (fun p : ℝ × ℝ ↦ p.2) (fun p : ℝ × ℝ ↦ p.2) (0, 2) = 2 := by
  let v₀ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (1, p.2)
  let v : Fin 1 → ℝ × ℝ → ℝ × ℝ := fun _ p ↦ (1, p.2)
  have hcd : ContDiff ℝ 3 v₀ := contDiff_const.prodMk contDiff_snd
  refine ⟨v₀, v, hcd, fun _ ↦ hcd, fun _ ↦ rfl, fun _ _ ↦ rfl, ?_, ?_⟩
  · simp [collarAlpha, v]
  · rw [bilinearCarreDuChamp_snd_eq (v₀ := v₀) (fun _ ↦ hcd.of_le (by norm_num))
      (fun _ _ ↦ rfl) 0 2]
    have hrem : collarNormalRem v₀ (0, 2) = 0 := by simp [collarNormalRem, v₀, deriv_id'']
    have hder : deriv (fun t ↦ (v₀ (0, t)).2) 0 = 1 := congrFun deriv_id'' 0
    simp [collarAlpha, hrem, hder]
    norm_num

/-- Negative counterexample showing `diffusionMatrixOp_eq_zero_of_orthogonal` fails when a
diffusion vector field has a nonzero normal component. -/
theorem exists_diffusionMatrixOp_ne_zero_of_non_orthogonal :
    ∃ (v : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x n : EuclideanSpace ℝ (Fin 2)),
      ⟪v 0 x, n⟫_ℝ ≠ 0 ∧ diffusionMatrixOp v x n ≠ 0 ∧ 0 < ⟪diffusionMatrixOp v x n, n⟫_ℝ := by
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ !₂[0, 1]
  let n : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  refine ⟨v, 0, n, ?_, ?_, ?_⟩
  · simp [v, n]
  · intro h0
    have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h0
    simp [diffusionMatrixOp_apply, v, n] at hcoord
  · simp [v, n, PiLp.inner_apply, Fin.sum_univ_two]

/-- Negative counterexample showing why independent noise `A + ε ^ 2 • A_tilde` (rather than
correlated fieldwise perturbation `v + ε • vTilde`) is required for
`diffusionMatrixOp_perturb_eq_of_orthogonal`: a tangential field `v` paired with a normal
perturbation `vTilde` produces a nonzero tangential cross term `O(ε)` in `diffusionMatrixOp`. -/
theorem exists_diffusionMatrixOp_correlated_perturb_ne :
    ∃ (v vTilde : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x n : EuclideanSpace ℝ (Fin 2)) (ε : ℝ),
      (∀ j, ⟪v j x, n⟫_ℝ = 0) ∧ ε ≠ 0 ∧
      diffusionMatrixOp (fun j y ↦ v j y + ε • vTilde j y) x n ≠
        ε ^ 2 • diffusionMatrixOp vTilde x n := by
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun j _ ↦ if j = 0 then !₂[1, 0] else 0
  let vTilde : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun j _ ↦ if j = 0 then !₂[0, 1] else !₂[1, 0]
  let n : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  refine ⟨v, vTilde, 0, n, 1, fun j ↦ ?_, one_ne_zero, fun h0 ↦ ?_⟩
  · fin_cases j <;> simp [v, n, PiLp.inner_apply, Fin.sum_univ_two]
  · have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
    simp [diffusionMatrixOp_apply, v, vTilde, n, PiLp.inner_apply, Fin.sum_univ_two] at hcoord

end NontrivialWitnesses

end

end TauCeti.PDE
