module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import PaperLib.AlgebraicGeometry.Real.PlaneCurveReality
public import TauCeti.Topology.Algebra.Projectivization

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import TauCeti.Analysis.Complex.ImplicitFunction

/-!
# Smooth Locus of a Nodal Real Plane Curve as a Complex 1-Manifold

This module packages the data of a homogeneous real plane curve $F \in \mathbb{R}[X_0, X_1, X_2]$
of degree $d \ge 2$ with finitely many complex singularities, all ordinary double points
(`NodalPlaneCurve`), constructs permuted affine charts `permAffineChart` on
$\mathbb{P}^2(\mathbb{C})$, and equips the smooth locus
$C_{\mathrm{sm}} = V_{\mathbb{C}}(F) \setminus \mathrm{Sing}_{\mathbb{C}}(F)$
with a complex 1-manifold structure (`IsManifold 𝓘(ℂ, ℂ) ∞ C.SmoothLocus`) via the holomorphic
implicit function theorem.

## Main declarations

* `PaperLib.AlgebraicGeometry.Real.KleinSchuh.NodalPlaneCurve`: bundled data of a nodal real plane
  curve.
* `PaperLib.AlgebraicGeometry.Real.KleinSchuh.NodalPlaneCurve.SmoothLocus`: smooth locus subtype of
  $\mathbb{P}^2(\mathbb{C})$.
* `PaperLib.AlgebraicGeometry.Real.KleinSchuh.permVec`,
  `PaperLib.AlgebraicGeometry.Real.KleinSchuh.permAffineChart`: permuted affine coordinates on
  $\mathbb{P}^2(\mathbb{C})$.
* `PaperLib.AlgebraicGeometry.Real.KleinSchuh.NodalPlaneCurve.instIsManifoldSmoothLocus`: complex
  1-manifold instance on `C.SmoothLocus`.
-/

public section

noncomputable section

open Complex Filter Metric MvPolynomial Set Topology
open scoped ContDiff Manifold LinearAlgebra.Projectivization ComplexConjugate

namespace PaperLib.AlgebraicGeometry.Real.KleinSchuh

/-- The unit disc of `ℂ`, as a subtype. -/
local notation "𝔻" => Set.Elem (ball (0 : ℂ) 1)

/-- The punctured unit disc of `ℂ`, as a subtype. -/
local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

/-- Bundled data of a real projective plane curve $F \in \mathbb{R}[X_0, X_1, X_2]$ of degree
$d \ge 2$ whose complex singular locus is finite and consists of ordinary double points. -/
structure NodalPlaneCurve where
  /-- Defining homogeneous real ternary polynomial. -/
  F : MvPolynomial (Fin 3) ℝ
  /-- Degree of `F`. -/
  d : ℕ
  /-- Degree lower bound `2 ≤ d`. -/
  hd : 2 ≤ d
  /-- Homogeneity of `F` of degree `d`. -/
  hF : F.IsHomogeneous d
  /-- Finiteness of the complex singular locus. -/
  hfin_sing : (_root_.AlgebraicGeometry.projComplexSingularSet F).Finite
  /-- Every complex singular point is an ordinary double point. -/
  hord : ∀ (v : Fin 3 → ℂ) (hv : v ≠ 0),
    Projectivization.mk ℂ v hv ∈ _root_.AlgebraicGeometry.projComplexSingularSet F →
      IsOrdinaryNode (MvPolynomial.map (algebraMap ℝ ℂ) F) v

/-- Complexification $F_{\mathbb{C}} \in \mathbb{C}[X_0, X_1, X_2]$ of `C.F`. -/
def NodalPlaneCurve.FC (C : NodalPlaneCurve) : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.map (algebraMap ℝ ℂ) C.F

@[simp]
theorem NodalPlaneCurve.FC_eq (C : NodalPlaneCurve) :
    C.FC = MvPolynomial.map (algebraMap ℝ ℂ) C.F := by
  unfold NodalPlaneCurve.FC; rfl

/-- Homogeneity of `C.FC` of degree `C.d`. -/
theorem NodalPlaneCurve.hFC (C : NodalPlaneCurve) : C.FC.IsHomogeneous C.d :=
  C.hF.map (algebraMap ℝ ℂ)

/-- Complex projective curve locus $V_{\mathbb{C}}(F) \subseteq \mathbb{P}^2(\mathbb{C})$. -/
def NodalPlaneCurve.complexCurveSet (C : NodalPlaneCurve) : Set (ℙ ℂ (Fin 3 → ℂ)) :=
  {p | ∀ (v : Fin 3 → ℂ) (hv : v ≠ 0), p = Projectivization.mk ℂ v hv → eval v C.FC = 0}

/-- Coordinate membership in `C.complexCurveSet`. -/
theorem NodalPlaneCurve.mem_complexCurveSet_mk (C : NodalPlaneCurve) (v : Fin 3 → ℂ) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ C.complexCurveSet ↔ eval v C.FC = 0 := by
  refine ⟨fun h ↦ h v hv rfl, fun hv0 w hw hmk ↦ ?_⟩
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ v w hv hw).mp hmk
  have hc0 : c ≠ 0 := fun h0 ↦ hv (by rw [← hc, h0, zero_smul])
  rw [← hc, isHomogeneous_eval_smul C.hFC] at hv0
  exact (mul_eq_zero.mp hv0).resolve_left (pow_ne_zero C.d hc0)

/-- The evaluation map $v \mapsto P(v)$ of a complex multivariate polynomial is continuous. -/
theorem continuous_eval_mvPolynomial {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    Continuous (fun v : Fin n → ℂ ↦ eval v P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C]
    exact continuous_const
  | add p q hp hq =>
    simp only [eval_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [eval_mul, eval_X]
    exact hp.mul (continuous_apply i)

/-- `C.complexCurveSet` is closed in `ℙ ℂ (Fin 3 → ℂ)`. -/
theorem NodalPlaneCurve.isClosed_complexCurveSet (C : NodalPlaneCurve) :
    IsClosed C.complexCurveSet := by
  rw [← Projectivization.isQuotientMap_mk'.isClosed_preimage]
  have hpre : Projectivization.mk' ℂ ⁻¹' C.complexCurveSet =
      (fun v : {v : Fin 3 → ℂ // v ≠ 0} ↦ eval v.1 C.FC) ⁻¹' {0} := by
    ext v
    simp only [mem_preimage, Projectivization.mk'_eq_mk, C.mem_complexCurveSet_mk,
      mem_singleton_iff]
  rw [hpre]
  exact isClosed_singleton.preimage
    ((continuous_eval_mvPolynomial C.FC).comp continuous_subtype_val)

/-- Every complex singular point of `C.F` lies on `C.complexCurveSet`. -/
theorem NodalPlaneCurve.sing_subset_complexCurveSet (C : NodalPlaneCurve) :
    _root_.AlgebraicGeometry.projComplexSingularSet C.F ⊆ C.complexCurveSet := by
  intro p hp
  induction p using Projectivization.ind with | h v hv =>
  rw [C.mem_complexCurveSet_mk]
  exact ((_root_.AlgebraicGeometry.mem_projComplexSingularSet_mk C.hF v hv).mp hp).1

/-- The smooth locus $C_{\mathrm{sm}} = V_{\mathbb{C}}(F) \setminus \mathrm{Sing}_{\mathbb{C}}(F)$
as a subtype of `ℙ ℂ (Fin 3 → ℂ)`. -/
abbrev NodalPlaneCurve.SmoothLocus (C : NodalPlaneCurve) : Type :=
  {p : ℙ ℂ (Fin 3 → ℂ) //
    p ∈ C.complexCurveSet ∧ p ∉ _root_.AlgebraicGeometry.projComplexSingularSet C.F}

/-! ### Permuted affine coordinates on `ℙ²(ℂ)` -/

/-- Permuted affine homogeneous vector: puts `z` in slot `σ 0`, `w` in slot `σ 1`, and `1` in
slot `σ 2`. -/
def permVec (σ : Equiv.Perm (Fin 3)) (z w : ℂ) : Fin 3 → ℂ :=
  ![z, w, 1] ∘ σ.symm

@[simp]
theorem permVec_apply_zero (σ : Equiv.Perm (Fin 3)) (z w : ℂ) : permVec σ z w (σ 0) = z := by
  simp [permVec]

@[simp]
theorem permVec_apply_one (σ : Equiv.Perm (Fin 3)) (z w : ℂ) : permVec σ z w (σ 1) = w := by
  simp [permVec]

@[simp]
theorem permVec_apply_two (σ : Equiv.Perm (Fin 3)) (z w : ℂ) : permVec σ z w (σ 2) = 1 := by
  simp [permVec]

theorem permVec_ne_zero (σ : Equiv.Perm (Fin 3)) (z w : ℂ) : permVec σ z w ≠ 0 := fun h ↦ by
  have h2 := congr_fun h (σ 2)
  simp [permVec] at h2

/-- Coordinate permutation continuous linear equivalence on `Fin 3 → ℂ`. -/
private def permCLE (σ : Equiv.Perm (Fin 3)) : (Fin 3 → ℂ) ≃L[ℂ] (Fin 3 → ℂ) :=
  (LinearEquiv.funCongrLeft ℂ ℂ σ).toContinuousLinearEquiv

private theorem permCLE_apply (σ : Equiv.Perm (Fin 3)) (v : Fin 3 → ℂ) (j : Fin 3) :
    permCLE σ v j = v (σ j) := rfl

private theorem permCLE_symm_apply (σ : Equiv.Perm (Fin 3)) (v : Fin 3 → ℂ) (k : Fin 3) :
    (permCLE σ).symm v k = v (σ.symm k) := rfl

/-- Homeomorphism identifying `Fin 2 → ℂ` with `ℂ × ℂ`. -/
private def fin2Homeo : (Fin 2 → ℂ) ≃ₜ ℂ × ℂ where
  toFun v := (v 0, v 1)
  invFun p := ![p.1, p.2]
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv p := by ext <;> rfl
  continuous_toFun := (continuous_apply 0).prodMk (continuous_apply 1)
  continuous_invFun := continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst;
    exact continuous_snd]

/-- Permuted affine chart on `ℙ ℂ (Fin 3 → ℂ)` sending `[v]` with `v (σ 2) ≠ 0` to
`(v (σ 0) / v (σ 2), v (σ 1) / v (σ 2))`. -/
def permAffineChart (σ : Equiv.Perm (Fin 3)) :
    OpenPartialHomeomorph (ℙ ℂ (Fin 3 → ℂ)) (ℂ × ℂ) :=
  ((permCLE σ).mapProjectivization.toOpenPartialHomeomorph.trans
    (Projectivization.affineOpenPartialHomeomorph (K := ℂ) (2 : Fin 3))).transHomeomorph fin2Homeo

theorem permAffineChart_source (σ : Equiv.Perm (Fin 3)) :
    (permAffineChart σ).source = Projectivization.affineOpen (K := ℂ) (σ 2) := by
  ext p
  induction p using Projectivization.ind with | h v hv =>
  simp [permAffineChart, permCLE_apply]

theorem permAffineChart_target (σ : Equiv.Perm (Fin 3)) :
    (permAffineChart σ).target = Set.univ := by
  simp [permAffineChart]

theorem permAffineChart_apply_mk (σ : Equiv.Perm (Fin 3)) (v : Fin 3 → ℂ) (hv : v ≠ 0) :
    permAffineChart σ (Projectivization.mk ℂ v hv) =
      (v (σ 0) / v (σ 2), v (σ 1) / v (σ 2)) := by
  simp [permAffineChart, fin2Homeo, Projectivization.affineChart_mk, permCLE_apply, Fin.succAbove]

theorem permAffineChart_symm_apply (σ : Equiv.Perm (Fin 3)) (z w : ℂ) :
    (permAffineChart σ).symm (z, w) =
      Projectivization.mk ℂ (permVec σ z w) (permVec_ne_zero σ z w) := by
  have hsrc : Projectivization.mk ℂ (permVec σ z w) (permVec_ne_zero σ z w) ∈
      (permAffineChart σ).source := by
    rw [permAffineChart_source, Projectivization.mk_mem_affineOpen_iff, permVec_apply_two]
    exact one_ne_zero
  have h1 : permAffineChart σ (Projectivization.mk ℂ (permVec σ z w) (permVec_ne_zero σ z w)) =
      (z, w) := by
    simp [permAffineChart_apply_mk]
  rw [← h1]
  exact (permAffineChart σ).left_inv hsrc

theorem permVec_mk_eq {σ : Equiv.Perm (Fin 3)} {v : Fin 3 → ℂ} (hv : v ≠ 0) (hv2 : v (σ 2) ≠ 0) :
    Projectivization.mk ℂ v hv =
      Projectivization.mk ℂ (permVec σ (v (σ 0) / v (σ 2)) (v (σ 1) / v (σ 2)))
        (permVec_ne_zero σ _ _) := by
  rw [← permAffineChart_symm_apply, ← permAffineChart_apply_mk σ v hv]
  exact ((permAffineChart σ).left_inv (by rw [permAffineChart_source]; simpa using hv2)).symm

/-- Holomorphy of `(z, w) ↦ eval (permVec σ z w) P`. -/
theorem differentiable_eval_permVec (P : MvPolynomial (Fin 3) ℂ) (σ : Equiv.Perm (Fin 3)) :
    Differentiable ℂ (fun p : ℂ × ℂ ↦ eval (permVec σ p.1 p.2) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C]
    exact differentiable_const a
  | add p q hp hq =>
    simp only [eval_add]
    exact hp.add hq
  | mul_X p k hp =>
    simp only [eval_mul, eval_X]
    refine hp.mul ?_
    rcases eq_or_ne k (σ 0) with rfl | h0
    · simp
    · rcases eq_or_ne k (σ 1) with rfl | h1
      · simp
      · have h2 : k = σ 2 := by
          have hk := σ.apply_symm_apply k
          generalize σ.symm k = m at hk
          fin_cases m
          · exact absurd hk.symm h0
          · exact absurd hk.symm h1
          · exact hk.symm
        subst h2
        simp

/-- Partial derivative with respect to the first affine variable of `eval (permVec σ z w) P`. -/
theorem hasDerivAt_eval_permVec_fst (P : MvPolynomial (Fin 3) ℂ) (σ : Equiv.Perm (Fin 3))
    (z w : ℂ) :
    HasDerivAt (fun z' ↦ eval (permVec σ z' w) P) (eval (permVec σ z w) (pderiv (σ 0) P)) z := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C, pderiv_C, map_zero]
    exact hasDerivAt_const z a
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p k hp =>
    simp only [eval_mul, eval_X, pderiv_mul, eval_add]
    have hXk : HasDerivAt (fun z' ↦ permVec σ z' w k)
        (eval (permVec σ z w) (pderiv (σ 0) (X k))) z := by
      rcases eq_or_ne k (σ 0) with rfl | h0
      · simpa [pderiv_X_self] using hasDerivAt_id' z
      · rcases eq_or_ne k (σ 1) with rfl | h1
        · simpa [pderiv_X_of_ne h0] using hasDerivAt_const z w
        · have h2 : k = σ 2 := by
            have hk := σ.apply_symm_apply k
            generalize σ.symm k = m at hk
            fin_cases m
            · exact absurd hk.symm h0
            · exact absurd hk.symm h1
            · exact hk.symm
          subst h2
          simpa [pderiv_X_of_ne h0] using hasDerivAt_const z (1 : ℂ)
    exact (hp.mul hXk).congr_deriv (by ring)

/-- Partial derivative with respect to the second affine variable of `eval (permVec σ z w) P`. -/
theorem hasDerivAt_eval_permVec_snd (P : MvPolynomial (Fin 3) ℂ) (σ : Equiv.Perm (Fin 3))
    (z w : ℂ) :
    HasDerivAt (fun w' ↦ eval (permVec σ z w') P) (eval (permVec σ z w) (pderiv (σ 1) P)) w := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C, pderiv_C, map_zero]
    exact hasDerivAt_const w a
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p k hp =>
    simp only [eval_mul, eval_X, pderiv_mul, eval_add]
    have hXk : HasDerivAt (fun w' ↦ permVec σ z w' k)
        (eval (permVec σ z w) (pderiv (σ 1) (X k))) w := by
      rcases eq_or_ne k (σ 1) with rfl | h1
      · simpa [pderiv_X_self] using hasDerivAt_id' w
      · rcases eq_or_ne k (σ 0) with rfl | h0
        · simpa [pderiv_X_of_ne h1] using hasDerivAt_const w z
        · have h2 : k = σ 2 := by
            have hk := σ.apply_symm_apply k
            generalize σ.symm k = m at hk
            fin_cases m
            · exact absurd hk.symm h0
            · exact absurd hk.symm h1
            · exact hk.symm
          subst h2
          simpa [pderiv_X_of_ne h1] using hasDerivAt_const w (1 : ℂ)
    exact (hp.mul hXk).congr_deriv (by ring)

/-- Invertibility criterion for a `ℂ`-linear map `ℂ →L[ℂ] ℂ`: nonzero image of `1`. -/
theorem isInvertible_of_apply_one_ne_zero {L : ℂ →L[ℂ] ℂ} (hL : L 1 ≠ 0) :
    L.IsInvertible := by
  let e : ℂ ≃L[ℂ] ℂ :=
    { toFun := fun z ↦ z * L 1
      invFun := fun z ↦ z * (L 1)⁻¹
      map_add' := fun a b ↦ by ring
      map_smul' := fun c a ↦ by simp [mul_assoc]
      left_inv := fun z ↦ by field_simp [hL]
      right_inv := fun z ↦ by field_simp [hL]
      continuous_toFun := continuous_id.mul continuous_const
      continuous_invFun := continuous_id.mul continuous_const }
  refine ⟨e, ContinuousLinearMap.ext fun z ↦ ?_⟩
  have hLz : L z = z * L 1 := by
    simpa [smul_eq_mul, mul_one] using L.map_smul z (1 : ℂ)
  exact hLz.symm

/-- Computing `(fderiv ℂ G (z, w) ∘L .inr ℂ ℂ ℂ) 1` for a differentiable function
`G : ℂ × ℂ → ℂ`. -/
theorem fderiv_comp_inr_apply_one {G : ℂ × ℂ → ℂ} {z w c : ℂ}
    (hG : DifferentiableAt ℂ G (z, w)) (hd : HasDerivAt (fun w' ↦ G (z, w')) c w) :
    (fderiv ℂ G (z, w) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ) 1 = c := by
  have hcomp : HasFDerivAt (fun w' ↦ G (z, w'))
      (fderiv ℂ G (z, w) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ) w := by
    have hin : HasFDerivAt (fun w' : ℂ ↦ (z, w')) (ContinuousLinearMap.inr ℂ ℂ ℂ) w :=
      (hasFDerivAt_const z w).prodMk (hasFDerivAt_id w)
    exact hG.hasFDerivAt.comp w hin
  simpa using congrArg (fun L : ℂ →L[ℂ] ℂ ↦ L 1) (hcomp.unique hd.hasFDerivAt)

/-! ### Complex 1-manifold structure on `C.SmoothLocus` -/

/-- Existence of a coordinate permutation making a smooth point satisfy `v (σ 2) ≠ 0` and
`(∂_{σ 1} FC)(v) ≠ 0`, deduced from Euler's homogeneous identity. -/
private theorem exists_perm_of_smooth {C : NodalPlaneCurve} (x : C.SmoothLocus) :
    ∃ (σ : Equiv.Perm (Fin 3)) (z₀ w₀ : ℂ),
      x.1 = Projectivization.mk ℂ (permVec σ z₀ w₀) (permVec_ne_zero σ z₀ w₀) ∧
      eval (permVec σ z₀ w₀) C.FC = 0 ∧
      eval (permVec σ z₀ w₀) (pderiv (σ 1) C.FC) ≠ 0 := by
  rcases x with ⟨p, hpC, hpNS⟩
  induction p using Projectivization.ind with | h v hv =>
  have hv0 : eval v C.FC = 0 := (C.mem_complexCurveSet_mk v hv).mp hpC
  have hns : ¬ IsSingularPoint C.FC v := fun hs ↦
    hpNS ((_root_.AlgebraicGeometry.mem_projComplexSingularSet_mk C.hF v hv).mpr hs)
  have hex_k : ∃ k : Fin 3, v k ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  obtain ⟨k, hk⟩ := hex_k
  have hex_j : ∃ j : Fin 3, j ≠ k ∧ eval v (pderiv j C.FC) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hk_der : eval v (pderiv k C.FC) = 0 := by
      have heul := eval_firstPolar_self C.hFC v
      rw [hv0, smul_zero, eval_firstPolar] at heul
      have hsum : ∑ i : Fin 3, v i * eval v (pderiv i C.FC) = v k * eval v (pderiv k C.FC) :=
        Finset.sum_eq_single k (fun i _ hik ↦ by rw [hall i hik, mul_zero])
          (fun h ↦ absurd (Finset.mem_univ k) h)
      rw [hsum] at heul
      exact (mul_eq_zero.mp heul).resolve_left hk
    exact hns ⟨hv0, fun i ↦ if hik : i = k then hik ▸ hk_der else hall i hik⟩
  obtain ⟨j, hjk, hj⟩ := hex_j
  -- Build a permutation `σ` with `σ 1 = j` and `σ 2 = k`.
  have hex_σ : ∃ σ : Equiv.Perm (Fin 3), σ 1 = j ∧ σ 2 = k := by
    fin_cases j <;> fin_cases k
    · exact absurd rfl hjk
    · exact ⟨Equiv.swap 0 1 * Equiv.swap 0 2, by decide, by decide⟩
    · exact ⟨Equiv.swap 0 1, by decide, by decide⟩
    · exact ⟨Equiv.swap 0 2, by decide, by decide⟩
    · exact absurd rfl hjk
    · exact ⟨Equiv.refl _, by decide, by decide⟩
    · exact ⟨Equiv.swap 0 2 * Equiv.swap 0 1, by decide, by decide⟩
    · exact ⟨Equiv.swap 1 2, by decide, by decide⟩
    · exact absurd rfl hjk
  obtain ⟨σ, hσ1, hσ2⟩ := hex_σ
  have hv2 : v (σ 2) ≠ 0 := hσ2 ▸ hk
  refine ⟨σ, v (σ 0) / v (σ 2), v (σ 1) / v (σ 2), permVec_mk_eq hv hv2, ?_, ?_⟩
  · have hscale : permVec σ (v (σ 0) / v (σ 2)) (v (σ 1) / v (σ 2)) = (v (σ 2))⁻¹ • v := by
      ext m
      have hm := σ.apply_symm_apply m
      generalize σ.symm m = r at hm
      subst hm
      fin_cases r <;> simp [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul, inv_mul_cancel₀ hv2]
    rw [hscale, isHomogeneous_eval_smul C.hFC, hv0, mul_zero]
  · have hscale : permVec σ (v (σ 0) / v (σ 2)) (v (σ 1) / v (σ 2)) = (v (σ 2))⁻¹ • v := by
      ext m
      have hm := σ.apply_symm_apply m
      generalize σ.symm m = r at hm
      subst hm
      fin_cases r <;> simp [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul, inv_mul_cancel₀ hv2]
    rw [hscale, isHomogeneous_eval_smul C.hFC.pderiv, hσ1]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hv2)) hj

/-- Local implicit-function chart data at a smooth point `x : C.SmoothLocus`. -/
structure SmoothLocalChart (C : NodalPlaneCurve) (x : C.SmoothLocus) where
  /-- Coordinate permutation placing the affine chart coordinate at index `2`. -/
  σ : Equiv.Perm (Fin 3)
  /-- First affine coordinate of `x` in the `σ`-permuted chart. -/
  z₀ : ℂ
  /-- Second affine coordinate of `x` in the `σ`-permuted chart. -/
  w₀ : ℂ
  /-- Radius of the domain disc around `z₀`. -/
  r : ℝ
  /-- Radius of the codomain disc around `w₀`. -/
  ε : ℝ
  hr : 0 < r
  hε : 0 < ε
  /-- Holomorphic implicit function graphing the curve over `ball z₀ r`. -/
  h : ℂ → ℂ
  hx : x.1 = Projectivization.mk ℂ (permVec σ z₀ w₀) (permVec_ne_zero σ z₀ w₀)
  hz₀ : h z₀ = w₀
  h_anal : ∀ z ∈ ball z₀ r, AnalyticAt ℂ h z
  h_maps : ∀ z ∈ ball z₀ r, h z ∈ ball w₀ ε
  h_zero : ∀ z ∈ ball z₀ r, eval (permVec σ z (h z)) C.FC = 0
  h_smooth : ∀ z ∈ ball z₀ r, eval (permVec σ z (h z)) (pderiv (σ 1) C.FC) ≠ 0
  h_uniq : ∀ z ∈ ball z₀ r, ∀ w ∈ ball w₀ ε, eval (permVec σ z w) C.FC = 0 → h z = w

/-- Construction of `SmoothLocalChart` via the holomorphic implicit function theorem. -/
def mkSmoothLocalChart (C : NodalPlaneCurve) (x : C.SmoothLocus) :
    SmoothLocalChart C x := by
  have hex : ∃ D : SmoothLocalChart C x, True := by
    obtain ⟨σ, z₀, w₀, hx, h0, hd1⟩ := exists_perm_of_smooth x
    let G : ℂ × ℂ → ℂ := fun p ↦ eval (permVec σ p.1 p.2) C.FC
    have hGdiff : Differentiable ℂ G := differentiable_eval_permVec C.FC σ
    have hinv : (fderiv ℂ G (z₀, w₀) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
      refine isInvertible_of_apply_one_ne_zero ?_
      rw [fderiv_comp_inr_apply_one (hGdiff (z₀, w₀)) (hasDerivAt_eval_permVec_snd C.FC σ z₀ w₀)]
      exact hd1
    obtain ⟨ψ, hψ_anal, hψ_val, hψ_eq, hψ_iff⟩ :=
      TauCeti.exists_jointImplicitFunction_of_eventually_differentiableAt
        (Filter.Eventually.of_forall fun p ↦ hGdiff p) hinv
    have hGz : G (z₀, w₀) = 0 := h0
    rw [hGz] at hψ_anal hψ_val hψ_eq hψ_iff
    let h : ℂ → ℂ := fun z ↦ ψ (z, 0)
    have h_ev1 : ∀ᶠ z in 𝓝 z₀, AnalyticAt ℂ h z ∧ G (z, h z) = 0 ∧
        eval (permVec σ z (h z)) (pderiv (σ 1) C.FC) ≠ 0 := by
      have hcont_in : Continuous (fun z : ℂ ↦ (z, (0 : ℂ))) := continuous_id.prodMk continuous_const
      have hanal_z : ∀ᶠ z in 𝓝 z₀, AnalyticAt ℂ h z := by
        have h1 : ∀ᶠ z in 𝓝 z₀, AnalyticAt ℂ ψ (z, 0) :=
          hcont_in.continuousAt.eventually hψ_anal
        filter_upwards [h1] with z hz
        exact AnalyticAt.comp (g := ψ) (f := fun x : ℂ ↦ (x, (0 : ℂ))) hz
          ((analyticAt_id (𝕜 := ℂ) (z := z)).prod (analyticAt_const (v := (0 : ℂ))))
      have hzero_z : ∀ᶠ z in 𝓝 z₀, G (z, h z) = 0 :=
        hcont_in.continuousAt.eventually hψ_eq
      have hcont_h : ContinuousAt h z₀ := (hanal_z.self_of_nhds).continuousAt
      have hder_cont :
          ContinuousAt (fun z ↦ eval (permVec σ z (h z)) (pderiv (σ 1) C.FC)) z₀ := by
        have hcomp : Continuous (fun p : ℂ × ℂ ↦ eval (permVec σ p.1 p.2) (pderiv (σ 1) C.FC)) :=
          (differentiable_eval_permVec (pderiv (σ 1) C.FC) σ).continuous
        exact ContinuousAt.comp
          (g := fun p : ℂ × ℂ ↦ eval (permVec σ p.1 p.2) (pderiv (σ 1) C.FC))
          (f := fun z ↦ (z, h z)) hcomp.continuousAt (continuousAt_id.prodMk hcont_h)
      have hder_ne : ∀ᶠ z in 𝓝 z₀, eval (permVec σ z (h z)) (pderiv (σ 1) C.FC) ≠ 0 :=
        hder_cont.eventually_ne (by simpa [h, hψ_val] using hd1)
      filter_upwards [hanal_z, hzero_z, hder_ne] with z h1 h2 h3
      exact ⟨h1, h2, h3⟩
    have h_ev2 : ∀ᶠ p in 𝓝 (z₀, w₀), G p = 0 → h p.1 = p.2 := by
      have hcont : Continuous (fun p : ℂ × ℂ ↦ (p, (0 : ℂ))) :=
        continuous_id.prodMk continuous_const
      filter_upwards [hcont.continuousAt.eventually hψ_iff] with p hp hGp
      exact hp.mp hGp
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at h_ev2
    obtain ⟨p1, hp1, p2, hp2, hp12⟩ := h_ev2
    obtain ⟨ε, hε, hball_ε⟩ := Metric.eventually_nhds_iff_ball.mp hp2
    have hcont_h : ContinuousAt h z₀ := (h_ev1.self_of_nhds).1.continuousAt
    have hmem_nhds : ball w₀ ε ∈ 𝓝 (h z₀) := by
      rw [show h z₀ = w₀ from hψ_val]
      exact isOpen_ball.mem_nhds (mem_ball_self hε)
    have hmaps : ∀ᶠ z in 𝓝 z₀, h z ∈ ball w₀ ε := hcont_h.eventually hmem_nhds
    have hall : ∀ᶠ z in 𝓝 z₀, (AnalyticAt ℂ h z ∧ G (z, h z) = 0 ∧
        eval (permVec σ z (h z)) (pderiv (σ 1) C.FC) ≠ 0) ∧ p1 z ∧ h z ∈ ball w₀ ε :=
      h_ev1.and (hp1.and hmaps)
    obtain ⟨r, hr, hball_r⟩ := Metric.eventually_nhds_iff_ball.mp hall
    refine ⟨{
      σ := σ
      z₀ := z₀
      w₀ := w₀
      r := r
      ε := ε
      hr := hr
      hε := hε
      h := h
      hx := hx
      hz₀ := hψ_val
      h_anal := fun z hz ↦ (hball_r z hz).1.1
      h_maps := fun z hz ↦ (hball_r z hz).2.2
      h_zero := fun z hz ↦ (hball_r z hz).1.2.1
      h_smooth := fun z hz ↦ (hball_r z hz).1.2.2
      h_uniq := fun z hz w hw hzw ↦ hp12 (hball_r z hz).2.1 (hball_ε w hw) hzw }, trivial⟩
  exact hex.choose

/-- Point on `C.SmoothLocus` given by `z ∈ ball D.z₀ D.r` via `D.h`. -/
def SmoothLocalChart.pt {C : NodalPlaneCurve} {x : C.SmoothLocus} (D : SmoothLocalChart C x)
    {z : ℂ} (hz : z ∈ ball D.z₀ D.r) : C.SmoothLocus :=
  ⟨Projectivization.mk ℂ (permVec D.σ z (D.h z)) (permVec_ne_zero D.σ z (D.h z)),
    (C.mem_complexCurveSet_mk _ _).mpr (D.h_zero z hz),
    fun hs ↦ D.h_smooth z hz
      (((_root_.AlgebraicGeometry.mem_projComplexSingularSet_mk C.hF _ _).mp hs).2 (D.σ 1))⟩

/-- Open partial homeomorphism chart on `C.SmoothLocus` built from `SmoothLocalChart`. -/
def SmoothLocalChart.toChart {C : NodalPlaneCurve} {x : C.SmoothLocus}
    (D : SmoothLocalChart C x) : OpenPartialHomeomorph C.SmoothLocus ℂ where
  toFun y := (permAffineChart D.σ y.1).1
  invFun z := let _ := Classical.propDecidable; if hz : z ∈ ball D.z₀ D.r then D.pt hz else x
  source := Subtype.val ⁻¹' ((permAffineChart D.σ).symm '' (ball D.z₀ D.r ×ˢ ball D.w₀ D.ε))
  target := ball D.z₀ D.r
  map_source' y hy := by
    rcases hy with ⟨⟨z, w⟩, ⟨hz, _⟩, hzw⟩
    have h1 : permAffineChart D.σ y.1 = (z, w) := by
      rw [← hzw]
      exact (permAffineChart D.σ).right_inv (by rw [permAffineChart_target]; trivial)
    simpa [h1] using hz
  map_target' z hz := by
    simp only [dite_eq_left hz, SmoothLocalChart.pt, mem_preimage, mem_image, mem_prod]
    exact ⟨(z, D.h z), ⟨hz, D.h_maps z hz⟩, permAffineChart_symm_apply D.σ z (D.h z)⟩
  left_inv' y hy := by
    rcases hy with ⟨⟨z, w⟩, ⟨hz, hw⟩, hzw⟩
    have h1 : permAffineChart D.σ y.1 = (z, w) := by
      rw [← hzw]
      exact (permAffineChart D.σ).right_inv (by rw [permAffineChart_target]; trivial)
    have hval : y.1 = Projectivization.mk ℂ (permVec D.σ z w) (permVec_ne_zero D.σ z w) := by
      rw [← hzw, permAffineChart_symm_apply]
    have hF0 : eval (permVec D.σ z w) C.FC = 0 :=
      (C.mem_complexCurveSet_mk _ _).mp (hval ▸ y.2.1)
    have hhw : D.h z = w := D.h_uniq z hz w hw hF0
    change (let _ := Classical.propDecidable
      if hz' : (permAffineChart D.σ y.1).1 ∈ ball D.z₀ D.r then D.pt hz' else x) = y
    rw [h1, dite_eq_left hz]
    apply Subtype.ext
    simpa [SmoothLocalChart.pt, hhw] using hval.symm
  right_inv' z hz := by
    simp only [dite_eq_left hz, SmoothLocalChart.pt, permAffineChart_apply_mk, permVec_apply_zero,
      permVec_apply_two, div_one]
  open_source := by
    have hopen : IsOpen ((permAffineChart D.σ).symm '' (ball D.z₀ D.r ×ˢ ball D.w₀ D.ε)) := by
      have hsub : ball D.z₀ D.r ×ˢ ball D.w₀ D.ε ⊆ (permAffineChart D.σ).target := by
        rw [permAffineChart_target]; exact subset_univ _
      exact (permAffineChart D.σ).symm.isOpen_image_of_subset_source (isOpen_ball.prod isOpen_ball)
        hsub
    exact hopen.preimage continuous_subtype_val
  open_target := isOpen_ball
  continuousOn_toFun := by
    have hsub : Set.MapsTo (Subtype.val : C.SmoothLocus → ℙ ℂ (Fin 3 → ℂ))
        ((Subtype.val : C.SmoothLocus → ℙ ℂ (Fin 3 → ℂ)) ⁻¹'
          ((permAffineChart D.σ).symm '' (ball D.z₀ D.r ×ˢ ball D.w₀ D.ε)))
        (permAffineChart D.σ).source := by
      rintro y ⟨p, _, hp⟩
      rw [← hp]
      exact (permAffineChart D.σ).map_target (by rw [permAffineChart_target]; trivial)
    have hcomp : ContinuousOn (fun y : C.SmoothLocus ↦ permAffineChart D.σ y.1)
        ((Subtype.val : C.SmoothLocus → ℙ ℂ (Fin 3 → ℂ)) ⁻¹'
          ((permAffineChart D.σ).symm '' (ball D.z₀ D.r ×ˢ ball D.w₀ D.ε))) :=
      (permAffineChart D.σ).continuousOn.comp continuous_subtype_val.continuousOn hsub
    exact continuous_fst.comp_continuousOn hcomp
  continuousOn_invFun := by
    have hcont_h : ContinuousOn D.h (ball D.z₀ D.r) := fun z hz ↦
      (D.h_anal z hz).continuousAt.continuousWithinAt
    have hcont_symm : ContinuousOn (fun z ↦ (permAffineChart D.σ).symm (z, D.h z))
        (ball D.z₀ D.r) :=
      (permAffineChart D.σ).continuousOn_invFun.comp
        (continuousOn_id.prodMk hcont_h) (fun _ _ ↦ by rw [permAffineChart_target]; trivial)
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous (fun z : ball D.z₀ D.r ↦ (permAffineChart D.σ).symm (z.1, D.h z.1)) :=
      continuousOn_iff_continuous_domRestrict.mp hcont_symm
    refine h1.congr fun z ↦ ?_
    change (permAffineChart D.σ).symm (z.1, D.h z.1) =
      (let _ := Classical.propDecidable; if hz : z.1 ∈ ball D.z₀ D.r then D.pt hz else x).1
    rw [dite_eq_left z.2, permAffineChart_symm_apply]
    rfl

@[simp]
theorem SmoothLocalChart.pt_val {C : NodalPlaneCurve} {x : C.SmoothLocus}
    (D : SmoothLocalChart C x) {z : ℂ} (hz : z ∈ ball D.z₀ D.r) :
    (D.pt hz).1 =
      Projectivization.mk ℂ (permVec D.σ z (D.h z)) (permVec_ne_zero D.σ z (D.h z)) := by
  unfold SmoothLocalChart.pt; rfl

@[simp]
theorem SmoothLocalChart.toChart_apply {C : NodalPlaneCurve} {x : C.SmoothLocus}
    (D : SmoothLocalChart C x) (y : C.SmoothLocus) :
    D.toChart y = (permAffineChart D.σ y.1).1 := by
  unfold SmoothLocalChart.toChart; rfl

@[simp]
theorem SmoothLocalChart.toChart_target {C : NodalPlaneCurve} {x : C.SmoothLocus}
    (D : SmoothLocalChart C x) :
    D.toChart.target = ball D.z₀ D.r := by
  unfold SmoothLocalChart.toChart; rfl

theorem SmoothLocalChart.toChart_source_subset {C : NodalPlaneCurve} {x : C.SmoothLocus}
    (D : SmoothLocalChart C x) {y : C.SmoothLocus} (hy : y ∈ D.toChart.source) :
    y.1 ∈ (permAffineChart D.σ).source := by
  rcases hy with ⟨p, _, hp⟩
  rw [← hp]
  exact (permAffineChart D.σ).map_target (by rw [permAffineChart_target]; trivial)

@[simp]
theorem SmoothLocalChart.toChart_symm_apply {C : NodalPlaneCurve} {x : C.SmoothLocus}
    (D : SmoothLocalChart C x) {z : ℂ} (hz : z ∈ ball D.z₀ D.r) :
    D.toChart.symm z = D.pt hz := by
  change (let _ := Classical.propDecidable; if hz' : z ∈ ball D.z₀ D.r then D.pt hz' else x) = _
  rw [dite_eq_left hz]

/-- Chart of `C.SmoothLocus` at `x`. -/
def smoothChart (C : NodalPlaneCurve) (x : C.SmoothLocus) :
    OpenPartialHomeomorph C.SmoothLocus ℂ :=
  (mkSmoothLocalChart C x).toChart

@[simp] theorem smoothChart_eq (C : NodalPlaneCurve) (x : C.SmoothLocus) :
    smoothChart C x = (mkSmoothLocalChart C x).toChart := by
  unfold smoothChart; rfl

instance NodalPlaneCurve.instSecondCountableSmoothLocus (C : NodalPlaneCurve) :
    SecondCountableTopology C.SmoothLocus :=
  TopologicalSpace.secondCountableTopology_induced _ _ Subtype.val

theorem mem_smoothChart_source (C : NodalPlaneCurve) (x : C.SmoothLocus) :
    x ∈ (smoothChart C x).source := by
  let D := mkSmoothLocalChart C x
  rw [smoothChart_eq]
  change x ∈ D.toChart.source
  refine ⟨(D.z₀, D.w₀), ⟨mem_ball_self D.hr, mem_ball_self D.hε⟩, ?_⟩
  rw [permAffineChart_symm_apply]
  exact D.hx.symm

/-- `ChartedSpace ℂ C.SmoothLocus` built from implicit-function charts. -/
instance NodalPlaneCurve.instChartedSpaceSmoothLocus (C : NodalPlaneCurve) :
    ChartedSpace ℂ C.SmoothLocus where
  atlas := range (smoothChart C)
  chartAt := smoothChart C
  mem_chart_source := mem_smoothChart_source C
  chart_mem_atlas := mem_range_self

/-- Holomorphy of a coordinate component `z ↦ permVec σ z (h z) k` for analytic `h`. -/
theorem contDiffAt_permVec_apply (σ : Equiv.Perm (Fin 3)) {h : ℂ → ℂ} {z : ℂ}
    (hh : ContDiffAt ℂ ∞ h z) (k : Fin 3) :
    ContDiffAt ℂ ∞ (fun z' ↦ permVec σ z' (h z') k) z := by
  have hk := σ.apply_symm_apply k
  generalize σ.symm k = m at hk
  subst hk
  fin_cases m
  · have heq : (fun z' ↦ permVec σ z' (h z') (σ 0)) = fun z' ↦ z' := by ext z'; simp
    change ContDiffAt ℂ ∞ (fun z' ↦ permVec σ z' (h z') (σ 0)) z
    rw [heq]; exact contDiffAt_id
  · have heq : (fun z' ↦ permVec σ z' (h z') (σ 1)) = h := by ext z'; simp
    change ContDiffAt ℂ ∞ (fun z' ↦ permVec σ z' (h z') (σ 1)) z
    rw [heq]; exact hh
  · have heq : (fun z' ↦ permVec σ z' (h z') (σ 2)) = fun _ ↦ (1 : ℂ) := by ext z'; simp
    change ContDiffAt ℂ ∞ (fun z' ↦ permVec σ z' (h z') (σ 2)) z
    rw [heq]; exact contDiffAt_const

/-- `C.SmoothLocus` is a complex 1-manifold modelled on `𝓘(ℂ, ℂ)`. -/
instance NodalPlaneCurve.instIsManifoldSmoothLocus (C : NodalPlaneCurve) :
    IsManifold 𝓘(ℂ, ℂ) ∞ C.SmoothLocus := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x₁, rfl⟩ ⟨x₂, rfl⟩
  let D₁ := mkSmoothLocalChart C x₁
  let D₂ := mkSmoothLocalChart C x₂
  intro z hz
  have hz_src : z ∈ (D₁.toChart.symm ≫ₕ D₂.toChart).source := hz.1
  have hz1 : z ∈ ball D₁.z₀ D₁.r := hz_src.1
  have hz2 : D₁.toChart.symm z ∈ D₂.toChart.source := hz_src.2
  have hval : (D₁.toChart.symm z).1 =
      Projectivization.mk ℂ (permVec D₁.σ z (D₁.h z)) (permVec_ne_zero D₁.σ z (D₁.h z)) := by
    rw [D₁.toChart_symm_apply hz1]; rfl
  have hden : permVec D₁.σ z (D₁.h z) (D₂.σ 2) ≠ 0 := by
    have hmem_src : (D₁.toChart.symm z).1 ∈ (permAffineChart D₂.σ).source := by
      rcases hz2 with ⟨p, _, hp⟩
      rw [← hp]
      exact (permAffineChart D₂.σ).map_target (by rw [permAffineChart_target]; trivial)
    rw [permAffineChart_source, hval, Projectivization.mk_mem_affineOpen_iff] at hmem_src
    exact hmem_src
  have hcont_h : ContDiffAt ℂ ∞ D₁.h z := (D₁.h_anal z hz1).contDiffAt.of_le le_top
  have hdiv : ContDiffAt ℂ ∞
      (fun z' ↦ permVec D₁.σ z' (D₁.h z') (D₂.σ 0) / permVec D₁.σ z' (D₁.h z') (D₂.σ 2)) z :=
    (contDiffAt_permVec_apply D₁.σ hcont_h (D₂.σ 0)).div
      (contDiffAt_permVec_apply D₁.σ hcont_h (D₂.σ 2)) hden
  refine hdiv.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
  · have hopen_src : IsOpen (D₁.toChart.symm ≫ₕ D₂.toChart).source :=
      (D₁.toChart.symm ≫ₕ D₂.toChart).open_source
    filter_upwards [nhdsWithin_le_nhds (hopen_src.mem_nhds hz_src)] with z' hz'
    have hz1' : z' ∈ ball D₁.z₀ D₁.r := hz'.1
    change D₂.toChart (D₁.toChart.symm z') = _
    rw [D₁.toChart_symm_apply hz1']
    change (permAffineChart D₂.σ (D₁.pt hz1').1).1 = _
    simp [SmoothLocalChart.pt, permAffineChart_apply_mk]
  · change D₂.toChart (D₁.toChart.symm z) = _
    rw [D₁.toChart_symm_apply hz1]
    change (permAffineChart D₂.σ (D₁.pt hz1).1).1 = _
    simp [SmoothLocalChart.pt, permAffineChart_apply_mk]


end PaperLib.AlgebraicGeometry.Real.KleinSchuh
