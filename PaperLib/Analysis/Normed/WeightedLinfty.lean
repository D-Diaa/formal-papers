module

public import PaperLib.Analysis.Matrix.PlanarDetPerturbation
public import PaperLib.Analysis.ODE.LogarithmicNorm

import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Diagonally Weighted $\ell_\infty$ Spaces and Matrix Measures

Formalizes the diagonally weighted $\ell_\infty$ Banach space `NormedSpace.WeightedLinfty ι η`
(normed by $\|v\|_{\infty, [\eta]^{-1}} = \sup_i |v_i| / \eta_i$ for a strictly positive weight
vector $\eta : \iota \to \mathbb{R}$) together with its isometric linear equivalence to
`WithLp ∞ (ι → ℝ)`, induced continuous matrix operators, induced operator norm, and
Lozinskii--Dahlquist matrix logarithmic norm under standard Lean axioms.

## Main declarations

* `NormedSpace.WeightedLinfty`: vector space `ι → ℝ` equipped with the diagonally weighted
  $\ell_\infty$ norm $\|v\|_{\infty, [\eta]^{-1}} = \sup_i |v_i| / \eta_i$.
* `NormedSpace.weightedLinftyScaleEquiv` and `NormedSpace.weightedLinftyIso`: inverse-weight
  coordinatewise scaling equivalences `WeightedLinfty ι η ≃ₗ[ℝ] WithLp ∞ (ι → ℝ)` and
  `WeightedLinfty ι η ≃ₗᵢ[ℝ] WithLp ∞ (ι → ℝ)`.
* `NormedSpace.norm_weightedLinfty_eq` and `NormedSpace.norm_weightedLinfty_eq_sup'`: comparison
  with `Matrix.weightedInfNorm` and explicit maximum-ratio formula on nonempty finite index types.
* `NormedSpace.weightedLinftyCLM` and
  `NormedSpace.weightedLinftyIso_conj_weightedLinftyCLM`: induced continuous linear endomorphism on
  `WeightedLinfty ι η` for `A : Matrix ι ι ℝ` and its diagonal similarity conjugation to
  `Matrix.toLpCLM ∞`.
* `NormedSpace.norm_weightedLinftyCLM_eq_sup'` and `NormedSpace.logNorm_weightedLinftyCLM_eq_sup'`:
  explicit weighted row-sum formulas for the induced operator norm and logarithmic norm.
* `NormedSpace.weightedLinfty_finTwo_witness`: concrete non-degenerate `Fin 2` witness with
  non-uniform positive weights evaluating vector norm, operator norm, and logarithmic norm.
-/

public section

open Filter Function Matrix
open scoped ENNReal NNReal Topology

namespace NormedSpace

section WeightedLinfty

/-- Vector space `ι → ℝ` with diagonally weighted $\ell_\infty$ norm
$\|v\|_{\infty, [\eta]^{-1}} = \sup_i |v_i| / \eta_i$. -/
@[ext]
structure WeightedLinfty (ι : Type*) (η : ι → ℝ) where
  /-- Constructor wrapping `ι → ℝ` into `WeightedLinfty ι η`. -/
  ofPi ::
  /-- Underlying coordinate vector in `ι → ℝ`. -/
  toPi : ι → ℝ

namespace WeightedLinfty

/-- Underlying bijection between `WeightedLinfty ι η` and `ι → ℝ`. -/
protected def equiv {ι : Type*} (η : ι → ℝ) : WeightedLinfty ι η ≃ (ι → ℝ) :=
  ⟨toPi, ofPi, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instAddCommGroup {ι : Type*} (η : ι → ℝ) : AddCommGroup (WeightedLinfty ι η) :=
  (WeightedLinfty.equiv η).addCommGroup

/-- Additive equivalence between `WeightedLinfty ι η` and `ι → ℝ`. -/
protected def addEquiv {ι : Type*} (η : ι → ℝ) : WeightedLinfty ι η ≃+ (ι → ℝ) :=
  ⟨WeightedLinfty.equiv η, fun _ _ ↦ by rfl⟩

instance instModule {ι : Type*} (η : ι → ℝ) : Module ℝ (WeightedLinfty ι η) :=
  fast_instance% (WeightedLinfty.addEquiv η).module ℝ

section Simp

variable {ι : Type*} {η : ι → ℝ}

@[simp] theorem ofPi_toPi (u : WeightedLinfty ι η) : ofPi u.toPi = u := rfl

@[simp] theorem toPi_ofPi (u : ι → ℝ) : (ofPi u : WeightedLinfty ι η).toPi = u := rfl

@[simp] theorem toPi_zero : (0 : WeightedLinfty ι η).toPi = 0 := by rfl

@[simp] theorem toPi_add (u v : WeightedLinfty ι η) : (u + v).toPi = u.toPi + v.toPi := by rfl

@[simp] theorem toPi_sub (u v : WeightedLinfty ι η) : (u - v).toPi = u.toPi - v.toPi := by rfl

@[simp] theorem toPi_neg (u : WeightedLinfty ι η) : (-u).toPi = -u.toPi := by rfl

@[simp] theorem toPi_smul (c : ℝ) (u : WeightedLinfty ι η) : (c • u).toPi = c • u.toPi := by rfl

@[simp] theorem toPi_sum {α : Type*} (s : Finset α) (f : α → WeightedLinfty ι η) :
    (∑ a ∈ s, f a).toPi = ∑ a ∈ s, (f a).toPi := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons _ _ _ ih => simp [ih]

end Simp

/-- Canonical `ℝ`-linear equivalence `(ι → ℝ) ≃ₗ[ℝ] WeightedLinfty ι η`. -/
def linearEquiv {ι : Type*} (η : ι → ℝ) : (ι → ℝ) ≃ₗ[ℝ] WeightedLinfty ι η where
  toFun := ofPi
  invFun := toPi
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

@[simp] theorem linearEquiv_apply {ι : Type*} (η : ι → ℝ) (u : ι → ℝ) :
    linearEquiv η u = ofPi u := by rfl

@[simp] theorem linearEquiv_symm_apply {ι : Type*} (η : ι → ℝ) (v : WeightedLinfty ι η) :
    (linearEquiv η).symm v = v.toPi := by rfl

end WeightedLinfty

instance instModuleFiniteWeightedLinfty {ι : Type*} [Finite ι] (η : ι → ℝ) :
    FiniteDimensional ℝ (WeightedLinfty ι η) :=
  Module.Finite.equiv (WeightedLinfty.linearEquiv η)

/-- Coordinatewise inverse-weight scaling `WeightedLinfty ι η ≃ₗ[ℝ] WithLp ∞ (ι → ℝ)`. -/
noncomputable def weightedLinftyScaleEquiv {ι : Type*} (η : ι → ℝ) [Fact (∀ i, 0 < η i)] :
    WeightedLinfty ι η ≃ₗ[ℝ] WithLp ∞ (ι → ℝ) where
  toFun v := WithLp.toLp ∞ (fun i ↦ v.toPi i / η i)
  invFun w := WeightedLinfty.ofPi (fun i ↦ η i * w.ofLp i)
  left_inv v := by ext i; exact mul_div_cancel₀ _ ((Fact.out : ∀ j, 0 < η j) i).ne'
  right_inv w := by ext i; exact mul_div_cancel_left₀ _ ((Fact.out : ∀ j, 0 < η j) i).ne'
  map_add' _ _ := by ext i; simp [add_div]
  map_smul' _ _ := by ext i; simp [mul_div_assoc]

section NormedWeightedLinfty

variable {ι : Type*} [Fintype ι] (η : ι → ℝ) [Fact (∀ i, 0 < η i)]

noncomputable instance instNormedAddCommGroupWeightedLinfty :
    NormedAddCommGroup (WeightedLinfty ι η) :=
  NormedAddCommGroup.induced (WeightedLinfty ι η) (WithLp ∞ (ι → ℝ))
    (weightedLinftyScaleEquiv η) (weightedLinftyScaleEquiv η).injective

instance instNormedSpaceWeightedLinfty : NormedSpace ℝ (WeightedLinfty ι η) where
  norm_smul_le c v := by
    change ‖weightedLinftyScaleEquiv η (c • v)‖ ≤ ‖c‖ * ‖weightedLinftyScaleEquiv η v‖
    rw [map_smul]
    exact norm_smul_le c _

/-- Isometric linear equivalence `WeightedLinfty ι η ≃ₗᵢ[ℝ] WithLp ∞ (ι → ℝ)`. -/
noncomputable def weightedLinftyIso : WeightedLinfty ι η ≃ₗᵢ[ℝ] WithLp ∞ (ι → ℝ) where
  toLinearEquiv := weightedLinftyScaleEquiv η
  norm_map' _ := by rfl

@[simp] theorem weightedLinftyIso_apply (v : WeightedLinfty ι η) :
    weightedLinftyIso η v = WithLp.toLp ∞ (fun i ↦ v.toPi i / η i) := by rfl

@[simp] theorem weightedLinftyIso_symm_apply (w : WithLp ∞ (ι → ℝ)) :
    (weightedLinftyIso η).symm w = WeightedLinfty.ofPi (fun i ↦ η i * w.ofLp i) := by rfl

instance instCompleteSpaceWeightedLinfty : CompleteSpace (WeightedLinfty ι η) :=
  (weightedLinftyIso η).toIsometryEquiv.completeSpace

/-- The norm on `WeightedLinfty ι η` equals `Matrix.weightedInfNorm η v.toPi`. -/
theorem norm_weightedLinfty_eq (v : WeightedLinfty ι η) :
    ‖v‖ = Matrix.weightedInfNorm η v.toPi := by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    have : Subsingleton (WeightedLinfty ι η) :=
      ⟨fun _ _ ↦ WeightedLinfty.ext (funext fun i ↦ IsEmpty.elim ‹_› i)⟩
    rw [Subsingleton.elim v 0, norm_zero, WeightedLinfty.toPi_zero, Matrix.weightedInfNorm_zero]
  | inr _ =>
    change ‖WithLp.toLp ∞ (fun i ↦ v.toPi i / η i)‖ = _
    have hof : ∀ i, ‖(WithLp.toLp ∞ fun j ↦ v.toPi j / η j).ofLp i‖ = |v.toPi i / η i| :=
      fun i ↦ by rw [WithLp.ofLp_toLp, Real.norm_eq_abs]
    rw [PiLp.norm_eq_ciSup]
    refine le_antisymm (ciSup_le fun i ↦ ?_) ?_
    · rw [hof i]
      exact Matrix.abs_div_le_weightedInfNorm η v.toPi i
    · rw [Matrix.weightedInfNorm_le_iff (Real.iSup_nonneg fun _ ↦ norm_nonneg _)]
      intro i
      rw [← hof i]
      exact le_ciSup
        (Finite.bddAbove_range (fun k ↦ ‖(WithLp.toLp ∞ fun j ↦ v.toPi j / η j).ofLp k‖)) i

/-- On a nonempty finite index type, `‖v‖ = max_i |v.toPi i| / η i` in `WeightedLinfty ι η`. -/
theorem norm_weightedLinfty_eq_sup' [Nonempty ι] (v : WeightedLinfty ι η) :
    ‖v‖ = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |v.toPi i| / η i) := by
  have hη : ∀ i, 0 < η i := Fact.out
  rw [norm_weightedLinfty_eq]
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun i _ ↦ ?_)
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    rw [Matrix.weightedInfNorm_le_iff (le_trans (div_nonneg (abs_nonneg _) (hη i₀).le)
      (Finset.le_sup' (fun i ↦ |v.toPi i| / η i) (Finset.mem_univ i₀)))]
    intro i
    rw [abs_div, abs_of_pos (hη i)]
    exact Finset.le_sup' (fun k ↦ |v.toPi k| / η k) (Finset.mem_univ i)
  · rw [← abs_of_pos (hη i), ← abs_div]
    exact Matrix.abs_div_le_weightedInfNorm η v.toPi i

/-- Induced continuous linear endomorphism on `WeightedLinfty ι η` for `A : Matrix ι ι ℝ`. -/
noncomputable def weightedLinftyCLM (A : Matrix ι ι ℝ) :
    WeightedLinfty ι η →L[ℝ] WeightedLinfty ι η :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WeightedLinfty.ofPi (A *ᵥ v.toPi)
      map_add' := fun _ _ ↦ by ext i; simp [mulVec_add]
      map_smul' := fun _ _ ↦ by ext i; simp [mulVec_smul] }

@[simp] theorem weightedLinftyCLM_apply (A : Matrix ι ι ℝ) (v : WeightedLinfty ι η) :
    weightedLinftyCLM η A v = WeightedLinfty.ofPi (A *ᵥ v.toPi) := by rfl

/-- Similarity conjugation of `weightedLinftyCLM η A` by `weightedLinftyIso η`. -/
theorem weightedLinftyIso_conj_weightedLinftyCLM [DecidableEq ι] (A : Matrix ι ι ℝ) :
    (weightedLinftyIso η : WeightedLinfty ι η →L[ℝ] WithLp ∞ (ι → ℝ)) ∘L
        weightedLinftyCLM η A ∘L
        ((weightedLinftyIso η).symm : WithLp ∞ (ι → ℝ) →L[ℝ] WeightedLinfty ι η) =
      Matrix.toLpCLM ∞ (Matrix.of fun i j ↦ (η j / η i) * A i j) := by
  ext w i
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe'',
    weightedLinftyIso_symm_apply, weightedLinftyCLM_apply, weightedLinftyIso_apply,
    Matrix.toLpCLM_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end NormedWeightedLinfty

private lemma norm_conj_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) (T : E →L[ℝ] E) :
    ‖(e : E →L[ℝ] F) ∘L T ∘L (e.symm : F →L[ℝ] E)‖ = ‖T‖ := by
  rw [ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

private lemma logNorm_conj_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (T : E →L[ℝ] E) :
    ((e : E →L[ℝ] F) ∘L T ∘L (e.symm : F →L[ℝ] E)).logNorm = T.logNorm := by
  have h1 : ‖(1 : F →L[ℝ] F)‖ = ‖(1 : E →L[ℝ] E)‖ := by
    rw [show (1 : F →L[ℝ] F) = (e : E →L[ℝ] F) ∘L (1 : E →L[ℝ] E) ∘L (e.symm : F →L[ℝ] E) from
      by ext y; simp, norm_conj_linearIsometryEquiv]
  rw [ContinuousLinearMap.logNorm_eq_sInf, ContinuousLinearMap.logNorm_eq_sInf]
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_Ioi]
  refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
  rw [show 1 + t • ((e : E →L[ℝ] F) ∘L T ∘L (e.symm : F →L[ℝ] E)) =
      (e : E →L[ℝ] F) ∘L (1 + t • T) ∘L (e.symm : F →L[ℝ] E) from by ext y; simp,
    norm_conj_linearIsometryEquiv, h1]

private lemma norm_toLpCLM_top_eq_sup' {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (B : Matrix ι ι ℝ) :
    ‖Matrix.toLpCLM ∞ B‖ = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j, |B i j|) := by
  set M := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j, |B i j|)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hM_nn : 0 ≤ M := (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans
    (Finset.le_sup' (fun i ↦ ∑ j, |B i j|) (Finset.mem_univ i₀))
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ hM_nn fun x ↦ ?_) ?_
  · rw [PiLp.norm_eq_ciSup]
    refine ciSup_le fun i ↦ ?_
    rw [Matrix.toLpCLM_apply, WithLp.ofLp_toLp, Real.norm_eq_abs, Matrix.mulVec, dotProduct]
    calc |∑ j, B i j * x.ofLp j|
      _ ≤ ∑ j, |B i j| * ‖x‖ := (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ ↦ (abs_mul _ _).trans_le
            (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (abs_nonneg _)))
      _ ≤ M * ‖x‖ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right
            (Finset.le_sup' (fun k ↦ ∑ j, |B k j|) (Finset.mem_univ i)) (norm_nonneg _)
  · obtain ⟨im, _, him⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ ∑ j, |B i j|)
    let x : WithLp ∞ (ι → ℝ) := WithLp.toLp ∞ (fun j ↦ if 0 ≤ B im j then (1 : ℝ) else -1)
    have hxa : ∀ j : ι, |x.ofLp j| = 1 := fun j ↦ by dsimp [x]; split_ifs <;> norm_num
    have hxn : ‖x‖ = 1 := by
      rw [PiLp.norm_eq_ciSup]
      exact (ciSup_le fun j ↦ by rw [Real.norm_eq_abs, hxa j]).antisymm
        (le_ciSup_of_le (Finite.bddAbove_range _) i₀ (by rw [Real.norm_eq_abs, hxa i₀]))
    have hBx : (Matrix.toLpCLM ∞ B x).ofLp im = M := by
      rw [Matrix.toLpCLM_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
      change ∑ j, B im j * x.ofLp j = Finset.univ.sup' Finset.univ_nonempty _
      rw [him]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [x]
      split_ifs with h0
      · rw [mul_one, abs_of_nonneg h0]
      · rw [mul_neg_one, abs_of_neg (not_le.mp h0)]
    calc M = ‖(Matrix.toLpCLM ∞ B x).ofLp im‖ := by
          rw [Real.norm_eq_abs, hBx, abs_of_nonneg hM_nn]
      _ ≤ ‖Matrix.toLpCLM ∞ B x‖ := PiLp.norm_apply_le _ im
      _ ≤ ‖Matrix.toLpCLM ∞ B‖ * ‖x‖ := (Matrix.toLpCLM ∞ B).le_opNorm x
      _ = ‖Matrix.toLpCLM ∞ B‖ := by rw [hxn, mul_one]

/-- Induced matrix norm on `WeightedLinfty ι η`. -/
theorem norm_weightedLinftyCLM_eq_sup' {ι : Type*} [Fintype ι] [Nonempty ι]
    (η : ι → ℝ) [Fact (∀ i, 0 < η i)] (A : Matrix ι ι ℝ) :
    ‖weightedLinftyCLM η A‖ =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j, (η j / η i) * |A i j|) := by
  classical
  have hη : ∀ i, 0 < η i := Fact.out
  rw [← norm_conj_linearIsometryEquiv (weightedLinftyIso η) (weightedLinftyCLM η A),
    weightedLinftyIso_conj_weightedLinftyCLM, norm_toLpCLM_top_eq_sup']
  refine congrArg (Finset.univ.sup' Finset.univ_nonempty) (funext fun i ↦
    Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [Matrix.of_apply, abs_mul, abs_of_pos (div_pos (hη j) (hη i))]

/-- Induced matrix logarithmic norm on `WeightedLinfty ι η`. -/
theorem logNorm_weightedLinftyCLM_eq_sup' {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (η : ι → ℝ) [Fact (∀ i, 0 < η i)] (A : Matrix ι ι ℝ) :
    (weightedLinftyCLM η A).logNorm =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ A i i + ∑ j ∈ Finset.univ.erase i, (η j / η i) * |A i j|) := by
  have hη : ∀ i, 0 < η i := Fact.out
  rw [← logNorm_conj_linearIsometryEquiv (weightedLinftyIso η) (weightedLinftyCLM η A),
    weightedLinftyIso_conj_weightedLinftyCLM, ← Matrix.lpLogNorm_def,
    Matrix.lpLogNorm_top_eq_sup']
  refine congrArg (Finset.univ.sup' Finset.univ_nonempty) (funext fun i ↦ ?_)
  rw [Matrix.of_apply, div_self (hη i).ne', one_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.of_apply, abs_mul, abs_of_pos (div_pos (hη j) (hη i))]

/-- Concrete non-degenerate `Fin 2` witness with non-uniform positive weights `η = ![1, 2]`,
vector `v = ![3, -4]`, and matrix `A = ![![-3, 1], ![2, -1]]`, verifying `‖v‖ = 3`,
`‖weightedLinftyCLM η A‖ = 5`, and `(weightedLinftyCLM η A).logNorm = 0`. -/
theorem weightedLinfty_finTwo_witness :
    let η : Fin 2 → ℝ := ![1, 2]
    let _ : Fact (∀ i, 0 < η i) := ⟨fun i ↦ by fin_cases i <;> norm_num [η]⟩
    let v : WeightedLinfty (Fin 2) η := WeightedLinfty.ofPi ![3, -4]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-3, 1], ![2, -1]]
    ‖v‖ = 3 ∧ ‖weightedLinftyCLM η A‖ = 5 ∧ (weightedLinftyCLM η A).logNorm = 0 := by
  intro η hη v A
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_weightedLinfty_eq_sup']
    simp [Fin.univ_succ, η, v]
    norm_num
  · rw [norm_weightedLinftyCLM_eq_sup']
    simp [Fin.univ_succ, η, A]
    norm_num
  · rw [logNorm_weightedLinftyCLM_eq_sup']
    simp [Fin.univ_succ, η, A]
    norm_num

end WeightedLinfty

end NormedSpace
