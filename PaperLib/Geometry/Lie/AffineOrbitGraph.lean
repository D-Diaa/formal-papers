module

public import PaperLib.Geometry.Lie.AffineVectorField
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Analytic Orbit-Graph Integration for Transitive Affine Lie Subalgebras

Establishes the real-analytic orbit-graph integration theorem for finite-dimensional Lie
subalgebras of infinitesimal affine transformations (`Affine.VectorField n`): whenever a Lie
subalgebra $\mathfrak{g} \le \mathfrak{aff}(\mathbb{R}^n \times \mathbb{R})$ contains $n$ elements
$E_0, \dots, E_{n-1}$ spanning the horizontal subspace $\mathbb{R}^n \times \{0\}$ at the origin
and every element of $\mathfrak{g}$ vanishing horizontally at $0$ also vanishes vertically at $0$,
the ordered exponential orbit map $\Phi(t_0, \dots, t_{n-1}) =
(\exp(t_0 E_0) \cdots \exp(t_{n-1} E_{n-1}))(0)$ is Locally invertible over $\mathbb{R}^n$ at $0$
and defines a genuine real-analytic hypersurface graph $u = F(x)$ on an open neighborhood $U$ of
$0$ to which all vector fields in $\mathfrak{g}$ are tangent and on which the ambient affine group
acts locally transitively (forcing constant Hessian rank near $0$).

## Main declarations

- `Affine.VectorField.orbitProdMatrix`, `Affine.VectorField.orbitProdInvMatrix`,
  `Affine.VectorField.orbitMap`, `Affine.VectorField.orbitAffineEquiv`: ordered product of
  one-parameter affine exponential matrices, its explicit inverse, the base-origin orbit map
  $\Phi \colon \mathbb{R}^n \to \mathbb{R}^n \times \mathbb{R}$, and the bundled affine
  equivalence.
- `Affine.VectorField.exists_analytic_graph_of_lieSubalgebra`: **Analytic Orbit-Graph Integration
  Theorem** producing a real-analytic function $F \colon \mathbb{R}^n \to \mathbb{R}$ on an open
  neighborhood $U$ of $0$ with $F(0) = 0$, $DF(0) = 0$, tangency of all $X \in \mathfrak{g}$ on
  $U$, local affine homogeneity at $0$, and Hessian entry formula
  $H_F(0)(e_i, e_j) = (E_j)_c(i)$.
- `Affine.VectorField.paraboloidTranslationSubalgebra_witness`: concrete 3-dimensional Lie
  subalgebra witness in $\mathbb{R}^4$ integrating to a real-analytic locally affinely homogeneous
  hypersurface of constant Hessian rank $2$.
-/

@[expose] public section

noncomputable section

open Filter NormedSpace Set Topology
open scoped ContDiff Matrix Matrix.Norms.Operator

namespace Affine

namespace VectorField

section OrbitGraphIntegration

attribute [local instance] TauCeti.normedAlgebraRatOfReal

variable {n : ℕ}

/-- Ordered product of homogeneous flow matrices along a list `l : List (Fin n)`. -/
def listProdMatrix (l : List (Fin n)) (E : Fin n → VectorField n) (t : Fin n → ℝ) :
    Matrix (HomogIdx n) (HomogIdx n) ℝ :=
  l.foldr (fun i acc ↦ NormedSpace.exp ((t i • E i).toHomogMatrix) * acc) 1

/-- Reversed inverse product of homogeneous flow matrices along `l : List (Fin n)`. -/
def listProdInvMatrix (l : List (Fin n)) (E : Fin n → VectorField n) (t : Fin n → ℝ) :
    Matrix (HomogIdx n) (HomogIdx n) ℝ :=
  l.foldr (fun i acc ↦ acc * NormedSpace.exp (((-t i) • E i).toHomogMatrix)) 1

/-- Ordered product of homogeneous flow matrices `∏ i : Fin n, exp(t i • E i)`. -/
def orbitProdMatrix (E : Fin n → VectorField n) (t : Fin n → ℝ) :
    Matrix (HomogIdx n) (HomogIdx n) ℝ :=
  listProdMatrix (List.finRange n) E t

/-- Inverse homogeneous matrix `(orbitProdMatrix E t)⁻¹` formed by reversing factors with `-t`. -/
def orbitProdInvMatrix (E : Fin n → VectorField n) (t : Fin n → ℝ) :
    Matrix (HomogIdx n) (HomogIdx n) ℝ :=
  listProdInvMatrix (List.finRange n) E t

/-- Ordered affine orbit map `t ↦ (exp(t₀ E₀) ⋯ exp(t_{n-1} E_{n-1}))(0)` on `Fin n → ℝ`. -/
def orbitMap (E : Fin n → VectorField n) (t : Fin n → ℝ) : (Fin n → ℝ) × ℝ :=
  ofHomogVec ((orbitProdMatrix E t).mulVec (toHomogVec 0))

/-- Definitional unfolding of `Affine.VectorField.orbitMap`. -/
theorem orbitMap_def (E : Fin n → VectorField n) (t : Fin n → ℝ) :
    orbitMap E t = ofHomogVec ((orbitProdMatrix E t).mulVec (toHomogVec 0)) := rfl

private def evalZeroCLM (n : ℕ) :
    Matrix (HomogIdx n) (HomogIdx n) ℝ →L[ℝ] ((Fin n → ℝ) × ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ ofHomogVec (M.mulVec (toHomogVec 0))
      map_add' := fun M₁ M₂ ↦ by rw [Matrix.add_mulVec]; rfl
      map_smul' := fun r M ↦ by rw [Matrix.smul_mulVec]; rfl }

private lemma evalZeroCLM_apply (M : Matrix (HomogIdx n) (HomogIdx n) ℝ) :
    evalZeroCLM n M = ofHomogVec (M.mulVec (toHomogVec 0)) := rfl

private lemma listProdMatrix_zero (l : List (Fin n)) (E : Fin n → VectorField n) :
    listProdMatrix l E 0 = 1 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    unfold listProdMatrix at ih ⊢
    rw [List.foldr_cons, ih]
    simp

private lemma listProdInvMatrix_zero (l : List (Fin n)) (E : Fin n → VectorField n) :
    listProdInvMatrix l E 0 = 1 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    unfold listProdInvMatrix at ih ⊢
    rw [List.foldr_cons, ih]
    simp

@[simp]
theorem orbitMap_zero (E : Fin n → VectorField n) : orbitMap E 0 = 0 := by
  rw [orbitMap_def, orbitProdMatrix, listProdMatrix_zero, Matrix.one_mulVec, ofHomogVec_toHomogVec]

private lemma listProdMatrix_append (l₁ l₂ : List (Fin n)) (E : Fin n → VectorField n)
    (t : Fin n → ℝ) :
    listProdMatrix (l₁ ++ l₂) E t = listProdMatrix l₁ E t * listProdMatrix l₂ E t := by
  induction l₁ with
  | nil => simp [listProdMatrix]
  | cons i l₁ ih =>
    unfold listProdMatrix at ih ⊢
    simp only [List.cons_append, List.foldr_cons]
    rw [ih, Matrix.mul_assoc]

private lemma exp_mul_exp_neg_toHomogMatrix (r : ℝ) (X : VectorField n) :
    NormedSpace.exp ((r • X).toHomogMatrix) * NormedSpace.exp (((-r) • X).toHomogMatrix) = 1 := by
  have hcomm : Commute ((r • X).toHomogMatrix) (((-r) • X).toHomogMatrix) := by
    rw [toHomogMatrix_smul, toHomogMatrix_smul]
    exact (Commute.refl X.toHomogMatrix).smul_left r |>.smul_right (-r)
  rw [← Matrix.exp_add_of_commute _ _ hcomm, ← toHomogMatrix_add, neg_smul, add_neg_cancel,
    toHomogMatrix_zero, NormedSpace.exp_zero]

/-- Right-inverse identity `listProdMatrix l E t * listProdInvMatrix l E t = 1`. -/
theorem listProdMatrix_mul_inv (l : List (Fin n)) (E : Fin n → VectorField n)
    (t : Fin n → ℝ) :
    listProdMatrix l E t * listProdInvMatrix l E t = 1 := by
  induction l with
  | nil => simp [listProdMatrix, listProdInvMatrix]
  | cons i l ih =>
    change (NormedSpace.exp ((t i • E i).toHomogMatrix) * listProdMatrix l E t) *
        (listProdInvMatrix l E t * NormedSpace.exp (((-t i) • E i).toHomogMatrix)) = 1
    calc (NormedSpace.exp ((t i • E i).toHomogMatrix) * listProdMatrix l E t) *
          (listProdInvMatrix l E t * NormedSpace.exp (((-t i) • E i).toHomogMatrix))
        = NormedSpace.exp ((t i • E i).toHomogMatrix) *
            (listProdMatrix l E t * listProdInvMatrix l E t) *
            NormedSpace.exp (((-t i) • E i).toHomogMatrix) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [ih, Matrix.mul_one, exp_mul_exp_neg_toHomogMatrix]

/-- Left-inverse identity `listProdInvMatrix l E t * listProdMatrix l E t = 1`. -/
theorem listProdInvMatrix_mul (l : List (Fin n)) (E : Fin n → VectorField n)
    (t : Fin n → ℝ) :
    listProdInvMatrix l E t * listProdMatrix l E t = 1 := by
  induction l with
  | nil => simp [listProdMatrix, listProdInvMatrix]
  | cons i l ih =>
    have hneg := exp_mul_exp_neg_toHomogMatrix (-t i) (E i)
    rw [neg_neg] at hneg
    change (listProdInvMatrix l E t * NormedSpace.exp (((-t i) • E i).toHomogMatrix)) *
        (NormedSpace.exp ((t i • E i).toHomogMatrix) * listProdMatrix l E t) = 1
    calc (listProdInvMatrix l E t * NormedSpace.exp (((-t i) • E i).toHomogMatrix)) *
          (NormedSpace.exp ((t i • E i).toHomogMatrix) * listProdMatrix l E t)
        = listProdInvMatrix l E t *
            (NormedSpace.exp (((-t i) • E i).toHomogMatrix) *
              NormedSpace.exp ((t i • E i).toHomogMatrix)) *
            listProdMatrix l E t := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hneg, Matrix.mul_one, ih]

/-- The last entry of `orbitProdMatrix E t *ᵥ toHomogVec p` is `1`. -/
theorem mulVec_orbitProdMatrix_inr (E : Fin n → VectorField n) (t : Fin n → ℝ)
    (p : (Fin n → ℝ) × ℝ) :
    (orbitProdMatrix E t).mulVec (toHomogVec p) (Sum.inr Unit.unit) = 1 := by
  unfold orbitProdMatrix listProdMatrix
  induction (List.finRange n) generalizing p with
  | nil => simp [Matrix.one_mulVec]
  | cons i l ih =>
    let Mtail := l.foldr (fun j acc ↦ NormedSpace.exp ((t j • E j).toHomogMatrix) * acc) 1
    change (NormedSpace.exp ((t i • E i).toHomogMatrix) * Mtail).mulVec (toHomogVec p)
      (Sum.inr Unit.unit) = 1
    rw [← Matrix.mulVec_mulVec]
    have htail : toHomogVec (ofHomogVec (Mtail.mulVec (toHomogVec p))) =
        Mtail.mulVec (toHomogVec p) := by
      ext idx
      rcases idx with (k | ⟨⟩) | ⟨⟩
      · rfl
      · rfl
      · exact (ih p).symm
    rw [← htail]
    exact mulVec_exp_toHomogMatrix_inr (t i • E i) _

/-- The last entry of `orbitProdInvMatrix E t *ᵥ toHomogVec p` is `1`. -/
theorem mulVec_orbitProdInvMatrix_inr (E : Fin n → VectorField n) (t : Fin n → ℝ)
    (p : (Fin n → ℝ) × ℝ) :
    (orbitProdInvMatrix E t).mulVec (toHomogVec p) (Sum.inr Unit.unit) = 1 := by
  unfold orbitProdInvMatrix listProdInvMatrix
  induction (List.finRange n) generalizing p with
  | nil => simp [Matrix.one_mulVec]
  | cons i l ih =>
    let Mtail := l.foldr (fun j acc ↦ acc * NormedSpace.exp (((-t j) • E j).toHomogMatrix)) 1
    change (Mtail * NormedSpace.exp (((-t i) • E i).toHomogMatrix)).mulVec (toHomogVec p)
      (Sum.inr Unit.unit) = 1
    rw [← Matrix.mulVec_mulVec]
    have hexp : toHomogVec (ofHomogVec ((NormedSpace.exp (((-t i) • E i).toHomogMatrix)).mulVec
        (toHomogVec p))) =
        (NormedSpace.exp (((-t i) • E i).toHomogMatrix)).mulVec (toHomogVec p) := by
      ext idx
      rcases idx with (k | ⟨⟩) | ⟨⟩
      · rfl
      · rfl
      · exact (mulVec_exp_toHomogMatrix_inr ((-t i) • E i) p).symm
    rw [← hexp]
    exact ih _

/-- Bundled affine automorphism `exp(t₀ E₀) ⋯ exp(t_{n-1} E_{n-1})` of `(Fin n → ℝ) × ℝ`. -/
def orbitAffineEquiv (E : Fin n → VectorField n) (t : Fin n → ℝ) :
    ((Fin n → ℝ) × ℝ) ≃ᵃ[ℝ] ((Fin n → ℝ) × ℝ) :=
  homogAffineEquiv (orbitProdMatrix E t) (orbitProdInvMatrix E t)
    (mulVec_orbitProdMatrix_inr E t) (mulVec_orbitProdInvMatrix_inr E t)
    (listProdInvMatrix_mul (List.finRange n) E t)
    (listProdMatrix_mul_inv (List.finRange n) E t)

@[simp]
theorem orbitAffineEquiv_apply_zero (E : Fin n → VectorField n) (t : Fin n → ℝ) :
    orbitAffineEquiv E t 0 = orbitMap E t := rfl

private lemma conj_listProdInv_mem (𝔤 : LieSubalgebra ℝ (VectorField n))
    {E : Fin n → VectorField n} (hE : ∀ i, E i ∈ 𝔤)
    (l : List (Fin n)) {X : VectorField n} (hX : X ∈ 𝔤) (t : Fin n → ℝ) :
    ∃ Z ∈ 𝔤,
      listProdInvMatrix l E t * X.toHomogMatrix * listProdMatrix l E t = Z.toHomogMatrix := by
  induction l generalizing X with
  | nil => exact ⟨X, hX, by simp [listProdMatrix, listProdInvMatrix]⟩
  | cons i l ih =>
    obtain ⟨W, hW, hW_eq⟩ := conj_exp_mem_of_mem 𝔤 (hE i) hX (-t i)
    rw [neg_neg] at hW_eq
    obtain ⟨Z, hZ, hZ_eq⟩ := ih hW
    refine ⟨Z, hZ, ?_⟩
    change (listProdInvMatrix l E t * NormedSpace.exp (((-t i) • E i).toHomogMatrix)) *
        X.toHomogMatrix *
        (NormedSpace.exp ((t i • E i).toHomogMatrix) * listProdMatrix l E t) = Z.toHomogMatrix
    calc (listProdInvMatrix l E t * NormedSpace.exp (((-t i) • E i).toHomogMatrix)) *
          X.toHomogMatrix *
          (NormedSpace.exp ((t i • E i).toHomogMatrix) * listProdMatrix l E t)
        = listProdInvMatrix l E t *
            (NormedSpace.exp (((-t i) • E i).toHomogMatrix) * X.toHomogMatrix *
              NormedSpace.exp ((t i • E i).toHomogMatrix)) *
            listProdMatrix l E t := by
          simp only [Matrix.mul_assoc]
      _ = Z.toHomogMatrix := by rw [hW_eq, hZ_eq]

private lemma analyticAt_listProdMatrix (l : List (Fin n)) (E : Fin n → VectorField n)
    (t₀ : Fin n → ℝ) :
    AnalyticAt ℝ (listProdMatrix l E) t₀ := by
  induction l with
  | nil => exact analyticAt_const
  | cons i l ih =>
    change AnalyticAt ℝ
      (fun t ↦ NormedSpace.exp ((t i • E i).toHomogMatrix) * listProdMatrix l E t) t₀
    let L : (Fin n → ℝ) →L[ℝ] Matrix (HomogIdx n) (HomogIdx n) ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun t ↦ t i • (E i).toHomogMatrix
          map_add' := fun t₁ t₂ ↦ by simp [add_smul]
          map_smul' := fun c t ↦ by simp [mul_smul] }
    have hexp : AnalyticAt ℝ
        (fun t : Fin n → ℝ ↦ NormedSpace.exp ((t i • E i).toHomogMatrix)) t₀ := by
      have hfn : (fun t : Fin n → ℝ ↦ NormedSpace.exp ((t i • E i).toHomogMatrix)) =
          NormedSpace.exp ∘ L := by
        ext t r c
        change NormedSpace.exp ((t i • E i).toHomogMatrix) r c =
          NormedSpace.exp (t i • (E i).toHomogMatrix) r c
        rw [toHomogMatrix_smul]
      rw [hfn]
      exact (NormedSpace.exp_analytic (L t₀)).comp (L.analyticAt t₀)
    exact hexp.mul ih

private lemma analyticAt_listProdInvMatrix (l : List (Fin n)) (E : Fin n → VectorField n)
    (t₀ : Fin n → ℝ) :
    AnalyticAt ℝ (listProdInvMatrix l E) t₀ := by
  induction l with
  | nil => exact analyticAt_const
  | cons i l ih =>
    change AnalyticAt ℝ
      (fun t ↦ listProdInvMatrix l E t * NormedSpace.exp (((-t i) • E i).toHomogMatrix)) t₀
    let L : (Fin n → ℝ) →L[ℝ] Matrix (HomogIdx n) (HomogIdx n) ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun t ↦ (-t i) • (E i).toHomogMatrix
          map_add' := fun t₁ t₂ ↦ by simp [neg_add_rev, add_smul, add_comm]
          map_smul' := fun c t ↦ by simp [mul_smul] }
    have hexp : AnalyticAt ℝ
        (fun t : Fin n → ℝ ↦ NormedSpace.exp (((-t i) • E i).toHomogMatrix)) t₀ := by
      have hfn : (fun t : Fin n → ℝ ↦ NormedSpace.exp (((-t i) • E i).toHomogMatrix)) =
          NormedSpace.exp ∘ L := by
        ext t r c
        change NormedSpace.exp (((-t i) • E i).toHomogMatrix) r c =
          NormedSpace.exp ((-t i) • (E i).toHomogMatrix) r c
        rw [toHomogMatrix_smul]
      rw [hfn]
      exact (NormedSpace.exp_analytic (L t₀)).comp (L.analyticAt t₀)
    exact ih.mul hexp

private lemma analyticAt_orbitMap (E : Fin n → VectorField n) (t₀ : Fin n → ℝ) :
    AnalyticAt ℝ (orbitMap E) t₀ := by
  have han : AnalyticAt ℝ (orbitProdMatrix E) t₀ :=
    analyticAt_listProdMatrix (List.finRange n) E t₀
  exact ((evalZeroCLM n).analyticAt _).comp han

private lemma hasDerivAt_orbitMap_update (E : Fin n → VectorField n)
    (t₀ : Fin n → ℝ) (j : Fin n) :
    HasDerivAt (fun s : ℝ ↦ orbitMap E (Function.update t₀ j (t₀ j + s)))
      (evalZeroCLM n (listProdMatrix ((List.finRange n).take j.1) E t₀ *
        (E j).toHomogMatrix *
        listProdMatrix ((List.finRange n).drop j.1) E t₀)) 0 := by
  have hsplit : List.finRange n =
      (List.finRange n).take j.1 ++ j :: (List.finRange n).drop (j.1 + 1) := by
    have hlen : j.1 < (List.finRange n).length := by simp
    have hget : (List.finRange n)[j.1] = j := by simp
    conv_lhs => rw [← List.take_append_drop j.1 (List.finRange n),
      List.drop_eq_getElem_cons hlen, hget]
  have hdrop : (List.finRange n).drop j.1 = j :: (List.finRange n).drop (j.1 + 1) := by
    have hlen : j.1 < (List.finRange n).length := by simp
    have hget : (List.finRange n)[j.1] = j := by simp
    rw [List.drop_eq_getElem_cons hlen, hget]
  have hnot_take : j ∉ (List.finRange n).take j.1 := by
    intro hmem
    rcases List.mem_take_iff_getElem.mp hmem with ⟨k, hk, hget⟩
    simp only [List.length_finRange, min_eq_left j.2.le] at hk
    simp only [List.getElem_finRange] at hget
    have : k = j.1 := congrArg Fin.val hget
    omega
  have hnot_drop : j ∉ (List.finRange n).drop (j.1 + 1) := by
    intro hmem
    rw [List.mem_iff_getElem] at hmem
    rcases hmem with ⟨k, _, hget⟩
    simp only [List.getElem_drop, List.getElem_finRange] at hget
    have : j.1 + 1 + k = j.1 := congrArg Fin.val hget
    omega
  have hconst_list : ∀ (l : List (Fin n)), j ∉ l → ∀ s : ℝ,
      listProdMatrix l E (Function.update t₀ j (t₀ j + s)) = listProdMatrix l E t₀ := by
    intro l hnj s
    induction l with
    | nil => rfl
    | cons k l ih =>
      have hkj : k ≠ j := fun h ↦ hnj (h ▸ List.mem_cons_self)
      have hnj' : j ∉ l := fun hm ↦ hnj (List.mem_cons_of_mem _ hm)
      unfold listProdMatrix at ih ⊢
      simp only [List.foldr_cons, Function.update_of_ne hkj]
      rw [ih hnj']
  have hfun : (fun s : ℝ ↦ orbitMap E (Function.update t₀ j (t₀ j + s))) =
      fun s : ℝ ↦
        (evalZeroCLM n)
          (listProdMatrix ((List.finRange n).take j.1) E t₀ *
            (NormedSpace.exp (t₀ j • (E j).toHomogMatrix) *
              (NormedSpace.exp (s • (E j).toHomogMatrix) *
                listProdMatrix ((List.finRange n).drop (j.1 + 1)) E t₀))) := by
    ext s i
    · rw [orbitMap_def]
      unfold orbitProdMatrix
      conv_lhs => rw [hsplit]
      rw [listProdMatrix_append, hconst_list _ hnot_take s]
      have hcons : listProdMatrix (j :: (List.finRange n).drop (j.1 + 1)) E
            (Function.update t₀ j (t₀ j + s)) =
          (NormedSpace.exp (t₀ j • (E j).toHomogMatrix) *
            NormedSpace.exp (s • (E j).toHomogMatrix)) *
            listProdMatrix ((List.finRange n).drop (j.1 + 1)) E t₀ := by
        change NormedSpace.exp ((Function.update t₀ j (t₀ j + s) j • E j).toHomogMatrix) *
            listProdMatrix ((List.finRange n).drop (j.1 + 1)) E
              (Function.update t₀ j (t₀ j + s)) = _
        have hc : Commute (t₀ j • (E j).toHomogMatrix) (s • (E j).toHomogMatrix) :=
          (Commute.refl (E j).toHomogMatrix).smul_left (t₀ j) |>.smul_right s
        rw [Function.update_self, toHomogMatrix_smul, add_smul,
          Matrix.exp_add_of_commute _ _ hc, hconst_list _ hnot_drop s]
      rw [hcons, Matrix.mul_assoc]
      rfl
    · rw [orbitMap_def]
      unfold orbitProdMatrix
      conv_lhs => rw [hsplit]
      rw [listProdMatrix_append, hconst_list _ hnot_take s]
      have hcons : listProdMatrix (j :: (List.finRange n).drop (j.1 + 1)) E
            (Function.update t₀ j (t₀ j + s)) =
          (NormedSpace.exp (t₀ j • (E j).toHomogMatrix) *
            NormedSpace.exp (s • (E j).toHomogMatrix)) *
            listProdMatrix ((List.finRange n).drop (j.1 + 1)) E t₀ := by
        change NormedSpace.exp ((Function.update t₀ j (t₀ j + s) j • E j).toHomogMatrix) *
            listProdMatrix ((List.finRange n).drop (j.1 + 1)) E
              (Function.update t₀ j (t₀ j + s)) = _
        have hc : Commute (t₀ j • (E j).toHomogMatrix) (s • (E j).toHomogMatrix) :=
          (Commute.refl (E j).toHomogMatrix).smul_left (t₀ j) |>.smul_right s
        rw [Function.update_self, toHomogMatrix_smul, add_smul,
          Matrix.exp_add_of_commute _ _ hc, hconst_list _ hnot_drop s]
      rw [hcons, Matrix.mul_assoc]
      rfl
  rw [hfun]
  let A := listProdMatrix ((List.finRange n).take j.1) E t₀
  let B := listProdMatrix ((List.finRange n).drop (j.1 + 1)) E t₀
  let E_t := NormedSpace.exp (t₀ j • (E j).toHomogMatrix)
  let wrapCLM : Matrix (HomogIdx n) (HomogIdx n) ℝ →L[ℝ] ((Fin n → ℝ) × ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ evalZeroCLM n (A * (E_t * (M * B)))
        map_add' := fun M₁ M₂ ↦ by
          have : A * (E_t * ((M₁ + M₂) * B)) =
              A * (E_t * (M₁ * B)) + A * (E_t * (M₂ * B)) := by noncomm_ring
          rw [this, map_add]
        map_smul' := fun r M ↦ by
          have : A * (E_t * ((r • M) * B)) = r • (A * (E_t * (M * B))) := by
            rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul]
          rw [this, map_smul]; rfl }
  have hexp0 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • (E j).toHomogMatrix))
      ((E j).toHomogMatrix * 1) 0 := by
    have fDeriv := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (E j).toHomogMatrix 0
    simp only [zero_smul, NormedSpace.exp_zero] at fDeriv
    exact fDeriv
  have hd := wrapCLM.hasFDerivAt.comp_hasDerivAt 0 hexp0
  refine hd.congr_deriv ?_
  have hcomm_Et : Commute (E j).toHomogMatrix E_t :=
    ((Commute.refl _).smul_right (t₀ j)).exp_right
  have hdrop_eq : listProdMatrix ((List.finRange n).drop j.1) E t₀ = E_t * B := by
    rw [hdrop]
    change NormedSpace.exp ((t₀ j • E j).toHomogMatrix) * B = E_t * B
    rw [toHomogMatrix_smul]
  change evalZeroCLM n (A * (E_t * (((E j).toHomogMatrix * 1) * B))) =
    evalZeroCLM n (A * (E j).toHomogMatrix * listProdMatrix ((List.finRange n).drop j.1) E t₀)
  rw [hdrop_eq, mul_one]
  congr 1
  calc A * (E_t * ((E j).toHomogMatrix * B))
      = A * ((E_t * (E j).toHomogMatrix) * B) := by simp only [Matrix.mul_assoc]
    _ = A * (((E j).toHomogMatrix * E_t) * B) := by rw [← hcomm_Et.eq]
    _ = A * (E j).toHomogMatrix * (E_t * B) := by simp only [Matrix.mul_assoc]

private lemma fderiv_orbitMap_zero (E : Fin n → VectorField n)
    (hT : ∀ i, (E i).vecT = Pi.single i 1) (hU : ∀ i, (E i).scalU = 0) :
    fderiv ℝ (orbitMap E) 0 = ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ := by
  have hdiff : DifferentiableAt ℝ (orbitMap E) 0 :=
    (analyticAt_orbitMap E 0).differentiableAt
  have hsingle : ∀ i : Fin n,
      fderiv ℝ (orbitMap E) 0 (Pi.single i 1) = (Pi.single i 1, 0) := by
    intro i
    let L : ℝ →L[ℝ] (Fin n → ℝ) :=
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Pi.single i (1 : ℝ))
    have hL_eq : (fun s : ℝ ↦ Function.update (0 : Fin n → ℝ) i ((0 : Fin n → ℝ) i + s)) = L := by
      ext s k; simp [L, Function.update_apply, Pi.single_apply]
    have hlin : HasDerivAt
        (fun s : ℝ ↦ Function.update (0 : Fin n → ℝ) i ((0 : Fin n → ℝ) i + s))
        (Pi.single i (1 : ℝ)) 0 := by
      rw [hL_eq]; simpa [L] using L.hasDerivAt (x := 0)
    have hupd0 : Function.update (0 : Fin n → ℝ) i ((0 : Fin n → ℝ) i + 0) = 0 := by
      ext k; simp [Function.update_apply]
    have hfd0 : HasFDerivAt (orbitMap E) (fderiv ℝ (orbitMap E) 0)
        (Function.update (0 : Fin n → ℝ) i ((0 : Fin n → ℝ) i + 0)) := by
      rw [hupd0]; exact hdiff.hasFDerivAt
    have hdir1 := hfd0.comp_hasDerivAt 0 hlin
    have hdir2 := hasDerivAt_orbitMap_update E 0 i
    simp only [listProdMatrix_zero, one_mul, Matrix.mul_one] at hdir2
    have hdir2' : HasDerivAt
        (fun s : ℝ ↦ orbitMap E (Function.update (0 : Fin n → ℝ) i ((0 : Fin n → ℝ) i + s)))
        ((E i).eval 0) 0 := by
      refine hdir2.congr_deriv ?_
      exact ofHomogVec_mulVec_toHomogMatrix (E i) 0
    have heq := hdir1.unique hdir2'
    rw [eval_zero_pt, hT i, hU i] at heq
    exact heq
  apply ContinuousLinearMap.ext
  intro v
  have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : ℝ) := by
    ext i; simp [Pi.single_apply]
  rw [hv, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul, hsingle i]
  rfl

private def tailParams (t : Fin n → ℝ) (m : ℕ) : Fin n → ℝ :=
  fun k ↦ if m ≤ k.1 then t k else 0

private lemma tailParams_all (t : Fin n → ℝ) : tailParams t 0 = t := by
  ext k; simp [tailParams]

private lemma tailParams_none (t : Fin n → ℝ) : tailParams t n = 0 := by
  ext k; simp [tailParams, not_le_of_gt k.2]

private lemma update_tailParams_eq (t : Fin n → ℝ) (m : ℕ) (hm : m < n) :
    Function.update (tailParams t (m + 1)) ⟨m, hm⟩ (t ⟨m, hm⟩) = tailParams t m := by
  ext k
  by_cases hkm : k = ⟨m, hm⟩
  · subst hkm; simp [tailParams]
  · rw [Function.update_of_ne hkm]
    have hk_ne : k.1 ≠ m := fun h ↦ hkm (Fin.ext h)
    by_cases hle : m + 1 ≤ k.1
    · simp [tailParams, hle, show m ≤ k.1 by omega]
    · simp [tailParams, hle, show ¬(m ≤ k.1) by omega]

private lemma listProdMatrix_eq_one_of_zero {l : List (Fin n)} {E : Fin n → VectorField n}
    {u : Fin n → ℝ} (hu : ∀ r ∈ l, u r = 0) :
    listProdMatrix l E u = 1 := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    unfold listProdMatrix
    simp only [List.foldr_cons]
    rw [ ← listProdMatrix, ih (fun r' hr' ↦ hu r' (List.mem_cons_of_mem _ hr')),
      hu r List.mem_cons_self]
    simp [NormedSpace.exp_zero]

private lemma listProdMatrix_update_of_not_mem {l : List (Fin n)} {E : Fin n → VectorField n}
    {u : Fin n → ℝ} {j : Fin n} (hnj : j ∉ l) (s : ℝ) :
    listProdMatrix l E (Function.update u j s) = listProdMatrix l E u := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    have hrj : r ≠ j := fun h ↦ hnj (h ▸ List.mem_cons_self)
    unfold listProdMatrix
    simp only [List.foldr_cons, Function.update_of_ne hrj]
    rw [← listProdMatrix, ← listProdMatrix, ih (fun hm ↦ hnj (List.mem_cons_of_mem _ hm))]

/-- **Analytic Orbit-Graph Integration Theorem**:
Let `𝔤` be a Lie subalgebra of `Affine.VectorField n` such that:
1. Every `X ∈ 𝔤` vanishing horizontally at `0` (`X.vecT = 0`) also vanishes vertically at `0`
   (`X.scalU = 0`);
2. There exist `n` generators `E : Fin n → VectorField n` in `𝔤` with `(E i).vecT = Pi.single i 1`
   and `(E i).scalU = 0`.

Then there exist an open neighborhood `U` of `0` in `Fin n → ℝ` and a real-analytic function
`F : (Fin n → ℝ) → ℝ` such that:
- `AnalyticOnNhd ℝ F U`, `F 0 = 0`, and `fderiv ℝ F 0 = 0`;
- Every `X ∈ 𝔤` is tangent to `u = F(x)` at every `x ∈ U` (`X.IsTangentToGraphAt F x`);
- `F` is locally affinely homogeneous at `0` (`Affine.IsLocallyAffinelyHomogeneousAt F 0`);
- At `0`, the Hessian matrix entries are directly given by `(E j).vecC i`:
  `Affine.hessianMatrix F 0 i j = (E j).vecC i`. -/
theorem exists_analytic_graph_of_lieSubalgebra
    (𝔤 : LieSubalgebra ℝ (VectorField n))
    (hvert : ∀ X ∈ 𝔤, X.vecT = 0 → X.scalU = 0)
    (E : Fin n → VectorField n) (hE_mem : ∀ i, E i ∈ 𝔤)
    (hE_T : ∀ i, (E i).vecT = Pi.single i 1)
    (hE_U : ∀ i, (E i).scalU = 0) :
    ∃ (U : Set (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ),
      IsOpen U ∧ (0 : Fin n → ℝ) ∈ U ∧ AnalyticOnNhd ℝ F U ∧
      F 0 = 0 ∧ fderiv ℝ F 0 = 0 ∧
      (∀ X ∈ 𝔤, ∀ x ∈ U, X.IsTangentToGraphAt F x) ∧
      IsLocallyAffinelyHomogeneousAt F 0 ∧
      (∀ i j : Fin n, hessianMatrix F 0 i j = (E j).vecC i) := by
  let πΦ : (Fin n → ℝ) → (Fin n → ℝ) := fun t ↦ (orbitMap E t).1
  have hπΦ_an : AnalyticAt ℝ πΦ 0 :=
    ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).analyticAt _).comp (analyticAt_orbitMap E 0)
  have hπΦ_0 : πΦ 0 = 0 := by simp [πΦ]
  have hπΦ_fd : fderiv ℝ πΦ 0 = ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
    have hd1 : HasFDerivAt (orbitMap E) (fderiv ℝ (orbitMap E) 0) 0 :=
      (analyticAt_orbitMap E 0).differentiableAt.hasFDerivAt
    have hd := (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).hasFDerivAt.comp 0 hd1
    rw [fderiv_orbitMap_zero E hE_T hE_U] at hd
    exact hd.fderiv
  have hπΦ_strict : HasStrictFDerivAt πΦ
      ((ContinuousLinearEquiv.refl ℝ (Fin n → ℝ)) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) 0 := by
    have hs := hπΦ_an.hasStrictFDerivAt
    rw [hπΦ_fd] at hs
    exact hs
  let e := hπΦ_strict.toOpenPartialHomeomorph πΦ
  have he_coe : (e : (Fin n → ℝ) → (Fin n → ℝ)) = πΦ := hπΦ_strict.toOpenPartialHomeomorph_coe
  have h0_src : (0 : Fin n → ℝ) ∈ e.source := hπΦ_strict.mem_toOpenPartialHomeomorph_source
  have h0_tgt : (0 : Fin n → ℝ) ∈ e.target := by
    simpa [hπΦ_0] using hπΦ_strict.image_mem_toOpenPartialHomeomorph_target
  let ψ : (Fin n → ℝ) → (Fin n → ℝ) := e.symm
  have hψ_0 : e.symm 0 = 0 := by
    have h := e.left_inv h0_src
    have he0 : e 0 = 0 := by rw [he_coe, hπΦ_0]
    simpa [he0] using h
  have hψ_an0 : AnalyticAt ℝ ψ 0 := by
    refine e.analyticAt_symm h0_tgt (i := ContinuousLinearEquiv.refl ℝ (Fin n → ℝ)) ?_ ?_
    · rw [hψ_0, he_coe]; exact hπΦ_an
    · rw [hψ_0, he_coe, hπΦ_fd]; rfl
  let F : (Fin n → ℝ) → ℝ := fun x ↦ (orbitMap E (ψ x)).2
  have hF_an0 : AnalyticAt ℝ F 0 := by
    have ha : AnalyticAt ℝ (orbitMap E) (ψ 0) := by
      change AnalyticAt ℝ (orbitMap E) (e.symm 0)
      rw [hψ_0]; exact analyticAt_orbitMap E 0
    exact ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).analyticAt _).comp (ha.comp hψ_an0)
  have hF_0 : F 0 = 0 := by
    change (orbitMap E (e.symm 0)).2 = 0
    rw [hψ_0, orbitMap_zero]
    rfl
  have hF_fd0 : fderiv ℝ F 0 = 0 := by
    have hψ_diff : DifferentiableAt ℝ ψ 0 := hψ_an0.differentiableAt
    have hΦ_diff : DifferentiableAt ℝ (orbitMap E) 0 := (analyticAt_orbitMap E 0).differentiableAt
    have h1 : HasFDerivAt (orbitMap E) (fderiv ℝ (orbitMap E) 0) (ψ 0) := by
      change HasFDerivAt (orbitMap E) (fderiv ℝ (orbitMap E) 0) (e.symm 0)
      rw [hψ_0]; exact hΦ_diff.hasFDerivAt
    have hcomp := (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).hasFDerivAt.comp 0
      (h1.comp 0 hψ_diff.hasFDerivAt)
    rw [fderiv_orbitMap_zero E hE_T hE_U] at hcomp
    have hzero_clm : (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).comp
        ((ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ).comp (fderiv ℝ ψ 0)) = 0 := by
      ext v; simp
    rw [hzero_clm] at hcomp
    exact hcomp.fderiv
  let Hmat : Fin n → (Fin n → ℝ) → Matrix (HomogIdx n) (HomogIdx n) ℝ :=
    fun j t ↦ listProdInvMatrix ((List.finRange n).drop j.1) E t *
      (E j).toHomogMatrix *
      listProdMatrix ((List.finRange n).drop j.1) E t
  let frameMat : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ :=
    fun t ↦ Matrix.of fun k j ↦ Hmat j t (Sum.inl (Sum.inl k)) (Sum.inr Unit.unit)
  have hframe_0 : frameMat 0 = 1 := by
    ext k j
    simp only [frameMat, Matrix.of_apply, Hmat, listProdInvMatrix_zero, listProdMatrix_zero,
      one_mul, Matrix.mul_one, toHomogMatrix_inl_inl_inr, hE_T j, Pi.single_apply,
      Matrix.one_apply]
  have hframe_cont : ContinuousAt frameMat 0 := by
    change ContinuousAt
      (fun t (k j : Fin n) ↦ Hmat j t (Sum.inl (Sum.inl k)) (Sum.inr Unit.unit)) 0
    rw [continuousAt_pi]; intro k; rw [continuousAt_pi]; intro j
    have han : AnalyticAt ℝ (Hmat j) 0 :=
      ((analyticAt_listProdInvMatrix _ E 0).mul analyticAt_const).mul
        (analyticAt_listProdMatrix _ E 0)
    have hev : Continuous (fun M : Matrix (HomogIdx n) (HomogIdx n) ℝ ↦
        M (Sum.inl (Sum.inl k)) (Sum.inr Unit.unit)) :=
      (continuous_apply (Sum.inr Unit.unit)).comp (continuous_apply (Sum.inl (Sum.inl k)))
    exact hev.continuousAt.comp han.continuousAt
  have hdet_cont : ContinuousAt (fun t ↦ (frameMat t).det) 0 :=
    (Continuous.matrix_det continuous_id).continuousAt.comp hframe_cont
  have hdet_0 : (frameMat 0).det = 1 := by rw [hframe_0, Matrix.det_one]
  have hev_frame_unit : ∀ᶠ t in 𝓝 (0 : Fin n → ℝ), IsUnit (frameMat t).det :=
    (hdet_cont.eventually_ne (by rw [hdet_0]; exact one_ne_zero)).mono fun _ ht ↦ Ne.isUnit ht
  have hev_U : ∀ᶠ x in 𝓝 (0 : Fin n → ℝ),
      AnalyticAt ℝ F x ∧ x ∈ e.target ∧ IsUnit (frameMat (ψ x)).det := by
    have hψ_cont : ContinuousAt ψ 0 := hψ_an0.continuousAt
    have h0_eq : ψ 0 = 0 := hψ_0
    have hev2 : ∀ᶠ x in 𝓝 (0 : Fin n → ℝ), x ∈ e.target := e.open_target.mem_nhds h0_tgt
    have hev3 : ∀ᶠ x in 𝓝 (0 : Fin n → ℝ), IsUnit (frameMat (ψ x)).det :=
      hψ_cont.eventually (h0_eq.symm ▸ hev_frame_unit)
    exact hF_an0.eventually_analyticAt.and (hev2.and hev3)
  rcases eventually_nhds_iff.mp hev_U with ⟨U₁, hU₁_sub, hU₁_open, h0_U₁⟩
  have hF_anU₁ : AnalyticOnNhd ℝ F U₁ := fun x hx ↦ (hU₁_sub x hx).1
  have hF_cd1_U₁ : ContDiffOn ℝ 1 F U₁ :=
    fun x hx ↦ ((hF_anU₁ x hx).contDiffAt.of_le le_top).contDiffWithinAt
  have htan_U₁ : ∀ X ∈ 𝔤, ∀ x ∈ U₁, X.IsTangentToGraphAt F x := by
    intro X hX x hx
    have hx_tgt : x ∈ e.target := (hU₁_sub x hx).2.1
    have hunit : IsUnit (frameMat (ψ x)).det := (hU₁_sub x hx).2.2
    let t₀ := ψ x
    have ht₀_src : t₀ ∈ e.source := e.map_target hx_tgt
    have horb_t₀ : orbitMap E t₀ = (x, F x) := by
      have hr : πΦ t₀ = x := by have h := e.right_inv hx_tgt; rwa [he_coe] at h
      ext i
      · exact congrFun hr i
      · rfl
    let v_dir : Fin n → (Fin n → ℝ) × ℝ := fun j ↦
      ofHomogVec ((listProdMatrix ((List.finRange n).take j.1) E t₀ *
        (E j).toHomogMatrix *
        listProdMatrix ((List.finRange n).drop j.1) E t₀).mulVec (toHomogVec 0))
    have hv_tan : ∀ j : Fin n, (v_dir j).2 = fderiv ℝ F x (v_dir j).1 := by
      intro j
      let γ : ℝ → Fin n → ℝ := fun s ↦ Function.update t₀ j (t₀ j + s)
      have hγ_cont : ContinuousAt γ 0 := by
        rw [continuousAt_pi]; intro k
        by_cases hkj : k = j
        · subst hkj; simp only [γ, Function.update_self]
          exact continuousAt_const.add continuousAt_id
        · simp only [γ, Function.update_of_ne hkj]; exact continuousAt_const
      have hγ0 : γ 0 = t₀ := by
        ext k
        by_cases hkj : k = j
        · subst hkj; simp [γ]
        · simp [γ, hkj]
      have hev_src : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ e.source :=
        hγ_cont.preimage_mem_nhds (hγ0.symm ▸ e.open_source.mem_nhds ht₀_src)
      have hev_F : (fun s : ℝ ↦ F (πΦ (γ s))) =ᶠ[𝓝 0] fun s ↦ (orbitMap E (γ s)).2 := by
        filter_upwards [hev_src] with s hs
        have hl : ψ (πΦ (γ s)) = γ s := by have h := e.left_inv hs; rwa [he_coe] at h
        simp [F, hl]
      have hd_orb : HasDerivAt (fun s : ℝ ↦ orbitMap E (γ s)) (v_dir j) 0 :=
        hasDerivAt_orbitMap_update E t₀ j
      have hd_π : HasDerivAt (fun s : ℝ ↦ πΦ (γ s)) (v_dir j).1 0 :=
        (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).hasFDerivAt.comp_hasDerivAt 0 hd_orb
      have hd_snd : HasDerivAt (fun s : ℝ ↦ (orbitMap E (γ s)).2) (v_dir j).2 0 :=
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).hasFDerivAt.comp_hasDerivAt 0 hd_orb
      have hπ0 : πΦ (γ 0) = x := by rw [hγ0]; exact congrArg Prod.fst horb_t₀
      have hF_diff : HasFDerivAt F (fderiv ℝ F x) (πΦ (γ 0)) := by
        rw [hπ0]; exact (hF_anU₁ x hx).differentiableAt.hasFDerivAt
      have hd_lhs : HasDerivAt (fun s : ℝ ↦ F (πΦ (γ s))) (fderiv ℝ F x (v_dir j).1) 0 := by
        simpa only [Function.comp_def] using hF_diff.comp_hasDerivAt 0 hd_π
      exact (hd_snd.congr_of_eventuallyEq hev_F).unique hd_lhs
    obtain ⟨Z, hZ_mem, hZ_eq⟩ := conj_listProdInv_mem 𝔤 hE_mem (List.finRange n) hX t₀
    have hH_in_g : ∀ j : Fin n, ∃ Yj ∈ 𝔤, Hmat j t₀ = Yj.toHomogMatrix :=
      fun j ↦ conj_listProdInv_mem 𝔤 hE_mem ((List.finRange n).drop j.1) (hE_mem j) t₀
    choose Yf hYf_mem hYf_eq using hH_in_g
    let Minv := (frameMat t₀)⁻¹
    have hM_mul : frameMat t₀ * Minv = 1 := Matrix.mul_nonsing_inv (frameMat t₀) hunit
    let coeff : Fin n → ℝ := Minv.mulVec Z.vecT
    have hcoeff_T : ∑ j : Fin n, coeff j • (Yf j).vecT = Z.vecT := by
      have hYf_T : ∀ j k : Fin n, (Yf j).vecT k = frameMat t₀ k j := by
        intro j k
        have h1 := congrFun (congrFun (hYf_eq j) (Sum.inl (Sum.inl k))) (Sum.inr Unit.unit)
        simpa [frameMat] using h1.symm
      ext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hYf_T]
      have hm := congrFun (Matrix.mulVec_mulVec Z.vecT (frameMat t₀) Minv) k
      rw [hM_mul, Matrix.one_mulVec] at hm
      simpa [Matrix.mulVec, dotProduct, mul_comm, coeff] using hm
    let vecT_LM : VectorField n →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := vecT, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let W : VectorField n := Z - ∑ j : Fin n, coeff j • Yf j
    have hW_mem : W ∈ 𝔤 :=
      𝔤.sub_mem hZ_mem (𝔤.sum_mem fun j _ ↦ 𝔤.smul_mem (coeff j) (hYf_mem j))
    have hW_T : W.vecT = 0 := by
      change vecT_LM (Z - ∑ j : Fin n, coeff j • Yf j) = 0
      rw [map_sub, map_sum]
      simp [vecT_LM, hcoeff_T]
    have hW_U : W.scalU = 0 := hvert W hW_mem hW_T
    have hW_homog0 : W.toHomogMatrix.mulVec (toHomogVec 0) = 0 :=
      mulVec_toHomogMatrix_zero_eq_zero_of_eval_zero hW_T hW_U
    have hZ_split : Z.toHomogMatrix =
        W.toHomogMatrix + ∑ j : Fin n, coeff j • Hmat j t₀ := by
      have h1 : Z = W + ∑ j : Fin n, coeff j • Yf j := by simp [W]
      calc Z.toHomogMatrix
          = (toHomogLinearMap n) (W + ∑ j : Fin n, coeff j • Yf j) := by rw [← h1]; rfl
        _ = W.toHomogMatrix + ∑ j : Fin n, coeff j • (Yf j).toHomogMatrix := by
            rw [map_add, map_sum]; simp
        _ = W.toHomogMatrix + ∑ j : Fin n, coeff j • Hmat j t₀ := by
            congr 1; refine Finset.sum_congr rfl fun j _ ↦ by rw [hYf_eq j]
    have hP_Hmat : ∀ j : Fin n,
        orbitProdMatrix E t₀ * Hmat j t₀ =
          listProdMatrix ((List.finRange n).take j.1) E t₀ *
            (E j).toHomogMatrix *
            listProdMatrix ((List.finRange n).drop j.1) E t₀ := by
      intro j
      have hsp : orbitProdMatrix E t₀ =
          listProdMatrix ((List.finRange n).take j.1) E t₀ *
            listProdMatrix ((List.finRange n).drop j.1) E t₀ := by
        unfold orbitProdMatrix
        conv_lhs => rw [← List.take_append_drop j.1 (List.finRange n)]
        exact listProdMatrix_append _ _ E t₀
      dsimp only [Hmat]
      calc orbitProdMatrix E t₀ *
            (listProdInvMatrix ((List.finRange n).drop j.1) E t₀ *
              (E j).toHomogMatrix *
              listProdMatrix ((List.finRange n).drop j.1) E t₀)
          = listProdMatrix ((List.finRange n).take j.1) E t₀ *
              (listProdMatrix ((List.finRange n).drop j.1) E t₀ *
                listProdInvMatrix ((List.finRange n).drop j.1) E t₀) *
              (E j).toHomogMatrix *
              listProdMatrix ((List.finRange n).drop j.1) E t₀ := by
            rw [hsp]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [listProdMatrix_mul_inv, Matrix.mul_one]
    have hX_P : X.toHomogMatrix * orbitProdMatrix E t₀ =
        orbitProdMatrix E t₀ * Z.toHomogMatrix := by
      calc X.toHomogMatrix * orbitProdMatrix E t₀
          = (orbitProdMatrix E t₀ * orbitProdInvMatrix E t₀) *
              X.toHomogMatrix * orbitProdMatrix E t₀ := by
            unfold orbitProdMatrix orbitProdInvMatrix
            rw [listProdMatrix_mul_inv, one_mul]
        _ = orbitProdMatrix E t₀ *
              (orbitProdInvMatrix E t₀ * X.toHomogMatrix * orbitProdMatrix E t₀) := by
            simp only [Matrix.mul_assoc]
        _ = orbitProdMatrix E t₀ * Z.toHomogMatrix := by
            unfold orbitProdMatrix orbitProdInvMatrix at *; rw [hZ_eq]
    have hX_eval_eq : X.eval (x, F x) = ∑ j : Fin n, coeff j • v_dir j := by
      have hvec0 : toHomogVec (x, F x) = (orbitProdMatrix E t₀).mulVec (toHomogVec 0) := by
        rw [← horb_t₀, orbitMap_def]
        ext idx; rcases idx with (k | ⟨⟩) | ⟨⟩
        · rfl
        · rfl
        · exact (mulVec_orbitProdMatrix_inr E t₀ 0).symm
      rw [← ofHomogVec_mulVec_toHomogMatrix, hvec0, Matrix.mulVec_mulVec, hX_P, hZ_split,
        Matrix.mul_add, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hW_homog0, Matrix.mulVec_zero,
        zero_add, Finset.mul_sum]
      let ofCLM : (HomogIdx n → ℝ) →ₗ[ℝ] ((Fin n → ℝ) × ℝ) :=
        { toFun := ofHomogVec, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      let mvLM : Matrix (HomogIdx n) (HomogIdx n) ℝ →ₗ[ℝ] (HomogIdx n → ℝ) :=
        { toFun := fun M ↦ M.mulVec (toHomogVec 0)
          map_add' := fun M₁ M₂ ↦ Matrix.add_mulVec M₁ M₂ _
          map_smul' := fun r M ↦ Matrix.smul_mulVec r M _ }
      change ofCLM (mvLM (∑ j : Fin n, orbitProdMatrix E t₀ * (coeff j • Hmat j t₀))) =
        ∑ j : Fin n, coeff j • v_dir j
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mul_smul, map_smul, map_smul, hP_Hmat j]
      rfl
    rw [isTangentToGraphAt_iff, hX_eval_eq]
    have hsnd : (∑ j : Fin n, coeff j • v_dir j).2 = ∑ j : Fin n, coeff j * (v_dir j).2 := by
      simp [Prod.snd_sum]
    have hfst : (∑ j : Fin n, coeff j • v_dir j).1 = ∑ j : Fin n, coeff j • (v_dir j).1 := by
      ext k; simp [Prod.fst_sum]
    rw [hsnd, hfst, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, hv_tan j]
  let G_step : Fin n → ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ → (Fin n → ℝ) :=
    fun j p ↦
      (ofHomogVec (((NormedSpace.exp
        (((p.2 * (ψ p.1.1) j) • E j).toHomogMatrix)) *
        orbitProdMatrix E (tailParams (ψ p.1.1) (j.1 + 1))).mulVec
          (toHomogVec (p.1.2, F p.1.2)))).1
  have hG_step_eq : ∀ (j : Fin n) (y q : Fin n → ℝ) (θ : ℝ),
      G_step j ((y, q), θ) =
        (flowAffineEquiv (θ * (ψ y) j) (E j)
          (orbitAffineEquiv E (tailParams (ψ y) (j.1 + 1)) (q, F q))).1 := by
    intro j y q θ
    have hc := homogAffineMap_comp
      (M₁ := NormedSpace.exp (((θ * (ψ y) j) • E j).toHomogMatrix))
      (mulVec_orbitProdMatrix_inr E (tailParams (ψ y) (j.1 + 1))) (q, F q)
    exact (congrArg Prod.fst hc).symm
  have hG_zero : ∀ (j : Fin n) (θ : ℝ), G_step j ((0, 0), θ) = 0 := by
    intro j θ
    rw [hG_step_eq]
    have hψ0' : ψ 0 = 0 := hψ_0
    have htp0 : tailParams (0 : Fin n → ℝ) (j.1 + 1) = 0 := by ext k; simp [tailParams]
    rw [hψ0', hF_0, Pi.zero_apply, mul_zero, flowAffineEquiv_zero, AffineEquiv.refl_apply, htp0]
    change (orbitMap E 0).1 = 0
    rw [orbitMap_zero]
    rfl
  have hex_tube : ∀ j : Fin n, ∃ W_j : Set ((Fin n → ℝ) × (Fin n → ℝ)),
      IsOpen W_j ∧ ((0 : Fin n → ℝ), (0 : Fin n → ℝ)) ∈ W_j ∧
        ∀ y q, (y, q) ∈ W_j → ∀ θ ∈ Set.Icc (0 : ℝ) 1, G_step j ((y, q), θ) ∈ U₁ := by
    intro j
    let Dom : Set (((Fin n → ℝ) × (Fin n → ℝ)) × ℝ) := (U₁ ×ˢ U₁) ×ˢ Set.univ
    have hDom_open : IsOpen Dom := (hU₁_open.prod hU₁_open).prod isOpen_univ
    have hψ_contOn : ContinuousOn ψ U₁ := fun y hy ↦
      (e.continuousAt_symm (hU₁_sub y hy).2.1).continuousWithinAt
    have hF_contOn : ContinuousOn F U₁ :=
      fun q hq ↦ (hF_anU₁ q hq).continuousAt.continuousWithinAt
    have hG_contOn : ContinuousOn (G_step j) Dom := by
      have hψ_p : ContinuousOn (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ ↦ ψ p.1.1) Dom :=
        hψ_contOn.comp (continuous_fst.comp continuous_fst).continuousOn fun p hp ↦ hp.1.1
      have hF_p : ContinuousOn (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ ↦ F p.1.2) Dom :=
        hF_contOn.comp (continuous_snd.comp continuous_fst).continuousOn fun p hp ↦ hp.1.2
      have ht_c : Continuous (fun t : Fin n → ℝ ↦ tailParams t (j.1 + 1)) := by
        rw [continuous_pi_iff]; intro k; dsimp only [tailParams]; split_ifs <;> fun_prop
      have hlist_c : Continuous (orbitProdMatrix E) := by
        unfold orbitProdMatrix
        clear * -
        induction (List.finRange n) with
        | nil => exact continuous_const
        | cons r l ih =>
          change Continuous (fun t ↦
            NormedSpace.exp ((t r • E r).toHomogMatrix) * listProdMatrix l E t)
          simp_rw [toHomogMatrix_smul]
          exact (NormedSpace.exp_continuous.comp
            ((continuous_apply r).smul continuous_const)).mul ih
      have htail_p : ContinuousOn (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ ↦
          orbitProdMatrix E (tailParams (ψ p.1.1) (j.1 + 1))) Dom :=
        (hlist_c.comp ht_c).continuousOn.comp hψ_p (mapsTo_univ _ _)
      have hexp_p : ContinuousOn (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ ↦
          NormedSpace.exp (((p.2 * (ψ p.1.1) j) • E j).toHomogMatrix)) Dom := by
        simp_rw [toHomogMatrix_smul]
        have hsc : ContinuousOn (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ ↦
            p.2 * (ψ p.1.1) j) Dom :=
          continuous_snd.continuousOn.mul
            ((continuous_apply j).continuousOn.comp hψ_p (mapsTo_univ _ _))
        exact NormedSpace.exp_continuous.continuousOn.comp
          (hsc.smul continuousOn_const) (mapsTo_univ _ _)
      have hv_p : ContinuousOn (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ ↦
          toHomogVec (p.1.2, F p.1.2)) Dom := by
        rw [continuousOn_pi]; intro idx; rcases idx with (k | ⟨⟩) | ⟨⟩
        · exact ((continuous_apply k).comp (continuous_snd.comp continuous_fst)).continuousOn
        · exact hF_p
        · exact continuousOn_const
      have hprod_p : ContinuousOn (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ ↦
          NormedSpace.exp (((p.2 * (ψ p.1.1) j) • E j).toHomogMatrix) *
            orbitProdMatrix E (tailParams (ψ p.1.1) (j.1 + 1))) Dom :=
        hexp_p.mul htail_p
      rw [continuousOn_pi]; intro k
      simp only [G_step, ofHomogVec_fst, Matrix.mulVec, dotProduct]
      have hterm : ∀ idx : HomogIdx n, ContinuousOn (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ ↦
          ((NormedSpace.exp (((p.2 * (ψ p.1.1) j) • E j).toHomogMatrix)) *
            orbitProdMatrix E (tailParams (ψ p.1.1) (j.1 + 1))) (Sum.inl (Sum.inl k)) idx *
            toHomogVec (p.1.2, F p.1.2) idx) Dom := by
        intro idx
        have hev : Continuous (fun M : Matrix (HomogIdx n) (HomogIdx n) ℝ ↦
            M (Sum.inl (Sum.inl k)) idx) :=
          (continuous_apply idx).comp (continuous_apply (Sum.inl (Sum.inl k)))
        have hM_e := hev.continuousOn.comp hprod_p (mapsTo_univ _ _)
        exact hM_e.mul ((continuous_apply idx).continuousOn.comp hv_p (mapsTo_univ _ _))
      clear * - hterm
      induction (Finset.univ : Finset (HomogIdx n)) using Finset.induction with
      | empty => simpa using continuousOn_const
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hterm a).add ih
    let N_open : Set (((Fin n → ℝ) × (Fin n → ℝ)) × ℝ) := Dom ∩ G_step j ⁻¹' U₁
    have hN_open : IsOpen N_open := hG_contOn.isOpen_inter_preimage hDom_open hU₁_open
    have hsub_N : ({((0 : Fin n → ℝ), (0 : Fin n → ℝ))} : Set _) ×ˢ Set.Icc (0 : ℝ) 1 ⊆ N_open := by
      rintro ⟨⟨y, q⟩, θ⟩ ⟨hyq, _⟩
      simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hyq
      rcases hyq with ⟨rfl, rfl⟩
      refine ⟨⟨⟨h0_U₁, h0_U₁⟩, trivial⟩, ?_⟩
      change G_step j ((0, 0), θ) ∈ U₁
      rw [hG_zero j θ]
      exact h0_U₁
    obtain ⟨W_j, _, hW_open, _, h0_W, hIcc_V, hWV_sub⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_Icc hN_open hsub_N
    exact ⟨W_j, hW_open, h0_W (Set.mem_singleton _), fun y q hyq θ hθ ↦
      (hWV_sub ⟨hyq, hIcc_V hθ⟩).2⟩
  have hex_WQ : ∃ (U : Set (Fin n → ℝ)) (Q : Set (Fin n → ℝ)),
      IsOpen U ∧ (0 : Fin n → ℝ) ∈ U ∧ U ⊆ U₁ ∧
      IsOpen Q ∧ (0 : Fin n → ℝ) ∈ Q ∧ Q ⊆ U₁ ∧
      ∀ (j : Fin n), ∀ y ∈ U, ∀ q ∈ Q, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        G_step j ((y, q), θ) ∈ U₁ := by
    choose Wf hWf_open hWf_0 hWf_in using hex_tube
    let W_all : Set ((Fin n → ℝ) × (Fin n → ℝ)) := (U₁ ×ˢ U₁) ∩ ⋂ j : Fin n, Wf j
    have hW_all_open : IsOpen W_all :=
      (hU₁_open.prod hU₁_open).inter (isOpen_iInter_of_finite hWf_open)
    have h0_W_all : ((0 : Fin n → ℝ), (0 : Fin n → ℝ)) ∈ W_all :=
      ⟨⟨h0_U₁, h0_U₁⟩, Set.mem_iInter.mpr hWf_0⟩
    rcases isOpen_prod_iff.mp hW_all_open 0 0 h0_W_all with ⟨U, Q, hU_op, hQ_op, h0U, h0Q, hsub⟩
    exact ⟨U, Q, hU_op, h0U, fun y hy ↦ (hsub (Set.mk_mem_prod hy h0Q)).1.1,
      hQ_op, h0Q, fun q hq ↦ (hsub (Set.mk_mem_prod h0U hq)).1.2, fun j y hy q hq θ hθ ↦
      hWf_in j y q (Set.mem_iInter.mp (hsub (Set.mk_mem_prod hy hq)).2 j) θ hθ⟩
  rcases hex_WQ with ⟨U, Q, hU_open, h0_U, hU_sub_U₁, hQ_open, h0_Q, hQ_sub_U₁, hUQ_step⟩
  have horb_graph : ∀ y ∈ U, ∀ q ∈ Q,
      (orbitAffineEquiv E (ψ y) (q, F q)).2 = F (orbitAffineEquiv E (ψ y) (q, F q)).1 ∧
        (orbitAffineEquiv E (ψ y) (q, F q)).1 ∈ U₁ := by
    intro y hy q hq
    have hind : ∀ k : ℕ, k ≤ n →
        (orbitAffineEquiv E (tailParams (ψ y) (n - k)) (q, F q)).2 =
          F (orbitAffineEquiv E (tailParams (ψ y) (n - k)) (q, F q)).1 ∧
        (orbitAffineEquiv E (tailParams (ψ y) (n - k)) (q, F q)).1 ∈ U₁ := by
      intro k hk
      induction k with
      | zero =>
        rw [Nat.sub_zero, tailParams_none]
        have hid : orbitAffineEquiv E 0 (q, F q) = (q, F q) := by
          simp [orbitAffineEquiv, orbitProdMatrix, listProdMatrix_zero, Matrix.one_mulVec]
        rw [hid]
        exact ⟨rfl, hQ_sub_U₁ hq⟩
      | succ k ih =>
        have hk_lt : k < n := Nat.lt_of_succ_le hk
        obtain ⟨ih_eq, ih_mem⟩ := ih hk_lt.le
        let m := n - (k + 1)
        have hm_lt : m < n := by omega
        have hm_succ : n - k = m + 1 := by omega
        rw [hm_succ] at ih_eq ih_mem
        let x₀ := (orbitAffineEquiv E (tailParams (ψ y) (m + 1)) (q, F q)).1
        have hp_prev : orbitAffineEquiv E (tailParams (ψ y) (m + 1)) (q, F q) = (x₀, F x₀) := by
          ext i
          · rfl
          · exact ih_eq
        let j : Fin n := ⟨m, hm_lt⟩
        have hstep_pt : orbitAffineEquiv E (tailParams (ψ y) m) (q, F q) =
            flowAffineEquiv ((ψ y) j) (E j) (x₀, F x₀) := by
          rw [← hp_prev, ← update_tailParams_eq (ψ y) m hm_lt]
          have hsplit : List.finRange n =
              (List.finRange n).take j.1 ++ j :: (List.finRange n).drop (j.1 + 1) := by
            have hlen : j.1 < (List.finRange n).length := by simp
            have hget : (List.finRange n)[j.1] = j := by simp
            conv_lhs => rw [← List.take_append_drop j.1 (List.finRange n),
              List.drop_eq_getElem_cons hlen, hget]
          have hsub_take : ∀ r ∈ (List.finRange n).take j.1, r.1 < m := by
            intro r hr
            rcases List.mem_take_iff_getElem.mp hr with ⟨idx_r, hidx, hget⟩
            simp only [List.length_finRange, j, min_eq_left hm_lt.le] at hidx
            simp only [List.getElem_finRange] at hget
            subst hget; exact hidx
          have hnj_drop : j ∉ (List.finRange n).drop (j.1 + 1) := by
            intro hmem; rw [List.mem_iff_getElem] at hmem
            rcases hmem with ⟨r, _, hget⟩
            simp only [List.getElem_drop, List.getElem_finRange] at hget
            have : j.1 + 1 + r = j.1 := congrArg Fin.val hget; omega
          have hmat : orbitProdMatrix E (Function.update (tailParams (ψ y) (m + 1)) j ((ψ y) j)) =
              NormedSpace.exp ((((ψ y) j) • E j).toHomogMatrix) *
                orbitProdMatrix E (tailParams (ψ y) (m + 1)) := by
            unfold orbitProdMatrix
            conv_lhs => rw [hsplit]
            conv_rhs => rw [hsplit]
            rw [listProdMatrix_append, listProdMatrix_append]
            have htk1 : listProdMatrix ((List.finRange n).take j.1) E
                (Function.update (tailParams (ψ y) (m + 1)) j ((ψ y) j)) = 1 :=
              listProdMatrix_eq_one_of_zero fun r hr ↦ by
                have hr_lt := hsub_take r hr
                have hrj : r ≠ j := fun h ↦ by simp [j, h] at hr_lt
                rw [Function.update_of_ne hrj]
                simp [tailParams, show ¬(m + 1 ≤ r.1) by omega]
            have htk2 : listProdMatrix ((List.finRange n).take j.1) E
                (tailParams (ψ y) (m + 1)) = 1 :=
              listProdMatrix_eq_one_of_zero fun r hr ↦ by
                have hr_lt := hsub_take r hr
                simp [tailParams, show ¬(m + 1 ≤ r.1) by omega]
            rw [htk1, htk2, one_mul, one_mul]
            change listProdMatrix (j :: (List.finRange n).drop (j.1 + 1)) E
                  (Function.update (tailParams (ψ y) (m + 1)) j ((ψ y) j)) =
                NormedSpace.exp (((ψ y) j • E j).toHomogMatrix) *
                  listProdMatrix (j :: (List.finRange n).drop (j.1 + 1)) E
                    (tailParams (ψ y) (m + 1))
            unfold listProdMatrix
            simp only [List.foldr_cons, Function.update_self]
            have htj0 : tailParams (ψ y) (m + 1) j = 0 := by simp [tailParams, j]
            rw [htj0, zero_smul, toHomogMatrix_zero, NormedSpace.exp_zero, one_mul,
              ← listProdMatrix, ← listProdMatrix, listProdMatrix_update_of_not_mem hnj_drop]
          have horb_lhs : orbitAffineEquiv E
              (Function.update (tailParams (ψ y) (m + 1)) ⟨m, hm_lt⟩ ((ψ y) ⟨m, hm_lt⟩)) (q, F q) =
              ofHomogVec ((orbitProdMatrix E
                (Function.update (tailParams (ψ y) (m + 1)) j ((ψ y) j))).mulVec
                  (toHomogVec (q, F q))) := rfl
          have hflow_rhs : flowAffineEquiv ((ψ y) j) (E j)
              (orbitAffineEquiv E (tailParams (ψ y) (m + 1)) (q, F q)) =
              ofHomogVec ((NormedSpace.exp ((((ψ y) j) • E j).toHomogMatrix)).mulVec
                (toHomogVec (ofHomogVec ((orbitProdMatrix E (tailParams (ψ y) (m + 1))).mulVec
                  (toHomogVec (q, F q)))))) := rfl
          rw [horb_lhs, hflow_rhs]
          have hc := homogAffineMap_comp
            (M₁ := NormedSpace.exp ((((ψ y) j) • E j).toHomogMatrix))
            (mulVec_orbitProdMatrix_inr E (tailParams (ψ y) (m + 1))) (q, F q)
          simp only [homogAffineMap_apply] at hc
          rw [hc, ← hmat]
        change (orbitAffineEquiv E (tailParams (ψ y) m) (q, F q)).2 =
            F (orbitAffineEquiv E (tailParams (ψ y) m) (q, F q)).1 ∧
          (orbitAffineEquiv E (tailParams (ψ y) m) (q, F q)).1 ∈ U₁
        rw [hstep_pt]
        have htraj : ∀ s ∈ Set.uIcc 0 ((ψ y) j), (flowAffineEquiv s (E j) (x₀, F x₀)).1 ∈ U₁ := by
          intro s hs
          by_cases hzero : (ψ y) j = 0
          · rw [hzero, Set.uIcc_self, Set.mem_singleton_iff] at hs
            subst hs; rw [flowAffineEquiv_zero, AffineEquiv.refl_apply]; exact ih_mem
          · let θ : ℝ := s / (ψ y) j
            have hθ : θ ∈ Set.Icc (0 : ℝ) 1 := by
              rcases lt_or_gt_of_ne hzero with hneg | hpos
              · rw [Set.uIcc_of_ge hneg.le] at hs
                exact ⟨div_nonneg_of_nonpos hs.2 hneg.le, (div_le_one_of_neg hneg).mpr hs.1⟩
              · rw [Set.uIcc_of_le hpos.le] at hs
                exact ⟨div_nonneg hs.1 hpos.le, (div_le_one hpos).mpr hs.2⟩
            have hs_eq : s = θ * (ψ y) j := (div_mul_cancel₀ s hzero).symm
            rw [hs_eq, ← hp_prev, ← hG_step_eq j y q θ]
            exact hUQ_step j y hy q hq θ hθ
        have hend_U₁ : (flowAffineEquiv ((ψ y) j) (E j) (x₀, F x₀)).1 ∈ U₁ :=
          htraj ((ψ y) j) Set.right_mem_uIcc
        have hpres := flow_preserves_graph_of_tangent hU₁_open hF_cd1_U₁
          (htan_U₁ (E j) (hE_mem j)) htraj
        exact ⟨hpres, hend_U₁⟩
    simpa only [Nat.sub_self, tailParams_all] using hind n le_rfl
  have hhom : IsLocallyAffinelyHomogeneousAt F 0 := by
    refine ⟨U, hU_open, h0_U, fun y hy ↦ ?_⟩
    let A := orbitAffineEquiv E (ψ y)
    let φ : (Fin n → ℝ) → (Fin n → ℝ) := fun q ↦ (A (q, F q)).1
    have hy_U₁ : y ∈ U₁ := hU_sub_U₁ hy
    have hy_tgt : y ∈ e.target := (hU₁_sub y hy_U₁).2.1
    have hφ0 : φ 0 = y := by
      dsimp only [φ, A]
      rw [hF_0, show ((0 : Fin n → ℝ), (0 : ℝ)) = (0 : (Fin n → ℝ) × ℝ) from rfl,
        orbitAffineEquiv_apply_zero]
      have hr : πΦ (ψ y) = y := by have h := e.right_inv hy_tgt; rwa [he_coe] at h
      exact hr
    have hA_graph : ∀ᶠ q in 𝓝 0, A (TauCeti.mongeGraph F q) = TauCeti.mongeGraph F (φ q) := by
      filter_upwards [hQ_open.mem_nhds h0_Q] with q hq
      simp only [TauCeti.mongeGraph_apply, φ]
      ext i
      · rfl
      · exact (horb_graph y hy q hq).1
    have hF_cd2 : ContDiffAt ℝ 2 F 0 := hF_an0.contDiffAt.of_le le_top
    have hφ_cd2 : ContDiffAt ℝ 2 φ 0 := by
      have haff_eq : φ = fun q ↦ ((A.linear (q, F q)).1 + (A 0).1) := by
        ext q i
        have hp : A (q, F q) = A.linear (q, F q) +ᵥ A 0 := by
          simpa using A.map_vadd (0 : (Fin n → ℝ) × ℝ) (q, F q)
        exact congrFun (congrArg Prod.fst hp) i
      rw [haff_eq]
      let Lpair : ((Fin n → ℝ) × ℝ) →L[ℝ] (Fin n → ℝ) :=
        (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).comp A.linear.toContinuousLinearMap
      have hpair : ContDiffAt ℝ 2 (fun q ↦ (q, F q)) 0 := contDiffAt_id.prodMk hF_cd2
      exact ((Lpair.contDiff.contDiffAt.of_le le_top).comp 0 hpair).add contDiffAt_const
    let ψ_inv : (Fin n → ℝ) → (Fin n → ℝ) := fun z ↦ (A.symm (z, F z)).1
    have hψ_inv_diff : DifferentiableAt ℝ ψ_inv y := by
      have haff_eq : ψ_inv = fun z ↦ ((A.symm.linear (z, F z)).1 + (A.symm 0).1) := by
        ext z i
        have hp : A.symm (z, F z) = A.symm.linear (z, F z) +ᵥ A.symm 0 := by
          simpa using A.symm.map_vadd (0 : (Fin n → ℝ) × ℝ) (z, F z)
        exact congrFun (congrArg Prod.fst hp) i
      rw [haff_eq]
      let Lpair : ((Fin n → ℝ) × ℝ) →L[ℝ] (Fin n → ℝ) :=
        (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).comp A.symm.linear.toContinuousLinearMap
      exact (Lpair.differentiableAt.comp y
        (differentiableAt_id.prodMk (hF_anU₁ y hy_U₁).differentiableAt)).add
        (differentiableAt_const _)
    have hleft_inv_ev : (ψ_inv ∘ φ) =ᶠ[𝓝 0] id := by
      filter_upwards [hA_graph] with q hq
      simp only [TauCeti.mongeGraph_apply] at hq
      simp only [Function.comp_apply, ψ_inv, ← hq, AffineEquiv.symm_apply_apply, id_eq]
    have hφ_diff : DifferentiableAt ℝ φ 0 := hφ_cd2.differentiableAt (by norm_num)
    have hcomp_deriv :
        (fderiv ℝ ψ_inv y).comp (fderiv ℝ φ 0) = ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
      have hd1 : HasFDerivAt ψ_inv (fderiv ℝ ψ_inv y) (φ 0) := hφ0 ▸ hψ_inv_diff.hasFDerivAt
      have hd := hd1.comp 0 hφ_diff.hasFDerivAt
      have hid : HasFDerivAt (ψ_inv ∘ φ) (ContinuousLinearMap.id ℝ (Fin n → ℝ)) 0 :=
        (hasFDerivAt_id (𝕜 := ℝ) (0 : Fin n → ℝ)).congr_of_eventuallyEq hleft_inv_ev
      exact hd.unique hid
    have hinj : Function.Injective (fderiv ℝ φ 0) := fun u v huv ↦ by
      have h1 := DFunLike.congr_fun hcomp_deriv u
      have h2 := DFunLike.congr_fun hcomp_deriv v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [← h1, ← h2, huv]
    have hbij : Function.Bijective (fderiv ℝ φ 0).toLinearMap :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let L_equiv : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
      (LinearEquiv.ofBijective (fderiv ℝ φ 0).toLinearMap hbij).toContinuousLinearEquiv
    have hL_coe : (L_equiv : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) = fderiv ℝ φ 0 := by ext v; rfl
    exact ⟨A, φ, L_equiv, hφ_cd2, hL_coe ▸ hφ_diff.hasFDerivAt, hφ0, hA_graph⟩
  have hhess : ∀ i j : Fin n, hessianMatrix F 0 i j = (E j).vecC i := by
    intro i j
    let e_i : Fin n → ℝ := Pi.single i 1
    let g₁ : (Fin n → ℝ) → ℝ := fun x ↦ ((E j).eval (x, F x)).2
    let g₂ : (Fin n → ℝ) → ℝ := fun x ↦ fderiv ℝ F x ((E j).eval (x, F x)).1
    have hev_eq : g₁ =ᶠ[𝓝 0] g₂ := by
      filter_upwards [hU₁_open.mem_nhds h0_U₁] with x hx
      exact (isTangentToGraphAt_iff (E j) F x).mp (htan_U₁ (E j) (hE_mem j) x hx)
    let cCLM : (Fin n → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ dotProduct (E j).vecC v
        map_add' := fun u v ↦ dotProduct_add _ u v
        map_smul' := fun r v ↦ by simp [dotProduct_smul, smul_eq_mul] }
    have hg₁_fd : HasFDerivAt g₁ (cCLM + (E j).scalD • fderiv ℝ F 0) 0 := by
      have hg₁_def : g₁ = fun x ↦ (cCLM x + (E j).scalD * F x) + (E j).scalU := by
        ext x; simp [g₁, cCLM, eval_apply]
      rw [hg₁_def]
      have hF_d : HasFDerivAt F (fderiv ℝ F 0) 0 := hF_an0.differentiableAt.hasFDerivAt
      exact (cCLM.hasFDerivAt.add (hF_d.const_mul (E j).scalD)).add_const _
    let hvec : (Fin n → ℝ) → (Fin n → ℝ) := fun x ↦ ((E j).eval (x, F x)).1
    have hhvec_0 : hvec 0 = Pi.single j 1 := by simp [hvec, hF_0, hE_T j]
    have hhvec_diff : DifferentiableAt ℝ hvec 0 := by
      let ACLM : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
        LinearMap.toContinuousLinearMap (Matrix.mulVecLin (E j).matA)
      have hh_def : hvec = fun x ↦ (ACLM x + F x • (E j).vecB) + (E j).vecT := by
        ext x k; simp [hvec, ACLM, eval_apply]
      rw [hh_def]
      exact (ACLM.differentiableAt.add
        (hF_an0.differentiableAt.smul_const (E j).vecB)).add (differentiableAt_const _)
    have hF_cd2 : ContDiffAt ℝ 2 F 0 := hF_an0.contDiffAt.of_le le_top
    have hfd_F : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) 0) 0 :=
      hF_cd2.hasFDerivAt_fderiv le_rfl
    have hg₂_fd : HasFDerivAt g₂
        ((fderiv ℝ F 0).comp (fderiv ℝ hvec 0) +
          (ContinuousLinearMap.apply ℝ ℝ (hvec 0)).comp (fderiv ℝ (fderiv ℝ F) 0)) 0 :=
      hfd_F.clm_apply hhvec_diff.hasFDerivAt
    have hfd_eq := (hg₂_fd.congr_of_eventuallyEq hev_eq).unique hg₁_fd
    have happ := DFunLike.congr_fun hfd_eq e_i
    rw [hF_fd0, hhvec_0] at happ
    simp only [ContinuousLinearMap.zero_comp, zero_add, smul_zero, add_zero,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, cCLM,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk] at happ
    have hdot : dotProduct (E j).vecC e_i = (E j).vecC i := by
      simp [e_i, dotProduct, Pi.single_apply]
    rw [hdot] at happ
    rw [hessianMatrix_apply, graphHessian_apply]
    exact happ
  exact ⟨U, F, hU_open, h0_U, fun x hx ↦ hF_anU₁ x (hU_sub_U₁ hx),
    hF_0, hF_fd0, fun X hX x hx ↦ htan_U₁ X hX x (hU_sub_U₁ hx), hhom, hhess⟩

/-- Concrete positive witness: the 3-dimensional abelian Lie subalgebra of `Affine.VectorField 3`
spanned by `e₀ = ∂_{x₀} + 2 x₀ ∂_u`, `e₁ = ∂_{x₁} + 2 x₁ ∂_u`, and `e₂ = ∂_{x₂}` integrates via
`exists_analytic_graph_of_lieSubalgebra` to a real-analytic locally affinely homogeneous graph of
constant Hessian rank `2` near `0`. -/
theorem paraboloidTranslationSubalgebra_witness :
    ∃ (𝔤 : LieSubalgebra ℝ (VectorField 3)) (U : Set (Fin 3 → ℝ)) (F : (Fin 3 → ℝ) → ℝ),
      Module.finrank ℝ 𝔤 = 3 ∧
      IsOpen U ∧ (0 : Fin 3 → ℝ) ∈ U ∧ AnalyticOnNhd ℝ F U ∧
      IsLocallyAffinelyHomogeneousAt F 0 ∧
      ∀ x ∈ U, hessianRank F x = 2 := by
  let E : Fin 3 → VectorField 3
    | 0 => ⟨0, 0, Pi.single 0 1, Pi.single 0 2, 0, 0⟩
    | 1 => ⟨0, 0, Pi.single 1 1, Pi.single 1 2, 0, 0⟩
    | 2 => ⟨0, 0, Pi.single 2 1, 0, 0, 0⟩
  have hlie_zero : ∀ i j : Fin 3, ⁅E i, E j⁆ = 0 := by
    intro i j
    apply toHomogMatrix_injective
    rw [lie_toHomogMatrix, toHomogMatrix_zero]
    ext r c
    fin_cases i <;> fin_cases j <;>
      rcases r with (k | ⟨⟩) | ⟨⟩ <;> rcases c with (m | ⟨⟩) | ⟨⟩ <;>
      simp [E, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_three]
  let S : Submodule ℝ (VectorField 3) := Submodule.span ℝ (Set.range E)
  let 𝔤 : LieSubalgebra ℝ (VectorField 3) :=
    { S with
      lie_mem' := by
        intro X Y hX hY
        change ⁅X, Y⁆ ∈ S
        induction hX using Submodule.span_induction with
        | mem x hx =>
          rcases hx with ⟨i, rfl⟩
          induction hY using Submodule.span_induction with
          | mem y hy =>
            rcases hy with ⟨j, rfl⟩
            rw [hlie_zero i j]; exact S.zero_mem
          | zero => simp [S.zero_mem]
          | add y₁ y₂ _ _ ih₁ ih₂ => rw [lie_add]; exact S.add_mem ih₁ ih₂
          | smul c y _ ih => rw [lie_smul]; exact S.smul_mem c ih
        | zero => simp [S.zero_mem]
        | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_lie]; exact S.add_mem ih₁ ih₂
        | smul c x _ ih => rw [smul_lie]; exact S.smul_mem c ih }
  have hE_T : ∀ i : Fin 3, (E i).vecT = Pi.single i 1 := by intro i; fin_cases i <;> rfl
  have hE_U : ∀ i : Fin 3, (E i).scalU = 0 := by intro i; fin_cases i <;> rfl
  have hlin_ind : LinearIndependent ℝ E := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    let vecT_LM : VectorField 3 →ₗ[ℝ] (Fin 3 → ℝ) :=
      { toFun := vecT, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have h1 := congrFun (congrArg vecT_LM hc) i
    rw [map_sum, map_zero] at h1
    change (∑ j : Fin 3, (c j • (E j).vecT) i) = 0 at h1
    simp only [hE_T, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero] at h1
    simpa [Fin.sum_univ_three] using h1
  have hdim : Module.finrank ℝ 𝔤 = 3 := by
    change Module.finrank ℝ S = 3
    rw [finrank_span_eq_card hlin_ind, Fintype.card_fin]
  have hscalU_zero : ∀ X ∈ S, X.scalU = 0 := by
    intro X hX
    induction hX using Submodule.span_induction with
    | mem x hx => rcases hx with ⟨i, rfl⟩; exact hE_U i
    | zero => rfl
    | add x y _ _ ihx ihy => simp [ihx, ihy]
    | smul c x _ ih => simp [ih]
  have hvert : ∀ X ∈ 𝔤, X.vecT = 0 → X.scalU = 0 := fun X hX _ ↦ hscalU_zero X hX
  have hE_mem : ∀ i : Fin 3, E i ∈ 𝔤 := fun i ↦ Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨U₀, F, hU₀_open, h0_U₀, hF_an, _, _, _, hhom, hhess⟩ :=
    exists_analytic_graph_of_lieSubalgebra 𝔤 hvert E hE_mem hE_T hE_U
  have hF_cd2 : ∀ᶠ x in 𝓝 (0 : Fin 3 → ℝ), ContDiffAt ℝ 2 F x := by
    filter_upwards [hU₀_open.mem_nhds h0_U₀] with x hx
    exact (hF_an x hx).contDiffAt.of_le le_top
  obtain ⟨U₂, hU₂_open, h0_U₂, hrank_const⟩ := hhom.hessianRank_eq_on hF_cd2
  have hH_eq : hessianMatrix F 0 = hessianMatrix quadForm2b 0 := by
    ext i j
    rw [hhess i j, hessianMatrix_apply, graphHessian_quadForm2b]
    fin_cases i <;> fin_cases j <;> simp [E]
  have hrank0 : hessianRank F 0 = 2 := by
    have hcd0 : ContDiffAt ℝ 2 F 0 := (hF_an 0 h0_U₀).contDiffAt.of_le le_top
    have hcd_q : ContDiffAt ℝ 2 quadForm2b 0 := contDiff_quadForm2b.contDiffAt.of_le le_top
    rw [← rank_hessianMatrix_eq_hessianRank hcd0, hH_eq,
      rank_hessianMatrix_eq_hessianRank hcd_q, hessianRank_quadForm2b]
  refine ⟨𝔤, U₀ ∩ U₂, F, hdim, hU₀_open.inter hU₂_open, ⟨h0_U₀, h0_U₂⟩,
    fun x hx ↦ hF_an x hx.1, hhom, fun x hx ↦ ?_⟩
  rw [hrank_const x hx.2, hrank0]

end OrbitGraphIntegration

end VectorField

end Affine
