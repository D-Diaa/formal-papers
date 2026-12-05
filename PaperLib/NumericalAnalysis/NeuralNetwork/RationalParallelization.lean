module

public import PaperLib.NumericalAnalysis.NeuralNetwork.Parallelization
public import PaperLib.NumericalAnalysis.NeuralNetwork.RationalActivation

/-!
# Parallelization of Rational Neural Networks

Block-diagonal synchronous parallelization for `NeuralNetwork.RationalLayer`,
`NeuralNetwork.RationalANNChain`, and `NeuralNetwork.RationalANN`, together with exact sparse
nonzero parameter additivity and quadratic dense parameter bounds under standard Lean axioms:

1. **Layer parallelization**: `RationalLayer.parallel₂` and `RationalLayer.parallelize` with
   evaluation, well-definedness, degree maxima, and sparse parameter additivity (building on the
   imported `AffineLayer.nonzeroParamCount_parallel₂` and
   `AffineLayer.nonzeroParamCount_parallelize`).
2. **Binary network parallelization**: `RationalANNChain.parallel₂` and `RationalANN.parallel₂`
   with realization, forward well-definedness, width/degree preservation, exact sparse parameter
   additivity (`nonzeroParamCount_parallel₂`), and quadratic dense parameter upper bound
   (`paramCount_parallel₂_le`).
3. **Finite-family synchronous parallelization**: `RationalANNChain.parallelize` and
   `RationalANN.parallelize` with blockwise realization (`realize_parallelize`), forward
   well-definedness (`wellDefinedOn_parallelize`), degree maxima, and exact sparse parameter sum
   (`nonzeroParamCount_parallelize`, `nonzeroParamCount_parallelize_le`).
-/

public section

open scoped BigOperators

namespace NeuralNetwork

private lemma sup_fin_add {n₁ n₂ : ℕ} (f : Fin (n₁ + n₂) → ℕ) :
    Finset.univ.sup f = max (Finset.univ.sup fun i₁ ↦ f (Fin.castAdd n₂ i₁))
      (Finset.univ.sup fun i₂ ↦ f (Fin.natAdd n₁ i₂)) := by
  refine le_antisymm (Finset.sup_le fun i _ ↦ Fin.addCases
    (fun i₁ ↦ le_max_of_le_left (Finset.le_sup (f := fun j ↦ f (Fin.castAdd n₂ j))
      (Finset.mem_univ i₁)))
    (fun i₂ ↦ le_max_of_le_right (Finset.le_sup (f := fun j ↦ f (Fin.natAdd n₁ j))
      (Finset.mem_univ i₂))) i)
    (max_le (Finset.sup_le fun _ _ ↦ Finset.le_sup (Finset.mem_univ _))
      (Finset.sup_le fun _ _ ↦ Finset.le_sup (Finset.mem_univ _)))

private lemma sup_fin_sigma {n : ℕ} {d : Fin n → ℕ} (f : Fin (∑ k : Fin n, d k) → ℕ) :
    Finset.univ.sup f = Finset.univ.sup fun k : Fin n ↦ Finset.univ.sup fun i : Fin (d k) ↦
      f (finSigmaFinEquiv ⟨k, i⟩) := by
  refine le_antisymm (Finset.sup_le fun idx _ ↦ ?_)
    (Finset.sup_le fun _ _ ↦ Finset.sup_le fun _ _ ↦ Finset.le_sup (Finset.mem_univ _))
  obtain ⟨⟨k, i⟩, rfl⟩ := finSigmaFinEquiv.surjective idx
  exact le_trans (Finset.le_sup (f := fun i ↦ f (finSigmaFinEquiv ⟨k, i⟩)) (Finset.mem_univ i))
    (Finset.le_sup (f := fun k ↦ Finset.univ.sup fun i ↦ f (finSigmaFinEquiv ⟨k, i⟩))
      (Finset.mem_univ k))

private lemma sup_max_finset {ι : Type*} (s : Finset ι) (f g : ι → ℕ) :
    s.sup (fun x ↦ max (f x) (g x)) = max (s.sup f) (s.sup g) :=
  le_antisymm (Finset.sup_le fun _ hk ↦ max_le
    (le_max_of_le_left (Finset.le_sup hk)) (le_max_of_le_right (Finset.le_sup hk))) (max_le
    (Finset.sup_le fun _ hk ↦ le_trans (le_max_left _ _)
      (Finset.le_sup (f := fun x ↦ max (f x) (g x)) hk))
    (Finset.sup_le fun _ hk ↦ le_trans (le_max_right _ _)
      (Finset.le_sup (f := fun x ↦ max (f x) (g x)) hk)))

/-! ### Rational Layer Parallelization -/
section LayerParallelization

namespace RationalLayer

/-- Binary block-diagonal parallelization of two `RationalLayer`s. -/
@[expose] def parallel₂ {m₁ n₁ m₂ n₂ : ℕ} (L₁ : RationalLayer m₁ n₁) (L₂ : RationalLayer m₂ n₂) :
    RationalLayer (m₁ + m₂) (n₁ + n₂) :=
  ⟨L₁.affine.parallel₂ L₂.affine, Fin.append L₁.act L₂.act⟩

@[simp, grind =] lemma affine_parallel₂ {m₁ n₁ m₂ n₂ : ℕ} (L₁ : RationalLayer m₁ n₁)
    (L₂ : RationalLayer m₂ n₂) : (L₁.parallel₂ L₂).affine = L₁.affine.parallel₂ L₂.affine := rfl

@[simp, grind =] lemma act_parallel₂ {m₁ n₁ m₂ n₂ : ℕ} (L₁ : RationalLayer m₁ n₁)
    (L₂ : RationalLayer m₂ n₂) : (L₁.parallel₂ L₂).act = Fin.append L₁.act L₂.act := rfl

@[simp, grind =] theorem eval_parallel₂ {m₁ n₁ m₂ n₂ : ℕ} (L₁ : RationalLayer m₁ n₁)
    (L₂ : RationalLayer m₂ n₂) (x₁ : Fin m₁ → ℝ) (x₂ : Fin m₂ → ℝ) :
    (L₁.parallel₂ L₂).eval (Fin.append x₁ x₂) = Fin.append (L₁.eval x₁) (L₂.eval x₂) := by
  ext i; rw [eval_def, affine_parallel₂, act_parallel₂, AffineLayer.eval_parallel₂]
  refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;> simp [eval_def]

@[simp, grind =] theorem wellDefinedAt_parallel₂ {m₁ n₁ m₂ n₂ : ℕ} (L₁ : RationalLayer m₁ n₁)
    (L₂ : RationalLayer m₂ n₂) (x₁ : Fin m₁ → ℝ) (x₂ : Fin m₂ → ℝ) :
    (L₁.parallel₂ L₂).WellDefinedAt (Fin.append x₁ x₂) ↔
      L₁.WellDefinedAt x₁ ∧ L₂.WellDefinedAt x₂ := by
  simp only [wellDefinedAt_def, affine_parallel₂, act_parallel₂, AffineLayer.eval_parallel₂]
  exact ⟨fun h ↦ ⟨fun i₁ ↦ by simpa using h (Fin.castAdd n₂ i₁),
      fun i₂ ↦ by simpa using h (Fin.natAdd n₁ i₂)⟩,
    fun ⟨h₁, h₂⟩ ↦ Fin.addCases (fun i₁ ↦ by simpa using h₁ i₁)
      (fun i₂ ↦ by simpa using h₂ i₂)⟩

@[simp, grind =] lemma actParamCount_parallel₂ {m₁ n₁ m₂ n₂ : ℕ} (L₁ : RationalLayer m₁ n₁)
    (L₂ : RationalLayer m₂ n₂) :
    (L₁.parallel₂ L₂).actParamCount = L₁.actParamCount + L₂.actParamCount := by
  simp [actParamCount_def, parallel₂, Fin.sum_univ_add]

@[simp, grind =] lemma nonzeroAffineParamCount_parallel₂ {m₁ n₁ m₂ n₂ : ℕ}
    (L₁ : RationalLayer m₁ n₁) (L₂ : RationalLayer m₂ n₂) :
    (L₁.parallel₂ L₂).nonzeroAffineParamCount =
      L₁.nonzeroAffineParamCount + L₂.nonzeroAffineParamCount := by
  simp [nonzeroAffineParamCount_def, parallel₂, AffineLayer.nonzeroParamCount_parallel₂]

@[simp, grind =] theorem nonzeroParamCount_parallel₂ {m₁ n₁ m₂ n₂ : ℕ} (L₁ : RationalLayer m₁ n₁)
    (L₂ : RationalLayer m₂ n₂) :
    (L₁.parallel₂ L₂).nonzeroParamCount = L₁.nonzeroParamCount + L₂.nonzeroParamCount := by
  simp only [nonzeroParamCount_def, nonzeroAffineParamCount_parallel₂, actParamCount_parallel₂]
  ring

@[simp, grind =] lemma maxNumDeg_parallel₂ {m₁ n₁ m₂ n₂ : ℕ} (L₁ : RationalLayer m₁ n₁)
    (L₂ : RationalLayer m₂ n₂) : (L₁.parallel₂ L₂).maxNumDeg = max L₁.maxNumDeg L₂.maxNumDeg := by
  simp [maxNumDeg_def, sup_fin_add, parallel₂]

@[simp, grind =] lemma maxDenDeg_parallel₂ {m₁ n₁ m₂ n₂ : ℕ} (L₁ : RationalLayer m₁ n₁)
    (L₂ : RationalLayer m₂ n₂) : (L₁.parallel₂ L₂).maxDenDeg = max L₁.maxDenDeg L₂.maxDenDeg := by
  simp [maxDenDeg_def, sup_fin_add, parallel₂]

@[simp, grind =] lemma maxActDeg_parallel₂ {m₁ n₁ m₂ n₂ : ℕ} (L₁ : RationalLayer m₁ n₁)
    (L₂ : RationalLayer m₂ n₂) : (L₁.parallel₂ L₂).maxActDeg = max L₁.maxActDeg L₂.maxActDeg := by
  rw [maxActDeg_eq_max, maxNumDeg_parallel₂, maxDenDeg_parallel₂,
    L₁.maxActDeg_eq_max, L₂.maxActDeg_eq_max]; omega

/-- Finite-family `n`-fold block-diagonal parallelization of `RationalLayer`s. -/
@[expose] def parallelize {n : ℕ} {inDim outDim : Fin n → ℕ}
    (L : (k : Fin n) → RationalLayer (inDim k) (outDim k)) :
    RationalLayer (∑ k : Fin n, inDim k) (∑ k : Fin n, outDim k) where
  affine := AffineLayer.parallelize (fun k ↦ (L k).affine)
  act := fun idx ↦ (L (finSigmaFinEquiv.symm idx).1).act (finSigmaFinEquiv.symm idx).2

@[simp, grind =] lemma affine_parallelize {n : ℕ} {inDim outDim : Fin n → ℕ}
    (L : (k : Fin n) → RationalLayer (inDim k) (outDim k)) :
    (parallelize L).affine = AffineLayer.parallelize (fun k ↦ (L k).affine) := rfl

@[simp, grind =] lemma act_parallelize_apply {n : ℕ} {inDim outDim : Fin n → ℕ}
    (L : (k : Fin n) → RationalLayer (inDim k) (outDim k)) (k : Fin n) (i : Fin (outDim k)) :
    (parallelize L).act (finSigmaFinEquiv ⟨k, i⟩) = (L k).act i := by
  dsimp only [parallelize]; rw [Equiv.symm_apply_apply]

@[simp, grind =] theorem eval_parallelize {n : ℕ} {inDim outDim : Fin n → ℕ}
    (L : (k : Fin n) → RationalLayer (inDim k) (outDim k)) (v : (k : Fin n) → Fin (inDim k) → ℝ) :
    (parallelize L).eval (sigmaConcatVec v) = sigmaConcatVec (fun k ↦ (L k).eval (v k)) := by
  ext idx; obtain ⟨⟨k, i⟩, rfl⟩ := finSigmaFinEquiv.surjective idx
  rw [eval_def, affine_parallelize, AffineLayer.eval_parallelize, sigmaConcatVec_apply,
    sigmaConcatVec_apply, act_parallelize_apply, eval_def]

theorem wellDefinedAt_parallelize {n : ℕ} {inDim outDim : Fin n → ℕ}
    (L : (k : Fin n) → RationalLayer (inDim k) (outDim k)) (v : (k : Fin n) → Fin (inDim k) → ℝ) :
    (parallelize L).WellDefinedAt (sigmaConcatVec v) ↔ ∀ k : Fin n, (L k).WellDefinedAt (v k) := by
  simp only [wellDefinedAt_def, affine_parallelize, AffineLayer.eval_parallelize]
  refine ⟨fun h k i ↦ ?_, fun h idx ↦ ?_⟩
  · simpa [act_parallelize_apply, sigmaConcatVec_apply] using h (finSigmaFinEquiv ⟨k, i⟩)
  · obtain ⟨⟨k, i⟩, rfl⟩ := finSigmaFinEquiv.surjective idx
    simpa [act_parallelize_apply, sigmaConcatVec_apply] using h k i

@[simp, grind =] lemma actParamCount_parallelize {n : ℕ} {inDim outDim : Fin n → ℕ}
    (L : (k : Fin n) → RationalLayer (inDim k) (outDim k)) :
    (parallelize L).actParamCount = ∑ k : Fin n, (L k).actParamCount := by
  rw [actParamCount_def, ← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [(L k).actParamCount_def]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg RationalActivation.paramCount
    (act_parallelize_apply L k i)

@[simp, grind =] lemma nonzeroAffineParamCount_parallelize {n : ℕ} {inDim outDim : Fin n → ℕ}
    (L : (k : Fin n) → RationalLayer (inDim k) (outDim k)) :
    (parallelize L).nonzeroAffineParamCount = ∑ k : Fin n, (L k).nonzeroAffineParamCount := by
  simp [nonzeroAffineParamCount_def, AffineLayer.nonzeroParamCount_parallelize]

@[simp, grind =] theorem nonzeroParamCount_parallelize {n : ℕ} {inDim outDim : Fin n → ℕ}
    (L : (k : Fin n) → RationalLayer (inDim k) (outDim k)) :
    (parallelize L).nonzeroParamCount = ∑ k : Fin n, (L k).nonzeroParamCount := by
  simp [nonzeroParamCount_def, Finset.sum_add_distrib]

@[simp, grind =] lemma maxNumDeg_parallelize {n : ℕ} {inDim outDim : Fin n → ℕ}
    (L : (k : Fin n) → RationalLayer (inDim k) (outDim k)) :
    (parallelize L).maxNumDeg = Finset.univ.sup fun k : Fin n ↦ (L k).maxNumDeg := by
  simp [maxNumDeg_def, sup_fin_sigma, act_parallelize_apply]

@[simp, grind =] lemma maxDenDeg_parallelize {n : ℕ} {inDim outDim : Fin n → ℕ}
    (L : (k : Fin n) → RationalLayer (inDim k) (outDim k)) :
    (parallelize L).maxDenDeg = Finset.univ.sup fun k : Fin n ↦ (L k).maxDenDeg := by
  simp [maxDenDeg_def, sup_fin_sigma, act_parallelize_apply]

@[simp, grind =] lemma maxActDeg_parallelize {n : ℕ} {inDim outDim : Fin n → ℕ}
    (L : (k : Fin n) → RationalLayer (inDim k) (outDim k)) :
    (parallelize L).maxActDeg = Finset.univ.sup fun k : Fin n ↦ (L k).maxActDeg := by
  simp [maxActDeg_def, sup_fin_sigma, act_parallelize_apply]

end RationalLayer

end LayerParallelization

/-! ### Chain and Bundled Network Parallelization -/
section NetworkParallelization

namespace RationalANNChain

private lemma length_cons_ne_one {m k n : ℕ} (h : RationalLayer m k) (t : RationalANNChain k n) :
    (cons h t).length ≠ 1 := by have := t.one_le_length; simp only [length_cons]; omega

/-- Binary synchronous parallelization of two equal-length `RationalANNChain`s. -/
def parallel₂ : {m₁ n₁ m₂ n₂ : ℕ} → (c₁ : RationalANNChain m₁ n₁) →
    (c₂ : RationalANNChain m₂ n₂) → c₁.length = c₂.length → RationalANNChain (m₁ + m₂) (n₁ + n₂)
  | _, _, _, _, single L₁, single L₂, _ => single (L₁.parallel₂ L₂)
  | _, _, _, _, cons h₁ t₁, cons h₂ t₂, hlen =>
    cons (h₁.parallel₂ h₂) (t₁.parallel₂ t₂ (by simp only [length_cons] at hlen; omega))
  | _, _, _, _, single _, cons h₂ t₂, hlen =>
    (length_cons_ne_one h₂ t₂ (by simpa using hlen.symm)).elim
  | _, _, _, _, cons h₁ t₁, single _, hlen =>
    (length_cons_ne_one h₁ t₁ (by simpa using hlen)).elim

@[simp, grind =] lemma parallel₂_single {m₁ n₁ m₂ n₂ : ℕ} (L₁ : AffineLayer m₁ n₁)
    (L₂ : AffineLayer m₂ n₂) (h : (single L₁).length = (single L₂).length) :
    (single L₁).parallel₂ (single L₂) h = single (L₁.parallel₂ L₂) := by simp [parallel₂]

@[simp, grind =] lemma parallel₂_cons {m₁ k₁ n₁ m₂ k₂ n₂ : ℕ} (h₁ : RationalLayer m₁ k₁)
    (t₁ : RationalANNChain k₁ n₁) (h₂ : RationalLayer m₂ k₂) (t₂ : RationalANNChain k₂ n₂)
    (h : (cons h₁ t₁).length = (cons h₂ t₂).length) :
    (cons h₁ t₁).parallel₂ (cons h₂ t₂) h =
      cons (h₁.parallel₂ h₂) (t₁.parallel₂ t₂ (by simp only [length_cons] at h; omega)) := by
  simp [parallel₂]

@[simp, grind =] lemma length_parallel₂ :
    ∀ {m₁ n₁ m₂ n₂ : ℕ} (c₁ : RationalANNChain m₁ n₁) (c₂ : RationalANNChain m₂ n₂)
      (h : c₁.length = c₂.length), (c₁.parallel₂ c₂ h).length = c₁.length
  | _, _, _, _, single _, single _, _ => by simp
  | _, _, _, _, cons _ t₁, cons _ t₂, _ => by simp [length_parallel₂ t₁ t₂]
  | _, _, _, _, single _, cons h₂ t₂, h => (length_cons_ne_one h₂ t₂ (by simpa using h.symm)).elim
  | _, _, _, _, cons h₁ t₁, single _, h => (length_cons_ne_one h₁ t₁ (by simpa using h)).elim

@[simp, grind =] lemma dimAt_parallel₂ :
    ∀ {m₁ n₁ m₂ n₂ : ℕ} (c₁ : RationalANNChain m₁ n₁) (c₂ : RationalANNChain m₂ n₂)
      (h : c₁.length = c₂.length) (k : ℕ), (c₁.parallel₂ c₂ h).dimAt k = c₁.dimAt k + c₂.dimAt k
  | _, _, _, _, single _, single _, _, 0 | _, _, _, _, single _, single _, _, 1
  | _, _, _, _, single _, single _, _, _ + 2 | _, _, _, _, cons _ _, cons _ _, _, 0 => by simp
  | _, _, _, _, cons _ t₁, cons _ t₂, _, _ + 1 => by simp [dimAt_parallel₂ t₁ t₂]
  | _, _, _, _, single _, cons h₂ t₂, h, _ =>
    (length_cons_ne_one h₂ t₂ (by simpa using h.symm)).elim
  | _, _, _, _, cons h₁ t₁, single _, h, _ => (length_cons_ne_one h₁ t₁ (by simpa using h)).elim

@[simp, grind =] lemma maxNumDeg_parallel₂ :
    ∀ {m₁ n₁ m₂ n₂ : ℕ} (c₁ : RationalANNChain m₁ n₁) (c₂ : RationalANNChain m₂ n₂)
      (h : c₁.length = c₂.length), (c₁.parallel₂ c₂ h).maxNumDeg = max c₁.maxNumDeg c₂.maxNumDeg
  | _, _, _, _, single _, single _, _ => by simp
  | _, _, _, _, cons _ t₁, cons _ t₂, _ => by simp [maxNumDeg_parallel₂ t₁ t₂]; omega
  | _, _, _, _, single _, cons h₂ t₂, h => (length_cons_ne_one h₂ t₂ (by simpa using h.symm)).elim
  | _, _, _, _, cons h₁ t₁, single _, h => (length_cons_ne_one h₁ t₁ (by simpa using h)).elim

@[simp, grind =] lemma maxDenDeg_parallel₂ :
    ∀ {m₁ n₁ m₂ n₂ : ℕ} (c₁ : RationalANNChain m₁ n₁) (c₂ : RationalANNChain m₂ n₂)
      (h : c₁.length = c₂.length), (c₁.parallel₂ c₂ h).maxDenDeg = max c₁.maxDenDeg c₂.maxDenDeg
  | _, _, _, _, single _, single _, _ => by simp
  | _, _, _, _, cons _ t₁, cons _ t₂, _ => by simp [maxDenDeg_parallel₂ t₁ t₂]; omega
  | _, _, _, _, single _, cons h₂ t₂, h => (length_cons_ne_one h₂ t₂ (by simpa using h.symm)).elim
  | _, _, _, _, cons h₁ t₁, single _, h => (length_cons_ne_one h₁ t₁ (by simpa using h)).elim

@[simp, grind =] lemma actParamCount_parallel₂ :
    ∀ {m₁ n₁ m₂ n₂ : ℕ} (c₁ : RationalANNChain m₁ n₁) (c₂ : RationalANNChain m₂ n₂)
      (h : c₁.length = c₂.length),
      (c₁.parallel₂ c₂ h).actParamCount = c₁.actParamCount + c₂.actParamCount
  | _, _, _, _, single _, single _, _ => by simp
  | _, _, _, _, cons _ t₁, cons _ t₂, _ => by simp [actParamCount_parallel₂ t₁ t₂]; omega
  | _, _, _, _, single _, cons h₂ t₂, h => (length_cons_ne_one h₂ t₂ (by simpa using h.symm)).elim
  | _, _, _, _, cons h₁ t₁, single _, h => (length_cons_ne_one h₁ t₁ (by simpa using h)).elim

@[simp, grind =] lemma nonzeroAffineParamCount_parallel₂ :
    ∀ {m₁ n₁ m₂ n₂ : ℕ} (c₁ : RationalANNChain m₁ n₁) (c₂ : RationalANNChain m₂ n₂)
      (h : c₁.length = c₂.length),
      (c₁.parallel₂ c₂ h).nonzeroAffineParamCount =
        c₁.nonzeroAffineParamCount + c₂.nonzeroAffineParamCount
  | _, _, _, _, single _, single _, _ => by simp [AffineLayer.nonzeroParamCount_parallel₂]
  | _, _, _, _, cons _ t₁, cons _ t₂, _ => by simp [nonzeroAffineParamCount_parallel₂ t₁ t₂]; ring
  | _, _, _, _, single _, cons h₂ t₂, h => (length_cons_ne_one h₂ t₂ (by simpa using h.symm)).elim
  | _, _, _, _, cons h₁ t₁, single _, h => (length_cons_ne_one h₁ t₁ (by simpa using h)).elim

@[simp, grind =] theorem realize_parallel₂ :
    ∀ {m₁ n₁ m₂ n₂ : ℕ} (c₁ : RationalANNChain m₁ n₁) (c₂ : RationalANNChain m₂ n₂)
      (h : c₁.length = c₂.length) (x₁ : Fin m₁ → ℝ) (x₂ : Fin m₂ → ℝ),
      (c₁.parallel₂ c₂ h).realize (Fin.append x₁ x₂) = Fin.append (c₁.realize x₁) (c₂.realize x₂)
  | _, _, _, _, single _, single _, _, _, _ => by simp
  | _, _, _, _, cons _ t₁, cons _ t₂, _, _, _ => by simp [realize_parallel₂ t₁ t₂]
  | _, _, _, _, single _, cons h₂ t₂, h, _, _ =>
    (length_cons_ne_one h₂ t₂ (by simpa using h.symm)).elim
  | _, _, _, _, cons h₁ t₁, single _, h, _, _ =>
    (length_cons_ne_one h₁ t₁ (by simpa using h)).elim

@[simp, grind =] theorem wellDefinedAt_parallel₂ :
    ∀ {m₁ n₁ m₂ n₂ : ℕ} (c₁ : RationalANNChain m₁ n₁) (c₂ : RationalANNChain m₂ n₂)
      (h : c₁.length = c₂.length) (x₁ : Fin m₁ → ℝ) (x₂ : Fin m₂ → ℝ),
      (c₁.parallel₂ c₂ h).WellDefinedAt (Fin.append x₁ x₂) ↔
        c₁.WellDefinedAt x₁ ∧ c₂.WellDefinedAt x₂
  | _, _, _, _, single _, single _, _, _, _ => by simp
  | _, _, _, _, cons _ t₁, cons _ t₂, _, _, _ => by simp [wellDefinedAt_parallel₂ t₁ t₂]; tauto
  | _, _, _, _, single _, cons h₂ t₂, h, _, _ =>
    (length_cons_ne_one h₂ t₂ (by simpa using h.symm)).elim
  | _, _, _, _, cons h₁ t₁, single _, h, _, _ =>
    (length_cons_ne_one h₁ t₁ (by simpa using h)).elim

private def singleLayer {m n : ℕ} : (c : RationalANNChain m n) → c.length = 1 → AffineLayer m n
  | single L, _ => L | cons h t, hlen => (length_cons_ne_one h t hlen).elim

private def nextDim {m n : ℕ} : RationalANNChain m n → ℕ
  | single _ => n | cons (k := k) _ _ => k

private def headLayer {m n : ℕ} : (c : RationalANNChain m n) → RationalLayer m (nextDim c)
  | single L => RationalLayer.shared L RationalActivation.idAct | cons h _ => h

private def tailChain {m n : ℕ} : (c : RationalANNChain m n) → RationalANNChain (nextDim c) n
  | single _ => single ⟨0, 0⟩ | cons _ t => t

private lemma singleLayer_eq {m n : ℕ} (c : RationalANNChain m n) (h : c.length = 1) :
    c = single (singleLayer c h) := by
  cases c with | single _ => rfl | cons h' t => exact (length_cons_ne_one h' t h).elim

private lemma cons_headLayer_tailChain {m n L : ℕ} (c : RationalANNChain m n)
    (h : c.length = L + 2) : cons (headLayer c) (tailChain c) = c := by
  cases c with | single _ => simp at h | cons _ _ => rfl

private lemma length_tailChain {m n L : ℕ} (c : RationalANNChain m n) (h : c.length = L + 2) :
    (tailChain c).length = L + 1 := by
  cases c with
  | single _ => simp at h
  | cons _ t => simp only [length_cons] at h; exact Nat.succ.inj h

/-- Synchronous `n`-fold block-diagonal parallelization of equal-depth `RationalANNChain`s of
depth `r + 1`. -/
def parallelize {n : ℕ} (r : ℕ) {inDim outDim : Fin n → ℕ}
    (c : (k : Fin n) → RationalANNChain (inDim k) (outDim k)) (hc : ∀ k, (c k).length = r + 1) :
    RationalANNChain (∑ k : Fin n, inDim k) (∑ k : Fin n, outDim k) :=
  match r with
  | 0 => single (AffineLayer.parallelize (fun k ↦ singleLayer (c k) (hc k)))
  | r' + 1 =>
    cons (RationalLayer.parallelize (fun k ↦ headLayer (c k)))
      (parallelize r' (fun k ↦ tailChain (c k)) (fun k ↦ length_tailChain (c k) (hc k)))

@[simp, grind =] lemma length_parallelize {n : ℕ} (r : ℕ) {inDim outDim : Fin n → ℕ}
    (c : (k : Fin n) → RationalANNChain (inDim k) (outDim k))
    (hc : ∀ k, (c k).length = r + 1) : (parallelize r c hc).length = r + 1 := by
  induction r generalizing inDim with
  | zero => simp [parallelize]
  | succ _ ih => simp [parallelize, ih]

@[simp, grind =] lemma dimAt_parallelize {n : ℕ} (r : ℕ) {inDim outDim : Fin n → ℕ}
    (c : (k : Fin n) → RationalANNChain (inDim k) (outDim k))
    (hc : ∀ k, (c k).length = r + 1) (i : ℕ) :
    (parallelize r c hc).dimAt i = ∑ k : Fin n, (c k).dimAt i := by
  induction r generalizing inDim i with
  | zero =>
    rcases i with _ | _ | i'
    · simp only [parallelize, dimAt_zero]
    · simp only [parallelize, zero_add, dimAt_single_one]
      exact Finset.sum_congr rfl fun k _ ↦ by
        conv_rhs => rw [singleLayer_eq (c k) (hc k), dimAt_single_one]
    · simp only [parallelize, dimAt_single_add_two]
      exact (Finset.sum_eq_zero fun k _ ↦ by
        rw [singleLayer_eq (c k) (hc k), dimAt_single_add_two]).symm
  | succ _ ih => cases i with
    | zero => simp only [parallelize, dimAt_zero]
    | succ _ =>
      simp only [parallelize, dimAt_cons_succ, ih]
      exact Finset.sum_congr rfl fun k _ ↦ by
        conv_rhs => rw [← cons_headLayer_tailChain (c k) (hc k), dimAt_cons_succ]

@[simp, grind =] lemma maxNumDeg_parallelize {n : ℕ} (r : ℕ) {inDim outDim : Fin n → ℕ}
    (c : (k : Fin n) → RationalANNChain (inDim k) (outDim k))
    (hc : ∀ k, (c k).length = r + 1) :
    (parallelize r c hc).maxNumDeg = Finset.univ.sup fun k : Fin n ↦ (c k).maxNumDeg := by
  induction r generalizing inDim with
  | zero => simp only [parallelize, maxNumDeg_single]; exact (Nat.eq_zero_of_le_zero
      (Finset.sup_le fun k _ ↦ by rw [singleLayer_eq (c k) (hc k), maxNumDeg_single])).symm
  | succ _ ih =>
    simp only [parallelize, maxNumDeg_cons, RationalLayer.maxNumDeg_parallelize,
      ih, ← sup_max_finset]
    exact Finset.sup_congr rfl fun k _ ↦ by
      conv_rhs => rw [← cons_headLayer_tailChain (c k) (hc k), maxNumDeg_cons]

@[simp, grind =] lemma maxDenDeg_parallelize {n : ℕ} (r : ℕ) {inDim outDim : Fin n → ℕ}
    (c : (k : Fin n) → RationalANNChain (inDim k) (outDim k))
    (hc : ∀ k, (c k).length = r + 1) :
    (parallelize r c hc).maxDenDeg = Finset.univ.sup fun k : Fin n ↦ (c k).maxDenDeg := by
  induction r generalizing inDim with
  | zero => simp only [parallelize, maxDenDeg_single]; exact (Nat.eq_zero_of_le_zero
      (Finset.sup_le fun k _ ↦ by rw [singleLayer_eq (c k) (hc k), maxDenDeg_single])).symm
  | succ _ ih =>
    simp only [parallelize, maxDenDeg_cons, RationalLayer.maxDenDeg_parallelize,
      ih, ← sup_max_finset]
    exact Finset.sup_congr rfl fun k _ ↦ by
      conv_rhs => rw [← cons_headLayer_tailChain (c k) (hc k), maxDenDeg_cons]

@[simp, grind =] lemma actParamCount_parallelize {n : ℕ} (r : ℕ) {inDim outDim : Fin n → ℕ}
    (c : (k : Fin n) → RationalANNChain (inDim k) (outDim k))
    (hc : ∀ k, (c k).length = r + 1) :
    (parallelize r c hc).actParamCount = ∑ k : Fin n, (c k).actParamCount := by
  induction r generalizing inDim with
  | zero => simpa [parallelize] using (Finset.sum_eq_zero fun k _ ↦ by
      rw [singleLayer_eq (c k) (hc k), actParamCount_single]).symm
  | succ _ ih =>
    simp only [parallelize, actParamCount_cons, RationalLayer.actParamCount_parallelize, ih,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      conv_rhs => rw [← cons_headLayer_tailChain (c k) (hc k), actParamCount_cons]

@[simp, grind =] lemma nonzeroAffineParamCount_parallelize {n : ℕ} (r : ℕ)
    {inDim outDim : Fin n → ℕ} (c : (k : Fin n) → RationalANNChain (inDim k) (outDim k))
    (hc : ∀ k, (c k).length = r + 1) :
    (parallelize r c hc).nonzeroAffineParamCount =
      ∑ k : Fin n, (c k).nonzeroAffineParamCount := by
  induction r generalizing inDim with
  | zero =>
    simp only [parallelize, nonzeroAffineParamCount_single,
      AffineLayer.nonzeroParamCount_parallelize]
    exact Finset.sum_congr rfl fun k _ ↦ by
      conv_rhs => rw [singleLayer_eq (c k) (hc k), nonzeroAffineParamCount_single]
  | succ _ ih =>
    simp only [parallelize, nonzeroAffineParamCount_cons,
      RationalLayer.nonzeroAffineParamCount_parallelize, ih, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      conv_rhs => rw [← cons_headLayer_tailChain (c k) (hc k), nonzeroAffineParamCount_cons]

@[simp, grind =] theorem realize_parallelize {n : ℕ} (r : ℕ) {inDim outDim : Fin n → ℕ}
    (c : (k : Fin n) → RationalANNChain (inDim k) (outDim k))
    (hc : ∀ k, (c k).length = r + 1) (v : (k : Fin n) → Fin (inDim k) → ℝ) :
    (parallelize r c hc).realize (sigmaConcatVec v) =
      sigmaConcatVec (fun k ↦ (c k).realize (v k)) := by
  induction r generalizing inDim with
  | zero =>
    simp only [parallelize, realize_single, AffineLayer.eval_parallelize]; congr 1; funext k
    conv_rhs => rw [singleLayer_eq (c k) (hc k), realize_single]
  | succ _ ih =>
    simp only [parallelize, realize_cons, RationalLayer.eval_parallelize, ih]; congr 1; funext k
    conv_rhs => rw [← cons_headLayer_tailChain (c k) (hc k), realize_cons]

theorem wellDefinedAt_parallelize {n : ℕ} (r : ℕ) {inDim outDim : Fin n → ℕ}
    (c : (k : Fin n) → RationalANNChain (inDim k) (outDim k))
    (hc : ∀ k, (c k).length = r + 1) (v : (k : Fin n) → Fin (inDim k) → ℝ) :
    (parallelize r c hc).WellDefinedAt (sigmaConcatVec v) ↔
      ∀ k : Fin n, (c k).WellDefinedAt (v k) := by
  induction r generalizing inDim with
  | zero =>
    simp only [parallelize, wellDefinedAt_single]
    exact ⟨fun _ k ↦ by rw [singleLayer_eq (c k) (hc k), wellDefinedAt_single]; trivial,
      fun _ ↦ trivial⟩
  | succ _ ih =>
    simp only [parallelize, wellDefinedAt_cons, RationalLayer.wellDefinedAt_parallelize,
      RationalLayer.eval_parallelize]
    have hih := ih (fun k ↦ tailChain (c k)) (fun k ↦ length_tailChain (c k) (hc k))
      (fun k ↦ (headLayer (c k)).eval (v k))
    have hsplit : ∀ k : Fin n, (c k).WellDefinedAt (v k) ↔
        (headLayer (c k)).WellDefinedAt (v k) ∧
          (tailChain (c k)).WellDefinedAt ((headLayer (c k)).eval (v k)) := fun k ↦ by
      conv_lhs => rw [← cons_headLayer_tailChain (c k) (hc k), wellDefinedAt_cons]
    exact ⟨fun ⟨h₁, h₂⟩ k ↦ (hsplit k).mpr ⟨h₁ k, hih.mp h₂ k⟩,
      fun h ↦ ⟨fun k ↦ ((hsplit k).mp (h k)).1, hih.mpr fun k ↦ ((hsplit k).mp (h k)).2⟩⟩

end RationalANNChain

namespace RationalANN

/-! #### Binary Parallelization (`parallel₂`) -/

/-- Binary synchronous parallelization of two equal-depth `RationalANN`s. -/
@[expose] def parallel₂ (Φ₁ Φ₂ : RationalANN) (h : Φ₁.length = Φ₂.length) : RationalANN :=
  ⟨Φ₁.inDim + Φ₂.inDim, Φ₁.outDim + Φ₂.outDim,
    Φ₁.chain.parallel₂ Φ₂.chain (by simpa [length_def] using h)⟩

@[simp, grind =] lemma inDim_parallel₂ (Φ₁ Φ₂ : RationalANN) (h : Φ₁.length = Φ₂.length) :
    (Φ₁.parallel₂ Φ₂ h).inDim = Φ₁.inDim + Φ₂.inDim := rfl

@[simp, grind =] lemma outDim_parallel₂ (Φ₁ Φ₂ : RationalANN) (h : Φ₁.length = Φ₂.length) :
    (Φ₁.parallel₂ Φ₂ h).outDim = Φ₁.outDim + Φ₂.outDim := rfl

@[simp, grind =] lemma length_parallel₂ (Φ₁ Φ₂ : RationalANN) (h : Φ₁.length = Φ₂.length) :
    (Φ₁.parallel₂ Φ₂ h).length = Φ₁.length := by simp [parallel₂, length_def]

@[simp, grind =] lemma hiddenLength_parallel₂ (Φ₁ Φ₂ : RationalANN) (h : Φ₁.length = Φ₂.length) :
    (Φ₁.parallel₂ Φ₂ h).hiddenLength = Φ₁.hiddenLength := by
  rw [hiddenLength_def, Φ₁.hiddenLength_def, length_parallel₂]

@[simp, grind =] lemma dimAt_parallel₂ (Φ₁ Φ₂ : RationalANN) (h : Φ₁.length = Φ₂.length)
    (k : ℕ) : (Φ₁.parallel₂ Φ₂ h).dimAt k = Φ₁.dimAt k + Φ₂.dimAt k := by
  simp [parallel₂, dimAt_def]

theorem maxHiddenWidth_parallel₂_le (Φ₁ Φ₂ : RationalANN) (h : Φ₁.length = Φ₂.length) :
    (Φ₁.parallel₂ Φ₂ h).maxHiddenWidth ≤ Φ₁.maxHiddenWidth + Φ₂.maxHiddenWidth := by
  rw [maxHiddenWidth_le_iff]; intro k hk₁ hk₂; rw [length_parallel₂] at hk₂; rw [dimAt_parallel₂]
  exact Nat.add_le_add (Φ₁.dimAt_le_maxHiddenWidth hk₁ hk₂)
    (Φ₂.dimAt_le_maxHiddenWidth hk₁ (h ▸ hk₂))

@[simp, grind =] theorem maxNumDeg_parallel₂ (Φ₁ Φ₂ : RationalANN) (h : Φ₁.length = Φ₂.length) :
    (Φ₁.parallel₂ Φ₂ h).maxNumDeg = max Φ₁.maxNumDeg Φ₂.maxNumDeg := by
  simp [parallel₂, maxNumDeg_def]

@[simp, grind =] theorem maxDenDeg_parallel₂ (Φ₁ Φ₂ : RationalANN) (h : Φ₁.length = Φ₂.length) :
    (Φ₁.parallel₂ Φ₂ h).maxDenDeg = max Φ₁.maxDenDeg Φ₂.maxDenDeg := by
  simp [parallel₂, maxDenDeg_def]

@[simp, grind =] theorem maxActDeg_parallel₂ (Φ₁ Φ₂ : RationalANN) (h : Φ₁.length = Φ₂.length) :
    (Φ₁.parallel₂ Φ₂ h).maxActDeg = max Φ₁.maxActDeg Φ₂.maxActDeg := by
  rw [maxActDeg_eq_max, maxNumDeg_parallel₂, maxDenDeg_parallel₂,
    Φ₁.maxActDeg_eq_max, Φ₂.maxActDeg_eq_max]; omega

@[simp, grind =] theorem actParamCount_parallel₂ (Φ₁ Φ₂ : RationalANN)
    (h : Φ₁.length = Φ₂.length) :
    (Φ₁.parallel₂ Φ₂ h).actParamCount = Φ₁.actParamCount + Φ₂.actParamCount := by
  simp [parallel₂, actParamCount_def]

@[simp, grind =] theorem nonzeroAffineParamCount_parallel₂ (Φ₁ Φ₂ : RationalANN)
    (h : Φ₁.length = Φ₂.length) :
    (Φ₁.parallel₂ Φ₂ h).nonzeroAffineParamCount =
      Φ₁.nonzeroAffineParamCount + Φ₂.nonzeroAffineParamCount := by
  simp [parallel₂, nonzeroAffineParamCount_def]

@[simp, grind =] theorem nonzeroParamCount_parallel₂ (Φ₁ Φ₂ : RationalANN)
    (h : Φ₁.length = Φ₂.length) :
    (Φ₁.parallel₂ Φ₂ h).nonzeroParamCount = Φ₁.nonzeroParamCount + Φ₂.nonzeroParamCount := by
  rw [nonzeroParamCount_def, Φ₁.nonzeroParamCount_def, Φ₂.nonzeroParamCount_def,
    nonzeroAffineParamCount_parallel₂, actParamCount_parallel₂]; ring

theorem hasPosDims_parallel₂ {Φ₁ Φ₂ : RationalANN} (h : Φ₁.length = Φ₂.length)
    (h₁ : Φ₁.HasPosDims) : (Φ₁.parallel₂ Φ₂ h).HasPosDims := by
  rw [hasPosDims_iff] at h₁ ⊢; intro k hk
  rw [length_parallel₂] at hk; rw [dimAt_parallel₂]; exact Nat.add_pos_left (h₁ k hk) _

private lemma add_sq_le_sq_add (a b : ℕ) : a ^ 2 + b ^ 2 ≤ (a + b) ^ 2 := by
  rw [add_sq]; omega

private lemma parallel₂_layer_param_sq {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    (a₁ + a₂) * (b₁ + b₂ + 1) ≤ (a₁ * (b₁ + 1) + a₂ * (b₂ + 1)) ^ 2 := by
  have : a₁ ≤ a₁ * (b₁ + 1) := Nat.le_mul_of_pos_right a₁ (Nat.succ_pos b₁)
  have : a₂ ≤ a₂ * (b₂ + 1) := Nat.le_mul_of_pos_right a₂ (Nat.succ_pos b₂)
  have : b₁ + 1 ≤ a₁ * (b₁ + 1) := Nat.le_mul_of_pos_left (b₁ + 1) ha₁
  have : b₂ + 1 ≤ a₂ * (b₂ + 1) := Nat.le_mul_of_pos_left (b₂ + 1) ha₂
  nlinarith

private lemma affineParamCount_parallel₂_chain_le :
    ∀ {m₁ n₁ m₂ n₂ : ℕ} (c₁ : RationalANNChain m₁ n₁) (c₂ : RationalANNChain m₂ n₂)
      (h : c₁.length = c₂.length), c₁.HasPosDims → c₂.HasPosDims →
      (c₁.parallel₂ c₂ h).affineParamCount ≤ (c₁.affineParamCount + c₂.affineParamCount) ^ 2
  | _, _, _, _, .single _, .single _, _, h₁, h₂ => by
    rw [RationalANNChain.hasPosDims_single] at h₁ h₂
    simpa [RationalANNChain.parallel₂_single] using parallel₂_layer_param_sq h₁.2 h₂.2
  | m₁, _, m₂, _, .cons (k := k₁) h₁ t₁, .cons (k := k₂) h₂ t₂, hlen, hp₁, hp₂ => by
    rw [RationalANNChain.hasPosDims_cons] at hp₁ hp₂
    have ih := affineParamCount_parallel₂_chain_le t₁ t₂
      (by simp only [RationalANNChain.length_cons] at hlen; omega) hp₁.2 hp₂.2
    have hhead := parallel₂_layer_param_sq (RationalANNChain.inDim_pos_of_hasPosDims hp₁.2)
      (RationalANNChain.inDim_pos_of_hasPosDims hp₂.2) (b₁ := m₁) (b₂ := m₂)
    simp only [RationalANNChain.parallel₂_cons, RationalANNChain.affineParamCount_cons,
      RationalLayer.affineParamCount_eq]
    exact le_trans (Nat.add_le_add hhead ih) (le_trans (add_sq_le_sq_add _ _) (by
      rw [show k₁ * (m₁ + 1) + k₂ * (m₂ + 1) + (t₁.affineParamCount + t₂.affineParamCount) =
        k₁ * (m₁ + 1) + t₁.affineParamCount + (k₂ * (m₂ + 1) + t₂.affineParamCount) by omega]))
  | _, _, _, _, .single _, .cons h₂ t₂, hlen, _, _ =>
    (RationalANNChain.length_cons_ne_one h₂ t₂ (by simpa using hlen.symm)).elim
  | _, _, _, _, .cons h₁ t₁, .single _, hlen, _, _ =>
    (RationalANNChain.length_cons_ne_one h₁ t₁ (by simpa using hlen)).elim

/-- Quadratic upper bound on dense parameter count under binary parallelization. -/
theorem paramCount_parallel₂_le {Φ₁ Φ₂ : RationalANN} (h : Φ₁.length = Φ₂.length)
    (h₁ : Φ₁.HasPosDims) (h₂ : Φ₂.HasPosDims) :
    (Φ₁.parallel₂ Φ₂ h).paramCount ≤ (Φ₁.paramCount + Φ₂.paramCount) ^ 2 := by
  rw [paramCount_def, Φ₁.paramCount_def, Φ₂.paramCount_def, actParamCount_parallel₂]
  have haff : (Φ₁.parallel₂ Φ₂ h).affineParamCount ≤
      (Φ₁.affineParamCount + Φ₂.affineParamCount) ^ 2 := by
    simpa [parallel₂, affineParamCount_def] using
      affineParamCount_parallel₂_chain_le Φ₁.chain Φ₂.chain
        (by simpa [length_def] using h) ((Φ₁.hasPosDims_def).mp h₁) ((Φ₂.hasPosDims_def).mp h₂)
  have hc1 : Φ₁.actParamCount ≤ Φ₁.actParamCount ^ 2 := Nat.le_self_pow (by decide) _
  have hc2 : Φ₂.actParamCount ≤ Φ₂.actParamCount ^ 2 := Nat.le_self_pow (by decide) _
  have hsq : (Φ₁.parallel₂ Φ₂ h).affineParamCount + (Φ₁.actParamCount + Φ₂.actParamCount) ≤
      (Φ₁.affineParamCount + Φ₂.affineParamCount) ^ 2 +
        (Φ₁.actParamCount + Φ₂.actParamCount) ^ 2 :=
    le_trans (Nat.add_le_add haff (add_le_add hc1 hc2))
      (Nat.add_le_add_left (add_sq_le_sq_add _ _) _)
  refine le_trans hsq (le_trans (add_sq_le_sq_add _ _) ?_)
  rw [show Φ₁.affineParamCount + Φ₂.affineParamCount + (Φ₁.actParamCount + Φ₂.actParamCount) =
    Φ₁.affineParamCount + Φ₁.actParamCount + (Φ₂.affineParamCount + Φ₂.actParamCount) by omega]

@[simp, grind =] theorem realize_parallel₂ (Φ₁ Φ₂ : RationalANN) (h : Φ₁.length = Φ₂.length)
    (x₁ : Fin Φ₁.inDim → ℝ) (x₂ : Fin Φ₂.inDim → ℝ) :
    (Φ₁.parallel₂ Φ₂ h).realize (Fin.append x₁ x₂) =
      Fin.append (Φ₁.realize x₁) (Φ₂.realize x₂) := by simp [parallel₂, realize_def]

@[simp, grind =] theorem wellDefinedAt_parallel₂ (Φ₁ Φ₂ : RationalANN)
    (h : Φ₁.length = Φ₂.length) (x₁ : Fin Φ₁.inDim → ℝ) (x₂ : Fin Φ₂.inDim → ℝ) :
    (Φ₁.parallel₂ Φ₂ h).WellDefinedAt (Fin.append x₁ x₂) ↔
      Φ₁.WellDefinedAt x₁ ∧ Φ₂.WellDefinedAt x₂ := by simp [parallel₂, wellDefinedAt_def]

theorem wellDefinedOn_parallel₂ {Φ₁ Φ₂ : RationalANN} (h : Φ₁.length = Φ₂.length)
    {s₁ : Set (Fin Φ₁.inDim → ℝ)} {s₂ : Set (Fin Φ₂.inDim → ℝ)}
    (hw₁ : Φ₁.WellDefinedOn s₁) (hw₂ : Φ₂.WellDefinedOn s₂) :
    (Φ₁.parallel₂ Φ₂ h).WellDefinedOn
      {x | (fun i ↦ x (Fin.castAdd Φ₂.inDim i)) ∈ s₁ ∧
        (fun i ↦ x (Fin.natAdd Φ₁.inDim i)) ∈ s₂} := by
  rw [wellDefinedOn_def]; rintro x ⟨hx₁, hx₂⟩
  have happ : Fin.append (fun i ↦ x (Fin.castAdd Φ₂.inDim i))
      (fun i ↦ x (Fin.natAdd Φ₁.inDim i)) = x := by
    ext i; induction i using Fin.addCases <;> simp
  have hw := (wellDefinedAt_parallel₂ Φ₁ Φ₂ h
    (fun i ↦ x (Fin.castAdd Φ₂.inDim i)) (fun i ↦ x (Fin.natAdd Φ₁.inDim i))).mpr
    ⟨(Φ₁.wellDefinedOn_def _).mp hw₁ _ hx₁, (Φ₂.wellDefinedOn_def _).mp hw₂ _ hx₂⟩
  rwa [happ] at hw

/-! #### Finite-Family Synchronous Parallelization (`parallelize`) -/

/-- Chain-length helper for equal-depth finite-family parallelization. -/
lemma length_chain_eq_pred_succ {L : ℕ} (Φ : RationalANN) (hL : Φ.length = L) :
    Φ.chain.length = (L - 1) + 1 := by
  have h1 := Φ.one_le_length; rw [Φ.length_def] at hL h1; rw [← hL]; omega

/-- Finite-family `n`-fold synchronous block-diagonal parallelization of equal-depth
`RationalANN`s. -/
@[expose] def parallelize {n : ℕ} (L : ℕ) (Φ : Fin n → RationalANN)
    (hL : ∀ k, (Φ k).length = L) : RationalANN :=
  ⟨∑ k : Fin n, (Φ k).inDim, ∑ k : Fin n, (Φ k).outDim,
    RationalANNChain.parallelize (L - 1) (fun k ↦ (Φ k).chain)
      (fun k ↦ length_chain_eq_pred_succ (Φ k) (hL k))⟩

@[simp, grind =] lemma inDim_parallelize {n : ℕ} (L : ℕ) (Φ : Fin n → RationalANN)
    (hL : ∀ k, (Φ k).length = L) : (parallelize L Φ hL).inDim = ∑ k : Fin n, (Φ k).inDim := rfl

@[simp, grind =] lemma outDim_parallelize {n : ℕ} (L : ℕ) (Φ : Fin n → RationalANN)
    (hL : ∀ k, (Φ k).length = L) :
    (parallelize L Φ hL).outDim = ∑ k : Fin n, (Φ k).outDim := rfl

@[simp, grind =] lemma length_parallelize {n : ℕ} {L : ℕ} (hpos : 1 ≤ L)
    (Φ : Fin n → RationalANN) (hL : ∀ k, (Φ k).length = L) :
    (parallelize L Φ hL).length = L := by
  simp only [parallelize, length_mk, RationalANNChain.length_parallelize]; omega

@[simp, grind =] lemma hiddenLength_parallelize {n : ℕ} {L : ℕ} (hpos : 1 ≤ L)
    (Φ : Fin n → RationalANN) (hL : ∀ k, (Φ k).length = L) :
    (parallelize L Φ hL).hiddenLength = L - 1 := by
  rw [hiddenLength_def, length_parallelize hpos Φ hL]

@[simp, grind =] lemma dimAt_parallelize {n : ℕ} (L : ℕ) (Φ : Fin n → RationalANN)
    (hL : ∀ k, (Φ k).length = L) (i : ℕ) :
    (parallelize L Φ hL).dimAt i = ∑ k : Fin n, (Φ k).dimAt i := by
  simp [parallelize, dimAt_def]

theorem maxHiddenWidth_parallelize_le {n : ℕ} {L : ℕ} (hpos : 1 ≤ L)
    (Φ : Fin n → RationalANN) (hL : ∀ k, (Φ k).length = L) :
    (parallelize L Φ hL).maxHiddenWidth ≤ ∑ k : Fin n, (Φ k).maxHiddenWidth := by
  rw [maxHiddenWidth_le_iff]; intro i hi₁ hi₂
  rw [length_parallelize hpos Φ hL] at hi₂; rw [dimAt_parallelize]
  exact Finset.sum_le_sum fun k _ ↦ (Φ k).dimAt_le_maxHiddenWidth hi₁ (by rw [hL k]; exact hi₂)

theorem hasPosDims_parallelize {n : ℕ} (hn : 0 < n) {L : ℕ} (Φ : Fin n → RationalANN)
    (hL : ∀ k, (Φ k).length = L) (hpos : ∀ k, (Φ k).HasPosDims) :
    (parallelize L Φ hL).HasPosDims := by
  have k₀ : Fin n := ⟨0, hn⟩; have hL1 : 1 ≤ L := hL k₀ ▸ (Φ k₀).one_le_length
  rw [hasPosDims_iff]; intro i hi; rw [length_parallelize hL1] at hi; rw [dimAt_parallelize]
  exact lt_of_lt_of_le (((Φ k₀).hasPosDims_iff.mp (hpos k₀)) i (by rw [hL k₀]; exact hi))
    (Finset.single_le_sum (f := fun k ↦ (Φ k).dimAt i) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ k₀))

@[simp, grind =] lemma maxNumDeg_parallelize {n : ℕ} (L : ℕ) (Φ : Fin n → RationalANN)
    (hL : ∀ k, (Φ k).length = L) :
    (parallelize L Φ hL).maxNumDeg = Finset.univ.sup fun k : Fin n ↦ (Φ k).maxNumDeg := by
  simp [parallelize, maxNumDeg_def]

@[simp, grind =] lemma maxDenDeg_parallelize {n : ℕ} (L : ℕ) (Φ : Fin n → RationalANN)
    (hL : ∀ k, (Φ k).length = L) :
    (parallelize L Φ hL).maxDenDeg = Finset.univ.sup fun k : Fin n ↦ (Φ k).maxDenDeg := by
  simp [parallelize, maxDenDeg_def]

@[simp, grind =] lemma maxActDeg_parallelize {n : ℕ} (L : ℕ) (Φ : Fin n → RationalANN)
    (hL : ∀ k, (Φ k).length = L) :
    (parallelize L Φ hL).maxActDeg = Finset.univ.sup fun k : Fin n ↦ (Φ k).maxActDeg := by
  rw [maxActDeg_eq_max, maxNumDeg_parallelize, maxDenDeg_parallelize, ← sup_max_finset]
  exact Finset.sup_congr rfl fun k _ ↦ ((Φ k).maxActDeg_eq_max).symm

@[simp, grind =] lemma actParamCount_parallelize {n : ℕ} (L : ℕ) (Φ : Fin n → RationalANN)
    (hL : ∀ k, (Φ k).length = L) :
    (parallelize L Φ hL).actParamCount = ∑ k : Fin n, (Φ k).actParamCount := by
  simp [parallelize, actParamCount_def]

@[simp, grind =] theorem nonzeroAffineParamCount_parallelize {n : ℕ} (L : ℕ)
    (Φ : Fin n → RationalANN) (hL : ∀ k, (Φ k).length = L) :
    (parallelize L Φ hL).nonzeroAffineParamCount =
      ∑ k : Fin n, (Φ k).nonzeroAffineParamCount := by
  simp [parallelize, nonzeroAffineParamCount_def]

@[simp, grind =] theorem nonzeroParamCount_parallelize {n : ℕ} (L : ℕ)
    (Φ : Fin n → RationalANN) (hL : ∀ k, (Φ k).length = L) :
    (parallelize L Φ hL).nonzeroParamCount = ∑ k : Fin n, (Φ k).nonzeroParamCount := by
  simp only [nonzeroParamCount_def, nonzeroAffineParamCount_parallelize,
    actParamCount_parallelize, Finset.sum_add_distrib]

theorem nonzeroParamCount_parallelize_le {n : ℕ} (L : ℕ) (Φ : Fin n → RationalANN)
    (hL : ∀ k, (Φ k).length = L) :
    (parallelize L Φ hL).nonzeroParamCount ≤ ∑ k : Fin n, (Φ k).nonzeroParamCount :=
  (nonzeroParamCount_parallelize L Φ hL).le

@[simp, grind =] theorem realize_parallelize {n : ℕ} (L : ℕ) (Φ : Fin n → RationalANN)
    (hL : ∀ k, (Φ k).length = L) (v : (k : Fin n) → Fin (Φ k).inDim → ℝ) :
    (parallelize L Φ hL).realize (sigmaConcatVec v) =
      sigmaConcatVec (fun k ↦ (Φ k).realize (v k)) := by simp [parallelize, realize_def]

theorem wellDefinedAt_parallelize {n : ℕ} (L : ℕ) (Φ : Fin n → RationalANN)
    (hL : ∀ k, (Φ k).length = L) (v : (k : Fin n) → Fin (Φ k).inDim → ℝ) :
    (parallelize L Φ hL).WellDefinedAt (sigmaConcatVec v) ↔
      ∀ k : Fin n, (Φ k).WellDefinedAt (v k) := by
  simp [parallelize, wellDefinedAt_def, RationalANNChain.wellDefinedAt_parallelize]

theorem wellDefinedOn_parallelize {n : ℕ} (L : ℕ) (Φ : Fin n → RationalANN)
    (hL : ∀ k, (Φ k).length = L) (s : (k : Fin n) → Set (Fin (Φ k).inDim → ℝ))
    (hw : ∀ k : Fin n, (Φ k).WellDefinedOn (s k)) :
    (parallelize L Φ hL).WellDefinedOn
      {x : Fin (∑ k : Fin n, (Φ k).inDim) → ℝ | ∀ k : Fin n, sigmaBlockVec x k ∈ s k} := by
  rw [wellDefinedOn_def]; intro x hx
  rw [← sigmaConcatVec_sigmaBlockVec x, wellDefinedAt_parallelize]
  exact fun k ↦ ((Φ k).wellDefinedOn_def _).mp (hw k) (sigmaBlockVec x k) (hx k)

end RationalANN

end NetworkParallelization

end NeuralNetwork
