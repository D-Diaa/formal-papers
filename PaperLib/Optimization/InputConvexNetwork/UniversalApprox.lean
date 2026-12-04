module

public import PaperLib.Optimization.InputConvexNetwork.Basic

import Mathlib.Analysis.Convex.Approximation
import Mathlib.Analysis.Convex.Continuous

/-!
# Universal Approximation of Continuous Convex Functions by ReLU FICNNs

Reusable optimization and approximation theory for fully input convex neural networks (`Ficnn`),
establishing exact finite max-affine representation, the Chen–Shi–Zhang universal approximation
theorem (and converse convexity/continuity characterization) for scalar and vector-valued continuous
convex maps, and quantitative Jensen sharpness barriers:

1. **Forward continuity and exact max-affine representation**: every `Ficnn` with continuous scalar
   activation is continuous (`Ficnn.continuous_eval`, `Ficnn.continuous_evalScalar`), and any finite
   coordinatewise maximum of affine functions on `Fin nIn → ℝ` is realized identically on all of
   `Fin nIn → ℝ` by an explicit uniform-width-`nOut` ReLU `Ficnn` (`Ficnn.ofMaxAffine`,
   `Ficnn.ofMaxAffineScalar`) with nonnegative inter-layer and output weights (`IsNonnegWeights`).
2. **Strict affine support via epigraph Hahn–Banach separation**: on any closed convex subset
   `K ⊆ Fin nIn → ℝ`, a convex lower-semicontinuous function admits at every `x₀ ∈ K` and `ε > 0`
   a strict affine minorant `x ↦ a ⬝ᵥ x + c < f x` on `K` exceeding `f x₀ - ε / 2` at `x₀`
   (`exists_affine_strict_lt_of_convexOn_closed`, `exists_affine_strict_lt_of_convexOn_compact`).
3. **Scalar and vector-valued universal approximation and characterization**:
   - On compact convex `K`, every continuous convex scalar `f` can be strictly under-approximated
     within `ε` by a width-`1` nonnegative-weight ReLU `Ficnn`
     (`exists_ficnn_width_one_lt_and_abs_sub_lt_of_convexOn_compact`,
     `exists_ficnn_abs_sub_lt_of_convexOn_compact`), and uniform approximability by
     nonnegative-weight ReLU `Ficnn`s holds if and only if `ConvexOn ℝ K f ∧ ContinuousOn f K`
     (`forall_exists_ficnn_abs_sub_lt_iff`).
   - Every globally convex `f` on `Fin nIn → ℝ` is automatically continuous and uniformly
     approximable on any arbitrary (not necessarily convex) compact set `K`
     (`exists_ficnn_abs_sub_lt_of_convexOn_univ_compact`).
   - Vector-valued maps with convex coordinates admit simultaneous coordinatewise, `ℓ^∞`, and
     Euclidean `ℓ²` uniform approximation by a single uniform-width-`nOut` nonnegative-weight ReLU
     `Ficnn` (`exists_ficnn_eval_norm_sub_lt_of_convexOn_compact`,
     `exists_ficnn_eval_norm_sub_lt_of_convexOn_univ_compact`).
4. **Quantitative Jensen sharpness and concrete witnesses**: general three-point and supremum
   Jensen defect lower bounds (`le_max_abs_sub_of_convexOn`, `exists_mem_le_abs_sub_of_convexOn`,
   `le_sup_abs_sub_of_convexOn`), the sharp minimax `1 / 2` approximation barrier for
   `x ↦ -(x 0) ^ 2` on `[-1, 1]` (`exists_mem_half_le_abs_evalScalar_sub_neg_sq`,
   `not_exists_ficnn_approx_neg_sq`, `exists_ficnn_abs_sub_neg_sq_le_half`), and an exact global
   width-`1` ReLU `Ficnn` representation of the `ℓ¹` norm on `ℝ²`
   (`exists_ficnn_exact_l1_norm_fin2`).

## Main declarations

- **Forward continuity and exact max-affine `Ficnn` construction**:
  `Optimization.Ficnn.continuous_evalHidden`, `Optimization.Ficnn.continuous_eval`,
  `Optimization.Ficnn.continuous_evalScalar`, `Optimization.Ficnn.continuous_eval_relu`,
  `Optimization.Ficnn.continuous_evalScalar_relu`, `Optimization.relu_sub_add_eq_max`,
  `Optimization.maxAffineHiddenDepth`, `Optimization.Ficnn.ofMaxAffine`,
  `Optimization.Ficnn.isNonnegWeights_ofMaxAffine`,
  `Optimization.Ficnn.totalHiddenNeurons_ofMaxAffine`, `Optimization.Ficnn.eval_ofMaxAffine_relu`,
  `Optimization.Ficnn.ofMaxAffineScalar`, `Optimization.Ficnn.isNonnegWeights_ofMaxAffineScalar`,
  `Optimization.Ficnn.totalHiddenNeurons_ofMaxAffineScalar`,
  `Optimization.Ficnn.evalScalar_ofMaxAffineScalar_relu`,
  `Optimization.exists_ficnn_eval_eq_finset_sup_affine`,
  `Optimization.exists_ficnn_evalScalar_eq_finset_sup_affine`.
- **Epigraph separation and universal approximation**:
  `Optimization.exists_affine_strict_lt_of_convexOn_closed`,
  `Optimization.exists_affine_strict_lt_of_convexOn_compact`,
  `Optimization.exists_ficnn_width_one_lt_and_abs_sub_lt_of_convexOn_compact`,
  `Optimization.exists_ficnn_abs_sub_lt_of_convexOn_compact`,
  `Optimization.convexOn_and_continuousOn_of_forall_exists_ficnn`,
  `Optimization.forall_exists_ficnn_abs_sub_lt_iff`,
  `Optimization.exists_ficnn_abs_sub_lt_of_convexOn_univ_compact`,
  `Optimization.exists_ficnn_eval_norm_sub_lt_of_convexOn_compact`,
  `Optimization.exists_ficnn_eval_norm_sub_lt_of_convexOn_univ_compact`.
- **Quantitative Jensen lower bounds and sharpness witnesses**:
  `Optimization.le_max_abs_sub_of_convexOn`, `Optimization.exists_mem_le_abs_sub_of_convexOn`,
  `Optimization.le_sup_abs_sub_of_convexOn`,
  `Optimization.exists_mem_half_le_abs_evalScalar_sub_neg_sq`,
  `Optimization.not_exists_ficnn_approx_neg_sq`,
  `Optimization.exists_ficnn_abs_sub_neg_sq_le_half`,
  `Optimization.exists_ficnn_exact_l1_norm_fin2`.
-/

@[expose] public section

open Matrix

namespace Optimization

/-! ### 1. Forward Continuity and Exact Max-Affine Representation by ReLU `Ficnn`s -/

section ContinuityAndMaxAffine

private lemma continuous_mulVec_coord {m n X : Type*} [TopologicalSpace X] [Fintype n]
    (W : Matrix m n ℝ) {g : X → n → ℝ} (hg : ∀ j, Continuous (fun x ↦ g x j)) (i : m) :
    Continuous (fun x ↦ (W *ᵥ g x) i) := by
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

namespace Ficnn

section Continuity

variable {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}

/-- Every hidden neuron `x ↦ net.evalHidden σ x l i` of a `Ficnn` with continuous activation `σ`
is continuous on `Fin nIn → ℝ` (requiring no weight sign restrictions). -/
theorem continuous_evalHidden (net : Ficnn nIn nOut width) {σ : ℝ → ℝ} (hσ : Continuous σ)
    (l : Fin (k + 1)) (i : Fin (width l)) :
    Continuous (fun x ↦ net.evalHidden σ x l i) := by
  induction l using Fin.induction with
  | zero =>
    simp only [evalHidden_zero, Pi.add_apply]
    exact hσ.comp
      ((continuous_mulVec_coord net.firstSkip (fun r ↦ continuous_apply r) i).add continuous_const)
  | succ l ih =>
    simp only [evalHidden_succ, Pi.add_apply]
    exact hσ.comp
      (((continuous_mulVec_coord (net.interWeight l) ih i).add
        (continuous_mulVec_coord (net.interSkip l) (fun r ↦ continuous_apply r) i)).add
        continuous_const)

/-- The vector forward map `net.eval σ` of any `Ficnn` with continuous activation `σ` is continuous
on `Fin nIn → ℝ`. -/
theorem continuous_eval (net : Ficnn nIn nOut width) {σ : ℝ → ℝ} (hσ : Continuous σ) :
    Continuous (net.eval σ) :=
  continuous_pi fun j ↦ by
    simp only [eval_apply, Pi.add_apply]
    exact ((continuous_mulVec_coord net.outWeight
        (net.continuous_evalHidden hσ (Fin.last k)) j).add
      (continuous_mulVec_coord net.outSkip (fun r ↦ continuous_apply r) j)).add continuous_const

/-- The scalar forward map `net.evalScalar σ` of any single-output `Ficnn` with continuous
activation `σ` is continuous on `Fin nIn → ℝ`. -/
theorem continuous_evalScalar (net : Ficnn nIn 1 width) {σ : ℝ → ℝ} (hσ : Continuous σ) :
    Continuous (net.evalScalar σ) :=
  (continuous_apply 0).comp (net.continuous_eval hσ)

/-- The ReLU forward map `net.eval Real.relu` of any `Ficnn` is continuous on `Fin nIn → ℝ`. -/
theorem continuous_eval_relu (net : Ficnn nIn nOut width) :
    Continuous (net.eval Real.relu) :=
  net.continuous_eval Real.continuous_relu

/-- The scalar ReLU forward map `net.evalScalar Real.relu` of any single-output `Ficnn` is
continuous on `Fin nIn → ℝ`. -/
theorem continuous_evalScalar_relu (net : Ficnn nIn 1 width) :
    Continuous (net.evalScalar Real.relu) :=
  net.continuous_evalScalar Real.continuous_relu

end Continuity

end Ficnn

/-- Scalar ReLU max identity: `Real.relu (a - b) + b = max a b` for all `a, b : ℝ`. -/
theorem relu_sub_add_eq_max (a b : ℝ) : Real.relu (a - b) + b = max a b := by
  rcases le_total a b with hab | hba
  · rw [Real.relu_of_nonpos (sub_nonpos.mpr hab), zero_add, max_eq_right hab]
  · rw [Real.relu_of_nonneg (sub_nonneg.mpr hba), sub_add_cancel, max_eq_left hba]

/-- Hidden-depth index `d(m)` for representing `m + 1` affine pieces by a `Ficnn`:
`maxAffineHiddenDepth 0 = 0` and `maxAffineHiddenDepth (k + 1) = k`. -/
abbrev maxAffineHiddenDepth : ℕ → ℕ
  | 0 => 0
  | k + 1 => k

theorem maxAffineHiddenDepth_def (m : ℕ) :
    maxAffineHiddenDepth m = match m with | 0 => 0 | k + 1 => k := by
  cases m <;> rfl

theorem maxAffineHiddenDepth_zero : maxAffineHiddenDepth 0 = 0 :=
  rfl

theorem maxAffineHiddenDepth_succ (k : ℕ) : maxAffineHiddenDepth (k + 1) = k :=
  rfl

private lemma mulVec_of_sub_apply {nOut nIn : ℕ}
    (u v : Fin nOut → Fin nIn → ℝ) (x : Fin nIn → ℝ) (j : Fin nOut) :
    (Matrix.of (fun j' i ↦ u j' i - v j' i) *ᵥ x) j =
      dotProduct (u j) x - dotProduct (v j) x := by
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]

private lemma mulVec_of_apply {nOut nIn : ℕ}
    (u : Fin nOut → Fin nIn → ℝ) (x : Fin nIn → ℝ) (j : Fin nOut) :
    (Matrix.of (fun j' i ↦ u j' i) *ᵥ x) j = dotProduct (u j) x :=
  rfl

namespace Ficnn

/-- Explicit uniform-width-`nOut` `Ficnn` of hidden-depth parameter `maxAffineHiddenDepth m`
whose exact ReLU forward pass evaluates at each coordinate `j : Fin nOut` to the finite maximum
`max_{r : Fin (m + 1)} (dotProduct (a j r) x + c j r)`. For `m = 0` it uses zero hidden-to-output
weights and a direct output skip connection; for `m = k + 1` it chains `k + 1` hidden layers of
width `nOut` with identity inter-layer and output weights `1` and skip differences. -/
def ofMaxAffine {nIn nOut : ℕ} :
    (m : ℕ) → (Fin nOut → Fin (m + 1) → Fin nIn → ℝ) → (Fin nOut → Fin (m + 1) → ℝ) →
      Ficnn (k := maxAffineHiddenDepth m) nIn nOut (fun _ ↦ nOut)
  | 0, a, c =>
    { firstSkip := 0
      firstBias := 0
      interWeight := Fin.elim0
      interSkip := Fin.elim0
      interBias := Fin.elim0
      outWeight := 0
      outSkip := Matrix.of fun j i ↦ a j 0 i
      outBias := fun j ↦ c j 0 }
  | k + 1, a, c =>
    { firstSkip := Matrix.of fun j i ↦ a j 0 i - a j (0 : Fin (k + 1)).succ i
      firstBias := fun j ↦ c j 0 - c j (0 : Fin (k + 1)).succ
      interWeight := fun _ ↦ 1
      interSkip := fun l ↦ Matrix.of fun j i ↦ a j l.castSucc.succ i - a j l.succ.succ i
      interBias := fun l j ↦ c j l.castSucc.succ - c j l.succ.succ
      outWeight := 1
      outSkip := Matrix.of fun j i ↦ a j (Fin.last (k + 1)) i
      outBias := fun j ↦ c j (Fin.last (k + 1)) }

theorem ofMaxAffine_def {nIn nOut : ℕ} (m : ℕ)
    (a : Fin nOut → Fin (m + 1) → Fin nIn → ℝ) (c : Fin nOut → Fin (m + 1) → ℝ) :
    ofMaxAffine m a c =
      match m, a, c with
      | 0, a, c =>
        { firstSkip := 0
          firstBias := 0
          interWeight := Fin.elim0
          interSkip := Fin.elim0
          interBias := Fin.elim0
          outWeight := 0
          outSkip := Matrix.of fun j i ↦ a j 0 i
          outBias := fun j ↦ c j 0 }
      | k + 1, a, c =>
        { firstSkip := Matrix.of fun j i ↦ a j 0 i - a j (0 : Fin (k + 1)).succ i
          firstBias := fun j ↦ c j 0 - c j (0 : Fin (k + 1)).succ
          interWeight := fun _ ↦ 1
          interSkip := fun l ↦ Matrix.of fun j i ↦ a j l.castSucc.succ i - a j l.succ.succ i
          interBias := fun l j ↦ c j l.castSucc.succ - c j l.succ.succ
          outWeight := 1
          outSkip := Matrix.of fun j i ↦ a j (Fin.last (k + 1)) i
          outBias := fun j ↦ c j (Fin.last (k + 1)) } := by
  cases m <;> rfl

/-- `Ficnn.ofMaxAffine m a c` has entrywise nonnegative inter-layer and output weights. -/
theorem isNonnegWeights_ofMaxAffine {nIn nOut : ℕ} (m : ℕ)
    (a : Fin nOut → Fin (m + 1) → Fin nIn → ℝ) (c : Fin nOut → Fin (m + 1) → ℝ) :
    (ofMaxAffine m a c).IsNonnegWeights := by
  cases m with
  | zero =>
    exact ⟨fun l ↦ l.elim0, fun _ _ ↦ le_rfl⟩
  | succ k =>
    refine ⟨fun _ i j ↦ ?_, fun i j ↦ ?_⟩ <;>
      simp only [ofMaxAffine, Matrix.one_apply] <;> split_ifs <;> norm_num

/-- Total hidden neuron count of `Ficnn.ofMaxAffine m a c` equals
`(maxAffineHiddenDepth m + 1) * nOut`. -/
@[simp, grind =]
theorem totalHiddenNeurons_ofMaxAffine {nIn nOut : ℕ} (m : ℕ)
    (a : Fin nOut → Fin (m + 1) → Fin nIn → ℝ) (c : Fin nOut → Fin (m + 1) → ℝ) :
    (ofMaxAffine m a c).totalHiddenNeurons = (maxAffineHiddenDepth m + 1) * nOut := by
  simp [totalHiddenNeurons_def]

private lemma evalHidden_ofMaxAffine_succ_add {nIn nOut k : ℕ}
    (a : Fin nOut → Fin (k + 2) → Fin nIn → ℝ) (c : Fin nOut → Fin (k + 2) → ℝ)
    (x : Fin nIn → ℝ) (j : Fin nOut) (p : Fin (k + 1)) :
    let net : Ficnn (k := k) nIn nOut (fun _ ↦ nOut) := ofMaxAffine (k + 1) a c
    net.evalHidden Real.relu x p j + (dotProduct (a j p.succ) x + c j p.succ) =
      (Finset.Iic p.succ).sup' Finset.nonempty_Iic
        (fun r ↦ dotProduct (a j r) x + c j r) := by
  intro net
  let ℓ : Fin (k + 2) → ℝ := fun r ↦ dotProduct (a j r) x + c j r
  change net.evalHidden Real.relu x p j + ℓ p.succ =
    (Finset.Iic p.succ).sup' Finset.nonempty_Iic ℓ
  induction p using Fin.induction with
  | zero =>
    rw [net.evalHidden_zero]
    simp only [net, ofMaxAffine, Pi.add_apply]
    rw [mulVec_of_sub_apply (fun j' ↦ a j' 0) (fun j' ↦ a j' (0 : Fin (k + 1)).succ) x j]
    have hpre : dotProduct (a j 0) x - dotProduct (a j (0 : Fin (k + 1)).succ) x +
        (c j 0 - c j (0 : Fin (k + 1)).succ) = ℓ 0 - ℓ (0 : Fin (k + 1)).succ := by
      dsimp only [ℓ]; ring
    rw [hpre, relu_sub_add_eq_max]
    refine le_antisymm ?_ ?_
    · exact max_le
        (Finset.le_sup' ℓ (Finset.mem_Iic.mpr (Fin.zero_le _)))
        (Finset.le_sup' ℓ (Finset.mem_Iic.mpr le_rfl))
    · refine (Finset.sup'_le_iff Finset.nonempty_Iic ℓ).mpr fun r hr ↦ ?_
      rw [Finset.mem_Iic, Fin.le_def, Fin.val_succ, Fin.val_zero] at hr
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with hr0 | hr1
      · rw [show r = 0 from Fin.ext hr0]; exact le_max_left _ _
      · rw [show r = (0 : Fin (k + 1)).succ from Fin.ext hr1]; exact le_max_right _ _
  | succ l ih =>
    rw [net.evalHidden_succ]
    have hW : net.interWeight l = 1 := rfl
    have hS : net.interSkip l =
        Matrix.of (fun j' i ↦ a j' l.castSucc.succ i - a j' l.succ.succ i) := rfl
    have hb : net.interBias l = fun j' ↦ c j' l.castSucc.succ - c j' l.succ.succ := rfl
    simp only [hW, hS, hb, Matrix.one_mulVec, Pi.add_apply]
    rw [mulVec_of_sub_apply (fun j' ↦ a j' l.castSucc.succ) (fun j' ↦ a j' l.succ.succ) x j]
    have hpre : net.evalHidden Real.relu x l.castSucc j +
          (dotProduct (a j l.castSucc.succ) x - dotProduct (a j l.succ.succ) x) +
          (c j l.castSucc.succ - c j l.succ.succ) =
        (net.evalHidden Real.relu x l.castSucc j + ℓ l.castSucc.succ) - ℓ l.succ.succ := by
      dsimp only [ℓ]; ring
    rw [hpre, ih, relu_sub_add_eq_max]
    refine le_antisymm ?_ ?_
    · refine max_le ?_ (Finset.le_sup' ℓ (Finset.mem_Iic.mpr le_rfl))
      refine (Finset.sup'_le_iff Finset.nonempty_Iic ℓ).mpr fun r hr ↦ ?_
      exact Finset.le_sup' ℓ (Finset.mem_Iic.mpr
        ((Finset.mem_Iic.mp hr).trans (Fin.succ_le_succ_iff.mpr l.castSucc_le_succ)))
    · refine (Finset.sup'_le_iff Finset.nonempty_Iic ℓ).mpr fun r hr ↦ ?_
      rw [Finset.mem_Iic] at hr
      rcases eq_or_lt_of_le hr with rfl | hlt
      · exact le_max_right _ _
      · have hr' : r ≤ l.castSucc.succ := by
          rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
          rw [Fin.lt_def, Fin.val_succ, Fin.val_succ] at hlt
          omega
        exact (Finset.le_sup' ℓ (Finset.mem_Iic.mpr hr')).trans (le_max_left _ _)

/-- Exact representation of any finite coordinatewise maximum of affine functions by the ReLU
forward pass of `Ficnn.ofMaxAffine`. -/
theorem eval_ofMaxAffine_relu {nIn nOut : ℕ} (m : ℕ)
    (a : Fin nOut → Fin (m + 1) → Fin nIn → ℝ) (c : Fin nOut → Fin (m + 1) → ℝ)
    (x : Fin nIn → ℝ) (j : Fin nOut) :
    (ofMaxAffine m a c).eval Real.relu x j =
      Finset.univ.sup' Finset.univ_nonempty (fun r ↦ dotProduct (a j r) x + c j r) := by
  cases m with
  | zero =>
    let net : Ficnn (k := 0) nIn nOut (fun _ ↦ nOut) := ofMaxAffine 0 a c
    change net.eval Real.relu x j = _
    rw [net.eval_apply]
    simp only [net, ofMaxAffine, Matrix.zero_mulVec, zero_add, Pi.add_apply]
    rw [mulVec_of_apply (fun j' ↦ a j' 0) x j]
    have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by
      ext r; simp [Fin.eq_zero r]
    simp only [huniv, Finset.sup'_singleton]
  | succ k =>
    let net : Ficnn (k := k) nIn nOut (fun _ ↦ nOut) := ofMaxAffine (k + 1) a c
    change net.eval Real.relu x j = _
    have hlast : net.evalHidden Real.relu x (Fin.last k) j +
        (dotProduct (a j (Fin.last (k + 1))) x + c j (Fin.last (k + 1))) =
        (Finset.Iic (Fin.last (k + 1))).sup' Finset.nonempty_Iic
          (fun r ↦ dotProduct (a j r) x + c j r) := by
      simpa only [Fin.succ_last] using evalHidden_ofMaxAffine_succ_add a c x j (Fin.last k)
    have hIic : Finset.Iic (Fin.last (k + 1)) = Finset.univ := by
      ext r; simp [Fin.le_last]
    rw [net.eval_apply]
    have hWo : net.outWeight = 1 := rfl
    have hSo : net.outSkip = Matrix.of (fun j' i ↦ a j' (Fin.last (k + 1)) i) := rfl
    have hbo : net.outBias = fun j' ↦ c j' (Fin.last (k + 1)) := rfl
    simp only [hWo, hSo, hbo, Matrix.one_mulVec, Pi.add_apply]
    rw [mulVec_of_apply (fun j' ↦ a j' (Fin.last (k + 1))) x j, add_assoc, hlast]
    congr 1

/-- Explicit width-`1` single-output `Ficnn` whose scalar ReLU evaluation equals the finite
maximum `max_{r : Fin (m + 1)} (dotProduct (a r) x + c r)` everywhere on `Fin nIn → ℝ`. -/
def ofMaxAffineScalar {nIn : ℕ} (m : ℕ)
    (a : Fin (m + 1) → Fin nIn → ℝ) (c : Fin (m + 1) → ℝ) :
    Ficnn (k := maxAffineHiddenDepth m) nIn 1 (fun _ ↦ 1) :=
  ofMaxAffine m (fun _ ↦ a) (fun _ ↦ c)

theorem ofMaxAffineScalar_def {nIn : ℕ} (m : ℕ)
    (a : Fin (m + 1) → Fin nIn → ℝ) (c : Fin (m + 1) → ℝ) :
    ofMaxAffineScalar m a c = ofMaxAffine m (fun _ ↦ a) (fun _ ↦ c) :=
  rfl

/-- `Ficnn.ofMaxAffineScalar m a c` has entrywise nonnegative inter-layer and output weights. -/
theorem isNonnegWeights_ofMaxAffineScalar {nIn : ℕ} (m : ℕ)
    (a : Fin (m + 1) → Fin nIn → ℝ) (c : Fin (m + 1) → ℝ) :
    (ofMaxAffineScalar m a c).IsNonnegWeights :=
  isNonnegWeights_ofMaxAffine m (fun _ ↦ a) (fun _ ↦ c)

/-- Total hidden neuron count of `Ficnn.ofMaxAffineScalar m a c` equals
`maxAffineHiddenDepth m + 1`. -/
@[simp, grind =]
theorem totalHiddenNeurons_ofMaxAffineScalar {nIn : ℕ} (m : ℕ)
    (a : Fin (m + 1) → Fin nIn → ℝ) (c : Fin (m + 1) → ℝ) :
    (ofMaxAffineScalar m a c).totalHiddenNeurons = maxAffineHiddenDepth m + 1 := by
  simp [ofMaxAffineScalar_def]

/-- Exact scalar ReLU evaluation of `Ficnn.ofMaxAffineScalar m a c` as the pointwise maximum of the
`m + 1` affine functions `x ↦ dotProduct (a r) x + c r`. -/
@[simp, grind =]
theorem evalScalar_ofMaxAffineScalar_relu {nIn : ℕ} (m : ℕ)
    (a : Fin (m + 1) → Fin nIn → ℝ) (c : Fin (m + 1) → ℝ) (x : Fin nIn → ℝ) :
    (ofMaxAffineScalar m a c).evalScalar Real.relu x =
      Finset.univ.sup' Finset.univ_nonempty (fun r ↦ dotProduct (a r) x + c r) :=
  eval_ofMaxAffine_relu m (fun _ ↦ a) (fun _ ↦ c) x 0

end Ficnn

/-- Any nonempty `Finset`-indexed coordinatewise maximum of affine functions on `Fin nIn → ℝ` is
realized identically by a uniform-width-`nOut` nonnegative-weight ReLU `Ficnn`. -/
theorem exists_ficnn_eval_eq_finset_sup_affine {ι : Type*} {nIn nOut : ℕ}
    {s : Finset ι} (hs : s.Nonempty)
    (a : Fin nOut → ι → Fin nIn → ℝ) (c : Fin nOut → ι → ℝ) :
    ∃ (k : ℕ) (net : Ficnn (k := k) nIn nOut (fun _ ↦ nOut)),
      net.IsNonnegWeights ∧
      ∀ (x : Fin nIn → ℝ) (j : Fin nOut),
        net.eval Real.relu x j = s.sup' hs (fun r ↦ dotProduct (a j r) x + c j r) := by
  classical
  have hcard : 0 < Fintype.card s := Fintype.card_pos_iff.mpr hs.coe_sort
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hcard.ne'
  let e : Fin (m + 1) ≃ s := (Fintype.equivFinOfCardEq hm).symm
  refine ⟨maxAffineHiddenDepth m,
    Ficnn.ofMaxAffine m (fun j r ↦ a j (e r)) (fun j r ↦ c j (e r)),
    Ficnn.isNonnegWeights_ofMaxAffine m _ _, fun x j ↦ ?_⟩
  rw [Ficnn.eval_ofMaxAffine_relu]
  refine le_antisymm ?_ ?_
  · exact (Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun r _ ↦
      Finset.le_sup' (fun q ↦ dotProduct (a j q) x + c j q) (e r).2
  · refine (Finset.sup'_le_iff hs _).mpr fun q hq ↦ ?_
    have hle := Finset.le_sup'
      (fun r : Fin (m + 1) ↦ dotProduct (a j (e r)) x + c j (e r))
      (Finset.mem_univ (e.symm ⟨q, hq⟩))
    simpa only [Equiv.apply_symm_apply] using hle

/-- Any nonempty `Finset`-indexed maximum of scalar affine functions on `Fin nIn → ℝ` is realized
identically by a width-`1` nonnegative-weight ReLU `Ficnn`. -/
theorem exists_ficnn_evalScalar_eq_finset_sup_affine {ι : Type*} {nIn : ℕ}
    {s : Finset ι} (hs : s.Nonempty)
    (a : ι → Fin nIn → ℝ) (c : ι → ℝ) :
    ∃ (k : ℕ) (net : Ficnn (k := k) nIn 1 (fun _ ↦ 1)),
      net.IsNonnegWeights ∧
      ∀ x : Fin nIn → ℝ,
        net.evalScalar Real.relu x = s.sup' hs (fun r ↦ dotProduct (a r) x + c r) := by
  obtain ⟨k, net, hW, heval⟩ :=
    exists_ficnn_eval_eq_finset_sup_affine hs (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ c)
  exact ⟨k, net, hW, fun x ↦ heval x 0⟩

end ContinuityAndMaxAffine

/-! ### 2. Epigraph Hahn–Banach Separation and Universal Approximation -/

section UniversalApproximation

/-- **Strict affine minorant lemma on closed convex sets**: if `K ⊆ Fin nIn → ℝ` is closed and
convex, `f` is convex and lower semicontinuous on `K`, `x₀ ∈ K`, and `0 < ε`, then there exist
`a : Fin nIn → ℝ` and `c : ℝ` such that `dotProduct a x + c < f x` for all `x ∈ K` and
`f x₀ - ε / 2 < dotProduct a x₀ + c`. -/
theorem exists_affine_strict_lt_of_convexOn_closed {nIn : ℕ}
    {K : Set (Fin nIn → ℝ)} {f : (Fin nIn → ℝ) → ℝ} {x₀ : Fin nIn → ℝ} {ε : ℝ}
    (hK : IsClosed K) (hf : ConvexOn ℝ K f) (hlsc : LowerSemicontinuousOn f K)
    (hx₀ : x₀ ∈ K) (hε : 0 < ε) :
    ∃ (a : Fin nIn → ℝ) (c : ℝ),
      (∀ x ∈ K, dotProduct a x + c < f x) ∧ f x₀ - ε / 2 < dotProduct a x₀ + c := by
  obtain ⟨l, c', hle, heq⟩ :=
    hf.exists_affine_le_of_lt (𝕜 := ℝ) hx₀ (by linarith : f x₀ - ε / 4 < f x₀) hK hlsc
  let a : Fin nIn → ℝ := fun i ↦ l (Pi.single i 1)
  have hl_eq : ∀ x : Fin nIn → ℝ, l x = dotProduct a x := fun x ↦ by
    conv_lhs =>
      rw [show x = ∑ i : Fin nIn, x i • Pi.single i (1 : ℝ) by ext j; simp [Pi.single_apply]]
    rw [map_sum]
    simp [a, dotProduct, mul_comm]
  refine ⟨a, c' - ε / 8, fun x hx ↦ ?_, ?_⟩
  · have hx_le : l x + c' ≤ f x := by simpa using hle ⟨x, hx⟩
    rw [← hl_eq x]
    linarith
  · have hx₀_eq : l x₀ + c' = f x₀ - ε / 4 := by simpa using heq
    rw [← hl_eq x₀]
    linarith

/-- **Strict affine minorant lemma on compact convex sets**: if `K ⊆ Fin nIn → ℝ` is compact and
convex, `ConvexOn ℝ K f`, `ContinuousOn f K`, `x₀ ∈ K`, and `0 < ε`, then there exist
`a : Fin nIn → ℝ` and `c : ℝ` such that `dotProduct a x + c < f x` for all `x ∈ K` and
`f x₀ - ε / 2 < dotProduct a x₀ + c`. -/
theorem exists_affine_strict_lt_of_convexOn_compact {nIn : ℕ}
    {K : Set (Fin nIn → ℝ)} {f : (Fin nIn → ℝ) → ℝ} {x₀ : Fin nIn → ℝ} {ε : ℝ}
    (hK : IsCompact K) (hf : ConvexOn ℝ K f) (hcont : ContinuousOn f K)
    (hx₀ : x₀ ∈ K) (hε : 0 < ε) :
    ∃ (a : Fin nIn → ℝ) (c : ℝ),
      (∀ x ∈ K, dotProduct a x + c < f x) ∧ f x₀ - ε / 2 < dotProduct a x₀ + c :=
  exists_affine_strict_lt_of_convexOn_closed hK.isClosed hf hcont.lowerSemicontinuousOn hx₀ hε

private lemma exists_maxAffine_lt_and_abs_sub_lt_of_convexOn_compact {nIn : ℕ}
    {K : Set (Fin nIn → ℝ)} {f : (Fin nIn → ℝ) → ℝ} {ε : ℝ}
    (hK : IsCompact K) (hf : ConvexOn ℝ K f) (hcont : ContinuousOn f K) (hε : 0 < ε) :
    ∃ (m : ℕ) (a : Fin (m + 1) → Fin nIn → ℝ) (c : Fin (m + 1) → ℝ),
      (∀ x ∈ K,
        Finset.univ.sup' Finset.univ_nonempty (fun r ↦ dotProduct (a r) x + c r) < f x) ∧
      (∀ x ∈ K,
        |Finset.univ.sup' Finset.univ_nonempty (fun r ↦ dotProduct (a r) x + c r) - f x| < ε) := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, 0, 0, fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim⟩
  · have hsupp : ∀ y : K, ∃ (a : Fin nIn → ℝ) (c : ℝ),
        (∀ x ∈ K, dotProduct a x + c < f x) ∧ f y.1 - ε / 2 < dotProduct a y.1 + c :=
      fun y ↦ exists_affine_strict_lt_of_convexOn_compact hK hf hcont y.2 hε
    choose a c hac using hsupp
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    have hf_sub : Continuous (K.domRestrict f) :=
      continuousOn_iff_continuous_domRestrict.mp hcont
    let U : K → Set K := fun y ↦ {x : K | f x.1 - (dotProduct (a y) x.1 + c y) < ε}
    have hU_open : ∀ y : K, IsOpen (U y) := fun y ↦ by
      have hlin : Continuous (fun x : K ↦ dotProduct (a y) x.1 + c y) :=
        ((continuous_mulVec_coord (Matrix.of fun _ : Unit ↦ a y)
          (fun i ↦ continuous_apply i) ()).add continuous_const).comp continuous_subtype_val
      exact isOpen_Iio.preimage (hf_sub.sub hlin)
    have hU_cov : (Set.univ : Set K) ⊆ ⋃ y : K, U y := fun x _ ↦
      Set.mem_iUnion.mpr ⟨x, show f x.1 - (dotProduct (a x) x.1 + c x) < ε by linarith [(hac x).2]⟩
    obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cov
    obtain ⟨x₁, hx₁⟩ := hKne
    obtain ⟨y₁, hy₁_mem⟩ := Set.mem_iUnion.mp (hs_cov (Set.mem_univ (⟨x₁, hx₁⟩ : K)))
    obtain ⟨hs_mem, -⟩ := Set.mem_iUnion.mp hy₁_mem
    have hs : s.Nonempty := ⟨y₁, hs_mem⟩
    have hcard : 0 < Fintype.card s := Fintype.card_pos_iff.mpr hs.coe_sort
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hcard.ne'
    let e : Fin (m + 1) ≃ s := (Fintype.equivFinOfCardEq hm).symm
    refine ⟨m, fun r ↦ a (e r).1, fun r ↦ c (e r).1, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · exact (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun r _ ↦ (hac (e r).1).1 x hx
    · have hlt : Finset.univ.sup' Finset.univ_nonempty
          (fun r : Fin (m + 1) ↦ dotProduct (a (e r).1) x + c (e r).1) < f x :=
        (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun r _ ↦ (hac (e r).1).1 x hx
      obtain ⟨y, hy_in⟩ := Set.mem_iUnion.mp (hs_cov (Set.mem_univ (⟨x, hx⟩ : K)))
      obtain ⟨hys, hyU⟩ := Set.mem_iUnion.mp hy_in
      have hgt : f x - ε < Finset.univ.sup' Finset.univ_nonempty
          (fun r : Fin (m + 1) ↦ dotProduct (a (e r).1) x + c (e r).1) := by
        have hle := Finset.le_sup'
          (fun r : Fin (m + 1) ↦ dotProduct (a (e r).1) x + c (e r).1)
          (Finset.mem_univ (e.symm ⟨y, hys⟩))
        simp only [Equiv.apply_symm_apply] at hle
        change f x - (dotProduct (a y) x + c y) < ε at hyU
        linarith
      exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- **Width-`1` universal approximation of continuous convex functions by ReLU `Ficnn`s**
(Chen–Shi–Zhang, 2019): for any compact convex `K ⊆ Fin nIn → ℝ`, `ConvexOn ℝ K f`,
`ContinuousOn f K`, and `0 < ε`, there exist `k : ℕ` and a width-`1` `net : Ficnn nIn 1 (fun _ ↦ 1)`
with `net.IsNonnegWeights` such that `net.evalScalar Real.relu x < f x` and
`|net.evalScalar Real.relu x - f x| < ε` for all `x ∈ K`. -/
theorem exists_ficnn_width_one_lt_and_abs_sub_lt_of_convexOn_compact {nIn : ℕ}
    {K : Set (Fin nIn → ℝ)} {f : (Fin nIn → ℝ) → ℝ} {ε : ℝ}
    (hK : IsCompact K) (hf : ConvexOn ℝ K f) (hcont : ContinuousOn f K) (hε : 0 < ε) :
    ∃ (k : ℕ) (net : Ficnn (k := k) nIn 1 (fun _ ↦ 1)),
      net.IsNonnegWeights ∧
      (∀ x ∈ K, net.evalScalar Real.relu x < f x) ∧
      (∀ x ∈ K, |net.evalScalar Real.relu x - f x| < ε) := by
  obtain ⟨m, a, c, hlt, habs⟩ :=
    exists_maxAffine_lt_and_abs_sub_lt_of_convexOn_compact hK hf hcont hε
  refine ⟨maxAffineHiddenDepth m, Ficnn.ofMaxAffineScalar m a c,
    Ficnn.isNonnegWeights_ofMaxAffineScalar m a c, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · simpa only [Ficnn.evalScalar_ofMaxAffineScalar_relu] using hlt x hx
  · simpa only [Ficnn.evalScalar_ofMaxAffineScalar_relu] using habs x hx

/-- **Scalar universal approximation theorem for ReLU `Ficnn`s on compact convex sets**
(Chen–Shi–Zhang, 2019): for any compact convex `K ⊆ Fin nIn → ℝ`, `ConvexOn ℝ K f`,
`ContinuousOn f K`, and `0 < ε`, there exist `k : ℕ`, `width : Fin (k + 1) → ℕ`, and
`net : Ficnn nIn 1 width` with `net.IsNonnegWeights` satisfying
`|net.evalScalar Real.relu x - f x| < ε` for all `x ∈ K`. -/
theorem exists_ficnn_abs_sub_lt_of_convexOn_compact {nIn : ℕ}
    {K : Set (Fin nIn → ℝ)} {f : (Fin nIn → ℝ) → ℝ} {ε : ℝ}
    (hK : IsCompact K) (hf : ConvexOn ℝ K f) (hcont : ContinuousOn f K) (hε : 0 < ε) :
    ∃ (k : ℕ) (width : Fin (k + 1) → ℕ) (net : Ficnn (k := k) nIn 1 width),
      net.IsNonnegWeights ∧ ∀ x ∈ K, |net.evalScalar Real.relu x - f x| < ε := by
  obtain ⟨k, net, hW, -, habs⟩ :=
    exists_ficnn_width_one_lt_and_abs_sub_lt_of_convexOn_compact hK hf hcont hε
  exact ⟨k, fun _ ↦ 1, net, hW, habs⟩

/-- Converse of FICNN universal approximation: if `K ⊆ Fin nIn → ℝ` is convex and `f` can be
uniformly approximated on `K` to arbitrary accuracy `ε > 0` by nonnegative-weight ReLU `Ficnn`s,
then `ConvexOn ℝ K f` and `ContinuousOn f K`. -/
theorem convexOn_and_continuousOn_of_forall_exists_ficnn {nIn : ℕ}
    {K : Set (Fin nIn → ℝ)} {f : (Fin nIn → ℝ) → ℝ} (hK_conv : Convex ℝ K)
    (happrox : ∀ ε > 0, ∃ (k : ℕ) (width : Fin (k + 1) → ℕ) (net : Ficnn (k := k) nIn 1 width),
      net.IsNonnegWeights ∧ ∀ x ∈ K, |net.evalScalar Real.relu x - f x| < ε) :
    ConvexOn ℝ K f ∧ ContinuousOn f K := by
  refine ⟨⟨hK_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩,
    Metric.continuousOn_iff.mpr fun x hx ε hε ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    simp only [smul_eq_mul] at hnot
    set Δ := f (a • x + b • y) - (a * f x + b * f y)
    have hΔ : 0 < Δ := sub_pos.mpr hnot
    obtain ⟨k, width, net, hW, herr⟩ := happrox (Δ / 2) (half_pos hΔ)
    have hconv := (net.convexOn_evalScalar_relu hW).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp only [smul_eq_mul] at hconv
    have hz_err := (abs_lt.mp (herr (a • x + b • y) (hK_conv hx hy ha hb hab))).1
    have hx_err := (abs_lt.mp (herr x hx)).2
    have hy_err := (abs_lt.mp (herr y hy)).2
    have hax : a * (net.evalScalar Real.relu x - f x) ≤ a * (Δ / 2) :=
      mul_le_mul_of_nonneg_left hx_err.le ha
    have hby : b * (net.evalScalar Real.relu y - f y) ≤ b * (Δ / 2) :=
      mul_le_mul_of_nonneg_left hy_err.le hb
    have hab_half : a * (Δ / 2) + b * (Δ / 2) = Δ / 2 := by rw [← add_mul, hab, one_mul]
    linarith
  · obtain ⟨k, width, net, -, herr⟩ := happrox (ε / 3) (by linarith)
    obtain ⟨δ, hδ, hcont_net⟩ :=
      Metric.continuousAt_iff.mp net.continuous_evalScalar_relu.continuousAt (ε / 3) (by linarith)
    refine ⟨δ, hδ, fun y hy hdist ↦ ?_⟩
    have hy_err := herr y hy
    have hx_err := herr x hx
    have hxy_net := hcont_net hdist
    rw [Real.dist_eq] at hxy_net ⊢
    exact abs_lt.mpr ⟨by linarith [abs_lt.mp hy_err, abs_lt.mp hx_err, abs_lt.mp hxy_net],
      by linarith [abs_lt.mp hy_err, abs_lt.mp hx_err, abs_lt.mp hxy_net]⟩

/-- **Necessary and sufficient universal approximation theorem for ReLU `Ficnn`s**: on a compact
convex set `K ⊆ Fin nIn → ℝ`, a function `f : (Fin nIn → ℝ) → ℝ` is uniformly approximable to
arbitrary accuracy `ε > 0` by nonnegative-weight ReLU `Ficnn`s if and only if `ConvexOn ℝ K f` and
`ContinuousOn f K`. -/
theorem forall_exists_ficnn_abs_sub_lt_iff {nIn : ℕ}
    {K : Set (Fin nIn → ℝ)} {f : (Fin nIn → ℝ) → ℝ} (hK : IsCompact K) (hK_conv : Convex ℝ K) :
    (∀ ε > 0, ∃ (k : ℕ) (width : Fin (k + 1) → ℕ) (net : Ficnn (k := k) nIn 1 width),
      net.IsNonnegWeights ∧ ∀ x ∈ K, |net.evalScalar Real.relu x - f x| < ε) ↔
      ConvexOn ℝ K f ∧ ContinuousOn f K :=
  ⟨convexOn_and_continuousOn_of_forall_exists_ficnn hK_conv,
    fun ⟨hf, hcont⟩ _ hε ↦ exists_ficnn_abs_sub_lt_of_convexOn_compact hK hf hcont hε⟩

/-- **Global-convexity universal approximation on arbitrary compact sets**: if
`f : (Fin nIn → ℝ) → ℝ` satisfies `ConvexOn ℝ Set.univ f` and `K ⊆ Fin nIn → ℝ` is compact (not
necessarily convex), then `f` is automatically continuous and for every `0 < ε` there exist `k`,
`width`, and `net : Ficnn nIn 1 width` with `net.IsNonnegWeights` satisfying
`|net.evalScalar Real.relu x - f x| < ε` for all `x ∈ K`. -/
theorem exists_ficnn_abs_sub_lt_of_convexOn_univ_compact {nIn : ℕ}
    {K : Set (Fin nIn → ℝ)} {f : (Fin nIn → ℝ) → ℝ} {ε : ℝ}
    (hK : IsCompact K) (hf : ConvexOn ℝ Set.univ f) (hε : 0 < ε) :
    ∃ (k : ℕ) (width : Fin (k + 1) → ℕ) (net : Ficnn (k := k) nIn 1 width),
      net.IsNonnegWeights ∧ ∀ x ∈ K, |net.evalScalar Real.relu x - f x| < ε := by
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : Fin nIn → ℝ)
  have hB_comp : IsCompact (Metric.closedBall (0 : Fin nIn → ℝ) R) := isCompact_closedBall 0 R
  have hB_conv : Convex ℝ (Metric.closedBall (0 : Fin nIn → ℝ) R) := convex_closedBall 0 R
  have hf_cont : Continuous f := hf.locallyLipschitz.continuous
  obtain ⟨k, width, net, hW, habs⟩ := exists_ficnn_abs_sub_lt_of_convexOn_compact
    hB_comp (hf.subset (Set.subset_univ _) hB_conv) hf_cont.continuousOn hε
  exact ⟨k, width, net, hW, fun x hx ↦ habs x (hKR hx)⟩

/-- **Vector-valued universal approximation theorem on compact convex sets**: for any compact
convex `K ⊆ Fin nIn → ℝ`, `f : (Fin nIn → ℝ) → (Fin nOut → ℝ)` with every coordinate convex and
continuous on `K`, and `0 < ε`, there exist `k : ℕ`, `width : Fin (k + 1) → ℕ`, and
`net : Ficnn nIn nOut width` with `net.IsNonnegWeights` simultaneously satisfying coordinatewise,
`ℓ^∞`, and Euclidean `ℓ²` uniform error `< ε` across `K`. -/
theorem exists_ficnn_eval_norm_sub_lt_of_convexOn_compact {nIn nOut : ℕ}
    {K : Set (Fin nIn → ℝ)} {f : (Fin nIn → ℝ) → Fin nOut → ℝ} {ε : ℝ}
    (hK : IsCompact K)
    (hf : ∀ j, ConvexOn ℝ K (fun x ↦ f x j))
    (hcont : ∀ j, ContinuousOn (fun x ↦ f x j) K) (hε : 0 < ε) :
    ∃ (k : ℕ) (width : Fin (k + 1) → ℕ) (net : Ficnn (k := k) nIn nOut width),
      net.IsNonnegWeights ∧
      (∀ x ∈ K, ∀ j, |net.eval Real.relu x j - f x j| < ε) ∧
      (∀ x ∈ K, ‖net.eval Real.relu x - f x‖ < ε) ∧
      (∀ x ∈ K, ‖WithLp.toLp 2 (net.eval Real.relu x - f x)‖ < ε) := by
  let δ : ℝ := ε / ((nOut : ℝ) + 1)
  have hdenom : (0 : ℝ) < (nOut : ℝ) + 1 := by positivity
  have hδ_pos : 0 < δ := div_pos hε hdenom
  have hδ_le : δ ≤ ε := div_le_self hε.le (by linarith [Nat.cast_nonneg (α := ℝ) nOut])
  have hcoord : ∀ j : Fin nOut,
      ∃ (m : ℕ) (a : Fin (m + 1) → Fin nIn → ℝ) (c : Fin (m + 1) → ℝ),
        ∀ x ∈ K,
          |Finset.univ.sup' Finset.univ_nonempty (fun r ↦ dotProduct (a r) x + c r) - f x j| < δ :=
    fun j ↦ by
      obtain ⟨m, a, c, -, habs⟩ :=
        exists_maxAffine_lt_and_abs_sub_lt_of_convexOn_compact hK (hf j) (hcont j) hδ_pos
      exact ⟨m, a, c, habs⟩
  choose m a₀ c₀ hm_spec using hcoord
  let M : ℕ := Finset.univ.sup m
  let a : Fin nOut → Fin (M + 1) → Fin nIn → ℝ := fun j r ↦
    if hr : r.val < m j + 1 then a₀ j ⟨r.val, hr⟩ else a₀ j 0
  let c : Fin nOut → Fin (M + 1) → ℝ := fun j r ↦
    if hr : r.val < m j + 1 then c₀ j ⟨r.val, hr⟩ else c₀ j 0
  have hpad : ∀ (x : Fin nIn → ℝ) (j : Fin nOut),
      Finset.univ.sup' Finset.univ_nonempty (fun r : Fin (M + 1) ↦ dotProduct (a j r) x + c j r) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun q : Fin (m j + 1) ↦ dotProduct (a₀ j q) x + c₀ j q) := fun x j ↦ by
    refine le_antisymm ?_ ?_
    · refine (Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun r _ ↦ ?_
      dsimp only [a, c]
      split_ifs with hr
      · exact Finset.le_sup' (fun q ↦ dotProduct (a₀ j q) x + c₀ j q) (Finset.mem_univ ⟨r.val, hr⟩)
      · exact Finset.le_sup' (fun q ↦ dotProduct (a₀ j q) x + c₀ j q) (Finset.mem_univ 0)
    · refine (Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun q _ ↦ ?_
      have hqM : q.val < M + 1 :=
        Nat.lt_of_lt_of_le q.isLt (Nat.add_le_add_right (Finset.le_sup (Finset.mem_univ j)) 1)
      have hle := Finset.le_sup'
        (fun r : Fin (M + 1) ↦ dotProduct (a j r) x + c j r) (Finset.mem_univ ⟨q.val, hqM⟩)
      simpa only [a, c, q.isLt, ↓reduceDIte, Fin.eta] using hle
  let net := Ficnn.ofMaxAffine M a c
  have hpt : ∀ x ∈ K, ∀ j, |net.eval Real.relu x j - f x j| < δ := fun x hx j ↦ by
    rw [Ficnn.eval_ofMaxAffine_relu, hpad x j]
    exact hm_spec j x hx
  refine ⟨maxAffineHiddenDepth M, fun _ ↦ nOut, net, Ficnn.isNonnegWeights_ofMaxAffine M a c,
    fun x hx j ↦ (hpt x hx j).trans_le hδ_le,
    fun x hx ↦ (pi_norm_lt_iff hε).mpr fun j ↦ by
      simpa [Real.norm_eq_abs] using (hpt x hx j).trans_le hδ_le,
    fun x hx ↦ ?_⟩
  have hsq : ‖WithLp.toLp 2 (net.eval Real.relu x - f x)‖ ^ 2 ≤ (nOut : ℝ) * δ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hsum : ∑ j : Fin nOut, ‖(net.eval Real.relu x - f x) j‖ ^ 2 ≤
        ∑ _ : Fin nOut, δ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
      rw [Pi.sub_apply, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hpt x hx j).le 2
    simpa using hsum
  have hstrict : (nOut : ℝ) * δ ^ 2 < ε ^ 2 := by
    have hn : (nOut : ℝ) < ((nOut : ℝ) + 1) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) nOut]
    have hmul : (nOut : ℝ) * δ ^ 2 < ((nOut : ℝ) + 1) ^ 2 * δ ^ 2 :=
      mul_lt_mul_of_pos_right hn (sq_pos_of_pos hδ_pos)
    have heq : ((nOut : ℝ) + 1) ^ 2 * δ ^ 2 = ε ^ 2 := by
      dsimp only [δ]
      field_simp
    linarith
  have hlt_sq : ‖WithLp.toLp 2 (net.eval Real.relu x - f x)‖ ^ 2 < ε ^ 2 :=
    hsq.trans_lt hstrict
  nlinarith [norm_nonneg (WithLp.toLp 2 (net.eval Real.relu x - f x))]

/-- **Vector-valued universal approximation on arbitrary compact sets under global convexity**:
if `K ⊆ Fin nIn → ℝ` is compact (not necessarily convex) and every coordinate of
`f : (Fin nIn → ℝ) → Fin nOut → ℝ` satisfies `ConvexOn ℝ Set.univ (fun x ↦ f x j)`, then for every
`0 < ε` there exist `k`, `width`, and `net : Ficnn nIn nOut width` with `net.IsNonnegWeights`
simultaneously achieving coordinatewise, `ℓ^∞`, and Euclidean `ℓ²` error `< ε` on `K`. -/
theorem exists_ficnn_eval_norm_sub_lt_of_convexOn_univ_compact {nIn nOut : ℕ}
    {K : Set (Fin nIn → ℝ)} {f : (Fin nIn → ℝ) → Fin nOut → ℝ} {ε : ℝ}
    (hK : IsCompact K)
    (hf : ∀ j, ConvexOn ℝ Set.univ (fun x ↦ f x j)) (hε : 0 < ε) :
    ∃ (k : ℕ) (width : Fin (k + 1) → ℕ) (net : Ficnn (k := k) nIn nOut width),
      net.IsNonnegWeights ∧
      (∀ x ∈ K, ∀ j, |net.eval Real.relu x j - f x j| < ε) ∧
      (∀ x ∈ K, ‖net.eval Real.relu x - f x‖ < ε) ∧
      (∀ x ∈ K, ‖WithLp.toLp 2 (net.eval Real.relu x - f x)‖ < ε) := by
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : Fin nIn → ℝ)
  have hB_comp : IsCompact (Metric.closedBall (0 : Fin nIn → ℝ) R) := isCompact_closedBall 0 R
  have hB_conv : Convex ℝ (Metric.closedBall (0 : Fin nIn → ℝ) R) := convex_closedBall 0 R
  obtain ⟨k, width, net, hW, hcoord, hsup, hl2⟩ :=
    exists_ficnn_eval_norm_sub_lt_of_convexOn_compact hB_comp
      (fun j ↦ (hf j).subset (Set.subset_univ _) hB_conv)
      (fun j ↦ (hf j).locallyLipschitz.continuous.continuousOn) hε
  exact ⟨k, width, net, hW, fun x hx ↦ hcoord x (hKR hx),
    fun x hx ↦ hsup x (hKR hx), fun x hx ↦ hl2 x (hKR hx)⟩

end UniversalApproximation

/-! ### 3. Quantitative Jensen Lower Bounds, Minimax Sharpness, and Concrete Witnesses -/

section SharpnessAndWitnesses

/-- **Three-point quantitative Jensen lower bound**: for any convex function `g : E → ℝ` on a
convex set `K`, any `f : E → ℝ`, any `x, y ∈ K`, and any `a, b ≥ 0` with `a + b = 1`, half the
concavity defect `(f (a • x + b • y) - (a * f x + b * f y)) / 2` is bounded above by the maximum
of `|g u - f u|` across `u ∈ {a • x + b • y, x, y}`. -/
theorem le_max_abs_sub_of_convexOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {K : Set E} {g : E → ℝ} (f : E → ℝ) {x y : E} {a b : ℝ}
    (hg : ConvexOn ℝ K g) (hx : x ∈ K) (hy : y ∈ K)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (f (a • x + b • y) - (a * f x + b * f y)) / 2 ≤
      max |g (a • x + b • y) - f (a • x + b • y)| (max |g x - f x| |g y - f y|) := by
  set M := max |g (a • x + b • y) - f (a • x + b • y)| (max |g x - f x| |g y - f y|)
  have hconv := hg.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hconv
  have hz : f (a • x + b • y) - g (a • x + b • y) ≤ M :=
    (neg_le_abs (g (a • x + b • y) - f (a • x + b • y))).trans' (by linarith) |>.trans
      (le_max_left _ _)
  have hxM : g x - f x ≤ M :=
    (le_abs_self _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hyM : g y - f y ≤ M :=
    (le_abs_self _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hax : a * (g x - f x) ≤ a * M := mul_le_mul_of_nonneg_left hxM ha
  have hby : b * (g y - f y) ≤ b * M := mul_le_mul_of_nonneg_left hyM hb
  have habM : a * M + b * M = M := by rw [← add_mul, hab, one_mul]
  linarith

/-- **Pointwise Jensen lower bound**: for any convex function `g : E → ℝ` on `K`, any `f : E → ℝ`,
`x, y ∈ K`, and `a, b ≥ 0` with `a + b = 1`, there exists `u ∈ K` satisfying
`(f (a • x + b • y) - (a * f x + b * f y)) / 2 ≤ |g u - f u|`. -/
theorem exists_mem_le_abs_sub_of_convexOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {K : Set E} {g : E → ℝ} (f : E → ℝ) {x y : E} {a b : ℝ}
    (hg : ConvexOn ℝ K g) (hx : x ∈ K) (hy : y ∈ K)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∃ u ∈ K, (f (a • x + b • y) - (a * f x + b * f y)) / 2 ≤ |g u - f u| := by
  have hle := le_max_abs_sub_of_convexOn f hg hx hy ha hb hab
  rcases max_choice |g (a • x + b • y) - f (a • x + b • y)|
      (max |g x - f x| |g y - f y|) with hz | hxy
  · exact ⟨a • x + b • y, hg.1 hx hy ha hb hab, hz ▸ hle⟩
  · rw [hxy] at hle
    rcases max_choice |g x - f x| |g y - f y| with hx' | hy'
    · exact ⟨x, hx, hx' ▸ hle⟩
    · exact ⟨y, hy, hy' ▸ hle⟩

/-- **Supremum Jensen lower bound**: for any convex function `g : E → ℝ` on `K`, any `f : E → ℝ`,
`x, y ∈ K`, and `a, b ≥ 0` with `a + b = 1`, if `{|g u - f u| : u ∈ K}` is bounded above, then
`(f (a • x + b • y) - (a * f x + b * f y)) / 2 ≤ sSup ((fun u ↦ |g u - f u|) '' K)`. -/
theorem le_sup_abs_sub_of_convexOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {K : Set E} {g : E → ℝ} (f : E → ℝ) {x y : E} {a b : ℝ}
    (hg : ConvexOn ℝ K g) (hx : x ∈ K) (hy : y ∈ K)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hbdd : BddAbove ((fun u ↦ |g u - f u|) '' K)) :
    (f (a • x + b • y) - (a * f x + b * f y)) / 2 ≤ sSup ((fun u ↦ |g u - f u|) '' K) := by
  obtain ⟨u, huK, hle⟩ := exists_mem_le_abs_sub_of_convexOn f hg hx hy ha hb hab
  exact hle.trans (le_csSup hbdd ⟨u, huK, rfl⟩)

/-- **Uniform `1 / 2` error lower bound for `f(x) = -(x 0)^2` on `[-1, 1]`**: for every depth `k`,
every width profile `width`, and every `net : Ficnn 1 1 width` with `net.IsNonnegWeights`, there
exists `x ∈ {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (-1) 1}` such that
`1 / 2 ≤ |net.evalScalar Real.relu x - (-(x 0) ^ 2)|`. -/
theorem exists_mem_half_le_abs_evalScalar_sub_neg_sq {k : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Ficnn (k := k) 1 1 width) (hW : net.IsNonnegWeights) :
    ∃ x ∈ {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (-1 : ℝ) 1},
      (1 / 2 : ℝ) ≤ |net.evalScalar Real.relu x - (-(x 0) ^ 2)| := by
  let K : Set (Fin 1 → ℝ) := {x | x 0 ∈ Set.Icc (-1 : ℝ) 1}
  have hK_conv : Convex ℝ K := fun x hx y hy a b ha hb hab ↦
    convex_Icc (-1 : ℝ) 1 hx hy ha hb hab
  let xL : Fin 1 → ℝ := fun _ ↦ -1
  let xR : Fin 1 → ℝ := fun _ ↦ 1
  have hxL : xL ∈ K := by simp [K, xL]
  have hxR : xR ∈ K := by simp [K, xR]
  obtain ⟨u, huK, hle⟩ := exists_mem_le_abs_sub_of_convexOn
    (fun x : Fin 1 → ℝ ↦ -(x 0) ^ 2)
    ((net.convexOn_evalScalar_relu hW).subset (Set.subset_univ K) hK_conv)
    hxL hxR (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  refine ⟨u, huK, ?_⟩
  have hmid : (((1 / 2 : ℝ) • xL + (1 / 2 : ℝ) • xR) 0) = 0 := by simp [xL, xR]
  simp only [hmid, xL, xR] at hle
  linarith

/-- **Sharpness counterexample to FICNN universal approximation without convexity**: no
nonnegative-weight ReLU `Ficnn` of any depth or width approximates the smooth concave function
`x ↦ -(x 0) ^ 2` uniformly within `< 1 / 2` on `{x : Fin 1 → ℝ | x 0 ∈ Set.Icc (-1) 1}`. -/
theorem not_exists_ficnn_approx_neg_sq :
    ¬ ∃ (k : ℕ) (width : Fin (k + 1) → ℕ) (net : Ficnn (k := k) 1 1 width),
      net.IsNonnegWeights ∧
      ∀ x ∈ {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (-1 : ℝ) 1},
        |net.evalScalar Real.relu x - (-(x 0) ^ 2)| < 1 / 2 := by
  rintro ⟨k, width, net, hW, hlt⟩
  obtain ⟨x, hxK, hge⟩ := exists_mem_half_le_abs_evalScalar_sub_neg_sq net hW
  exact (hlt x hxK).not_ge hge

/-- **Minimax optimality of the `1 / 2` barrier on `[-1, 1]`**: the constant `-1 / 2`
nonnegative-weight ReLU `Ficnn` attains uniform error `≤ 1 / 2` for `x ↦ -(x 0) ^ 2` across
`{x : Fin 1 → ℝ | x 0 ∈ Set.Icc (-1) 1}`. -/
theorem exists_ficnn_abs_sub_neg_sq_le_half :
    ∃ net : Ficnn (k := 0) 1 1 (fun _ ↦ 1),
      net.IsNonnegWeights ∧
      ∀ x ∈ {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (-1 : ℝ) 1},
        |net.evalScalar Real.relu x - (-(x 0) ^ 2)| ≤ 1 / 2 := by
  refine ⟨Ficnn.ofMaxAffineScalar 0 0 (fun _ ↦ -1 / 2),
    Ficnn.isNonnegWeights_ofMaxAffineScalar 0 0 (fun _ ↦ -1 / 2), fun x hx ↦ ?_⟩
  have hev := Ficnn.evalScalar_ofMaxAffineScalar_relu 0 (0 : Fin 1 → Fin 1 → ℝ)
    (fun _ : Fin 1 ↦ (-1 / 2 : ℝ)) x
  change (Ficnn.ofMaxAffineScalar 0 0 (fun _ ↦ -1 / 2) :
      Ficnn (k := 0) 1 1 (fun _ ↦ 1)).evalScalar Real.relu x = _ at hev
  rw [hev]
  have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by ext r; simp [Fin.eq_zero r]
  simp only [huniv, Finset.sup'_singleton, Pi.zero_apply, zero_dotProduct, zero_add]
  have hsq_nonneg : 0 ≤ (x 0) ^ 2 := sq_nonneg (x 0)
  have hsq_le_one : (x 0) ^ 2 ≤ 1 := by
    nlinarith [hx.1, hx.2]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Exact `ℝ²` `ℓ¹`-norm witness**: there exists an explicit width-`1`, 3-hidden-layer
nonnegative-weight ReLU `Ficnn` (`k = 2`, `totalHiddenNeurons = 3`) whose scalar output equals
`|x 0| + |x 1|` identically for all `x : Fin 2 → ℝ`. -/
theorem exists_ficnn_exact_l1_norm_fin2 :
    ∃ net : Ficnn (k := 2) 2 1 (fun _ ↦ 1),
      net.IsNonnegWeights ∧
      net.totalHiddenNeurons = 3 ∧
      ∀ x : Fin 2 → ℝ, net.evalScalar Real.relu x = |x 0| + |x 1| := by
  let a : Fin 4 → Fin 2 → ℝ
    | 0 => ![1, 1]
    | 1 => ![1, -1]
    | 2 => ![-1, 1]
    | 3 => ![-1, -1]
  refine ⟨Ficnn.ofMaxAffineScalar 3 a 0, Ficnn.isNonnegWeights_ofMaxAffineScalar 3 a 0,
    Ficnn.totalHiddenNeurons_ofMaxAffineScalar 3 a 0, fun x ↦ ?_⟩
  have hev := Ficnn.evalScalar_ofMaxAffineScalar_relu 3 a 0 x
  change (Ficnn.ofMaxAffineScalar 3 a 0 :
      Ficnn (k := 2) 2 1 (fun _ ↦ 1)).evalScalar Real.relu x = _ at hev
  rw [hev]
  let g : Fin 4 → ℝ := fun r ↦ dotProduct (a r) x + (0 : Fin 4 → ℝ) r
  change Finset.univ.sup' Finset.univ_nonempty g = |x 0| + |x 1|
  have hg0 : g 0 = x 0 + x 1 := by simp [g, a, dotProduct, Fin.sum_univ_two]
  have hg1 : g 1 = x 0 - x 1 := by
    simp only [g, a, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.zero_apply]
    ring
  have hg2 : g 2 = -x 0 + x 1 := by simp [g, a, dotProduct, Fin.sum_univ_two]
  have hg3 : g 3 = -x 0 - x 1 := by
    simp only [g, a, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.zero_apply]
    ring
  refine le_antisymm ?_ ?_
  · refine (Finset.sup'_le_iff Finset.univ_nonempty g).mpr fun r _ ↦ ?_
    fin_cases r
    · change g 0 ≤ |x 0| + |x 1|; rw [hg0]; linarith [le_abs_self (x 0), le_abs_self (x 1)]
    · change g 1 ≤ |x 0| + |x 1|; rw [hg1]; linarith [le_abs_self (x 0), neg_le_abs (x 1)]
    · change g 2 ≤ |x 0| + |x 1|; rw [hg2]; linarith [neg_le_abs (x 0), le_abs_self (x 1)]
    · change g 3 ≤ |x 0| + |x 1|; rw [hg3]; linarith [neg_le_abs (x 0), neg_le_abs (x 1)]
  · rcases le_total 0 (x 0) with hx0 | hx0 <;> rcases le_total 0 (x 1) with hx1 | hx1
    · rw [abs_of_nonneg hx0, abs_of_nonneg hx1, ← hg0]
      exact Finset.le_sup' g (Finset.mem_univ 0)
    · rw [abs_of_nonneg hx0, abs_of_nonpos hx1, ← sub_eq_add_neg, ← hg1]
      exact Finset.le_sup' g (Finset.mem_univ 1)
    · rw [abs_of_nonpos hx0, abs_of_nonneg hx1, ← hg2]
      exact Finset.le_sup' g (Finset.mem_univ 2)
    · rw [abs_of_nonpos hx0, abs_of_nonpos hx1, ← sub_eq_add_neg, ← hg3]
      exact Finset.le_sup' g (Finset.mem_univ 3)

end SharpnessAndWitnesses

end Optimization
