module

public import PaperLib.Optimization.InputConvexNetwork.Basic
public import PaperLib.Optimization.InputConvexNetwork.NonnegPenalty
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Neuromanifold.MLP.Basic

/-!
# Sequential Multi-Layer Networks, Partial Layer Convexification, and Architecture Bridges

Sequential multi-layer network (`Optimization.SeqNet`), partial layer convexification from any
cutoff layer `l₀ : Fin (L + 1)`, canonical bridges to `TauCeti.Neuromanifold.MLPSpec` and
skip-free `Optimization.Ficnn`, and concrete `Fin 2` convexity-separation witnesses:

1. **Sequential Multi-Layer Network (`Optimization.SeqNet`)**:
   - `Optimization.SeqNet`, `evalPrefix`, `eval`, `IsNonnegFrom`, `IsNonneg`,
     `convexOn_evalPrefix`, `convexOn_eval`, `convexOn_eval_relu`.
2. **Partial Layer Convexification**:
   - Suffix evaluation `evalPrefixFrom`, `tailEval`, forward decomposition `eval_eq_tailEval`,
     truncated suffix network `suffixWidth`, `suffixNet`, `isNonneg_suffixNet_iff`, `suffixAct`,
     `suffixNet_evalPrefix`, `suffixNet_eval`, and coordinatewise global convexity
     `convexOn_evalPrefixFrom`, `convexOn_tailEval_of_isNonnegFrom`.
   - Flattened weight index correspondence `WeightIdx`, `weightVec`, `weightIndicesFrom`,
     `isNonnegFrom_iff_partialNonnegPenaltyL1_eq_zero`,
     `isNonnegFrom_iff_partialNonnegPenaltyL2_eq_zero`,
     `convexOn_tailEval_of_partialNonnegPenalty`,
     `convexOn_tailEval_of_partialNonnegPenaltyL2`, and
     `convexOn_tailEval_relu_of_partialNonnegPenalty`.
3. **Upstream `TauCeti.Neuromanifold.MLPSpec` & `Optimization.Ficnn` Bridges**:
   - `Optimization.SeqNet.ofMLPParameters`, `Optimization.SeqNet.toMLPParameters`,
     `Optimization.SeqNet.equivMLPParameters`, `Optimization.SeqNet.ofMLPParameters_evalPrefix`,
     `Optimization.SeqNet.ofMLPParameters_eval`,
     `Optimization.SeqNet.mlpSpec_convexOn_tailEval_of_partialNonnegPenalty`.
   - `Optimization.Ficnn.seqWidth`, `Optimization.Ficnn.seqAct`, `Optimization.Ficnn.toSeqNet`,
     `Optimization.Ficnn.toSeqNet_eval`, `Optimization.Ficnn.isNonnegFrom_one_toSeqNet`,
     `Optimization.Ficnn.isNonneg_toSeqNet`.
4. **Concrete `Fin 2` Partial Convexification Witnesses**:
   - `Optimization.exists_seqNet_fin2_partial_convex_witness` and
     `Optimization.exists_seqNet_fin2_nonconvex_eval_partial_convex_witness`.

## Main declarations

- `Optimization.SeqNet`, `Optimization.SeqNet.evalPrefix`, `Optimization.SeqNet.eval`,
  `Optimization.SeqNet.IsNonnegFrom`, `Optimization.SeqNet.IsNonneg`,
  `Optimization.SeqNet.convexOn_eval`.
- `Optimization.SeqNet.evalPrefixFrom`, `Optimization.SeqNet.tailEval`,
  `Optimization.SeqNet.eval_eq_tailEval`, `Optimization.SeqNet.suffixNet`,
  `Optimization.SeqNet.suffixNet_eval`, `Optimization.SeqNet.convexOn_tailEval_of_isNonnegFrom`,
  `Optimization.SeqNet.convexOn_tailEval_of_partialNonnegPenalty`,
  `Optimization.SeqNet.convexOn_tailEval_of_partialNonnegPenaltyL2`,
  `Optimization.SeqNet.convexOn_tailEval_relu_of_partialNonnegPenalty`.
- `Optimization.SeqNet.ofMLPParameters`, `Optimization.SeqNet.equivMLPParameters`,
  `Optimization.SeqNet.ofMLPParameters_eval`,
  `Optimization.SeqNet.mlpSpec_convexOn_tailEval_of_partialNonnegPenalty`.
- `Optimization.Ficnn.toSeqNet`, `Optimization.Ficnn.toSeqNet_eval`,
  `Optimization.Ficnn.isNonnegFrom_one_toSeqNet`, `Optimization.Ficnn.isNonneg_toSeqNet`.
- `Optimization.exists_seqNet_fin2_partial_convex_witness`,
  `Optimization.exists_seqNet_fin2_nonconvex_eval_partial_convex_witness`.
-/

@[expose] public section

open scoped Matrix

namespace Optimization

private lemma relu_neg_pos_of_lt {t : ℝ} (ht : t < 0) : 0 < Real.relu (-t) := by
  rw [Real.relu_def]
  exact lt_max_iff.mpr (Or.inr (neg_pos.mpr ht))

/-! ### 1. Sequential Multi-Layer Network (`SeqNet`) -/

/-- A sequential multi-layer neural network parameter bundle of depth `L` with layer widths
`width : Fin (L + 1) → ℕ`. -/
@[ext]
structure SeqNet {L : ℕ} (width : Fin (L + 1) → ℕ) where
  /-- Layer weight matrices `W^{(l)}` for `l : Fin L`. -/
  weight : (l : Fin L) → Matrix (Fin (width l.succ)) (Fin (width l.castSucc)) ℝ
  /-- Layer bias vectors `b^{(l)}` for `l : Fin L`. -/
  bias : (l : Fin L) → Fin (width l.succ) → ℝ

namespace SeqNet

section BasicEval

variable {L : ℕ} {width : Fin (L + 1) → ℕ}

/-- Prefix evaluation of a `SeqNet` under layerwise activations `σ : (l : Fin L) → ℝ → ℝ`. -/
def evalPrefix (net : SeqNet width) (σ : (l : Fin L) → ℝ → ℝ)
    (x : Fin (width 0) → ℝ) : (l : Fin (L + 1)) → Fin (width l) → ℝ :=
  Fin.induction x (fun l h i ↦ σ l ((net.weight l *ᵥ h + net.bias l) i))

/-- Definitional unfolding of `Optimization.SeqNet.evalPrefix`. -/
theorem evalPrefix_def (net : SeqNet width) (σ : (l : Fin L) → ℝ → ℝ)
    (x : Fin (width 0) → ℝ) :
    net.evalPrefix σ x =
      Fin.induction x (fun l h i ↦ σ l ((net.weight l *ᵥ h + net.bias l) i)) := rfl

/-- At layer `0`, `evalPrefix` returns `x`. -/
@[simp, grind =]
theorem evalPrefix_zero (net : SeqNet width) (σ : (l : Fin L) → ℝ → ℝ)
    (x : Fin (width 0) → ℝ) : net.evalPrefix σ x 0 = x := Fin.induction_zero ..

/-- Recursive step of `evalPrefix` from layer `l` to layer `l + 1`. -/
@[simp, grind =]
theorem evalPrefix_succ (net : SeqNet width) (σ : (l : Fin L) → ℝ → ℝ)
    (x : Fin (width 0) → ℝ) (l : Fin L) :
    net.evalPrefix σ x l.succ =
      fun i ↦ σ l ((net.weight l *ᵥ net.evalPrefix σ x l.castSucc + net.bias l) i) :=
  Fin.induction_succ ..

/-- Full forward evaluation of a `SeqNet` at the output layer `Fin.last L`. -/
def eval (net : SeqNet width) (σ : (l : Fin L) → ℝ → ℝ)
    (x : Fin (width 0) → ℝ) : Fin (width (Fin.last L)) → ℝ :=
  net.evalPrefix σ x (Fin.last L)

/-- Definitional unfolding of `Optimization.SeqNet.eval`. -/
theorem eval_def (net : SeqNet width) (σ : (l : Fin L) → ℝ → ℝ)
    (x : Fin (width 0) → ℝ) : net.eval σ x = net.evalPrefix σ x (Fin.last L) := rfl

/-- Coordinatewise evaluation of `Optimization.SeqNet.eval`. -/
@[simp, grind =]
theorem eval_apply (net : SeqNet width) (σ : (l : Fin L) → ℝ → ℝ)
    (x : Fin (width 0) → ℝ) (i : Fin (width (Fin.last L))) :
    net.eval σ x i = net.evalPrefix σ x (Fin.last L) i := rfl

/-- Suffix weight nonnegativity predicate: `0 ≤ net.weight l i j` for all `l ≥ l₀`.
Takes `l₀ : ℕ` so cutoffs such as `0`, `1`, or `l₀.val` for `l₀ : Fin (L + 1)` apply uniformly
across all depths `L`. -/
def IsNonnegFrom (net : SeqNet width) (l₀ : ℕ) : Prop :=
  ∀ l : Fin L, l₀ ≤ l.val → ∀ i j, 0 ≤ net.weight l i j

/-- Definitional unfolding of `Optimization.SeqNet.IsNonnegFrom`. -/
theorem isNonnegFrom_def (net : SeqNet width) (l₀ : ℕ) :
    net.IsNonnegFrom l₀ = (∀ l : Fin L, l₀ ≤ l.val → ∀ i j, 0 ≤ net.weight l i j) := rfl

/-- Characterization of `Optimization.SeqNet.IsNonnegFrom`. -/
theorem isNonnegFrom_iff (net : SeqNet width) (l₀ : ℕ) :
    net.IsNonnegFrom l₀ ↔ ∀ l : Fin L, l₀ ≤ l.val → ∀ i j, 0 ≤ net.weight l i j := Iff.rfl

/-- Increasing the cutoff index `l₀ ≤ l₁` weakens `IsNonnegFrom`. -/
theorem isNonnegFrom_mono {net : SeqNet width} {l₀ l₁ : ℕ} (h : l₀ ≤ l₁)
    (hW : net.IsNonnegFrom l₀) : net.IsNonnegFrom l₁ :=
  fun l hl ↦ hW l (h.trans hl)

/-- Global weight nonnegativity predicate (`IsNonnegFrom 0`). -/
def IsNonneg (net : SeqNet width) : Prop :=
  net.IsNonnegFrom 0

/-- Definitional unfolding of `Optimization.SeqNet.IsNonneg`. -/
theorem isNonneg_def (net : SeqNet width) : net.IsNonneg = net.IsNonnegFrom 0 := rfl

/-- Characterization of `Optimization.SeqNet.IsNonneg`. -/
theorem isNonneg_iff (net : SeqNet width) :
    net.IsNonneg ↔ ∀ l : Fin L, ∀ i j, 0 ≤ net.weight l i j :=
  ⟨fun h l ↦ h l (Nat.zero_le l.val), fun h l _ ↦ h l⟩

private lemma convexOn_coord_proj {m : ℕ} (i : Fin m) :
    ConvexOn ℝ Set.univ (fun x : Fin m → ℝ ↦ x i) :=
  ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ by simp [smul_eq_mul]⟩

private lemma convexOn_mulVec_add_bias {m n d : ℕ}
    {W : Matrix (Fin m) (Fin n) ℝ} (hW : ∀ i j, 0 ≤ W i j) (b : Fin m → ℝ)
    {f : (Fin d → ℝ) → Fin n → ℝ} (hf : ∀ j, ConvexOn ℝ Set.univ (fun x ↦ f x j))
    (i : Fin m) :
    ConvexOn ℝ Set.univ (fun x ↦ (W *ᵥ f x + b) i) := by
  have h := convexOn_mulVec_add_affine convex_univ hW (0 : Matrix (Fin m) (Fin d) ℝ) b hf i
  simpa [Matrix.zero_mulVec, add_zero] using h

/-- Every prefix layer of a `SeqNet` with nonnegative weights and convex nondecreasing
activations is coordinatewise globally convex in the input. -/
theorem convexOn_evalPrefix (net : SeqNet width) {σ : (l : Fin L) → ℝ → ℝ}
    (hW : net.IsNonneg) (hσ : ∀ l, ConvexOn ℝ Set.univ (σ l) ∧ Monotone (σ l))
    (l : Fin (L + 1)) (i : Fin (width l)) :
    ConvexOn ℝ Set.univ (fun x ↦ net.evalPrefix σ x l i) := by
  induction l using Fin.induction with
  | zero =>
    simpa only [evalPrefix_zero] using convexOn_coord_proj i
  | succ l ih =>
    have hfn : (fun x ↦ net.evalPrefix σ x l.succ i) =
        σ l ∘ fun x ↦ (net.weight l *ᵥ net.evalPrefix σ x l.castSucc + net.bias l) i := by
      ext x; rw [evalPrefix_succ]; rfl
    rw [hfn]
    exact convexOn_comp_monotone (hσ l).1 (hσ l).2
      (convexOn_mulVec_add_bias ((isNonneg_iff net).mp hW l) (net.bias l) ih i)

/-- Every output coordinate of a `SeqNet` with nonnegative weights and convex nondecreasing
activations is globally convex on `Fin (width 0) → ℝ`. -/
theorem convexOn_eval (net : SeqNet width) {σ : (l : Fin L) → ℝ → ℝ}
    (hW : net.IsNonneg) (hσ : ∀ l, ConvexOn ℝ Set.univ (σ l) ∧ Monotone (σ l))
    (i : Fin (width (Fin.last L))) :
    ConvexOn ℝ Set.univ (fun x ↦ net.eval σ x i) :=
  net.convexOn_evalPrefix hW hσ (Fin.last L) i

/-- ReLU specialization of `Optimization.SeqNet.convexOn_eval`. -/
theorem convexOn_eval_relu (net : SeqNet width) (hW : net.IsNonneg)
    (i : Fin (width (Fin.last L))) :
    ConvexOn ℝ Set.univ (fun x ↦ net.eval (fun _ ↦ Real.relu) x i) :=
  net.convexOn_eval hW (fun _ ↦ ⟨convexOn_relu, Real.relu_mono⟩) i

end BasicEval

/-! ### 2. Partial Layer Convexification -/

section PartialConvexification

variable {L : ℕ} {width : Fin (L + 1) → ℕ}

/-- Prefix evaluation of a `SeqNet` initialized at `u : Fin (width l₀) → ℝ` at layer `l₀`. -/
def evalPrefixFrom (net : SeqNet width) (σ : (l : Fin L) → ℝ → ℝ)
    (l₀ : Fin (L + 1)) (u : Fin (width l₀) → ℝ) :
    (l : Fin (L + 1)) → Fin (width l) → ℝ :=
  Fin.induction
    (if h : (0 : Fin (L + 1)) = l₀ then h ▸ u else 0)
    (fun l prev ↦
      if h : l.succ = l₀ then h ▸ u
      else fun i ↦ σ l ((net.weight l *ᵥ prev + net.bias l) i))

/-- Definitional unfolding of `Optimization.SeqNet.evalPrefixFrom`. -/
theorem evalPrefixFrom_def (net : SeqNet width) (σ : (l : Fin L) → ℝ → ℝ)
    (l₀ : Fin (L + 1)) (u : Fin (width l₀) → ℝ) :
    net.evalPrefixFrom σ l₀ u =
      Fin.induction
        (if h : (0 : Fin (L + 1)) = l₀ then h ▸ u else 0)
        (fun l prev ↦
          if h : l.succ = l₀ then h ▸ u
          else fun i ↦ σ l ((net.weight l *ᵥ prev + net.bias l) i)) := rfl

/-- At the cutoff layer `l₀`, `evalPrefixFrom` returns `u`. -/
@[simp, grind =]
theorem evalPrefixFrom_self (net : SeqNet width) (σ : (l : Fin L) → ℝ → ℝ)
    (l₀ : Fin (L + 1)) (u : Fin (width l₀) → ℝ) :
    net.evalPrefixFrom σ l₀ u l₀ = u := by
  cases l₀ using Fin.cases with
  | zero => simp [evalPrefixFrom]
  | succ l => simp [evalPrefixFrom]

/-- Recursive step of `evalPrefixFrom` for layers `l` with `l₀ ≤ l.castSucc`. -/
@[simp, grind =]
theorem evalPrefixFrom_succ_of_le (net : SeqNet width) (σ : (l : Fin L) → ℝ → ℝ)
    {l₀ : Fin (L + 1)} (u : Fin (width l₀) → ℝ) {l : Fin L} (hl : l₀ ≤ l.castSucc) :
    net.evalPrefixFrom σ l₀ u l.succ =
      fun i ↦ σ l ((net.weight l *ᵥ net.evalPrefixFrom σ l₀ u l.castSucc + net.bias l) i) := by
  have hne : l.succ ≠ l₀ := Fin.ne_of_gt (Nat.lt_succ_of_le hl)
  have hstep : net.evalPrefixFrom σ l₀ u l.succ =
      if h : l.succ = l₀ then h ▸ u
      else fun i ↦ σ l ((net.weight l *ᵥ net.evalPrefixFrom σ l₀ u l.castSucc + net.bias l) i) :=
    Fin.induction_succ ..
  rw [hstep, dite_eq_right hne]

/-- At cutoff `l₀ = 0`, `evalPrefixFrom` coincides with `evalPrefix`. -/
@[simp, grind =]
theorem evalPrefixFrom_zero_cutoff (net : SeqNet width) (σ : (l : Fin L) → ℝ → ℝ)
    (x : Fin (width 0) → ℝ) :
    net.evalPrefixFrom σ 0 x = net.evalPrefix σ x := by
  funext l
  induction l using Fin.induction with
  | zero => simp
  | succ l ih =>
    rw [evalPrefixFrom_succ_of_le _ _ _ (Fin.zero_le _), evalPrefix_succ, ih]

/-- Suffix forward evaluation of a `SeqNet` from intermediate representation
`u : Fin (width l₀) → ℝ` at layer `l₀` to the output layer `Fin.last L`. -/
def tailEval (net : SeqNet width) (σ : (l : Fin L) → ℝ → ℝ)
    (l₀ : Fin (L + 1)) (u : Fin (width l₀) → ℝ) : Fin (width (Fin.last L)) → ℝ :=
  net.evalPrefixFrom σ l₀ u (Fin.last L)

/-- Definitional unfolding of `Optimization.SeqNet.tailEval`. -/
theorem tailEval_def (net : SeqNet width) (σ : (l : Fin L) → ℝ → ℝ)
    (l₀ : Fin (L + 1)) (u : Fin (width l₀) → ℝ) :
    net.tailEval σ l₀ u = net.evalPrefixFrom σ l₀ u (Fin.last L) := rfl

/-- Coordinatewise evaluation of `Optimization.SeqNet.tailEval`. -/
@[simp, grind =]
theorem tailEval_apply (net : SeqNet width) (σ : (l : Fin L) → ℝ → ℝ)
    (l₀ : Fin (L + 1)) (u : Fin (width l₀) → ℝ) (i : Fin (width (Fin.last L))) :
    net.tailEval σ l₀ u i = net.evalPrefixFrom σ l₀ u (Fin.last L) i := rfl

/-- At cutoff `l₀ = 0`, `tailEval` coincides with `eval`. -/
@[simp, grind =]
theorem tailEval_zero (net : SeqNet width) (σ : (l : Fin L) → ℝ → ℝ)
    (x : Fin (width 0) → ℝ) :
    net.tailEval σ 0 x = net.eval σ x := by
  rw [tailEval_def, evalPrefixFrom_zero_cutoff, eval_def]

/-- At the output cutoff `l₀ = Fin.last L`, `tailEval` is the identity map on `u`. -/
@[simp, grind =]
theorem tailEval_last (net : SeqNet width) (σ : (l : Fin L) → ℝ → ℝ)
    (u : Fin (width (Fin.last L)) → ℝ) :
    net.tailEval σ (Fin.last L) u = u :=
  net.evalPrefixFrom_self σ (Fin.last L) u

/-- Prefix decomposition: for `l₀ ≤ l`, `evalPrefix` at `l` equals `evalPrefixFrom`
initialized with `net.evalPrefix σ x l₀`. -/
theorem evalPrefix_eq_evalPrefixFrom (net : SeqNet width) (σ : (l : Fin L) → ℝ → ℝ)
    (x : Fin (width 0) → ℝ) {l₀ l : Fin (L + 1)} (hl : l₀ ≤ l) :
    net.evalPrefix σ x l = net.evalPrefixFrom σ l₀ (net.evalPrefix σ x l₀) l := by
  induction l using Fin.induction with
  | zero =>
    obtain rfl : l₀ = 0 := Fin.le_zero_iff.mp hl
    simp
  | succ l ih =>
    rcases hl.eq_or_lt with rfl | hlt
    · simp
    · have hle : l₀ ≤ l.castSucc := Fin.le_castSucc_iff.mpr hlt
      rw [evalPrefix_succ, evalPrefixFrom_succ_of_le _ _ _ hle, ih hle]

/-- Exact forward-pass decomposition at any cutoff depth `l₀`:
`net.eval σ x = net.tailEval σ l₀ (net.evalPrefix σ x l₀)`. -/
theorem eval_eq_tailEval (net : SeqNet width) (σ : (l : Fin L) → ℝ → ℝ)
    (x : Fin (width 0) → ℝ) (l₀ : Fin (L + 1)) :
    net.eval σ x = net.tailEval σ l₀ (net.evalPrefix σ x l₀) :=
  net.evalPrefix_eq_evalPrefixFrom σ x (Fin.le_last l₀)

/-- Layer widths of the truncated suffix network starting at cutoff `l₀ : Fin (L + 1)`. -/
def suffixWidth (width : Fin (L + 1) → ℕ) (l₀ : Fin (L + 1)) :
    Fin (L - l₀.val + 1) → ℕ :=
  fun m ↦ width ⟨l₀.val + m.val, by omega⟩

/-- Definitional unfolding of `Optimization.SeqNet.suffixWidth`. -/
theorem suffixWidth_def (width : Fin (L + 1) → ℕ) (l₀ : Fin (L + 1)) :
    suffixWidth width l₀ = fun m ↦ width ⟨l₀.val + m.val, by omega⟩ := rfl

/-- Coordinatewise evaluation of `Optimization.SeqNet.suffixWidth`. -/
@[simp, grind =]
theorem suffixWidth_apply (width : Fin (L + 1) → ℕ) (l₀ : Fin (L + 1))
    (m : Fin (L - l₀.val + 1)) :
    suffixWidth width l₀ m = width ⟨l₀.val + m.val, by omega⟩ := rfl

/-- Input width of `suffixWidth width l₀` equals `width l₀`. -/
theorem suffixWidth_zero (width : Fin (L + 1) → ℕ) (l₀ : Fin (L + 1)) :
    suffixWidth width l₀ 0 = width l₀ := rfl

/-- Output width of `suffixWidth width l₀` equals `width (Fin.last L)`. -/
theorem suffixWidth_last (width : Fin (L + 1) → ℕ) (l₀ : Fin (L + 1)) :
    suffixWidth width l₀ (Fin.last (L - l₀.val)) = width (Fin.last L) := by
  have hl₀ : l₀.val ≤ L := Nat.le_of_lt_succ l₀.isLt
  exact congrArg width (Fin.ext (by dsimp; omega))

/-- Truncated suffix network of depth `L - l₀` starting at intermediate layer `l₀`. -/
def suffixNet (net : SeqNet width) (l₀ : Fin (L + 1)) :
    SeqNet (suffixWidth width l₀) where
  weight m := net.weight ⟨l₀.val + m.val, by omega⟩
  bias m := net.bias ⟨l₀.val + m.val, by omega⟩

/-- Definitional unfolding of `Optimization.SeqNet.suffixNet`. -/
theorem suffixNet_def (net : SeqNet width) (l₀ : Fin (L + 1)) :
    net.suffixNet l₀ =
      { weight := fun m ↦ net.weight ⟨l₀.val + m.val, by omega⟩
        bias := fun m ↦ net.bias ⟨l₀.val + m.val, by omega⟩ } := rfl

/-- Weight matrices of `Optimization.SeqNet.suffixNet`. -/
@[simp, grind =]
theorem suffixNet_weight (net : SeqNet width) (l₀ : Fin (L + 1)) (m : Fin (L - l₀.val)) :
    (net.suffixNet l₀).weight m = net.weight ⟨l₀.val + m.val, by omega⟩ := rfl

/-- Bias vectors of `Optimization.SeqNet.suffixNet`. -/
@[simp, grind =]
theorem suffixNet_bias (net : SeqNet width) (l₀ : Fin (L + 1)) (m : Fin (L - l₀.val)) :
    (net.suffixNet l₀).bias m = net.bias ⟨l₀.val + m.val, by omega⟩ := rfl

private lemma seqNet_weight_nonneg_of_eq (net : SeqNet width) {l₁ l₂ : Fin L} (hl : l₁ = l₂)
    (h1 : width l₁.succ = width l₂.succ) (h2 : width l₁.castSucc = width l₂.castSucc)
    {i : Fin (width l₂.succ)} {j : Fin (width l₂.castSucc)}
    (h : 0 ≤ net.weight l₁ (Fin.cast h1.symm i) (Fin.cast h2.symm j)) :
    0 ≤ net.weight l₂ i j := by
  cases hl
  exact h

/-- `net.suffixNet l₀` has globally nonnegative weights iff `net.IsNonnegFrom l₀`. -/
theorem isNonneg_suffixNet_iff (net : SeqNet width) (l₀ : Fin (L + 1)) :
    (net.suffixNet l₀).IsNonneg ↔ net.IsNonnegFrom l₀.val := by
  rw [isNonneg_iff, isNonnegFrom_iff]
  refine ⟨fun h l hl i j ↦ ?_,
    fun h m i j ↦ h ⟨l₀.val + m.val, by omega⟩ (by dsimp; omega) i j⟩
  have hlt : l.val - l₀.val < L - l₀.val := by omega
  let m : Fin (L - l₀.val) := ⟨l.val - l₀.val, hlt⟩
  have heq : (⟨l₀.val + m.val, by omega⟩ : Fin L) = l := Fin.ext (by dsimp [m]; omega)
  have h1 : suffixWidth width l₀ m.succ = width l.succ :=
    congrArg width (Fin.ext (by dsimp [m]; omega))
  have h2 : suffixWidth width l₀ m.castSucc = width l.castSucc :=
    congrArg width (Fin.ext (by dsimp [m]; omega))
  have hm := h m (Fin.cast h1.symm i) (Fin.cast h2.symm j)
  rw [suffixNet_weight] at hm
  exact seqNet_weight_nonneg_of_eq net heq h1 h2 hm

/-- Shifted activation family for `net.suffixNet l₀`. -/
def suffixAct (σ : (l : Fin L) → ℝ → ℝ) (l₀ : Fin (L + 1)) :
    Fin (L - l₀.val) → ℝ → ℝ :=
  fun m ↦ σ ⟨l₀.val + m.val, by omega⟩

/-- Definitional unfolding of `Optimization.SeqNet.suffixAct`. -/
theorem suffixAct_def (σ : (l : Fin L) → ℝ → ℝ) (l₀ : Fin (L + 1)) :
    suffixAct σ l₀ = fun m ↦ σ ⟨l₀.val + m.val, by omega⟩ := rfl

/-- Coordinatewise evaluation of `Optimization.SeqNet.suffixAct`. -/
@[simp, grind =]
theorem suffixAct_apply (σ : (l : Fin L) → ℝ → ℝ) (l₀ : Fin (L + 1))
    (m : Fin (L - l₀.val)) :
    suffixAct σ l₀ m = σ ⟨l₀.val + m.val, by omega⟩ := rfl

private lemma evalPrefixFrom_cast_apply (net : SeqNet width) (σ : (l : Fin L) → ℝ → ℝ)
    (l₀ : Fin (L + 1)) (u : Fin (width l₀) → ℝ)
    {a b : Fin (L + 1)} (hab : a = b) (i : Fin (width a)) :
    net.evalPrefixFrom σ l₀ u a i =
      net.evalPrefixFrom σ l₀ u b (Fin.cast (congrArg width hab) i) := by
  cases hab
  rfl

private lemma evalPrefixFrom_cast_succ_apply (net : SeqNet width) (σ : (l : Fin L) → ℝ → ℝ)
    {l₀ : Fin (L + 1)} (u : Fin (width l₀) → ℝ)
    {a : Fin (L + 1)} {l : Fin L} (hal : a = l.succ) (hl : l₀ ≤ l.castSucc)
    (i : Fin (width a)) :
    net.evalPrefixFrom σ l₀ u a i =
      σ l ((net.weight l *ᵥ net.evalPrefixFrom σ l₀ u l.castSucc + net.bias l)
        (Fin.cast (congrArg width hal) i)) := by
  cases hal
  rw [net.evalPrefixFrom_succ_of_le σ u hl]
  rfl

/-- Prefix evaluation of `net.suffixNet l₀` matches `net.evalPrefixFrom σ l₀ u`. -/
theorem suffixNet_evalPrefix (net : SeqNet width) (σ : (l : Fin L) → ℝ → ℝ)
    (l₀ : Fin (L + 1)) (u : Fin (width l₀) → ℝ) (m : Fin (L - l₀.val + 1)) :
    (net.suffixNet l₀).evalPrefix (suffixAct σ l₀)
        (u ∘ Fin.cast (suffixWidth_zero width l₀)) m =
      net.evalPrefixFrom σ l₀ u ⟨l₀.val + m.val, by omega⟩ := by
  induction m using Fin.induction with
  | zero =>
    ext i
    have h0 : (⟨l₀.val + (0 : Fin (L - l₀.val + 1)).val, by omega⟩ : Fin (L + 1)) = l₀ :=
      Fin.ext rfl
    rw [evalPrefix_zero, Function.comp_apply,
      evalPrefixFrom_cast_apply net σ l₀ u h0 i, evalPrefixFrom_self]
    rfl
  | succ m ih =>
    ext i
    let l : Fin L := ⟨l₀.val + m.val, by omega⟩
    have hl_le : l₀ ≤ l.castSucc := by change l₀.val ≤ l.val; dsimp [l]; omega
    have hsucc : (⟨l₀.val + m.succ.val, by omega⟩ : Fin (L + 1)) = l.succ := rfl
    have hcast : (⟨l₀.val + m.castSucc.val, by omega⟩ : Fin (L + 1)) = l.castSucc := rfl
    rw [evalPrefix_succ, evalPrefixFrom_cast_succ_apply net σ u hsucc hl_le i]
    have ih' :
        (net.suffixNet l₀).evalPrefix (suffixAct σ l₀)
            (u ∘ Fin.cast (suffixWidth_zero width l₀)) m.castSucc =
          net.evalPrefixFrom σ l₀ u l.castSucc ∘
            Fin.cast (congrArg width hcast.symm) := by
      ext j
      exact (congrFun ih j).trans (evalPrefixFrom_cast_apply net σ l₀ u hcast j)
    rw [ih']
    simp only [suffixAct_apply, suffixNet_weight, suffixNet_bias, Matrix.mulVec, dotProduct,
      Pi.add_apply]
    rfl

/-- Full evaluation of `net.suffixNet l₀` agrees with `net.tailEval σ l₀ u` up to the
canonical output-index cast. -/
theorem suffixNet_eval (net : SeqNet width) (σ : (l : Fin L) → ℝ → ℝ)
    (l₀ : Fin (L + 1)) (u : Fin (width l₀) → ℝ) :
    (net.suffixNet l₀).eval (suffixAct σ l₀) (u ∘ Fin.cast (suffixWidth_zero width l₀)) =
      net.tailEval σ l₀ u ∘ Fin.cast (suffixWidth_last width l₀) := by
  ext i
  rw [eval_apply, suffixNet_evalPrefix, Function.comp_apply, tailEval_apply]
  have hl₀ : l₀.val ≤ L := Nat.le_of_lt_succ l₀.isLt
  have hfin : (⟨l₀.val + (Fin.last (L - l₀.val)).val, by omega⟩ : Fin (L + 1)) =
      Fin.last L := Fin.ext (by dsimp; omega)
  exact evalPrefixFrom_cast_apply net σ l₀ u hfin i

/-- Every prefix layer `l ≥ l₀` of `evalPrefixFrom` is coordinatewise globally convex in `u`
whenever `net.IsNonnegFrom l₀.val` and activations on layers `≥ l₀` are convex and
nondecreasing. -/
theorem convexOn_evalPrefixFrom (net : SeqNet width) {σ : (l : Fin L) → ℝ → ℝ}
    {l₀ : Fin (L + 1)} (hW : net.IsNonnegFrom l₀.val)
    (hσ : ∀ l : Fin L, l₀.val ≤ l.val → ConvexOn ℝ Set.univ (σ l) ∧ Monotone (σ l))
    {l : Fin (L + 1)} (hl : l₀ ≤ l) (i : Fin (width l)) :
    ConvexOn ℝ Set.univ (fun u ↦ net.evalPrefixFrom σ l₀ u l i) := by
  induction l using Fin.induction with
  | zero =>
    obtain rfl : l₀ = 0 := Fin.le_zero_iff.mp hl
    simpa only [evalPrefixFrom_self] using convexOn_coord_proj i
  | succ l ih =>
    rcases hl.eq_or_lt with rfl | hlt
    · simpa only [evalPrefixFrom_self] using convexOn_coord_proj i
    · have hle : l₀ ≤ l.castSucc := Fin.le_castSucc_iff.mpr hlt
      have hl0_le : l₀.val ≤ l.val := hle
      have hfn : (fun u ↦ net.evalPrefixFrom σ l₀ u l.succ i) =
          σ l ∘ fun u ↦ (net.weight l *ᵥ net.evalPrefixFrom σ l₀ u l.castSucc +
            net.bias l) i := by
        ext u; rw [evalPrefixFrom_succ_of_le _ _ _ hle]; rfl
      rw [hfn]
      exact convexOn_comp_monotone (hσ l hl0_le).1 (hσ l hl0_le).2
        (convexOn_mulVec_add_bias (hW l hl0_le) (net.bias l) (ih hle) i)

/-- If `net.IsNonnegFrom l₀.val` and activations from `l₀` onward are convex and nondecreasing,
then `u ↦ net.tailEval σ l₀ u` is coordinatewise globally convex in `u`. -/
theorem convexOn_tailEval_of_isNonnegFrom (net : SeqNet width) {σ : (l : Fin L) → ℝ → ℝ}
    {l₀ : Fin (L + 1)} (hW : net.IsNonnegFrom l₀.val)
    (hσ : ∀ l : Fin L, l₀.val ≤ l.val → ConvexOn ℝ Set.univ (σ l) ∧ Monotone (σ l))
    (i : Fin (width (Fin.last L))) :
    ConvexOn ℝ Set.univ (fun u ↦ net.tailEval σ l₀ u i) :=
  net.convexOn_evalPrefixFrom hW hσ (Fin.le_last l₀) i

/-- Flattened index type for all weight entries across all layers of `SeqNet width`. -/
abbrev WeightIdx (width : Fin (L + 1) → ℕ) : Type :=
  Σ l : Fin L, Fin (width l.succ) × Fin (width l.castSucc)

/-- Flattened weight vector of a `SeqNet`. -/
def weightVec (net : SeqNet width) : WeightIdx width → ℝ :=
  fun idx ↦ net.weight idx.1 idx.2.1 idx.2.2

/-- Definitional unfolding of `Optimization.SeqNet.weightVec`. -/
theorem weightVec_def (net : SeqNet width) :
    net.weightVec = fun idx : WeightIdx width ↦ net.weight idx.1 idx.2.1 idx.2.2 := rfl

/-- Coordinatewise evaluation of `Optimization.SeqNet.weightVec`. -/
@[simp, grind =]
theorem weightVec_apply (net : SeqNet width) (idx : WeightIdx width) :
    net.weightVec idx = net.weight idx.1 idx.2.1 idx.2.2 := rfl

/-- Finset of all weight indices belonging to layers `l ≥ l₀`. -/
def weightIndicesFrom (width : Fin (L + 1) → ℕ) (l₀ : ℕ) : Finset (WeightIdx width) :=
  Finset.univ.filter fun idx ↦ l₀ ≤ idx.1.val

/-- Definitional unfolding of `Optimization.SeqNet.weightIndicesFrom`. -/
theorem weightIndicesFrom_def (width : Fin (L + 1) → ℕ) (l₀ : ℕ) :
    weightIndicesFrom width l₀ =
      Finset.univ.filter fun idx : WeightIdx width ↦ l₀ ≤ idx.1.val := rfl

/-- Membership characterization for `Optimization.SeqNet.weightIndicesFrom`. -/
@[simp, grind =]
theorem mem_weightIndicesFrom_iff (width : Fin (L + 1) → ℕ) (l₀ : ℕ)
    (idx : WeightIdx width) :
    idx ∈ weightIndicesFrom width l₀ ↔ l₀ ≤ idx.1.val := by
  simp [weightIndicesFrom_def]

/-- For `γ > 0`, vanishing of `partialNonnegPenaltyL1` on layers `≥ l₀` is equivalent to
`net.IsNonnegFrom l₀`. -/
theorem isNonnegFrom_iff_partialNonnegPenaltyL1_eq_zero (net : SeqNet width)
    {γ : ℝ} (hγ : 0 < γ) (l₀ : ℕ) :
    net.IsNonnegFrom l₀ ↔
      partialNonnegPenaltyL1 γ (weightIndicesFrom width l₀) net.weightVec = 0 := by
  rw [partialNonnegPenaltyL1_eq_zero_iff hγ, isNonnegFrom_iff]
  refine ⟨fun h ⟨l, i, j⟩ hmem ↦ h l ((mem_weightIndicesFrom_iff width l₀ _).mp hmem) i j,
    fun h l hl i j ↦ h ⟨l, i, j⟩ ((mem_weightIndicesFrom_iff width l₀ _).mpr hl)⟩

/-- For `γ > 0`, vanishing of `partialNonnegPenaltyL2` on layers `≥ l₀` is equivalent to
`net.IsNonnegFrom l₀`. -/
theorem isNonnegFrom_iff_partialNonnegPenaltyL2_eq_zero (net : SeqNet width)
    {γ : ℝ} (hγ : 0 < γ) (l₀ : ℕ) :
    net.IsNonnegFrom l₀ ↔
      partialNonnegPenaltyL2 γ (weightIndicesFrom width l₀) net.weightVec = 0 := by
  rw [partialNonnegPenaltyL2_eq_zero_iff hγ, isNonnegFrom_iff]
  refine ⟨fun h ⟨l, i, j⟩ hmem ↦ h l ((mem_weightIndicesFrom_iff width l₀ _).mp hmem) i j,
    fun h l hl i j ↦ h ⟨l, i, j⟩ ((mem_weightIndicesFrom_iff width l₀ _).mpr hl)⟩

/-- **Partial Convexification Theorem ($\ell_1$ penalty)**: if `partialNonnegPenaltyL1` on
layers `≥ l₀` vanishes (`γ > 0`) and activations on layers `≥ l₀` are convex and nondecreasing,
then `u ↦ net.tailEval σ l₀ u` is coordinatewise globally convex in `u`. -/
theorem convexOn_tailEval_of_partialNonnegPenalty (net : SeqNet width)
    {σ : (l : Fin L) → ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ) (l₀ : Fin (L + 1))
    (hpen : partialNonnegPenaltyL1 γ (weightIndicesFrom width l₀.val) net.weightVec = 0)
    (hσ : ∀ l : Fin L, l₀.val ≤ l.val → ConvexOn ℝ Set.univ (σ l) ∧ Monotone (σ l))
    (i : Fin (width (Fin.last L))) :
    ConvexOn ℝ Set.univ (fun u ↦ net.tailEval σ l₀ u i) :=
  net.convexOn_tailEval_of_isNonnegFrom
    ((net.isNonnegFrom_iff_partialNonnegPenaltyL1_eq_zero hγ l₀.val).mpr hpen) hσ i

/-- **Partial Convexification Theorem ($\ell_2$ penalty)**: if `partialNonnegPenaltyL2` on
layers `≥ l₀` vanishes (`γ > 0`) and activations on layers `≥ l₀` are convex and nondecreasing,
then `u ↦ net.tailEval σ l₀ u` is coordinatewise globally convex in `u`. -/
theorem convexOn_tailEval_of_partialNonnegPenaltyL2 (net : SeqNet width)
    {σ : (l : Fin L) → ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ) (l₀ : Fin (L + 1))
    (hpen : partialNonnegPenaltyL2 γ (weightIndicesFrom width l₀.val) net.weightVec = 0)
    (hσ : ∀ l : Fin L, l₀.val ≤ l.val → ConvexOn ℝ Set.univ (σ l) ∧ Monotone (σ l))
    (i : Fin (width (Fin.last L))) :
    ConvexOn ℝ Set.univ (fun u ↦ net.tailEval σ l₀ u i) :=
  net.convexOn_tailEval_of_isNonnegFrom
    ((net.isNonnegFrom_iff_partialNonnegPenaltyL2_eq_zero hγ l₀.val).mpr hpen) hσ i

/-- ReLU specialization of `Optimization.SeqNet.convexOn_tailEval_of_partialNonnegPenalty`. -/
theorem convexOn_tailEval_relu_of_partialNonnegPenalty (net : SeqNet width)
    {γ : ℝ} (hγ : 0 < γ) (l₀ : Fin (L + 1))
    (hpen : partialNonnegPenaltyL1 γ (weightIndicesFrom width l₀.val) net.weightVec = 0)
    (i : Fin (width (Fin.last L))) :
    ConvexOn ℝ Set.univ (fun u ↦ net.tailEval (fun _ ↦ Real.relu) l₀ u i) :=
  net.convexOn_tailEval_of_partialNonnegPenalty hγ l₀ hpen
    (fun _ _ ↦ ⟨convexOn_relu, Real.relu_mono⟩) i

end PartialConvexification

/-! ### 3. Bridge to Upstream `TauCeti.Neuromanifold.MLPSpec` -/

section MLPSpecBridge

/-- Convert affine parameter tuple `θ : A.Parameters` of an upstream
`TauCeti.Neuromanifold.MLPSpec ℝ L` into `Optimization.SeqNet A.width`. -/
def ofMLPParameters {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (θ : A.Parameters) :
    SeqNet A.width where
  weight l := (θ l).1
  bias l := (θ l).2

/-- Definitional unfolding of `Optimization.SeqNet.ofMLPParameters`. -/
theorem ofMLPParameters_def {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (θ : A.Parameters) :
    ofMLPParameters A θ = { weight := fun l ↦ (θ l).1, bias := fun l ↦ (θ l).2 } := rfl

@[simp, grind =]
theorem ofMLPParameters_weight {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (θ : A.Parameters) (l : Fin L) :
    (ofMLPParameters A θ).weight l = (θ l).1 := rfl

@[simp, grind =]
theorem ofMLPParameters_bias {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (θ : A.Parameters) (l : Fin L) :
    (ofMLPParameters A θ).bias l = (θ l).2 := rfl

/-- Convert `Optimization.SeqNet A.width` back to `A.Parameters`. -/
def toMLPParameters {L : ℕ} {A : TauCeti.Neuromanifold.MLPSpec ℝ L} (net : SeqNet A.width) :
    A.Parameters :=
  fun l ↦ (net.weight l, net.bias l)

/-- Definitional unfolding of `Optimization.SeqNet.toMLPParameters`. -/
theorem toMLPParameters_def {L : ℕ} {A : TauCeti.Neuromanifold.MLPSpec ℝ L}
    (net : SeqNet A.width) :
    toMLPParameters net = fun l ↦ (net.weight l, net.bias l) := rfl

/-- Canonical equivalence `Optimization.SeqNet A.width ≃ A.Parameters`. -/
def equivMLPParameters {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L) :
    SeqNet A.width ≃ A.Parameters where
  toFun := toMLPParameters
  invFun := ofMLPParameters A
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem equivMLPParameters_apply {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (net : SeqNet A.width) :
    equivMLPParameters A net = toMLPParameters net := rfl

@[simp, grind =]
theorem equivMLPParameters_symm_apply {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (θ : A.Parameters) :
    (equivMLPParameters A).symm θ = ofMLPParameters A θ := rfl

/-- Prefix evaluation of `ofMLPParameters A θ` under `A.layerActivation` agrees with
`TauCeti.Neuromanifold.MLPSpec.evalPrefix`. -/
theorem ofMLPParameters_evalPrefix {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (θ : A.Parameters) (x : Fin (A.width 0) → ℝ) (l : Fin (L + 1)) :
    (ofMLPParameters A θ).evalPrefix A.layerActivation x l = A.evalPrefix θ x l := by
  induction l using Fin.induction with
  | zero => simp
  | succ l ih =>
    ext i
    rw [evalPrefix_succ, TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ, ih,
      ofMLPParameters_weight, ofMLPParameters_bias]
    rfl

/-- Realization of `ofMLPParameters A θ` under `A.layerActivation` agrees with
`TauCeti.Neuromanifold.MLPSpec.realize`. -/
theorem ofMLPParameters_eval {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (θ : A.Parameters) (x : Fin (A.width 0) → ℝ) :
    (ofMLPParameters A θ).eval A.layerActivation x = A.realize θ x := by
  rw [eval_def, TauCeti.Neuromanifold.MLPSpec.realize_def, ofMLPParameters_evalPrefix]

/-- Realization factorization of `TauCeti.Neuromanifold.MLPSpec` through `tailEval` at cutoff `l₀`:
`A.realize θ x = (ofMLPParameters A θ).tailEval A.layerActivation l₀ (A.evalPrefix θ x l₀)`. -/
theorem ofMLPParameters_eval_eq_tailEval {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (θ : A.Parameters) (x : Fin (A.width 0) → ℝ) (l₀ : Fin (L + 1)) :
    A.realize θ x =
      (ofMLPParameters A θ).tailEval A.layerActivation l₀ (A.evalPrefix θ x l₀) := by
  rw [← ofMLPParameters_eval, eval_eq_tailEval, ofMLPParameters_evalPrefix]

/-- **Partial Layer Convexification for `TauCeti.Neuromanifold.MLPSpec`**:
when `partialNonnegPenaltyL1` vanishes on layers `≥ l₀` (`γ > 0`) and hidden activations
`A.activation j` (`l₀ ≤ j`) are globally convex and monotone (with output activation `id`), every
tail output coordinate `u ↦ (ofMLPParameters A θ).tailEval A.layerActivation l₀ u i` is globally
convex in `u`. -/
theorem mlpSpec_convexOn_tailEval_of_partialNonnegPenalty {L : ℕ}
    (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (θ : A.Parameters)
    {γ : ℝ} (hγ : 0 < γ) (l₀ : Fin (L + 1))
    (hpen : partialNonnegPenaltyL1 γ
      (weightIndicesFrom A.width l₀.val) (ofMLPParameters A θ).weightVec = 0)
    (hσ : ∀ j : Fin (L - 1), l₀.val ≤ j.val →
      ConvexOn ℝ Set.univ (A.activation j) ∧ Monotone (A.activation j))
    (i : Fin (A.width (Fin.last L))) :
    ConvexOn ℝ Set.univ
      (fun u ↦ (ofMLPParameters A θ).tailEval A.layerActivation l₀ u i) := by
  refine (ofMLPParameters A θ).convexOn_tailEval_of_partialNonnegPenalty hγ l₀ hpen
    (fun l hl ↦ ?_) i
  by_cases hlt : l.val + 1 < L
  · rw [A.layerActivation_of_lt l hlt]
    exact hσ ⟨l.val, by omega⟩ hl
  · rw [A.layerActivation_of_val_add_one_eq l (by omega)]
    exact ⟨convexOn_id convex_univ, monotone_id⟩

end MLPSpecBridge

end SeqNet

/-! ### 4. Bridge to `Ficnn` -/

namespace Ficnn

section ToSeqNet

variable {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}

/-- Layer-width schedule of length `k + 3` associated with a `Ficnn nIn nOut width`. -/
def seqWidth (nIn nOut : ℕ) (width : Fin (k + 1) → ℕ) : Fin (k + 3) → ℕ :=
  fun a ↦
    if h0 : a.val = 0 then nIn
    else if _ : a.val = k + 2 then nOut
    else width ⟨a.val - 1, by omega⟩

/-- Definitional unfolding of `Optimization.Ficnn.seqWidth`. -/
theorem seqWidth_def (nIn nOut : ℕ) (width : Fin (k + 1) → ℕ) :
    seqWidth nIn nOut width =
      fun a ↦
        if h0 : a.val = 0 then nIn
        else if _ : a.val = k + 2 then nOut
        else width ⟨a.val - 1, by omega⟩ := rfl

/-- Input layer width (`a = 0`) of `Optimization.Ficnn.seqWidth`. -/
@[simp, grind =]
theorem seqWidth_zero (nIn nOut : ℕ) (width : Fin (k + 1) → ℕ) :
    seqWidth nIn nOut width 0 = nIn := rfl

/-- Hidden layer width (`a = j.castSucc.succ`) of `Optimization.Ficnn.seqWidth`. -/
@[simp, grind =]
theorem seqWidth_hidden (nIn nOut : ℕ) (width : Fin (k + 1) → ℕ) (j : Fin (k + 1)) :
    seqWidth nIn nOut width j.castSucc.succ = width j := by
  dsimp [seqWidth]
  have hlast : j.val + 1 ≠ k + 2 := by omega
  exact dite_eq_right hlast

/-- Output layer width (`a = Fin.last (k + 2)`) of `Optimization.Ficnn.seqWidth`. -/
@[simp, grind =]
theorem seqWidth_last (nIn nOut : ℕ) (width : Fin (k + 1) → ℕ) :
    seqWidth nIn nOut width (Fin.last (k + 2)) = nOut := by
  dsimp [seqWidth]
  exact dite_eq_left (rfl : k + 2 = k + 2)

/-- Width specialization of `Optimization.Ficnn.seqWidth` at the input layer (`a.val = 0`). -/
theorem seqWidth_eq_nIn (nIn nOut : ℕ) (width : Fin (k + 1) → ℕ)
    {a : Fin (k + 3)} (ha : a.val = 0) :
    seqWidth nIn nOut width a = nIn := by
  dsimp [seqWidth]
  exact ite_eq_left ha

/-- Width specialization of `Optimization.Ficnn.seqWidth` at the output layer
(`a.val = k + 2`). -/
theorem seqWidth_eq_nOut (nIn nOut : ℕ) (width : Fin (k + 1) → ℕ)
    {a : Fin (k + 3)} (ha : a.val = k + 2) :
    seqWidth nIn nOut width a = nOut := by
  dsimp [seqWidth]
  have h0 : a.val ≠ 0 := by omega
  rw [ite_eq_right h0, dite_eq_left ha]

/-- Width specialization of `Optimization.Ficnn.seqWidth` at hidden layer `j`
(`a.val = j.val + 1`). -/
theorem seqWidth_eq_width (nIn nOut : ℕ) (width : Fin (k + 1) → ℕ)
    {a : Fin (k + 3)} {j : Fin (k + 1)} (haj : a.val = j.val + 1) :
    seqWidth nIn nOut width a = width j := by
  dsimp [seqWidth]
  have h0 : a.val ≠ 0 := by omega
  have hlast : a.val ≠ k + 2 := by omega
  rw [ite_eq_right h0, dite_eq_right hlast]
  congr 1
  exact Fin.ext (by dsimp; omega)

/-- Layerwise activation family for `Ficnn.toSeqNet`: applies `σ` on the `k + 1` hidden layers
and `id` on the linear output layer. -/
def seqAct (σ : ℝ → ℝ) : Fin (k + 2) → ℝ → ℝ :=
  fun l ↦ if l.val < k + 1 then σ else id

/-- Definitional unfolding of `Optimization.Ficnn.seqAct`. -/
theorem seqAct_def (σ : ℝ → ℝ) :
    seqAct (k := k) σ = fun l ↦ if l.val < k + 1 then σ else id := rfl

/-- Hidden-layer activation (`l = j.castSucc`) of `Optimization.Ficnn.seqAct`. -/
@[simp, grind =]
theorem seqAct_castSucc (σ : ℝ → ℝ) (j : Fin (k + 1)) :
    seqAct (k := k) σ j.castSucc = σ := by
  dsimp [seqAct]
  exact ite_eq_left j.isLt

/-- Output-layer activation (`l = Fin.last (k + 1)`) of `Optimization.Ficnn.seqAct`. -/
@[simp, grind =]
theorem seqAct_last (σ : ℝ → ℝ) :
    seqAct (k := k) σ (Fin.last (k + 1)) = id := by
  dsimp [seqAct]
  exact ite_eq_right (lt_irrefl (k + 1))

private lemma seqAct_eq_of_lt (σ : ℝ → ℝ) {l : Fin (k + 2)} (hl : l.val < k + 1) :
    seqAct (k := k) σ l = σ :=
  ite_eq_left hl

private lemma seqAct_eq_of_last (σ : ℝ → ℝ) {l : Fin (k + 2)} (hl : l.val = k + 1) :
    seqAct (k := k) σ l = id := by
  dsimp [seqAct]
  rw [hl]
  exact ite_eq_right (lt_irrefl (k + 1))

/-- View a skip-free `Ficnn nIn nOut width` as a sequential `SeqNet (seqWidth nIn nOut width)`.
-/
def toSeqNet (net : Ficnn nIn nOut width) : SeqNet (seqWidth nIn nOut width) where
  weight l :=
    if h0 : l.val = 0 then
      Matrix.reindex
        (finCongr (seqWidth_eq_width nIn nOut width (j := 0) (by dsimp; omega)).symm)
        (finCongr (seqWidth_eq_nIn nIn nOut width (a := l.castSucc) h0).symm)
        net.firstSkip
    else if hlast : l.val = k + 1 then
      Matrix.reindex
        (finCongr (seqWidth_eq_nOut nIn nOut width (a := l.succ) (by dsimp; omega)).symm)
        (finCongr (seqWidth_eq_width nIn nOut width (a := l.castSucc) (j := Fin.last k)
          (by dsimp; omega)).symm)
        net.outWeight
    else
      let r : Fin k := ⟨l.val - 1, by omega⟩
      Matrix.reindex
        (finCongr (seqWidth_eq_width nIn nOut width (a := l.succ) (j := r.succ)
          (by dsimp [r]; omega)).symm)
        (finCongr (seqWidth_eq_width nIn nOut width (a := l.castSucc) (j := r.castSucc)
          (by dsimp [r]; omega)).symm)
        (net.interWeight r)
  bias l :=
    if h0 : l.val = 0 then
      net.firstBias ∘ Fin.cast (seqWidth_eq_width nIn nOut width (j := 0) (by dsimp; omega))
    else if hlast : l.val = k + 1 then
      net.outBias ∘ Fin.cast (seqWidth_eq_nOut nIn nOut width (a := l.succ) (by dsimp; omega))
    else
      let r : Fin k := ⟨l.val - 1, by omega⟩
      net.interBias r ∘ Fin.cast (seqWidth_eq_width nIn nOut width (a := l.succ) (j := r.succ)
        (by dsimp [r]; omega))

/-- Definitional unfolding of `Optimization.Ficnn.toSeqNet`. -/
theorem toSeqNet_def (net : Ficnn nIn nOut width) :
    net.toSeqNet =
      { weight := fun l ↦
          if h0 : l.val = 0 then
            Matrix.reindex
              (finCongr (seqWidth_eq_width nIn nOut width (j := 0) (by dsimp; omega)).symm)
              (finCongr (seqWidth_eq_nIn nIn nOut width (a := l.castSucc) h0).symm)
              net.firstSkip
          else if hlast : l.val = k + 1 then
            Matrix.reindex
              (finCongr (seqWidth_eq_nOut nIn nOut width (a := l.succ) (by dsimp; omega)).symm)
              (finCongr (seqWidth_eq_width nIn nOut width (a := l.castSucc) (j := Fin.last k)
                (by dsimp; omega)).symm)
              net.outWeight
          else
            let r : Fin k := ⟨l.val - 1, by omega⟩
            Matrix.reindex
              (finCongr (seqWidth_eq_width nIn nOut width (a := l.succ) (j := r.succ)
                (by dsimp [r]; omega)).symm)
              (finCongr (seqWidth_eq_width nIn nOut width (a := l.castSucc) (j := r.castSucc)
                (by dsimp [r]; omega)).symm)
              (net.interWeight r)
        bias := fun l ↦
          if h0 : l.val = 0 then
            net.firstBias ∘
              Fin.cast (seqWidth_eq_width nIn nOut width (j := 0) (by dsimp; omega))
          else if hlast : l.val = k + 1 then
            net.outBias ∘ Fin.cast (seqWidth_eq_nOut nIn nOut width (a := l.succ) (by dsimp; omega))
          else
            let r : Fin k := ⟨l.val - 1, by omega⟩
            net.interBias r ∘ Fin.cast (seqWidth_eq_width nIn nOut width (a := l.succ)
              (j := r.succ) (by dsimp [r]; omega)) } := rfl

private def expectedSeqPrefix (net : Ficnn nIn nOut width) (σ : ℝ → ℝ) (x : Fin nIn → ℝ)
    (a : Fin (k + 3)) : Fin (seqWidth nIn nOut width a) → ℝ :=
  if h0 : a.val = 0 then
    x ∘ Fin.cast (seqWidth_eq_nIn nIn nOut width h0)
  else if hlast : a.val = k + 2 then
    net.eval σ x ∘ Fin.cast (seqWidth_eq_nOut nIn nOut width hlast)
  else
    let j : Fin (k + 1) := ⟨a.val - 1, by omega⟩
    net.evalHidden σ x j ∘ Fin.cast (seqWidth_eq_width nIn nOut width
      (show a.val = j.val + 1 by dsimp [j]; omega))

private lemma reindex_mulVec_cast {m m' n n' : ℕ}
    (hm : m' = m) (hn : n' = n) (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    Matrix.reindex (finCongr hm.symm) (finCongr hn.symm) A *ᵥ (v ∘ Fin.cast hn) =
      (A *ᵥ v) ∘ Fin.cast hm := by
  ext i'
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    Function.comp_apply]
  refine Fintype.sum_equiv (finCongr hn) _ _ fun j' ↦ ?_
  simp

private lemma evalHidden_cast_congr (net : Ficnn nIn nOut width) (σ : ℝ → ℝ) (x : Fin nIn → ℝ)
    {a : Fin (k + 3)} {j₁ j₂ : Fin (k + 1)} (hj : j₁ = j₂)
    (h₁ : seqWidth nIn nOut width a = width j₁) (h₂ : seqWidth nIn nOut width a = width j₂) :
    net.evalHidden σ x j₁ ∘ Fin.cast h₁ = net.evalHidden σ x j₂ ∘ Fin.cast h₂ := by
  subst hj
  rfl

private lemma toSeqNet_evalPrefix_aux (net : Ficnn nIn nOut width) (hsf : net.IsSkipFree)
    (σ : ℝ → ℝ) (x : Fin nIn → ℝ) (a : Fin (k + 3)) :
    net.toSeqNet.evalPrefix (seqAct σ) (x ∘ Fin.cast (seqWidth_zero nIn nOut width)) a =
      expectedSeqPrefix net σ x a := by
  induction a using Fin.induction with
  | zero =>
    ext i
    rw [SeqNet.evalPrefix_zero]
    dsimp only [expectedSeqPrefix]
    have h00 : (0 : Fin (k + 3)).val = 0 := rfl
    rw [dite_eq_left h00]
  | succ l ih =>
    ext i
    rw [SeqNet.evalPrefix_succ, ih]
    dsimp only
    rw [Pi.add_apply]
    dsimp only [toSeqNet, expectedSeqPrefix]
    by_cases h0 : l.val = 0
    · have h0_cast : (l.castSucc : Fin (k + 3)).val = 0 := h0
      have h0_succ : (l.succ : Fin (k + 3)).val ≠ 0 := by dsimp; omega
      have hlast_succ : (l.succ : Fin (k + 3)).val ≠ k + 2 := by dsimp; omega
      rw [dite_eq_left h0, dite_eq_left h0, dite_eq_left h0_cast,
        dite_eq_right h0_succ, dite_eq_right hlast_succ]
      have hact : seqAct (k := k) σ l = σ := seqAct_eq_of_lt σ (by omega)
      rw [hact, Function.comp_apply,
        reindex_mulVec_cast
          (seqWidth_eq_width nIn nOut width (a := l.succ) (j := 0) (by dsimp; omega))]
      have hj0 : (⟨(l.succ : Fin (k + 3)).val - 1, by omega⟩ : Fin (k + 1)) = 0 :=
        Fin.ext (by dsimp; omega)
      rw [evalHidden_cast_congr net σ x hj0 _
        (seqWidth_eq_width nIn nOut width (a := l.succ) (j := 0) (by dsimp; omega))]
      simp only [Function.comp_apply, evalHidden_zero, Pi.add_apply]
    · by_cases hlast : l.val = k + 1
      · have h0_cast : (l.castSucc : Fin (k + 3)).val ≠ 0 := h0
        have hlast_cast : (l.castSucc : Fin (k + 3)).val ≠ k + 2 := by dsimp; omega
        have h0_succ : (l.succ : Fin (k + 3)).val ≠ 0 := by dsimp; omega
        have hlast_succ : (l.succ : Fin (k + 3)).val = k + 2 := by dsimp; omega
        rw [dite_eq_right h0, dite_eq_left hlast, dite_eq_right h0, dite_eq_left hlast,
          dite_eq_right h0_cast, dite_eq_right hlast_cast,
          dite_eq_right h0_succ, dite_eq_left hlast_succ]
        have hact : seqAct (k := k) σ l = id := seqAct_eq_of_last σ hlast
        have hj : (⟨(l.castSucc : Fin (k + 3)).val - 1, by omega⟩ : Fin (k + 1)) =
            Fin.last k := Fin.ext (by dsimp; omega)
        rw [hact, evalHidden_cast_congr net σ x hj _
          (seqWidth_eq_width nIn nOut width (a := l.castSucc) (j := Fin.last k)
            (by dsimp; omega)),
          Function.comp_apply,
          reindex_mulVec_cast
            (seqWidth_eq_nOut nIn nOut width (a := l.succ) (by dsimp; omega))]
        simp only [id_eq, Function.comp_apply, eval_apply, hsf.2, Matrix.zero_mulVec,
          add_zero, Pi.add_apply]
      · have h0_cast : (l.castSucc : Fin (k + 3)).val ≠ 0 := h0
        have hlast_cast : (l.castSucc : Fin (k + 3)).val ≠ k + 2 := by dsimp; omega
        have h0_succ : (l.succ : Fin (k + 3)).val ≠ 0 := by dsimp; omega
        have hlast_succ : (l.succ : Fin (k + 3)).val ≠ k + 2 := by dsimp; omega
        rw [dite_eq_right h0, dite_eq_right hlast, dite_eq_right h0, dite_eq_right hlast,
          dite_eq_right h0_cast, dite_eq_right hlast_cast,
          dite_eq_right h0_succ, dite_eq_right hlast_succ]
        have hact : seqAct (k := k) σ l = σ := seqAct_eq_of_lt σ (by omega)
        let r : Fin k := ⟨l.val - 1, by omega⟩
        have hj1 : (⟨(l.castSucc : Fin (k + 3)).val - 1, by omega⟩ : Fin (k + 1)) =
            r.castSucc := Fin.ext rfl
        have hj2 : (⟨(l.succ : Fin (k + 3)).val - 1, by omega⟩ : Fin (k + 1)) =
            r.succ := Fin.ext (by dsimp [r]; omega)
        rw [hact,
          evalHidden_cast_congr net σ x hj1 _
            (seqWidth_eq_width nIn nOut width (a := l.castSucc) (j := r.castSucc)
              (by dsimp [r]; omega)),
          evalHidden_cast_congr net σ x hj2 _
            (seqWidth_eq_width nIn nOut width (a := l.succ) (j := r.succ)
              (by dsimp [r]; omega)),
          Function.comp_apply,
          reindex_mulVec_cast
            (seqWidth_eq_width nIn nOut width (a := l.succ) (j := r.succ)
              (by dsimp [r]; omega))]
        simp only [Function.comp_apply, evalHidden_succ, hsf.1 r, Matrix.zero_mulVec,
          add_zero, Pi.add_apply]
        rfl

/-- Exact forward-pass correspondence: for any skip-free `Ficnn`, `net.toSeqNet` computes the
same output map as `net.eval` (up to the canonical endpoint casts). -/
theorem toSeqNet_eval (net : Ficnn nIn nOut width) (hsf : net.IsSkipFree)
    (σ : ℝ → ℝ) (x : Fin nIn → ℝ) :
    net.toSeqNet.eval (seqAct σ) (x ∘ Fin.cast (seqWidth_zero nIn nOut width)) ∘
        Fin.cast (seqWidth_last nIn nOut width).symm =
      net.eval σ x := by
  ext j
  rw [Function.comp_apply, SeqNet.eval_apply,
    net.toSeqNet_evalPrefix_aux hsf σ x (Fin.last (k + 2))]
  dsimp only [expectedSeqPrefix]
  have h0 : (Fin.last (k + 2)).val ≠ 0 := by simp
  have hlast : (Fin.last (k + 2)).val = k + 2 := rfl
  rw [dite_eq_right h0, dite_eq_left hlast, Function.comp_apply]
  rfl

/-- Inter-layer and output weight nonnegativity (`net.IsNonnegWeights`) of a `Ficnn` implies
`net.toSeqNet.IsNonnegFrom 1` (nonnegativity on all layers `l ≥ 1`). -/
theorem isNonnegFrom_one_toSeqNet (net : Ficnn nIn nOut width) (hW : net.IsNonnegWeights) :
    net.toSeqNet.IsNonnegFrom 1 := by
  rw [SeqNet.isNonnegFrom_iff]
  intro l hl i j
  have h0 : l.val ≠ 0 := by omega
  dsimp only [toSeqNet]
  rw [dite_eq_right h0]
  by_cases hlast : l.val = k + 1
  · rw [dite_eq_left hlast]
    exact hW.2 _ _
  · rw [dite_eq_right hlast]
    exact hW.1 ⟨l.val - 1, by omega⟩ _ _

/-- If in addition `net.firstSkip` is entrywise nonnegative, then `net.toSeqNet.IsNonneg` holds. -/
theorem isNonneg_toSeqNet (net : Ficnn nIn nOut width) (hW : net.IsNonnegWeights)
    (hfirst : ∀ i j, 0 ≤ net.firstSkip i j) :
    net.toSeqNet.IsNonneg := by
  rw [SeqNet.isNonneg_iff]
  intro l i j
  by_cases h0 : l.val = 0
  · dsimp only [toSeqNet]
    rw [dite_eq_left h0]
    exact hfirst _ _
  · exact net.isNonnegFrom_one_toSeqNet hW l (by omega) i j

end ToSeqNet

end Ficnn

/-! ### 5. Concrete `Fin 2` Witnesses -/

section Witnesses

private lemma not_convexOn_univ_of_witness {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f : E → ℝ} (x y : E)
    (hlt : (f x + f y) / 2 < f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)) :
    ¬ ConvexOn ℝ Set.univ f := by
  intro hconv
  have hineq := hconv.2 (Set.mem_univ x) (Set.mem_univ y)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hineq
  linarith

/-- Positive witness on `Fin 2`: a 2-layer ReLU `SeqNet` whose layer `0` has negative weights
(`-1`, so global weight nonnegativity fails), while layer `1` has vanishing `partialNonnegPenaltyL1`
so `tailEval` is globally convex in the hidden representation `u`. -/
theorem exists_seqNet_fin2_partial_convex_witness :
    ∃ (net : SeqNet (L := 2) (fun _ : Fin 3 ↦ 2)),
      ¬ net.IsNonneg ∧
      0 < nonnegPenaltyL1 1 net.weightVec ∧
      partialNonnegPenaltyL1 1 (SeqNet.weightIndicesFrom (fun _ : Fin 3 ↦ 2) 1)
        net.weightVec = 0 ∧
      ∀ i : Fin 2, ConvexOn ℝ Set.univ
        (fun u ↦ net.tailEval (fun _ ↦ Real.relu) 1 u i) := by
  let I2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 0
  let negI2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then -1 else 0
  let net : SeqNet (L := 2) (fun _ : Fin 3 ↦ 2) :=
    { weight := fun l ↦ match l with | 0 => negI2 | 1 => I2
      bias := fun _ ↦ 0 }
  have hnot : ¬ net.IsNonneg := by
    intro hW
    have h00 : (0 : ℝ) ≤ net.weight 0 0 0 := (SeqNet.isNonneg_iff net).mp hW 0 0 0
    simp only [net, negI2, Matrix.of_apply, ↓reduceIte] at h00
    norm_num at h00
  have hpos : 0 < nonnegPenaltyL1 1 net.weightVec := by
    rw [nonnegPenaltyL1_def, one_mul]
    refine negPartL1_pos_of_lt ⟨⟨0, 0, 0⟩, ?_⟩
    simp only [SeqNet.weightVec_apply, net, negI2, Matrix.of_apply, ↓reduceIte]
    norm_num
  have hpen : partialNonnegPenaltyL1 1
      (SeqNet.weightIndicesFrom (fun _ : Fin 3 ↦ 2) 1) net.weightVec = 0 := by
    rw [partialNonnegPenaltyL1_eq_zero_iff (by norm_num)]
    rintro ⟨l, i, j⟩ hmem
    rw [SeqNet.mem_weightIndicesFrom_iff] at hmem
    fin_cases l
    · simp at hmem
    · change 0 ≤ I2 i j
      simp only [I2, Matrix.of_apply]
      split_ifs <;> norm_num
  exact ⟨net, hnot, hpos, hpen,
    fun i ↦ net.convexOn_tailEval_relu_of_partialNonnegPenalty (by norm_num) 1 hpen i⟩

/-- Positive and sharpness witness on `Fin 2`: a 4-layer ReLU `SeqNet` whose layer `2` has
negative weights (`-1`), so `x ↦ net.eval (fun _ ↦ Real.relu) x 0` is strictly nonconvex in `x`
and `tailEval` from layer `1` has positive penalty and fails convexity, whereas at cutoff `l₀ = 3`
`partialNonnegPenaltyL1` vanishes and `u ↦ net.tailEval (fun _ ↦ Real.relu) 3 u i` is globally
convex in the hidden representation `u`. -/
theorem exists_seqNet_fin2_nonconvex_eval_partial_convex_witness :
    ∃ (net : SeqNet (L := 4) (fun _ : Fin 5 ↦ 2)),
      ¬ ConvexOn ℝ Set.univ (fun x : Fin 2 → ℝ ↦ net.eval (fun _ ↦ Real.relu) x 0) ∧
      0 < partialNonnegPenaltyL1 1 (SeqNet.weightIndicesFrom (fun _ : Fin 5 ↦ 2) 1)
        net.weightVec ∧
      ¬ ConvexOn ℝ Set.univ (fun u ↦ net.tailEval (fun _ ↦ Real.relu) 1 u 0) ∧
      partialNonnegPenaltyL1 1 (SeqNet.weightIndicesFrom (fun _ : Fin 5 ↦ 2) 3)
        net.weightVec = 0 ∧
      ∀ i : Fin 2, ConvexOn ℝ Set.univ
        (fun u ↦ net.tailEval (fun _ ↦ Real.relu) 3 u i) := by
  let I2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 0
  let negI2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then -1 else 0
  let e0 : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let net : SeqNet (L := 4) (fun _ : Fin 5 ↦ 2) :=
    { weight := fun l ↦ match l with | 0 => I2 | 1 => I2 | 2 => negI2 | 3 => I2
      bias := fun l ↦ match l with | 0 => 0 | 1 => 0 | 2 => e0 | 3 => 0 }
  have htail : ∀ u : Fin 2 → ℝ,
      net.tailEval (fun _ ↦ Real.relu) 1 u 0 = Real.relu (1 - Real.relu (u 0)) := fun u ↦ by
    rw [SeqNet.tailEval_apply,
      show Fin.last 4 = (3 : Fin 4).succ from rfl,
      SeqNet.evalPrefixFrom_succ_of_le _ _ _ (by simp),
      show (3 : Fin 4).castSucc = (2 : Fin 4).succ from rfl,
      SeqNet.evalPrefixFrom_succ_of_le _ _ _ (by simp),
      show (2 : Fin 4).castSucc = (1 : Fin 4).succ from rfl,
      SeqNet.evalPrefixFrom_succ_of_le _ _ _ (by simp),
      show (1 : Fin 4).castSucc = (1 : Fin 5) from rfl,
      SeqNet.evalPrefixFrom_self]
    simp only [net, I2, negI2, e0, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Pi.add_apply, Pi.zero_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
      one_ne_zero, zero_ne_one, one_mul, zero_mul, add_zero, zero_add]
    rw [Real.relu_of_nonneg (Real.relu_nonneg _)]
    ring_nf
  have heval : ∀ x : Fin 2 → ℝ,
      net.eval (fun _ ↦ Real.relu) x 0 = Real.relu (1 - Real.relu (x 0)) := fun x ↦ by
    rw [net.eval_eq_tailEval (fun _ ↦ Real.relu) x 1, htail,
      show (1 : Fin 5) = (0 : Fin 4).succ from rfl, SeqNet.evalPrefix_succ,
      show (0 : Fin 4).castSucc = (0 : Fin 5) from rfl, SeqNet.evalPrefix_zero]
    simp only [net, I2, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply,
      Pi.zero_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, zero_ne_one,
      one_mul, zero_mul, add_zero]
    rw [Real.relu_of_nonneg (Real.relu_nonneg _)]
  have hnonconv_eval : ¬ ConvexOn ℝ Set.univ
      (fun x : Fin 2 → ℝ ↦ net.eval (fun _ ↦ Real.relu) x 0) := by
    let x : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 0
    let y : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    refine not_convexOn_univ_of_witness x y ?_
    simp only [heval, x, y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue, ↓reduceIte]
    norm_num [Real.relu_def]
  have hpos1 : 0 < partialNonnegPenaltyL1 1
      (SeqNet.weightIndicesFrom (fun _ : Fin 5 ↦ 2) 1) net.weightVec := by
    rw [partialNonnegPenaltyL1_def, one_mul]
    have hmem : (⟨2, 0, 0⟩ : SeqNet.WeightIdx (fun _ : Fin 5 ↦ 2)) ∈
        SeqNet.weightIndicesFrom (fun _ : Fin 5 ↦ 2) 1 := by
      rw [SeqNet.mem_weightIndicesFrom_iff]; simp
    have hlt : net.weightVec ⟨2, 0, 0⟩ < 0 := by
      simp only [SeqNet.weightVec_apply, net, negI2, Matrix.of_apply, ↓reduceIte]; norm_num
    exact lt_of_lt_of_le (relu_neg_pos_of_lt hlt)
      (Finset.single_le_sum (fun j _ ↦ Real.relu_nonneg (-net.weightVec j)) hmem)
  have hnonconv_tail : ¬ ConvexOn ℝ Set.univ
      (fun u ↦ net.tailEval (fun _ ↦ Real.relu) 1 u 0) := by
    let u : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 0
    let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    refine not_convexOn_univ_of_witness u v ?_
    simp only [htail, u, v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue, ↓reduceIte]
    norm_num [Real.relu_def]
  have hpen3 : partialNonnegPenaltyL1 1
      (SeqNet.weightIndicesFrom (fun _ : Fin 5 ↦ 2) 3) net.weightVec = 0 := by
    rw [partialNonnegPenaltyL1_eq_zero_iff (by norm_num)]
    rintro ⟨l, i, j⟩ hmem
    rw [SeqNet.mem_weightIndicesFrom_iff] at hmem
    fin_cases l
    · simp at hmem
    · simp at hmem
    · simp at hmem
    · change 0 ≤ I2 i j
      simp only [I2, Matrix.of_apply]
      split_ifs <;> norm_num
  exact ⟨net, hnonconv_eval, hpos1, hnonconv_tail, hpen3,
    fun i ↦ net.convexOn_tailEval_relu_of_partialNonnegPenalty (by norm_num) 3 hpen3 i⟩

end Witnesses

end Optimization
