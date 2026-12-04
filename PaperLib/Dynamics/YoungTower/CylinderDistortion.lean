module

public import PaperLib.Dynamics.YoungTower.GibbsMarkov
public import Mathlib.Dynamics.Ergodic.Ergodic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Multi-Step Cylinder Distortion and Unconditional Ergodicity of Gibbs–Markov Maps

Develops multi-step cylinder pieces, multi-step inverse branches, reference Jacobian cocycles,
uniform Rényi log-Lipschitz distortion bounds, and unconditional ergodicity `(Ergodic f νbar)` for
countable full-branch Gibbs–Markov maps under standard Lean axioms.

## Main declarations

- `Dynamics.wordPiece`: multi-step cylinder piece `P_w ⊆ Q` associated with `w : List J`.
- `Dynamics.IsFullBranchGibbsMarkov.wordBranch`: multi-step inverse branch `g_w : Q → Q`.
- `Dynamics.IsFullBranchGibbsMarkov.jacFun`, `Dynamics.IsFullBranchGibbsMarkov.jacDist`,
  `Dynamics.IsFullBranchGibbsMarkov.wordJacobian`, `Dynamics.IsFullBranchGibbsMarkov.renyiConst`:
  chosen reference Jacobian, distortion constant, multi-step Jacobian cocycle, and global Rényi
  distortion factor.
- `Dynamics.IsFullBranchGibbsMarkov.abs_log_wordJacobian_sub_le`,
  `Dynamics.IsFullBranchGibbsMarkov.wordJacobian_bounds_of_measureReal`,
  `Dynamics.IsFullBranchGibbsMarkov.measureReal_inv_wordPiece_inter_ge`: uniform Rényi distortion
  and cylinder mixing lower bound.
- `Dynamics.IsFullBranchGibbsMarkov.ergodic`: unconditional ergodicity of `(f, νbar)`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Dynamics

section CylindersAndErgodicity

/-- Multi-step cylinder piece `P_w ⊆ Q` associated with a finite word `w : List J`. -/
@[expose] def wordPiece {Q J : Type*} (f : Q → Q) (P : J → Set Q) : List J → Set Q
  | [] => Set.univ
  | j :: w => P j ∩ f ⁻¹' wordPiece f P w

@[simp] lemma wordPiece_nil {Q J : Type*} (f : Q → Q) (P : J → Set Q) :
    wordPiece f P ([] : List J) = Set.univ := rfl

@[simp] lemma wordPiece_cons {Q J : Type*} (f : Q → Q) (P : J → Set Q) (j : J) (w : List J) :
    wordPiece f P (j :: w) = P j ∩ f ⁻¹' wordPiece f P w := rfl

lemma wordPiece_append {Q J : Type*} (f : Q → Q) (P : J → Set Q) :
    ∀ (w₁ w₂ : List J),
      wordPiece f P (w₁ ++ w₂) = wordPiece f P w₁ ∩ f^[w₁.length] ⁻¹' wordPiece f P w₂
  | [], _ => by simp
  | j :: w₁, w₂ => by
    ext x
    simp only [List.cons_append, wordPiece_cons, Set.mem_inter_iff, Set.mem_preimage,
      wordPiece_append f P w₁ w₂, List.length_cons, Function.iterate_succ_apply]
    tauto

lemma measurableSet_wordPiece {Q J : Type*} [MeasurableSpace Q] {f : Q → Q} {P : J → Set Q}
    (hf : Measurable f) (hP : ∀ j, MeasurableSet (P j)) :
    ∀ w : List J, MeasurableSet (wordPiece f P w)
  | [] => MeasurableSet.univ
  | j :: w => (hP j).inter (hf (measurableSet_wordPiece hf hP w))

lemma pairwise_disjoint_wordPiece_length {Q J : Type*} {f : Q → Q} {P : J → Set Q}
    (hdisj : Pairwise (Disjoint on P)) :
    ∀ (n : ℕ), Pairwise (Disjoint on fun w : { w : List J // w.length = n } ↦ wordPiece f P w.1)
  | 0 => fun ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ hne ↦ by
    cases w₁ with
    | nil => cases w₂ with | nil => exact False.elim (hne rfl) | cons _ _ => simp at hw₂
    | cons _ _ => simp at hw₁
  | n + 1 => fun ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ hne ↦ by
    cases w₁ with
    | nil => simp at hw₁
    | cons j₁ u₁ =>
      cases w₂ with
      | nil => simp at hw₂
      | cons j₂ u₂ =>
        change Disjoint (wordPiece f P (j₁ :: u₁)) (wordPiece f P (j₂ :: u₂))
        rw [Set.disjoint_left]
        rintro x ⟨hxP₁, hxf₁⟩ ⟨hxP₂, hxf₂⟩
        by_cases hj : j₁ = j₂
        · subst hj
          have hu_ne : (⟨u₁, Nat.succ.inj hw₁⟩ : { w : List J // w.length = n }) ≠
              ⟨u₂, Nat.succ.inj hw₂⟩ := fun heq ↦
            hne (Subtype.ext (congrArg (List.cons j₁) (congrArg Subtype.val heq)))
          exact Set.disjoint_left.mp
            (pairwise_disjoint_wordPiece_length (f := f) hdisj n hu_ne) hxf₁ hxf₂
        · exact Set.disjoint_left.mp (hdisj hj) hxP₁ hxP₂

lemma iUnion_wordPiece_length {Q J : Type*} {f : Q → Q} {P : J → Set Q}
    (hU : (⋃ j, P j) = Set.univ) :
    ∀ n : ℕ, (⋃ w : { w : List J // w.length = n }, wordPiece f P w.1) = Set.univ
  | 0 => Set.eq_univ_of_forall fun _ ↦ Set.mem_iUnion.mpr ⟨⟨[], rfl⟩, trivial⟩
  | n + 1 => Set.eq_univ_of_forall fun x ↦ by
    rcases Set.mem_iUnion.mp (hU ▸ Set.mem_univ x) with ⟨j, hj⟩
    have hfx : f x ∈ ⋃ u : { w : List J // w.length = n }, wordPiece f P u.1 :=
      (iUnion_wordPiece_length (f := f) hU n).symm ▸ Set.mem_univ (f x)
    rcases Set.mem_iUnion.mp hfx with ⟨⟨u, hu⟩, hfu⟩
    exact Set.mem_iUnion.mpr ⟨⟨j :: u, congrArg Nat.succ hu⟩, hj, hfu⟩

lemma le_separationTime_of_mem_wordPiece {Q J : Type*} {f : Q → Q} {P : J → Set Q} :
    ∀ {w : List J} {x y : Q},
      x ∈ wordPiece f P w → y ∈ wordPiece f P w →
      (w.length : ℕ∞) ≤ separationTime f P x y
  | [], _, _, _, _ => by simp
  | j :: w, _, _, ⟨hxP, hxf⟩, ⟨hyP, hyf⟩ => by
    rw [separationTime_of_samePartitionPiece ⟨j, hxP, hyP⟩, List.length_cons, Nat.cast_add,
      Nat.cast_one, add_comm (w.length : ℕ∞) 1]
    exact add_le_add_right (le_separationTime_of_mem_wordPiece hxf hyf) 1

namespace IsFullBranchGibbsMarkov

variable {Q J : Type*} [MetricSpace Q] [CompleteSpace Q]
  [MeasurableSpace Q] [BorelSpace Q] [Countable J] [Nonempty J]
  {f : Q → Q} {m νbar : Measure Q} {P : J → Set Q} {β : ℝ}

/-- Multi-step inverse branch `g_w : Q → Q` associated with a word `w : List J`. -/
@[expose] noncomputable def wordBranch (h : IsFullBranchGibbsMarkov f m νbar P β) :
    List J → Q → Q
  | [] => id
  | j :: w => fun y ↦ h.inverseBranch j (h.wordBranch w y)

@[simp] lemma wordBranch_nil (h : IsFullBranchGibbsMarkov f m νbar P β) (y : Q) :
    h.wordBranch [] y = y := rfl

@[simp] lemma wordBranch_cons (h : IsFullBranchGibbsMarkov f m νbar P β) (j : J) (w : List J)
    (y : Q) : h.wordBranch (j :: w) y = h.inverseBranch j (h.wordBranch w y) := rfl

lemma wordBranch_append (h : IsFullBranchGibbsMarkov f m νbar P β) :
    ∀ (w₁ w₂ : List J) (y : Q),
      h.wordBranch (w₁ ++ w₂) y = h.wordBranch w₁ (h.wordBranch w₂ y)
  | [], _, _ => rfl
  | j :: w₁, w₂, y => by simp [wordBranch_append h w₁ w₂ y]

lemma wordBranch_mem (h : IsFullBranchGibbsMarkov f m νbar P β) :
    ∀ (w : List J) (y : Q), h.wordBranch w y ∈ wordPiece f P w
  | [], _ => trivial
  | j :: w, y => ⟨h.inverseBranch_mem j _, by
      simpa [h.apply_inverseBranch] using h.wordBranch_mem w y⟩

lemma iterate_wordBranch (h : IsFullBranchGibbsMarkov f m νbar P β) :
    ∀ (w : List J) (y : Q), f^[w.length] (h.wordBranch w y) = y
  | [], _ => rfl
  | j :: w, y => by
    rw [List.length_cons, Function.iterate_succ_apply, wordBranch_cons, h.apply_inverseBranch]
    exact h.iterate_wordBranch w y

lemma wordBranch_iterate (h : IsFullBranchGibbsMarkov f m νbar P β) :
    ∀ {w : List J} {x : Q}, x ∈ wordPiece f P w → h.wordBranch w (f^[w.length] x) = x
  | [], _, _ => rfl
  | j :: w, _, ⟨hxP, hxf⟩ => by
    rw [List.length_cons, Function.iterate_succ_apply, wordBranch_cons,
      h.wordBranch_iterate hxf, h.inverseBranch_apply j hxP]

lemma invOn_wordBranch (h : IsFullBranchGibbsMarkov f m νbar P β) (w : List J) :
    Set.InvOn (h.wordBranch w) (f^[w.length]) (wordPiece f P w) Set.univ :=
  ⟨fun _ hx ↦ h.wordBranch_iterate hx, fun y _ ↦ h.iterate_wordBranch w y⟩

lemma dist_wordBranch (h : IsFullBranchGibbsMarkov f m νbar P β) :
    ∀ (w : List J) (u v : Q), dist (h.wordBranch w u) (h.wordBranch w v) = β ^ w.length * dist u v
  | [], _, _ => by simp
  | j :: w, u, v => by
    rw [wordBranch_cons, wordBranch_cons, h.dist_inverseBranch, h.dist_wordBranch w u v,
      List.length_cons, pow_succ']; ring

lemma continuous_wordBranch (h : IsFullBranchGibbsMarkov f m νbar P β) (w : List J) :
    Continuous (h.wordBranch w) := by
  induction w with
  | nil => exact continuous_id
  | cons j _ ih => exact (h.continuous_inverseBranch j).comp ih

lemma measurable_wordBranch (h : IsFullBranchGibbsMarkov f m νbar P β) (w : List J) :
    Measurable (h.wordBranch w) := (h.continuous_wordBranch w).measurable

lemma dist_le_of_mem_wordPiece (h : IsFullBranchGibbsMarkov f m νbar P β) {w : List J} {x y : Q}
    (hx : x ∈ wordPiece f P w) (hy : y ∈ wordPiece f P w) :
    dist x y ≤ β ^ w.length := by
  rw [h.dist_eq_symbolic]
  exact (symbolicDist_le_pow_iff h.beta_pos h.beta_lt_one x y w.length).mpr
    (le_separationTime_of_mem_wordPiece hx hy)

/-- Chosen positive log-Lipschitz Borel Jacobian `ζ : Q → ℝ` of `(f, m)`. -/
noncomputable def jacFun (h : IsFullBranchGibbsMarkov f m νbar P β) : Q → ℝ :=
  Classical.choose h.exists_jacobian

/-- Distortion constant `Cdist ≥ 0` associated with `h.jacFun`. -/
noncomputable def jacDist (h : IsFullBranchGibbsMarkov f m νbar P β) : ℝ :=
  Classical.choose (Classical.choose_spec h.exists_jacobian)

lemma jacFun_spec (h : IsFullBranchGibbsMarkov f m νbar P β) :
    Measurable h.jacFun ∧ 0 ≤ h.jacDist ∧ (∀ x, 0 < h.jacFun x) ∧
      (∀ j, ∀ x ∈ P j, ∀ y ∈ P j,
        |Real.log (h.jacFun x) - Real.log (h.jacFun y)| ≤ h.jacDist * dist x y) ∧
      (∀ j (g : Q → Q), Set.InvOn g f (P j) Set.univ →
        ∀ B, MeasurableSet B →
          m (P j ∩ f ⁻¹' B) = ∫⁻ y in B, ENNReal.ofReal (h.jacFun (g y)) ∂m) :=
  Classical.choose_spec (Classical.choose_spec h.exists_jacobian)

/-- Multi-step reference Jacobian cocycle along `h.wordBranch w`. -/
@[expose] noncomputable def wordJacobian (h : IsFullBranchGibbsMarkov f m νbar P β) :
    List J → Q → ℝ
  | [] => fun _ ↦ 1
  | j :: w => fun y ↦ h.jacFun (h.wordBranch (j :: w) y) * h.wordJacobian w y

@[simp] lemma wordJacobian_nil (h : IsFullBranchGibbsMarkov f m νbar P β) (y : Q) :
    h.wordJacobian [] y = 1 := rfl

@[simp] lemma wordJacobian_cons (h : IsFullBranchGibbsMarkov f m νbar P β) (j : J) (w : List J)
    (y : Q) : h.wordJacobian (j :: w) y = h.jacFun (h.wordBranch (j :: w) y) * h.wordJacobian w y :=
  rfl

lemma wordJacobian_append (h : IsFullBranchGibbsMarkov f m νbar P β) :
    ∀ (w₁ w₂ : List J) (y : Q),
      h.wordJacobian (w₁ ++ w₂) y = h.wordJacobian w₁ (h.wordBranch w₂ y) * h.wordJacobian w₂ y
  | [], _, _ => by simp
  | j :: w₁, w₂, y => by
    rw [List.cons_append, wordJacobian_cons, wordJacobian_cons, ← List.cons_append,
      h.wordBranch_append (j :: w₁) w₂ y, h.wordJacobian_append w₁ w₂ y, mul_assoc]

lemma wordJacobian_pos (h : IsFullBranchGibbsMarkov f m νbar P β) :
    ∀ (w : List J) (y : Q), 0 < h.wordJacobian w y
  | [], _ => zero_lt_one
  | _ :: w, y => mul_pos (h.jacFun_spec.2.2.1 _) (h.wordJacobian_pos w y)

lemma measurable_wordJacobian (h : IsFullBranchGibbsMarkov f m νbar P β) :
    ∀ w : List J, Measurable (h.wordJacobian w)
  | [] => measurable_const
  | j :: w => (h.jacFun_spec.1.comp (h.measurable_wordBranch (j :: w))).mul
      (h.measurable_wordJacobian w)

private lemma setLIntegral_withDensity_mul {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s : Set α} (hs : MeasurableSet s) {w φ : α → ℝ≥0∞} (hw : Measurable w) (hφ : Measurable φ) :
    ∫⁻ x in s, φ x ∂(μ.withDensity w) = ∫⁻ x in s, w x * φ x ∂μ := by
  rw [← lintegral_indicator hs, lintegral_withDensity_eq_lintegral_mul₀ hw.aemeasurable
    (hφ.indicator hs).aemeasurable, ← lintegral_indicator hs]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ s <;> simp [hx]

lemma setLIntegral_comp_inverseBranch (h : IsFullBranchGibbsMarkov f m νbar P β) (j : J)
    {B : Set Q} (hB : MeasurableSet B) {φ : Q → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x in P j ∩ f ⁻¹' B, φ x ∂m =
      ∫⁻ y in B, ENNReal.ofReal (h.jacFun (h.inverseBranch j y)) * φ (h.inverseBranch j y) ∂m := by
  let μ₁ : Measure Q := (m.restrict (P j)).map f
  let μ₂ : Measure Q := m.withDensity (fun y ↦ ENNReal.ofReal (h.jacFun (h.inverseBranch j y)))
  have hμ_eq : μ₁ = μ₂ := Measure.ext fun S hS ↦ by
    rw [Measure.map_apply h.measurable_f hS, Measure.restrict_apply (h.measurable_f hS),
      Set.inter_comm, withDensity_apply _ hS]
    exact h.jacFun_spec.2.2.2.2 j (h.inverseBranch j) (h.invOn_inverseBranch j) S hS
  have h1 : ∫⁻ x in P j ∩ f ⁻¹' B, φ x ∂m =
      ∫⁻ x in P j, (B.indicator fun y ↦ φ (h.inverseBranch j y)) (f x) ∂m := by
    rw [← lintegral_indicator (h.measurableSet_piece j),
      ← lintegral_indicator ((h.measurableSet_piece j).inter (h.measurable_f hB))]
    refine lintegral_congr fun x ↦ ?_
    by_cases hxP : x ∈ P j
    · by_cases hxB : f x ∈ B <;> simp [hxP, hxB, h.inverseBranch_apply j hxP]
    · simp [hxP]
  have h2 : ∫⁻ x in P j, (B.indicator fun y ↦ φ (h.inverseBranch j y)) (f x) ∂m =
      ∫⁻ y in B, φ (h.inverseBranch j y) ∂μ₁ := by
    rw [← lintegral_indicator hB]
    exact (lintegral_map ((hφ.comp (h.measurable_inverseBranch j)).indicator hB)
      h.measurable_f).symm
  rw [h1, h2, hμ_eq]
  exact setLIntegral_withDensity_mul m hB
    (ENNReal.measurable_ofReal.comp (h.jacFun_spec.1.comp (h.measurable_inverseBranch j)))
    (hφ.comp (h.measurable_inverseBranch j))

/-- Exact `ℝ≥0∞` reference-measure change of variables along `h.wordBranch w`. -/
theorem setLIntegral_comp_wordBranch (h : IsFullBranchGibbsMarkov f m νbar P β) :
    ∀ (w : List J) {B : Set Q}, MeasurableSet B → ∀ {φ : Q → ℝ≥0∞}, Measurable φ →
      ∫⁻ x in wordPiece f P w ∩ f^[w.length] ⁻¹' B, φ x ∂m =
        ∫⁻ y in B, ENNReal.ofReal (h.wordJacobian w y) * φ (h.wordBranch w y) ∂m
  | [], _, _, _, _ => by simp
  | j :: w, B, hB, φ, hφ => by
    have heq : wordPiece f P (j :: w) ∩ f^[(j :: w).length] ⁻¹' B =
        P j ∩ f ⁻¹' (wordPiece f P w ∩ f^[w.length] ⁻¹' B) := by
      ext x
      simp only [wordPiece_cons, List.length_cons, Function.iterate_succ_apply,
        Set.mem_inter_iff, Set.mem_preimage]
      tauto
    have hSub : MeasurableSet (wordPiece f P w ∩ f^[w.length] ⁻¹' B) :=
      (measurableSet_wordPiece h.measurable_f h.measurableSet_piece w).inter
        ((h.measurable_f.iterate w.length) hB)
    have hφ' : Measurable (fun z ↦
        ENNReal.ofReal (h.jacFun (h.inverseBranch j z)) * φ (h.inverseBranch j z)) :=
      (ENNReal.measurable_ofReal.comp (h.jacFun_spec.1.comp (h.measurable_inverseBranch j))).mul
        (hφ.comp (h.measurable_inverseBranch j))
    rw [heq, h.setLIntegral_comp_inverseBranch j hSub hφ,
      h.setLIntegral_comp_wordBranch w hB hφ']
    refine setLIntegral_congr_fun hB fun y _ ↦ ?_
    rw [wordJacobian_cons, wordBranch_cons, ENNReal.ofReal_mul (h.jacFun_spec.2.2.1 _).le]; ring

lemma measure_wordPiece_inter_preimage (h : IsFullBranchGibbsMarkov f m νbar P β)
    (w : List J) {B : Set Q} (hB : MeasurableSet B) :
    m (wordPiece f P w ∩ f^[w.length] ⁻¹' B) =
      ∫⁻ y in B, ENNReal.ofReal (h.wordJacobian w y) ∂m := by
  simpa using h.setLIntegral_comp_wordBranch w hB (φ := fun _ ↦ 1) measurable_const

lemma measure_wordPiece_eq_lintegral (h : IsFullBranchGibbsMarkov f m νbar P β) (w : List J) :
    m (wordPiece f P w) = ∫⁻ y, ENNReal.ofReal (h.wordJacobian w y) ∂m := by
  simpa using h.measure_wordPiece_inter_preimage w MeasurableSet.univ

private lemma abs_log_wordJacobian_sub_le_sum (h : IsFullBranchGibbsMarkov f m νbar P β) :
    ∀ (w : List J) (u v : Q),
      |Real.log (h.wordJacobian w u) - Real.log (h.wordJacobian w v)| ≤
        h.jacDist * (∑ k ∈ Finset.range w.length, β ^ (k + 1)) * dist u v
  | [], _, _ => by simp
  | j :: w, u, v => by
    rw [wordJacobian_cons, wordJacobian_cons,
      Real.log_mul (h.jacFun_spec.2.2.1 _).ne' (h.wordJacobian_pos w u).ne',
      Real.log_mul (h.jacFun_spec.2.2.1 _).ne' (h.wordJacobian_pos w v).ne']
    have hsplit : (Real.log (h.jacFun (h.wordBranch (j :: w) u)) + Real.log (h.wordJacobian w u)) -
        (Real.log (h.jacFun (h.wordBranch (j :: w) v)) + Real.log (h.wordJacobian w v)) =
        (Real.log (h.jacFun (h.wordBranch (j :: w) u)) -
          Real.log (h.jacFun (h.wordBranch (j :: w) v))) +
        (Real.log (h.wordJacobian w u) - Real.log (h.wordJacobian w v)) := by ring
    rw [hsplit, List.length_cons, Finset.sum_range_succ]
    have hhead : |Real.log (h.jacFun (h.wordBranch (j :: w) u)) -
        Real.log (h.jacFun (h.wordBranch (j :: w) v))| ≤
        h.jacDist * β ^ (w.length + 1) * dist u v :=
      (h.jacFun_spec.2.2.2.1 j (h.wordBranch (j :: w) u) (h.inverseBranch_mem j _)
        (h.wordBranch (j :: w) v) (h.inverseBranch_mem j _)).trans_eq
        (by rw [h.dist_wordBranch (j :: w) u v, List.length_cons]; ring)
    exact (abs_add_le _ _).trans ((add_le_add hhead
      (h.abs_log_wordJacobian_sub_le_sum w u v)).trans_eq (by ring))

/-- Uniform log-Lipschitz Rényi bound on multi-step reference Jacobians. -/
theorem abs_log_wordJacobian_sub_le (h : IsFullBranchGibbsMarkov f m νbar P β)
    (w : List J) (u v : Q) :
    |Real.log (h.wordJacobian w u) - Real.log (h.wordJacobian w v)| ≤
      (h.jacDist / (1 - β)) * dist u v := by
  have hsum : ∑ k ∈ Finset.range w.length, β ^ (k + 1) ≤ 1 / (1 - β) := by
    have hpos : 0 < 1 - β := sub_pos.mpr h.beta_lt_one
    calc ∑ k ∈ Finset.range w.length, β ^ (k + 1)
        ≤ ∑ k ∈ Finset.range w.length, β ^ k :=
          Finset.sum_le_sum fun k _ ↦
            pow_le_pow_of_le_one h.beta_pos.le h.beta_lt_one.le (Nat.le_succ k)
      _ = (1 - β ^ w.length) / (1 - β) := by
          rw [geom_sum_eq h.beta_lt_one.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
      _ ≤ 1 / (1 - β) :=
          div_le_div_of_nonneg_right (by linarith [pow_nonneg h.beta_pos.le w.length]) hpos.le
  exact (h.abs_log_wordJacobian_sub_le_sum w u v).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum h.jacFun_spec.2.1)
      dist_nonneg).trans_eq (by ring))

lemma wordJacobian_le_exp_mul (h : IsFullBranchGibbsMarkov f m νbar P β)
    (w : List J) (u v : Q) :
    h.wordJacobian w u ≤
      Real.exp ((h.jacDist / (1 - β)) * dist u v) * h.wordJacobian w v := by
  have hlog : Real.log (h.wordJacobian w u) ≤
      (h.jacDist / (1 - β)) * dist u v + Real.log (h.wordJacobian w v) := by
    linarith [(abs_le.mp (h.abs_log_wordJacobian_sub_le w u v)).2]
  calc h.wordJacobian w u
      = Real.exp (Real.log (h.wordJacobian w u)) := (Real.exp_log (h.wordJacobian_pos w u)).symm
    _ ≤ Real.exp ((h.jacDist / (1 - β)) * dist u v + Real.log (h.wordJacobian w v)) :=
        Real.exp_le_exp.mpr hlog
    _ = Real.exp ((h.jacDist / (1 - β)) * dist u v) * h.wordJacobian w v := by
        rw [Real.exp_add, Real.exp_log (h.wordJacobian_pos w v)]

/-- Global Rényi distortion factor `exp (jacDist / (1 - β)) ≥ 1`. -/
noncomputable def renyiConst (h : IsFullBranchGibbsMarkov f m νbar P β) : ℝ :=
  Real.exp (h.jacDist / (1 - β))

lemma one_le_renyiConst (h : IsFullBranchGibbsMarkov f m νbar P β) : 1 ≤ h.renyiConst :=
  Real.one_le_exp (div_nonneg h.jacFun_spec.2.1 (sub_pos.mpr h.beta_lt_one).le)

lemma renyiConst_pos (h : IsFullBranchGibbsMarkov f m νbar P β) : 0 < h.renyiConst :=
  zero_lt_one.trans_le h.one_le_renyiConst

lemma wordJacobian_le_renyiConst_mul (h : IsFullBranchGibbsMarkov f m νbar P β)
    (w : List J) (u v : Q) :
    h.wordJacobian w u ≤ h.renyiConst * h.wordJacobian w v :=
  (h.wordJacobian_le_exp_mul w u v).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_of_le_one_right
      (div_nonneg h.jacFun_spec.2.1 (sub_pos.mpr h.beta_lt_one).le) (h.dist_le_one u v)))
    (h.wordJacobian_pos w v).le)

lemma measure_ref_univ_pos (h : IsFullBranchGibbsMarkov f m νbar P β) : 0 < m Set.univ := by
  rcases ‹Nonempty J› with ⟨j₀⟩
  exact (h.measure_piece_pos j₀).trans_le (measure_mono (Set.subset_univ _))

lemma measureReal_ref_univ_pos (h : IsFullBranchGibbsMarkov f m νbar P β) :
    0 < m.real Set.univ := by
  have : IsFiniteMeasure m := h.isFiniteMeasure_ref
  exact ENNReal.toReal_pos h.measure_ref_univ_pos.ne' (measure_ne_top m Set.univ)

/-- Uniform two-sided Rényi comparison between `h.wordJacobian w y` and `m.real (wordPiece f P w)`.
-/
theorem wordJacobian_bounds_of_measureReal (h : IsFullBranchGibbsMarkov f m νbar P β)
    (w : List J) (y : Q) :
    (h.renyiConst⁻¹ / m.real Set.univ) * m.real (wordPiece f P w) ≤ h.wordJacobian w y ∧
      h.wordJacobian w y ≤ (h.renyiConst / m.real Set.univ) * m.real (wordPiece f P w) := by
  have : IsFiniteMeasure m := h.isFiniteMeasure_ref
  have hmU : 0 < m.real Set.univ := h.measureReal_ref_univ_pos
  have hD : 0 < h.renyiConst := h.renyiConst_pos
  have hwpos : 0 < h.wordJacobian w y := h.wordJacobian_pos w y
  have hlin_up : m (wordPiece f P w) ≤
      ENNReal.ofReal (h.renyiConst * h.wordJacobian w y) * m Set.univ := by
    rw [h.measure_wordPiece_eq_lintegral w, ← lintegral_const]
    exact lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (h.wordJacobian_le_renyiConst_mul w z y)
  have hlin_lo : ENNReal.ofReal (h.renyiConst⁻¹ * h.wordJacobian w y) * m Set.univ ≤
      m (wordPiece f P w) := by
    rw [h.measure_wordPiece_eq_lintegral w, ← lintegral_const]
    refine lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal ?_
    exact (inv_mul_le_iff₀ hD).mpr (by linarith [h.wordJacobian_le_renyiConst_mul w y z])
  have hreal_up : m.real (wordPiece f P w) ≤
      h.renyiConst * h.wordJacobian w y * m.real Set.univ := by
    have hto := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top m Set.univ)) hlin_up
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← measureReal_def,
      ← measureReal_def] at hto
  have hreal_lo : h.renyiConst⁻¹ * h.wordJacobian w y * m.real Set.univ ≤
      m.real (wordPiece f P w) := by
    have hto := ENNReal.toReal_mono (measure_ne_top m (wordPiece f P w)) hlin_lo
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← measureReal_def,
      ← measureReal_def] at hto
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hmU]
    have h1 := mul_le_mul_of_nonneg_left hreal_up (inv_pos.mpr hD).le
    rwa [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hD.ne', one_mul] at h1
  · have h1 : h.wordJacobian w y * m.real Set.univ ≤ h.renyiConst * m.real (wordPiece f P w) := by
      have := mul_le_mul_of_nonneg_left hreal_lo hD.le
      rwa [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hD.ne', one_mul] at this
    exact ((le_div_iff₀ hmU).mpr h1).trans_eq (by ring)

/-- Uniform cylinder-preimage mixing lower bound under `νbar`. -/
theorem measureReal_inv_wordPiece_inter_ge (h : IsFullBranchGibbsMarkov f m νbar P β) :
    ∃ κ > 0, ∀ (w : List J) {B : Set Q}, MeasurableSet B →
      κ * νbar.real (wordPiece f P w) * νbar.real B ≤
        νbar.real (wordPiece f P w ∩ f^[w.length] ⁻¹' B) := by
  have : IsFiniteMeasure m := h.isFiniteMeasure_ref
  have : IsProbabilityMeasure νbar := h.isProbabilityMeasure_inv
  rcases h.exists_density with ⟨ρ, c₁, c₂, _, hc₁, hc₁₂, hρb, hν_eq⟩
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  have hmU : 0 < m.real Set.univ := h.measureReal_ref_univ_pos
  have hD : 0 < h.renyiConst := h.renyiConst_pos
  have hν_le_m : ∀ {S : Set Q}, MeasurableSet S → νbar.real S ≤ c₂ * m.real S := fun {S} hS ↦ by
    have hle : νbar S ≤ ENNReal.ofReal c₂ * m S := by
      rw [hν_eq, withDensity_apply _ hS, ← setLIntegral_const]
      exact setLIntegral_mono' hS fun x _ ↦ ENNReal.ofReal_le_ofReal (hρb x).2
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top m S))
      hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc₂.le, ← measureReal_def,
      ← measureReal_def] at hto
  have hm_le_ν : ∀ {S : Set Q}, MeasurableSet S → c₁ * m.real S ≤ νbar.real S := fun {S} hS ↦ by
    have hle : ENNReal.ofReal c₁ * m S ≤ νbar S := by
      rw [hν_eq, withDensity_apply _ hS, ← setLIntegral_const]
      exact setLIntegral_mono' hS fun x _ ↦ ENNReal.ofReal_le_ofReal (hρb x).1
    have hto := ENNReal.toReal_mono (measure_ne_top νbar S) hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc₁.le, ← measureReal_def,
      ← measureReal_def] at hto
  refine ⟨(c₁ / c₂ ^ 2) * h.renyiConst⁻¹ / m.real Set.univ, by positivity, fun w {B} hB ↦ ?_⟩
  have hW : MeasurableSet (wordPiece f P w) :=
    measurableSet_wordPiece h.measurable_f h.measurableSet_piece w
  have hWB : MeasurableSet (wordPiece f P w ∩ f^[w.length] ⁻¹' B) :=
    hW.inter ((h.measurable_f.iterate w.length) hB)
  have h2 : (h.renyiConst⁻¹ / m.real Set.univ) * (m.real (wordPiece f P w) * m.real B) ≤
      m.real (wordPiece f P w ∩ f^[w.length] ⁻¹' B) := by
    have hle : ENNReal.ofReal ((h.renyiConst⁻¹ / m.real Set.univ) * m.real (wordPiece f P w)) *
        m B ≤ m (wordPiece f P w ∩ f^[w.length] ⁻¹' B) := by
      rw [h.measure_wordPiece_inter_preimage w hB, ← setLIntegral_const]
      exact setLIntegral_mono' hB fun y _ ↦
        ENNReal.ofReal_le_ofReal (h.wordJacobian_bounds_of_measureReal w y).1
    have hto := ENNReal.toReal_mono (measure_ne_top m _) hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← measureReal_def,
      ← measureReal_def] at hto
    linarith
  have hprod : (νbar.real (wordPiece f P w) / c₂) * (νbar.real B / c₂) ≤
      m.real (wordPiece f P w) * m.real B :=
    mul_le_mul ((div_le_iff₀ hc₂).mpr (by linarith [hν_le_m hW]))
      ((div_le_iff₀ hc₂).mpr (by linarith [hν_le_m hB]))
      (div_nonneg measureReal_nonneg hc₂.le) measureReal_nonneg
  calc ((c₁ / c₂ ^ 2) * h.renyiConst⁻¹ / m.real Set.univ) *
          νbar.real (wordPiece f P w) * νbar.real B
      = c₁ * ((h.renyiConst⁻¹ / m.real Set.univ) *
          ((νbar.real (wordPiece f P w) / c₂) * (νbar.real B / c₂))) := by
        field_simp [hc₂.ne', hmU.ne']
    _ ≤ c₁ * ((h.renyiConst⁻¹ / m.real Set.univ) * (m.real (wordPiece f P w) * m.real B)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod (by positivity)) hc₁.le
    _ ≤ c₁ * m.real (wordPiece f P w ∩ f^[w.length] ⁻¹' B) :=
        mul_le_mul_of_nonneg_left h2 hc₁.le
    _ ≤ νbar.real (wordPiece f P w ∩ f^[w.length] ⁻¹' B) := hm_le_ν hWB

private noncomputable def codeWord (h : IsFullBranchGibbsMarkov f m νbar P β) : ℕ → Q → List J
  | 0, _ => []
  | n + 1, x =>
    Classical.choose (Set.mem_iUnion.mp (h.iUnion_piece ▸ Set.mem_univ x)) ::
      h.codeWord n (f x)

private lemma length_codeWord (h : IsFullBranchGibbsMarkov f m νbar P β) :
    ∀ (n : ℕ) (x : Q), (h.codeWord n x).length = n
  | 0, _ => rfl
  | n + 1, x => congrArg Nat.succ (h.length_codeWord n (f x))

private lemma mem_wordPiece_codeWord (h : IsFullBranchGibbsMarkov f m νbar P β) :
    ∀ (n : ℕ) (x : Q), x ∈ wordPiece f P (h.codeWord n x)
  | 0, _ => trivial
  | n + 1, x =>
    ⟨Classical.choose_spec (Set.mem_iUnion.mp (h.iUnion_piece ▸ Set.mem_univ x)),
      h.mem_wordPiece_codeWord n (f x)⟩

private def openCylinderApprox (f : Q → Q) (P : J → Set Q) (U : Set Q) (n : ℕ) : Set Q :=
  ⋃ (w : { w : List J // w.length = n }) (_ : wordPiece f P w.1 ⊆ U), wordPiece f P w.1

private lemma monotone_openCylinderApprox (h : IsFullBranchGibbsMarkov f m νbar P β) (U : Set Q) :
    Monotone (openCylinderApprox f P U) := fun m n hmn ↦
  Nat.le_induction le_rfl (fun k _ ih ↦ ih.trans fun x hx ↦ by
    rcases Set.mem_iUnion₂.mp hx with ⟨⟨w, hw⟩, hwU, hxw⟩
    rcases Set.mem_iUnion.mp (h.iUnion_piece ▸ Set.mem_univ (f^[k] x)) with ⟨j, hj⟩
    exact Set.mem_iUnion₂.mpr ⟨⟨w ++ [j], by simp [hw]⟩,
      by rw [wordPiece_append]; exact Set.inter_subset_left.trans hwU,
      by rw [wordPiece_append, hw]; exact ⟨hxw, hj, trivial⟩⟩) n hmn

private lemma iUnion_openCylinderApprox (h : IsFullBranchGibbsMarkov f m νbar P β) {U : Set Q}
    (hU : IsOpen U) : (⋃ n : ℕ, openCylinderApprox f P U n) = U := by
  ext x
  simp only [Set.mem_iUnion]
  refine ⟨fun ⟨_, hx⟩ ↦ let ⟨_, hwU, hxw⟩ := Set.mem_iUnion₂.mp hx; hwU hxw, fun hxU ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one h.beta_pos.le h.beta_lt_one).eventually
    (gt_mem_nhds hr)).exists
  exact ⟨n, Set.mem_iUnion₂.mpr ⟨⟨h.codeWord n x, h.length_codeWord n x⟩,
    fun y hy ↦ hball (Metric.mem_ball.mpr ((h.dist_le_of_mem_wordPiece hy
      (h.mem_wordPiece_codeWord n x)).trans_lt (by simpa [h.length_codeWord n x] using hn))),
    h.mem_wordPiece_codeWord n x⟩⟩

private lemma measureReal_open_inter_ge_of_cyl (h : IsFullBranchGibbsMarkov f m νbar P β)
    {A : Set Q} (hAm : MeasurableSet A) {κ : ℝ} (hκ : 0 < κ)
    (hcyl : ∀ w : List J,
      ENNReal.ofReal κ * νbar (wordPiece f P w) * νbar A ≤ νbar (wordPiece f P w ∩ A))
    {U : Set Q} (hUo : IsOpen U) :
    κ * νbar.real U * νbar.real A ≤ νbar.real (U ∩ A) := by
  have : IsProbabilityMeasure νbar := h.isProbabilityMeasure_inv
  let Un : ℕ → Set Q := openCylinderApprox f P U
  have hUn_bound : ∀ n : ℕ, ENNReal.ofReal κ * νbar (Un n) * νbar A ≤ νbar (Un n ∩ A) := fun n ↦ by
    classical
    let F : { w : List J // w.length = n } → Set Q :=
      fun w ↦ if wordPiece f P w.1 ⊆ U then wordPiece f P w.1 else ∅
    have hF_eq : Un n = ⋃ w, F w := Set.ext fun x ↦ by
      simp only [Un, openCylinderApprox, Set.mem_iUnion, F]
      exact ⟨fun ⟨w, hwU, hx⟩ ↦ ⟨w, by simp [hwU, hx]⟩, fun ⟨w, hx⟩ ↦ by
        by_cases hwU : wordPiece f P w.1 ⊆ U
        · exact ⟨w, hwU, by simpa [hwU] using hx⟩
        · simp [hwU] at hx⟩
    have hF_meas : ∀ w, MeasurableSet (F w) := fun w ↦ by
      dsimp only [F]
      split_ifs
      · exact measurableSet_wordPiece h.measurable_f h.measurableSet_piece w.1
      · exact MeasurableSet.empty
    have hF_disj : Pairwise (Disjoint on F) := fun w₁ w₂ hne ↦ by
      dsimp only [Function.onFun, F]
      split_ifs
      · exact pairwise_disjoint_wordPiece_length (f := f) h.pairwise_disjoint n hne
      all_goals simp
    have hFA_disj : Pairwise (Disjoint on fun w ↦ F w ∩ A) := fun w₁ w₂ hne ↦
      (hF_disj hne).mono Set.inter_subset_left Set.inter_subset_left
    rw [hF_eq, Set.iUnion_inter, measure_iUnion hF_disj hF_meas,
      measure_iUnion hFA_disj (fun w ↦ (hF_meas w).inter hAm),
      ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun w ↦ ?_
    dsimp only [F]
    split_ifs
    · exact hcyl w.1
    · simp
  have hUn_mono : Monotone Un := h.monotone_openCylinderApprox U
  have hUnA_mono : Monotone fun n ↦ Un n ∩ A := fun _ _ hij ↦
    Set.inter_subset_inter_left A (hUn_mono hij)
  have hU_eq : (⋃ n, Un n) = U := h.iUnion_openCylinderApprox hUo
  have hUA_eq : (⋃ n, Un n ∩ A) = U ∩ A := by rw [← Set.iUnion_inter, hU_eq]
  have htend1 : Tendsto (fun n ↦ ENNReal.ofReal κ * νbar (Un n) * νbar A) atTop
      (𝓝 (ENNReal.ofReal κ * νbar U * νbar A)) := by
    rw [← hU_eq]
    exact ENNReal.Tendsto.mul_const
      (ENNReal.Tendsto.const_mul (MeasureTheory.tendsto_measure_iUnion_atTop hUn_mono)
        (Or.inr ENNReal.ofReal_ne_top))
      (Or.inr (measure_ne_top νbar A))
  have htend2 : Tendsto (fun n ↦ νbar (Un n ∩ A)) atTop (𝓝 (νbar (U ∩ A))) := by
    rw [← hUA_eq]
    exact MeasureTheory.tendsto_measure_iUnion_atTop hUnA_mono
  have hlim := le_of_tendsto_of_tendsto htend1 htend2 (Eventually.of_forall hUn_bound)
  have hto := ENNReal.toReal_mono (measure_ne_top νbar (U ∩ A)) hlim
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hκ.le,
    ← measureReal_def, ← measureReal_def, ← measureReal_def] at hto

/-- **Unconditional ergodicity of full-branch Gibbs–Markov maps** proved under standard Lean axioms
via uniform Rényi cylinder distortion and outer regularity. -/
theorem ergodic (h : IsFullBranchGibbsMarkov f m νbar P β) : Ergodic f νbar := by
  have : IsProbabilityMeasure νbar := h.isProbabilityMeasure_inv
  obtain ⟨κ, hκ, hdistort⟩ := h.measureReal_inv_wordPiece_inter_ge
  refine Ergodic.of_preimage_eq h.measurePreserving_inv fun A hAm hAinv ↦ ?_
  have hAiter : ∀ n : ℕ, f^[n] ⁻¹' A = A := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ, Set.preimage_comp, ih, hAinv]
  have hcyl : ∀ w : List J,
      ENNReal.ofReal κ * νbar (wordPiece f P w) * νbar A ≤ νbar (wordPiece f P w ∩ A) := fun w ↦ by
    have h1 := hdistort w hAm
    rw [hAiter w.length] at h1
    rw [← ofReal_measureReal (μ := νbar) (s := wordPiece f P w),
      ← ofReal_measureReal (μ := νbar) (s := A),
      ← ofReal_measureReal (μ := νbar) (s := wordPiece f P w ∩ A),
      ← ENNReal.ofReal_mul hκ.le, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal h1
  have hprod_zero : νbar.real Aᶜ * νbar.real A ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have hδ : 0 < κ * ε := mul_pos hκ hε
    obtain ⟨K, hKA, hKc, hdiff⟩ :=
      hAm.exists_isClosed_sdiff_lt (measure_ne_top νbar A) (ENNReal.ofReal_pos.mpr hδ).ne'
    have hinter_eq : Kᶜ ∩ A = A \ K := by ext x; simp [Set.mem_sdiff, and_comm]
    have hdiff_real : νbar.real (Kᶜ ∩ A) ≤ κ * ε := by
      rw [hinter_eq]
      simpa [measureReal_def] using ENNReal.toReal_le_of_le_ofReal hδ.le hdiff.le
    have h1 : κ * νbar.real Aᶜ * νbar.real A ≤ κ * νbar.real Kᶜ * νbar.real A :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (measureReal_mono (Set.compl_subset_compl.mpr hKA)) hκ.le)
        measureReal_nonneg
    have h2 := (h1.trans (h.measureReal_open_inter_ge_of_cyl hAm hκ hcyl hKc.isOpen_compl)).trans
      hdiff_real
    exact le_of_mul_le_mul_left (by linarith) hκ
  rcases mul_eq_zero.mp (le_antisymm hprod_zero (mul_nonneg measureReal_nonneg measureReal_nonneg))
    with hAc0 | hA0
  · rw [Filter.eventuallyEmptyOrUniv_iff']; right
    rw [MeasureTheory.ae_eq_univ]
    exact (measureReal_eq_zero_iff (measure_ne_top νbar Aᶜ)).mp hAc0
  · rw [Filter.eventuallyEmptyOrUniv_iff']; left
    rw [MeasureTheory.ae_eq_empty]
    exact (measureReal_eq_zero_iff (measure_ne_top νbar A)).mp hA0

end IsFullBranchGibbsMarkov

end CylindersAndErgodicity

end Dynamics

end
