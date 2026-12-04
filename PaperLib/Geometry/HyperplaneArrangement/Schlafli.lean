/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Schläfli's Chamber-Counting Theorem for Central Hyperplane Arrangements

This module formalizes Schläfli's classical chamber-counting theorem for finite central
hyperplane arrangements in general position inside a finite-dimensional subspace `V` of a real
inner product space `E`, proved under standard Lean axioms.

Given normal vectors `x : Fin n → E`, each sign vector `a : Fin n → Bool` defines an open
polyhedral chamber `openChamber x a = {w : E | ∀ j, (±1) * ⟪w, x j⟫ > 0}`, and
`realizedSignPatterns x` is the finite set of sign vectors whose open chamber is nonempty.

## Main declarations

- **General position and chambers**: `HyperplaneArrangement.IsGeneralPositionIn`,
  `HyperplaneArrangement.openChamber`, `HyperplaneArrangement.isOpen_openChamber`,
  `HyperplaneArrangement.convex_openChamber`, `HyperplaneArrangement.realizedSignPatterns`,
  together with `_def`, `_iff`, and projection API lemmas.
- **Schläfli's theorem and corollaries**:
  `HyperplaneArrangement.card_realizedSignPatterns_generalPosition`,
  `HyperplaneArrangement.card_realizedSignPatterns_generalPosition_of_le`,
  `HyperplaneArrangement.card_realizedSignPatterns_generalPosition_dim_two`.
- **Euclidean witnesses**: `HyperplaneArrangement.stdBasisTwo`,
  `HyperplaneArrangement.threeLinesTwo`, `HyperplaneArrangement.degenerateThreeLinesTwo`, and
  their chamber counts in `EuclideanSpace ℝ (Fin 2)`.
-/

public section

namespace HyperplaneArrangement

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section GeneralPosition

/-- A finite family of normal vectors `x : Fin n → E` is in *general position* in a submodule
`V : Submodule ℝ E` if every `x j` lies in `V` and every subfamily of cardinality at most
`Module.finrank ℝ V` is linearly independent over `ℝ`. -/
def IsGeneralPositionIn (V : Submodule ℝ E) {n : ℕ} (x : Fin n → E) : Prop :=
  (∀ j, x j ∈ V) ∧
    ∀ s : Finset (Fin n), s.card ≤ Module.finrank ℝ V → LinearIndependent ℝ (fun j : s ↦ x j)

/-- Definitional characterization of `IsGeneralPositionIn`. -/
lemma isGeneralPositionIn_def (V : Submodule ℝ E) {n : ℕ} (x : Fin n → E) :
    IsGeneralPositionIn V x ↔ (∀ j, x j ∈ V) ∧
      ∀ s : Finset (Fin n), s.card ≤ Module.finrank ℝ V →
        LinearIndependent ℝ (fun j : s ↦ x j) := Iff.rfl

/-- Characterization of `IsGeneralPositionIn` as subspace membership and bounded-size linear
independence. -/
@[simp, grind =]
theorem isGeneralPositionIn_iff {V : Submodule ℝ E} {n : ℕ} {x : Fin n → E} :
    IsGeneralPositionIn V x ↔ (∀ j, x j ∈ V) ∧
      ∀ s : Finset (Fin n), s.card ≤ Module.finrank ℝ V →
        LinearIndependent ℝ (fun j : s ↦ x j) := Iff.rfl

/-- Every normal vector of a family in general position in `V` belongs to `V`. -/
theorem IsGeneralPositionIn.mem {V : Submodule ℝ E} {n : ℕ} {x : Fin n → E}
    (h : IsGeneralPositionIn V x) (j : Fin n) : x j ∈ V := h.1 j

/-- Every subfamily of size at most `Module.finrank ℝ V` of a family in general position in `V` is
linearly independent. -/
theorem IsGeneralPositionIn.linearIndependent {V : Submodule ℝ E} {n : ℕ} {x : Fin n → E}
    (h : IsGeneralPositionIn V x) {s : Finset (Fin n)} (hs : s.card ≤ Module.finrank ℝ V) :
    LinearIndependent ℝ (fun j : s ↦ x j) := h.2 s hs

/-- In a subspace `V` of positive `finrank`, every vector of a family in general position in `V`
is nonzero. -/
theorem IsGeneralPositionIn.ne_zero {V : Submodule ℝ E} {n : ℕ} {x : Fin n → E}
    (h : IsGeneralPositionIn V x) (hV : 1 ≤ Module.finrank ℝ V) (j : Fin n) : x j ≠ 0 := by
  have hli := h.linearIndependent (by simpa using hV : ({j} : Finset (Fin n)).card ≤ _)
  exact hli.ne_zero ⟨j, Finset.mem_singleton_self j⟩

end GeneralPosition

section OpenChambers

/-- The open polyhedral chamber associated with normal vectors `x : Fin n → E` and sign vector
`a : Fin n → Bool`, consisting of all points `w : E` satisfying `⟪w, x j⟫ > 0` when `a j = true`
and `⟪w, x j⟫ < 0` when `a j = false`. -/
def openChamber {n : ℕ} (x : Fin n → E) (a : Fin n → Bool) : Set E :=
  {w : E | ∀ j : Fin n, (if a j then (1 : ℝ) else -1) * ⟪w, x j⟫ > 0}

/-- Definitional unfolding of `openChamber`. -/
lemma openChamber_def {n : ℕ} (x : Fin n → E) (a : Fin n → Bool) :
    openChamber x a =
      {w : E | ∀ j : Fin n, (if a j then (1 : ℝ) else -1) * ⟪w, x j⟫ > 0} := by rfl

/-- Membership criterion for an open chamber `openChamber x a`. -/
@[simp, grind =]
theorem mem_openChamber_iff {n : ℕ} {x : Fin n → E} {a : Fin n → Bool} {w : E} :
    w ∈ openChamber x a ↔ ∀ j : Fin n, (if a j then (1 : ℝ) else -1) * ⟪w, x j⟫ > 0 := by rfl

/-- Every open chamber `openChamber x a` is an open subset of `E`. -/
theorem isOpen_openChamber {n : ℕ} (x : Fin n → E) (a : Fin n → Bool) :
    IsOpen (openChamber x a) := by
  rw [show openChamber x a =
      ⋂ j : Fin n, {w : E | (if a j then (1 : ℝ) else -1) * ⟪w, x j⟫ > 0} by ext w; simp]
  exact isOpen_iInter_of_finite fun j ↦
    isOpen_lt continuous_const (continuous_const.mul (continuous_id.inner continuous_const))

/-- Every open chamber `openChamber x a` is convex. -/
theorem convex_openChamber {n : ℕ} (x : Fin n → E) (a : Fin n → Bool) :
    Convex ℝ (openChamber x a) := by
  refine convex_iff_forall_pos.mpr fun u hu v hv p q hp hq _ j ↦ ?_
  have huj := mem_openChamber_iff.mp hu j; have hvj := mem_openChamber_iff.mp hv j
  rw [show (if a j then (1 : ℝ) else -1) * ⟪p • u + q • v, x j⟫ =
      p * ((if a j then (1 : ℝ) else -1) * ⟪u, x j⟫) +
        q * ((if a j then (1 : ℝ) else -1) * ⟪v, x j⟫) by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring]
  exact add_pos (mul_pos hp huj) (mul_pos hq hvj)

/-- The finite set of realized sign patterns of `x : Fin n → E`, consisting of all
`a : Fin n → Bool` whose open chamber `openChamber x a` is nonempty. -/
noncomputable def realizedSignPatterns {n : ℕ} (x : Fin n → E) : Finset (Fin n → Bool) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun a ↦ (openChamber x a).Nonempty

/-- Definitional unfolding of `realizedSignPatterns`. -/
lemma realizedSignPatterns_def {n : ℕ} (x : Fin n → E) :
    realizedSignPatterns x =
      let _ := Classical.propDecidable
      Finset.univ.filter fun a ↦ (openChamber x a).Nonempty := by rfl

/-- A sign vector `a : Fin n → Bool` belongs to `realizedSignPatterns x` if and only if its open
chamber `openChamber x a` is nonempty. -/
@[simp, grind =]
theorem mem_realizedSignPatterns_iff {n : ℕ} {x : Fin n → E} {a : Fin n → Bool} :
    a ∈ realizedSignPatterns x ↔ (openChamber x a).Nonempty := by
  classical
  simp [realizedSignPatterns_def]

end OpenChambers

section SchlafliProof

private lemma inner_starProjection_left_eq {S : Submodule ℝ E} [S.HasOrthogonalProjection]
    {w y : E} (hy : y ∈ S) : ⟪S.starProjection w, y⟫ = ⟪w, y⟫ :=
  sub_eq_zero.mp (by rw [← inner_sub_left]; exact S.starProjection_inner_eq_zero w y hy) |>.symm

private lemma inner_starProjection_comm {S : Submodule ℝ E} [S.HasOrthogonalProjection]
    (w y : E) : ⟪S.starProjection w, y⟫ = ⟪w, S.starProjection y⟫ := by
  rw [real_inner_comm, ← inner_starProjection_left_eq (S.starProjection_apply_mem w),
    real_inner_comm, inner_starProjection_left_eq (S.starProjection_apply_mem y)]

private lemma starProjection_eq_self {S : Submodule ℝ E} [S.HasOrthogonalProjection]
    {w : E} (hw : w ∈ S) : S.starProjection w = w :=
  S.eq_starProjection_of_mem_orthogonal hw (by rw [sub_self]; exact Submodule.zero_mem _)

private lemma card_realizedSignPatterns_dim_zero
    {V : Submodule ℝ E} [Module.Finite ℝ V] {n : ℕ} (hn : 0 < n)
    {x : Fin n → E} (hgp : IsGeneralPositionIn V x) (hd : Module.finrank ℝ V = 0) :
    (realizedSignPatterns x).card = 0 := by
  have hbot : V = ⊥ := Submodule.finrank_eq_zero.mp hd
  refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun a ha ↦ ?_)
  obtain ⟨w, hw⟩ := mem_realizedSignPatterns_iff.mp ha
  have hx0 : x ⟨0, hn⟩ = 0 := (Submodule.mem_bot ℝ).mp (hbot ▸ hgp.mem ⟨0, hn⟩)
  simpa [hx0] using mem_openChamber_iff.mp hw ⟨0, hn⟩

private lemma card_realizedSignPatterns_dim_one
    {V : Submodule ℝ E} {n : ℕ} (hn : 0 < n)
    {x : Fin n → E} (hgp : IsGeneralPositionIn V x) (hd : Module.finrank ℝ V = 1) :
    (realizedSignPatterns x).card = 2 := by
  have hVne : V ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hd; exact one_ne_zero hd.symm
  obtain ⟨u, huV, hu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVne
  have hspan : ℝ ∙ (⟨u, huV⟩ : V) = ⊤ :=
    (finrank_eq_one_iff_of_ne_zero (⟨u, huV⟩ : V) (by simp [hu])).mp hd
  have hc_ex : ∀ j : Fin n, ∃ c : ℝ, c • u = x j := fun j ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (by rw [hspan]; trivial :
      (⟨x j, hgp.mem j⟩ : V) ∈ ℝ ∙ (⟨u, huV⟩ : V))
    exact ⟨c, Subtype.ext_iff.mp hc⟩
  choose c hc using hc_ex
  have hc_ne : ∀ j : Fin n, c j ≠ 0 := fun j hcj ↦
    hgp.ne_zero (by omega) j (by rw [← hc j, hcj, zero_smul])
  let aPos : Fin n → Bool := fun j ↦ decide (0 < c j)
  let aNeg : Fin n → Bool := fun j ↦ decide (0 < (-1 : ℝ) * c j)
  have hne : aPos ≠ aNeg := fun h ↦ by
    have hj0 := congrFun h ⟨0, hn⟩; simp only [aPos, aNeg] at hj0
    rcases lt_or_gt_of_ne (hc_ne ⟨0, hn⟩) with h0 | h0
    · have : decide (0 < (-1 : ℝ) * c ⟨0, hn⟩) = true := decide_eq_true (by linarith)
      rw [← hj0, decide_eq_true_eq] at this; linarith
    · have : decide (0 < c ⟨0, hn⟩) = true := decide_eq_true h0
      rw [hj0, decide_eq_true_eq] at this; linarith
  have hnorm : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hmem : ∀ s : ℝ, s ≠ 0 → (fun j ↦ decide (0 < s * c j)) ∈ realizedSignPatterns x :=
    fun s hs ↦ mem_realizedSignPatterns_iff.mpr ⟨s • u, mem_openChamber_iff.mpr fun j ↦ by
      rw [← hc j, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      rcases lt_or_gt_of_ne (mul_ne_zero hs (hc_ne j)) with hlt | hgt
      · simp only [not_lt.mpr hlt.le, decide_false, Bool.false_eq_true, ↓reduceIte]
        nlinarith [mul_neg_of_neg_of_pos hlt hnorm]
      · simp only [hgt, decide_true, ↓reduceIte]; nlinarith [mul_pos hgt hnorm]⟩
  have haPos : aPos ∈ realizedSignPatterns x := by simpa [aPos] using hmem 1 one_ne_zero
  have haNeg : aNeg ∈ realizedSignPatterns x := hmem (-1) (by norm_num)
  have huniv : realizedSignPatterns x = {aPos, aNeg} := by
    ext a; simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ha ↦ ?_, fun h ↦ h.elim (· ▸ haPos) (· ▸ haNeg)⟩
    obtain ⟨w, hw⟩ := mem_realizedSignPatterns_iff.mp ha
    have h0 := mem_openChamber_iff.mp hw ⟨0, hn⟩; rw [← hc ⟨0, hn⟩, inner_smul_right] at h0
    have hwu : ⟪w, u⟫ ≠ 0 := fun hz ↦ by simp [hz] at h0
    have hdir : ∀ s : ℝ, 0 < s * ⟪w, u⟫ → a = fun j ↦ decide (0 < s * c j) := fun s hsw ↦
      funext fun j ↦ by
        have hj := mem_openChamber_iff.mp hw j; rw [← hc j, inner_smul_right] at hj
        have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hsw
        have hpos : 0 < (s ^ 2) * ((if a j then (1 : ℝ) else -1) * c j * ⟪w, u⟫) :=
          mul_pos (sq_pos_iff.mpr hs0) (by linarith)
        have hsj : (if a j then (1 : ℝ) else -1) * (s * c j) > 0 := by
          nlinarith [show (s ^ 2) * ((if a j then (1 : ℝ) else -1) * c j * ⟪w, u⟫) =
            ((if a j then (1 : ℝ) else -1) * (s * c j)) * (s * ⟪w, u⟫) by ring]
        cases haj : a j <;> simp only [haj, Bool.false_eq_true, ↓reduceIte] at hsj
        · simp [not_lt.mpr (by linarith : s * c j ≤ 0)]
        · simp [show 0 < s * c j by linarith]
    rcases lt_or_gt_of_ne hwu with hlt | hgt
    · exact Or.inr (hdir (-1) (by linarith))
    · exact Or.inl (by simpa [aPos] using hdir 1 (by linarith))
  rw [huniv, Finset.card_pair hne]

private lemma card_realizedSignPatterns_len_one
    {V : Submodule ℝ E} {d : ℕ} (hd1 : 1 ≤ d)
    {x : Fin 1 → E} (hgp : IsGeneralPositionIn V x) (_ : Module.finrank ℝ V = d) :
    (realizedSignPatterns x).card = 2 := by
  have hpos : 0 < ‖x 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hgp.ne_zero (by omega) 0))
  have huniv : realizedSignPatterns x = Finset.univ := Finset.eq_univ_iff_forall.mpr fun a ↦
    mem_realizedSignPatterns_iff.mpr (by
      cases ha0 : a 0
      · exact ⟨-x 0, mem_openChamber_iff.mpr fun j ↦ by
          fin_cases j; simp [ha0, inner_neg_left, hpos]⟩
      · exact ⟨x 0, mem_openChamber_iff.mpr fun j ↦ by
          fin_cases j; simpa [ha0, real_inner_self_eq_norm_sq] using hpos⟩)
  rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; norm_num

private lemma isGeneralPositionIn_init {V : Submodule ℝ E} {n : ℕ} {x : Fin (n + 1) → E}
    (hgp : IsGeneralPositionIn V x) : IsGeneralPositionIn V (Fin.init x) := by
  refine ⟨fun j ↦ hgp.mem j.castSucc, fun s hs ↦ ?_⟩
  have hli := hgp.linearIndependent (by simpa using hs :
    (s.map Fin.castSuccEmb).card ≤ Module.finrank ℝ V)
  exact hli.comp (fun j : s ↦ ⟨j.1.castSucc, Finset.mem_map_of_mem _ j.2⟩)
    fun _ _ hab ↦ Subtype.ext (Fin.castSucc_injective n (Subtype.ext_iff.mp hab))

private lemma finrank_inf_orthogonal_singleton
    {V : Submodule ℝ E} [Module.Finite ℝ V] {v : E} (hvV : v ∈ V) (hv0 : v ≠ 0) :
    Module.finrank ℝ (V ⊓ (ℝ ∙ v)ᗮ : Submodule ℝ E) + 1 = Module.finrank ℝ V := by
  let L : Submodule ℝ E := ℝ ∙ v
  have hLV : L ≤ V := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvV)
  have : Module.Finite ℝ L :=
    FiniteDimensional.of_injective (Submodule.inclusion hLV) (Submodule.inclusion_injective hLV)
  have : CompleteSpace L := FiniteDimensional.completeSpace ℝ L
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq L (V ⊓ Lᗮ)
  rw [show L ⊔ (V ⊓ Lᗮ) = V by
        rw [inf_comm]; exact Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hLV,
      show L ⊓ (V ⊓ Lᗮ) = ⊥ by
        rw [inf_left_comm, Disjoint.eq_bot L.orthogonal_disjoint, inf_bot_eq],
      finrank_bot, add_zero, finrank_span_singleton hv0, add_comm] at hdim
  exact hdim.symm

private lemma isGeneralPositionIn_proj
    {V : Submodule ℝ E} [Module.Finite ℝ V] {n d : ℕ} {x : Fin (n + 1) → E}
    (hgp : IsGeneralPositionIn V x) (hd : Module.finrank ℝ V = d + 1)
    [CompleteSpace (↥(V ⊓ (ℝ ∙ x (Fin.last n))ᗮ))] :
    IsGeneralPositionIn (V ⊓ (ℝ ∙ x (Fin.last n))ᗮ)
      (fun j : Fin n ↦ (V ⊓ (ℝ ∙ x (Fin.last n))ᗮ).starProjection (Fin.init x j)) := by
  set v : E := x (Fin.last n); set V' : Submodule ℝ E := V ⊓ (ℝ ∙ v)ᗮ
  have hvV : v ∈ V := hgp.mem (Fin.last n); have hv0 : v ≠ 0 := hgp.ne_zero (by omega) _
  have hdV' : Module.finrank ℝ V' = d := by
    have h := finrank_inf_orthogonal_singleton hvV hv0
    change Module.finrank ℝ V' + 1 = Module.finrank ℝ V at h; omega
  refine ⟨fun j ↦ V'.starProjection_apply_mem _, fun s hs ↦ ?_⟩
  rw [hdV'] at hs; refine Fintype.linearIndependent_iff.mpr fun c hc j ↦ ?_
  let u : E := ∑ i : s, c i • Fin.init x i
  have huV : u ∈ V := Submodule.sum_mem V fun i _ ↦ Submodule.smul_mem V _ (hgp.mem i.1.castSucc)
  have huOrth : u ∈ V'ᗮ := by
    simpa [show V'.starProjection u = 0 by simpa [u, map_sum, map_smul] using hc]
      using V'.sub_starProjection_mem_orthogonal u
  have hLV : ℝ ∙ v ≤ V := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvV)
  have : Module.Finite ℝ (ℝ ∙ v) :=
    FiniteDimensional.of_injective (Submodule.inclusion hLV) (Submodule.inclusion_injective hLV)
  have : CompleteSpace (ℝ ∙ v) := FiniteDimensional.completeSpace ℝ (↥(ℝ ∙ v))
  have horth_inf : V'ᗮ ⊓ V = ℝ ∙ v := by
    simpa [V', inf_comm] using Submodule.orthogonal_inf_orthogonal_inf_of_le hLV
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (by rw [← horth_inf]; exact ⟨huOrth, huV⟩)
  let s' : Finset (Fin (n + 1)) := insert (Fin.last n) (s.map Fin.castSuccEmb)
  have hs' : s'.card ≤ Module.finrank ℝ V := by
    rw [Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]), Finset.card_map, hd]; omega
  let g : Fin n → ℝ := fun i ↦ if hi : i ∈ s then c ⟨i, hi⟩ else 0
  have hsub_sum : (∑ i : Fin n, g i • x i.castSucc) = u := by
    rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi ↦ by simp [g, hi]),
      ← Finset.sum_coe_sort s]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [g, i.2]; rfl
  let f : Fin (n + 1) → ℝ := Fin.snoc g (-r)
  have hsum_univ : ∑ k : Fin (n + 1), f k • x k = 0 := by
    rw [Fin.sum_univ_castSucc]; simp only [f, Fin.snoc_castSucc, Fin.snoc_last]
    rw [hsub_sum, neg_smul, ← hr, add_neg_cancel]
  have hsum_s' : ∑ k : s', f k.1 • x k.1 = 0 := by
    have hzero : ∀ k ∈ (Finset.univ : Finset (Fin (n + 1))), k ∉ s' → f k • x k = 0 :=
      fun k _ ↦ Fin.lastCases (fun hk' ↦ absurd (Finset.mem_insert_self _ _) hk')
        (fun i hk' ↦ by
          have his : i ∉ s := fun hi ↦ hk' (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hi))
          simp [f, g, his]) k
    have hsub := Finset.sum_subset (Finset.subset_univ s') hzero
    rw [← Finset.sum_coe_sort s'] at hsub; exact hsub.trans hsum_univ
  have hf0 := Fintype.linearIndependent_iff.mp (hgp.linearIndependent hs') (fun k : s' ↦ f k.1)
    hsum_s' ⟨j.1.castSucc, Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ j.2)⟩
  simpa [f, g, j.2] using hf0

private lemma mem_realizedSignPatterns_proj_iff
    {V : Submodule ℝ E} [Module.Finite ℝ V] {n : ℕ}
    {x : Fin (n + 1) → E} (hgp : IsGeneralPositionIn V x) (a' : Fin n → Bool)
    [CompleteSpace (↥(V ⊓ (ℝ ∙ x (Fin.last n))ᗮ))] :
    a' ∈ realizedSignPatterns
      (fun j : Fin n ↦ (V ⊓ (ℝ ∙ x (Fin.last n))ᗮ).starProjection (Fin.init x j)) ↔
      (openChamber (Fin.init x) a' ∩ (ℝ ∙ x (Fin.last n))ᗮ).Nonempty := by
  set v : E := x (Fin.last n); set V' : Submodule ℝ E := V ⊓ (ℝ ∙ v)ᗮ
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ (↥V)
  rw [mem_realizedSignPatterns_iff]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨V'.starProjection w, mem_openChamber_iff.mpr fun j ↦ ?_,
      (V'.starProjection_apply_mem w).2⟩, fun ⟨w₀, hw₀cham, hw₀orth⟩ ↦ ?_⟩
  · rw [inner_starProjection_comm]; exact mem_openChamber_iff.mp hw j
  · have hw₁V' : V.starProjection w₀ ∈ V' := Submodule.mem_inf.mpr
      ⟨V.starProjection_apply_mem w₀, by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left,
          inner_starProjection_left_eq (hgp.mem (Fin.last n))]
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp hw₀orth⟩
    refine ⟨V.starProjection w₀, mem_openChamber_iff.mpr fun j ↦ ?_⟩
    rw [← inner_starProjection_comm, starProjection_eq_self hw₁V']
    change (if a' j = true then (1 : ℝ) else -1) * ⟪V.starProjection w₀, x j.castSucc⟫ > 0
    rw [inner_starProjection_left_eq (hgp.mem j.castSucc)]; exact mem_openChamber_iff.mp hw₀cham j

private lemma chamber_split_rec
    {V : Submodule ℝ E} [Module.Finite ℝ V] {n : ℕ}
    {x : Fin (n + 1) → E} (hgp : IsGeneralPositionIn V x) (hv0 : x (Fin.last n) ≠ 0)
    [CompleteSpace (↥(V ⊓ (ℝ ∙ x (Fin.last n))ᗮ))] :
    (realizedSignPatterns x).card =
      (realizedSignPatterns (Fin.init x)).card +
        (realizedSignPatterns
          (fun j : Fin n ↦ (V ⊓ (ℝ ∙ x (Fin.last n))ᗮ).starProjection (Fin.init x j))).card := by
  classical
  set v : E := x (Fin.last n); set V' : Submodule ℝ E := V ⊓ (ℝ ∙ v)ᗮ
  let x' : Fin n → E := Fin.init x
  let P : Finset (Fin n → Bool) := realizedSignPatterns (fun j : Fin n ↦ V'.starProjection (x' j))
  let e : (Fin n → Bool) × Bool ≃ (Fin (n + 1) → Bool) :=
    ⟨fun p ↦ Fin.snoc p.1 p.2, fun a ↦ (Fin.init a, a (Fin.last n)),
      fun p ↦ by ext <;> simp, Fin.snoc_init_self⟩
  let T : Finset ((Fin n → Bool) × Bool) := (realizedSignPatterns x).map e.symm.toEmbedding
  have hmemT : ∀ a' b, (a', b) ∈ T ↔ (openChamber x (Fin.snoc a' b)).Nonempty :=
    fun a' b ↦ by simp [T, e]
  have hsnoc : ∀ w a' b, w ∈ openChamber x (Fin.snoc a' b) ↔
      w ∈ openChamber x' a' ∧ (if b then (1 : ℝ) else -1) * ⟪w, v⟫ > 0 := fun w a' b ↦ by
    rw [mem_openChamber_iff, Fin.forall_fin_succ']
    simp only [Fin.snoc_castSucc, Fin.snoc_last, mem_openChamber_iff]; rfl
  have hT_sub : T ⊆ realizedSignPatterns x' ×ˢ (Finset.univ : Finset Bool) := by
    rintro ⟨a', b⟩ hab; obtain ⟨w, hw⟩ := (hmemT a' b).mp hab; rw [hsnoc] at hw
    exact Finset.mem_product.mpr ⟨mem_realizedSignPatterns_iff.mpr ⟨w, hw.1⟩, Finset.mem_univ b⟩
  have hP_sub : P ⊆ realizedSignPatterns x' := fun a' ha' ↦ by
    obtain ⟨w₀, hw₀, _⟩ := (mem_realizedSignPatterns_proj_iff hgp a').mp ha'
    exact mem_realizedSignPatterns_iff.mpr ⟨w₀, hw₀⟩
  have hfiber : ∀ a' ∈ realizedSignPatterns x',
      ((if (a', true) ∈ T then 1 else 0) + (if (a', false) ∈ T then 1 else 0)) =
        1 + (if a' ∈ P then 1 else 0) := by
    intro a' ha'; by_cases ha'P : a' ∈ P
    · obtain ⟨w₀, hw₀cham, hw₀orth⟩ := (mem_realizedSignPatterns_proj_iff hgp a').mp ha'P
      have hw₀v : ⟪w₀, v⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hw₀orth
      obtain ⟨δ, hδpos, hδball⟩ := Metric.isOpen_iff.mp (isOpen_openChamber x' a') w₀ hw₀cham
      have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let ε : ℝ := δ / (2 * ‖v‖); have hεpos : 0 < ε := div_pos hδpos (mul_pos two_pos hvnorm)
      have hεv : ε * ‖v‖ = δ / 2 := by dsimp [ε]; field_simp
      have hnsq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hvnorm
      have hball : ∀ s : ℝ, |s| = ε → w₀ + s • v ∈ openChamber x' a' := fun s hs ↦
        hδball (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
                      Real.norm_eq_abs, hs, hεv]; linarith)
      have htrue : (a', true) ∈ T := (hmemT a' true).mpr ⟨w₀ + ε • v, (hsnoc _ _ _).mpr
        ⟨hball ε (abs_of_pos hεpos), by
          rw [inner_add_left, hw₀v, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq]
          simpa using mul_pos hεpos hnsq⟩⟩
      have hfalse : (a', false) ∈ T := (hmemT a' false).mpr ⟨w₀ + (-ε) • v, (hsnoc _ _ _).mpr
        ⟨hball (-ε) (by rw [abs_neg, abs_of_pos hεpos]), by
          rw [inner_add_left, hw₀v, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq]
          simp only [Bool.false_eq_true, ↓reduceIte]; nlinarith [mul_pos hεpos hnsq]⟩⟩
      simp [htrue, hfalse, ha'P]
    · have hno_zero : ∀ w ∈ openChamber x' a', ⟪w, v⟫ ≠ 0 := fun w hw hzero ↦
        ha'P ((mem_realizedSignPatterns_proj_iff hgp a').mpr
          ⟨w, hw, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hzero⟩)
      have hnot_both : ¬ ((a', true) ∈ T ∧ (a', false) ∈ T) := by
        rintro ⟨htrue, hfalse⟩
        obtain ⟨wPos, hwPos⟩ := (hmemT a' true).mp htrue
        obtain ⟨wNeg, hwNeg⟩ := (hmemT a' false).mp hfalse
        rw [hsnoc] at hwPos hwNeg; have hwPos_v : 0 < ⟪wPos, v⟫ := by simpa using hwPos.2
        have hwNeg_v : ⟪wNeg, v⟫ < 0 := by
          have h : (-1 : ℝ) * ⟪wNeg, v⟫ > 0 := by simpa using hwNeg.2
          linarith
        let denom : ℝ := ⟪wPos, v⟫ - ⟪wNeg, v⟫
        have hdenom : 0 < denom := sub_pos.mpr (lt_trans hwNeg_v hwPos_v)
        let p : ℝ := (-⟪wNeg, v⟫) / denom; let q : ℝ := ⟪wPos, v⟫ / denom
        have hpq : p + q = 1 := by
          dsimp [p, q]; rw [← add_div, div_eq_one_iff_eq hdenom.ne']; dsimp [denom]; ring
        have hw0_mem := convex_openChamber x' a' hwPos.1 hwNeg.1
          (div_pos (neg_pos.mpr hwNeg_v) hdenom).le (div_pos hwPos_v hdenom).le hpq
        exact hno_zero _ hw0_mem (by
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
          dsimp [p, q, denom]; field_simp; ring)
      obtain ⟨w₁, hw₁⟩ := mem_realizedSignPatterns_iff.mp ha'
      rcases lt_or_gt_of_ne (hno_zero w₁ hw₁) with hlt | hgt
      · have hfalse : (a', false) ∈ T :=
          (hmemT a' false).mpr ⟨w₁, (hsnoc _ _ _).mpr ⟨hw₁, by simp [hlt]⟩⟩
        have htrue : (a', true) ∉ T := fun htr ↦ hnot_both ⟨htr, hfalse⟩
        simp [htrue, hfalse, ha'P]
      · have htrue : (a', true) ∈ T :=
          (hmemT a' true).mpr ⟨w₁, (hsnoc _ _ _).mpr ⟨hw₁, by simp [hgt]⟩⟩
        have hfalse : (a', false) ∉ T := fun hfa ↦ hnot_both ⟨htrue, hfa⟩
        simp [htrue, hfalse, ha'P]
  have hfiltT : (realizedSignPatterns x' ×ˢ (Finset.univ : Finset Bool)).filter (· ∈ T) = T := by
    ext p; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hp ↦ hT_sub hp
  have hfiltP : (realizedSignPatterns x').filter (· ∈ P) = P := by
    ext a'; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun ha' ↦ hP_sub ha'
  have hcardT : (realizedSignPatterns x).card = T.card := (Finset.card_map _).symm
  rw [hcardT, ← hfiltT, Finset.card_filter, Finset.sum_product,
    Finset.sum_congr rfl fun a' ha' ↦ (Fintype.sum_bool _).trans (hfiber a' ha'),
    Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.card_filter, hfiltP]

private lemma sum_choose_pascal (m r : ℕ) :
    (∑ k ∈ Finset.range (r + 1), (m + 1).choose k) =
      (∑ k ∈ Finset.range (r + 1), m.choose k) + ∑ k ∈ Finset.range r, m.choose k := by
  rw [Finset.sum_range_succ' (fun k ↦ (m + 1).choose k) r, show
      (∑ k ∈ Finset.range r, (m + 1).choose (k + 1)) =
        (∑ k ∈ Finset.range r, m.choose k) + ∑ k ∈ Finset.range r, m.choose (k + 1) by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.choose_succ_succ, add_comm],
    Nat.choose_zero_right, show (∑ k ∈ Finset.range (r + 1), m.choose k) =
      (∑ k ∈ Finset.range r, m.choose (k + 1)) + 1 by
      rw [Finset.sum_range_succ' (fun k ↦ m.choose k) r, Nat.choose_zero_right]]
  omega

private lemma card_realizedSignPatterns_aux :
    ∀ d n : ℕ, 0 < n →
      ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        (V : Submodule ℝ E) [Module.Finite ℝ V]
        (x : Fin n → E), IsGeneralPositionIn V x → Module.finrank ℝ V = d →
        (realizedSignPatterns x).card = 2 * ∑ k ∈ Finset.range d, (n - 1).choose k
  | 0, n, hn, E, _, _, V, _, x, hgp, hd => by
    rw [card_realizedSignPatterns_dim_zero hn hgp hd]; simp
  | 1, n, hn, E, _, _, V, _, x, hgp, hd => by
    rw [card_realizedSignPatterns_dim_one hn hgp hd]; simp
  | d + 2, 1, _, E, _, _, V, _, x, hgp, hd => by
    rw [card_realizedSignPatterns_len_one (by omega) hgp hd, Finset.sum_range_succ']; simp
  | d + 2, n + 2, _, E, _, _, V, _, x, hgp, hd => by
    have hv0 : x (Fin.last (n + 1)) ≠ 0 := hgp.ne_zero (by omega) (Fin.last (n + 1))
    let v : E := x (Fin.last (n + 1)); let V' : Submodule ℝ E := V ⊓ (ℝ ∙ v)ᗮ
    have : Module.Finite ℝ V' :=
      FiniteDimensional.of_injective _ (Submodule.inclusion_injective inf_le_left)
    have : CompleteSpace (↥V') := FiniteDimensional.completeSpace ℝ (↥V')
    have hdV' : Module.finrank ℝ V' = d + 1 := by
      have h := finrank_inf_orthogonal_singleton (hgp.mem (Fin.last (n + 1))) hv0
      change Module.finrank ℝ V' + 1 = Module.finrank ℝ V at h; omega
    have hrec := chamber_split_rec hgp hv0
    have ih1 := card_realizedSignPatterns_aux (d + 2) (n + 1) (Nat.succ_pos n)
      E V (Fin.init x) (isGeneralPositionIn_init hgp) hd
    have ih2 := card_realizedSignPatterns_aux (d + 1) (n + 1) (Nat.succ_pos n)
      E V' (fun j : Fin (n + 1) ↦ V'.starProjection (Fin.init x j))
      (isGeneralPositionIn_proj hgp hd) hdV'
    have hpas := sum_choose_pascal n (d + 1)
    rw [show d + 1 + 1 = d + 2 from rfl] at hpas
    simp only [Nat.add_sub_cancel] at ih1 ih2; rw [show n + 2 - 1 = n + 1 from rfl, hpas]
    change (realizedSignPatterns x).card = (realizedSignPatterns (Fin.init x)).card +
      (realizedSignPatterns (fun j : Fin (n + 1) ↦ V'.starProjection (Fin.init x j))).card at hrec
    omega

end SchlafliProof

section MainTheorems

/-- **Schläfli's Chamber-Counting Theorem**: for `n > 0` hyperplanes in general position inside a
finite-dimensional subspace `V` of `finrank ℝ V = d`, the number of open chambers (realized sign
patterns) equals `2 * ∑ k ∈ Finset.range d, (n - 1).choose k`. -/
theorem card_realizedSignPatterns_generalPosition
    {V : Submodule ℝ E} [Module.Finite ℝ V] {n d : ℕ} (hn : 0 < n)
    {x : Fin n → E} (hgp : IsGeneralPositionIn V x) (hd : Module.finrank ℝ V = d) :
    (realizedSignPatterns x).card = 2 * ∑ k ∈ Finset.range d, (n - 1).choose k :=
  card_realizedSignPatterns_aux d n hn E V x hgp hd

/-- When `0 < n ≤ d`, `n` central hyperplanes in general position in a `d`-dimensional subspace
partition the space into `2 ^ n` open chambers (all sign patterns are realized). -/
theorem card_realizedSignPatterns_generalPosition_of_le
    {V : Submodule ℝ E} {n d : ℕ} (hn : 0 < n) (hnd : n ≤ d)
    {x : Fin n → E} (hgp : IsGeneralPositionIn V x) (hd : Module.finrank ℝ V = d) :
    (realizedSignPatterns x).card = 2 ^ n := by
  have : Module.Finite ℝ V := Module.finite_of_finrank_pos (by omega)
  rw [card_realizedSignPatterns_generalPosition hn hgp hd]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsum : (∑ k ∈ Finset.range d, m.choose k) = ∑ k ∈ Finset.range (m + 1), m.choose k := by
    refine (Finset.sum_subset (Finset.range_mono hnd) fun k _ hk ↦ ?_).symm
    rw [Finset.mem_range, not_lt] at hk; exact Nat.choose_eq_zero_of_lt hk
  rw [Nat.add_sub_cancel, hsum, Nat.sum_range_choose m, pow_succ']

/-- In a `2`-dimensional subspace (`d = 2`), `n > 0` distinct lines through the origin (which are
automatically in general position) partition the space into `2 * n` open sectors. -/
theorem card_realizedSignPatterns_generalPosition_dim_two
    {V : Submodule ℝ E} {n : ℕ} (hn : 0 < n)
    {x : Fin n → E} (hgp : IsGeneralPositionIn V x) (hd : Module.finrank ℝ V = 2) :
    (realizedSignPatterns x).card = 2 * n := by
  have : Module.Finite ℝ V := Module.finite_of_finrank_pos (by omega)
  rw [card_realizedSignPatterns_generalPosition hn hgp hd]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [Finset.sum_range_succ]; ring

end MainTheorems

section Witnesses

/-- Standard basis normal vectors `!₂[1, 0]` and `!₂[0, 1]` in `EuclideanSpace ℝ (Fin 2)`. -/
def stdBasisTwo : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[(1 : ℝ), 0], !₂[(0 : ℝ), 1]]

/-- Definitional unfolding of `stdBasisTwo`. -/
lemma stdBasisTwo_def : stdBasisTwo = ![!₂[(1 : ℝ), 0], !₂[(0 : ℝ), 1]] := by rfl

/-- The standard basis of `EuclideanSpace ℝ (Fin 2)` is in general position in `⊤`. -/
theorem isGeneralPositionIn_stdBasisTwo :
    IsGeneralPositionIn (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) stdBasisTwo := by
  refine ⟨fun _ ↦ Submodule.mem_top, fun s _ ↦ ?_⟩
  have hli : LinearIndependent ℝ stdBasisTwo := Fintype.linearIndependent_iff.mpr fun c hc j ↦ by
    rw [Fin.sum_univ_two] at hc
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
    simp only [stdBasisTwo, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply] at h0 h1
    fin_cases j <;> simp <;> linarith
  exact hli.comp (Subtype.val : s → Fin 2) Subtype.coe_injective

/-- The coordinate axes in `ℝ²` (`n = 2`, `d = 2`) realize `4` open quadrants. -/
theorem card_realizedSignPatterns_stdBasisTwo : (realizedSignPatterns stdBasisTwo).card = 4 := by
  simpa using card_realizedSignPatterns_generalPosition_of_le (n := 2) (d := 2) (by decide)
    le_rfl isGeneralPositionIn_stdBasisTwo (by simp)

/-- Three distinct lines through the origin in `EuclideanSpace ℝ (Fin 2)` with normals
`(1, 0)`, `(0, 1)`, `(1, 1)`. -/
def threeLinesTwo : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[(1 : ℝ), 0], !₂[(0 : ℝ), 1], !₂[(1 : ℝ), 1]]

/-- Definitional unfolding of `threeLinesTwo`. -/
lemma threeLinesTwo_def :
    threeLinesTwo = ![!₂[(1 : ℝ), 0], !₂[(0 : ℝ), 1], !₂[(1 : ℝ), 1]] := by rfl

/-- Three pairwise non-collinear lines through the origin in `ℝ²` satisfy general position in `⊤`
(since `finrank ℝ ⊤ = 2`). -/
theorem isGeneralPositionIn_threeLinesTwo :
    IsGeneralPositionIn (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) threeLinesTwo := by
  refine ⟨fun _ ↦ Submodule.mem_top, fun s hs ↦ ?_⟩
  rw [show Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) = 2 by simp] at hs
  refine Fintype.linearIndependent_iff.mpr fun c hc j ↦ ?_
  have ⟨k₀, hk₀⟩ : ∃ k : Fin 3, k ∉ s := by
    by_contra hall; push Not at hall
    have hc3 := Finset.card_le_card (fun k _ ↦ hall k : (Finset.univ : Finset (Fin 3)) ⊆ s)
    simp at hc3; omega
  let f : Fin 3 → ℝ := fun i ↦ if hi : i ∈ s then c ⟨i, hi⟩ else 0
  have hsum : f 0 • threeLinesTwo 0 + f 1 • threeLinesTwo 1 + f 2 • threeLinesTwo 2 = 0 := by
    rw [← Fin.sum_univ_three (fun i ↦ f i • threeLinesTwo i),
      ← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi ↦ by simp [f, hi]),
      ← Finset.sum_coe_sort s]
    exact (Finset.sum_congr rfl fun i _ ↦ by simp [f, i.2]).trans hc
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hsum
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hsum
  simp only [threeLinesTwo, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, PiLp.zero_apply] at h0 h1
  have hfk₀ : f k₀ = 0 := by simp [f, hk₀]
  have hall : ∀ i : Fin 3, f i = 0 := fun i ↦ by
    fin_cases k₀ <;> fin_cases i <;> simp at hfk₀ ⊢ <;> linarith
  simpa [f, j.2] using hall j.1

/-- Three distinct lines through the origin in `ℝ²` (`n = 3`, `d = 2`) realize `6` open sectors
(strictly fewer than `2 ^ 3 = 8`). -/
theorem card_realizedSignPatterns_threeLinesTwo :
    (realizedSignPatterns threeLinesTwo).card = 6 ∧
      (realizedSignPatterns threeLinesTwo).card < 2 ^ 3 := by
  have hcard := card_realizedSignPatterns_generalPosition_dim_two (n := 3)
    (by decide) isGeneralPositionIn_threeLinesTwo (by simp)
  omega

/-- Three lines through the origin in `EuclideanSpace ℝ (Fin 2)` with a repeated normal vector
`![!₂[1, 0], !₂[0, 1], !₂[1, 0]]`, failing general position. -/
def degenerateThreeLinesTwo : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[(1 : ℝ), 0], !₂[(0 : ℝ), 1], !₂[(1 : ℝ), 0]]

/-- Definitional unfolding of `degenerateThreeLinesTwo`. -/
lemma degenerateThreeLinesTwo_def :
    degenerateThreeLinesTwo = ![!₂[(1 : ℝ), 0], !₂[(0 : ℝ), 1], !₂[(1 : ℝ), 0]] := by rfl

/-- The arrangement `degenerateThreeLinesTwo` fails `IsGeneralPositionIn ⊤`. -/
theorem not_isGeneralPositionIn_degenerateThreeLinesTwo :
    ¬ IsGeneralPositionIn
      (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) degenerateThreeLinesTwo := fun hgp ↦ by
  have hli := hgp.linearIndependent (s := {0, 2}) (by simp)
  have heq : degenerateThreeLinesTwo (⟨0, by decide⟩ : ({0, 2} : Finset (Fin 3))) =
      degenerateThreeLinesTwo (⟨2, by decide⟩ : ({0, 2} : Finset (Fin 3))) := by
    simp [degenerateThreeLinesTwo]
  exact absurd (congrArg Subtype.val (hli.injective heq)) (by decide)

/-- Because two normals coincide, `degenerateThreeLinesTwo` realizes only `4` open chambers
(strictly fewer than `6` and `8`). -/
theorem card_realizedSignPatterns_degenerateThreeLinesTwo :
    (realizedSignPatterns degenerateThreeLinesTwo).card = 4 ∧
      (realizedSignPatterns degenerateThreeLinesTwo).card < 6 := by
  let emb : (Fin 2 → Bool) ↪ (Fin 3 → Bool) :=
    ⟨fun a ↦ ![a 0, a 1, a 0], fun a b h ↦ by
      ext i; fin_cases i <;> [exact congrFun h 0; exact congrFun h 1]⟩
  have hsub : realizedSignPatterns degenerateThreeLinesTwo =
      (realizedSignPatterns stdBasisTwo).map emb := by
    ext a; simp only [mem_realizedSignPatterns_iff, Finset.mem_map]
    refine ⟨?_, ?_⟩
    · rintro ⟨w, hw⟩
      have h0 := mem_openChamber_iff.mp hw 0; have h1 := mem_openChamber_iff.mp hw 1
      have h2 := mem_openChamber_iff.mp hw 2
      have hin02 : ⟪w, degenerateThreeLinesTwo 2⟫ = ⟪w, degenerateThreeLinesTwo 0⟫ := by
        simp [degenerateThreeLinesTwo]
      have ha02 : a 0 = a 2 := by
        cases ha0 : a 0 <;> cases ha2 : a 2 <;>
          simp only [ha0, ha2, hin02, ↓reduceIte, Bool.false_eq_true] at h0 h2 <;>
          first | rfl | linarith
      refine ⟨![a 0, a 1], ⟨w, mem_openChamber_iff.mpr fun j ↦ ?_⟩, ?_⟩
      · fin_cases j <;> [exact h0; exact h1]
      · ext i; fin_cases i <;> [rfl; rfl; (change a 0 = a 2; exact ha02)]
    · rintro ⟨a', ⟨w, hw⟩, rfl⟩
      exact ⟨w, mem_openChamber_iff.mpr fun j ↦ by
        fin_cases j <;> [exact mem_openChamber_iff.mp hw 0;
          exact mem_openChamber_iff.mp hw 1; exact mem_openChamber_iff.mp hw 0]⟩
  rw [hsub, Finset.card_map, card_realizedSignPatterns_stdBasisTwo]; omega

end Witnesses

end HyperplaneArrangement
