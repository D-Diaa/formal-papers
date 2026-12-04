module

public import PaperLib.Combinatorics.HypergraphRegularity.PolyadicSimplexCounting
public import PaperLib.Probability.Concentration.UniformSubset

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Random Complex Sampling Theorem (Czygrinow–Nagle)
Pure-proof under standard Lean axioms of the Czygrinow–Nagle random complex sampling theorem on
canonical
`TauCeti.HypergraphComplex` carriers via the off-diagonal octahedral box sum and heterogeneous
product swap-Lipschitz Azuma–Hoeffding concentration.

## Main declarations
* `TauCeti.HypergraphComplex.induce`, `induce_def`, `faces_induce`, `mem_induce_faces`,
  `induce_induce`, `TauCeti.HypergraphComplex.IsPartiteComplex.induce`
* `TauCeti.centeredTupleEval`, `TauCeti.octahedralSum`, `TauCeti.strictOctahedralSum`,
  `TauCeti.normStrictOctahedralSum`
* `TauCeti.abs_octahedralSum_sub_strictOctahedralSum_le`,
  `TauCeti.mean_normStrictOctahedralSum_piFinset_powersetCard`,
  `TauCeti.isProdSwapLipschitz_normStrictOctahedralSum`
* `TauCeti.random_complex_sampling_prob_ge`
* `TauCeti.induce_and_strictOctahedralSum_complete_fin4`,
  `TauCeti.strictOctahedralSum_and_not_regular_empty_fin4` -/

public section

open Finset

namespace TauCeti

/-! ### 1. Induced Hypergraph Complexes -/

namespace HypergraphComplex

section Induce

variable {V : Type*} [DecidableEq V]

/-- The induced hypergraph complex `J[U]` on `U : Finset V`, retaining all faces of `J` contained
in `U`. -/
def induce {k : ℕ} (J : HypergraphComplex k V) (U : Finset V) : HypergraphComplex k V where
  faces j hj := (J.faces j hj).filter (· ⊆ U)
  face_card j hj s hs := J.face_card j hj s (mem_filter.mp hs).1
  down_closed j hj s hs t hts htk :=
    mem_filter.mpr ⟨J.down_closed j hj s (mem_filter.mp hs).1 t hts htk,
      hts.trans (mem_filter.mp hs).2⟩
  empty_mem := mem_filter.mpr ⟨J.empty_mem, empty_subset U⟩

/-- Definitional unfolding of `J.induce U`. -/
lemma induce_def {k : ℕ} (J : HypergraphComplex k V) (U : Finset V) :
    J.induce U =
      { faces := fun j hj ↦ (J.faces j hj).filter (· ⊆ U)
        face_card := fun j hj s hs ↦ J.face_card j hj s (mem_filter.mp hs).1
        down_closed := fun j hj s hs t hts htk ↦
          mem_filter.mpr ⟨J.down_closed j hj s (mem_filter.mp hs).1 t hts htk,
            hts.trans (mem_filter.mp hs).2⟩
        empty_mem := mem_filter.mpr ⟨J.empty_mem, empty_subset U⟩ } := by rfl

/-- Level-`j` faces of `J.induce U` are `(J.faces j hj).filter (· ⊆ U)`. -/
lemma faces_induce {k : ℕ} (J : HypergraphComplex k V) (U : Finset V) (j : ℕ) (hj : j ≤ k) :
    (J.induce U).faces j hj = (J.faces j hj).filter (· ⊆ U) := by rfl

/-- Membership characterization for `(J.induce U).faces j hj`. -/
@[simp, grind =] lemma mem_induce_faces {k : ℕ} {J : HypergraphComplex k V} {U : Finset V}
    {j : ℕ} {hj : j ≤ k} {s : Finset V} :
    s ∈ (J.induce U).faces j hj ↔ s ∈ J.faces j hj ∧ s ⊆ U := by rw [faces_induce, mem_filter]

/-- Composition law for induced hypergraph complexes: `(J.induce U).induce W = J.induce (U ∩ W)`.
-/
@[simp, grind =] lemma induce_induce {k : ℕ} (J : HypergraphComplex k V) (U W : Finset V) :
    (J.induce U).induce W = J.induce (U ∩ W) := by ext j hj s; simp [subset_inter_iff, and_assoc]

/-- Inducing an `ℓ`-partite complex `J` on `univ.biUnion S` for subparts `S i ⊆ P i` yields an
`ℓ`-partite complex on `S`. -/
theorem IsPartiteComplex.induce {k ℓ : ℕ} {J : HypergraphComplex k V} {P S : Fin ℓ → Finset V}
    (hpart : J.IsPartiteComplex P) (hSP : ∀ i : Fin ℓ, S i ⊆ P i) :
    (J.induce (univ.biUnion S)).IsPartiteComplex S := by
  rcases isPartiteComplex_iff.mp hpart with ⟨hdisj, hfaces, h1⟩
  refine isPartiteComplex_iff.mpr ⟨fun _ _ hne ↦ (hdisj hne).mono (hSP _) (hSP _),
    fun j hj f hf ↦ ⟨(mem_induce_faces.mp hf).2, fun i ↦
      (card_le_card (inter_subset_inter_left (hSP i))).trans
        ((hfaces j hj f (mem_induce_faces.mp hf).1).2 i)⟩,
    fun hk1 ↦ by
      ext s; simp only [mem_induce_faces, h1 hk1, mem_powersetCard]
      have hbiU : univ.biUnion S ⊆ univ.biUnion P :=
        biUnion_subset.mpr fun i _ ↦ (hSP i).trans (subset_biUnion_of_mem P (mem_univ i))
      exact ⟨fun ⟨⟨_, hc⟩, hs⟩ ↦ ⟨hs, hc⟩, fun ⟨hs, hc⟩ ↦ ⟨⟨hs.trans hbiU, hc⟩, hs⟩⟩⟩

end Induce

end HypergraphComplex

open HypergraphComplex (partiteCliques partiteSupportedCliques isPartiteComplex_iff
  isPartitePolyadicRegular_iff mem_partiteCliques mem_partiteSupportedCliques mem_induce_faces)
open HypergraphComplex.PolyadicCounting (faces_eq_of_eq isPartitePolyadicRegular_discrepancy
  isPartitePolyadicRegular_mono_delta)

/-! ### 2. Octahedral and Strict (Off-Diagonal) Box Sums -/

section StrictOctahedral

variable {V : Type*} [DecidableEq V]

private lemma card_offDiag_cast {α : Type*} (A : Finset α) :
    (#(A.offDiag) : ℝ) = (#A : ℝ) * ((#A : ℝ) - 1) := by
  rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self #A), Nat.cast_mul]; ring

private lemma prod_offDiag_le_sq {α : Type*} {j : ℕ} (S : Fin j → Finset α) :
    ∏ i : Fin j, ((#(S i) : ℝ) * ((#(S i) : ℝ) - 1)) ≤ (∏ i : Fin j, (#(S i) : ℝ)) ^ 2 := by
  rw [sq, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun i _ ↦ card_offDiag_cast (S i) ▸ Nat.cast_nonneg _)
    (fun i _ ↦ by nlinarith [Nat.cast_nonneg (α := ℝ) #(S i)])

private lemma prod_sq_sub_offDiag_le {α : Type*} {j m : ℕ} (hm : 1 ≤ m) {S : Fin j → Finset α}
    (hS : ∀ i : Fin j, m ≤ #(S i)) :
    (∏ i : Fin j, (#(S i) : ℝ)) ^ 2 - ∏ i : Fin j, ((#(S i) : ℝ) * ((#(S i) : ℝ) - 1)) ≤
      ((j : ℝ) / (m : ℝ)) * (∏ i : Fin j, (#(S i) : ℝ)) ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1m0 : (0 : ℝ) ≤ 1 - 1 / (m : ℝ) := by rw [sub_nonneg, div_le_one hm_pos]; exact_mod_cast hm
  have hprod : (1 - 1 / (m : ℝ)) ^ j * (∏ i : Fin j, (#(S i) : ℝ)) ^ 2 ≤
      ∏ i : Fin j, ((#(S i) : ℝ) * ((#(S i) : ℝ) - 1)) := by
    rw [← prod_pow, show (1 - 1 / (m : ℝ)) ^ j = ∏ _i : Fin j, (1 - 1 / (m : ℝ)) by
      rw [prod_const, card_univ, Fintype.card_fin], ← prod_mul_distrib]
    refine prod_le_prod₀ (fun _ _ ↦ mul_nonneg h1m0 (sq_nonneg _)) fun i _ ↦ ?_
    have hSi : (m : ℝ) ≤ (#(S i) : ℝ) := Nat.cast_le.mpr (hS i)
    refine (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (one_div_le_one_div_of_le hm_pos hSi) 1) (sq_nonneg _)).trans_eq ?_
    field_simp [(hm_pos.trans_le hSi).ne']
  have hbern : 1 - (j : ℝ) / (m : ℝ) ≤ (1 - 1 / (m : ℝ)) ^ j := by
    have hb := one_add_mul_le_pow (a := -(1 / (m : ℝ))) (by linarith) j
    rwa [show 1 + (j : ℝ) * -(1 / (m : ℝ)) = 1 - (j : ℝ) / (m : ℝ) by ring,
      show 1 + -(1 / (m : ℝ)) = 1 - 1 / (m : ℝ) by ring] at hb
  linarith [(mul_le_mul_of_nonneg_right hbern (sq_nonneg (∏ i, (#(S i) : ℝ)))).trans hprod]

/-- Pointwise centered evaluation of a `j`-tuple `x : Fin j → V` for `(H, G)` at density `d`:
`1_{e ∈ H} - d` when every `(j - 1)`-subset of `e = univ.image x` lies in `G`, and `0` otherwise.
-/
def centeredTupleEval {j : ℕ} (H G : Finset (Finset V)) (d : ℝ) (x : Fin j → V) : ℝ :=
  if (univ.image x).powersetCard (j - 1) ⊆ G then (if univ.image x ∈ H then 1 else 0) - d else 0

/-- Definitional unfolding of `centeredTupleEval H G d`. -/
lemma centeredTupleEval_def (j : ℕ) (H G : Finset (Finset V)) (d : ℝ) :
    centeredTupleEval (j := j) H G d = fun (x : Fin j → V) ↦
      if (univ.image x).powersetCard (j - 1) ⊆ G then
        (if univ.image x ∈ H then 1 else 0) - d else 0 := by rfl

/-- Pointwise evaluation of `centeredTupleEval H G d`. -/
@[simp, grind =] lemma centeredTupleEval_apply {j : ℕ} (H G : Finset (Finset V)) (d : ℝ)
    (x : Fin j → V) :
    centeredTupleEval H G d x =
      if (univ.image x).powersetCard (j - 1) ⊆ G then
        (if univ.image x ∈ H then 1 else 0) - d else 0 := by rfl

/-- For `d ∈ [0, 1]`, every value of `centeredTupleEval H G d` lies in `[-1, 1]`. -/
lemma abs_centeredTupleEval_le_one {j : ℕ} (H G : Finset (Finset V)) {d : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (x : Fin j → V) : |centeredTupleEval H G d x| ≤ 1 := by
  rw [centeredTupleEval_apply]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith

private def octProd {j : ℕ} (H G : Finset (Finset V)) (d : ℝ) (p : Fin j → V × V) : ℝ :=
  ∏ ε : Fin j → Bool, centeredTupleEval H G d (fun i ↦ if ε i then (p i).2 else (p i).1)

private lemma abs_octProd_le_one {j : ℕ} (H G : Finset (Finset V)) {d : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (p : Fin j → V × V) : |octProd H G d p| ≤ 1 := by
  rw [octProd, abs_prod]
  exact prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun _ _ ↦ abs_centeredTupleEval_le_one H G hd0 hd1 _

/-- Full octahedral box sum of `(H, G)` at density `d` across `S : Fin j → Finset V`. -/
def octahedralSum {j : ℕ} (H G : Finset (Finset V)) (d : ℝ) (S : Fin j → Finset V) : ℝ :=
  ∑ p ∈ Fintype.piFinset (fun i : Fin j ↦ S i ×ˢ S i),
    ∏ ε : Fin j → Bool, centeredTupleEval H G d (fun i ↦ if ε i then (p i).2 else (p i).1)

/-- Definitional unfolding of `octahedralSum H G d S`. -/
lemma octahedralSum_def {j : ℕ} (H G : Finset (Finset V)) (d : ℝ) (S : Fin j → Finset V) :
    octahedralSum H G d S = ∑ p ∈ Fintype.piFinset (fun i : Fin j ↦ S i ×ˢ S i),
      ∏ ε : Fin j → Bool,
        centeredTupleEval H G d (fun i ↦ if ε i then (p i).2 else (p i).1) := by rfl

/-- Strict (off-diagonal) octahedral box sum of `(H, G)` at density `d` across
`S : Fin j → Finset V`, summing over tuples of distinct vertex pairs `(p i).1 ≠ (p i).2` in each
part `S i`. -/
def strictOctahedralSum {j : ℕ} (H G : Finset (Finset V)) (d : ℝ) (S : Fin j → Finset V) : ℝ :=
  ∑ p ∈ Fintype.piFinset (fun i : Fin j ↦ (S i).offDiag),
    ∏ ε : Fin j → Bool, centeredTupleEval H G d (fun i ↦ if ε i then (p i).2 else (p i).1)

/-- Definitional unfolding of `strictOctahedralSum H G d S`. -/
lemma strictOctahedralSum_def {j : ℕ} (H G : Finset (Finset V)) (d : ℝ) (S : Fin j → Finset V) :
    strictOctahedralSum H G d S = ∑ p ∈ Fintype.piFinset (fun i : Fin j ↦ (S i).offDiag),
      ∏ ε : Fin j → Bool,
        centeredTupleEval H G d (fun i ↦ if ε i then (p i).2 else (p i).1) := by rfl

/-- Normalized strict (off-diagonal) octahedral box sum, dividing `strictOctahedralSum H G d S` by
the number of off-diagonal tuples `∏ i, #(S i) * (#(S i) - 1)`. -/
noncomputable def normStrictOctahedralSum {j : ℕ} (H G : Finset (Finset V)) (d : ℝ)
    (S : Fin j → Finset V) : ℝ :=
  strictOctahedralSum H G d S / ∏ i : Fin j, ((#(S i) : ℝ) * ((#(S i) : ℝ) - 1))

/-- Definitional unfolding of `normStrictOctahedralSum H G d S`. -/
lemma normStrictOctahedralSum_def {j : ℕ} (H G : Finset (Finset V)) (d : ℝ)
    (S : Fin j → Finset V) :
    normStrictOctahedralSum H G d S =
      strictOctahedralSum H G d S / ∏ i : Fin j, ((#(S i) : ℝ) * ((#(S i) : ℝ) - 1)) := by rfl

/-- **Full vs strict octahedral comparison**: for any parts `S : Fin j → Finset V` and `d ∈ [0, 1]`,
`octahedralSum H G d S` and `strictOctahedralSum H G d S` differ by at most the number of diagonal
pairs `(∏ i, #(S i)) ^ 2 - ∏ i, #(S i) * (#(S i) - 1)`. -/
theorem abs_octahedralSum_sub_strictOctahedralSum_le {j : ℕ} (S : Fin j → Finset V)
    (H G : Finset (Finset V)) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    |octahedralSum H G d S - strictOctahedralSum H G d S| ≤
      (∏ i : Fin j, (#(S i) : ℝ)) ^ 2 - ∏ i : Fin j, ((#(S i) : ℝ) * ((#(S i) : ℝ) - 1)) := by
  set F := Fintype.piFinset (fun i : Fin j ↦ S i ×ˢ S i)
  set O := Fintype.piFinset (fun i : Fin j ↦ (S i).offDiag)
  have hOF : O ⊆ F := fun p hp ↦ Fintype.mem_piFinset.mpr fun i ↦
    let h := mem_offDiag.mp ((Fintype.mem_piFinset.mp hp) i); mem_product.mpr ⟨h.1, h.2.1⟩
  rw [show octahedralSum H G d S - strictOctahedralSum H G d S = ∑ p ∈ F \ O, octProd H G d p by
    rw [octahedralSum_def, strictOctahedralSum_def, ← sum_sdiff hOF]
    exact add_sub_cancel_right _ _]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun p _ ↦
    abs_octProd_le_one H G hd0 hd1 p).trans_eq ?_)
  rw [sum_const, nsmul_eq_mul, mul_one, card_sdiff_of_subset hOF, Nat.cast_sub (card_le_card hOF)]
  simp only [F, O, Fintype.card_piFinset, Nat.cast_prod, card_product, Nat.cast_mul,
    card_offDiag_cast, sq, prod_mul_distrib]

private lemma normStrictOctahedralSum_le_of_octahedralSum {j m : ℕ} (hm2 : 2 ≤ m) (h2j : 2 * j ≤ m)
    {P : Fin j → Finset V} (hP : ∀ i : Fin j, m ≤ #(P i)) (H G : Finset (Finset V)) {d β : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hβ : 0 ≤ β)
    (hbox : octahedralSum H G d P ≤ β * (∏ i : Fin j, (#(P i) : ℝ)) ^ 2) :
    normStrictOctahedralSum H G d P ≤ 2 * (β + (j : ℝ) / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  set Noff : ℝ := ∏ i : Fin j, ((#(P i) : ℝ) * ((#(P i) : ℝ) - 1))
  have hNoff_pos : 0 < Noff := prod_pos fun i _ ↦ by
    have : (2 : ℝ) ≤ (#(P i) : ℝ) := Nat.cast_le.mpr (hm2.trans (hP i)); nlinarith
  have hjm : (j : ℝ) / (m : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hm_pos two_pos]; have : (2 * j : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2j
    linarith
  have hdiag := prod_sq_sub_offDiag_le (by omega) hP
  have hhalf : (∏ i : Fin j, (#(P i) : ℝ)) ^ 2 ≤ 2 * Noff := by
    nlinarith [mul_le_mul_of_nonneg_right hjm (sq_nonneg (∏ i, (#(P i) : ℝ)))]
  rw [normStrictOctahedralSum_def, div_le_iff₀ hNoff_pos]
  nlinarith [(abs_le.mp (abs_octahedralSum_sub_strictOctahedralSum_le P H G hd0 hd1)).1,
    show 0 ≤ β + (j : ℝ) / (m : ℝ) by positivity]

private lemma octahedralSum_le_of_normStrictOctahedralSum {j m : ℕ} (hm2 : 2 ≤ m)
    {S : Fin j → Finset V} (hS : ∀ i : Fin j, m ≤ #(S i)) (H G : Finset (Finset V)) {d α : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hα : 0 ≤ α)
    (hnorm : normStrictOctahedralSum H G d S ≤ α) :
    octahedralSum H G d S ≤ (α + (j : ℝ) / (m : ℝ)) * (∏ i : Fin j, (#(S i) : ℝ)) ^ 2 := by
  have hNoff_pos : 0 < ∏ i : Fin j, ((#(S i) : ℝ) * ((#(S i) : ℝ) - 1)) := prod_pos fun i _ ↦ by
    have : (2 : ℝ) ≤ (#(S i) : ℝ) := Nat.cast_le.mpr (hm2.trans (hS i)); nlinarith
  nlinarith [(div_le_iff₀ hNoff_pos).mp hnorm,
    (abs_le.mp (abs_octahedralSum_sub_strictOctahedralSum_le S H G hd0 hd1)).2,
    prod_sq_sub_offDiag_le (by omega) hS, prod_offDiag_le_sq S]

/-! ### 3. Forward and Converse Regularity Bounds for `octahedralSum` -/

private def localPiCons {m : ℕ} (α : Fin (m + 1) → Type*) :
    α 0 × (∀ i : Fin m, α i.succ) ≃ (∀ i : Fin (m + 1), α i) where
  toFun p := Fin.cons p.1 p.2
  invFun x := (x 0, fun i ↦ x i.succ)
  left_inv p := Prod.ext rfl (funext fun i ↦ Fin.cons_succ p.1 p.2 i)
  right_inv _ := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i

private def localBoxSum {j : ℕ} {α : Fin j → Type*} [∀ i, Fintype (α i)]
    (f : (∀ i : Fin j, α i) → ℝ) : ℝ :=
  ∑ x₀ : ∀ i, α i, ∑ x₁ : ∀ i, α i, ∏ ε : Fin j → Bool, f (fun i ↦ if ε i then x₁ i else x₀ i)

private lemma localBoxSum_succ {m : ℕ} {α : Fin (m + 1) → Type*} [∀ i, Fintype (α i)]
    (f : (∀ i : Fin (m + 1), α i) → ℝ) :
    localBoxSum f = ∑ u₀ : α 0, ∑ u₁ : α 0,
      localBoxSum (fun y : ∀ i : Fin m, α i.succ ↦ f (Fin.cons u₀ y) * f (Fin.cons u₁ y)) := by
  let ePi := localPiCons α; let eB := localPiCons (fun _ : Fin (m + 1) ↦ Bool)
  have hprod : ∀ (u₀ u₁ : α 0) (y₀ y₁ : ∀ i : Fin m, α i.succ),
      (∏ ε : Fin (m + 1) → Bool,
        f (fun i ↦ if ε i then Fin.cons u₁ y₁ i else Fin.cons u₀ y₀ i)) =
      ∏ ε' : Fin m → Bool, (f (Fin.cons u₀ fun i ↦ if ε' i then y₁ i else y₀ i) *
        f (Fin.cons u₁ fun i ↦ if ε' i then y₁ i else y₀ i)) := fun u₀ u₁ y₀ y₁ ↦ by
    rw [← Equiv.prod_comp eB, Fintype.prod_prod_type, Fintype.prod_bool, prod_mul_distrib, mul_comm]
    congr 1 <;> exact prod_congr rfl fun _ _ ↦ congrArg f (funext fun i ↦
      Fin.cases (by simp [eB, localPiCons]) (fun _ ↦ by simp [eB, localPiCons]) i)
  unfold localBoxSum
  rw [← Equiv.sum_comp ePi]; simp_rw [← Equiv.sum_comp ePi, Fintype.sum_prod_type]
  exact sum_congr rfl fun u₀ _ ↦ by
    rw [sum_comm]; exact sum_congr rfl fun u₁ _ ↦
      sum_congr rfl fun y₀ _ ↦ sum_congr rfl fun y₁ _ ↦ hprod u₀ u₁ y₀ y₁

private lemma abs_sum_mul_prod_pow_le_localBoxSum :
    ∀ {m : ℕ} {α : Fin (m + 1) → Type*} [∀ i, Fintype (α i)]
      (f : (∀ i : Fin (m + 1), α i) → ℝ) (g : (k : Fin (m + 1)) → (∀ i : Fin (m + 1), α i) → ℝ),
      (∀ k x y, (∀ i, i ≠ k → x i = y i) → g k x = g k y) → (∀ k x, |g k x| ≤ 1) →
      |∑ x : ∀ i, α i, f x * ∏ k : Fin (m + 1), g k x| ^ (2 ^ (m + 1)) ≤
        (∏ i : Fin (m + 1), (Fintype.card (α i) : ℝ)) ^ (2 ^ (m + 1) - 2) * localBoxSum f
  | 0, α, _, f, g, hg_ind, hg_bd => by
    simp only [Nat.zero_add, pow_one, Nat.sub_self, pow_zero, one_mul]
    by_cases hne : Nonempty (α 0)
    · obtain ⟨u₀⟩ := hne
      let x₀ : ∀ i : Fin 1, α i := fun i ↦ Fin.cases u₀ (fun j ↦ j.elim0) i
      have hsum : (∑ x : ∀ i : Fin 1, α i, f x * ∏ k : Fin 1, g k x) =
          g 0 x₀ * ∑ x : ∀ i : Fin 1, α i, f x := by
        rw [mul_sum]; exact sum_congr rfl fun x _ ↦ by
          rw [Fin.prod_univ_one, hg_ind 0 x x₀ fun i hi ↦ (hi (Fin.ext (by omega))).elim, mul_comm]
      have hbox : localBoxSum f = (∑ x : ∀ i : Fin 1, α i, f x) ^ 2 := by
        rw [sq, sum_mul_sum]; unfold localBoxSum
        refine sum_congr rfl fun y₀ _ ↦ sum_congr rfl fun y₁ _ ↦ ?_
        let eB : Bool ≃ (Fin 1 → Bool) :=
          { toFun := fun b _ ↦ b, invFun := fun ε ↦ ε 0, left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ funext fun i ↦ by rw [Fin.eq_zero i] }
        rw [← Equiv.prod_comp eB, Fintype.prod_bool, mul_comm]; simp [eB]
      rw [hsum, hbox, abs_mul, mul_pow, sq_abs, sq_abs]
      have : g 0 x₀ ^ 2 ≤ 1 := sq_abs (g 0 x₀) ▸ pow_le_one₀ (abs_nonneg _) (hg_bd 0 x₀)
      nlinarith [sq_nonneg (∑ x : ∀ i : Fin 1, α i, f x)]
    · have : IsEmpty (∀ i : Fin 1, α i) := ⟨fun x ↦ hne ⟨x 0⟩⟩; simp [localBoxSum]
  | m + 1, α, _, f, g, hg_ind, hg_bd => by
    by_cases hne : Nonempty (α 0)
    · obtain ⟨u₀⟩ := hne
      set N₀ : ℝ := (Fintype.card (α 0) : ℝ)
      set N' : ℝ := ∏ i : Fin (m + 1), (Fintype.card (α i.succ) : ℝ)
      let c (y : ∀ i : Fin (m + 1), α i.succ) : ℝ := g 0 (Fin.cons u₀ y)
      let inner (y : ∀ i : Fin (m + 1), α i.succ) : ℝ :=
        ∑ u : α 0, f (Fin.cons u y) * ∏ k : Fin (m + 1), g k.succ (Fin.cons u y)
      have hS_eq : (∑ x : ∀ i : Fin (m + 2), α i, f x * ∏ k : Fin (m + 2), g k x) =
          ∑ y : ∀ i : Fin (m + 1), α i.succ, c y * inner y := by
        rw [← Equiv.sum_comp (localPiCons α), Fintype.sum_prod_type, sum_comm]
        exact sum_congr rfl fun y _ ↦ by
          rw [mul_sum]; exact sum_congr rfl fun u _ ↦ by
            have hg0 : g 0 (Fin.cons u y) = c y := hg_ind 0 _ _ fun i hi ↦
              Fin.cases (fun h ↦ (h rfl).elim) (fun _ _ ↦ rfl) i hi
            simp only [localPiCons, Equiv.coe_fn_mk, Fin.prod_univ_succ, hg0]; ring
      have hS2 : (∑ x : ∀ i : Fin (m + 2), α i, f x * ∏ k : Fin (m + 2), g k x) ^ 2 ≤
          N' * ∑ y : ∀ i : Fin (m + 1), α i.succ, inner y ^ 2 := by
        rw [hS_eq]; refine (sq_sum_le_card_mul_sum_sq).trans ?_
        rw [card_univ, Fintype.card_pi, Nat.cast_prod]
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ ↦ ?_) (by positivity)
        have : c y ^ 2 ≤ 1 := sq_abs (c y) ▸ pow_le_one₀ (abs_nonneg _) (hg_bd 0 _)
        rw [mul_pow]; nlinarith [sq_nonneg (inner y)]
      let H (p : α 0 × α 0) : ℝ := ∑ y : ∀ i : Fin (m + 1), α i.succ,
        (f (Fin.cons p.1 y) * f (Fin.cons p.2 y)) *
          ∏ k : Fin (m + 1), (g k.succ (Fin.cons p.1 y) * g k.succ (Fin.cons p.2 y))
      have hinner_eq : (∑ y : ∀ i : Fin (m + 1), α i.succ, inner y ^ 2) =
          ∑ p : α 0 × α 0, H p := by
        simp_rw [inner, sq, sum_mul_sum, Fintype.sum_prod_type, H]; rw [sum_comm]
        exact sum_congr rfl fun _ _ ↦ by
          rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by
            rw [prod_mul_distrib]; ring
      have hih_H : ∀ p : α 0 × α 0, H p ^ (2 ^ (m + 1)) ≤ N' ^ (2 ^ (m + 1) - 2) *
          localBoxSum (fun y : ∀ i : Fin (m + 1), α i.succ ↦
            f (Fin.cons p.1 y) * f (Fin.cons p.2 y)) := fun p ↦ by
        have hstep := abs_sum_mul_prod_pow_le_localBoxSum
          (fun y : ∀ i : Fin (m + 1), α i.succ ↦ f (Fin.cons p.1 y) * f (Fin.cons p.2 y))
          (fun k y ↦ g k.succ (Fin.cons p.1 y) * g k.succ (Fin.cons p.2 y))
          (fun k _ _ hy ↦ congrArg₂ (· * ·)
            (hg_ind k.succ _ _ fun i hi ↦
              Fin.cases (fun _ ↦ rfl) (fun j hj ↦ hy j fun h ↦ hj (congrArg Fin.succ h)) i hi)
            (hg_ind k.succ _ _ fun i hi ↦
              Fin.cases (fun _ ↦ rfl) (fun j hj ↦ hy j fun h ↦ hj (congrArg Fin.succ h)) i hi))
          (fun k y ↦ by
            rw [abs_mul]; nlinarith [hg_bd k.succ (Fin.cons p.1 y), hg_bd k.succ (Fin.cons p.2 y),
              abs_nonneg (g k.succ (Fin.cons p.1 y)), abs_nonneg (g k.succ (Fin.cons p.2 y))])
        rwa [pow_succ, mul_comm, pow_mul, sq_abs, ← pow_mul, mul_comm, ← pow_succ] at hstep
      have hpowS : |∑ x : ∀ i : Fin (m + 2), α i, f x * ∏ k : Fin (m + 2), g k x| ^ (2 ^ (m + 2)) ≤
          N' ^ (2 ^ (m + 1)) * (∑ p : α 0 × α 0, H p) ^ (2 ^ (m + 1)) := by
        rw [pow_succ, mul_comm, pow_mul, sq_abs, ← mul_pow, ← hinner_eq]
        exact pow_le_pow_left₀ (sq_nonneg _) hS2 _
      have hjens : (∑ p : α 0 × α 0, H p) ^ (2 ^ (m + 1)) ≤
          (N₀ ^ 2) ^ (2 ^ (m + 1) - 1) * ∑ p : α 0 × α 0, H p ^ (2 ^ (m + 1)) := by
        have h := pow_two_pow_sum_le (univ : Finset (α 0 × α 0)) H (m + 1)
        rwa [card_univ, Fintype.card_prod, Nat.cast_mul, ← sq] at h
      have h2m : 2 ≤ 2 ^ (m + 1) := (by norm_num : 2 = 2 ^ 1) ▸
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2s : 2 ^ (m + 2) = 2 ^ (m + 1) * 2 := pow_succ 2 (m + 1)
      calc _ ≤ N' ^ (2 ^ (m + 1)) * ((N₀ ^ 2) ^ (2 ^ (m + 1) - 1) *
              (N' ^ (2 ^ (m + 1) - 2) * localBoxSum f)) :=
            (hpowS.trans (mul_le_mul_of_nonneg_left hjens (by positivity))).trans <|
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by
                rw [localBoxSum_succ, ← Fintype.sum_prod_type', mul_sum]
                exact sum_le_sum fun p _ ↦ hih_H p) (by positivity)) (by positivity)
        _ = (∏ i : Fin (m + 2), (Fintype.card (α i) : ℝ)) ^ (2 ^ (m + 2) - 2) * localBoxSum f := by
            rw [Fin.prod_univ_succ, mul_pow, ← pow_mul,
              show 2 * (2 ^ (m + 1) - 1) = 2 ^ (m + 2) - 2 by omega,
              show 2 ^ (m + 2) - 2 = 2 ^ (m + 1) + (2 ^ (m + 1) - 2) by omega, pow_add]; ring
    · have : IsEmpty (∀ i : Fin (m + 2), α i) := ⟨fun x ↦ hne ⟨x 0⟩⟩; simp [localBoxSum]

private lemma octahedralSum_eq_localBoxSum {j : ℕ} (H G : Finset (Finset V)) (d : ℝ)
    (S : Fin j → Finset V) :
    octahedralSum H G d S = localBoxSum (fun x : ∀ i : Fin j, {v : V // v ∈ S i} ↦
      centeredTupleEval H G d (fun i ↦ (x i).1)) := by
  rw [octahedralSum_def, localBoxSum, ← Fintype.sum_prod_type']; symm
  exact sum_bij (fun q _ i ↦ ((q.1 i).1, (q.2 i).1))
    (fun q _ ↦ Fintype.mem_piFinset.mpr fun i ↦ mem_product.mpr ⟨(q.1 i).2, (q.2 i).2⟩)
    (fun _ _ _ _ h ↦ Prod.ext (funext fun i ↦ Subtype.ext (congrArg Prod.fst (congrFun h i)))
      (funext fun i ↦ Subtype.ext (congrArg Prod.snd (congrFun h i))))
    (fun p hp ↦ ⟨(fun i ↦ ⟨(p i).1, (mem_product.mp ((Fintype.mem_piFinset.mp hp) i)).1⟩,
      fun i ↦ ⟨(p i).2, (mem_product.mp ((Fintype.mem_piFinset.mp hp) i)).2⟩), mem_univ _,
      funext fun _ ↦ Prod.ext rfl rfl⟩)
    (fun _ _ ↦ prod_congr rfl fun ε _ ↦ congrArg (centeredTupleEval H G d) (funext fun i ↦ by
      dsimp only; cases ε i <;> rfl))

private lemma biUnion_reindex {ℓ j : ℕ} (P : Fin ℓ → Finset V) {Λ : Finset (Fin ℓ)}
    (eΛ : Fin j ≃ Λ) : (univ.biUnion fun a : Fin j ↦ P (eΛ a).1) = Λ.biUnion P := by
  ext v; simp only [mem_biUnion, mem_univ, true_and]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨(eΛ a).1, (eΛ a).2, ha⟩, fun ⟨i, hi, hv⟩ ↦ ⟨eΛ.symm ⟨i, hi⟩, by simpa⟩⟩

private lemma tupleImage_injective_of_disj {j : ℕ} {S : Fin j → Finset V}
    (hdisj : Pairwise fun i i' ↦ Disjoint (S i) (S i')) :
    Function.Injective (fun x : ∀ i : Fin j, {v : V // v ∈ S i} ↦
      univ.image fun i ↦ (x i).1) := fun x y hxy ↦ funext fun i ↦ by
  dsimp only at hxy
  rcases mem_image.mp (hxy ▸ mem_image_of_mem (fun r ↦ (x r).1) (mem_univ i)) with ⟨r, _, hrx⟩
  obtain rfl : r = i := by
    by_contra hne; exact Finset.disjoint_left.mp (hdisj hne) (y r).2 (hrx.symm ▸ (x i).2)
  exact Subtype.ext hrx.symm

private lemma tupleImage_transversal_of_disj {j : ℕ} {S : Fin j → Finset V}
    (hdisj : Pairwise fun i i' ↦ Disjoint (S i) (S i')) (x : ∀ i : Fin j, {v : V // v ∈ S i}) :
    (univ.image fun i ↦ (x i).1) ∈ (univ.biUnion S).powersetCard j ∧
      ∀ i : Fin j, #((univ.image fun r ↦ (x r).1) ∩ S i) = 1 :=
  ⟨mem_powersetCard.mpr ⟨fun _ hv ↦ let ⟨i, hi, hEq⟩ := mem_image.mp hv
      hEq ▸ mem_biUnion.mpr ⟨i, hi, (x i).2⟩, by
      rw [card_image_of_injective univ fun i r hir ↦ by
          by_contra hne; exact Finset.disjoint_left.mp (hdisj hne) (x i).2 (hir ▸ (x r).2),
        card_univ, Fintype.card_fin]⟩,
    fun i ↦ by
      rw [show (univ.image fun r ↦ (x r).1) ∩ S i = {(x i).1} by
        ext v; simp only [mem_inter, mem_image, mem_univ, true_and, mem_singleton]
        refine ⟨fun ⟨⟨r, hrv⟩, hvS⟩ ↦ ?_, fun h ↦ ⟨⟨i, h.symm⟩, h ▸ (x i).2⟩⟩
        obtain rfl : r = i := by
          by_contra hne; exact Finset.disjoint_left.mp (hdisj hne) (x r).2 (hrv ▸ hvS)
        exact hrv.symm, card_singleton]⟩

private lemma tupleImage_surj_of_partite {j : ℕ} {S : Fin j → Finset V} {M : Finset V}
    (hMp : M ∈ (univ.biUnion S).powersetCard j) (hcross : ∀ i : Fin j, #(M ∩ S i) = 1) :
    ∃ x : ∀ i : Fin j, {v : V // v ∈ S i}, (univ.image fun i ↦ (x i).1) = M := by
  classical
  have hex := fun i ↦ card_eq_one.mp (hcross i)
  refine ⟨fun i ↦ ⟨(hex i).choose, (mem_inter.mp ((hex i).choose_spec ▸ mem_singleton_self _)).2⟩,
    by ext v; simp only [mem_image, mem_univ, true_and]
       exact ⟨fun ⟨i, hiv⟩ ↦ hiv ▸ (mem_inter.mp ((hex i).choose_spec ▸ mem_singleton_self _)).1,
         fun hv ↦ let ⟨i, _, hvi⟩ := mem_biUnion.mp ((mem_powersetCard.mp hMp).1 hv)
           ⟨i, (mem_singleton.mp ((hex i).choose_spec ▸ mem_inter.mpr ⟨hv, hvi⟩)).symm⟩⟩⟩

private lemma sum_ite_tupleImage_eq_card {ℓ j : ℕ} {P : Fin ℓ → Finset V}
    (hdisj : Pairwise fun i i' ↦ Disjoint (P i) (P i')) {Λ : Finset (Fin ℓ)} (hΛc : #Λ = j)
    (eΛ : Fin j ≃ Λ) {Q T : Finset (Finset V)} (hT : T ⊆ partiteCliques P Λ Q) :
    (∑ x : ∀ a : Fin j, {v : V // v ∈ P (eΛ a).1},
      if (univ.image fun a ↦ (x a).1) ∈ T then (1 : ℝ) else 0) = (#T : ℝ) := by
  have hdisjΛ : Pairwise fun a b : Fin j ↦ Disjoint (P (eΛ a).1) (P (eΛ b).1) :=
    fun _ _ hne ↦ hdisj fun h ↦ hne (eΛ.injective (Subtype.ext h))
  rw [sum_boole]; congr 1
  refine card_bij (fun x _ ↦ univ.image fun a ↦ (x a).1) (fun _ h ↦ (mem_filter.mp h).2)
    (fun _ _ _ _ h ↦ tupleImage_injective_of_disj hdisjΛ h) fun M hM ↦ ?_
  rcases mem_partiteCliques.mp (hT hM) with ⟨hMp, hcr, _⟩
  obtain ⟨x, rfl⟩ := tupleImage_surj_of_partite
    (by rwa [biUnion_reindex P eΛ, ← hΛc]) (fun a ↦ hcr (eΛ a).1 (eΛ a).2)
  exact ⟨x, mem_filter.mpr ⟨mem_univ _, hM⟩, rfl⟩

private lemma localBoxSum_inner_le_signs {j : ℕ} {α : Fin j → Type*} [∀ a, Fintype (α a)]
    (f : (∀ a : Fin j, α a) → ℝ) (hf_bd : ∀ x, |f x| ≤ 1) (x₁ : ∀ a : Fin j, α a) :
    ∃ s : ((r : Fin j) × (∀ a : {a : Fin j // a ≠ r}, α a.1)) → Bool,
      (∑ x₀ : ∀ a : Fin j, α a, ∏ ε : Fin j → Bool, f (fun a ↦ if ε a then x₁ a else x₀ a)) ≤
        ∑ σ : Fin j → Bool, |∑ x₀ : ∀ a : Fin j, α a,
          f x₀ * ∏ r : Fin j, if s ⟨r, fun a ↦ x₀ a.1⟩ = σ r then (1 : ℝ) else 0| := by
  classical
  let firstTrue (ε : Fin j → Bool) : Option (Fin j) :=
    if h : ∃ a : Fin j, ε a = true then
      some ((univ.filter fun a : Fin j ↦ ε a = true).min'
        (let ⟨a, ha⟩ := h; ⟨a, mem_filter.mpr ⟨mem_univ a, ha⟩⟩))
    else none
  have hfirst_spec : ∀ {ε : Fin j → Bool} {r : Fin j}, firstTrue ε = some r → ε r = true := by
    intro ε r hfr; simp only [firstTrue] at hfr; split_ifs at hfr with hex
    · rw [← Option.some.inj hfr]
      exact (mem_filter.mp (min'_mem (univ.filter fun a : Fin j ↦ ε a = true) _)).2
  let ι := Σ r : Fin j, (∀ a : {a : Fin j // a ≠ r}, α a.1)
  let proj (r : Fin j) (x : ∀ a : Fin j, α a) : ∀ a : {a : Fin j // a ≠ r}, α a.1 := fun a ↦ x a.1
  let fill (r : Fin j) (y : ∀ a : {a : Fin j // a ≠ r}, α a.1) : ∀ a : Fin j, α a :=
    fun a ↦ if h : a = r then h ▸ x₁ r else y ⟨a, h⟩
  let v (q : ι) : ℝ := ∏ ε ∈ univ.filter (fun ε : Fin j → Bool ↦ firstTrue ε = some q.1),
    f (fun a ↦ if ε a then x₁ a else fill q.1 q.2 a)
  have hprod_split : ∀ x₀ : ∀ a : Fin j, α a,
      (∏ ε : Fin j → Bool, f (fun a ↦ if ε a then x₁ a else x₀ a)) =
        f x₀ * ∏ r : Fin j, v ⟨r, proj r x₀⟩ := fun x₀ ↦ by
    let ε₀ : Fin j → Bool := fun _ ↦ false
    rw [← mul_prod_erase univ _ (mem_univ ε₀),
      show f (fun a ↦ if ε₀ a then x₁ a else x₀ a) = f x₀ by simp [ε₀]]
    congr 1
    have hpart : (univ.erase ε₀ : Finset (Fin j → Bool)) =
        univ.biUnion fun r : Fin j ↦ univ.filter fun ε : Fin j → Bool ↦ firstTrue ε = some r := by
      ext ε; simp only [mem_erase, mem_univ, and_true, mem_biUnion, mem_filter, true_and]
      refine ⟨fun hne ↦ ?_, fun ⟨r, hfr⟩ hEq ↦ by
        have := hfirst_spec hfr; rw [congrFun hEq r] at this; exact Bool.noConfusion this⟩
      have hex : ∃ a : Fin j, ε a = true := by
        by_contra hall; push Not at hall; exact hne (funext fun a ↦ Bool.eq_false_iff.mpr (hall a))
      exact ⟨(univ.filter fun a : Fin j ↦ ε a = true).min'
        (let ⟨a, ha⟩ := hex; ⟨a, mem_filter.mpr ⟨mem_univ a, ha⟩⟩), by simp [firstTrue, hex]⟩
    rw [hpart, prod_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
      hne (Option.some.inj ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))]
    refine prod_congr rfl fun r _ ↦ prod_congr rfl fun ε hε ↦ congrArg f (funext fun a ↦ ?_)
    by_cases ha : a = r
    · subst ha; simp [hfirst_spec (mem_filter.mp hε).2]
    · simp [fill, proj, ha]
  let Φ (u : ι → ℝ) : ℝ := ∑ x₀ : ∀ a : Fin j, α a, f x₀ * ∏ r : Fin j, u ⟨r, proj r x₀⟩
  obtain ⟨s, hs⟩ := exists_sign_ge_of_coord_affine Φ (fun u ⟨r₀, y₀⟩ ↦
    ⟨∑ x₀ ∈ univ.filter (fun x₀ ↦ proj r₀ x₀ = y₀), f x₀ * ∏ r ∈ univ.erase r₀, u ⟨r, proj r x₀⟩,
      ∑ x₀ ∈ univ.filter (fun x₀ ↦ proj r₀ x₀ ≠ y₀), f x₀ * ∏ r : Fin j, u ⟨r, proj r x₀⟩,
      fun t ↦ by
        simp only [Φ]; rw [← sum_filter_add_sum_filter_not univ (fun x₀ ↦ proj r₀ x₀ = y₀), sum_mul]
        congr 1
        · refine sum_congr rfl fun x₀ hx₀ ↦ ?_
          rw [← mul_prod_erase univ _ (mem_univ r₀), (mem_filter.mp hx₀).2, Function.update_self,
            show (∏ r ∈ univ.erase r₀, Function.update u ⟨r₀, y₀⟩ t ⟨r, proj r x₀⟩) =
              ∏ r ∈ univ.erase r₀, u ⟨r, proj r x₀⟩ from prod_congr rfl fun r hr ↦
                Function.update_of_ne (fun h ↦ (mem_erase.mp hr).1 (congrArg Sigma.fst h)) _ _]
          ring
        · refine sum_congr rfl fun x₀ hx₀ ↦ congrArg (f x₀ * ·) (prod_congr rfl fun r _ ↦
            Function.update_of_ne (fun h ↦ by
              have hr : r = r₀ := congrArg Sigma.fst h; subst hr
              exact (mem_filter.mp hx₀).2 (eq_of_heq (Sigma.mk.inj_iff.mp h).2)) _ _)⟩)
    v (fun q ↦ by rw [abs_prod]; exact prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun _ _ ↦ hf_bd _)
  refine ⟨s, (sum_congr rfl fun x₀ _ ↦ hprod_split x₀).trans_le (hs.trans ?_)⟩
  have hexpand : Φ (fun q ↦ if s q then 1 else -1) =
      ∑ σ : Fin j → Bool, (∏ r : Fin j, if σ r then (1 : ℝ) else -1) *
        ∑ x₀ : ∀ a : Fin j, α a, f x₀ *
          ∏ r : Fin j, if s ⟨r, proj r x₀⟩ = σ r then (1 : ℝ) else 0 := by
    have h1 : ∀ (x₀ : ∀ a : Fin j, α a) (r : Fin j), (if s ⟨r, proj r x₀⟩ then (1 : ℝ) else -1) =
        ∑ b : Bool, (if b then (1 : ℝ) else -1) *
          (if s ⟨r, proj r x₀⟩ = b then (1 : ℝ) else 0) := fun x₀ r ↦ by
      rw [Fintype.sum_bool]; cases s ⟨r, proj r x₀⟩ <;> norm_num
    simp only [Φ]; simp_rw [h1, Fintype.prod_sum, prod_mul_distrib, mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  rw [hexpand]
  refine (sum_le_sum fun _ _ ↦ le_abs_self _).trans_eq (sum_congr rfl fun σ _ ↦ ?_)
  rw [abs_mul, abs_prod, prod_eq_one fun r _ ↦ by cases σ r <;> norm_num, one_mul]

private lemma octahedralSum_le_of_isPartitePolyadicRegular {k ℓ : ℕ}
    {J : HypergraphComplex k V} {P : Fin ℓ → Finset V}
    (hdisj : Pairwise fun i i' ↦ Disjoint (P i) (P i'))
    {Λ : Finset (Fin ℓ)} (hΛ : #Λ ≤ k) (eΛ : Fin #Λ ≃ Λ)
    {δ d : ℝ} (hδ : 0 ≤ δ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hreg : J.IsPartitePolyadicRegular P Λ hΛ δ d 1) :
    octahedralSum (J.faces #Λ hΛ) (J.faces (#Λ - 1) ((Nat.sub_le #Λ 1).trans hΛ)) d
        (fun a ↦ P (eΛ a).1) ≤
      (2 : ℝ) ^ #Λ * δ * (∏ a : Fin #Λ, (#(P (eΛ a).1) : ℝ)) ^ 2 := by
  classical
  set PΛ : Fin #Λ → Finset V := fun a ↦ P (eΛ a).1
  have hdisjΛ : Pairwise fun a b : Fin #Λ ↦ Disjoint (PΛ a) (PΛ b) :=
    fun _ _ hne ↦ hdisj fun h ↦ hne (eΛ.injective (Subtype.ext h))
  have hbiU := biUnion_reindex P eΛ
  set α : Fin #Λ → Type _ := fun a ↦ {v : V // v ∈ PΛ a}
  let toEdge (x : ∀ a : Fin #Λ, α a) : Finset V := univ.image fun a ↦ (x a).1
  set H := J.faces #Λ hΛ; set G := J.faces (#Λ - 1) ((Nat.sub_le #Λ 1).trans hΛ)
  let f (x : ∀ a : Fin #Λ, α a) : ℝ := centeredTupleEval H G d (fun a ↦ (x a).1)
  set N : ℝ := ∏ a : Fin #Λ, (#(PΛ a) : ℝ)
  have hcard_pi : (Fintype.card (∀ a : Fin #Λ, α a) : ℝ) = N := by
    rw [Fintype.card_pi, Nat.cast_prod]; exact prod_congr rfl fun _ _ ↦ by rw [Fintype.card_coe]
  have hK_le : (#(J.partiteSupportedCliques P Λ hΛ) : ℝ) ≤ N := by
    rw [← hcard_pi, ← card_univ]; exact_mod_cast (card_le_card_of_injOn (fun M ↦ M)
      (fun M hM ↦ mem_image.mpr (by
        rcases mem_partiteSupportedCliques.mp hM with ⟨hMp, hcr, _⟩
        obtain ⟨x, hx⟩ := tupleImage_surj_of_partite (hbiU.symm ▸ hMp)
          (fun a ↦ hcr (eΛ a).1 (eΛ a).2)
        exact ⟨x, mem_univ x, hx⟩)) (fun _ _ _ _ h ↦ h)).trans card_image_le
  have hinner : ∀ x₁ : ∀ a : Fin #Λ, α a,
      (∑ x₀ : ∀ a : Fin #Λ, α a, ∏ ε : Fin #Λ → Bool, f (fun a ↦ if ε a then x₁ a else x₀ a)) ≤
        (2 : ℝ) ^ #Λ * δ * N := fun x₁ ↦ by
    obtain ⟨s, hs⟩ := localBoxSum_inner_le_signs f
      (fun x ↦ abs_centeredTupleEval_le_one _ _ hd0 hd1 _) x₁
    refine hs.trans ((sum_le_sum fun σ _ ↦ ?_).trans_eq (by
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]))
    set Qσ : Finset (Finset V) := G.filter fun e ↦
      ∀ r : Fin #Λ, ∀ y : ∀ a : {a : Fin #Λ // a ≠ r}, α a.1,
        e = univ.image (fun a ↦ (y a).1) → s ⟨r, y⟩ = σ r
    set Kσ := partiteCliques P Λ Qσ
    have herase : ∀ r x₀, (toEdge x₀).erase (x₀ r).1 =
        univ.image fun a : {a : Fin #Λ // a ≠ r} ↦ (x₀ a.1).1 := fun r x₀ ↦ by
      ext v; simp only [toEdge, mem_erase, mem_image, mem_univ, true_and, Subtype.exists]
      exact ⟨fun ⟨hne, a, ha⟩ ↦ ⟨a, fun h ↦ hne (h ▸ ha.symm), ha⟩,
        fun ⟨a, hne, ha⟩ ↦ ⟨fun hEq ↦ Finset.disjoint_left.mp (hdisjΛ hne) (x₀ a).2
          ((ha.trans hEq) ▸ (x₀ r).2), a, ha⟩⟩
    have hmem_iff : ∀ x₀ : ∀ a : Fin #Λ, α a, toEdge x₀ ∈ Kσ ↔
        (toEdge x₀).powersetCard (#Λ - 1) ⊆ G ∧ ∀ r : Fin #Λ, s ⟨r, fun a ↦ x₀ a.1⟩ = σ r :=
      fun x₀ ↦ by
        have htr := tupleImage_transversal_of_disj hdisjΛ x₀; rw [mem_partiteCliques]
        refine ⟨fun ⟨_, _, hsub⟩ ↦ ⟨hsub.trans (filter_subset _ _), fun r ↦
            (mem_filter.mp (hsub (mem_powersetCard.mpr ⟨erase_subset _ _, by
              rw [card_erase_of_mem (mem_image_of_mem _ (mem_univ r)),
                (mem_powersetCard.mp htr.1).2]⟩))).2 r (fun a ↦ x₀ a.1) (herase r x₀)⟩,
          fun ⟨hG, hs_all⟩ ↦ ⟨hbiU ▸ htr.1, fun i hi ↦ by simpa [PΛ] using htr.2 (eΛ.symm ⟨i, hi⟩),
            fun e he ↦ mem_filter.mpr ⟨hG he, fun r y hey ↦ ?_⟩⟩⟩
        have hy_eq : y = fun (a : {a : Fin #Λ // a ≠ r}) ↦ x₀ a.1 := funext fun a ↦
          Subtype.ext <| by
            rcases mem_image.mp ((mem_powersetCard.mp he).1 (hey ▸ mem_image_of_mem _ (mem_univ a)))
              with ⟨b, _, hb⟩
            obtain rfl : b = a.1 := by
              by_contra hne; exact Finset.disjoint_left.mp (hdisjΛ hne) (x₀ b).2 (hb ▸ (y a).2)
            exact hb.symm
        rw [hy_eq]; exact hs_all r
    have hterm_eq : ∀ x₀ : ∀ a : Fin #Λ, α a,
        f x₀ * (∏ r : Fin #Λ, if s ⟨r, fun a ↦ x₀ a.1⟩ = σ r then (1 : ℝ) else 0) =
          (if toEdge x₀ ∈ H ∩ Kσ then (1 : ℝ) else 0) -
            d * (if toEdge x₀ ∈ Kσ then (1 : ℝ) else 0) :=
      fun x₀ ↦ by
        by_cases hQ : toEdge x₀ ∈ Kσ
        · rcases (hmem_iff x₀).mp hQ with ⟨hG, hs_all⟩
          have hp1 : (∏ r : Fin #Λ, if s ⟨r, fun a ↦ x₀ a.1⟩ = σ r then (1 : ℝ) else 0) = 1 :=
            prod_eq_one fun r _ ↦ by simp [hs_all r]
          by_cases hH : toEdge x₀ ∈ H <;> simp [f, centeredTupleEval_apply, toEdge, hG, hQ, hH, hp1]
        · by_cases hG : (toEdge x₀).powersetCard (#Λ - 1) ⊆ G
          · have ⟨r, hr⟩ : ∃ r, s ⟨r, fun a ↦ x₀ a.1⟩ ≠ σ r := by
              by_contra hall; push Not at hall; exact hQ ((hmem_iff x₀).mpr ⟨hG, hall⟩)
            rw [prod_eq_zero (mem_univ r) (by simp [hr] :
              (if s ⟨r, fun a ↦ x₀ a.1⟩ = σ r then (1 : ℝ) else 0) = 0)]
            simp [hQ]
          · simp [f, centeredTupleEval_apply, toEdge, hG, hQ]
    rw [sum_congr rfl fun x₀ _ ↦ hterm_eq x₀, sum_sub_distrib, ← mul_sum,
      sum_ite_tupleImage_eq_card hdisj rfl eΛ inter_subset_right,
      sum_ite_tupleImage_eq_card hdisj rfl eΛ Subset.rfl]
    have hdisc := isPartitePolyadicRegular_discrepancy hδ hd0 hd1 hreg (fun _ ↦ Qσ)
      (fun _ ↦ filter_subset _ _)
    rw [show (univ.biUnion fun _ : Fin 1 ↦ Kσ) = Kσ by ext; simp] at hdisc
    exact hdisc.trans (mul_le_mul_of_nonneg_left hK_le hδ)
  rw [octahedralSum_eq_localBoxSum, localBoxSum, sum_comm]
  exact (sum_le_sum fun x₁ _ ↦ hinner x₁).trans_eq (by
    rw [sum_const, card_univ, nsmul_eq_mul, hcard_pi]; ring)

private lemma isPartitePolyadicRegular_of_octahedralSum {k ℓ m : ℕ}
    {J : HypergraphComplex k V} {S : Fin ℓ → Finset V}
    (hdisj : Pairwise fun i i' ↦ Disjoint (S i) (S i'))
    {Λ : Finset (Fin ℓ)} (hΛc : #Λ = m + 1) (hm : m + 1 ≤ k) (eΛ : Fin (m + 1) ≃ Λ)
    {ε d c η : ℝ} (hε : 0 < ε) (hc : 0 < c) (hη : η ≤ (ε ^ 2 * c) ^ (2 ^ (m + 1)))
    (hbox : octahedralSum (J.faces (m + 1) hm) (J.faces m ((Nat.le_succ m).trans hm)) d
        (fun a ↦ S (eΛ a).1) ≤ η * (∏ a : Fin (m + 1), (#(S (eΛ a).1) : ℝ)) ^ 2)
    (hK : c * (∏ a : Fin (m + 1), (#(S (eΛ a).1) : ℝ)) ≤
      (#(J.partiteSupportedCliques S Λ (hΛc.le.trans hm)) : ℝ)) :
    J.IsPartitePolyadicRegular S Λ (hΛc.le.trans hm) ε d 1 := by
  set SΛ : Fin (m + 1) → Finset V := fun a ↦ S (eΛ a).1
  have hdisjΛ : Pairwise fun a b : Fin (m + 1) ↦ Disjoint (SΛ a) (SΛ b) :=
    fun _ _ hne ↦ hdisj fun h ↦ hne (eΛ.injective (Subtype.ext h))
  have hbiU := biUnion_reindex S eΛ
  refine isPartitePolyadicRegular_iff.mpr fun Q hQ hpos hge ↦ ?_
  set K := partiteCliques S Λ (Q 0)
  rw [show (univ.biUnion fun s : Fin 1 ↦ partiteCliques S Λ (Q s)) = K by
    ext; simp only [mem_biUnion, mem_univ, true_and, Fin.exists_fin_one, K]] at hpos hge ⊢
  set H := J.faces (m + 1) hm; set G := J.faces m ((Nat.le_succ m).trans hm)
  have hG_eq : J.faces (#Λ - 1) ((Nat.sub_le #Λ 1).trans (hΛc.le.trans hm)) = G :=
    faces_eq_of_eq J (by omega)
  rw [faces_eq_of_eq J (hb := hm) hΛc]
  set N : ℝ := ∏ a : Fin (m + 1), (#(SΛ a) : ℝ)
  have hN0 : 0 ≤ N := prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hpow : |(#(H ∩ K) : ℝ) - d * (#K : ℝ)| ^ (2 ^ (m + 1)) ≤
      N ^ (2 ^ (m + 1) - 2) * octahedralSum H G d SΛ := by
    let toEdge (x : ∀ a : Fin (m + 1), {v : V // v ∈ SΛ a}) : Finset V := univ.image fun a ↦ (x a).1
    let g (r : Fin (m + 1)) (x : ∀ a : Fin (m + 1), {v : V // v ∈ SΛ a}) : ℝ :=
      if (toEdge x).erase (x r).1 ∈ Q 0 then 1 else 0
    have herase : ∀ r x, (toEdge x).erase (x r).1 = (univ.erase r).image fun a ↦ (x a).1 := by
      intro r x; ext v; simp only [toEdge, mem_erase, mem_image, mem_univ, true_and, and_true]
      exact ⟨fun ⟨hne, ⟨a, ha⟩⟩ ↦ ⟨a, fun h ↦ hne (h ▸ ha.symm), ha⟩,
        fun ⟨a, hne, ha⟩ ↦ ⟨fun hEq ↦ Finset.disjoint_left.mp (hdisjΛ hne) (x a).2
          ((ha.trans hEq) ▸ (x r).2), ⟨a, ha⟩⟩⟩
    have hmemQ : ∀ x, toEdge x ∈ K ↔ ∀ r : Fin (m + 1), (toEdge x).erase (x r).1 ∈ Q 0 := fun x ↦ by
      have htr := tupleImage_transversal_of_disj hdisjΛ x
      have hcard : #(toEdge x) = m + 1 := (mem_powersetCard.mp htr.1).2
      rw [mem_partiteCliques]
      refine ⟨fun ⟨_, _, hsub⟩ r ↦ hsub (mem_powersetCard.mpr ⟨erase_subset _ _, by
          rw [card_erase_of_mem (mem_image_of_mem _ (mem_univ r)), hcard, hΛc]⟩),
        fun hall ↦ ⟨by rw [hΛc, ← hbiU]; exact htr.1,
          fun i hi ↦ by simpa [SΛ] using htr.2 (eΛ.symm ⟨i, hi⟩), fun f hf ↦ ?_⟩⟩
      obtain ⟨v, hv⟩ : (toEdge x \ f).Nonempty := by
        rw [← card_pos, card_sdiff_of_subset (mem_powersetCard.mp hf).1, hcard,
          (mem_powersetCard.mp hf).2, hΛc]; omega
      rcases mem_image.mp (mem_sdiff.mp hv).1 with ⟨r, _, rfl⟩
      exact (eq_of_subset_of_card_le (subset_erase.mpr ⟨(mem_powersetCard.mp hf).1,
        (mem_sdiff.mp hv).2⟩) (by rw [card_erase_of_mem (mem_image_of_mem _ (mem_univ r)),
        hcard, (mem_powersetCard.mp hf).2, hΛc])) ▸ hall r
    have hprod : ∀ x, centeredTupleEval H G d (fun a ↦ (x a).1) * ∏ r : Fin (m + 1), g r x =
        (if toEdge x ∈ H ∩ K then (1 : ℝ) else 0) - d * (if toEdge x ∈ K then (1 : ℝ) else 0) :=
      fun x ↦ by
        by_cases hxQ : toEdge x ∈ K
        · have hxG : (toEdge x).powersetCard m ⊆ G := by
            have h1 := (mem_partiteCliques.mp hxQ).2.2.trans (hQ 0); rwa [hG_eq, hΛc] at h1
          have hg1 : (∏ r, g r x) = 1 := prod_eq_one fun r _ ↦ by simp [g, (hmemQ x).mp hxQ r]
          by_cases hxH : toEdge x ∈ H <;> simp [centeredTupleEval_apply, toEdge, hxQ, hxG, hxH, hg1]
        · have ⟨r, hr⟩ : ∃ r, (toEdge x).erase (x r).1 ∉ Q 0 := by
            by_contra hall; push Not at hall; exact hxQ ((hmemQ x).mpr hall)
          rw [prod_eq_zero (mem_univ r) (by simp [g, hr] : g r x = 0)]; simp [toEdge, hxQ]
    rw [octahedralSum_eq_localBoxSum]
    have hgcs := abs_sum_mul_prod_pow_le_localBoxSum
      (fun x : ∀ a : Fin (m + 1), {v : V // v ∈ SΛ a} ↦ centeredTupleEval H G d (fun a ↦ (x a).1)) g
      (fun r x y hxy ↦ by
        dsimp only [g]; rw [herase r x, herase r y,
          image_congr fun a ha ↦ congrArg Subtype.val (hxy a (mem_erase.mp ha).1)])
      (fun r x ↦ by dsimp only [g]; split_ifs <;> norm_num)
    rwa [sum_congr rfl fun x _ ↦ hprod x, sum_sub_distrib, ← mul_sum,
      sum_ite_tupleImage_eq_card hdisj hΛc eΛ inter_subset_right,
      sum_ite_tupleImage_eq_card hdisj hΛc eΛ Subset.rfl,
      prod_congr rfl fun _ _ ↦ by rw [Fintype.card_coe]] at hgcs
  have hexp : 2 ^ (m + 1) - 2 + 2 = 2 ^ (m + 1) := Nat.sub_add_cancel <|
    (by norm_num : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
  have habs : |(#(H ∩ K) : ℝ) - d * (#K : ℝ)| ≤ ε ^ 2 * c * N :=
    le_of_pow_le_pow_left₀ (pow_ne_zero (m + 1) two_ne_zero)
      (mul_nonneg (mul_nonneg (sq_nonneg ε) hc.le) hN0) <| by
      calc _ ≤ N ^ (2 ^ (m + 1) - 2) * octahedralSum H G d SΛ := hpow
        _ ≤ N ^ (2 ^ (m + 1) - 2) * (η * N ^ 2) := mul_le_mul_of_nonneg_left hbox (pow_nonneg hN0 _)
        _ = η * N ^ (2 ^ (m + 1)) := by
            rw [← mul_assoc, mul_comm (N ^ (2 ^ (m + 1) - 2)) η, mul_assoc, ← pow_add, hexp]
        _ ≤ (ε ^ 2 * c) ^ (2 ^ (m + 1)) * N ^ (2 ^ (m + 1)) :=
            mul_le_mul_of_nonneg_right hη (pow_nonneg hN0 _)
        _ = (ε ^ 2 * c * N) ^ (2 ^ (m + 1)) := (mul_pow _ _ _).symm
  have hmQ : (0 : ℝ) < (#K : ℝ) := Nat.cast_pos.mpr hpos
  rw [show (#(H ∩ K) : ℝ) / (#K : ℝ) - d = ((#(H ∩ K) : ℝ) - d * (#K : ℝ)) / (#K : ℝ) by
      rw [sub_div, mul_div_cancel_right₀ _ hmQ.ne'], abs_div, abs_of_pos hmQ, div_le_iff₀ hmQ]
  exact habs.trans <| (by linarith : ε ^ 2 * c * N ≤ ε * (ε * (c * N))).trans <|
    mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hK hε.le).trans hge) hε.le

/-! ### 4. Exact Mean and Swap-Lipschitz Concentration on Uniform Subsets -/

private lemma card_powersetCard_filter_pair {A : Finset V} {q : ℕ} (hq : 2 ≤ q)
    {a b : V} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    #((A.powersetCard q).filter fun Q ↦ a ∈ Q ∧ b ∈ Q) = (#A - 2).choose (q - 2) := by
  have hbA : b ∈ A.erase a := mem_erase.mpr ⟨hab.symm, hb⟩
  have hbij : #((A.powersetCard q).filter fun Q ↦ a ∈ Q ∧ b ∈ Q) =
      #(((A.erase a).erase b).powersetCard (q - 2)) :=
    card_bij (fun Q _ ↦ (Q.erase a).erase b)
      (fun Q hQ ↦ by
        rcases mem_filter.mp hQ with ⟨hQq, haQ, hbQ⟩; rcases mem_powersetCard.mp hQq with ⟨hQA, hQc⟩
        refine mem_powersetCard.mpr ⟨erase_subset_erase b (erase_subset_erase a hQA), ?_⟩
        rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hbQ⟩), card_erase_of_mem haQ, hQc]; omega)
      (fun Q₁ hQ₁ Q₂ hQ₂ heq ↦ by
        rcases mem_filter.mp hQ₁ with ⟨_, ha₁, hb₁⟩; rcases mem_filter.mp hQ₂ with ⟨_, ha₂, hb₂⟩
        rw [← insert_erase ha₁, ← insert_erase (mem_erase.mpr ⟨hab.symm, hb₁⟩), heq,
          insert_erase (mem_erase.mpr ⟨hab.symm, hb₂⟩), insert_erase ha₂])
      (fun R hR ↦ by
        rcases mem_powersetCard.mp hR with ⟨hRA, hRc⟩
        have hbR : b ∉ R := fun h ↦ (mem_erase.mp (hRA h)).1 rfl
        have haR : a ∉ insert b R :=
          mt mem_insert.mp (not_or.mpr ⟨hab, fun h ↦ (mem_erase.mp (mem_erase.mp (hRA h)).2).1 rfl⟩)
        exact ⟨insert a (insert b R), mem_filter.mpr ⟨mem_powersetCard.mpr
          ⟨insert_subset_iff.mpr ⟨ha, insert_subset_iff.mpr ⟨hb,
            hRA.trans ((erase_subset _ _).trans (erase_subset _ _))⟩⟩, by
              rw [card_insert_of_notMem haR, card_insert_of_notMem hbR, hRc]; omega⟩,
          mem_insert_self a _, mem_insert_of_mem (mem_insert_self b _)⟩, by
            rw [erase_insert haR, erase_insert hbR]⟩)
  rw [hbij, card_powersetCard, card_erase_of_mem hbA, card_erase_of_mem ha, Nat.sub_sub]

private lemma choose_sub_two_div_choose {n q : ℕ} (hq : 2 ≤ q) (hqn : q ≤ n) :
    (((n - 2).choose (q - 2) : ℕ) : ℝ) / ((n.choose q : ℕ) : ℝ) =
      ((q : ℝ) * ((q : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hstep : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      (a : ℝ) * (((a - 1).choose (b - 1) : ℕ) : ℝ) = ((a.choose b : ℕ) : ℝ) * (b : ℝ) := by
    intro a b ha hb
    have h := Nat.add_one_mul_choose_eq (a - 1) (b - 1)
    rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb] at h; exact_mod_cast h
  have h1 := hstep n q (by omega) (by omega)
  have h2 := hstep (n - 1) (q - 1) (by omega) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one,
    Nat.sub_sub, Nat.sub_sub] at h2
  have hn_ne : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hq.trans hqn
    nlinarith
  rw [div_eq_div_iff (Nat.cast_pos.mpr (Nat.choose_pos hqn)).ne' hn_ne]
  linear_combination (n : ℝ) * h2 + ((q : ℝ) - 1) * h1

/-- **Exact expectation of `normStrictOctahedralSum`** over the heterogeneous product sample space
`Fintype.piFinset (fun i : Fin ℓ ↦ (P i).powersetCard (sVec i))`: restricting to any `j`-subset
`Λ ⊆ Fin ℓ` (`eΛ : Fin j ≃ Λ`) with `2 ≤ sVec i ≤ #(P i)` for `i ∈ Λ`, the exact average of
`normStrictOctahedralSum H G d (fun a ↦ S (eΛ a).1)` equals
`normStrictOctahedralSum H G d (fun a ↦ P (eΛ a).1)`. -/
theorem mean_normStrictOctahedralSum_piFinset_powersetCard {ℓ j : ℕ}
    (P : Fin ℓ → Finset V) (sVec : Fin ℓ → ℕ) (Λ : Finset (Fin ℓ)) (eΛ : Fin j ≃ Λ)
    (hs_le : ∀ i : Fin ℓ, sVec i ≤ #(P i)) (hs2 : ∀ i ∈ Λ, 2 ≤ sVec i)
    (H G : Finset (Finset V)) (d : ℝ) :
    (∑ S ∈ Fintype.piFinset (fun i : Fin ℓ ↦ (P i).powersetCard (sVec i)),
        normStrictOctahedralSum H G d (fun a : Fin j ↦ S (eΛ a).1)) /
      (#(Fintype.piFinset (fun i : Fin ℓ ↦ (P i).powersetCard (sVec i))) : ℝ) =
      normStrictOctahedralSum H G d (fun a : Fin j ↦ P (eΛ a).1) := by
  classical
  set Ω := Fintype.piFinset (fun i : Fin ℓ ↦ (P i).powersetCard (sVec i))
  set Ds : ℝ := ∏ a : Fin j, ((sVec (eΛ a).1 : ℝ) * ((sVec (eΛ a).1 : ℝ) - 1))
  set DP : ℝ := ∏ a : Fin j, ((#(P (eΛ a).1) : ℝ) * ((#(P (eΛ a).1) : ℝ) - 1))
  have hDs_pos : 0 < Ds := prod_pos fun a _ ↦ by
    have : (2 : ℝ) ≤ (sVec (eΛ a).1 : ℝ) := Nat.cast_le.mpr (hs2 _ (eΛ a).2); nlinarith
  have hDP_pos : 0 < DP := prod_pos fun a _ ↦ by
    have : (2 : ℝ) ≤ (#(P (eΛ a).1) : ℝ) := Nat.cast_le.mpr ((hs2 _ (eΛ a).2).trans (hs_le _))
    nlinarith
  have hΩ_card : (#Ω : ℝ) = ∏ i : Fin ℓ, ((#(P i)).choose (sVec i) : ℝ) := by
    rw [Fintype.card_piFinset, Nat.cast_prod]
    exact prod_congr rfl fun _ _ ↦ by rw [card_powersetCard]
  have hsum_norm : (∑ S ∈ Ω, normStrictOctahedralSum H G d (fun a : Fin j ↦ S (eΛ a).1)) =
      (∑ S ∈ Ω, strictOctahedralSum H G d (fun a : Fin j ↦ S (eΛ a).1)) / Ds := by
    rw [Finset.sum_div]; exact sum_congr rfl fun S hS ↦ by
      rw [normStrictOctahedralSum_def]; congr 1
      exact prod_congr rfl fun a _ ↦ by
        rw [(mem_powersetCard.mp ((Fintype.mem_piFinset.mp hS) (eΛ a).1)).2]
  set OP := Fintype.piFinset (fun a : Fin j ↦ (P (eΛ a).1).offDiag)
  have hsum_strict : (∑ S ∈ Ω, strictOctahedralSum H G d (fun a : Fin j ↦ S (eΛ a).1)) =
      ∑ p ∈ OP, octProd H G d p *
        (#(Ω.filter fun S ↦ ∀ a : Fin j, (p a).1 ∈ S (eΛ a).1 ∧ (p a).2 ∈ S (eΛ a).1) : ℝ) := by
    have hS_eq : ∀ S ∈ Ω, strictOctahedralSum H G d (fun a : Fin j ↦ S (eΛ a).1) =
        ∑ p ∈ OP, if (∀ a : Fin j, (p a).1 ∈ S (eΛ a).1 ∧ (p a).2 ∈ S (eΛ a).1) then
          octProd H G d p else 0 := fun S hS ↦ by
      rw [← sum_filter, strictOctahedralSum_def]
      exact sum_congr (by
        ext p; simp only [OP, mem_filter, Fintype.mem_piFinset, mem_offDiag]
        exact ⟨fun h ↦ ⟨fun a ↦ ⟨(mem_powersetCard.mp ((Fintype.mem_piFinset.mp hS) (eΛ a).1)).1
            (h a).1, (mem_powersetCard.mp ((Fintype.mem_piFinset.mp hS) (eΛ a).1)).1 (h a).2.1,
            (h a).2.2⟩, fun a ↦ ⟨(h a).1, (h a).2.1⟩⟩,
          fun ⟨h1, h2⟩ a ↦ ⟨(h2 a).1, (h2 a).2, (h1 a).2.2⟩⟩) fun _ _ ↦ rfl
    rw [sum_congr rfl hS_eq, sum_comm]
    exact sum_congr rfl fun _ _ ↦ by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have hratio : ∀ p ∈ OP,
      (#(Ω.filter fun S ↦ ∀ a : Fin j, (p a).1 ∈ S (eΛ a).1 ∧ (p a).2 ∈ S (eΛ a).1) : ℝ) /
        (#Ω : ℝ) = Ds / DP := fun p hp ↦ by
    have hflt_eq : Ω.filter (fun S ↦ ∀ a : Fin j, (p a).1 ∈ S (eΛ a).1 ∧ (p a).2 ∈ S (eΛ a).1) =
        Fintype.piFinset fun i : Fin ℓ ↦
          if hi : i ∈ Λ then ((P i).powersetCard (sVec i)).filter fun Q ↦
            (p (eΛ.symm ⟨i, hi⟩)).1 ∈ Q ∧ (p (eΛ.symm ⟨i, hi⟩)).2 ∈ Q
          else (P i).powersetCard (sVec i) := by
      ext S; simp only [Ω, mem_filter, Fintype.mem_piFinset]
      refine ⟨fun ⟨hS, hpS⟩ i ↦ by
          split_ifs with hi
          · exact mem_filter.mpr ⟨hS i, by simpa using hpS (eΛ.symm ⟨i, hi⟩)⟩
          · exact hS i,
        fun h ↦ ⟨fun i ↦ by
            have hi := h i; split_ifs at hi with hm; exacts [(mem_filter.mp hi).1, hi],
          fun a ↦ by
            have hi := h (eΛ a).1; simp only [(eΛ a).2, ↓reduceDIte, mem_filter] at hi
            simpa only [Subtype.eta, Equiv.symm_apply_apply] using hi.2⟩⟩
    rw [hflt_eq, Fintype.card_piFinset, Nat.cast_prod, hΩ_card, ← prod_div_distrib]
    have hcoord : ∀ i : Fin ℓ,
        (#(if hi : i ∈ Λ then ((P i).powersetCard (sVec i)).filter fun Q ↦
            (p (eΛ.symm ⟨i, hi⟩)).1 ∈ Q ∧ (p (eΛ.symm ⟨i, hi⟩)).2 ∈ Q
          else (P i).powersetCard (sVec i)) : ℝ) / ((#(P i)).choose (sVec i) : ℝ) =
        if i ∈ Λ then ((sVec i : ℝ) * ((sVec i : ℝ) - 1)) / ((#(P i) : ℝ) * ((#(P i) : ℝ) - 1))
        else 1 := fun i ↦ by
      by_cases hi : i ∈ Λ
      · simp only [hi, ↓reduceDIte, ↓reduceIte]
        have hp_mem := mem_offDiag.mp ((Fintype.mem_piFinset.mp hp) (eΛ.symm ⟨i, hi⟩))
        rw [congrArg Subtype.val (eΛ.apply_symm_apply ⟨i, hi⟩)] at hp_mem
        rw [card_powersetCard_filter_pair (hs2 i hi) hp_mem.1 hp_mem.2.1 hp_mem.2.2,
          choose_sub_two_div_choose (hs2 i hi) (hs_le i)]
      · simp only [hi, ↓reduceDIte, ↓reduceIte, card_powersetCard]
        exact div_self (Nat.cast_pos.mpr (Nat.choose_pos (hs_le i))).ne'
    rw [prod_congr rfl fun i _ ↦ hcoord i, prod_ite, prod_const_one, mul_one,
      filter_mem_eq_inter, univ_inter, ← prod_div_distrib]
    symm; exact prod_bij (fun a _ ↦ (eΛ a).1) (fun a _ ↦ (eΛ a).2)
      (fun _ _ _ _ h ↦ eΛ.injective (Subtype.ext h))
      (fun i hi ↦ ⟨eΛ.symm ⟨i, hi⟩, mem_univ _, by simp⟩) (fun _ _ ↦ rfl)
  rw [hsum_norm, div_right_comm, hsum_strict, Finset.sum_div,
    sum_congr rfl fun p hp ↦ by rw [mul_div_assoc, hratio p hp], ← sum_mul]
  change ((∑ p ∈ OP, octProd H G d p) * (Ds / DP)) / Ds = (∑ p ∈ OP, octProd H G d p) / DP
  field_simp [hDs_pos.ne', hDP_pos.ne']

private lemma card_offDiag_sdiff_swap_le {A : Finset V} {u v : V} (hu : u ∈ A) :
    #(A.offDiag \ (insert v (A.erase u)).offDiag) ≤ 2 * (#A - 1) := by
  have hsub : A.offDiag \ (insert v (A.erase u)).offDiag ⊆
      ({u} ×ˢ A.erase u) ∪ (A.erase u ×ˢ {u}) := fun p hp ↦ by
    rcases mem_sdiff.mp hp with ⟨hpA, hpS'⟩; rcases mem_offDiag.mp hpA with ⟨h1, h2, hne⟩
    by_cases h1u : p.1 = u
    · exact mem_union_left _ (mem_product.mpr ⟨mem_singleton.mpr h1u,
        mem_erase.mpr ⟨fun h ↦ hne (h1u.trans h.symm), h2⟩⟩)
    · by_cases h2u : p.2 = u
      · exact mem_union_right _ (mem_product.mpr ⟨mem_erase.mpr ⟨h1u, h1⟩, mem_singleton.mpr h2u⟩)
      · exact (hpS' (mem_offDiag.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨h1u, h1⟩),
          mem_insert_of_mem (mem_erase.mpr ⟨h2u, h2⟩), hne⟩)).elim
  exact ((card_le_card hsub).trans (card_union_le _ _)).trans_eq <| by
    simp only [card_product, card_singleton, one_mul, mul_one, card_erase_of_mem hu]; omega

private lemma card_piFinset_offDiag_sdiff_le {j : ℕ} (a₀ : Fin j) (A B : Fin j → Finset V)
    (hAB : ∀ a ≠ a₀, A a = B a) :
    #((Fintype.piFinset fun a ↦ (A a).offDiag) \ (Fintype.piFinset fun a ↦ (B a).offDiag)) ≤
      #((A a₀).offDiag \ (B a₀).offDiag) * ∏ a ∈ univ.erase a₀, #((A a).offDiag) := by
  have hsub : (Fintype.piFinset fun a ↦ (A a).offDiag) \ (Fintype.piFinset fun a ↦ (B a).offDiag) ⊆
      Fintype.piFinset fun a ↦
        if a = a₀ then (A a₀).offDiag \ (B a₀).offDiag else (A a).offDiag := fun p hp ↦ by
    rcases mem_sdiff.mp hp with ⟨hpA, hpB⟩
    refine Fintype.mem_piFinset.mpr fun a ↦ ?_
    by_cases ha : a = a₀
    · subst ha; simp only [↓reduceIte, mem_sdiff]
      refine ⟨(Fintype.mem_piFinset.mp hpA) a, fun hm ↦ hpB (Fintype.mem_piFinset.mpr fun b ↦ ?_)⟩
      by_cases hba : b = a
      · exact hba ▸ hm
      · rw [← hAB b hba]; exact (Fintype.mem_piFinset.mp hpA) b
    · simp only [ha, ↓reduceIte]; exact (Fintype.mem_piFinset.mp hpA) a
  refine (card_le_card hsub).trans_eq ?_
  rw [Fintype.card_piFinset, ← mul_prod_erase univ _ (mem_univ a₀)]
  simp only [↓reduceIte]; exact congrArg _ (prod_congr rfl fun _ ha ↦ by simp [(mem_erase.mp ha).1])

private lemma abs_normStrictOctahedralSum_update_sub_le {j : ℕ}
    (H G : Finset (Finset V)) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    {S : Fin j → Finset V} (hS2 : ∀ a : Fin j, 2 ≤ #(S a))
    (a₀ : Fin j) {u v : V} (hu : u ∈ S a₀) (hv : v ∉ S a₀) :
    |normStrictOctahedralSum H G d (Function.update S a₀ (insert v ((S a₀).erase u))) -
        normStrictOctahedralSum H G d S| ≤ 4 / (#(S a₀) : ℝ) := by
  set S' := Function.update S a₀ (insert v ((S a₀).erase u))
  have hv_er : v ∉ (S a₀).erase u := fun h ↦ hv (mem_erase.mp h).2
  have hcard_eq : ∀ a : Fin j, #(S' a) = #(S a) := fun a ↦ by
    by_cases ha : a = a₀
    · subst ha; simp only [S', Function.update_self, card_insert_of_notMem hv_er,
        card_erase_of_mem hu]; have := hS2 a; omega
    · simp [S', Function.update_of_ne ha]
  set P_er : ℝ := ∏ a ∈ univ.erase a₀, ((#(S a) : ℝ) * ((#(S a) : ℝ) - 1))
  set D : ℝ := ∏ a : Fin j, ((#(S a) : ℝ) * ((#(S a) : ℝ) - 1))
  have hD_pos : 0 < D := prod_pos fun a _ ↦ by
    have : (2 : ℝ) ≤ (#(S a) : ℝ) := Nat.cast_le.mpr (hS2 a); nlinarith
  set T := Fintype.piFinset (fun a : Fin j ↦ (S a).offDiag)
  set T' := Fintype.piFinset (fun a : Fin j ↦ (S' a).offDiag)
  have hdiff : strictOctahedralSum H G d S' - strictOctahedralSum H G d S =
      (∑ p ∈ T' \ T, octProd H G d p) - ∑ p ∈ T \ T', octProd H G d p := by
    have h1 := (sum_union (f := octProd H G d) (disjoint_sdiff_inter T' T)).symm.trans
      (by rw [sdiff_union_inter])
    have h2 := (sum_union (f := octProd H G d) (disjoint_sdiff_inter T T')).symm.trans
      (by rw [sdiff_union_inter])
    rw [inter_comm] at h2
    change (∑ p ∈ T', octProd H G d p) - (∑ p ∈ T, octProd H G d p) = _; linarith [h1, h2]
  have hTT' : #(T \ T') ≤ 2 * (#(S a₀) - 1) * ∏ a ∈ univ.erase a₀, #((S a).offDiag) :=
    (card_piFinset_offDiag_sdiff_le a₀ S S' fun a ha ↦ (Function.update_of_ne ha _ _).symm).trans
      (Nat.mul_le_mul_right _ (by simpa [S'] using card_offDiag_sdiff_swap_le (v := v) hu))
  have hT'T : #(T' \ T) ≤ 2 * (#(S a₀) - 1) * ∏ a ∈ univ.erase a₀, #((S a).offDiag) := by
    refine (card_piFinset_offDiag_sdiff_le a₀ S' S fun a ha ↦ Function.update_of_ne ha _ _).trans ?_
    rw [show (∏ a ∈ univ.erase a₀, #((S' a).offDiag)) = ∏ a ∈ univ.erase a₀, #((S a).offDiag) from
      prod_congr rfl fun _ ha ↦ by simp only [S', Function.update_of_ne (mem_erase.mp ha).1]]
    refine Nat.mul_le_mul_right _ ?_
    have h := card_offDiag_sdiff_swap_le (A := S' a₀) (u := v) (v := u) (by simp [S'])
    rwa [show insert u ((S' a₀).erase v) = S a₀ by
      simp [S', erase_insert hv_er, insert_erase hu], hcard_eq a₀] at h
  have hcast_prod : ((2 * (#(S a₀) - 1) * ∏ a ∈ univ.erase a₀, #((S a).offDiag) : ℕ) : ℝ) =
      2 * ((#(S a₀) : ℝ) - 1) * P_er := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_sub (by have := hS2 a₀; omega : 1 ≤ #(S a₀)), Nat.cast_one, Nat.cast_prod]
    exact congrArg _ (prod_congr rfl fun a _ ↦ card_offDiag_cast (S a))
  have hsum_bd : ∀ Q : Finset (Fin j → V × V), |∑ p ∈ Q, octProd H G d p| ≤ (#Q : ℝ) := fun Q ↦
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun p _ ↦
      abs_octProd_le_one H G hd0 hd1 p).trans_eq (by rw [sum_const, nsmul_eq_mul, mul_one]))
  rw [normStrictOctahedralSum_def, normStrictOctahedralSum_def,
    prod_congr rfl (fun a _ ↦ by rw [hcard_eq a] : ∀ a ∈ univ, _ = _), ← sub_div, abs_div,
    abs_of_pos hD_pos, div_le_iff₀ hD_pos, hdiff]
  refine ((abs_sub _ _).trans (show _ ≤ 4 * ((#(S a₀) : ℝ) - 1) * P_er by
    linarith [(Nat.cast_le (α := ℝ).mpr hT'T).trans_eq hcast_prod,
      (Nat.cast_le (α := ℝ).mpr hTT').trans_eq hcast_prod,
      hsum_bd (T' \ T), hsum_bd (T \ T')])).trans_eq ?_
  have hSa0_ne : (#(S a₀) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by have := hS2 a₀; omega)).ne'
  rw [show D = (#(S a₀) : ℝ) * ((#(S a₀) : ℝ) - 1) * P_er from
    (mul_prod_erase univ (fun a ↦ (#(S a) : ℝ) * ((#(S a) : ℝ) - 1)) (mem_univ a₀)).symm]
  field_simp [hSa0_ne]

/-- **Product-swap-Lipschitz bound for `normStrictOctahedralSum`**: replacing a single element in
part `i` changes `normStrictOctahedralSum H G d (fun a ↦ S (eΛ a).1)` by at most `4 / sVec i` when
`i ∈ Λ`, and by `0` when `i ∉ Λ`. -/
theorem isProdSwapLipschitz_normStrictOctahedralSum {ℓ j : ℕ}
    (P : Fin ℓ → Finset V) (sVec : Fin ℓ → ℕ) (Λ : Finset (Fin ℓ)) (eΛ : Fin j ≃ Λ)
    (hs2 : ∀ i ∈ Λ, 2 ≤ sVec i) (H G : Finset (Finset V)) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    ProbabilityTheory.IsProdSwapLipschitz P sVec
      (fun i : Fin ℓ ↦ if i ∈ Λ then 4 / (sVec i : ℝ) else 0)
      (fun S ↦ normStrictOctahedralSum H G d (fun a : Fin j ↦ S (eΛ a).1)) := by
  rw [ProbabilityTheory.isProdSwapLipschitz_iff]; intro S hS i u hu v hv
  by_cases hi : i ∈ Λ
  · simp only [hi, ↓reduceIte]
    set a₀ : Fin j := eΛ.symm ⟨i, hi⟩
    have ha₀_val : (eΛ a₀).1 = i := congrArg Subtype.val (eΛ.apply_symm_apply ⟨i, hi⟩)
    have hupd : (fun a : Fin j ↦ Function.update S i (insert v ((S i).erase u)) (eΛ a).1) =
        Function.update (fun a : Fin j ↦ S (eΛ a).1) a₀ (insert v ((S (eΛ a₀).1).erase u)) := by
      funext a; by_cases ha : a = a₀
      · subst ha; rw [ha₀_val, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne (fun h ↦ ha (eΛ.injective (Subtype.ext (h.trans ha₀_val.symm)))),
          Function.update_of_ne ha]
    have hcard : ∀ a : Fin j, #(S (eΛ a).1) = sVec (eΛ a).1 := fun a ↦
      (mem_powersetCard.mp ((Fintype.mem_piFinset.mp hS) (eΛ a).1)).2
    rw [hupd, show (sVec i : ℝ) = (#(S (eΛ a₀).1) : ℝ) by rw [hcard a₀, ha₀_val]]
    exact abs_normStrictOctahedralSum_update_sub_le H G hd0 hd1
      (fun a ↦ hcard a ▸ hs2 (eΛ a).1 (eΛ a).2) a₀ (ha₀_val.symm ▸ hu)
      (ha₀_val.symm ▸ (mem_sdiff.mp hv).2)
  · simp only [hi, ↓reduceIte]
    rw [show (fun a : Fin j ↦ Function.update S i (insert v ((S i).erase u)) (eΛ a).1) =
        fun a : Fin j ↦ S (eΛ a).1 from funext fun a ↦
        Function.update_of_ne (fun h : (eΛ a).1 = i ↦ hi (h ▸ (eΛ a).2)) _ _, sub_self, abs_zero]

end StrictOctahedral

/-! ### 5. Inductive Regularity and Czygrinow–Nagle Random Complex Sampling -/

section RandomComplexSampling

private lemma card_piFinset_powersetCard_pos {α : Type*} {ℓ : ℕ} {P : Fin ℓ → Finset α}
    {sVec : Fin ℓ → ℕ} (hs : ∀ i : Fin ℓ, sVec i ≤ #(P i)) :
    (0 : ℝ) < (#(Fintype.piFinset fun i : Fin ℓ ↦ (P i).powersetCard (sVec i)) : ℝ) := by
  rw [Fintype.card_piFinset, Nat.cast_prod]
  exact prod_pos fun i _ ↦ by rw [card_powersetCard]; exact Nat.cast_pos.mpr (Nat.choose_pos (hs i))

variable {V : Type*} [DecidableEq V]

private lemma octahedralSum_induce_eq {k m : ℕ} (hm : m + 1 ≤ k) (J : HypergraphComplex k V)
    {U : Finset V} {S : Fin (m + 1) → Finset V} (hSU : univ.biUnion S ⊆ U) (d : ℝ) :
    octahedralSum ((J.induce U).faces (m + 1) hm)
        ((J.induce U).faces m ((Nat.le_succ m).trans hm)) d S =
      octahedralSum (J.faces (m + 1) hm) (J.faces m ((Nat.le_succ m).trans hm)) d S := by
  rw [octahedralSum_def, octahedralSum_def]
  refine sum_congr rfl fun p hp ↦ prod_congr rfl fun ε _ ↦ ?_
  have heU : (univ.image fun i : Fin (m + 1) ↦ if ε i then (p i).2 else (p i).1) ⊆ U :=
    fun _ hv ↦ by
      rcases mem_image.mp hv with ⟨i, hi, rfl⟩
      have hpi := mem_product.mp ((Fintype.mem_piFinset.mp hp) i)
      exact hSU (mem_biUnion.mpr ⟨i, hi, by cases ε i <;> [exact hpi.1; exact hpi.2]⟩)
  have hsub : (univ.image fun i : Fin (m + 1) ↦ if ε i then (p i).2 else (p i).1).powersetCard m ⊆
        (J.induce U).faces m ((Nat.le_succ m).trans hm) ↔
      (univ.image fun i : Fin (m + 1) ↦ if ε i then (p i).2 else (p i).1).powersetCard m ⊆
        J.faces m ((Nat.le_succ m).trans hm) :=
    ⟨fun h _ hf ↦ (mem_induce_faces.mp (h hf)).1,
      fun h _ hf ↦ mem_induce_faces.mpr ⟨h hf, (mem_powersetCard.mp hf).1.trans heU⟩⟩
  simp only [centeredTupleEval_apply, Nat.add_sub_cancel, hsub, mem_induce_faces, heU, and_true]

private lemma card_partiteSupportedCliques_ge_of_lower_reg {k ℓ j : ℕ}
    (hj2 : 2 ≤ j) (hjk : j ≤ k) {J : HypergraphComplex k V} {S : Fin ℓ → Finset V}
    (hpart : J.IsPartiteComplex S) {Λ : Finset (Fin ℓ)} (hΛc : #Λ = j) (eΛ : Fin j ≃ Λ)
    {d₀ δ : ℝ} (hd₀ : 0 < d₀) (hδ0 : 0 ≤ δ) {d : ℕ → ℝ}
    (hd : ∀ r ∈ Icc 2 (j - 1), d₀ ≤ d r ∧ d r ≤ 1)
    (hreg : ∀ r (hr : r ∈ Icc 2 (j - 1)), ∀ T (hT : T ∈ (univ : Finset (Fin ℓ)).powersetCard r),
      J.IsPartitePolyadicRegular S T ((mem_powersetCard.mp hT).2.le.trans (by
        have := (mem_Icc.mp hr).2; omega)) δ (d r) 1)
    (hδ_le : δ ≤ (((1 / 2 : ℝ) * (min 1 d₀) ^ (2 ^ k) / (2 : ℝ) ^ k) ^ (2 ^ k)) / (2 : ℝ) ^ k) :
    ((1 / 2 : ℝ) * (min 1 d₀) ^ (2 ^ k)) * (∏ a : Fin j, (#(S (eΛ a).1) : ℝ)) ≤
      (#(J.partiteSupportedCliques S Λ (hΛc.le.trans hjk)) : ℝ) := by
  set UΛ : Finset V := Λ.biUnion S; set SΛ : Fin j → Finset V := fun a ↦ S (eΛ a).1
  have hbiU : univ.biUnion SΛ = UΛ := biUnion_reindex S eΛ
  have hUΛ_sub : UΛ ⊆ univ.biUnion S := biUnion_subset_biUnion_of_subset_left S (subset_univ Λ)
  let JΛ : HypergraphComplex (j - 1) V :=
    { faces := fun r hr ↦ (J.faces r (hr.trans (by omega))).filter (· ⊆ UΛ)
      face_card := fun r hr s hs ↦ J.face_card r (hr.trans (by omega)) s (mem_filter.mp hs).1
      down_closed := fun r hr s hs t hts htr ↦ mem_filter.mpr
        ⟨J.down_closed r (hr.trans (by omega)) s (mem_filter.mp hs).1 t hts (htr.trans (by omega)),
          hts.trans (mem_filter.mp hs).2⟩
      empty_mem := mem_filter.mpr ⟨J.empty_mem, empty_subset _⟩ }
  rcases isPartiteComplex_iff.mp hpart with ⟨hdisj, hfaces, h1⟩
  have hpartΛ : JΛ.IsPartiteComplex SΛ := isPartiteComplex_iff.mpr
    ⟨fun _ _ hne ↦ hdisj fun h ↦ hne (eΛ.injective (Subtype.ext h)),
      fun r hr f hf ↦ ⟨hbiU.symm ▸ (mem_filter.mp hf).2,
        fun a ↦ (hfaces r (hr.trans (by omega)) f (mem_filter.mp hf).1).2 (eΛ a).1⟩,
      fun _ ↦ by
        ext s; simp only [JΛ, mem_filter, h1 (by omega : 1 ≤ k), mem_powersetCard, hbiU]
        exact ⟨fun ⟨⟨_, hc⟩, hs⟩ ↦ ⟨hs, hc⟩, fun ⟨hs, hc⟩ ↦ ⟨⟨hs.trans hUΛ_sub, hc⟩, hs⟩⟩⟩
  have hregΛ : ∀ r (hr : r ∈ Icc 2 (j - 1)),
      ∀ T' (hT' : T' ∈ (univ : Finset (Fin j)).powersetCard r),
      JΛ.IsPartitePolyadicRegular SΛ T' ((mem_powersetCard.mp hT').2.le.trans (mem_Icc.mp hr).2)
        δ (d r) 1 := fun r hr T' hT' ↦ by
    set T : Finset (Fin ℓ) := T'.image fun a : Fin j ↦ (eΛ a).1
    have hTcard : #T = #T' := card_image_of_injective T' fun _ _ h ↦ eΛ.injective (Subtype.ext h)
    have hTr : #T = r := hTcard.trans (mem_powersetCard.mp hT').2
    have hTk : #T ≤ k := hTr.le.trans (by have := (mem_Icc.mp hr).2; omega)
    have hT'k : #T' ≤ k := hTcard ▸ hTk
    have hTU : T.biUnion S = T'.biUnion SΛ := by
      ext v; simp only [T, SΛ, mem_biUnion, mem_image]
      exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hv⟩ ↦ ⟨a, ha, hv⟩, fun ⟨a, ha, hv⟩ ↦ ⟨_, ⟨a, ha, rfl⟩, hv⟩⟩
    have hTU_sub : T'.biUnion SΛ ⊆ UΛ :=
      hbiU ▸ biUnion_subset_biUnion_of_subset_left SΛ (subset_univ T')
    have hsupp_eq : JΛ.partiteSupportedCliques SΛ T'
        ((mem_powersetCard.mp hT').2.le.trans (mem_Icc.mp hr).2) =
        J.partiteSupportedCliques S T hTk := by
      ext M; simp only [mem_partiteSupportedCliques, hTcard, hTU, JΛ]
      exact and_congr_right fun hMp ↦ and_congr
        ⟨fun h _ hi ↦ let ⟨a, ha, hEq⟩ := mem_image.mp hi; hEq ▸ h a ha,
          fun h a ha ↦ h (eΛ a).1 (mem_image_of_mem _ ha)⟩
        ⟨fun h _ hf ↦ (mem_filter.mp (h hf)).1, fun h _ hf ↦ mem_filter.mpr
          ⟨h hf, (mem_powersetCard.mp hf).1.trans ((mem_powersetCard.mp hMp).1.trans hTU_sub)⟩⟩
    refine isPartitePolyadicRegular_iff.mpr fun Q hQ hpos hge ↦ ?_
    have hQ' : ∀ s : Fin 1, Q s ⊆ J.faces (#T - 1) ((Nat.sub_le #T 1).trans hTk) := fun s _ hf ↦ by
      have hf' := (mem_filter.mp (hQ s hf)).1
      rwa [faces_eq_of_eq J (ha := (Nat.sub_le #T 1).trans hTk)
        (hb := (Nat.sub_le #T' 1).trans hT'k) (congrArg (· - 1) hTcard)]
    have hbiU_eq : (univ.biUnion fun s : Fin 1 ↦ partiteCliques SΛ T' (Q s)) =
        univ.biUnion fun s : Fin 1 ↦ partiteCliques S T (Q s) := biUnion_congr rfl fun s _ ↦ by
      ext M; simp only [mem_partiteCliques, hTcard, hTU]
      exact and_congr_right fun _ ↦ and_congr_left fun _ ↦
        ⟨fun h _ hi ↦ let ⟨a, ha, hEq⟩ := mem_image.mp hi; hEq ▸ h a ha,
          fun h a ha ↦ h (eΛ a).1 (mem_image_of_mem _ ha)⟩
    have hinter_eq : JΛ.faces #T' ((mem_powersetCard.mp hT').2.le.trans (mem_Icc.mp hr).2) ∩
        (univ.biUnion fun s : Fin 1 ↦ partiteCliques SΛ T' (Q s)) =
        J.faces #T hTk ∩ (univ.biUnion fun s : Fin 1 ↦ partiteCliques S T (Q s)) := by
      rw [hbiU_eq]; ext M; simp only [JΛ, mem_inter, mem_filter, mem_biUnion, mem_univ, true_and]
      have hfeq := faces_eq_of_eq J (ha := hTk) (hb := hT'k) hTcard
      exact ⟨fun ⟨⟨hM1, _⟩, hM2⟩ ↦ ⟨hfeq.symm ▸ hM1, hM2⟩, fun ⟨hM1, s, hs⟩ ↦
        ⟨⟨hfeq ▸ hM1, (mem_powersetCard.mp (mem_partiteCliques.mp hs).1).1.trans (hTU ▸ hTU_sub)⟩,
          s, hs⟩⟩
    rw [hinter_eq, hbiU_eq]
    exact (isPartitePolyadicRegular_iff.mp
      (hreg r hr T (mem_powersetCard.mpr ⟨subset_univ T, hTr⟩))) Q hQ' (hbiU_eq ▸ hpos)
      (hbiU_eq ▸ hsupp_eq ▸ hge)
  have hcount := HypergraphComplex.abs_card_simplexCliques_sub_expected_le (k := j - 1) (ℓ := j)
    (by omega) (by omega) hpartΛ hδ0 (d := fun T' ↦ d #T')
    (fun T' hT2 hTk ↦ ⟨hd₀.le.trans (hd #T' (mem_Icc.mpr ⟨hT2, hTk⟩)).1,
      (hd #T' (mem_Icc.mpr ⟨hT2, hTk⟩)).2⟩)
    (fun r hr T' hT' ↦ (mem_powersetCard.mp hT').2.symm ▸ hregΛ r hr T' hT')
  rw [show JΛ.simplexCliques SΛ = J.partiteSupportedCliques S Λ (hΛc.le.trans hjk) by
    ext M; simp only [HypergraphComplex.mem_simplexCliques,
      mem_partiteSupportedCliques, hbiU, hΛc, JΛ]
    exact and_congr_right fun hMp ↦ and_congr
      ⟨fun h i hi ↦ by simpa [SΛ] using h (eΛ.symm ⟨i, hi⟩), fun h a ↦ h (eΛ a).1 (eΛ a).2⟩
      ⟨fun h _ hf ↦ (mem_filter.mp (h hf)).1, fun h _ hf ↦ mem_filter.mpr
        ⟨h hf, (mem_powersetCard.mp hf).1.trans (mem_powersetCard.mp hMp).1⟩⟩] at hcount
  set d₁ : ℝ := min 1 d₀; have hd₁0 : 0 < d₁ := lt_min one_pos hd₀
  set N : ℝ := ∏ a : Fin j, (#(SΛ a) : ℝ)
  have hN0 : 0 ≤ N := prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
  set E : ℝ := ∏ r ∈ Icc 2 (j - 1), ∏ T' ∈ (univ : Finset (Fin j)).powersetCard r, d #T'
  have hsum_ch : ∑ r ∈ Icc 2 (j - 1), j.choose r ≤ 2 ^ k :=
    ((sum_le_sum_of_subset fun _ hr ↦ mem_range.mpr (by have := (mem_Icc.mp hr).2; omega)).trans_eq
      (Nat.sum_range_choose j)).trans (Nat.pow_le_pow_right (by norm_num) hjk)
  have hE_ge : d₁ ^ (2 ^ k) ≤ E :=
    ((pow_le_pow_of_le_one hd₁0.le (min_le_left _ _) hsum_ch).trans_eq
      (prod_pow_eq_pow_sum _ _ _).symm).trans <|
      prod_le_prod₀ (fun _ _ ↦ pow_nonneg hd₁0.le _) fun r hr ↦ by
        rw [show d₁ ^ (j.choose r) = ∏ _T' ∈ (univ : Finset (Fin j)).powersetCard r, d₁ by
          rw [prod_const, card_powersetCard, card_univ, Fintype.card_fin]]
        exact prod_le_prod₀ (fun _ _ ↦ hd₁0.le) fun T' hT' ↦
          (min_le_right 1 d₀).trans ((mem_powersetCard.mp hT').2.symm ▸ (hd r hr).1)
  set ρ : ℝ := (1 / 2 : ℝ) * d₁ ^ (2 ^ k) / (2 : ℝ) ^ k; have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := by
    rw [show ρ = (1 / 2 : ℝ) * d₁ ^ (2 ^ k) / (2 : ℝ) ^ k from rfl, div_le_one (by positivity)]
    linarith [one_le_pow₀ (n := k) (by norm_num : (1 : ℝ) ≤ 2),
      pow_le_one₀ (n := 2 ^ k) hd₁0.le (min_le_left _ _)]
  have herr_le : (∑ r ∈ Icc 2 (j - 1),
        (j.choose r : ℝ) * ((2 : ℝ) ^ r * δ) ^ ((1 : ℝ) / (2 : ℝ) ^ r)) ≤
      (1 / 2 : ℝ) * d₁ ^ (2 ^ k) :=
    ((sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left (by
      have hrk : r ≤ k := by have := (mem_Icc.mp hr).2; omega
      have hbase : (2 : ℝ) ^ r * δ ≤ ρ ^ (2 ^ r) :=
        ((mul_le_mul (pow_le_pow_right₀ (by norm_num) hrk) hδ_le hδ0 (by positivity)).trans_eq
          (mul_div_cancel₀ _ (by positivity))).trans
          (pow_le_pow_of_le_one hρ0.le hρ1 (Nat.pow_le_pow_right (by norm_num) hrk))
      exact (Real.rpow_le_rpow (by positivity) hbase (by positivity)).trans_eq <| by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le, Nat.cast_pow, Nat.cast_ofNat,
          mul_one_div_cancel (by positivity), Real.rpow_one]) (Nat.cast_nonneg _)).trans_eq
      (sum_mul _ _ _).symm).trans <|
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hsum_ch) hρ0.le).trans_eq
        (mul_div_cancel₀ _ (by positivity))
  linarith [(abs_le.mp hcount).1, show d₁ ^ (2 ^ k) * N ≤ N * E by
    rw [mul_comm N E]; exact mul_le_mul_of_nonneg_right hE_ge hN0,
    mul_le_mul_of_nonneg_right herr_le hN0]

private lemma induce_regular_of_all_octahedralSum {k ℓ : ℕ} {J : HypergraphComplex k V}
    {P S : Fin ℓ → Finset V} (hpart : J.IsPartiteComplex P) (hSP : ∀ i : Fin ℓ, S i ⊆ P i)
    {d₀ δ η : ℝ} (hd₀ : 0 < d₀) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδ_le : δ ≤ (((1 / 2 : ℝ) * (min 1 d₀) ^ (2 ^ k) / (2 : ℝ) ^ k) ^ (2 ^ k)) / (2 : ℝ) ^ k)
    (hη : η ≤ (δ ^ 2 * ((1 / 2 : ℝ) * (min 1 d₀) ^ (2 ^ k))) ^ (2 ^ k))
    {d : ℕ → ℝ} (hd : ∀ j ∈ Icc 2 k, d₀ ≤ d j ∧ d j ≤ 1)
    (hbox : ∀ Λ, 2 ≤ #Λ → ∀ (hΛk : #Λ ≤ k),
      let eΛ : Fin #Λ ≃ Λ := (Fintype.equivFinOfCardEq (Fintype.card_coe Λ)).symm
      octahedralSum (J.faces #Λ hΛk) (J.faces (#Λ - 1) ((Nat.sub_le #Λ 1).trans hΛk)) (d #Λ)
        (fun a ↦ S (eΛ a).1) ≤ η * (∏ a : Fin #Λ, (#(S (eΛ a).1) : ℝ)) ^ 2) :
    ∀ m (hm : m ≤ k), ∀ j (hj : j ∈ Icc 2 m),
      ∀ Λ (hΛ : Λ ∈ (univ : Finset (Fin ℓ)).powersetCard j),
      (J.induce (univ.biUnion S)).IsPartitePolyadicRegular S Λ
        ((mem_powersetCard.mp hΛ).2.le.trans ((mem_Icc.mp hj).2.trans hm)) δ (d j) 1 := by
  intro m hm; induction m with
  | zero => intro _ hj; simp at hj
  | succ m ih =>
    intro j hj Λ hΛ
    rcases lt_or_eq_of_le (mem_Icc.mp hj).2 with _ | rfl
    · exact ih (by omega) j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by omega⟩) Λ hΛ
    · have hpartS : (J.induce (univ.biUnion S)).IsPartiteComplex S := hpart.induce hSP
      have hΛc : #Λ = m + 1 := (mem_powersetCard.mp hΛ).2
      have hΛk : #Λ ≤ k := hΛc.le.trans hm
      let eΛ0 : Fin #Λ ≃ Λ := (Fintype.equivFinOfCardEq (Fintype.card_coe Λ)).symm
      let eΛ : Fin (m + 1) ≃ Λ := (finCongr hΛc.symm).trans eΛ0
      set c₀ : ℝ := (1 / 2 : ℝ) * (min 1 d₀) ^ (2 ^ k)
      have hc₀_pos : 0 < c₀ := by have : 0 < min 1 d₀ := lt_min one_pos hd₀; positivity
      have hδ2c : δ ^ 2 * c₀ ≤ 1 := by
        have h1 := pow_le_one₀ (n := 2 ^ k) (lt_min one_pos hd₀).le (min_le_left _ _)
        have h2 : c₀ ≤ 1 := by dsimp only [c₀]; linarith
        nlinarith [pow_le_one₀ (n := 2) hδ0.le hδ1, hc₀_pos]
      have hK := card_partiteSupportedCliques_ge_of_lower_reg (k := k) (j := m + 1)
        (mem_Icc.mp hj).1 hm hpartS hΛc eΛ hd₀ hδ0.le
        (fun r hr ↦ hd r (mem_Icc.mpr ⟨(mem_Icc.mp hr).1, by have := (mem_Icc.mp hr).2; omega⟩))
        (fun r hr T hT ↦ ih (by omega) r
          (mem_Icc.mpr ⟨(mem_Icc.mp hr).1, by have := (mem_Icc.mp hr).2; omega⟩) T hT) hδ_le
      have hbox_m : octahedralSum ((J.induce (univ.biUnion S)).faces (m + 1) hm)
          ((J.induce (univ.biUnion S)).faces m ((Nat.le_succ m).trans hm)) (d (m + 1))
          (fun a ↦ S (eΛ a).1) ≤ η * (∏ a : Fin (m + 1), (#(S (eΛ a).1) : ℝ)) ^ 2 := by
        rw [octahedralSum_induce_eq hm J
          (biUnion_reindex S eΛ ▸ biUnion_subset_biUnion_of_subset_left S (subset_univ Λ))]
        exact (show ∀ (j' : ℕ) (hj' : j' ≤ k) (heq : j' = m + 1) (e' : Fin j' ≃ Λ),
            octahedralSum (J.faces j' hj') (J.faces (j' - 1) ((Nat.sub_le j' 1).trans hj')) (d j')
              (fun a ↦ S (e' a).1) ≤ η * (∏ a : Fin j', (#(S (e' a).1) : ℝ)) ^ 2 →
            octahedralSum (J.faces (m + 1) hm) (J.faces m ((Nat.le_succ m).trans hm)) (d (m + 1))
              (fun a ↦ S (((finCongr heq.symm).trans e') a).1) ≤
              η * (∏ a : Fin (m + 1), (#(S (((finCongr heq.symm).trans e') a).1) : ℝ)) ^ 2 by
          rintro _ _ rfl _ h; simpa using h)
          #Λ hΛk hΛc eΛ0 (hbox Λ (by rw [hΛc]; exact (mem_Icc.mp hj).1) hΛk)
      exact isPartitePolyadicRegular_of_octahedralSum (isPartiteComplex_iff.mp hpartS).1 hΛc hm eΛ
        hδ0 hc₀_pos (hη.trans (pow_le_pow_of_le_one (by positivity) hδ2c
          (Nat.pow_le_pow_right (by norm_num) hm))) hbox_m hK

private lemma tail_bad_octahedralSum_le {k ℓ s : ℕ} {J : HypergraphComplex k V}
    {P : Fin ℓ → Finset V} (hdisjP : Pairwise fun i i' ↦ Disjoint (P i) (P i'))
    {sVec : Fin ℓ → ℕ} (hs2 : 2 ≤ s) (hs2k : 2 * k ≤ s)
    (hsVec : ∀ i : Fin ℓ, s ≤ sVec i ∧ sVec i ≤ #(P i))
    {Λ : Finset (Fin ℓ)} (hΛ2 : 2 ≤ #Λ) (hΛk : #Λ ≤ k) (eΛ : Fin #Λ ≃ Λ)
    {ε d η : ℝ} (hε0 : 0 ≤ ε) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hη0 : 0 < η)
    (hε_le : ε ≤ η / (8 * (2 : ℝ) ^ k)) (hs_eta : 8 * (k : ℝ) / η ≤ (s : ℝ))
    (hreg : J.IsPartitePolyadicRegular P Λ hΛk ε d 1) :
    (#((Fintype.piFinset fun i : Fin ℓ ↦ (P i).powersetCard (sVec i)).filter fun S ↦
        ¬ (octahedralSum (J.faces #Λ hΛk) (J.faces (#Λ - 1) ((Nat.sub_le #Λ 1).trans hΛk)) d
            (fun a : Fin #Λ ↦ S (eΛ a).1) ≤ η * (∏ a : Fin #Λ, (#(S (eΛ a).1) : ℝ)) ^ 2)) : ℝ) /
      (#(Fintype.piFinset fun i : Fin ℓ ↦ (P i).powersetCard (sVec i)) : ℝ) ≤
      Real.exp (-((η / 4) ^ 2 / (8 * (k : ℝ))) * (s : ℝ)) := by
  classical
  set Ω := Fintype.piFinset (fun i : Fin ℓ ↦ (P i).powersetCard (sVec i))
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΩ_pos : (0 : ℝ) < (#Ω : ℝ) := card_piFinset_powersetCard_pos fun i ↦ (hsVec i).2
  set H := J.faces #Λ hΛk; set G := J.faces (#Λ - 1) ((Nat.sub_le #Λ 1).trans hΛk)
  let f (S : Fin ℓ → Finset V) : ℝ := normStrictOctahedralSum H G d (fun a : Fin #Λ ↦ S (eΛ a).1)
  have hmean : (∑ S ∈ Ω, f S) / (#Ω : ℝ) = f P :=
    mean_normStrictOctahedralSum_piFinset_powersetCard P sVec Λ eΛ
      (fun i ↦ (hsVec i).2) (fun i _ ↦ hs2.trans (hsVec i).1) H G d
  have hks_le : (#Λ : ℝ) / (s : ℝ) ≤ η / 8 :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hΛk) hs_pos.le).trans <| by
      rw [div_le_div_iff₀ hs_pos (by norm_num)]; linarith [(div_le_iff₀ hη0).mp hs_eta]
  have hfP_le : f P ≤ η / 2 := by
    have h1 := normStrictOctahedralSum_le_of_octahedralSum hs2 (by omega : 2 * #Λ ≤ s)
      (fun a ↦ (hsVec (eΛ a).1).1.trans (hsVec (eΛ a).1).2) H G hd0 hd1 (by positivity)
      (octahedralSum_le_of_isPartitePolyadicRegular hdisjP hΛk eΛ hε0 hd0 hd1 hreg)
    have h2ε : (2 : ℝ) ^ #Λ * ε ≤ η / 8 :=
      (mul_le_mul (pow_le_pow_right₀ (by norm_num) hΛk) hε_le hε0 (by positivity)).trans_eq
        (by field_simp)
    linarith
  have hsub_tail : (Ω.filter fun S ↦ ¬ (octahedralSum H G d (fun a ↦ S (eΛ a).1) ≤
        η * (∏ a : Fin #Λ, (#(S (eΛ a).1) : ℝ)) ^ 2)) ⊆
      Ω.filter fun S ↦ η / 4 ≤ f S - (∑ Q ∈ Ω, f Q) / (#Ω : ℝ) := fun S hS ↦ by
    rcases mem_filter.mp hS with ⟨hSΩ, hnot⟩; refine mem_filter.mpr ⟨hSΩ, ?_⟩
    by_contra hlt; push Not at hlt; rw [hmean] at hlt
    have hboxS := octahedralSum_le_of_normStrictOctahedralSum hs2 (fun a ↦ by
      rw [(mem_powersetCard.mp ((Fintype.mem_piFinset.mp hSΩ) (eΛ a).1)).2]; exact (hsVec _).1)
      H G hd0 hd1 (by positivity) (by linarith : f S ≤ 3 * η / 4)
    exact hnot (hboxS.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)))
  set v : ℝ := ∑ i : Fin ℓ, (sVec i : ℝ) * (if i ∈ Λ then 4 / (sVec i : ℝ) else 0) ^ 2
  have hv_eq : v = ∑ i ∈ Λ, 16 / (sVec i : ℝ) := by
    rw [show v = ∑ i : Fin ℓ, if i ∈ Λ then 16 / (sVec i : ℝ) else 0 from sum_congr rfl fun i _ ↦ by
        split_ifs with hi
        · have hsi : (0 : ℝ) < (sVec i : ℝ) := Nat.cast_pos.mpr (by have := (hsVec i).1; omega)
          field_simp [hsi.ne']; ring
        · ring,
      ← sum_filter, filter_mem_eq_inter, univ_inter]
  have hv_pos : 0 < v := by
    rw [hv_eq]; obtain ⟨i₀, hi₀⟩ := card_pos.mp (by omega : 0 < #Λ)
    have hsi₀ : (0 : ℝ) < (sVec i₀ : ℝ) := Nat.cast_pos.mpr (by have := (hsVec i₀).1; omega)
    exact lt_of_lt_of_le (by positivity : (0 : ℝ) < 16 / (sVec i₀ : ℝ))
      (single_le_sum (f := fun i ↦ 16 / (sVec i : ℝ)) (fun _ _ ↦ by positivity) hi₀)
  have hv_le : v ≤ 16 * (k : ℝ) / (s : ℝ) := by
    rw [hv_eq]; exact ((sum_le_sum fun i _ ↦ div_le_div_of_nonneg_left (by norm_num) hs_pos
      (Nat.cast_le.mpr (hsVec i).1)).trans_eq (by rw [sum_const, nsmul_eq_mul])).trans <|
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hΛk) (by positivity)).trans_eq (by ring)
  have htail := ProbabilityTheory.piFinset_powersetCard_azuma_hoeffding_upper
    (fun i ↦ (hsVec i).2) (fun i ↦ by split_ifs <;> positivity)
    (isProdSwapLipschitz_normStrictOctahedralSum P sVec Λ eΛ (fun i _ ↦ hs2.trans (hsVec i).1)
      H G hd0 hd1) hv_pos (by positivity : (0 : ℝ) ≤ η / 4)
  have hexp_le : -2 * (η / 4) ^ 2 / v ≤ -((η / 4) ^ 2 / (8 * (k : ℝ))) * (s : ℝ) := by
    have hdiv := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 2 * (η / 4) ^ 2) hv_pos hv_le
    rw [show 2 * (η / 4) ^ 2 / (16 * (k : ℝ) / (s : ℝ)) =
      ((η / 4) ^ 2 / (8 * (k : ℝ))) * (s : ℝ) by field_simp [hk_pos.ne', hs_pos.ne']; ring] at hdiv
    linarith [show -2 * (η / 4) ^ 2 / v = -(2 * (η / 4) ^ 2 / v) by ring]
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub_tail)) hΩ_pos.le).trans
    (htail.trans (Real.exp_le_exp.mpr hexp_le))

/-- **Czygrinow–Nagle Random Complex Sampling Theorem (`r = 1`)**: for every `2 ≤ k`, `ℓ : ℕ`, and
`ε', d₀ > 0`, there exist `ε₀ ∈ (0, 1]` and `s₀ ≥ 2` such that for every `0 ≤ ε ≤ ε₀`, `s₀ ≤ s`,
`ℓ`-partite `k`-complex `J` on `P : Fin ℓ → Finset V` that is `(ε, d j, 1)`-partite-polyadic-regular
across all levels `j ∈ Icc 2 k` with densities `d j ∈ [d₀, 1]`, and every target subset-size vector
`s ≤ sVec i ≤ #(P i)`, a uniformly random tuple
`S ∈ Fintype.piFinset (fun i ↦ (P i).powersetCard (sVec i))` induces an `(ε', d j, 1)`-regular
`ℓ`-partite `k`-complex `J.induce (univ.biUnion S)` across all levels `j ∈ Icc 2 k` with
probability at least `1 - Real.exp (-ε * s)`. -/
theorem random_complex_sampling_prob_ge.{u} {k ℓ : ℕ} (hk : 2 ≤ k)
    {ε' d₀ : ℝ} (hε' : 0 < ε') (hd₀ : 0 < d₀) :
    ∃ ε₀ : ℝ, ∃ s₀ : ℕ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ 2 ≤ s₀ ∧
      ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ ε₀ → ∀ {s : ℕ}, s₀ ≤ s →
        ∀ {V : Type u} [DecidableEq V] {P : Fin ℓ → Finset V} {J : HypergraphComplex k V}
          {d : ℕ → ℝ} {sVec : Fin ℓ → ℕ},
        J.IsPartiteComplex P →
        (∀ j ∈ Icc 2 k, d₀ ≤ d j ∧ d j ≤ 1) →
        (∀ j (hj : j ∈ Icc 2 k), ∀ Λ (hΛ : Λ ∈ (univ : Finset (Fin ℓ)).powersetCard j),
          J.IsPartitePolyadicRegular P Λ
            ((mem_powersetCard.mp hΛ).2.le.trans (mem_Icc.mp hj).2) ε (d j) 1) →
        (∀ i : Fin ℓ, s ≤ sVec i ∧ sVec i ≤ #(P i)) →
        1 - Real.exp (-ε * (s : ℝ)) ≤
          (#(@Finset.filter (Fin ℓ → Finset V)
              (fun S ↦ ∀ j (hj : j ∈ Icc 2 k),
                ∀ Λ (hΛ : Λ ∈ (univ : Finset (Fin ℓ)).powersetCard j),
                (J.induce (univ.biUnion S)).IsPartitePolyadicRegular S Λ
                  ((mem_powersetCard.mp hΛ).2.le.trans (mem_Icc.mp hj).2) ε' (d j) 1)
              (Classical.decPred _)
              (Fintype.piFinset fun i : Fin ℓ ↦ (P i).powersetCard (sVec i))) : ℝ) /
            (#(Fintype.piFinset fun i : Fin ℓ ↦ (P i).powersetCard (sVec i)) : ℝ) := by
  set d₁ : ℝ := min 1 d₀; have hd₁0 : 0 < d₁ := lt_min one_pos hd₀
  set c₀ : ℝ := (1 / 2 : ℝ) * d₁ ^ (2 ^ k); have hc₀0 : 0 < c₀ := by positivity
  set ρ : ℝ := c₀ / (2 : ℝ) ^ k; have hρ0 : 0 < ρ := by positivity
  set δ : ℝ := min (min 1 ε') (ρ ^ (2 ^ k) / (2 : ℝ) ^ k)
  have hδ0 : 0 < δ := lt_min (lt_min one_pos hε') (by positivity)
  set η : ℝ := (δ ^ 2 * c₀) ^ (2 ^ k); have hη0 : 0 < η := by positivity
  set cExp : ℝ := (η / 4) ^ 2 / (8 * (k : ℝ))
  have hcExp0 : 0 < cExp := by have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega); positivity
  set ε₀ : ℝ := min (min 1 (η / (8 * (2 : ℝ) ^ k))) (cExp / 2)
  set s₀ : ℕ := max (max 2 (2 * k))
    (max (Nat.ceil (8 * (k : ℝ) / η)) (Nat.ceil ((2 : ℝ) ^ ℓ / (cExp / 2))))
  refine ⟨ε₀, s₀, lt_min (lt_min one_pos (by positivity)) (by positivity),
    (min_le_left _ _).trans (min_le_left _ _), (le_max_left 2 (2 * k)).trans (le_max_left _ _), ?_⟩
  intro ε hε0 hε_le s hs V _ P J d sVec hpart hd hreg hsVec; classical
  have hs2 : 2 ≤ s := ((le_max_left 2 (2 * k)).trans (le_max_left _ _)).trans hs
  have hs2k : 2 * k ≤ s := ((le_max_right 2 (2 * k)).trans (le_max_left _ _)).trans hs
  have hs_eta : 8 * (k : ℝ) / η ≤ (s : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (((le_max_left _ _).trans (le_max_right _ _)).trans hs))
  have hs_exp : (2 : ℝ) ^ ℓ / (cExp / 2) ≤ (s : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (((le_max_right _ _).trans (le_max_right _ _)).trans hs))
  set Ω := Fintype.piFinset (fun i : Fin ℓ ↦ (P i).powersetCard (sVec i))
  have hΩ_pos : (0 : ℝ) < (#Ω : ℝ) := card_piFinset_powersetCard_pos fun i ↦ (hsVec i).2
  let goodPred (S : Fin ℓ → Finset V) : Prop :=
    ∀ j (hj : j ∈ Icc 2 k), ∀ Λ (hΛ : Λ ∈ (univ : Finset (Fin ℓ)).powersetCard j),
      (J.induce (univ.biUnion S)).IsPartitePolyadicRegular S Λ
        ((mem_powersetCard.mp hΛ).2.le.trans (mem_Icc.mp hj).2) ε' (d j) 1
  set Λs := (univ : Finset (Fin ℓ)).powerset.filter fun Λ ↦ 2 ≤ #Λ ∧ #Λ ≤ k
  let eOf (Λ : Finset (Fin ℓ)) : Fin #Λ ≃ Λ := (Fintype.equivFinOfCardEq (Fintype.card_coe Λ)).symm
  let badΛ (Λ : Finset (Fin ℓ)) : Finset (Fin ℓ → Finset V) :=
    if hΛ : 2 ≤ #Λ ∧ #Λ ≤ k then
      Ω.filter fun S ↦ ¬ (octahedralSum (J.faces #Λ hΛ.2)
          (J.faces (#Λ - 1) ((Nat.sub_le #Λ 1).trans hΛ.2)) (d #Λ)
          (fun a : Fin #Λ ↦ S (eOf Λ a).1) ≤ η * (∏ a : Fin #Λ, (#(S (eOf Λ a).1) : ℝ)) ^ 2)
    else ∅
  have hbad_each : ∀ Λ ∈ Λs, (#(badΛ Λ) : ℝ) / (#Ω : ℝ) ≤ Real.exp (-cExp * (s : ℝ)) :=
    fun Λ hΛmem ↦ by
      rcases (mem_filter.mp hΛmem).2 with ⟨hΛ2, hΛk⟩
      have hΛd := hd #Λ (mem_Icc.mpr ⟨hΛ2, hΛk⟩)
      simp only [badΛ, hΛ2, hΛk, and_self, ↓reduceDIte]
      exact tail_bad_octahedralSum_le (isPartiteComplex_iff.mp hpart).1 hs2 hs2k hsVec hΛ2 hΛk
        (eOf Λ) hε0 (hd₀.le.trans hΛd.1) hΛd.2 hη0
        (hε_le.trans ((min_le_left _ _).trans (min_le_right _ _))) hs_eta
        (hreg #Λ (mem_Icc.mpr ⟨hΛ2, hΛk⟩) Λ (mem_powersetCard.mpr ⟨subset_univ Λ, rfl⟩))
  have hsub_compl : Ω.filter (fun S ↦ ¬ goodPred S) ⊆ Λs.biUnion badΛ := fun S hS ↦ by
    rcases mem_filter.mp hS with ⟨hSΩ, hnot⟩; by_contra hnot_biU
    have hreg_δ := induce_regular_of_all_octahedralSum hpart
      (fun i ↦ (mem_powersetCard.mp ((Fintype.mem_piFinset.mp hSΩ) i)).1)
      hd₀ hδ0 ((min_le_left _ _).trans (min_le_left _ _)) (min_le_right _ _) le_rfl hd
      (fun Λ hΛ2 hΛk ↦ by
        have hSnot : S ∉ badΛ Λ := fun h ↦ hnot_biU (mem_biUnion.mpr
          ⟨Λ, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ Λ), hΛ2, hΛk⟩, h⟩)
        simpa only [badΛ, hΛ2, hΛk, and_self, ↓reduceDIte, mem_filter, hSΩ, true_and, not_not] using
          hSnot) k le_rfl
    exact hnot fun j hj Λ hΛ ↦ isPartitePolyadicRegular_mono_delta
      ((min_le_left _ _).trans (min_le_right _ _)) (hreg_δ j hj Λ hΛ)
  have hbad_prob : (#(Ω.filter (fun S ↦ ¬ goodPred S)) : ℝ) / (#Ω : ℝ) ≤
      Real.exp (-ε * (s : ℝ)) := by
    have hΛs_le : (#Λs : ℝ) ≤ Real.exp ((cExp / 2) * (s : ℝ)) := by
      have hΛs_card : (#Λs : ℝ) ≤ (2 : ℝ) ^ ℓ := by
        exact_mod_cast (card_le_card (filter_subset _ _)).trans_eq
          (by rw [card_powerset, card_univ, Fintype.card_fin])
      linarith [hΛs_card, (div_le_iff₀ (by positivity : 0 < cExp / 2)).mp hs_exp,
        Real.add_one_le_exp ((cExp / 2) * (s : ℝ))]
    calc _ ≤ (∑ Λ ∈ Λs, (#(badΛ Λ) : ℝ)) / (#Ω : ℝ) := div_le_div_of_nonneg_right
          (by exact_mod_cast (card_le_card hsub_compl).trans card_biUnion_le) hΩ_pos.le
      _ = ∑ Λ ∈ Λs, (#(badΛ Λ) : ℝ) / (#Ω : ℝ) := Finset.sum_div _ _ _
      _ ≤ (#Λs : ℝ) * Real.exp (-cExp * (s : ℝ)) :=
          (sum_le_sum hbad_each).trans_eq (by rw [sum_const, nsmul_eq_mul])
      _ ≤ Real.exp ((cExp / 2) * (s : ℝ)) * Real.exp (-cExp * (s : ℝ)) :=
          mul_le_mul_of_nonneg_right hΛs_le (Real.exp_pos _).le
      _ = Real.exp (-(cExp / 2) * (s : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-ε * (s : ℝ)) := Real.exp_le_exp.mpr <| by
          nlinarith [hε_le.trans (min_le_right _ _), Nat.cast_nonneg (α := ℝ) s]
  have hpart_sum : (#(@Finset.filter (Fin ℓ → Finset V) goodPred (Classical.decPred _) Ω) : ℝ) +
      (#(Ω.filter (fun S ↦ ¬ goodPred S)) : ℝ) = (#Ω : ℝ) := by
    rw [show @Finset.filter (Fin ℓ → Finset V) goodPred (Classical.decPred _) Ω =
        Ω.filter goodPred by ext S; simp [Finset.mem_filter]]
    exact_mod_cast card_filter_add_card_filter_not goodPred
  linarith [show (#(@Finset.filter (Fin ℓ → Finset V) goodPred (Classical.decPred _) Ω) : ℝ) /
      (#Ω : ℝ) + (#(Ω.filter (fun S ↦ ¬ goodPred S)) : ℝ) / (#Ω : ℝ) = 1 by
    rw [← add_div, hpart_sum, div_self hΩ_pos.ne']]

end RandomComplexSampling

/-! ### 6. Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness for `HypergraphComplex.induce`, `IsPartiteComplex.induce`, and
`strictOctahedralSum` on `Fin 4`: inducing the complete bipartite `2`-complex on `{0} ∪ {2}`
preserves partiteness, retains `{0, 2}` while dropping `{1, 3}`, and the complete bipartite
complex has zero `strictOctahedralSum` and `normStrictOctahedralSum` at density `1`. -/
theorem induce_and_strictOctahedralSum_complete_fin4 :
    let P : Fin 2 → Finset (Fin 4) := fun i ↦ if i = 0 then {0, 1} else {2, 3}
    let S : Fin 2 → Finset (Fin 4) := fun i ↦ if i = 0 then {0} else {2}
    let J := HypergraphComplex.completePartite 2 P
    (J.induce (univ.biUnion S)).IsPartiteComplex S ∧
      ({0, 2} : Finset (Fin 4)) ∈ (J.induce (univ.biUnion S)).faces 2 le_rfl ∧
      ({1, 3} : Finset (Fin 4)) ∉ (J.induce (univ.biUnion S)).faces 2 le_rfl ∧
      strictOctahedralSum (J.faces 2 le_rfl) (J.faces 1 (by decide)) 1 P = 0 ∧
      normStrictOctahedralSum (J.faces 2 le_rfl) (J.faces 1 (by decide)) 1 P = 0 := by
  intro P S J
  have hstrict : strictOctahedralSum (J.faces 2 le_rfl) (J.faces 1 (by decide)) 1 P = 0 := by
    rw [strictOctahedralSum_def]
    refine sum_eq_zero fun p hp ↦ prod_eq_zero (mem_univ (fun _ ↦ false)) ?_
    have hp0 : (p 0).1 = 0 ∨ (p 0).1 = 1 := by
      simpa [P] using (mem_offDiag.mp ((Fintype.mem_piFinset.mp hp) 0)).1
    have hp1 : (p 1).1 = 2 ∨ (p 1).1 = 3 := by
      simpa [P] using (mem_offDiag.mp ((Fintype.mem_piFinset.mp hp) 1)).1
    have hmemJ : {(p 0).1, (p 1).1} ∈ J.faces 2 le_rfl := by
      rcases hp0 with h0 | h0 <;> rcases hp1 with h1 | h1 <;> rw [h0, h1] <;>
        exact (HypergraphComplex.mem_faces_completePartite 2 P 2 le_rfl).mpr
          ⟨by decide, fun i ↦ by fin_cases i <;> decide⟩
    simp [centeredTupleEval_apply, show (univ.image fun i : Fin 2 ↦ (p i).1) = {(p 0).1, (p 1).1}
      by ext v; simp [Fin.exists_fin_two, eq_comm], hmemJ]
  exact ⟨(HypergraphComplex.isPartiteComplex_completePartite 2 fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [P]).induce (fun i ↦ by fin_cases i <;> decide),
    mem_induce_faces.mpr ⟨(HypergraphComplex.mem_faces_completePartite 2 P
      2 le_rfl).mpr ⟨by decide, fun i ↦ by fin_cases i <;> decide⟩, by decide⟩,
    fun h ↦ by have : (1 : Fin 4) ∈ univ.biUnion S := (mem_induce_faces.mp h).2 (by decide)
               revert this; decide,
    hstrict, by rw [normStrictOctahedralSum_def, hstrict, zero_div]⟩

/-- Negative witness for `strictOctahedralSum`, `normStrictOctahedralSum`, and induced regularity on
`Fin 4`: with empty level-`2` faces at density `1`, `strictOctahedralSum = 4`,
`normStrictOctahedralSum = 1`, and the induced complex fails `(1 / 2, 1, 1)`-regularity. -/
theorem strictOctahedralSum_and_not_regular_empty_fin4 :
    let P : Fin 2 → Finset (Fin 4) := fun i ↦ if i = 0 then {0, 1} else {2, 3}
    let G : Finset (Finset (Fin 4)) := (univ : Finset (Fin 4)).powersetCard 1
    let J : HypergraphComplex 2 (Fin 4) :=
      { faces := fun j _ ↦ if j = 0 then {∅} else if j = 1 then G else ∅
        face_card := fun j _ s hs ↦ by split_ifs at hs with h0 h1 <;> simp_all [G]
        down_closed := fun j _ s hs t hts _ ↦ by
          split_ifs at hs with h0 h1
          · simp [subset_empty.mp (mem_singleton.mp hs ▸ hts)]
          · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp
              ((card_le_card hts).trans (mem_powersetCard.mp hs).2.le) with hc | hc
            · simp [card_eq_zero.mp hc]
            · simp [hc, G, mem_powersetCard]
          · exact (notMem_empty s hs).elim
        empty_mem := by simp }
    strictOctahedralSum ∅ G 1 P = 4 ∧
      normStrictOctahedralSum ∅ G 1 P = 1 ∧
      ¬ (J.induce (univ.biUnion P)).IsPartitePolyadicRegular P univ (by decide) (1 / 2) 1 1 := by
  intro P G J
  have hstrict : strictOctahedralSum ∅ G 1 P = 4 := by
    rw [strictOctahedralSum_def, sum_congr rfl fun _ _ ↦ show (∏ ε : Fin 2 → Bool,
          centeredTupleEval ∅ G 1 _) = 1 by
        rw [prod_congr rfl fun _ _ ↦ show centeredTupleEval ∅ G 1 _ = -1 by
          simp [centeredTupleEval_apply, show (univ.image _).powersetCard 1 ⊆ G from fun _ hf ↦
            mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp hf).2⟩],
          prod_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; norm_num,
      sum_const, nsmul_eq_mul, mul_one, Fintype.card_piFinset, Fin.prod_univ_two, Nat.cast_mul,
      card_offDiag_cast, card_offDiag_cast]; norm_num [P]
  refine ⟨hstrict, by rw [normStrictOctahedralSum_def, hstrict, Fin.prod_univ_two]; norm_num [P],
    fun hreg ↦ ?_⟩
  set J' := J.induce (univ.biUnion P)
  have hU : univ.biUnion P = (univ : Finset (Fin 4)) := by decide
  have h2 : #(univ : Finset (Fin 2)) = 2 := by decide
  set K0 : Finset (Finset (Fin 4)) := {{0, 2}, {0, 3}, {1, 2}, {1, 3}}
  have hK_eq : J'.partiteSupportedCliques P univ (by decide) = K0 := by
    have hG1 : J'.faces (#(univ : Finset (Fin 2)) - 1)
        ((Nat.sub_le _ 1).trans (by decide)) = G := by
      rw [faces_eq_of_eq J' (hb := (by decide : 1 ≤ 2)) (by omega)]
      ext s; simp [J', mem_induce_faces, J, G, hU]
    ext s; rw [mem_partiteSupportedCliques, hG1, h2, hU]
    simp only [show s.powersetCard (2 - 1) ⊆ G from fun _ hf ↦
      mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp hf).2⟩,
      and_true, mem_univ, forall_true_left]; revert s; decide
  have hQ := (isPartitePolyadicRegular_iff.mp hreg)
    (fun _ ↦ J'.faces (#(univ : Finset (Fin 2)) - 1) ((Nat.sub_le _ 1).trans (by decide)))
    (fun _ ↦ Subset.rfl)
  rw [show (univ.biUnion fun _ : Fin 1 ↦ partiteCliques P univ
      (J'.faces (#(univ : Finset (Fin 2)) - 1) ((Nat.sub_le _ 1).trans (by decide)))) =
      J'.partiteSupportedCliques P univ (by decide) by
    ext s; simp [mem_partiteCliques, mem_partiteSupportedCliques], hK_eq] at hQ
  have hK4 : #K0 = 4 := by decide
  have hbound := hQ (by rw [hK4]; decide) (by rw [hK4]; norm_num)
  rw [show J'.faces (#(univ : Finset (Fin 2))) (by decide) = ∅ by
    rw [faces_eq_of_eq J' (hb := le_rfl) h2]; ext s; simp [J', mem_induce_faces, J],
    empty_inter, card_empty] at hbound; norm_num at hbound

end Witnesses

end TauCeti
