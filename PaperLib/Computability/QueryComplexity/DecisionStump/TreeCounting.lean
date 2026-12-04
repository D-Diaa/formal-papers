module

public import PaperLib.Computability.QueryComplexity.DecisionStump.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Set.Card

import PaperLib.Combinatorics.BooleanFunction.AlgebraicNormalForm

/-!
# Multiway and Binary Decision-Tree Shattering Capacity Bounds

This module proves the Yildiz (2012, 2015) and Leboeuf--LeBlanc--Marchand (2022) decision-tree
shattering upper bounds for subsets $S \subseteq (I \to A)$ realized by depth-bounded adaptive
decision trees:

1. **General multiway shattering bound**
   (`PaperLib.QueryComplexity.two_pow_ncard_le_of_all_bool_dtree`,
   `PaperLib.QueryComplexity.ncard_le_treeCountExp`): if $I$ is nonempty, $|A| \ge 2$, and every
   Boolean labeling $f : S \to \mathrm{Bool}$ is computed on $S$ by some `DTree I A Bool` of depth
   at most $R$, then $2^{|S|} \le |I|^{(|A|^R - 1)/(|A| - 1)} \cdot 2^{|A|^R}$ and
   $|S| \le |A|^R + \frac{|A|^R - 1}{|A| - 1} \log_2 |I|$.
2. **Binary and $\mathbb{F}_2$ specializations**
   (`PaperLib.QueryComplexity.two_pow_ncard_le_of_all_bool_dtree_bool`,
   `PaperLib.QueryComplexity.two_pow_ncard_le_of_all_zmod2_dtree`,
   `PaperLib.QueryComplexity.ncard_le_treeCountExp_zmod2`): specializations to $A = \mathrm{Bool}$
   and $A = \mathbb{Z}/2\mathbb{Z}$.
3. **Nontrivial shattering and non-shattering witnesses**
   (`PaperLib.QueryComplexity.exists_fin_three_shattered_depth_one`,
   `PaperLib.QueryComplexity.exists_fin_three_not_shattered_depth_one`): concrete separation on
   $\mathrm{Fin}\,3 \to \mathrm{Bool}$ at depth $1$ between a $3$-element shattered set and a
   $4$-element unshatterable set.

## Main results

- `PaperLib.QueryComplexity.two_pow_ncard_le_of_all_bool_dtree`: general exponential shattering
  upper bound for depth-$R$ $A$-ary decision trees.
- `PaperLib.QueryComplexity.ncard_le_treeCountExp`: real-logarithmic upper bound on $|S|$.
- `PaperLib.QueryComplexity.two_pow_ncard_le_of_all_bool_dtree_bool`: binary alphabet
  specialization $2^{|S|} \le |I|^{2^R - 1} \cdot 2^{2^R}$.
- `PaperLib.QueryComplexity.two_pow_ncard_le_of_all_zmod2_dtree`,
  `PaperLib.QueryComplexity.ncard_le_treeCountExp_zmod2`: $\mathbb{Z}/2\mathbb{Z}$-valued variants.
- `PaperLib.QueryComplexity.exists_fin_three_shattered_depth_one`,
  `PaperLib.QueryComplexity.exists_fin_three_not_shattered_depth_one`: positive $3$-element
  shattering witness and negative $4$-element non-shattering witness on
  $\mathrm{Fin}\,3 \to \mathrm{Bool}$.

## References

- S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*,
  Cambridge University Press, 2014, `doi:10.1017/CBO9781107298019`.
- S. Jukna, *Extremal Combinatorics: With Applications in Computer Science*, 2nd ed., Springer,
  Berlin, 2011, `doi:10.1007/978-3-642-17364-6`.
- M. Mohri, A. Rostamizadeh, and A. Talwalkar, *Foundations of Machine Learning*, 2nd ed., MIT
  Press, 2018, `isbn:978-0-262-03940-6`.
- J.-S. Leboeuf, F. LeBlanc, and M. Marchand, *Decision trees as partitioning machines to
  characterize their generalization properties*, arXiv:2010.07374 (2020),
  `doi:10.48550/arXiv.2010.07374`.
-/

public section

namespace PaperLib.QueryComplexity

open _root_.QueryComplexity (DTree)
open _root_.BooleanFunction (boolEquivZMod2)

section MultiwayShattering

/-- **Multiway decision-tree shattering bound** (Yildiz 2012, Thm. 5; Leboeuf et al. 2022):
if $I$ is nonempty, $|A| \ge 2$, and every Boolean labeling on $S \subseteq (I \to A)$ is computed
by a decision tree of depth at most $R$, then
$2^{|S|} \le |I|^{(|A|^R - 1)/(|A| - 1)} \cdot 2^{|A|^R}$. -/
theorem two_pow_ncard_le_of_all_bool_dtree {I A : Type*} [Fintype I] [Nonempty I] [Fintype A]
    (hA : 2 ≤ Fintype.card A) (S : Set (I → A)) (R : ℕ)
    (hshat : ∀ f : S → Bool, ∃ T : DTree I A Bool, T.depth ≤ R ∧ ∀ x : S, T.eval x.1 = f x) :
    2 ^ S.ncard ≤
      Fintype.card I ^ ((Fintype.card A ^ R - 1) / (Fintype.card A - 1)) *
        2 ^ (Fintype.card A ^ R) := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let _ : ∀ R, Fintype (FullDTree I A Bool R) := instFintypeFullDTree
  choose T hT_depth hT_eval using hshat
  let i₀ : I := Classical.arbitrary I
  let φ : (S → Bool) → FullDTree I A Bool R := fun f ↦ DTree.pad R i₀ (T f) (hT_depth f)
  have hφ_inj : Function.Injective φ := by
    intro f₁ f₂ hfeq
    ext x
    have hev := congrArg (fun t : FullDTree I A Bool R ↦ t.eval x.1) hfeq
    dsimp only [φ] at hev
    rw [← hT_eval f₁ x, ← hT_eval f₂ x,
      ← DTree.eval_pad R i₀ (T f₁) (hT_depth f₁) x.1,
      ← DTree.eval_pad R i₀ (T f₂) (hT_depth f₂) x.1, hev]
  have hcard := Fintype.card_le_of_injective φ hφ_inj
  have hS_eq : Fintype.card S = S.ncard := by
    rw [Set.ncard_def, ← Set.coe_fintypeCard S]
    rfl
  rw [Fintype.card_fun, Fintype.card_bool, hS_eq, card_fullDTree, Fintype.card_bool,
    sum_range_pow_eq_div (Fintype.card A) R hA] at hcard
  exact hcard

/-- Real-logarithmic form of `PaperLib.QueryComplexity.two_pow_ncard_le_of_all_bool_dtree`:
$|S| \le |A|^R + \frac{|A|^R - 1}{|A| - 1} \log_2 |I|$. -/
theorem ncard_le_treeCountExp {I A : Type*} [Fintype I] [Nonempty I] [Fintype A]
    (hA : 2 ≤ Fintype.card A) (S : Set (I → A)) (R : ℕ)
    (hshat : ∀ f : S → Bool, ∃ T : DTree I A Bool, T.depth ≤ R ∧ ∀ x : S, T.eval x.1 = f x) :
    (S.ncard : ℝ) ≤ (Fintype.card A : ℝ) ^ R +
      (((Fintype.card A : ℝ) ^ R - 1) / ((Fintype.card A : ℝ) - 1)) *
        Real.logb 2 (Fintype.card I) := by
  have hnat := two_pow_ncard_le_of_all_bool_dtree hA S R hshat
  set q : ℕ := Fintype.card A
  set m : ℕ := Fintype.card I
  have hm_pos : 0 < m := Fintype.card_pos
  have hq1 : 1 ≤ q := by omega
  have hqR_pos : 1 ≤ q ^ R := Nat.one_le_pow R q hq1
  have hdvd : (q - 1) ∣ (q ^ R - 1) := ⟨_, (sub_one_mul_sum_range_pow q R hq1).symm⟩
  have hq_sub_ne : ((q - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hreal : (2 : ℝ) ^ S.ncard ≤ (m : ℝ) ^ ((q ^ R - 1) / (q - 1)) * (2 : ℝ) ^ (q ^ R) := by
    exact_mod_cast hnat
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hreal
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  rw [Nat.cast_div hdvd hq_sub_ne, Nat.cast_sub hqR_pos, Nat.cast_sub hq1,
    Nat.cast_pow, Nat.cast_one] at hlog
  linarith

/-- Binary specialization of `PaperLib.QueryComplexity.two_pow_ncard_le_of_all_bool_dtree`:
$2^{|S|} \le |I|^{2^R - 1} \cdot 2^{2^R}$. -/
theorem two_pow_ncard_le_of_all_bool_dtree_bool {I : Type*} [Fintype I] [Nonempty I]
    (S : Set (I → Bool)) (R : ℕ)
    (hshat : ∀ f : S → Bool, ∃ T : DTree I Bool Bool, T.depth ≤ R ∧ ∀ x : S, T.eval x.1 = f x) :
    2 ^ S.ncard ≤ Fintype.card I ^ (2 ^ R - 1) * 2 ^ (2 ^ R) := by
  have h := two_pow_ncard_le_of_all_bool_dtree (by simp : 2 ≤ Fintype.card Bool) S R hshat
  simpa using h

private def dtreeMapOut {I A O₁ O₂ : Type*} (g : O₁ → O₂) : DTree I A O₁ → DTree I A O₂
  | .leaf o => .leaf (g o)
  | .node i k => .node i fun a ↦ dtreeMapOut g (k a)

private lemma dtreeMapOut_eval {I A O₁ O₂ : Type*} (g : O₁ → O₂) (T : DTree I A O₁) (x : I → A) :
    (dtreeMapOut g T).eval x = g (T.eval x) := by
  induction T with
  | leaf o => rfl
  | node i _ ih => exact ih (x i)

private lemma dtreeMapOut_depth {I A O₁ O₂ : Type*} [Fintype A] (g : O₁ → O₂) (T : DTree I A O₁) :
    (dtreeMapOut g T).depth = T.depth := by
  induction T with
  | leaf o => rfl
  | node i k ih =>
      simp only [dtreeMapOut, _root_.QueryComplexity.DTree.depth_node, ih]

/-- $\mathbb{F}_2$-valued variant of `PaperLib.QueryComplexity.two_pow_ncard_le_of_all_bool_dtree`.
-/
theorem two_pow_ncard_le_of_all_zmod2_dtree {I A : Type*} [Fintype I] [Nonempty I] [Fintype A]
    (hA : 2 ≤ Fintype.card A) (S : Set (I → A)) (R : ℕ)
    (hshat : ∀ f : S → ZMod 2,
      ∃ T : DTree I A (ZMod 2), T.depth ≤ R ∧ ∀ x : S, T.eval x.1 = f x) :
    2 ^ S.ncard ≤
      Fintype.card I ^ ((Fintype.card A ^ R - 1) / (Fintype.card A - 1)) *
        2 ^ (Fintype.card A ^ R) := by
  refine two_pow_ncard_le_of_all_bool_dtree hA S R fun f ↦ ?_
  obtain ⟨T, hdepth, heval⟩ := hshat (fun x ↦ boolEquivZMod2 (f x))
  refine ⟨dtreeMapOut boolEquivZMod2.symm T, ?_, fun x ↦ ?_⟩
  · rwa [dtreeMapOut_depth]
  · rw [dtreeMapOut_eval, heval, Equiv.symm_apply_apply]

/-- Real-logarithmic $\mathbb{F}_2$-valued shattering bound. -/
theorem ncard_le_treeCountExp_zmod2 {I A : Type*} [Fintype I] [Nonempty I] [Fintype A]
    (hA : 2 ≤ Fintype.card A) (S : Set (I → A)) (R : ℕ)
    (hshat : ∀ f : S → ZMod 2,
      ∃ T : DTree I A (ZMod 2), T.depth ≤ R ∧ ∀ x : S, T.eval x.1 = f x) :
    (S.ncard : ℝ) ≤ (Fintype.card A : ℝ) ^ R +
      (((Fintype.card A : ℝ) ^ R - 1) / ((Fintype.card A : ℝ) - 1)) *
        Real.logb 2 (Fintype.card I) := by
  refine ncard_le_treeCountExp hA S R fun f ↦ ?_
  obtain ⟨T, hdepth, heval⟩ := hshat (fun x ↦ boolEquivZMod2 (f x))
  refine ⟨dtreeMapOut boolEquivZMod2.symm T, ?_, fun x ↦ ?_⟩
  · rwa [dtreeMapOut_depth]
  · rw [dtreeMapOut_eval, heval, Equiv.symm_apply_apply]

end MultiwayShattering

section Witnesses

/-- Positive shattering witness on `Fin 3 → Bool` at depth `1`: the $3$-element affinely
independent subset `{(false,false,false), (true,false,true), (false,true,true)}` is shattered by
depth-$1$ decision trees ($2^3 = 8 \le 3^1 \cdot 2^2 = 12$). -/
theorem exists_fin_three_shattered_depth_one :
    ∃ S : Set (Fin 3 → Bool), S.ncard = 3 ∧
      ∀ f : S → Bool, ∃ T : DTree (Fin 3) Bool Bool, T.depth ≤ 1 ∧ ∀ x : S, T.eval x.1 = f x := by
  let x₀ : Fin 3 → Bool := ![false, false, false]
  let x₁ : Fin 3 → Bool := ![true, false, true]
  let x₂ : Fin 3 → Bool := ![false, true, true]
  let S : Set (Fin 3 → Bool) := {x₀, x₁, x₂}
  have h01 : x₀ ≠ x₁ := by decide
  have h02 : x₀ ≠ x₂ := by decide
  have h12 : x₁ ≠ x₂ := by decide
  have hcard : S.ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [h01, h02]),
      Set.ncard_pair h12]
  refine ⟨S, hcard, fun f ↦ ?_⟩
  let b₀ := f ⟨x₀, by simp [S]⟩
  let b₁ := f ⟨x₁, by simp [S]⟩
  let b₂ := f ⟨x₂, by simp [S]⟩
  cases hb0 : b₀ <;> cases hb1 : b₁ <;> cases hb2 : b₂
  · exact ⟨DTree.leaf false, by simp, fun ⟨x, hx⟩ ↦ by
      rcases hx with rfl | rfl | rfl <;> simp [b₀, b₁, b₂, hb0, hb1, hb2]⟩
  · exact ⟨DTree.node 1 DTree.leaf, by simp, fun ⟨x, hx⟩ ↦ by
      rcases hx with rfl | rfl | rfl <;> simp [x₀, x₁, x₂, b₀, b₁, b₂, hb0, hb1, hb2]⟩
  · exact ⟨DTree.node 0 DTree.leaf, by simp, fun ⟨x, hx⟩ ↦ by
      rcases hx with rfl | rfl | rfl <;> simp [x₀, x₁, x₂, b₀, b₁, b₂, hb0, hb1, hb2]⟩
  · exact ⟨DTree.node 2 DTree.leaf, by simp, fun ⟨x, hx⟩ ↦ by
      rcases hx with rfl | rfl | rfl <;> simp [x₀, x₁, x₂, b₀, b₁, b₂, hb0, hb1, hb2]⟩
  · exact ⟨DTree.node 2 (fun b ↦ DTree.leaf (!b)), by simp, fun ⟨x, hx⟩ ↦ by
      rcases hx with rfl | rfl | rfl <;> simp [x₀, x₁, x₂, b₀, b₁, b₂, hb0, hb1, hb2]⟩
  · exact ⟨DTree.node 0 (fun b ↦ DTree.leaf (!b)), by simp, fun ⟨x, hx⟩ ↦ by
      rcases hx with rfl | rfl | rfl <;> simp [x₀, x₁, x₂, b₀, b₁, b₂, hb0, hb1, hb2]⟩
  · exact ⟨DTree.node 1 (fun b ↦ DTree.leaf (!b)), by simp, fun ⟨x, hx⟩ ↦ by
      rcases hx with rfl | rfl | rfl <;> simp [x₀, x₁, x₂, b₀, b₁, b₂, hb0, hb1, hb2]⟩
  · exact ⟨DTree.leaf true, by simp, fun ⟨x, hx⟩ ↦ by
      rcases hx with rfl | rfl | rfl <;> simp [b₀, b₁, b₂, hb0, hb1, hb2]⟩

/-- Negative shattering witness on `Fin 3 → Bool` at depth `1`: no 4-element subset can be
shattered by depth-1 trees since $2^4 = 16 > 3^1 \cdot 2^2 = 12$. -/
theorem exists_fin_three_not_shattered_depth_one :
    ∃ S : Set (Fin 3 → Bool), S.ncard = 4 ∧
      ¬ (∀ f : S → Bool, ∃ T : DTree (Fin 3) Bool Bool,
        T.depth ≤ 1 ∧ ∀ x : S, T.eval x.1 = f x) := by
  let S : Set (Fin 3 → Bool) := {x | x 2 = false}
  have heq : S = ((Finset.univ.filter (fun x : Fin 3 → Bool ↦ x 2 = false) :
      Finset (Fin 3 → Bool)) : Set (Fin 3 → Bool)) := by
    ext x; simp [S]
  have hcard : S.ncard = 4 := by
    rw [heq, Set.ncard_coe_finset]
    decide
  refine ⟨S, hcard, fun h ↦ ?_⟩
  have hbound := two_pow_ncard_le_of_all_bool_dtree_bool S 1 h
  rw [hcard, Fintype.card_fin] at hbound
  norm_num at hbound

end Witnesses

end PaperLib.QueryComplexity
