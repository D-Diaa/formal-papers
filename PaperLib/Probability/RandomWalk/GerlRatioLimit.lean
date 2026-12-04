module

public import PaperLib.Probability.RandomWalk.StepRatioLimit

import PaperLib.Probability.Concentration.CylinderLargeDeviations
import Mathlib.Topology.Bases
import Mathlib.Topology.Sequences

/-!
# Gerl's Conditional Ratio Limit Theorem and Loop Tightness on Groups

This module develops the cyclic-symmetry loop tightness estimate and Gerl's conditional ratio
limit theorem (Gerl 1978; Woess 2000, 2022) for discrete random walks on an arbitrary group $G$
driven by a probability mass function $\mu \in \mathcal{P}(G)$ (`PMF G`) under standard Lean
axioms:

1. **Countability from non-degeneracy**: `PMF.IsNonDegenerate.countable`, showing that if the
   support of $\mu$ generates $G$ as a semigroup then $G$ is countable.
2. **Cyclic-symmetry loop tightness inequality**: `PMF.summable_compl_mul_mulConvPow` and
   `PMF.tsum_compl_mul_mulConvPow_le`, establishing for every $\mu \in \mathcal{P}(G)$, every
   finite set $K \subseteq G$, every $\eta > 0$, and every $n \in \mathbb{N}$ that
   $$\sum_{s \notin K} \mu(s)\,\mu^{* n}(s^{-1}) \le \eta\,\mu^{* (n+1)}(1)
     + \Bigl(2\,\Bigl(\sum_{s \notin K} \mu(s)\Bigr)^\eta\Bigr)^{n+1}.$$
3. **Gerl's conditional ratio limit theorem**:
   `PMF.hasSum_of_tendsto_mulConvPow_div_returnProb`,
   `PMF.exists_subseq_tendsto_mulConvPow_div_returnProb_harmonic`,
   `PMF.tendsto_mulConvPow_div_returnProb_of_unique_harmonic`, and
   `PMF.tendsto_mulConvPow_div_returnProb_of_unique_all_harmonic`, proving via sequential
   compactness on countable $G$, Gerl's fundamental step-ratio theorem, and cyclic-symmetry
   tightness that every pointwise subsequential limit of $g \mapsto \mu^{* n}(g) / \mu^{* n}(1)$
   is nonnegative, normalized at $1$, and $\lambda(G, \mu)$-harmonic, whence uniqueness in a
   subsequentially closed class $F$ forces full convergence $\mu^{* n}(g) / \mu^{* n}(1) \to h(g)$.
4. **Finite-group ergodic ratio corollary and `[Nontrivial]` witnesses**:
   `PMF.tendsto_mulConvPow_div_returnProb_of_finite` (uniqueness of normalized harmonic functions
   on finite groups yields $\mu^{* n}(g) / \mu^{* n}(1) \to 1$), concrete biased walk witness
   `PMF.zmodThreeBiasedWalk` on `Multiplicative (ZMod 3)`, and hypothesis-sharpness witness
   `PMF.not_tendsto_mulConvPow_div_returnProb_intSimpleWalk` showing that aperiodicity cannot be
   omitted.

## Main declarations

- `PMF.IsNonDegenerate.countable`.
- `PMF.summable_compl_mul_mulConvPow`, `PMF.tsum_compl_mul_mulConvPow_le`.
- `PMF.hasSum_of_tendsto_mulConvPow_div_returnProb`,
  `PMF.exists_subseq_tendsto_mulConvPow_div_returnProb_harmonic`,
  `PMF.tendsto_mulConvPow_div_returnProb_of_unique_harmonic`,
  `PMF.tendsto_mulConvPow_div_returnProb_of_unique_all_harmonic`.
- `PMF.tendsto_mulConvPow_div_returnProb_of_finite`,
  `PMF.zmodThreeBiasedWalk`, `PMF.isNonDegenerate_zmodThreeBiasedWalk`,
  `PMF.isAperiodic_zmodThreeBiasedWalk`,
  `PMF.tendsto_mulConvPow_div_returnProb_zmodThreeBiasedWalk`,
  `PMF.not_tendsto_mulConvPow_div_returnProb_intSimpleWalk`.
-/

public section

noncomputable section

open Filter Set
open scoped ENNReal Finset Topology

namespace PMF

/-! ### 1. Countability from Non-Degeneracy -/

section Countability

variable {G : Type*} [Group G]

/-- If `μ : PMF G` is non-degenerate, then `G` is countable: `μ.support` is countable and finite
products of elements of `μ.support` surject onto `G`. -/
theorem IsNonDegenerate.countable {μ : PMF G} (hμ : μ.IsNonDegenerate) : Countable G := by
  have : Countable μ.support := μ.support_countable.to_subtype
  have hsurj : Function.Surjective (fun l : List μ.support ↦ (l.map Subtype.val).prod) := by
    intro g
    have hg : g ∈ Subsemigroup.closure μ.support := by
      rw [isNonDegenerate_iff.mp hμ]; trivial
    induction hg using Subsemigroup.closure_induction with
    | mem x hx => exact ⟨[⟨x, hx⟩], by simp⟩
    | mul _ _ _ _ ihx ihy =>
      rcases ihx with ⟨lx, rfl⟩
      rcases ihy with ⟨ly, rfl⟩
      exact ⟨lx ++ ly, by simp⟩
  exact hsurj.countable

end Countability

/-! ### 2. Cyclic-Symmetry Loop Tightness Inequality -/

section CyclicLoopTightness

private lemma sum_add_tsum_compl_of_summable {α : Type*} {f : α → ℝ} (hf : Summable f)
    (K : Finset α) :
    (∑ s ∈ K, f s) + (∑' s : {s : α // s ∉ K}, f s.1) = ∑' s : α, f s := by
  classical
  have h1 : (∑ s ∈ K, f s) = ∑' s : α, Set.indicator (K : Set α) f s := by
    rw [tsum_eq_sum (s := K)]
    · exact Finset.sum_congr rfl fun s hs ↦ (Set.indicator_of_mem (Finset.mem_coe.mpr hs) f).symm
    · intro s hs; exact Set.indicator_of_notMem (by simpa using hs) f
  have h2 : (∑' s : {s : α // s ∉ K}, f s.1) = ∑' s : α, Set.indicator (K : Set α)ᶜ f s :=
    tsum_subtype (K : Set α)ᶜ f
  rw [h1, h2, ← (hf.indicator _).tsum_add (hf.indicator _)]
  exact tsum_congr fun s ↦ by by_cases hs : s ∈ K <;> simp [hs]

private lemma hasProd_tsum_fin {m : ℕ} {β : Type*} (f : Fin m → β → ℝ)
    (hf_nn : ∀ i b, 0 ≤ f i b) (hf_sum : ∀ i, Summable (f i)) :
    Summable (fun x : Fin m → β ↦ ∏ i : Fin m, f i (x i)) ∧
      (∑' x : Fin m → β, ∏ i : Fin m, f i (x i)) = ∏ i : Fin m, ∑' b : β, f i b := by
  induction m with
  | zero => exact ⟨Summable.of_finite, by simp [tsum_fintype]⟩
  | succ m ih =>
    let e : (Fin (m + 1) → β) ≃ β × (Fin m → β) :=
      { toFun := fun x ↦ (x 0, Fin.tail x)
        invFun := fun q ↦ Fin.cons q.1 q.2
        left_inv := fun x ↦ Fin.cons_self_tail x
        right_inv := fun _ ↦ rfl }
    have hsplit : (fun q : β × (Fin m → β) ↦ ∏ i : Fin (m + 1), f i (e.symm q i)) =
        fun q ↦ f 0 q.1 * ∏ j : Fin m, f j.succ (q.2 j) := funext fun ⟨b, t⟩ ↦ by
      rw [Fin.prod_univ_succ]; rfl
    obtain ⟨hs_tail, htsum_tail⟩ := ih (fun j ↦ f j.succ) (fun j ↦ hf_nn j.succ)
      (fun j ↦ hf_sum j.succ)
    have hs_prod :
        Summable (fun q : β × (Fin m → β) ↦ f 0 q.1 * ∏ j : Fin m, f j.succ (q.2 j)) :=
      summable_mul_of_summable_norm
        ((hf_sum 0).congr fun b ↦ (Real.norm_of_nonneg (hf_nn 0 b)).symm)
        (hs_tail.congr fun t ↦
          (Real.norm_of_nonneg (Finset.prod_nonneg fun j _ ↦ hf_nn j.succ (t j))).symm)
    have hs_full : Summable (fun x : Fin (m + 1) → β ↦ ∏ i : Fin (m + 1), f i (x i)) := by
      rw [← e.symm.summable_iff]
      exact hs_prod.congr fun q ↦ (congrFun hsplit q).symm
    refine ⟨hs_full, ?_⟩
    rw [← Equiv.tsum_eq e.symm]
    change (∑' q : β × (Fin m → β), ∏ i : Fin (m + 1), f i (e.symm q i)) = _
    rw [hsplit, ← (hf_sum 0).tsum_mul_tsum hs_tail hs_prod, htsum_tail, Fin.prod_univ_succ]

private def cycShiftEquiv {α : Type*} {n : ℕ} (j : Fin (n + 1)) :
    (Fin (n + 1) → α) ≃ (Fin (n + 1) → α) where
  toFun w i := w (i + j)
  invFun w i := w (i - j)
  left_inv w := funext fun i ↦ by simp
  right_inv w := funext fun i ↦ by simp

private lemma prodWeight_cycShiftEquiv {α : Type*} {n : ℕ} (μ : PMF α) (j : Fin (n + 1))
    (w : Fin (n + 1) → α) :
    ProbabilityTheory.prodWeight μ (cycShiftEquiv j w) = ProbabilityTheory.prodWeight μ w := by
  simp only [ProbabilityTheory.prodWeight_def]
  exact Fintype.prod_equiv (Equiv.addRight j)
    (fun i ↦ (μ (cycShiftEquiv j w i)).toReal) (fun i ↦ (μ (w i)).toReal) fun _ ↦ rfl

variable {G : Type*} [Group G]

private lemma cycShiftEquiv_prod_eq_one_iff {n : ℕ} (j : Fin (n + 1)) (w : Fin (n + 1) → G) :
    (List.ofFn (cycShiftEquiv j w)).prod = 1 ↔ (List.ofFn w).prod = 1 := by
  have hlist : List.ofFn (cycShiftEquiv j w) =
      (List.ofFn w).drop j.1 ++ (List.ofFn w).take j.1 := by
    refine List.ext_getElem (by simp) fun k hk1 _ ↦ ?_
    simp only [List.length_ofFn] at hk1
    rw [List.getElem_ofFn, List.getElem_append]
    split_ifs with hlt
    · rw [List.getElem_drop, List.getElem_ofFn]
      have hval : ((⟨k, hk1⟩ : Fin (n + 1)) + j).1 = j.1 + k := by
        change (k + j.1) % (n + 1) = j.1 + k
        rw [Nat.add_comm, Nat.mod_eq_of_lt (by simp at hlt; omega)]
      change w ((⟨k, hk1⟩ : Fin (n + 1)) + j) = w ⟨j.1 + k, _⟩
      congr 1; exact Fin.ext hval
    · rw [List.getElem_take, List.getElem_ofFn]
      have hval : ((⟨k, hk1⟩ : Fin (n + 1)) + j).1 = k - (n + 1 - j.1) := by
        change (k + j.1) % (n + 1) = k - (n + 1 - j.1)
        simp only [List.length_drop, List.length_ofFn, not_lt] at hlt
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      change w ((⟨k, hk1⟩ : Fin (n + 1)) + j) = w ⟨k - ((List.ofFn w).drop j.1).length, _⟩
      congr 1; exact Fin.ext (by simp [hval])
  rw [hlist, List.prod_append]
  conv_rhs => rw [← List.take_append_drop j.1 (List.ofFn w), List.prod_append]
  exact mul_eq_one_comm

private lemma tsum_compl_loop_eq_tsum_fin (μ : PMF G) (K : Finset G) (n : ℕ) :
    (∑' s : {s : G // s ∉ K}, (μ s.1).toReal * (μ.mulConvPow n s.1⁻¹).toReal) =
      ∑' w : Fin (n + 1) → G,
        Set.indicator {w : Fin (n + 1) → G | (List.ofFn w).prod = 1 ∧ w 0 ∉ K}
          (ProbabilityTheory.prodWeight μ) w := by
  classical
  let e : (Fin (n + 1) → G) ≃ G × (Fin n → G) :=
    { toFun := fun w ↦ (w 0, Fin.tail w)
      invFun := fun p ↦ Fin.cons p.1 p.2
      left_inv := fun w ↦ Fin.cons_self_tail w
      right_inv := fun _ ↦ rfl }
  have hs_prod : Summable (fun p : G × (Fin n → G) ↦
      Set.indicator {w : Fin (n + 1) → G | (List.ofFn w).prod = 1 ∧ w 0 ∉ K}
        (ProbabilityTheory.prodWeight μ) (e.symm p)) :=
    e.symm.summable_iff.mpr ((ProbabilityTheory.summable_prodWeight μ (n + 1)).indicator _)
  have hsub : (∑' s : {s : G // s ∉ K}, (μ s.1).toReal * (μ.mulConvPow n s.1⁻¹).toReal) =
      ∑' s : G, Set.indicator {s : G | s ∉ K}
        (fun s ↦ (μ s).toReal * (μ.mulConvPow n s⁻¹).toReal) s :=
    tsum_subtype {s : G | s ∉ K} (fun s ↦ (μ s).toReal * (μ.mulConvPow n s⁻¹).toReal)
  rw [hsub, ← Equiv.tsum_eq e.symm,
    hs_prod.tsum_prod' (fun s ↦ hs_prod.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2))]
  refine tsum_congr fun s ↦ ?_
  by_cases hs : s ∉ K
  · rw [Set.indicator_of_mem (s := {s : G | s ∉ K}) hs, toReal_mulConvPow_apply_eq_tsum_fin,
      ← tsum_mul_left]
    refine tsum_congr fun t ↦ ?_
    have hprod_iff : (List.ofFn (e.symm (s, t))).prod = 1 ↔ (List.ofFn t).prod = s⁻¹ := by
      change (List.ofFn (Fin.cons s t)).prod = 1 ↔ _
      have htail : (fun i : Fin n ↦ Fin.cons (α := fun _ ↦ G) s t i.succ) = t :=
        funext fun i ↦ Fin.cons_succ (α := fun _ ↦ G) s t i
      rw [List.ofFn_succ, List.prod_cons, Fin.cons_zero, htail]
      exact ⟨eq_inv_of_mul_eq_one_right, fun h ↦ by rw [h, mul_inv_cancel]⟩
    have hwt : ProbabilityTheory.prodWeight μ (e.symm (s, t)) =
        (μ s).toReal * ∏ i : Fin n, (μ (t i)).toReal := by
      rw [ProbabilityTheory.prodWeight_def, Fin.prod_univ_succ]; rfl
    by_cases hcond : (List.ofFn t).prod = s⁻¹
    · rw [Set.indicator_of_mem (s := {t | (List.ofFn t).prod = s⁻¹}) hcond,
        Set.indicator_of_mem (s := {w | (List.ofFn w).prod = 1 ∧ w 0 ∉ K})
          ⟨hprod_iff.mpr hcond, hs⟩, hwt]
    · rw [Set.indicator_of_notMem (s := {t | (List.ofFn t).prod = s⁻¹}) hcond,
        Set.indicator_of_notMem (s := {w | (List.ofFn w).prod = 1 ∧ w 0 ∉ K})
          (fun h ↦ hcond (hprod_iff.mp h.1)), mul_zero]
  · rw [Set.indicator_of_notMem (s := {s : G | s ∉ K}) hs]
    have hzero : (fun t : Fin n → G ↦
        Set.indicator {w : Fin (n + 1) → G | (List.ofFn w).prod = 1 ∧ w 0 ∉ K}
          (ProbabilityTheory.prodWeight μ) (e.symm (s, t))) = 0 :=
      funext fun t ↦ Set.indicator_of_notMem
        (s := {w | (List.ofFn w).prod = 1 ∧ w 0 ∉ K}) (fun h ↦ hs h.2) _
    rw [hzero]
    exact tsum_zero.symm

/-- Summability of the complement-tail convolution series
`s ↦ (μ s.1).toReal * (μ.mulConvPow n s.1⁻¹).toReal` outside any `K : Finset G`. -/
theorem summable_compl_mul_mulConvPow (μ : PMF G) (K : Finset G) (n : ℕ) :
    Summable (fun s : {s : G // s ∉ K} ↦ (μ s.1).toReal * (μ.mulConvPow n s.1⁻¹).toReal) := by
  have hs : Summable (fun s : G ↦ (μ s).toReal * (μ.mulConvPow n s⁻¹).toReal) :=
    (μ.summable_toReal_mulConv (μ.mulConvPow n) 1).congr fun _ ↦ by rw [mul_one]
  exact hs.comp_injective Subtype.val_injective

/-- **Cyclic-Symmetry Loop Tightness Inequality**: for any `μ : PMF G`, finite set `K : Finset G`,
`η > 0`, and `n : ℕ`,
`∑'_{s ∉ K} μ(s) μ^{* n}(s⁻¹) ≤ η μ^{* (n + 1)}(1) + (2 (∑'_{s ∉ K} μ(s)) ^ η) ^ (n + 1)`. -/
theorem tsum_compl_mul_mulConvPow_le (μ : PMF G) (K : Finset G) {η : ℝ} (hη : 0 < η) (n : ℕ) :
    ∑' s : {s : G // s ∉ K}, (μ s.1).toReal * (μ.mulConvPow n s.1⁻¹).toReal ≤
      η * (μ.mulConvPow (n + 1) 1).toReal +
        (2 * (∑' s : {s : G // s ∉ K}, (μ s.1).toReal) ^ η) ^ (n + 1) := by
  classical
  let N : ℕ := n + 1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos n)
  let α : ℝ := ∑' s : {s : G // s ∉ K}, (μ s.1).toReal
  have hα_nn : 0 ≤ α := tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg
  have hα_le1 : α ≤ 1 := by
    have hsplit := sum_add_tsum_compl_of_summable μ.summable_toReal K
    rw [tsum_toReal_eq_one] at hsplit
    linarith [Finset.sum_nonneg (s := K) fun s _ ↦ (ENNReal.toReal_nonneg : 0 ≤ (μ s).toReal)]
  let loopSet : Set (Fin N → G) := {w | (List.ofFn w).prod = 1}
  let Y : (Fin N → G) → ℕ := fun w ↦ (Finset.univ.filter fun j : Fin N ↦ w j ∉ K).card
  have hshift_eq (j : Fin N) :
      (∑' w : Fin N → G, Set.indicator {w | w ∈ loopSet ∧ w 0 ∉ K}
          (ProbabilityTheory.prodWeight μ) w) =
        ∑' w : Fin N → G, Set.indicator {w | w ∈ loopSet ∧ w j ∉ K}
          (ProbabilityTheory.prodWeight μ) w := by
    rw [← Equiv.tsum_eq (cycShiftEquiv j)]
    refine tsum_congr fun w ↦ ?_
    have hmem : cycShiftEquiv j w ∈ {w | w ∈ loopSet ∧ w 0 ∉ K} ↔
        w ∈ {w | w ∈ loopSet ∧ w j ∉ K} := by
      change (List.ofFn (cycShiftEquiv j w)).prod = 1 ∧ w (0 + j) ∉ K ↔
        (List.ofFn w).prod = 1 ∧ w j ∉ K
      rw [cycShiftEquiv_prod_eq_one_iff, zero_add]
    by_cases hw : w ∈ {w | w ∈ loopSet ∧ w j ∉ K}
    · rw [Set.indicator_of_mem (hmem.mpr hw), Set.indicator_of_mem hw, prodWeight_cycShiftEquiv]
    · rw [Set.indicator_of_notMem (mt hmem.mp hw), Set.indicator_of_notMem hw]
  have havg :
      (∑' w : Fin N → G, Set.indicator {w | w ∈ loopSet ∧ w 0 ∉ K}
          (ProbabilityTheory.prodWeight μ) w) =
        ∑' w : Fin N → G, Set.indicator loopSet
          (fun w ↦ ((Y w : ℝ) / (N : ℝ)) * ProbabilityTheory.prodWeight μ w) w := by
    have hsum_j :
        (N : ℝ) * (∑' w : Fin N → G, Set.indicator {w | w ∈ loopSet ∧ w 0 ∉ K}
            (ProbabilityTheory.prodWeight μ) w) =
          ∑' w : Fin N → G, Set.indicator loopSet
            (fun w ↦ (Y w : ℝ) * ProbabilityTheory.prodWeight μ w) w := by
      calc (N : ℝ) * _ = ∑ _j : Fin N, _ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ∑ j : Fin N, ∑' w : Fin N → G, Set.indicator {w | w ∈ loopSet ∧ w j ∉ K}
              (ProbabilityTheory.prodWeight μ) w := Finset.sum_congr rfl fun j _ ↦ hshift_eq j
        _ = ∑' w : Fin N → G, ∑ j : Fin N, Set.indicator {w | w ∈ loopSet ∧ w j ∉ K}
              (ProbabilityTheory.prodWeight μ) w :=
            (Summable.tsum_finsetSum fun j _ ↦
              (ProbabilityTheory.summable_prodWeight μ N).indicator _).symm
        _ = _ := tsum_congr fun w ↦ by
            by_cases hw : w ∈ loopSet
            · rw [Set.indicator_of_mem hw]
              have hterm (j : Fin N) :
                  Set.indicator {w | w ∈ loopSet ∧ w j ∉ K} (ProbabilityTheory.prodWeight μ) w =
                    if w j ∉ K then ProbabilityTheory.prodWeight μ w else 0 := by
                by_cases hj : w j ∉ K <;> simp [hw, hj]
              simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Y]
            · rw [Set.indicator_of_notMem hw]
              exact Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem
                (s := {w | w ∈ loopSet ∧ w j ∉ K}) (fun h ↦ hw h.1) _
    have hdiv := congrArg (fun x : ℝ ↦ (N : ℝ)⁻¹ * x) hsum_j
    rw [inv_mul_cancel_left₀ hN_pos.ne', ← tsum_mul_left] at hdiv
    rw [hdiv]
    refine tsum_congr fun w ↦ ?_
    by_cases hw : w ∈ loopSet
    · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw, div_eq_inv_mul]; ring
    · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw, mul_zero]
  have hY_le (w : Fin N → G) : (Y w : ℝ) / (N : ℝ) ≤ 1 :=
    (div_le_one hN_pos).mpr
      (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin N))
  have hpt (w : Fin N → G) :
      Set.indicator loopSet (fun w ↦ ((Y w : ℝ) / (N : ℝ)) * ProbabilityTheory.prodWeight μ w) w ≤
        η * Set.indicator loopSet (ProbabilityTheory.prodWeight μ) w +
          Set.indicator {w : Fin N → G | η * (N : ℝ) < (Y w : ℝ)}
            (ProbabilityTheory.prodWeight μ) w := by
    have hwt := ProbabilityTheory.prodWeight_nonneg μ w
    by_cases hw : w ∈ loopSet
    · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw]
      by_cases hY : η * (N : ℝ) < (Y w : ℝ)
      · rw [Set.indicator_of_mem (s := {w | η * (N : ℝ) < (Y w : ℝ)}) hY]
        nlinarith [hY_le w]
      · rw [Set.indicator_of_notMem (s := {w | η * (N : ℝ) < (Y w : ℝ)}) hY, add_zero]
        exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hN_pos).mpr (not_lt.mp hY)) hwt
    · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw, mul_zero, zero_add]
      exact Set.indicator_nonneg (fun _ _ ↦ ProbabilityTheory.prodWeight_nonneg μ _) w
  have hs_avg : Summable (Set.indicator loopSet
      (fun w ↦ ((Y w : ℝ) / (N : ℝ)) * ProbabilityTheory.prodWeight μ w)) :=
    Summable.of_nonneg_of_le (fun w ↦ Set.indicator_nonneg
      (fun w _ ↦ mul_nonneg (by positivity) (ProbabilityTheory.prodWeight_nonneg μ w)) w)
      (fun w ↦ by
        by_cases hw : w ∈ loopSet
        · rw [Set.indicator_of_mem hw]
          exact mul_le_of_le_one_left (ProbabilityTheory.prodWeight_nonneg μ w) (hY_le w)
        · rw [Set.indicator_of_notMem hw]; exact ProbabilityTheory.prodWeight_nonneg μ w)
      (ProbabilityTheory.summable_prodWeight μ N)
  have htsum_loop :
      (∑' w : Fin N → G, Set.indicator loopSet (ProbabilityTheory.prodWeight μ) w) =
        (μ.mulConvPow N 1).toReal := by
    rw [toReal_mulConvPow_apply_eq_tsum_fin]
    have hfun :
        ProbabilityTheory.prodWeight μ = fun s : Fin N → G ↦ ∏ i : Fin N, (μ (s i)).toReal :=
      funext fun s ↦ ProbabilityTheory.prodWeight_def μ s
    rw [hfun]
  let bigSets : Finset (Finset (Fin N)) :=
    Finset.univ.filter fun I : Finset (Fin N) ↦ η * (N : ℝ) < (I.card : ℝ)
  have htail_pt (w : Fin N → G) :
      Set.indicator {w : Fin N → G | η * (N : ℝ) < (Y w : ℝ)}
          (ProbabilityTheory.prodWeight μ) w ≤
        ∑ I ∈ bigSets, Set.indicator {w : Fin N → G | ∀ j ∈ I, w j ∉ K}
          (ProbabilityTheory.prodWeight μ) w := by
    by_cases hY : η * (N : ℝ) < (Y w : ℝ)
    · rw [Set.indicator_of_mem (s := {w | η * (N : ℝ) < (Y w : ℝ)}) hY]
      let Iw : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ w j ∉ K
      have hIw_mem : Iw ∈ bigSets := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hY⟩
      have hw_mem : w ∈ {w : Fin N → G | ∀ j ∈ Iw, w j ∉ K} := fun j hj ↦
        (Finset.mem_filter.mp hj).2
      calc ProbabilityTheory.prodWeight μ w
          = Set.indicator {w : Fin N → G | ∀ j ∈ Iw, w j ∉ K}
              (ProbabilityTheory.prodWeight μ) w := (Set.indicator_of_mem hw_mem _).symm
        _ ≤ ∑ I ∈ bigSets, Set.indicator {w : Fin N → G | ∀ j ∈ I, w j ∉ K}
              (ProbabilityTheory.prodWeight μ) w :=
            Finset.single_le_sum
              (f := fun I ↦ Set.indicator {w : Fin N → G | ∀ j ∈ I, w j ∉ K}
                (ProbabilityTheory.prodWeight μ) w)
              (fun _ _ ↦ Set.indicator_nonneg
                (fun _ _ ↦ ProbabilityTheory.prodWeight_nonneg μ _) _)
              hIw_mem
    · rw [Set.indicator_of_notMem (s := {w | η * (N : ℝ) < (Y w : ℝ)}) hY]
      exact Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg
        (fun _ _ ↦ ProbabilityTheory.prodWeight_nonneg μ _) _
  have htsum_subset (I : Finset (Fin N)) :
      (∑' w : Fin N → G, Set.indicator {w : Fin N → G | ∀ j ∈ I, w j ∉ K}
          (ProbabilityTheory.prodWeight μ) w) = α ^ I.card := by
    let f : Fin N → G → ℝ := fun i g ↦
      if i ∈ I then Set.indicator {x : G | x ∉ K} (fun x ↦ (μ x).toReal) g else (μ g).toReal
    have hf_nn (i : Fin N) (g : G) : 0 ≤ f i g := by
      dsimp only [f]; split_ifs
      · exact Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) g
      · exact ENNReal.toReal_nonneg
    have hf_sum (i : Fin N) : Summable (f i) := by
      dsimp only [f]; split_ifs
      · exact μ.summable_toReal.indicator _
      · exact μ.summable_toReal
    have hprod_eq (w : Fin N → G) :
        Set.indicator {w : Fin N → G | ∀ j ∈ I, w j ∉ K} (ProbabilityTheory.prodWeight μ) w =
          ∏ i : Fin N, f i (w i) := by
      by_cases hw : ∀ j ∈ I, w j ∉ K
      · rw [Set.indicator_of_mem (s := {w : Fin N → G | ∀ j ∈ I, w j ∉ K}) hw,
          ProbabilityTheory.prodWeight_def]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        dsimp only [f]; split_ifs with hi
        · exact (Set.indicator_of_mem (s := {x : G | x ∉ K}) (hw i hi)
            (fun x : G ↦ (μ x).toReal)).symm
        · rfl
      · rw [Set.indicator_of_notMem (s := {w : Fin N → G | ∀ j ∈ I, w j ∉ K})
          (f := ProbabilityTheory.prodWeight μ) hw]
        push Not at hw; rcases hw with ⟨j, hjI, hjK⟩
        exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [f, hjI, hjK])).symm
    simp_rw [hprod_eq]
    rw [(hasProd_tsum_fin f hf_nn hf_sum).2]
    have hcoord (i : Fin N) : (∑' g : G, f i g) = if i ∈ I then α else 1 := by
      dsimp only [f]; split_ifs
      · exact (tsum_subtype {x : G | x ∉ K} (fun x ↦ (μ x).toReal)).symm
      · exact μ.tsum_toReal_eq_one
    simp_rw [hcoord, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 1; simp
  have htail_le :
      (∑' w : Fin N → G, Set.indicator {w : Fin N → G | η * (N : ℝ) < (Y w : ℝ)}
          (ProbabilityTheory.prodWeight μ) w) ≤ (2 * α ^ η) ^ N := by
    calc _ ≤ ∑' w : Fin N → G, ∑ I ∈ bigSets, Set.indicator {w : Fin N → G | ∀ j ∈ I, w j ∉ K}
              (ProbabilityTheory.prodWeight μ) w :=
            Summable.tsum_le_tsum htail_pt ((ProbabilityTheory.summable_prodWeight μ N).indicator _)
              (summable_sum fun _ _ ↦ (ProbabilityTheory.summable_prodWeight μ N).indicator _)
      _ = ∑ I ∈ bigSets, α ^ I.card := by
            rw [Summable.tsum_finsetSum fun _ _ ↦
              (ProbabilityTheory.summable_prodWeight μ N).indicator _]
            exact Finset.sum_congr rfl fun I _ ↦ htsum_subset I
      _ ≤ ∑ _I ∈ bigSets, (α ^ η) ^ N := Finset.sum_le_sum fun I hI ↦ by
            have hlt : η * (N : ℝ) < (I.card : ℝ) := (Finset.mem_filter.mp hI).2
            by_cases hα0 : α = 0
            · have hpos : 0 < I.card := by exact_mod_cast lt_trans (mul_pos hη hN_pos) hlt
              rw [hα0, zero_pow hpos.ne', Real.zero_rpow hη.ne', zero_pow (Nat.succ_ne_zero n)]
            · calc α ^ I.card = α ^ (I.card : ℝ) := (Real.rpow_natCast α I.card).symm
                _ ≤ α ^ (η * (N : ℝ)) := Real.rpow_le_rpow_of_exponent_ge
                      (lt_of_le_of_ne hα_nn (Ne.symm hα0)) hα_le1 hlt.le
                _ = (α ^ η) ^ N := by rw [Real.rpow_mul hα_nn, Real.rpow_natCast]
      _ ≤ ∑ _I : Finset (Fin N), (α ^ η) ^ N :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ pow_nonneg (Real.rpow_nonneg hα_nn _) N
      _ = (2 * α ^ η) ^ N := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
              nsmul_eq_mul]; push_cast; rw [← mul_pow]
  calc (∑' s : {s : G // s ∉ K}, (μ s.1).toReal * (μ.mulConvPow n s.1⁻¹).toReal)
      = ∑' w : Fin N → G, Set.indicator loopSet
          (fun w ↦ ((Y w : ℝ) / (N : ℝ)) * ProbabilityTheory.prodWeight μ w) w :=
        (tsum_compl_loop_eq_tsum_fin μ K n).trans havg
    _ ≤ ∑' w : Fin N → G, (η * Set.indicator loopSet (ProbabilityTheory.prodWeight μ) w +
          Set.indicator {w : Fin N → G | η * (N : ℝ) < (Y w : ℝ)}
            (ProbabilityTheory.prodWeight μ) w) :=
        Summable.tsum_le_tsum hpt hs_avg
          ((((ProbabilityTheory.summable_prodWeight μ N).indicator _).mul_left η).add
            ((ProbabilityTheory.summable_prodWeight μ N).indicator _))
    _ = η * (μ.mulConvPow N 1).toReal +
          ∑' w : Fin N → G, Set.indicator {w : Fin N → G | η * (N : ℝ) < (Y w : ℝ)}
            (ProbabilityTheory.prodWeight μ) w := by
        rw [(((ProbabilityTheory.summable_prodWeight μ N).indicator _).mul_left η).tsum_add
          ((ProbabilityTheory.summable_prodWeight μ N).indicator _), tsum_mul_left, htsum_loop]
    _ ≤ η * (μ.mulConvPow N 1).toReal + (2 * α ^ η) ^ N := by gcongr

end CyclicLoopTightness

/-! ### 3. Gerl's Conditional Ratio Limit Theorem -/

section GerlConditionalRatioLimit

private lemma tendsto_finset_sum_nhds {ι α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {l : Filter α} (s : Finset ι) {f : ι → α → β} {a : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun y ↦ ∑ i ∈ s, f i y) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma exists_finset_tsum_compl_lt {α : Type*} (μ : PMF α) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : Finset α, ∑' s : {s : α // s ∉ K}, (μ s.1).toReal < δ := by
  have hev : ∀ᶠ K : Finset α in atTop, 1 - δ < ∑ s ∈ K, (μ s).toReal :=
    μ.hasSum_toReal.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨K, hK⟩ := hev.exists
  refine ⟨K, ?_⟩
  have hsplit := sum_add_tsum_compl_of_summable μ.summable_toReal K
  rw [tsum_toReal_eq_one] at hsplit
  linarith

variable {G : Type*} [Group G]

/-- Any pointwise subsequential limit `f` of `g ↦ (μ.mulConvPow n g).toReal /
(μ.mulConvPow n 1).toReal` along a strictly increasing sequence satisfies the left-convolution
`λ`-harmonic equation `HasSum (fun s ↦ (μ s).toReal * f (s⁻¹ * g)) (μ.spectralRadius * f g)` at
every `g : G`. -/
theorem hasSum_of_tendsto_mulConvPow_div_returnProb {μ : PMF G} (hμ : μ.IsNonDegenerate)
    (hap : μ.IsAperiodic) {u : ℕ → ℕ} (hu : StrictMono u) {f : G → ℝ}
    (hf : ∀ g : G, Tendsto (fun j : ℕ ↦ (μ.mulConvPow (u j) g).toReal /
        (μ.mulConvPow (u j) 1).toReal) atTop (𝓝 (f g)))
    (g : G) :
    HasSum (fun s : G ↦ (μ s).toReal * f (s⁻¹ * g)) (μ.spectralRadius * f g) := by
  have hlam_pos : 0 < μ.spectralRadius := spectralRadius_pos_of_isNonDegenerate hμ
  have hlam_le1 : μ.spectralRadius ≤ 1 := μ.spectralRadius_le_one
  have hf_nn (y : G) : 0 ≤ f y :=
    ge_of_tendsto' (hf y) fun _ ↦ div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hu_top : Tendsto u atTop atTop := hu.tendsto_atTop
  have hlhs_tend : Tendsto (fun j : ℕ ↦ (μ.mulConvPow (u j + 1) g).toReal /
      (μ.mulConvPow (u j) 1).toReal) atTop (𝓝 (μ.spectralRadius * f g)) := by
    have hmul := ((tendsto_mulConvPow_succ_div_of_isAperiodic hμ hap g).comp hu_top).mul (hf g)
    refine hmul.congr' ?_
    filter_upwards [hu_top.eventually (eventually_pos_mulConvPow_of_isAperiodic hμ hap g)]
      with j hj
    exact div_mul_div_cancel₀ hj.ne'
  have hfin_le (K : Finset G) :
      ∑ s ∈ K, (μ s).toReal * f (s⁻¹ * g) ≤ μ.spectralRadius * f g := by
    have hK_tend : Tendsto (fun j : ℕ ↦ ∑ s ∈ K, (μ s).toReal *
        ((μ.mulConvPow (u j) (s⁻¹ * g)).toReal / (μ.mulConvPow (u j) 1).toReal))
        atTop (𝓝 (∑ s ∈ K, (μ s).toReal * f (s⁻¹ * g))) :=
      tendsto_finset_sum_nhds K fun s _ ↦ (hf (s⁻¹ * g)).const_mul _
    refine le_of_tendsto_of_tendsto hK_tend hlhs_tend ?_
    filter_upwards [hu_top.eventually (eventually_pos_mulConvPow_of_isAperiodic hμ hap 1)]
      with j hj
    have hterm : ∑ s ∈ K, (μ s).toReal *
        ((μ.mulConvPow (u j) (s⁻¹ * g)).toReal / (μ.mulConvPow (u j) 1).toReal) =
        (∑ s ∈ K, (μ s).toReal * (μ.mulConvPow (u j) (s⁻¹ * g)).toReal) /
          (μ.mulConvPow (u j) 1).toReal := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun s _ ↦ (mul_div_assoc _ _ _).symm
    rw [hterm, toReal_mulConvPow_succ_left]
    exact div_le_div_of_nonneg_right
      ((μ.summable_toReal_mulConv (μ.mulConvPow (u j)) g).sum_le_tsum K
        fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hj.le
  have hsum : Summable (fun s : G ↦ (μ s).toReal * f (s⁻¹ * g)) :=
    summable_of_sum_le (fun s ↦ mul_nonneg ENNReal.toReal_nonneg (hf_nn _)) hfin_le
  have hle_rhs : (∑' s : G, (μ s).toReal * f (s⁻¹ * g)) ≤ μ.spectralRadius * f g :=
    le_of_tendsto' hsum.hasSum hfin_le
  have hge_rhs : μ.spectralRadius * f g ≤ ∑' s : G, (μ s).toReal * f (s⁻¹ * g) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨k, _, hcg⟩ := hμ.exists_pos_toReal_mulConvPow g⁻¹
    set c : ℝ := (μ.mulConvPow k g⁻¹).toReal
    set η : ℝ := ε * c / 4
    have hη_pos : 0 < η := by positivity
    have hδ_pos : 0 < (μ.spectralRadius / 4) ^ (η⁻¹) := Real.rpow_pos_of_pos (by positivity) _
    obtain ⟨K, hK⟩ := exists_finset_tsum_compl_lt μ hδ_pos
    set αK : ℝ := ∑' s : {s : G // s ∉ K}, (μ s.1).toReal
    have hαK_nn : 0 ≤ αK := tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg
    have h2α_lt : 2 * αK ^ η < μ.spectralRadius / 2 := by
      have hpow : αK ^ η < ((μ.spectralRadius / 4) ^ (η⁻¹)) ^ η :=
        Real.rpow_lt_rpow hαK_nn hK hη_pos
      rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hη_pos.ne', Real.rpow_one] at hpow
      linarith
    have hratio_add := tendsto_mulConvPow_add_div_of_isAperiodic hμ hap 1 (k + 1)
    have hev_add : ∀ᶠ m : ℕ in atTop,
        (μ.mulConvPow (m + (k + 1)) 1).toReal / (μ.mulConvPow m 1).toReal < 2 :=
      hratio_add.eventually
        (Iio_mem_nhds (lt_of_le_of_lt (pow_le_one₀ hlam_pos.le hlam_le1) one_lt_two))
    have hev_ret_lb : ∀ᶠ m : ℕ in atTop,
        (3 * μ.spectralRadius / 4) ^ m < (μ.mulConvPow m 1).toReal := by
      have hlt : 3 * μ.spectralRadius / 4 < μ.spectralRadius := by linarith
      filter_upwards [(tendsto_returnProb_rpow_inv_of_isAperiodic hap).eventually
        (Ioi_mem_nhds hlt), eventually_ge_atTop 1] with m hm hm1
      have hpow := pow_lt_pow_left₀ hm (by positivity) (by omega : m ≠ 0)
      have hcancel : (((μ.mulConvPow m 1).toReal) ^ ((m : ℝ)⁻¹)) ^ m =
          (μ.mulConvPow m 1).toReal := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
      exact hcancel ▸ hpow
    have hgeom : Tendsto (fun m : ℕ ↦ c⁻¹ * ((μ.spectralRadius / 2) ^ (k + 1) *
        ((2 : ℝ) / 3) ^ m)) atTop (𝓝 0) := by
      have h0 :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ) / 3) (by norm_num) (by norm_num)
      simpa using (h0.const_mul ((μ.spectralRadius / 2) ^ (k + 1))).const_mul c⁻¹
    have hev_tail : ∀ᶠ m : ℕ in atTop,
        (∑' s : {s : G // s ∉ K}, (μ s.1).toReal * (μ.mulConvPow m (s.1⁻¹ * g)).toReal) /
          (μ.mulConvPow m 1).toReal ≤ ε := by
      filter_upwards [hev_add, hev_ret_lb, hgeom.eventually (Iio_mem_nhds (half_pos hε)),
        eventually_pos_mulConvPow_of_isAperiodic hμ hap 1] with m hadd hlb hgeo hm1
      have hstep1 : (∑' s : {s : G // s ∉ K}, (μ s.1).toReal *
          (μ.mulConvPow m (s.1⁻¹ * g)).toReal) * c ≤
          ∑' s : {s : G // s ∉ K}, (μ s.1).toReal * (μ.mulConvPow (m + k) s.1⁻¹).toReal := by
        rw [← tsum_mul_right]
        have hs_sub : Summable (fun s : {s : G // s ∉ K} ↦
            (μ s.1).toReal * (μ.mulConvPow m (s.1⁻¹ * g)).toReal) :=
          (μ.summable_toReal_mulConv (μ.mulConvPow m) g).comp_injective Subtype.val_injective
        refine Summable.tsum_le_tsum (fun s ↦ ?_)
          (hs_sub.mul_right c)
          (μ.summable_compl_mul_mulConvPow K (m + k))
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        simpa [mul_assoc] using μ.toReal_mul_le_mulConvPow_add m k (s.1⁻¹ * g) g⁻¹
      have htight := hstep1.trans (tsum_compl_mul_mulConvPow_le μ K hη_pos (m + k))
      have hdiv_c :
          (∑' s : {s : G // s ∉ K}, (μ s.1).toReal * (μ.mulConvPow m (s.1⁻¹ * g)).toReal) /
            (μ.mulConvPow m 1).toReal ≤
          c⁻¹ * η * ((μ.mulConvPow (m + (k + 1)) 1).toReal / (μ.mulConvPow m 1).toReal) +
            c⁻¹ * ((2 * αK ^ η) ^ (m + k + 1) / (μ.mulConvPow m 1).toReal) := by
        rw [mul_comm] at htight
        have h1 := (le_inv_mul_iff₀ hcg).mpr htight
        have h2 := div_le_div_of_nonneg_right h1 hm1.le
        refine h2.trans_eq ?_; rw [show m + k + 1 = m + (k + 1) by omega]; ring
      have hterm1 :
          c⁻¹ * η * ((μ.mulConvPow (m + (k + 1)) 1).toReal / (μ.mulConvPow m 1).toReal) ≤
            ε / 2 := by
        have hce : c⁻¹ * η = ε / 4 := by dsimp only [η]; field_simp
        rw [hce]; nlinarith
      have hterm2 : c⁻¹ * ((2 * αK ^ η) ^ (m + k + 1) / (μ.mulConvPow m 1).toReal) ≤ ε / 2 := by
        have hpow_le : (2 * αK ^ η) ^ (m + k + 1) ≤ (μ.spectralRadius / 2) ^ (m + k + 1) :=
          pow_le_pow_left₀ (by positivity) h2α_lt.le _
        have hq_le : (2 * αK ^ η) ^ (m + k + 1) / (μ.mulConvPow m 1).toReal ≤
            (μ.spectralRadius / 2) ^ (k + 1) * ((2 : ℝ) / 3) ^ m := by
          calc (2 * αK ^ η) ^ (m + k + 1) / (μ.mulConvPow m 1).toReal
              ≤ (μ.spectralRadius / 2) ^ (m + k + 1) / (3 * μ.spectralRadius / 4) ^ m :=
                (div_le_div_of_nonneg_right hpow_le hm1.le).trans
                  (div_le_div_of_nonneg_left (by positivity) (pow_pos (by positivity) m) hlb.le)
            _ = (μ.spectralRadius / 2) ^ (k + 1) *
                  ((μ.spectralRadius / 2) / (3 * μ.spectralRadius / 4)) ^ m := by
                rw [show m + k + 1 = (k + 1) + m by omega, pow_add, mul_div_assoc, ← div_pow]
            _ = (μ.spectralRadius / 2) ^ (k + 1) * ((2 : ℝ) / 3) ^ m := by
                congr 2; field_simp; ring
        exact (mul_le_mul_of_nonneg_left hq_le (inv_nonneg.mpr hcg.le)).trans hgeo.le
      linarith
    have hK_tend : Tendsto (fun j : ℕ ↦ (∑ s ∈ K, (μ s).toReal *
        ((μ.mulConvPow (u j) (s⁻¹ * g)).toReal / (μ.mulConvPow (u j) 1).toReal)) + ε)
        atTop (𝓝 ((∑ s ∈ K, (μ s).toReal * f (s⁻¹ * g)) + ε)) :=
      (tendsto_finset_sum_nhds K fun s _ ↦ (hf (s⁻¹ * g)).const_mul _).add_const ε
    have hle_K : μ.spectralRadius * f g ≤ (∑ s ∈ K, (μ s).toReal * f (s⁻¹ * g)) + ε := by
      refine le_of_tendsto_of_tendsto hlhs_tend hK_tend ?_
      filter_upwards [hu_top.eventually hev_tail,
        hu_top.eventually (eventually_pos_mulConvPow_of_isAperiodic hμ hap 1)] with j htail _
      have hsplit := sum_add_tsum_compl_of_summable
        (μ.summable_toReal_mulConv (μ.mulConvPow (u j)) g) K
      rw [← toReal_mulConv_apply, ← mulConvPow_succ_left] at hsplit
      have hdiv_eq : (μ.mulConvPow (u j + 1) g).toReal / (μ.mulConvPow (u j) 1).toReal =
          (∑ s ∈ K, (μ s).toReal *
            ((μ.mulConvPow (u j) (s⁻¹ * g)).toReal / (μ.mulConvPow (u j) 1).toReal)) +
          (∑' s : {s : G // s ∉ K}, (μ s.1).toReal * (μ.mulConvPow (u j) (s.1⁻¹ * g)).toReal) /
            (μ.mulConvPow (u j) 1).toReal := by
        rw [← hsplit, add_div, Finset.sum_div]
        congr 1; exact Finset.sum_congr rfl fun s _ ↦ mul_div_assoc _ _ _
      rw [hdiv_eq]; linarith
    exact hle_K.trans (add_le_add_left
      (hsum.sum_le_tsum K fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (hf_nn _)) ε)
  exact (le_antisymm hle_rhs hge_rhs) ▸ hsum.hasSum

/-- Every strictly increasing sequence of step times admits a further subsequence along which
`g ↦ (μ.mulConvPow n g).toReal / (μ.mulConvPow n 1).toReal` converges pointwise on `G` to a
nonnegative, normalized (`f 1 = 1`), `μ.spectralRadius`-harmonic function `f`. -/
theorem exists_subseq_tendsto_mulConvPow_div_returnProb_harmonic {μ : PMF G}
    (hμ : μ.IsNonDegenerate) (hap : μ.IsAperiodic) {u : ℕ → ℕ} (hu : StrictMono u) :
    ∃ (v : ℕ → ℕ) (f : G → ℝ), StrictMono v ∧
      (∀ g : G, Tendsto (fun j : ℕ ↦ (μ.mulConvPow (u (v j)) g).toReal /
        (μ.mulConvPow (u (v j)) 1).toReal) atTop (𝓝 (f g))) ∧
      (∀ g : G, 0 ≤ f g) ∧ f 1 = 1 ∧
      ∀ g : G, HasSum (fun s : G ↦ (μ s).toReal * f (s⁻¹ * g)) (μ.spectralRadius * f g) := by
  have : Countable G := hμ.countable
  have hbd : ∀ g : G, ∃ M : ℝ, ∀ n : ℕ,
      (μ.mulConvPow n g).toReal / (μ.mulConvPow n 1).toReal ≤ M := fun g ↦ by
    obtain ⟨k, _, hc⟩ := hμ.exists_pos_toReal_mulConvPow g⁻¹
    set c : ℝ := (μ.mulConvPow k g⁻¹).toReal
    have hadd := tendsto_mulConvPow_add_div_of_isAperiodic hμ hap 1 k
    have hev : ∀ᶠ n : ℕ in atTop,
        (μ.mulConvPow n g).toReal / (μ.mulConvPow n 1).toReal ≤ 2 * c⁻¹ := by
      filter_upwards [hadd.eventually (Iio_mem_nhds
        (lt_of_le_of_lt (pow_le_one₀ (spectralRadius_pos_of_isNonDegenerate hμ).le
          μ.spectralRadius_le_one) one_lt_two)),
        eventually_pos_mulConvPow_of_isAperiodic hμ hap 1] with n hn h1
      have hmul : (μ.mulConvPow n g).toReal * c ≤ (μ.mulConvPow (n + k) 1).toReal := by
        simpa [mul_inv_cancel] using μ.toReal_mul_le_mulConvPow_add n k g g⁻¹
      have hdiv : (μ.mulConvPow n g).toReal / (μ.mulConvPow n 1).toReal ≤
          c⁻¹ * ((μ.mulConvPow (n + k) 1).toReal / (μ.mulConvPow n 1).toReal) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right
          ((le_inv_mul_iff₀ hc).mpr (by rw [mul_comm]; exact hmul)) h1.le
      nlinarith [inv_pos.mpr hc]
    rcases eventually_atTop.mp hev with ⟨N, hN⟩
    refine ⟨max (2 * c⁻¹) (∑ i ∈ Finset.range N,
      (μ.mulConvPow i g).toReal / (μ.mulConvPow i 1).toReal), fun n ↦ ?_⟩
    by_cases hn : N ≤ n
    · exact (hN n hn).trans (le_max_left _ _)
    · exact (Finset.single_le_sum
        (f := fun i ↦ (μ.mulConvPow i g).toReal / (μ.mulConvPow i 1).toReal)
        (fun i _ ↦ div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (Finset.mem_range.mpr (not_le.mp hn))).trans (le_max_right _ _)
  choose M hM using hbd
  have hK : IsSeqCompact (Set.pi Set.univ fun g : G ↦ Set.Icc (0 : ℝ) (M g)) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).isSeqCompact
  let x : ℕ → (G → ℝ) := fun j g ↦ (μ.mulConvPow (u j) g).toReal / (μ.mulConvPow (u j) 1).toReal
  have hx_mem (j : ℕ) : x j ∈ Set.pi Set.univ fun g : G ↦ Set.Icc (0 : ℝ) (M g) := fun g _ ↦
    ⟨div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg, hM g (u j)⟩
  obtain ⟨f, _, v, hv_mono, hv_tend⟩ := hK hx_mem
  have hv_pt : ∀ g : G, Tendsto (fun j : ℕ ↦ (μ.mulConvPow (u (v j)) g).toReal /
      (μ.mulConvPow (u (v j)) 1).toReal) atTop (𝓝 (f g)) := tendsto_pi_nhds.mp hv_tend
  have hf_one : f 1 = 1 := by
    have h1 : Tendsto (fun j : ℕ ↦ (μ.mulConvPow (u (v j)) 1).toReal /
        (μ.mulConvPow (u (v j)) 1).toReal) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(hu.comp hv_mono).tendsto_atTop.eventually
        (eventually_pos_mulConvPow_of_isAperiodic hμ hap 1)] with j hj
      exact (div_self hj.ne').symm
    exact tendsto_nhds_unique (hv_pt 1) h1
  exact ⟨v, f, hv_mono, hv_pt,
    fun g ↦ ge_of_tendsto' (hv_pt g) fun _ ↦
      div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    hf_one, hasSum_of_tendsto_mulConvPow_div_returnProb hμ hap (hu.comp hv_mono) hv_pt⟩

/-- **Gerl's Conditional Ratio Limit Theorem** (Gerl 1978): if `μ : PMF G` is non-degenerate and
aperiodic, every pointwise subsequential limit of `g ↦ (μ.mulConvPow n g).toReal /
(μ.mulConvPow n 1).toReal` belongs to `F`, and `h : G → ℝ` is the unique nonnegative, normalized
(`f 1 = 1`), `μ.spectralRadius`-harmonic function in `F`, then
`(μ.mulConvPow n g).toReal / (μ.mulConvPow n 1).toReal → h g` for every `g : G`. -/
theorem tendsto_mulConvPow_div_returnProb_of_unique_harmonic {μ : PMF G}
    (hμ : μ.IsNonDegenerate) (hap : μ.IsAperiodic)
    (F : Set (G → ℝ))
    (hF_subseq : ∀ (n : ℕ → ℕ) (f : G → ℝ), StrictMono n →
      (∀ g, Tendsto (fun j ↦ (μ.mulConvPow (n j) g).toReal / (μ.mulConvPow (n j) 1).toReal)
        atTop (𝓝 (f g))) → f ∈ F)
    {h : G → ℝ}
    (hh_uniq : ∀ f ∈ F, (∀ g, 0 ≤ f g) → f 1 = 1 →
      (∀ g, HasSum (fun s : G ↦ (μ s).toReal * f (s⁻¹ * g)) (μ.spectralRadius * f g)) → f = h)
    (g : G) :
    Tendsto (fun n : ℕ ↦ (μ.mulConvPow n g).toReal / (μ.mulConvPow n 1).toReal)
      atTop (𝓝 (h g)) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  rcases hnot with ⟨ε, hε, hfreq_raw⟩
  have hfreq : ∃ᶠ n : ℕ in atTop,
      ε ≤ dist ((μ.mulConvPow n g).toReal / (μ.mulConvPow n 1).toReal) (h g) :=
    frequently_atTop.mpr hfreq_raw
  obtain ⟨u, hu_mono, hu_far⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨v, f, hv_mono, hf_tend, hf_nn, hf_one, hf_harm⟩ :=
    exists_subseq_tendsto_mulConvPow_div_returnProb_harmonic hμ hap hu_mono
  have hf_eq : f = h :=
    hh_uniq f (hF_subseq (u ∘ v) f (hu_mono.comp hv_mono) hf_tend) hf_nn hf_one hf_harm
  have hev_close : ∀ᶠ j : ℕ in atTop,
      dist ((μ.mulConvPow (u (v j)) g).toReal / (μ.mulConvPow (u (v j)) 1).toReal) (h g) < ε := by
    rw [← hf_eq]
    exact (hf_tend g).eventually (Metric.ball_mem_nhds (f g) hε)
  obtain ⟨j, hj⟩ := hev_close.exists
  exact (not_le_of_gt hj) (hu_far (v j))

/-- Unconditional corollary of `tendsto_mulConvPow_div_returnProb_of_unique_harmonic` when `h` is
the unique nonnegative normalized left-convolution `μ.spectralRadius`-harmonic function on `G`. -/
theorem tendsto_mulConvPow_div_returnProb_of_unique_all_harmonic {μ : PMF G}
    (hμ : μ.IsNonDegenerate) (hap : μ.IsAperiodic) {h : G → ℝ}
    (hh_uniq : ∀ f : G → ℝ, (∀ g, 0 ≤ f g) → f 1 = 1 →
      (∀ g, HasSum (fun s : G ↦ (μ s).toReal * f (s⁻¹ * g)) (μ.spectralRadius * f g)) → f = h)
    (g : G) :
    Tendsto (fun n : ℕ ↦ (μ.mulConvPow n g).toReal / (μ.mulConvPow n 1).toReal)
      atTop (𝓝 (h g)) :=
  tendsto_mulConvPow_div_returnProb_of_unique_harmonic hμ hap Set.univ
    (fun _ _ _ _ ↦ Set.mem_univ _) (fun f _ ↦ hh_uniq f) g

end GerlConditionalRatioLimit

/-! ### 4. Finite-Group Ergodic Ratio Corollary and `[Nontrivial]` Witnesses -/

section Witnesses

/-- On any finite group `G`, every non-degenerate aperiodic random walk `μ : PMF G` satisfies
`(μ.mulConvPow n g).toReal / (μ.mulConvPow n 1).toReal → 1` for every `g : G`, obtained from
`tendsto_mulConvPow_div_returnProb_of_unique_all_harmonic` via the finite maximum principle. -/
theorem tendsto_mulConvPow_div_returnProb_of_finite {G : Type*} [Group G] [Finite G]
    {μ : PMF G} (hμ : μ.IsNonDegenerate) (hap : μ.IsAperiodic) (g : G) :
    Tendsto (fun n : ℕ ↦ (μ.mulConvPow n g).toReal / (μ.mulConvPow n 1).toReal)
      atTop (𝓝 (1 : ℝ)) := by
  cases nonempty_fintype G
  refine tendsto_mulConvPow_div_returnProb_of_unique_all_harmonic hμ hap
    (h := fun _ ↦ (1 : ℝ)) (fun f hf_nn hf_one hf_harm ↦ ?_) g
  have hsum_eq (x : G) : (∑ s : G, (μ s).toReal * f (s⁻¹ * x)) = μ.spectralRadius * f x :=
    (hasSum_fintype _).unique (hf_harm x)
  have htot : (∑ x : G, f x) = μ.spectralRadius * ∑ x : G, f x := by
    calc ∑ x : G, f x
        = ∑ x : G, (∑ s : G, (μ s).toReal) * f x := by
            have h1 : (∑ s : G, (μ s).toReal) = 1 :=
              (hasSum_fintype _).unique μ.hasSum_toReal
            simp_rw [h1, one_mul]
      _ = ∑ s : G, (μ s).toReal * ∑ x : G, f (s⁻¹ * x) := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [← Finset.mul_sum]
            congr 1
            exact (Fintype.sum_equiv (Equiv.mulLeft s⁻¹)
              (fun x ↦ f (s⁻¹ * x)) f fun _ ↦ rfl).symm
      _ = ∑ x : G, ∑ s : G, (μ s).toReal * f (s⁻¹ * x) := by
            simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ = μ.spectralRadius * ∑ x : G, f x := by
            simp_rw [hsum_eq, ← Finset.mul_sum]
  have hsum_pos : 0 < ∑ x : G, f x :=
    lt_of_lt_of_le (by rw [hf_one]; exact zero_lt_one)
      (Finset.single_le_sum (fun x _ ↦ hf_nn x) (Finset.mem_univ (1 : G)))
  have hlam1 : μ.spectralRadius = 1 := by nlinarith
  obtain ⟨x₀, _, hx₀_max⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hstep_max : ∀ x : G, f x = f x₀ → ∀ s ∈ μ.support, f (s⁻¹ * x) = f x₀ := by
    intro x hx s hs
    have hs_pos : 0 < (μ s).toReal := (μ.toReal_apply_pos_iff s).mpr hs
    by_contra hne
    have hlt : f (s⁻¹ * x) < f x₀ := lt_of_le_of_ne (hx₀_max _ (Finset.mem_univ _)) hne
    have hstrict : ∑ t : G, (μ t).toReal * f (t⁻¹ * x) <
        ∑ t : G, (μ t).toReal * f x₀ := by
      refine Finset.sum_lt_sum
        (fun t _ ↦ mul_le_mul_of_nonneg_left (hx₀_max _ (Finset.mem_univ _))
          ENNReal.toReal_nonneg)
        ⟨s, Finset.mem_univ s, mul_lt_mul_of_pos_left hlt hs_pos⟩
    have hrhs : (∑ t : G, (μ t).toReal * f x₀) = f x₀ := by
      rw [← Finset.sum_mul, (hasSum_fintype _).unique μ.hasSum_toReal, one_mul]
    rw [hsum_eq x, hlam1, one_mul, hx, hrhs] at hstrict
    exact lt_irrefl _ hstrict
  have hall_max : ∀ y : G, ∀ x : G, f x = f x₀ → f (y * x) = f x₀ := by
    intro y
    have hy : y⁻¹ ∈ Subsemigroup.closure μ.support := by
      rw [isNonDegenerate_iff.mp hμ]; trivial
    suffices h : ∀ z ∈ Subsemigroup.closure μ.support, ∀ x : G, f x = f x₀ → f (z⁻¹ * x) = f x₀ by
      intro x hx
      simpa using h y⁻¹ hy x hx
    intro z hz
    induction hz using Subsemigroup.closure_induction with
    | mem s hs => exact fun x hx ↦ hstep_max x hx s hs
    | mul a b _ _ iha ihb =>
      intro x hx
      rw [mul_inv_rev, mul_assoc]
      exact ihb (a⁻¹ * x) (iha x hx)
  have hf1_eq : f 1 = f x₀ := by simpa using hall_max x₀⁻¹ x₀ rfl
  funext y
  calc f y = f ((y * x₀⁻¹) * x₀) := by rw [inv_mul_cancel_right]
    _ = f x₀ := hall_max (y * x₀⁻¹) x₀ rfl
    _ = 1 := by linarith

/-- Biased aperiodic walk on `[Nontrivial]` `Multiplicative (ZMod 3)` placing mass `2 / 3` at `1`
and `1 / 3` at `Multiplicative.ofAdd 1`. -/
def zmodThreeBiasedWalk : PMF (Multiplicative (ZMod 3)) :=
  ⟨fun x ↦ if x = 1 then (2 / 3 : ℝ≥0∞)
      else if x = Multiplicative.ofAdd (1 : ZMod 3) then (1 / 3 : ℝ≥0∞) else 0, by
    let w : Multiplicative (ZMod 3) → ℝ≥0∞ := fun x ↦
      if x = 1 then (2 / 3 : ℝ≥0∞)
      else if x = Multiplicative.ofAdd (1 : ZMod 3) then (1 / 3 : ℝ≥0∞) else 0
    have hne : (Multiplicative.ofAdd (1 : ZMod 3)) ≠ 1 := by decide
    have hsum : (∑ x : Multiplicative (ZMod 3), w x) = 1 := by
      have huniv : (Finset.univ : Finset (Multiplicative (ZMod 3))) =
          {1, Multiplicative.ofAdd (1 : ZMod 3), Multiplicative.ofAdd (2 : ZMod 3)} := by decide
      have h12 : (1 : Multiplicative (ZMod 3)) ≠ Multiplicative.ofAdd (2 : ZMod 3) := by decide
      have h22 : Multiplicative.ofAdd (1 : ZMod 3) ≠ Multiplicative.ofAdd (2 : ZMod 3) := by
        decide
      rw [huniv, Finset.sum_insert (by simp [hne.symm, h12]),
        Finset.sum_insert (by simp [h22]), Finset.sum_singleton]
      dsimp only [w]
      simp only [↓reduceIte, hne, h12.symm, h22.symm]
      rw [add_zero, ← ENNReal.add_div, show (2 : ℝ≥0∞) + 1 = 3 by norm_num]
      exact ENNReal.div_self (by norm_num) (by norm_num)
    have hf := hasSum_fintype w
    rwa [hsum] at hf⟩

/-- `zmodThreeBiasedWalk` is non-degenerate on `[Nontrivial]` `Multiplicative (ZMod 3)`. -/
theorem isNonDegenerate_zmodThreeBiasedWalk : zmodThreeBiasedWalk.IsNonDegenerate := by
  rw [isNonDegenerate_iff, eq_top_iff]
  intro x _
  let g : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1
  have hg_mem : g ∈ zmodThreeBiasedWalk.support := by
    rw [PMF.mem_support_iff]
    have hne : g ≠ 1 := by decide
    change (if g = 1 then (2 / 3 : ℝ≥0∞) else if g = g then (1 / 3 : ℝ≥0∞) else 0) ≠ 0
    simp [hne]
  have hg1 : g ∈ Subsemigroup.closure zmodThreeBiasedWalk.support :=
    Subsemigroup.subset_closure hg_mem
  have hg2 : g * g ∈ Subsemigroup.closure zmodThreeBiasedWalk.support := mul_mem hg1 hg1
  have hg3 : g * g * g ∈ Subsemigroup.closure zmodThreeBiasedWalk.support := mul_mem hg2 hg1
  have hcases : ∀ y : Multiplicative (ZMod 3),
      y = Multiplicative.ofAdd 1 ∨
        y = Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 ∨
        y = Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 := by
    decide
  rcases hcases x with rfl | rfl | rfl
  · exact hg1
  · exact hg2
  · exact hg3

/-- `zmodThreeBiasedWalk` is aperiodic on `Multiplicative (ZMod 3)`. -/
theorem isAperiodic_zmodThreeBiasedWalk : zmodThreeBiasedWalk.IsAperiodic := by
  rw [isAperiodic_iff_toReal]
  have h1 : 0 < (zmodThreeBiasedWalk 1).toReal := by
    change 0 < ((2 / 3 : ℝ≥0∞)).toReal
    exact ENNReal.toReal_pos (ENNReal.div_ne_zero.mpr ⟨by norm_num, by norm_num⟩)
      (ENNReal.div_ne_top (by norm_num) (by norm_num))
  refine ⟨1, le_rfl, fun n hn ↦ ?_⟩
  induction n, hn using Nat.le_induction with
  | base => rwa [mulConvPow_one]
  | succ k _ ih =>
    have hmul := zmodThreeBiasedWalk.toReal_mul_le_mulConvPow_add k 1 1 1
    rw [mulConvPow_one, mul_one] at hmul
    exact lt_of_lt_of_le (mul_pos ih h1) hmul

/-- Concrete `[Nontrivial]` non-symmetric witness for Gerl's ratio limit theorem on
`Multiplicative (ZMod 3)`. -/
theorem tendsto_mulConvPow_div_returnProb_zmodThreeBiasedWalk (g : Multiplicative (ZMod 3)) :
    Tendsto (fun n : ℕ ↦ (zmodThreeBiasedWalk.mulConvPow n g).toReal /
        (zmodThreeBiasedWalk.mulConvPow n 1).toReal)
      atTop (𝓝 (1 : ℝ)) :=
  tendsto_mulConvPow_div_returnProb_of_finite isNonDegenerate_zmodThreeBiasedWalk
    isAperiodic_zmodThreeBiasedWalk g

private lemma even_returnProb_pos_intSimpleWalk :
    ∀ m : ℕ, 0 < (intSimpleWalk.mulConvPow (2 * m) 1).toReal
  | 0 => by simp
  | m + 1 => by
    have h2 : 0 < (intSimpleWalk.mulConvPow 2 1).toReal := by
      have h := intSimpleWalk.toReal_mul_le_mulConvPow_add 1 1
        (Multiplicative.ofAdd (1 : ℤ)) (Multiplicative.ofAdd (-1 : ℤ))
      rw [mulConvPow_one, ← ofAdd_add] at h
      have ha : (intSimpleWalk (Multiplicative.ofAdd (1 : ℤ))).toReal = 1 / 2 := by simp
      have hb : (intSimpleWalk (Multiplicative.ofAdd (-1 : ℤ))).toReal = 1 / 2 := by
        rw [toReal_intSimpleWalk_apply, ite_eq_left_iff.mpr fun hnot ↦ (hnot (Or.inr rfl)).elim]
      have h0 : Multiplicative.ofAdd ((1 : ℤ) + (-1 : ℤ)) = (1 : Multiplicative ℤ) := by
        rfl
      rw [ha, hb, h0] at h
      linarith
    have hm := intSimpleWalk.toReal_mul_le_mulConvPow_add (2 * m) 2 1 1
    rw [show 2 * m + 2 = 2 * (m + 1) by omega, mul_one] at hm
    exact lt_of_lt_of_le (mul_pos (even_returnProb_pos_intSimpleWalk m) h2) hm

/-- Hypothesis-sharpness witness on `[Nontrivial]` `Multiplicative ℤ`: dropping aperiodicity
breaks Gerl's ratio limit conclusion at `1`, since `intSimpleWalk` is non-degenerate while
`(intSimpleWalk.mulConvPow n 1).toReal / (intSimpleWalk.mulConvPow n 1).toReal` oscillates between
`1` (even `n`) and `0` (odd `n`). -/
theorem not_tendsto_mulConvPow_div_returnProb_intSimpleWalk :
    ¬ Tendsto (fun n : ℕ ↦ (intSimpleWalk.mulConvPow n 1).toReal /
        (intSimpleWalk.mulConvPow n 1).toReal)
      atTop (𝓝 (1 : ℝ)) := by
  intro htend
  have hodd_zero (k : ℕ) : (intSimpleWalk.mulConvPow (2 * k + 1) 1).toReal = 0 := by
    by_contra hne
    have hpos : 0 < (intSimpleWalk.mulConvPow (2 * k + 1) 1).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
    have hap : intSimpleWalk.IsAperiodic := by
      rw [isAperiodic_iff_toReal]
      refine ⟨2 * k + 1, by omega, fun n hn ↦ ?_⟩
      obtain ⟨q, r, hqr, hr2⟩ : ∃ q r : ℕ, n = 2 * q + r ∧ (r = 0 ∨ r = 1) :=
        ⟨n / 2, n % 2, (Nat.div_add_mod n 2).symm, Nat.mod_two_eq_zero_or_one n⟩
      subst hqr
      rcases hr2 with rfl | rfl
      · simpa using even_returnProb_pos_intSimpleWalk q
      · have hqk : k ≤ q := by omega
        have hm := intSimpleWalk.toReal_mul_le_mulConvPow_add (2 * (q - k)) (2 * k + 1) 1 1
        rw [show 2 * (q - k) + (2 * k + 1) = 2 * q + 1 by omega, mul_one] at hm
        exact lt_of_lt_of_le (mul_pos (even_returnProb_pos_intSimpleWalk (q - k)) hpos) hm
    exact not_isAperiodic_intSimpleWalk hap
  have hmono : Monotone (fun k : ℕ ↦ 2 * k + 1) := fun a b hab ↦
    Nat.add_le_add_right (Nat.mul_le_mul_left 2 hab) 1
  have hsub := htend.comp (tendsto_atTop_atTop_of_monotone hmono fun b ↦ ⟨b, by omega⟩)
  have hzero : Tendsto (fun k : ℕ ↦ (intSimpleWalk.mulConvPow (2 * k + 1) 1).toReal /
      (intSimpleWalk.mulConvPow (2 * k + 1) 1).toReal) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun k ↦ by
      rw [hodd_zero k, zero_div]
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique hsub hzero
  norm_num at h10

end Witnesses

end PMF
