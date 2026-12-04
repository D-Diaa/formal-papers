module

public import PaperLib.Probability.OperatorFreeProbability.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

/-!
# Operator-Valued Mixed Moments and Uniform Norm Bounds

Operator-valued mixed moments `opValMixedMoment`, multilinear expansion of moments of partial
sums (`opValMoment_sum_range`), singleton-key vanishing for freely independent subalgebras and
elements (`IsFreelyIndependentOver.apply_append_cons_eq_zero`,
`IsFreelyIndependentElementsOver.opValMixedMoment_eq_zero_of_unique`), flanked operator-valued
products (`opValFlankedProd`), and Voiculescu's inductive uniform norm bound
(`IsFreelyIndependentElementsOver.exists_norm_opValMixedMoment_le`) under standard Lean axioms.

## Main declarations

* `opValMixedMoment`, `opValMixedMoment_def`, `opValMixedMoment_const`,
  `opValMixedMoment_zero`, `opValMixedMoment_one`.
* `opValMoment_smul`, `opValMoment_sum_range`.
* `IsFreelyIndependentOver.apply_append_cons_eq_zero`,
  `IsFreelyIndependentElementsOver.opValMixedMoment_eq_zero_of_unique`.
* `opValFlankedProd`, `opValFlankedProd_def`, `opValFlankedProd_nil`, `opValFlankedProd_cons`,
  `flankedListNormProd`, `flankedListNormProd_def`, `flankedListNormProd_nonneg`.
* `exists_norm_opValFlankedProd_le`,
  `IsFreelyIndependentElementsOver.exists_norm_opValMixedMoment_le`.
-/

public section

open Filter Finset

namespace ProbabilityTheory

/-! ### Operator-valued mixed moments and multilinear expansion -/

section MixedMoments

variable {A B κ : Type*} [Semiring A] [Algebra ℂ A] [Semiring B] [Algebra ℂ B]

/-- The `(n + 1)`-th operator-valued mixed moment
`E (a (f 0) * ι (b 0) * a (f 1) * ⋯ * ι (b (n - 1)) * a (f n))` of an indexed family
`a : κ → A`. -/
def opValMixedMoment (ι : B →ₐ[ℂ] A) (E : A →ₗ[ℂ] B) (a : κ → A) {n : ℕ}
    (f : Fin (n + 1) → κ) (b : Fin n → B) : B :=
  E (a (f 0) * (List.ofFn fun i : Fin n ↦ ι (b i) * a (f i.succ)).prod)

/-- Definitional unfolding of `ProbabilityTheory.opValMixedMoment`. -/
theorem opValMixedMoment_def (ι : B →ₐ[ℂ] A) (E : A →ₗ[ℂ] B) (a : κ → A) {n : ℕ}
    (f : Fin (n + 1) → κ) (b : Fin n → B) :
    opValMixedMoment ι E a f b =
      E (a (f 0) * (List.ofFn fun i : Fin n ↦ ι (b i) * a (f i.succ)).prod) := by rfl

/-- On a constant index tuple, `opValMixedMoment` reduces to `opValMoment`. -/
@[simp] theorem opValMixedMoment_const (ι : B →ₐ[ℂ] A) (E : A →ₗ[ℂ] B) (a : κ → A) {n : ℕ}
    (k : κ) (b : Fin n → B) :
    opValMixedMoment ι E a (fun _ ↦ k) b = opValMoment ι E (a k) n b := by
  rw [opValMixedMoment_def, opValMoment_def]

/-- First-order (`n = 0`) evaluation of `opValMixedMoment`. -/
@[simp] theorem opValMixedMoment_zero (ι : B →ₐ[ℂ] A) (E : A →ₗ[ℂ] B) (a : κ → A)
    (f : Fin 1 → κ) (b : Fin 0 → B) :
    opValMixedMoment ι E a f b = E (a (f 0)) := by simp [opValMixedMoment]

/-- Second-order (`n = 1`) evaluation of `opValMixedMoment`. -/
@[simp] theorem opValMixedMoment_one (ι : B →ₐ[ℂ] A) (E : A →ₗ[ℂ] B) (a : κ → A)
    (f : Fin 2 → κ) (b : Fin 1 → B) :
    opValMixedMoment ι E a f b = E (a (f 0) * ι (b 0) * a (f 1)) := by
  simp [opValMixedMoment, mul_assoc]

/-- Complex scalar homogeneity of `opValMoment` of degree `n + 1`. -/
theorem opValMoment_smul (ι : B →ₐ[ℂ] A) (E : A →ₗ[ℂ] B) (z : ℂ) (x : A) (n : ℕ)
    (b : Fin n → B) :
    opValMoment ι E (z • x) n b = z ^ (n + 1) • opValMoment ι E x n b := by
  have hprod (m : ℕ) : ∀ c : Fin m → B, (List.ofFn fun i : Fin m ↦ ι (c i) * (z • x)).prod =
      z ^ m • (List.ofFn fun i : Fin m ↦ ι (c i) * x).prod := by
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro c
      rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, ih _,
        mul_smul_comm z (ι (c 0)) x, smul_mul_smul_comm, ← pow_succ']
  rw [opValMoment_def, opValMoment_def, hprod n b, smul_mul_smul_comm, ← pow_succ', map_smul]

private lemma sum_range_opValWord (ι : B →ₐ[ℂ] A) (a : ℕ → A) (m : ℕ) :
    ∀ (n : ℕ) (b : Fin n → B),
      (∑ k ∈ Finset.range m, a k) *
          (List.ofFn fun i : Fin n ↦ ι (b i) * ∑ k ∈ Finset.range m, a k).prod =
        ∑ f : Fin (n + 1) → Fin m,
          a (f 0).1 * (List.ofFn fun i : Fin n ↦ ι (b i) * a (f i.succ).1).prod
  | 0, _ => by
    simp only [List.ofFn_zero, List.prod_nil, mul_one, ← Fin.sum_univ_eq_sum_range]
    exact (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin m)) _ _ fun _ ↦ rfl).symm
  | n + 1, b => by
    rw [List.ofFn_succ, List.prod_cons, mul_assoc (ι (b 0)),
      sum_range_opValWord ι a m n (fun i ↦ b i.succ), Finset.mul_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Fin.sum_univ_eq_sum_range, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (n + 2) ↦ Fin m) _ _ fun p ↦ ?_
    simp [Fin.consEquiv_apply, List.ofFn_succ, mul_assoc]

/-- Multilinear expansion of `opValMoment` on a partial sum `∑ k ∈ range m, a k` into
operator-valued mixed moments. -/
theorem opValMoment_sum_range (ι : B →ₐ[ℂ] A) (E : A →ₗ[ℂ] B) (a : ℕ → A)
    (m n : ℕ) (b : Fin n → B) :
    opValMoment ι E (∑ k ∈ Finset.range m, a k) n b =
      ∑ f : Fin (n + 1) → Fin m, opValMixedMoment ι E a (fun i ↦ (f i).1) b := by
  rw [opValMoment_def, sum_range_opValWord, map_sum]; rfl

end MixedMoments

/-! ### Singleton-key vanishing for operator-valued free independence -/

section SingletonVanishing

variable {A B κ : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]

private lemma apply_center_unique_eq_zero [DecidableEq κ] {ι : B →ₐ[ℂ] A} {E : A →ₗ[ℂ] B}
    [IsBimoduleExpectation ι E] {S : κ → Subalgebra ℂ A}
    (hS : IsFreelyIndependentOver E S) (hι : ∀ k, Set.range ι ⊆ S k) (r : κ) {n : ℕ}
    (ih : ∀ w : List (κ × A), w.length < n → (∀ z ∈ w, z.2 ∈ S z.1) →
      (w.map Prod.fst).count r = 1 → (∀ z ∈ w, z.1 = r → E z.2 = 0) →
      E (w.map Prod.snd).prod = 0) :
    ∀ (wt wc : List (κ × A)), (wc ++ wt).length = n → (∀ z ∈ wc ++ wt, z.2 ∈ S z.1) →
      ((wc ++ wt).map Prod.fst).IsChain (· ≠ ·) → ((wc ++ wt).map Prod.fst).count r = 1 →
      (∀ z ∈ wc ++ wt, z.1 = r → E z.2 = 0) → (∀ z ∈ wc, E z.2 = 0) →
      E ((wc ++ wt).map Prod.snd).prod = 0
  | [], wc, _, hmem, halt, hcnt, _, hwc_cen => by
    simp only [List.append_nil] at hmem halt hcnt ⊢
    exact isFreelyIndependentOver_iff.mp hS wc (by rintro rfl; simp at hcnt) halt hmem hwc_cen
  | (k, y) :: wt, wc, hlen, hmem, halt, hcnt, hr0, hwc_cen => by
    by_cases hy0 : E y = 0
    · rw [show wc ++ (k, y) :: wt = (wc ++ [(k, y)]) ++ wt by simp] at hlen hmem halt hcnt hr0 ⊢
      refine apply_center_unique_eq_zero hS hι r ih wt (wc ++ [(k, y)]) hlen hmem halt hcnt hr0
        fun z hz ↦ ?_
      rcases List.mem_append.mp hz with hz | hz
      exacts [hwc_cen z hz, by rwa [List.mem_singleton.mp hz]]
    · have hkr : k ≠ r := fun h ↦ hy0 (hr0 (k, y) (by simp) h)
      have hsplit : ((wc ++ (k, y) :: wt).map Prod.snd).prod =
          (((wc ++ [(k, y - ι (E y))]) ++ wt).map Prod.snd).prod +
            (wc.map Prod.snd).prod * (ι (E y) * (wt.map Prod.snd).prod) := by
        simp only [List.append_assoc, List.singleton_append, List.map_append, List.map_cons,
          List.prod_append, List.prod_cons]
        conv_lhs => rw [(sub_add_cancel y (ι (E y))).symm]
        noncomm_ring
      have h1 : E (((wc ++ [(k, y - ι (E y))]) ++ wt).map Prod.snd).prod = 0 := by
        have hfst : ((wc ++ [(k, y - ι (E y))]) ++ wt).map Prod.fst =
            (wc ++ (k, y) :: wt).map Prod.fst := by simp
        refine apply_center_unique_eq_zero hS hι r ih wt (wc ++ [(k, y - ι (E y))])
          (by simpa using hlen) (fun z hz ↦ ?_) (hfst ▸ halt) (hfst ▸ hcnt)
          (fun z hz hzr ↦ ?_) (fun z hz ↦ ?_)
        · simp only [List.append_assoc, List.singleton_append, List.mem_append, List.mem_cons]
            at hmem hz
          rcases hz with hz | rfl | hz
          · exact hmem z (.inl hz)
          · exact sub_mem (hmem (k, y) (by simp)) (hι k ⟨E y, rfl⟩)
          · exact hmem z (.inr (.inr hz))
        · simp only [List.append_assoc, List.singleton_append, List.mem_append,
            List.mem_cons] at hz
          rcases hz with hz | rfl | hz
          · exact hr0 z (List.mem_append_left _ hz) hzr
          · exact absurd hzr hkr
          · exact hr0 z (List.mem_append_right _ (List.mem_cons_of_mem _ hz)) hzr
        · rcases List.mem_append.mp hz with hz | hz
          exacts [hwc_cen z hz, by rw [List.mem_singleton.mp hz]; simp]
      rw [hsplit, map_add, h1, zero_add]
      rcases wt with _ | ⟨⟨k', z₀⟩, wt'⟩
      · simp only [List.map_nil, List.prod_nil, mul_one, IsBimoduleExpectation.map_mul_right]
        rw [ih wc (by simp at hlen; omega) (fun z hz ↦ hmem z (List.mem_append_left _ hz))
          (by simpa [List.count_cons, beq_false_of_ne hkr] using hcnt)
          (fun z hz hzr ↦ hr0 z (List.mem_append_left _ hz) hzr), zero_mul]
      · rw [show (wc.map Prod.snd).prod * (ι (E y) * (((k', z₀) :: wt').map Prod.snd).prod) =
            ((wc ++ (k', ι (E y) * z₀) :: wt').map Prod.snd).prod by
          simp [List.map_append, List.prod_append, mul_assoc]]
        refine ih (wc ++ (k', ι (E y) * z₀) :: wt') (by simp at hlen ⊢; omega) (fun z hz ↦ ?_)
          (by simpa [List.count_append, List.count_cons, beq_false_of_ne hkr] using hcnt)
          (fun z hz hzr ↦ ?_)
        · simp only [List.mem_append, List.mem_cons] at hmem hz
          rcases hz with hz | rfl | hz
          exacts [hmem z (.inl hz), mul_mem (hι k' ⟨E y, rfl⟩) (hmem (k', z₀) (by simp)),
            hmem z (.inr (.inr (.inr hz)))]
        · simp only [List.mem_append, List.mem_cons] at hz
          rcases hz with hz | rfl | hz
          · exact hr0 z (List.mem_append_left _ hz) hzr
          · rw [IsBimoduleExpectation.map_mul_left, hr0 (k', z₀) (by simp) hzr, mul_zero]
          · exact hr0 z (List.mem_append_right _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))) hzr

private lemma apply_prod_eq_zero_of_count_eq_one [DecidableEq κ] {ι : B →ₐ[ℂ] A} {E : A →ₗ[ℂ] B}
    [IsBimoduleExpectation ι E] {S : κ → Subalgebra ℂ A}
    (hS : IsFreelyIndependentOver E S) (hι : ∀ k, Set.range ι ⊆ S k) (r : κ) (w : List (κ × A))
    (hmem : ∀ z ∈ w, z.2 ∈ S z.1) (hcnt : (w.map Prod.fst).count r = 1)
    (hr0 : ∀ z ∈ w, z.1 = r → E z.2 = 0) : E (w.map Prod.snd).prod = 0 := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    by_cases halt : (w.map Prod.fst).IsChain (· ≠ ·)
    · simpa using apply_center_unique_eq_zero hS hι r
        (fun w' hl hw hc hr' ↦ ih _ hl w' hw hc hr' rfl)
        w [] (by simpa using hn) (by simpa using hmem) (by simpa using halt)
        (by simpa using hcnt) (by simpa using hr0) (by simp)
    · obtain ⟨k, hk, hne⟩ := List.exists_not_getElem_of_not_isChain halt
      simp only [List.length_map] at hk; simp only [List.getElem_map, ne_eq, not_not] at hne
      have hsplit : w = w.take k ++ w[k] :: w[k + 1] :: w.drop (k + 2) := by
        rw [← List.drop_eq_getElem_cons hk, ← List.drop_eq_getElem_cons, List.take_append_drop]
      have hxr : w[k].1 ≠ r := fun h ↦ by
        have h2 : 2 ≤ (w.map Prod.fst).count r := by
          conv_rhs => rw [hsplit]
          simp only [List.map_append, List.map_cons, List.count_append, List.count_cons,
            ← hne, h, beq_self_eq_true, ↓reduceIte]; omega
        omega
      let w' := w.take k ++ (w[k].1, w[k].2 * w[k + 1].2) :: w.drop (k + 2)
      have hprod : (w.map Prod.snd).prod = (w'.map Prod.snd).prod := by
        conv_lhs => rw [hsplit]
        simp only [w', List.map_append, List.map_cons, List.prod_append, List.prod_cons, mul_assoc]
      have hlen' : w'.length < w.length := by
        simp only [w', List.length_append, List.length_cons, List.length_take, List.length_drop]
        omega
      rw [hprod]
      refine ih w'.length (hn ▸ hlen') w' (fun z hz ↦ ?_) ?_ (fun z hz hzr ↦ ?_) rfl
      · rw [hsplit] at hmem; simp only [w', List.mem_append, List.mem_cons] at hmem hz
        rcases hz with hz | rfl | hz
        · exact hmem z (.inl hz)
        · exact mul_mem (hmem w[k] (.inr (.inl rfl)))
            (hne ▸ hmem w[k + 1] (.inr (.inr (.inl rfl))))
        · exact hmem z (.inr (.inr (.inr hz)))
      · have hc : (w.map Prod.fst).count r = (w'.map Prod.fst).count r := by
          conv_lhs => rw [hsplit]
          simp only [w', List.map_append, List.map_cons, List.count_append, List.count_cons,
            ← hne, beq_false_of_ne hxr, Bool.false_eq_true, ↓reduceIte]
        exact hc ▸ hcnt
      · rw [hsplit] at hr0; simp only [w', List.mem_append, List.mem_cons] at hr0 hz
        rcases hz with hz | rfl | hz
        exacts [hr0 z (.inl hz) hzr, absurd hzr hxr, hr0 z (.inr (.inr (.inr hz))) hzr]

/-- **Singleton-key vanishing lemma** for operator-valued free subalgebras: if a word
`u ++ (r, x₀) :: v` has `E x₀ = 0` and key `r` appears nowhere in `u` or `v`, then the
expectation of its product vanishes. -/
theorem IsFreelyIndependentOver.apply_append_cons_eq_zero {ι : B →ₐ[ℂ] A} {E : A →ₗ[ℂ] B}
    [IsBimoduleExpectation ι E] {S : κ → Subalgebra ℂ A}
    (hS : IsFreelyIndependentOver E S) (hι : ∀ k, Set.range ι ⊆ S k)
    (u : List (κ × A)) (r : κ) (x₀ : A) (v : List (κ × A))
    (hmem : ∀ z ∈ u ++ (r, x₀) :: v, z.2 ∈ S z.1)
    (hx₀ : E x₀ = 0) (hu : ∀ z ∈ u, z.1 ≠ r) (hv : ∀ z ∈ v, z.1 ≠ r) :
    E ((u ++ (r, x₀) :: v).map Prod.snd).prod = 0 := by
  classical
  have hcz (l : List (κ × A)) (hl : ∀ z ∈ l, z.1 ≠ r) : (l.map Prod.fst).count r = 0 :=
    List.count_eq_zero.mpr fun hr ↦ by obtain ⟨z, hz, hzr⟩ := List.mem_map.mp hr; exact hl z hz hzr
  refine apply_prod_eq_zero_of_count_eq_one hS hι r (u ++ (r, x₀) :: v) hmem
    (by simp [List.count_append, hcz u hu, hcz v hv]) ?_
  simp only [List.mem_append, List.mem_cons]; rintro z (hz | rfl | hz) hzr
  exacts [absurd hzr (hu z hz), hx₀, absurd hzr (hv z hz)]

/-- If an index `i₀` occurs only once in `f : Fin (n + 1) → κ` and `E (a (f i₀)) = 0`, then
the operator-valued mixed moment `opValMixedMoment ι E a f b` vanishes. -/
theorem IsFreelyIndependentElementsOver.opValMixedMoment_eq_zero_of_unique
    {ι : B →ₐ[ℂ] A} {E : A →ₗ[ℂ] B} [IsBimoduleExpectation ι E] {a : κ → A}
    (hfree : IsFreelyIndependentElementsOver ι E a) {n : ℕ}
    {f : Fin (n + 1) → κ} (b : Fin n → B) {i₀ : Fin (n + 1)}
    (hi₀ : E (a (f i₀)) = 0) (huniq : ∀ j : Fin (n + 1), j ≠ i₀ → f j ≠ f i₀) :
    opValMixedMoment ι E a f b = 0 := by
  classical
  let g : Fin (n + 1) → κ × A :=
    Fin.cases (f 0, a (f 0)) (fun i ↦ (f i.succ, ι (b i) * a (f i.succ)))
  have hfst : List.map Prod.fst (List.ofFn g) = List.ofFn f := by
    rw [List.map_ofFn]; congr 1; ext k; cases k using Fin.cases <;> rfl
  have hprod : ((List.ofFn g).map Prod.snd).prod =
      a (f 0) * (List.ofFn fun i : Fin n ↦ ι (b i) * a (f i.succ)).prod := by
    simp only [g, List.ofFn_succ, List.map_cons, List.prod_cons, List.map_ofFn]; rfl
  rw [opValMixedMoment_def, ← hprod]
  refine apply_prod_eq_zero_of_count_eq_one (isFreelyIndependentElementsOver_iff.mp hfree)
    (fun _ ↦ Set.Subset.trans (Set.subset_insert _ _) Algebra.subset_adjoin)
    (f i₀) (List.ofFn g) ?_ ?_ ?_
  · intro z hz; obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hz
    cases k using Fin.cases with
    | zero => exact Algebra.subset_adjoin (Set.mem_insert _ _)
    | succ i =>
      exact mul_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨b i, rfl⟩))
        (Algebra.subset_adjoin (Set.mem_insert _ _))
  · rw [hfst, List.count_ofFn]
    have hfilt : (Finset.univ.filter fun j : Fin (n + 1) ↦ f j = f i₀) = {i₀} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ by_contra fun hne ↦ huniq j hne h, fun h ↦ h ▸ rfl⟩
    rw [hfilt]; rfl
  · intro z hz hzr; obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hz
    have hkf : (g k).1 = f k := by cases k using Fin.cases <;> rfl
    have hk_eq : k = i₀ := by_contra fun hne ↦ huniq k hne (hkf ▸ hzr)
    subst hk_eq; cases k using Fin.cases with
    | zero => exact hi₀
    | succ i =>
      change E (ι (b i) * a (f i.succ)) = 0
      rw [IsBimoduleExpectation.map_mul_left, hi₀, mul_zero]

end SingletonVanishing

/-! ### Flanked operator-valued products and uniform mixed-moment bound -/

section UniformMixedMomentBound

section BlockCombinatorics
variable {B κ : Type*}

private def consBlock [DecidableEq κ] (b : B) (r : κ) :
    List (κ × B × List B) → List (κ × B × List B)
  | [] => [(r, b, [])]
  | (r₁, b₁, cs₁) :: bs =>
    if r = r₁ then (r, b, b₁ :: cs₁) :: bs else (r, b, []) :: (r₁, b₁, cs₁) :: bs

private def toBlocks [DecidableEq κ] (w : List (B × κ)) : List (κ × B × List B) :=
  w.foldr (fun p bs ↦ consBlock p.1 p.2 bs) []

private def unfoldBlocks : List (κ × B × List B) → List (B × κ)
  | [] => []
  | (r, b, cs) :: bs => (b, r) :: cs.map (fun c ↦ (c, r)) ++ unfoldBlocks bs

private lemma unfoldBlocks_toBlocks [DecidableEq κ] :
    ∀ w : List (B × κ), unfoldBlocks (toBlocks w) = w
  | [] => rfl
  | (b, r) :: w => by
    have ih := unfoldBlocks_toBlocks w
    simp only [toBlocks, List.foldr_cons]; rw [← toBlocks]
    rcases h : toBlocks w with _ | ⟨⟨r₁, b₁, cs₁⟩, bs'⟩
    · simp only [consBlock, unfoldBlocks, List.map_nil]; rw [← ih, h]; rfl
    · simp only [consBlock]; split_ifs with hrr
      · simpa [hrr, unfoldBlocks, h] using ih
      · simpa [unfoldBlocks, h] using ih

private lemma toBlocks_isChain [DecidableEq κ] :
    ∀ w : List (B × κ), ((toBlocks w).map Prod.fst).IsChain (· ≠ ·)
  | [] => by simp [toBlocks]
  | (b, r) :: w => by
    have ih := toBlocks_isChain w; simp only [toBlocks, List.foldr_cons]; rw [← toBlocks]
    rcases h : toBlocks w with _ | ⟨⟨r₁, b₁, cs₁⟩, bs'⟩
    · simp [consBlock]
    · rw [h, List.map_cons] at ih; simp only [consBlock]
      by_cases hrr : r = r₁
      · subst hrr; simpa [List.map_cons] using ih
      · simp only [hrr, ↓reduceIte, List.map_cons, List.isChain_cons_cons]; exact ⟨hrr, ih⟩

private lemma length_toBlocks_le [DecidableEq κ] :
    ∀ w : List (B × κ), (toBlocks w).length ≤ w.length
  | [] => by simp [toBlocks]
  | (b, r) :: w => by
    have ih := length_toBlocks_le w; simp only [toBlocks, List.foldr_cons, List.length_cons]
    rw [← toBlocks]
    rcases h : toBlocks w with _ | ⟨⟨r₁, b₁, cs₁⟩, bs'⟩
    · simp [consBlock]
    · rw [h, List.length_cons] at ih; simp only [consBlock]; split_ifs <;> simp <;> omega

private lemma length_cs_lt_unfoldBlocks :
    ∀ {bs : List (κ × B × List B)} {blk : κ × B × List B},
      blk ∈ bs → blk.2.2.length < (unfoldBlocks bs).length
  | [], _, h => by simp at h
  | (_, _, _) :: _, _, h => by
    simp only [unfoldBlocks, List.cons_append, List.length_cons, List.length_append,
      List.length_map]
    rcases List.mem_cons.mp h with rfl | hm
    · dsimp; omega
    · exact Nat.lt_of_lt_of_le (length_cs_lt_unfoldBlocks hm) (by omega)

private def mulLeftBlocks [Mul B] (c : B) :
    List (κ × B × List B) × B → List (κ × B × List B) × B
  | ([], e) => ([], c * e)
  | ((r, b, cs) :: bs, e) => ((r, c * b, cs) :: bs, e)

end BlockCombinatorics

section BlockAlgebra
variable {A B κ : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]

/-- Flanked alternating operator-valued product `(∏ (b, k) ∈ w, ι b * a k) * ι e`. -/
def opValFlankedProd (ι : B →ₐ[ℂ] A) (a : κ → A) (w : List (B × κ)) (e : B) : A :=
  (w.map fun p ↦ ι p.1 * a p.2).prod * ι e

/-- Definitional unfolding of `ProbabilityTheory.opValFlankedProd`. -/
theorem opValFlankedProd_def (ι : B →ₐ[ℂ] A) (a : κ → A) (w : List (B × κ)) (e : B) :
    opValFlankedProd ι a w e = (w.map fun p ↦ ι p.1 * a p.2).prod * ι e := by rfl

/-- Evaluation of `opValFlankedProd` on the empty list. -/
@[simp] theorem opValFlankedProd_nil (ι : B →ₐ[ℂ] A) (a : κ → A) (e : B) :
    opValFlankedProd ι a [] e = ι e := by simp [opValFlankedProd]

/-- Evaluation of `opValFlankedProd` on a cons list. -/
@[simp] theorem opValFlankedProd_cons (ι : B →ₐ[ℂ] A) (a : κ → A) (b : B) (k : κ)
    (w : List (B × κ)) (e : B) :
    opValFlankedProd ι a ((b, k) :: w) e = ι b * a k * opValFlankedProd ι a w e := by
  simp [opValFlankedProd, mul_assoc]

private def blockElem (ι : B →ₐ[ℂ] A) (a : κ → A) (r : κ) : List B → A
  | [] => a r
  | c :: cs => a r * (ι c * blockElem ι a r cs)

private lemma blockElem_mem (ι : B →ₐ[ℂ] A) (a : κ → A) (r : κ) :
    ∀ cs : List B, blockElem ι a r cs ∈ Algebra.adjoin ℂ (insert (a r) (Set.range ι))
  | [] => Algebra.subset_adjoin (Set.mem_insert _ _)
  | c :: cs => mul_mem (Algebra.subset_adjoin (Set.mem_insert _ _))
      (mul_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨c, rfl⟩))
        (blockElem_mem ι a r cs))

private lemma blockElem_eq_ofFn (ι : B →ₐ[ℂ] A) (a : κ → A) (r : κ) :
    ∀ cs : List B,
      blockElem ι a r cs = a r * (List.ofFn fun i : Fin cs.length ↦ ι cs[i] * a r).prod
  | [] => by simp [blockElem]
  | c :: cs => by
    rw [blockElem, blockElem_eq_ofFn ι a r cs,
      show (List.ofFn fun i : Fin (c :: cs).length ↦ ι (c :: cs)[i] * a r).prod =
        (ι c * a r) * (List.ofFn fun i : Fin cs.length ↦ ι cs[i] * a r).prod by
          change (List.ofFn fun i : Fin (cs.length + 1) ↦ ι (c :: cs)[i.1] * a r).prod = _
          rw [List.ofFn_succ, List.prod_cons]; rfl]
    noncomm_ring

private lemma block_prod_eq (ι : B →ₐ[ℂ] A) (a : κ → A) (r : κ) :
    ∀ (b : B) (cs : List B),
      (((b, r) :: cs.map fun c ↦ (c, r)).map fun p ↦ ι p.1 * a p.2).prod =
        ι b * blockElem ι a r cs
  | b, [] => by simp [blockElem]
  | b, c :: cs => by
    have ih := block_prod_eq ι a r c cs
    simp only [List.map_cons, List.prod_cons] at ih ⊢; rw [ih, blockElem, mul_assoc]

private def expandCentered (ι : B →ₐ[ℂ] A) (E : A →ₗ[ℂ] B) (a : κ → A)
    (bs : List (κ × B × List B)) (e : B) : A :=
  (bs.map fun blk ↦
    ι blk.2.1 * (blockElem ι a blk.1 blk.2.2 - ι (E (blockElem ι a blk.1 blk.2.2)))).prod * ι e

private lemma expandCentered_mulLeftBlocks (ι : B →ₐ[ℂ] A) (E : A →ₗ[ℂ] B) (a : κ → A) (c : B)
    (bs : List (κ × B × List B)) (e : B) :
    expandCentered ι E a (mulLeftBlocks c (bs, e)).1 (mulLeftBlocks c (bs, e)).2 =
      ι c * expandCentered ι E a bs e := by
  rcases bs with _ | ⟨⟨r, b, cs⟩, bs'⟩ <;> simp [mulLeftBlocks, expandCentered, map_mul, mul_assoc]

private lemma apply_expandCentered_eq_zero {ι : B →ₐ[ℂ] A} {E : A →ₗ[ℂ] B}
    [IsBimoduleExpectation ι E] {a : κ → A} (hfree : IsFreelyIndependentElementsOver ι E a)
    {bs : List (κ × B × List B)} (hne : bs ≠ []) (halt : (bs.map Prod.fst).IsChain (· ≠ ·))
    (e : B) : E (expandCentered ι E a bs e) = 0 := by
  rw [expandCentered, IsBimoduleExpectation.map_mul_right]
  let w : List (κ × A) := bs.map fun blk ↦
    (blk.1, ι blk.2.1 * (blockElem ι a blk.1 blk.2.2 - ι (E (blockElem ι a blk.1 blk.2.2))))
  have hzero : E (w.map Prod.snd).prod = 0 := by
    refine isFreelyIndependentOver_iff.mp (isFreelyIndependentElementsOver_iff.mp hfree) w
      (by simp [w, hne]) (by simpa [w, List.map_map, Function.comp_def] using halt) ?_ ?_
    · intro z hz; obtain ⟨⟨r, b, cs⟩, -, rfl⟩ := List.mem_map.mp hz
      exact mul_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨b, rfl⟩))
        (sub_mem (blockElem_mem ι a r cs)
          (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨_, rfl⟩)))
    · intro z hz; obtain ⟨⟨r, b, cs⟩, -, rfl⟩ := List.mem_map.mp hz; dsimp only
      rw [IsBimoduleExpectation.map_mul_left, IsBimoduleExpectation.map_sub_inclusion, mul_zero]
  have hw : (w.map Prod.snd).prod = (bs.map fun blk ↦
      ι blk.2.1 * (blockElem ι a blk.1 blk.2.2 - ι (E (blockElem ι a blk.1 blk.2.2)))).prod := by
    simp [w, List.map_map, Function.comp_def]
  rw [← hw, hzero, zero_mul]

end BlockAlgebra

section BlockNorms
variable {B κ : Type*} [NormedRing B]

/-- Scalar norm product `(∏ p ∈ w, ‖p.1‖) * ‖e‖` bounding the `B`-coefficients of a flanked
word `opValFlankedProd ι a w e`. -/
def flankedListNormProd (w : List (B × κ)) (e : B) : ℝ :=
  (w.map fun x ↦ ‖x.1‖).prod * ‖e‖

/-- Definitional unfolding of `ProbabilityTheory.flankedListNormProd`. -/
theorem flankedListNormProd_def (w : List (B × κ)) (e : B) :
    flankedListNormProd w e = (w.map fun x ↦ ‖x.1‖).prod * ‖e‖ := by rfl

/-- Nonnegativity of `flankedListNormProd`. -/
theorem flankedListNormProd_nonneg (w : List (B × κ)) (e : B) : 0 ≤ flankedListNormProd w e :=
  mul_nonneg (List.prod_nonneg fun _ hx ↦ by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; exact norm_nonneg _) (norm_nonneg _)

private lemma flankedListNormProd_mulLeftBlocks (c : B) (bs : List (κ × B × List B)) (e : B) :
    flankedListNormProd (unfoldBlocks (mulLeftBlocks c (bs, e)).1) (mulLeftBlocks c (bs, e)).2 ≤
      ‖c‖ * flankedListNormProd (unfoldBlocks bs) e := by
  rcases bs with _ | ⟨⟨r, b, cs⟩, bs'⟩
  · simpa [mulLeftBlocks, unfoldBlocks, flankedListNormProd] using norm_mul_le c e
  · simp only [mulLeftBlocks, unfoldBlocks, List.cons_append, flankedListNormProd, List.map_cons,
      List.map_append, List.prod_cons, List.prod_append]
    have hnn : 0 ≤ ((cs.map fun c ↦ (c, r)).map fun x ↦ ‖x.1‖).prod *
        ((unfoldBlocks bs').map fun x ↦ ‖x.1‖).prod * ‖e‖ :=
      mul_nonneg (mul_nonneg
        (List.prod_nonneg fun _ hx ↦ by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; exact norm_nonneg _)
        (List.prod_nonneg fun _ hx ↦ by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; exact norm_nonneg _))
        (norm_nonneg _)
    calc ‖c * b‖ * (((cs.map fun c ↦ (c, r)).map fun x ↦ ‖x.1‖).prod *
            ((unfoldBlocks bs').map fun x ↦ ‖x.1‖).prod) * ‖e‖
        = ‖c * b‖ * (((cs.map fun c ↦ (c, r)).map fun x ↦ ‖x.1‖).prod *
            ((unfoldBlocks bs').map fun x ↦ ‖x.1‖).prod * ‖e‖) := by ring
      _ ≤ (‖c‖ * ‖b‖) * (((cs.map fun c ↦ (c, r)).map fun x ↦ ‖x.1‖).prod *
            ((unfoldBlocks bs').map fun x ↦ ‖x.1‖).prod * ‖e‖) :=
          mul_le_mul_of_nonneg_right (norm_mul_le c b) hnn
      _ = _ := by ring

variable {A : Type*} [Ring A] [Algebra ℂ A] [NormedAlgebra ℂ B]

private lemma norm_apply_blockElem_le {ι : B →ₐ[ℂ] A} {E : A →ₗ[ℂ] B} {a : κ → A} {C : ℕ → ℝ}
    (hC : ∀ (k : ℕ) (m : κ) (b : Fin k → B),
      ‖opValMoment ι E (a m) k b‖ ≤ C k * ∏ i : Fin k, ‖b i‖) (r : κ) (cs : List B) :
    ‖E (blockElem ι a r cs)‖ ≤ C cs.length * (cs.map norm).prod := by
  rw [blockElem_eq_ofFn, ← opValMoment_def]
  refine (hC cs.length r fun i ↦ cs[i]).trans_eq ?_
  congr 1; rw [← List.prod_ofFn]; congr 1; exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp

private lemma norm_centered_sub_raw_le {ι : B →ₐ[ℂ] A} {E : A →ₗ[ℂ] B} {a : κ → A}
    {C : ℕ → ℝ} (hC : ∀ (k : ℕ) (m : κ) (b : Fin k → B),
      ‖opValMoment ι E (a m) k b‖ ≤ C k * ∏ i : Fin k, ‖b i‖)
    {N : ℕ} {Msum K : ℝ} (hMsum : 0 ≤ Msum) (hK1 : 1 ≤ K)
    (hshort : ∀ (w' : List (B × κ)) (e' : B), w'.length < N →
      ‖E (opValFlankedProd ι a w' e')‖ ≤ Msum * flankedListNormProd w' e') :
    ∀ (bs : List (κ × B × List B)) (u : List (B × κ)) (e : B),
      u.length + (unfoldBlocks bs).length ≤ N → (∀ blk ∈ bs, C blk.2.2.length ≤ K) →
      ‖E ((u.map fun p ↦ ι p.1 * a p.2).prod * expandCentered ι E a bs e) -
          E (opValFlankedProd ι a (u ++ unfoldBlocks bs) e)‖ ≤
        ((2 ^ bs.length : ℝ) - 1) * K ^ bs.length * Msum *
          flankedListNormProd (u ++ unfoldBlocks bs) e
  | [], u, e, _, _ => by simp [unfoldBlocks, expandCentered, opValFlankedProd]
  | (r, b, cs) :: bs', u, e, hlen, hCK => by
    have hK0 : 0 ≤ K := zero_le_one.trans hK1
    let v : List (B × κ) := (b, r) :: cs.map fun c ↦ (c, r)
    let p₁ := mulLeftBlocks (b * E (blockElem ι a r cs)) (bs', e)
    have hlen_p₁_unf : (unfoldBlocks p₁.1).length = (unfoldBlocks bs').length := by
      rcases bs' with _ | ⟨⟨_, _, _⟩, _⟩ <;> simp [p₁, mulLeftBlocks, unfoldBlocks]
    have hlen_p₁_bs : p₁.1.length = bs'.length := by
      rcases bs' with _ | ⟨⟨_, _, _⟩, _⟩ <;> simp [p₁, mulLeftBlocks]
    have hCK' : ∀ blk ∈ bs', C blk.2.2.length ≤ K := fun _ h ↦ hCK _ (List.mem_cons_of_mem _ h)
    have hCK₁ : ∀ blk ∈ p₁.1, C blk.2.2.length ≤ K := by
      rcases bs' with _ | ⟨⟨r₁, b₁, cs₁⟩, tail⟩
      · simp [p₁, mulLeftBlocks]
      · simp only [p₁, mulLeftBlocks, List.mem_cons]
        rintro blk (rfl | h)
        · exact hCK' (r₁, b₁, cs₁) (by simp)
        · exact hCK' blk (List.mem_cons_of_mem _ h)
    have hlen_v : u.length + (v ++ unfoldBlocks bs').length ≤ N := by
      simpa only [unfoldBlocks] using hlen
    have hlen_lt : (u ++ unfoldBlocks p₁.1).length < N := by
      simp only [List.length_append, hlen_p₁_unf, v, List.length_cons] at hlen_v ⊢; omega
    have hprod : (u.map fun p ↦ ι p.1 * a p.2).prod *
          expandCentered ι E a ((r, b, cs) :: bs') e =
        ((u ++ v).map fun p ↦ ι p.1 * a p.2).prod * expandCentered ι E a bs' e -
        (u.map fun p ↦ ι p.1 * a p.2).prod * expandCentered ι E a p₁.1 p₁.2 := by
      rw [expandCentered_mulLeftBlocks, List.map_append, List.prod_append,
        block_prod_eq ι a r b cs, map_mul]
      simp only [expandCentered, List.map_cons, List.prod_cons]; noncomm_ring
    have h1 := norm_centered_sub_raw_le hC hMsum hK1 hshort bs' (u ++ v) e
      (by simp only [List.length_append] at hlen_v ⊢; omega) hCK'
    have h2 := norm_centered_sub_raw_le hC hMsum hK1 hshort p₁.1 u p₁.2
      (by simp only [List.length_append] at hlen_lt; omega) hCK₁
    have h3 := hshort (u ++ unfoldBlocks p₁.1) p₁.2 hlen_lt
    have hcs_nn : 0 ≤ (cs.map norm).prod :=
      List.prod_nonneg fun _ hx ↦ by obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx; exact norm_nonneg c
    have hu_nn : 0 ≤ (u.map fun x ↦ ‖x.1‖).prod :=
      List.prod_nonneg fun _ hx ↦ by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; exact norm_nonneg _
    have heq_u : u ++ v ++ unfoldBlocks bs' = u ++ unfoldBlocks ((r, b, cs) :: bs') := by
      simp [unfoldBlocks, v]
    have hfull : flankedListNormProd (u ++ unfoldBlocks ((r, b, cs) :: bs')) e =
        (u.map fun x ↦ ‖x.1‖).prod * (‖b‖ * (cs.map norm).prod *
          flankedListNormProd (unfoldBlocks bs') e) := by
      simp only [flankedListNormProd, unfoldBlocks, List.cons_append, List.map_append,
        List.map_cons, List.map_map, List.prod_append, List.prod_cons, Function.comp_def]; ring
    have hfl_p₁ : flankedListNormProd (u ++ unfoldBlocks p₁.1) p₁.2 ≤
        K * flankedListNormProd (u ++ unfoldBlocks ((r, b, cs) :: bs')) e := by
      have hEP : ‖b * E (blockElem ι a r cs)‖ ≤ K * (‖b‖ * (cs.map norm).prod) := by
        have := (norm_apply_blockElem_le hC r cs).trans
          (mul_le_mul_of_nonneg_right (hCK (r, b, cs) (by simp)) hcs_nn)
        exact (norm_mul_le _ _).trans <|
          (mul_le_mul_of_nonneg_left this (norm_nonneg _)).trans_eq (by ring)
      simp only [flankedListNormProd, List.map_append, List.prod_append, mul_assoc] at hfull ⊢
      rw [hfull]
      calc (u.map fun x ↦ ‖x.1‖).prod * flankedListNormProd (unfoldBlocks p₁.1) p₁.2
          ≤ (u.map fun x ↦ ‖x.1‖).prod *
              (‖b * E (blockElem ι a r cs)‖ * flankedListNormProd (unfoldBlocks bs') e) :=
            mul_le_mul_of_nonneg_left (flankedListNormProd_mulLeftBlocks _ _ _) hu_nn
        _ ≤ (u.map fun x ↦ ‖x.1‖).prod *
              ((K * (‖b‖ * (cs.map norm).prod)) * flankedListNormProd (unfoldBlocks bs') e) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hEP (flankedListNormProd_nonneg _ _)) hu_nn
        _ = K * ((u.map fun x ↦ ‖x.1‖).prod *
              (‖b‖ * (cs.map norm).prod * flankedListNormProd (unfoldBlocks bs') e)) := by ring
        _ = _ := by simp only [flankedListNormProd]; ring
    set W := flankedListNormProd (u ++ unfoldBlocks ((r, b, cs) :: bs')) e
    have hW_nn : 0 ≤ W := flankedListNormProd_nonneg _ _
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ bs'.length := one_le_pow₀ (by norm_num)
    have hKpow : (1 : ℝ) ≤ K ^ bs'.length := one_le_pow₀ hK1
    rw [heq_u] at h1; rw [hlen_p₁_bs] at h2
    have hdiff : E ((u.map fun p ↦ ι p.1 * a p.2).prod *
          expandCentered ι E a ((r, b, cs) :: bs') e) -
        E (opValFlankedProd ι a (u ++ unfoldBlocks ((r, b, cs) :: bs')) e) =
      (E (((u ++ v).map fun p ↦ ι p.1 * a p.2).prod * expandCentered ι E a bs' e) -
        E (opValFlankedProd ι a (u ++ unfoldBlocks ((r, b, cs) :: bs')) e)) -
      (E ((u.map fun p ↦ ι p.1 * a p.2).prod * expandCentered ι E a p₁.1 p₁.2) -
        E (opValFlankedProd ι a (u ++ unfoldBlocks p₁.1) p₁.2)) -
      E (opValFlankedProd ι a (u ++ unfoldBlocks p₁.1) p₁.2) := by
      rw [hprod, map_sub, ← heq_u]; abel
    rw [hdiff, List.length_cons, pow_succ', pow_succ']
    have hb1 : ((2 ^ bs'.length : ℝ) - 1) * K ^ bs'.length * Msum * W ≤
        ((2 ^ bs'.length : ℝ) - 1) * (K * K ^ bs'.length) * Msum * W := by
      have hKle : K ^ bs'.length ≤ K * K ^ bs'.length := by
        simpa using mul_le_mul_of_nonneg_right hK1 (pow_nonneg hK0 _)
      have h2nn : 0 ≤ (2 ^ bs'.length : ℝ) - 1 := sub_nonneg.mpr hpow
      gcongr
    have hb2 : ((2 ^ bs'.length : ℝ) - 1) * K ^ bs'.length * Msum *
        flankedListNormProd (u ++ unfoldBlocks p₁.1) p₁.2 ≤
        ((2 ^ bs'.length : ℝ) - 1) * (K * K ^ bs'.length) * Msum * W := by
      have h2nn : 0 ≤ (2 ^ bs'.length : ℝ) - 1 := sub_nonneg.mpr hpow
      have h12 : ((2 ^ bs'.length : ℝ) - 1) * K ^ bs'.length * Msum *
          flankedListNormProd (u ++ unfoldBlocks p₁.1) p₁.2 ≤
          ((2 ^ bs'.length : ℝ) - 1) * K ^ bs'.length * Msum * (K * W) := by gcongr
      linarith [show ((2 ^ bs'.length : ℝ) - 1) * K ^ bs'.length * Msum * (K * W) =
        ((2 ^ bs'.length : ℝ) - 1) * (K * K ^ bs'.length) * Msum * W by ring]
    have hb3 : Msum * flankedListNormProd (u ++ unfoldBlocks p₁.1) p₁.2 ≤
        (K * K ^ bs'.length) * Msum * W := by
      calc Msum * flankedListNormProd (u ++ unfoldBlocks p₁.1) p₁.2
          ≤ Msum * (K * W) := mul_le_mul_of_nonneg_left hfl_p₁ hMsum
        _ = 1 * K * Msum * W := by ring
        _ ≤ K ^ bs'.length * K * Msum * W := by gcongr
        _ = (K * K ^ bs'.length) * Msum * W := by ring
    calc _ ≤ ‖E (((u ++ v).map fun p ↦ ι p.1 * a p.2).prod * expandCentered ι E a bs' e) -
              E (opValFlankedProd ι a (u ++ unfoldBlocks ((r, b, cs) :: bs')) e)‖ +
            ‖E ((u.map fun p ↦ ι p.1 * a p.2).prod * expandCentered ι E a p₁.1 p₁.2) -
              E (opValFlankedProd ι a (u ++ unfoldBlocks p₁.1) p₁.2)‖ +
            ‖E (opValFlankedProd ι a (u ++ unfoldBlocks p₁.1) p₁.2)‖ :=
          (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ _ := add_le_add (add_le_add (h1.trans hb1) (h2.trans hb2)) (h3.trans hb3)
      _ = _ := by ring
termination_by bs => bs.length
decreasing_by
  · exact Nat.lt_succ_self _
  · rcases bs' with _ | ⟨⟨_, _, _⟩, _⟩ <;> simp [mulLeftBlocks]

/-- **Uniform norm bound for flanked alternating words**: if each `a m` has uniformly bounded
operator-valued moments of every order, then for every `n : ℕ` there exists `M ≥ 0` bounding
`‖E (opValFlankedProd ι a w e)‖ ≤ M * flankedListNormProd w e` for all words `w` of length `n`.
-/
theorem exists_norm_opValFlankedProd_le {ι : B →ₐ[ℂ] A} {E : A →ₗ[ℂ] B}
    [IsBimoduleExpectation ι E] {a : κ → A} (hfree : IsFreelyIndependentElementsOver ι E a)
    (hbound : ∀ k : ℕ, ∃ C : ℝ, ∀ (m : κ) (b : Fin k → B),
      ‖opValMoment ι E (a m) k b‖ ≤ C * ∏ i : Fin k, ‖b i‖) :
    ∀ n : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ (w : List (B × κ)) (e : B),
      w.length = n → ‖E (opValFlankedProd ι a w e)‖ ≤ M * flankedListNormProd w e := by
  classical
  let C : ℕ → ℝ := fun k ↦ max 0 (Classical.choose (hbound k))
  have hC0 (k : ℕ) : 0 ≤ C k := le_max_left 0 _
  have hC (k : ℕ) (m : κ) (b : Fin k → B) :
      ‖opValMoment ι E (a m) k b‖ ≤ C k * ∏ i : Fin k, ‖b i‖ :=
    (Classical.choose_spec (hbound k) m b).trans
      (mul_le_mul_of_nonneg_right (le_max_right 0 _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n'
    · exact ⟨1, zero_le_one, fun w e hw ↦ by
        rw [List.length_eq_zero_iff.mp hw]; simp [opValFlankedProd, flankedListNormProd]⟩
    · choose M hM0 hM using fun r (hr : r < n' + 1) ↦ ih r hr
      let Msum : ℝ := 1 + ∑ r : Fin (n' + 1), M r.1 r.2
      have hMsum : 0 ≤ Msum := add_nonneg zero_le_one (Finset.sum_nonneg fun r _ ↦ hM0 r.1 r.2)
      have hshort (w' : List (B × κ)) (e' : B) (hw' : w'.length < n' + 1) :
          ‖E (opValFlankedProd ι a w' e')‖ ≤ Msum * flankedListNormProd w' e' := by
        have hle : M w'.length hw' ≤ Msum := by
          have := Finset.single_le_sum (f := fun x : Fin (n' + 1) ↦ M x.1 x.2)
            (fun x _ ↦ hM0 x.1 x.2) (Finset.mem_univ ⟨w'.length, hw'⟩); linarith
        exact (hM w'.length hw' w' e' rfl).trans
          (mul_le_mul_of_nonneg_right hle (flankedListNormProd_nonneg _ _))
      let K : ℝ := 1 + ∑ l ∈ Finset.range (n' + 1), C l
      have hK1 : 1 ≤ K := le_add_of_nonneg_right (Finset.sum_nonneg fun l _ ↦ hC0 l)
      refine ⟨(2 ^ (n' + 1) : ℝ) * K ^ (n' + 1) * Msum, by positivity, fun w e hw ↦ ?_⟩
      have hbs_ne : toBlocks w ≠ [] := fun hnil ↦ by
        have h1 := unfoldBlocks_toBlocks w; rw [hnil, unfoldBlocks] at h1
        rw [← h1] at hw; simp at hw
      have hCK : ∀ blk ∈ toBlocks w, C blk.2.2.length ≤ K := fun blk hblk ↦ by
        have hlt : blk.2.2.length < n' + 1 := by
          have h1 := length_cs_lt_unfoldBlocks hblk; rwa [unfoldBlocks_toBlocks w, hw] at h1
        have := Finset.single_le_sum (fun l _ ↦ hC0 l) (Finset.mem_range.mpr hlt); linarith
      have hbd := norm_centered_sub_raw_le hC hMsum hK1 hshort (toBlocks w) [] e
        (by simp [unfoldBlocks_toBlocks w, hw]) hCK
      simp only [List.map_nil, List.prod_nil, one_mul, List.nil_append, unfoldBlocks_toBlocks w,
        apply_expandCentered_eq_zero hfree hbs_ne (toBlocks_isChain w) e, zero_sub, norm_neg]
        at hbd
      have h2le : (2 ^ (toBlocks w).length : ℝ) - 1 ≤ (2 ^ (n' + 1) : ℝ) := by
        have : (2 : ℝ) ^ (toBlocks w).length ≤ 2 ^ (n' + 1) :=
          pow_le_pow_right₀ (by norm_num) (hw ▸ length_toBlocks_le w)
        linarith
      have hKle : K ^ (toBlocks w).length ≤ K ^ (n' + 1) :=
        pow_le_pow_right₀ hK1 (hw ▸ length_toBlocks_le w)
      exact hbd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul h2le hKle (pow_nonneg (zero_le_one.trans hK1) _) (by positivity)) hMsum)
        (flankedListNormProd_nonneg _ _))

/-- **Uniform mixed-moment bound**: if each individual variable `a m` has uniformly bounded
operator-valued moments of every order, then all mixed moments `opValMixedMoment ι E a f c` of a
freely independent family `a` are bounded uniformly in `f`. -/
theorem IsFreelyIndependentElementsOver.exists_norm_opValMixedMoment_le
    {ι : B →ₐ[ℂ] A} {E : A →ₗ[ℂ] B} [IsBimoduleExpectation ι E] {a : κ → A}
    (hfree : IsFreelyIndependentElementsOver ι E a)
    (hbound : ∀ k : ℕ, ∃ C : ℝ, ∀ (m : κ) (b : Fin k → B),
      ‖opValMoment ι E (a m) k b‖ ≤ C * ∏ i : Fin k, ‖b i‖)
    (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (f : Fin (k + 1) → κ) (c : Fin k → B),
      ‖opValMixedMoment ι E a f c‖ ≤ M * ∏ i : Fin k, ‖c i‖ := by
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := exists_norm_opValFlankedProd_le hfree hbound (k + 1)
  refine ⟨M₀ * ‖(1 : B)‖ ^ 2, by positivity, fun f c ↦ ?_⟩
  let w : List (B × κ) := (1, f 0) :: List.ofFn fun i : Fin k ↦ (c i, f i.succ)
  have heval : opValFlankedProd ι a w 1 =
      a (f 0) * (List.ofFn fun i : Fin k ↦ ι (c i) * a (f i.succ)).prod := by
    simp [opValFlankedProd, w, List.map_ofFn, Function.comp_def]
  have hnorm_prod : flankedListNormProd w 1 = ‖(1 : B)‖ ^ 2 * ∏ i : Fin k, ‖c i‖ := by
    simp only [flankedListNormProd, w, List.map_cons, List.map_ofFn, List.prod_cons,
      show (List.ofFn ((fun x : B × κ ↦ ‖x.1‖) ∘ fun i : Fin k ↦ (c i, f i.succ))).prod =
        ∏ i : Fin k, ‖c i‖ by rw [List.prod_ofFn]; rfl]; ring
  rw [opValMixedMoment_def, ← heval]
  exact (hM₀ w 1 (by simp [w])).trans_eq (by rw [hnorm_prod]; ring)

end BlockNorms

end UniformMixedMomentBound

end ProbabilityTheory

end
