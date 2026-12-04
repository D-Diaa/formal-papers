/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Hyperstructure.FuzzyKrasnerIdeal

/-!
# Direct Products of Krasner $F^{(m,n)}$-Hyperrings

This module constructs direct products of Krasner $F^{(m,n)}$-hyperrings under the componentwise
minimum fuzzy product `(μ₁ ⊗ μ₂)(a, b) = min {μ₁(a), μ₂(b)}` on top of
`PaperLib.Algebra.Hyperstructure.FuzzyKrasnerIdeal`, all proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Componentwise minimum fuzzy product (`PaperLib.FuzzyHyperstructure.prodLFuzzy`)**:
   definition, pointwise evaluation, monotonicity, bottom absorption, support factorization
   `supp_prodLFuzzy`, non-nullness `prodLFuzzy_ne_bot`, evaluation factorization
   `eval_prodLFuzzy`, and associativity-term factorization `assocTerm_prodLFuzzy`.
2. **Product instances (`Prod.instCanonicalFHypergroup`, `Prod.instFSemigroup`,
   `Prod.instKrasnerFHyperring`, `Prod.instCommKrasnerFHyperring`)**: canonical $F^m$-hypergroup,
   $F^n$-semigroup, and (commutative) Krasner $F^{(m,n)}$-hyperring instances on `R₁ × R₂`,
   together with componentwise evaluation laws for `hadd`, `fhop`, `zero`, `inv`, and `mulVal`.
3. **Coordinate projections and product $F$-hyperideals (`FHyperringHom.fst`,
   `FHyperringHom.snd`, `FHyperideal.prodLeft`, `FHyperideal.prodRight`)**: canonical
   coordinate projection homomorphisms and left/right product $F$-hyperideals `I₁ × R₂` and
   `R₁ × I₂`.

## Main definitions

* `PaperLib.FuzzyHyperstructure.prodLFuzzy`: componentwise minimum fuzzy product on `R₁ × R₂`.
* `PaperLib.FuzzyHyperstructure.Prod.instCanonicalFHypergroup`,
  `PaperLib.FuzzyHyperstructure.Prod.instFSemigroup`,
  `PaperLib.FuzzyHyperstructure.Prod.instKrasnerFHyperring`,
  `PaperLib.FuzzyHyperstructure.Prod.instCommKrasnerFHyperring`: product hyperstructure
  instances on `R₁ × R₂`.
* `PaperLib.FuzzyHyperstructure.FHyperringHom.fst`,
  `PaperLib.FuzzyHyperstructure.FHyperringHom.snd`: coordinate projection homomorphisms.
* `PaperLib.FuzzyHyperstructure.FHyperideal.prodLeft`,
  `PaperLib.FuzzyHyperstructure.FHyperideal.prodRight`: left and right product $F$-hyperideals.

## Main results

* `PaperLib.FuzzyHyperstructure.supp_prodLFuzzy`,
  `PaperLib.FuzzyHyperstructure.prodLFuzzy_ne_bot`,
  `PaperLib.FuzzyHyperstructure.eval_prodLFuzzy`,
  `PaperLib.FuzzyHyperstructure.assocTerm_prodLFuzzy`: support, non-nullness, evaluation, and
  associativity-term factorizations for `prodLFuzzy`.
* `PaperLib.FuzzyHyperstructure.prod_hadd`, `PaperLib.FuzzyHyperstructure.prod_fhop`,
  `PaperLib.FuzzyHyperstructure.prod_zero`, `PaperLib.FuzzyHyperstructure.prod_inv`,
  `PaperLib.FuzzyHyperstructure.prod_mulVal`: componentwise operation formulas on `R₁ × R₂`.
* `PaperLib.FuzzyHyperstructure.FHyperringHom.fst_apply`,
  `PaperLib.FuzzyHyperstructure.FHyperringHom.snd_apply`,
  `PaperLib.FuzzyHyperstructure.FHyperideal.coe_prodLeft`,
  `PaperLib.FuzzyHyperstructure.FHyperideal.mem_prodLeft`,
  `PaperLib.FuzzyHyperstructure.FHyperideal.coe_prodRight`,
  `PaperLib.FuzzyHyperstructure.FHyperideal.mem_prodRight`: projection and product-ideal laws.

## References

* V. Leoreanu-Fotea and B. Davvaz, *Fuzzy hyperrings*, Fuzzy Sets and Systems **160** (2008),
  no. 16, 2366–2378, `doi:10.1016/j.fss.2008.11.007`.
* B. Davvaz, *Fuzzy Krasner $(m,n)$-hyperrings*, Computers & Mathematics with Applications
  **59** (2010), no. 12, 3879–3891, `doi:10.1016/j.camwa.2010.04.025`.
* P. Corsini and V. Leoreanu, *Applications of Hyperstructure Theory*, Springer, 2003,
  `doi:10.1007/978-1-4757-3714-1`.
* B. Davvaz, *Polygroup Theory and Related Systems*, World Scientific, 2012,
  `doi:10.1142/8593`.

## Tags

hyperstructure, fuzzy hyperring, Krasner hyperring, direct product, hyperideal
-/

public section

namespace PaperLib.FuzzyHyperstructure

open _root_.FuzzySet _root_.FuzzySet.LFuzzySet PaperLib.FuzzySet.LFuzzySet
open _root_.FuzzyHyperstructure

section ProductFHyperring

/-- Componentwise minimum product of two unit-interval fuzzy sets
`(μ₁ ⊗ μ₂)(a, b) = min {μ₁(a), μ₂(b)}`. -/
@[expose] def prodLFuzzy {R₁ R₂ : Type*}
    (μ₁ : LFuzzySet unitInterval R₁) (μ₂ : LFuzzySet unitInterval R₂) :
    LFuzzySet unitInterval (R₁ × R₂) :=
  ⟨fun p ↦ μ₁ p.1 ⊓ μ₂ p.2⟩

/-- Definitional unfolding of `PaperLib.FuzzyHyperstructure.prodLFuzzy`. -/
lemma prodLFuzzy_def {R₁ R₂ : Type*}
    (μ₁ : LFuzzySet unitInterval R₁) (μ₂ : LFuzzySet unitInterval R₂) :
    prodLFuzzy μ₁ μ₂ = ⟨fun p ↦ μ₁ p.1 ⊓ μ₂ p.2⟩ := rfl

/-- Pointwise evaluation of `prodLFuzzy`. -/
@[simp, grind =] lemma prodLFuzzy_apply {R₁ R₂ : Type*}
    (μ₁ : LFuzzySet unitInterval R₁) (μ₂ : LFuzzySet unitInterval R₂) (p : R₁ × R₂) :
    prodLFuzzy μ₁ μ₂ p = μ₁ p.1 ⊓ μ₂ p.2 := rfl

/-- Monotonicity of `prodLFuzzy` in both fuzzy-set arguments. -/
@[gcongr] theorem prodLFuzzy_mono {R₁ R₂ : Type*}
    {μ₁ ν₁ : LFuzzySet unitInterval R₁} {μ₂ ν₂ : LFuzzySet unitInterval R₂}
    (h₁ : μ₁ ≤ ν₁) (h₂ : μ₂ ≤ ν₂) :
    prodLFuzzy μ₁ μ₂ ≤ prodLFuzzy ν₁ ν₂ :=
  fun p ↦ inf_le_inf (h₁ p.1) (h₂ p.2)

/-- Bottom absorption on the left for `prodLFuzzy`. -/
@[simp] theorem prodLFuzzy_bot_left {R₁ R₂ : Type*} (μ₂ : LFuzzySet unitInterval R₂) :
    prodLFuzzy (⊥ : LFuzzySet unitInterval R₁) μ₂ = ⊥ := by
  refine LFuzzySet.ext (funext fun p ↦ ?_)
  change (⊥ : unitInterval) ⊓ μ₂ p.2 = ⊥
  exact bot_inf_eq _

/-- Bottom absorption on the right for `prodLFuzzy`. -/
@[simp] theorem prodLFuzzy_bot_right {R₁ R₂ : Type*} (μ₁ : LFuzzySet unitInterval R₁) :
    prodLFuzzy μ₁ (⊥ : LFuzzySet unitInterval R₂) = ⊥ := by
  refine LFuzzySet.ext (funext fun p ↦ ?_)
  change μ₁ p.1 ⊓ (⊥ : unitInterval) = ⊥
  exact inf_bot_eq _

/-- Support of `prodLFuzzy μ₁ μ₂` is `supp μ₁ ×ˢ supp μ₂`. -/
@[simp, grind =] theorem supp_prodLFuzzy {R₁ R₂ : Type*}
    (μ₁ : LFuzzySet unitInterval R₁) (μ₂ : LFuzzySet unitInterval R₂) :
    supp (prodLFuzzy μ₁ μ₂) = supp μ₁ ×ˢ supp μ₂ := by
  ext p
  simp only [mem_supp_iff_pos, prodLFuzzy_apply, Set.mem_prod, lt_inf_iff]

/-- Non-nullness of `prodLFuzzy` on nonzero fuzzy sets. -/
theorem prodLFuzzy_ne_bot {R₁ R₂ : Type*}
    {μ₁ : LFuzzySet unitInterval R₁} {μ₂ : LFuzzySet unitInterval R₂}
    (h₁ : μ₁ ≠ ⊥) (h₂ : μ₂ ≠ ⊥) : prodLFuzzy μ₁ μ₂ ≠ ⊥ := by
  rw [← supp_nonempty_iff, supp_prodLFuzzy]
  exact Set.Nonempty.prod (supp_nonempty h₁) (supp_nonempty h₂)

/-- Crisp singleton on a product splits as `prodLFuzzy` of crisp singletons. -/
lemma crisp_singleton_prod {R₁ R₂ : Type*} (p : R₁ × R₂) :
    crisp {p} = prodLFuzzy (crisp {p.1}) (crisp {p.2}) := by
  classical
  refine LFuzzySet.ext (funext fun q ↦ ?_)
  simp only [crisp_apply, prodLFuzzy_apply, Set.mem_singleton_iff, Prod.ext_iff]
  by_cases h1 : q.1 = p.1 <;> by_cases h2 : q.2 = p.2 <;> simp [h1, h2]

/-- Evaluation of a componentwise `prodLFuzzy` $k$-ary hyperoperation on `prodLFuzzy` tuples
factors cleanly as `prodLFuzzy` of component evaluations. -/
theorem eval_prodLFuzzy {k : ℕ} {R₁ R₂ : Type*}
    (op₁ : (Fin k → R₁) → LFuzzySet unitInterval R₁)
    (op₂ : (Fin k → R₂) → LFuzzySet unitInterval R₂)
    (ν₁ : Fin k → LFuzzySet unitInterval R₁)
    (ν₂ : Fin k → LFuzzySet unitInterval R₂) :
    eval (fun x : Fin k → R₁ × R₂ ↦ prodLFuzzy (op₁ (Prod.fst ∘ x)) (op₂ (Prod.snd ∘ x)))
      (fun j ↦ prodLFuzzy (ν₁ j) (ν₂ j)) =
      prodLFuzzy (eval op₁ ν₁) (eval op₂ ν₂) := by
  refine LFuzzySet.ext (funext fun p ↦ ?_)
  rw [eval_def, prodLFuzzy_apply, eval_def, eval_def]
  simp_rw [LFuzzySet.iSup_apply, prodLFuzzy_apply]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun c hc ↦ ?_
    refine inf_le_inf ?_ ?_
    · exact le_iSup₂_of_le (Prod.fst ∘ c) (fun j ↦ (supp_prodLFuzzy _ _ ▸ hc j).1) le_rfl
    · exact le_iSup₂_of_le (Prod.snd ∘ c) (fun j ↦ (supp_prodLFuzzy _ _ ▸ hc j).2) le_rfl
  · rw [iSup_inf_eq]
    refine iSup_le fun a₁ ↦ ?_
    rw [iSup_inf_eq]
    refine iSup_le fun ha₁ ↦ ?_
    rw [inf_iSup_eq]
    refine iSup_le fun a₂ ↦ ?_
    rw [inf_iSup_eq]
    refine iSup_le fun ha₂ ↦ ?_
    refine le_iSup₂_of_le (fun j ↦ (a₁ j, a₂ j)) (fun j ↦ ?_) le_rfl
    rw [supp_prodLFuzzy]
    exact ⟨ha₁ j, ha₂ j⟩

/-- Associativity term `assocTerm` of a componentwise fuzzy product operation factors as
`prodLFuzzy` of the component `assocTerm`s. -/
theorem assocTerm_prodLFuzzy {k : ℕ} {R₁ R₂ : Type*}
    (op₁ : (Fin k → R₁) → LFuzzySet unitInterval R₁)
    (op₂ : (Fin k → R₂) → LFuzzySet unitInterval R₂)
    (i : Fin k) (a : Fin (2 * k - 1) → R₁ × R₂) :
    assocTerm (fun x : Fin k → R₁ × R₂ ↦ prodLFuzzy (op₁ (Prod.fst ∘ x)) (op₂ (Prod.snd ∘ x)))
      i a =
      prodLFuzzy (assocTerm op₁ i (Prod.fst ∘ a)) (assocTerm op₂ i (Prod.snd ∘ a)) := by
  rw [assocTerm_def, assocTerm_def, assocTerm_def]
  let ν₁ : Fin k → LFuzzySet unitInterval R₁ := fun r ↦
    if r < i then crisp {(a ⟨r.val, by have := r.isLt; have := i.isLt; omega⟩).1}
    else if r = i then op₁ (Prod.fst ∘ innerSlice i a)
    else crisp {(a ⟨k - 1 + r.val, by have := r.isLt; omega⟩).1}
  let ν₂ : Fin k → LFuzzySet unitInterval R₂ := fun r ↦
    if r < i then crisp {(a ⟨r.val, by have := r.isLt; have := i.isLt; omega⟩).2}
    else if r = i then op₂ (Prod.snd ∘ innerSlice i a)
    else crisp {(a ⟨k - 1 + r.val, by have := r.isLt; omega⟩).2}
  have hvec : (fun r : Fin k ↦
      if r < i then crisp {a ⟨r.val, by have := r.isLt; have := i.isLt; omega⟩}
      else if r = i then prodLFuzzy (op₁ (Prod.fst ∘ innerSlice i a))
        (op₂ (Prod.snd ∘ innerSlice i a))
      else crisp {a ⟨k - 1 + r.val, by have := r.isLt; omega⟩}) =
      fun r ↦ prodLFuzzy (ν₁ r) (ν₂ r) := by
    ext r
    by_cases h1 : r < i
    · simp [ν₁, ν₂, h1, crisp_singleton_prod]
    · by_cases h2 : r = i
      · subst h2
        have hlt : ¬ r < r := lt_irrefl r
        simp only [ν₁, ν₂, hlt, ↓reduceIte]
      · simp [ν₁, ν₂, h1, h2, crisp_singleton_prod]
  have h1 : innerSlice i (Prod.fst ∘ a) = Prod.fst ∘ innerSlice i a := rfl
  have h2 : innerSlice i (Prod.snd ∘ a) = Prod.snd ∘ innerSlice i a := rfl
  rw [hvec, h1, h2]
  exact eval_prodLFuzzy op₁ op₂ ν₁ ν₂

section ProdInstances

variable {m n : ℕ} {R₁ R₂ : Type*}

private lemma fst_comp_singleVec {k : ℕ} (i : Fin k) (p z : R₁ × R₂) :
    Prod.fst ∘ singleVec i p z = singleVec i p.1 z.1 := by
  ext r
  by_cases hr : r = i <;> simp [singleVec_def, hr]

private lemma snd_comp_singleVec {k : ℕ} (i : Fin k) (p z : R₁ × R₂) :
    Prod.snd ∘ singleVec i p z = singleVec i p.2 z.2 := by
  ext r
  by_cases hr : r = i <;> simp [singleVec_def, hr]

private lemma fst_comp_pairVec {k : ℕ} (p q z : R₁ × R₂) :
    Prod.fst ∘ pairVec (m := k) p q z = pairVec (m := k) p.1 q.1 z.1 := by
  ext r
  by_cases hr0 : r.val = 0 <;> by_cases hr1 : r.val = 1 <;> simp [pairVec_def, hr0, hr1]

private lemma snd_comp_pairVec {k : ℕ} (p q z : R₁ × R₂) :
    Prod.snd ∘ pairVec (m := k) p q z = pairVec (m := k) p.2 q.2 z.2 := by
  ext r
  by_cases hr0 : r.val = 0 <;> by_cases hr1 : r.val = 1 <;> simp [pairVec_def, hr0, hr1]

/-- Componentwise canonical $F^m$-hypergroup on `R₁ × R₂`. -/
@[instance_reducible] instance Prod.instCanonicalFHypergroup
    [CanonicalFHypergroup m R₁] [CanonicalFHypergroup m R₂] :
    CanonicalFHypergroup m (R₁ × R₂) where
  hadd x := prodLFuzzy
    (CanonicalFHypergroup.hadd (Prod.fst ∘ x))
    (CanonicalFHypergroup.hadd (Prod.snd ∘ x))
  hadd_ne_bot x := prodLFuzzy_ne_bot
    (CanonicalFHypergroup.hadd_ne_bot _) (CanonicalFHypergroup.hadd_ne_bot _)
  two_le_add := CanonicalFHypergroup.two_le_add (m := m) R₁
  hadd_assoc i j a := by
    rw [assocTerm_prodLFuzzy, assocTerm_prodLFuzzy,
      CanonicalFHypergroup.hadd_assoc i j (Prod.fst ∘ a),
      CanonicalFHypergroup.hadd_assoc i j (Prod.snd ∘ a)]
  hadd_comm a σ := by
    change prodLFuzzy (CanonicalFHypergroup.hadd ((Prod.fst ∘ a) ∘ σ))
      (CanonicalFHypergroup.hadd ((Prod.snd ∘ a) ∘ σ)) = _
    rw [CanonicalFHypergroup.hadd_comm, CanonicalFHypergroup.hadd_comm]
  zero := (CanonicalFHypergroup.zero m, CanonicalFHypergroup.zero m)
  inv p := (CanonicalFHypergroup.inv m p.1, CanonicalFHypergroup.inv m p.2)
  supp_hadd_zero p := by
    change supp (prodLFuzzy _ _) = {p}
    rw [supp_prodLFuzzy, fst_comp_singleVec, snd_comp_singleVec,
      CanonicalFHypergroup.supp_hadd_zero, CanonicalFHypergroup.supp_hadd_zero]
    ext q
    simp [Prod.ext_iff]
  zero_mem_hadd_inv p := by
    change _ ∈ supp (prodLFuzzy _ _)
    rw [supp_prodLFuzzy, fst_comp_pairVec, snd_comp_pairVec]
    exact ⟨CanonicalFHypergroup.zero_mem_hadd_inv p.1,
      CanonicalFHypergroup.zero_mem_hadd_inv p.2⟩
  hadd_rev a y i hy := by
    change y ∈ supp (prodLFuzzy _ _) at hy
    rw [supp_prodLFuzzy] at hy
    change a i ∈ supp (prodLFuzzy _ _)
    rw [supp_prodLFuzzy, Function.comp_update, Function.comp_update]
    exact ⟨CanonicalFHypergroup.hadd_rev (Prod.fst ∘ a) y.1 i hy.1,
      CanonicalFHypergroup.hadd_rev (Prod.snd ∘ a) y.2 i hy.2⟩

/-- Componentwise $F^n$-semigroup on `R₁ × R₂`. -/
@[instance_reducible] instance Prod.instFSemigroup
    [FSemigroup n R₁] [FSemigroup n R₂] : FSemigroup n (R₁ × R₂) where
  fhop x := prodLFuzzy
    (FSemihypergroup.fhop (Prod.fst ∘ x))
    (FSemihypergroup.fhop (Prod.snd ∘ x))
  fhop_ne_bot x := prodLFuzzy_ne_bot
    (FSemihypergroup.fhop_ne_bot _) (FSemihypergroup.fhop_ne_bot _)
  one_le := FSemihypergroup.one_le (n := n) (G := R₁)
  fhop_assoc i j a := by
    rw [assocTerm_prodLFuzzy, assocTerm_prodLFuzzy,
      FSemihypergroup.fhop_assoc i j (Prod.fst ∘ a),
      FSemihypergroup.fhop_assoc i j (Prod.snd ∘ a)]
  fhop_singleValued x p hp q hq := by
    change p ∈ supp (prodLFuzzy _ _) at hp
    change q ∈ supp (prodLFuzzy _ _) at hq
    rw [supp_prodLFuzzy] at hp hq
    ext
    · exact FSemigroup.fhop_singleValued _ hp.1 hq.1
    · exact FSemigroup.fhop_singleValued _ hp.2 hq.2

/-- Product Krasner $F^{(m,n)}$-hyperring `(R₁ × R₂, f_⊗, g_⊗)`. -/
@[instance_reducible] instance Prod.instKrasnerFHyperring
    [KrasnerFHyperring m n R₁] [KrasnerFHyperring m n R₂] :
    KrasnerFHyperring m n (R₁ × R₂) where
  __ := Prod.instCanonicalFHypergroup
  __ := Prod.instFSemigroup
  two_le_mul := KrasnerFHyperring.two_le_mul (m := m) (n := n) (R := R₁)
  hmul_hadd i x a := by
    let ν₁ : Fin n → LFuzzySet unitInterval R₁ := Function.update
      (fun j ↦ crisp {(x j).1}) i (CanonicalFHypergroup.hadd (Prod.fst ∘ a))
    let ν₂ : Fin n → LFuzzySet unitInterval R₂ := Function.update
      (fun j ↦ crisp {(x j).2}) i (CanonicalFHypergroup.hadd (Prod.snd ∘ a))
    have hLvec : Function.update (fun j ↦ crisp {x j}) i
        (prodLFuzzy (CanonicalFHypergroup.hadd (Prod.fst ∘ a))
          (CanonicalFHypergroup.hadd (Prod.snd ∘ a))) =
        fun j ↦ prodLFuzzy (ν₁ j) (ν₂ j) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp [ν₁, ν₂]
      · simp [ν₁, ν₂, Function.update_of_ne hj, crisp_singleton_prod]
    let μ₁ : Fin m → LFuzzySet unitInterval R₁ :=
      fun k ↦ FSemihypergroup.fhop (Function.update (Prod.fst ∘ x) i (a k).1)
    let μ₂ : Fin m → LFuzzySet unitInterval R₂ :=
      fun k ↦ FSemihypergroup.fhop (Function.update (Prod.snd ∘ x) i (a k).2)
    have hRvec : (fun k : Fin m ↦ prodLFuzzy
        (FSemihypergroup.fhop (Prod.fst ∘ Function.update x i (a k)))
        (FSemihypergroup.fhop (Prod.snd ∘ Function.update x i (a k)))) =
        fun k ↦ prodLFuzzy (μ₁ k) (μ₂ k) := by
      ext k
      simp only [Function.comp_update]
      rfl
    change eval (fun y ↦ prodLFuzzy (FSemihypergroup.fhop (Prod.fst ∘ y))
        (FSemihypergroup.fhop (Prod.snd ∘ y)))
      (Function.update (fun j ↦ crisp {x j}) i
        (prodLFuzzy (CanonicalFHypergroup.hadd (Prod.fst ∘ a))
          (CanonicalFHypergroup.hadd (Prod.snd ∘ a)))) =
      eval (fun y ↦ prodLFuzzy (CanonicalFHypergroup.hadd (Prod.fst ∘ y))
        (CanonicalFHypergroup.hadd (Prod.snd ∘ y)))
      (fun k ↦ prodLFuzzy
        (FSemihypergroup.fhop (Prod.fst ∘ Function.update x i (a k)))
        (FSemihypergroup.fhop (Prod.snd ∘ Function.update x i (a k))))
    rw [hLvec, hRvec, eval_prodLFuzzy, eval_prodLFuzzy]
    congr 1
    · exact KrasnerFHyperring.hmul_hadd i (Prod.fst ∘ x) (Prod.fst ∘ a)
    · exact KrasnerFHyperring.hmul_hadd i (Prod.snd ∘ x) (Prod.snd ∘ a)
  zero_hmul x i hi := by
    have hi1 : (Prod.fst ∘ x) i = CanonicalFHypergroup.zero m := congrArg Prod.fst hi
    have hi2 : (Prod.snd ∘ x) i = CanonicalFHypergroup.zero m := congrArg Prod.snd hi
    change supp (prodLFuzzy _ _) = {(CanonicalFHypergroup.zero m, CanonicalFHypergroup.zero m)}
    rw [supp_prodLFuzzy,
      KrasnerFHyperring.zero_hmul (Prod.fst ∘ x) i hi1,
      KrasnerFHyperring.zero_hmul (Prod.snd ∘ x) i hi2]
    ext p
    simp [Prod.ext_iff]

/-- Commutative product Krasner $F^{(m,n)}$-hyperring `(R₁ × R₂, f_⊗, g_⊗)`. -/
@[instance_reducible] instance Prod.instCommKrasnerFHyperring
    [CommKrasnerFHyperring m n R₁] [CommKrasnerFHyperring m n R₂] :
    CommKrasnerFHyperring m n (R₁ × R₂) where
  __ := Prod.instKrasnerFHyperring
  hmul_comm x σ := by
    change prodLFuzzy (FSemihypergroup.fhop ((Prod.fst ∘ x) ∘ σ))
      (FSemihypergroup.fhop ((Prod.snd ∘ x) ∘ σ)) = _
    rw [CommKrasnerFHyperring.hmul_comm, CommKrasnerFHyperring.hmul_comm]
    rfl

/-- Hyperaddition on `R₁ × R₂` computes componentwise via `prodLFuzzy`. -/
@[simp] theorem prod_hadd [CanonicalFHypergroup m R₁] [CanonicalFHypergroup m R₂]
    (x : Fin m → R₁ × R₂) :
    CanonicalFHypergroup.hadd x =
      prodLFuzzy (CanonicalFHypergroup.hadd (Prod.fst ∘ x))
        (CanonicalFHypergroup.hadd (Prod.snd ∘ x)) := rfl

/-- Hypermultiplication on `R₁ × R₂` computes componentwise via `prodLFuzzy`. -/
@[simp] theorem prod_fhop [FSemigroup n R₁] [FSemigroup n R₂]
    (x : Fin n → R₁ × R₂) :
    FSemihypergroup.fhop x =
      prodLFuzzy (FSemihypergroup.fhop (Prod.fst ∘ x))
        (FSemihypergroup.fhop (Prod.snd ∘ x)) := rfl

/-- Additive identity on `R₁ × R₂` is `(zero m, zero m)`. -/
@[simp] theorem prod_zero [CanonicalFHypergroup m R₁] [CanonicalFHypergroup m R₂] :
    (CanonicalFHypergroup.zero m : R₁ × R₂) =
      (CanonicalFHypergroup.zero m, CanonicalFHypergroup.zero m) := rfl

/-- Additive inverse on `R₁ × R₂` computes componentwise. -/
@[simp] theorem prod_inv [CanonicalFHypergroup m R₁] [CanonicalFHypergroup m R₂]
    (p : R₁ × R₂) :
    CanonicalFHypergroup.inv m p =
      (CanonicalFHypergroup.inv m p.1, CanonicalFHypergroup.inv m p.2) := rfl

/-- Product `mulVal` splits componentwise on `R₁ × R₂`. -/
@[simp] theorem prod_mulVal [KrasnerFHyperring m n R₁] [KrasnerFHyperring m n R₂]
    (x : Fin n → R₁ × R₂) :
    FSemigroup.mulVal x =
      (FSemigroup.mulVal (Prod.fst ∘ x), FSemigroup.mulVal (Prod.snd ∘ x)) := by
  have hm := FSemigroup.mulVal_mem_supp x
  rw [prod_fhop, supp_prodLFuzzy, FSemigroup.supp_fhop_eq_singleton,
    FSemigroup.supp_fhop_eq_singleton] at hm
  exact Prod.ext hm.1 hm.2

/-- First projection homomorphism `R₁ × R₂ → R₁`. -/
@[expose] def FHyperringHom.fst (m n : ℕ) (R₁ R₂ : Type*)
    [KrasnerFHyperring m n R₁] [KrasnerFHyperring m n R₂] :
    FHyperringHom m n (R₁ × R₂) R₁ where
  toFun := Prod.fst
  map_zero' := rfl
  map_hadd' x := by
    rw [prod_hadd, supp_prodLFuzzy]
    exact Set.fst_image_prod _ (supp_nonempty (CanonicalFHypergroup.hadd_ne_bot _))
  map_fhop' x := by
    rw [prod_fhop, supp_prodLFuzzy]
    exact Set.fst_image_prod _ (supp_nonempty (FSemihypergroup.fhop_ne_bot _))

/-- Pointwise evaluation of `FHyperringHom.fst`. -/
@[simp] theorem FHyperringHom.fst_apply [KrasnerFHyperring m n R₁] [KrasnerFHyperring m n R₂]
    (p : R₁ × R₂) : FHyperringHom.fst m n R₁ R₂ p = p.1 := rfl

/-- Second projection homomorphism `R₁ × R₂ → R₂`. -/
@[expose] def FHyperringHom.snd (m n : ℕ) (R₁ R₂ : Type*)
    [KrasnerFHyperring m n R₁] [KrasnerFHyperring m n R₂] :
    FHyperringHom m n (R₁ × R₂) R₂ where
  toFun := Prod.snd
  map_zero' := rfl
  map_hadd' x := by
    rw [prod_hadd, supp_prodLFuzzy]
    exact Set.snd_image_prod (supp_nonempty (CanonicalFHypergroup.hadd_ne_bot _)) _
  map_fhop' x := by
    rw [prod_fhop, supp_prodLFuzzy]
    exact Set.snd_image_prod (supp_nonempty (FSemihypergroup.fhop_ne_bot _)) _

/-- Pointwise evaluation of `FHyperringHom.snd`. -/
@[simp] theorem FHyperringHom.snd_apply [KrasnerFHyperring m n R₁] [KrasnerFHyperring m n R₂]
    (p : R₁ × R₂) : FHyperringHom.snd m n R₁ R₂ p = p.2 := rfl

end ProdInstances

section ProdIdeal

variable {m n : ℕ}

/-- Left product $F$-hyperideal `I₁ ×ˢ Set.univ` in `R₁ × R₂`. -/
@[expose] def FHyperideal.prodLeft {R₁ : Type*} [KrasnerFHyperring m n R₁]
    (I₁ : FHyperideal m n R₁) (R₂ : Type*) [KrasnerFHyperring m n R₂] :
    FHyperideal m n (R₁ × R₂) :=
  I₁.comap (FHyperringHom.fst m n R₁ R₂)

/-- Carrier of `FHyperideal.prodLeft I₁ R₂` as a product set. -/
@[simp] theorem FHyperideal.coe_prodLeft {R₁ : Type*} [KrasnerFHyperring m n R₁]
    (I₁ : FHyperideal m n R₁) (R₂ : Type*) [KrasnerFHyperring m n R₂] :
    ((FHyperideal.prodLeft I₁ R₂ : FHyperideal m n (R₁ × R₂)) : Set (R₁ × R₂)) =
      (I₁ : Set R₁) ×ˢ (Set.univ : Set R₂) := by
  ext p
  simp [FHyperideal.prodLeft]

/-- Membership in `FHyperideal.prodLeft I₁ R₂` reduces to membership in `I₁` on `p.1`. -/
@[simp, grind =] theorem FHyperideal.mem_prodLeft {R₁ R₂ : Type*}
    [KrasnerFHyperring m n R₁] [KrasnerFHyperring m n R₂]
    {I₁ : FHyperideal m n R₁} {p : R₁ × R₂} :
    p ∈ FHyperideal.prodLeft I₁ R₂ ↔ p.1 ∈ I₁ := Iff.rfl

/-- Right product $F$-hyperideal `Set.univ ×ˢ I₂` in `R₁ × R₂`. -/
@[expose] def FHyperideal.prodRight (R₁ : Type*) [KrasnerFHyperring m n R₁]
    {R₂ : Type*} [KrasnerFHyperring m n R₂] (I₂ : FHyperideal m n R₂) :
    FHyperideal m n (R₁ × R₂) :=
  I₂.comap (FHyperringHom.snd m n R₁ R₂)

/-- Carrier of `FHyperideal.prodRight R₁ I₂` as a product set. -/
@[simp] theorem FHyperideal.coe_prodRight (R₁ : Type*) [KrasnerFHyperring m n R₁]
    {R₂ : Type*} [KrasnerFHyperring m n R₂] (I₂ : FHyperideal m n R₂) :
    ((FHyperideal.prodRight R₁ I₂ : FHyperideal m n (R₁ × R₂)) : Set (R₁ × R₂)) =
      (Set.univ : Set R₁) ×ˢ (I₂ : Set R₂) := by
  ext p
  simp [FHyperideal.prodRight]

/-- Membership in `FHyperideal.prodRight R₁ I₂` reduces to membership in `I₂` on `p.2`. -/
@[simp, grind =] theorem FHyperideal.mem_prodRight {R₁ R₂ : Type*}
    [KrasnerFHyperring m n R₁] [KrasnerFHyperring m n R₂]
    {I₂ : FHyperideal m n R₂} {p : R₁ × R₂} :
    p ∈ FHyperideal.prodRight R₁ I₂ ↔ p.2 ∈ I₂ := Iff.rfl

end ProdIdeal

end ProductFHyperring

end PaperLib.FuzzyHyperstructure
