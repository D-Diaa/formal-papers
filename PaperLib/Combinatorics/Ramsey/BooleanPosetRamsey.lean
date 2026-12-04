module

public import PaperLib.Combinatorics.Ramsey.BooleanEmbedding
public import PaperLib.Order.PartialOrder.SeriesParallel.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Order.Monotone.ErdosSzekeres
import PaperLib.Order.UpperLower.Dilworth
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Two-Color Poset Ramsey Numbers, $\Lambda$-vs-$Q_n$, and Antichain-vs-$Q_n$ Bounds

Two-color poset Ramsey theory in `namespace Order` built on
`PaperLib.Combinatorics.Ramsey.BooleanEmbedding`,
`PaperLib.Order.PartialOrder.SeriesParallel.Basic`,
`PaperLib.Order.UpperLower.Dilworth`, and `PaperLib.Order.Monotone.ErdosSzekeres`:

1. **Two-color poset Ramsey number (`Order.twoColorPosetRamsey`)**: Asymmetric specialization
   `posetRamsey (fun b : Bool ↦ if b then P₂ else P₁)` with threshold characterizations, color
   symmetry, diagonal bridge to `Order.posetRamseyDiag 2`, isomorphism invariance, embedding
   monotonicity, chain-vs-cube bound `n + t - 1`, exact `Fin 1` evaluation, and the
   Axenovich–Walzer multi-layer bound `posetDepth P * n + booleanDim P`.
2. **Axenovich–Winter $\Lambda$-vs-$Q_n$ upper bound**: `2 ^ n < k !` implies
   `twoColorPosetRamsey (FanPoset 2) (Finset (Fin n)) ≤ n + k`, the elementary factorial bound
   `m ^ m ≤ (2 * m)!`, and the resulting `O(n / Real.log n)` excess bound and `=O[Filter.atTop]`
   asymptotic.
3. **Winter antichain-vs-$Q_n$ bounds**: Exact asymptotic evaluation
   `twoColorPosetRamsey (AntichainPoset (Fin t)) (Finset (Fin n)) = n + 3` for `t ≥ 3` and large
   `n`, combining good-Boolean-embedding lower bounds for `t = 2, 3` with the Dilworth +
   iterated Erdős–Szekeres + Boolean-interval upper bound `≤ n + 3`.
4. **Nontrivial exact witnesses**: `twoColorPosetRamsey (Fin 2) (Finset (Fin 1)) = 2`,
   `twoColorPosetRamsey (Fin 3) (Finset (Fin 1)) = 3`, and
   `twoColorPosetRamsey (AntichainPoset (Fin 2)) (Finset (Fin 1)) = 3`.

## Main declarations

- `Order.twoColorPosetRamsey`, `Order.twoColorPosetRamsey_def`,
  `Order.isPosetRamsey_twoColorPosetRamsey`, `Order.twoColorPosetRamsey_le_iff`,
  `Order.le_twoColorPosetRamsey_iff`, `Order.lt_twoColorPosetRamsey_iff`,
  `Order.twoColorPosetRamsey_symm`, `Order.twoColorPosetRamsey_diag`,
  `Order.twoColorPosetRamsey_congr`, `Order.twoColorPosetRamsey_le_of_orderEmbedding`,
  `Order.twoColorPosetRamsey_fin_le_add`, `Order.twoColorPosetRamsey_fin_one_right`,
  `Order.twoColorPosetRamsey_le_posetDepth_mul_add_booleanDim`.
- `Order.twoColorPosetRamsey_fanPoset_two_le_of_pow_lt_factorial`,
  `Order.exists_C_pos_twoColorPosetRamsey_fanPoset_two_le`,
  `Order.twoColorPosetRamsey_fanPoset_two_sub_isBigO`.
- `Order.le_twoColorPosetRamsey_antichainPoset_two`,
  `Order.le_twoColorPosetRamsey_antichainPoset_three`,
  `Order.twoColorPosetRamsey_antichainPoset_le_add_three`,
  `Order.twoColorPosetRamsey_antichainPoset_eq_add_three`.
- `Order.twoColorPosetRamsey_fin_two_one`, `Order.twoColorPosetRamsey_fin_three_one`,
  `Order.twoColorPosetRamsey_antichainPoset_two_one`.
-/

@[expose] public section

universe u

namespace Order

open PaperLib.Order (AntichainPoset)

private def finCastOrderIso {a b : ℕ} (h : a = b) : Fin a ≃o Fin b where
  toFun := Fin.cast h
  invFun := Fin.cast h.symm
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp
  map_rel_iff' := Iff.rfl

/-! ### 1. Two-Color Poset Ramsey Numbers -/

section TwoColorPosetRamsey

/-- The two-color Boolean-lattice poset Ramsey number `twoColorPosetRamsey P₁ P₂`: the least `N`
such that every `Bool`-coloring of `Finset (Fin N)` contains either a `false`-monochromatic
induced copy of `P₁` or a `true`-monochromatic induced copy of `P₂`. -/
noncomputable def twoColorPosetRamsey (P₁ P₂ : Type u) [h₁ : LE P₁] [h₂ : LE P₂] : ℕ :=
  @posetRamsey Bool (fun b : Bool ↦ if b then P₂ else P₁)
    (fun | true => h₂ | false => h₁)

/-- Definitional equality for `Order.twoColorPosetRamsey`. -/
lemma twoColorPosetRamsey_def (P₁ P₂ : Type u) [h₁ : LE P₁] [h₂ : LE P₂] :
    twoColorPosetRamsey P₁ P₂ =
      @posetRamsey Bool (fun b : Bool ↦ if b then P₂ else P₁)
        (fun | true => h₂ | false => h₁) := rfl

private lemma twoColorPosetRamsey_eq_of_partialOrder {P₁ P₂ : Type u}
    (h₁ : PartialOrder P₁) (h₂ : PartialOrder P₂) :
    @posetRamsey Bool (fun b : Bool ↦ if b then P₂ else P₁)
      (fun b ↦ (match b with
        | true => h₂ | false => h₁ : PartialOrder (if b then P₂ else P₁)).toLE) =
      twoColorPosetRamsey P₁ P₂ := by
  rw [twoColorPosetRamsey_def]
  exact congrArg (@posetRamsey Bool (fun b : Bool ↦ if b then P₂ else P₁))
    (funext fun | true => rfl | false => rfl)

/-- Threshold characterization of `Order.twoColorPosetRamsey`. -/
theorem twoColorPosetRamsey_le_iff {P₁ P₂ : Type u} [h₁ : PartialOrder P₁] [h₂ : PartialOrder P₂]
    [hf₁ : Finite P₁] [hf₂ : Finite P₂] {n : ℕ} :
    twoColorPosetRamsey P₁ P₂ ≤ n ↔
      ∀ χ : Finset (Fin n) → Bool,
        HasMonoPosetCopy P₁ χ false ∨ HasMonoPosetCopy P₂ χ true := by
  let instPO : ∀ b : Bool, PartialOrder (if b then P₂ else P₁) :=
    fun | true => h₂ | false => h₁
  let instFin : ∀ b : Bool, Finite (if b then P₂ else P₁) :=
    fun | true => hf₂ | false => hf₁
  have hiff := @posetRamsey_le_iff Bool _ (fun b : Bool ↦ if b then P₂ else P₁)
    instPO instFin n
  rw [twoColorPosetRamsey_eq_of_partialOrder h₁ h₂] at hiff
  refine hiff.trans ⟨fun h χ ↦ ?_, fun h χ ↦ ?_⟩
  · obtain ⟨b, hb⟩ := h χ; cases b with | false => exact Or.inl hb | true => exact Or.inr hb
  · rcases h χ with h1 | h2; exacts [⟨false, h1⟩, ⟨true, h2⟩]

/-- Attainment: `Finset (Fin (twoColorPosetRamsey P₁ P₂))` yields a `false`-copy of `P₁` or a
`true`-copy of `P₂` under every `Bool`-coloring. -/
theorem isPosetRamsey_twoColorPosetRamsey (P₁ P₂ : Type u)
    [PartialOrder P₁] [PartialOrder P₂] [Finite P₁] [Finite P₂]
    (χ : Finset (Fin (twoColorPosetRamsey P₁ P₂)) → Bool) :
    HasMonoPosetCopy P₁ χ false ∨ HasMonoPosetCopy P₂ χ true :=
  twoColorPosetRamsey_le_iff.mp le_rfl χ

/-- Lower-bound threshold characterization of `Order.twoColorPosetRamsey`. -/
theorem le_twoColorPosetRamsey_iff {P₁ P₂ : Type u} [PartialOrder P₁] [PartialOrder P₂]
    [Finite P₁] [Finite P₂] {n : ℕ} :
    n ≤ twoColorPosetRamsey P₁ P₂ ↔
      ∀ m < n, ∃ χ : Finset (Fin m) → Bool,
        ¬ HasMonoPosetCopy P₁ χ false ∧ ¬ HasMonoPosetCopy P₂ χ true := by
  refine ⟨fun h m hm ↦ ?_, fun h ↦ by_contra fun hlt ↦ ?_⟩
  · have hnot : ¬ twoColorPosetRamsey P₁ P₂ ≤ m := by omega
    rw [twoColorPosetRamsey_le_iff] at hnot
    push Not at hnot
    exact hnot
  · obtain ⟨χ, h1, h2⟩ := h (twoColorPosetRamsey P₁ P₂) (Nat.lt_of_not_ge hlt)
    exact (isPosetRamsey_twoColorPosetRamsey P₁ P₂ χ).elim h1 h2

/-- Strict lower-bound characterization of `Order.twoColorPosetRamsey` via an avoiding coloring on
`Finset (Fin n)`. -/
theorem lt_twoColorPosetRamsey_iff {P₁ P₂ : Type u} [PartialOrder P₁] [PartialOrder P₂]
    [Finite P₁] [Finite P₂] {n : ℕ} :
    n < twoColorPosetRamsey P₁ P₂ ↔
      ∃ χ : Finset (Fin n) → Bool,
        ¬ HasMonoPosetCopy P₁ χ false ∧ ¬ HasMonoPosetCopy P₂ χ true := by
  rw [← not_le, twoColorPosetRamsey_le_iff]
  push Not
  rfl

/-- Symmetry of `Order.twoColorPosetRamsey` under swapping the two target posets. -/
theorem twoColorPosetRamsey_symm (P₁ P₂ : Type u) [h₁ : LE P₁] [h₂ : LE P₂] :
    twoColorPosetRamsey P₁ P₂ = twoColorPosetRamsey P₂ P₁ := by
  let σ : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  let inst21 : ∀ b : Bool, LE (if b then P₁ else P₂) := fun | true => h₁ | false => h₂
  let inst12 : ∀ b : Bool, LE (if b then P₂ else P₁) := fun | true => h₂ | false => h₁
  let e : ∀ b : Bool, (if σ b then P₁ else P₂) ≃o (if b then P₂ else P₁) := fun b ↦
    match b with
    | false => OrderIso.refl P₁
    | true => OrderIso.refl P₂
  simp only [twoColorPosetRamsey_def]
  have h1 := @posetRamsey_comp_equiv Bool Bool (fun b : Bool ↦ if b then P₁ else P₂) inst21 σ
  have h2 := @posetRamsey_congr_poset Bool
    (fun b : Bool ↦ if σ b then P₁ else P₂) (fun b : Bool ↦ if b then P₂ else P₁)
    (fun b ↦ inst21 (σ b)) inst12 e
  exact h2.symm.trans h1

/-- Diagonal specialization: `twoColorPosetRamsey P P = posetRamseyDiag 2 P`. -/
theorem twoColorPosetRamsey_diag (P : Type u) [hP : LE P] :
    twoColorPosetRamsey P P = posetRamseyDiag 2 P := by
  let σ : Fin 2 ≃ Bool :=
    { toFun := fun i ↦ decide (i = 1)
      invFun := fun b ↦ if b then 1 else 0
      left_inv := fun i ↦ by
        by_cases h : i = 0; · simp [h];
        · have h1 : i = 1 := by omega
          simp [h1]
      right_inv := fun b ↦ by cases b <;> rfl }
  let instPP : ∀ b : Bool, LE (if b then P else P) := fun | true => hP | false => hP
  let e : ∀ b : Bool, (if b then P else P) ≃o P := fun b ↦
    match b with | false => OrderIso.refl P | true => OrderIso.refl P
  simp only [twoColorPosetRamsey_def, posetRamseyDiag_def]
  have h1 := @posetRamsey_congr_poset Bool
    (fun b : Bool ↦ if b then P else P) (fun _ : Bool ↦ P) instPP (fun _ ↦ hP) e
  have h2 := @posetRamsey_comp_equiv Bool (Fin 2) (fun _ : Bool ↦ P) (fun _ ↦ hP) σ
  exact h1.trans h2.symm

/-- Order-isomorphism invariance of `Order.twoColorPosetRamsey` in both arguments. -/
theorem twoColorPosetRamsey_congr {P₁ P₂ Q₁ Q₂ : Type u}
    [hP₁ : LE P₁] [hP₂ : LE P₂] [hQ₁ : LE Q₁] [hQ₂ : LE Q₂]
    (e₁ : P₁ ≃o Q₁) (e₂ : P₂ ≃o Q₂) :
    twoColorPosetRamsey P₁ P₂ = twoColorPosetRamsey Q₁ Q₂ := by
  let instP : ∀ b : Bool, LE (if b then P₂ else P₁) := fun | true => hP₂ | false => hP₁
  let instQ : ∀ b : Bool, LE (if b then Q₂ else Q₁) := fun | true => hQ₂ | false => hQ₁
  let e : ∀ b : Bool, (if b then P₂ else P₁) ≃o (if b then Q₂ else Q₁) := fun b ↦
    match b with | false => e₁ | true => e₂
  simp only [twoColorPosetRamsey_def]
  exact @posetRamsey_congr_poset Bool
    (fun b : Bool ↦ if b then P₂ else P₁) (fun b : Bool ↦ if b then Q₂ else Q₁) instP instQ e

/-- Monotonicity of `Order.twoColorPosetRamsey` under order embeddings in both arguments. -/
theorem twoColorPosetRamsey_le_of_orderEmbedding {P₁ P₂ Q₁ Q₂ : Type u}
    [hP₁ : LE P₁] [hP₂ : LE P₂] [hQ₁ : PartialOrder Q₁] [hQ₂ : PartialOrder Q₂]
    [hf₁ : Finite Q₁] [hf₂ : Finite Q₂] (f₁ : P₁ ↪o Q₁) (f₂ : P₂ ↪o Q₂) :
    twoColorPosetRamsey P₁ P₂ ≤ twoColorPosetRamsey Q₁ Q₂ := by
  let instP : ∀ b : Bool, LE (if b then P₂ else P₁) := fun | true => hP₂ | false => hP₁
  let instQ : ∀ b : Bool, PartialOrder (if b then Q₂ else Q₁) := fun | true => hQ₂ | false => hQ₁
  let instFin : ∀ b : Bool, Finite (if b then Q₂ else Q₁) := fun | true => hf₂ | false => hf₁
  let f : ∀ b : Bool, (if b then P₂ else P₁) ↪o (if b then Q₂ else Q₁) := fun b ↦
    match b with | false => f₁ | true => f₂
  rw [twoColorPosetRamsey_def, ← twoColorPosetRamsey_eq_of_partialOrder hQ₁ hQ₂]
  exact @posetRamsey_le_of_orderEmbedding Bool _
    (fun b : Bool ↦ if b then P₂ else P₁) (fun b : Bool ↦ if b then Q₂ else Q₁)
    instP instQ instFin f

/-- Chain-versus-cube upper bound from `Order.exists_mono_boolCube_or_chain`:
`twoColorPosetRamsey (Fin t) (Finset (Fin n)) ≤ n + t - 1` whenever `1 ≤ t`. -/
theorem twoColorPosetRamsey_fin_le_add {t n : ℕ} (ht : 1 ≤ t) :
    twoColorPosetRamsey (Fin t) (Finset (Fin n)) ≤ n + t - 1 := by
  refine twoColorPosetRamsey_le_iff.mpr fun χ ↦ ?_
  have hcast : n + t - 1 = n + (t - 1) := by omega
  let isoN := finsetOrderIsoOfEquiv (finCastOrderIso hcast).toEquiv
  let eT := (finCastOrderIso (show t = t - 1 + 1 by omega)).toOrderEmbedding
  rcases exists_mono_boolCube_or_chain n (t - 1) (χ ∘ isoN.symm) true with
    ⟨f, hf⟩ | ⟨g, hg⟩
  · exact Or.inr ⟨f.trans isoN.symm.toOrderEmbedding, hf⟩
  · exact Or.inl ⟨(eT.trans g).trans isoN.symm.toOrderEmbedding, fun x ↦ hg (eT x)⟩

/-- Exact evaluation of `Order.twoColorPosetRamsey (Fin 1) (Finset (Fin n))`: equals `n`. -/
theorem twoColorPosetRamsey_fin_one_right (n : ℕ) :
    twoColorPosetRamsey (Fin 1) (Finset (Fin n)) = n := by
  refine le_antisymm ?_ (le_twoColorPosetRamsey_iff.mpr fun m hm ↦ ?_)
  · simpa using twoColorPosetRamsey_fin_le_add (t := 1) (n := n) (by decide)
  · refine ⟨fun _ ↦ true, fun ⟨_, hf⟩ ↦ by simp at hf, fun ⟨f, _⟩ ↦ ?_⟩
    have hle := Fintype.card_le_of_injective f f.injective
    simp only [Fintype.card_finset, Fintype.card_fin] at hle
    have hlt := Nat.pow_lt_pow_right (by decide : 1 < 2) hm
    omega

/-- Axenovich–Walzer multi-layer bound:
`twoColorPosetRamsey P (Finset (Fin n)) ≤ posetDepth P * n + booleanDim P`. -/
theorem twoColorPosetRamsey_le_posetDepth_mul_add_booleanDim
    (P : Type) [PartialOrder P] [Fintype P] (n : ℕ) :
    twoColorPosetRamsey P (Finset (Fin n)) ≤ posetDepth P * n + booleanDim P := by
  refine twoColorPosetRamsey_le_iff.mpr fun χ ↦ ?_
  rcases exists_coloredPoset_or_mono_boolCube (fun _ : P ↦ false) n χ with
    ⟨f, hf⟩ | ⟨_, hCube⟩
  · exact Or.inl ⟨f, hf⟩
  · exact Or.inr hCube

end TwoColorPosetRamsey

/-! ### 2. Axenovich–Winter $\Lambda$-vs-$Q_n$ Upper Bound -/

section FanTwoUpperBound

/-- Axenovich–Winter $\Lambda$-vs-$Q_n$ combinatorial bound: if `2 ^ n < Nat.factorial k`, then
`twoColorPosetRamsey (FanPoset 2) (Finset (Fin n)) ≤ n + k`. -/
theorem twoColorPosetRamsey_fanPoset_two_le_of_pow_lt_factorial {n k : ℕ}
    (hk : 2 ^ n < Nat.factorial k) :
    twoColorPosetRamsey (FanPoset 2) (Finset (Fin n)) ≤ n + k := by
  classical
  refine twoColorPosetRamsey_le_iff.mpr fun χ ↦ ?_
  by_cases hCube : HasMonoPosetCopy (Finset (Fin n)) χ true
  · exact Or.inr hCube
  · left
    let embX : Fin n ↪ Fin (n + k) :=
      ⟨fun i ↦ ⟨i.val, by omega⟩, fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (n + k) → ℕ) h)⟩
    let embY : Fin k ↪ Fin (n + k) :=
      ⟨fun j ↦ ⟨n + j.val, by omega⟩, fun _ _ h ↦ by
        have hval := congrArg (Fin.val : Fin (n + k) → ℕ) h
        dsimp at hval; exact Fin.ext (by omega)⟩
    let X : Finset (Fin (n + k)) := Finset.univ.map embX
    let Y : Finset (Fin (n + k)) := Finset.univ.map embY
    have hXY : Disjoint X Y := by
      rw [Finset.disjoint_left]; intro z hzX hzY
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hzX
      obtain ⟨j, -, hj⟩ := Finset.mem_map.mp hzY
      have hi := i.isLt; have hval : n + j.val = i.val := congrArg Fin.val hj; omega
    have hX_card : X.card = n := by simp [X]
    have hY_card : Y.card = k := by simp [Y]
    let eCast := finCastOrderIso hX_card.symm
    have hChain : ∀ τ : Fin Y.card ≃ ↥Y,
        ∃ C : Fin Y.card.succ → Finset (Fin (n + k)),
          IsYChain X Y τ C ∧ ∀ i, χ (C i) = false := fun τ ↦ by
      rcases exists_mono_boolCube_or_yChain hXY τ χ true with ⟨f, -, hf_col⟩ | ⟨C, hC, hC_col⟩
      · exact (hCube ⟨(finsetOrderIsoOfEquiv eCast.toEquiv).toOrderEmbedding.trans f,
          fun s ↦ hf_col _⟩).elim
      · exact ⟨C, hC, by simpa using hC_col⟩
    let Cτ (τ : Fin Y.card ≃ ↥Y) := (hChain τ).choose
    have hCτ_chain (τ) : IsYChain X Y τ (Cτ τ) := (hChain τ).choose_spec.1
    have hCτ_col (τ) : ∀ i, χ (Cτ τ i) = false := (hChain τ).choose_spec.2
    let extract (τ : Fin Y.card ≃ ↥Y) : Finset ↥X := X.attach.filter fun x ↦ x.1 ∈ Cτ τ (Fin.last _)
    have hcard_dom : Fintype.card (Finset ↥X) < Fintype.card (Fin Y.card ≃ ↥Y) := by
      let eDom : Fin Y.card ≃ Fin k := (finCastOrderIso hY_card).toEquiv
      let eCod : ↥Y ≃ Fin k := Y.equivFin.trans eDom
      have h1 : Fintype.card (Finset ↥X) = 2 ^ n := by
        rw [Fintype.card_finset, Fintype.card_coe, hX_card]
      have h2 : Fintype.card (Fin Y.card ≃ ↥Y) = Nat.factorial k := by
        rw [Fintype.card_congr (Equiv.equivCongr eDom eCod), Fintype.card_perm, Fintype.card_fin]
      omega
    obtain ⟨τ₁, τ₂, hτ_ne, heq_ext⟩ := Fintype.exists_ne_map_eq_of_card_lt extract hcard_dom
    have hTop_interX : Cτ τ₁ (Fin.last _) ∩ X = Cτ τ₂ (Fin.last _) ∩ X := by
      ext z; refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · obtain ⟨hzC, hzX⟩ := Finset.mem_inter.mp hz
        have hmem : (⟨z, hzX⟩ : ↥X) ∈ extract τ₁ :=
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hzC⟩
        rw [heq_ext] at hmem; exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hmem).2, hzX⟩
      · obtain ⟨hzC, hzX⟩ := Finset.mem_inter.mp hz
        have hmem : (⟨z, hzX⟩ : ↥X) ∈ extract τ₂ :=
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hzC⟩
        rw [← heq_ext] at hmem; exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hmem).2, hzX⟩
    have hTop_interY : ∀ τ, Cτ τ (Fin.last _) ∩ Y = Y := fun τ ↦ by
      rw [(hCτ_chain τ).inter_right hXY (Fin.last _)]; ext z
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.trans_apply, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨j, _, hj⟩ ↦ hj ▸ (τ j).2, fun hz ↦ ⟨τ.symm ⟨z, hz⟩,
        (τ.symm ⟨z, hz⟩).isLt.trans_eq (Fin.val_last _).symm,
        congrArg Subtype.val (τ.apply_symm_apply ⟨z, hz⟩)⟩⟩
    have hTop_eq : Cτ τ₁ (Fin.last _) = Cτ τ₂ (Fin.last _) := by
      ext z; constructor <;> intro hz
      · rcases Finset.mem_union.mp ((hCτ_chain τ₁).subset_union (Fin.last _) hz) with hzX | hzY
        · exact (Finset.mem_inter.mp (hTop_interX ▸ Finset.mem_inter.mpr ⟨hz, hzX⟩)).1
        · exact (Finset.mem_inter.mp ((hTop_interY τ₂).symm ▸ hzY)).1
      · rcases Finset.mem_union.mp ((hCτ_chain τ₂).subset_union (Fin.last _) hz) with hzX | hzY
        · exact (Finset.mem_inter.mp (hTop_interX.symm ▸ Finset.mem_inter.mpr ⟨hz, hzX⟩)).1
        · exact (Finset.mem_inter.mp ((hTop_interY τ₁).symm ▸ hzY)).1
    let D : Finset (Fin Y.card) := Finset.univ.filter fun j ↦ τ₁ j ≠ τ₂ j
    have hD_ne : D.Nonempty := let ⟨j, hj⟩ := DFunLike.ne_iff.mp hτ_ne
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let j := D.max' hD_ne
    have hj_ne : τ₁ j ≠ τ₂ j := (Finset.mem_filter.mp (Finset.max'_mem D hD_ne)).2
    have hj_max : ∀ u : Fin Y.card, j < u → τ₁ u = τ₂ u := fun u hu ↦ by
      by_contra hne
      exact not_lt_of_ge (Finset.le_max' D u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne⟩)) hu
    have hmem_other : ∀ (σ₁ σ₂ : Fin Y.card ≃ ↥Y),
        σ₁ j ≠ σ₂ j → (∀ u, j < u → σ₁ u = σ₂ u) → (σ₂ j).1 ∈ Cτ σ₁ j.castSucc :=
      fun σ₁ σ₂ hne hmax ↦ by
      let u := σ₁.symm (σ₂ j)
      have hu_lt : u < j := by
        rcases lt_trichotomy u j with hlt | heq | hgt
        · exact hlt
        · have h1 : σ₁ u = σ₂ j := σ₁.apply_symm_apply (σ₂ j)
          rw [heq] at h1; exact absurd h1 hne
        · have h1 : σ₁ u = σ₂ j := σ₁.apply_symm_apply (σ₂ j)
          exact absurd (σ₂.injective ((hmax u hgt).symm.trans h1)) (ne_of_gt hgt)
      have hmemY : (σ₂ j).1 ∈ Cτ σ₁ j.castSucc ∩ Y := by
        rw [(hCτ_chain σ₁).inter_right hXY j.castSucc]
        exact Finset.mem_map.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_lt⟩,
          congrArg Subtype.val (σ₁.apply_symm_apply (σ₂ j))⟩
      exact (Finset.mem_inter.mp hmemY).1
    have hnot_self : ∀ σ : Fin Y.card ≃ ↥Y, (σ j).1 ∉ Cτ σ j.castSucc := fun σ hmem ↦ by
      have hmemY : (σ j).1 ∈ Cτ σ j.castSucc ∩ Y := Finset.mem_inter.mpr ⟨hmem, (σ j).2⟩
      rw [(hCτ_chain σ).inter_right hXY j.castSucc] at hmemY
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.trans_apply, Function.Embedding.coeFn_mk] at hmemY
      obtain ⟨u, hu_lt, hu_eq⟩ := hmemY
      have : u = j := σ.injective (Subtype.ext hu_eq); subst this; exact lt_irrefl _ hu_lt
    have hτ₂_in_C₁ := hmem_other τ₁ τ₂ hj_ne hj_max
    have hτ₂_not_C₂ := hnot_self τ₂
    have hτ₁_in_C₂ := hmem_other τ₂ τ₁ hj_ne.symm (fun u hu ↦ (hj_max u hu).symm)
    have hτ₁_not_C₁ := hnot_self τ₁
    let S := {q : Finset (Fin (n + k)) // χ q = false}
    let t : S := ⟨Cτ τ₁ (Fin.last _), hCτ_col τ₁ (Fin.last _)⟩
    let a₁ : S := ⟨Cτ τ₁ j.castSucc, hCτ_col τ₁ j.castSucc⟩
    let a₂ : S := ⟨Cτ τ₂ j.castSucc, hCτ_col τ₂ j.castSucc⟩
    have ha_ne : a₁ ≠ a₂ := fun h ↦ by
      have hval : Cτ τ₁ j.castSucc = Cτ τ₂ j.castSucc := congrArg Subtype.val h
      exact hτ₁_not_C₁ (hval ▸ hτ₁_in_C₂)
    have hanti : IsAntichain (· ≤ ·) (({a₁, a₂} : Finset S) : Set S) := fun x hx y hy hne hle ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      exacts [hne rfl, hτ₂_not_C₂ (hle hτ₂_in_C₁), hτ₁_not_C₁ (hle hτ₁_in_C₂), hne rfl]
    have hlt1 : a₁ < t := (hCτ_chain τ₁).strictMono hXY (Fin.castSucc_lt_last j)
    have hlt2 : a₂ < t := by
      change Cτ τ₂ j.castSucc ⊂ Cτ τ₁ (Fin.last Y.card); rw [hTop_eq]
      exact (hCτ_chain τ₂).strictMono hXY (Fin.castSucc_lt_last j)
    refine hasMonoPosetCopy_iff_hasPosetPattern.mpr (FanPoset.hasPosetPattern_iff.mpr
      ⟨t, {a₁, a₂}, Finset.card_pair ha_ne, hanti, fun a ha ↦ ?_⟩)
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact hlt1
    · rw [Finset.mem_singleton.mp ha']; exact hlt2

private lemma prod_range_add_mul_factorial (m k : ℕ) :
    Nat.factorial m * (∏ i ∈ Finset.range k, (m + 1 + i)) = Nat.factorial (m + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, show m + 1 + k = m + k + 1 by omega, mul_comm,
      ← Nat.factorial_succ, Nat.add_assoc]

private lemma pow_le_two_mul_factorial (m : ℕ) : m ^ m ≤ Nat.factorial (2 * m) := by
  have hprod : m ^ m ≤ ∏ i ∈ Finset.range m, (m + 1 + i) := by
    calc m ^ m = ∏ _i ∈ Finset.range m, m := by simp
      _ ≤ ∏ i ∈ Finset.range m, (m + 1 + i) :=
        Finset.prod_le_prod (fun i _ ↦ by omega)
  have hfac := prod_range_add_mul_factorial m m
  rw [show m + m = 2 * m by omega] at hfac
  have hle : ∏ i ∈ Finset.range m, (m + 1 + i) ≤ Nat.factorial (2 * m) := by
    rw [← hfac]
    exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos m)
  exact hprod.trans hle

private lemma pow_lt_two_mul_factorial_of_le {n : ℕ} (hn : 16 ≤ n) :
    let a := Nat.log 2 n / 2; let m := n / a + 1; 2 ^ n < Nat.factorial (2 * m) := by
  intro a m
  have hlog4 : 4 ≤ Nat.log 2 n := (by decide : 4 = Nat.log 2 16).symm ▸ Nat.log_mono_right hn
  have ha2 : 2 ≤ a := Nat.le_div_iff_mul_le (by decide : 0 < 2) |>.mpr (by omega)
  have ha_pos : 0 < a := by omega
  have hpow_log : 2 ^ (2 * a) ≤ n :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp [a]; omega)).trans
      (Nat.pow_log_le_self 2 (by omega))
  have ha_mul : a * 2 ^ a < 2 ^ (2 * a) := by
    calc a * 2 ^ a < 2 ^ a * 2 ^ a :=
        Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
      _ = 2 ^ (2 * a) := by rw [← pow_add, two_mul]
  have h2a_lt_m : 2 ^ a < m := Nat.lt_succ_of_le
    ((Nat.le_div_iff_mul_le ha_pos).mpr (by rw [mul_comm]; exact (ha_mul.trans_le hpow_log).le))
  have hn_lt_ma : n < a * m := by
    calc n < (n / a) * a + a := Nat.lt_div_mul_add ha_pos (a := n)
      _ = a * m := by dsimp [m]; rw [mul_comm (n / a), mul_add, mul_one]
  calc 2 ^ n < 2 ^ (a * m) := Nat.pow_lt_pow_right (by decide : 1 < 2) hn_lt_ma
    _ = (2 ^ a) ^ m := by rw [pow_mul]
    _ ≤ m ^ m := Nat.pow_le_pow_left h2a_lt_m.le m
    _ ≤ Nat.factorial (2 * m) := pow_le_two_mul_factorial m

/-- Axenovich–Winter asymptotic upper bound for `Λ` versus `Q_n`: there exist `C > 0` and
`n₀ ≥ 2` such that `twoColorPosetRamsey (FanPoset 2) (Finset (Fin n)) ≤ n + C * (n / Real.log n)`
for all `n ≥ n₀`. -/
theorem exists_C_pos_twoColorPosetRamsey_fanPoset_two_le :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n ≥ n₀,
      (twoColorPosetRamsey (FanPoset 2) (Finset (Fin n)) : ℝ) ≤ n + C * (n / Real.log n) := by
  refine ⟨12, by norm_num, 16, by decide, fun n hn ↦ ?_⟩
  let a := Nat.log 2 n / 2; let m := n / a + 1
  have hlog4 : 4 ≤ Nat.log 2 n := (by decide : 4 = Nat.log 2 16).symm ▸ Nat.log_mono_right hn
  have ha2 : 2 ≤ a := Nat.le_div_iff_mul_le (by decide : 0 < 2) |>.mpr (by omega)
  have hram := twoColorPosetRamsey_fanPoset_two_le_of_pow_lt_factorial
    (pow_lt_two_mul_factorial_of_le hn)
  have ha_pos : 0 < a := by omega
  have h4a_le_n : 4 * a ≤ n := by
    have hpow_log : 2 ^ (2 * a) ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by dsimp [a]; omega)).trans (Nat.pow_log_le_self 2 (by omega))
    have h4_le : 4 ≤ 2 ^ a := (by decide : 4 = 2 ^ 2).symm ▸ Nat.pow_le_pow_right (by decide) ha2
    exact (Nat.mul_le_mul h4_le (Nat.lt_two_pow_self).le).trans
      ((by rw [← pow_add, two_mul] : 2 ^ a * 2 ^ a = 2 ^ (2 * a)) ▸ hpow_log)
  have h1_le_div : 1 ≤ n / a := (Nat.le_div_iff_mul_le ha_pos).mpr (by omega)
  have hram_nat : twoColorPosetRamsey (FanPoset 2) (Finset (Fin n)) ≤ n + 4 * (n / a) :=
    hram.trans (Nat.add_le_add_left (show 2 * m ≤ 4 * (n / a) by dsimp [m]; omega) n)
  have hram_real : (twoColorPosetRamsey (FanPoset 2) (Finset (Fin n)) : ℝ) ≤
      (n : ℝ) + 4 * ((n : ℝ) / (a : ℝ)) := by
    have h1 : (twoColorPosetRamsey (FanPoset 2) (Finset (Fin n)) : ℝ) ≤
        (n : ℝ) + (4 * (n / a) : ℕ) := by exact_mod_cast hram_nat
    have hdiv : ((n / a : ℕ) : ℝ) ≤ (n : ℝ) / (a : ℝ) := Nat.cast_div_le (m := n) (n := a)
    push_cast at h1; linarith
  have hlog_lt : Real.log (n : ℝ) < (3 * (a : ℝ)) * Real.log 2 := by
    have hn_lt : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    have h1 := Real.log_lt_log (by exact_mod_cast (by omega : 0 < n)) hn_lt
    rw [Real.log_pow] at h1
    have hreal : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 3 * (a : ℝ) := by
      exact_mod_cast (by dsimp [a]; omega : Nat.log 2 n + 1 ≤ 3 * a)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    push_cast at h1 hreal; nlinarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have ha_real_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
  have hlog2_lt : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
  have hinv : (1 : ℝ) / (a : ℝ) ≤ (3 * Real.log 2) / Real.log (n : ℝ) := by
    rw [div_le_div_iff₀ ha_real_pos hlog_pos]; linarith
  have hbound : 4 * ((n : ℝ) / (a : ℝ)) ≤ 12 * ((n : ℝ) / Real.log (n : ℝ)) := by
    calc 4 * ((n : ℝ) / (a : ℝ)) = 4 * (n : ℝ) * (1 / (a : ℝ)) := by ring
      _ ≤ 4 * (n : ℝ) * ((3 * Real.log 2) / Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (12 * Real.log 2) * ((n : ℝ) / Real.log (n : ℝ)) := by ring
      _ ≤ 12 * ((n : ℝ) / Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (Nat.cast_nonneg n) hlog_pos.le)
  linarith

/-- Asymptotic `O(n / log n)` excess bound for `twoColorPosetRamsey (FanPoset 2) (Finset (Fin n))`
over `n`. -/
theorem twoColorPosetRamsey_fanPoset_two_sub_isBigO :
    (fun n : ℕ ↦ (twoColorPosetRamsey (FanPoset 2) (Finset (Fin n)) : ℝ) - n)
      =O[Filter.atTop] fun n ↦ (n : ℝ) / Real.log n := by
  obtain ⟨C, _, n₀, hn₀, hbound⟩ := exists_C_pos_twoColorPosetRamsey_fanPoset_two_le
  refine Asymptotics.IsBigO.of_bound C (Filter.eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩)
  have hn_le : n ≤ twoColorPosetRamsey (FanPoset 2) (Finset (Fin n)) := by
    have h1 : Fin 1 ↪o FanPoset 2 :=
      OrderEmbedding.ofMapLEIff (fun _ ↦ .top) fun x y ↦ iff_of_true le_rfl (Subsingleton.le x y)
    simpa [twoColorPosetRamsey_fin_one_right] using
      twoColorPosetRamsey_le_of_orderEmbedding h1
        ((OrderIso.refl (Finset (Fin n))).toOrderEmbedding)
  have hnonneg : (0 : ℝ) ≤ (twoColorPosetRamsey (FanPoset 2) (Finset (Fin n)) : ℝ) - n := by
    have : (n : ℝ) ≤ twoColorPosetRamsey (FanPoset 2) (Finset (Fin n)) := by exact_mod_cast hn_le
    linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [Real.norm_of_nonneg hnonneg,
    Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg n) hlog_pos.le)]
  linarith [hbound n hn]

end FanTwoUpperBound

/-! ### 3. Winter Antichain-vs-$Q_n$ Bounds -/

section AntichainBounds

private def prefixChain (N k : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun j : Fin N ↦ j.val < k

private def suffixChain (N k : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun j : Fin N ↦ k ≤ j.val

private lemma prefixChain_cmp (N k₁ k₂ : ℕ) :
    prefixChain N k₁ ⊆ prefixChain N k₂ ∨ prefixChain N k₂ ⊆ prefixChain N k₁ :=
  (le_total k₁ k₂).imp
    (fun h _ hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.trans_le h⟩)
    (fun h _ hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.trans_le h⟩)

private lemma suffixChain_cmp (N k₁ k₂ : ℕ) :
    suffixChain N k₁ ⊆ suffixChain N k₂ ∨ suffixChain N k₂ ⊆ suffixChain N k₁ :=
  (le_total k₂ k₁).imp
    (fun h _ hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.trans (Finset.mem_filter.mp hz).2⟩)
    (fun h _ hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.trans (Finset.mem_filter.mp hz).2⟩)

private lemma eq_prefixChain_of_inter {N : ℕ} {A X : Finset (Fin N)} {y : Fin N}
    (hinter : A ∩ X = prefixChain N y.val)
    (hcov : ∀ z : Fin N, z ≠ y → z ∈ A → z ∈ X) :
    ∃ k : ℕ, A = prefixChain N k := by
  by_cases hy : y ∈ A
  · refine ⟨y.val + 1, Finset.ext fun z ↦ ?_⟩
    simp only [prefixChain, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · by_cases hzy : z = y
      · subst hzy; omega
      · have hz_int : z ∈ A ∩ X := Finset.mem_inter.mpr ⟨hz, hcov z hzy hz⟩
        rw [hinter] at hz_int
        exact Nat.lt_succ_of_lt (Finset.mem_filter.mp hz_int).2
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hz with hlt | heq
      · have hz_int : z ∈ prefixChain N y.val := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hlt⟩
        rw [← hinter] at hz_int; exact (Finset.mem_inter.mp hz_int).1
      · exact (Fin.ext heq) ▸ hy
  · refine ⟨y.val, Finset.ext fun z ↦ ?_⟩
    refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · have hz_int : z ∈ A ∩ X := Finset.mem_inter.mpr ⟨hz, hcov z (fun h ↦ hy (h ▸ hz)) hz⟩
      rwa [hinter] at hz_int
    · rw [← hinter] at hz; exact (Finset.mem_inter.mp hz).1

private lemma eq_suffixChain_of_inter {N : ℕ} {A X : Finset (Fin N)} {y : Fin N}
    (hinter : A ∩ X = suffixChain N (y.val + 1))
    (hcov : ∀ z : Fin N, z ≠ y → z ∈ A → z ∈ X) :
    ∃ k : ℕ, A = suffixChain N k := by
  by_cases hy : y ∈ A
  · refine ⟨y.val, Finset.ext fun z ↦ ?_⟩
    simp only [suffixChain, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · by_cases hzy : z = y
      · subst hzy; exact le_rfl
      · have hz_int : z ∈ A ∩ X := Finset.mem_inter.mpr ⟨hz, hcov z hzy hz⟩
        rw [hinter] at hz_int
        exact Nat.le_of_succ_le (Finset.mem_filter.mp hz_int).2
    · rcases lt_or_eq_of_le hz with hlt | heq
      · have hz_int : z ∈ suffixChain N (y.val + 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ z, hlt⟩
        rw [← hinter] at hz_int; exact (Finset.mem_inter.mp hz_int).1
      · exact (Fin.ext heq.symm) ▸ hy
  · refine ⟨y.val + 1, Finset.ext fun z ↦ ?_⟩
    refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · have hz_int : z ∈ A ∩ X := Finset.mem_inter.mpr ⟨hz, hcov z (fun h ↦ hy (h ▸ hz)) hz⟩
      rwa [hinter] at hz_int
    · rw [← hinter] at hz; exact (Finset.mem_inter.mp hz).1

/-- Lower bound for a 2-element antichain versus `Finset (Fin n)`:
`n + 2 ≤ twoColorPosetRamsey (AntichainPoset (Fin 2)) (Finset (Fin n))` for every `n : ℕ`. -/
theorem le_twoColorPosetRamsey_antichainPoset_two (n : ℕ) :
    n + 2 ≤ twoColorPosetRamsey (AntichainPoset (Fin 2)) (Finset (Fin n)) := by
  classical
  refine Nat.succ_le_of_lt (lt_twoColorPosetRamsey_iff.mpr ?_)
  let χ : Finset (Fin (n + 1)) → Bool := fun A ↦
    if ∃ k : ℕ, A = prefixChain (n + 1) k then false else true
  refine ⟨χ, ?_, ?_⟩
  · rintro ⟨g, hg⟩
    have h0 : ∃ k₀, g (.ofDiscrete 0) = prefixChain (n + 1) k₀ := by
      have h := hg (.ofDiscrete 0); dsimp [χ] at h; split_ifs at h with hex; exact hex
    have h1 : ∃ k₁, g (.ofDiscrete 1) = prefixChain (n + 1) k₁ := by
      have h := hg (.ofDiscrete 1); dsimp [χ] at h; split_ifs at h with hex; exact hex
    obtain ⟨k₀, hk₀⟩ := h0; obtain ⟨k₁, hk₁⟩ := h1
    rcases prefixChain_cmp (n + 1) k₀ k₁ with hsub | hsub
    · have hle : (.ofDiscrete 0 : AntichainPoset (Fin 2)) ≤ .ofDiscrete 1 :=
        g.le_iff_le.mp (hk₀ ▸ hk₁ ▸ hsub)
      exact (by decide : (0 : Fin 2) ≠ 1)
        (AntichainPoset.ofDiscrete.inj (AntichainPoset.le_iff.mp hle))
    · have hle : (.ofDiscrete 1 : AntichainPoset (Fin 2)) ≤ .ofDiscrete 0 :=
        g.le_iff_le.mp (hk₀ ▸ hk₁ ▸ hsub)
      exact (by decide : (1 : Fin 2) ≠ 0)
        (AntichainPoset.ofDiscrete.inj (AntichainPoset.le_iff.mp hle))
  · rintro ⟨φ, hφ⟩
    obtain ⟨X, φ', hX_card, hgood, hrange⟩ := exists_good_booleanEmbedding_of_orderEmbedding φ
    have hcomp_card : (Finset.univ \ X).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ, Fintype.card_fin,
        hX_card]; omega
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hcomp_card
    have hX_univ : ∀ z : Fin (n + 1), z ≠ y → z ∈ X := fun z hne ↦ by
      by_contra hzX
      exact hne (Finset.mem_singleton.mp
        (hy_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzX⟩))
    let S₀ : Finset ↥X := Finset.univ.filter fun x : ↥X ↦ x.1.val < y.val
    have hinter : φ' S₀ ∩ X = prefixChain (n + 1) y.val := by
      rw [hgood S₀]; ext z
      refine ⟨fun h ↦ let ⟨x, hx, hxz⟩ := Finset.mem_map.mp h; hxz ▸
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩,
        fun hz ↦ Finset.mem_map.mpr ⟨⟨z, hX_univ z (fun h ↦ by
          have hz_lt := (Finset.mem_filter.mp hz).2; subst h; exact lt_irrefl _ hz_lt)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩, rfl⟩⟩
    have hcol : χ (φ' S₀) = true :=
      let ⟨s, hs⟩ := hrange ▸ Set.mem_range_self S₀; hs ▸ hφ s
    have hmem_false := eq_prefixChain_of_inter hinter (fun z hzy _ ↦ hX_univ z hzy)
    have hfalse : χ (φ' S₀) = false := by dsimp [χ]; split_ifs; rfl
    rw [hfalse] at hcol; exact Bool.false_ne_true hcol

/-- Lower bound for a 3-element antichain versus `Finset (Fin n)`:
`n + 3 ≤ twoColorPosetRamsey (AntichainPoset (Fin 3)) (Finset (Fin n))` for every `n : ℕ`. -/
theorem le_twoColorPosetRamsey_antichainPoset_three (n : ℕ) :
    n + 3 ≤ twoColorPosetRamsey (AntichainPoset (Fin 3)) (Finset (Fin n)) := by
  classical
  refine Nat.succ_le_of_lt (lt_twoColorPosetRamsey_iff.mpr ?_)
  let χ : Finset (Fin (n + 2)) → Bool := fun A ↦
    if (∃ k : ℕ, A = prefixChain (n + 2) k) ∨ (∃ k : ℕ, A = suffixChain (n + 2) k)
      then false else true
  refine ⟨χ, ?_, ?_⟩
  · rintro ⟨g, hg⟩
    have hmem : ∀ i : Fin 3, (∃ k, g (.ofDiscrete i) = prefixChain (n + 2) k) ∨
        ∃ k, g (.ofDiscrete i) = suffixChain (n + 2) k := fun i ↦ by
      have h := hg (.ofDiscrete i); dsimp [χ] at h; split_ifs at h with hex; exact hex
    have hne_cmp : ∀ {i₁ i₂ : Fin 3}, i₁ ≠ i₂ →
        ¬ (g (.ofDiscrete i₁) ⊆ g (.ofDiscrete i₂) ∨ g (.ofDiscrete i₂) ⊆ g (.ofDiscrete i₁)) :=
      fun hne hcmp ↦ hcmp.elim
        (fun hsub ↦ hne (AntichainPoset.ofDiscrete.inj
          (AntichainPoset.le_iff.mp (g.le_iff_le.mp hsub))))
        (fun hsub ↦ hne.symm (AntichainPoset.ofDiscrete.inj
          (AntichainPoset.le_iff.mp (g.le_iff_le.mp hsub))))
    rcases hmem 0 with ⟨k₀, hk₀⟩ | ⟨k₀, hk₀⟩ <;>
      rcases hmem 1 with ⟨k₁, hk₁⟩ | ⟨k₁, hk₁⟩ <;>
      rcases hmem 2 with ⟨k₂, hk₂⟩ | ⟨k₂, hk₂⟩
    · exact hne_cmp (by decide : (0 : Fin 3) ≠ 1) (hk₀ ▸ hk₁ ▸ prefixChain_cmp (n + 2) k₀ k₁)
    · exact hne_cmp (by decide : (0 : Fin 3) ≠ 1) (hk₀ ▸ hk₁ ▸ prefixChain_cmp (n + 2) k₀ k₁)
    · exact hne_cmp (by decide : (0 : Fin 3) ≠ 2) (hk₀ ▸ hk₂ ▸ prefixChain_cmp (n + 2) k₀ k₂)
    · exact hne_cmp (by decide : (1 : Fin 3) ≠ 2) (hk₁ ▸ hk₂ ▸ suffixChain_cmp (n + 2) k₁ k₂)
    · exact hne_cmp (by decide : (1 : Fin 3) ≠ 2) (hk₁ ▸ hk₂ ▸ prefixChain_cmp (n + 2) k₁ k₂)
    · exact hne_cmp (by decide : (0 : Fin 3) ≠ 2) (hk₀ ▸ hk₂ ▸ suffixChain_cmp (n + 2) k₀ k₂)
    · exact hne_cmp (by decide : (0 : Fin 3) ≠ 1) (hk₀ ▸ hk₁ ▸ suffixChain_cmp (n + 2) k₀ k₁)
    · exact hne_cmp (by decide : (0 : Fin 3) ≠ 1) (hk₀ ▸ hk₁ ▸ suffixChain_cmp (n + 2) k₀ k₁)
  · rintro ⟨φ, hφ⟩
    obtain ⟨X, φ', hX_card, hgood, hrange⟩ := exists_good_booleanEmbedding_of_orderEmbedding φ
    have hcomp_card : (Finset.univ \ X).card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ, Fintype.card_fin,
        hX_card]; omega
    obtain ⟨a, b, hab_ne, hab_eq⟩ := Finset.card_eq_two.mp hcomp_card
    let y₁ : Fin (n + 2) := min a b; let y₂ : Fin (n + 2) := max a b
    have hy_lt : y₁ < y₂ := lt_of_le_of_ne (min_le_max (a := a) (b := b)) fun h ↦ by
      dsimp only [y₁, y₂] at h
      rcases lt_or_gt_of_ne hab_ne with hlt | hgt
      · rw [min_eq_left hlt.le, max_eq_right hlt.le] at h; exact hlt.ne h
      · rw [min_eq_right hgt.le, max_eq_left hgt.le] at h; exact hgt.ne h
    have hy_pair : Finset.univ \ X = {y₁, y₂} := by
      rw [hab_eq]; ext z; rcases le_total a b with hle | hle
      · simp [y₁, y₂, min_eq_left hle, max_eq_right hle]
      · simp [y₁, y₂, min_eq_right hle, max_eq_left hle, or_comm]
    have hX_univ : ∀ z : Fin (n + 2), z ≠ y₁ → z ≠ y₂ → z ∈ X := fun z h1 h2 ↦ by
      by_contra hzX
      rcases Finset.mem_insert.mp (hy_pair ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzX⟩) with
        rfl | h'
      exacts [h1 rfl, h2 (Finset.mem_singleton.mp h')]
    have hcol : ∀ S, χ (φ' S) = true := fun S ↦
      let ⟨s, hs⟩ := hrange ▸ Set.mem_range_self S; hs ▸ hφ s
    let I₁ : Finset ↥X := Finset.univ.filter fun x : ↥X ↦ x.1 < y₁
    have hI₁_inter : φ' I₁ ∩ X = prefixChain (n + 2) y₁.val := by
      rw [hgood I₁]; ext z; refine ⟨fun h ↦ let ⟨x, hx, hxz⟩ := Finset.mem_map.mp h; hxz ▸
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, fun hz ↦ ?_⟩
      have hz_lt := (Finset.mem_filter.mp hz).2
      refine Finset.mem_map.mpr ⟨⟨z, hX_univ z (fun h ↦ by subst h; exact Nat.lt_irrefl _ hz_lt)
        (fun h ↦ by subst h; have : y₁.val < y₂.val := hy_lt; omega)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_lt⟩, rfl⟩
    have hy₂_in_I₁ : y₂ ∈ φ' I₁ := by
      by_contra hy₂_not
      have hfalse_ex := eq_prefixChain_of_inter hI₁_inter
        (fun z h1 hz ↦ hX_univ z h1 (fun h2 ↦ hy₂_not (h2 ▸ hz)))
      have hfalse : χ (φ' I₁) = false := by dsimp [χ]; simp [Or.inl hfalse_ex]
      rw [hcol I₁] at hfalse; exact Bool.false_ne_true hfalse.symm
    let I₃ : Finset ↥X := Finset.univ.filter fun x : ↥X ↦ y₂ < x.1
    have hI₃_inter : φ' I₃ ∩ X = suffixChain (n + 2) (y₂.val + 1) := by
      rw [hgood I₃]; ext z; refine ⟨fun h ↦ let ⟨x, hx, hxz⟩ := Finset.mem_map.mp h; hxz ▸
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, fun hz ↦ ?_⟩
      have hz_ge := (Finset.mem_filter.mp hz).2
      refine Finset.mem_map.mpr ⟨⟨z, hX_univ z (fun h ↦ by
        subst h; have : y₁.val < y₂.val := hy_lt; omega) (fun h ↦ by subst h; omega)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_ge⟩, rfl⟩
    have hy₁_in_I₃ : y₁ ∈ φ' I₃ := by
      by_contra hy₁_not
      have hfalse_ex := eq_suffixChain_of_inter hI₃_inter
        (fun z h2 hz ↦ hX_univ z (fun h1 ↦ hy₁_not (h1 ▸ hz)) h2)
      have hfalse : χ (φ' I₃) = false := by dsimp [χ]; simp [Or.inr hfalse_ex]
      rw [hcol I₃] at hfalse; exact Bool.false_ne_true hfalse.symm
    have hfull : φ' Finset.univ = prefixChain (n + 2) (n + 2) := by
      ext z; simp only [prefixChain, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun _ ↦ z.isLt, fun _ ↦ ?_⟩
      by_cases h1 : z = y₁
      · exact h1 ▸ φ'.monotone (Finset.subset_univ I₃) hy₁_in_I₃
      · by_cases h2 : z = y₂
        · exact h2 ▸ φ'.monotone (Finset.subset_univ I₁) hy₂_in_I₁
        · have hzX : z ∈ Finset.map ⟨Subtype.val, Subtype.val_injective⟩
              (Finset.univ : Finset ↥X) :=
            Finset.mem_map.mpr ⟨⟨z, hX_univ z h1 h2⟩, Finset.mem_univ _, rfl⟩
          rw [← hgood Finset.univ] at hzX; exact (Finset.mem_inter.mp hzX).1
    have hfalse_ex : (∃ k : ℕ, φ' Finset.univ = prefixChain (n + 2) k) ∨
        ∃ k : ℕ, φ' Finset.univ = suffixChain (n + 2) k := Or.inl ⟨n + 2, hfull⟩
    have hfalse : χ (φ' Finset.univ) = false := by
      dsimp [χ]; split_ifs with hnot; exacts [rfl, absurd hfalse_ex hnot]
    rw [hcol Finset.univ] at hfalse; exact Bool.false_ne_true hfalse.symm

private def iteratedES (k a : ℕ) : ℕ :=
  match k with
  | 0 => a
  | k + 1 => (iteratedES k a - 1) ^ 2 + 1

private lemma three_le_iteratedES : ∀ k : ℕ, 3 ≤ iteratedES k 3
  | 0 => le_rfl
  | k + 1 => by
    have ih := three_le_iteratedES k; dsimp [iteratedES]
    have h2 : 2 ≤ iteratedES k 3 - 1 := by omega
    nlinarith

private lemma exists_orderEmbedding_monotone_or_antitone_finset {α : Type*} :
    ∀ (k : ℕ) {N : ℕ} (S : Finset α) (r : α → Fin N → ℕ),
      iteratedES k 3 ≤ N → S.card ≤ k →
      ∃ g : Fin 3 ↪o Fin N, ∀ a ∈ S, Monotone (r a ∘ g) ∨ Antitone (r a ∘ g)
  | 0, N, S, r, hN, hS => by
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)
    subst hS0; exact ⟨⟨Fin.castLEEmb hN, Iff.rfl⟩, fun a ha ↦ absurd ha (Finset.notMem_empty a)⟩
  | k + 1, N, S, r, hN, hS => by
    classical
    rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨⟨Fin.castLEEmb ((three_le_iteratedES (k + 1)).trans hN), Iff.rfl⟩,
        fun b hb ↦ absurd hb (Finset.notMem_empty b)⟩
    · have hS' : (S.erase a).card ≤ k := by have := Finset.card_erase_lt_of_mem ha; omega
      have hStep : ∃ h : Fin (iteratedES k 3) ↪o Fin N,
          Monotone (r a ∘ h) ∨ Antitone (r a ∘ h) :=
        (exists_monotone_or_antitone_of_sq_le hN (r a)).elim
          (fun ⟨h, hh⟩ ↦ ⟨h, Or.inl hh⟩) (fun ⟨h, hh⟩ ↦ ⟨h, Or.inr hh⟩)
      obtain ⟨h, hh⟩ := hStep
      obtain ⟨g', hg'⟩ := exists_orderEmbedding_monotone_or_antitone_finset k (S.erase a)
        (fun b ↦ r b ∘ h) le_rfl hS'
      refine ⟨g'.trans h, fun b hb ↦ ?_⟩
      by_cases hba : b = a
      · subst hba
        exact hh.imp (fun hm ↦ hm.comp g'.monotone) (fun ha' ↦ ha'.comp_monotone g'.monotone)
      · exact hg' b (Finset.mem_erase.mpr ⟨hba, hb⟩)

private lemma mem_of_filter_notMem_card_le {α : Type*} [DecidableEq α]
    {C : Finset (Finset α)} (hC : IsChain (· ≤ ·) (C : Set (Finset α)))
    {x y : α} (hle : (C.filter fun A ↦ x ∉ A).card ≤ (C.filter fun A ↦ y ∉ A).card)
    {A : Finset α} (hAC : A ∈ C) (hyA : y ∈ A) : x ∈ A := by
  let Ux := C.filter fun B ↦ x ∉ B
  let Uy := C.filter fun B ↦ y ∉ B
  have hsub : Ux ⊆ Uy := by
    by_contra hnot
    obtain ⟨B₀, hB₀x, hB₀y⟩ := Finset.not_subset.mp hnot
    have hB₀C : B₀ ∈ C := (Finset.mem_filter.mp hB₀x).1
    have hxB₀ : x ∉ B₀ := (Finset.mem_filter.mp hB₀x).2
    have hyB₀ : y ∈ B₀ := by
      by_contra hny; exact hB₀y (Finset.mem_filter.mpr ⟨hB₀C, hny⟩)
    have hU_sub : Uy ⊂ Ux := Finset.ssubset_iff_subset_ne.mpr ⟨fun B hB ↦ by
      obtain ⟨hBC, hyB⟩ := Finset.mem_filter.mp hB
      refine Finset.mem_filter.mpr ⟨hBC, fun hxB ↦ ?_⟩
      rcases eq_or_ne B B₀ with rfl | hne
      · exact hxB₀ hxB
      · rcases hC hBC hB₀C hne with hBB₀ | hB₀B
        · exact hxB₀ (hBB₀ hxB)
        · exact hyB (hB₀B hyB₀), fun heq ↦ hB₀y (heq ▸ hB₀x)⟩
    have hlt : Uy.card < Ux.card := Finset.card_lt_card hU_sub
    dsimp only [Ux, Uy] at hlt
    omega
  by_contra hxA
  exact (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hAC, hxA⟩))).2 hyA

/-- Winter's antichain-vs-cube upper bound: for every `t ≥ 1`, there exists `n₀` such that
`twoColorPosetRamsey (AntichainPoset (Fin t)) (Finset (Fin n)) ≤ n + 3` for all `n ≥ n₀`. -/
theorem twoColorPosetRamsey_antichainPoset_le_add_three {t : ℕ} (ht : 1 ≤ t) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      twoColorPosetRamsey (AntichainPoset (Fin t)) (Finset (Fin n)) ≤ n + 3 := by
  refine ⟨iteratedES (t - 1) 3, fun n hn ↦ twoColorPosetRamsey_le_iff.mpr fun χ ↦ ?_⟩
  by_cases hAnti : HasMonoPosetCopy (AntichainPoset (Fin t)) χ false
  · exact Or.inl hAnti
  · right
    let s : Finset (Finset (Fin (n + 3))) := Finset.univ.filter fun A ↦ χ A = false
    have hs_anti : ∀ A : Finset (Finset (Fin (n + 3))), A ⊆ s →
        IsAntichain (· ≤ ·) (A : Set (Finset (Fin (n + 3)))) → A.card ≤ t - 1 :=
      fun A hAs hA ↦ by
      by_contra hgt
      obtain ⟨A', hA'A, hA'card⟩ := Finset.exists_subset_card_eq (by omega : t ≤ A.card)
      let e : Fin t ≃ ↥A' := (A'.equivFinOfCardEq hA'card).symm
      let emb : AntichainPoset (Fin t) ↪o Finset (Fin (n + 3)) :=
        OrderEmbedding.ofMapLEIff (fun x ↦ (e x.toDiscrete).1) fun x y ↦
          ⟨fun hsub ↦ by
            by_contra hne
            have hne' : (e x.toDiscrete : Finset (Fin (n + 3))) ≠ e y.toDiscrete := fun heq ↦
              hne (AntichainPoset.le_iff.mpr (congrArg AntichainPoset.ofDiscrete
                (e.injective (Subtype.ext heq))))
            exact hA (hA'A (e x.toDiscrete).2) (hA'A (e y.toDiscrete).2) hne' hsub,
           fun hle ↦ (AntichainPoset.le_iff.mp hle) ▸ le_rfl⟩
      exact hAnti ⟨emb, fun x ↦ (Finset.mem_filter.mp (hAs (hA'A (e x.toDiscrete).2))).2⟩
    obtain ⟨𝒞, h𝒞_card, h𝒞_mem, -, h𝒞_union⟩ :=
      Finset.exists_chain_partition_of_forall_antichain_le s hs_anti
    let rank (C : Finset (Finset (Fin (n + 3)))) (x : Fin (n + 3)) : ℕ :=
      (C.filter fun A ↦ x ∉ A).card
    obtain ⟨g, hg⟩ := exists_orderEmbedding_monotone_or_antitone_finset (t - 1) 𝒞 rank
      (hn.trans (Nat.le_add_right n 3)) h𝒞_card
    let y₂ : Fin (n + 3) := g 0; let y₁ : Fin (n + 3) := g 1; let y₃ : Fin (n + 3) := g 2
    have hy₂₁ : y₂ < y₁ := g.strictMono (by decide : (0 : Fin 3) < 1)
    have hy₁₃ : y₁ < y₃ := g.strictMono (by decide : (1 : Fin 3) < 2)
    have hy₂₃ : y₂ < y₃ := hy₂₁.trans hy₁₃
    let A : Finset (Fin (n + 3)) := {y₁}; let B : Finset (Fin (n + 3)) := Finset.univ.erase y₃
    let Y : Finset (Fin (n + 3)) := {y₂}; let X : Finset (Fin (n + 3)) := (B.erase y₁).erase y₂
    have hAB : A ⊆ B := Finset.singleton_subset_iff.mpr
      (Finset.mem_erase.mpr ⟨hy₁₃.ne, Finset.mem_univ y₁⟩)
    have hXY : Disjoint X Y := Finset.disjoint_singleton_right.mpr (Finset.notMem_erase y₂ _)
    have hsub : X ∪ Y ⊆ B \ A := fun z hz ↦ by
      rcases Finset.mem_union.mp hz with hzX | hzY
      · have hz1 := Finset.mem_erase.mp hzX; have hz2 := Finset.mem_erase.mp hz1.2
        exact Finset.mem_sdiff.mpr ⟨hz2.2, fun hA ↦ hz2.1 (Finset.mem_singleton.mp hA)⟩
      · rw [Finset.mem_singleton.mp hzY]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hy₂₃.ne, Finset.mem_univ y₂⟩,
          fun hA ↦ hy₂₁.ne (Finset.mem_singleton.mp hA)⟩
    have hX_card : X.card = n := by
      have hy₁B : y₁ ∈ B := Finset.mem_erase.mpr ⟨hy₁₃.ne, Finset.mem_univ y₁⟩
      have hy₂B' : y₂ ∈ B.erase y₁ :=
        Finset.mem_erase.mpr ⟨hy₂₁.ne, Finset.mem_erase.mpr ⟨hy₂₃.ne, Finset.mem_univ y₂⟩⟩
      rw [Finset.card_erase_of_mem hy₂B', Finset.card_erase_of_mem hy₁B,
        Finset.card_erase_of_mem (Finset.mem_univ y₃), Finset.card_univ, Fintype.card_fin]
      omega
    rcases exists_mono_boolCube_or_yChain_Icc hAB hXY hsub Y.equivFin.symm χ true with
      ⟨f, -, hf_col⟩ | ⟨C_y, hC_y, hIcc, -, hC_col⟩
    · let eCast :=
        (finsetOrderIsoOfEquiv (finCastOrderIso hX_card.symm).toEquiv).toOrderEmbedding
      exact ⟨eCast.trans f, fun s ↦ hf_col (eCast s)⟩
    · exfalso
      let i₀ : Fin Y.card.succ := 0; let Z₀ := A ∪ C_y i₀
      have hZ₀_s : Z₀ ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ Z₀, by simpa using hC_col i₀⟩
      rw [← h𝒞_union, Finset.mem_biUnion] at hZ₀_s
      obtain ⟨C, hC_mem, hZ₀C⟩ := hZ₀_s
      have hy₁_Z₀ : y₁ ∈ Z₀ := (hIcc i₀).1 (Finset.mem_singleton_self y₁)
      have hy₃_Z₀ : y₃ ∉ Z₀ := fun h ↦ (Finset.mem_erase.mp ((hIcc i₀).2 h)).1 rfl
      have hy₂_Z₀ : y₂ ∉ Z₀ := fun h ↦ by
        rcases Finset.mem_union.mp h with hy₂A | hy₂C
        · exact hy₂₁.ne (Finset.mem_singleton.mp hy₂A)
        · have hmemY : y₂ ∈ C_y i₀ ∩ Y := Finset.mem_inter.mpr ⟨hy₂C, Finset.mem_singleton_self y₂⟩
          rw [hC_y.inter_right hXY i₀] at hmemY
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hmemY
          obtain ⟨j, hj, _⟩ := hmemY; exact Nat.not_lt_zero j.val hj
      have hC_ch : IsChain (· ≤ ·) (C : Set (Finset (Fin (n + 3)))) := (h𝒞_mem C hC_mem).2.2
      rcases hg C hC_mem with hmono | hanti
      · exact hy₂_Z₀ (mem_of_filter_notMem_card_le hC_ch (hmono (by decide : (0 : Fin 3) ≤ 1))
          hZ₀C hy₁_Z₀)
      · exact hy₃_Z₀ (mem_of_filter_notMem_card_le hC_ch (hanti (by decide : (1 : Fin 3) ≤ 2))
          hZ₀C hy₁_Z₀)

/-- Winter's exact asymptotic formula: for every `t ≥ 3`, there exists `n₀` such that
`twoColorPosetRamsey (AntichainPoset (Fin t)) (Finset (Fin n)) = n + 3` for all `n ≥ n₀`. -/
theorem twoColorPosetRamsey_antichainPoset_eq_add_three {t : ℕ} (ht : 3 ≤ t) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      twoColorPosetRamsey (AntichainPoset (Fin t)) (Finset (Fin n)) = n + 3 := by
  obtain ⟨n₀, hn₀⟩ := twoColorPosetRamsey_antichainPoset_le_add_three (by omega : 1 ≤ t)
  refine ⟨n₀, fun n hn ↦ le_antisymm (hn₀ n hn) ?_⟩
  have h1 : AntichainPoset (Fin 3) ↪o AntichainPoset (Fin t) :=
    OrderEmbedding.ofMapLEIff (fun x ↦ .ofDiscrete (Fin.castLE ht x.toDiscrete)) fun x y ↦ by
      simp only [AntichainPoset.le_iff, AntichainPoset.ext_iff]
      exact ⟨fun h ↦ Fin.ext (congrArg (Fin.val : Fin t → ℕ) h), fun h ↦ congrArg (Fin.castLE ht) h⟩
  exact (le_twoColorPosetRamsey_antichainPoset_three n).trans
    (twoColorPosetRamsey_le_of_orderEmbedding h1
      ((OrderIso.refl (Finset (Fin n))).toOrderEmbedding))

end AntichainBounds

/-! ### 4. Nontrivial Witnesses -/

section Witnesses

/-- Exact evaluation: `twoColorPosetRamsey (Fin 2) (Finset (Fin 1)) = 2`. -/
theorem twoColorPosetRamsey_fin_two_one :
    twoColorPosetRamsey (Fin 2) (Finset (Fin 1)) = 2 := by
  refine le_antisymm (twoColorPosetRamsey_fin_le_add (by decide : 1 ≤ 2)) ?_
  refine Nat.succ_le_of_lt (lt_twoColorPosetRamsey_iff.mpr
    ⟨fun A : Finset (Fin 1) ↦ decide (A ≠ ∅), ?_, ?_⟩)
  · rintro ⟨f, hf⟩
    have hlt := f.lt_iff_lt.mpr (by decide : (0 : Fin 2) < 1)
    have h0 : f 0 = ∅ := by simpa using hf 0
    have h1 : f 1 = ∅ := by simpa using hf 1
    rw [h0, h1] at hlt; exact lt_irrefl _ hlt
  · rintro ⟨g, hg⟩
    have hs : ∀ s : Finset (Fin 1), g s = Finset.univ := fun s ↦ by
      have hp : 0 < (g s).card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (by simpa using hg s))
      have hl : (g s).card ≤ 1 := by simpa using Finset.card_le_univ (g s)
      exact Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
    exact absurd (g.injective ((hs ∅).trans (hs {0}).symm)) (by decide)

/-- Exact evaluation: `twoColorPosetRamsey (Fin 3) (Finset (Fin 1)) = 3`. -/
theorem twoColorPosetRamsey_fin_three_one :
    twoColorPosetRamsey (Fin 3) (Finset (Fin 1)) = 3 := by
  refine le_antisymm (twoColorPosetRamsey_fin_le_add (by decide : 1 ≤ 3)) ?_
  refine Nat.succ_le_of_lt (lt_twoColorPosetRamsey_iff.mpr
    ⟨fun A : Finset (Fin 2) ↦ decide (A.card = 2), ?_, ?_⟩)
  · rintro ⟨f, hf⟩
    have h01 := Finset.card_lt_card (f.lt_iff_lt.mpr (by decide : (0 : Fin 3) < 1))
    have h12 := Finset.card_lt_card (f.lt_iff_lt.mpr (by decide : (1 : Fin 3) < 2))
    have h2_ne : (f 2).card ≠ 2 := by simpa using hf 2
    have h2_le : (f 2).card ≤ 2 := by simpa using Finset.card_le_univ (f 2)
    omega
  · rintro ⟨g, hg⟩
    have hs : ∀ s : Finset (Fin 1), g s = Finset.univ := fun s ↦ Finset.eq_univ_of_card _
      ((by simpa using hg s : (g s).card = 2).trans (Fintype.card_fin 2).symm)
    exact absurd (g.injective ((hs ∅).trans (hs {0}).symm)) (by decide)

/-- Exact evaluation: `twoColorPosetRamsey (AntichainPoset (Fin 2)) (Finset (Fin 1)) = 3`. -/
theorem twoColorPosetRamsey_antichainPoset_two_one :
    twoColorPosetRamsey (AntichainPoset (Fin 2)) (Finset (Fin 1)) = 3 := by
  refine le_antisymm ?_ (le_twoColorPosetRamsey_antichainPoset_two 1)
  refine twoColorPosetRamsey_le_iff.mpr fun χ ↦ ?_
  by_cases hAnti : HasMonoPosetCopy (AntichainPoset (Fin 2)) χ false
  · exact Or.inl hAnti
  · right
    have hcmp_of_false : ∀ A B : Finset (Fin 3), χ A = false → χ B = false → A ⊆ B ∨ B ⊆ A :=
      fun A B hA hB ↦ by_contra fun hnot ↦ by
        push Not at hnot
        let g : AntichainPoset (Fin 2) ↪o Finset (Fin 3) :=
          OrderEmbedding.ofMapLEIff (fun x ↦ if x.toDiscrete = 0 then A else B) fun x y ↦ by
            rcases x with ⟨x⟩; rcases y with ⟨y⟩
            by_cases hx0 : x = 0 <;> by_cases hy0 : y = 0
            · subst hx0 hy0; simp
            · have hy1 : y = 1 := by omega
              subst hx0 hy1; simp [hnot.1]
            · have hx1 : x = 1 := by omega
              subst hx1 hy0; simp [hnot.2]
            · have hx1 : x = 1 := by omega
              have hy1 : y = 1 := by omega
              subst hx1 hy1; simp
        exact hAnti ⟨g, fun x ↦ by
          rcases x with ⟨x⟩; change χ (if x = 0 then A else B) = false
          by_cases hx0 : x = 0 <;> simp [hx0, hA, hB]⟩
    have hpair_true : ∀ A B : Finset (Fin 3),
        A ⊂ B → χ A = true → χ B = true → HasMonoPosetCopy (Finset (Fin 1)) χ true :=
      fun A B hAB hA hB ↦ by
        have hne_sing : ∀ {s : Finset (Fin 1)}, s ≠ ∅ → s = {0} := fun {s} hs ↦ by
          ext x; rcases x with ⟨x, hx⟩; have hx0 : x = 0 := by omega
          subst hx0; simpa [Finset.eq_empty_iff_forall_notMem] using hs
        let g : Finset (Fin 1) ↪o Finset (Fin 3) :=
          OrderEmbedding.ofMapLEIff (fun s ↦ if s = ∅ then A else B) fun s₁ s₂ ↦ by
            by_cases h1 : s₁ = ∅ <;> by_cases h2 : s₂ = ∅
            · subst h1 h2; simp
            · subst h1; rw [hne_sing h2]; simp [hAB.le]
            · subst h2; rw [hne_sing h1]; simp [not_le_of_gt hAB]
            · rw [hne_sing h1, hne_sing h2]; simp
        exact ⟨g, fun s ↦ by
          change χ (if s = ∅ then A else B) = true; by_cases hs : s = ∅ <;> simp [hs, hA, hB]⟩
    have hfl : ∀ {A B : Finset (Fin 3)}, ¬ (A ⊆ B ∨ B ⊆ A) →
        χ A ≠ true → χ B ≠ true → False := fun hncmp hA hB ↦
      hncmp (hcmp_of_false _ _ (Bool.eq_false_iff.mpr hA) (Bool.eq_false_iff.mpr hB))
    have hex1 : ∃ s₁ ∈ ({({0} : Finset (Fin 3)), {1}, {2}} : Finset (Finset (Fin 3))),
        ∃ s₂ ∈ ({({0} : Finset (Fin 3)), {1}, {2}} : Finset (Finset (Fin 3))),
          s₁ ≠ s₂ ∧ χ s₁ = true ∧ χ s₂ = true := by
      by_cases h0 : χ {0} = true <;> by_cases h1 : χ {1} = true <;> by_cases h2 : χ {2} = true
      exacts [⟨{0}, by simp, {1}, by simp, by decide, h0, h1⟩,
        ⟨{0}, by simp, {1}, by simp, by decide, h0, h1⟩,
        ⟨{0}, by simp, {2}, by simp, by decide, h0, h2⟩, (hfl (by decide) h1 h2).elim,
        ⟨{1}, by simp, {2}, by simp, by decide, h1, h2⟩, (hfl (by decide) h0 h2).elim,
        (hfl (by decide) h0 h1).elim, (hfl (by decide) h0 h1).elim]
    have hex2 : ∃ p ∈ ({({0, 1} : Finset (Fin 3)), {0, 2}, {1, 2}} : Finset (Finset (Fin 3))),
        χ p = true := by
      by_cases h01 : χ {0, 1} = true
      · exact ⟨{0, 1}, by simp, h01⟩
      · by_cases h02 : χ {0, 2} = true
        · exact ⟨{0, 2}, by simp, h02⟩
        · exact (hfl (by decide) h01 h02).elim
    obtain ⟨s₁, hs₁, s₂, hs₂, hne, hcs₁, hcs₂⟩ := hex1
    obtain ⟨p, hp, hcp⟩ := hex2
    have hsub_or : s₁ ⊂ p ∨ s₂ ⊂ p := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs₁ hs₂ hp
      rcases hs₁ with rfl | rfl | rfl <;> rcases hs₂ with rfl | rfl | rfl <;>
        rcases hp with rfl | rfl | rfl <;> first | exact absurd rfl hne | decide
    exact hsub_or.elim (fun h1 ↦ hpair_true s₁ p h1 hcs₁ hcp)
      (fun h2 ↦ hpair_true s₂ p h2 hcs₂ hcp)

end Witnesses

end Order
