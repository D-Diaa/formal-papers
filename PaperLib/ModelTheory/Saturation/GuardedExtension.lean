module

public import PaperLib.ModelTheory.GuardedFragment.Defs
public import PaperLib.ModelTheory.Saturation.CountablyIncomplete

import PaperLib.ModelTheory.Semantics.GuardedSublanguage
import PaperLib.ModelTheory.GuardedFragment.ScottNormalForm
import PaperLib.ModelTheory.Saturation.DefinableSetDichotomy

/-!
# Multi-Tuple Realization and Guarded Bisimilarity Extensions in $\omega$-Saturated Structures

This module proves multi-tuple type realization for $\omega$-saturated first-order structures,
defines guarded bisimilarity on finite variable slots (`GFBisimilarTuple`), and establishes the
guarded zig extension theorem into $\omega$-saturated structures over arbitrary relational
subsignatures under standard Lean axioms.

## Main definitions

- `PaperLib.ModelTheory.GuardedFragment.GFBisimilarTuple`: guarded bisimilarity between two
  variable assignments $\alpha : \mathbb{N} \to M_1$ and $\beta : \mathbb{N} \to M_2$ on a finite
  set of variable slots $S \subseteq \mathbb{N}$ over a relational subsignature $V_0$.

## Main results

- `PaperLib.ModelTheory.GuardedFragment.IsOmegaSaturated.exists_realize_fin_type`: every finitely
  satisfiable $m$-type over a finite parameter set $Y \subseteq M$ in an $\omega$-saturated
  structure $M$ is realized by an $m$-tuple in $M$.
- `PaperLib.ModelTheory.GuardedFragment.gfBisimilarTuple_iff`,
  `PaperLib.ModelTheory.GuardedFragment.GFBisimilarTuple.realize_iff`,
  `PaperLib.ModelTheory.GuardedFragment.GFBisimilarTuple.refl`,
  `PaperLib.ModelTheory.GuardedFragment.GFBisimilarTuple.symm`,
  `PaperLib.ModelTheory.GuardedFragment.GFBisimilarTuple.trans`,
  `PaperLib.ModelTheory.GuardedFragment.GFBisimilarTuple.mono`,
  `PaperLib.ModelTheory.GuardedFragment.GFBisimilarTuple.mono_vocab`,
  `PaperLib.ModelTheory.GuardedFragment.GFBisimilarTuple.relMap_iff`: equivalence, monotonicity,
  and invariance of $V_0$-relational atoms on $S$.
- `PaperLib.ModelTheory.GuardedFragment.GFBisimilarTuple.exists_extension_of_isOmegaSaturated`:
  guarded zig extension property for `GFBisimilarTuple` into an $\omega$-saturated target
  structure $M_2$ across an atomic guard $G$ with $V_0$-relation symbol.

## References

- H. Andréka, I. Németi, and J. van Benthem, *Modal languages and bounded fragments of predicate
  logic*, Journal of Philosophical Logic **27** (1998), 217–274.
- C. C. Chang and H. J. Keisler, *Model Theory*, 3rd ed., Studies in Logic and the Foundations of
  Mathematics **73**, North-Holland, 1990.
- W. Hodges, *Model Theory*, Encyclopedia of Mathematics and its Applications **42**, Cambridge
  University Press, 1993.
-/

public section

namespace PaperLib.ModelTheory.GuardedFragment

open FirstOrder FirstOrder.Language

universe u v w w₁ w₂

/-! ### Multi-Tuple Type Realization in $\omega$-Saturated Structures -/

section OmegaSaturatedTuple

/-- **Multi-Tuple Type Realization in $\omega$-Saturated Structures**: every finitely satisfiable
partial $m$-type $\Gamma \subseteq L(Y).\mathrm{Formula}(\mathrm{Fin}\ m)$ over a finite
parameter subset $Y \subseteq M$ in an $\omega$-saturated structure $M$ is realized by an
$m$-tuple in $M$. -/
theorem IsOmegaSaturated.exists_realize_fin_type
    {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (hsat : L.IsOmegaSaturated M) (Y : Set M) (hY : Y.Finite) (m : ℕ)
    (Γ : Set (L[[↥Y]].Formula (Fin m)))
    (hfin : ∀ s : Finset (L[[↥Y]].Formula (Fin m)), (s : Set _) ⊆ Γ →
      ∃ v : Fin m → M, ∀ φ ∈ s, φ.Realize v) :
    ∃ v : Fin m → M, ∀ φ ∈ Γ, φ.Realize v := by
  classical
  have hLam : L.IsLambdaSaturated M Cardinal.aleph0 :=
    isOmegaSaturated_iff_isLambdaSaturated_aleph0.mp hsat
  have : Finite ↥Y := hY.to_subtype
  have hI : Cardinal.mk ↥Y < (Cardinal.aleph0 : Cardinal.{w}) := Cardinal.mk_lt_aleph0
  let p : Set (L.Formula (↥Y ⊕ Fin m)) := BoundedFormula.constantsVarsEquiv '' Γ
  have hCon : (fun y : ↥Y ↦ (L.con y : M)) = Subtype.val := funext fun _ ↦ rfl
  have hp : L.IsFinitelySatisfiableOver (Subtype.val : ↥Y → M) p := by
    rw [isFinitelySatisfiableOver_iff]
    intro s hs
    let s₀ : Finset (L[[↥Y]].Formula (Fin m)) := s.image BoundedFormula.constantsVarsEquiv.symm
    have hs₀ : (s₀ : Set _) ⊆ Γ := by
      intro φ hφ
      rw [Finset.mem_coe, Finset.mem_image] at hφ
      rcases hφ with ⟨ψ, hψ, rfl⟩
      rcases hs hψ with ⟨φ', hφ', rfl⟩
      rwa [_root_.Equiv.symm_apply_apply]
    obtain ⟨v, hv⟩ := hfin s₀ hs₀
    refine ⟨v, fun ψ hψ ↦ ?_⟩
    have hreal := hv _ (Finset.mem_image_of_mem _ hψ)
    rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv (L := L) (α := ↥Y) (M := M),
      _root_.Equiv.apply_symm_apply, hCon] at hreal
    exact hreal
  obtain ⟨v, hv⟩ := IsLambdaSaturated.exists_realize_fin_type le_rfl hLam hI Subtype.val p hp
  refine ⟨v, fun φ hφ ↦ ?_⟩
  rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv (L := L) (α := ↥Y) (M := M),
    hCon]
  exact hv _ ⟨φ, hφ, rfl⟩

end OmegaSaturatedTuple

/-! ### Guarded Bisimilarity on Finite Variable Slots -/

section GFBisimilarTuple

/-- **Guarded Bisimilarity on Finite Variable Slots**: two variable assignments
$\alpha : \mathbb{N} \to M_1$ and $\beta : \mathbb{N} \to M_2$ are $V_0$-guarded bisimilar on
a finite set of variable slots $S \subseteq \mathbb{N}$ if they satisfy the same well-guarded
$\mathrm{GF}$ formulas over $V_0$ whose free variables lie in `S.image Sum.inl`. -/
def GFBisimilarTuple {L : Language.{u, v}} {M₁ : Type w₁} {M₂ : Type w₂}
    [L.Structure M₁] [L.Structure M₂] (V₀ : Set (Σ n, L.Relations n))
    (S : Finset ℕ) (α : ℕ → M₁) (β : ℕ → M₂) : Prop :=
  ∀ (θ : GFFormula L (ℕ ⊕ ℕ)) (d₁ : ℕ → M₁) (d₂ : ℕ → M₂),
    θ.WellGuarded → θ.relVocab ⊆ V₀ → θ.freeVars ⊆ S.image Sum.inl →
      (θ.Realize (Sum.elim α d₁) ↔ θ.Realize (Sum.elim β d₂))

/-- Characterization of `GFBisimilarTuple`. -/
theorem gfBisimilarTuple_iff {L : Language.{u, v}} {M₁ : Type w₁} {M₂ : Type w₂}
    [L.Structure M₁] [L.Structure M₂] {V₀ : Set (Σ n, L.Relations n)}
    {S : Finset ℕ} {α : ℕ → M₁} {β : ℕ → M₂} :
    GFBisimilarTuple V₀ S α β ↔
      ∀ (θ : GFFormula L (ℕ ⊕ ℕ)) (d₁ : ℕ → M₁) (d₂ : ℕ → M₂),
        θ.WellGuarded → θ.relVocab ⊆ V₀ → θ.freeVars ⊆ S.image Sum.inl →
          (θ.Realize (Sum.elim α d₁) ↔ θ.Realize (Sum.elim β d₂)) :=
  Iff.rfl

/-- Transfer of `GFFormula.Realize` across `GFBisimilarTuple`. -/
theorem GFBisimilarTuple.realize_iff {L : Language.{u, v}} {M₁ : Type w₁} {M₂ : Type w₂}
    [L.Structure M₁] [L.Structure M₂] {V₀ : Set (Σ n, L.Relations n)}
    {S : Finset ℕ} {α : ℕ → M₁} {β : ℕ → M₂} (h : GFBisimilarTuple V₀ S α β)
    {θ : GFFormula L (ℕ ⊕ ℕ)} (hWG : θ.WellGuarded) (hVoc : θ.relVocab ⊆ V₀)
    (hFree : θ.freeVars ⊆ S.image Sum.inl) (d₁ : ℕ → M₁) (d₂ : ℕ → M₂) :
    θ.Realize (Sum.elim α d₁) ↔ θ.Realize (Sum.elim β d₂) :=
  h θ d₁ d₂ hWG hVoc hFree

/-- Reflexivity of guarded bisimilarity on finite variable slots. -/
theorem GFBisimilarTuple.refl {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (V₀ : Set (Σ n, L.Relations n)) (S : Finset ℕ) (α : ℕ → M) :
    GFBisimilarTuple V₀ S α α := by
  intro θ d₁ d₂ _ _ hFree
  refine θ.realize_congr fun z hz ↦ ?_
  rcases Finset.mem_image.mp (hFree hz) with ⟨_, _, rfl⟩
  rfl

/-- Symmetry of guarded bisimilarity on finite variable slots. -/
theorem GFBisimilarTuple.symm {L : Language.{u, v}} {M₁ : Type w₁} {M₂ : Type w₂}
    [L.Structure M₁] [L.Structure M₂] {V₀ : Set (Σ n, L.Relations n)}
    {S : Finset ℕ} {α : ℕ → M₁} {β : ℕ → M₂} (h : GFBisimilarTuple V₀ S α β) :
    GFBisimilarTuple V₀ S β α :=
  fun θ d₂ d₁ hWG hVoc hFree ↦ (h θ d₁ d₂ hWG hVoc hFree).symm

/-- Transitivity of guarded bisimilarity on finite variable slots. -/
theorem GFBisimilarTuple.trans {L : Language.{u, v}} {M₁ : Type w₁} {M₂ : Type w₂}
    {M₃ : Type*} [L.Structure M₁] [L.Structure M₂] [L.Structure M₃]
    {V₀ : Set (Σ n, L.Relations n)} {S : Finset ℕ}
    {α : ℕ → M₁} {β : ℕ → M₂} {γ : ℕ → M₃}
    (h₁₂ : GFBisimilarTuple V₀ S α β) (h₂₃ : GFBisimilarTuple V₀ S β γ) :
    GFBisimilarTuple V₀ S α γ :=
  fun θ d₁ d₃ hWG hVoc hFree ↦
    (h₁₂ θ d₁ β hWG hVoc hFree).trans (h₂₃ θ β d₃ hWG hVoc hFree)

/-- Monotonicity of `GFBisimilarTuple` under restriction to a subset of variable slots. -/
theorem GFBisimilarTuple.mono {L : Language.{u, v}} {M₁ : Type w₁} {M₂ : Type w₂}
    [L.Structure M₁] [L.Structure M₂] {V₀ : Set (Σ n, L.Relations n)}
    {S S' : Finset ℕ} (hSS' : S' ⊆ S) {α : ℕ → M₁} {β : ℕ → M₂}
    (h : GFBisimilarTuple V₀ S α β) : GFBisimilarTuple V₀ S' α β :=
  fun θ d₁ d₂ hWG hVoc hFree ↦
    h θ d₁ d₂ hWG hVoc (hFree.trans (Finset.image_subset_image hSS'))

/-- Monotonicity of `GFBisimilarTuple` under restriction to a subsignature. -/
theorem GFBisimilarTuple.mono_vocab {L : Language.{u, v}} {M₁ : Type w₁} {M₂ : Type w₂}
    [L.Structure M₁] [L.Structure M₂] {V₀ V₀' : Set (Σ n, L.Relations n)} (hV : V₀' ⊆ V₀)
    {S : Finset ℕ} {α : ℕ → M₁} {β : ℕ → M₂} (h : GFBisimilarTuple V₀ S α β) :
    GFBisimilarTuple V₀' S α β :=
  fun θ d₁ d₂ hWG hVoc hFree ↦ h θ d₁ d₂ hWG (hVoc.trans hV) hFree

/-- Guarded bisimilar tuples agree on all $V_0$-relational atoms whose arguments lie in $S$. -/
theorem GFBisimilarTuple.relMap_iff {L : Language.{u, v}} {M₁ : Type w₁} {M₂ : Type w₂}
    [L.Structure M₁] [L.Structure M₂] {V₀ : Set (Σ n, L.Relations n)}
    {S : Finset ℕ} {α : ℕ → M₁} {β : ℕ → M₂} (h : GFBisimilarTuple V₀ S α β)
    {n : ℕ} {R : L.Relations n} (hR : ⟨n, R⟩ ∈ V₀) (ts : Fin n → ℕ)
    (hts : ∀ i, ts i ∈ S) :
    Structure.RelMap R (α ∘ ts) ↔ Structure.RelMap R (β ∘ ts) := by
  have hFree : (GFFormula.rel R (Sum.inl ∘ ts : Fin n → ℕ ⊕ ℕ)).freeVars ⊆ S.image Sum.inl := by
    intro x hx
    simp only [GFFormula.freeVars_rel, Finset.mem_image, Finset.mem_univ, true_and,
      Function.comp_apply] at hx
    rcases hx with ⟨i, rfl⟩
    exact Finset.mem_image_of_mem Sum.inl (hts i)
  have hEq := h (.rel R (Sum.inl ∘ ts)) α β (GFFormula.wellGuarded_rel R (Sum.inl ∘ ts))
    (Set.singleton_subset_iff.mpr hR) hFree
  simpa only [GFFormula.realize_rel, ← Function.comp_assoc, Sum.elim_comp_inl] using hEq

end GFBisimilarTuple

/-! ### Guarded Zig Extension Theorem into $\omega$-Saturated Structures -/

section GuardedZigExtension

private def shiftSlotMap (base m : ℕ) : ℕ ⊕ ℕ → ℕ ⊕ ℕ
  | Sum.inl n => if base ≤ n ∧ n < base + m then Sum.inr (n - base) else Sum.inl n
  | Sum.inr r => Sum.inr (m + r)

private lemma shiftSlotMap_injective (base m : ℕ) : Function.Injective (shiftSlotMap base m) := by
  intro x₁ x₂ hx
  cases x₁ with
  | inl n₁ =>
    cases x₂ with
    | inl n₂ =>
      by_cases h₁ : base ≤ n₁ ∧ n₁ < base + m <;> by_cases h₂ : base ≤ n₂ ∧ n₂ < base + m
      · simp only [shiftSlotMap, h₁, h₂] at hx
        exact congrArg Sum.inl (by have hEq := Sum.inr.inj hx; omega)
      · simp only [shiftSlotMap, h₁, h₂] at hx
        exact False.elim (Sum.inl_ne_inr hx.symm)
      · simp only [shiftSlotMap, h₁, h₂] at hx
        exact False.elim (Sum.inl_ne_inr hx)
      · simp only [shiftSlotMap, h₁, h₂] at hx
        exact hx
    | inr r₂ =>
      by_cases h₁ : base ≤ n₁ ∧ n₁ < base + m
      · simp only [shiftSlotMap, h₁] at hx
        have hEq := Sum.inr.inj hx
        omega
      · simp only [shiftSlotMap, h₁] at hx
        exact False.elim (Sum.inl_ne_inr hx)
  | inr r₁ =>
    cases x₂ with
    | inl n₂ =>
      by_cases h₂ : base ≤ n₂ ∧ n₂ < base + m
      · simp only [shiftSlotMap, h₂] at hx
        have hEq := Sum.inr.inj hx
        omega
      · simp only [shiftSlotMap, h₂] at hx
        exact False.elim (Sum.inl_ne_inr hx.symm)
    | inr r₂ =>
      simp only [shiftSlotMap] at hx
      have hEq := Sum.inr.inj hx
      exact congrArg Sum.inr (by omega)

private lemma shiftSlotMap_inl_of_lt {base m k : ℕ} (hk : k < base) :
    shiftSlotMap base m (Sum.inl k) = Sum.inl k := by
  dsimp only [shiftSlotMap]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_le_of_gt hk)]

private lemma shiftSlotMap_inl_add {base m : ℕ} (j : Fin m) :
    shiftSlotMap base m (Sum.inl (base + j.1)) = Sum.inr j.1 := by
  dsimp only [shiftSlotMap]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨Nat.le_add_right base j.1, by omega⟩ h]
  simp

private lemma relVocab_gfBigAnd_subset {L : Language.{u, v}} {Var : Type*}
    {V₀ : Set (Σ n, L.Relations n)} (l : List (GFFormula L Var))
    (h : ∀ φ ∈ l, φ.relVocab ⊆ V₀) : (GFFormula.gfBigAnd l).relVocab ⊆ V₀ := by
  induction l with
  | nil =>
    rw [GFFormula.gfBigAnd_nil, GFFormula.relVocab_top]
    exact Set.empty_subset _
  | cons φ tl ih =>
    rw [GFFormula.gfBigAnd_cons, GFFormula.relVocab_and]
    exact Set.union_subset (h φ List.mem_cons_self)
      (ih fun ψ hψ ↦ h ψ (List.mem_cons_of_mem φ hψ))

/-- **Guarded Zig Extension Theorem**: given a guarded bisimilarity $G F$-tuple equivalence between
$\alpha_1 : \mathbb{N} \to M_1$ and $\beta_1 : \mathbb{N} \to M_2$ on slots $S$, an
$\omega$-saturated target structure $M_2$, a guard atom $G$ over $V_0$ whose variable set is
$K \cup \{\mathrm{base} + j \mid j < m\}$ with $K \subseteq S$ strictly below $\mathrm{base}$,
and an assignment $\alpha_2 : \mathbb{N} \to M_1$ agreeing with $\alpha_1$ on $K$ and satisfying
$G$, there exists a corresponding assignment $\beta_2 : \mathbb{N} \to M_2$ agreeing with $\beta_1$
on $K$ such that $\alpha_2$ and $\beta_2$ are $V_0$-guarded bisimilar on
$K \cup \{\mathrm{base} + j \mid j < m\}$. -/
theorem GFBisimilarTuple.exists_extension_of_isOmegaSaturated
    {L : Language.{u, v}} {M₁ : Type w₁} {M₂ : Type w₂}
    [L.Structure M₁] [L.Structure M₂] [Nonempty M₁] [Nonempty M₂]
    (hsat₂ : L.IsOmegaSaturated M₂)
    {V₀ : Set (Σ n, L.Relations n)} {S : Finset ℕ} {α₁ : ℕ → M₁} {β₁ : ℕ → M₂}
    (hBisim : GFBisimilarTuple V₀ S α₁ β₁)
    {K : Finset ℕ} (hK : K ⊆ S) {m base : ℕ} (hbase : ∀ k ∈ K, k < base)
    {G : GFGuard L ℕ} (hGR : ⟨G.n, G.R⟩ ∈ V₀)
    (hGvars : G.vars = K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ base + j.1))
    {α₂ : ℕ → M₁} (hAgree : ∀ k ∈ K, α₂ k = α₁ k) (hGα : G.Realize α₂) :
    ∃ β₂ : ℕ → M₂, (∀ k ∈ K, β₂ k = β₁ k) ∧
      GFBisimilarTuple V₀ (K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ base + j.1))
        α₂ β₂ := by
  classical
  let S_new : Finset ℕ := K ∪ (Finset.univ : Finset (Fin m)).image (fun j ↦ base + j.1)
  let Y : Set M₂ := β₁ '' (K : Set ℕ)
  have hY : Y.Finite := K.finite_toSet.image β₁
  let d₀₁ : ℕ → M₁ := fun _ ↦ Classical.arbitrary M₁
  let d₀₂ : ℕ → M₂ := fun _ ↦ Classical.arbitrary M₂
  let ρ_new : (z : ℕ ⊕ ℕ) → z ∈ S_new.image Sum.inl → ↥Y ⊕ Fin m := fun z hz ↦
    match z, hz with
    | Sum.inl n, hz =>
      if hn : n ∈ K then
        Sum.inl ⟨β₁ n, n, hn, rfl⟩
      else
        have hRange : base ≤ n ∧ n - base < m := by
          rcases Finset.mem_image.mp hz with ⟨n', hn', heq⟩
          obtain rfl : n' = n := Sum.inl.inj heq
          rcases Finset.mem_union.mp hn' with hnK | hnImg
          · exact False.elim (hn hnK)
          · rcases Finset.mem_image.mp hnImg with ⟨j, _, rfl⟩
            exact ⟨Nat.le_add_right base j.1, by omega⟩
        Sum.inr ⟨n - base, hRange.2⟩
    | Sum.inr _, hz =>
      False.elim (by
        rcases Finset.mem_image.mp hz with ⟨_, _, heq⟩
        exact Sum.inl_ne_inr heq)
  let toConst : (θ : GFFormula L (ℕ ⊕ ℕ)) → θ.freeVars ⊆ S_new.image Sum.inl →
      L[[↥Y]].Formula (Fin m) := fun θ hFree ↦
    BoundedFormula.constantsVarsEquiv.symm
      ((gfToFormula θ).restrictFreeVar fun v ↦
        ρ_new v.1 (hFree (freeVarFinset_gfToFormula_subset θ v.2)))
  have hReal_toConst : ∀ (θ : GFFormula L (ℕ ⊕ ℕ)) (hFree : θ.freeVars ⊆ S_new.image Sum.inl)
      (v : Fin m → M₂) (g : ℕ ⊕ ℕ → M₂),
      (∀ k ∈ K, g (Sum.inl k) = β₁ k) →
      (∀ j : Fin m, g (Sum.inl (base + j.1)) = v j) →
      ((toConst θ hFree).Realize v ↔ θ.Realize g) := by
    intro θ hFree v g hgK hgV
    dsimp only [toConst]
    rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv (L := L) (α := ↥Y)
      (M := M₂), _root_.Equiv.apply_symm_apply]
    have hCon : (fun y : ↥Y ↦ (L.con y : M₂)) = Subtype.val := funext fun _ ↦ rfl
    have hEq_ρ : ∀ (z : ℕ ⊕ ℕ) (hz : z ∈ S_new.image Sum.inl),
        Sum.elim Subtype.val v (ρ_new z hz) = g z := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨n, hnS, rfl⟩
      dsimp only [ρ_new]
      by_cases hnK : n ∈ K
      · rw [dite_eq_left hnK]
        exact (hgK n hnK).symm
      · rw [dite_eq_right hnK]
        rcases Finset.mem_union.mp hnS with hnK' | hnImg
        · exact False.elim (hnK hnK')
        · rcases Finset.mem_image.mp hnImg with ⟨j, _, hEq⟩
          have hj_sub : ∀ hlt : n - base < m, (⟨n - base, hlt⟩ : Fin m) = j := fun _ ↦
            Fin.ext (show n - base = j.1 by omega)
          simp only [Sum.elim_inr]
          rw [hj_sub _, ← hEq, hgV j]
    rw [hCon]
    exact (BoundedFormula.realize_restrictFreeVar g
      (fun a ↦ hEq_ρ a.1 (hFree (freeVarFinset_gfToFormula_subset θ a.2)))).trans
      (realize_gfToFormula g θ)
  let Γ : Set (L[[↥Y]].Formula (Fin m)) :=
    { χ | ∃ (θ : GFFormula L (ℕ ⊕ ℕ)) (hFree : θ.freeVars ⊆ S_new.image Sum.inl),
      θ.WellGuarded ∧ θ.relVocab ⊆ V₀ ∧ θ.Realize (Sum.elim α₂ d₀₁) ∧
        toConst θ hFree = χ }
  have hfin : ∀ s : Finset (L[[↥Y]].Formula (Fin m)), (s : Set _) ⊆ Γ →
      ∃ v : Fin m → M₂, ∀ χ ∈ s, χ.Realize v := by
    intro s hs
    let preθ : ∀ χ ∈ s, GFFormula L (ℕ ⊕ ℕ) := fun χ hχ ↦ Classical.choose (hs hχ)
    let θList : List (GFFormula L (ℕ ⊕ ℕ)) := s.attach.toList.map fun q ↦ preθ q.1 q.2
    let Θ : GFFormula L (ℕ ⊕ ℕ) := GFFormula.gfBigAnd θList
    have hΘ_WG : Θ.WellGuarded := (GFFormula.wellGuarded_gfBigAnd θList).mpr fun θ hθ ↦ by
      rcases List.mem_map.mp hθ with ⟨q, _, rfl⟩
      rcases Classical.choose_spec (hs q.2) with ⟨_, hWG, _, _, _⟩
      exact hWG
    have hΘ_Voc : Θ.relVocab ⊆ V₀ := relVocab_gfBigAnd_subset θList fun θ hθ ↦ by
      rcases List.mem_map.mp hθ with ⟨q, _, rfl⟩
      rcases Classical.choose_spec (hs q.2) with ⟨_, _, hVoc, _, _⟩
      exact hVoc
    have hΘ_Free : Θ.freeVars ⊆ S_new.image Sum.inl := fun z hz ↦ by
      obtain ⟨θ, hθ, hzθ⟩ := (GFFormula.mem_freeVars_gfBigAnd θList z).mp hz
      rcases List.mem_map.mp hθ with ⟨q, _, rfl⟩
      rcases Classical.choose_spec (hs q.2) with ⟨hFree, _, _, _, _⟩
      exact hFree hzθ
    have hΘ_Real : Θ.Realize (Sum.elim α₂ d₀₁) :=
      (GFFormula.realize_gfBigAnd _ θList).mpr fun θ hθ ↦ by
        rcases List.mem_map.mp hθ with ⟨q, _, rfl⟩
        rcases Classical.choose_spec (hs q.2) with ⟨_, _, _, hR, _⟩
        exact hR
    let f : ℕ ⊕ ℕ → ℕ ⊕ ℕ := shiftSlotMap base m
    have hf_inj : Function.Injective f := shiftSlotMap_injective base m
    let Y_bound : Finset (ℕ ⊕ ℕ) := (Finset.univ : Finset (Fin m)).image (fun j ↦ Sum.inr j.1)
    let G' : GFGuard L (ℕ ⊕ ℕ) := gfGuardRename (f ∘ Sum.inl) G
    let Θ' : GFFormula L (ℕ ⊕ ℕ) := gfFormulaRename f Θ
    let Ψ : GFFormula L (ℕ ⊕ ℕ) := GFFormula.existsGuarded Y_bound G' Θ'
    have hG'vars : G'.vars = (S_new.image Sum.inl).image f := by
      rw [gfGuardRename_vars, hGvars, ← Finset.image_image]
    have hΨ_WG : Ψ.WellGuarded := by
      refine ⟨?_, ?_, gfFormulaRename_wellGuarded f hΘ_WG⟩
      · rw [hG'vars]
        exact (gfFormulaRename_freeVars f Θ).trans (Finset.image_subset_image hΘ_Free)
      · intro z hz
        rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
        rw [hG'vars]
        refine Finset.mem_image.mpr ⟨Sum.inl (base + j.1), ?_, shiftSlotMap_inl_add j⟩
        exact Finset.mem_image_of_mem Sum.inl
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    have hΨ_Voc : Ψ.relVocab ⊆ V₀ := by
      rw [GFFormula.relVocab_existsGuarded, gfFormulaRename_relVocab]
      exact Set.union_subset (Set.singleton_subset_iff.mpr hGR) hΘ_Voc
    have hΨ_Free : Ψ.freeVars ⊆ S.image Sum.inl := by
      intro z hz
      simp only [Ψ, GFFormula.freeVars_existsGuarded, Finset.mem_sdiff, Finset.mem_union] at hz
      have hzG' : z ∈ G'.vars := by
        rcases hz.1 with h1 | h2
        · exact h1
        · exact hΨ_WG.1 h2
      rw [hG'vars] at hzG'
      rcases Finset.mem_image.mp hzG' with ⟨w, hw, rfl⟩
      rcases Finset.mem_image.mp hw with ⟨n, hnS, rfl⟩
      rcases Finset.mem_union.mp hnS with hnK | hnImg
      · dsimp only [f]
        rw [shiftSlotMap_inl_of_lt (hbase n hnK)]
        exact Finset.mem_image_of_mem Sum.inl (hK hnK)
      · rcases Finset.mem_image.mp hnImg with ⟨j, _, rfl⟩
        exfalso
        apply hz.2
        dsimp only [f]
        rw [shiftSlotMap_inl_add j]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    let g₁' : ℕ ⊕ ℕ → M₁ := fun z ↦
      match z with
      | Sum.inl n => α₁ n
      | Sum.inr r => if hr : r < m then α₂ (base + r) else d₀₁ r
    have hg₁'_out : ∀ z ∉ Y_bound, g₁' z = Sum.elim α₁ d₀₁ z := by
      intro z hz
      cases z with
      | inl n => rfl
      | inr r =>
        dsimp only [g₁', Sum.elim_inr]
        have hnot : ¬ r < m := fun hr ↦ hz (Finset.mem_image.mpr ⟨⟨r, hr⟩, Finset.mem_univ _, rfl⟩)
        rw [dite_eq_right hnot]
    have hg₁'_comp : AgreeOn (S_new.image Sum.inl) (g₁' ∘ f) (Sum.elim α₂ d₀₁) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨n, hnS, rfl⟩
      rcases Finset.mem_union.mp hnS with hnK | hnImg
      · simp only [Function.comp_apply, f, shiftSlotMap_inl_of_lt (hbase n hnK), g₁',
          Sum.elim_inl]
        exact (hAgree n hnK).symm
      · rcases Finset.mem_image.mp hnImg with ⟨j, _, rfl⟩
        simp only [Function.comp_apply, f, shiftSlotMap_inl_add j, g₁',
          dite_eq_left j.isLt, Sum.elim_inl]
    have hΨ_M₁ : Ψ.Realize (Sum.elim α₁ d₀₁) := by
      rw [GFFormula.realize_existsGuarded]
      refine ⟨g₁', hg₁'_out, ?_, ?_⟩
      · have hG'Real : G'.Realize g₁' ↔ G.Realize (g₁' ∘ (f ∘ Sum.inl)) := by
          cases G
          simp only [G', gfGuardRename_mk, GFGuard.realize_mk, Function.comp_assoc]
        rw [hG'Real]
        refine (G.realize_congr ?_).mpr hGα
        intro n hn
        rw [hGvars] at hn
        exact hg₁'_comp (Sum.inl n) (Finset.mem_image_of_mem Sum.inl hn)
      · rw [realize_gfFormulaRename_iff hf_inj]
        exact (Θ.realize_congr (hg₁'_comp.mono hΘ_Free)).mpr hΘ_Real
    have hΨ_M₂ : Ψ.Realize (Sum.elim β₁ d₀₂) :=
      (hBisim Ψ d₀₁ d₀₂ hΨ_WG hΨ_Voc hΨ_Free).mp hΨ_M₁
    rw [GFFormula.realize_existsGuarded] at hΨ_M₂
    rcases hΨ_M₂ with ⟨g₂', hg₂'_out, _, hΘ'_M₂⟩
    rw [realize_gfFormulaRename_iff hf_inj, GFFormula.realize_gfBigAnd] at hΘ'_M₂
    let v : Fin m → M₂ := fun j ↦ g₂' (Sum.inr j.1)
    refine ⟨v, fun χ hχ ↦ ?_⟩
    rcases Classical.choose_spec (hs hχ) with ⟨hFree_χ, _, _, _, hEq_χ⟩
    rw [← hEq_χ]
    refine (hReal_toConst (preθ χ hχ) hFree_χ v (g₂' ∘ f) ?_ ?_).mpr ?_
    · intro k hk
      simp only [Function.comp_apply, f, shiftSlotMap_inl_of_lt (hbase k hk)]
      exact hg₂'_out (Sum.inl k) fun hmem ↦ by
        rcases Finset.mem_image.mp hmem with ⟨_, _, heq⟩
        exact Sum.inl_ne_inr heq.symm
    · intro j
      simp only [Function.comp_apply, f, shiftSlotMap_inl_add j, v]
    · exact hΘ'_M₂ (preθ χ hχ)
        (List.mem_map.mpr ⟨⟨χ, hχ⟩, Finset.mem_toList.mpr (Finset.mem_attach s ⟨χ, hχ⟩), rfl⟩)
  obtain ⟨v, hv⟩ := IsOmegaSaturated.exists_realize_fin_type hsat₂ Y hY m Γ hfin
  let β₂ : ℕ → M₂ := fun n ↦
    if h : base ≤ n ∧ n < base + m then v ⟨n - base, by omega⟩ else β₁ n
  have hβ₂_K : ∀ k ∈ K, β₂ k = β₁ k := fun k hk ↦ by
    dsimp only [β₂]
    exact dite_eq_right (fun h ↦ absurd h.1 (not_le_of_gt (hbase k hk)))
  have hβ₂_v : ∀ j : Fin m, β₂ (base + j.1) = v j := fun j ↦ by
    dsimp only [β₂]
    have hIn : base ≤ base + j.1 ∧ base + j.1 < base + m := ⟨Nat.le_add_right base j.1, by omega⟩
    rw [dite_eq_left hIn]
    exact congrArg v (Fin.ext (show base + j.1 - base = j.1 by omega))
  refine ⟨β₂, hβ₂_K, fun θ d₁ d₂ hWG hVoc hFree ↦ ?_⟩
  have hAgree_α : AgreeOn (S_new.image Sum.inl) (Sum.elim α₂ d₁) (Sum.elim α₂ d₀₁) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨n, _, rfl⟩
    rfl
  have hα_iff : θ.Realize (Sum.elim α₂ d₁) ↔ θ.Realize (Sum.elim α₂ d₀₁) :=
    θ.realize_congr (hAgree_α.mono hFree)
  have hβ_iff : (toConst θ hFree).Realize v ↔ θ.Realize (Sum.elim β₂ d₂) :=
    hReal_toConst θ hFree v (Sum.elim β₂ d₂) (fun k hk ↦ hβ₂_K k hk) (fun j ↦ hβ₂_v j)
  constructor
  · intro hα
    exact hβ_iff.mp (hv (toConst θ hFree) ⟨θ, hFree, hWG, hVoc, hα_iff.mp hα, rfl⟩)
  · intro hβ
    by_contra hNotα
    have hNotα₀ : (GFFormula.not θ).Realize (Sum.elim α₂ d₀₁) := by
      rw [GFFormula.realize_not]
      exact fun h ↦ hNotα (hα_iff.mpr h)
    have hNotβ := (hReal_toConst (.not θ) hFree v (Sum.elim β₂ d₂)
      (fun k hk ↦ hβ₂_K k hk) (fun j ↦ hβ₂_v j)).mp
      (hv (toConst (.not θ) hFree) ⟨.not θ, hFree, hWG, hVoc, hNotα₀, rfl⟩)
    exact hNotβ hβ

end GuardedZigExtension

end PaperLib.ModelTheory.GuardedFragment

end
