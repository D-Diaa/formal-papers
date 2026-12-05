module

public import Mathlib.Order.Hom.WithTopBot
public import Mathlib.Order.PFilter
public import Mathlib.Order.Sigma
public import Mathlib.Order.UpperLower.Relative
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.SetLike.Fintype
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Coproducts, Lexicographic Sums, Relative Subsets, and Series–Parallel Enumeration

Order and lattice decompositions of `LowerSet` and `UpperSet` on disjoint unions, lexicographic
sums, pointed extensions, finite chains, and relative subsets, with Stanley's series–parallel
enumeration formulas and the linear-order characterization of `Order.Ideal` and `Order.PFilter`.

## Main declarations

- `LowerSet.sumOrderIso`, `UpperSet.sumOrderIso`, `LowerSet.sigmaOrderIso`, `UpperSet.sigmaOrderIso`
- `LowerSet.sumLexOrderIso`, `LowerSet.sumLexOrderIsoRight`, `UpperSet.sumLexOrderIso`,
  `UpperSet.sumLexOrderIsoLeft`, `LowerSet.withBotOrderIso`, `LowerSet.withTopOrderIso`,
  `UpperSet.withBotOrderIso`, `UpperSet.withTopOrderIso`, `LowerSet.finOrderIso`,
  `UpperSet.finOrderIso`
- `LowerSet.natCard_eq_natCard_upperSet`, `LowerSet.natCard_sum`, `UpperSet.natCard_sum`,
  `LowerSet.natCard_sigma`, `UpperSet.natCard_sigma`, `LowerSet.natCard_sumLex_add_one`,
  `UpperSet.natCard_sumLex_add_one`, `LowerSet.natCard_withBot`, `LowerSet.natCard_withTop`,
  `UpperSet.natCard_withBot`, `UpperSet.natCard_withTop`, `LowerSet.natCard_fin`,
  `UpperSet.natCard_fin`, `LowerSet.natCard_finTwo_sum_sumLex_finTwo`
- `RelLowerSet.orderIsoSubtype`, `RelUpperSet.orderIsoSubtype`, `RelLowerSet.instCompleteLattice`,
  `RelLowerSet.instCompletelyDistribLattice`, `RelUpperSet.instCompleteLattice`,
  `RelUpperSet.instCompletelyDistribLattice`
- `Order.isIdeal_iff_isLowerSet_and_nonempty`, `Order.isPFilter_iff_isUpperSet_and_nonempty`,
  `Order.Ideal.orderIsoLowerSetNeBot`, `Order.PFilter.orderIsoUpperSetNeTop`,
  `Order.boolProdLowerSetWitness`, `Order.not_isIdeal_boolProdLowerSetWitness`,
  `Order.exists_nontrivial_isLowerSet_nonempty_not_isIdeal`
-/

@[expose] public section

section DisjointCoproduct
section Sum
variable {α β : Type*} [LE α] [LE β]

private lemma isLowerSet_inl_union_inr (I : LowerSet α) (J : LowerSet β) :
    IsLowerSet (Sum.inl '' (I : Set α) ∪ Sum.inr '' (J : Set β)) := by
  rintro y x hxy (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) <;> cases x
  · exact Or.inl ⟨_, I.lower (Sum.inl_le_inl_iff.mp hxy) ha, rfl⟩
  · exact (Sum.not_inr_le_inl hxy).elim
  · exact (Sum.not_inl_le_inr hxy).elim
  · exact Or.inr ⟨_, J.lower (Sum.inr_le_inr_iff.mp hxy) hb, rfl⟩

/-- Order isomorphism `LowerSet (α ⊕ β) ≃o LowerSet α × LowerSet β` via `Sum.inl` and `Sum.inr`. -/
def LowerSet.sumOrderIso : LowerSet (α ⊕ β) ≃o LowerSet α × LowerSet β where
  toFun S := (⟨Sum.inl ⁻¹' (S : Set (α ⊕ β)), fun _ _ h hb ↦ S.lower (Sum.inl_le_inl_iff.mpr h) hb⟩,
    ⟨Sum.inr ⁻¹' (S : Set (α ⊕ β)), fun _ _ h hb ↦ S.lower (Sum.inr_le_inr_iff.mpr h) hb⟩)
  invFun p := ⟨Sum.inl '' (p.1 : Set α) ∪ Sum.inr '' (p.2 : Set β),
    by exact isLowerSet_inl_union_inr p.1 p.2⟩
  left_inv S := SetLike.ext fun x ↦ by cases x <;> (simp; rfl)
  right_inv p := Prod.ext (SetLike.ext fun _ ↦ by simp) (SetLike.ext fun _ ↦ by simp)
  map_rel_iff' := ⟨fun h x hx ↦ by cases x with | inl _ => exact h.1 hx | inr _ => exact h.2 hx,
    fun h ↦ ⟨fun _ ha ↦ h ha, fun _ hb ↦ h hb⟩⟩

/-- First component of `LowerSet.sumOrderIso S` is the `Sum.inl` preimage. -/
@[simp, grind =] lemma LowerSet.sumOrderIso_apply_fst (S : LowerSet (α ⊕ β)) :
    (LowerSet.sumOrderIso S).1 =
      ⟨Sum.inl ⁻¹' (S : Set (α ⊕ β)), fun _ _ h hb ↦ S.lower (Sum.inl_le_inl_iff.mpr h) hb⟩ := rfl

/-- Second component of `LowerSet.sumOrderIso S` is the `Sum.inr` preimage. -/
@[simp, grind =] lemma LowerSet.sumOrderIso_apply_snd (S : LowerSet (α ⊕ β)) :
    (LowerSet.sumOrderIso S).2 =
      ⟨Sum.inr ⁻¹' (S : Set (α ⊕ β)), fun _ _ h hb ↦ S.lower (Sum.inr_le_inr_iff.mpr h) hb⟩ := rfl

/-- Underlying set of `LowerSet.sumOrderIso.symm p`. -/
@[simp, grind =] lemma LowerSet.coe_sumOrderIso_symm_apply (p : LowerSet α × LowerSet β) :
    (LowerSet.sumOrderIso.symm p : Set (α ⊕ β)) = Sum.inl '' p.1 ∪ Sum.inr '' p.2 := rfl

/-- Membership criterion for `LowerSet.sumOrderIso.symm p`. -/
@[simp, grind =] lemma LowerSet.mem_sumOrderIso_symm_apply (p : LowerSet α × LowerSet β)
    (x : α ⊕ β) : x ∈ LowerSet.sumOrderIso.symm p ↔
      x ∈ Sum.inl '' (p.1 : Set α) ∪ Sum.inr '' (p.2 : Set β) := Iff.rfl

private lemma isUpperSet_inl_union_inr (U : UpperSet α) (V : UpperSet β) :
    IsUpperSet (Sum.inl '' (U : Set α) ∪ Sum.inr '' (V : Set β)) := by
  rintro x y hxy (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) <;> cases y
  · exact Or.inl ⟨_, U.upper (Sum.inl_le_inl_iff.mp hxy) ha, rfl⟩
  · exact (Sum.not_inl_le_inr hxy).elim
  · exact (Sum.not_inr_le_inl hxy).elim
  · exact Or.inr ⟨_, V.upper (Sum.inr_le_inr_iff.mp hxy) hb, rfl⟩

/-- Order isomorphism `UpperSet (α ⊕ β) ≃o UpperSet α × UpperSet β` under reverse inclusion. -/
def UpperSet.sumOrderIso : UpperSet (α ⊕ β) ≃o UpperSet α × UpperSet β where
  toFun S := (⟨Sum.inl ⁻¹' (S : Set (α ⊕ β)), fun _ _ h ha ↦ S.upper (Sum.inl_le_inl_iff.mpr h) ha⟩,
    ⟨Sum.inr ⁻¹' (S : Set (α ⊕ β)), fun _ _ h ha ↦ S.upper (Sum.inr_le_inr_iff.mpr h) ha⟩)
  invFun p := ⟨Sum.inl '' (p.1 : Set α) ∪ Sum.inr '' (p.2 : Set β),
    by exact isUpperSet_inl_union_inr p.1 p.2⟩
  left_inv S := SetLike.ext fun x ↦ by cases x <;> (simp; rfl)
  right_inv p := Prod.ext (SetLike.ext fun _ ↦ by simp) (SetLike.ext fun _ ↦ by simp)
  map_rel_iff' := ⟨fun h x hx ↦ by cases x with | inl _ => exact h.1 hx | inr _ => exact h.2 hx,
    fun h ↦ ⟨fun _ ha ↦ h ha, fun _ hb ↦ h hb⟩⟩

/-- First component of `UpperSet.sumOrderIso S` is the `Sum.inl` preimage. -/
@[simp, grind =] lemma UpperSet.sumOrderIso_apply_fst (S : UpperSet (α ⊕ β)) :
    (UpperSet.sumOrderIso S).1 =
      ⟨Sum.inl ⁻¹' (S : Set (α ⊕ β)), fun _ _ h ha ↦ S.upper (Sum.inl_le_inl_iff.mpr h) ha⟩ := rfl

/-- Second component of `UpperSet.sumOrderIso S` is the `Sum.inr` preimage. -/
@[simp, grind =] lemma UpperSet.sumOrderIso_apply_snd (S : UpperSet (α ⊕ β)) :
    (UpperSet.sumOrderIso S).2 =
      ⟨Sum.inr ⁻¹' (S : Set (α ⊕ β)), fun _ _ h ha ↦ S.upper (Sum.inr_le_inr_iff.mpr h) ha⟩ := rfl

/-- Underlying set of `UpperSet.sumOrderIso.symm p`. -/
@[simp, grind =] lemma UpperSet.coe_sumOrderIso_symm_apply (p : UpperSet α × UpperSet β) :
    (UpperSet.sumOrderIso.symm p : Set (α ⊕ β)) = Sum.inl '' p.1 ∪ Sum.inr '' p.2 := rfl

/-- Membership criterion for `UpperSet.sumOrderIso.symm p`. -/
@[simp, grind =] lemma UpperSet.mem_sumOrderIso_symm_apply (p : UpperSet α × UpperSet β)
    (x : α ⊕ β) : x ∈ UpperSet.sumOrderIso.symm p ↔
      x ∈ Sum.inl '' (p.1 : Set α) ∪ Sum.inr '' (p.2 : Set β) := Iff.rfl

/-- `UpperSet.sumOrderIso` intertwines set complementation `.compl` with `LowerSet.sumOrderIso`. -/
@[simp] theorem UpperSet.sumOrderIso_compl (S : UpperSet (α ⊕ β)) :
    LowerSet.sumOrderIso S.compl =
      ((UpperSet.sumOrderIso S).1.compl, (UpperSet.sumOrderIso S).2.compl) := rfl
end Sum

section Sigma
variable {ι : Type*} {α : ι → Type*} [∀ i, LE (α i)]

private lemma isLowerSet_sigma_setOf (f : ∀ i, LowerSet (α i)) :
    IsLowerSet {p : Σ i, α i | p.2 ∈ f p.1} := by
  rintro ⟨i, y⟩ ⟨j, x⟩ hqp hp; obtain ⟨hji, hle⟩ := Sigma.le_def.mp hqp
  dsimp only at hji hle hp ⊢; subst hji; exact (f j).lower hle hp

/-- Restricting along `Sigma.mk i` gives `LowerSet (Σ i, α i) ≃o ∀ i, LowerSet (α i)`. -/
def LowerSet.sigmaOrderIso : LowerSet (Σ i, α i) ≃o ∀ i, LowerSet (α i) where
  toFun S i := ⟨Sigma.mk i ⁻¹' (S : Set (Σ j, α j)),
    fun _ _ h hb ↦ S.lower (Sigma.mk_le_mk_iff.mpr h) hb⟩
  invFun f := ⟨{p : Σ i, α i | p.2 ∈ f p.1}, by exact isLowerSet_sigma_setOf f⟩
  left_inv _ := SetLike.ext fun ⟨_, _⟩ ↦ Iff.rfl
  right_inv _ := funext fun _ ↦ SetLike.ext fun _ ↦ Iff.rfl
  map_rel_iff' := ⟨fun h ⟨i, _⟩ hx ↦ h i hx, fun h i _ hx ↦ h hx⟩

/-- Evaluation of `LowerSet.sigmaOrderIso S` at index `i`. -/
@[simp, grind =] lemma LowerSet.sigmaOrderIso_apply (S : LowerSet (Σ i, α i)) (i : ι) :
    LowerSet.sigmaOrderIso S i =
      ⟨Sigma.mk i ⁻¹' S, fun _ _ h hb ↦ S.lower (Sigma.mk_le_mk_iff.mpr h) hb⟩ := rfl

/-- Underlying set of `LowerSet.sigmaOrderIso.symm f`. -/
@[simp, grind =] lemma LowerSet.coe_sigmaOrderIso_symm_apply (f : ∀ i, LowerSet (α i)) :
    (LowerSet.sigmaOrderIso.symm f : Set (Σ i, α i)) = {p : Σ i, α i | p.2 ∈ f p.1} := rfl

/-- Membership criterion for `LowerSet.sigmaOrderIso.symm f`. -/
@[simp, grind =] lemma LowerSet.mem_sigmaOrderIso_symm_apply (f : ∀ i, LowerSet (α i))
    (p : Σ i, α i) : p ∈ LowerSet.sigmaOrderIso.symm f ↔ p.2 ∈ f p.1 := Iff.rfl

private lemma isUpperSet_sigma_setOf (f : ∀ i, UpperSet (α i)) :
    IsUpperSet {p : Σ i, α i | p.2 ∈ f p.1} := by
  rintro ⟨i, x⟩ ⟨j, y⟩ hpq hp; obtain ⟨hij, hle⟩ := Sigma.le_def.mp hpq
  dsimp only at hij hle hp ⊢; subst hij; exact (f i).upper hle hp

/-- Restricting along `Sigma.mk i` gives `UpperSet (Σ i, α i) ≃o ∀ i, UpperSet (α i)`. -/
def UpperSet.sigmaOrderIso : UpperSet (Σ i, α i) ≃o ∀ i, UpperSet (α i) where
  toFun S i := ⟨Sigma.mk i ⁻¹' (S : Set (Σ j, α j)),
    fun _ _ h ha ↦ S.upper (Sigma.mk_le_mk_iff.mpr h) ha⟩
  invFun f := ⟨{p : Σ i, α i | p.2 ∈ f p.1}, by exact isUpperSet_sigma_setOf f⟩
  left_inv _ := SetLike.ext fun ⟨_, _⟩ ↦ Iff.rfl
  right_inv _ := funext fun _ ↦ SetLike.ext fun _ ↦ Iff.rfl
  map_rel_iff' := ⟨fun h ⟨i, _⟩ hx ↦ h i hx, fun h i _ hx ↦ h hx⟩

/-- Evaluation of `UpperSet.sigmaOrderIso S` at index `i`. -/
@[simp, grind =] lemma UpperSet.sigmaOrderIso_apply (S : UpperSet (Σ i, α i)) (i : ι) :
    UpperSet.sigmaOrderIso S i =
      ⟨Sigma.mk i ⁻¹' S, fun _ _ h ha ↦ S.upper (Sigma.mk_le_mk_iff.mpr h) ha⟩ := rfl

/-- Underlying set of `UpperSet.sigmaOrderIso.symm f`. -/
@[simp, grind =] lemma UpperSet.coe_sigmaOrderIso_symm_apply (f : ∀ i, UpperSet (α i)) :
    (UpperSet.sigmaOrderIso.symm f : Set (Σ i, α i)) = {p : Σ i, α i | p.2 ∈ f p.1} := rfl

/-- Membership criterion for `UpperSet.sigmaOrderIso.symm f`. -/
@[simp, grind =] lemma UpperSet.mem_sigmaOrderIso_symm_apply (f : ∀ i, UpperSet (α i))
    (p : Σ i, α i) : p ∈ UpperSet.sigmaOrderIso.symm f ↔ p.2 ∈ f p.1 := Iff.rfl

/-- `UpperSet.sigmaOrderIso` intertwines `.compl` with `LowerSet.sigmaOrderIso`. -/
@[simp] theorem UpperSet.sigmaOrderIso_compl (S : UpperSet (Σ i, α i)) :
    LowerSet.sigmaOrderIso S.compl = fun i ↦ (UpperSet.sigmaOrderIso S i).compl := rfl
end Sigma
end DisjointCoproduct

section SumLex
variable {α β : Type*} [Preorder α] [Preorder β]

private lemma isLowerSet_sumLex_inl (I : LowerSet α) :
    IsLowerSet ((toLex ∘ Sum.inl) '' (I : Set α) : Set (α ⊕ₗ β)) := by
  intro z y hyz ⟨a, ha, hza⟩; subst hza; rcases hy : ofLex y with a' | b'
  · exact ⟨a', I.lower (Sum.Lex.inl_le_inl_iff.mp (by rwa [← toLex_ofLex y, hy] at hyz)) ha,
      by rw [Function.comp_apply, ← hy, toLex_ofLex]⟩
  · exact (Sum.Lex.not_inr_le_inl (by rwa [← toLex_ofLex y, hy] at hyz)).elim

private lemma isLowerSet_sumLex_inr (J : LowerSet β) :
    IsLowerSet (Set.range (toLex ∘ Sum.inl : α → α ⊕ₗ β) ∪ (toLex ∘ Sum.inr) '' (J : Set β)) := by
  intro z y hyz hz; rcases hy : ofLex y with a' | b'
  · exact Or.inl ⟨a', by rw [Function.comp_apply, ← hy, toLex_ofLex]⟩
  · rcases hz with ⟨_, rfl⟩ | ⟨b, hb, rfl⟩
    · exact (Sum.Lex.not_inr_le_inl (by rwa [← toLex_ofLex y, hy] at hyz)).elim
    · exact Or.inr ⟨b', J.lower (Sum.Lex.inr_le_inr_iff.mp (by rwa [← toLex_ofLex y, hy] at hyz))
        hb, by rw [Function.comp_apply, ← hy, toLex_ofLex]⟩

/-- Canonical order isomorphism `LowerSet (α ⊕ₗ β) ≃o LowerSet α ⊕ₗ {J : LowerSet β // J ≠ ⊥}`. -/
noncomputable def LowerSet.sumLexOrderIso :
    LowerSet (α ⊕ₗ β) ≃o LowerSet α ⊕ₗ {J : LowerSet β // J ≠ ⊥} where
  toFun K :=
    let I : LowerSet α := ⟨(toLex ∘ Sum.inl) ⁻¹' (K : Set (α ⊕ₗ β)),
      K.lower.preimage Sum.Lex.inl_mono⟩
    let J : LowerSet β := ⟨(toLex ∘ Sum.inr) ⁻¹' (K : Set (α ⊕ₗ β)),
      K.lower.preimage Sum.Lex.inr_mono⟩
    have := Classical.propDecidable (J = ⊥)
    if h : J = ⊥ then toLex (Sum.inl I) else toLex (Sum.inr ⟨J, h⟩)
  invFun x := match ofLex x with
    | Sum.inl I => ⟨(toLex ∘ Sum.inl) '' (I : Set α), by exact isLowerSet_sumLex_inl I⟩
    | Sum.inr J => ⟨Set.range (toLex ∘ Sum.inl) ∪ (toLex ∘ Sum.inr) '' (J.1 : Set β),
        by exact isLowerSet_sumLex_inr J.1⟩
  left_inv K := by
    dsimp only; split_ifs with h <;> refine SetLike.ext fun x ↦ ?_
    · rcases hx : ofLex x with a | b <;> rw [← toLex_ofLex x, hx]
      · simp
      · simpa using fun hbK ↦ LowerSet.notMem_bot ((SetLike.ext_iff.mp h b).mp hbK)
    · obtain ⟨b₀, hb₀⟩ := LowerSet.coe_nonempty.mpr h
      rcases hx : ofLex x with a | b <;> rw [← toLex_ofLex x, hx]
      · simpa using K.lower (Sum.Lex.inl_le_inr a b₀) hb₀
      · simp
  right_inv x := by
    rcases hx : ofLex x with I | ⟨J, hJ⟩ <;> rw [← toLex_ofLex x, hx] <;> dsimp only [ofLex_toLex]
    · have hbot : (⟨(toLex ∘ Sum.inr) ⁻¹' ((toLex ∘ Sum.inl) '' (I : Set α)),
          (isLowerSet_sumLex_inl I).preimage Sum.Lex.inr_mono⟩ : LowerSet β) = ⊥ :=
        SetLike.ext fun _ ↦ by simp
      split_ifs with h
      · congr 2; ext; simp
      · exact (h hbot).elim
    · have hinr : (⟨(toLex ∘ Sum.inr) ⁻¹' (Set.range (toLex ∘ Sum.inl : α → α ⊕ₗ β) ∪
          (toLex ∘ Sum.inr) '' (J : Set β)),
          (isLowerSet_sumLex_inr J).preimage Sum.Lex.inr_mono⟩ : LowerSet β) = J :=
        SetLike.ext fun _ ↦ by simp
      split_ifs with h
      · exact (hJ (hinr ▸ h)).elim
      · exact congr_arg (toLex ∘ Sum.inr) (Subtype.ext hinr)
  map_rel_iff' {K₁ K₂} := by
    dsimp only [Equiv.coe_fn_mk]; split_ifs with h₁ h₂ h₂
    · rw [Sum.Lex.inl_le_inl_iff]; refine ⟨fun h x hx ↦ ?_, fun h _ ha ↦ h ha⟩
      rcases hxeq : ofLex x with a | b <;> rw [← toLex_ofLex x, hxeq] at hx ⊢
      · exact h hx
      · exact (LowerSet.notMem_bot ((SetLike.ext_iff.mp h₁ b).mp hx)).elim
    · simp only [Sum.Lex.inl_le_inr, true_iff]; obtain ⟨b₀, hb₀⟩ := LowerSet.coe_nonempty.mpr h₂
      intro x hx; rcases hxeq : ofLex x with a | b <;> rw [← toLex_ofLex x, hxeq] at hx ⊢
      · exact K₂.lower (Sum.Lex.inl_le_inr a b₀) hb₀
      · exact (LowerSet.notMem_bot ((SetLike.ext_iff.mp h₁ b).mp hx)).elim
    · simp only [Sum.Lex.not_inr_le_inl, false_iff]
      obtain ⟨b₀, hb₀⟩ := LowerSet.coe_nonempty.mpr h₁
      exact fun hle ↦ LowerSet.notMem_bot ((SetLike.ext_iff.mp h₂ b₀).mp (hle hb₀))
    · rw [Sum.Lex.inr_le_inr_iff, Subtype.mk_le_mk]; refine ⟨fun h x hx ↦ ?_, fun h _ hb ↦ h hb⟩
      rcases hxeq : ofLex x with a | b <;> rw [← toLex_ofLex x, hxeq] at hx ⊢
      · obtain ⟨b₀, hb₀⟩ := LowerSet.coe_nonempty.mpr h₂
        exact K₂.lower (Sum.Lex.inl_le_inr a b₀) hb₀
      · exact h hx

/-- Definitional unfolding of `LowerSet.sumLexOrderIso`. -/
lemma LowerSet.sumLexOrderIso_def (K : LowerSet (α ⊕ₗ β)) : LowerSet.sumLexOrderIso K =
    (let I : LowerSet α := ⟨(toLex ∘ Sum.inl) ⁻¹' (K : Set (α ⊕ₗ β)),
      K.lower.preimage Sum.Lex.inl_mono⟩
    let J : LowerSet β := ⟨(toLex ∘ Sum.inr) ⁻¹' (K : Set (α ⊕ₗ β)),
      K.lower.preimage Sum.Lex.inr_mono⟩
    have := Classical.propDecidable (J = ⊥)
    if h : J = ⊥ then toLex (Sum.inl I) else toLex (Sum.inr ⟨J, h⟩)) := rfl

/-- Underlying set of `LowerSet.sumLexOrderIso.symm` on the left summand. -/
@[simp, grind =] lemma LowerSet.coe_sumLexOrderIso_symm_inl (I : LowerSet α) :
    ((LowerSet.sumLexOrderIso (α := α) (β := β)).symm (toLex (Sum.inl I)) : Set (α ⊕ₗ β)) =
      (toLex ∘ Sum.inl) '' (I : Set α) := rfl

/-- Underlying set of `LowerSet.sumLexOrderIso.symm` on the right summand. -/
@[simp, grind =] lemma LowerSet.coe_sumLexOrderIso_symm_inr (J : {J : LowerSet β // J ≠ ⊥}) :
    ((LowerSet.sumLexOrderIso (α := α) (β := β)).symm (toLex (Sum.inr J)) : Set (α ⊕ₗ β)) =
      Set.range (toLex ∘ Sum.inl : α → α ⊕ₗ β) ∪ (toLex ∘ Sum.inr) '' (J.1 : Set β) := rfl

/-- Canonical order isomorphism `LowerSet (α ⊕ₗ β) ≃o {I : LowerSet α // I ≠ ⊤} ⊕ₗ LowerSet β`. -/
noncomputable def LowerSet.sumLexOrderIsoRight :
    LowerSet (α ⊕ₗ β) ≃o {I : LowerSet α // I ≠ ⊤} ⊕ₗ LowerSet β :=
  LowerSet.sumLexOrderIso.trans
    { toFun := fun x ↦ match ofLex x with
        | Sum.inl I =>
            have := Classical.propDecidable (I = ⊤)
            if h : I = ⊤ then toLex (Sum.inr ⊥) else toLex (Sum.inl ⟨I, h⟩)
        | Sum.inr J => toLex (Sum.inr J.1)
      invFun := fun y ↦ match ofLex y with
        | Sum.inl I => toLex (Sum.inl I.1)
        | Sum.inr J =>
            have := Classical.propDecidable (J = ⊥)
            if h : J = ⊥ then toLex (Sum.inl ⊤) else toLex (Sum.inr ⟨J, h⟩)
      left_inv := fun x ↦ by
        rcases hx : ofLex x with I | ⟨J, hJ⟩ <;> rw [← toLex_ofLex x, hx] <;>
          dsimp only [ofLex_toLex] <;> split_ifs with h <;> simp_all
      right_inv := fun y ↦ by
        rcases hy : ofLex y with ⟨I, hI⟩ | J <;> rw [← toLex_ofLex y, hy] <;>
          dsimp only [ofLex_toLex] <;> split_ifs with h <;> simp_all
      map_rel_iff' := fun {x₁ x₂} ↦ by
        dsimp only [Equiv.coe_fn_mk]
        rcases hx₁ : ofLex x₁ with I₁ | ⟨J₁, hJ₁⟩ <;> rcases hx₂ : ofLex x₂ with I₂ | ⟨J₂, _⟩ <;>
          rw [← toLex_ofLex x₁, ← toLex_ofLex x₂, hx₁, hx₂] <;> dsimp only [ofLex_toLex]
        · split_ifs with h₁ h₂ h₂ <;> simp_all [top_le_iff]
        · split_ifs <;> simp
        · split_ifs with h₂ <;> simp_all [le_bot_iff]
        · simp }

/-- Definitional unfolding of `LowerSet.sumLexOrderIsoRight`. -/
lemma LowerSet.sumLexOrderIsoRight_def (K : LowerSet (α ⊕ₗ β)) :
    LowerSet.sumLexOrderIsoRight K = match ofLex (LowerSet.sumLexOrderIso K) with
      | Sum.inl I =>
          have := Classical.propDecidable (I = ⊤)
          if h : I = ⊤ then toLex (Sum.inr ⊥) else toLex (Sum.inl ⟨I, h⟩)
      | Sum.inr J => toLex (Sum.inr J.1) := rfl

/-- Underlying set of `LowerSet.sumLexOrderIsoRight.symm` on the left summand. -/
@[simp, grind =] lemma LowerSet.coe_sumLexOrderIsoRight_symm_inl (I : {I : LowerSet α // I ≠ ⊤}) :
    ((LowerSet.sumLexOrderIsoRight (α := α) (β := β)).symm (toLex (Sum.inl I)) : Set (α ⊕ₗ β)) =
      (toLex ∘ Sum.inl) '' (I.1 : Set α) := rfl

/-- Underlying set of `LowerSet.sumLexOrderIsoRight.symm` on the right summand. -/
@[simp, grind =] lemma LowerSet.coe_sumLexOrderIsoRight_symm_inr (J : LowerSet β) :
    ((LowerSet.sumLexOrderIsoRight (α := α) (β := β)).symm (toLex (Sum.inr J)) : Set (α ⊕ₗ β)) =
      Set.range (toLex ∘ Sum.inl : α → α ⊕ₗ β) ∪ (toLex ∘ Sum.inr) '' (J : Set β) := by
  have hsymm : ((LowerSet.sumLexOrderIsoRight (α := α) (β := β)).symm (toLex (Sum.inr J)) :
      Set (α ⊕ₗ β)) = ((LowerSet.sumLexOrderIso (α := α) (β := β)).symm
      (have := Classical.propDecidable (J = ⊥)
      if h : J = ⊥ then toLex (Sum.inl ⊤) else toLex (Sum.inr ⟨J, h⟩)) : Set (α ⊕ₗ β)) := rfl
  rw [hsymm]; split_ifs with h
  · subst h; simp only [LowerSet.coe_sumLexOrderIso_symm_inl, LowerSet.coe_top, Set.image_univ,
      LowerSet.coe_bot, Set.image_empty, Set.union_empty]
  · rfl

private lemma compl_ne_top_aux {γ : Type*} [LE γ] (I : {I : LowerSet γ // I ≠ ⊤}) : I.1.compl ≠ ⊤ :=
  fun h ↦ I.2 (upperSetIsoLowerSet.symm.injective (h.trans LowerSet.compl_top.symm))

private lemma compl_ne_top_upper_aux {γ : Type*} [LE γ] (U : {U : UpperSet γ // U ≠ ⊤}) :
    U.1.compl ≠ ⊤ := fun h ↦ U.2 (upperSetIsoLowerSet.injective (h.trans UpperSet.compl_top.symm))

private lemma compl_ne_bot_aux {γ : Type*} [LE γ] (J : {J : LowerSet γ // J ≠ ⊥}) : J.1.compl ≠ ⊥ :=
  fun h ↦ J.2 (upperSetIsoLowerSet.symm.injective (h.trans LowerSet.compl_bot.symm))

private lemma compl_ne_bot_upper_aux {γ : Type*} [LE γ] (V : {V : UpperSet γ // V ≠ ⊥}) :
    V.1.compl ≠ ⊥ := fun h ↦ V.2 (upperSetIsoLowerSet.injective (h.trans UpperSet.compl_bot.symm))

/-- Canonical order isomorphism `UpperSet (α ⊕ₗ β) ≃o {U : UpperSet α // U ≠ ⊤} ⊕ₗ UpperSet β`. -/
noncomputable def UpperSet.sumLexOrderIso :
    UpperSet (α ⊕ₗ β) ≃o {U : UpperSet α // U ≠ ⊤} ⊕ₗ UpperSet β :=
  (upperSetIsoLowerSet.trans LowerSet.sumLexOrderIsoRight).trans
    (OrderIso.sumLexCongr
      { toFun := fun I ↦ ⟨I.1.compl, by exact compl_ne_top_aux I⟩
        invFun := fun U ↦ ⟨U.1.compl, by exact compl_ne_top_upper_aux U⟩
        left_inv := fun I ↦ Subtype.ext I.1.compl_compl
        right_inv := fun U ↦ Subtype.ext U.1.compl_compl
        map_rel_iff' := LowerSet.compl_le_compl }
      upperSetIsoLowerSet.symm)

/-- Explicit formula for `UpperSet.sumLexOrderIso`. -/
lemma UpperSet.sumLexOrderIso_def (W : UpperSet (α ⊕ₗ β)) :
    UpperSet.sumLexOrderIso W = match ofLex (LowerSet.sumLexOrderIsoRight W.compl) with
      | Sum.inl I => toLex (Sum.inl ⟨I.1.compl, by exact compl_ne_top_aux I⟩)
      | Sum.inr J => toLex (Sum.inr J.compl) := by
  change OrderIso.sumLexCongr _ _ (LowerSet.sumLexOrderIsoRight W.compl) = _
  generalize LowerSet.sumLexOrderIsoRight W.compl = z
  rcases hz : ofLex z with _ | _ <;> rw [← toLex_ofLex z, hz] <;> rfl

/-- Underlying set of `UpperSet.sumLexOrderIso.symm` on the left summand. -/
@[simp, grind =] lemma UpperSet.coe_sumLexOrderIso_symm_inl (U : {U : UpperSet α // U ≠ ⊤}) :
    ((UpperSet.sumLexOrderIso (α := α) (β := β)).symm (toLex (Sum.inl U)) : Set (α ⊕ₗ β)) =
      (toLex ∘ Sum.inl) '' (U.1 : Set α) ∪ Set.range (toLex ∘ Sum.inr : β → α ⊕ₗ β) := by
  ext x; change x ∈ ((LowerSet.sumLexOrderIsoRight (α := α) (β := β)).symm
    (toLex (Sum.inl ⟨U.1.compl, by exact compl_ne_top_upper_aux U⟩)) : Set (α ⊕ₗ β))ᶜ ↔ _
  rw [Set.mem_compl_iff, LowerSet.coe_sumLexOrderIsoRight_symm_inl]
  rcases hx : ofLex x with a | b <;> rw [← toLex_ofLex x, hx] <;> simp

/-- Underlying set of `UpperSet.sumLexOrderIso.symm` on the right summand. -/
@[simp, grind =] lemma UpperSet.coe_sumLexOrderIso_symm_inr (V : UpperSet β) :
    ((UpperSet.sumLexOrderIso (α := α) (β := β)).symm (toLex (Sum.inr V)) : Set (α ⊕ₗ β)) =
      (toLex ∘ Sum.inr) '' (V : Set β) := by
  ext x; change x ∈ ((LowerSet.sumLexOrderIsoRight (α := α) (β := β)).symm
    (toLex (Sum.inr V.compl)) : Set (α ⊕ₗ β))ᶜ ↔ _
  rw [Set.mem_compl_iff, LowerSet.coe_sumLexOrderIsoRight_symm_inr]
  rcases hx : ofLex x with a | b <;> rw [← toLex_ofLex x, hx] <;> simp

/-- Canonical order isomorphism `UpperSet (α ⊕ₗ β) ≃o UpperSet α ⊕ₗ {V : UpperSet β // V ≠ ⊥}`. -/
noncomputable def UpperSet.sumLexOrderIsoLeft :
    UpperSet (α ⊕ₗ β) ≃o UpperSet α ⊕ₗ {V : UpperSet β // V ≠ ⊥} :=
  (upperSetIsoLowerSet.trans LowerSet.sumLexOrderIso).trans
    (OrderIso.sumLexCongr upperSetIsoLowerSet.symm
      { toFun := fun J ↦ ⟨J.1.compl, by exact compl_ne_bot_aux J⟩
        invFun := fun V ↦ ⟨V.1.compl, by exact compl_ne_bot_upper_aux V⟩
        left_inv := fun J ↦ Subtype.ext J.1.compl_compl
        right_inv := fun V ↦ Subtype.ext V.1.compl_compl
        map_rel_iff' := LowerSet.compl_le_compl })

/-- Explicit formula for `UpperSet.sumLexOrderIsoLeft`. -/
lemma UpperSet.sumLexOrderIsoLeft_def (W : UpperSet (α ⊕ₗ β)) :
    UpperSet.sumLexOrderIsoLeft W = match ofLex (LowerSet.sumLexOrderIso W.compl) with
      | Sum.inl I => toLex (Sum.inl I.compl)
      | Sum.inr J => toLex (Sum.inr ⟨J.1.compl, by exact compl_ne_bot_aux J⟩) := by
  change OrderIso.sumLexCongr _ _ (LowerSet.sumLexOrderIso W.compl) = _
  generalize LowerSet.sumLexOrderIso W.compl = z
  rcases hz : ofLex z with _ | _ <;> rw [← toLex_ofLex z, hz] <;> rfl

/-- Underlying set of `UpperSet.sumLexOrderIsoLeft.symm` on the left summand. -/
@[simp, grind =] lemma UpperSet.coe_sumLexOrderIsoLeft_symm_inl (U : UpperSet α) :
    ((UpperSet.sumLexOrderIsoLeft (α := α) (β := β)).symm (toLex (Sum.inl U)) : Set (α ⊕ₗ β)) =
      (toLex ∘ Sum.inl) '' (U : Set α) ∪ Set.range (toLex ∘ Sum.inr : β → α ⊕ₗ β) := by
  ext x; change x ∈ ((LowerSet.sumLexOrderIso (α := α) (β := β)).symm
    (toLex (Sum.inl U.compl)) : Set (α ⊕ₗ β))ᶜ ↔ _
  rw [Set.mem_compl_iff, LowerSet.coe_sumLexOrderIso_symm_inl]
  rcases hx : ofLex x with a | b <;> rw [← toLex_ofLex x, hx] <;> simp

/-- Underlying set of `UpperSet.sumLexOrderIsoLeft.symm` on the right summand. -/
@[simp, grind =] lemma UpperSet.coe_sumLexOrderIsoLeft_symm_inr (V : {V : UpperSet β // V ≠ ⊥}) :
    ((UpperSet.sumLexOrderIsoLeft (α := α) (β := β)).symm (toLex (Sum.inr V)) : Set (α ⊕ₗ β)) =
      (toLex ∘ Sum.inr) '' (V.1 : Set β) := by
  ext x; change x ∈ ((LowerSet.sumLexOrderIso (α := α) (β := β)).symm
    (toLex (Sum.inr ⟨V.1.compl, by exact compl_ne_bot_upper_aux V⟩)) : Set (α ⊕ₗ β))ᶜ ↔ _
  rw [Set.mem_compl_iff, LowerSet.coe_sumLexOrderIso_symm_inr]
  rcases hx : ofLex x with a | b <;> rw [← toLex_ofLex x, hx] <;> simp
end SumLex

section PointedExtensions
variable {α : Type*} [Preorder α]

private lemma punit_ne_top_eq_bot (x : {I : LowerSet PUnit // I ≠ ⊤}) :
    x = ⟨⊥, LowerSet.coe_eq_univ.not.mp Set.empty_ne_univ⟩ :=
  Subtype.ext <| SetLike.ext fun u ↦ ⟨fun hu ↦ (x.2 (SetLike.ext fun v ↦ by
    cases u; cases v; exact ⟨fun _ ↦ trivial, fun _ ↦ hu⟩)).elim, False.elim⟩

private lemma punit_ne_bot_eq_top (x : {J : LowerSet PUnit // J ≠ ⊥}) :
    x = ⟨⊤, LowerSet.coe_nonempty.mp ⟨PUnit.unit, trivial⟩⟩ := by
  obtain ⟨v, hv⟩ := LowerSet.coe_nonempty.mpr x.2
  exact Subtype.ext <| SetLike.ext fun u ↦ by cases u; cases v; exact ⟨fun _ ↦ trivial, fun _ ↦ hv⟩

/-- Canonical order isomorphism `LowerSet (WithBot α) ≃o WithBot (LowerSet α)`. -/
noncomputable def LowerSet.withBotOrderIso : LowerSet (WithBot α) ≃o WithBot (LowerSet α) :=
  ((LowerSet.map (WithBot.orderIsoPUnitSumLex.{_, 0} (α := α))).trans
    LowerSet.sumLexOrderIsoRight).trans
    ((OrderIso.sumLexCongr
      { toFun := fun _ ↦ PUnit.unit
        invFun := fun _ ↦ ⟨⊥, LowerSet.coe_eq_univ.not.mp Set.empty_ne_univ⟩
        left_inv := fun x ↦ by exact (punit_ne_top_eq_bot x).symm
        right_inv := fun _ ↦ rfl
        map_rel_iff' := fun {x y} ↦ by rw [punit_ne_top_eq_bot x, punit_ne_top_eq_bot y]; simp }
      (OrderIso.refl (LowerSet α))).trans WithBot.orderIsoPUnitSumLex.{_, 0}.symm)

/-- Explicit formula for `LowerSet.withBotOrderIso`. -/
lemma LowerSet.withBotOrderIso_def (K : LowerSet (WithBot α)) :
    LowerSet.withBotOrderIso K = (WithBot.orderIsoPUnitSumLex.{_, 0} (α := LowerSet α)).symm
      (match ofLex (LowerSet.sumLexOrderIsoRight
          (LowerSet.map (WithBot.orderIsoPUnitSumLex.{_, 0} (α := α)) K)) with
      | Sum.inl _ => toLex (Sum.inl PUnit.unit) | Sum.inr I => toLex (Sum.inr I)) := by
  simp only [LowerSet.withBotOrderIso, OrderIso.trans_apply]
  generalize LowerSet.sumLexOrderIsoRight (α := PUnit) (β := α) _ = z
  rcases hz : ofLex z with _ | _ <;> rw [← toLex_ofLex z, hz] <;> rfl

/-- Underlying set of `LowerSet.withBotOrderIso.symm` on an embedded lower set `I`. -/
@[simp, grind =] lemma LowerSet.coe_withBotOrderIso_symm_coe (I : LowerSet α) :
    (LowerSet.withBotOrderIso.symm (I : WithBot (LowerSet α)) : Set (WithBot α)) =
      insert ⊥ (WithBot.some '' (I : Set α)) := by
  ext x; change x ∈ (WithBot.orderIsoPUnitSumLex.{_, 0} (α := α)) ⁻¹'
    ((LowerSet.sumLexOrderIsoRight (α := PUnit) (β := α)).symm (toLex (Sum.inr I)) : Set _) ↔ _
  cases x <;> simp

/-- Action of `LowerSet.withBotOrderIso` on `insert ⊥ (WithBot.some '' I)`. -/
@[simp, grind =] lemma LowerSet.withBotOrderIso_insert_bot_image (I : LowerSet α)
    (hI : IsLowerSet (insert ⊥ (WithBot.some '' (I : Set α)))) :
    LowerSet.withBotOrderIso ⟨insert ⊥ (WithBot.some '' (I : Set α)), hI⟩ = I :=
  ((LowerSet.withBotOrderIso (α := α)).symm_apply_eq.mp (LowerSet.ext (by simp))).symm

/-- Canonical order isomorphism `LowerSet (WithTop α) ≃o WithTop (LowerSet α)`. -/
noncomputable def LowerSet.withTopOrderIso : LowerSet (WithTop α) ≃o WithTop (LowerSet α) :=
  ((LowerSet.map (WithTop.orderIsoSumLexPUnit.{_, 0} (α := α))).trans
    LowerSet.sumLexOrderIso).trans
    ((OrderIso.sumLexCongr (OrderIso.refl (LowerSet α))
      { toFun := fun _ ↦ PUnit.unit
        invFun := fun _ ↦ ⟨⊤, LowerSet.coe_nonempty.mp ⟨PUnit.unit, trivial⟩⟩
        left_inv := fun x ↦ by exact (punit_ne_bot_eq_top x).symm
        right_inv := fun _ ↦ rfl
        map_rel_iff' := fun {x y} ↦ by
          rw [punit_ne_bot_eq_top x, punit_ne_bot_eq_top y]; simp }).trans
      WithTop.orderIsoSumLexPUnit.{_, 0}.symm)

/-- Explicit formula for `LowerSet.withTopOrderIso`. -/
lemma LowerSet.withTopOrderIso_def (K : LowerSet (WithTop α)) :
    LowerSet.withTopOrderIso K = (WithTop.orderIsoSumLexPUnit.{_, 0} (α := LowerSet α)).symm
      (match ofLex (LowerSet.sumLexOrderIso
          (LowerSet.map (WithTop.orderIsoSumLexPUnit.{_, 0} (α := α)) K)) with
      | Sum.inl I => toLex (Sum.inl I) | Sum.inr _ => toLex (Sum.inr PUnit.unit)) := by
  simp only [LowerSet.withTopOrderIso, OrderIso.trans_apply]
  generalize LowerSet.sumLexOrderIso (α := α) (β := PUnit) _ = z
  rcases hz : ofLex z with _ | _ <;> rw [← toLex_ofLex z, hz] <;> rfl

/-- Underlying set of `LowerSet.withTopOrderIso.symm` on an embedded lower set `I`. -/
@[simp, grind =] lemma LowerSet.coe_withTopOrderIso_symm_coe (I : LowerSet α) :
    (LowerSet.withTopOrderIso.symm (I : WithTop (LowerSet α)) : Set (WithTop α)) =
      WithTop.some '' (I : Set α) := by
  ext x; change x ∈ (WithTop.orderIsoSumLexPUnit.{_, 0} (α := α)) ⁻¹'
    ((LowerSet.sumLexOrderIso (α := α) (β := PUnit)).symm (toLex (Sum.inl I)) : Set _) ↔ _
  cases x <;> simp

/-- Action of `LowerSet.withTopOrderIso` on `WithTop.some '' I`. -/
@[simp, grind =] lemma LowerSet.withTopOrderIso_image_coe (I : LowerSet α)
    (hI : IsLowerSet (WithTop.some '' (I : Set α))) :
    LowerSet.withTopOrderIso ⟨WithTop.some '' (I : Set α), hI⟩ = I :=
  ((LowerSet.withTopOrderIso (α := α)).symm_apply_eq.mp (LowerSet.ext (by simp))).symm

/-- Canonical order isomorphism `UpperSet (WithBot α) ≃o WithBot (UpperSet α)`. -/
noncomputable def UpperSet.withBotOrderIso : UpperSet (WithBot α) ≃o WithBot (UpperSet α) :=
  (upperSetIsoLowerSet.trans LowerSet.withBotOrderIso).trans upperSetIsoLowerSet.symm.withBotCongr

/-- Definitional unfolding of `UpperSet.withBotOrderIso`. -/
lemma UpperSet.withBotOrderIso_def (U : UpperSet (WithBot α)) :
    UpperSet.withBotOrderIso U =
      WithBot.map upperSetIsoLowerSet.symm (LowerSet.withBotOrderIso U.compl) := rfl

/-- Underlying set of `UpperSet.withBotOrderIso.symm` on an embedded upper set `V`. -/
@[simp, grind =] lemma UpperSet.coe_withBotOrderIso_symm_coe (V : UpperSet α) :
    (UpperSet.withBotOrderIso.symm (V : WithBot (UpperSet α)) : Set (WithBot α)) =
      WithBot.some '' (V : Set α) := by
  ext x; change x ∈ (LowerSet.withBotOrderIso.symm (V.compl : WithBot (LowerSet α)) :
    Set (WithBot α))ᶜ ↔ _; cases x <;> simp

/-- Action of `UpperSet.withBotOrderIso` on `WithBot.some '' V`. -/
@[simp, grind =] lemma UpperSet.withBotOrderIso_image_coe (V : UpperSet α)
    (hV : IsUpperSet (WithBot.some '' (V : Set α))) :
    UpperSet.withBotOrderIso ⟨WithBot.some '' (V : Set α), hV⟩ = V :=
  ((UpperSet.withBotOrderIso (α := α)).symm_apply_eq.mp (UpperSet.ext (by simp))).symm

/-- Canonical order isomorphism `UpperSet (WithTop α) ≃o WithTop (UpperSet α)`. -/
noncomputable def UpperSet.withTopOrderIso : UpperSet (WithTop α) ≃o WithTop (UpperSet α) :=
  (upperSetIsoLowerSet.trans LowerSet.withTopOrderIso).trans upperSetIsoLowerSet.symm.withTopCongr

/-- Definitional unfolding of `UpperSet.withTopOrderIso`. -/
lemma UpperSet.withTopOrderIso_def (U : UpperSet (WithTop α)) :
    UpperSet.withTopOrderIso U =
      WithTop.map upperSetIsoLowerSet.symm (LowerSet.withTopOrderIso U.compl) := rfl

/-- Underlying set of `UpperSet.withTopOrderIso.symm` on an embedded upper set `V`. -/
@[simp, grind =] lemma UpperSet.coe_withTopOrderIso_symm_coe (V : UpperSet α) :
    (UpperSet.withTopOrderIso.symm (V : WithTop (UpperSet α)) : Set (WithTop α)) =
      insert ⊤ (WithTop.some '' (V : Set α)) := by
  ext x; change x ∈ (LowerSet.withTopOrderIso.symm (V.compl : WithTop (LowerSet α)) :
    Set (WithTop α))ᶜ ↔ _; cases x <;> simp

/-- Action of `UpperSet.withTopOrderIso` on `insert ⊤ (WithTop.some '' V)`. -/
@[simp, grind =] lemma UpperSet.withTopOrderIso_insert_top_image (V : UpperSet α)
    (hV : IsUpperSet (insert ⊤ (WithTop.some '' (V : Set α)))) :
    UpperSet.withTopOrderIso ⟨insert ⊤ (WithTop.some '' (V : Set α)), hV⟩ = V :=
  ((UpperSet.withTopOrderIso (α := α)).symm_apply_eq.mp (UpperSet.ext (by simp))).symm
end PointedExtensions

section FinChains
private lemma natCard_lowerSet_fin_lt (n : ℕ) (I : LowerSet (Fin n)) :
    Nat.card I < n + 1 := by
  have hle := Nat.card_le_card_of_injective (Subtype.val : I → Fin n) Subtype.val_injective
  rw [Nat.card_fin] at hle; omega

private lemma natCard_fin_initialSeg (n : ℕ) (k : Fin (n + 1)) :
    Nat.card ({i : Fin n | (i : ℕ) < (k : ℕ)} : Set (Fin n)) = (k : ℕ) :=
  (Nat.card_congr
    { toFun := fun i ↦ ⟨(i.1 : ℕ), i.2⟩
      invFun := fun j ↦ ⟨⟨(j : ℕ), Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt_succ k.2)⟩, j.2⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }).trans (Nat.card_fin k)

private lemma finOrderIso_left_inv (n : ℕ) (I : LowerSet (Fin n)) :
    (⟨{i : Fin n | (i : ℕ) < Nat.card I},
      fun _ _ hij hj ↦ Nat.lt_of_le_of_lt hij hj⟩ : LowerSet (Fin n)) = I := by
  apply LowerSet.ext
  have hsub : {i : Fin n | (i : ℕ) < Nat.card I} ⊆ (I : Set (Fin n)) := fun i hi ↦ by
    by_contra hni
    have hcard := Set.ncard_le_ncard (t := {j : Fin n | (j : ℕ) < (i : ℕ)})
      (fun j hj ↦ Nat.lt_of_not_ge fun hji ↦ hni (I.lower (Fin.le_def.mpr hji) hj))
      (Set.toFinite _)
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
      natCard_fin_initialSeg n ⟨(i : ℕ), Nat.lt_succ_of_lt i.2⟩] at hcard
    exact Nat.not_lt_of_ge hcard hi
  refine Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  change Nat.card I ≤ Nat.card ({i : Fin n | (i : ℕ) < Nat.card I} : Set (Fin n))
  rw [natCard_fin_initialSeg n ⟨Nat.card I, natCard_lowerSet_fin_lt n I⟩]

/-- Order isomorphism `LowerSet (Fin n) ≃o Fin (n + 1)` sending `I` to `Nat.card I`. -/
noncomputable def LowerSet.finOrderIso (n : ℕ) : LowerSet (Fin n) ≃o Fin (n + 1) where
  toFun I := ⟨Nat.card I, by exact natCard_lowerSet_fin_lt n I⟩
  invFun k := ⟨{i : Fin n | (i : ℕ) < (k : ℕ)}, fun _ _ hij hj ↦ Nat.lt_of_le_of_lt hij hj⟩
  left_inv I := by exact finOrderIso_left_inv n I
  right_inv k := by exact Fin.ext (natCard_fin_initialSeg n k)
  map_rel_iff' {I J} := by
    dsimp only [Equiv.coe_fn_mk]; refine ⟨fun h ↦ ?_, fun h ↦ Fin.mk_le_mk.mpr ?_⟩
    · rcases LowerSet.total_le.total I J with hIJ | hJI
      · exact hIJ
      · have hle : (I : Set (Fin n)).ncard ≤ (J : Set (Fin n)).ncard := by
          rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact Fin.mk_le_mk.mp h
        exact (Set.eq_of_subset_of_ncard_le hJI hle (Set.toFinite _)).symm.subset
    · have hle := Set.ncard_le_ncard h (Set.toFinite _)
      rwa [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at hle

/-- Underlying set of `(LowerSet.finOrderIso n).symm k`. -/
@[simp, grind =] lemma LowerSet.coe_finOrderIso_symm (n : ℕ) (k : Fin (n + 1)) :
    ((LowerSet.finOrderIso n).symm k : Set (Fin n)) = {i : Fin n | (i : ℕ) < (k : ℕ)} := rfl

/-- Membership criterion for `(LowerSet.finOrderIso n).symm k`. -/
@[simp, grind =] lemma LowerSet.mem_finOrderIso_symm_iff {n : ℕ} {k : Fin (n + 1)} {i : Fin n} :
    i ∈ (LowerSet.finOrderIso n).symm k ↔ (i : ℕ) < (k : ℕ) := Iff.rfl

/-- Value of `LowerSet.finOrderIso n I` is `Nat.card I`. -/
@[simp, grind =] lemma LowerSet.val_finOrderIso_apply {n : ℕ} (I : LowerSet (Fin n)) :
    (LowerSet.finOrderIso n I : ℕ) = Nat.card I := rfl

/-- Order isomorphism `UpperSet (Fin n) ≃o Fin (n + 1)` sending `U` to `Nat.card U.compl`. -/
noncomputable def UpperSet.finOrderIso (n : ℕ) : UpperSet (Fin n) ≃o Fin (n + 1) :=
  upperSetIsoLowerSet.trans (LowerSet.finOrderIso n)

/-- Definitional unfolding of `UpperSet.finOrderIso`. -/
lemma UpperSet.finOrderIso_def (n : ℕ) :
    UpperSet.finOrderIso n = upperSetIsoLowerSet.trans (LowerSet.finOrderIso n) := rfl

/-- Underlying set of `(UpperSet.finOrderIso n).symm k`. -/
@[simp, grind =] lemma UpperSet.coe_finOrderIso_symm (n : ℕ) (k : Fin (n + 1)) :
    ((UpperSet.finOrderIso n).symm k : Set (Fin n)) = {i : Fin n | (k : ℕ) ≤ (i : ℕ)} := by
  ext; exact Nat.not_lt

/-- Membership criterion for `(UpperSet.finOrderIso n).symm k`. -/
@[simp, grind =] lemma UpperSet.mem_finOrderIso_symm_iff {n : ℕ} {k : Fin (n + 1)} {i : Fin n} :
    i ∈ (UpperSet.finOrderIso n).symm k ↔ (k : ℕ) ≤ (i : ℕ) := Nat.not_lt

/-- Value of `UpperSet.finOrderIso n U` is `Nat.card U.compl`. -/
@[simp, grind =] lemma UpperSet.val_finOrderIso_apply {n : ℕ} (U : UpperSet (Fin n)) :
    (UpperSet.finOrderIso n U : ℕ) = Nat.card U.compl := rfl
end FinChains

section Enumeration
private lemma natCard_subtype_ne {γ : Type*} [Finite γ] (c₀ : γ) :
    Nat.card {c : γ // c ≠ c₀} + 1 = Nat.card γ := by
  classical
  rw [← Finite.card_option, Nat.card_congr (Equiv.optionSubtypeNe c₀)]

/-- For any type `α` with `[LE α]`, `LowerSet α` and `UpperSet α` have equal `Nat.card`. -/
theorem LowerSet.natCard_eq_natCard_upperSet {α : Type*} [LE α] :
    Nat.card (LowerSet α) = Nat.card (UpperSet α) :=
  Nat.card_congr upperSetIsoLowerSet.symm.toEquiv

/-- On a disjoint union `α ⊕ β` with `[LE α] [LE β]`, lower-set `Nat.card` counts multiply. -/
theorem LowerSet.natCard_sum {α β : Type*} [LE α] [LE β] :
    Nat.card (LowerSet (α ⊕ β)) = Nat.card (LowerSet α) * Nat.card (LowerSet β) :=
  (Nat.card_congr LowerSet.sumOrderIso.toEquiv).trans (Nat.card_prod _ _)

/-- On a disjoint union `α ⊕ β` with `[LE α] [LE β]`, upper-set `Nat.card` counts multiply. -/
theorem UpperSet.natCard_sum {α β : Type*} [LE α] [LE β] :
    Nat.card (UpperSet (α ⊕ β)) = Nat.card (UpperSet α) * Nat.card (UpperSet β) :=
  (Nat.card_congr UpperSet.sumOrderIso.toEquiv).trans (Nat.card_prod _ _)

/-- On `Σ i, α i` over `[Fintype ι]`, lower-set `Nat.card` counts multiply. -/
theorem LowerSet.natCard_sigma {ι : Type*} [Fintype ι] (α : ι → Type*) [∀ i, LE (α i)] :
    Nat.card (LowerSet (Σ i, α i)) = ∏ i, Nat.card (LowerSet (α i)) :=
  (Nat.card_congr LowerSet.sigmaOrderIso.toEquiv).trans Nat.card_pi

/-- On `Σ i, α i` over `[Fintype ι]`, upper-set `Nat.card` counts multiply. -/
theorem UpperSet.natCard_sigma {ι : Type*} [Fintype ι] (α : ι → Type*) [∀ i, LE (α i)] :
    Nat.card (UpperSet (Σ i, α i)) = ∏ i, Nat.card (UpperSet (α i)) :=
  (Nat.card_congr UpperSet.sigmaOrderIso.toEquiv).trans Nat.card_pi

/-- Stanley's ordinal-sum recurrence for lower sets of finite preorders. -/
theorem LowerSet.natCard_sumLex_add_one {α β : Type*} [Preorder α] [Preorder β]
    [Finite α] [Finite β] :
    Nat.card (LowerSet (α ⊕ₗ β)) + 1 = Nat.card (LowerSet α) + Nat.card (LowerSet β) := by
  rw [Nat.card_congr (LowerSet.sumLexOrderIso.toEquiv.trans ofLex), Nat.card_sum, add_assoc,
    natCard_subtype_ne (⊥ : LowerSet β)]

/-- Stanley's ordinal-sum recurrence for upper sets of finite preorders. -/
theorem UpperSet.natCard_sumLex_add_one {α β : Type*} [Preorder α] [Preorder β]
    [Finite α] [Finite β] :
    Nat.card (UpperSet (α ⊕ₗ β)) + 1 = Nat.card (UpperSet α) + Nat.card (UpperSet β) := by
  rw [Nat.card_congr (UpperSet.sumLexOrderIso.toEquiv.trans ofLex), Nat.card_sum,
    add_right_comm, natCard_subtype_ne (⊤ : UpperSet α)]

/-- Adjoining `⊥` to a finite preorder increases `Nat.card (LowerSet α)` by `1`. -/
theorem LowerSet.natCard_withBot {α : Type*} [Preorder α] [Finite α] :
    Nat.card (LowerSet (WithBot α)) = Nat.card (LowerSet α) + 1 :=
  (Nat.card_congr LowerSet.withBotOrderIso.toEquiv).trans Finite.card_option

/-- Adjoining `⊤` to a finite preorder increases `Nat.card (LowerSet α)` by `1`. -/
theorem LowerSet.natCard_withTop {α : Type*} [Preorder α] [Finite α] :
    Nat.card (LowerSet (WithTop α)) = Nat.card (LowerSet α) + 1 :=
  (Nat.card_congr LowerSet.withTopOrderIso.toEquiv).trans Finite.card_option

/-- Adjoining `⊥` to a finite preorder increases `Nat.card (UpperSet α)` by `1`. -/
theorem UpperSet.natCard_withBot {α : Type*} [Preorder α] [Finite α] :
    Nat.card (UpperSet (WithBot α)) = Nat.card (UpperSet α) + 1 :=
  (Nat.card_congr UpperSet.withBotOrderIso.toEquiv).trans Finite.card_option

/-- Adjoining `⊤` to a finite preorder increases `Nat.card (UpperSet α)` by `1`. -/
theorem UpperSet.natCard_withTop {α : Type*} [Preorder α] [Finite α] :
    Nat.card (UpperSet (WithTop α)) = Nat.card (UpperSet α) + 1 :=
  (Nat.card_congr UpperSet.withTopOrderIso.toEquiv).trans Finite.card_option

/-- The finite chain `Fin n` has `n + 1` lower sets. -/
theorem LowerSet.natCard_fin (n : ℕ) : Nat.card (LowerSet (Fin n)) = n + 1 :=
  Nat.card_eq_of_equiv_fin (LowerSet.finOrderIso n).toEquiv

/-- The finite chain `Fin n` has `n + 1` upper sets. -/
theorem UpperSet.natCard_fin (n : ℕ) : Nat.card (UpperSet (Fin n)) = n + 1 :=
  Nat.card_eq_of_equiv_fin (UpperSet.finOrderIso n).toEquiv

/-- Concrete series–parallel evaluation: `(Fin 2 ⊕ Fin 2) ⊕ₗ Fin 2` has `11` lower sets. -/
theorem LowerSet.natCard_finTwo_sum_sumLex_finTwo :
    Nat.card (LowerSet ((Fin 2 ⊕ Fin 2) ⊕ₗ Fin 2)) = 11 := by
  have h := LowerSet.natCard_sumLex_add_one (α := Fin 2 ⊕ Fin 2) (β := Fin 2)
  rw [LowerSet.natCard_sum, LowerSet.natCard_fin] at h; omega

/-- Concrete series–parallel evaluation: `(Fin 2 ⊕ Fin 2) ⊕ₗ Fin 2` has `11` upper sets. -/
theorem UpperSet.natCard_finTwo_sum_sumLex_finTwo :
    Nat.card (UpperSet ((Fin 2 ⊕ Fin 2) ⊕ₗ Fin 2)) = 11 := by
  have h := UpperSet.natCard_sumLex_add_one (α := Fin 2 ⊕ Fin 2) (β := Fin 2)
  rw [UpperSet.natCard_sum, UpperSet.natCard_fin] at h; omega
end Enumeration

section RelativeLattices
private lemma rel_iInf_iSup_eq {α : Type*} {P : α → Prop} {ι : Sort*} {κ : ι → Sort*}
    (f : ∀ i, κ i → Set α) :
    ({x | P x} ∩ ⋂ i, ⋃ j, f i j) = ⋃ g : ∀ i, κ i, ({x | P x} ∩ ⋂ i, f i (g i)) := by
  rw [← Set.inter_iUnion]; exact congrArg _ iInf_iSup_eq

variable {α : Type*} [LE α] {P : α → Prop}

namespace RelLowerSet
/-- Two relative lower sets are equal when their underlying subsets of `α` are equal. -/
@[ext] theorem ext {s t : RelLowerSet P} (h : (s : Set α) = t) : s = t := SetLike.ext' h

/-- Underlying set of `RelLowerSet.mk s hs` is `s`. -/
@[simp, norm_cast] lemma coe_mk (s : Set α) (hs : IsRelLowerSet s P) :
    (RelLowerSet.mk s hs : Set α) = s := rfl

/-- Membership criterion for `RelLowerSet.mk s hs`. -/
@[simp] lemma mem_mk {s : Set α} (hs : IsRelLowerSet s P) {a : α} :
    a ∈ RelLowerSet.mk s hs ↔ a ∈ s := Iff.rfl

/-- Inclusion partial order on `RelLowerSet P` induced from `Set α`. -/
instance instPartialOrder : PartialOrder (RelLowerSet P) := .ofSetLike (RelLowerSet P)

/-- Preimage and image along `Subtype.val` define `RelLowerSet P ≃o LowerSet {x : α // P x}`. -/
def orderIsoSubtype (P : α → Prop) : RelLowerSet P ≃o LowerSet {x : α // P x} where
  toFun L := ⟨Subtype.val ⁻¹' (L : Set α), fun _ b hba ha ↦ L.isRelLowerSet.mem_of_le ha hba b.2⟩
  invFun I := ⟨Subtype.val '' (I : Set {x : α // P x}),
    isLowerSet_subtype_iff_isRelLowerSet.mp I.lower⟩
  left_inv L := ext <| Set.ext fun x ↦
    ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, L.isRelLowerSet.prop_of_mem hx⟩, hx, rfl⟩⟩
  right_inv I := LowerSet.ext <| Set.ext fun _ ↦ by
    simp only [LowerSet.coe_mk, coe_mk, Set.mem_preimage, Set.mem_image, Subtype.coe_inj,
      exists_eq_right]
  map_rel_iff' {L₁ _} :=
    ⟨fun h x hx ↦ h (a := ⟨x, L₁.isRelLowerSet.prop_of_mem hx⟩) hx, fun h _ hx ↦ h hx⟩

/-- Definitional unfolding of `RelLowerSet.orderIsoSubtype`. -/
lemma orderIsoSubtype_def (P : α → Prop) (L : RelLowerSet P) : orderIsoSubtype P L =
    ⟨Subtype.val ⁻¹' (L : Set α), fun _ b hba ha ↦ L.isRelLowerSet.mem_of_le ha hba b.2⟩ := rfl

/-- Membership criterion for `RelLowerSet.orderIsoSubtype P L`. -/
@[simp, grind =] lemma mem_orderIsoSubtype_apply (L : RelLowerSet P) (x : {x : α // P x}) :
    x ∈ orderIsoSubtype P L ↔ x.1 ∈ L := Iff.rfl

/-- Underlying set of `(RelLowerSet.orderIsoSubtype P).symm I`. -/
@[simp, grind =] lemma coe_orderIsoSubtype_symm_apply (I : LowerSet {x : α // P x}) :
    ((orderIsoSubtype P).symm I : Set α) = Subtype.val '' (I : Set {x : α // P x}) := rfl

/-- Membership criterion for `(RelLowerSet.orderIsoSubtype P).symm I`. -/
@[simp, grind =] lemma mem_orderIsoSubtype_symm_apply (I : LowerSet {x : α // P x}) (a : α) :
    a ∈ (orderIsoSubtype P).symm I ↔ ∃ h : P a, (⟨a, h⟩ : {x : α // P x}) ∈ I :=
  ⟨fun ⟨y, hy, hya⟩ ↦ ⟨hya ▸ y.2, by subst hya; exact hy⟩, fun ⟨hPa, ha⟩ ↦ ⟨⟨a, hPa⟩, ha, rfl⟩⟩

/-- Binary join on `RelLowerSet P` given by set union. -/
instance instMax : Max (RelLowerSet P) := ⟨fun s t ↦ ⟨s ∪ t, s.isRelLowerSet.union t.isRelLowerSet⟩⟩

/-- Binary meet on `RelLowerSet P` given by set intersection. -/
instance instMin : Min (RelLowerSet P) := ⟨fun s t ↦ ⟨s ∩ t, s.isRelLowerSet.inter t.isRelLowerSet⟩⟩

/-- Greatest element `{x | P x}` of `RelLowerSet P`. -/
instance instTop : Top (RelLowerSet P) := ⟨⟨{x | P x}, isRelLowerSet_self⟩⟩

/-- Least element `∅` of `RelLowerSet P`. -/
instance instBot : Bot (RelLowerSet P) := ⟨⟨∅, isRelLowerSet_empty⟩⟩

/-- Arbitrary supremum on `RelLowerSet P` given by set union. -/
instance instSupSet : SupSet (RelLowerSet P) := ⟨fun S ↦ ⟨⋃ s ∈ S, s, .iUnion₂ fun s _ ↦ s.2⟩⟩

/-- Arbitrary infimum on `RelLowerSet P` given by intersection inside `{x | P x}`. -/
instance instInfSet : InfSet (RelLowerSet P) :=
  ⟨fun S ↦ ⟨{x | P x} ∩ ⋂ s ∈ S, (s : Set α),
    fun _ ⟨hPa, ha⟩ ↦ ⟨hPa, fun _ hba hPb ↦ ⟨hPb, Set.mem_iInter₂.mpr fun s hs ↦
      s.isRelLowerSet.mem_of_le (Set.mem_iInter₂.mp ha s hs) hba hPb⟩⟩⟩⟩

/-- Complete lattice structure on `RelLowerSet P` under subset inclusion. -/
instance instCompleteLattice : CompleteLattice (RelLowerSet P) where
  __ := instPartialOrder
  sup := (· ⊔ ·); le_sup_left _ _ _ := Or.inl; le_sup_right _ _ _ := Or.inr
  sup_le _ _ _ h₁ h₂ _ hx := hx.elim (h₁ ·) (h₂ ·)
  inf := (· ⊓ ·); inf_le_left _ _ _ h := h.1; inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩; sSup := sSup
  isLUB_sSup _ := ⟨fun s hs _ hx ↦ Set.mem_iUnion₂.mpr ⟨s, hs, hx⟩,
    fun _ h _ hx ↦ by obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.mp hx; exact h ht hxt⟩
  sInf := sInf
  isGLB_sInf _ := ⟨fun s hs _ hx ↦ Set.mem_iInter₂.mp hx.2 s hs,
    fun s h _ hx ↦ ⟨s.isRelLowerSet.prop_of_mem hx, Set.mem_iInter₂.mpr fun _ ht ↦ h ht hx⟩⟩
  top := ⊤; le_top s _ hx := s.isRelLowerSet.prop_of_mem hx; bot := ⊥; bot_le _ _ := False.elim

/-- Underlying set of `⊤ : RelLowerSet P` is `{x | P x}`. -/
@[simp, norm_cast] lemma coe_top : ((⊤ : RelLowerSet P) : Set α) = {x | P x} := rfl

/-- Underlying set of `⊥ : RelLowerSet P` is `∅`. -/
@[simp, norm_cast] lemma coe_bot : ((⊥ : RelLowerSet P) : Set α) = ∅ := rfl

/-- Underlying set of `s ⊔ t` in `RelLowerSet P` is the union. -/
@[simp, norm_cast] lemma coe_sup (s t : RelLowerSet P) : (↑(s ⊔ t) : Set α) = (s : Set α) ∪ t := rfl

/-- Underlying set of `s ⊓ t` in `RelLowerSet P` is the intersection. -/
@[simp, norm_cast] lemma coe_inf (s t : RelLowerSet P) : (↑(s ⊓ t) : Set α) = (s : Set α) ∩ t := rfl

/-- Underlying set of `sSup S` in `RelLowerSet P` is the union over `S`. -/
@[simp, norm_cast] lemma coe_sSup (S : Set (RelLowerSet P)) :
    (↑(sSup S) : Set α) = ⋃ s ∈ S, (s : Set α) := rfl

/-- Underlying set of `sInf S` in `RelLowerSet P` is the intersection inside `{x | P x}`. -/
@[simp, norm_cast] lemma coe_sInf (S : Set (RelLowerSet P)) :
    ↑(sInf S) = {x | P x} ∩ ⋂ s ∈ S, (s : Set α) := rfl

/-- Underlying set of `⨆ i, f i` in `RelLowerSet P` is the indexed union. -/
@[simp, norm_cast] lemma coe_iSup {ι : Sort*} (f : ι → RelLowerSet P) :
    ↑(⨆ i, f i) = ⋃ i, (f i : Set α) := by change (⋃ s ∈ Set.range f, (s : Set α)) = _; simp

/-- Underlying set of `⨅ i, f i` in `RelLowerSet P` is the intersection inside `{x | P x}`. -/
@[simp, norm_cast] lemma coe_iInf {ι : Sort*} (f : ι → RelLowerSet P) :
    ↑(⨅ i, f i) = {x | P x} ∩ ⋂ i, (f i : Set α) := by
  change ({x | P x} ∩ ⋂ s ∈ Set.range f, (s : Set α)) = _; simp

/-- Completely distributive lattice structure on `RelLowerSet P`. -/
instance instCompletelyDistribLattice : CompletelyDistribLattice (RelLowerSet P) :=
  .ofMinimalAxioms { (inferInstance : CompleteLattice (RelLowerSet P)) with
    iInf_iSup_eq f := ext <| by simp only [coe_iInf, coe_iSup]; exact rel_iInf_iSup_eq _ }
end RelLowerSet

namespace RelUpperSet
/-- Two relative upper sets are equal when their underlying subsets of `α` are equal. -/
@[ext] theorem ext {s t : RelUpperSet P} (h : (s : Set α) = t) : s = t := SetLike.ext' h

/-- Underlying set of `RelUpperSet.mk s hs` is `s`. -/
@[simp, norm_cast] lemma coe_mk (s : Set α) (hs : IsRelUpperSet s P) :
    (RelUpperSet.mk s hs : Set α) = s := rfl

/-- Membership criterion for `RelUpperSet.mk s hs`. -/
@[simp] lemma mem_mk {s : Set α} (hs : IsRelUpperSet s P) {a : α} :
    a ∈ RelUpperSet.mk s hs ↔ a ∈ s := Iff.rfl

/-- Preimage and image along `Subtype.val` define `RelUpperSet P ≃o (UpperSet {x : α // P x})ᵒᵈ`. -/
def orderIsoSubtype (P : α → Prop) : RelUpperSet P ≃o (UpperSet {x : α // P x})ᵒᵈ where
  toFun U := OrderDual.toDual
    ⟨Subtype.val ⁻¹' (U : Set α), fun _ b hab ha ↦ U.isRelUpperSet.mem_of_le ha hab b.2⟩
  invFun V := ⟨Subtype.val '' ((OrderDual.ofDual V : UpperSet {x : α // P x}) : Set {x : α // P x}),
    isUpperSet_subtype_iff_isRelUpperSet.mp (OrderDual.ofDual V).upper⟩
  left_inv U := ext <| Set.ext fun x ↦
    ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, U.isRelUpperSet.prop_of_mem hx⟩, hx, rfl⟩⟩
  right_inv V := OrderDual.ofDual_inj.mp <| UpperSet.ext <| Set.ext fun _ ↦ by
    simp only [OrderDual.ofDual_toDual, UpperSet.coe_mk, coe_mk, Set.mem_preimage, Set.mem_image,
      Subtype.coe_inj, exists_eq_right]
  map_rel_iff' {U₁ _} :=
    ⟨fun h x hx ↦ h (a := ⟨x, U₁.isRelUpperSet.prop_of_mem hx⟩) hx, fun h _ hx ↦ h hx⟩

/-- Definitional unfolding of `RelUpperSet.orderIsoSubtype`. -/
lemma orderIsoSubtype_def (P : α → Prop) (U : RelUpperSet P) : orderIsoSubtype P U =
    .toDual ⟨Subtype.val ⁻¹' U, fun _ b hab ha ↦ U.isRelUpperSet.mem_of_le ha hab b.2⟩ := rfl

/-- Membership criterion for `RelUpperSet.orderIsoSubtype P U`. -/
@[simp, grind =] lemma mem_orderIsoSubtype_apply (U : RelUpperSet P) (x : {x : α // P x}) :
    x ∈ (OrderDual.ofDual (orderIsoSubtype P U) : UpperSet {x : α // P x}) ↔ x.1 ∈ U := Iff.rfl

/-- Underlying set of `(RelUpperSet.orderIsoSubtype P).symm V`. -/
@[simp, grind =] lemma coe_orderIsoSubtype_symm_apply (V : (UpperSet {x : α // P x})ᵒᵈ) :
    ((orderIsoSubtype P).symm V : Set α) =
      Subtype.val '' ((OrderDual.ofDual V : UpperSet {x : α // P x}) : Set {x : α // P x}) := rfl

/-- Membership criterion for `(RelUpperSet.orderIsoSubtype P).symm V`. -/
@[simp, grind =] lemma mem_orderIsoSubtype_symm_apply (V : (UpperSet {x : α // P x})ᵒᵈ) (a : α) :
    a ∈ (orderIsoSubtype P).symm V ↔
      ∃ h : P a, (⟨a, h⟩ : {x : α // P x}) ∈ (OrderDual.ofDual V : UpperSet {x : α // P x}) :=
  ⟨fun ⟨y, hy, hya⟩ ↦ ⟨hya ▸ y.2, by subst hya; exact hy⟩, fun ⟨hPa, ha⟩ ↦ ⟨⟨a, hPa⟩, ha, rfl⟩⟩

/-- Binary join on `RelUpperSet P` given by set union. -/
instance instMax : Max (RelUpperSet P) := ⟨fun s t ↦ ⟨s ∪ t, s.isRelUpperSet.union t.isRelUpperSet⟩⟩

/-- Binary meet on `RelUpperSet P` given by set intersection. -/
instance instMin : Min (RelUpperSet P) := ⟨fun s t ↦ ⟨s ∩ t, s.isRelUpperSet.inter t.isRelUpperSet⟩⟩

/-- Greatest element `{x | P x}` of `RelUpperSet P`. -/
instance instTop : Top (RelUpperSet P) := ⟨⟨{x | P x}, isRelUpperSet_self⟩⟩

/-- Least element `∅` of `RelUpperSet P`. -/
instance instBot : Bot (RelUpperSet P) := ⟨⟨∅, isRelUpperSet_empty⟩⟩

/-- Arbitrary supremum on `RelUpperSet P` given by set union. -/
instance instSupSet : SupSet (RelUpperSet P) := ⟨fun S ↦ ⟨⋃ s ∈ S, s, .iUnion₂ fun s _ ↦ s.2⟩⟩

/-- Arbitrary infimum on `RelUpperSet P` given by intersection inside `{x | P x}`. -/
instance instInfSet : InfSet (RelUpperSet P) :=
  ⟨fun S ↦ ⟨{x | P x} ∩ ⋂ s ∈ S, (s : Set α),
    fun _ ⟨hPa, ha⟩ ↦ ⟨hPa, fun _ hab hPb ↦ ⟨hPb, Set.mem_iInter₂.mpr fun s hs ↦
      s.isRelUpperSet.mem_of_le (Set.mem_iInter₂.mp ha s hs) hab hPb⟩⟩⟩⟩

/-- Complete lattice structure on `RelUpperSet P` under subset inclusion. -/
instance instCompleteLattice : CompleteLattice (RelUpperSet P) where
  __ := (inferInstance : PartialOrder (RelUpperSet P))
  sup := (· ⊔ ·); le_sup_left _ _ _ := Or.inl; le_sup_right _ _ _ := Or.inr
  sup_le _ _ _ h₁ h₂ _ hx := hx.elim (h₁ ·) (h₂ ·)
  inf := (· ⊓ ·); inf_le_left _ _ _ h := h.1; inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩; sSup := sSup
  isLUB_sSup _ := ⟨fun s hs _ hx ↦ Set.mem_iUnion₂.mpr ⟨s, hs, hx⟩,
    fun _ h _ hx ↦ by obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.mp hx; exact h ht hxt⟩
  sInf := sInf
  isGLB_sInf _ := ⟨fun s hs _ hx ↦ Set.mem_iInter₂.mp hx.2 s hs,
    fun s h _ hx ↦ ⟨s.isRelUpperSet.prop_of_mem hx, Set.mem_iInter₂.mpr fun _ ht ↦ h ht hx⟩⟩
  top := ⊤; le_top s _ hx := s.isRelUpperSet.prop_of_mem hx; bot := ⊥; bot_le _ _ := False.elim

/-- Underlying set of `⊤ : RelUpperSet P` is `{x | P x}`. -/
@[simp, norm_cast] lemma coe_top : ((⊤ : RelUpperSet P) : Set α) = {x | P x} := rfl

/-- Underlying set of `⊥ : RelUpperSet P` is `∅`. -/
@[simp, norm_cast] lemma coe_bot : ((⊥ : RelUpperSet P) : Set α) = ∅ := rfl

/-- Underlying set of `s ⊔ t` in `RelUpperSet P` is the union. -/
@[simp, norm_cast] lemma coe_sup (s t : RelUpperSet P) : (↑(s ⊔ t) : Set α) = (s : Set α) ∪ t := rfl

/-- Underlying set of `s ⊓ t` in `RelUpperSet P` is the intersection. -/
@[simp, norm_cast] lemma coe_inf (s t : RelUpperSet P) : (↑(s ⊓ t) : Set α) = (s : Set α) ∩ t := rfl

/-- Underlying set of `sSup S` in `RelUpperSet P` is the union over `S`. -/
@[simp, norm_cast] lemma coe_sSup (S : Set (RelUpperSet P)) :
    (↑(sSup S) : Set α) = ⋃ s ∈ S, (s : Set α) := rfl

/-- Underlying set of `sInf S` in `RelUpperSet P` is the intersection inside `{x | P x}`. -/
@[simp, norm_cast] lemma coe_sInf (S : Set (RelUpperSet P)) :
    ↑(sInf S) = {x | P x} ∩ ⋂ s ∈ S, (s : Set α) := rfl

/-- Underlying set of `⨆ i, f i` in `RelUpperSet P` is the indexed union. -/
@[simp, norm_cast] lemma coe_iSup {ι : Sort*} (f : ι → RelUpperSet P) :
    ↑(⨆ i, f i) = ⋃ i, (f i : Set α) := by change (⋃ s ∈ Set.range f, (s : Set α)) = _; simp

/-- Underlying set of `⨅ i, f i` in `RelUpperSet P` is the intersection inside `{x | P x}`. -/
@[simp, norm_cast] lemma coe_iInf {ι : Sort*} (f : ι → RelUpperSet P) :
    ↑(⨅ i, f i) = {x | P x} ∩ ⋂ i, (f i : Set α) := by
  change ({x | P x} ∩ ⋂ s ∈ Set.range f, (s : Set α)) = _; simp

/-- Completely distributive lattice structure on `RelUpperSet P`. -/
instance instCompletelyDistribLattice : CompletelyDistribLattice (RelUpperSet P) :=
  .ofMinimalAxioms { (inferInstance : CompleteLattice (RelUpperSet P)) with
    iInf_iSup_eq f := ext <| by simp only [coe_iInf, coe_iSup]; exact rel_iInf_iSup_eq _ }
end RelUpperSet
end RelativeLattices

namespace Order
section LinearOrder
variable {α : Type*} [LinearOrder α]

/-- In a linear order `α`, `Order.IsIdeal I` holds if and only if `I` is a nonempty lower set. -/
@[simp, grind =] theorem isIdeal_iff_isLowerSet_and_nonempty {I : Set α} :
    IsIdeal I ↔ IsLowerSet I ∧ I.Nonempty :=
  ⟨fun h ↦ ⟨h.IsLowerSet, h.Nonempty⟩, fun ⟨hL, hne⟩ ↦ ⟨hL, hne, fun x hx y hy ↦
    (le_total x y).elim (fun h ↦ ⟨y, hy, h, le_rfl⟩) (fun h ↦ ⟨x, hx, le_rfl, h⟩)⟩⟩

/-- In a linear order `α`, `Order.IsPFilter F` holds if and only if `F` is a nonempty upper set. -/
@[simp, grind =] theorem isPFilter_iff_isUpperSet_and_nonempty {F : Set α} :
    IsPFilter F ↔ IsUpperSet F ∧ F.Nonempty :=
  isIdeal_iff_isLowerSet_and_nonempty (α := αᵒᵈ)

/-- Order isomorphism `Order.Ideal α ≃o {I : LowerSet α // I ≠ ⊥}` on a linear order `α`. -/
def Ideal.orderIsoLowerSetNeBot : Ideal α ≃o {I : LowerSet α // I ≠ ⊥} where
  toFun I := ⟨I.toLowerSet, LowerSet.coe_nonempty.mp I.nonempty⟩
  invFun J := (isIdeal_iff_isLowerSet_and_nonempty.mpr
    ⟨J.1.lower, LowerSet.coe_nonempty.mpr J.2⟩).toIdeal
  left_inv _ := Ideal.ext rfl; right_inv _ := Subtype.ext (LowerSet.ext rfl)
  map_rel_iff' := Iff.rfl

/-- Definitional unfolding of `Order.Ideal.orderIsoLowerSetNeBot`. -/
lemma Ideal.orderIsoLowerSetNeBot_def (I : Ideal α) : Ideal.orderIsoLowerSetNeBot I =
    ⟨I.toLowerSet, LowerSet.coe_nonempty.mp I.nonempty⟩ := rfl

/-- Underlying lower set of `Order.Ideal.orderIsoLowerSetNeBot I`. -/
@[simp, grind =] lemma Ideal.val_orderIsoLowerSetNeBot_apply (I : Ideal α) :
    (Ideal.orderIsoLowerSetNeBot I).1 = I.toLowerSet := rfl

/-- Underlying set of `Order.Ideal.orderIsoLowerSetNeBot.symm J`. -/
@[simp, grind =] lemma Ideal.coe_orderIsoLowerSetNeBot_symm_apply (J : {I : LowerSet α // I ≠ ⊥}) :
    (Ideal.orderIsoLowerSetNeBot.symm J : Set α) = J.1 := rfl

/-- Membership criterion for `Order.Ideal.orderIsoLowerSetNeBot.symm J`. -/
@[simp, grind =] lemma Ideal.mem_orderIsoLowerSetNeBot_symm_apply
    (J : {I : LowerSet α // I ≠ ⊥}) (x : α) :
    x ∈ Ideal.orderIsoLowerSetNeBot.symm J ↔ x ∈ J.1 := Iff.rfl

/-- Order isomorphism `Order.PFilter α ≃o ({U : UpperSet α // U ≠ ⊤})ᵒᵈ` on a linear order `α`. -/
def PFilter.orderIsoUpperSetNeTop : PFilter α ≃o ({U : UpperSet α // U ≠ ⊤})ᵒᵈ where
  toFun F := OrderDual.toDual
    ⟨⟨F, fun _ _ h hx ↦ F.mem_of_le h hx⟩, UpperSet.coe_nonempty.mp F.nonempty⟩
  invFun V := (isPFilter_iff_isUpperSet_and_nonempty.mpr
    ⟨(OrderDual.ofDual V).1.upper, UpperSet.coe_nonempty.mpr (OrderDual.ofDual V).2⟩).toPFilter
  left_inv _ := SetLike.coe_injective rfl
  right_inv _ := OrderDual.ofDual_inj.mp (Subtype.ext (UpperSet.ext rfl)); map_rel_iff' := Iff.rfl

/-- Definitional unfolding of `Order.PFilter.orderIsoUpperSetNeTop`. -/
lemma PFilter.orderIsoUpperSetNeTop_def (F : PFilter α) : PFilter.orderIsoUpperSetNeTop F =
    .toDual ⟨⟨F, fun _ _ h hx ↦ F.mem_of_le h hx⟩, UpperSet.coe_nonempty.mp F.nonempty⟩ := rfl

/-- Underlying set of `OrderDual.ofDual (Order.PFilter.orderIsoUpperSetNeTop F)`. -/
@[simp, grind =] lemma PFilter.coe_ofDual_orderIsoUpperSetNeTop_apply (F : PFilter α) :
    ((OrderDual.ofDual (PFilter.orderIsoUpperSetNeTop F)).1 : Set α) = F := rfl

/-- Underlying set of `Order.PFilter.orderIsoUpperSetNeTop.symm V`. -/
@[simp, grind =] lemma PFilter.coe_orderIsoUpperSetNeTop_symm_apply
    (V : ({U : UpperSet α // U ≠ ⊤})ᵒᵈ) : (PFilter.orderIsoUpperSetNeTop.symm V : Set α) =
      ((OrderDual.ofDual V : {U : UpperSet α // U ≠ ⊤}).1 : UpperSet α) := rfl

/-- Membership criterion for `Order.PFilter.orderIsoUpperSetNeTop.symm V`. -/
@[simp, grind =] lemma PFilter.mem_orderIsoUpperSetNeTop_symm_apply
    (V : ({U : UpperSet α // U ≠ ⊤})ᵒᵈ) (x : α) : x ∈ PFilter.orderIsoUpperSetNeTop.symm V ↔
      x ∈ (OrderDual.ofDual V : {U : UpperSet α // U ≠ ⊤}).1 := Iff.rfl
end LinearOrder

section SeparationWitness
/-- Subset `{(false, false), (true, false), (false, true)}` of `Bool × Bool` separating nonempty
lower sets from order ideals. -/
def boolProdLowerSetWitness : Set (Bool × Bool) := {(false, false), (true, false), (false, true)}

/-- Definitional unfolding of `Order.boolProdLowerSetWitness`. -/
lemma boolProdLowerSetWitness_def : boolProdLowerSetWitness =
    {(false, false), (true, false), (false, true)} := rfl

/-- Membership criterion for `Order.boolProdLowerSetWitness`. -/
@[simp, grind =] lemma mem_boolProdLowerSetWitness_iff {x : Bool × Bool} :
    x ∈ boolProdLowerSetWitness ↔ x ≠ (true, true) := by
  rcases x with ⟨_ | _, _ | _⟩ <;> simp [boolProdLowerSetWitness]

/-- `Order.boolProdLowerSetWitness` is a lower set in `Bool × Bool`. -/
theorem isLowerSet_boolProdLowerSetWitness : IsLowerSet boolProdLowerSetWitness := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hle ha
  rw [mem_boolProdLowerSetWitness_iff] at ha ⊢; rintro ⟨rfl, rfl⟩
  exact ha (Prod.ext (top_le_iff.mp hle.1) (top_le_iff.mp hle.2))

/-- `Order.boolProdLowerSetWitness` is nonempty. -/
theorem nonempty_boolProdLowerSetWitness : boolProdLowerSetWitness.Nonempty :=
  ⟨(false, false), Or.inl rfl⟩

/-- `Order.boolProdLowerSetWitness` is not an `Order.IsIdeal` on `Bool × Bool`. -/
theorem not_isIdeal_boolProdLowerSetWitness : ¬ IsIdeal boolProdLowerSetWitness := fun hI ↦ by
  obtain ⟨⟨a, b⟩, hmem, hle₁, hle₂⟩ :=
    hI.Directed (true, false) (Or.inr (Or.inl rfl)) (false, true) (Or.inr (Or.inr rfl))
  exact mem_boolProdLowerSetWitness_iff.mp hmem
    (Prod.ext (top_le_iff.mp hle₁.1) (top_le_iff.mp hle₂.2))

/-- Sharpness witness on `Bool × Bool` for `Order.isIdeal_iff_isLowerSet_and_nonempty`. -/
theorem exists_nontrivial_isLowerSet_nonempty_not_isIdeal : Nontrivial (Bool × Bool) ∧
    ∃ I : Set (Bool × Bool), IsLowerSet I ∧ I.Nonempty ∧ ¬ IsIdeal I :=
  ⟨inferInstance, boolProdLowerSetWitness, isLowerSet_boolProdLowerSetWitness,
    nonempty_boolProdLowerSetWitness, not_isIdeal_boolProdLowerSetWitness⟩
end SeparationWitness
end Order
