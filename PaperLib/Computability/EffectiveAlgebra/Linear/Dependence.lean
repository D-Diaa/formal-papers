module

public import PaperLib.Computability.EffectiveAlgebra.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.LinearAlgebra.Basis.Basic
import TauCeti.Computability.RE

/-!
# Computable Linear Dependence, Span Decidability, and Computable Bases

Algorithmic linear dependence and finite-span decidability over computable rings and division rings,
greedy linearly independent sublist extraction, the Fröhlich--Shepherdson--Metakides--Nerode
span-dependence equivalence, and computable linear bases.

## Main declarations

- Ring bridges: `IsComputableSemiring.isComputableRing`, `IsComputableModule.isComputableRing`.
- Finite-list independence & greedy sublists: `List.IsLinearIndependent`, `List.IsLinearDependent`,
  `List.isLinearIndependent_def`, `List.isLinearDependent_def`, `List.not_isLinearDependent_iff`,
  `List.isLinearIndependent_nil`, `List.not_isLinearDependent_nil`,
  `List.IsLinearIndependent.sublist`, `List.isLinearIndependent_map_of_injective`,
  `List.isLinearIndependent_map_equiv`, `List.isLinearDependent_map_equiv`,
  `List.mem_span_setOf_mem_iff_exists_list`, `List.isLinearIndependent_iff_forall_list`,
  `List.isLinearDependent_iff_exists_list`, `List.IsLinearIndependent.nodup`,
  `List.isLinearIndependent_singleton`, `List.isLinearDependent_singleton`,
  `List.isLinearDependent_cons_iff`, `List.isLinearIndependent_cons_iff`,
  `List.independentSublist`, `List.independentSublist_def`, `List.independentSublist_nil`,
  `List.independentSublist_cons`, `List.sublist_independentSublist`,
  `List.isLinearIndependent_independentSublist`, `List.span_independentSublist`.
- Dependence algorithms & computable bases: `Module.HasDependenceAlgorithm`,
  `Module.hasDependenceAlgorithm_iff`, `Module.computablePred_isLinearDependent`,
  `Module.computablePred_isLinearIndependent`, `LinearEquiv.hasDependenceAlgorithm`,
  `LinearEquiv.hasDependenceAlgorithm_iff`, `Module.rePred_isLinearDependent`,
  `Module.hasDependenceAlgorithm_iff_rePred_isLinearIndependent`,
  `List.computable_independentSublist`, `Module.hasDependenceAlgorithm_iff_computablePred_mem_span`,
  `Module.IsComputableBasis`, `Module.isComputableBasis_iff`, `Module.IsComputableBasis.basis`,
  `Module.isComputableBasis_iff_forall_nodup_list`.
-/

public section

/-! ### Unital Ring Negation Bridge and Computable List Combinators -/

/-- Every unital ring whose addition and multiplication are computable has computable negation
`x ↦ (-1) * x`, and is therefore a computable ring. -/
theorem IsComputableSemiring.isComputableRing (R : Type*) [Primcodable R] [Ring R]
    [IsComputableSemiring R] : IsComputableRing R :=
  isComputableRing_iff.mpr
    ⟨computable₂_add, ((Computable.const (-1 : R)).mul Computable.id).of_eq fun x ↦ by
      dsimp only [id]; exact neg_one_mul x, computable₂_mul⟩

/-- Extract `IsComputableRing R` from `[IsComputableModule R M]` over any unital `Ring R`. -/
theorem IsComputableModule.isComputableRing (R M : Type*) [Primcodable R] [Primcodable M]
    [Ring R] [AddCommMonoid M] [Module R M] [IsComputableModule R M] : IsComputableRing R :=
  have _ : IsComputableSemiring R := IsComputableModule.isComputableSemiring R M
  IsComputableSemiring.isComputableRing R

private lemma computable₂_zipWith {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    (dα : α) (dβ : β) {op : α → β → γ} (hop : Computable₂ op) :
    Computable₂ (List.zipWith op) := by
  have hmin : Computable fun p : List α × List β ↦ List.range (min p.1.length p.2.length) :=
    Primrec.list_range.to_comp.comp (Primrec.nat_min.to_comp.comp
      (Computable.list_length.comp Computable.fst) (Computable.list_length.comp Computable.snd))
  have hterm : Computable₂ fun (p : List α × List β) (i : ℕ) ↦
      op (p.1.getD i dα) (p.2.getD i dβ) :=
    Computable.to₂ <| hop.comp
      ((Primrec.list_getD dα).to_comp.comp (Computable.fst.comp Computable.fst) Computable.snd)
      ((Primrec.list_getD dβ).to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd)
  refine Computable₂.mk <| (Computable.list_map hmin hterm).of_eq fun ⟨L₁, L₂⟩ ↦ ?_
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  have hiL₁ : i < L₁.length := by simp at hi₁; omega
  have hiL₂ : i < L₂.length := by simp at hi₁; omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL₁, List.getElem?_eq_getElem hiL₂]

/-! ### Finite-List Linear Independence, Dependence, and Greedy Independent Sublists -/

namespace List

/-- A finite list `L : List M` is `R`-linearly independent when its indexed family
`fun i : Fin L.length ↦ L[i]` is `R`-linearly independent in `M`. -/
def IsLinearIndependent (R : Type*) {M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (L : List M) : Prop := LinearIndependent R (fun i : Fin L.length ↦ L[i])

/-- Definitional unfolding of `List.IsLinearIndependent`. -/
theorem isLinearIndependent_def (R : Type*) {M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (L : List M) :
    L.IsLinearIndependent R ↔ LinearIndependent R (fun i : Fin L.length ↦ L[i]) := Iff.rfl

/-- A finite list `L : List M` is `R`-linearly dependent when it is not `R`-linearly independent. -/
def IsLinearDependent (R : Type*) {M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (L : List M) : Prop := ¬ L.IsLinearIndependent R

/-- Definitional unfolding of `List.IsLinearDependent`. -/
theorem isLinearDependent_def (R : Type*) {M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (L : List M) : L.IsLinearDependent R ↔ ¬ L.IsLinearIndependent R := Iff.rfl

section Semiring
variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]

/-- Double-negation bridge between `List.IsLinearDependent` and `List.IsLinearIndependent`. -/
theorem not_isLinearDependent_iff {L : List M} :
    ¬ L.IsLinearDependent R ↔ L.IsLinearIndependent R := Classical.not_not

/-- The empty list is `R`-linearly independent. -/
@[simp] theorem isLinearIndependent_nil : ([] : List M).IsLinearIndependent R := by
  have : IsEmpty (Fin ([] : List M).length) := ⟨fun ⟨_, h⟩ ↦ by cases h⟩
  exact linearIndependent_empty_type

/-- The empty list is not `R`-linearly dependent. -/
@[simp] theorem not_isLinearDependent_nil : ¬ ([] : List M).IsLinearDependent R :=
  not_not.mpr isLinearIndependent_nil

private lemma sublist_exists_fin_embedding {α : Type*} {L₁ L₂ : List α} (h : L₁.Sublist L₂) :
    ∃ f : Fin L₁.length → Fin L₂.length, Function.Injective f ∧ ∀ i, L₂[f i] = L₁[i] := by
  induction h with
  | slnil => exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | cons _ _ ih =>
    obtain ⟨f, hf, heq⟩ := ih
    exact ⟨fun i ↦ (f i).succ, fun _ _ hij ↦ hf (Fin.succ_inj.mp hij), fun i ↦ heq i⟩
  | cons_cons _ _ ih =>
    obtain ⟨f, hf, heq⟩ := ih
    refine ⟨Fin.cases 0 (fun i ↦ (f i).succ), fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · rcases i with ⟨_ | i, hi⟩ <;> rcases j with ⟨_ | j, hj⟩
      · rfl
      · exact absurd hij (Fin.succ_ne_zero _).symm
      · exact absurd hij (Fin.succ_ne_zero _)
      · change (f ⟨i, Nat.lt_of_succ_lt_succ hi⟩).succ =
          (f ⟨j, Nat.lt_of_succ_lt_succ hj⟩).succ at hij
        have h' := hf (Fin.succ_inj.mp hij)
        exact Fin.ext (by simpa [Fin.ext_iff] using h')
    · rcases i with ⟨_ | i, hi⟩
      · rfl
      · simpa using heq ⟨i, Nat.lt_of_succ_lt_succ hi⟩

/-- Every sublist of an `R`-linearly independent list is `R`-linearly independent. -/
theorem IsLinearIndependent.sublist {L₁ L₂ : List M} (hsub : L₁.Sublist L₂)
    (hL₂ : L₂.IsLinearIndependent R) : L₁.IsLinearIndependent R := by
  obtain ⟨f, hf, heq⟩ := sublist_exists_fin_embedding hsub
  rw [isLinearIndependent_def]; convert hL₂.comp f hf using 1; ext i; exact (heq i).symm

/-- Injective `R`-linear maps preserve `List.IsLinearIndependent` in both directions. -/
theorem isLinearIndependent_map_of_injective (f : M →ₗ[R] N) (hf : Function.Injective f)
    (L : List M) : (L.map f).IsLinearIndependent R ↔ L.IsLinearIndependent R := by
  rw [isLinearIndependent_def, isLinearIndependent_def]
  let idx : Fin L.length ≃ Fin (L.map f).length := finCongr (L.length_map f).symm
  rw [← linearIndependent_equiv idx, linearIndependent_iffₛ, linearIndependent_iffₛ]
  refine forall₂_congr fun l₁ l₂ ↦ ?_
  have hmap : ∀ l : Fin L.length →₀ R,
      (Finsupp.linearCombination R fun x ↦ (L.map f)[idx x]) l =
        f ((Finsupp.linearCombination R fun i ↦ L[i]) l) := fun l ↦ by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [idx]
  rw [Function.comp_def, hmap, hmap, hf.eq_iff]

/-- Mapping along an `R`-linear equivalence preserves `List.IsLinearIndependent`. -/
@[simp, grind =] theorem isLinearIndependent_map_equiv (e : M ≃ₗ[R] N) (L : List M) :
    (L.map e).IsLinearIndependent R ↔ L.IsLinearIndependent R :=
  isLinearIndependent_map_of_injective e.toLinearMap e.injective L

/-- Mapping along an `R`-linear equivalence preserves `List.IsLinearDependent`. -/
@[simp, grind =] theorem isLinearDependent_map_equiv (e : M ≃ₗ[R] N) (L : List M) :
    (L.map e).IsLinearDependent R ↔ L.IsLinearDependent R :=
  not_congr (isLinearIndependent_map_equiv e L)

private lemma zipWith_smul_sum_eq_fin_sum {C : List R} {L : List M} (h : C.length = L.length) :
    (List.zipWith (· • ·) C L).sum = ∑ i : Fin L.length, C.getD i.1 0 • L[i.1] := by
  induction C generalizing L with
  | nil => cases L with | nil => simp | cons _ _ => cases h
  | cons r cs ih =>
    cases L with
    | nil => cases h
    | cons v vs =>
      have h' : cs.length = vs.length := by simpa using h
      rw [List.zipWith_cons_cons, List.sum_cons, ih h']
      exact (Fin.sum_univ_succ fun i : Fin (vs.length + 1) ↦
        (r :: cs).getD i.1 0 • (v :: vs)[i.1]).symm

/-- Membership in `Submodule.span R {u | u ∈ L}` via length-matched scalar lists `C : List R`. -/
theorem mem_span_setOf_mem_iff_exists_list {v : M} {L : List M} :
    v ∈ Submodule.span R {u | u ∈ L} ↔
      ∃ C : List R, C.length = L.length ∧ (List.zipWith (· • ·) C L).sum = v := by
  induction L generalizing v with
  | nil =>
    simp only [List.not_mem_nil, Set.ofPred_false, Submodule.span_empty, Submodule.mem_bot,
      List.length_nil, List.length_eq_zero_iff]
    exact ⟨fun hv ↦ ⟨[], rfl, hv.symm⟩, fun ⟨C, hC, hsum⟩ ↦ by subst hC; simpa using hsum.symm⟩
  | cons a s ih =>
    have hset : {u : M | u ∈ a :: s} = insert a {u : M | u ∈ s} := by ext; simp
    rw [hset, Submodule.mem_span_insert]
    refine ⟨fun ⟨r, w, hw, hrw⟩ ↦ ?_, fun ⟨C, hlen, hsum⟩ ↦ ?_⟩
    · obtain ⟨cs, hcs_len, hcs_sum⟩ := ih.mp hw
      exact ⟨r :: cs, by simp [hcs_len], by simp [hcs_sum, hrw]⟩
    · cases C with
      | nil => simp at hlen
      | cons r cs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        exact ⟨r, (List.zipWith (· • ·) cs s).sum, ih.mpr ⟨cs, hlen, rfl⟩, by simpa using hsum.symm⟩

end Semiring

section Ring
variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Scalar-list characterization of `List.IsLinearIndependent` over any unital `Ring R`. -/
theorem isLinearIndependent_iff_forall_list {L : List M} :
    L.IsLinearIndependent R ↔
      ∀ C : List R, C.length = L.length → (List.zipWith (· • ·) C L).sum = 0 → ∀ r ∈ C, r = 0 := by
  rw [isLinearIndependent_def, Fintype.linearIndependent_iff]
  refine ⟨fun hli C hlen hsum r hr ↦ ?_, fun hall g hg i ↦ ?_⟩
  · rw [zipWith_smul_sum_eq_fin_sum hlen] at hsum
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
    have h0 := hli (fun j : Fin L.length ↦ C.getD j.1 0) hsum ⟨k, hlen ▸ hk⟩
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] using h0
  · let C : List R := List.ofFn g
    have hlen : C.length = L.length := List.length_ofFn
    have hsum : (List.zipWith (· • ·) C L).sum = 0 := by
      rw [zipWith_smul_sum_eq_fin_sum hlen]
      simpa [C, List.getD_eq_getElem?_getD] using hg
    exact hall C hlen hsum (g i) (by simp [C])

/-- Scalar-list characterization of `List.IsLinearDependent` over any unital `Ring R`, matching the
nontrivial finite linear relation `∑ᵢ rᵢ vᵢ = 0` with `∃ rᵢ ≠ 0`. -/
theorem isLinearDependent_iff_exists_list {L : List M} :
    L.IsLinearDependent R ↔ ∃ C : List R, C.length = L.length ∧
      (∃ r ∈ C, r ≠ 0) ∧ (List.zipWith (· • ·) C L).sum = 0 := by
  rw [isLinearDependent_def, isLinearIndependent_iff_forall_list]; push Not
  exact exists_congr fun C ↦ and_congr_right fun _ ↦ ⟨fun ⟨hsum, r, hr, hne⟩ ↦ ⟨⟨r, hr, hne⟩, hsum⟩,
    fun ⟨⟨r, hr, hne⟩, hsum⟩ ↦ ⟨hsum, r, hr, hne⟩⟩

/-- Every `R`-linearly independent list over a nontrivial ring has pairwise distinct entries. -/
theorem IsLinearIndependent.nodup [Nontrivial R] {L : List M} (hL : L.IsLinearIndependent R) :
    L.Nodup := List.nodup_iff_injective_get.mpr hL.injective

end Ring

section DivisionRing
variable {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module D V]

/-- A singleton list `[v]` is `D`-linearly independent iff `v ≠ 0`. -/
@[simp, grind =] theorem isLinearIndependent_singleton {v : V} :
    [v].IsLinearIndependent D ↔ v ≠ 0 := by
  rw [isLinearIndependent_def, Fintype.linearIndependent_iff]
  refine ⟨fun h hv ↦ ?_, fun hv g hg i ↦ ?_⟩
  · subst hv
    exact one_ne_zero (h (fun _ ↦ (1 : D)) (by simp) ⟨0, Nat.zero_lt_one⟩)
  · rcases i with ⟨_ | i, hi⟩
    · have hg0 : g ⟨0, Nat.zero_lt_one⟩ • v = 0 := by simpa [Fin.sum_univ_one] using hg
      by_contra hc; exact hv (by rw [← inv_smul_smul₀ hc v, hg0, smul_zero])
    · simp at hi

/-- A singleton list `[v]` is `D`-linearly dependent iff `v = 0`. -/
@[simp, grind =] theorem isLinearDependent_singleton {v : V} :
    [v].IsLinearDependent D ↔ v = 0 := by
  rw [isLinearDependent_def, isLinearIndependent_singleton, not_not]

/-- Prepending `v` to `L` yields a `D`-linearly dependent list iff `L` is `D`-linearly dependent or
`v` lies in `Submodule.span D {u | u ∈ L}`. -/
theorem isLinearDependent_cons_iff {v : V} {L : List V} :
    (v :: L).IsLinearDependent D ↔ L.IsLinearDependent D ∨ v ∈ Submodule.span D {u | u ∈ L} := by
  rw [isLinearDependent_iff_exists_list, isLinearDependent_iff_exists_list,
    mem_span_setOf_mem_iff_exists_list]
  refine ⟨fun ⟨C, hlen, ⟨r, hr, hne⟩, hsum⟩ ↦ ?_, fun h ↦ ?_⟩
  · cases C with
    | nil => simp at hlen
    | cons d₀ ds =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.zipWith_cons_cons, List.sum_cons] at hsum
      by_cases hd₀ : d₀ = 0
      · subst hd₀; rw [zero_smul, zero_add] at hsum
        rcases List.mem_cons.mp hr with rfl | hrs
        · exact (hne rfl).elim
        · exact Or.inl ⟨ds, hlen, ⟨r, hrs, hne⟩, hsum⟩
      · refine Or.inr ⟨ds.map fun d ↦ (-d₀⁻¹) * d, by simp [hlen], ?_⟩
        have hscale : ∀ (cs : List D) (us : List V),
            (List.zipWith (· • ·) (cs.map fun d ↦ (-d₀⁻¹) * d) us).sum =
              (-d₀⁻¹) • (List.zipWith (· • ·) cs us).sum := fun cs ↦ by
          induction cs with
          | nil => simp
          | cons c ct ih =>
            intro us; cases us with
            | nil => simp
            | cons u ut =>
              rw [List.map_cons, List.zipWith_cons_cons, List.zipWith_cons_cons, List.sum_cons,
                List.sum_cons, smul_add, mul_smul, ih]
        rw [hscale, eq_neg_of_add_eq_zero_right hsum, smul_neg, neg_smul, neg_neg,
          inv_smul_smul₀ hd₀]
  · rcases h with ⟨ds, hlen, ⟨r, hr, hne⟩, hsum⟩ | ⟨ds, hlen, hsum⟩
    · exact ⟨0 :: ds, by simp [hlen], ⟨r, List.mem_cons_of_mem 0 hr, hne⟩, by simp [hsum]⟩
    · exact ⟨(-1 : D) :: ds, by simp [hlen], ⟨-1, List.mem_cons_self, neg_ne_zero.mpr one_ne_zero⟩,
        by simp [hsum]⟩

/-- Prepending `v` to `L` yields a `D`-linearly independent list iff `L` is `D`-linearly independent
and `v ∉ Submodule.span D {u | u ∈ L}`. -/
theorem isLinearIndependent_cons_iff {v : V} {L : List V} :
    (v :: L).IsLinearIndependent D ↔
      L.IsLinearIndependent D ∧ v ∉ Submodule.span D {u | u ∈ L} := by
  rw [← not_isLinearDependent_iff, isLinearDependent_cons_iff, not_or, not_isLinearDependent_iff]

end DivisionRing

/-- Greedy right-to-left linearly independent sublist extraction over a division ring `D`. -/
noncomputable def independentSublist (D : Type*) {V : Type*} [DivisionRing D] [AddCommGroup V]
    [Module D V] : List V → List V
  | [] => []
  | v :: L =>
    let B := independentSublist D L
    have := Classical.propDecidable ((v :: B).IsLinearDependent D)
    if (v :: B).IsLinearDependent D then B else v :: B

/-- Structural recursion equation for `List.independentSublist`. -/
theorem independentSublist_def (D : Type*) {V : Type*} [DivisionRing D] [AddCommGroup V]
    [Module D V] (L : List V) : L.independentSublist D = match L with
      | [] => []
      | v :: s =>
        have := Classical.propDecidable ((v :: s.independentSublist D).IsLinearDependent D)
        if (v :: s.independentSublist D).IsLinearDependent D then s.independentSublist D
        else v :: s.independentSublist D := by cases L <;> rfl

section DivisionRing
variable {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module D V]

/-- Extracting an independent sublist from the empty list yields `[]`. -/
@[simp, grind =] theorem independentSublist_nil : ([] : List V).independentSublist D = [] := by rfl

/-- Cons recursion equation for `List.independentSublist`. -/
@[simp, grind =] theorem independentSublist_cons (v : V) (L : List V) :
    (v :: L).independentSublist D =
      have := Classical.propDecidable ((v :: L.independentSublist D).IsLinearDependent D)
      if (v :: L.independentSublist D).IsLinearDependent D then L.independentSublist D
      else v :: L.independentSublist D := by rfl

/-- `L.independentSublist D` is always a sublist of `L`. -/
theorem sublist_independentSublist (L : List V) : (L.independentSublist D).Sublist L := by
  induction L with
  | nil => simp
  | cons v s ih =>
    rw [independentSublist_cons]; split_ifs
    · exact ih.cons v
    · exact ih.cons_cons v

/-- `L.independentSublist D` is always `D`-linearly independent. -/
theorem isLinearIndependent_independentSublist (L : List V) :
    (L.independentSublist D).IsLinearIndependent D := by
  induction L with
  | nil => simp
  | cons v s ih =>
    rw [independentSublist_cons]; split_ifs with hdep
    · exact ih
    · exact not_isLinearDependent_iff.mp hdep

/-- `L.independentSublist D` spans the exact same `D`-subspace as `L`. -/
@[simp, grind =] theorem span_independentSublist (L : List V) :
    Submodule.span D {u | u ∈ L.independentSublist D} = Submodule.span D {u | u ∈ L} := by
  induction L with
  | nil => simp
  | cons v s ih =>
    have hins : ∀ t : List V, {u : V | u ∈ v :: t} = insert v {u : V | u ∈ t} := fun _ ↦ by
      ext; simp
    rw [independentSublist_cons]; split_ifs with hdep
    · have hv : v ∈ Submodule.span D {u | u ∈ s.independentSublist D} :=
        (isLinearDependent_cons_iff.mp hdep).resolve_left
          (not_isLinearDependent_iff.mpr (isLinearIndependent_independentSublist s))
      rw [hins, Submodule.span_insert_eq_span (ih ▸ hv), ih]
    · rw [hins, hins, Submodule.span_insert, Submodule.span_insert, ih]

end DivisionRing
end List

/-! ### Dependence Algorithms, Span-Dependence Equivalence, and Computable Bases -/

namespace Module

/-- A computable `R`-module `M` possesses a dependence algorithm over `R` when
`List.IsLinearDependent R : List M → Prop` is a computable predicate on `List M`. -/
class HasDependenceAlgorithm (R M : Type*) [Primcodable R] [Semiring R] [Primcodable M]
    [AddCommMonoid M] [Module R M] : Prop where
  /-- Finite `R`-linear dependence on `List M` is a computable predicate. -/
  computablePred_isLinearDependent : ComputablePred (List.IsLinearDependent R : List M → Prop)

/-- Characterization of `HasDependenceAlgorithm R M` by computability of `List.IsLinearDependent R`
on `List M`. -/
@[simp, grind =] theorem hasDependenceAlgorithm_iff {R M : Type*} [Primcodable R] [Semiring R]
    [Primcodable M] [AddCommMonoid M] [Module R M] :
    HasDependenceAlgorithm R M ↔ ComputablePred (List.IsLinearDependent R : List M → Prop) :=
  ⟨fun h ↦ h.computablePred_isLinearDependent, fun h ↦ ⟨h⟩⟩

/-- Extract `ComputablePred (List.IsLinearDependent R)` from `[HasDependenceAlgorithm R M]`. -/
theorem computablePred_isLinearDependent (R M : Type*) [Primcodable R] [Semiring R]
    [Primcodable M] [AddCommMonoid M] [Module R M] [HasDependenceAlgorithm R M] :
    ComputablePred (List.IsLinearDependent R : List M → Prop) :=
  HasDependenceAlgorithm.computablePred_isLinearDependent

/-- Extract `ComputablePred (List.IsLinearIndependent R)` from `[HasDependenceAlgorithm R M]`. -/
theorem computablePred_isLinearIndependent (R M : Type*) [Primcodable R] [Semiring R]
    [Primcodable M] [AddCommMonoid M] [Module R M] [HasDependenceAlgorithm R M] :
    ComputablePred (List.IsLinearIndependent R : List M → Prop) :=
  (computablePred_isLinearDependent R M).not.of_eq fun _ ↦ List.not_isLinearDependent_iff

/-- Transport `Module.HasDependenceAlgorithm` forward along a computable `R`-linear equivalence. -/
theorem _root_.LinearEquiv.hasDependenceAlgorithm {R M N : Type*} [Primcodable R] [Semiring R]
    [Primcodable M] [AddCommMonoid M] [Module R M] [Primcodable N] [AddCommMonoid N] [Module R N]
    [HasDependenceAlgorithm R M] (e : M ≃ₗ[R] N) (he : _root_.Computable e) :
    HasDependenceAlgorithm R N := by
  have hsymm : _root_.Computable e.symm := Equiv.computable_symm_of_computable (e := e.toEquiv) he
  have hmap : _root_.Computable (List.map e.symm) :=
    Computable.list_map Computable.id (hsymm.comp Computable.snd).to₂
  exact ⟨(ComputablePred.computable_of_manyOneReducible (ManyOneReducible.mk _ hmap)
    (computablePred_isLinearDependent R M)).of_eq
    fun L ↦ List.isLinearDependent_map_equiv e.symm L⟩

/-- Computable `R`-linear equivalences preserve `Module.HasDependenceAlgorithm`. -/
theorem _root_.LinearEquiv.hasDependenceAlgorithm_iff {R M N : Type*} [Primcodable R] [Semiring R]
    [Primcodable M] [AddCommMonoid M] [Module R M] [Primcodable N] [AddCommMonoid N] [Module R N]
    (e : M ≃ₗ[R] N) (he : _root_.Computable e) :
    HasDependenceAlgorithm R M ↔ HasDependenceAlgorithm R N :=
  ⟨fun h ↦ @LinearEquiv.hasDependenceAlgorithm R M N _ _ _ _ _ _ _ _ h e he, fun h ↦
    @LinearEquiv.hasDependenceAlgorithm R N M _ _ _ _ _ _ _ _ h e.symm
      (Equiv.computable_symm_of_computable (e := e.toEquiv) he)⟩

/-- Over any computable module `M` over a unital ring `R`, `List.IsLinearDependent R` is c.e. -/
theorem rePred_isLinearDependent (R M : Type*) [Primcodable R] [Ring R] [Primcodable M]
    [AddCommGroup M] [Module R M] [IsComputableModule R M] :
    REPred (List.IsLinearDependent R : List M → Prop) := by
  have _ : IsComputableAddMonoid M := IsComputableModule.isComputableAddMonoid R M
  have hlen : ComputablePred fun p : List M × List R ↦ p.2.length = p.1.length :=
    (Computable.list_length.comp Computable.snd).computablePred_eq
      (Computable.list_length.comp Computable.fst)
  have hnz : ComputablePred fun p : List M × List R ↦ ∃ r ∈ p.2, r ≠ 0 :=
    ComputablePred.exists_mem_list Computable.snd
      ((Computable.snd.computablePred_eq (Computable.const (0 : R))).not)
  have hsum : ComputablePred fun p : List M × List R ↦
      (List.zipWith (· • ·) p.2 p.1).sum = 0 :=
    (Computable.list_sum ((computable₂_zipWith (0 : R) (0 : M) computable₂_smul).comp
      Computable.snd Computable.fst)).computablePred_eq (Computable.const (0 : M))
  exact (PaperLib.REPred.exists_primcodable (hlen.and (hnz.and hsum)).to_re).of_eq fun _ ↦
    List.isLinearDependent_iff_exists_list.symm

/-- Post's theorem characterization: over a computable `R`-module `M`, `HasDependenceAlgorithm R M`
holds iff `List.IsLinearIndependent R` is computably enumerable. -/
theorem hasDependenceAlgorithm_iff_rePred_isLinearIndependent (R M : Type*) [Primcodable R]
    [Ring R] [Primcodable M] [AddCommGroup M] [Module R M] [IsComputableModule R M] :
    HasDependenceAlgorithm R M ↔ REPred (List.IsLinearIndependent R : List M → Prop) := by
  rw [hasDependenceAlgorithm_iff, ComputablePred.computable_iff_re_compl_re']
  refine ⟨fun ⟨_, hnot⟩ ↦ hnot.of_eq fun _ ↦ List.not_isLinearDependent_iff, fun hli ↦
    ⟨rePred_isLinearDependent R M, hli.of_eq fun _ ↦ List.not_isLinearDependent_iff.symm⟩⟩

/-- When `V` has a dependence algorithm over `D`, `List.independentSublist D` is computable. -/
theorem _root_.List.computable_independentSublist (D V : Type*) [Primcodable D] [DivisionRing D]
    [Primcodable V] [AddCommGroup V] [Module D V] [HasDependenceAlgorithm D V] :
    Computable (List.independentSublist D : List V → List V) := by
  classical
  have hdep := (computablePred_isLinearDependent D V).decide
  let step : V → List V → List V := fun v B ↦
    bif decide ((v :: B).IsLinearDependent D) then B else v :: B
  have hstep : Computable₂ step := Computable.to₂ <| Computable.cond
    (hdep.comp (Computable.list_cons.comp Computable.fst Computable.snd))
    Computable.snd (Computable.list_cons.comp Computable.fst Computable.snd)
  refine (Computable.list_foldr hstep []).of_eq fun L ↦ ?_
  induction L with
  | nil => rfl
  | cons v s ih =>
    rw [List.foldr_cons, ih, List.independentSublist_cons]; dsimp only [step]
    by_cases h : (v :: s.independentSublist D).IsLinearDependent D <;> simp [h]

/-- **Fröhlich--Shepherdson--Metakides--Nerode Span-Dependence Equivalence**: over any computable
left `D`-vector space `V` over a computable division ring `D`, `HasDependenceAlgorithm D V` holds
iff the uniform finite-span membership relation `(v, L) ↦ v ∈ Submodule.span D {u | u ∈ L}` is
computable on `V × List V`. -/
theorem hasDependenceAlgorithm_iff_computablePred_mem_span (D V : Type*) [Primcodable D]
    [DivisionRing D] [Primcodable V] [AddCommGroup V] [Module D V] :
    HasDependenceAlgorithm D V ↔
      ComputablePred fun p : V × List V ↦ p.1 ∈ Submodule.span D {u | u ∈ p.2} := by
  classical
  refine ⟨fun hAlg ↦ ?_, fun hSpan ↦ ⟨?_⟩⟩
  · have hsub := List.computable_independentSublist D V
    refine (ComputablePred.computable_of_manyOneReducible
      (ManyOneReducible.mk _ (Computable.list_cons.comp Computable.fst (hsub.comp Computable.snd)))
      (@computablePred_isLinearDependent D V _ _ _ _ _ hAlg)).of_eq fun ⟨v, L⟩ ↦ ?_
    dsimp only
    rw [List.isLinearDependent_cons_iff, List.span_independentSublist]
    exact ⟨fun h ↦ h.resolve_left (List.not_isLinearDependent_iff.mpr
      (List.isLinearIndependent_independentSublist L)), Or.inr⟩
  · let step : V → Bool × List V → Bool × List V := fun v p ↦
      (p.1 || decide (v ∈ Submodule.span D {u | u ∈ p.2}), v :: p.2)
    have hstep : Computable₂ step := Computable.to₂ <|
      (Primrec.or.to_comp.comp (Computable.fst.comp Computable.snd)
        (hSpan.decide.comp (Computable.fst.pair (Computable.snd.comp Computable.snd)))).pair
        (Computable.list_cons.comp Computable.fst (Computable.snd.comp Computable.snd))
    refine (((Computable.fst.comp (Computable.list_foldr hstep (false, [])))).computablePred_eq
      (Computable.const true)).of_eq fun L ↦ ?_
    suffices L.foldr step (false, []) = (decide (L.IsLinearDependent D), L) by simp [this]
    induction L with
    | nil => simp
    | cons v s ih =>
      rw [List.foldr_cons, ih]; dsimp only [step]; simp [List.isLinearDependent_cons_iff]

/-- A subset `B : Set V` of an encoded `D`-vector space `V` is a computable `D`-linear basis when
`B` is computable in `V`, spans `V`, and is `D`-linearly independent. -/
def IsComputableBasis (D V : Type*) [DivisionRing D] [Primcodable V]
    [AddCommGroup V] [Module D V] (B : Set V) : Prop :=
  ComputablePred (· ∈ B) ∧ Submodule.span D B = ⊤ ∧ LinearIndepOn D id B

/-- Characterization of `Module.IsComputableBasis D V B` as computability, spanning, and
`D`-linear independence of `B`. -/
@[simp, grind =] theorem isComputableBasis_iff {D V : Type*} [DivisionRing D]
    [Primcodable V] [AddCommGroup V] [Module D V] {B : Set V} : IsComputableBasis D V B ↔
      ComputablePred (· ∈ B) ∧ Submodule.span D B = ⊤ ∧ LinearIndepOn D id B := Iff.rfl

/-- Canonical `Module.Basis B D V` extracted from `IsComputableBasis D V B`. -/
noncomputable def IsComputableBasis.basis {D V : Type*} [DivisionRing D]
    [Primcodable V] [AddCommGroup V] [Module D V] {B : Set V} (hB : IsComputableBasis D V B) :
    Module.Basis B D V :=
  Module.Basis.mk hB.2.2
    (by dsimp only [id]; rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hB.2.1])

/-- Equivalence between `Module.IsComputableBasis` and `D`-linear independence of every
duplicate-free finite list drawn from `B`. -/
theorem isComputableBasis_iff_forall_nodup_list {D V : Type*} [DivisionRing D]
    [Primcodable V] [AddCommGroup V] [Module D V] {B : Set V} :
    IsComputableBasis D V B ↔ ComputablePred (· ∈ B) ∧ Submodule.span D B = ⊤ ∧
      ∀ L : List V, L.Nodup → (∀ u ∈ L, u ∈ B) → L.IsLinearIndependent D := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun hli L hnd hLB ↦ ?_, fun hall ↦ ?_⟩
  · let f : Fin L.length → B := fun i ↦ ⟨L[i], hLB L[i] (List.getElem_mem _)⟩
    have hf : Function.Injective f := fun _ _ hij ↦
      List.nodup_iff_injective_get.mp hnd (congrArg Subtype.val hij)
    exact hli.comp f hf
  · classical
    by_contra hdep
    rw [linearDepOn_iff] at hdep
    obtain ⟨c, hcB, hsum, hc0⟩ := hdep
    let L : List V := c.support.toList
    have hLli := hall L c.support.nodup_toList fun u hu ↦ hcB (Finset.mem_toList.mp hu)
    obtain ⟨v, hv0⟩ : ∃ v, c v ≠ 0 := by by_contra! hall0; exact hc0 (Finsupp.ext hall0)
    have hvL : v ∈ L := Finset.mem_toList.mpr (Finsupp.mem_support_iff.mpr hv0)
    have hzip : List.zipWith (· • ·) (L.map c) L = L.map fun u ↦ c u • u := by
      clear hLli hvL hsum; induction L with | nil => simp | cons a s ih => simp [ih]
    have hcsum : (List.zipWith (· • ·) (L.map c) L).sum = 0 := by
      rw [hzip, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; exact hsum
    exact hv0 (List.isLinearIndependent_iff_forall_list.mp hLli (L.map c) (by simp) hcsum (c v)
      (List.mem_map_of_mem hvL))

end Module
end
