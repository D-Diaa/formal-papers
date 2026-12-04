module

public import PaperLib.Logic.AlgebraicLogic.BlokPigozzi

/-!
# Multi-Formula Deduction–Detachment Property and Blok–Pigozzi DDT ↔ EDPC Equivalence

General abstract algebraic logic connecting the multi-formula Deduction–Detachment Property (`DDT`)
and Equationally Definable Principal Congruences (`EDPC`):

- Multi-formula deduction–detachment (`HasMultiDedProp`), specialization from single-formula
  `HasDedProp` (`HasMultiDedProp.of_hasDedProp`), and collapsing `HasMultiDedProp` to `HasDedProp`
  in the presence of conjunction (`hasDedProp_of_hasMultiDedProp_of_conj`).
- The Blok–Pigozzi DDT ↔ EDPC equivalence (`hasEDPC_of_hasMultiDedProp`,
  `hasMultiDedProp_of_hasEDPC`, `hasEDPC_iff_exists_hasMultiDedProp`) for any logic algebraizable
  with an equational variety `V`.

## Main declarations

- `AlgebraicLogic.HasMultiDedProp`, `AlgebraicLogic.hasMultiDedProp_def`,
  `AlgebraicLogic.hasMultiDedProp_iff`, `AlgebraicLogic.HasMultiDedProp.of_hasDedProp`,
  `AlgebraicLogic.hasDedProp_of_hasMultiDedProp_of_conj`: multi-formula deduction–detachment
  and conjunction collapse.
- `AlgebraicLogic.hasEDPC_of_hasMultiDedProp`, `AlgebraicLogic.hasMultiDedProp_of_hasEDPC`,
  `AlgebraicLogic.hasEDPC_iff_exists_hasMultiDedProp`: Blok–Pigozzi DDT ↔ EDPC equivalence.
-/

public section

universe u v w w'

open FirstOrder FirstOrder.Language CategoryTheory

namespace AlgebraicLogic

open MatrixLogic

/-! ### 1. Multi-Formula Deduction–Detachment Property (`HasMultiDedProp`) -/

section MultiDDT

/-- Multi-formula Deduction–Detachment Property (`DDT`) for a finite family of binary schemas
`C : Fin s → L.Term (Fin 2)`: `R (insert φ Γ) ψ ↔ ∀ i : Fin s, R Γ ((C i).applyBin φ ψ)`. -/
@[expose]
def HasMultiDedProp {L : Language.{u, v}} {P : Type w} {s : ℕ}
    (C : Fin s → L.Term (Fin 2)) (R : SetFmlaRelation L P) : Prop :=
  ∀ (Γ : Set (L.Term P)) (φ ψ : L.Term P),
    R (insert φ Γ) ψ ↔ ∀ i : Fin s, R Γ ((C i).applyBin φ ψ)

/-- Definitional expansion of `HasMultiDedProp`. -/
theorem hasMultiDedProp_def {L : Language.{u, v}} {P : Type w} {s : ℕ}
    (C : Fin s → L.Term (Fin 2)) (R : SetFmlaRelation L P) :
    HasMultiDedProp C R =
      (∀ (Γ : Set (L.Term P)) (φ ψ : L.Term P),
        R (insert φ Γ) ψ ↔ ∀ i : Fin s, R Γ ((C i).applyBin φ ψ)) := rfl

/-- Pointwise characterization of `HasMultiDedProp`. -/
@[simp, grind =]
theorem hasMultiDedProp_iff {L : Language.{u, v}} {P : Type w} {s : ℕ}
    {C : Fin s → L.Term (Fin 2)} {R : SetFmlaRelation L P} :
    HasMultiDedProp C R ↔
      ∀ (Γ : Set (L.Term P)) (φ ψ : L.Term P),
        R (insert φ Γ) ψ ↔ ∀ i : Fin s, R Γ ((C i).applyBin φ ψ) := Iff.rfl

/-- Any single-formula deduction theorem `HasDedProp C R` yields a length-`1`
`HasMultiDedProp`. -/
theorem HasMultiDedProp.of_hasDedProp {L : Language.{u, v}} {P : Type w}
    {C : L.Term (Fin 2)} {R : SetFmlaRelation L P} (h : HasDedProp C R) :
    HasMultiDedProp (fun _ : Fin 1 ↦ C) R := by
  intro Γ φ ψ
  rw [h Γ φ ψ]
  exact ⟨fun hC _ ↦ hC, fun hC ↦ hC 0⟩

private def conjFin {L : Language.{u, v}} (conj : L.Term (Fin 2)) :
    ∀ {s : ℕ}, 0 < s → (Fin s → L.Term (Fin 2)) → L.Term (Fin 2)
  | 1, _, C => C 0
  | n + 2, _, C => conj.applyBin (C 0) (conjFin conj (Nat.succ_pos n) (fun i ↦ C i.succ))

private lemma conjFin_applyBin_iff {L : Language.{u, v}} {P : Type w} {R : SetFmlaRelation L P}
    [IsSetFmlaLogic R] (conj : L.Term (Fin 2))
    (hConjI : ∀ a b : L.Term P, R {a, b} (conj.applyBin a b))
    (hConjE₁ : ∀ a b : L.Term P, R {conj.applyBin a b} a)
    (hConjE₂ : ∀ a b : L.Term P, R {conj.applyBin a b} b) :
    ∀ {s : ℕ} (hs : 0 < s) (C : Fin s → L.Term (Fin 2)) (Γ : Set (L.Term P)) (φ ψ : L.Term P),
      R Γ ((conjFin conj hs C).applyBin φ ψ) ↔ ∀ i : Fin s, R Γ ((C i).applyBin φ ψ)
  | 1, _, C, Γ, φ, ψ => ⟨fun h i ↦ Fin.fin_one_eq_zero i ▸ h, fun h ↦ h 0⟩
  | n + 2, hs, C, Γ, φ, ψ => by
    have hsplit : (conjFin conj hs C).applyBin φ ψ =
        conj.applyBin ((C 0).applyBin φ ψ)
          ((conjFin conj (Nat.succ_pos n) fun i ↦ C i.succ).applyBin φ ψ) := by
      change (conj.subst ![C 0, _]).subst ![φ, ψ] = _
      simp only [Term.applyBin_def, Term.subst_subst]
      congr 1; funext i; fin_cases i <;> rfl
    rw [hsplit]
    have ih := conjFin_applyBin_iff conj hConjI hConjE₁ hConjE₂ (Nat.succ_pos n)
      (fun i ↦ C i.succ) Γ φ ψ
    constructor
    · intro h i
      refine Fin.cases ?_ (fun j ↦ ih.mp ?_ j) i
      · exact IsSetFmlaLogic.trans (hConjE₁ _ _) fun χ hχ ↦ by
          rw [Set.mem_singleton_iff] at hχ; subst hχ; exact h
      · exact IsSetFmlaLogic.trans (hConjE₂ _ _) fun χ hχ ↦ by
          rw [Set.mem_singleton_iff] at hχ; subst hχ; exact h
    · intro h
      refine IsSetFmlaLogic.trans (hConjI _ _) fun χ hχ ↦ ?_
      rcases hχ with rfl | rfl
      · exact h 0
      · exact ih.mpr fun j ↦ h j.succ

/-- If `R` has a conjunction schema `conj` (`{a, b} ⊢ conj(a, b)` and `{conj(a, b)} ⊢ a, b`)
and satisfies `HasMultiDedProp C R` with `0 < s`, then iterating `conj` collapses `C` to a
single deduction schema `HasDedProp`. -/
theorem hasDedProp_of_hasMultiDedProp_of_conj {L : Language.{u, v}} {P : Type w}
    {R : SetFmlaRelation L P} [IsSetFmlaLogic R] (conj : L.Term (Fin 2))
    (hConjI : ∀ a b : L.Term P, R {a, b} (conj.applyBin a b))
    (hConjE₁ : ∀ a b : L.Term P, R {conj.applyBin a b} a)
    (hConjE₂ : ∀ a b : L.Term P, R {conj.applyBin a b} b)
    {s : ℕ} (hs : 0 < s) {C : Fin s → L.Term (Fin 2)} (hMulti : HasMultiDedProp C R) :
    ∃ D : L.Term (Fin 2), HasDedProp D R :=
  ⟨conjFin conj hs C, fun Γ φ ψ ↦
    (hMulti Γ φ ψ).trans (conjFin_applyBin_iff conj hConjI hConjE₁ hConjE₂ hs C Γ φ ψ).symm⟩

end MultiDDT

/-! ### 2. Blok–Pigozzi Equivalence of Multi-Formula DDT and EDPC -/

section DDTEquivEDPC

private def dedFold {L : Language.{u, v}} {α : Type*} {s : ℕ}
    (C : Fin s → L.Term (Fin 2)) (hs ts : List (L.Term α)) : List (L.Term α) :=
  hs.foldr (fun h acc ↦ acc.flatMap (fun t ↦ List.ofFn fun i : Fin s ↦ (C i).applyBin h t)) ts

private lemma mem_set_of_list_union_insert {α : Type*} (h : α) (hs : List α) (Γ : Set α) :
    Γ ∪ {x | x ∈ h :: hs} = insert h Γ ∪ {x | x ∈ hs} := by
  ext x
  simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_cons, Set.mem_insert_iff]
  aesop

private lemma forall_dedFold_iff {L : Language.{u, v}} {P : Type w} {s : ℕ}
    {C : Fin s → L.Term (Fin 2)} {R : SetFmlaRelation L P} (hDDT : HasMultiDedProp C R) :
    ∀ (hs ts : List (L.Term P)) (Γ : Set (L.Term P)),
      (∀ χ ∈ dedFold C hs ts, R Γ χ) ↔ ∀ t ∈ ts, R (Γ ∪ {x | x ∈ hs}) t
  | [], ts, Γ => by simp [dedFold]
  | h :: hs, ts, Γ => by
    have ih := forall_dedFold_iff hDDT hs ts (insert h Γ)
    simp only [dedFold, List.foldr_cons, List.mem_flatMap, List.mem_ofFn]
    constructor
    · intro hAll
      rw [mem_set_of_list_union_insert]
      refine ih.mp fun u hu ↦ (hDDT Γ h u).mpr fun i ↦ ?_
      exact hAll ((C i).applyBin h u) ⟨u, hu, i, rfl⟩
    · intro hAll χ ⟨u, hu, i, hEq⟩
      subst hEq
      rw [mem_set_of_list_union_insert] at hAll
      exact (hDDT Γ h u).mp (ih.mpr hAll u hu) i

private lemma dedFold_map_subst {L : Language.{u, v}} {α β : Type*} {s : ℕ}
    (C : Fin s → L.Term (Fin 2)) (σ : α → L.Term β) :
    ∀ hs ts : List (L.Term α),
      (dedFold C hs ts).map (fun t : L.Term α ↦ t.subst σ) =
        dedFold C (hs.map (fun t : L.Term α ↦ t.subst σ))
          (ts.map (fun t : L.Term α ↦ t.subst σ))
  | [], ts => rfl
  | h :: hs, ts => by
    simp only [dedFold, List.foldr_cons, List.map_cons, List.map_flatMap]
    change List.flatMap (fun t ↦ List.map (fun u : L.Term α ↦ u.subst σ)
        (List.ofFn fun i : Fin s ↦ (C i).applyBin h t)) (dedFold C hs ts) =
      List.flatMap (fun t ↦ List.ofFn fun i : Fin s ↦ (C i).applyBin (h.subst σ) t)
        (dedFold C (hs.map (fun u : L.Term α ↦ u.subst σ))
          (ts.map (fun u : L.Term α ↦ u.subst σ)))
    rw [← dedFold_map_subst C σ hs ts, List.flatMap_map]
    congr 1
    funext t
    simp only [List.map_ofFn]
    congr 1
    funext i
    exact Term.subst_applyBin (C i) h t σ

private lemma dedFold_map_relabel {L : Language.{u, v}} {α β : Type*} {s : ℕ}
    (C : Fin s → L.Term (Fin 2)) (f : α → β) (hs ts : List (L.Term α)) :
    (dedFold C hs ts).map (Term.relabel f) =
      dedFold C (hs.map (Term.relabel f)) (ts.map (Term.relabel f)) := by
  have hrel : (Term.relabel f : L.Term α → L.Term β) =
      fun t : L.Term α ↦ t.subst (fun x ↦ Term.var (f x)) := by
    funext t
    induction t with
    | var _ => rfl
    | func _ _ ih => simp [Term.relabel, Term.subst, ih]
  rw [hrel]
  exact dedFold_map_subst C (fun x ↦ Term.var (f x)) hs ts

private lemma extend_val_comp {r : ℕ} {P : Type w} {A : Type w'} [Nonempty A]
    (e : Fin r ↪ P) (w : Fin r → A) :
    ∃ v : P → A, v ∘ e = w := by
  classical
  let a₀ : A := Classical.arbitrary A
  refine ⟨Function.extend e w (fun _ ↦ a₀), funext fun i ↦ ?_⟩
  exact e.injective.extend_apply w (fun _ ↦ a₀) i

private lemma relabel_eq_subst {L : Language.{u, v}} {α : Type*} {β : Type*} (f : α → β)
    (t : L.Term α) :
    t.relabel f = t.subst (fun x ↦ Term.var (f x)) := by
  induction t with
  | var _ => rfl
  | func _ _ ih => simp [Term.relabel, Term.subst, ih]

private lemma relabel_applyBin {L : Language.{u, v}} {α : Type*} {β : Type*} (f : α → β)
    (c : L.Term (Fin 2)) (s t : L.Term α) :
    (c.applyBin s t).relabel f = c.applyBin (s.relabel f) (t.relabel f) := by
  rw [relabel_eq_subst f (c.applyBin s t), Term.subst_applyBin,
    ← relabel_eq_subst f s, ← relabel_eq_subst f t]

private lemma relabel_func_eq {L : Language.{u, v}} {α : Type*} {β : Type*} (f : α → β)
    {ar : ℕ} (fn : L.Functions ar) (ts : Fin ar → L.Term α) :
    (Term.func fn ts).relabel f = Term.func fn (fun i ↦ (ts i).relabel f) := rfl

private lemma realize_of_deriv_relabeled {L : Language.{u, v}} {P : Type w}
    {R : SetFmlaRelation L P} {V : Set (Bundled.{w'} L.Structure)}
    {m k : ℕ} {Δ : Fin k → L.Term (Fin 2)} {δ ε : Fin m → L.Term Unit}
    (hAlg : IsAlgebraizable R V Δ δ ε) {r : ℕ} (e : Fin r ↪ P)
    {Γs : List (L.Term (Fin r))} {φ : L.Term (Fin r)}
    (hDer : R ((fun t : L.Term (Fin r) ↦ t.relabel e) '' {x | x ∈ Γs}) (φ.relabel e))
    {A : Bundled.{w'} L.Structure} (hA : A ∈ V) (w : Fin r → A) [Nonempty A]
    (hw : ∀ t ∈ Γs, ∀ i : Fin m,
      ((δ i).applyUnary t).realize w = ((ε i).applyUnary t).realize w) :
    ∀ i : Fin m, ((δ i).applyUnary φ).realize w = ((ε i).applyUnary φ).realize w := by
  obtain ⟨v, hve⟩ := extend_val_comp e w
  have hsem := (hAlg.1 _ _).mp hDer
  intro i
  have hres := hsem i A hA v fun eq heq ↦ ?_
  · simp only [Term.realize_applyUnary, Term.realize_relabel, hve] at hres ⊢
    exact hres
  · rcases mem_defEqsOfSet_iff.mp heq with ⟨ψ, ⟨t, ht, rfl⟩, i', rfl⟩
    simp only [Term.realize_applyUnary, Term.realize_relabel, hve]
    simpa only [Term.realize_applyUnary] using hw t ht i'

private noncomputable def finEmbP (P : Type w) [Infinite P] (r : ℕ) : Fin r ↪ P :=
  ⟨fun i ↦ Infinite.natEmbedding P i.1, fun _ _ h ↦
    Fin.ext ((Infinite.natEmbedding P).injective h)⟩

private lemma subsingleton_of_alg_k0 {L : Language.{u, v}} {V : Set (Bundled.{w'} L.Structure)}
    {m : ℕ} {Δ : Fin 0 → L.Term (Fin 2)} {δ ε : Fin m → L.Term Unit}
    (hInv : SatisfiesAlgInv V Δ δ ε) {A : Bundled.{w'} L.Structure} (hA : A ∈ V) :
    Subsingleton A :=
  ⟨fun a b ↦ (hInv A hA a b).mp fun _ j ↦ j.elim0⟩

private lemma subsingleton_of_alg_m0 {L : Language.{u, v}} {V : Set (Bundled.{w'} L.Structure)}
    {k : ℕ} {Δ : Fin k → L.Term (Fin 2)} {δ ε : Fin 0 → L.Term Unit}
    (hInv : SatisfiesAlgInv V Δ δ ε) {A : Bundled.{w'} L.Structure} (hA : A ∈ V) :
    Subsingleton A :=
  ⟨fun a b ↦ (hInv A hA a b).mp fun i ↦ i.elim0⟩

private lemma subsingleton_of_multiDDT_s0 {L : Language.{u, v}} {P : Type w} [Infinite P]
    {R : SetFmlaRelation L P} [IsSetFmlaLogic R] {V : Set (Bundled.{w'} L.Structure)}
    {m k : ℕ} {Δ : Fin k → L.Term (Fin 2)} {δ ε : Fin m → L.Term Unit}
    (hAlg : IsAlgebraizable R V Δ δ ε) {C : Fin 0 → L.Term (Fin 2)}
    (hDDT : HasMultiDedProp C R) (hk : 0 < k)
    {A : Bundled.{w'} L.Structure} (hA : A ∈ V) : Subsingleton A := by
  refine ⟨fun a b ↦ ?_⟩
  have : Nonempty A := ⟨a⟩
  let e : Fin 2 ↪ P := finEmbP P 2
  let t₀ : L.Term P := (Δ ⟨0, hk⟩).applyBin (Term.var (e 0)) (Term.var (e 0))
  have hrefl : R ∅ t₀ := hAlg.provable_equiv_refl (Term.var (e 0)) ⟨0, hk⟩
  refine (hAlg.2 A hA a b).mp fun i j ↦ ?_
  let ψ : L.Term P := (Δ j).applyBin (Term.var (e 0)) (Term.var (e 1))
  have hstep : R (insert t₀ ∅) ψ := (hDDT ∅ t₀ ψ).mpr fun q ↦ q.elim0
  have hemp : R ∅ ψ := IsSetFmlaLogic.trans hstep fun χ hχ ↦ by
    rcases Set.mem_insert_iff.mp hχ with rfl | h0
    · exact hrefl
    · exact False.elim h0
  obtain ⟨v, hv⟩ := extend_val_comp e ![a, b]
  have hv0 : v (e 0) = a := congrFun hv 0
  have hv1 : v (e 1) = b := congrFun hv 1
  have hsem' := ((hAlg.1 ∅ ψ).mp hemp) i A hA v fun _ hmem ↦ by simp at hmem
  simpa only [ψ, Term.realize_applyUnary, Term.realize_applyBin, Term.realize_var, hv0, hv1]
    using hsem'

private lemma dedFold_deriv_of_consequence {L : Language.{u, v}} {P : Type w}
    {R : SetFmlaRelation L P} {s k : ℕ} {C : Fin s → L.Term (Fin 2)}
    (hDDT : HasMultiDedProp C R) (Δ : Fin k → L.Term (Fin 2)) {r : ℕ} (e : Fin r ↪ P)
    (Γ₀ : List (L.Term (Fin r))) (a b u v : L.Term (Fin r))
    (hDer : ∀ j : Fin k,
      R (((fun t : L.Term (Fin r) ↦ t.relabel e) '' {x | x ∈ Γ₀}) ∪
          {x | x ∈ (List.ofFn fun i : Fin k ↦
            ((Δ i).applyBin a b).relabel e)})
        (((Δ j).applyBin u v).relabel e)) :
    ∀ χ ∈ dedFold C (List.ofFn fun i : Fin k ↦ (Δ i).applyBin a b)
        (List.ofFn fun j : Fin k ↦ (Δ j).applyBin u v),
      R ((fun t : L.Term (Fin r) ↦ t.relabel e) '' {x | x ∈ Γ₀}) (χ.relabel e) := by
  let hs := List.ofFn fun i : Fin k ↦ (Δ i).applyBin a b
  let ts := List.ofFn fun j : Fin k ↦ (Δ j).applyBin u v
  intro χ hχ
  have hmem : χ.relabel e ∈ (dedFold C hs ts).map (Term.relabel e) :=
    List.mem_map.mpr ⟨χ, hχ, rfl⟩
  rw [dedFold_map_relabel] at hmem
  refine (forall_dedFold_iff hDDT (hs.map (Term.relabel e)) (ts.map (Term.relabel e))
    ((fun t ↦ t.relabel e) '' {x | x ∈ Γ₀})).mpr ?_ (χ.relabel e) hmem
  intro t ht
  rcases List.mem_map.mp ht with ⟨t', ht', rfl⟩
  rcases List.mem_ofFn.mp ht' with ⟨j, rfl⟩
  have hset : {x | x ∈ hs.map (Term.relabel e)} =
      {x | x ∈ List.ofFn fun i : Fin k ↦ ((Δ i).applyBin a b).relabel e} := by
    ext z; simp only [hs, Set.mem_ofPred_eq, List.mem_map, List.mem_ofFn]; aesop
  rw [hset]
  exact hDer j

private lemma subst_fin4_eq {L : Language.{u, v}} (h0 : 0 < 4) (h1 : 1 < 4)
    (t : L.Term (Fin 4)) :
    t.subst ![Term.var ⟨0, h0⟩, Term.var ⟨1, h1⟩, Term.var 2, Term.var 3] = t := by
  rw [show (![Term.var ⟨0, h0⟩, Term.var ⟨1, h1⟩, Term.var 2, Term.var 3] :
    Fin 4 → L.Term (Fin 4)) = Term.var from funext fun k ↦ by fin_cases k <;> rfl,
    Term.subst_var]

/-- **Blok–Pigozzi DDT ⇒ EDPC**: if a `SetFmlaLogic` `R` over an infinite variable type `P` is
algebraizable with an equational variety `V` and satisfies `HasMultiDedProp C R`, then `V` has
Equationally Definable Principal Congruences (`HasEDPC V`). -/
theorem hasEDPC_of_hasMultiDedProp {L : Language.{u, v}} {P : Type w} [Infinite P]
    {R : SetFmlaRelation L P} [IsSetFmlaLogic R] {V : Set (Bundled.{w'} L.Structure)}
    (hV : IsEquationalVariety V) {m k s : ℕ} {Δ : Fin k → L.Term (Fin 2)}
    {δ ε : Fin m → L.Term Unit} (hAlg : IsAlgebraizable R V Δ δ ε)
    {C : Fin s → L.Term (Fin 2)} (hDDT : HasMultiDedProp C R) :
    HasEDPC V := by
  obtain ⟨E, rfl⟩ := hV
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine hasEDPC_iff_exists.mpr ⟨0, Fin.elim0, Fin.elim0, fun A hA ↦ ?_⟩
    have := subsingleton_of_alg_m0 hAlg.2 hA
    exact fun a b c d ↦ ⟨fun _ i ↦ i.elim0, fun _ ↦
      Subsingleton.elim c d ▸ (Congruence.principal a b).refl c⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine hasEDPC_iff_exists.mpr ⟨0, Fin.elim0, Fin.elim0, fun A hA ↦ ?_⟩
    have := subsingleton_of_alg_k0 hAlg.2 hA
    exact fun a b c d ↦ ⟨fun _ i ↦ i.elim0, fun _ ↦
      Subsingleton.elim c d ▸ (Congruence.principal a b).refl c⟩
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · refine hasEDPC_iff_exists.mpr ⟨0, Fin.elim0, Fin.elim0, fun A hA ↦ ?_⟩
    have := subsingleton_of_multiDDT_s0 hAlg hDDT hk hA
    exact fun a b c d ↦ ⟨fun _ i ↦ i.elim0, fun _ ↦
      Subsingleton.elim c d ▸ (Congruence.principal a b).refl c⟩
  let hΔ : HasEquivCongruence R Δ := hAlg.hasEquivCongruence
  let hs4 : List (L.Term (Fin 4)) :=
    List.ofFn fun r : Fin k ↦ (Δ r).applyBin (Term.var 0) (Term.var 1)
  let ts4 : List (L.Term (Fin 4)) :=
    List.ofFn fun j : Fin k ↦ (Δ j).applyBin (Term.var 2) (Term.var 3)
  let fmls4 : List (L.Term (Fin 4)) := dedFold C hs4 ts4
  let eqPairs4 : List (L.Term (Fin 4) × L.Term (Fin 4)) :=
    fmls4.flatMap fun χ ↦ List.ofFn fun i : Fin m ↦ ((δ i).applyUnary χ, (ε i).applyUnary χ)
  let n := eqPairs4.length
  let p : Fin n → L.Term (Fin 4) := fun idx ↦ (eqPairs4[idx]).1
  let q : Fin n → L.Term (Fin 4) := fun idx ↦ (eqPairs4[idx]).2
  refine hasEDPC_iff_exists.mpr ⟨n, p, q, fun A hA a b c d ↦ ?_⟩
  let _ := A.str
  have : Nonempty A := ⟨a⟩
  have hΦ_iff : ∀ x y : A,
      (∀ idx : Fin n, (p idx).realize ![a, b, x, y] = (q idx).realize ![a, b, x, y]) ↔
      ∀ χ ∈ fmls4, ∀ i : Fin m,
        ((δ i).applyUnary χ).realize ![a, b, x, y] =
          ((ε i).applyUnary χ).realize ![a, b, x, y] := by
    intro x y
    constructor
    · intro hAll χ hχ i
      have hmem : ((δ i).applyUnary χ, (ε i).applyUnary χ) ∈ eqPairs4 :=
        List.mem_flatMap.mpr ⟨χ, hχ, List.mem_ofFn.mpr ⟨i, rfl⟩⟩
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
      have hAt := hAll ⟨idx, hidx⟩
      dsimp only [p, q] at hAt
      change (eqPairs4[idx]).1.realize ![a, b, x, y] =
        (eqPairs4[idx]).2.realize ![a, b, x, y] at hAt
      rw [hget] at hAt
      exact hAt
    · intro hAll idx
      have hmem : eqPairs4[idx.1] ∈ eqPairs4 := List.getElem_mem idx.2
      rcases List.mem_flatMap.mp hmem with ⟨χ, hχ, hPair⟩
      rcases List.mem_ofFn.mp hPair with ⟨i, hi⟩
      change (eqPairs4[idx.1]).1.realize ![a, b, x, y] = (eqPairs4[idx.1]).2.realize ![a, b, x, y]
      rw [← hi]
      exact hAll χ hχ i
  have hFmls_subst_lift : ∀ {r : ℕ} (hr0 : 0 < r) (hr1 : 1 < r) (e : Fin r ↪ P)
      (Γ₀ : List (L.Term (Fin r))) (u v : L.Term (Fin r)),
      (∀ χ ∈ fmls4.map (fun t : L.Term (Fin 4) ↦
          t.subst ![Term.var ⟨0, hr0⟩, Term.var ⟨1, hr1⟩, u, v]),
          R ((fun t : L.Term (Fin r) ↦ t.relabel e) '' {x | x ∈ Γ₀}) (χ.relabel e)) ↔
        ∀ j : Fin k, R (((fun t : L.Term (Fin r) ↦ t.relabel e) '' {x | x ∈ Γ₀}) ∪
            {x | x ∈ List.ofFn fun i : Fin k ↦
              ((Δ i).applyBin (Term.var ⟨0, hr0⟩) (Term.var ⟨1, hr1⟩)).relabel e})
          (((Δ j).applyBin u v).relabel e) := by
    intro r hr0 hr1 e Γ₀ u v
    have hEqL : (fmls4.map (fun t : L.Term (Fin 4) ↦
          t.subst ![Term.var ⟨0, hr0⟩, Term.var ⟨1, hr1⟩, u, v])) =
        dedFold C (List.ofFn fun i : Fin k ↦
            (Δ i).applyBin (Term.var ⟨0, hr0⟩) (Term.var ⟨1, hr1⟩))
          (List.ofFn fun j : Fin k ↦ (Δ j).applyBin u v) := by
      rw [show fmls4 = dedFold C hs4 ts4 from rfl, dedFold_map_subst]
      congr 1 <;> rw [List.map_ofFn] <;> congr 1 <;> funext idx <;>
        simp only [Function.comp_apply, Term.subst_applyBin, Term.subst] <;> rfl
    rw [hEqL]
    constructor
    · intro hAll j
      let hs' : List (L.Term (Fin r)) :=
        List.ofFn fun i : Fin k ↦ (Δ i).applyBin (Term.var ⟨0, hr0⟩) (Term.var ⟨1, hr1⟩)
      let ts' := List.ofFn fun j' : Fin k ↦ (Δ j').applyBin u v
      have hsub := (forall_dedFold_iff hDDT (hs'.map (Term.relabel e)) (ts'.map (Term.relabel e))
        ((fun t : L.Term (Fin r) ↦ t.relabel e) '' {x | x ∈ Γ₀})).mp fun t ht ↦ by
        rw [← dedFold_map_relabel] at ht
        rcases List.mem_map.mp ht with ⟨χ, hχ, rfl⟩
        exact hAll χ hχ
      have hmemt : ((Δ j).applyBin u v).relabel e ∈ ts'.map (Term.relabel e) :=
        List.mem_map.mpr ⟨(Δ j).applyBin u v, List.mem_ofFn.mpr ⟨j, rfl⟩, rfl⟩
      have hres := hsub _ hmemt
      have hset : {x | x ∈ hs'.map (Term.relabel e)} =
          {x | x ∈ List.ofFn fun i : Fin k ↦
            ((Δ i).applyBin (Term.var ⟨0, hr0⟩) (Term.var ⟨1, hr1⟩)).relabel e} := by
        ext z; simp only [hs', Set.mem_ofPred_eq, List.mem_map, List.mem_ofFn]; aesop
      rwa [hset] at hres
    · exact fun hDer ↦ dedFold_deriv_of_consequence hDDT Δ e Γ₀
        (Term.var ⟨0, hr0⟩) (Term.var ⟨1, hr1⟩) u v hDer
  have hΦ_subst : ∀ {r : ℕ} (hr0 : 0 < r) (hr1 : 1 < r) (u v : L.Term (Fin r)) (w : Fin r → A)
      (Γ₀ : List (L.Term (Fin r))) (hw0 : w ⟨0, hr0⟩ = a) (hw1 : w ⟨1, hr1⟩ = b)
      (hΓ₀ : ∀ t ∈ Γ₀, ∀ i : Fin m, ((δ i).applyUnary t).realize w = ((ε i).applyUnary t).realize w)
      (hDer : ∀ χ ∈ fmls4.map (fun t : L.Term (Fin 4) ↦
          t.subst ![Term.var ⟨0, hr0⟩, Term.var ⟨1, hr1⟩, u, v]),
        R ((fun t : L.Term (Fin r) ↦ t.relabel (finEmbP P r)) '' {x | x ∈ Γ₀})
          (χ.relabel (finEmbP P r))),
      ∀ χ ∈ fmls4, ∀ i : Fin m,
        ((δ i).applyUnary χ).realize ![a, b, u.realize w, v.realize w] =
          ((ε i).applyUnary χ).realize ![a, b, u.realize w, v.realize w] := by
    intro r hr0 hr1 u v w Γ₀ hw0 hw1 hΓ₀ hDer χ hχ i
    have hreal := realize_of_deriv_relabeled hAlg (finEmbP P r)
      (hDer (χ.subst ![Term.var ⟨0, hr0⟩, Term.var ⟨1, hr1⟩, u, v])
        (List.mem_map.mpr ⟨χ, hχ, rfl⟩)) hA w hΓ₀ i
    simp only [Term.realize_applyUnary, Term.realize_subst] at hreal ⊢
    have hvec : (fun x : Fin 4 ↦ (![Term.var ⟨0, hr0⟩, Term.var ⟨1, hr1⟩, u, v] x).realize w) =
        ![a, b, u.realize w, v.realize w] := by
      funext k4; fin_cases k4 <;> simp [hw0, hw1]
    rwa [hvec] at hreal
  have hΦ_ab : ∀ χ ∈ fmls4, ∀ i : Fin m,
      ((δ i).applyUnary χ).realize ![a, b, a, b] = ((ε i).applyUnary χ).realize ![a, b, a, b] := by
    refine hΦ_subst (r := 2) (by omega) (by omega)
      (Term.var 0) (Term.var 1) ![a, b] [] rfl rfl (by simp) ?_
    refine (hFmls_subst_lift (by omega) (by omega) (finEmbP P 2) []
      (Term.var 0) (Term.var 1)).mpr fun j ↦ ?_
    exact IsSetFmlaLogic.refl (Or.inr (List.mem_ofFn.mpr ⟨j, rfl⟩))
  have hΦ_refl : ∀ x : A, ∀ χ ∈ fmls4, ∀ i : Fin m,
      ((δ i).applyUnary χ).realize ![a, b, x, x] = ((ε i).applyUnary χ).realize ![a, b, x, x] := by
    intro x
    refine hΦ_subst (r := 3) (by omega) (by omega)
      (Term.var 2) (Term.var 2) ![a, b, x] [] rfl rfl (by simp) ?_
    refine (hFmls_subst_lift (by omega) (by omega) (finEmbP P 3) []
      (Term.var 2) (Term.var 2)).mpr fun j ↦ ?_
    rw [relabel_applyBin]
    exact IsSetFmlaLogic.mono (hΔ.refl _ j) (Set.empty_subset _)
  have hΦ_symm : ∀ {x y : A},
      (∀ χ ∈ fmls4, ∀ i : Fin m,
        ((δ i).applyUnary χ).realize ![a, b, x, y] = ((ε i).applyUnary χ).realize ![a, b, x, y]) →
      ∀ χ ∈ fmls4, ∀ i : Fin m,
        ((δ i).applyUnary χ).realize ![a, b, y, x] =
          ((ε i).applyUnary χ).realize ![a, b, y, x] := by
    intro x y hxy
    refine hΦ_subst (r := 4) (by omega) (by omega)
      (Term.var 3) (Term.var 2) ![a, b, x, y] fmls4 rfl rfl ?_ ?_
    · intro χ hχ i
      have := hxy χ hχ i
      simpa only [Term.realize_applyUnary] using this
    · refine (hFmls_subst_lift (by omega) (by omega) (finEmbP P 4) fmls4
        (Term.var 3) (Term.var 2)).mpr fun j ↦ ?_
      have hback := (hFmls_subst_lift (by omega) (by omega) (finEmbP P 4) fmls4
        (Term.var 2) (Term.var 3)).mp fun χ hχ ↦ by
          rcases List.mem_map.mp hχ with ⟨t, ht, rfl⟩
          rw [subst_fin4_eq]
          exact IsSetFmlaLogic.refl ⟨t, ht, rfl⟩
      rw [relabel_applyBin]
      refine IsSetFmlaLogic.trans (hΔ.symm _ _ j) fun ξ hξ ↦ ?_
      rcases mem_equivFmlSet_iff.mp hξ with ⟨j', rfl⟩
      have hj' := hback j'
      rwa [relabel_applyBin] at hj'
  have hΦ_trans : ∀ {x y z : A},
      (∀ χ ∈ fmls4, ∀ i : Fin m,
        ((δ i).applyUnary χ).realize ![a, b, x, y] = ((ε i).applyUnary χ).realize ![a, b, x, y]) →
      (∀ χ ∈ fmls4, ∀ i : Fin m,
        ((δ i).applyUnary χ).realize ![a, b, y, z] = ((ε i).applyUnary χ).realize ![a, b, y, z]) →
      ∀ χ ∈ fmls4, ∀ i : Fin m,
        ((δ i).applyUnary χ).realize ![a, b, x, z] =
          ((ε i).applyUnary χ).realize ![a, b, x, z] := by
    intro x y z hxy hyz
    let g₁ : List (L.Term (Fin 5)) :=
      fmls4.map (fun t : L.Term (Fin 4) ↦ t.subst ![Term.var 0, Term.var 1, Term.var 2, Term.var 3])
    let g₂ : List (L.Term (Fin 5)) :=
      fmls4.map (fun t : L.Term (Fin 4) ↦ t.subst ![Term.var 0, Term.var 1, Term.var 3, Term.var 4])
    refine hΦ_subst (r := 5) (by omega) (by omega)
      (Term.var 2) (Term.var 4) ![a, b, x, y, z] (g₁ ++ g₂) rfl rfl ?_ ?_
    · intro t ht i
      simp only [g₁, g₂, List.mem_append, List.mem_map] at ht
      rcases ht with ⟨χ, hχ, rfl⟩ | ⟨χ, hχ, rfl⟩
      · have h1 := hxy χ hχ i
        simp only [Term.realize_applyUnary, Term.realize_subst] at h1 ⊢
        rwa [show (fun k4 : Fin 4 ↦ (![Term.var 0, Term.var 1, Term.var 2, Term.var 3] k4).realize
          ![a, b, x, y, z]) = ![a, b, x, y] from funext fun k4 ↦ by fin_cases k4 <;> rfl]
      · have h2 := hyz χ hχ i
        simp only [Term.realize_applyUnary, Term.realize_subst] at h2 ⊢
        rwa [show (fun k4 : Fin 4 ↦ (![Term.var 0, Term.var 1, Term.var 3, Term.var 4] k4).realize
          ![a, b, x, y, z]) = ![a, b, y, z] from funext fun k4 ↦ by fin_cases k4 <;> rfl]
    · refine (hFmls_subst_lift (by omega) (by omega) (finEmbP P 5) (g₁ ++ g₂)
        (Term.var 2) (Term.var 4)).mpr fun j ↦ ?_
      have hb₁ := (hFmls_subst_lift (by omega) (by omega) (finEmbP P 5) (g₁ ++ g₂)
        (Term.var 2) (Term.var 3)).mp
        fun χ hχ ↦ IsSetFmlaLogic.refl ⟨χ, List.mem_append.mpr (Or.inl hχ), rfl⟩
      have hb₂ := (hFmls_subst_lift (by omega) (by omega) (finEmbP P 5) (g₁ ++ g₂)
        (Term.var 3) (Term.var 4)).mp
        fun χ hχ ↦ IsSetFmlaLogic.refl ⟨χ, List.mem_append.mpr (Or.inr hχ), rfl⟩
      rw [relabel_applyBin]
      refine IsSetFmlaLogic.trans
        (hΔ.trans _ ((Term.var (3 : Fin 5)).relabel (finEmbP P 5)) _ j) fun ξ hξ ↦ ?_
      rcases hξ with ⟨j', rfl⟩ | ⟨j', rfl⟩
      · have hj' := hb₁ j'; rwa [relabel_applyBin] at hj'
      · have hj' := hb₂ j'; rwa [relabel_applyBin] at hj'
  have hΦ_func : ∀ {ar : ℕ} (f : L.Functions ar) {xs ys : Fin ar → A},
      (∀ q' : Fin ar, ∀ χ ∈ fmls4, ∀ i : Fin m,
        ((δ i).applyUnary χ).realize ![a, b, xs q', ys q'] =
          ((ε i).applyUnary χ).realize ![a, b, xs q', ys q']) →
      ∀ χ ∈ fmls4, ∀ i : Fin m,
        ((δ i).applyUnary χ).realize ![a, b, Structure.funMap f xs, Structure.funMap f ys] =
          ((ε i).applyUnary χ).realize ![a, b, Structure.funMap f xs, Structure.funMap f ys] := by
    intro ar f xs ys hargs
    let r := 2 + 2 * ar
    let w : Fin r → A := fun idx ↦
      if h0 : idx.1 = 0 then a
      else if h1 : idx.1 = 1 then b
      else if h2 : idx.1 < 2 + ar then xs ⟨idx.1 - 2, by omega⟩
      else ys ⟨idx.1 - (2 + ar), by omega⟩
    have hw0 : w ⟨0, by omega⟩ = a := rfl
    have hw1 : w ⟨1, by omega⟩ = b := rfl
    let vx : Fin ar → L.Term (Fin r) := fun idx ↦ Term.var ⟨2 + idx.1, by omega⟩
    let vy : Fin ar → L.Term (Fin r) := fun idx ↦ Term.var ⟨2 + ar + idx.1, by omega⟩
    have hwx : ∀ idx : Fin ar, (vx idx).realize w = xs idx := fun idx ↦ by
      have hne1 : 2 + idx.1 ≠ 1 := by omega
      simp [vx, w, hne1, idx.2]
    have hwy : ∀ idx : Fin ar, (vy idx).realize w = ys idx := fun idx ↦ by
      have hne1 : 2 + ar + idx.1 ≠ 1 := by omega
      have hnot : ¬ (2 + ar + idx.1 < 2 + ar) := by omega
      simp [vy, w, hne1, hnot]
    let gi : Fin ar → List (L.Term (Fin r)) := fun idx ↦
      fmls4.map (fun t : L.Term (Fin 4) ↦
        t.subst ![Term.var ⟨0, by omega⟩, Term.var ⟨1, by omega⟩, vx idx, vy idx])
    let Γ₀ : List (L.Term (Fin r)) := (List.ofFn gi).flatten
    have hreal_fx : (Term.func f vx).realize w = Structure.funMap f xs := by
      simp [Term.realize_func, hwx]
    have hreal_fy : (Term.func f vy).realize w = Structure.funMap f ys := by
      simp [Term.realize_func, hwy]
    rw [← hreal_fx, ← hreal_fy]
    refine hΦ_subst (by omega) (by omega) (Term.func f vx) (Term.func f vy) w Γ₀ hw0 hw1 ?_ ?_
    · intro t ht i
      rcases List.mem_flatten.mp ht with ⟨l, hl, htl⟩
      rcases List.mem_ofFn.mp hl with ⟨idx, rfl⟩
      rcases List.mem_map.mp htl with ⟨χ, hχ, rfl⟩
      have hq := hargs idx χ hχ i
      simp only [Term.realize_applyUnary, Term.realize_subst] at hq ⊢
      have hvec : (fun k4 : Fin 4 ↦ (![Term.var ⟨0, by omega⟩, Term.var ⟨1, by omega⟩,
          vx idx, vy idx] k4).realize w) = ![a, b, xs idx, ys idx] := by
        funext k4
        fin_cases k4
        · exact hw0
        · exact hw1
        · exact hwx idx
        · exact hwy idx
      rwa [hvec]
    · refine (hFmls_subst_lift (by omega) (by omega) (finEmbP P r) Γ₀
        (Term.func f vx) (Term.func f vy)).mpr fun j ↦ ?_
      rw [relabel_applyBin, relabel_func_eq, relabel_func_eq]
      refine IsSetFmlaLogic.trans
        (hΔ.func f (fun q ↦ (vx q).relabel (finEmbP P r))
          (fun q ↦ (vy q).relabel (finEmbP P r)) j)
        fun ξ hξ ↦ ?_
      simp only [Set.mem_iUnion, mem_equivFmlSet_iff] at hξ
      rcases hξ with ⟨idx, j', rfl⟩
      have hbi := (hFmls_subst_lift (by omega) (by omega) (finEmbP P r) Γ₀
        (vx idx) (vy idx)).mp fun χ hχ ↦
        IsSetFmlaLogic.refl ⟨χ, List.mem_flatten.mpr ⟨gi idx, List.mem_ofFn.mpr ⟨idx, rfl⟩, hχ⟩,
          rfl⟩
      have hj' := hbi j'
      rwa [relabel_applyBin] at hj'
  constructor
  · intro hcon
    let Φ : L.Congruence A :=
      { r := fun x y ↦ ∀ χ ∈ fmls4, ∀ i : Fin m,
          ((δ i).applyUnary χ).realize ![a, b, x, y] =
            ((ε i).applyUnary χ).realize ![a, b, x, y]
        iseqv := ⟨hΦ_refl, @hΦ_symm, @hΦ_trans⟩
        fun_equiv' := fun {_} f {_ _} h ↦ hΦ_func f h }
    exact (hΦ_iff c d).mpr ((Congruence.principal_le_iff (c := Φ)).mpr hΦ_ab hcon)
  · intro hAll
    let θ := Congruence.principal (L := L) a b
    let Q := Bundled.of (c := L.Structure) θ.Quotient
    let π := θ.quotMk
    have hQ : Q ∈ modelsFinEquations.{u, v, w'} E := by
      rw [← classH_modelsFinEquations E]
      exact ⟨A, hA, π, θ.quotMk_surjective⟩
    have : Nonempty Q := ⟨π a⟩
    let wQ : Fin 4 → Q := ![π a, π b, π c, π d]
    have hπvec : (π ∘ ![a, b, c, d] : Fin 4 → Q) = wQ := by
      funext k4; fin_cases k4 <;> rfl
    have hπab : π a = π b := θ.quotMk_eq_iff.mpr (Congruence.self_principal a b)
    have hΓQ : ∀ t ∈ hs4 ++ fmls4, ∀ i : Fin m,
        ((δ i).applyUnary t).realize wQ = ((ε i).applyUnary t).realize wQ := by
      intro t ht i
      rcases List.mem_append.mp ht with ht_hs | ht_fmls
      · rcases List.mem_ofFn.mp ht_hs with ⟨j', rfl⟩
        simp only [Term.realize_applyUnary, Term.realize_applyBin, Term.realize_var, wQ]
        change (δ i).realize (fun _ ↦ (Δ j').realize ![π a, π b]) =
          (ε i).realize (fun _ ↦ (Δ j').realize ![π a, π b])
        rw [hπab]
        exact (hAlg.2 Q hQ (π b) (π b)).mpr rfl i j'
      · have hc := (hΦ_iff c d).mp hAll t ht_fmls i
        simp only [Term.realize_applyUnary] at hc ⊢
        rw [← hπvec, HomClass.realize_term π]
        have hcomp : ∀ u : A, (fun _ : Unit ↦ π u) = π ∘ fun _ ↦ u := fun _ ↦ rfl
        simp only [hcomp, HomClass.realize_term]
        exact congrArg π hc
    have hFin : ∀ j : Fin k,
        R ((fun t : L.Term (Fin 4) ↦ t.relabel (finEmbP P 4)) '' {x | x ∈ hs4 ++ fmls4})
          (((Δ j).applyBin (Term.var 2) (Term.var 3)).relabel (finEmbP P 4)) := by
      intro j
      have hback := (hFmls_subst_lift (by omega) (by omega) (finEmbP P 4) (hs4 ++ fmls4)
        (Term.var 2) (Term.var 3)).mp fun χ hχ ↦ IsSetFmlaLogic.refl ⟨χ, List.mem_append.mpr
          (Or.inr (by rcases List.mem_map.mp hχ with ⟨t, ht, rfl⟩; rwa [subst_fin4_eq])), rfl⟩
      refine IsSetFmlaLogic.trans (hback j) fun ξ hξ ↦ ?_
      rcases hξ with hL | hR
      · exact IsSetFmlaLogic.refl hL
      · rcases List.mem_ofFn.mp hR with ⟨j', rfl⟩
        exact IsSetFmlaLogic.refl ⟨(Δ j').applyBin (Term.var 0) (Term.var 1),
          List.mem_append.mpr (Or.inl (List.mem_ofFn.mpr ⟨j', rfl⟩)), rfl⟩
    have hΔQ : ∀ (i : Fin m) (j : Fin k),
        (δ i).realize (fun _ ↦ (Δ j).realize ![π c, π d]) =
          (ε i).realize (fun _ ↦ (Δ j).realize ![π c, π d]) := by
      intro i j
      have hr := realize_of_deriv_relabeled hAlg (finEmbP P 4) (hFin j) hQ wQ hΓQ i
      have hcd : ![wQ 2, wQ 3] = ![π c, π d] := funext fun q ↦ by fin_cases q <;> rfl
      simpa only [Term.realize_applyUnary, Term.realize_applyBin, Term.realize_var, hcd] using hr
    exact θ.quotMk_eq_iff.mp ((hAlg.2 Q hQ (π c) (π d)).mp hΔQ)

private def edpcStepPair {L : Language.{u, v}} {α : Type*} {n : ℕ}
    (p q : Fin n → L.Term (Fin 4)) (ab cd : L.Term α × L.Term α) :
    List (L.Term α × L.Term α) :=
  List.ofFn fun l : Fin n ↦
    ((p l).subst ![ab.1, ab.2, cd.1, cd.2], (q l).subst ![ab.1, ab.2, cd.1, cd.2])

private def edpcFold {L : Language.{u, v}} {α : Type*} {n : ℕ}
    (p q : Fin n → L.Term (Fin 4)) (ps ts : List (L.Term α × L.Term α)) :
    List (L.Term α × L.Term α) :=
  ps.foldr (fun ab acc ↦ acc.flatMap (edpcStepPair p q ab)) ts

private def foldrPrincipal {L : Language.{u, v}} {A : Type w'} [L.Structure A]
    (ps : List (A × A)) : L.Congruence A :=
  ps.foldr (fun ab acc ↦ Congruence.principal ab.1 ab.2 ⊔ acc) ⊥

private lemma foldrPrincipal_eq_bot_of_eq {L : Language.{u, v}} {A : Type w'} [L.Structure A] :
    ∀ {ps : List (A × A)}, (∀ ab ∈ ps, ab.1 = ab.2) → foldrPrincipal (L := L) ps = ⊥
  | [], _ => rfl
  | ab :: ps, h => by
    have h1 : ab.1 = ab.2 := h ab List.mem_cons_self
    have h2 : foldrPrincipal (L := L) ps = ⊥ :=
      foldrPrincipal_eq_bot_of_eq fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    simp only [foldrPrincipal, List.foldr_cons, h1, Congruence.principal_self, bot_sup_eq]
    exact h2

private lemma foldr_congruence_map {L : Language.{u, v}} {A B : Type*}
    [L.Structure A] [L.Structure B] (φ : A →[L] B) :
    ∀ ps : List (A × A),
      (foldrPrincipal (L := L) ps).map φ =
        foldrPrincipal (L := L) (ps.map fun ab ↦ (φ ab.1, φ ab.2))
  | [] => Congruence.map_bot φ
  | ab :: ps => by
    simp only [foldrPrincipal, List.foldr_cons, List.map_cons, Congruence.map_sup,
      Congruence.map_principal]
    exact congrArg _ (foldr_congruence_map φ ps)

private lemma mem_foldr_principal_quot {L : Language.{u, v}} {A : Type w'} [L.Structure A]
    (a b : A) (θ' : L.Congruence A) (x y : A) :
    (Congruence.principal (L := L) a b ⊔ θ') x y ↔
      (θ'.map (Congruence.principal (L := L) a b).quotMk)
        ((Congruence.principal (L := L) a b).quotMk x)
        ((Congruence.principal (L := L) a b).quotMk y) := by
  let θ₀ := Congruence.principal (L := L) a b
  let π := θ₀.quotMk
  have hker : Congruence.ker π ≤ θ₀ ⊔ θ' := (θ₀.ker_quotMk).symm ▸ le_sup_left
  have hcomap : Congruence.comap π ((θ₀ ⊔ θ').map π) = θ₀ ⊔ θ' :=
    Congruence.comap_map_of_surjective_of_ker_le θ₀.quotMk_surjective hker
  have hmap0 : θ₀.map π = ⊥ :=
    le_bot_iff.mp (Congruence.map_le_iff.mpr fun x y h ↦ (θ₀.quotMk_eq_iff (x := x) (y := y)).mpr h)
  have hmap : (θ₀ ⊔ θ').map π = θ'.map π := by
    rw [Congruence.map_sup, hmap0, bot_sup_eq]
  rw [← hmap]
  exact iff_of_eq (congrArg (fun c : L.Congruence A ↦ c x y) hcomap.symm)

private lemma edpcPairs_iff_mem_foldr {L : Language.{u, v}} {α : Type*}
    {V : Set (Bundled.{w'} L.Structure)} (hH : classH V ⊆ V) {n : ℕ}
    {p q : Fin n → L.Term (Fin 4)} (hEDPC : DefinesPrincipalCongruences V p q) :
    ∀ (ps : List (L.Term α × L.Term α)) (A : Bundled.{w'} L.Structure) (_ : A ∈ V)
      (v : α → A) (ts : List (L.Term α × L.Term α)),
      (∀ e ∈ ts, foldrPrincipal (L := L) (ps.map fun ab ↦ (ab.1.realize v, ab.2.realize v))
        (e.1.realize v) (e.2.realize v)) ↔
      ∀ e ∈ edpcFold p q ps ts, e.1.realize v = e.2.realize v
  | [], A, _, v, ts => by
    simp only [List.map_nil, foldrPrincipal, List.foldr_nil, Congruence.bot_rel, edpcFold,
      List.foldr_nil]
  | ab :: ps, A, hA, v, ts => by
    let _ := A.str
    let θ₀ := Congruence.principal (L := L) (ab.1.realize v) (ab.2.realize v)
    let Q := Bundled.of (c := L.Structure) θ₀.Quotient
    let π := θ₀.quotMk
    have hQ : Q ∈ V := hH ⟨A, hA, π, θ₀.quotMk_surjective⟩
    have ih := edpcPairs_iff_mem_foldr hH hEDPC ps Q hQ (π ∘ v) ts
    have hmap : (foldrPrincipal (L := L) (ps.map fun r ↦ (r.1.realize v, r.2.realize v))).map π =
        foldrPrincipal (L := L) (ps.map fun r ↦ (r.1.realize (π ∘ v), r.2.realize (π ∘ v))) := by
      rw [foldr_congruence_map, List.map_map]
      exact congrArg (fun fn ↦ foldrPrincipal (L := L) (ps.map fn))
        (funext fun r ↦ Prod.ext (HomClass.realize_term π).symm (HomClass.realize_term π).symm)
    constructor
    · intro hAll e he
      rcases List.mem_flatMap.mp he with ⟨cd, hcd, hePair⟩
      rcases List.mem_ofFn.mp hePair with ⟨l, rfl⟩
      have hEqQ : cd.1.realize (π ∘ v) = cd.2.realize (π ∘ v) := by
        refine ih.mp (fun t ht ↦ ?_) cd hcd
        rw [HomClass.realize_term π, HomClass.realize_term π, ← hmap]
        exact (mem_foldr_principal_quot _ _ _ _ _).mp (hAll t ht)
      have hθ : θ₀ (cd.1.realize v) (cd.2.realize v) := by
        rw [← θ₀.quotMk_eq_iff, ← HomClass.realize_term π, ← HomClass.realize_term π]
        exact hEqQ
      have hres := (hEDPC A hA (ab.1.realize v) (ab.2.realize v)
        (cd.1.realize v) (cd.2.realize v)).mp hθ l
      simpa only [Term.realize_subst, show (fun k4 : Fin 4 ↦ (![ab.1, ab.2, cd.1, cd.2] k4).realize
        v) = ![ab.1.realize v, ab.2.realize v, cd.1.realize v, cd.2.realize v] from
          funext fun k4 ↦ by fin_cases k4 <;> rfl] using hres
    · intro hAll e he
      refine (mem_foldr_principal_quot _ _ _ _ _).mpr ?_
      change (Congruence.map π (foldrPrincipal (L := L)
        (ps.map fun r ↦ (r.1.realize v, r.2.realize v)))) (π (e.1.realize v)) (π (e.2.realize v))
      rw [hmap, ← HomClass.realize_term π, ← HomClass.realize_term π]
      refine ih.mpr (fun cd hcd ↦ ?_) e he
      rw [HomClass.realize_term π, HomClass.realize_term π, θ₀.quotMk_eq_iff]
      refine (hEDPC A hA _ _ _ _).mpr fun l ↦ ?_
      have hpair := hAll _ (List.mem_flatMap.mpr ⟨cd, hcd, List.mem_ofFn.mpr ⟨l, rfl⟩⟩)
      simpa only [Term.realize_subst, show (fun k4 : Fin 4 ↦ (![ab.1, ab.2, cd.1, cd.2] k4).realize
        v) = ![ab.1.realize v, ab.2.realize v, cd.1.realize v, cd.2.realize v] from
          funext fun k4 ↦ by fin_cases k4 <;> rfl] using hpair

private lemma edpcFold_nonempty {L : Language.{u, v}} {α : Type*} {n : ℕ} (hn : 0 < n)
    {p q : Fin n → L.Term (Fin 4)} :
    ∀ (ps ts : List (L.Term α × L.Term α)), ts ≠ [] → edpcFold p q ps ts ≠ []
  | [], _, hts => hts
  | ab :: ps, ts, hts => by
    have ih := edpcFold_nonempty hn (p := p) (q := q) ps ts hts
    simp only [edpcFold, List.foldr_cons, ne_eq, List.flatMap_eq_nil_iff, not_forall]
    obtain ⟨cd, hcd⟩ := List.exists_mem_of_ne_nil _ ih
    refine ⟨cd, hcd, ?_⟩
    intro hemp
    have hlen : (edpcStepPair p q ab cd).length = 0 := by rw [hemp]; rfl
    simp only [edpcStepPair, List.length_ofFn] at hlen
    omega

/-- **Blok–Pigozzi EDPC ⇒ DDT**: if `R` is algebraizable with an equational variety `V` and
`HasEDPC V`, then `R` admits a nonempty finite schema family `C : Fin s → L.Term (Fin 2)` (`0 < s`)
satisfying the multi-formula Deduction–Detachment Property `HasMultiDedProp C R`. -/
theorem hasMultiDedProp_of_hasEDPC {L : Language.{u, v}} {P : Type w}
    {R : SetFmlaRelation L P} {V : Set (Bundled.{w'} L.Structure)}
    (hV : IsEquationalVariety V) {m k : ℕ} {Δ : Fin k → L.Term (Fin 2)}
    {δ ε : Fin m → L.Term Unit} (hAlg : IsAlgebraizable R V Δ δ ε) (hEDPC : HasEDPC V) :
    ∃ (s : ℕ) (_ : 0 < s) (C : Fin s → L.Term (Fin 2)), HasMultiDedProp C R := by
  obtain ⟨E, rfl⟩ := hV
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨1, Nat.one_pos, fun _ ↦ Term.var 1, fun Γ φ ψ ↦ ?_⟩
    have htriv : ∀ (Γ' : Set (L.Term P)) (χ : L.Term P), R Γ' χ :=
      fun Γ' χ ↦ (hAlg.1 Γ' χ).mpr fun i ↦ i.elim0
    exact ⟨fun _ _ ↦ htriv _ _, fun _ ↦ htriv _ _⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, Nat.one_pos, fun _ ↦ Term.var 1, fun Γ φ ψ ↦ ?_⟩
    have htriv : ∀ (Γ' : Set (L.Term P)) (χ : L.Term P), R Γ' χ := fun Γ' χ ↦
      (hAlg.1 Γ' χ).mpr fun i A hA v _ ↦
        (subsingleton_of_alg_k0 hAlg.2 hA).elim _ _
    exact ⟨fun _ _ ↦ htriv _ _, fun _ ↦ htriv _ _⟩
  rcases hEDPC with ⟨n, hn, p, q, hpq⟩
  let ps2 : List (L.Term (Fin 2) × L.Term (Fin 2)) :=
    List.ofFn fun i : Fin m ↦ ((δ i).applyUnary (Term.var 0), (ε i).applyUnary (Term.var 0))
  let ts2 : List (L.Term (Fin 2) × L.Term (Fin 2)) :=
    List.ofFn fun t : Fin m ↦ ((δ t).applyUnary (Term.var 1), (ε t).applyUnary (Term.var 1))
  let pairs2 := edpcFold p q ps2 ts2
  let cList : List (L.Term (Fin 2)) :=
    pairs2.flatMap fun e ↦ List.ofFn fun j : Fin k ↦ (Δ j).applyBin e.1 e.2
  have hts_ne : ts2 ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [ts2, List.length_ofFn, List.length_nil] at this
    omega
  have hpairs_ne : pairs2 ≠ [] := edpcFold_nonempty hn ps2 ts2 hts_ne
  have hc_ne : cList ≠ [] := by
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hpairs_ne
    intro h
    have hm1 := (List.flatMap_eq_nil_iff.mp h) e he
    have := congrArg List.length hm1
    simp only [List.length_ofFn, List.length_nil] at this
    omega
  have hs_pos : 0 < cList.length := List.length_pos_of_ne_nil hc_ne
  let C : Fin cList.length → L.Term (Fin 2) := fun idx ↦ cList[idx]
  refine ⟨cList.length, hs_pos, C, fun Γ φ ψ ↦ ?_⟩
  have hR_pairs : (∀ idx : Fin cList.length, R Γ ((C idx).applyBin φ ψ)) ↔
      ∀ e ∈ pairs2, EqSemantic (modelsFinEquations E) (defEqsOfSet δ ε Γ)
        (e.1.applyBin φ ψ, e.2.applyBin φ ψ) := by
    constructor
    · intro hAll e he A hA v hv
      refine (hAlg.2 A hA ((e.1.applyBin φ ψ).realize v) ((e.2.applyBin φ ψ).realize v)).mp
        fun i j ↦ ?_
      have hmem : (Δ j).applyBin e.1 e.2 ∈ cList :=
        List.mem_flatMap.mpr ⟨e, he, List.mem_ofFn.mpr ⟨j, rfl⟩⟩
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
      have hRj := hAll ⟨idx, hidx⟩
      change R Γ (cList[idx].applyBin φ ψ) at hRj
      rw [hget, show ((Δ j).applyBin e.1 e.2).applyBin φ ψ =
        (Δ j).applyBin (e.1.applyBin φ ψ) (e.2.applyBin φ ψ) from by
          simp only [Term.applyBin_def, Term.subst_subst]
          congr 1; funext x; fin_cases x <;> rfl] at hRj
      have hsem := ((hAlg.1 _ _).mp hRj) i A hA v hv
      simpa only [Term.realize_applyUnary, Term.realize_applyBin] using hsem
    · intro hAll idx
      have hmem : cList[idx.1] ∈ cList := List.getElem_mem idx.2
      rcases List.mem_flatMap.mp hmem with ⟨e, he, hj⟩
      rcases List.mem_ofFn.mp hj with ⟨j, hj'⟩
      change R Γ (cList[idx.1].applyBin φ ψ)
      rw [← hj', show ((Δ j).applyBin e.1 e.2).applyBin φ ψ =
        (Δ j).applyBin (e.1.applyBin φ ψ) (e.2.applyBin φ ψ) from by
          simp only [Term.applyBin_def, Term.subst_subst]
          congr 1; funext x; fin_cases x <;> rfl]
      refine (hAlg.1 _ _).mpr fun i A hA v hv ↦ ?_
      have hAll' := hAll e he A hA v hv
      simp only [Term.realize_applyUnary, Term.realize_applyBin] at hAll' ⊢
      rw [hAll']
      exact (hAlg.2 A hA _ _).mpr rfl i j
  have hPairs_cong : (∀ e ∈ pairs2, EqSemantic (modelsFinEquations E) (defEqsOfSet δ ε Γ)
        (e.1.applyBin φ ψ, e.2.applyBin φ ψ)) ↔
      ∀ (A : Bundled.{w'} L.Structure) (hA : A ∈ modelsFinEquations E) (v : P → A),
        (∀ eq ∈ defEqsOfSet δ ε Γ, eq.1.realize v = eq.2.realize v) →
        ∀ t : Fin m, foldrPrincipal (L := L) (ps2.map fun ab ↦
            (ab.1.realize ![φ.realize v, ψ.realize v], ab.2.realize ![φ.realize v, ψ.realize v]))
          (((δ t).applyUnary ψ).realize v) (((ε t).applyUnary ψ).realize v) := by
    have hH : classH (modelsFinEquations.{u, v, w'} E) ⊆ modelsFinEquations.{u, v, w'} E :=
      (classH_modelsFinEquations E).subset
    constructor
    · intro hAll A hA v hv t
      let _ := A.str
      have hres := (edpcPairs_iff_mem_foldr hH hpq ps2 A hA ![φ.realize v, ψ.realize v] ts2).mpr
        (fun e he ↦ by simpa only [Term.realize_applyBin] using hAll e he A hA v hv)
        ((δ t).applyUnary (Term.var 1), (ε t).applyUnary (Term.var 1))
        (List.mem_ofFn.mpr ⟨t, rfl⟩)
      simpa only [Term.realize_applyUnary, Term.realize_var, Matrix.cons_val_one,
        Matrix.cons_val_zero] using hres
    · intro hAll e he A hA v hv
      let _ := A.str
      have hBack := (edpcPairs_iff_mem_foldr hH hpq ps2 A hA ![φ.realize v, ψ.realize v] ts2).mp
        fun cd hcd ↦ ?_
      · simpa only [Term.realize_applyBin] using hBack e he
      · rcases List.mem_ofFn.mp hcd with ⟨t, rfl⟩
        simpa only [Term.realize_applyUnary, Term.realize_var, Matrix.cons_val_one,
          Matrix.cons_val_zero] using hAll A hA v hv t
  rw [hR_pairs, hPairs_cong, hAlg.1]
  constructor
  · intro hAll A hA v hv t
    let _ := A.str
    let psA := ps2.map fun ab ↦
      (ab.1.realize ![φ.realize v, ψ.realize v], ab.2.realize ![φ.realize v, ψ.realize v])
    let θ := foldrPrincipal (L := L) psA
    let Q := Bundled.of (c := L.Structure) θ.Quotient
    let π := θ.quotMk
    have hQ : Q ∈ modelsFinEquations.{u, v, w'} E := by
      rw [← classH_modelsFinEquations E]
      exact ⟨A, hA, π, θ.quotMk_surjective⟩
    have hvQ : ∀ eq ∈ defEqsOfSet δ ε (insert φ Γ),
        eq.1.realize (π ∘ v) = eq.2.realize (π ∘ v) := by
      intro eq heq
      rw [defEqsOfSet_insert] at heq
      rcases heq with hφ | hΓ
      · rcases mem_defEqSet_iff.mp hφ with ⟨i, rfl⟩
        rw [HomClass.realize_term π, HomClass.realize_term π, θ.quotMk_eq_iff]
        have hmem_ps : (((δ i).applyUnary φ).realize v, ((ε i).applyUnary φ).realize v) ∈ psA :=
          List.mem_map.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, by simp⟩
        have hle : ∀ (ls : List (A × A)) {p : A × A}, p ∈ ls →
            Congruence.principal (L := L) p.1 p.2 ≤ foldrPrincipal (L := L) ls := by
          intro ls
          induction ls with
          | nil => simp
          | cons hd tl ih =>
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hp
            · exact le_sup_left
            · exact (ih hp).trans le_sup_right
        exact hle psA hmem_ps (Congruence.self_principal _ _)
      · rw [HomClass.realize_term π, HomClass.realize_term π]
        exact congrArg π (hv eq hΓ)
    have hres := hAll t Q hQ (π ∘ v) hvQ
    rw [HomClass.realize_term π, HomClass.realize_term π, θ.quotMk_eq_iff] at hres
    exact hres
  · intro hAll t A hA v hv
    let _ := A.str
    have hvΓ : ∀ eq ∈ defEqsOfSet δ ε Γ, eq.1.realize v = eq.2.realize v := fun eq heq ↦
      hv eq (defEqsOfSet_mono δ ε (Set.subset_insert _ _) heq)
    have hcon := hAll A hA v hvΓ t
    have hbot : foldrPrincipal (L := L) (ps2.map fun ab ↦
        (ab.1.realize ![φ.realize v, ψ.realize v], ab.2.realize ![φ.realize v, ψ.realize v])) =
        ⊥ := by
      refine foldrPrincipal_eq_bot_of_eq fun p hp ↦ ?_
      rcases List.mem_map.mp hp with ⟨ab, hab, rfl⟩
      rcases List.mem_ofFn.mp hab with ⟨i, rfl⟩
      simpa only [Term.realize_applyUnary, Term.realize_var, Matrix.cons_val_zero] using
        hv _ (mem_defEqsOfSet_iff.mpr ⟨φ, Set.mem_insert _ _, i, rfl⟩)
    rw [hbot] at hcon
    exact hcon

/-- **Blok–Pigozzi DDT ↔ EDPC Characterization**: when `R : SetFmlaRelation L P` over an infinite
variable type `P` is a `SetFmlaLogic` algebraizable with an equational variety `V`, `V` has EDPC
if and only if `R` satisfies `HasMultiDedProp` for some finite family `C : Fin s → L.Term (Fin 2)`
(`0 < s`). -/
theorem hasEDPC_iff_exists_hasMultiDedProp {L : Language.{u, v}} {P : Type w} [Infinite P]
    {R : SetFmlaRelation L P} [IsSetFmlaLogic R] {V : Set (Bundled.{w'} L.Structure)}
    (hV : IsEquationalVariety V) {m k : ℕ} {Δ : Fin k → L.Term (Fin 2)}
    {δ ε : Fin m → L.Term Unit} (hAlg : IsAlgebraizable R V Δ δ ε) :
    HasEDPC V ↔ ∃ (s : ℕ) (_ : 0 < s) (C : Fin s → L.Term (Fin 2)), HasMultiDedProp C R :=
  ⟨fun hEDPC ↦ hasMultiDedProp_of_hasEDPC hV hAlg hEDPC,
   fun ⟨_, _, _, hDDT⟩ ↦ hasEDPC_of_hasMultiDedProp hV hAlg hDDT⟩

end DDTEquivEDPC

end AlgebraicLogic
