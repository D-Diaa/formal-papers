module

public import PaperLib.ModelTheory.SequentialTheory.KripkePlatekR
public import PaperLib.ModelTheory.SequentialTheory.HierarchyCoding

import TauCeti.ModelTheory.Semantics

/-!
# Tuple Coding, Environments, and Bounded Syntax-Code Predicates in $\mathsf{KP}$

This module builds bounded tuple coding, environment manipulation, and bounded syntax-code
predicates inside models of `FirstOrder.SetTheory.kripkePlatekTheory`:

1. **Tuple coding and bounded $n$-tuple quantifiers**: `isTripleFormula`, `isQuadFormula`,
   `hasQuadPairFormula`, `isExtendEnvFormula`, `encodeTuple`, `bdExLeOrd`, `forallQuadMem`, and
   `existsQuadMem` (all `IsLevyDelta0`).
2. **Bounded finite-ordinal arithmetic and syntax-code predicates**: `inSetAddFormula`,
   `inSetMulFormula`, `inSetPairFormula`, `isNatConst`, `inSetConsFormula`, `isVarCodeFormula`,
   `isEqCodeFormula`, `isMemCodeFormula`, `isImpCodeFormula`, `isBdAllCodeFormula`, and
   `isAllCodeFormula` (all `IsLevyDelta0`).

Internal set satisfaction and $\Sigma_n^{\mathrm{Levy}}$ partial truth predicates are built on top
of this module in `PaperLib.ModelTheory.SequentialTheory.KripkePlatekSat`.

## Main declarations

- `FirstOrder.SetTheory.isQuadFormula`, `FirstOrder.SetTheory.hasQuadPairFormula`,
  `FirstOrder.SetTheory.isExtendEnvFormula`, `FirstOrder.SetTheory.encodeTuple`,
  `FirstOrder.SetTheory.forallQuadMem`, `FirstOrder.SetTheory.existsQuadMem`: bounded tuple and
  environment coding in $\mathsf{KP}$.
- `FirstOrder.SetTheory.arithTableCovers`, `FirstOrder.SetTheory.exists_arithTableSet`,
  `FirstOrder.SetTheory.isEqCodeFormula`, `FirstOrder.SetTheory.isMemCodeFormula`,
  `FirstOrder.SetTheory.isImpCodeFormula`, `FirstOrder.SetTheory.isBdAllCodeFormula`,
  `FirstOrder.SetTheory.isAllCodeFormula`: $\Delta_0^{\mathrm{Levy}}$ syntax-code predicates.
-/

@[expose] public section

namespace FirstOrder.SetTheory

open FirstOrder FirstOrder.Language BoundedFormula

section SatHelpers

private abbrev memM {M : Type*} [Language.setTheory.Structure M] (x y : M) : Prop :=
  Structure.RelMap Language.setTheory.memSymb ![x, y]

private lemma fin_snoc_eq_ite {n : ℕ} {α : Type*} (xs : Fin n → α) (a : α) (i : Fin (n + 1)) :
    Fin.snoc (α := fun _ ↦ α) xs a i = if h : i.1 < n then xs ⟨i.1, h⟩ else a :=
  Fin.lastCases (by simp) (fun j ↦ by simp [Fin.snoc_castSucc, j.isLt]) i

private lemma vec_mk_zero {α : Type*} {n : ℕ} (a : α) (v : Fin n → α) (h : 0 < n + 1) :
    Matrix.vecCons a v ⟨0, h⟩ = a := rfl

private lemma vec_mk_succ {α : Type*} {n : ℕ} (a : α) (v : Fin n → α) {i : ℕ}
    (h : i + 1 < n + 1) : Matrix.vecCons a v ⟨i + 1, h⟩ = v ⟨i, Nat.lt_of_succ_lt_succ h⟩ := rfl

private lemma fin_snoc_single {α : Type*} (a b : α) : Fin.snoc ![a] b = ![a, b] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_pair {α : Type*} (a b c : α) : Fin.snoc ![a, b] c = ![a, b, c] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_triple {α : Type*} (a b c d : α) :
    Fin.snoc ![a, b, c] d = ![a, b, c, d] := by ext i; fin_cases i <;> rfl

private lemma fin_snoc_quad {α : Type*} (a b c d e : α) :
    Fin.snoc ![a, b, c, d] e = ![a, b, c, d, e] := by ext i; fin_cases i <;> rfl

private lemma realize_bvar_M {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (xs : Fin k → M) (i : Fin k) :
    (&i : Language.setTheory.Term (Empty ⊕ Fin k)).realize (Sum.elim Empty.elim xs) = xs i := rfl

private lemma realize_subst1 {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty 1) (t : Language.setTheory.Term (Empty ⊕ Fin k))
    (xs : Fin k → M) : (φ.substBound ![t]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i; rfl)

private lemma realize_subst2 {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty 2)
    (t₀ t₁ : Language.setTheory.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁]).Realize Empty.elim xs ↔ φ.Realize Empty.elim
      ![t₀.realize (Sum.elim Empty.elim xs), t₁.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i <;> rfl)

private lemma realize_subst3 {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty 3)
    (t₀ t₁ t₂ : Language.setTheory.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁, t₂]).Realize Empty.elim xs ↔ φ.Realize Empty.elim
      ![t₀.realize (Sum.elim Empty.elim xs), t₁.realize (Sum.elim Empty.elim xs),
        t₂.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i <;> rfl)

private lemma realize_subst4 {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty 4)
    (t₀ t₁ t₂ t₃ : Language.setTheory.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁, t₂, t₃]).Realize Empty.elim xs ↔ φ.Realize Empty.elim
      ![t₀.realize (Sum.elim Empty.elim xs), t₁.realize (Sum.elim Empty.elim xs),
        t₂.realize (Sum.elim Empty.elim xs), t₃.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i <;> rfl)

private lemma realize_subst5 {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty 5)
    (t₀ t₁ t₂ t₃ t₄ : Language.setTheory.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁, t₂, t₃, t₄]).Realize Empty.elim xs ↔ φ.Realize Empty.elim
      ![t₀.realize (Sum.elim Empty.elim xs), t₁.realize (Sum.elim Empty.elim xs),
        t₂.realize (Sum.elim Empty.elim xs), t₃.realize (Sum.elim Empty.elim xs),
        t₄.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i <;> rfl)

private lemma setTheory_term_eq_var {k : ℕ} (t : Language.setTheory.Term (Empty ⊕ Fin k)) :
    ∃ i : Fin k, t = &i := by
  cases t with
  | var x =>
    rcases x with e | i
    · exact e.elim
    · exact ⟨i, rfl⟩
  | func f _ => exact f.elim

end SatHelpers

/-! ### 1. Tuple Coding, Environments, and $n$-Tuple Predicates -/

section TuplesAndEnvs

/-- Formula `&3 = ⟨⟨&0, &1⟩, &2⟩`, `IsLevyDelta0`. -/
def isTripleFormula : Language.setTheory.BoundedFormula Empty 4 :=
  bdExMem (&3) (bdExMem (&4) (isKuratowskiPairFormula.substBound ![&0, &1, &5] ⊓
    isKuratowskiPairFormula.substBound ![&5, &2, &3]))

theorem isLevyDelta0_isTripleFormula : isTripleFormula.IsLevyDelta0 :=
  .bdExMem _ (.bdExMem _ ((isLevyDelta0_substBound isLevyDelta0_isKuratowskiPairFormula _).inf
    (isLevyDelta0_substBound isLevyDelta0_isKuratowskiPairFormula _)))

@[simp, grind =] theorem realize_isTripleFormula_iff
    {M : Type*} [Language.setTheory.Structure M] (a b c t : M) :
    isTripleFormula.Realize Empty.elim ![a, b, c, t] ↔
      ∃ p : M, isKuratowskiPairFormula.Realize Empty.elim ![a, b, p] ∧
        isKuratowskiPairFormula.Realize Empty.elim ![p, c, t] := by
  simp only [isTripleFormula, realize_bdExMem, BoundedFormula.realize_inf, realize_subst3,
    realize_bvar_M]
  refine ⟨fun ⟨_, _, p, _, h1, h2⟩ ↦ ⟨p, h1, h2⟩, fun ⟨p, h1, h2⟩ ↦ ?_⟩
  obtain ⟨_, v, _, hv, ht⟩ := (realize_isKuratowskiPairFormula_iff p c t).1 h2
  exact ⟨v, (ht v).2 (Or.inr rfl), p, (hv p).2 (Or.inl rfl), h1, h2⟩

private lemma kp_triple {M : Type*} [Language.setTheory.Structure M] [M ⊨ kripkePlatekTheory]
    (a b c : M) : ∃ t : M, isTripleFormula.Realize Empty.elim ![a, b, c, t] :=
  let ⟨p, hp⟩ := kp_kuratowskiPair a b; let ⟨t, ht⟩ := kp_kuratowskiPair p c
  ⟨t, (realize_isTripleFormula_iff a b c t).2 ⟨p, hp, ht⟩⟩

private lemma triple_inj {M : Type*} [Language.setTheory.Structure M] [M ⊨ kripkePlatekTheory]
    {a₁ b₁ c₁ a₂ b₂ c₂ t : M} (h₁ : isTripleFormula.Realize Empty.elim ![a₁, b₁, c₁, t])
    (h₂ : isTripleFormula.Realize Empty.elim ![a₂, b₂, c₂, t]) : a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  obtain ⟨_, hp₁, ht₁⟩ := (realize_isTripleFormula_iff _ _ _ _).1 h₁
  obtain ⟨_, hp₂, ht₂⟩ := (realize_isTripleFormula_iff _ _ _ _).1 h₂
  obtain ⟨rfl, rfl⟩ := kuratowskiPair_inj ht₁ ht₂
  obtain ⟨rfl, rfl⟩ := kuratowskiPair_inj hp₁ hp₂; exact ⟨rfl, rfl, rfl⟩

/-- Formula `&4 = ⟨⟨⟨&0, &1⟩, &2⟩, &3⟩`, `IsLevyDelta0`. -/
def isQuadFormula : Language.setTheory.BoundedFormula Empty 5 :=
  bdExMem (&4) (bdExMem (&5) (isTripleFormula.substBound ![&0, &1, &2, &6] ⊓
    isKuratowskiPairFormula.substBound ![&6, &3, &4]))

theorem isLevyDelta0_isQuadFormula : isQuadFormula.IsLevyDelta0 :=
  .bdExMem _ (.bdExMem _ ((isLevyDelta0_substBound isLevyDelta0_isTripleFormula _).inf
    (isLevyDelta0_substBound isLevyDelta0_isKuratowskiPairFormula _)))

@[simp, grind =] theorem realize_isQuadFormula_iff
    {M : Type*} [Language.setTheory.Structure M] (a b c d q : M) :
    isQuadFormula.Realize Empty.elim ![a, b, c, d, q] ↔
      ∃ t : M, isTripleFormula.Realize Empty.elim ![a, b, c, t] ∧
        isKuratowskiPairFormula.Realize Empty.elim ![t, d, q] := by
  simp only [isQuadFormula, realize_bdExMem, BoundedFormula.realize_inf, realize_subst4,
    realize_subst3, realize_bvar_M]
  refine ⟨fun ⟨_, _, t, _, h1, h2⟩ ↦ ⟨t, h1, h2⟩, fun ⟨t, h1, h2⟩ ↦ ?_⟩
  obtain ⟨u, _, hu, _, hq⟩ := (realize_isKuratowskiPairFormula_iff t d q).1 h2
  exact ⟨u, (hq u).2 (Or.inl rfl), t, (hu t).2 rfl, h1, h2⟩

theorem kp_quad {M : Type*} [Language.setTheory.Structure M] [M ⊨ kripkePlatekTheory]
    (a b c d : M) : ∃ q : M, isQuadFormula.Realize Empty.elim ![a, b, c, d, q] :=
  let ⟨t, ht⟩ := kp_triple a b c; let ⟨q, hq⟩ := kp_kuratowskiPair t d
  ⟨q, (realize_isQuadFormula_iff a b c d q).2 ⟨t, ht, hq⟩⟩

theorem quad_inj {M : Type*} [Language.setTheory.Structure M] [M ⊨ kripkePlatekTheory]
    {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ q : M} (h₁ : isQuadFormula.Realize Empty.elim ![a₁, b₁, c₁, d₁, q])
    (h₂ : isQuadFormula.Realize Empty.elim ![a₂, b₂, c₂, d₂, q]) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ := by
  obtain ⟨t₁, ht₁, hq₁⟩ := (realize_isQuadFormula_iff _ _ _ _ _).1 h₁
  obtain ⟨t₂, ht₂, hq₂⟩ := (realize_isQuadFormula_iff _ _ _ _ _).1 h₂
  obtain ⟨rfl, rfl⟩ := kuratowskiPair_inj hq₁ hq₂
  obtain ⟨rfl, rfl, rfl⟩ := triple_inj ht₁ ht₂; exact ⟨rfl, rfl, rfl, rfl⟩

/-- Formula `⟨⟨⟨&1, &2⟩, &3⟩, &4⟩ ∈ &0`, `IsLevyDelta0`. -/
def hasQuadPairFormula : Language.setTheory.BoundedFormula Empty 5 :=
  bdExMem (&0) (isQuadFormula.substBound ![&1, &2, &3, &4, &5])

theorem isLevyDelta0_hasQuadPairFormula : hasQuadPairFormula.IsLevyDelta0 :=
  .bdExMem _ (isLevyDelta0_substBound isLevyDelta0_isQuadFormula _)

@[simp, grind =] theorem realize_hasQuadPairFormula_iff
    {M : Type*} [Language.setTheory.Structure M] (S a b c d : M) :
    hasQuadPairFormula.Realize Empty.elim ![S, a, b, c, d] ↔
      ∃ q : M, Structure.RelMap Language.setTheory.memSymb ![q, S] ∧
        isQuadFormula.Realize Empty.elim ![a, b, c, d, q] := by
  simp only [hasQuadPairFormula, realize_bdExMem, realize_subst5, realize_bvar_M]; rfl

/-- Environment extension `&3 = &0 ∪ {⟨&1, &2⟩}`, `IsLevyDelta0`. -/
def isExtendEnvFormula : Language.setTheory.BoundedFormula Empty 4 :=
  isFunctionFormula.substBound ![&3] ⊓ subsetFormula.substBound ![&0, &3] ⊓
  hasPairFormula.substBound ![&3, &1, &2] ⊓
  bdAllMem (&3) (memFormula (&4) (&0) ⊔ isKuratowskiPairFormula.substBound ![&1, &2, &4])

theorem isLevyDelta0_isExtendEnvFormula : isExtendEnvFormula.IsLevyDelta0 :=
  (((isLevyDelta0_substBound isLevyDelta0_isFunctionFormula _).inf
    (isLevyDelta0_substBound isLevyDelta0_subsetFormula _)).inf
    (isLevyDelta0_substBound isLevyDelta0_hasPairFormula _)).inf
    (.bdAllMem _ ((isLevyDelta0_memFormula _ _).sup
      (isLevyDelta0_substBound isLevyDelta0_isKuratowskiPairFormula _)))

private lemma kuratowskiPair_ext {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {a b p q : M}
    (hp : isKuratowskiPairFormula.Realize Empty.elim ![a, b, p])
    (hq : isKuratowskiPairFormula.Realize Empty.elim ![a, b, q]) : p = q := by
  obtain ⟨u₁, v₁, hu₁, hv₁, hp₁⟩ := (realize_isKuratowskiPairFormula_iff _ _ _).1 hp
  obtain ⟨u₂, v₂, hu₂, hv₂, hq₂⟩ := (realize_isKuratowskiPairFormula_iff _ _ _).1 hq
  obtain rfl : u₁ = u₂ := kp_ext fun z ↦ (hu₁ z).trans (hu₂ z).symm
  obtain rfl : v₁ = v₂ := kp_ext fun z ↦ (hv₁ z).trans (hv₂ z).symm
  exact kp_ext fun z ↦ (hp₁ z).trans (hq₂ z).symm

theorem realize_isExtendEnvFormula_iff {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] (e k x e' : M) :
    isExtendEnvFormula.Realize Empty.elim ![e, k, x, e'] ↔
      isFunctionFormula.Realize Empty.elim ![e'] ∧
      (∀ p : M, Structure.RelMap Language.setTheory.memSymb ![p, e'] ↔
        Structure.RelMap Language.setTheory.memSymb ![p, e] ∨
        isKuratowskiPairFormula.Realize Empty.elim ![k, x, p]) := by
  simp only [isExtendEnvFormula, BoundedFormula.realize_inf, realize_subst1, realize_subst2,
    realize_subst3, realize_subsetFormula_iff, realize_hasPairFormula_iff, realize_bdAllMem,
    BoundedFormula.realize_sup, realize_memFormula, realize_bvar_M, fin_snoc_quad]
  refine ⟨fun ⟨⟨⟨hf, hsub⟩, p₀, hp₀, hkp₀⟩, hall⟩ ↦ ⟨hf, fun p ↦ ⟨hall p, fun h ↦ h.elim (hsub p)
      fun hkp ↦ (kuratowskiPair_ext hkp hkp₀) ▸ hp₀⟩⟩,
    fun ⟨hf, hmem⟩ ↦ ⟨⟨⟨hf, fun p hp ↦ (hmem p).2 (Or.inl hp)⟩,
      let ⟨p₀, hkp₀⟩ := kp_kuratowskiPair k x; ⟨p₀, (hmem p₀).2 (Or.inr hkp₀), hkp₀⟩⟩,
      fun p hp ↦ (hmem p).1 hp⟩⟩

/-- Existence of tuple-encoding functions in any model of `kripkePlatekTheory`. -/
theorem encodeTuple_exists (M : Type*) [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] :
    ∀ {k : ℕ} (xs : Fin k → M), ∃ e : M, isFunctionFormula.Realize Empty.elim ![e] ∧
      (∀ p : M, Structure.RelMap Language.setTheory.memSymb ![p, e] ↔
        ∃ i : Fin k, isKuratowskiPairFormula.Realize Empty.elim ![evalFinOrd M i.val, xs i, p])
  | 0, _ => by
    obtain ⟨e, he⟩ := kp_empty (M := M)
    exact ⟨e, (realize_isFunctionFormula_iff e).2 ⟨fun p hp ↦ absurd hp (he p),
      fun p₁ _ _ _ _ _ hp₁ ↦ absurd hp₁ (he p₁)⟩,
      fun p ↦ ⟨fun hp ↦ absurd hp (he p), fun ⟨i, _⟩ ↦ Fin.elim0 i⟩⟩
  | k + 1, xs => by
    obtain ⟨e₀, he₀_fn, he₀_mem⟩ := encodeTuple_exists M (fun i : Fin k ↦ xs i.castSucc)
    have hnotin : ∀ v : M, ¬ hasPairFormula.Realize Empty.elim ![e₀, evalFinOrd M k, v] := by
      intro v hv; obtain ⟨p, hpe₀, hkp⟩ := (realize_hasPairFormula_iff _ _ _).1 hv
      obtain ⟨i, hi⟩ := (he₀_mem p).1 hpe₀; obtain ⟨heq, _⟩ := kuratowskiPair_inj hkp hi
      have hki := evalFinOrd_inj M heq; omega
    obtain ⟨e, he_fn, he_mem⟩ := insertPair_isFunction he₀_fn (evalFinOrd M k) (xs (Fin.last k))
      hnotin
    refine ⟨e, he_fn, fun p ↦ (he_mem p).trans ⟨?_, ?_⟩⟩
    · rintro (hp₀ | hkp); · obtain ⟨i, hi⟩ := (he₀_mem p).1 hp₀; exact ⟨i.castSucc, hi⟩
      · exact ⟨Fin.last k, hkp⟩
    · rintro ⟨i, hi⟩; refine Fin.lastCases (fun h ↦ Or.inr (by simpa using h))
        (fun j h ↦ Or.inl ((he₀_mem p).2 ⟨j, by simpa using h⟩)) i hi

/-- Encodes a meta-level tuple `xs : Fin k → M` as a function `evalFinOrd M i ↦ xs i` in `M`. -/
noncomputable def encodeTuple (M : Type*) [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {k : ℕ} (xs : Fin k → M) : M :=
  Classical.choose (encodeTuple_exists M xs)

theorem encodeTuple_isFunction (M : Type*) [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {k : ℕ} (xs : Fin k → M) :
    isFunctionFormula.Realize Empty.elim ![encodeTuple M xs] :=
  (Classical.choose_spec (encodeTuple_exists M xs)).1

theorem mem_encodeTuple_iff (M : Type*) [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {k : ℕ} (xs : Fin k → M) (p : M) :
    Structure.RelMap Language.setTheory.memSymb ![p, encodeTuple M xs] ↔
      ∃ i : Fin k, isKuratowskiPairFormula.Realize Empty.elim ![evalFinOrd M i.val, xs i, p] :=
  (Classical.choose_spec (encodeTuple_exists M xs)).2 p

theorem isExtendEnvFormula_encodeTuple_iff {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {k : ℕ} (xs : Fin k → M) (x e' : M) :
    isExtendEnvFormula.Realize Empty.elim ![encodeTuple M xs, evalFinOrd M k, x, e'] ↔
      e' = encodeTuple M (Fin.snoc xs x) := by
  have hsn : ∀ p, (memM p (encodeTuple M xs) ∨
      isKuratowskiPairFormula.Realize Empty.elim ![evalFinOrd M k, x, p]) ↔
      memM p (encodeTuple M (Fin.snoc xs x)) := fun p ↦ by
    dsimp only [memM]; rw [mem_encodeTuple_iff, mem_encodeTuple_iff]
    refine ⟨?_, fun ⟨i, hi⟩ ↦ Fin.lastCases (fun h ↦ Or.inr (by simpa using h))
        (fun j h ↦ Or.inl ⟨j, by simpa using h⟩) i hi⟩
    rintro (⟨i, hi⟩ | hkp); · exact ⟨i.castSucc, by simpa using hi⟩
    · exact ⟨Fin.last k, by simpa using hkp⟩
  rw [realize_isExtendEnvFormula_iff]
  exact ⟨fun ⟨_, hm⟩ ↦ kp_ext fun p ↦ (hm p).trans (hsn p),
    fun he ↦ he ▸ ⟨encodeTuple_isFunction M _, fun p ↦ (hsn p).symm⟩⟩

theorem hasPair_encodeTuple_iff (M : Type*) [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {k : ℕ} (xs : Fin k → M) (i : Fin k) (y : M) :
    hasPairFormula.Realize Empty.elim ![encodeTuple M xs, evalFinOrd M i.val, y] ↔ y = xs i := by
  rw [realize_hasPairFormula_iff]; refine ⟨fun ⟨p, hpe, hkp⟩ ↦ ?_, fun hy ↦ ?_⟩
  · obtain ⟨j, hjp⟩ := (mem_encodeTuple_iff M xs p).1 hpe
    obtain ⟨hij, rfl⟩ := kuratowskiPair_inj hkp hjp
    exact congrArg xs (Fin.ext (evalFinOrd_inj M hij.symm))
  · subst hy; obtain ⟨p, hkp⟩ := kp_kuratowskiPair (evalFinOrd M i.val) (xs i)
    exact ⟨p, (mem_encodeTuple_iff M xs p).2 ⟨i, hkp⟩, hkp⟩

private lemma encodeTuple_empty_eq_empty (M : Type*) [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {z : M} (hz : ∀ w : M, ¬ memM w z) :
    encodeTuple M (default : Fin 0 → M) = z := by
  refine kp_ext fun p ↦ ⟨fun hp ↦ ?_, fun hp ↦ absurd hp (hz p)⟩
  obtain ⟨i, _⟩ := (mem_encodeTuple_iff M (default : Fin 0 → M) p).1 hp; exact Fin.elim0 i

/-- Bounded ordinal existential quantifier `(∃ v ≤ t) φ` (`v ∈ t ∨ v = t`), `IsLevyDelta0`. -/
def bdExLeOrd {k : ℕ} (t : Language.setTheory.Term (Empty ⊕ Fin k))
    (φ : Language.setTheory.BoundedFormula Empty (k + 1)) :
    Language.setTheory.BoundedFormula Empty k :=
  φ.substBound (Fin.snoc (fun i : Fin k ↦ (&i : Language.setTheory.Term (Empty ⊕ Fin k))) t) ⊔
    bdExMem t φ

theorem isLevyDelta0_bdExLeOrd {k : ℕ} (t : Language.setTheory.Term (Empty ⊕ Fin k))
    {φ : Language.setTheory.BoundedFormula Empty (k + 1)} (hφ : φ.IsLevyDelta0) :
    (bdExLeOrd t φ).IsLevyDelta0 := (isLevyDelta0_substBound hφ _).sup (.bdExMem _ hφ)

private lemma realize_bdExLeOrd {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (t : Language.setTheory.Term (Empty ⊕ Fin k))
    (φ : Language.setTheory.BoundedFormula Empty (k + 1)) (xs : Fin k → M) :
    (bdExLeOrd t φ).Realize Empty.elim xs ↔
      ∃ x : M, (memM x (t.realize (Sum.elim Empty.elim xs)) ∨
        x = t.realize (Sum.elim Empty.elim xs)) ∧ φ.Realize Empty.elim (Fin.snoc xs x) := by
  simp only [bdExLeOrd, BoundedFormula.realize_sup, realize_substBound, realize_bdExMem]
  let σ : Fin (k + 1) → Language.setTheory.Term (Empty ⊕ Fin k) :=
    Fin.snoc (α := fun _ ↦ Language.setTheory.Term (Empty ⊕ Fin k)) (fun j : Fin k ↦ &j) t
  have hsn : (fun i : Fin (k + 1) ↦ (σ i).realize (Sum.elim Empty.elim xs)) =
      Fin.snoc xs (t.realize (Sum.elim Empty.elim xs)) := by
    funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [σ, Fin.snoc_castSucc, Fin.snoc_last]
  change (φ.Realize Empty.elim fun i ↦ (σ i).realize (Sum.elim Empty.elim xs)) ∨ _ ↔ _; rw [hsn]
  exact ⟨by rintro (ht | ⟨x, hxt, hx⟩) <;> [exact ⟨_, Or.inr rfl, ht⟩; exact ⟨x, Or.inl hxt, hx⟩],
    by rintro ⟨x, hxt | rfl, hx⟩ <;> [exact Or.inr ⟨x, hxt, hx⟩; exact Or.inl hx]⟩

/-- Variable substitution map used by `forallQuadMem`. -/
def quadShiftSubst (k : ℕ) : Fin (k + 4) → Language.setTheory.Term (Empty ⊕ Fin (k + 10)) :=
  fun i ↦ if _ : i.val < k then &(⟨i.val, by omega⟩) else match i.val - k with
    | 0 => &(⟨k + 8, by omega⟩) | 1 => &(⟨k + 9, by omega⟩)
    | 2 => &(⟨k + 6, by omega⟩) | _ => &(⟨k + 3, by omega⟩)

/-- Bounded universal quantifier over 4-tuples `⟨⟨⟨a, b⟩, c⟩, d⟩ ∈ S`, `IsLevyDelta0`. -/
def forallQuadMem {k : ℕ} (S : Language.setTheory.Term (Empty ⊕ Fin k))
    (φ : Language.setTheory.BoundedFormula Empty (k + 4)) :
    Language.setTheory.BoundedFormula Empty k :=
  bdAllMem S (bdAllMem (&(⟨k, by omega⟩)) (bdAllMem (&(⟨k + 1, by omega⟩))
    (bdAllMem (&(⟨k + 1, by omega⟩)) (bdAllMem (&(⟨k + 2, by omega⟩))
      (bdAllMem (&(⟨k + 4, by omega⟩)) (bdAllMem (&(⟨k + 4, by omega⟩))
        (bdAllMem (&(⟨k + 5, by omega⟩)) (bdAllMem (&(⟨k + 7, by omega⟩))
          (bdAllMem (&(⟨k + 7, by omega⟩))
            (isQuadFormula.substBound ![&(⟨k + 8, by omega⟩), &(⟨k + 9, by omega⟩),
              &(⟨k + 6, by omega⟩), &(⟨k + 3, by omega⟩), &(⟨k, by omega⟩)] ⟹
              φ.substBound (quadShiftSubst k)))))))))))

theorem isLevyDelta0_forallQuadMem {k : ℕ} (S : Language.setTheory.Term (Empty ⊕ Fin k))
    {φ : Language.setTheory.BoundedFormula Empty (k + 4)} (hφ : φ.IsLevyDelta0) :
    (forallQuadMem S φ).IsLevyDelta0 :=
  .bdAllMem _ (.bdAllMem _ (.bdAllMem _ (.bdAllMem _ (.bdAllMem _ (.bdAllMem _ (.bdAllMem _
    (.bdAllMem _ (.bdAllMem _ (.bdAllMem _
      ((isLevyDelta0_substBound isLevyDelta0_isQuadFormula _).imp
        (isLevyDelta0_substBound hφ _)))))))))))

/-- Bounded existential quantifier over 4-tuples `⟨⟨⟨a, b⟩, c⟩, d⟩ ∈ S`, `IsLevyDelta0`. -/
def existsQuadMem {k : ℕ} (S : Language.setTheory.Term (Empty ⊕ Fin k))
    (φ : Language.setTheory.BoundedFormula Empty (k + 4)) :
    Language.setTheory.BoundedFormula Empty k := ∼(forallQuadMem S (∼φ))

theorem isLevyDelta0_existsQuadMem {k : ℕ} (S : Language.setTheory.Term (Empty ⊕ Fin k))
    {φ : Language.setTheory.BoundedFormula Empty (k + 4)} (hφ : φ.IsLevyDelta0) :
    (existsQuadMem S φ).IsLevyDelta0 := (isLevyDelta0_forallQuadMem S hφ.not).not

private abbrev snocM {M : Type*} {n : ℕ} (xs : Fin n → M) (x : M) : Fin (n + 1) → M :=
  Fin.snoc (α := fun _ ↦ M) xs x

private lemma snocM_eq_ite {M : Type*} {n : ℕ} (xs : Fin n → M) (x : M) (i : Fin (n + 1)) :
    snocM xs x i = if h : i.1 < n then xs ⟨i.1, h⟩ else x := fin_snoc_eq_ite xs x i

private lemma realize_quadShiftSubst {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (xs : Fin k → M) (q u₁ t d u₂ p c u₃ a b : M) :
    let ys := snocM (snocM (snocM (snocM (snocM (snocM (snocM
      (snocM (snocM (snocM xs q) u₁) t) d) u₂) p) c) u₃) a) b
    (fun i : Fin (k + 4) ↦ (quadShiftSubst k i).realize (Sum.elim Empty.elim ys)) =
      snocM (snocM (snocM (snocM xs a) b) c) d := by
  intro ys; ext i
  have hlt' : ∀ j : Fin k, ∀ m : ℕ, j.val < k + m := fun j m ↦ by omega
  have hge0 : ∀ m : ℕ, ¬ (k + m < k) := fun m ↦ by omega
  refine Fin.lastCases ?_ (Fin.lastCases ?_ (Fin.lastCases ?_ (Fin.lastCases ?_ fun j ↦ ?_))) i
  · simp only [quadShiftSubst, Fin.val_last, hge0, Nat.add_sub_cancel_left, ↓reduceDIte,
      realize_bvar_M, snocM, Fin.snoc_last]; dsimp only [ys]
    simp only [snocM_eq_ite, show k + 3 < k + 9 by omega, show k + 3 < k + 8 by omega,
      show k + 3 < k + 7 by omega, show k + 3 < k + 6 by omega, show k + 3 < k + 5 by omega,
      show k + 3 < k + 4 by omega, Nat.lt_irrefl, dite_true, dite_false]
  · simp only [quadShiftSubst, Fin.val_castSucc, Fin.val_last, hge0, Nat.add_sub_cancel_left,
      ↓reduceDIte, realize_bvar_M, snocM, Fin.snoc_castSucc, Fin.snoc_last]; dsimp only [ys]
    simp only [snocM_eq_ite, show k + 6 < k + 9 by omega, show k + 6 < k + 8 by omega,
      show k + 6 < k + 7 by omega, Nat.lt_irrefl, dite_true, dite_false]
  · simp only [quadShiftSubst, Fin.val_castSucc, Fin.val_last, hge0, Nat.add_sub_cancel_left,
      ↓reduceDIte, realize_bvar_M, snocM, Fin.snoc_castSucc, Fin.snoc_last]; dsimp only [ys]
    simp only [snocM_eq_ite, Nat.lt_irrefl, dite_false]
  · simp only [quadShiftSubst, Fin.val_castSucc, Fin.val_last, Nat.lt_irrefl, Nat.sub_self,
      ↓reduceDIte, realize_bvar_M, snocM, Fin.snoc_castSucc, Fin.snoc_last]; dsimp only [ys]
    simp only [snocM_eq_ite, show k + 8 < k + 9 by omega, Nat.lt_irrefl, dite_true, dite_false]
  · simp only [quadShiftSubst, Fin.val_castSucc, j.isLt, ↓reduceDIte, realize_bvar_M, snocM,
      Fin.snoc_castSucc]; dsimp only [ys]
    simp only [snocM_eq_ite, add_assoc, hlt' j, j.isLt, dite_true, Fin.eta]

theorem realize_forallQuadMem_iff {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (S : Language.setTheory.Term (Empty ⊕ Fin k))
    (φ : Language.setTheory.BoundedFormula Empty (k + 4)) (xs : Fin k → M) :
    (forallQuadMem S φ).Realize Empty.elim xs ↔
      ∀ q a b c d : M, Structure.RelMap Language.setTheory.memSymb
          ![q, S.realize (Sum.elim Empty.elim xs)] →
        isQuadFormula.Realize Empty.elim ![a, b, c, d, q] →
        φ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs a) b) c) d) := by
  simp only [forallQuadMem, realize_bdAllMem, BoundedFormula.realize_imp, realize_substBound,
    realize_bvar_M]
  have hvec : ∀ (q u₁ t d u₂ p c u₃ a b : M),
      (fun i : Fin 5 ↦ Term.realize (Sum.elim Empty.elim (snocM (snocM (snocM
        (snocM (snocM (snocM (snocM (snocM (snocM (snocM xs q) u₁) t) d)
          u₂) p) c) u₃) a) b))
        ((![&(⟨k + 8, by omega⟩), &(⟨k + 9, by omega⟩), &(⟨k + 6, by omega⟩),
          &(⟨k + 3, by omega⟩), &(⟨k, by omega⟩)] :
          Fin 5 → Language.setTheory.Term (Empty ⊕ Fin (k + 10))) i)) = ![a, b, c, d, q] := by
    intro q u₁ t d u₂ p c u₃ a b; ext i; fin_cases i <;>
      simp only [vec_mk_zero, vec_mk_succ, realize_bvar_M, snocM_eq_ite,
        show k + 8 < k + 9 by omega, show ¬ (k + 8 < k + 8) by omega,
        show ¬ (k + 9 < k + 9) by omega, show k + 6 < k + 9 by omega,
        show k + 6 < k + 8 by omega, show k + 6 < k + 7 by omega,
        show ¬ (k + 6 < k + 6) by omega, show k + 3 < k + 9 by omega,
        show k + 3 < k + 8 by omega, show k + 3 < k + 7 by omega,
        show k + 3 < k + 6 by omega, show k + 3 < k + 5 by omega,
        show k + 3 < k + 4 by omega, show ¬ (k + 3 < k + 3) by omega,
        show k < k + 9 by omega, show k < k + 8 by omega, show k < k + 7 by omega,
        show k < k + 6 by omega, show k < k + 5 by omega, show k < k + 4 by omega,
        show k < k + 3 by omega, show k < k + 2 by omega, show k < k + 1 by omega,
        Nat.lt_irrefl, dite_true, dite_false]
  refine ⟨fun h q a b c d hq hquad ↦ ?_,
      fun h q hq u₁ _ t _ d _ u₂ _ p _ c _ u₃ _ a _ b _ hquad ↦ ?_⟩
  · obtain ⟨t, ht, hq'⟩ := (realize_isQuadFormula_iff a b c d q).1 hquad
    obtain ⟨_, v₁, _, hv₁, hpu₁⟩ := (realize_isKuratowskiPairFormula_iff t d q).1 hq'
    obtain ⟨p, hp, ht'⟩ := (realize_isTripleFormula_iff a b c t).1 ht
    obtain ⟨_, v₂, _, hv₂, hpu₂⟩ := (realize_isKuratowskiPairFormula_iff p c t).1 ht'
    obtain ⟨_, v₃, _, hv₃, hpu₃⟩ := (realize_isKuratowskiPairFormula_iff a b p).1 hp
    have h0 := h q hq
      v₁ (by simp only [snocM_eq_ite, Nat.lt_irrefl, dite_false]; exact (hpu₁ v₁).2 (Or.inr rfl))
      t (by simp only [snocM_eq_ite, Nat.lt_irrefl, dite_false]; exact (hv₁ t).2 (Or.inl rfl))
      d (by simp only [snocM_eq_ite, show k + 1 < k + 2 by omega, Nat.lt_irrefl, dite_true,
        dite_false]; exact (hv₁ d).2 (Or.inr rfl))
      v₂ (by simp only [snocM_eq_ite, show k + 2 < k + 3 by omega, Nat.lt_irrefl, dite_true,
        dite_false]; exact (hpu₂ v₂).2 (Or.inr rfl))
      p (by simp only [snocM_eq_ite, Nat.lt_irrefl, dite_false]; exact (hv₂ p).2 (Or.inl rfl))
      c (by simp only [snocM_eq_ite, show k + 4 < k + 5 by omega, Nat.lt_irrefl, dite_true,
        dite_false]; exact (hv₂ c).2 (Or.inr rfl))
      v₃ (by simp only [snocM_eq_ite, show k + 5 < k + 6 by omega, Nat.lt_irrefl, dite_true,
        dite_false]; exact (hpu₃ v₃).2 (Or.inr rfl))
      a (by simp only [snocM_eq_ite, Nat.lt_irrefl, dite_false]; exact (hv₃ a).2 (Or.inl rfl))
      b (by simp only [snocM_eq_ite, show k + 7 < k + 8 by omega, Nat.lt_irrefl, dite_true,
        dite_false]; exact (hv₃ b).2 (Or.inr rfl))
      (by rw [hvec]; exact hquad)
    rwa [realize_quadShiftSubst] at h0
  · rw [hvec] at hquad; rw [realize_quadShiftSubst]; exact h q a b c d hq hquad

theorem realize_existsQuadMem_iff {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (S : Language.setTheory.Term (Empty ⊕ Fin k))
    (φ : Language.setTheory.BoundedFormula Empty (k + 4)) (xs : Fin k → M) :
    (existsQuadMem S φ).Realize Empty.elim xs ↔
      ∃ q a b c d : M, Structure.RelMap Language.setTheory.memSymb
          ![q, S.realize (Sum.elim Empty.elim xs)] ∧
        isQuadFormula.Realize Empty.elim ![a, b, c, d, q] ∧
        φ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs a) b) c) d) := by
  simp only [existsQuadMem, BoundedFormula.realize_not, realize_forallQuadMem_iff]; push Not; rfl

end TuplesAndEnvs

/-! ### 2. Bounded Arithmetic and Syntax-Code Predicates in $\mathsf{KP}$ -/

section FinOrdArithAndCoding

private abbrev ordLe {M : Type*} [Language.setTheory.Structure M] (x y : M) : Prop :=
  memM x y ∨ x = y

private lemma lt_pair_pos {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a < Nat.pair a b ∧ b < Nat.pair a b := by
  rw [Nat.pair]; split_ifs <;> constructor <;> nlinarith

private lemma le_pair_left_right (a b : ℕ) : a ≤ Nat.pair a b ∧ b ≤ Nat.pair a b := by
  rw [Nat.pair]; split_ifs with h
  · exact ⟨Nat.le_add_left a _, le_trans (Nat.le_mul_self b) (Nat.le_add_right _ _)⟩
  · exact ⟨le_trans (Nat.le_mul_self a) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)),
      by omega⟩

private lemma varCode_pos (n : ℕ) : 1 ≤ varCode (2 * n + 1) := by
  rw [varCode_def, Nat.pair]; simp

theorem mem_evalFinOrd_of_lt {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {a b : ℕ} (h : a < b) :
    Structure.RelMap Language.setTheory.memSymb ![evalFinOrd M a, evalFinOrd M b] :=
  (mem_evalFinOrd_iff M _ b).2 ⟨a, h, rfl⟩

private lemma addFormula_evalFinOrd {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] (a : ℕ) :
    ∀ b : ℕ, addFormula.Realize Empty.elim ![evalFinOrd M a, evalFinOrd M b, evalFinOrd M (a + b)]
  | 0 => by
    obtain ⟨c, _, hc⟩ := addFormula_exists (isFiniteOrdinal_evalFinOrd M a)
      (isFiniteOrdinal_evalFinOrd M 0)
    rwa [addFormula_zero_right (evalFinOrd_zero_empty M) hc] at hc
  | b + 1 => by
    obtain ⟨c, _, hc⟩ := addFormula_exists (isFiniteOrdinal_evalFinOrd M a)
      (isFiniteOrdinal_evalFinOrd M (b + 1))
    obtain ⟨c', hc', hsc'⟩ := addFormula_succ_right (evalFinOrd_succ_spec M b) hc
    rw [addFormula_unique (isFiniteOrdinal_evalFinOrd M b) hc' (addFormula_evalFinOrd a b)] at hsc'
    have hce : c = evalFinOrd M (a + b + 1) := kp_ext fun z ↦
      (((realize_isSuccFormula_iff _ _).1 hsc' z).trans
        ((realize_isSuccFormula_iff _ _).1 (evalFinOrd_succ_spec M (a + b)) z).symm)
    rwa [hce] at hc

private lemma mulFormula_evalFinOrd {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] (a : ℕ) :
    ∀ b : ℕ, mulFormula.Realize Empty.elim ![evalFinOrd M a, evalFinOrd M b, evalFinOrd M (a * b)]
  | 0 => by
    obtain ⟨c, _, hc⟩ := mulFormula_exists (isFiniteOrdinal_evalFinOrd M a)
      (isFiniteOrdinal_evalFinOrd M 0)
    have hce := mulFormula_zero_right (evalFinOrd_zero_empty M) hc
    have h0 : c = evalFinOrd M 0 := kp_ext fun z ↦
      ⟨fun hz ↦ absurd hz (hce z), fun hz ↦ absurd hz (evalFinOrd_zero_empty M z)⟩
    rwa [h0] at hc
  | b + 1 => by
    obtain ⟨c, _, hc⟩ := mulFormula_exists (isFiniteOrdinal_evalFinOrd M a)
      (isFiniteOrdinal_evalFinOrd M (b + 1))
    obtain ⟨c', hc', hadd'⟩ := mulFormula_succ_right (evalFinOrd_succ_spec M b) hc
    rw [mulFormula_unique (isFiniteOrdinal_evalFinOrd M a) (isFiniteOrdinal_evalFinOrd M b)
      hc' (mulFormula_evalFinOrd a b)] at hadd'
    rwa [addFormula_unique (isFiniteOrdinal_evalFinOrd M a) hadd'
      (addFormula_evalFinOrd (a * b) a)] at hc

private lemma ordLe_evalFinOrd_iff {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {x : M} {N : ℕ} :
    ordLe x (evalFinOrd M N) ↔ ∃ n ≤ N, x = evalFinOrd M n := by
  refine ⟨?_, ?_⟩
  · rintro (h | rfl)
    · obtain ⟨n, hn, rfl⟩ := (mem_evalFinOrd_iff M x N).1 h; exact ⟨n, le_of_lt hn, rfl⟩
    · exact ⟨N, le_rfl, rfl⟩
  · rintro ⟨n, hn, rfl⟩; rcases lt_or_eq_of_le hn with hlt | rfl
    · exact Or.inl (mem_evalFinOrd_of_lt hlt)
    · exact Or.inr rfl

/-- Bounded addition witness `(∃ t ∈ &0) isAddTableFormula(&1, &2, &3, t)`, `IsLevyDelta0`. -/
def inSetAddFormula : Language.setTheory.BoundedFormula Empty 4 :=
  bdExMem (&0) (isAddTableFormula.substBound ![&1, &2, &3, &4])

theorem isLevyDelta0_inSetAddFormula : inSetAddFormula.IsLevyDelta0 :=
  .bdExMem _ (isLevyDelta0_substBound isLevyDelta0_isAddTableFormula _)

private lemma realize_inSetAddFormula_iff {M : Type*} [Language.setTheory.Structure M]
    (A a b s : M) : inSetAddFormula.Realize Empty.elim ![A, a, b, s] ↔
      ∃ t : M, memM t A ∧ isAddTableFormula.Realize Empty.elim ![a, b, s, t] := by
  simp only [inSetAddFormula, realize_bdExMem, realize_subst4, realize_bvar_M, fin_snoc_quad]; rfl

private lemma inSetAdd_implies_addFormula {M : Type*} [Language.setTheory.Structure M]
    {A a b s : M} (h : inSetAddFormula.Realize Empty.elim ![A, a, b, s]) :
    addFormula.Realize Empty.elim ![a, b, s] := by
  obtain ⟨t, _, ht⟩ := (realize_inSetAddFormula_iff A a b s).1 h
  rw [addFormula_def]; simp only [BoundedFormula.realize_ex, fin_snoc_triple]; exact ⟨t, ht⟩

/-- Bounded multiplication witness `(∃ f G ∈ &0) isMulTableFormula(&1, &2, &3, f, G)`. -/
def inSetMulFormula : Language.setTheory.BoundedFormula Empty 4 :=
  bdExMem (&0) (bdExMem (&0) (isMulTableFormula.substBound ![&1, &2, &3, &4, &5]))

theorem isLevyDelta0_inSetMulFormula : inSetMulFormula.IsLevyDelta0 :=
  .bdExMem _ (.bdExMem _ (isLevyDelta0_substBound isLevyDelta0_isMulTableFormula _))

private lemma realize_inSetMulFormula_iff {M : Type*} [Language.setTheory.Structure M]
    (A a b p : M) : inSetMulFormula.Realize Empty.elim ![A, a, b, p] ↔
      ∃ f G : M, memM f A ∧ memM G A ∧ isMulTableFormula.Realize Empty.elim ![a, b, p, f, G] := by
  simp only [inSetMulFormula, realize_bdExMem, realize_subst5, realize_bvar_M, fin_snoc_eq_ite,
    Fin.coe_ofNat_eq_mod, Nat.reduceAdd, Nat.reduceMod, Nat.reduceLT, dite_true, dite_false,
    vec_mk_zero, vec_mk_succ]
  exact ⟨fun ⟨f, hf, G, hG, hm⟩ ↦ ⟨f, G, hf, hG, hm⟩, fun ⟨f, G, hf, hG, hm⟩ ↦ ⟨f, hf, G, hG, hm⟩⟩

private lemma inSetMul_implies_mulFormula {M : Type*} [Language.setTheory.Structure M]
    {A a b p : M} (h : inSetMulFormula.Realize Empty.elim ![A, a, b, p]) :
    mulFormula.Realize Empty.elim ![a, b, p] := by
  obtain ⟨f, G, _, _, hm⟩ := (realize_inSetMulFormula_iff A a b p).1 h
  rw [mulFormula_def]; simp only [BoundedFormula.realize_ex, fin_snoc_triple, fin_snoc_quad]
  exact ⟨f, G, hm⟩

/-- Bounded Cantor pairing witness `&3 = pair(&1, &2)` over `&0`, `IsLevyDelta0`. -/
def inSetPairFormula : Language.setTheory.BoundedFormula Empty 4 :=
  (memFormula (&1) (&3) ⊔ (&1 =' &3)) ⊓ (memFormula (&2) (&3) ⊔ (&2 =' &3)) ⊓
  ((memFormula (&1) (&2) ⊓ bdExLeOrd (&3) (inSetMulFormula.substBound ![&0, &2, &2, &4] ⊓
    inSetAddFormula.substBound ![&0, &4, &1, &3])) ⊔
   ((memFormula (&2) (&1) ⊔ (&2 =' &1)) ⊓ bdExLeOrd (&3) (bdExLeOrd (&3)
      (inSetMulFormula.substBound ![&0, &1, &1, &4] ⊓
       inSetAddFormula.substBound ![&0, &4, &1, &5] ⊓
       inSetAddFormula.substBound ![&0, &5, &2, &3]))))

theorem isLevyDelta0_inSetPairFormula : inSetPairFormula.IsLevyDelta0 :=
  ((isLevyDelta0_memFormula _ _ |>.sup (.equal _ _)).inf
    (isLevyDelta0_memFormula _ _ |>.sup (.equal _ _))).inf
    (((isLevyDelta0_memFormula _ _).inf (isLevyDelta0_bdExLeOrd _
      ((isLevyDelta0_substBound isLevyDelta0_inSetMulFormula _).inf
        (isLevyDelta0_substBound isLevyDelta0_inSetAddFormula _)))).sup
    (((isLevyDelta0_memFormula _ _).sup (.equal _ _)).inf (isLevyDelta0_bdExLeOrd _
      (isLevyDelta0_bdExLeOrd _ (((isLevyDelta0_substBound isLevyDelta0_inSetMulFormula _).inf
        (isLevyDelta0_substBound isLevyDelta0_inSetAddFormula _)).inf
        (isLevyDelta0_substBound isLevyDelta0_inSetAddFormula _))))))

private lemma realize_inSetPairFormula_iff {M : Type*} [Language.setTheory.Structure M]
    (A a b p : M) : inSetPairFormula.Realize Empty.elim ![A, a, b, p] ↔
      ordLe a p ∧ ordLe b p ∧
      ((memM a b ∧ ∃ bb : M, ordLe bb p ∧ inSetMulFormula.Realize Empty.elim ![A, b, b, bb] ∧
          inSetAddFormula.Realize Empty.elim ![A, bb, a, p]) ∨
       (ordLe b a ∧ ∃ aa : M, ordLe aa p ∧ ∃ aaa : M, ordLe aaa p ∧
          inSetMulFormula.Realize Empty.elim ![A, a, a, aa] ∧
          inSetAddFormula.Realize Empty.elim ![A, aa, a, aaa] ∧
          inSetAddFormula.Realize Empty.elim ![A, aaa, b, p])) := by
  simp only [inSetPairFormula, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    realize_memFormula, BoundedFormula.realize_bdEqual, realize_bdExLeOrd, realize_subst4,
    realize_bvar_M, fin_snoc_eq_ite, Fin.coe_ofNat_eq_mod, Nat.reduceAdd, Nat.reduceMod,
    Nat.reduceLT, dite_true, dite_false, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    vec_mk_zero, vec_mk_succ, and_assoc]

/-- Witness set `A` containing finite-ordinal addition and multiplication tables up to `N`. -/
def arithTableCovers (M : Type*) [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] (A : M) (N : ℕ) : Prop :=
  ∀ a ≤ N, ∀ b ≤ N,
    inSetAddFormula.Realize Empty.elim ![A, evalFinOrd M a, evalFinOrd M b, evalFinOrd M (a + b)] ∧
    inSetMulFormula.Realize Empty.elim ![A, evalFinOrd M a, evalFinOrd M b, evalFinOrd M (a * b)]

theorem exists_arithTableSet (M : Type*) [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] : ∀ N : ℕ, ∃ A : M, arithTableCovers M A N := by
  let cov (A : M) (a b : ℕ) :=
    inSetAddFormula.Realize Empty.elim ![A, evalFinOrd M a, evalFinOrd M b, evalFinOrd M (a + b)] ∧
    inSetMulFormula.Realize Empty.elim ![A, evalFinOrd M a, evalFinOrd M b, evalFinOrd M (a * b)]
  have hstep : ∀ (a b : ℕ) (A₀ : M), ∃ A : M, (∀ z, memM z A₀ → memM z A) ∧ cov A a b := by
    intro a b A₀
    have ha := addFormula_evalFinOrd (M := M) a b; rw [addFormula_def] at ha
    simp only [BoundedFormula.realize_ex, fin_snoc_triple] at ha; obtain ⟨t, ht⟩ := ha
    have hm := mulFormula_evalFinOrd (M := M) a b; rw [mulFormula_def] at hm
    simp only [BoundedFormula.realize_ex, fin_snoc_triple, fin_snoc_quad] at hm
    obtain ⟨f, G, hfg⟩ := hm; obtain ⟨p₁, hp₁⟩ := kp_upair f G; obtain ⟨p₂, hp₂⟩ := kp_upair t t
    obtain ⟨p₃, hp₃⟩ := kp_binUnion p₂ p₁; obtain ⟨A, hA⟩ := kp_binUnion A₀ p₃
    exact ⟨A, fun z hz ↦ (hA z).2 (Or.inl hz), (realize_inSetAddFormula_iff _ _ _ _).2
        ⟨t, (hA t).2 (Or.inr ((hp₃ t).2 (Or.inl ((hp₂ t).2 (Or.inl rfl))))), ht⟩,
      (realize_inSetMulFormula_iff _ _ _ _).2
        ⟨f, G, (hA f).2 (Or.inr ((hp₃ f).2 (Or.inr ((hp₁ f).2 (Or.inl rfl))))),
          (hA G).2 (Or.inr ((hp₃ G).2 (Or.inr ((hp₁ G).2 (Or.inr rfl))))), hfg⟩⟩
  have hmono : ∀ {A A' : M} {a b : ℕ}, (∀ z, memM z A → memM z A') → cov A a b → cov A' a b := by
    rintro A A' a b hsub ⟨ha, hm⟩
    obtain ⟨t, ht, hta⟩ := (realize_inSetAddFormula_iff _ _ _ _).1 ha
    obtain ⟨f, G, hf, hG, hmg⟩ := (realize_inSetMulFormula_iff _ _ _ _).1 hm
    exact ⟨(realize_inSetAddFormula_iff _ _ _ _).2 ⟨t, hsub t ht, hta⟩,
      (realize_inSetMulFormula_iff _ _ _ _).2 ⟨f, G, hsub f hf, hsub G hG, hmg⟩⟩
  have hrow : ∀ (a m : ℕ) (A₀ : M),
      ∃ A : M, (∀ z, memM z A₀ → memM z A) ∧ ∀ b ≤ m, cov A a b := by
    intro a m; induction m with
    | zero => intro A₀; obtain ⟨A, hsub, hc⟩ := hstep a 0 A₀
              exact ⟨A, hsub, fun b hb ↦ (Nat.le_zero.1 hb) ▸ hc⟩
    | succ m ih =>
      intro A₀; obtain ⟨A₁, hsub₁, hcov₁⟩ := ih A₀; obtain ⟨A, hsub₂, hc⟩ := hstep a (m + 1) A₁
      refine ⟨A, fun z hz ↦ hsub₂ z (hsub₁ z hz), fun b hb ↦ ?_⟩
      rcases Nat.le_succ_iff.1 hb with hb' | rfl
      · exact hmono hsub₂ (hcov₁ b hb')
      · exact hc
  intro N
  have hrect : ∀ n : ℕ, ∃ A : M, ∀ a ≤ n, ∀ b ≤ N, cov A a b := by
    intro n; induction n with
    | zero => obtain ⟨e, _⟩ := kp_empty (M := M); obtain ⟨A, _, hc⟩ := hrow 0 N e
              exact ⟨A, fun a ha b hb ↦ (Nat.le_zero.1 ha) ▸ hc b hb⟩
    | succ n ih =>
      obtain ⟨A₁, hc₁⟩ := ih; obtain ⟨A, hsub, hc₂⟩ := hrow (n + 1) N A₁
      refine ⟨A, fun a ha b hb ↦ ?_⟩
      rcases Nat.le_succ_iff.1 ha with ha' | rfl
      · exact hmono hsub (hc₁ a ha' b hb)
      · exact hc₂ b hb
  exact hrect N

private lemma inSetPair_evalFinOrd_inv {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {A x y : M} {P : ℕ}
    (h : inSetPairFormula.Realize Empty.elim ![A, x, y, evalFinOrd M P]) :
    ∃ a b : ℕ, x = evalFinOrd M a ∧ y = evalFinOrd M b ∧ Nat.pair a b = P := by
  obtain ⟨hxP, hyP, hbr⟩ := (realize_inSetPairFormula_iff A x y (evalFinOrd M P)).1 h
  obtain ⟨a, _, rfl⟩ := ordLe_evalFinOrd_iff.1 hxP; obtain ⟨b, _, rfl⟩ := ordLe_evalFinOrd_iff.1 hyP
  refine ⟨a, b, rfl, rfl, ?_⟩
  rcases hbr with ⟨hab, bb, hbbP, hmul, hadd⟩ | ⟨hba, aa, haaP, aaa, haaaP, hmul, hadd1, hadd2⟩
  · have hab' : a < b := by
      obtain ⟨k, _, hke⟩ := (mem_evalFinOrd_iff M _ b).1 hab; rwa [evalFinOrd_inj M hke]
    obtain ⟨bbn, _, rfl⟩ := ordLe_evalFinOrd_iff.1 hbbP
    have hbb_eq := evalFinOrd_inj M (mulFormula_unique (isFiniteOrdinal_evalFinOrd M b)
      (isFiniteOrdinal_evalFinOrd M b) (inSetMul_implies_mulFormula hmul)
      (mulFormula_evalFinOrd b b))
    have hp_eq := evalFinOrd_inj M (addFormula_unique (isFiniteOrdinal_evalFinOrd M a)
      (inSetAdd_implies_addFormula hadd) (addFormula_evalFinOrd bbn a))
    rw [Nat.pair]; simp [hab', ← hbb_eq, hp_eq]
  · have hba' : b ≤ a := by
      rcases hba with hlt | heq
      · obtain ⟨k, hk, hke⟩ := (mem_evalFinOrd_iff M _ a).1 hlt
        rw [evalFinOrd_inj M hke]; exact le_of_lt hk
      · rw [evalFinOrd_inj M heq]
    obtain ⟨aan, _, rfl⟩ := ordLe_evalFinOrd_iff.1 haaP
    obtain ⟨aaan, _, rfl⟩ := ordLe_evalFinOrd_iff.1 haaaP
    have haa_eq := evalFinOrd_inj M (mulFormula_unique (isFiniteOrdinal_evalFinOrd M a)
      (isFiniteOrdinal_evalFinOrd M a) (inSetMul_implies_mulFormula hmul)
      (mulFormula_evalFinOrd a a))
    have haaa_eq := evalFinOrd_inj M (addFormula_unique (isFiniteOrdinal_evalFinOrd M a)
      (inSetAdd_implies_addFormula hadd1) (addFormula_evalFinOrd aan a))
    have hp_eq := evalFinOrd_inj M (addFormula_unique (isFiniteOrdinal_evalFinOrd M b)
      (inSetAdd_implies_addFormula hadd2) (addFormula_evalFinOrd aaan b))
    rw [Nat.pair]; simp [Nat.not_lt_of_ge hba', ← haa_eq, ← haaa_eq, hp_eq]

private lemma inSetPair_evalFinOrd_inv_left {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {A y : M} {a C : ℕ}
    (h : inSetPairFormula.Realize Empty.elim ![A, evalFinOrd M a, y, evalFinOrd M C]) :
    ∃ b : ℕ, y = evalFinOrd M b ∧ C = Nat.pair a b := by
  obtain ⟨a', b, ha, hb, hc⟩ := inSetPair_evalFinOrd_inv h
  obtain rfl := evalFinOrd_inj M ha.symm; exact ⟨b, hb, hc.symm⟩

private lemma inSetPair_evalFinOrd_inv_both {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {A : M} {a b C : ℕ}
    (h : inSetPairFormula.Realize Empty.elim ![A, evalFinOrd M a, evalFinOrd M b, evalFinOrd M C]) :
    C = Nat.pair a b := by
  obtain ⟨_, hb, hc⟩ := inSetPair_evalFinOrd_inv_left h
  obtain rfl := evalFinOrd_inj M hb.symm; exact hc

private lemma inSetPair_evalFinOrd {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {A : M} {N a b : ℕ} (hA : arithTableCovers M A N)
    (hle : Nat.pair a b ≤ N) :
    inSetPairFormula.Realize Empty.elim
      ![A, evalFinOrd M a, evalFinOrd M b, evalFinOrd M (Nat.pair a b)] := by
  have ⟨haP, hbP⟩ := le_pair_left_right a b
  refine (realize_inSetPairFormula_iff A _ _ _).2
    ⟨ordLe_evalFinOrd_iff.2 ⟨a, haP, rfl⟩, ordLe_evalFinOrd_iff.2 ⟨b, hbP, rfl⟩, ?_⟩
  by_cases hab : a < b
  · have hp : b * b + a = Nat.pair a b := by rw [Nat.pair]; simp [hab]
    have hbb : b * b ≤ Nat.pair a b := by omega
    refine Or.inl ⟨mem_evalFinOrd_of_lt hab, evalFinOrd M (b * b),
      ordLe_evalFinOrd_iff.2 ⟨b * b, hbb, rfl⟩, (hA b (le_trans hbP hle) b (le_trans hbP hle)).2,
      by simpa [hp] using (hA (b * b) (le_trans hbb hle) a (le_trans haP hle)).1⟩
  · have hp : a * a + a + b = Nat.pair a b := by rw [Nat.pair]; simp [hab]
    have haa : a * a ≤ Nat.pair a b := by omega
    have haaa : a * a + a ≤ Nat.pair a b := by omega
    refine Or.inr ⟨ordLe_evalFinOrd_iff.2 ⟨b, Nat.le_of_not_lt hab, rfl⟩, evalFinOrd M (a * a),
      ordLe_evalFinOrd_iff.2 ⟨a * a, haa, rfl⟩, evalFinOrd M (a * a + a),
      ordLe_evalFinOrd_iff.2 ⟨a * a + a, haaa, rfl⟩,
      (hA a (le_trans haP hle) a (le_trans haP hle)).2,
      (hA (a * a) (le_trans haa hle) a (le_trans haP hle)).1,
      by simpa [hp] using (hA (a * a + a) (le_trans haaa hle) b (le_trans hbP hle)).1⟩

/-- Concrete finite-ordinal predicate `&0 = n`, `IsLevyDelta0`. -/
def isNatConst : ℕ → Language.setTheory.BoundedFormula Empty 1
  | 0 => isEmptyFormula
  | n + 1 => bdExMem (&0) ((isNatConst n).substBound ![&1] ⊓ isSuccFormula.substBound ![&1, &0])

theorem isLevyDelta0_isNatConst : ∀ n : ℕ, (isNatConst n).IsLevyDelta0
  | 0 => isLevyDelta0_isEmptyFormula
  | n + 1 => .bdExMem _ ((isLevyDelta0_substBound (isLevyDelta0_isNatConst n) _).inf
      (isLevyDelta0_substBound isLevyDelta0_isSuccFormula _))

theorem realize_isSucc_evalFinOrd_iff {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] (n : ℕ) (x : M) :
    isSuccFormula.Realize Empty.elim ![evalFinOrd M n, x] ↔ x = evalFinOrd M (n + 1) :=
  ⟨fun hs ↦ kp_ext fun z ↦ (((realize_isSuccFormula_iff _ _).1 hs z).trans
    ((realize_isSuccFormula_iff _ _).1 (evalFinOrd_succ_spec M n) z).symm),
   fun h ↦ h ▸ evalFinOrd_succ_spec M n⟩

theorem realize_isNatConst_iff {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] :
    ∀ (n : ℕ) (x : M), (isNatConst n).Realize Empty.elim ![x] ↔ x = evalFinOrd M n
  | 0, x => by
    rw [isNatConst, realize_isEmptyFormula_iff]
    exact ⟨fun h ↦ kp_ext fun z ↦ ⟨fun hz ↦ absurd hz (h z),
      fun hz ↦ absurd hz (evalFinOrd_zero_empty M z)⟩, fun h ↦ h ▸ evalFinOrd_zero_empty M⟩
  | n + 1, x => by
    simp only [isNatConst, realize_bdExMem, BoundedFormula.realize_inf, realize_subst1,
      realize_subst2, realize_bvar_M, fin_snoc_single]
    refine ⟨fun ⟨y, _, hy, hys⟩ ↦ ?_, fun h ↦ ?_⟩
    · obtain rfl := (realize_isNatConst_iff n y).1 hy
      exact (realize_isSucc_evalFinOrd_iff n x).1 hys
    · subst h; exact ⟨evalFinOrd M n, mem_evalFinOrd_of_lt (Nat.lt_succ_self n),
        (realize_isNatConst_iff n _).2 rfl, evalFinOrd_succ_spec M n⟩

/-- List-cons code predicate `&3 = Nat.pair &1 &2 + 1` over `&0`, `IsLevyDelta0`. -/
def inSetConsFormula : Language.setTheory.BoundedFormula Empty 4 :=
  bdExMem (&3) (inSetPairFormula.substBound ![&0, &1, &2, &4] ⊓ isSuccFormula.substBound ![&4, &3])

theorem isLevyDelta0_inSetConsFormula : inSetConsFormula.IsLevyDelta0 :=
  .bdExMem _ ((isLevyDelta0_substBound isLevyDelta0_inSetPairFormula _).inf
    (isLevyDelta0_substBound isLevyDelta0_isSuccFormula _))

private lemma inSetCons_evalFinOrd_inv {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {A x y : M} {C : ℕ}
    (h : inSetConsFormula.Realize Empty.elim ![A, x, y, evalFinOrd M C]) :
    ∃ a b : ℕ, x = evalFinOrd M a ∧ y = evalFinOrd M b ∧ C = Nat.pair a b + 1 := by
  simp only [inSetConsFormula, realize_bdExMem, BoundedFormula.realize_inf, realize_subst4,
    realize_subst2, realize_bvar_M, fin_snoc_quad] at h
  obtain ⟨p, hpm, hp, hs⟩ := h; obtain ⟨pn, _, rfl⟩ := (mem_evalFinOrd_iff M p C).1 hpm
  obtain ⟨a, b, rfl, rfl, hpair⟩ := inSetPair_evalFinOrd_inv hp
  exact ⟨a, b, rfl, rfl, (evalFinOrd_inj M ((realize_isSucc_evalFinOrd_iff pn _).1 hs)).trans
    (congrArg (· + 1) hpair.symm)⟩

private lemma inSetCons_evalFinOrd {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {A : M} {N a b : ℕ} (hA : arithTableCovers M A N)
    (hle : Nat.pair a b + 1 ≤ N) :
    inSetConsFormula.Realize Empty.elim
      ![A, evalFinOrd M a, evalFinOrd M b, evalFinOrd M (Nat.pair a b + 1)] := by
  simp only [inSetConsFormula, realize_bdExMem, BoundedFormula.realize_inf, realize_subst4,
    realize_subst2, realize_bvar_M, fin_snoc_quad]
  exact ⟨evalFinOrd M (Nat.pair a b), mem_evalFinOrd_of_lt (Nat.lt_succ_self _),
    inSetPair_evalFinOrd hA (Nat.le_of_succ_le hle),
    (realize_isSucc_evalFinOrd_iff (Nat.pair a b) _).2 rfl⟩

/-- Variable code predicate `tc = varCode (2 * i + 1)` over `A`, `IsLevyDelta0`. -/
def isVarCodeFormula : Language.setTheory.BoundedFormula Empty 3 :=
  (memFormula (&2) (&1) ⊔ (&2 =' &1)) ⊓
  bdExLeOrd (&1) (bdExLeOrd (&1) (bdExLeOrd (&1) (bdExLeOrd (&1)
    ((isNatConst 0).substBound ![&5] ⊓ (isNatConst 1).substBound ![&6] ⊓
     inSetAddFormula.substBound ![&0, &2, &2, &4] ⊓
     inSetAddFormula.substBound ![&0, &4, &6, &3] ⊓
     inSetPairFormula.substBound ![&0, &5, &3, &1]))))

theorem isLevyDelta0_isVarCodeFormula : isVarCodeFormula.IsLevyDelta0 :=
  (isLevyDelta0_memFormula _ _ |>.sup (.equal _ _)).inf
    (isLevyDelta0_bdExLeOrd _ (isLevyDelta0_bdExLeOrd _ (isLevyDelta0_bdExLeOrd _
      (isLevyDelta0_bdExLeOrd _ ((((isLevyDelta0_substBound (isLevyDelta0_isNatConst 0) _).inf
        (isLevyDelta0_substBound (isLevyDelta0_isNatConst 1) _)).inf
        (isLevyDelta0_substBound isLevyDelta0_inSetAddFormula _)).inf
        (isLevyDelta0_substBound isLevyDelta0_inSetAddFormula _) |>.inf
        (isLevyDelta0_substBound isLevyDelta0_inSetPairFormula _))))))

private lemma isVarCode_evalFinOrd_inv {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {A i : M} {TC : ℕ}
    (h : isVarCodeFormula.Realize Empty.elim ![A, evalFinOrd M TC, i]) :
    ∃ iv : ℕ, i = evalFinOrd M iv ∧ TC = varCode (2 * iv + 1) := by
  simp only [isVarCodeFormula, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    realize_memFormula, BoundedFormula.realize_bdEqual, realize_bdExLeOrd, realize_subst1,
    realize_subst4, realize_bvar_M, fin_snoc_eq_ite, Fin.coe_ofNat_eq_mod, Nat.reduceAdd,
    Nat.reduceMod, Nat.reduceLT, dite_true, dite_false, vec_mk_zero, vec_mk_succ] at h
  rcases h with ⟨hi, _, _, twoi, htwoi, zero, _, one, _, ⟨⟨⟨⟨hz, ho⟩, ha1⟩, ha2⟩, hp⟩⟩
  obtain ⟨iv, _, rfl⟩ := ordLe_evalFinOrd_iff.1 hi
  obtain ⟨twoin, _, rfl⟩ := ordLe_evalFinOrd_iff.1 htwoi
  obtain rfl := (realize_isNatConst_iff 0 zero).1 hz
  obtain rfl := (realize_isNatConst_iff 1 one).1 ho
  obtain ⟨_, rfl, hpair⟩ := inSetPair_evalFinOrd_inv_left hp
  have htwoi_eq := evalFinOrd_inj M (addFormula_unique (isFiniteOrdinal_evalFinOrd M iv)
    (inSetAdd_implies_addFormula ha1) (addFormula_evalFinOrd iv iv))
  have hv_eq := evalFinOrd_inj M (addFormula_unique (isFiniteOrdinal_evalFinOrd M 1)
    (inSetAdd_implies_addFormula ha2) (addFormula_evalFinOrd twoin 1))
  exact ⟨iv, rfl, by rw [varCode_def, hpair, hv_eq, htwoi_eq, two_mul]⟩

private lemma isVarCode_evalFinOrd {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {A : M} {N i : ℕ} (hA : arithTableCovers M A N)
    (hle : varCode (2 * i + 1) ≤ N) :
    isVarCodeFormula.Realize Empty.elim
      ![A, evalFinOrd M (varCode (2 * i + 1)), evalFinOrd M i] := by
  have hvle : 2 * i + 1 ≤ varCode (2 * i + 1) := by
    simpa [varCode_def] using (le_pair_left_right 0 (2 * i + 1)).2
  simp only [isVarCodeFormula, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    realize_memFormula, BoundedFormula.realize_bdEqual, realize_bdExLeOrd, realize_subst1,
    realize_subst4, realize_bvar_M, fin_snoc_eq_ite, Fin.coe_ofNat_eq_mod, Nat.reduceAdd,
    Nat.reduceMod, Nat.reduceLT, dite_true, dite_false, vec_mk_zero, vec_mk_succ]
  exact ⟨ordLe_evalFinOrd_iff.2 ⟨i, by omega, rfl⟩,
    evalFinOrd M (2 * i + 1), ordLe_evalFinOrd_iff.2 ⟨2 * i + 1, hvle, rfl⟩,
    evalFinOrd M (2 * i), ordLe_evalFinOrd_iff.2 ⟨2 * i, by omega, rfl⟩,
    evalFinOrd M 0, ordLe_evalFinOrd_iff.2 ⟨0, Nat.zero_le _, rfl⟩,
    evalFinOrd M 1, ordLe_evalFinOrd_iff.2 ⟨1, by omega, rfl⟩,
    ⟨⟨⟨⟨(realize_isNatConst_iff 0 _).2 rfl, (realize_isNatConst_iff 1 _).2 rfl⟩,
      by simpa [two_mul] using (hA i (by omega) i (by omega)).1⟩,
      (hA (2 * i) (by omega) 1 (by omega)).1⟩,
      inSetPair_evalFinOrd hA (a := 0) (b := 2 * i + 1) (by simpa [varCode_def] using hle)⟩⟩

/-- Equality code predicate `c = equalCode (varCode (2*i+1)) (varCode (2*j+1))`, `IsLevyDelta0`. -/
def isEqCodeFormula : Language.setTheory.BoundedFormula Empty 4 :=
  bdExMem (&1) (bdExMem (&1) (bdExMem (&1) (bdExMem (&1)
    ((isNatConst 1).substBound ![&4] ⊓ inSetPairFormula.substBound ![&0, &6, &7, &5] ⊓
     inSetPairFormula.substBound ![&0, &4, &5, &1] ⊓
     isVarCodeFormula.substBound ![&0, &6, &2] ⊓ isVarCodeFormula.substBound ![&0, &7, &3]))))

theorem isLevyDelta0_isEqCodeFormula : isEqCodeFormula.IsLevyDelta0 :=
  .bdExMem _ (.bdExMem _ (.bdExMem _ (.bdExMem _
    ((((isLevyDelta0_substBound (isLevyDelta0_isNatConst 1) _).inf
      (isLevyDelta0_substBound isLevyDelta0_inSetPairFormula _)).inf
      (isLevyDelta0_substBound isLevyDelta0_inSetPairFormula _)).inf
      (isLevyDelta0_substBound isLevyDelta0_isVarCodeFormula _) |>.inf
      (isLevyDelta0_substBound isLevyDelta0_isVarCodeFormula _)))))

theorem isEqCode_evalFinOrd_inv {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {A i j : M} {C : ℕ}
    (h : isEqCodeFormula.Realize Empty.elim ![A, evalFinOrd M C, i, j]) :
    ∃ iv jv : ℕ, i = evalFinOrd M iv ∧ j = evalFinOrd M jv ∧
      C = equalCode (varCode (2 * iv + 1)) (varCode (2 * jv + 1)) := by
  simp only [isEqCodeFormula, realize_bdExMem, BoundedFormula.realize_inf, realize_subst1,
    realize_subst3, realize_subst4, realize_bvar_M, fin_snoc_eq_ite, Fin.coe_ofNat_eq_mod,
    Nat.reduceAdd, Nat.reduceMod, Nat.reduceLT, dite_true, dite_false,
    vec_mk_zero, vec_mk_succ] at h
  obtain ⟨one, _, body, hbm, ti, htim, tj, htjm, ⟨⟨⟨⟨ho, hp1⟩, hp2⟩, hvi⟩, hvj⟩⟩ := h
  obtain rfl := (realize_isNatConst_iff 1 one).1 ho
  obtain ⟨_, _, rfl⟩ := (mem_evalFinOrd_iff M body C).1 hbm
  obtain ⟨_, _, rfl⟩ := (mem_evalFinOrd_iff M ti C).1 htim
  obtain ⟨_, _, rfl⟩ := (mem_evalFinOrd_iff M tj C).1 htjm
  obtain ⟨iv, rfl, rfl⟩ := isVarCode_evalFinOrd_inv hvi
  obtain ⟨jv, rfl, rfl⟩ := isVarCode_evalFinOrd_inv hvj
  exact ⟨iv, jv, rfl, rfl, by rw [equalCode_def, inSetPair_evalFinOrd_inv_both hp2,
    inSetPair_evalFinOrd_inv_both hp1]⟩

theorem isEqCode_evalFinOrd {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {A : M} {N k : ℕ} (i j : Fin k) (hA : arithTableCovers M A N)
    (hle : encodeBoundedFormula (BoundedFormula.equal
      (&i : Language.setTheory.Term (Empty ⊕ Fin k)) (&j)) ≤ N) :
    isEqCodeFormula.Realize Empty.elim ![A, evalFinOrd M (encodeBoundedFormula
      (BoundedFormula.equal (&i : Language.setTheory.Term (Empty ⊕ Fin k)) (&j))),
      evalFinOrd M i.val, evalFinOrd M j.val] := by
  have hcode : encodeBoundedFormula (BoundedFormula.equal
      (&i : Language.setTheory.Term (Empty ⊕ Fin k)) (&j)) =
      equalCode (varCode (2 * i.val + 1)) (varCode (2 * j.val + 1)) := by
    have hi : Encodable.encode (Sum.inr i : Empty ⊕ Fin k) = 2 * i.val + 1 := rfl
    have hj : Encodable.encode (Sum.inr j : Empty ⊕ Fin k) = 2 * j.val + 1 := rfl
    simp [encodeBoundedFormula_equal, encodeTerm_var, varCode_def, hi, hj]
  rw [hcode] at hle ⊢
  set ti := varCode (2 * i.val + 1); set tj := varCode (2 * j.val + 1); set body := Nat.pair ti tj
  have hti_lt : ti < body := (lt_pair_pos (varCode_pos i.val) (varCode_pos j.val)).1
  have htj_lt : tj < body := (lt_pair_pos (varCode_pos i.val) (varCode_pos j.val)).2
  have hbody_lt : body < equalCode ti tj :=
    (lt_pair_pos le_rfl (le_trans (varCode_pos i.val) (le_of_lt hti_lt))).2
  simp only [isEqCodeFormula, realize_bdExMem, BoundedFormula.realize_inf, realize_subst1,
    realize_subst3, realize_subst4, realize_bvar_M, fin_snoc_eq_ite, Fin.coe_ofNat_eq_mod,
    Nat.reduceAdd, Nat.reduceMod, Nat.reduceLT, dite_true, dite_false, vec_mk_zero, vec_mk_succ]
  exact ⟨evalFinOrd M 1, mem_evalFinOrd_of_lt (by omega),
    evalFinOrd M body, mem_evalFinOrd_of_lt hbody_lt,
    evalFinOrd M ti, mem_evalFinOrd_of_lt (lt_trans hti_lt hbody_lt),
    evalFinOrd M tj, mem_evalFinOrd_of_lt (lt_trans htj_lt hbody_lt),
    ⟨⟨⟨⟨(realize_isNatConst_iff 1 _).2 rfl,
        inSetPair_evalFinOrd hA (le_trans (le_of_lt hbody_lt) hle)⟩,
        inSetPair_evalFinOrd hA (by simpa [equalCode_def] using hle)⟩,
        isVarCode_evalFinOrd hA (le_trans (le_of_lt (lt_trans hti_lt hbody_lt)) hle)⟩,
        isVarCode_evalFinOrd hA (le_trans (le_of_lt (lt_trans htj_lt hbody_lt)) hle)⟩⟩

/-- Membership code predicate `c = encode (memFormula (&i) (&j))`, `IsLevyDelta0`. -/
def isMemCodeFormula : Language.setTheory.BoundedFormula Empty 4 :=
  bdExMem (&1) (bdExMem (&1) (bdExMem (&1) (bdExMem (&1)
    (bdExMem (&1) (bdExMem (&1) (bdExMem (&1) (bdExMem (&1)
      ((isNatConst 0).substBound ![&4] ⊓ (isNatConst 2).substBound ![&5] ⊓
       isVarCodeFormula.substBound ![&0, &6, &2] ⊓ isVarCodeFormula.substBound ![&0, &7, &3] ⊓
       inSetConsFormula.substBound ![&0, &7, &4, &8] ⊓
       inSetConsFormula.substBound ![&0, &6, &8, &9] ⊓
       inSetPairFormula.substBound ![&0, &4, &9, &10] ⊓
       inSetPairFormula.substBound ![&0, &5, &10, &11] ⊓
       inSetPairFormula.substBound ![&0, &5, &11, &1]))))))))

theorem isLevyDelta0_isMemCodeFormula : isMemCodeFormula.IsLevyDelta0 :=
  .bdExMem _ (.bdExMem _ (.bdExMem _ (.bdExMem _ (.bdExMem _ (.bdExMem _ (.bdExMem _ (.bdExMem _
    ((((((((isLevyDelta0_substBound (isLevyDelta0_isNatConst 0) _).inf
      (isLevyDelta0_substBound (isLevyDelta0_isNatConst 2) _)).inf
      (isLevyDelta0_substBound isLevyDelta0_isVarCodeFormula _)).inf
      (isLevyDelta0_substBound isLevyDelta0_isVarCodeFormula _)).inf
      (isLevyDelta0_substBound isLevyDelta0_inSetConsFormula _)).inf
      (isLevyDelta0_substBound isLevyDelta0_inSetConsFormula _)).inf
      (isLevyDelta0_substBound isLevyDelta0_inSetPairFormula _)).inf
      (isLevyDelta0_substBound isLevyDelta0_inSetPairFormula _) |>.inf
      (isLevyDelta0_substBound isLevyDelta0_inSetPairFormula _)))))))))

theorem isMemCode_evalFinOrd_inv {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {A i j : M} {C : ℕ}
    (h : isMemCodeFormula.Realize Empty.elim ![A, evalFinOrd M C, i, j]) :
    ∃ iv jv : ℕ, i = evalFinOrd M iv ∧ j = evalFinOrd M jv ∧
      C = relCode 2 0 (Encodable.encode [varCode (2 * iv + 1), varCode (2 * jv + 1)]) := by
  simp only [isMemCodeFormula, realize_bdExMem, BoundedFormula.realize_inf, realize_subst1,
    realize_subst3, realize_subst4, realize_bvar_M, fin_snoc_eq_ite, Fin.coe_ofNat_eq_mod,
    Nat.reduceAdd, Nat.reduceMod, Nat.reduceLT, dite_true, dite_false,
    vec_mk_zero, vec_mk_succ] at h
  obtain ⟨z, _, tw, _, ti, hti, tj, htj, l1, hl1, l2, hl2, p3, hp3, p4, hp4,
    ⟨⟨⟨⟨⟨⟨⟨⟨hz, htw⟩, hvi⟩, hvj⟩, h_l1⟩, h_l2⟩, h_p3⟩, h_p4⟩, h_c⟩⟩ := h
  obtain rfl := (realize_isNatConst_iff 0 z).1 hz; obtain rfl := (realize_isNatConst_iff 2 tw).1 htw
  obtain ⟨_, _, rfl⟩ := (mem_evalFinOrd_iff M ti C).1 hti
  obtain ⟨_, _, rfl⟩ := (mem_evalFinOrd_iff M tj C).1 htj
  obtain ⟨_, _, rfl⟩ := (mem_evalFinOrd_iff M l1 C).1 hl1
  obtain ⟨_, _, rfl⟩ := (mem_evalFinOrd_iff M l2 C).1 hl2
  obtain ⟨_, _, rfl⟩ := (mem_evalFinOrd_iff M p3 C).1 hp3
  obtain ⟨_, _, rfl⟩ := (mem_evalFinOrd_iff M p4 C).1 hp4
  obtain ⟨iv, rfl, rfl⟩ := isVarCode_evalFinOrd_inv hvi
  obtain ⟨jv, rfl, rfl⟩ := isVarCode_evalFinOrd_inv hvj
  obtain ⟨_, _, ha2, hb2, hl2_eq⟩ := inSetCons_evalFinOrd_inv h_l2
  obtain rfl := evalFinOrd_inj M ha2.symm; obtain rfl := evalFinOrd_inj M hb2.symm
  obtain ⟨_, _, ha1, hb1, hl1_eq⟩ := inSetCons_evalFinOrd_inv h_l1
  obtain rfl := evalFinOrd_inj M ha1.symm; obtain rfl := evalFinOrd_inj M hb1.symm
  exact ⟨iv, jv, rfl, rfl, by rw [relCode_def, inSetPair_evalFinOrd_inv_both h_c,
    inSetPair_evalFinOrd_inv_both h_p4, inSetPair_evalFinOrd_inv_both h_p3, hl2_eq, hl1_eq]; rfl⟩

theorem isMemCode_evalFinOrd {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {A : M} {N k : ℕ} (i j : Fin k) (hA : arithTableCovers M A N)
    (hle : encodeBoundedFormula (BoundedFormula.rel Language.setTheory.memSymb
      ![(&i : Language.setTheory.Term (Empty ⊕ Fin k)), (&j)]) ≤ N) :
    isMemCodeFormula.Realize Empty.elim ![A, evalFinOrd M (encodeBoundedFormula
      (BoundedFormula.rel Language.setTheory.memSymb
        ![(&i : Language.setTheory.Term (Empty ⊕ Fin k)), (&j)])),
      evalFinOrd M i.val, evalFinOrd M j.val] := by
  have hcode : encodeBoundedFormula (BoundedFormula.rel Language.setTheory.memSymb
      ![(&i : Language.setTheory.Term (Empty ⊕ Fin k)), (&j)]) =
      relCode 2 0 (Encodable.encode [varCode (2 * i.val + 1), varCode (2 * j.val + 1)]) := by
    have hi : Encodable.encode (Sum.inr i : Empty ⊕ Fin k) = 2 * i.val + 1 := rfl
    have hj : Encodable.encode (Sum.inr j : Empty ⊕ Fin k) = 2 * j.val + 1 := rfl
    simp [encodeBoundedFormula_rel, encodeRel_setTheory_memSymb, varCode_def, hi, hj]
  rw [hcode] at hle ⊢
  set ti := varCode (2 * i.val + 1); set tj := varCode (2 * j.val + 1)
  set l1 := Nat.pair tj 0 + 1; set l2 := Nat.pair ti l1 + 1
  set p3 := Nat.pair 0 l2; set p4 := Nat.pair 2 p3; set c := Nat.pair 2 p4
  have henc : relCode 2 0 (Encodable.encode [ti, tj]) = c := rfl; rw [henc] at hle ⊢
  have htj_lt : tj ≤ l1 := by have := (le_pair_left_right tj 0).1; omega
  have hti_lt : ti ≤ l2 := by have := (le_pair_left_right ti l1).1; omega
  have hl1_lt : l1 ≤ l2 := by have := (le_pair_left_right ti l1).2; omega
  have hl2_lt : l2 ≤ p3 := (le_pair_left_right 0 l2).2
  have hp3_lt : p3 < p4 := (lt_pair_pos (by omega) (by omega)).2
  have hp4_lt : p4 < c := (lt_pair_pos (by omega) (by omega)).2
  have h2_lt : 2 < c := lt_trans (lt_pair_pos (by omega) (by omega)).1 hp4_lt
  simp only [isMemCodeFormula, realize_bdExMem, BoundedFormula.realize_inf, realize_subst1,
    realize_subst3, realize_subst4, realize_bvar_M, fin_snoc_eq_ite, Fin.coe_ofNat_eq_mod,
    Nat.reduceAdd, Nat.reduceMod, Nat.reduceLT, dite_true, dite_false, vec_mk_zero, vec_mk_succ]
  exact ⟨evalFinOrd M 0, mem_evalFinOrd_of_lt (by omega),
    evalFinOrd M 2, mem_evalFinOrd_of_lt h2_lt, evalFinOrd M ti, mem_evalFinOrd_of_lt (by omega),
    evalFinOrd M tj, mem_evalFinOrd_of_lt (by omega),
    evalFinOrd M l1, mem_evalFinOrd_of_lt (by omega),
    evalFinOrd M l2, mem_evalFinOrd_of_lt (by omega),
    evalFinOrd M p3, mem_evalFinOrd_of_lt (lt_trans hp3_lt hp4_lt),
    evalFinOrd M p4, mem_evalFinOrd_of_lt hp4_lt,
    ⟨⟨⟨⟨⟨⟨⟨⟨(realize_isNatConst_iff 0 _).2 rfl, (realize_isNatConst_iff 2 _).2 rfl⟩,
      isVarCode_evalFinOrd hA (by omega)⟩, isVarCode_evalFinOrd hA (by omega)⟩,
      inSetCons_evalFinOrd hA (by omega)⟩, inSetCons_evalFinOrd hA (by omega)⟩,
      inSetPair_evalFinOrd hA (by omega)⟩, inSetPair_evalFinOrd hA (by omega)⟩,
      inSetPair_evalFinOrd hA hle⟩⟩

/-- Implication code predicate `c = impCode c₁ c₂`, `IsLevyDelta0`. -/
def isImpCodeFormula : Language.setTheory.BoundedFormula Empty 4 :=
  memFormula (&2) (&1) ⊓ memFormula (&3) (&1) ⊓
  bdExMem (&1) (bdExMem (&1)
    ((isNatConst 3).substBound ![&4] ⊓ inSetPairFormula.substBound ![&0, &2, &3, &5] ⊓
     inSetPairFormula.substBound ![&0, &4, &5, &1]))

theorem isLevyDelta0_isImpCodeFormula : isImpCodeFormula.IsLevyDelta0 :=
  ((isLevyDelta0_memFormula _ _).inf (isLevyDelta0_memFormula _ _)).inf
    (.bdExMem _ (.bdExMem _ (((isLevyDelta0_substBound (isLevyDelta0_isNatConst 3) _).inf
      (isLevyDelta0_substBound isLevyDelta0_inSetPairFormula _)).inf
      (isLevyDelta0_substBound isLevyDelta0_inSetPairFormula _))))

theorem isImpCode_evalFinOrd_inv {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {A c₁ c₂ : M} {C : ℕ}
    (h : isImpCodeFormula.Realize Empty.elim ![A, evalFinOrd M C, c₁, c₂]) :
    ∃ a b : ℕ, c₁ = evalFinOrd M a ∧ c₂ = evalFinOrd M b ∧ C = impCode a b := by
  simp only [isImpCodeFormula, BoundedFormula.realize_inf, realize_memFormula, realize_bdExMem,
    realize_subst1, realize_subst4, realize_bvar_M, fin_snoc_eq_ite, Fin.coe_ofNat_eq_mod,
    Nat.reduceAdd, Nat.reduceMod, Nat.reduceLT, dite_true, dite_false,
    vec_mk_zero, vec_mk_succ] at h
  obtain ⟨⟨_, _⟩, th, _, b, hb, ⟨hth, hpb⟩, hpc⟩ := h
  obtain rfl := (realize_isNatConst_iff 3 th).1 hth
  obtain ⟨_, _, rfl⟩ := (mem_evalFinOrd_iff M b C).1 hb
  obtain ⟨a, b', ha, hb', hp2⟩ := inSetPair_evalFinOrd_inv hpb
  exact ⟨a, b', ha, hb', by rw [impCode_def, inSetPair_evalFinOrd_inv_both hpc, hp2]⟩

theorem lt_impCode_body (c₁ c₂ : ℕ) :
    Nat.pair c₁ c₂ < impCode c₁ c₂ ∧ 3 < impCode c₁ c₂ := by
  set p := Nat.pair c₁ c₂; rw [impCode_def, Nat.pair]
  split_ifs with h <;> constructor <;> nlinarith

theorem isImpCode_evalFinOrd {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {A : M} {N c₁ c₂ : ℕ} (hA : arithTableCovers M A N)
    (hle : impCode c₁ c₂ ≤ N) :
    isImpCodeFormula.Realize Empty.elim
      ![A, evalFinOrd M (impCode c₁ c₂), evalFinOrd M c₁, evalFinOrd M c₂] := by
  set b := Nat.pair c₁ c₂; obtain ⟨hb_lt, h3_lt⟩ := lt_impCode_body c₁ c₂
  simp only [isImpCodeFormula, BoundedFormula.realize_inf, realize_memFormula, realize_bdExMem,
    realize_subst1, realize_subst4, realize_bvar_M, fin_snoc_eq_ite, Fin.coe_ofNat_eq_mod,
    Nat.reduceAdd, Nat.reduceMod, Nat.reduceLT, dite_true, dite_false, vec_mk_zero, vec_mk_succ]
  exact ⟨⟨mem_evalFinOrd_of_lt (lt_impCode_left c₁ c₂),
      mem_evalFinOrd_of_lt (lt_impCode_right c₁ c₂)⟩,
    evalFinOrd M 3, mem_evalFinOrd_of_lt h3_lt, evalFinOrd M b, mem_evalFinOrd_of_lt hb_lt,
    ⟨(realize_isNatConst_iff 3 _).2 rfl, inSetPair_evalFinOrd hA (le_trans (le_of_lt hb_lt) hle)⟩,
    inSetPair_evalFinOrd hA (by simpa [impCode_def] using hle)⟩

/-- Bounded universal quantifier code predicate `c = encode (bdAllMem (&j) ψ)`, `IsLevyDelta0`. -/
def isBdAllCodeFormula : Language.setTheory.BoundedFormula Empty 5 :=
  memFormula (&3) (&2) ⊓ memFormula (&4) (&1) ⊓
  bdExMem (&1) (bdExMem (&1) (bdExMem (&1)
    ((isNatConst 4).substBound ![&5] ⊓ isMemCodeFormula.substBound ![&0, &6, &2, &3] ⊓
     isImpCodeFormula.substBound ![&0, &7, &6, &4] ⊓
     inSetPairFormula.substBound ![&0, &5, &7, &1])))

theorem isLevyDelta0_isBdAllCodeFormula : isBdAllCodeFormula.IsLevyDelta0 :=
  ((isLevyDelta0_memFormula _ _).inf (isLevyDelta0_memFormula _ _)).inf
    (.bdExMem _ (.bdExMem _ (.bdExMem _
      (((isLevyDelta0_substBound (isLevyDelta0_isNatConst 4) _).inf
        (isLevyDelta0_substBound isLevyDelta0_isMemCodeFormula _)).inf
        (isLevyDelta0_substBound isLevyDelta0_isImpCodeFormula _) |>.inf
        (isLevyDelta0_substBound isLevyDelta0_inSetPairFormula _)))))

theorem isBdAllCode_evalFinOrd_inv {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {A k j c₀ : M} {C : ℕ}
    (h : isBdAllCodeFormula.Realize Empty.elim ![A, evalFinOrd M C, k, j, c₀]) :
    ∃ kv jv c0v : ℕ, jv < kv ∧ k = evalFinOrd M kv ∧ j = evalFinOrd M jv ∧ c₀ = evalFinOrd M c0v ∧
      C = allCode (impCode (relCode 2 0 (Encodable.encode
        [varCode (2 * kv + 1), varCode (2 * jv + 1)])) c0v) := by
  simp only [isBdAllCodeFormula, BoundedFormula.realize_inf, realize_memFormula, realize_bdExMem,
    realize_subst1, realize_subst4, realize_bvar_M, fin_snoc_eq_ite, Fin.coe_ofNat_eq_mod,
    Nat.reduceAdd, Nat.reduceMod, Nat.reduceLT, dite_true, dite_false,
    vec_mk_zero, vec_mk_succ] at h
  obtain ⟨⟨hjk, _⟩, fo, _, atm, hatm, b2, hb2, ⟨⟨⟨hfo, hm⟩, himp⟩, hpc⟩⟩ := h
  obtain rfl := (realize_isNatConst_iff 4 fo).1 hfo
  obtain ⟨_, _, rfl⟩ := (mem_evalFinOrd_iff M atm C).1 hatm
  obtain ⟨_, _, rfl⟩ := (mem_evalFinOrd_iff M b2 C).1 hb2
  obtain ⟨atmn', c0v, hatm', hc0, hp_b2⟩ := isImpCode_evalFinOrd_inv himp
  obtain rfl := evalFinOrd_inj M hatm'.symm
  obtain ⟨kv, jv, rfl, rfl, hmem_code⟩ := isMemCode_evalFinOrd_inv hm
  obtain ⟨jn, hjn, hje⟩ := (mem_evalFinOrd_iff M _ kv).1 hjk; obtain rfl := evalFinOrd_inj M hje
  exact ⟨kv, jv, c0v, hjn, rfl, rfl, hc0,
    by rw [allCode_def, inSetPair_evalFinOrd_inv_both hpc, hp_b2, hmem_code]⟩

theorem isBdAllCode_evalFinOrd {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {A : M} {N k : ℕ} (j : Fin k)
    (ψ : Language.setTheory.BoundedFormula Empty (k + 1)) (hA : arithTableCovers M A N)
    (hle : encodeBoundedFormula (bdAllMem (&j) ψ) ≤ N) :
    isBdAllCodeFormula.Realize Empty.elim
      ![A, evalFinOrd M (encodeBoundedFormula (bdAllMem (&j) ψ)),
        evalFinOrd M k, evalFinOrd M j.val, evalFinOrd M (encodeBoundedFormula ψ)] := by
  have hk' : Encodable.encode (Fin.last k) = k := rfl
  have hj' : Encodable.encode j.castSucc = j.val := rfl
  have hcode : encodeBoundedFormula (bdAllMem (&j) ψ) =
      allCode (impCode (relCode 2 0 (Encodable.encode
        [varCode (2 * k + 1), varCode (2 * j.val + 1)])) (encodeBoundedFormula ψ)) := by
    have hk : Encodable.encode (Sum.inr (Fin.last k) : Empty ⊕ Fin (k + 1)) = 2 * k + 1 := rfl
    have hj :
        Encodable.encode (Sum.inr (Fin.castSucc j) : Empty ⊕ Fin (k + 1)) = 2 * j.val + 1 := rfl
    rw [bdAllMem_def, encodeBoundedFormula_all, encodeBoundedFormula_imp, encodeBoundedFormula_rel]
    simp [encodeRel_setTheory_memSymb, varCode_def, hk, hj, allCode_def, impCode_def]
  rw [hcode] at hle ⊢
  set atm := relCode 2 0 (Encodable.encode [varCode (2 * k + 1), varCode (2 * j.val + 1)])
  set c₀ := encodeBoundedFormula ψ; set b2 := impCode atm c₀; set c := allCode b2
  have hc0_lt : c₀ < c := (lt_impCode_right atm c₀).trans (lt_allCode b2)
  have hatm_lt : atm < c := (lt_impCode_left atm c₀).trans (lt_allCode b2)
  have hb2_lt : b2 < c := lt_allCode b2
  have h4_lt : 4 < c := (lt_pair_pos (by omega) (by have := (lt_impCode_body atm c₀).2; omega)).1
  have hmem_atm : isMemCodeFormula.Realize Empty.elim
      ![A, evalFinOrd M atm, evalFinOrd M k, evalFinOrd M j.val] := by
    simpa [atm, encodeBoundedFormula_rel, encodeRel_setTheory_memSymb, encodeTerm_var, varCode_def,
      hk', hj'] using isMemCode_evalFinOrd (M := M) (k := k + 1) (Fin.last k) (Fin.castSucc j) hA
      (by simpa [atm, encodeBoundedFormula_rel, encodeRel_setTheory_memSymb, encodeTerm_var,
        varCode_def, hk', hj'] using le_trans (le_of_lt hatm_lt) hle)
  simp only [isBdAllCodeFormula, BoundedFormula.realize_inf, realize_memFormula, realize_bdExMem,
    realize_subst1, realize_subst4, realize_bvar_M, fin_snoc_eq_ite, Fin.coe_ofNat_eq_mod,
    Nat.reduceAdd, Nat.reduceMod, Nat.reduceLT, dite_true, dite_false, vec_mk_zero, vec_mk_succ]
  exact ⟨⟨mem_evalFinOrd_of_lt j.isLt, mem_evalFinOrd_of_lt hc0_lt⟩,
    evalFinOrd M 4, mem_evalFinOrd_of_lt h4_lt, evalFinOrd M atm, mem_evalFinOrd_of_lt hatm_lt,
    evalFinOrd M b2, mem_evalFinOrd_of_lt hb2_lt,
    ⟨⟨⟨(realize_isNatConst_iff 4 _).2 rfl, hmem_atm⟩,
      isImpCode_evalFinOrd hA (le_trans (le_of_lt hb2_lt) hle)⟩,
      inSetPair_evalFinOrd hA (by simpa [c, allCode_def] using hle)⟩⟩

/-- Universal quantifier code predicate `c = allCode c₀`, `IsLevyDelta0`. -/
def isAllCodeFormula : Language.setTheory.BoundedFormula Empty 3 :=
  memFormula (&2) (&1) ⊓ bdExMem (&1)
    ((isNatConst 4).substBound ![&3] ⊓ inSetPairFormula.substBound ![&0, &3, &2, &1])

theorem isLevyDelta0_isAllCodeFormula : isAllCodeFormula.IsLevyDelta0 :=
  (isLevyDelta0_memFormula _ _).inf (.bdExMem _
    ((isLevyDelta0_substBound (isLevyDelta0_isNatConst 4) _).inf
      (isLevyDelta0_substBound isLevyDelta0_inSetPairFormula _)))

theorem isAllCode_evalFinOrd_inv {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {A c₀ : M} {C : ℕ}
    (h : isAllCodeFormula.Realize Empty.elim ![A, evalFinOrd M C, c₀]) :
    ∃ a : ℕ, c₀ = evalFinOrd M a ∧ C = allCode a := by
  simp only [isAllCodeFormula, BoundedFormula.realize_inf, realize_memFormula, realize_bdExMem,
    realize_subst1, realize_subst4, realize_bvar_M, fin_snoc_eq_ite, Fin.coe_ofNat_eq_mod,
    Nat.reduceAdd, Nat.reduceMod, Nat.reduceLT, dite_true, dite_false,
    vec_mk_zero, vec_mk_succ] at h
  obtain ⟨_, fo, _, hfo, hp⟩ := h; obtain rfl := (realize_isNatConst_iff 4 fo).1 hfo
  obtain ⟨a, ha, hpc⟩ := inSetPair_evalFinOrd_inv_left hp; exact ⟨a, ha, by rw [allCode_def, hpc]⟩

theorem isAllCode_evalFinOrd {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {A : M} {N c₀ : ℕ} (hA : arithTableCovers M A N)
    (hle : allCode c₀ ≤ N) :
    isAllCodeFormula.Realize Empty.elim ![A, evalFinOrd M (allCode c₀), evalFinOrd M c₀] := by
  have h4_lt : 4 < allCode c₀ := by rw [allCode_def, Nat.pair]; split_ifs <;> nlinarith
  simp only [isAllCodeFormula, BoundedFormula.realize_inf, realize_memFormula, realize_bdExMem,
    realize_subst1, realize_subst4, realize_bvar_M, fin_snoc_eq_ite, Fin.coe_ofNat_eq_mod,
    Nat.reduceAdd, Nat.reduceMod, Nat.reduceLT, dite_true, dite_false, vec_mk_zero, vec_mk_succ]
  exact ⟨mem_evalFinOrd_of_lt (lt_allCode c₀), evalFinOrd M 4, mem_evalFinOrd_of_lt h4_lt,
    (realize_isNatConst_iff 4 _).2 rfl, inSetPair_evalFinOrd hA (by simpa [allCode_def] using hle)⟩

end FinOrdArithAndCoding

end FirstOrder.SetTheory

end
