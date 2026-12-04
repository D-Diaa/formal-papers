module

public import PaperLib.ModelTheory.Semantics.Lindenbaum.Basic

/-!
# Quantifier Adjunctions, Satisfiability, and Completeness on Lindenbaum–Tarski Algebras

This module develops Lawvere's existential–weakening–universal Galois adjoint triple
$\exists_n \dashv w_n \dashv \forall_n$ on bounded-formula Lindenbaum–Tarski algebras
$\mathbf{B}_n(T, \alpha)$ — including Galois insertion/coinsertion, injectivity and
order-embedding of weakening, De Morgan quantifier duality, and Frobenius reciprocity — together
with algebraic characterizations of theory satisfiability and completeness via
$\mathbf{B}_n(T, \alpha)$ and $\mathbf{B}(T) \simeq \mathrm{Bool}$.

## Main declarations

- `FirstOrder.Language.Theory.BoundedLindenbaum.weaken`,
  `FirstOrder.Language.Theory.BoundedLindenbaum.ex`,
  `FirstOrder.Language.Theory.BoundedLindenbaum.all`,
  `FirstOrder.Language.Theory.BoundedLindenbaum.gc_ex_weaken`,
  `FirstOrder.Language.Theory.BoundedLindenbaum.gc_weaken_all`,
  `FirstOrder.Language.Theory.BoundedLindenbaum.ex_le_iff`,
  `FirstOrder.Language.Theory.BoundedLindenbaum.weaken_le_iff`,
  `FirstOrder.Language.Theory.BoundedLindenbaum.ex_weaken`,
  `FirstOrder.Language.Theory.BoundedLindenbaum.all_weaken`,
  `FirstOrder.Language.Theory.BoundedLindenbaum.giExWeaken`,
  `FirstOrder.Language.Theory.BoundedLindenbaum.gciWeakenAll`,
  `FirstOrder.Language.Theory.BoundedLindenbaum.injective_weaken`,
  `FirstOrder.Language.Theory.BoundedLindenbaum.weakenOrderEmbedding`,
  `FirstOrder.Language.Theory.BoundedLindenbaum.compl_ex`,
  `FirstOrder.Language.Theory.BoundedLindenbaum.compl_all`,
  `FirstOrder.Language.Theory.BoundedLindenbaum.ex_inf_weaken`: Lawvere's quantifier adjoint
  triple, Galois insertion/coinsertion, order-embedding of weakening, De Morgan duality, and
  Frobenius reciprocity.
- `FirstOrder.Language.Theory.BoundedLindenbaum.bot_ne_top_iff`,
  `FirstOrder.Language.Theory.BoundedLindenbaum.nontrivial_iff`,
  `FirstOrder.Language.Theory.BoundedLindenbaum.subsingleton_iff`: algebraic characterizations of
  satisfiability and unsatisfiability.
- `FirstOrder.Language.Theory.isComplete_iff_sentenceLindenbaum`,
  `FirstOrder.Language.Theory.IsComplete.boolOrderIsoSentenceLindenbaum`,
  `FirstOrder.Language.Theory.IsComplete.sentenceLindenbaumOrderIsoBool`: completeness
  characterization and canonical order isomorphism $\mathbf{B}(T) \simeq \mathrm{Bool}$.
-/

@[expose] public section

universe u v w

namespace FirstOrder.Language

open FirstOrder

namespace Theory

namespace BoundedLindenbaum

/-! ### 1. Lawvere's Existential–Weakening–Universal Adjoint Triple -/

section QuantifierAdjunctions

variable {L : Language.{u, v}} (T : L.Theory) (α : Type w) (n : ℕ)

/-- Bound-variable weakening $w_n : \mathbf{B}_n(T, \alpha) \to \mathbf{B}_{n+1}(T, \alpha)$
ignoring the last bound variable $x_n$. -/
def weaken : BoundedLatticeHom (T.BoundedLindenbaum α n) (T.BoundedLindenbaum α (n + 1)) where
  toFun := Quotient.map (fun φ : L.BoundedFormula α n ↦ φ.liftAt 1 n)
    fun _ _ (h : _ ⇔[T] _) M v xs ↦ by
      simp only [BoundedFormula.realize_iff, BoundedFormula.realize_liftAt_one_self]
      exact BoundedFormula.realize_iff.1 (h M v (xs ∘ Fin.castSucc))
  map_sup' := BoundedLindenbaum.ind₂ fun _ _ ↦ mk_eq_mk.2 fun _ _ _ ↦ by simp
  map_inf' := BoundedLindenbaum.ind₂ fun _ _ ↦ mk_eq_mk.2 fun _ _ _ ↦ by simp
  map_top' := mk_eq_mk.2 fun _ _ _ ↦ by simp
  map_bot' := mk_eq_mk.2 fun _ _ _ ↦ by simp

/-- `weaken` sends `[φ]_T` to `[φ.liftAt 1 n]_T`. -/
@[simp, grind =]
theorem weaken_mk (φ : L.BoundedFormula α n) : weaken T α n (mk φ) = mk (φ.liftAt 1 n) := rfl

/-- Commuting square characterizing `BoundedLindenbaum.weaken` on the quotient projection. -/
theorem weaken_def :
    (weaken T α n : T.BoundedLindenbaum α n → T.BoundedLindenbaum α (n + 1)) ∘ mk =
      mk ∘ BoundedFormula.liftAt 1 n := rfl

/-- Existential quantification $\exists_n : \mathbf{B}_{n+1}(T, \alpha) \to
\mathbf{B}_n(T, \alpha)$ over the last bound variable $x_n$. -/
def ex : T.BoundedLindenbaum α (n + 1) →o T.BoundedLindenbaum α n where
  toFun := Quotient.map BoundedFormula.ex fun _ _ (h : _ ⇔[T] _) ↦ h.ex
  monotone' := BoundedLindenbaum.ind₂ fun _ _ h M v xs ↦ by
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_ex]
    rintro ⟨m, hm⟩
    exact ⟨m, BoundedFormula.realize_imp.1 (h M v (Fin.snoc xs m)) hm⟩

/-- `ex` sends `[θ]_T` to `[θ.ex]_T`. -/
@[simp, grind =]
theorem ex_mk (θ : L.BoundedFormula α (n + 1)) : ex T α n (mk θ) = mk θ.ex := rfl

/-- Commuting square characterizing `BoundedLindenbaum.ex` on the quotient projection. -/
theorem ex_def :
    (ex T α n : T.BoundedLindenbaum α (n + 1) → T.BoundedLindenbaum α n) ∘ mk =
      mk ∘ BoundedFormula.ex := rfl

/-- Universal quantification $\forall_n : \mathbf{B}_{n+1}(T, \alpha) \to
\mathbf{B}_n(T, \alpha)$ over the last bound variable $x_n$. -/
def all : T.BoundedLindenbaum α (n + 1) →o T.BoundedLindenbaum α n where
  toFun := Quotient.map BoundedFormula.all fun _ _ (h : _ ⇔[T] _) ↦ h.all
  monotone' := BoundedLindenbaum.ind₂ fun _ _ h M v xs ↦ by
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_all]
    exact fun hφ m ↦ BoundedFormula.realize_imp.1 (h M v (Fin.snoc xs m)) (hφ m)

/-- `all` sends `[θ]_T` to `[θ.all]_T`. -/
@[simp, grind =]
theorem all_mk (θ : L.BoundedFormula α (n + 1)) : all T α n (mk θ) = mk θ.all := rfl

/-- Commuting square characterizing `BoundedLindenbaum.all` on the quotient projection. -/
theorem all_def :
    (all T α n : T.BoundedLindenbaum α (n + 1) → T.BoundedLindenbaum α n) ∘ mk =
      mk ∘ BoundedFormula.all := rfl

/-- Lawvere's existential adjunction $\exists_n \dashv w_n$ on Lindenbaum–Tarski algebras. -/
theorem gc_ex_weaken : GaloisConnection (ex T α n) (weaken T α n) := by
  intro b a
  refine BoundedLindenbaum.ind (fun θ ↦ BoundedLindenbaum.ind (fun φ ↦ ?_) a) b
  simp only [ex_mk, weaken_mk, mk_le_mk]
  constructor
  · intro h M v xs
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_liftAt_one_self]
    intro hθ
    apply BoundedFormula.realize_imp.1 (h M v (xs ∘ Fin.castSucc))
    rw [BoundedFormula.realize_ex]
    exact ⟨xs (Fin.last n), by rwa [Function.comp_def, ← Fin.init_def, Fin.snoc_init_self]⟩
  · intro h M v xs
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_ex]
    rintro ⟨m, hm⟩
    have h' := BoundedFormula.realize_imp.1 (h M v (Fin.snoc xs m)) hm
    simpa using h'

/-- Lawvere's universal adjunction $w_n \dashv \forall_n$ on Lindenbaum–Tarski algebras. -/
theorem gc_weaken_all : GaloisConnection (weaken T α n) (all T α n) := by
  intro a b
  refine BoundedLindenbaum.ind (fun φ ↦ BoundedLindenbaum.ind (fun θ ↦ ?_) b) a
  simp only [weaken_mk, all_mk, mk_le_mk]
  constructor
  · intro h M v xs
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_all]
    intro hφ m
    apply BoundedFormula.realize_imp.1 (h M v (Fin.snoc xs m))
    simpa using hφ
  · intro h M v xs
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_liftAt_one_self]
    intro hφ
    have h' := BoundedFormula.realize_imp.1 (h M v (xs ∘ Fin.castSucc)) hφ
    rw [BoundedFormula.realize_all] at h'
    have hlast := h' (xs (Fin.last n))
    rwa [Function.comp_def, ← Fin.init_def, Fin.snoc_init_self] at hlast

/-- Adjointness equivalence `ex T α n b ≤ a ↔ b ≤ weaken T α n a`. -/
theorem ex_le_iff {b : T.BoundedLindenbaum α (n + 1)} {a : T.BoundedLindenbaum α n} :
    ex T α n b ≤ a ↔ b ≤ weaken T α n a := gc_ex_weaken T α n b a

/-- Adjointness equivalence `weaken T α n a ≤ b ↔ a ≤ all T α n b`. -/
theorem weaken_le_iff {a : T.BoundedLindenbaum α n} {b : T.BoundedLindenbaum α (n + 1)} :
    weaken T α n a ≤ b ↔ a ≤ all T α n b := gc_weaken_all T α n a b

/-- Over nonempty models, existentially quantifying a weakened variable recovers the original
class: $\exists_n(w_n(a)) = a$. -/
@[simp, grind =]
theorem ex_weaken (a : T.BoundedLindenbaum α n) : ex T α n (weaken T α n a) = a :=
  BoundedLindenbaum.ind (fun _ ↦ mk_eq_mk.2 fun _ _ _ ↦ by simp) a

/-- Over nonempty models, universally quantifying a weakened variable recovers the original
class: $\forall_n(w_n(a)) = a$. -/
@[simp, grind =]
theorem all_weaken (a : T.BoundedLindenbaum α n) : all T α n (weaken T α n a) = a :=
  BoundedLindenbaum.ind (fun φ ↦ mk_eq_mk.2 (BoundedFormula.iff_all_liftAt φ).symm) a

/-- $(\exists_n, w_n)$ forms a Galois insertion on Lindenbaum–Tarski algebras. -/
def giExWeaken : GaloisInsertion (ex T α n) (weaken T α n) :=
  (gc_ex_weaken T α n).toGaloisInsertion fun a ↦ (ex_weaken T α n a).ge

/-- $(w_n, \forall_n)$ forms a Galois coinsertion on Lindenbaum–Tarski algebras. -/
def gciWeakenAll : GaloisCoinsertion (weaken T α n) (all T α n) :=
  (gc_weaken_all T α n).toGaloisCoinsertion fun a ↦ (all_weaken T α n a).le

/-- Bound-variable weakening $w_n$ is injective. -/
theorem injective_weaken : Function.Injective (weaken T α n) :=
  Function.LeftInverse.injective (ex_weaken T α n)

/-- Weakening `weaken` is an order-reflecting map on `BoundedLindenbaum`. -/
@[simp, grind =]
theorem weaken_le_weaken_iff {a₁ a₂ : T.BoundedLindenbaum α n} :
    weaken T α n a₁ ≤ weaken T α n a₂ ↔ a₁ ≤ a₂ := by
  rw [← ex_le_iff, ex_weaken]

/-- Bound-variable weakening $w_n$ as a bundled order-embedding
$\mathbf{B}_n(T, \alpha) \hookrightarrow_o \mathbf{B}_{n+1}(T, \alpha)$. -/
def weakenOrderEmbedding : T.BoundedLindenbaum α n ↪o T.BoundedLindenbaum α (n + 1) :=
  OrderEmbedding.ofMapLEIff (weaken T α n) fun _ _ ↦ weaken_le_weaken_iff T α n

/-- Applying `weakenOrderEmbedding` evaluates `weaken`. -/
@[simp]
theorem weakenOrderEmbedding_apply (a : T.BoundedLindenbaum α n) :
    weakenOrderEmbedding T α n a = weaken T α n a := rfl

/-- De Morgan quantifier duality: $(\exists_n b)^{\mathrm{c}} = \forall_n (b^{\mathrm{c}})$. -/
theorem compl_ex (b : T.BoundedLindenbaum α (n + 1)) :
    (ex T α n b)ᶜ = all T α n bᶜ :=
  BoundedLindenbaum.ind (fun _ ↦ mk_eq_mk.2 fun _ _ _ ↦ by simp) b

/-- De Morgan quantifier duality: $(\forall_n b)^{\mathrm{c}} = \exists_n (b^{\mathrm{c}})$. -/
theorem compl_all (b : T.BoundedLindenbaum α (n + 1)) :
    (all T α n b)ᶜ = ex T α n bᶜ :=
  BoundedLindenbaum.ind (fun _ ↦ mk_eq_mk.2 fun _ _ _ ↦ by simp) b

/-- Frobenius reciprocity for existential quantification along weakening:
$\exists_n(b \wedge w_n(a)) = \exists_n(b) \wedge a$. -/
theorem ex_inf_weaken (b : T.BoundedLindenbaum α (n + 1)) (a : T.BoundedLindenbaum α n) :
    ex T α n (b ⊓ weaken T α n a) = ex T α n b ⊓ a :=
  BoundedLindenbaum.ind (fun _ ↦ BoundedLindenbaum.ind (fun _ ↦ mk_eq_mk.2 fun _ _ _ ↦ by
    simp [exists_and_right]) a) b

end QuantifierAdjunctions

/-! ### 2. Satisfiability and Completeness Characterizations -/

section SatisfiabilityAndCompleteness

variable {L : Language.{u, v}} {T : L.Theory} {α : Type w} {n : ℕ}

/-- In $\mathbf{B}_n(T, \alpha)$, `⊥ ≠ ⊤` holds if and only if $T$ is satisfiable. -/
theorem bot_ne_top_iff : (⊥ : T.BoundedLindenbaum α n) ≠ ⊤ ↔ T.IsSatisfiable := by
  rw [← mk_bot, ne_eq, mk_eq_top]
  constructor
  · intro h
    by_contra hnsat
    exact h fun M _ _ ↦ False.elim (hnsat (Model.isSatisfiable M))
  · rintro ⟨M⟩ h
    obtain ⟨m₀⟩ := (inferInstance : Nonempty M)
    exact BoundedFormula.realize_bot.1
      (h.realize_boundedFormula M (v := fun _ ↦ m₀) (xs := fun _ ↦ m₀))

/-- The Lindenbaum–Tarski algebra $\mathbf{B}_n(T, \alpha)$ is nontrivial if and only if $T$ is
satisfiable. -/
theorem nontrivial_iff : Nontrivial (T.BoundedLindenbaum α n) ↔ T.IsSatisfiable :=
  ⟨fun _ ↦ bot_ne_top_iff.1 (bot_ne_top (α := T.BoundedLindenbaum α n)),
    fun h ↦ ⟨⟨⊥, ⊤, bot_ne_top_iff.2 h⟩⟩⟩

/-- The Lindenbaum–Tarski algebra $\mathbf{B}_n(T, \alpha)$ collapses to at most one element if
and only if $T$ is unsatisfiable. -/
theorem subsingleton_iff : Subsingleton (T.BoundedLindenbaum α n) ↔ ¬ T.IsSatisfiable := by
  rw [← not_nontrivial_iff_subsingleton, nontrivial_iff]

end SatisfiabilityAndCompleteness

end BoundedLindenbaum

section Completeness

variable {L : Language.{u, v}} {T : L.Theory}

/-- An $\mathcal{L}$-theory $T$ is complete if and only if $T$ is satisfiable and every element of
its sentence Lindenbaum–Tarski algebra $\mathbf{B}(T)$ equals `⊥` or `⊤`. -/
theorem isComplete_iff_sentenceLindenbaum :
    T.IsComplete ↔ T.IsSatisfiable ∧ ∀ a : T.SentenceLindenbaum, a = ⊥ ∨ a = ⊤ := by
  refine and_congr_right fun _ ↦ ⟨fun h a ↦ ?_, fun h φ ↦ ?_⟩
  · refine BoundedLindenbaum.ind (fun φ ↦ ?_) a
    rcases h φ with hφ | hφn
    · exact Or.inr (BoundedLindenbaum.mk_eq_top.2 hφ)
    · exact Or.inl (BoundedLindenbaum.mk_eq_bot.2 hφn)
  · rcases h (BoundedLindenbaum.mk φ) with hbot | htop
    · exact Or.inr (BoundedLindenbaum.mk_eq_bot.1 hbot)
    · exact Or.inl (BoundedLindenbaum.mk_eq_top.1 htop)

/-- When $T$ is complete, mapping `false ↦ ⊥` and `true ↦ ⊤` defines a canonical order
isomorphism from `Bool` onto the sentence Lindenbaum–Tarski algebra $\mathbf{B}(T)$. -/
noncomputable def IsComplete.boolOrderIsoSentenceLindenbaum (hT : T.IsComplete) :
    Bool ≃o T.SentenceLindenbaum where
  toEquiv :=
    { toFun := fun b ↦ cond b ⊤ ⊥
      invFun := fun a ↦ @decide (a = ⊤) (Classical.propDecidable _)
      left_inv := fun b ↦ by
        have hne : (⊥ : T.SentenceLindenbaum) ≠ ⊤ := BoundedLindenbaum.bot_ne_top_iff.2 hT.1
        cases b
        · exact @decide_eq_false _ (Classical.propDecidable _) hne
        · exact @decide_eq_true _ (Classical.propDecidable _) rfl
      right_inv := fun a ↦ by
        have hne : (⊥ : T.SentenceLindenbaum) ≠ ⊤ := BoundedLindenbaum.bot_ne_top_iff.2 hT.1
        rcases (isComplete_iff_sentenceLindenbaum.1 hT).2 a with rfl | rfl
        · change cond (@decide ((⊥ : T.SentenceLindenbaum) = ⊤) (Classical.propDecidable _))
            ⊤ ⊥ = ⊥
          rw [@decide_eq_false _ (Classical.propDecidable _) hne]; rfl
        · change cond (@decide ((⊤ : T.SentenceLindenbaum) = ⊤) (Classical.propDecidable _))
            ⊤ ⊥ = ⊤
          rw [@decide_eq_true _ (Classical.propDecidable _) rfl]; rfl }
  map_rel_iff' := by
    have hne : (⊥ : T.SentenceLindenbaum) ≠ ⊤ := BoundedLindenbaum.bot_ne_top_iff.2 hT.1
    intro b₁ b₂
    cases b₁ <;> cases b₂
    · change (⊥ : T.SentenceLindenbaum) ≤ ⊥ ↔ false ≤ false; simp
    · change (⊥ : T.SentenceLindenbaum) ≤ ⊤ ↔ false ≤ true; simp
    · change (⊤ : T.SentenceLindenbaum) ≤ ⊥ ↔ true ≤ false
      exact ⟨fun h ↦ False.elim (hne (top_le_iff.1 h)), fun h ↦ absurd h (by decide)⟩
    · change (⊤ : T.SentenceLindenbaum) ≤ ⊤ ↔ true ≤ true; simp

/-- `boolOrderIsoSentenceLindenbaum` sends `false` to `⊥`. -/
@[simp]
theorem IsComplete.boolOrderIsoSentenceLindenbaum_false (hT : T.IsComplete) :
    hT.boolOrderIsoSentenceLindenbaum false = ⊥ := rfl

/-- `boolOrderIsoSentenceLindenbaum` sends `true` to `⊤`. -/
@[simp]
theorem IsComplete.boolOrderIsoSentenceLindenbaum_true (hT : T.IsComplete) :
    hT.boolOrderIsoSentenceLindenbaum true = ⊤ := rfl

/-- Canonical order isomorphism $\mathbf{B}(T) \simeq \mathrm{Bool}$ for a complete theory $T$. -/
noncomputable def IsComplete.sentenceLindenbaumOrderIsoBool (hT : T.IsComplete) :
    T.SentenceLindenbaum ≃o Bool :=
  hT.boolOrderIsoSentenceLindenbaum.symm

/-- `sentenceLindenbaumOrderIsoBool` maps `⊥` to `false`. -/
theorem IsComplete.sentenceLindenbaumOrderIsoBool_bot (hT : T.IsComplete) :
    hT.sentenceLindenbaumOrderIsoBool ⊥ = false :=
  map_bot hT.sentenceLindenbaumOrderIsoBool

/-- `sentenceLindenbaumOrderIsoBool` maps `⊤` to `true`. -/
theorem IsComplete.sentenceLindenbaumOrderIsoBool_top (hT : T.IsComplete) :
    hT.sentenceLindenbaumOrderIsoBool ⊤ = true :=
  map_top hT.sentenceLindenbaumOrderIsoBool

/-- For a complete theory, `sentenceLindenbaumOrderIsoBool [φ]_T = true` iff `T ⊨ᵇ φ`. -/
@[simp]
theorem IsComplete.sentenceLindenbaumOrderIsoBool_mk_eq_true (hT : T.IsComplete)
    (φ : L.Sentence) :
    hT.sentenceLindenbaumOrderIsoBool (BoundedLindenbaum.mk φ) = true ↔ T ⊨ᵇ φ := by
  rw [← hT.sentenceLindenbaumOrderIsoBool_top, OrderIso.apply_eq_iff_eq,
    BoundedLindenbaum.mk_eq_top]

/-- For a complete theory, `sentenceLindenbaumOrderIsoBool [φ]_T = false` iff `T ⊨ᵇ ∼φ`. -/
@[simp]
theorem IsComplete.sentenceLindenbaumOrderIsoBool_mk_eq_false (hT : T.IsComplete)
    (φ : L.Sentence) :
    hT.sentenceLindenbaumOrderIsoBool (BoundedLindenbaum.mk φ) = false ↔ T ⊨ᵇ ∼φ := by
  rw [← hT.sentenceLindenbaumOrderIsoBool_bot, OrderIso.apply_eq_iff_eq,
    BoundedLindenbaum.mk_eq_bot]

end Completeness

end Theory

end FirstOrder.Language
