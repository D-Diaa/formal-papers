module

public import PaperLib.Logic.Intuitionistic.Lindenbaum

/-!
# Double-Negation Regularization, Glivenko's Theorem, and Negative Translations

Double-negation regularization `a ↦ aᶜᶜ` as a surjective Heyting homomorphism
`Heyting.Regular.toRegularHeytingHom H` onto the Boolean algebra `Heyting.Regular H`, the syntactic
Gödel–Gentzen (`IntFormula.goedelGentzen`), Kolmogorov (`IntFormula.kolmogorov`), and Kuroda
(`IntFormula.kuroda`) negative translations over `P : Type u`, and Glivenko's theorem together with
mutual intuitionistic equivalence and classical adequacy of all three negative translations.

## Main declarations

- `Heyting.compl_compl_sup_compl_compl`, `Heyting.Regular.toRegularHeytingHom`,
  `Heyting.Regular.toRegularHeytingHom_surjective`, `IntFormula.coe_eval_toRegularHeytingHom`,
  `IntFormula.eval_toRegularHeytingHom_eq_top_iff`: surjective regularization `HeytingHom` and
  naturality of Heyting formula evaluation.
- `IntFormula.goedelGentzen`, `IntFormula.kolmogorov`, `IntFormula.kuroda`: syntactic negative
  translations on `IntFormula P`, naturality under `IntFormula.map`, variable-set preservation, and
  regular Heyting evaluation `(φ.eval v)ᶜᶜ`.
- `ClassicIntProvable.iff_intProvable_double_neg`, `ClassicIntProvable.iff_intProvable_neg_neg`,
  `ClassicIntProvable.iff_intProvable_neg`, `ClassicIntProvable.iff_intProvable_bot`:
  Glivenko's theorem, negated-formula conservativity, and coincidence of `⊥`-inconsistency.
- `IntProvable.double_neg_goedelGentzen_imp`, `IntProvable.goedelGentzen_biimp_kolmogorov`,
  `IntProvable.goedelGentzen_biimp_kuroda`, `ClassicIntProvable.biimp_goedelGentzen`,
  `ClassicIntProvable.iff_intProvable_goedelGentzen`,
  `ClassicIntProvable.iff_intProvable_kolmogorov`:
  double-negation stability, mutual intuitionistic bi-implication, classical adequacy, faithfulness,
  and nontrivial positive and negative separation witnesses.
-/

@[expose] public section

universe u v

/-! ### Double-Negation Regularization as a Heyting Algebra Homomorphism -/

namespace Heyting
section Regularization
variable {H : Type*} [HeytingAlgebra H]

/-- In any Heyting algebra, double pseudocomplementation absorbs internal double pseudocomplements
across binary joins: `(aᶜᶜ ⊔ bᶜᶜ)ᶜᶜ = (a ⊔ b)ᶜᶜ`. -/
theorem compl_compl_sup_compl_compl (a b : H) : (aᶜᶜ ⊔ bᶜᶜ)ᶜᶜ = (a ⊔ b)ᶜᶜ :=
  congrArg Regular.val Regular.gi.gc.l_sup.symm

namespace Regular

/-- `Heyting.Regular.toRegular a = ⊤` holds if and only if `aᶜᶜ = ⊤`. -/
@[simp, grind =] lemma toRegular_eq_top_iff {a : H} : toRegular a = ⊤ ↔ aᶜᶜ = ⊤ := by
  rw [← coe_inj, coe_toRegular, coe_top]

variable (H) in
/-- Double-negation regularization `a ↦ aᶜᶜ` bundled as a Heyting algebra homomorphism
`HeytingHom H (Heyting.Regular H)` onto the Boolean algebra of regular elements. -/
def toRegularHeytingHom : HeytingHom H (Regular H) where
  toFun := toRegular
  map_sup' _ _ := gi.gc.l_sup
  map_inf' _ _ := coe_injective <| compl_compl_inf_distrib _ _
  map_bot' := gi.gc.l_bot
  map_himp' _ _ := coe_injective <| compl_compl_himp_distrib _ _

/-- Pointwise evaluation of `Heyting.Regular.toRegularHeytingHom H` returns `toRegular a`. -/
@[simp, grind =] lemma toRegularHeytingHom_apply (a : H) :
    toRegularHeytingHom H a = toRegular a := rfl

/-- Underlying element in `H` of `Heyting.Regular.toRegularHeytingHom H a` is `aᶜᶜ`. -/
@[norm_cast, grind =] lemma coe_toRegularHeytingHom_apply (a : H) :
    ((toRegularHeytingHom H a : Regular H) : H) = aᶜᶜ := rfl

variable (H) in
/-- Double-negation regularization `toRegularHeytingHom H : HeytingHom H (Heyting.Regular H)` is
surjective onto the Boolean algebra `Heyting.Regular H`. -/
theorem toRegularHeytingHom_surjective : Function.Surjective (toRegularHeytingHom H) :=
  fun a ↦ ⟨a, toRegular_coe a⟩

end Regular
end Regularization
end Heyting

namespace IntFormula
section RegularEval
variable {P : Type u} {H : Type*} [HeytingAlgebra H]

/-- Evaluating `φ : IntFormula P` in `Heyting.Regular H` along `toRegularHeytingHom H ∘ v` equals
applying `toRegularHeytingHom H` to `φ.eval v`. -/
theorem eval_toRegularHeytingHom (v : P → H) (φ : IntFormula P) :
    φ.eval (Heyting.Regular.toRegularHeytingHom H ∘ v) =
      Heyting.Regular.toRegularHeytingHom H (φ.eval v) :=
  (HeytingHomClass.map_intFormula_eval (Heyting.Regular.toRegularHeytingHom H) v φ).symm

/-- Underlying Heyting identity for regularized evaluation: coercing
`φ.eval (toRegularHeytingHom H ∘ v)` from `Heyting.Regular H` back to `H` yields `(φ.eval v)ᶜᶜ`. -/
@[simp, norm_cast, grind =] theorem coe_eval_toRegularHeytingHom (v : P → H) (φ : IntFormula P) :
    ((φ.eval (Heyting.Regular.toRegularHeytingHom H ∘ v) : Heyting.Regular H) : H) =
      (φ.eval v)ᶜᶜ := by
  rw [eval_toRegularHeytingHom, Heyting.Regular.coe_toRegularHeytingHom_apply]

/-- Regularized evaluation of `φ` equals `⊤` in `Heyting.Regular H` if and only if
`(φ.eval v)ᶜᶜ = ⊤` in `H`. -/
@[simp, grind =] theorem eval_toRegularHeytingHom_eq_top_iff {v : P → H} {φ : IntFormula P} :
    φ.eval (Heyting.Regular.toRegularHeytingHom H ∘ v) = ⊤ ↔ (φ.eval v)ᶜᶜ = ⊤ := by
  rw [← Heyting.Regular.coe_inj, coe_eval_toRegularHeytingHom, Heyting.Regular.coe_top]

/-- A valuation `toRegularHeytingHom H ∘ v` into `Heyting.Regular H` models `Γ` if and only if `v`
models `(fun ψ ↦ ψ.neg.neg) '' Γ` in `H`. -/
theorem modelsTheory_toRegularHeytingHom_comp_iff {v : P → H} {Γ : Set (IntFormula P)} :
    ModelsTheory (Heyting.Regular.toRegularHeytingHom H ∘ v) Γ ↔
      ModelsTheory v ((fun ψ : IntFormula P ↦ ψ.neg.neg) '' Γ) := by
  simp only [modelsTheory_iff, Set.forall_mem_image, eval_toRegularHeytingHom_eq_top_iff, eval_neg]

/-- If `v : P → H` models `Γ` in `H`, then `toRegularHeytingHom H ∘ v` models `Γ` in the Boolean
algebra `Heyting.Regular H`. -/
theorem ModelsTheory.toRegularHeytingHom_comp {v : P → H} {Γ : Set (IntFormula P)}
    (hv : ModelsTheory v Γ) : ModelsTheory (Heyting.Regular.toRegularHeytingHom H ∘ v) Γ := by
  rw [modelsTheory_toRegularHeytingHom_comp_iff, modelsTheory_iff]
  rintro _ ⟨ψ, hψ, rfl⟩; rw [eval_neg, eval_neg, hv ψ hψ, compl_top, compl_bot]

end RegularEval

/-! ### Syntactic Negative Translations: Gödel–Gentzen, Kolmogorov, and Kuroda -/

section NegativeTranslations
variable {P : Type u} {Q : Type v}

/-- The Gödel–Gentzen negative translation `φ.goedelGentzen` (`φ^GG`), double-negating atomic
variables and translating disjunction `φ ∨ ψ` to `¬(¬φ^GG ∧ ¬ψ^GG)` while preserving `⊥`, `∧`, and
`→`. -/
def goedelGentzen : IntFormula P → IntFormula P
  | var p => (var p).neg.neg
  | bot => bot
  | and φ ψ => (goedelGentzen φ).and (goedelGentzen ψ)
  | or φ ψ => ((goedelGentzen φ).neg.and (goedelGentzen ψ).neg).neg
  | imp φ ψ => (goedelGentzen φ).imp (goedelGentzen ψ)

/-- Gödel–Gentzen translation of an atomic variable `var p` is `¬¬(var p)`. -/
@[simp, grind =] lemma goedelGentzen_var (p : P) : (var p).goedelGentzen = (var p).neg.neg := rfl

/-- Gödel–Gentzen translation fixes falsum `bot`. -/
@[simp, grind =] lemma goedelGentzen_bot : (bot : IntFormula P).goedelGentzen = bot := rfl

/-- Gödel–Gentzen translation commutes with conjunction. -/
@[simp, grind =] lemma goedelGentzen_and (φ ψ : IntFormula P) :
    (φ.and ψ).goedelGentzen = φ.goedelGentzen.and ψ.goedelGentzen := rfl

/-- Gödel–Gentzen translation sends `φ.or ψ` to `¬(¬φ^GG ∧ ¬ψ^GG)`. -/
@[simp, grind =] lemma goedelGentzen_or (φ ψ : IntFormula P) :
    (φ.or ψ).goedelGentzen = (φ.goedelGentzen.neg.and ψ.goedelGentzen.neg).neg := rfl

/-- Gödel–Gentzen translation commutes with implication. -/
@[simp, grind =] lemma goedelGentzen_imp (φ ψ : IntFormula P) :
    (φ.imp ψ).goedelGentzen = φ.goedelGentzen.imp ψ.goedelGentzen := rfl

/-- Gödel–Gentzen translation fixes syntactic verum `top`. -/
@[simp, grind =] lemma goedelGentzen_top : (top : IntFormula P).goedelGentzen = top := rfl

/-- Gödel–Gentzen translation commutes with syntactic negation. -/
@[simp, grind =] lemma goedelGentzen_neg (φ : IntFormula P) :
    φ.neg.goedelGentzen = φ.goedelGentzen.neg := rfl

/-- Gödel–Gentzen translation commutes with syntactic bi-implication. -/
@[simp, grind =] lemma goedelGentzen_biimp (φ ψ : IntFormula P) :
    (φ.biimp ψ).goedelGentzen = φ.goedelGentzen.biimp ψ.goedelGentzen := rfl

/-- Naturality of the Gödel–Gentzen translation under variable renaming `IntFormula.map`. -/
@[simp, grind =] theorem goedelGentzen_map (f : P → Q) (φ : IntFormula P) :
    (φ.map f).goedelGentzen = φ.goedelGentzen.map f := by induction φ <;> simp [*]

/-- The Gödel–Gentzen translation preserves the set of occurring propositional variables. -/
@[simp, grind =] theorem varSet_goedelGentzen (φ : IntFormula P) :
    φ.goedelGentzen.varSet = φ.varSet := by induction φ <;> simp [*]

/-- The Kolmogorov negative translation `φ.kolmogorov` (`φ^Kol`), wrapping every subformula node
recursively in double negation `¬¬(·)`. -/
def kolmogorov : IntFormula P → IntFormula P
  | var p => (var p).neg.neg
  | bot => bot.neg.neg
  | and φ ψ => ((kolmogorov φ).and (kolmogorov ψ)).neg.neg
  | or φ ψ => ((kolmogorov φ).or (kolmogorov ψ)).neg.neg
  | imp φ ψ => ((kolmogorov φ).imp (kolmogorov ψ)).neg.neg

/-- Kolmogorov translation of an atomic variable `var p` is `¬¬(var p)`. -/
@[simp, grind =] lemma kolmogorov_var (p : P) : (var p).kolmogorov = (var p).neg.neg := rfl

/-- Kolmogorov translation of falsum `bot` is `¬¬⊥`. -/
@[simp, grind =] lemma kolmogorov_bot : (bot : IntFormula P).kolmogorov = bot.neg.neg := rfl

/-- Kolmogorov translation of a conjunction wraps the conjunction of translations in `¬¬`. -/
@[simp, grind =] lemma kolmogorov_and (φ ψ : IntFormula P) :
    (φ.and ψ).kolmogorov = (φ.kolmogorov.and ψ.kolmogorov).neg.neg := rfl

/-- Kolmogorov translation of a disjunction wraps the disjunction of translations in `¬¬`. -/
@[simp, grind =] lemma kolmogorov_or (φ ψ : IntFormula P) :
    (φ.or ψ).kolmogorov = (φ.kolmogorov.or ψ.kolmogorov).neg.neg := rfl

/-- Kolmogorov translation of an implication wraps the implication of translations in `¬¬`. -/
@[simp, grind =] lemma kolmogorov_imp (φ ψ : IntFormula P) :
    (φ.imp ψ).kolmogorov = (φ.kolmogorov.imp ψ.kolmogorov).neg.neg := rfl

/-- Naturality of the Kolmogorov negative translation under variable renaming `IntFormula.map`. -/
@[simp, grind =] theorem kolmogorov_map (f : P → Q) (φ : IntFormula P) :
    (φ.map f).kolmogorov = φ.kolmogorov.map f := by induction φ <;> simp [*]

/-- The Kolmogorov negative translation preserves the set of occurring propositional variables. -/
@[simp, grind =] theorem varSet_kolmogorov (φ : IntFormula P) :
    φ.kolmogorov.varSet = φ.varSet := by induction φ <;> simp [*]

/-- The propositional Kuroda negative translation `φ.kuroda` (`φ^Kur := ¬¬φ`), applying a single
outer double negation to `φ`. -/
def kuroda (φ : IntFormula P) : IntFormula P := φ.neg.neg

/-- Definitional unfolding of `IntFormula.kuroda`. -/
@[grind =] lemma kuroda_def (φ : IntFormula P) : φ.kuroda = φ.neg.neg := rfl

/-- Naturality of the Kuroda negative translation under variable renaming `IntFormula.map`. -/
@[simp, grind =] theorem kuroda_map (f : P → Q) (φ : IntFormula P) :
    (φ.map f).kuroda = φ.kuroda.map f := rfl

/-- The Kuroda negative translation preserves the set of occurring propositional variables. -/
@[simp, grind =] theorem varSet_kuroda (φ : IntFormula P) : φ.kuroda.varSet = φ.varSet := by
  simp [kuroda_def]

end NegativeTranslations

/-! ### Heyting and Boolean Evaluation of Negative Translations -/

section TranslationEval
variable {P : Type u}

section Heyting
variable {H : Type*} [HeytingAlgebra H]

/-- In any Heyting algebra `H`, the Gödel–Gentzen negative translation `φ.goedelGentzen` evaluates
under `v : P → H` to the double pseudocomplement `(φ.eval v)ᶜᶜ`. -/
@[simp, grind =] theorem eval_goedelGentzen (v : P → H) (φ : IntFormula P) :
    φ.goedelGentzen.eval v = (φ.eval v)ᶜᶜ := by
  induction φ with
  | var _ | bot => simp
  | and _ _ ihφ ihψ =>
    rw [goedelGentzen_and, eval_and, ihφ, ihψ, eval_and, compl_compl_inf_distrib]
  | or _ _ ihφ ihψ =>
    rw [goedelGentzen_or, eval_neg, eval_and, eval_neg, eval_neg, ihφ, ihψ,
      compl_compl_compl, compl_compl_compl, ← compl_sup, eval_or]
  | imp _ _ ihφ ihψ =>
    rw [goedelGentzen_imp, eval_imp, ihφ, ihψ, eval_imp, compl_compl_himp_distrib]

/-- In any Heyting algebra `H`, the Kolmogorov negative translation `φ.kolmogorov` evaluates under
`v : P → H` to the double pseudocomplement `(φ.eval v)ᶜᶜ`. -/
@[simp, grind =] theorem eval_kolmogorov (v : P → H) (φ : IntFormula P) :
    φ.kolmogorov.eval v = (φ.eval v)ᶜᶜ := by
  induction φ with
  | var _ | bot => simp
  | and _ _ ihφ ihψ =>
    rw [kolmogorov_and, eval_neg, eval_neg, eval_and, ihφ, ihψ, ← compl_compl_inf_distrib,
      compl_compl_compl, eval_and]
  | or _ _ ihφ ihψ =>
    rw [kolmogorov_or, eval_neg, eval_neg, eval_or, ihφ, ihψ, Heyting.compl_compl_sup_compl_compl,
      eval_or]
  | imp _ _ ihφ ihψ =>
    rw [kolmogorov_imp, eval_neg, eval_neg, eval_imp, ihφ, ihψ, ← compl_compl_himp_distrib,
      compl_compl_compl, eval_imp]

/-- In any Heyting algebra `H`, the Kuroda negative translation `φ.kuroda` evaluates under
`v : P → H` to the double pseudocomplement `(φ.eval v)ᶜᶜ`. -/
@[simp, grind =] theorem eval_kuroda (v : P → H) (φ : IntFormula P) :
    φ.kuroda.eval v = (φ.eval v)ᶜᶜ := by
  rw [kuroda_def, eval_neg, eval_neg]

/-- Every Gödel–Gentzen translated formula evaluates to a Heyting-regular element. -/
theorem isRegular_eval_goedelGentzen (v : P → H) (φ : IntFormula P) :
    Heyting.IsRegular (φ.goedelGentzen.eval v) :=
  eval_goedelGentzen v φ ▸ Heyting.isRegular_compl _

/-- Every Kolmogorov translated formula evaluates to a Heyting-regular element. -/
theorem isRegular_eval_kolmogorov (v : P → H) (φ : IntFormula P) :
    Heyting.IsRegular (φ.kolmogorov.eval v) :=
  eval_kolmogorov v φ ▸ Heyting.isRegular_compl _

/-- Every Kuroda translated formula evaluates to a Heyting-regular element. -/
theorem isRegular_eval_kuroda (v : P → H) (φ : IntFormula P) :
    Heyting.IsRegular (φ.kuroda.eval v) :=
  eval_kuroda v φ ▸ Heyting.isRegular_compl _

end Heyting

section Boolean
variable {B : Type*} [BooleanAlgebra B]

/-- Over a Boolean algebra `B`, `φ.goedelGentzen` evaluates identically to `φ`. -/
theorem eval_goedelGentzen_of_boolean (v : P → B) (φ : IntFormula P) :
    φ.goedelGentzen.eval v = φ.eval v := by rw [eval_goedelGentzen, compl_compl]

/-- Over a Boolean algebra `B`, `φ.kolmogorov` evaluates identically to `φ`. -/
theorem eval_kolmogorov_of_boolean (v : P → B) (φ : IntFormula P) :
    φ.kolmogorov.eval v = φ.eval v := by rw [eval_kolmogorov, compl_compl]

/-- Over a Boolean algebra `B`, `φ.kuroda` evaluates identically to `φ`. -/
theorem eval_kuroda_of_boolean (v : P → B) (φ : IntFormula P) :
    φ.kuroda.eval v = φ.eval v := by rw [eval_kuroda, compl_compl]

end Boolean
end TranslationEval
end IntFormula

/-! ### Glivenko's Theorem and Conservativity on Negated Formulas -/

namespace ClassicIntProvable
section Glivenko
variable {P : Type u} {Γ : Set (IntFormula P)} {φ : IntFormula P}

/-- **Glivenko's Theorem** (double-negated hypothesis form): a formula `φ` is classically provable
from `Γ` if and only if `¬¬φ` is intuitionistically provable from `{¬¬ψ | ψ ∈ Γ}`. -/
theorem iff_intProvable_double_neg :
    ClassicIntProvable Γ φ ↔ IntProvable ((fun ψ : IntFormula P ↦ ψ.neg.neg) '' Γ) φ.neg.neg := by
  refine ⟨fun h ↦ IntProvable.iff_forall_eval_eq_top.mpr fun H _ v hv ↦ ?_, fun h ↦ ?_⟩
  · have hreg : IntFormula.ModelsTheory (Heyting.Regular.toRegularHeytingHom H ∘ v) Γ :=
      IntFormula.modelsTheory_toRegularHeytingHom_comp_iff.mpr hv
    rw [IntFormula.eval_neg, IntFormula.eval_neg]
    exact IntFormula.eval_toRegularHeytingHom_eq_top_iff.mp (h.eval_eq_top hreg)
  · refine ClassicIntProvable.mp (.axDNE φ) (h.toClassic.of_forall_provable ?_)
    rintro _ ⟨ψ, hψ, rfl⟩; exact .mp (IntProvable.double_neg_intro ψ).toClassic (.hyp hψ)

/-- **Glivenko's Theorem** (arbitrary theory form): a formula `φ` is classically provable from an
arbitrary theory `Γ` if and only if `¬¬φ` is intuitionistically provable directly from `Γ`. -/
theorem iff_intProvable_neg_neg : ClassicIntProvable Γ φ ↔ IntProvable Γ φ.neg.neg := by
  rw [iff_intProvable_double_neg]
  refine ⟨fun h ↦ h.of_forall_provable ?_,
    fun h ↦ iff_intProvable_double_neg.mp (.mp (.axDNE φ) h.toClassic)⟩
  rintro _ ⟨ψ, hψ, rfl⟩; exact .mp (IntProvable.double_neg_intro ψ) (.hyp hψ)

/-- Classical propositional logic is conservative over intuitionistic propositional logic for
negated conclusions `¬φ` over every theory `Γ`: `Γ ⊢_CPC ¬φ ↔ Γ ⊢_IPC ¬φ`. -/
theorem iff_intProvable_neg : ClassicIntProvable Γ φ.neg ↔ IntProvable Γ φ.neg := by
  rw [iff_intProvable_neg_neg]
  exact ⟨fun h ↦ .mp (IntProvable.triple_neg_imp_neg φ) h,
    fun h ↦ .mp (IntProvable.double_neg_intro φ.neg) h⟩

/-- Classical and intuitionistic inconsistency coincide unconditionally for every propositional
theory `Γ`: `Γ ⊢_CPC ⊥ ↔ Γ ⊢_IPC ⊥`. -/
theorem iff_intProvable_bot : ClassicIntProvable Γ .bot ↔ IntProvable Γ .bot := by
  refine ⟨fun h ↦ IntProvable.iff_forall_eval_eq_top.mpr fun H _ v hv ↦ ?_,
    IntProvable.toClassic⟩
  have htop : IntFormula.bot.eval (Heyting.Regular.toRegularHeytingHom H ∘ v) = ⊤ :=
    h.eval_eq_top hv.toRegularHeytingHom_comp
  simpa using congrArg (Heyting.Regular.val (α := H)) htop

/-- Double-negated theory inconsistency equivalence: `Γ ⊢_CPC ⊥` holds if and only if
`{¬¬ψ | ψ ∈ Γ} ⊢_IPC ⊥`. -/
theorem iff_intProvable_double_neg_bot :
    ClassicIntProvable Γ .bot ↔ IntProvable ((fun ψ : IntFormula P ↦ ψ.neg.neg) '' Γ) .bot := by
  rw [iff_intProvable_double_neg]
  refine ⟨fun h ↦ IntProvable.iff_forall_eval_eq_top.mpr fun H _ v hv ↦ ?_,
    fun h ↦ .mp (.axEFQ _) h⟩
  simpa using h.eval_eq_top hv

end Glivenko
end ClassicIntProvable

/-! ### Mutual Intuitionistic Equivalence and Adequacy of Negative Translations -/

namespace IntProvable
section NegativeTranslations
variable {P : Type u}

private lemma double_neg_imp_of_isRegular {f : IntFormula P → IntFormula P}
    (hreg : ∀ (H : Type u) [HeytingAlgebra H] (v : P → H) (χ : IntFormula P),
      Heyting.IsRegular ((f χ).eval v))
    (Γ : Set (IntFormula P)) (φ : IntFormula P) : IntProvable Γ ((f φ).neg.neg.imp (f φ)) := by
  refine iff_forall_eval_eq_top.mpr fun H _ v _ ↦ ?_
  rw [IntFormula.eval_imp, IntFormula.eval_neg, IntFormula.eval_neg, (hreg H v φ).eq, himp_self]

/-- Double-negation stability of Gödel–Gentzen translations in intuitionistic logic:
`Γ ⊢_IPC ¬¬φ^GG → φ^GG`. -/
theorem double_neg_goedelGentzen_imp (Γ : Set (IntFormula P)) (φ : IntFormula P) :
    IntProvable Γ (φ.goedelGentzen.neg.neg.imp φ.goedelGentzen) :=
  double_neg_imp_of_isRegular (fun _ _ ↦ IntFormula.isRegular_eval_goedelGentzen) Γ φ

/-- Double-negation stability of Kolmogorov translations in intuitionistic logic:
`Γ ⊢_IPC ¬¬φ^Kol → φ^Kol`. -/
theorem double_neg_kolmogorov_imp (Γ : Set (IntFormula P)) (φ : IntFormula P) :
    IntProvable Γ (φ.kolmogorov.neg.neg.imp φ.kolmogorov) :=
  double_neg_imp_of_isRegular (fun _ _ ↦ IntFormula.isRegular_eval_kolmogorov) Γ φ

/-- Double-negation stability of Kuroda translations in intuitionistic logic:
`Γ ⊢_IPC ¬¬φ^Kur → φ^Kur`. -/
theorem double_neg_kuroda_imp (Γ : Set (IntFormula P)) (φ : IntFormula P) :
    IntProvable Γ (φ.kuroda.neg.neg.imp φ.kuroda) :=
  double_neg_imp_of_isRegular (fun _ _ ↦ IntFormula.isRegular_eval_kuroda) Γ φ

private lemma biimp_of_eval_compl_compl {f g : IntFormula P → IntFormula P}
    (hf : ∀ (H : Type u) [HeytingAlgebra H] (v : P → H) (χ : IntFormula P),
      (f χ).eval v = (χ.eval v)ᶜᶜ)
    (hg : ∀ (H : Type u) [HeytingAlgebra H] (v : P → H) (χ : IntFormula P),
      (g χ).eval v = (χ.eval v)ᶜᶜ)
    (Γ : Set (IntFormula P)) (φ : IntFormula P) : IntProvable Γ ((f φ).biimp (g φ)) :=
  iff_forall_eval_eq_top.mpr fun H _ v _ ↦
    (IntFormula.eval_biimp_eq_top_iff v _ _).mpr <| (hf H v φ).trans (hg H v φ).symm

/-- Intuitionistic bi-implication between the Gödel–Gentzen and Kolmogorov negative translations:
`Γ ⊢_IPC φ^GG ↔ φ^Kol`. -/
theorem goedelGentzen_biimp_kolmogorov (Γ : Set (IntFormula P)) (φ : IntFormula P) :
    IntProvable Γ (φ.goedelGentzen.biimp φ.kolmogorov) :=
  biimp_of_eval_compl_compl (fun _ _ ↦ IntFormula.eval_goedelGentzen)
    (fun _ _ ↦ IntFormula.eval_kolmogorov) Γ φ

/-- Intuitionistic bi-implication between the Gödel–Gentzen and Kuroda negative translations:
`Γ ⊢_IPC φ^GG ↔ φ^Kur`. -/
theorem goedelGentzen_biimp_kuroda (Γ : Set (IntFormula P)) (φ : IntFormula P) :
    IntProvable Γ (φ.goedelGentzen.biimp φ.kuroda) :=
  biimp_of_eval_compl_compl (fun _ _ ↦ IntFormula.eval_goedelGentzen)
    (fun _ _ ↦ IntFormula.eval_kuroda) Γ φ

/-- Intuitionistic bi-implication between the Kolmogorov and Kuroda negative translations:
`Γ ⊢_IPC φ^Kol ↔ φ^Kur`. -/
theorem kolmogorov_biimp_kuroda (Γ : Set (IntFormula P)) (φ : IntFormula P) :
    IntProvable Γ (φ.kolmogorov.biimp φ.kuroda) :=
  biimp_of_eval_compl_compl (fun _ _ ↦ IntFormula.eval_kolmogorov)
    (fun _ _ ↦ IntFormula.eval_kuroda) Γ φ

end NegativeTranslations
end IntProvable

namespace ClassicIntProvable
section TranslationAdequacy
variable {P : Type u} {Γ : Set (IntFormula P)} {φ : IntFormula P}

private lemma biimp_translation {f : IntFormula P → IntFormula P}
    (heval : ∀ (B : Type u) [BooleanAlgebra B] (v : P → B) (χ : IntFormula P),
      (f χ).eval v = χ.eval v)
    (Γ : Set (IntFormula P)) (φ : IntFormula P) : ClassicIntProvable Γ (φ.biimp (f φ)) :=
  iff_forall_eval_eq_top.mpr fun B _ v _ ↦
    (IntFormula.eval_biimp_eq_top_iff v _ _).mpr (heval B v φ).symm

/-- Classical equivalence between `φ` and its Gödel–Gentzen translation: `Γ ⊢_CPC φ ↔ φ^GG`. -/
theorem biimp_goedelGentzen (Γ : Set (IntFormula P)) (φ : IntFormula P) :
    ClassicIntProvable Γ (φ.biimp φ.goedelGentzen) :=
  biimp_translation (fun _ _ ↦ IntFormula.eval_goedelGentzen_of_boolean) Γ φ

/-- Classical equivalence between `φ` and its Kolmogorov translation: `Γ ⊢_CPC φ ↔ φ^Kol`. -/
theorem biimp_kolmogorov (Γ : Set (IntFormula P)) (φ : IntFormula P) :
    ClassicIntProvable Γ (φ.biimp φ.kolmogorov) :=
  biimp_translation (fun _ _ ↦ IntFormula.eval_kolmogorov_of_boolean) Γ φ

/-- Classical equivalence between `φ` and its Kuroda translation: `Γ ⊢_CPC φ ↔ φ^Kur`. -/
theorem biimp_kuroda (Γ : Set (IntFormula P)) (φ : IntFormula P) :
    ClassicIntProvable Γ (φ.biimp φ.kuroda) :=
  biimp_translation (fun _ _ ↦ IntFormula.eval_kuroda_of_boolean) Γ φ

private lemma iff_intProvable_translation {f : IntFormula P → IntFormula P}
    (hbiimp : ∀ (Δ : Set (IntFormula P)) (χ : IntFormula P), IntProvable Δ ((f χ).biimp χ.kuroda)) :
    ClassicIntProvable Γ φ ↔ IntProvable (f '' Γ) (f φ) := by
  rw [iff_intProvable_double_neg]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have htr : IntProvable (f '' Γ) φ.kuroda := h.of_forall_provable (by
      rintro _ ⟨ψ, hψ, rfl⟩
      exact .mp (hbiimp _ ψ).and_elim_left (.hyp (Set.mem_image_of_mem _ hψ)))
    exact .mp (hbiimp _ φ).and_elim_right htr
  · have htr : IntProvable ((fun ψ : IntFormula P ↦ ψ.neg.neg) '' Γ) (f φ) := h.of_forall_provable
      (by rintro _ ⟨ψ, hψ, rfl⟩
          exact .mp (hbiimp _ ψ).and_elim_right
            (.hyp (Set.mem_image_of_mem (fun χ : IntFormula P ↦ χ.neg.neg) hψ)))
    exact .mp (hbiimp _ φ).and_elim_left htr

private lemma iff_intProvable_translation_of_context {f : IntFormula P → IntFormula P}
    (hbiimp : IntProvable Γ ((f φ).biimp φ.kuroda)) :
    ClassicIntProvable Γ φ ↔ IntProvable Γ (f φ) :=
  iff_intProvable_neg_neg.trans ⟨.mp hbiimp.and_elim_right, .mp hbiimp.and_elim_left⟩

/-- Faithfulness of the Gödel–Gentzen translation: `Γ ⊢_CPC φ ↔ {ψ^GG | ψ ∈ Γ} ⊢_IPC φ^GG`. -/
theorem iff_intProvable_goedelGentzen : ClassicIntProvable Γ φ ↔
    IntProvable (IntFormula.goedelGentzen '' Γ) φ.goedelGentzen :=
  iff_intProvable_translation IntProvable.goedelGentzen_biimp_kuroda

/-- Unconditional context form of Gödel–Gentzen faithfulness: `Γ ⊢_CPC φ ↔ Γ ⊢_IPC φ^GG`. -/
theorem iff_intProvable_goedelGentzen_of_context :
    ClassicIntProvable Γ φ ↔ IntProvable Γ φ.goedelGentzen :=
  iff_intProvable_translation_of_context (IntProvable.goedelGentzen_biimp_kuroda Γ φ)

/-- Faithfulness of the Kolmogorov translation: `Γ ⊢_CPC φ ↔ {ψ^Kol | ψ ∈ Γ} ⊢_IPC φ^Kol`. -/
theorem iff_intProvable_kolmogorov : ClassicIntProvable Γ φ ↔
    IntProvable (IntFormula.kolmogorov '' Γ) φ.kolmogorov :=
  iff_intProvable_translation IntProvable.kolmogorov_biimp_kuroda

/-- Unconditional context form of Kolmogorov faithfulness: `Γ ⊢_CPC φ ↔ Γ ⊢_IPC φ^Kol`. -/
theorem iff_intProvable_kolmogorov_of_context :
    ClassicIntProvable Γ φ ↔ IntProvable Γ φ.kolmogorov :=
  iff_intProvable_translation_of_context (IntProvable.kolmogorov_biimp_kuroda Γ φ)

end TranslationAdequacy
end ClassicIntProvable

/-! ### Nontrivial Positive and Negative Separation Witnesses -/

namespace IntProvable
section Witnesses
variable {P : Type u}

/-- Positive witness: although excluded middle `p ∨ ¬p` is unprovable in `IPC`, its Gödel–Gentzen
translation `(p ∨ ¬p)^GG` is intuitionistically provable from any theory `Γ`. -/
theorem goedelGentzen_em (Γ : Set (IntFormula P)) (p : P) :
    IntProvable Γ (((IntFormula.var p).or (IntFormula.var p).neg).goedelGentzen) :=
  ClassicIntProvable.iff_intProvable_goedelGentzen_of_context.mp (ClassicIntProvable.em (.var p))

/-- Positive witness: the Kolmogorov translation `(p ∨ ¬p)^Kol` of excluded middle is
intuitionistically provable from any theory `Γ`. -/
theorem kolmogorov_em (Γ : Set (IntFormula P)) (p : P) :
    IntProvable Γ (((IntFormula.var p).or (IntFormula.var p).neg).kolmogorov) :=
  ClassicIntProvable.iff_intProvable_kolmogorov_of_context.mp (ClassicIntProvable.em (.var p))

/-- Positive witness: Brouwer's double-negated excluded middle `¬¬(p ∨ ¬p)` (`(p ∨ ¬p)^Kur`) is
intuitionistically provable from any theory `Γ`. -/
theorem kuroda_em (Γ : Set (IntFormula P)) (p : P) :
    IntProvable Γ (((IntFormula.var p).or (IntFormula.var p).neg).kuroda) :=
  ClassicIntProvable.iff_intProvable_neg_neg.mp (ClassicIntProvable.em (.var p))

/-- Negative witness: `⊥^Kol = ¬¬⊥` is not intuitionistically provable from `∅`. -/
theorem not_intProvable_empty_kolmogorov_bot :
    ¬ IntProvable (∅ : Set (IntFormula P)) IntFormula.bot.kolmogorov := fun h ↦
  ClassicIntProvable.not_classicIntProvable_empty_bot
    (ClassicIntProvable.iff_intProvable_kolmogorov_of_context.mpr h)

/-- Negative witness: `⊥^Kur = ¬¬⊥` is not intuitionistically provable from `∅`. -/
theorem not_intProvable_empty_kuroda_bot :
    ¬ IntProvable (∅ : Set (IntFormula P)) IntFormula.bot.kuroda := fun h ↦
  ClassicIntProvable.not_classicIntProvable_empty_bot
    (ClassicIntProvable.iff_intProvable_neg_neg.mpr h)

/-- Active Glivenko separation witness over any nonempty variable carrier: there exists a formula
`φ : IntFormula P` (namely `p ∨ ¬p`) that is not intuitionistically provable from `∅`, whereas all
three negative translations `φ^GG`, `φ^Kol`, and `φ^Kur` are provable in `IPC` from `∅`. -/
theorem exists_goedelGentzen_sep_empty [Nonempty P] :
    ∃ φ : IntFormula P, ¬ IntProvable ∅ φ ∧ IntProvable ∅ φ.goedelGentzen ∧
      IntProvable ∅ φ.kolmogorov ∧ IntProvable ∅ φ.kuroda :=
  let ⟨p⟩ := ‹Nonempty P›
  ⟨(IntFormula.var p).or (IntFormula.var p).neg, not_intProvable_empty_em p,
    goedelGentzen_em ∅ p, kolmogorov_em ∅ p, kuroda_em ∅ p⟩

/-- Non-tautology witness on the nontrivial carrier `IntFormula P`: there exists a formula whose
Gödel–Gentzen, Kolmogorov, and Kuroda translations are all unprovable from `∅`. -/
theorem exists_not_intProvable_empty_goedelGentzen :
    ∃ φ : IntFormula P, ¬ IntProvable ∅ φ.goedelGentzen ∧
      ¬ IntProvable ∅ φ.kolmogorov ∧ ¬ IntProvable ∅ φ.kuroda :=
  ⟨.bot, not_intProvable_empty_bot,
    not_intProvable_empty_kolmogorov_bot, not_intProvable_empty_kuroda_bot⟩

end Witnesses
end IntProvable
