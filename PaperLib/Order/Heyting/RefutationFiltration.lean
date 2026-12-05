module

public import PaperLib.Order.Heyting.StageHierarchy
public import PaperLib.Order.Heyting.Term

/-!
# Survival Valuations, Exact Refutation Filtrations, and Hilbert Axiom Exclusion

Kripke-style survival valuations (`Order.survivalValuation`) and exact refutation filtrations
(`Order.IsExactRefutationFiltration`) along preorders into `OrderDual (UpperSet Pᵒᵈ)`, with
operation preservation, Modus Ponens on `Order.validComplement`, commutation with
`HeytingAlgebra.Term.evalSyntax`, bundled `HeytingHom`s, exclusion of upset tautologies and
intuitionistic Hilbert axiom schemes from $\bigcup_{p \in P} F(p)$, and canonical representation
(`Order.canonicalRefutationFiltration`) with nontrivial $\mathbb{N}$-indexed separation witnesses.

## Main declarations

- `Order.survivalValuation`, `Order.IsExactRefutationFiltration`,
  `Order.IsExactRefutationFiltration.survivalValuationHeytingHom`: survival valuations, exact
  refutation filtrations, syntactic term commutation, and bundled Heyting homomorphisms.
- `Order.IsExactRefutationFiltration.evalSyntax_notMem_iUnion_of_tautology`,
  `Order.IsExactRefutationFiltration.term_eval_notMem_iUnion_of_tautology`: tautology and Hilbert
  axiom scheme exclusion from $\bigcup_{p \in P} F(p)$.
- `Order.canonicalRefutationFiltration`, `Order.isExactRefutationFiltration_canonical`,
  `Order.natInitialSegmentUpset`, `Order.canonicalRefutationFiltration_nat_strictMono`: canonical
  upset representation and nontrivial $\mathbb{N}$-indexed witnesses.
-/

@[expose] public section

namespace Order

section SurvivalValuationAndExactFiltration

variable {P α : Type*} [Preorder P]

private lemma ext_ofDual_upperSet_iff {Q : Type*} [LE Q] {U V : OrderDual (UpperSet Q)} :
    U = V ↔ ∀ q : Q, q ∈ (OrderDual.ofDual U : UpperSet Q) ↔
      q ∈ (OrderDual.ofDual V : UpperSet Q) := OrderDual.ofDual_inj.symm.trans SetLike.ext_iff

private lemma mem_ofDual_inf_upperSet_iff {Q : Type*} [LE Q] (U V : OrderDual (UpperSet Q))
    (q : Q) : q ∈ (OrderDual.ofDual (U ⊓ V) : UpperSet Q) ↔
      q ∈ (OrderDual.ofDual U : UpperSet Q) ∧ q ∈ (OrderDual.ofDual V : UpperSet Q) := Iff.rfl

private lemma mem_ofDual_sup_upperSet_iff {Q : Type*} [LE Q] (U V : OrderDual (UpperSet Q))
    (q : Q) : q ∈ (OrderDual.ofDual (U ⊔ V) : UpperSet Q) ↔
      q ∈ (OrderDual.ofDual U : UpperSet Q) ∨ q ∈ (OrderDual.ofDual V : UpperSet Q) := Iff.rfl

/-- Given a monotone refutation family $F : P \to \mathcal{P}(\alpha)$ on a preorder $P$, the
survival valuation maps each $x \in \alpha$ to its downward-closed survival set
$\{p \in P \mid x \notin F(p)\}$, viewed in `OrderDual (UpperSet Pᵒᵈ)`. -/
def survivalValuation (F : P → Set α) (hF : Monotone F) (x : α) : OrderDual (UpperSet Pᵒᵈ) :=
  OrderDual.toDual ⟨{p : Pᵒᵈ | x ∉ F (OrderDual.ofDual p)},
    fun _ _ hab ha hxb ↦ ha (hF hab hxb)⟩

/-- Unfolding equation for `Order.survivalValuation`. -/
theorem survivalValuation_def (F : P → Set α) (hF : Monotone F) (x : α) :
    survivalValuation F hF x = OrderDual.toDual ⟨{p : Pᵒᵈ | x ∉ F (OrderDual.ofDual p)},
      fun _ _ hab ha hxb ↦ ha (hF hab hxb)⟩ := rfl

/-- Membership characterization for `Order.survivalValuation`: stage `p` survives `x` if and only
if `x` is not refuted at stage `p`. -/
@[simp, grind =] lemma mem_ofDual_survivalValuation_iff (F : P → Set α) (hF : Monotone F) (x : α)
    (p : Pᵒᵈ) :
    p ∈ (OrderDual.ofDual (survivalValuation F hF x) : UpperSet Pᵒᵈ) ↔
      x ∉ F (OrderDual.ofDual p) := Iff.rfl

/-- `Order.survivalValuation` at $x$ is at most that at $y$ in `OrderDual (UpperSet Pᵒᵈ)` if and
only if every stage refuting $y$ also refutes $x$. -/
theorem survivalValuation_le_iff {F : P → Set α} (hF : Monotone F) {x y : α} :
    survivalValuation F hF x ≤ survivalValuation F hF y ↔ ∀ p : P, y ∈ F p → x ∈ F p := by
  rw [← OrderDual.ofDual_le_ofDual, ← UpperSet.coe_subset_coe, Set.subset_def]
  exact ⟨fun h p hyp ↦ by_contra fun hxp ↦ h (OrderDual.toDual p) hxp hyp,
    fun h p hxp hyp ↦ hxp (h (OrderDual.ofDual p) hyp)⟩

/-- `Order.survivalValuation` at $x$ equals $\top$ in `OrderDual (UpperSet Pᵒᵈ)` if and only if
$x \notin \bigcup_{p \in P} F(p)$. -/
theorem survivalValuation_eq_top_iff {F : P → Set α} (hF : Monotone F) {x : α} :
    survivalValuation F hF x = ⊤ ↔ x ∉ ⋃ p : P, F p := by
  rw [ext_ofDual_upperSet_iff, Set.mem_iUnion, not_exists]
  exact ⟨fun h p ↦ (mem_ofDual_survivalValuation_iff F hF x (OrderDual.toDual p)).mp
      ((h (OrderDual.toDual p)).mpr UpperSet.mem_bot),
    fun h p ↦ iff_of_true ((mem_ofDual_survivalValuation_iff F hF x p).mpr (h (OrderDual.ofDual p)))
      UpperSet.mem_bot⟩

/-- `Order.survivalValuation` at $x$ equals $\bot$ in `OrderDual (UpperSet Pᵒᵈ)` if and only if
$x \in F(p)$ for every $p \in P$. -/
theorem survivalValuation_eq_bot_iff {F : P → Set α} (hF : Monotone F) {x : α} :
    survivalValuation F hF x = ⊥ ↔ ∀ p : P, x ∈ F p := by
  rw [ext_ofDual_upperSet_iff]
  exact ⟨fun h p ↦ of_not_not fun hxp ↦ UpperSet.notMem_top
      ((h (OrderDual.toDual p)).mp
        ((mem_ofDual_survivalValuation_iff F hF x (OrderDual.toDual p)).mpr hxp)),
    fun h p ↦ iff_of_false
      (fun hp ↦ (mem_ofDual_survivalValuation_iff F hF x p).mp hp (h (OrderDual.ofDual p)))
      UpperSet.notMem_top⟩

/-- For a monotone family $F : P \to \mathcal{P}(\alpha)$, an element belongs to
`Order.validComplement F` if and only if its `Order.survivalValuation` equals $\top$. -/
theorem mem_validComplement_iff_survivalValuation_eq_top {F : P → Set α} (hF : Monotone F)
    {x : α} :
    x ∈ validComplement F ↔ survivalValuation F hF x = ⊤ := by
  rw [mem_validComplement_iff, survivalValuation_eq_top_iff hF, Set.mem_iUnion, not_exists]

/-- A family $F : P \to \mathcal{P}(\alpha)$ indexed by a preorder $P$ is an exact refutation
filtration with respect to $(\mathrm{bot}, \mathrm{and}, \mathrm{or}, \mathrm{imp})$ if $F$ is
monotone and satisfies the Kripke refutation clauses for $\mathrm{bot}$, $\mathrm{and}$,
$\mathrm{or}$, and $\mathrm{imp}$ at every stage $p \in P$. -/
def IsExactRefutationFiltration (bot : α) (and or imp : α → α → α) (F : P → Set α) : Prop :=
  Monotone F ∧ (∀ p : P, bot ∈ F p) ∧
    (∀ (p : P) (x y : α), and x y ∈ F p ↔ x ∈ F p ∨ y ∈ F p) ∧
    (∀ (p : P) (x y : α), or x y ∈ F p ↔ x ∈ F p ∧ y ∈ F p) ∧
    ∀ (p : P) (x y : α), imp x y ∈ F p ↔ ∃ q ≤ p, x ∉ F q ∧ y ∈ F q

/-- Definitional characterization of `Order.IsExactRefutationFiltration`. -/
theorem isExactRefutationFiltration_def (bot : α) (and or imp : α → α → α) (F : P → Set α) :
    IsExactRefutationFiltration bot and or imp F ↔
      Monotone F ∧ (∀ p : P, bot ∈ F p) ∧
        (∀ (p : P) (x y : α), and x y ∈ F p ↔ x ∈ F p ∨ y ∈ F p) ∧
        (∀ (p : P) (x y : α), or x y ∈ F p ↔ x ∈ F p ∧ y ∈ F p) ∧
        ∀ (p : P) (x y : α), imp x y ∈ F p ↔ ∃ q ≤ p, x ∉ F q ∧ y ∈ F q := Iff.rfl

/-- Characterization of `Order.IsExactRefutationFiltration` via monotonicity and Kripke refutation
clauses. -/
@[simp, grind =] lemma isExactRefutationFiltration_iff (bot : α) (and or imp : α → α → α)
    (F : P → Set α) :
    IsExactRefutationFiltration bot and or imp F ↔
      Monotone F ∧ (∀ p : P, bot ∈ F p) ∧
        (∀ (p : P) (x y : α), and x y ∈ F p ↔ x ∈ F p ∨ y ∈ F p) ∧
        (∀ (p : P) (x y : α), or x y ∈ F p ↔ x ∈ F p ∧ y ∈ F p) ∧
        ∀ (p : P) (x y : α), imp x y ∈ F p ↔ ∃ q ≤ p, x ∉ F q ∧ y ∈ F q := Iff.rfl

section ExactFiltrationProjections

variable {bot : α} {and or imp : α → α → α} {F : P → Set α}

/-- An exact refutation filtration `F` is monotone along `P`. -/
lemma IsExactRefutationFiltration.mono (h : IsExactRefutationFiltration bot and or imp F) :
    Monotone F := h.1

/-- An exact refutation filtration refutes `bot` at every stage `p : P`. -/
lemma IsExactRefutationFiltration.bot_mem (h : IsExactRefutationFiltration bot and or imp F)
    (p : P) : bot ∈ F p := h.2.1 p

/-- An exact refutation filtration refutes `and x y` at stage `p` if and only if it refutes `x` or
`y` at stage `p`. -/
lemma IsExactRefutationFiltration.and_mem_iff (h : IsExactRefutationFiltration bot and or imp F)
    (p : P) (x y : α) : and x y ∈ F p ↔ x ∈ F p ∨ y ∈ F p := h.2.2.1 p x y

/-- An exact refutation filtration refutes `or x y` at stage `p` if and only if it refutes both `x`
and `y` at stage `p`. -/
lemma IsExactRefutationFiltration.or_mem_iff (h : IsExactRefutationFiltration bot and or imp F)
    (p : P) (x y : α) : or x y ∈ F p ↔ x ∈ F p ∧ y ∈ F p := h.2.2.2.1 p x y

/-- An exact refutation filtration refutes `imp x y` at stage `p` if and only if some stage `q ≤ p`
fails to refute `x` while refuting `y`. -/
lemma IsExactRefutationFiltration.imp_mem_iff (h : IsExactRefutationFiltration bot and or imp F)
    (p : P) (x y : α) : imp x y ∈ F p ↔ ∃ q ≤ p, x ∉ F q ∧ y ∈ F q := h.2.2.2.2 p x y

/-- For any exact refutation filtration $F$, `Order.validComplement F` is closed under Modus
Ponens. -/
theorem IsExactRefutationFiltration.validComplement_mp
    (h : IsExactRefutationFiltration bot and or imp F) {x y : α}
    (hx : x ∈ validComplement F) (hxy : imp x y ∈ validComplement F) :
    y ∈ validComplement F :=
  Order.validComplement_mp (fun p u v hu hv ↦
    ⟨p, (h.imp_mem_iff p u v).mpr ⟨p, le_rfl, fun hup ↦ hu (mem_refutedUnion_iff.mpr ⟨p, hup⟩),
      hv⟩⟩) hx hxy

end ExactFiltrationProjections

/-- If $\mathrm{bot} \in F(p)$ for every $p \in P$, `Order.survivalValuation` maps $\mathrm{bot}$
to $\bot$. -/
@[simp] theorem survivalValuation_bot {F : P → Set α} (hF : Monotone F) (bot : α)
    (hbot : ∀ p : P, bot ∈ F p) :
    survivalValuation F hF bot = ⊥ :=
  (survivalValuation_eq_bot_iff hF).mpr hbot

/-- If $F(p)$ refutes $\mathrm{and}(x, y)$ iff it refutes $x$ or $y$, `Order.survivalValuation`
maps $\mathrm{and}(x, y)$ to the Heyting meet. -/
@[simp] theorem survivalValuation_and {F : P → Set α} (hF : Monotone F) (and : α → α → α)
    (hand : ∀ (p : P) (x y : α), and x y ∈ F p ↔ x ∈ F p ∨ y ∈ F p) (x y : α) :
    survivalValuation F hF (and x y) = survivalValuation F hF x ⊓ survivalValuation F hF y := by
  rw [ext_ofDual_upperSet_iff]; intro p
  rw [mem_ofDual_survivalValuation_iff, mem_ofDual_inf_upperSet_iff,
    mem_ofDual_survivalValuation_iff, mem_ofDual_survivalValuation_iff,
    hand (OrderDual.ofDual p) x y, not_or]

/-- If $F(p)$ refutes $\mathrm{or}(x, y)$ iff it refutes both $x$ and $y$, `Order.survivalValuation`
maps $\mathrm{or}(x, y)$ to the Heyting join. -/
@[simp] theorem survivalValuation_or {F : P → Set α} (hF : Monotone F) (or : α → α → α)
    (hor : ∀ (p : P) (x y : α), or x y ∈ F p ↔ x ∈ F p ∧ y ∈ F p) (x y : α) :
    survivalValuation F hF (or x y) = survivalValuation F hF x ⊔ survivalValuation F hF y := by
  rw [ext_ofDual_upperSet_iff]; intro p
  rw [mem_ofDual_survivalValuation_iff, mem_ofDual_sup_upperSet_iff,
    mem_ofDual_survivalValuation_iff, mem_ofDual_survivalValuation_iff,
    hor (OrderDual.ofDual p) x y, not_and_or]

/-- If $F(p)$ refutes $\mathrm{imp}(x, y)$ iff some $q \le p$ fails to refute $x$ while refuting
$y$, `Order.survivalValuation` maps $\mathrm{imp}(x, y)$ to Heyting implication $\Rightarrow$. -/
@[simp] theorem survivalValuation_imp {F : P → Set α} (hF : Monotone F) (imp : α → α → α)
    (himp : ∀ (p : P) (x y : α), imp x y ∈ F p ↔ ∃ q ≤ p, x ∉ F q ∧ y ∈ F q) (x y : α) :
    survivalValuation F hF (imp x y) = survivalValuation F hF x ⇨ survivalValuation F hF y := by
  rw [ext_ofDual_upperSet_iff]; intro p
  rw [mem_ofDual_survivalValuation_iff, UpperSet.mem_ofDual_himp_iff, himp (OrderDual.ofDual p) x y]
  refine ⟨fun h q hqp hxq ↦ ?_, fun h ⟨q, hqp, hxq, hyq⟩ ↦ ?_⟩
  · rw [mem_ofDual_survivalValuation_iff] at hxq ⊢
    exact fun hyq ↦ h ⟨OrderDual.ofDual q, hqp, hxq, hyq⟩
  · exact (mem_ofDual_survivalValuation_iff F hF y (OrderDual.toDual q)).mp
      (h hqp ((mem_ofDual_survivalValuation_iff F hF x (OrderDual.toDual q)).mpr hxq)) hyq

section ExactFiltrationValuation

variable {bot : α} {and or imp : α → α → α} {F : P → Set α}

/-- Under an exact refutation filtration, `Order.survivalValuation` maps `bot` to `⊥`. -/
lemma IsExactRefutationFiltration.survivalValuation_bot
    (h : IsExactRefutationFiltration bot and or imp F) :
    survivalValuation F h.mono bot = ⊥ := Order.survivalValuation_bot h.mono bot h.bot_mem

/-- Under an exact refutation filtration, `Order.survivalValuation` maps `and x y` to the meet of
the survival valuations of `x` and `y`. -/
lemma IsExactRefutationFiltration.survivalValuation_and
    (h : IsExactRefutationFiltration bot and or imp F) (x y : α) :
    survivalValuation F h.mono (and x y) =
      survivalValuation F h.mono x ⊓ survivalValuation F h.mono y :=
  Order.survivalValuation_and h.mono and h.and_mem_iff x y

/-- Under an exact refutation filtration, `Order.survivalValuation` maps `or x y` to the join of
the survival valuations of `x` and `y`. -/
lemma IsExactRefutationFiltration.survivalValuation_or
    (h : IsExactRefutationFiltration bot and or imp F) (x y : α) :
    survivalValuation F h.mono (or x y) =
      survivalValuation F h.mono x ⊔ survivalValuation F h.mono y :=
  Order.survivalValuation_or h.mono or h.or_mem_iff x y

/-- Under an exact refutation filtration, `Order.survivalValuation` maps `imp x y` to the Heyting
implication of the survival valuations of `x` and `y`. -/
lemma IsExactRefutationFiltration.survivalValuation_imp
    (h : IsExactRefutationFiltration bot and or imp F) (x y : α) :
    survivalValuation F h.mono (imp x y) =
      survivalValuation F h.mono x ⇨ survivalValuation F h.mono y :=
  Order.survivalValuation_imp h.mono imp h.imp_mem_iff x y

/-- Under an exact refutation filtration, `Order.survivalValuation` commutes with syntactic term
evaluation `HeytingAlgebra.Term.evalSyntax`. -/
theorem survivalValuation_evalSyntax (h : IsExactRefutationFiltration bot and or imp F)
    (v : ℕ → α) (t : HeytingAlgebra.Term) :
    survivalValuation F h.mono (HeytingAlgebra.Term.evalSyntax bot and or imp v t) =
      t.eval (fun i ↦ survivalValuation F h.mono (v i)) := by
  induction t with
  | var i => rw [HeytingAlgebra.Term.evalSyntax_var, HeytingAlgebra.Term.eval_var]
  | top => rw [HeytingAlgebra.Term.evalSyntax_top, h.survivalValuation_imp,
      h.survivalValuation_bot, himp_self, HeytingAlgebra.Term.eval_top]
  | bot => rw [HeytingAlgebra.Term.evalSyntax_bot, h.survivalValuation_bot,
      HeytingAlgebra.Term.eval_bot]
  | inf _ _ ihA ihB => rw [HeytingAlgebra.Term.evalSyntax_inf, h.survivalValuation_and, ihA, ihB,
      HeytingAlgebra.Term.eval_inf]
  | sup _ _ ihA ihB => rw [HeytingAlgebra.Term.evalSyntax_sup, h.survivalValuation_or, ihA, ihB,
      HeytingAlgebra.Term.eval_sup]
  | himp _ _ ihA ihB => rw [HeytingAlgebra.Term.evalSyntax_himp, h.survivalValuation_imp, ihA, ihB,
      HeytingAlgebra.Term.eval_himp]

/-- Under an exact refutation filtration, any Heyting term evaluating identically to $\top$ in
`OrderDual (UpperSet Pᵒᵈ)` evaluates outside $\bigcup_{p \in P} F(p)$ along `evalSyntax`. -/
theorem IsExactRefutationFiltration.evalSyntax_notMem_iUnion_of_tautology
    (h : IsExactRefutationFiltration bot and or imp F) (v : ℕ → α) {t : HeytingAlgebra.Term}
    (ht : ∀ w : ℕ → OrderDual (UpperSet Pᵒᵈ), t.eval w = ⊤) :
    HeytingAlgebra.Term.evalSyntax bot and or imp v t ∉ ⋃ p : P, F p := by
  rw [← survivalValuation_eq_top_iff h.mono, survivalValuation_evalSyntax h v t]
  exact ht (fun i ↦ survivalValuation F h.mono (v i))

/-- Under an exact refutation filtration, any Heyting term evaluating identically to $\top$ in
`OrderDual (UpperSet Pᵒᵈ)` belongs to `Order.validComplement F` along `evalSyntax`. -/
theorem IsExactRefutationFiltration.evalSyntax_mem_validComplement_of_tautology
    (h : IsExactRefutationFiltration bot and or imp F) (v : ℕ → α) {t : HeytingAlgebra.Term}
    (ht : ∀ w : ℕ → OrderDual (UpperSet Pᵒᵈ), t.eval w = ⊤) :
    HeytingAlgebra.Term.evalSyntax bot and or imp v t ∈ validComplement F := by
  rw [mem_validComplement_iff_survivalValuation_eq_top h.mono, survivalValuation_evalSyntax h v t]
  exact ht (fun i ↦ survivalValuation F h.mono (v i))

end ExactFiltrationValuation

section HeytingAlgebraFiltration

variable {β : Type*} [HeytingAlgebra β] {F : P → Set β}

/-- On a Heyting algebra $\beta$, an exact refutation filtration with respect to
$(\bot, \sqcap, \sqcup, \Rightarrow)$ makes `Order.survivalValuation` satisfy
`HeytingAlgebra.IsHeytingHom`. -/
theorem IsExactRefutationFiltration.isHeytingHom_survivalValuation
    (h : IsExactRefutationFiltration (⊥ : β) (· ⊓ ·) (· ⊔ ·) (· ⇨ ·) F) :
    HeytingAlgebra.IsHeytingHom (survivalValuation F h.mono) := by
  rw [HeytingAlgebra.isHeytingHom_iff]
  refine ⟨?_, h.survivalValuation_bot, h.survivalValuation_and, h.survivalValuation_or,
    h.survivalValuation_imp⟩
  have htop : (⊤ : β) = (⊥ : β) ⇨ ⊥ := himp_self.symm
  rw [htop, h.survivalValuation_imp, h.survivalValuation_bot, himp_self]

/-- Bundled `HeytingHom` induced by `Order.survivalValuation` for an exact refutation filtration on
a Heyting algebra $\beta$. -/
def IsExactRefutationFiltration.survivalValuationHeytingHom
    (h : IsExactRefutationFiltration (⊥ : β) (· ⊓ ·) (· ⊔ ·) (· ⇨ ·) F) :
    HeytingHom β (OrderDual (UpperSet Pᵒᵈ)) :=
  HeytingHom.ofIsHeytingHom h.isHeytingHom_survivalValuation

@[simp, grind =] lemma IsExactRefutationFiltration.survivalValuationHeytingHom_apply
    (h : IsExactRefutationFiltration (⊥ : β) (· ⊓ ·) (· ⊔ ·) (· ⇨ ·) F) (x : β) :
    h.survivalValuationHeytingHom x = survivalValuation F h.mono x := rfl

/-- On a Heyting algebra $\beta$ equipped with an exact refutation filtration, every Heyting term
evaluating identically to $\top$ in `OrderDual (UpperSet Pᵒᵈ)` evaluates outside
$\bigcup_{p \in P} F(p)$. -/
theorem IsExactRefutationFiltration.term_eval_notMem_iUnion_of_tautology
    (h : IsExactRefutationFiltration (⊥ : β) (· ⊓ ·) (· ⊔ ·) (· ⇨ ·) F) (v : ℕ → β)
    {t : HeytingAlgebra.Term} (ht : ∀ w : ℕ → OrderDual (UpperSet Pᵒᵈ), t.eval w = ⊤) :
    t.eval v ∉ ⋃ p : P, F p := by
  rw [← survivalValuation_eq_top_iff h.mono, h.isHeytingHom_survivalValuation.map_eval v t]
  exact ht (survivalValuation F h.mono ∘ v)

end HeytingAlgebraFiltration

section HilbertAxiomExclusion

variable {bot : α} {and or imp : α → α → α} {F : P → Set α}

/-- Under an exact refutation filtration, $\mathrm{imp}(x, x)$ is never refuted. -/
theorem IsExactRefutationFiltration.notMem_iUnion_imp_self
    (h : IsExactRefutationFiltration bot and or imp F) (x : α) :
    imp x x ∉ ⋃ p : P, F p := by
  rw [← survivalValuation_eq_top_iff h.mono, h.survivalValuation_imp]; exact himp_self

/-- Under an exact refutation filtration, $\mathrm{and}(\mathrm{imp}(x, x), \mathrm{imp}(x, x))$ is
never refuted. -/
theorem IsExactRefutationFiltration.notMem_iUnion_and_imp_self
    (h : IsExactRefutationFiltration bot and or imp F) (x : α) :
    and (imp x x) (imp x x) ∉ ⋃ p : P, F p := by
  rw [← survivalValuation_eq_top_iff h.mono, h.survivalValuation_and, h.survivalValuation_imp,
    himp_self, top_inf_eq]

/-- Exclusion of the intuitionistic K-axiom scheme $\mathrm{imp}(x, \mathrm{imp}(y, x))$. -/
theorem IsExactRefutationFiltration.notMem_iUnion_imp_const
    (h : IsExactRefutationFiltration bot and or imp F) (x y : α) :
    imp x (imp y x) ∉ ⋃ p : P, F p := by
  rw [← survivalValuation_eq_top_iff h.mono, h.survivalValuation_imp, h.survivalValuation_imp,
    himp_eq_top_iff, le_himp_iff]
  exact inf_le_left

/-- Exclusion of the intuitionistic S-axiom scheme
$(x \to_0 (y \to_0 z)) \to_0 ((x \to_0 y) \to_0 (x \to_0 z))$. -/
theorem IsExactRefutationFiltration.notMem_iUnion_imp_distrib
    (h : IsExactRefutationFiltration bot and or imp F) (x y z : α) :
    imp (imp x (imp y z)) (imp (imp x y) (imp x z)) ∉ ⋃ p : P, F p := by
  rw [← survivalValuation_eq_top_iff h.mono]
  simp only [h.survivalValuation_imp, himp_eq_top_iff, le_himp_iff]
  refine (le_inf ((inf_le_inf_right _ inf_le_left).trans himp_inf_le)
    ((inf_le_inf_right _ inf_le_right).trans himp_inf_le)).trans himp_inf_le

/-- Exclusion of the swapped intuitionistic S-axiom scheme
$(x \to_0 y) \to_0 ((x \to_0 (y \to_0 z)) \to_0 (x \to_0 z))$. -/
theorem IsExactRefutationFiltration.notMem_iUnion_imp_distrib_swap
    (h : IsExactRefutationFiltration bot and or imp F) (x y z : α) :
    imp (imp x y) (imp (imp x (imp y z)) (imp x z)) ∉ ⋃ p : P, F p := by
  rw [← survivalValuation_eq_top_iff h.mono]
  simp only [h.survivalValuation_imp, himp_eq_top_iff, le_himp_iff]
  refine (le_inf ((inf_le_inf_right _ inf_le_right).trans himp_inf_le)
    ((inf_le_inf_right _ inf_le_left).trans himp_inf_le)).trans himp_inf_le

/-- Exclusion of left conjunction elimination $\mathrm{imp}(\mathrm{and}(x, y), x)$. -/
theorem IsExactRefutationFiltration.notMem_iUnion_imp_and_left
    (h : IsExactRefutationFiltration bot and or imp F) (x y : α) :
    imp (and x y) x ∉ ⋃ p : P, F p := by
  rw [← survivalValuation_eq_top_iff h.mono, h.survivalValuation_imp, h.survivalValuation_and,
    himp_eq_top_iff]
  exact inf_le_left

/-- Exclusion of right conjunction elimination $\mathrm{imp}(\mathrm{and}(x, y), y)$. -/
theorem IsExactRefutationFiltration.notMem_iUnion_imp_and_right
    (h : IsExactRefutationFiltration bot and or imp F) (x y : α) :
    imp (and x y) y ∉ ⋃ p : P, F p := by
  rw [← survivalValuation_eq_top_iff h.mono, h.survivalValuation_imp, h.survivalValuation_and,
    himp_eq_top_iff]
  exact inf_le_right

/-- Exclusion of conjunction introduction $\mathrm{imp}(x, \mathrm{imp}(y, \mathrm{and}(x, y)))$. -/
theorem IsExactRefutationFiltration.notMem_iUnion_imp_and_intro
    (h : IsExactRefutationFiltration bot and or imp F) (x y : α) :
    imp x (imp y (and x y)) ∉ ⋃ p : P, F p := by
  rw [← survivalValuation_eq_top_iff h.mono, h.survivalValuation_imp, h.survivalValuation_imp,
    h.survivalValuation_and, himp_eq_top_iff, le_himp_iff]

/-- Exclusion of left disjunction introduction $\mathrm{imp}(x, \mathrm{or}(x, y))$. -/
theorem IsExactRefutationFiltration.notMem_iUnion_imp_or_left
    (h : IsExactRefutationFiltration bot and or imp F) (x y : α) :
    imp x (or x y) ∉ ⋃ p : P, F p := by
  rw [← survivalValuation_eq_top_iff h.mono, h.survivalValuation_imp, h.survivalValuation_or,
    himp_eq_top_iff]
  exact le_sup_left

/-- Exclusion of right disjunction introduction $\mathrm{imp}(y, \mathrm{or}(x, y))$. -/
theorem IsExactRefutationFiltration.notMem_iUnion_imp_or_right
    (h : IsExactRefutationFiltration bot and or imp F) (x y : α) :
    imp y (or x y) ∉ ⋃ p : P, F p := by
  rw [← survivalValuation_eq_top_iff h.mono, h.survivalValuation_imp, h.survivalValuation_or,
    himp_eq_top_iff]
  exact le_sup_right

/-- Exclusion of disjunction elimination
$(x \to_0 z) \to_0 ((y \to_0 z) \to_0 ((x \vee_0 y) \to_0 z))$. -/
theorem IsExactRefutationFiltration.notMem_iUnion_imp_or_elim
    (h : IsExactRefutationFiltration bot and or imp F) (x y z : α) :
    imp (imp x z) (imp (imp y z) (imp (or x y) z)) ∉ ⋃ p : P, F p := by
  rw [← survivalValuation_eq_top_iff h.mono]
  simp only [h.survivalValuation_imp, h.survivalValuation_or, himp_eq_top_iff, le_himp_iff]
  rw [inf_comm, ← le_himp_iff]
  refine sup_le (le_himp_iff.mpr ?_) (le_himp_iff.mpr ?_)
  · rw [inf_comm]; exact (inf_le_inf_right _ inf_le_left).trans himp_inf_le
  · rw [inf_comm]; exact (inf_le_inf_right _ inf_le_right).trans himp_inf_le

/-- Exclusion of curried disjunction elimination
$(x \vee_0 y) \to_0 ((x \to_0 z) \to_0 ((y \to_0 z) \to_0 z))$. -/
theorem IsExactRefutationFiltration.notMem_iUnion_or_imp_elim
    (h : IsExactRefutationFiltration bot and or imp F) (x y z : α) :
    imp (or x y) (imp (imp x z) (imp (imp y z) z)) ∉ ⋃ p : P, F p := by
  rw [← survivalValuation_eq_top_iff h.mono]
  simp only [h.survivalValuation_imp, h.survivalValuation_or, himp_eq_top_iff]
  refine sup_le ?_ ?_
  · rw [le_himp_iff, le_himp_iff]; exact inf_le_left.trans ((inf_comm _ _).le.trans himp_inf_le)
  · rw [le_himp_iff, le_himp_iff, inf_right_comm]
    exact inf_le_left.trans ((inf_comm _ _).le.trans himp_inf_le)

/-- Exclusion of the ex-falso explosion axiom scheme $\mathrm{imp}(\mathrm{bot}, x)$. -/
theorem IsExactRefutationFiltration.notMem_iUnion_imp_bot
    (h : IsExactRefutationFiltration bot and or imp F) (x : α) :
    imp bot x ∉ ⋃ p : P, F p := by
  rw [← survivalValuation_eq_top_iff h.mono, h.survivalValuation_imp, h.survivalValuation_bot,
    himp_eq_top_iff]
  exact bot_le

end HilbertAxiomExclusion

end SurvivalValuationAndExactFiltration

section CanonicalRepresentationAndWitnesses

/-- The canonical refutation filtration on `OrderDual (UpperSet Pᵒᵈ)` refuting an element $U$ at
stage $p \in P$ whenever $p \notin U$. -/
def canonicalRefutationFiltration (P : Type*) [Preorder P] (p : P) :
    Set (OrderDual (UpperSet Pᵒᵈ)) :=
  {U : OrderDual (UpperSet Pᵒᵈ) | OrderDual.toDual p ∉ (OrderDual.ofDual U : UpperSet Pᵒᵈ)}

/-- Unfolding equation for `Order.canonicalRefutationFiltration`. -/
theorem canonicalRefutationFiltration_def (P : Type*) [Preorder P] (p : P) :
    canonicalRefutationFiltration P p =
      {U : OrderDual (UpperSet Pᵒᵈ) | OrderDual.toDual p ∉ (OrderDual.ofDual U : UpperSet Pᵒᵈ)} :=
  rfl

/-- Membership characterization for `Order.canonicalRefutationFiltration`. -/
@[simp, grind =] lemma mem_canonicalRefutationFiltration_iff {P : Type*} [Preorder P] (p : P)
    (U : OrderDual (UpperSet Pᵒᵈ)) :
    U ∈ canonicalRefutationFiltration P p ↔
      OrderDual.toDual p ∉ (OrderDual.ofDual U : UpperSet Pᵒᵈ) := Iff.rfl

/-- For every preorder $P$, `Order.canonicalRefutationFiltration P` is an exact refutation
filtration on `OrderDual (UpperSet Pᵒᵈ)` with respect to $(\bot, \sqcap, \sqcup, \Rightarrow)$. -/
theorem isExactRefutationFiltration_canonical (P : Type*) [Preorder P] :
    IsExactRefutationFiltration (⊥ : OrderDual (UpperSet Pᵒᵈ)) (· ⊓ ·) (· ⊔ ·) (· ⇨ ·)
      (canonicalRefutationFiltration P) := by
  rw [isExactRefutationFiltration_iff]
  refine ⟨fun p q hpq U hUp hUq ↦ hUp ((OrderDual.ofDual U : UpperSet Pᵒᵈ).upper hpq hUq),
    fun _ ↦ UpperSet.notMem_top, fun p U V ↦ ?_, fun p U V ↦ ?_, fun p U V ↦ ?_⟩
  · simp only [mem_canonicalRefutationFiltration_iff, mem_ofDual_inf_upperSet_iff, not_and_or]
  · simp only [mem_canonicalRefutationFiltration_iff, mem_ofDual_sup_upperSet_iff, not_or]
  · simp only [mem_canonicalRefutationFiltration_iff, UpperSet.mem_ofDual_himp_iff, not_not]
    exact ⟨fun h ↦ by_contra fun hn ↦ h fun q hqp hUq ↦ of_not_not fun hVq ↦
        hn ⟨OrderDual.ofDual q, hqp, hUq, hVq⟩,
      fun ⟨_, hqp, hUq, hVq⟩ hall ↦ hVq (hall hqp hUq)⟩

/-- Evaluating `Order.survivalValuation` along `Order.canonicalRefutationFiltration P` recovers
every element of `OrderDual (UpperSet Pᵒᵈ)` identically. -/
@[simp] theorem survivalValuation_canonicalRefutationFiltration (P : Type*) [Preorder P]
    (U : OrderDual (UpperSet Pᵒᵈ)) :
    survivalValuation (canonicalRefutationFiltration P)
      (isExactRefutationFiltration_canonical P).mono U = U := by
  rw [ext_ofDual_upperSet_iff]; intro p
  rw [mem_ofDual_survivalValuation_iff, mem_canonicalRefutationFiltration_iff,
    OrderDual.toDual_ofDual, not_not]

/-- Initial-segment downward-closed subset $\{k \in \mathbb{N} \mid k \le n\}$ viewed in
`OrderDual (UpperSet ℕᵒᵈ)`. -/
def natInitialSegmentUpset (n : ℕ) : OrderDual (UpperSet ℕᵒᵈ) :=
  OrderDual.toDual
    ⟨{p : ℕᵒᵈ | OrderDual.ofDual p ≤ n},
      fun _ _ hab ha ↦ (OrderDual.ofDual_le_ofDual.mp hab).trans ha⟩

/-- Unfolding equation for `Order.natInitialSegmentUpset`. -/
theorem natInitialSegmentUpset_def (n : ℕ) :
    natInitialSegmentUpset n = OrderDual.toDual ⟨{p : ℕᵒᵈ | OrderDual.ofDual p ≤ n},
      fun _ _ hab ha ↦ (OrderDual.ofDual_le_ofDual.mp hab).trans ha⟩ := rfl

/-- Membership characterization for `Order.natInitialSegmentUpset`. -/
@[simp, grind =] lemma mem_ofDual_natInitialSegmentUpset_iff (n : ℕ) (p : ℕᵒᵈ) :
    p ∈ (OrderDual.ofDual (natInitialSegmentUpset n) : UpperSet ℕᵒᵈ) ↔ OrderDual.ofDual p ≤ n :=
  Iff.rfl

/-- The canonical $\mathbb{N}$-indexed refutation filtration `Order.canonicalRefutationFiltration ℕ`
is strictly increasing across levels. -/
theorem canonicalRefutationFiltration_nat_strictMono :
    StrictMono (canonicalRefutationFiltration ℕ) := by
  intro m n hmn
  refine Set.ssubset_iff_subset_ne.mpr
    ⟨(isExactRefutationFiltration_canonical ℕ).mono hmn.le, fun heq ↦ ?_⟩
  have hm : natInitialSegmentUpset m ∉ canonicalRefutationFiltration ℕ m := by
    simp only [mem_canonicalRefutationFiltration_iff, mem_ofDual_natInitialSegmentUpset_iff,
      OrderDual.ofDual_toDual, not_not, le_rfl]
  have hn : natInitialSegmentUpset m ∈ canonicalRefutationFiltration ℕ n := by
    simpa only [mem_canonicalRefutationFiltration_iff, mem_ofDual_natInitialSegmentUpset_iff,
      OrderDual.ofDual_toDual, not_le] using hmn
  exact hm (heq ▸ hn)

/-- Positive non-vacuity witness: there exists a nontrivial carrier equipped with an exact
$\mathbb{N}$-indexed refutation filtration. -/
theorem exists_nontrivial_isExactRefutationFiltration_nat :
    ∃ (α : Type) (_ : Nontrivial α) (bot : α) (and or imp : α → α → α) (F : ℕ → Set α),
      IsExactRefutationFiltration bot and or imp F :=
  ⟨OrderDual (UpperSet ℕᵒᵈ), @UpperSet.nontrivial_orderDual_of_nonempty ℕᵒᵈ _ ⟨OrderDual.toDual 0⟩,
    ⊥, (· ⊓ ·), (· ⊔ ·), (· ⇨ ·), canonicalRefutationFiltration ℕ,
    isExactRefutationFiltration_canonical ℕ⟩

/-- Negative non-tautology witness: there exists a nontrivial carrier and $\mathbb{N}$-indexed
family failing `Order.IsExactRefutationFiltration`. -/
theorem exists_nontrivial_not_isExactRefutationFiltration_nat :
    ∃ (α : Type) (_ : Nontrivial α) (bot : α) (and or imp : α → α → α) (F : ℕ → Set α),
      ¬ IsExactRefutationFiltration bot and or imp F :=
  ⟨OrderDual (UpperSet ℕᵒᵈ), @UpperSet.nontrivial_orderDual_of_nonempty ℕᵒᵈ _ ⟨OrderDual.toDual 0⟩,
    ⊥, (· ⊓ ·), (· ⊔ ·), (· ⇨ ·), fun _ ↦ ∅, fun h ↦ h.bot_mem 0⟩

end CanonicalRepresentationAndWitnesses

end Order
