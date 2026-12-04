module

public import PaperLib.SetTheory.CumulativeHierarchy.Ackermann
public import PaperLib.SetTheory.InnerModel.ConstructibleCondensation
public import PaperLib.SetTheory.FineStructureDeterminacy.JensenGCH
import Mathlib.ModelTheory.Skolem

/-!
# Gödel's Constructible Hierarchy: Rank, GCH, and Condensation

Develops the standard API for Gödel's constructible hierarchy `L = ZFSet.constructibleClass` and
its stages `L_α = ZFSet.constructible α` over `ZFSet.{u}` under standard Lean axioms:

1. **Constructible rank (`ZFSet.constructibleRank`) & stage cardinalities**: defines the
   constructible rank of a constructible set (`sInf {α | x ∈ constructible (α + 1)}`), proves its
   order/membership equivalences, strict monotonicity under `∈`, evaluation on ordinals, Ackermann
   tower cardinalities at finite stages, and stability `|Def(x)| = |x|` on infinite sets.
2. **Inner-model minimality, $(V = L)^L$, global well-order $<_L$, and GCH**: packages the
   minimality of `constructibleClass` among all inner models, internal truth of $V = L$
   (`ZFSet.constructibleClass_models_VL`, `ZFSet.constructibleClass_models_axVL`), the
   $\Sigma_1$-definable global well-order `phiGlobalWL`, and GCH inside `constructibleClass` as
   well as under the universe assumption `constructibleClass = Set.univ`.
3. **Bounded-stage subset theorem via Gödel condensation & Downward Löwenheim–Skolem**: proves
   `ZFSet.exists_mem_constructible_lt_ord_succ_of_subset`, `ZFSet.card_subset_constructible_lt`,
   and `ZFSet.powerset_inter_constructibleClass_subset` using
   `ZFSet.exists_constructible_iso_of_elementarySubstructure` and
   `FirstOrder.Language.exists_elementarySubstructure_card_eq`.
4. **Non-degenerate witnesses**: stage coincidence $L_\omega = V_\omega$ alongside strict
   separation $L_{\omega + 1} \subsetneq V_{\omega + 1}$, plus concrete constructible rank
   evaluations at `∅`, `{∅}`, `{{∅}}`, and `ZFSet.omega`.

## Main declarations

* `ZFSet.constructibleRank`, `ZFSet.constructibleRank_def`,
  `ZFSet.mem_constructible_add_one_constructibleRank`, `ZFSet.constructibleRank_le_iff`,
  `ZFSet.constructibleRank_lt_iff`, `ZFSet.constructibleRank_strict_lt_of_mem`,
  `ZFSet.constructibleRank_toZFSet`.
* `ZFSet.card_constructible_natCast`, `ZFSet.card_constructible_natCast_eq`,
  `ZFSet.card_definablePowerset_of_omega0_le`.
* `ZFSet.constructibleClass_isSmallestInnerModel`, `ZFSet.constructibleClass_models_VL`,
  `ZFSet.constructibleClass_models_axVL`, `ZFSet.constructible_wellOrder`,
  `ZFSet.constructible_wellOrder_definable`, `ZFSet.constructibleClass_satisfiesGCH`,
  `ZFSet.gch_of_constructibleClass_eq_univ_innerModel`.
* `ZFSet.exists_mem_constructible_lt_ord_succ_of_subset`, `ZFSet.card_subset_constructible_lt`,
  `ZFSet.powerset_inter_constructibleClass_subset`.
* `ZFSet.constructibleRank_empty`, `ZFSet.constructibleRank_singleton_empty`,
  `ZFSet.constructibleRank_singleton_singleton_empty`, `ZFSet.constructibleRank_omega`,
  `ZFSet.constructible_omega0_coincidence_and_succ_separation`.
-/

public section

universe u

open scoped Cardinal FirstOrder Ordinal
open Cardinal FirstOrder FirstOrder.Language Order Ordinal

namespace ZFSet

/-! ### 1. Constructible Rank and Stage Cardinalities -/

/-- The constructible rank of `x : ZFSet.{u}`, defined as the least ordinal `α` such that
`x ∈ constructible (α + 1)` (returning `0` when the set of such ordinals is empty). -/
@[expose] noncomputable def constructibleRank (x : ZFSet.{u}) : Ordinal.{u} :=
  sInf {α : Ordinal.{u} | x ∈ constructible (α + 1)}

/-- Definitional unfolding of `ZFSet.constructibleRank`. -/
theorem constructibleRank_def (x : ZFSet.{u}) :
    x.constructibleRank = sInf {α : Ordinal.{u} | x ∈ constructible (α + 1)} := by
  rfl

/-- Every constructible set `x ∈ constructibleClass` belongs to
`constructible (x.constructibleRank + 1)`. -/
theorem mem_constructible_add_one_constructibleRank {x : ZFSet.{u}}
    (hx : x ∈ constructibleClass.{u}) :
    x ∈ constructible (x.constructibleRank + 1) := by
  obtain ⟨β, hβ⟩ := mem_constructibleClass_iff.mp hx
  have hne : {α : Ordinal.{u} | x ∈ constructible (α + 1)}.Nonempty :=
    ⟨β, constructible_subset_of_le le_self_add hβ⟩
  exact csInf_mem hne

/-- For `x ∈ constructibleClass`, `x.constructibleRank ≤ α` iff `x ∈ constructible (α + 1)`. -/
theorem constructibleRank_le_iff {x : ZFSet.{u}} (hx : x ∈ constructibleClass.{u})
    {α : Ordinal.{u}} :
    x.constructibleRank ≤ α ↔ x ∈ constructible (α + 1) := by
  constructor
  · intro hle
    exact constructible_subset_of_le (Order.succ_le_succ hle)
      (mem_constructible_add_one_constructibleRank hx)
  · intro hmem
    exact csInf_le (OrderBot.bddBelow _) hmem

/-- For `x ∈ constructibleClass`, `x.constructibleRank < α` iff `x ∈ constructible α`. -/
theorem constructibleRank_lt_iff {x : ZFSet.{u}} (hx : x ∈ constructibleClass.{u})
    {α : Ordinal.{u}} :
    x.constructibleRank < α ↔ x ∈ constructible α := by
  constructor
  · intro hlt
    exact constructible_subset_of_le (Order.add_one_le_of_lt hlt)
      (mem_constructible_add_one_constructibleRank hx)
  · intro hmem
    induction α using Ordinal.limitRecOn with
    | zero =>
      rw [constructible_zero] at hmem
      exact (notMem_empty _ hmem).elim
    | add_one γ _ =>
      exact lt_of_le_of_lt ((constructibleRank_le_iff hx).mpr hmem) (Order.lt_succ γ)
    | limit γ hγ _ =>
      rw [constructible_of_isSuccLimit hγ, mem_iUnion] at hmem
      obtain ⟨⟨δ, hδγ⟩, hxδ⟩ := hmem
      have hδ1 : x ∈ constructible (δ + 1) :=
        constructible_subset_of_le le_self_add hxδ
      exact ((constructibleRank_le_iff hx).mpr hδ1).trans_lt hδγ

/-- Constructible rank strictly increases with membership on `constructibleClass`. -/
theorem constructibleRank_strict_lt_of_mem {x y : ZFSet.{u}} (hxy : x ∈ y)
    (hy : y ∈ constructibleClass.{u}) :
    x.constructibleRank < y.constructibleRank := by
  have hx : x ∈ constructibleClass.{u} := isTransitiveClass_constructibleClass.mem_of_mem hy hxy
  have hyStage : y ∈ (constructible y.constructibleRank).definablePowerset := by
    rw [← constructible_add_one]
    exact mem_constructible_add_one_constructibleRank hy
  have hxStage : x ∈ constructible y.constructibleRank :=
    subset_of_mem_definablePowerset hyStage hxy
  exact (constructibleRank_lt_iff hx).mpr hxStage

/-- The constructible rank of a von Neumann ordinal `α.toZFSet` is `α`. -/
@[simp]
theorem constructibleRank_toZFSet (α : Ordinal.{u}) :
    α.toZFSet.constructibleRank = α := by
  have hL : α.toZFSet ∈ constructibleClass.{u} := toZFSet_mem_constructibleClass α
  refine le_antisymm ((constructibleRank_le_iff hL).mpr (toZFSet_mem_constructible_add_one α)) ?_
  by_contra! hlt
  have hmem := (constructibleRank_lt_iff hL).mp hlt
  exact (lt_irrefl α) (toZFSet_mem_constructible_iff.mp hmem)

/-- At every finite ordinal `n : ℕ`, the constructible stage `L_n` has cardinality
`ackermannTower n`. -/
theorem card_constructible_natCast (n : ℕ) :
    Nat.card (constructible (n : Ordinal.{u})) = ackermannTower n := by
  rw [constructible_natCast, natCard_vonNeumann_natCast]

/-- Cardinal-valued formulation at finite stage `n : ℕ`:
`(constructible (n : Ordinal.{u})).card = (ackermannTower n : Cardinal.{u})`. -/
theorem card_constructible_natCast_eq (n : ℕ) :
    (constructible (n : Ordinal.{u})).card = (ackermannTower n : Cardinal.{u}) := by
  rw [← Cardinal.lift_inj.{u, u + 1}, ← cardinalMk_coe_sort, Cardinal.lift_natCast,
    constructible_natCast]
  have heq := Cardinal.mk_congr ((ackermannStageEquiv.{u} n).symm.trans Equiv.ulift.symm)
  simpa using heq

/-- For every infinite set `x` (`ℵ₀ ≤ x.card`), its definable powerset has the same cardinality:
`|Def(x)| = |x|`. -/
theorem card_definablePowerset_of_omega0_le {x : ZFSet.{u}} (hx : ℵ₀ ≤ x.card) :
    x.definablePowerset.card = x.card := by
  refine le_antisymm ((card_definablePowerset_le x).trans (max_eq_right hx).le) ?_
  rw [← Cardinal.lift_le.{u + 1, u}, ← cardinalMk_coe_sort, ← cardinalMk_coe_sort]
  refine Cardinal.mk_le_of_injective
    (f := fun a : x ↦ (⟨{a.1}, singleton_mem_definablePowerset a.2⟩ : x.definablePowerset))
    fun a b hab ↦ ?_
  exact Subtype.ext (singleton_inj.mp (Subtype.mk.inj hab))

/-! ### 2. Inner-Model Minimality, $(V = L)^L$, Global Well-Order $<_L$, and GCH -/

/-- `constructibleClass` is the smallest inner model of $\mathrm{ZFC}$: it is itself an inner
model of $\mathrm{ZFC}$ and is contained in every inner model `M`. -/
theorem constructibleClass_isSmallestInnerModel :
    constructibleClass.{u}.IsInnerModelZFC ∧
      ∀ M : ZFClass.{u}, M.IsInnerModel → constructibleClass.{u} ⊆ M :=
  ⟨isInnerModelZFC_constructibleClass_aux,
    fun _ hM ↦ constructibleClass_subset_of_isInnerModel hM⟩

/-- Internal stage coverage $(V = L)^L$: every element of `constructibleClass` lies in a stage
`constructible α` that itself belongs to `constructibleClass`. -/
theorem constructibleClass_models_VL :
    ∀ x ∈ constructibleClass.{u},
      ∃ α : Ordinal.{u}, x ∈ constructible α ∧ constructible α ∈ constructibleClass.{u} := by
  intro x hx
  obtain ⟨α, hα⟩ := mem_constructibleClass_iff.mp hx
  exact ⟨α, hα, constructible_mem_constructibleClass α⟩

/-- First-order sentence formulation of the Axiom of Constructibility: there exists an
$\mathcal{L}_{\in}$-sentence `ax` satisfied by a $\mathrm{ZFC}$ inner model `M` if and only if
`M ⊆ constructibleClass`, and `constructibleClass ⊨ ax`. -/
theorem constructibleClass_models_axVL :
    ∃ ax : Language.set.Sentence,
      (∀ M : ZFClass.{u}, M.IsInnerModelZFC →
        (M ⊨ ax ↔ ∀ x ∈ M, x ∈ constructibleClass.{u})) ∧
      constructibleClass.{u} ⊨ ax :=
  exists_axVL

/-- Global well-order on `constructibleClass`: there exists a well-ordering relation on
`constructibleClass`. -/
theorem constructible_wellOrder :
    ∃ r : constructibleClass.{u} → constructibleClass.{u} → Prop,
      IsWellOrder (constructibleClass.{u} : Type (u + 1)) r :=
  ⟨_, isWellOrder_phiGlobalWL_constructibleClass⟩

/-- Definable global well-order $<_L$ on `constructibleClass`: `ZFSet.phiGlobalWL` is
Lévy-$\Sigma_1$ and defines a strict well-order on `constructibleClass`. -/
theorem constructible_wellOrder_definable :
    phiGlobalWL.{u}.IsLevySigma 1 ∧
      IsWellOrder (constructibleClass.{u} : Type (u + 1))
        (fun x y ↦ phiGlobalWL.{u}.Realize Empty.elim ![x, y]) :=
  ⟨isLevySigma_phiGlobalWL, isWellOrder_phiGlobalWL_constructibleClass⟩

/-- Gödel's constructible universe `constructibleClass` satisfies the Generalized Continuum
Hypothesis. -/
theorem constructibleClass_satisfiesGCH : constructibleClass.{u}.SatisfiesGCH :=
  satisfiesGCH_constructibleClass_aux

/-- Under $V = L$ (`constructibleClass = Set.univ`), the ambient universe satisfies the
Generalized Continuum Hypothesis: `2 ^ κ = Order.succ κ` for every infinite cardinal `κ`. -/
theorem gch_of_constructibleClass_eq_univ_innerModel (hVL : constructibleClass.{u} = Set.univ) :
    ∀ κ : Cardinal.{u}, ℵ₀ ≤ κ → (2 : Cardinal.{u}) ^ κ = Order.succ κ :=
  ZFClass.satisfiesGCH_univ_iff.mp (hVL ▸ satisfiesGCH_constructibleClass_aux)

/-! ### 3. Bounded-Stage Subset Theorem via Downward Löwenheim–Skolem and Condensation -/

private lemma omega0_le_of_isSuccLimit {γ : Ordinal.{u}} (hγ : IsSuccLimit γ) :
    Ordinal.omega0 ≤ γ := by
  by_contra! hlt
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hlt
  rcases n with _ | k
  · exact hγ.ne_bot Nat.cast_zero
  · exact Order.not_isSuccLimit_succ k (by simp [Nat.cast_succ] at hγ)

/-- **Bounded-stage subset theorem**: for every infinite ordinal `α` (`ω ≤ α`), every
constructible subset `A ∈ constructibleClass` with `A ⊆ constructible α` belongs to
`constructible γ` for some ordinal `γ < (Order.succ α.card).ord`. -/
theorem exists_mem_constructible_lt_ord_succ_of_subset {α : Ordinal.{u}}
    (hα : Ordinal.omega0 ≤ α) {A : ZFSet.{u}} (hAL : A ∈ constructibleClass.{u})
    (hsub : A ⊆ constructible α) :
    ∃ γ : Ordinal.{u}, γ < (Order.succ α.card).ord ∧ A ∈ constructible γ := by
  classical
  obtain ⟨β₀, hAβ₀⟩ := mem_constructibleClass_iff.mp hAL
  let β : Ordinal.{u} := max α β₀ + Ordinal.omega0
  have hβ : IsSuccLimit β := Ordinal.isSuccLimit_add (max α β₀) Ordinal.isSuccLimit_omega0
  have hαβ : α ≤ β := (le_max_left α β₀).trans le_self_add
  have hAβ : A ∈ constructible β :=
    constructible_subset_of_le ((le_max_right α β₀).trans le_self_add) hAβ₀
  let Lβ := (constructible β : ZFClass.{u})
  let s : Set Lβ := {x : Lβ | x.1 ∈ constructible α ∨ x.1 = A}
  have hκinf : ℵ₀ ≤ α.card := by
    rw [← Ordinal.card_omega0]
    exact Ordinal.card_le_card hα
  have hs_le : Cardinal.lift.{u, u + 1} #s ≤ Cardinal.lift.{u + 1, u} α.card := by
    let eSub : {x : Lβ | x.1 ∈ constructible α} ≃ (constructible α) :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, constructible_subset_of_le hαβ y.2⟩, y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hs_sub : s ⊆ {x : Lβ | x.1 ∈ constructible α} ∪ {⟨A, hAβ⟩} := fun x hx ↦ by
      rcases hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr (Subtype.ext hx)
    have hcard_s : #s ≤ Cardinal.lift.{u + 1, u} α.card + 1 := by
      calc #s ≤ #({x : Lβ | x.1 ∈ constructible α} ∪ ({⟨A, hAβ⟩} : Set Lβ) : Set Lβ) :=
              Cardinal.mk_le_mk_of_subset hs_sub
        _ ≤ #{x : Lβ | x.1 ∈ constructible α} + #({⟨A, hAβ⟩} : Set Lβ) := Cardinal.mk_union_le _ _
        _ = #(constructible α) + 1 := by rw [Cardinal.mk_congr eSub, Cardinal.mk_singleton]
        _ = Cardinal.lift.{u + 1, u} α.card + 1 := by
              rw [cardinalMk_coe_sort, card_constructible_of_omega0_le hα]
    have hadd1 : Cardinal.lift.{u + 1, u} α.card + 1 = Cardinal.lift.{u + 1, u} α.card :=
      Cardinal.add_one_eq (by simpa using (Cardinal.lift_le.{u + 1, u}.mpr hκinf))
    simpa [Cardinal.lift_lift] using Cardinal.lift_le.{u, u + 1}.mpr (hcard_s.trans_eq hadd1)
  have hLang : Cardinal.lift.{u, 0} Language.set.card ≤ Cardinal.lift.{0, u} α.card := by
    have hle : Language.set.card ≤ (ℵ₀ : Cardinal.{0}) := by
      rw [FirstOrder.Language.card]; exact Cardinal.mk_le_aleph0
    calc Cardinal.lift.{u, 0} Language.set.card
        ≤ Cardinal.lift.{u, 0} (ℵ₀ : Cardinal.{0}) := Cardinal.lift_le.mpr hle
      _ = (ℵ₀ : Cardinal.{u}) := by simp
      _ ≤ Cardinal.lift.{0, u} α.card := by simpa using hκinf
  have hMge : Cardinal.lift.{u + 1, u} α.card ≤ Cardinal.lift.{u, u + 1} #Lβ := by
    have hsubβ : α.card ≤ (constructible β).card := by
      rw [← card_constructible_of_omega0_le hα]
      exact ZFSet.card_mono (constructible_subset_of_le hαβ)
    have hle : Cardinal.lift.{u + 1, u} α.card ≤ #Lβ := by
      change Cardinal.lift.{u + 1, u} α.card ≤ #(constructible β)
      rw [cardinalMk_coe_sort]
      exact Cardinal.lift_le.mpr hsubβ
    simpa [Cardinal.lift_lift] using Cardinal.lift_le.{u, u + 1}.mpr hle
  obtain ⟨X, hsX, hXcard⟩ :=
    FirstOrder.Language.exists_elementarySubstructure_card_eq Language.set s α.card
      hκinf hs_le hLang hMge
  obtain ⟨γ, e, _, hγLim, hfix⟩ := exists_constructible_iso_of_elementarySubstructure hβ X
  have hTX : ∀ t ∈ constructible α, ∃ h : t ∈ constructible β, ⟨t, h⟩ ∈ X := fun t ht ↦
    ⟨constructible_subset_of_le hαβ ht, hsX (Or.inl ht)⟩
  obtain ⟨_, hfixA⟩ := hfix (constructible α) (isTransitive_constructible α) hTX
  obtain ⟨hAγ, _⟩ := hfixA A hAβ (hsX (Or.inr rfl)) hsub
  have heqCard : (constructible γ).card = α.card := by
    have hmk : #(constructible γ) = #X := Cardinal.mk_congr e.toEquiv
    rw [cardinalMk_coe_sort] at hmk
    have hL : Cardinal.lift.{u, u + 1} (Cardinal.lift.{u + 1, u} (constructible γ).card) =
        Cardinal.lift.{u + 1, u} α.card := by
      simpa [hmk] using hXcard
    rw [Cardinal.lift_lift] at hL
    exact Cardinal.lift_inj.mp hL
  have hγcard : γ.card = α.card :=
    (card_constructible_of_omega0_le (omega0_le_of_isSuccLimit hγLim)).symm.trans heqCard
  exact ⟨γ, Cardinal.lt_ord.mpr (hγcard ▸ Order.lt_succ α.card), hAγ⟩

/-- For every infinite ordinal `α` and every constructible subset `A ⊆ constructible α`,
the constructible rank `A.constructibleRank` is strictly less than `(Order.succ α.card).ord`. -/
theorem card_subset_constructible_lt {α : Ordinal.{u}} (hα : Ordinal.omega0 ≤ α)
    {A : ZFSet.{u}} (hAL : A ∈ constructibleClass.{u}) (hsub : A ⊆ constructible α) :
    A.constructibleRank < (Order.succ α.card).ord := by
  obtain ⟨γ, hγ, hAγ⟩ := exists_mem_constructible_lt_ord_succ_of_subset hα hAL hsub
  exact ((constructibleRank_lt_iff hAL).mpr hAγ).trans hγ

/-- For every infinite cardinal `κ` (`ℵ₀ ≤ κ`), every constructible subset of `κ.ord.toZFSet`
belongs to `constructible (Order.succ κ).ord`. -/
theorem powerset_inter_constructibleClass_subset {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    ((κ.ord.toZFSet.powerset : Set ZFSet.{u}) ∩ (constructibleClass.{u} : Set ZFSet.{u})) ⊆
      (constructible (Order.succ κ).ord : Set ZFSet.{u}) := by
  intro A ⟨hApow, hAL⟩
  have hω : Ordinal.omega0 ≤ κ.ord := by
    rw [← Cardinal.ord_aleph0]; exact Cardinal.ord_le_ord.mpr hκ
  have hsub : A ⊆ constructible κ.ord :=
    (mem_powerset.mp hApow).trans (toZFSet_subset_constructible κ.ord)
  obtain ⟨γ, hγ, hAγ⟩ := exists_mem_constructible_lt_ord_succ_of_subset hω hAL hsub
  rw [Cardinal.card_ord] at hγ
  exact constructible_subset_of_le hγ.le hAγ

/-! ### 4. Non-Degenerate Stage and Constructible-Rank Witnesses -/

/-- The constructible rank of the empty set is `0`. -/
theorem constructibleRank_empty : constructibleRank (∅ : ZFSet.{u}) = 0 := by
  simpa only [Ordinal.toZFSet_zero] using constructibleRank_toZFSet (0 : Ordinal.{u})

/-- The constructible rank of `{∅}` is `1`. -/
theorem constructibleRank_singleton_empty : constructibleRank ({∅} : ZFSet.{u}) = 1 := by
  have h1 : ({∅} : ZFSet.{u}) = (1 : Ordinal.{u}).toZFSet := by
    rw [← zero_add (1 : Ordinal.{u}), toZFSet_add_one_eq_insert, Ordinal.toZFSet_zero]
    ext z; simp
  simpa only [h1] using constructibleRank_toZFSet (1 : Ordinal.{u})

/-- Non-ordinal constructible-rank witness: the rank of `{{∅}}` is `2`, exhibiting strict rank
separation above `{∅}` (`constructibleRank {∅} = 1 < 2 = constructibleRank {{∅}}`). -/
theorem constructibleRank_singleton_singleton_empty :
    constructibleRank ({{∅}} : ZFSet.{u}) = 2 := by
  have h01 : (∅ : ZFSet.{u}) ∈ constructible (1 : Ordinal.{u}) := by
    rw [← zero_add (1 : Ordinal.{u}), constructible_add_one, constructible_zero]
    exact empty_mem_definablePowerset ∅
  have h12 : ({∅} : ZFSet.{u}) ∈ constructible (2 : Ordinal.{u}) := by
    rw [show (2 : Ordinal.{u}) = 1 + 1 by norm_num, constructible_add_one]
    exact singleton_mem_definablePowerset h01
  have hsub2 : ({({∅} : ZFSet.{u})} : ZFSet.{u}) ⊆ constructible (2 : Ordinal.{u}) := by
    intro z hz
    rw [mem_singleton.mp hz]
    exact h12
  have hmem3 : ({{∅}} : ZFSet.{u}) ∈ constructible ((2 : Ordinal.{u}) + 1) := by
    rw [constructible_add_one]
    exact mem_definablePowerset_of_subset_of_finite hsub2 (by simp)
  have hL : ({{∅}} : ZFSet.{u}) ∈ constructibleClass.{u} :=
    mem_constructibleClass_iff.mpr ⟨2 + 1, hmem3⟩
  have hnot2 : ({{∅}} : ZFSet.{u}) ∉ constructible (2 : Ordinal.{u}) := by
    intro h2
    have h2sub : constructible (2 : Ordinal.{u}) =
        (constructible (1 : Ordinal.{u})).definablePowerset := by
      rw [show (2 : Ordinal.{u}) = 1 + 1 by norm_num, constructible_add_one]
    rw [h2sub] at h2
    have h0sub : ({∅} : ZFSet.{u}) ∈ constructible (1 : Ordinal.{u}) :=
      subset_of_mem_definablePowerset h2 (mem_singleton.mpr rfl)
    have h1eq : constructible (1 : Ordinal.{u}) = ({∅} : ZFSet.{u}) := by
      ext z
      rw [show (1 : Ordinal.{u}) = 0 + 1 by norm_num, constructible_add_one, constructible_zero]
      constructor
      · intro hz
        have hzs := subset_of_mem_definablePowerset hz
        rw [mem_singleton]
        ext w
        exact iff_of_false (fun hw ↦ notMem_empty _ (hzs hw)) (notMem_empty w)
      · intro hz
        rw [mem_singleton.mp hz]
        exact empty_mem_definablePowerset ∅
    rw [h1eq, mem_singleton] at h0sub
    exact notMem_empty (∅ : ZFSet.{u}) ((ZFSet.ext_iff.mp h0sub ∅).mp (mem_singleton.mpr rfl))
  refine le_antisymm ((constructibleRank_le_iff hL).mpr hmem3) ?_
  by_contra! hlt
  have h2 : ({{∅}} : ZFSet.{u}) ∈ constructible (2 : Ordinal.{u}) :=
    (constructibleRank_lt_iff hL).mp hlt
  exact hnot2 h2

/-- The constructible rank of `ZFSet.omega` is `Ordinal.omega0`. -/
theorem constructibleRank_omega :
    constructibleRank (ZFSet.omega : ZFSet.{u}) = Ordinal.omega0 := by
  simpa only [omega_eq_toZFSet_omega0] using constructibleRank_toZFSet Ordinal.omega0

/-- Stage coincidence $L_\omega = V_\omega$ alongside strict separation at the very next stage
$L_{\omega+1} \subsetneq V_{\omega+1}$: constructible and von Neumann universes agree on
hereditarily finite sets and diverge strictly at stage $\omega + 1$. -/
theorem constructible_omega0_coincidence_and_succ_separation :
    constructible (Ordinal.omega0 : Ordinal.{u}) = vonNeumann (Ordinal.omega0 : Ordinal.{u}) ∧
      constructible ((Ordinal.omega0 : Ordinal.{u}) + 1) ⊂
        vonNeumann ((Ordinal.omega0 : Ordinal.{u}) + 1) :=
  ⟨constructible_omega0, constructible_omega0_add_one_ssubset_vonNeumann⟩

end ZFSet
