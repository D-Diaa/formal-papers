module

public import PaperLib.Combinatorics.SimpleGraph.OneFactorization.Starter
public import PaperLib.GroupTheory.FiniteSimpleGroup.DoublyTransitive

import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Tactic.Linarith

/-!
# Isomorphism Rigidity for Starter 1-Factorizations

This module develops the isomorphism rigidity theory for starter-induced $1$-factorizations of
`⊤ : SimpleGraph (Option (ZMod n))`, cleanly separating (under standard Lean axioms) isomorphism and
non-isomorphism theorems from Cameron–Praeger-backed permutation-group degree exclusions:

1. **Order bound and $2$-transitivity (under standard Lean axioms)**:
   - `PaperLib.MulAction.card_le_mul_sub_one_mul_sub_two_of_fixedPoints_le_two`: any subgroup
     `G ≤ Equiv.Perm V` (`3 ≤ Fintype.card V`) whose non-identity elements fix `≤ 2` points
     satisfies `Nat.card G ≤ |V| * (|V| - 1) * (|V| - 2)`.
   - `PaperLib.MulAction.isTwoPretransitive_of_two_point_stabilizers_transitive`: on a set with
     three distinct points `a, b, c`, if the stabilizers of `a` and `b` act transitively on
     `V \ {a}` and `V \ {b}` respectively, then `G` acts `2`-transitively on `V`.
2. **Unconditional starter isomorphism and non-isomorphism (under standard Lean axioms)**:
   - `PaperLib.ZMod.IsStarter.exists_scale_of_factorizationIso_fix_none`: Case 1 (an isomorphism
     fixing `none` between starter factorizations whose triple-factor unions are connected forces
     `PaperLib.ZMod.scalePairFinset c S = S'` for some `c : (ZMod n)ˣ`).
   - `PaperLib.ZMod.IsStarter.isTwoPretransitive_autGroup_of_factorizationIso_ne_none`: Case 2 (an
     isomorphism moving `none`, for `2 ≤ n`, forces
     `PaperLib.SimpleGraph.factorizationAutGroup hS.factor` to act `2`-transitively on
     `Option (ZMod n)`).
   - `PaperLib.ZMod.IsStarter.areIsomorphicFactorizations_iff_exists_scale`: unconditional
     characterization under standard Lean axioms: for any `n` (`[NeZero n]`) and starters `S, S'`
     whose triple-factor unions for `S` are connected, `hS.factor` and `hS'.factor` are isomorphic
     iff `c • S = S'` for some `c : (ZMod n)ˣ` (conjugating by a `2`-transitive automorphism when
     `iso.toEquiv none ≠ none`).
   - `PaperLib.ZMod.IsStarter.not_areIsomorphicFactorizations_of_perfect` and
     `PaperLib.ZMod.IsStarter.not_areIsomorphicFactorizations_of_perfect_of_one_lt_gcd`:
     unconditional (under standard Lean axioms) multiplier non-isomorphism criteria for perfect
     starter `1`-factorizations.
3. **Cameron–Praeger non-alternating degree predicate and `n = 91` (`m = 92`) (in Lean with standard
   axioms)**:
   - `PaperLib.Nat.IsCameronPraegerNonAltDegree`,
     `PaperLib.Nat.isCameronPraegerNonAltDegree_def`,
     `PaperLib.Nat.isCameronPraegerNonAltDegree_iff`,
     `PaperLib.Nat.not_isCameronPraegerNonAltDegree_92`.
4. **Cameron–Praeger degree exclusion (`@[megatheorem_corollary]`)**:
   - `PaperLib.MulAction.isCameronPraegerNonAltDegree_of_twoPretransitive_fixedPoints_le_two`: for
     `6 ≤ Fintype.card V`, any $2$-transitive subgroup `G ≤ Equiv.Perm V` whose non-identity
     elements fix at most two points has degree in `PaperLib.Nat.IsCameronPraegerNonAltDegree`.
-/

public section

/-! ### standard Lean axioms Permutation Group Bounds and 2-Transitivity -/

namespace PaperLib.MulAction

open _root_.MulAction

/-- If `G : Subgroup (Equiv.Perm V)` acts on a finite type `V` with `3 ≤ Fintype.card V` and every
non-identity element of `G` fixes at most two points, then
`Nat.card G ≤ Fintype.card V * (Fintype.card V - 1) * (Fintype.card V - 2)`. -/
theorem card_le_mul_sub_one_mul_sub_two_of_fixedPoints_le_two {V : Type*} [Fintype V]
    {G : Subgroup (Equiv.Perm V)} (hV : 3 ≤ Fintype.card V)
    (hfix : ∀ g ∈ G, g ≠ 1 → ∀ u v w : V,
      u ≠ v → u ≠ w → v ≠ w → g u = u → g v = v → g w = w → False) :
    Nat.card G ≤ Fintype.card V * (Fintype.card V - 1) * (Fintype.card V - 2) := by
  classical
  obtain ⟨u, -, v, -, w, -, huv, huw, hvw⟩ :=
    Finset.two_lt_card.mp (by rw [Finset.card_univ]; omega : 2 < (Finset.univ : Finset V).card)
  let T : Finset (V × V × V) :=
    (Finset.univ : Finset V).biUnion fun a ↦
      ((Finset.univ : Finset V).erase a).biUnion fun b ↦
        (((Finset.univ : Finset V).erase a).erase b).image fun c ↦ (a, b, c)
  have hT_card : T.card = Fintype.card V * (Fintype.card V - 1) * (Fintype.card V - 2) := by
    have hd1 : ((Finset.univ : Finset V) : Set V).PairwiseDisjoint
        (fun a ↦ ((Finset.univ : Finset V).erase a).biUnion fun b ↦
          (((Finset.univ : Finset V).erase a).erase b).image fun c ↦ (a, b, c)) := by
      intro a₁ _ a₂ _ ha
      refine Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ ?_
      rcases Finset.mem_biUnion.mp ht₁ with ⟨_, _, ht₁⟩
      rcases Finset.mem_image.mp ht₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_biUnion.mp ht₂ with ⟨_, _, ht₂⟩
      rcases Finset.mem_image.mp ht₂ with ⟨_, _, ht₂⟩
      exact ha (congrArg Prod.fst ht₂).symm
    rw [Finset.card_biUnion hd1]
    have hinner : ∀ a : V,
        (((Finset.univ : Finset V).erase a).biUnion fun b ↦
          (((Finset.univ : Finset V).erase a).erase b).image fun c ↦ (a, b, c)).card =
          (Fintype.card V - 1) * (Fintype.card V - 2) := by
      intro a
      have hd2 : (((Finset.univ : Finset V).erase a : Finset V) : Set V).PairwiseDisjoint
          (fun b ↦ (((Finset.univ : Finset V).erase a).erase b).image fun c ↦ (a, b, c)) := by
        intro b₁ _ b₂ _ hb
        refine Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ ?_
        rcases Finset.mem_image.mp ht₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp ht₂ with ⟨_, _, ht₂⟩
        exact hb (congrArg (fun p : V × V × V ↦ p.2.1) ht₂).symm
      rw [Finset.card_biUnion hd2]
      have hterm : ∀ b ∈ (Finset.univ : Finset V).erase a,
          ((((Finset.univ : Finset V).erase a).erase b).image fun c ↦ (a, b, c)).card =
            Fintype.card V - 2 := by
        intro b hb
        have hinj : Function.Injective (fun c : V ↦ (a, b, c)) :=
          fun c₁ c₂ h ↦ congrArg (fun p : V × V × V ↦ p.2.2) h
        rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem hb,
          Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]; omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
    rw [Finset.sum_congr rfl fun a _ ↦ hinner a, Finset.sum_const, smul_eq_mul, Finset.card_univ,
      mul_assoc]
  let φ : G → V × V × V := fun g ↦ (g.1 u, g.1 v, g.1 w)
  have hφ_mem : ∀ g : G, φ g ∈ T := fun g ↦ by
    refine Finset.mem_biUnion.mpr ⟨g.1 u, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨g.1 v, Finset.mem_erase.mpr
        ⟨fun h ↦ huv (g.1.injective h.symm), Finset.mem_univ _⟩,
        Finset.mem_image.mpr ⟨g.1 w, Finset.mem_erase.mpr
          ⟨fun h ↦ hvw (g.1.injective h.symm), Finset.mem_erase.mpr
            ⟨fun h ↦ huw (g.1.injective h.symm), Finset.mem_univ _⟩⟩, rfl⟩⟩⟩
  have hφ_inj : Function.Injective φ := fun g₁ g₂ h ↦ by
    by_contra hne
    have hg1 : g₂.1⁻¹ * g₁.1 ≠ 1 :=
      fun h1 ↦ hne (Subtype.ext (inv_mul_eq_one.mp h1).symm)
    have h1 : (g₂.1⁻¹ * g₁.1) u = u := by
      rw [Equiv.Perm.mul_apply, show g₁.1 u = g₂.1 u from congrArg Prod.fst h]
      exact g₂.1.symm_apply_apply u
    have h2 : (g₂.1⁻¹ * g₁.1) v = v := by
      have hv : g₁.1 v = g₂.1 v := congrArg (fun p : V × V × V ↦ p.2.1) h
      rw [Equiv.Perm.mul_apply, hv]; exact g₂.1.symm_apply_apply v
    have h3 : (g₂.1⁻¹ * g₁.1) w = w := by
      have hw : g₁.1 w = g₂.1 w := congrArg (fun p : V × V × V ↦ p.2.2) h
      rw [Equiv.Perm.mul_apply, hw]; exact g₂.1.symm_apply_apply w
    exact hfix _ (G.mul_mem (G.inv_mem g₂.2) g₁.2) hg1 u v w huv huw hvw h1 h2 h3
  rw [Nat.card_eq_fintype_card, ← hT_card, ← Finset.card_univ]
  exact Finset.card_le_card_of_injOn φ (fun g _ ↦ hφ_mem g) (fun g₁ _ g₂ _ h ↦ hφ_inj h)

/-- If a subgroup `G ≤ Equiv.Perm V` acts on a type `V` containing three pairwise distinct points
`a, b, c` such that the stabilizer of `a` acts transitively on `V \ {a}` and the stabilizer of `b`
acts transitively on `V \ {b}`, then `G` acts `2`-transitively on `V`. -/
theorem isTwoPretransitive_of_two_point_stabilizers_transitive {V : Type*}
    {G : Subgroup (Equiv.Perm V)} {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : ∀ x y : V, x ≠ a → y ≠ a → ∃ g : G, g.1 a = a ∧ g.1 x = y)
    (hb : ∀ x y : V, x ≠ b → y ≠ b → ∃ g : G, g.1 b = b ∧ g.1 x = y) :
    _root_.MulAction.IsMultiplyPretransitive G V 2 := by
  rw [_root_.MulAction.is_two_pretransitive_iff]
  have hto_a : ∀ u : V, ∃ g : G, g.1 u = a := fun u ↦ by
    by_cases hub : u = b
    · rw [hub]
      obtain ⟨g, _, hgc⟩ := ha b c hab.symm hac.symm
      obtain ⟨k, _, hka⟩ := hb c a hbc.symm hab
      exact ⟨k * g, by rw [Subgroup.coe_mul, Equiv.Perm.mul_apply, hgc, hka]⟩
    · obtain ⟨g, _, hga⟩ := hb u a hub hab; exact ⟨g, hga⟩
  intro x y x' y' hxy hx'y'
  obtain ⟨g₁, hg₁⟩ := hto_a x
  obtain ⟨g₂, hg₂⟩ := hto_a x'
  have hy1 : g₁.1 y ≠ a := fun h ↦ hxy (g₁.1.injective (hg₁.trans h.symm))
  have hy2 : g₂.1 y' ≠ a := fun h ↦ hx'y' (g₂.1.injective (hg₂.trans h.symm))
  obtain ⟨h, hha, hhy⟩ := ha (g₁.1 y) (g₂.1 y') hy1 hy2
  refine ⟨g₂⁻¹ * (h * g₁), ?_, ?_⟩
  · change (g₂.1⁻¹ * (h.1 * g₁.1)) x = x'
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hg₁, hha, ← hg₂]
    exact g₂.1.symm_apply_apply x'
  · change (g₂.1⁻¹ * (h.1 * g₁.1)) y = y'
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hhy]
    exact g₂.1.symm_apply_apply y'

end PaperLib.MulAction

/-! ### standard Lean axioms Starter Isomorphism Dichotomy -/

namespace PaperLib.ZMod

open _root_.ZMod

private lemma optionEquiv_restrict {α : Type*} (e : Equiv.Perm (Option α)) (h0 : e none = none) :
    ∃ σ : Equiv.Perm α, Equiv.optionCongr σ = e := by
  have hsome : ∀ x : α, ∃ y : α, e (some x) = some y := fun x ↦ by
    cases hx : e (some x) with
    | none => exact absurd (e.injective (hx.trans h0.symm)) (Option.some_ne_none x)
    | some y => exact ⟨y, rfl⟩
  have hsymm0 : e.symm none = none := by rw [Equiv.symm_apply_eq]; exact h0.symm
  have hsome' : ∀ x : α, ∃ y : α, e.symm (some x) = some y := fun x ↦ by
    cases hx : e.symm (some x) with
    | none => exact absurd (e.symm.injective (hx.trans hsymm0.symm)) (Option.some_ne_none x)
    | some y => exact ⟨y, rfl⟩
  refine ⟨⟨fun x ↦ (hsome x).choose, fun x ↦ (hsome' x).choose,
    fun x ↦ ?_, fun x ↦ ?_⟩, Equiv.ext fun v ↦ ?_⟩
  · apply Option.some.inj
    rw [← (hsome' _).choose_spec, ← (hsome x).choose_spec, Equiv.symm_apply_apply]
  · apply Option.some.inj
    rw [← (hsome _).choose_spec, ← (hsome' x).choose_spec, Equiv.apply_symm_apply]
  · rcases v with _ | x
    · exact h0.symm
    · exact ((hsome x).choose_spec).symm

/-- **Case 1 of starter isomorphism rigidity (under standard Lean axioms)**: if `S` and `S'` are
starters in `ZMod n` such that the union of any three distinct factors of `hS.factor` is connected,
and `iso : PaperLib.SimpleGraph.FactorizationIso hS.factor hS'.factor` fixes `none`, then
`PaperLib.ZMod.scalePairFinset c S = S'` for some unit `c : (ZMod n)ˣ`. -/
theorem IsStarter.exists_scale_of_factorizationIso_fix_none {n : ℕ} [NeZero n]
    {S S' : Finset (Sym2 (ZMod n))} (hS : IsStarter S) (hS' : IsStarter S')
    (hconn : ∀ ⦃i j k : ZMod n⦄, i ≠ j → i ≠ k → j ≠ k →
      (hS.factor i ⊔ hS.factor j ⊔ hS.factor k).Connected)
    (iso : PaperLib.SimpleGraph.FactorizationIso hS.factor hS'.factor)
    (hfix0 : iso.toEquiv none = none) :
    ∃ c : (ZMod n)ˣ, PaperLib.ZMod.scalePairFinset c S = S' := by
  let e : Equiv.Perm (Option (ZMod n)) := iso.toEquiv
  obtain ⟨σ, hσ⟩ := optionEquiv_restrict e hfix0
  let H : Subgroup (Equiv.Perm (ZMod n)) :=
    { carrier := {τ | Equiv.optionCongr τ ∈ PaperLib.SimpleGraph.factorizationAutGroup hS.factor}
      one_mem' := by
        change Equiv.optionCongr 1 ∈ PaperLib.SimpleGraph.factorizationAutGroup hS.factor
        have h1 : Equiv.optionCongr (1 : Equiv.Perm (ZMod n)) = 1 :=
          Equiv.ext fun v ↦ match v with | none => rfl | some _ => rfl
        rw [h1]; exact (PaperLib.SimpleGraph.factorizationAutGroup hS.factor).one_mem
      mul_mem' := fun {τ₁ τ₂} h₁ h₂ ↦ by
        have hm : Equiv.optionCongr (τ₁ * τ₂) =
            Equiv.optionCongr τ₁ * Equiv.optionCongr τ₂ :=
          Equiv.ext fun v ↦ match v with | none => rfl | some _ => rfl
        change Equiv.optionCongr (τ₁ * τ₂) ∈ PaperLib.SimpleGraph.factorizationAutGroup hS.factor
        rw [hm]; exact (PaperLib.SimpleGraph.factorizationAutGroup hS.factor).mul_mem h₁ h₂
      inv_mem' := fun {τ} hτ ↦ by
        have hi : Equiv.optionCongr τ⁻¹ = (Equiv.optionCongr τ)⁻¹ :=
          Equiv.ext fun v ↦ match v with | none => rfl | some _ => rfl
        change Equiv.optionCongr τ⁻¹ ∈ PaperLib.SimpleGraph.factorizationAutGroup hS.factor
        rw [hi]; exact (PaperLib.SimpleGraph.factorizationAutGroup hS.factor).inv_mem hτ }
  have hH_fix : ∀ τ ∈ H, τ ≠ 1 → ∀ x y : ZMod n, τ x = x → τ y = y → x = y := by
    intro τ hτH hτ1 x y hx hy
    by_contra hxy
    have hopt_ne : Equiv.optionCongr τ ≠ 1 := fun h1 ↦ hτ1 <| Equiv.ext fun z ↦
      Option.some.inj (congrArg (fun f : Equiv.Perm (Option (ZMod n)) ↦ f (some z)) h1)
    exact hopt_ne <| PaperLib.SimpleGraph.eq_one_of_three_fixed_points_of_sup_three_connected
      hS.isKFactorization hconn hτH (Option.some_ne_none x).symm (Option.some_ne_none y).symm
      (fun h ↦ hxy (Option.some.inj h)) rfl (congrArg some hx) (congrArg some hy)
  let addHom : Multiplicative (ZMod n) →* Equiv.Perm (ZMod n) :=
    { toFun := fun a ↦ Equiv.addRight a.toAdd
      map_one' := Equiv.ext fun x ↦ by simp
      map_mul' := fun a b ↦ Equiv.ext fun x ↦ by
        change x + (a.toAdd + b.toAdd) = (x + b.toAdd) + a.toAdd; ring }
  let T₁ : Subgroup (Equiv.Perm (ZMod n)) := addHom.range
  have hadd_inj : Function.Injective addHom := fun a b hab ↦
    Multiplicative.toAdd.injective <| by
      simpa [addHom] using congrArg (fun f : Equiv.Perm (ZMod n) ↦ f 0) hab
  have hT₁_le : T₁ ≤ H := by
    rintro τ ⟨a, rfl⟩
    have heq : Equiv.optionCongr (addHom a) = optionAddEquiv a.toAdd :=
      Equiv.ext fun v ↦ match v with
        | none => (optionAddEquiv_none a.toAdd).symm
        | some x => (optionAddEquiv_some a.toAdd x).symm
    change Equiv.optionCongr (addHom a) ∈ PaperLib.SimpleGraph.factorizationAutGroup hS.factor
    rw [heq]
    exact hS.optionAddEquiv_mem_autGroup a.toAdd
  have hT₁_card : Nat.card T₁ = Fintype.card (ZMod n) := by
    rw [← Nat.card_eq_fintype_card (α := ZMod n)]
    exact (Nat.card_congr (Equiv.ofBijective (fun a : Multiplicative (ZMod n) ↦
      (⟨addHom a, ⟨a, rfl⟩⟩ : T₁))
      ⟨fun a b h ↦ hadd_inj (congrArg Subtype.val h),
       fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩)).symm
  have hT₁_free : ∀ t ∈ T₁, t ≠ 1 → ∀ x : ZMod n, t x ≠ x := by
    rintro t ⟨a, rfl⟩ ht1 x hx
    have ha0 : a.toAdd = 0 :=
      add_left_cancel ((show x + a.toAdd = x from hx).trans (add_zero x).symm)
    exact ht1 (Equiv.ext fun z ↦ by change z + a.toAdd = z; rw [ha0, add_zero])
  let conjHom : Multiplicative (ZMod n) →* Equiv.Perm (ZMod n) :=
    { toFun := fun a ↦ σ⁻¹ * Equiv.addRight a.toAdd * σ
      map_one' := by simp
      map_mul' := fun a b ↦ by
        have hm : Equiv.addRight (a * b).toAdd =
            Equiv.addRight a.toAdd * Equiv.addRight b.toAdd := addHom.map_mul a b
        rw [hm]; group }
  let T₂ : Subgroup (Equiv.Perm (ZMod n)) := conjHom.range
  have hconj_inj : Function.Injective conjHom := fun a b hab ↦ by
    apply hadd_inj
    have h1 : σ * conjHom a * σ⁻¹ = σ * conjHom b * σ⁻¹ := congrArg (fun f ↦ σ * f * σ⁻¹) hab
    simpa [conjHom, mul_assoc, addHom] using h1
  have hT₂_le : T₂ ≤ H := by
    rintro τ ⟨a, rfl⟩
    have hopt_eq : Equiv.optionCongr (σ⁻¹ * Equiv.addRight a.toAdd * σ) =
        iso.toEquiv.trans ((optionAddEquiv a.toAdd).trans iso.toEquiv.symm) := by
      have hsymm : iso.toEquiv.symm = Equiv.optionCongr σ.symm := by
        change e.symm = Equiv.optionCongr σ.symm
        rw [← hσ]; exact Equiv.optionCongr_symm σ
      exact Equiv.ext fun v ↦ match v with
        | none => by
          change none = iso.toEquiv.symm (optionAddEquiv a.toAdd (e none))
          rw [hfix0, optionAddEquiv_none, hsymm]; rfl
        | some x => by
          change some (σ.symm (σ x + a.toAdd)) =
            iso.toEquiv.symm (optionAddEquiv a.toAdd (e (some x)))
          rw [← hσ, Equiv.optionCongr_apply, Option.map_some, optionAddEquiv_some, hsymm]; rfl
    change Equiv.optionCongr (σ⁻¹ * Equiv.addRight a.toAdd * σ) ∈
      PaperLib.SimpleGraph.factorizationAutGroup hS.factor
    rw [hopt_eq]
    exact iso.conj_mem_factorizationAutGroup (hS'.optionAddEquiv_mem_autGroup a.toAdd)
  have hT₂_card : Nat.card T₂ = Fintype.card (ZMod n) := by
    rw [← Nat.card_eq_fintype_card (α := ZMod n)]
    exact (Nat.card_congr (Equiv.ofBijective (fun a : Multiplicative (ZMod n) ↦
      (⟨conjHom a, ⟨a, rfl⟩⟩ : T₂))
      ⟨fun a b h ↦ hconj_inj (congrArg Subtype.val h),
       fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩)).symm
  have hT₂_free : ∀ t ∈ T₂, t ≠ 1 → ∀ x : ZMod n, t x ≠ x := by
    rintro t ⟨a, rfl⟩ ht1 x hx
    have hfix' : σ x + a.toAdd = σ x := by
      have h1 := congrArg σ hx
      change σ (σ.symm (σ x + a.toAdd)) = σ x at h1
      rwa [σ.apply_symm_apply] at h1
    have ha0 : a.toAdd = 0 := add_left_cancel (hfix'.trans (add_zero (σ x)).symm)
    exact ht1 (Equiv.ext fun z ↦ by
      change σ.symm (σ z + a.toAdd) = z
      rw [ha0, add_zero, σ.symm_apply_apply])
  have hT_eq : T₁ = T₂ :=
    PaperLib.MulAction.eq_of_regular_of_fixedPoints_le_one hT₁_le hT₂_le hH_fix
      hT₁_card hT₁_free hT₂_card hT₂_free
  have h1_mem : Equiv.addRight (1 : ZMod n) ∈ T₂ := by
    rw [← hT_eq]; exact ⟨Multiplicative.ofAdd (1 : ZMod n), rfl⟩
  obtain ⟨c_mul, hc_eq⟩ := h1_mem
  let c : ZMod n := c_mul.toAdd
  have hstep : ∀ x : ZMod n, σ (x + 1) = σ x + c := fun x ↦ by
    have hx := congrArg (fun f : Equiv.Perm (ZMod n) ↦ σ (f x)) hc_eq
    simpa [conjHom, Equiv.Perm.mul_apply, c] using hx.symm
  have hnat : ∀ k : ℕ, σ (k : ZMod n) = σ 0 + c * (k : ZMod n) := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, hstep, ih]; ring
  have haff : ∀ x : ZMod n, σ x = σ 0 + c * x := fun x ↦ by
    have := hnat x.val; simpa [_root_.ZMod.natCast_zmod_val] using this
  have hc_unit : IsUnit c := by
    obtain ⟨x, hx⟩ := σ.surjective (σ 0 + 1)
    rw [haff] at hx
    have hcx : c * x = 1 := add_left_cancel hx
    exact ⟨⟨c, x, hcx, by rw [mul_comm]; exact hcx⟩, rfl⟩
  let u : (ZMod n)ˣ := hc_unit.unit
  let hS'_trans : PaperLib.SimpleGraph.FactorizationIso hS'.factor hS'.factor :=
    ⟨optionAddEquiv (-σ 0), Equiv.addRight (-σ 0), fun i a b ↦ by
      rw [← SimpleGraph.map_adj_apply (f := (optionAddEquiv (-σ 0)).toEmbedding),
        hS'.map_factor_optionAddEquiv (-σ 0) i]; rfl⟩
  let iso₀ : PaperLib.SimpleGraph.FactorizationIso hS.factor hS'.factor := iso.trans hS'_trans
  have hiso₀_eq : iso₀.toEquiv = optionMulEquiv u := Equiv.ext fun v ↦ match v with
    | none => by
      rw [PaperLib.SimpleGraph.FactorizationIso.trans_toEquiv, Equiv.trans_apply,
        optionMulEquiv_none]
      change optionAddEquiv (-σ 0) (e none) = none
      rw [hfix0, optionAddEquiv_none]
    | some x => by
      rw [PaperLib.SimpleGraph.FactorizationIso.trans_toEquiv, Equiv.trans_apply,
        optionMulEquiv_some]
      change optionAddEquiv (-σ 0) (e (some x)) = some ((u : ZMod n) * x)
      rw [← hσ, Equiv.optionCongr_apply, Option.map_some, optionAddEquiv_some]
      change some (σ x + -σ 0) = some (c * x)
      rw [haff x]; congr 1; ring
  have hidx0 : iso₀.indexEquiv 0 = 0 := by
    have hadj : (hS'.factor (iso₀.indexEquiv 0)).Adj
        (iso₀.toEquiv none) (iso₀.toEquiv (some 0)) :=
      (iso₀.map_adj_iff 0 none (some 0)).mp ((hS.factor_adj_none_some 0 0).mpr rfl)
    rw [hiso₀_eq, optionMulEquiv_none, optionMulEquiv_some, mul_zero,
      hS'.factor_adj_none_some] at hadj
    exact hadj.symm
  refine ⟨u, ?_⟩
  ext p; induction p using Sym2.ind with
  | _ x y =>
    rw [mem_scalePairFinset_iff, scalePair_mk]
    have hxy := iso₀.map_adj_iff 0 (some (((u⁻¹ : (ZMod n)ˣ) : ZMod n) * x))
      (some (((u⁻¹ : (ZMod n)ˣ) : ZMod n) * y))
    rw [hidx0, hiso₀_eq, optionMulEquiv_some, optionMulEquiv_some] at hxy
    have hmul : ∀ z : ZMod n,
        (u : ZMod n) * (((u⁻¹ : (ZMod n)ˣ) : ZMod n) * z) = z := fun z ↦ by
      rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    rw [hmul, hmul, hS.factor_adj_some_some, hS'.factor_adj_some_some,
      sub_zero, sub_zero, sub_zero, sub_zero] at hxy
    exact hxy

/-- **Case 2 of starter isomorphism rigidity (under standard Lean axioms)**: for `2 ≤ n`, if `S`
and `S'` are starters in `ZMod n` and `iso : PaperLib.SimpleGraph.FactorizationIso hS.factor
hS'.factor` moves `none`, then `PaperLib.SimpleGraph.factorizationAutGroup hS.factor` acts
`2`-transitively on `Option (ZMod n)`. -/
theorem IsStarter.isTwoPretransitive_autGroup_of_factorizationIso_ne_none {n : ℕ}
    (hn : 2 ≤ n) {S S' : Finset (Sym2 (ZMod n))} (hS : IsStarter S) (hS' : IsStarter S')
    (iso : PaperLib.SimpleGraph.FactorizationIso hS.factor hS'.factor)
    (hne : iso.toEquiv none ≠ none) :
    _root_.MulAction.IsMultiplyPretransitive
      (PaperLib.SimpleGraph.factorizationAutGroup hS.factor) (Option (ZMod n)) 2 := by
  let p : Option (ZMod n) := iso.toEquiv.symm none
  have hpn : none ≠ p := fun h ↦ hne (by
    have h1 := congrArg iso.toEquiv h
    simpa [p] using h1)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ZMod n, p = some x₀ := by
    cases hp : p with
    | none => exact absurd hp.symm hpn
    | some x₀ => exact ⟨x₀, rfl⟩
  have h10 : (1 : ZMod n) ≠ 0 := by
    have : Nontrivial (ZMod n) := _root_.ZMod.nontrivial_iff.mpr (by omega)
    exact one_ne_zero
  let c : Option (ZMod n) := some (x₀ + 1)
  have hnc : none ≠ c := (Option.some_ne_none _).symm
  have hpc : p ≠ c := by
    rw [hx₀]; intro h
    exact h10 (add_left_cancel ((Option.some.inj h).symm.trans (add_zero x₀).symm))
  have hstab_none : ∀ u v : Option (ZMod n), u ≠ none → v ≠ none →
      ∃ g : PaperLib.SimpleGraph.factorizationAutGroup hS.factor,
        g.1 none = none ∧ g.1 u = v := by
    intro u v hu hv
    rcases u with _ | x; · exact absurd rfl hu
    rcases v with _ | y; · exact absurd rfl hv
    exact ⟨⟨optionAddEquiv (y - x), hS.optionAddEquiv_mem_autGroup (y - x)⟩,
      optionAddEquiv_none (y - x), by simp [optionAddEquiv_some]⟩
  have hstab_p : ∀ u v : Option (ZMod n), u ≠ p → v ≠ p →
      ∃ g : PaperLib.SimpleGraph.factorizationAutGroup hS.factor, g.1 p = p ∧ g.1 u = v := by
    intro u v hu hv
    have hu' : iso.toEquiv u ≠ none := fun h ↦ hu (iso.toEquiv.injective (by simpa [p] using h))
    have hv' : iso.toEquiv v ≠ none := fun h ↦ hv (iso.toEquiv.injective (by simpa [p] using h))
    rcases hu'' : iso.toEquiv u with _ | x; · exact absurd hu'' hu'
    rcases hv'' : iso.toEquiv v with _ | y; · exact absurd hv'' hv'
    let τ : Equiv.Perm (Option (ZMod n)) :=
      iso.toEquiv.trans ((optionAddEquiv (y - x)).trans iso.toEquiv.symm)
    have hτ_mem : τ ∈ PaperLib.SimpleGraph.factorizationAutGroup hS.factor :=
      iso.conj_mem_factorizationAutGroup (hS'.optionAddEquiv_mem_autGroup (y - x))
    refine ⟨⟨τ, hτ_mem⟩, ?_, ?_⟩
    · change iso.toEquiv.symm (optionAddEquiv (y - x) (iso.toEquiv p)) = p
      simp [p, optionAddEquiv_none]
    · change iso.toEquiv.symm (optionAddEquiv (y - x) (iso.toEquiv u)) = v
      rw [hu'', optionAddEquiv_some, add_sub_cancel, ← hv'', Equiv.symm_apply_apply]
  exact PaperLib.MulAction.isTwoPretransitive_of_two_point_stabilizers_transitive
    hpn hnc hpc hstab_none hstab_p

/-- **Unconditional (under standard Lean axioms) starter isomorphism characterization**: for any `n`
(`[NeZero n]`) and starters `S, S'` in `ZMod n` whose triple-factor unions for `S` are connected,
`hS.factor` and `hS'.factor` are isomorphic if and only if `PaperLib.ZMod.scalePairFinset c S = S'`
for some `c : (ZMod n)ˣ`. When an isomorphism moves `none`, Case 2 yields `2`-transitivity of
`PaperLib.SimpleGraph.factorizationAutGroup hS.factor`, allowing precomposition with an automorphism
mapping `none` to `iso.toEquiv.symm none` to reduce directly to Case 1 without any group
classification. -/
theorem IsStarter.areIsomorphicFactorizations_iff_exists_scale
    {n : ℕ} [NeZero n] {S S' : Finset (Sym2 (ZMod n))}
    (hS : IsStarter S) (hS' : IsStarter S')
    (hconn : ∀ ⦃i j k : ZMod n⦄, i ≠ j → i ≠ k → j ≠ k →
      (hS.factor i ⊔ hS.factor j ⊔ hS.factor k).Connected) :
    PaperLib.SimpleGraph.AreIsomorphicFactorizations hS.factor hS'.factor ↔
      ∃ c : (ZMod n)ˣ, PaperLib.ZMod.scalePairFinset c S = S' := by
  rw [PaperLib.SimpleGraph.areIsomorphicFactorizations_iff]
  refine ⟨fun ⟨iso⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · rcases lt_or_ge n 2 with hn1 | hn2
    · have h1 : n = 1 := by have := NeZero.ne n; omega
      subst h1
      refine ⟨1, ?_⟩
      ext e
      simp only [scalePairFinset_one]
      induction e using Sym2.ind with
      | _ x y =>
        exact ⟨fun he ↦ absurd (Subsingleton.elim 0 x ▸ Sym2.mem_mk_left x y) (hS.zero_notMem he),
          fun he ↦ absurd (Subsingleton.elim 0 x ▸ Sym2.mem_mk_left x y) (hS'.zero_notMem he)⟩
    · by_cases h0 : iso.toEquiv none = none
      · exact hS.exists_scale_of_factorizationIso_fix_none hS' hconn iso h0
      · have h2 := hS.isTwoPretransitive_autGroup_of_factorizationIso_ne_none hn2 hS' iso h0
        rw [_root_.MulAction.is_two_pretransitive_iff] at h2
        let p : Option (ZMod n) := iso.toEquiv.symm none
        have hp_ne : p ≠ none := fun hp ↦ h0 <| by
          have := congrArg iso.toEquiv hp
          simpa [p] using this.symm
        obtain ⟨g, hgp, _⟩ :=
          @h2 none (some 0) p none (Option.some_ne_none (0 : ZMod n)).symm hp_ne
        let iso_g : PaperLib.SimpleGraph.FactorizationIso hS.factor hS.factor :=
          PaperLib.SimpleGraph.IsKFactorization.factorizationIsoOfMemAutGroup
            hS.isKFactorization g.2
        let iso' : PaperLib.SimpleGraph.FactorizationIso hS.factor hS'.factor := iso_g.trans iso
        have hfix0 : iso'.toEquiv none = none := by
          rw [PaperLib.SimpleGraph.FactorizationIso.trans_toEquiv, Equiv.trans_apply,
            PaperLib.SimpleGraph.IsKFactorization.factorizationIsoOfMemAutGroup_toEquiv]
          change iso.toEquiv (g • none) = none
          rw [hgp]
          exact iso.toEquiv.apply_symm_apply none
        exact hS.exists_scale_of_factorizationIso_fix_none hS' hconn iso' hfix0
  · subst hc
    exact PaperLib.SimpleGraph.areIsomorphicFactorizations_iff.mp
      (hS.areIsomorphicFactorizations_scalePairFinset c)

/-- **Unconditional (under standard Lean axioms) multiplier non-isomorphism criterion**: for any
positive `n`, if `S_a, S_b` are starters in `ZMod n` such that `hSa.factor` is a perfect
`1`-factorization with `a S_a = S_a`, `b S_b = S_b`, `a * b ≠ 1`, and
`¬ IsUnit (((a * b : (ZMod n)ˣ) : ZMod n) - 1)`, then `hSa.factor` and `hSb.factor` are not
isomorphic. -/
theorem IsStarter.not_areIsomorphicFactorizations_of_perfect
    {n : ℕ} [NeZero n] {a b : (ZMod n)ˣ}
    {Sa Sb : Finset (Sym2 (ZMod n))} (hSa : IsStarter Sa) (hSb : IsStarter Sb)
    (hpa : PaperLib.SimpleGraph.IsPerfectOneFactorization
      (⊤ : SimpleGraph (Option (ZMod n))) hSa.factor)
    (ha : PaperLib.ZMod.scalePairFinset a Sa = Sa) (hb : PaperLib.ZMod.scalePairFinset b Sb = Sb)
    (hab_ne : a * b ≠ 1) (hab_nu : ¬ IsUnit (((a * b : (ZMod n)ˣ) : ZMod n) - 1)) :
    ¬ PaperLib.SimpleGraph.AreIsomorphicFactorizations hSa.factor hSb.factor := by
  intro hiso
  have hconn : ∀ ⦃i j k : ZMod n⦄, i ≠ j → i ≠ k → j ≠ k →
      (hSa.factor i ⊔ hSa.factor j ⊔ hSa.factor k).Connected :=
    fun _ _ _ hij _ _ ↦ (hpa.isHamiltonian_sup hij).connected.mono le_sup_left
  obtain ⟨c, hc⟩ := (hSa.areIsomorphicFactorizations_iff_exists_scale hSb hconn).mp hiso
  have hbSa : PaperLib.ZMod.scalePairFinset b Sa = Sa := by
    have h1 : PaperLib.ZMod.scalePairFinset c (PaperLib.ZMod.scalePairFinset b Sa) =
        PaperLib.ZMod.scalePairFinset c Sa := by
      rw [← scalePairFinset_mul, mul_comm c b, scalePairFinset_mul, hc, hb]
    have h2 := congrArg (PaperLib.ZMod.scalePairFinset c⁻¹) h1
    simpa [← scalePairFinset_mul] using h2
  have habSa : PaperLib.ZMod.scalePairFinset (a * b) Sa = Sa := by
    rw [scalePairFinset_mul, hbSa, ha]
  exact hab_nu (hSa.isUnit_sub_one_of_perfect hpa hab_ne habSa)

/-- **GCD formulation of the unconditional (under standard Lean axioms) multiplier non-isomorphism
criterion**, phrased directly with `1 < Nat.gcd (((a * b : (ZMod n)ˣ) : ZMod n) - 1).val n`. -/
theorem IsStarter.not_areIsomorphicFactorizations_of_perfect_of_one_lt_gcd
    {n : ℕ} [NeZero n] {a b : (ZMod n)ˣ}
    {Sa Sb : Finset (Sym2 (ZMod n))} (hSa : IsStarter Sa) (hSb : IsStarter Sb)
    (hpa : PaperLib.SimpleGraph.IsPerfectOneFactorization
      (⊤ : SimpleGraph (Option (ZMod n))) hSa.factor)
    (ha : PaperLib.ZMod.scalePairFinset a Sa = Sa) (hb : PaperLib.ZMod.scalePairFinset b Sb = Sb)
    (hab_ne : a * b ≠ 1) (hab_gcd : 1 < Nat.gcd (((a * b : (ZMod n)ˣ) : ZMod n) - 1).val n) :
    ¬ PaperLib.SimpleGraph.AreIsomorphicFactorizations hSa.factor hSb.factor :=
  hSa.not_areIsomorphicFactorizations_of_perfect hSb hpa ha hb hab_ne fun h ↦ by
    have := (isUnit_sub_one_iff_gcd_eq_one (a * b)).mp h
    omega

end PaperLib.ZMod

/-! ### Cameron–Praeger Non-Alternating Degree Predicate and `m = 92` (`n = 91`) -/

namespace PaperLib.Nat

open _root_.Nat

/-- Degrees `m : ℕ` occurring in finite `2`-transitive permutation groups other than the natural
degree-`m` action of `A_m` or `S_m`: prime powers (affine actions), projective spaces
`(q ^ d - 1) / (q - 1)` (`d ≥ 2`, `q` a prime power, `d = 2 → 4 ≤ q`), symplectic degrees
`2 ^ (k - 1) * (2 ^ k ± 1)` (`k ≥ 3`), unitary/Ree degrees `q ^ 3 + 1` (`q ≥ 3` a prime power),
Suzuki degrees `(2 ^ (2 * k + 1)) ^ 2 + 1` (`k ≥ 1`), and sporadic/exceptional degrees
`{11, 12, 15, 22, 23, 24, 28, 176, 276}`. -/
def IsCameronPraegerNonAltDegree (m : ℕ) : Prop :=
  IsPrimePow m ∨
  (∃ d q : ℕ, 2 ≤ d ∧ IsPrimePow q ∧ (d = 2 → 4 ≤ q) ∧
    m = (q ^ d - 1) / (q - 1)) ∨
  (∃ k : ℕ, 3 ≤ k ∧
    (m = 2 ^ (k - 1) * (2 ^ k + 1) ∨ m = 2 ^ (k - 1) * (2 ^ k - 1))) ∨
  (∃ q : ℕ, IsPrimePow q ∧ 3 ≤ q ∧ m = q ^ 3 + 1) ∨
  (∃ k : ℕ, 1 ≤ k ∧ m = (2 ^ (2 * k + 1)) ^ 2 + 1) ∨
  m ∈ ({11, 12, 15, 22, 23, 24, 28, 176, 276} : Set ℕ)

/-- Definitional expansion of `PaperLib.Nat.IsCameronPraegerNonAltDegree`. -/
theorem isCameronPraegerNonAltDegree_def (m : ℕ) :
    IsCameronPraegerNonAltDegree m =
      (IsPrimePow m ∨
        (∃ d q : ℕ, 2 ≤ d ∧ IsPrimePow q ∧ (d = 2 → 4 ≤ q) ∧
          m = (q ^ d - 1) / (q - 1)) ∨
        (∃ k : ℕ, 3 ≤ k ∧
          (m = 2 ^ (k - 1) * (2 ^ k + 1) ∨ m = 2 ^ (k - 1) * (2 ^ k - 1))) ∨
        (∃ q : ℕ, IsPrimePow q ∧ 3 ≤ q ∧ m = q ^ 3 + 1) ∨
        (∃ k : ℕ, 1 ≤ k ∧ m = (2 ^ (2 * k + 1)) ^ 2 + 1) ∨
        m ∈ ({11, 12, 15, 22, 23, 24, 28, 176, 276} : Set ℕ)) := by
  rfl

/-- Logical characterization of `PaperLib.Nat.IsCameronPraegerNonAltDegree`. -/
@[grind =] theorem isCameronPraegerNonAltDegree_iff {m : ℕ} :
    IsCameronPraegerNonAltDegree m ↔
      IsPrimePow m ∨
      (∃ d q : ℕ, 2 ≤ d ∧ IsPrimePow q ∧ (d = 2 → 4 ≤ q) ∧
        m = (q ^ d - 1) / (q - 1)) ∨
      (∃ k : ℕ, 3 ≤ k ∧
        (m = 2 ^ (k - 1) * (2 ^ k + 1) ∨ m = 2 ^ (k - 1) * (2 ^ k - 1))) ∨
      (∃ q : ℕ, IsPrimePow q ∧ 3 ≤ q ∧ m = q ^ 3 + 1) ∨
      (∃ k : ℕ, 1 ≤ k ∧ m = (2 ^ (2 * k + 1)) ^ 2 + 1) ∨
      m ∈ ({11, 12, 15, 22, 23, 24, 28, 176, 276} : Set ℕ) := by
  exact Iff.rfl

private lemma not_isPrimePow_of_two_primes {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hpn : p ∣ n) (hqn : q ∣ n) : ¬ IsPrimePow n := by
  intro ⟨r, k, hr, _, hrk⟩
  have hrp : r.Prime := _root_.Nat.prime_iff.mpr hr
  have h1 : r = p := (hrp.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow (hrk.symm ▸ hpn))
  have h2 : r = q := (hrp.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow (hrk.symm ▸ hqn))
  exact hpq (h1.symm.trans h2)

private lemma not_isPrimePow_92 : ¬ IsPrimePow 92 :=
  not_isPrimePow_of_two_primes _root_.Nat.prime_two (by decide : _root_.Nat.Prime 23) (by decide)
    (by decide) (by decide)

private lemma not_isPrimePow_91 : ¬ IsPrimePow 91 :=
  not_isPrimePow_of_two_primes (by decide : _root_.Nat.Prime 7)
    (by decide : _root_.Nat.Prime 13) (by decide) (by decide) (by decide)

/-- `92` (`= 91 + 1`) is not a non-alternating Cameron–Praeger $2$-transitive degree. -/
theorem not_isCameronPraegerNonAltDegree_92 : ¬ IsCameronPraegerNonAltDegree 92 := by
  rintro (hpp | ⟨d, q, hd, hqpp, -, hqeq⟩ | ⟨k, hk, hkeq⟩ |
    ⟨q, -, -, hqeq⟩ | ⟨k, hk, hkeq⟩ | hsp)
  · exact not_isPrimePow_92 hpp
  · have hq2 : 2 ≤ q := hqpp.two_le
    have hmul : 92 * (q - 1) = q ^ d - 1 := by
      have hdvd : q - 1 ∣ q ^ d - 1 := by simpa using _root_.Nat.sub_dvd_pow_sub_pow q 1 d
      rw [hqeq, _root_.Nat.div_mul_cancel hdvd]
    have hsum : 92 * (q - 1) + 1 = q ^ d := by
      have h1 : 1 ≤ q ^ d := _root_.Nat.one_le_pow d q (by omega)
      omega
    have hsumZ : (q : ℤ) ^ d = 92 * (q : ℤ) - 91 := by
      have hcast := congrArg (_root_.Nat.cast (R := ℤ)) hsum
      have hsub : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := _root_.Nat.cast_sub (by omega)
      push_cast at hcast
      rw [hsub] at hcast
      linarith
    rcases eq_or_lt_of_le hd with rfl | hd3
    · have hq91 : q = 91 := by
        have hq2Z : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq2
        have hq_le : (q : ℤ) ≤ 91 := by by_contra hgt; nlinarith
        have hq_ge : (91 : ℤ) ≤ (q : ℤ) := by by_contra hlt; nlinarith
        omega
      exact not_isPrimePow_91 (hq91 ▸ hqpp)
    · rcases eq_or_lt_of_le (show 3 ≤ d from hd3) with rfl | hd4
      · have hqlt : q < 10 := by
          by_contra hge
          have h10 : (10 : ℤ) ≤ q := by omega
          have h3 : (q : ℤ) ^ 3 = (q : ℤ) * q * q := by ring
          nlinarith
        interval_cases q <;> omega
      · have hd4' : 4 ≤ d := hd4
        have hqlt : q < 5 := by
          by_contra hge
          have h5 : (5 : ℤ) ≤ q := by omega
          have hp4 : (q : ℤ) ^ 4 ≤ (q : ℤ) ^ d := by
            exact_mod_cast _root_.Nat.pow_le_pow_right (by omega) hd4'
          have h4 : (q : ℤ) ^ 4 = ((q : ℤ) * q) * ((q : ℤ) * q) := by ring
          have hq2' : (25 : ℤ) ≤ (q : ℤ) * q := by nlinarith
          have hq4' : (125 : ℤ) * q ≤ (q : ℤ) ^ 4 := by
            have hq3' : (25 : ℤ) * q ≤ (q : ℤ) * q * q := by nlinarith
            nlinarith
          nlinarith
        have hpow_lt : q ^ d < 400 := by omega
        interval_cases q
        · have hdlt : d < 9 := by
            by_contra hge
            have : 2 ^ 9 ≤ 2 ^ d := _root_.Nat.pow_le_pow_right (by decide) (by omega)
            omega
          interval_cases d <;> omega
        · have hdlt : d < 6 := by
            by_contra hge
            have : 3 ^ 6 ≤ 3 ^ d := _root_.Nat.pow_le_pow_right (by decide) (by omega)
            omega
          interval_cases d <;> omega
        · have hdlt : d < 5 := by
            by_contra hge
            have : 4 ^ 5 ≤ 4 ^ d := _root_.Nat.pow_le_pow_right (by decide) (by omega)
            omega
          interval_cases d; omega
  · have hklt : k < 5 := by
      by_contra hge
      have h1 : 2 ^ 4 ≤ 2 ^ (k - 1) := _root_.Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2 ^ 5 ≤ 2 ^ k := _root_.Nat.pow_le_pow_right (by decide) (by omega)
      rcases hkeq with h | h
      · have := _root_.Nat.mul_le_mul h1 (by omega : 33 ≤ 2 ^ k + 1); omega
      · have := _root_.Nat.mul_le_mul h1 (by omega : 31 ≤ 2 ^ k - 1); omega
    interval_cases k <;> omega
  · have hqlt : q < 5 := by
      by_contra hge
      have : 5 ^ 3 ≤ q ^ 3 := _root_.Nat.pow_le_pow_left (by omega) 3
      omega
    interval_cases q <;> omega
  · have hklt : k < 2 := by
      by_contra hge
      have h1 : 2 ^ 5 ≤ 2 ^ (2 * k + 1) := _root_.Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : (2 ^ 5) ^ 2 ≤ (2 ^ (2 * k + 1)) ^ 2 := _root_.Nat.pow_le_pow_left h1 2
      omega
    interval_cases k; omega
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hsp; omega

end PaperLib.Nat

/-! ### Cameron–Praeger Corollaries (`@[megatheorem_corollary]`) -/

namespace PaperLib.MulAction

open _root_.MulAction

private lemma two_mul_triple_lt_factorial {m : ℕ} (hm : 6 ≤ m) :
    2 * (m * (m - 1) * (m - 2)) < Nat.factorial m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hfac : Nat.factorial (k + 1) = (k + 1) * Nat.factorial k := Nat.factorial_succ k
    have hsub1 : k + 1 - 1 = k := by omega
    have hsub2 : k + 1 - 2 = k - 1 := by omega
    rw [hfac, hsub1, hsub2]
    have hstep : 2 * ((k + 1) * k * (k - 1)) ≤ (k + 1) * (2 * (k * (k - 1) * (k - 2))) := by
      have hk3 : 1 ≤ k - 2 := by omega
      have h1 : 2 * ((k + 1) * k * (k - 1)) * 1 ≤
          2 * ((k + 1) * k * (k - 1)) * (k - 2) := Nat.mul_le_mul_left _ hk3
      nlinarith
    have hlt : (k + 1) * (2 * (k * (k - 1) * (k - 2))) < (k + 1) * Nat.factorial k :=
      Nat.mul_lt_mul_of_pos_left ih (by omega)
    omega

/-- **Cameron–Praeger degree exclusion under the two-fixed-point bound**: if `G ≤ Equiv.Perm V`
acts `2`-transitively on a finite type `V` with `6 ≤ Fintype.card V` and every non-identity
element of `G` fixes at most two points, then `Fintype.card V` lies in
`PaperLib.Nat.IsCameronPraegerNonAltDegree` (the alternating socle `A_{|V|}` is ruled out by order
comparison). -/
@[megatheorem_corollary]
theorem isCameronPraegerNonAltDegree_of_twoPretransitive_fixedPoints_le_two
    {V : Type*} [Fintype V] {G : Subgroup (Equiv.Perm V)}
    (hV : 6 ≤ Fintype.card V) (h2 : _root_.MulAction.IsMultiplyPretransitive G V 2)
    (hfix : ∀ g ∈ G, g ≠ 1 → ∀ u v w : V,
      u ≠ v → u ≠ w → v ≠ w → g u = u → g v = v → g w = w → False) :
    PaperLib.Nat.IsCameronPraegerNonAltDegree (Fintype.card V) := by
  have hcardV : 2 ≤ Nat.card V := by rw [Nat.card_eq_fintype_card]; omega
  rcases PaperLib.MulAction.cameronPraeger_doublyTransitive (G := G) (Ω := V) hcardV h2 with
    haff | has
  · obtain ⟨p, d, _, hp, hd, hcard, _⟩ := haff
    rw [Nat.card_eq_fintype_card] at hcard
    exact Or.inl ⟨p, d, hp.prime, by omega, hcard.symm⟩
  · have hpair := has.2.2.2.2.1
    rw [Nat.card_eq_fintype_card] at hpair
    rcases hpair with ⟨_, ⟨eAlt⟩⟩ | ⟨h15, _⟩ | ⟨d, q, hd, hdq, hcard, _⟩ |
      ⟨h11, _⟩ | ⟨h28, _⟩ | ⟨k, hk, hkeq, _⟩ | ⟨q, hq3, hcard, _⟩ |
      ⟨k, hk, hcard, _⟩ | ⟨k, hk, hcard, _⟩ | ⟨_, hs, _⟩
    · exfalso
      have hsoc_le : Nat.card (Subgroup.socle G) ≤ Nat.card G :=
        Subgroup.card_le_card_group (Subgroup.socle G)
      have hG_le : Nat.card G ≤ Fintype.card V * (Fintype.card V - 1) * (Fintype.card V - 2) :=
        card_le_mul_sub_one_mul_sub_two_of_fixedPoints_le_two (by omega) hfix
      have : Nontrivial (Fin (Fintype.card V)) :=
        Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
      have halt_card : 2 * Nat.card (alternatingGroup (Fin (Fintype.card V))) =
          Nat.factorial (Fintype.card V) := by
        rw [two_mul_nat_card_alternatingGroup, Nat.card_perm, Nat.card_eq_fintype_card,
          Fintype.card_fin]
      have hsoc_eq : Nat.card (Subgroup.socle G) =
          Nat.card (alternatingGroup (Fin (Fintype.card V))) := Nat.card_congr eAlt.toEquiv
      have hlt := two_mul_triple_lt_factorial hV
      omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [h15])))))
    · exact Or.inr (Or.inl ⟨d, q.card, hd, q.isPrimePow_card, hdq, hcard⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [h11])))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [h28])))))
    · exact Or.inr (Or.inr (Or.inl ⟨k, hk, hkeq⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨q.card, q.isPrimePow_card, hq3, hcard⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, hcard⟩))))
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨3 ^ (2 * k + 1), ?_, ?_, hcard⟩)))
      · exact ⟨3, 2 * k + 1, Nat.prime_three.prime, by omega, rfl⟩
      · exact le_trans (by decide : 3 ≤ 3 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
      rcases hs with ⟨_, h | h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
        ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]

end PaperLib.MulAction

namespace PaperLib.ZMod

open _root_.ZMod

/-! ### Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Witness that `28` (`= 27 + 1`) is a Cameron–Praeger non-alternating degree (the exceptional
`PSL_2(8)` degree on `28` points, contrasting with
`PaperLib.Nat.not_isCameronPraegerNonAltDegree_92`). -/
private theorem witness_isCameronPraegerNonAltDegree_28 :
    PaperLib.Nat.IsCameronPraegerNonAltDegree 28 :=
  PaperLib.Nat.isCameronPraegerNonAltDegree_iff.mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp))))))

/-- Positive witness on `ZMod 3`: scaling `patternedStarter 3` by `-1` yields an isomorphic
`1`-factorization of `⊤ : SimpleGraph (Option (ZMod 3))`. -/
private theorem witness_areIsomorphicFactorizations_patternedStarter_three :
    let hP : IsStarter (patternedStarter 3) := isStarter_patternedStarter ⟨1, rfl⟩
    PaperLib.SimpleGraph.AreIsomorphicFactorizations hP.factor
      (hP.scalePairFinset (-1)).factor :=
  (isStarter_patternedStarter ⟨1, rfl⟩).areIsomorphicFactorizations_scalePairFinset (-1)

/-- Negative witness on `ZMod 7`: the starter `{{1, 3}, {2, 6}, {4, 5}}` (`2`-invariant, not
`-1`-invariant) and `patternedStarter 7` (`{{1, 6}, {2, 5}, {3, 4}}`, `-1`-invariant) lie in
distinct `(ZMod 7)ˣ`-orbits and induce non-isomorphic `1`-factorizations of `K_8`. -/
private theorem witness_not_areIsomorphicFactorizations_zmod_seven :
    ∃ (S : Finset (Sym2 (ZMod 7))) (hS : IsStarter S),
      ¬ PaperLib.SimpleGraph.AreIsomorphicFactorizations
        (isStarter_patternedStarter (n := 7) ⟨3, rfl⟩).factor hS.factor := by
  let S : Finset (Sym2 (ZMod 7)) := {s(1, 3), s(2, 6), s(4, 5)}
  have hS : IsStarter S := by
    rw [isStarter_iff]
    refine ⟨by decide, by decide, fun x hx ↦ by revert hx; revert x; decide, fun d hd ↦ ?_⟩
    have hex : ∃ e ∈ S, d ∈ pairDiffs e ∧ ∀ e' ∈ S, d ∈ pairDiffs e' → e' = e := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
        forall_eq_or_imp, forall_eq, pairDiffs_mk]
      revert hd; revert d; decide
    obtain ⟨e, heS, hde, hunique⟩ := hex
    exact ⟨e, ⟨heS, hde⟩, fun e' ⟨he'S, hde'⟩ ↦ hunique e' he'S hde'⟩
  let hP : IsStarter (patternedStarter 7) := isStarter_patternedStarter ⟨3, rfl⟩
  have hperfP : PaperLib.SimpleGraph.IsPerfectOneFactorization
      (⊤ : SimpleGraph (Option (ZMod 7))) hP.factor := by
    rw [show hP.factor = _root_.SimpleGraph.roundRobinFactor 3 from
      patternedStarter_factor_eq_roundRobin 3]
    rw [PaperLib.SimpleGraph.isPerfectOneFactorization_iff]
    refine ⟨_root_.SimpleGraph.isKFactorization_top_option_zmod 3, fun i j hij ↦ ?_⟩
    have hcard : Fintype.card (Option (ZMod 7)) = 2 * 4 := by decide
    refine PaperLib.SimpleGraph.IsOneFactor.isHamiltonian_sup_of_iterate_ne
      (_root_.SimpleGraph.isOneFactor_top_roundRobinPartner 3 i)
      (_root_.SimpleGraph.isOneFactor_top_roundRobinPartner 3 j) hcard (by decide) none
      fun k hkpos hklt ↦ ?_
    have hk : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk with rfl | rfl | rfl <;>
      · revert hij; revert j; revert i; decide
  have hconnP : ∀ ⦃i j k : ZMod 7⦄, i ≠ j → i ≠ k → j ≠ k →
      (hP.factor i ⊔ hP.factor j ⊔ hP.factor k).Connected :=
    fun _ _ _ hij _ _ ↦ (hperfP.isHamiltonian_sup hij).connected.mono le_sup_left
  refine ⟨S, hS, fun hiso ↦ ?_⟩
  obtain ⟨c, hc⟩ := (hP.areIsomorphicFactorizations_iff_exists_scale hS hconnP).mp hiso
  have hmem : s(1, 3) ∈ PaperLib.ZMod.scalePairFinset c (patternedStarter 7) := by
    rw [hc]; simp [S]
  rw [mem_scalePairFinset_iff, scalePair_mk] at hmem
  obtain ⟨x, _, hxeq⟩ := (mem_patternedStarter_iff (n := 7)).mp hmem
  clear hc hmem
  revert hxeq; revert x; revert c; decide

end Witnesses

end PaperLib.ZMod
