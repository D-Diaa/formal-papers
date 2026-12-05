module

public import PaperLib.GroupTheory.AsymptoticRigidity.BurgerMozesBMW
public import PaperLib.GroupTheory.FreeGroup.HallSeparability
public import PaperLib.GroupTheory.Nilpotent.ResidualFiniteness
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Non-Residually Finite BMW Square Complex and Complex Combinators (`BurgerMozesGrid`)

Provides building blocks for constructing non-residually finite alternating-local BMW lattices:
1. Finite derived-series stabilization and the finite-quotient collapse lemma
   `eq_top_of_mulEquiv_of_surj_A5_of_isSolvable` for `A₅` versus solvable quotients.
2. Wise's explicit non-residually finite BMW square complex `nonRFComplex` on `(A₅, Option A₅)`
   together with its parity-preserving witness `nonRFWitness`, which lies in the kernel of every
   homomorphism to a finite group (`nonRFWitness_mem_ker_of_finite`) yet acts nontrivially on the
   second tree (`pr₂_nonRFWitness_one_ne_one`).
3. Equivariant subcomplex embeddings `BMWGroup.mapHom` compatible with the tree projections
   `BMWGroup.pr₁` and `BMWGroup.pr₂`.
4. Square complex combinators `idComplex`, `blockDiag`, and `signFixComplex`, the last of which
   ensures that every vertical and horizontal generator induces an even permutation on the
   opposite factor (`signFixComplex_stepPermA_mem_alt`, `signFixComplex_symm_stepPermA_mem_alt`).
-/

@[expose] public section

open SimpleGraph
open scoped commutatorElement

namespace Group.BurgerMozes

/-! ### 1. Finite Derived-Series Stabilization and `A₅ / ZMod 60` Conjugacy Collapse -/

section SolvableCollapse

lemma derivedSeries_stabilize_of_step {G : Type*} [Group G] {k : ℕ}
    (hk : Subgroup.derivedSeries G (k + 1) = Subgroup.derivedSeries G k) :
    ∀ j : ℕ, Subgroup.derivedSeries G (k + j) = Subgroup.derivedSeries G k := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc, Subgroup.derivedSeries_succ, ih, ← Subgroup.derivedSeries_succ, hk]

lemma natCard_subgroup_lt_of_lt {G : Type*} [Group G] [Finite G] {H K : Subgroup G} (h : H < K) :
    Nat.card H < Nat.card K := by
  have hss : (H : Set G) ⊂ (K : Set G) := h
  change Nat.card (H : Set G) < Nat.card (K : Set G)
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  exact Set.ncard_lt_ncard hss (Set.toFinite _)

lemma natCard_subgroup_le_of_le {G : Type*} [Group G] [Finite G] {H K : Subgroup G} (h : H ≤ K) :
    Nat.card H ≤ Nat.card K := by
  have hsub : (H : Set G) ⊆ (K : Set G) := h
  change Nat.card (H : Set G) ≤ Nat.card (K : Set G)
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

lemma derivedSeries_stabilize_finite (G : Type*) [Group G] [Finite G] :
    ∀ m : ℕ, Nat.card G ≤ m →
      Subgroup.derivedSeries G m = Subgroup.derivedSeries G (Nat.card G) := by
  have hex : ∃ k ≤ Nat.card G, Subgroup.derivedSeries G (k + 1) = Subgroup.derivedSeries G k := by
    by_contra h
    push Not at h
    have hdec : ∀ k ≤ Nat.card G,
        Nat.card (Subgroup.derivedSeries G k) + k ≤ Nat.card G := by
      intro k hk
      induction k with
      | zero =>
        rw [add_zero, Subgroup.derivedSeries_zero]
        exact (Nat.card_congr (Subgroup.topEquiv (G := G)).toEquiv).le
      | succ k ih =>
        have hk' : k ≤ Nat.card G := Nat.le_of_succ_le hk
        have hlt : Subgroup.derivedSeries G (k + 1) < Subgroup.derivedSeries G k :=
          lt_of_le_of_ne (Subgroup.derivedSeries_antitone G (Nat.le_succ k)) (h k hk')
        have hcard : Nat.card (Subgroup.derivedSeries G (k + 1)) <
            Nat.card (Subgroup.derivedSeries G k) := natCard_subgroup_lt_of_lt hlt
        have := ih hk'
        omega
    have hlast := hdec (Nat.card G) le_rfl
    have hpos : 0 < Nat.card (Subgroup.derivedSeries G (Nat.card G)) := Nat.card_pos
    omega
  rcases hex with ⟨k, hk_le, hk_eq⟩
  intro m hm
  have h1 : Subgroup.derivedSeries G (Nat.card G) = Subgroup.derivedSeries G k := by
    have := derivedSeries_stabilize_of_step hk_eq (Nat.card G - k)
    rwa [Nat.add_sub_of_le hk_le] at this
  have h2 : Subgroup.derivedSeries G m = Subgroup.derivedSeries G k := by
    have := derivedSeries_stabilize_of_step hk_eq (m - k)
    rwa [Nat.add_sub_of_le (hk_le.trans hm)] at this
  exact h2.trans h1.symm

lemma derivedSeries_add_le_map_subtype {G : Type*} [Group G] {H : Subgroup G} {m : ℕ}
    (hm : Subgroup.derivedSeries G m ≤ H) :
    ∀ k : ℕ, Subgroup.derivedSeries G (m + k) ≤ (Subgroup.derivedSeries H k).map H.subtype := by
  intro k
  induction k with
  | zero =>
    simpa [Subgroup.derivedSeries_zero, Subgroup.map_top] using hm
  | succ k ih =>
    rw [← Nat.add_assoc, Subgroup.derivedSeries_succ, Subgroup.derivedSeries_succ,
      Subgroup.map_commutator]
    exact Subgroup.commutator_mono ih ih

lemma not_isSolvable_alternatingGroup_five :
    ¬ Group.IsSolvable (alternatingGroup (Fin 5)) := by
  intro hsolv
  have hnt : Nontrivial (alternatingGroup (Fin 5)) := by
    have hcard : Fintype.card (alternatingGroup (Fin 5)) = 60 := by
      rw [card_alternatingGroup]
      decide
    exact Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hlt : commutator (alternatingGroup (Fin 5)) < ⊤ :=
    Group.IsSolvable.commutator_lt_top_of_nontrivial (alternatingGroup (Fin 5))
  have htop : commutator (alternatingGroup (Fin 5)) = ⊤ :=
    _root_.commutator_alternatingGroup_eq_top (by simp)
  exact hlt.ne htop

/-- Key finite-quotient collapse lemma: in a finite group `G`, if normal subgroups `H₁, H₂ ◅ G`
are isomorphic (`H₁ ≃* H₂`), `G ⧸ H₂` is solvable, and `G ⧸ H₁` is a homomorphic image of `A₅`,
then `H₁ = ⊤`. -/
theorem eq_top_of_mulEquiv_of_surj_A5_of_isSolvable {G : Type*} [Group G] [Finite G]
    (H₁ H₂ : Subgroup G) [H₁.Normal] [H₂.Normal]
    (e : H₁ ≃* H₂) (hsolv : Group.IsSolvable (G ⧸ H₂))
    (φ : alternatingGroup (Fin 5) →* G ⧸ H₁) (hφ : Function.Surjective φ) :
    H₁ = ⊤ := by
  let n : ℕ := Nat.card G
  obtain ⟨m, hm⟩ := hsolv
  have hle₂ : Subgroup.derivedSeries G m ≤ H₂ := by
    intro g hg
    have hmem : QuotientGroup.mk' H₂ g ∈ (Subgroup.derivedSeries G m).map (QuotientGroup.mk' H₂) :=
      ⟨g, hg, rfl⟩
    have hbot : (Subgroup.derivedSeries G m).map (QuotientGroup.mk' H₂) = ⊥ :=
      le_bot_iff.mp ((Subgroup.map_derivedSeries_le_derivedSeries _ m).trans hm.le)
    rw [hbot, Subgroup.mem_bot] at hmem
    exact (QuotientGroup.eq_one_iff g).mp hmem
  have hstab : Subgroup.derivedSeries G (m + n) = Subgroup.derivedSeries G n :=
    derivedSeries_stabilize_finite G (m + n) (Nat.le_add_left n m)
  have hGn_le₂ : Subgroup.derivedSeries G n ≤ (Subgroup.derivedSeries H₂ n).map H₂.subtype := by
    rw [← hstab]
    exact derivedSeries_add_le_map_subtype hle₂ n
  have h1_le_Gn : (Subgroup.derivedSeries H₁ n).map H₁.subtype ≤ Subgroup.derivedSeries G n :=
    Subgroup.map_derivedSeries_le_derivedSeries H₁.subtype n
  have hcard_eq : Nat.card (Subgroup.derivedSeries H₁ n) =
      Nat.card (Subgroup.derivedSeries H₂ n) := by
    have hmap : (Subgroup.derivedSeries H₁ n).map e.toMonoidHom = Subgroup.derivedSeries H₂ n :=
      Subgroup.map_derivedSeries_eq e.surjective n
    rw [← hmap]
    exact Nat.card_congr (Subgroup.equivMapOfInjective _ e.toMonoidHom e.injective).toEquiv
  have hcard_map₁ : Nat.card ((Subgroup.derivedSeries H₁ n).map H₁.subtype) =
      Nat.card (Subgroup.derivedSeries H₁ n) :=
    (Nat.card_congr (Subgroup.equivMapOfInjective _ H₁.subtype H₁.subtype_injective).toEquiv).symm
  have hcard_map₂ : Nat.card ((Subgroup.derivedSeries H₂ n).map H₂.subtype) =
      Nat.card (Subgroup.derivedSeries H₂ n) :=
    (Nat.card_congr (Subgroup.equivMapOfInjective _ H₂.subtype H₂.subtype_injective).toEquiv).symm
  have hle_card : Nat.card (Subgroup.derivedSeries G n) ≤
      Nat.card ((Subgroup.derivedSeries H₁ n).map H₁.subtype) := by
    rw [hcard_map₁, hcard_eq, ← hcard_map₂]
    exact natCard_subgroup_le_of_le hGn_le₂
  have heq₁ : (Subgroup.derivedSeries H₁ n).map H₁.subtype = Subgroup.derivedSeries G n := by
    by_contra hne
    have hlt : (Subgroup.derivedSeries H₁ n).map H₁.subtype < Subgroup.derivedSeries G n :=
      lt_of_le_of_ne h1_le_Gn hne
    have hcard_lt : Nat.card ((Subgroup.derivedSeries H₁ n).map H₁.subtype) <
        Nat.card (Subgroup.derivedSeries G n) := natCard_subgroup_lt_of_lt hlt
    omega
  have hGn_le₁ : Subgroup.derivedSeries G n ≤ H₁ := by
    rw [← heq₁]
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  have hsolv₁ : Group.IsSolvable (G ⧸ H₁) := by
    refine ⟨⟨n, ?_⟩⟩
    rw [← Subgroup.map_derivedSeries_eq (QuotientGroup.mk'_surjective H₁) n]
    refine le_bot_iff.mp ?_
    rintro _ ⟨g, hg, rfl⟩
    rw [Subgroup.mem_bot]
    exact (QuotientGroup.eq_one_iff g).mpr (hGn_le₁ hg)
  by_contra hH₁
  have hnt : Nontrivial (G ⧸ H₁) := by
    have hex : ∃ g : G, g ∉ H₁ := by
      by_contra hall
      push Not at hall
      exact hH₁ (eq_top_iff.mpr fun g _ ↦ hall g)
    rcases hex with ⟨g, hg⟩
    refine ⟨⟨QuotientGroup.mk' H₁ g, 1, fun h ↦ hg ((QuotientGroup.eq_one_iff g).mp h)⟩⟩
  have hsimple : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    alternatingGroup.isSimpleGroup (by simp)
  have hker_ne_top : φ.ker ≠ ⊤ := by
    intro htop
    obtain ⟨x, y, hxy⟩ := exists_pair_ne (G ⧸ H₁)
    obtain ⟨a, rfl⟩ := hφ x
    obtain ⟨b, rfl⟩ := hφ y
    have ha : φ a = 1 := by
      have : a ∈ φ.ker := htop ▸ Subgroup.mem_top a
      exact this
    have hb : φ b = 1 := by
      have : b ∈ φ.ker := htop ▸ Subgroup.mem_top b
      exact this
    exact hxy (ha.trans hb.symm)
  have hker_bot : φ.ker = ⊥ :=
    (hsimple.eq_bot_or_eq_top_of_normal φ.ker).resolve_right hker_ne_top
  have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hker_bot
  exact not_isSolvable_alternatingGroup_five (Group.isSolvable_of_isSolvable_injective hinj)

end SolvableCollapse

/-! ### 2. Explicit Non-Residually Finite Complex (`nonRFComplex`) and Complex Embeddings -/

section NonRFComplex

/-- The finite simple group `A₅` used in Wise's non-residually-finite BMW square complex. -/
abbrev A5 : Type := alternatingGroup (Fin 5)

instance instDecidableEqA5 : DecidableEq A5 :=
  (DFunLike.coe_injective.comp Subtype.val_injective).decidableEq

lemma card_A5 : Fintype.card A5 = 60 := by
  rw [card_alternatingGroup]
  decide

/-- Fixed bijection `A₅ ≃ ZMod 60`. -/
noncomputable def equivA5ZMod60 : A5 ≃ ZMod 60 :=
  Fintype.equivOfCardEq (by rw [card_A5, ZMod.card])

/-- Forward rewrite map for Wise's non-residually-finite square complex on `(A₅, Option A₅)`. -/
noncomputable def nonRFPhiFun :
    (A5 × Bool) × (Option A5 × Bool) → (Option A5 × Bool) × (A5 × Bool)
  | (a, (none, r)) => ((none, r), a)
  | ((h, true), (some y, true)) =>
      let x := equivA5ZMod60.symm (equivA5ZMod60 y - equivA5ZMod60 h)
      ((some x, true), (x⁻¹ * y, true))
  | ((h, false), (some x, true)) =>
      let y := equivA5ZMod60.symm (equivA5ZMod60 x + equivA5ZMod60 h)
      ((some y, true), (x⁻¹ * y, false))
  | ((g, true), (some y, false)) =>
      let x := y * g⁻¹
      ((some x, false), (equivA5ZMod60.symm (equivA5ZMod60 y - equivA5ZMod60 x), true))
  | ((g, false), (some x, false)) =>
      let y := x * g
      ((some y, false), (equivA5ZMod60.symm (equivA5ZMod60 y - equivA5ZMod60 x), false))

/-- Inverse rewrite map for `nonRFPhiFun`. -/
noncomputable def nonRFPhiInv :
    (Option A5 × Bool) × (A5 × Bool) → (A5 × Bool) × (Option A5 × Bool)
  | ((none, r), a) => (a, (none, r))
  | ((some x, true), (g, true)) =>
      let y := x * g
      ((equivA5ZMod60.symm (equivA5ZMod60 y - equivA5ZMod60 x), true), (some y, true))
  | ((some y, true), (g, false)) =>
      let x := y * g⁻¹
      ((equivA5ZMod60.symm (equivA5ZMod60 y - equivA5ZMod60 x), false), (some x, true))
  | ((some x, false), (h, true)) =>
      let y := equivA5ZMod60.symm (equivA5ZMod60 x + equivA5ZMod60 h)
      ((x⁻¹ * y, true), (some y, false))
  | ((some y, false), (h, false)) =>
      let x := equivA5ZMod60.symm (equivA5ZMod60 y - equivA5ZMod60 h)
      ((x⁻¹ * y, false), (some x, false))

lemma nonRFPhi_left_inv (p : (A5 × Bool) × (Option A5 × Bool)) :
    nonRFPhiInv (nonRFPhiFun p) = p := by
  rcases p with ⟨⟨a, sa⟩, ⟨b, sb⟩⟩
  cases b with
  | none => rfl
  | some y =>
    cases sa <;> cases sb <;> simp [nonRFPhiFun, nonRFPhiInv]

lemma nonRFPhi_right_inv (p : (Option A5 × Bool) × (A5 × Bool)) :
    nonRFPhiFun (nonRFPhiInv p) = p := by
  rcases p with ⟨⟨b, sb⟩, ⟨a, sa⟩⟩
  cases b with
  | none => rfl
  | some x =>
    cases sa <;> cases sb <;> simp [nonRFPhiFun, nonRFPhiInv]

/-- Wise's explicit non-residually-finite BMW square complex on `(A₅, Option A₅)`. -/
noncomputable def nonRFComplex : BMWSquareComplex A5 (Option A5) where
  phi :=
    { toFun := nonRFPhiFun
      invFun := nonRFPhiInv
      left_inv := nonRFPhi_left_inv
      right_inv := nonRFPhi_right_inv }
  inv_left a b := by
    rcases a with ⟨g, sa⟩
    rcases b with ⟨y, sb⟩
    cases y with
    | none => cases sa <;> rfl
    | some y =>
      cases sa <;> cases sb <;> simp [invLetter_mk, nonRFPhiFun]
  inv_right a b := by
    rcases a with ⟨g, sa⟩
    rcases b with ⟨y, sb⟩
    cases y with
    | none => cases sb <;> rfl
    | some y =>
      cases sa <;> cases sb <;> simp [invLetter_mk, nonRFPhiFun]

lemma nonRFComplex_phi_apply (a : A5 × Bool) (b : Option A5 × Bool) :
    nonRFComplex.phi (a, b) = nonRFPhiFun (a, b) := rfl

lemma nonRFComplex_step_apply (b : Option A5 × Bool) (a : A5 × Bool) :
    nonRFComplex.step b a = nonRFPhiInv (b, a) := rfl

/-- Canonical surjection `FreeGroup A5 →* A5`. -/
def nonRFPi₁ : FreeGroup A5 →* A5 := FreeGroup.lift id

/-- Canonical surjection `FreeGroup A5 →* Multiplicative (ZMod 60)` induced by `equivA5ZMod60`. -/
noncomputable def nonRFPi₂ : FreeGroup A5 →* Multiplicative (ZMod 60) :=
  FreeGroup.lift fun g ↦ Multiplicative.ofAdd (equivA5ZMod60 g)

lemma nonRFComplex_walk_some_true (x : A5) (u : FreeGroup A5) :
    nonRFComplex.cocB (some x, true) u = (some (x * nonRFPi₁ u), true) ∧
      nonRFPi₂ (nonRFComplex.actB (some x, true) u) =
        Multiplicative.ofAdd (equivA5ZMod60 (x * nonRFPi₁ u) - equivA5ZMod60 x) := by
  induction u using FreeGroup.induction_on generalizing x with
  | one =>
    simp [nonRFComplex.cocB_one, nonRFComplex.actB_one, sub_self]
  | of g =>
    change (nonRFComplex.step (some x, true) (g, true)).2 = (some (x * g), true) ∧
      nonRFPi₂ (signedGen (nonRFComplex.step (some x, true) (g, true)).1) =
        Multiplicative.ofAdd (equivA5ZMod60 (x * g) - equivA5ZMod60 x)
    rw [nonRFComplex_step_apply]
    simp [nonRFPhiInv, nonRFPi₂, signedGen]
  | inv_of g _ =>
    have hinv : (FreeGroup.of g)⁻¹ = signedGen (g, false) := rfl
    rw [hinv, nonRFComplex.cocB_signedGen, nonRFComplex.actB_signedGen, nonRFComplex_step_apply]
    have hp1 : nonRFPi₁ (signedGen (g, false)) = g⁻¹ := by simp [signedGen, nonRFPi₁]
    rw [hp1]
    simp [nonRFPhiInv, signedGen, nonRFPi₂]
  | mul u₁ u₂ ih₁ ih₂ =>
    rcases ih₁ x with ⟨hc₁, ha₁⟩
    rcases ih₂ (x * nonRFPi₁ u₁) with ⟨hc₂, ha₂⟩
    rw [nonRFComplex.cocB_mul, nonRFComplex.actB_mul, hc₁, hc₂, map_mul, map_mul, ha₁, ha₂,
      ← ofAdd_add, mul_assoc]
    exact ⟨rfl, by congr 1; abel⟩

lemma nonRFComplex_walk_some_false (x : A5) (v : FreeGroup A5) :
    nonRFComplex.cocB (some x, false) v =
        (some (equivA5ZMod60.symm (equivA5ZMod60 x + Multiplicative.toAdd (nonRFPi₂ v))), false) ∧
      nonRFPi₁ (nonRFComplex.actB (some x, false) v) =
        x⁻¹ * equivA5ZMod60.symm (equivA5ZMod60 x + Multiplicative.toAdd (nonRFPi₂ v)) := by
  induction v using FreeGroup.induction_on generalizing x with
  | one =>
    simp [nonRFComplex.cocB_one, nonRFComplex.actB_one]
  | of h =>
    have hp : Multiplicative.toAdd (nonRFPi₂ (FreeGroup.of h)) = equivA5ZMod60 h := by
      simp [nonRFPi₂]
    rw [hp]
    change (nonRFComplex.step (some x, false) (h, true)).2 = _ ∧
      nonRFPi₁ (signedGen (nonRFComplex.step (some x, false) (h, true)).1) = _
    rw [nonRFComplex_step_apply]
    simp [nonRFPhiInv, nonRFPi₁, signedGen]
  | inv_of h _ =>
    have hinv : (FreeGroup.of h)⁻¹ = signedGen (h, false) := rfl
    rw [hinv, nonRFComplex.cocB_signedGen, nonRFComplex.actB_signedGen, nonRFComplex_step_apply]
    have hp : Multiplicative.toAdd (nonRFPi₂ (signedGen (h, false))) = -equivA5ZMod60 h := by
      simp [signedGen, nonRFPi₂]
    rw [hp, ← sub_eq_add_neg]
    simp [nonRFPhiInv, signedGen, nonRFPi₁]
  | mul v₁ v₂ ih₁ ih₂ =>
    rcases ih₁ x with ⟨hc₁, ha₁⟩
    set x₁ := equivA5ZMod60.symm (equivA5ZMod60 x + Multiplicative.toAdd (nonRFPi₂ v₁))
    rcases ih₂ x₁ with ⟨hc₂, ha₂⟩
    rw [nonRFComplex.cocB_mul, nonRFComplex.actB_mul, hc₁, hc₂, map_mul nonRFPi₂, toAdd_mul,
      map_mul nonRFPi₁, ha₁, ha₂]
    have hx₁ : equivA5ZMod60 x₁ = equivA5ZMod60 x + Multiplicative.toAdd (nonRFPi₂ v₁) :=
      equivA5ZMod60.apply_symm_apply _
    rw [hx₁, add_assoc]
    exact ⟨rfl, by group⟩

lemma nonRFComplex_comm_none (u : FreeGroup A5) :
    BMWGroup.inr nonRFComplex (FreeGroup.of none) * BMWGroup.inl nonRFComplex u =
      BMWGroup.inl nonRFComplex u * BMWGroup.inr nonRFComplex (FreeGroup.of none) := by
  have hwalk : nonRFComplex.actB (none, true) u = u ∧
      nonRFComplex.cocB (none, true) u = (none, true) := by
    induction u using FreeGroup.induction_on with
    | one => simp [nonRFComplex.actB_one, nonRFComplex.cocB_one]
    | of g =>
      change signedGen (nonRFComplex.step (none, true) (g, true)).1 = FreeGroup.of g ∧
        (nonRFComplex.step (none, true) (g, true)).2 = (none, true)
      rw [nonRFComplex_step_apply]
      simp [nonRFPhiInv, signedGen]
    | inv_of g _ =>
      have hinv : (FreeGroup.of g)⁻¹ = signedGen (g, false) := rfl
      rw [hinv, nonRFComplex.actB_signedGen, nonRFComplex.cocB_signedGen, nonRFComplex_step_apply]
      simp [nonRFPhiInv, signedGen]
    | mul u₁ u₂ ih₁ ih₂ =>
      rw [nonRFComplex.actB_mul, nonRFComplex.cocB_mul, ih₁.2, ih₁.1, ih₂.1, ih₂.2]
      exact ⟨rfl, rfl⟩
  have h := BMWGroup.inr_signedGen_mul_inl (D := nonRFComplex) (none, true) u
  rw [hwalk.1, hwalk.2] at h
  exact h

/-- Explicit nontrivial element `a₀ ∈ A₅` (the 3-cycle `(0 1 2)`). -/
def nonRFA0 : A5 :=
  ⟨Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2, by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap (by decide),
      Equiv.Perm.sign_swap (by decide)]
    rfl⟩

lemma nonRFA0_ne_one : nonRFA0 ≠ 1 := by
  intro h
  have h0 := congrArg (fun x : A5 ↦ x.1 (0 : Fin 5)) h
  have hval : nonRFA0.1 (0 : Fin 5) = 1 := by decide
  have hone : (1 : A5).1 (0 : Fin 5) = 0 := rfl
  rw [hval, hone] at h0
  exact absurd h0 (by decide)

/-- The canonical non-residually-finite witness in `BMWGroup nonRFComplex`:
`w₀ = [t₁ · inl(a₀) · t₁⁻¹, z]`. -/
noncomputable def nonRFWitness : BMWGroup nonRFComplex :=
  let t₁ := BMWGroup.inr nonRFComplex (FreeGroup.of (some (1 : A5)))
  let z := BMWGroup.inr nonRFComplex (FreeGroup.of (none : Option A5))
  let a := BMWGroup.inl nonRFComplex (FreeGroup.of nonRFA0)
  ⁅t₁ * a * t₁⁻¹, z⁆

lemma nonRFWitness_mem_evenSubgroup :
    nonRFWitness ∈ BMWGroup.evenSubgroup nonRFComplex := by
  change BMWGroup.parityHom nonRFComplex nonRFWitness = 1
  dsimp only [nonRFWitness]
  rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv]
  set p := BMWGroup.parityHom nonRFComplex _
  set q := BMWGroup.parityHom nonRFComplex (BMWGroup.inr nonRFComplex (FreeGroup.of none))
  rw [mul_comm p q, mul_assoc q p p⁻¹, mul_inv_cancel, mul_one, mul_inv_cancel]

/-- Every homomorphism from `BMWGroup nonRFComplex` to a finite group annihilates `nonRFWitness`. -/
theorem nonRFWitness_mem_ker_of_finite {Q : Type*} [Group Q] [Finite Q]
    (ψ : BMWGroup nonRFComplex →* Q) : ψ nonRFWitness = 1 := by
  let f : FreeGroup A5 →* Q := ψ.comp (BMWGroup.inl nonRFComplex)
  let G : Subgroup Q := f.range
  let fR : FreeGroup A5 →* G := f.rangeRestrict
  have hfR_surj : Function.Surjective fR := f.rangeRestrict_surjective
  let H₁ : Subgroup G := nonRFPi₁.ker.map fR
  let H₂ : Subgroup G := nonRFPi₂.ker.map fR
  have hH₁_norm : H₁.Normal := nonRFPi₁.normal_ker.map fR hfR_surj
  have hH₂_norm : H₂.Normal := nonRFPi₂.normal_ker.map fR hfR_surj
  let t₁ : BMWGroup nonRFComplex := BMWGroup.inr nonRFComplex (FreeGroup.of (some (1 : A5)))
  let q : Q := ψ t₁
  have hconj₁₂ : ∀ u : FreeGroup A5, u ∈ nonRFPi₁.ker →
      ∃ v ∈ nonRFPi₂.ker, t₁ * BMWGroup.inl nonRFComplex u * t₁⁻¹ =
        BMWGroup.inl nonRFComplex v := by
    intro u hu
    have hu1 : nonRFPi₁ u = 1 := hu
    have hw := nonRFComplex_walk_some_true (1 : A5) u
    rw [hu1, mul_one, sub_self] at hw
    refine ⟨nonRFComplex.actB (some 1, true) u, hw.2, ?_⟩
    have hmul := BMWGroup.inr_signedGen_mul_inl (D := nonRFComplex) (some 1, true) u
    rw [hw.1] at hmul
    have ht1eq : BMWGroup.inr nonRFComplex (signedGen (some (1 : A5), true)) = t₁ := rfl
    rw [ht1eq] at hmul
    rw [hmul, mul_inv_cancel_right]
  have hconj₂₁ : ∀ v : FreeGroup A5, v ∈ nonRFPi₂.ker →
      ∃ u ∈ nonRFPi₁.ker, t₁⁻¹ * BMWGroup.inl nonRFComplex v * t₁ =
        BMWGroup.inl nonRFComplex u := by
    intro v hv
    have hv1 : nonRFPi₂ v = 1 := hv
    have hw := nonRFComplex_walk_some_false (1 : A5) v
    rw [hv1] at hw
    have htoAdd : Multiplicative.toAdd (1 : Multiplicative (ZMod 60)) = 0 := rfl
    rw [htoAdd, add_zero, Equiv.symm_apply_apply, inv_one, one_mul] at hw
    refine ⟨nonRFComplex.actB (some 1, false) v, hw.2, ?_⟩
    have hmul := BMWGroup.inr_signedGen_mul_inl (D := nonRFComplex) (some 1, false) v
    rw [hw.1] at hmul
    have ht1inv : BMWGroup.inr nonRFComplex (signedGen (some (1 : A5), false)) = t₁⁻¹ := by
      simp [t₁, signedGen]
    rw [ht1inv] at hmul
    rw [hmul, mul_assoc, inv_mul_cancel, mul_one]
  have hfwd : ∀ x : H₁, q * x.1.1 * q⁻¹ ∈ (H₂.map G.subtype : Set Q) := by
    rintro ⟨g, ⟨u, hu, rfl⟩⟩
    obtain ⟨v, hv, heq⟩ := hconj₁₂ u hu
    have hψ := congrArg ψ heq
    simp only [map_mul, map_inv] at hψ
    refine ⟨fR v, ⟨v, hv, rfl⟩, hψ.symm⟩
  have hbwd : ∀ y : H₂, q⁻¹ * y.1.1 * q ∈ (H₁.map G.subtype : Set Q) := by
    rintro ⟨g, ⟨v, hv, rfl⟩⟩
    obtain ⟨u, hu, heq⟩ := hconj₂₁ v hv
    have hψ := congrArg ψ heq
    simp only [map_mul, map_inv] at hψ
    refine ⟨fR u, ⟨u, hu, rfl⟩, hψ.symm⟩
  let e : H₁ ≃* H₂ :=
    { toFun := fun x ↦
        let hx := hfwd x
        have hG : q * x.1.1 * q⁻¹ ∈ G := by
          rcases hx with ⟨g, _, hg⟩
          exact hg ▸ g.2
        ⟨⟨q * x.1.1 * q⁻¹, hG⟩, by
          rcases hx with ⟨g, hg, hgx⟩
          have heqg : g = ⟨q * x.1.1 * q⁻¹, hG⟩ := Subtype.ext hgx
          exact heqg ▸ hg⟩
      invFun := fun y ↦
        let hy := hbwd y
        have hG : q⁻¹ * y.1.1 * q ∈ G := by
          rcases hy with ⟨g, _, hg⟩
          exact hg ▸ g.2
        ⟨⟨q⁻¹ * y.1.1 * q, hG⟩, by
          rcases hy with ⟨g, hg, hgy⟩
          have heqg : g = ⟨q⁻¹ * y.1.1 * q, hG⟩ := Subtype.ext hgy
          exact heqg ▸ hg⟩
      left_inv := fun x ↦ Subtype.ext (Subtype.ext (by group))
      right_inv := fun y ↦ Subtype.ext (Subtype.ext (by group))
      map_mul' := fun x₁ x₂ ↦ Subtype.ext (Subtype.ext (by
        change q * (x₁.1.1 * x₂.1.1) * q⁻¹ = (q * x₁.1.1 * q⁻¹) * (q * x₂.1.1 * q⁻¹)
        group)) }
  have hsolv₂ : Group.IsSolvable (G ⧸ H₂) := by
    let π₂_quot : Multiplicative (ZMod 60) →* G ⧸ H₂ :=
      { toFun := fun c ↦ QuotientGroup.mk
          (fR (FreeGroup.of (equivA5ZMod60.symm (Multiplicative.toAdd c))))
        map_one' := by
          rw [QuotientGroup.eq_one_iff]
          refine ⟨FreeGroup.of (equivA5ZMod60.symm 0), ?_, rfl⟩
          change nonRFPi₂ (FreeGroup.of (equivA5ZMod60.symm 0)) = 1
          simp [nonRFPi₂]
        map_mul' := fun c₁ c₂ ↦ by
          rw [← QuotientGroup.mk_mul, QuotientGroup.eq, ← map_inv, ← map_mul, ← map_mul]
          refine ⟨_, ?_, rfl⟩
          change nonRFPi₂ _ = 1
          simp [nonRFPi₂] }
    have hsurj₂ : Function.Surjective π₂_quot := by
      intro x
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H₂ x
      obtain ⟨u, rfl⟩ := hfR_surj g
      refine ⟨nonRFPi₂ u, ?_⟩
      change QuotientGroup.mk (fR (FreeGroup.of _)) = QuotientGroup.mk (fR u)
      rw [QuotientGroup.eq, ← map_inv, ← map_mul]
      refine ⟨_, ?_, rfl⟩
      change nonRFPi₂ _ = 1
      simp [nonRFPi₂]
    exact Group.isSolvable_of_surjective hsurj₂
  let φA5 : A5 →* G ⧸ H₁ :=
    { toFun := fun a ↦ QuotientGroup.mk (fR (FreeGroup.of a))
      map_one' := by
        rw [QuotientGroup.eq_one_iff]
        exact ⟨FreeGroup.of 1, by simp [nonRFPi₁], rfl⟩
      map_mul' := fun a b ↦ by
        rw [← QuotientGroup.mk_mul, QuotientGroup.eq, ← map_inv, ← map_mul, ← map_mul]
        refine ⟨_, ?_, rfl⟩
        change nonRFPi₁ _ = 1
        simp [nonRFPi₁] }
  have hsurj₁ : Function.Surjective φA5 := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H₁ x
    obtain ⟨u, rfl⟩ := hfR_surj g
    refine ⟨nonRFPi₁ u, ?_⟩
    change QuotientGroup.mk (fR (FreeGroup.of (nonRFPi₁ u))) = QuotientGroup.mk (fR u)
    rw [QuotientGroup.eq, ← map_inv, ← map_mul]
    refine ⟨_, ?_, rfl⟩
    change nonRFPi₁ _ = 1
    simp [nonRFPi₁]
  have hH₁_top : H₁ = ⊤ :=
    eq_top_of_mulEquiv_of_surj_A5_of_isSolvable H₁ H₂ e hsolv₂ φA5 hsurj₁
  have ha_mem_H₁ : fR (FreeGroup.of nonRFA0) ∈ H₁ := hH₁_top ▸ Subgroup.mem_top _
  have hconj_in_G : q * f (FreeGroup.of nonRFA0) * q⁻¹ ∈ G := by
    rcases hfwd ⟨fR (FreeGroup.of nonRFA0), ha_mem_H₁⟩ with ⟨g, _, hg⟩
    exact hg ▸ g.2
  rcases hconj_in_G with ⟨u, hu⟩
  have hcomm : ψ (BMWGroup.inr nonRFComplex (FreeGroup.of none)) * f u =
      f u * ψ (BMWGroup.inr nonRFComplex (FreeGroup.of none)) := by
    change ψ (BMWGroup.inr nonRFComplex (FreeGroup.of none)) *
        ψ (BMWGroup.inl nonRFComplex u) =
      ψ (BMWGroup.inl nonRFComplex u) *
        ψ (BMWGroup.inr nonRFComplex (FreeGroup.of none))
    rw [← map_mul, ← map_mul, nonRFComplex_comm_none]
  dsimp only [nonRFWitness]
  rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv]
  have hval : ψ (t₁ * BMWGroup.inl nonRFComplex (FreeGroup.of nonRFA0) * t₁⁻¹) = f u := by
    simpa [q, f, map_mul, map_inv] using hu.symm
  rw [hval]
  calc f u * ψ (BMWGroup.inr nonRFComplex (FreeGroup.of none)) * (f u)⁻¹ *
          (ψ (BMWGroup.inr nonRFComplex (FreeGroup.of none)))⁻¹
      = ψ (BMWGroup.inr nonRFComplex (FreeGroup.of none)) * f u * (f u)⁻¹ *
          (ψ (BMWGroup.inr nonRFComplex (FreeGroup.of none)))⁻¹ := by rw [← hcomm]
    _ = 1 := by group

lemma pr₂_inl_signedGen {A B : Type*} (D : BMWSquareComplex A B)
    (a : A × Bool) (v : FreeGroup B) :
    BMWGroup.pr₂ D (BMWGroup.inl D (signedGen a)) v = D.symm.actB a v := by
  change BMWGroup.pr₁ D.symm (BMWGroup.symmEquiv D (BMWGroup.inl D (signedGen a))) v = _
  rw [BMWGroup.symmEquiv_inl]
  exact BMWGroup.pr₁Perm_inr_signedGen (D := D.symm) a v

lemma pr₂_nonRFWitness_one_eq :
    BMWGroup.pr₂ nonRFComplex nonRFWitness 1 =
      FreeGroup.of (some (1 : A5)) * (FreeGroup.of (some nonRFA0⁻¹))⁻¹ *
        FreeGroup.of none * FreeGroup.of (some nonRFA0⁻¹) *
        (FreeGroup.of (some (1 : A5)))⁻¹ * (FreeGroup.of none)⁻¹ := by
  let t₁ : BMWGroup nonRFComplex := BMWGroup.inr nonRFComplex (FreeGroup.of (some (1 : A5)))
  let z : BMWGroup nonRFComplex := BMWGroup.inr nonRFComplex (FreeGroup.of (none : Option A5))
  let a : BMWGroup nonRFComplex := BMWGroup.inl nonRFComplex (FreeGroup.of nonRFA0)
  have ht₁_inv : t₁⁻¹ = BMWGroup.inr nonRFComplex (FreeGroup.of (some (1 : A5)))⁻¹ :=
    (map_inv _ _).symm
  have hz_inv : z⁻¹ = BMWGroup.inr nonRFComplex (FreeGroup.of (none : Option A5))⁻¹ :=
    (map_inv _ _).symm
  have ha_inv : a⁻¹ = BMWGroup.inl nonRFComplex (signedGen (nonRFA0, false)) := by
    simp [a, signedGen]
  have hstep1 : BMWGroup.pr₂ nonRFComplex (a⁻¹ * t₁⁻¹ * z⁻¹) 1 =
      (FreeGroup.of (some nonRFA0))⁻¹ * (FreeGroup.of none)⁻¹ := by
    rw [BMWGroup.pr₂_mul, BMWGroup.pr₂_mul, hz_inv, BMWGroup.pr₂_inr, mul_one,
      ht₁_inv, BMWGroup.pr₂_inr, ha_inv, pr₂_inl_signedGen]
    change nonRFComplex.symm.actB (nonRFA0, false)
      (signedGen (some (1 : A5), false) * signedGen (none, false)) = _
    rw [BMWSquareComplex.actB_mul, BMWSquareComplex.actB_signedGen,
      BMWSquareComplex.cocB_signedGen, BMWSquareComplex.actB_signedGen]
    simp [BMWSquareComplex.step_eq, BMWSquareComplex.symm_phi, nonRFComplex_phi_apply, nonRFPhiFun,
      signedGen]
  have hstep2 : BMWGroup.pr₂ nonRFComplex (t₁⁻¹ * z * t₁ * a⁻¹ * t₁⁻¹ * z⁻¹) 1 =
      (FreeGroup.of (some (1 : A5)))⁻¹ * FreeGroup.of none * FreeGroup.of (some (1 : A5)) *
        (FreeGroup.of (some nonRFA0))⁻¹ * (FreeGroup.of none)⁻¹ := by
    have hassoc : t₁⁻¹ * z * t₁ * a⁻¹ * t₁⁻¹ * z⁻¹ =
        t₁⁻¹ * (z * (t₁ * (a⁻¹ * t₁⁻¹ * z⁻¹))) := by group
    rw [hassoc, BMWGroup.pr₂_mul, BMWGroup.pr₂_mul, BMWGroup.pr₂_mul, hstep1,
      BMWGroup.pr₂_inr, BMWGroup.pr₂_inr, ht₁_inv, BMWGroup.pr₂_inr]
    group
  have hstep3 : BMWGroup.pr₂ nonRFComplex (a * (t₁⁻¹ * z * t₁ * a⁻¹ * t₁⁻¹ * z⁻¹)) 1 =
      (FreeGroup.of (some nonRFA0⁻¹))⁻¹ * FreeGroup.of none * FreeGroup.of (some nonRFA0⁻¹) *
        (FreeGroup.of (some (1 : A5)))⁻¹ * (FreeGroup.of none)⁻¹ := by
    rw [BMWGroup.pr₂_mul, hstep2]
    change BMWGroup.pr₂ nonRFComplex (BMWGroup.inl nonRFComplex (signedGen (nonRFA0, true)))
      (signedGen (some (1 : A5), false) * signedGen (none, true) *
        signedGen (some (1 : A5), true) * signedGen (some nonRFA0, false) *
        signedGen (none, false)) = _
    rw [pr₂_inl_signedGen]
    have hact_step : ∀ (x : A5 × Bool) (y : Option A5 × Bool),
        nonRFComplex.symm.actB x (signedGen y) = signedGen (nonRFPhiFun (x, y)).1 := by
      intro x y
      rw [BMWSquareComplex.actB_signedGen]
      rfl
    have hcoc_step : ∀ (x : A5 × Bool) (y : Option A5 × Bool),
        nonRFComplex.symm.cocB x (signedGen y) = (nonRFPhiFun (x, y)).2 := by
      intro x y
      rw [BMWSquareComplex.cocB_signedGen]
      rfl
    rw [BMWSquareComplex.actB_mul, BMWSquareComplex.actB_mul, BMWSquareComplex.actB_mul,
      BMWSquareComplex.actB_mul, BMWSquareComplex.cocB_mul, BMWSquareComplex.cocB_mul,
      BMWSquareComplex.cocB_mul, BMWSquareComplex.cocB_mul, BMWSquareComplex.cocB_mul,
      BMWSquareComplex.cocB_mul]
    simp only [hact_step, hcoc_step, nonRFPhiFun, one_mul, Equiv.apply_symm_apply,
      sub_sub_cancel, Equiv.symm_apply_apply, inv_inv]
    simp [signedGen]
  have hrew : nonRFWitness = t₁ * (a * (t₁⁻¹ * z * t₁ * a⁻¹ * t₁⁻¹ * z⁻¹)) := by
    dsimp only [nonRFWitness, t₁, z, a]
    rw [commutatorElement_def]
    group
  rw [hrew, BMWGroup.pr₂_mul, hstep3, BMWGroup.pr₂_inr]
  group

/-- The witness `nonRFWitness` acts nontrivially on the second tree `freeCayleyTree (Option A5)`. -/
theorem pr₂_nonRFWitness_one_ne_one :
    BMWGroup.pr₂ nonRFComplex nonRFWitness 1 ≠ 1 := by
  rw [pr₂_nonRFWitness_one_eq]
  intro h
  let f : Option A5 → Equiv.Perm (Fin 3) := fun b ↦
    match b with
    | none => Equiv.swap 0 1
    | some x => if x = 1 then Equiv.swap 1 2 else 1
  have hf := congrArg (fun v ↦ FreeGroup.lift f v (0 : Fin 3)) h
  have hne1 : nonRFA0⁻¹ ≠ (1 : A5) := inv_ne_one.mpr nonRFA0_ne_one
  have hnone : FreeGroup.lift f (FreeGroup.of none) = Equiv.swap 0 1 := by simp [f]
  have hsome1 : FreeGroup.lift f (FreeGroup.of (some (1 : A5))) = Equiv.swap 1 2 := by simp [f]
  have hsomeA : FreeGroup.lift f (FreeGroup.of (some nonRFA0⁻¹)) = 1 := by simp [f, hne1]
  simp only [map_mul, map_inv, map_one, hnone, hsome1, hsomeA, inv_one, mul_one,
    Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Equiv.Perm.inv_def, Equiv.symm_swap] at hf
  have heval : Equiv.swap (1 : Fin 3) 2 (Equiv.swap 0 1 (Equiv.swap 1 2 (Equiv.swap 0 1 0))) = 1 :=
    by decide
  rw [heval] at hf
  exact absurd hf (by decide)

/-! ### 3. General Subcomplex Embeddings `BMWGroup.mapHom` -/

/-- Homomorphism `BMWGroup D₁ →* BMWGroup D₂` induced by an equivariant map of alphabets
`fA : A₁ → A₂`, `fB : B₁ → B₂` intertwining `D₁.phi` and `D₂.phi`. -/
def BMWGroup.mapHom {A₁ B₁ A₂ B₂ : Type*}
    {D₁ : BMWSquareComplex A₁ B₁} {D₂ : BMWSquareComplex A₂ B₂}
    (fA : A₁ → A₂) (fB : B₁ → B₂)
    (hphi : ∀ a b, D₂.phi ((fA a.1, a.2), (fB b.1, b.2)) =
      ((fB (D₁.phi (a, b)).1.1, (D₁.phi (a, b)).1.2),
       (fA (D₁.phi (a, b)).2.1, (D₁.phi (a, b)).2.2))) :
    BMWGroup D₁ →* BMWGroup D₂ :=
  BMWGroup.lift
    (fun a ↦ BMWGroup.inl D₂ (FreeGroup.of (fA a)))
    (fun b ↦ BMWGroup.inr D₂ (FreeGroup.of (fB b)))
    fun a b ↦ by
      have ha : ∀ x : A₁ × Bool,
          FreeGroup.lift (fun a ↦ BMWGroup.inl D₂ (FreeGroup.of (fA a))) (signedGen x) =
            BMWGroup.inl D₂ (signedGen (fA x.1, x.2)) := by
        rintro ⟨x, s⟩; cases s <;> simp [signedGen]
      have hb : ∀ y : B₁ × Bool,
          FreeGroup.lift (fun b ↦ BMWGroup.inr D₂ (FreeGroup.of (fB b))) (signedGen y) =
            BMWGroup.inr D₂ (signedGen (fB y.1, y.2)) := by
        rintro ⟨y, s⟩; cases s <;> simp [signedGen]
      rw [ha, hb, ha, hb, BMWGroup.inl_signedGen_mul_inr_signedGen, hphi]

@[simp] lemma BMWGroup.mapHom_inl {A₁ B₁ A₂ B₂ : Type*}
    {D₁ : BMWSquareComplex A₁ B₁} {D₂ : BMWSquareComplex A₂ B₂}
    (fA : A₁ → A₂) (fB : B₁ → B₂) (hphi) (u : FreeGroup A₁) :
    BMWGroup.mapHom (D₁ := D₁) (D₂ := D₂) fA fB hphi (BMWGroup.inl D₁ u) =
      BMWGroup.inl D₂ (FreeGroup.map fA u) := by
  rw [BMWGroup.mapHom, BMWGroup.lift_inl]
  induction u using FreeGroup.induction_on with
  | one => simp
  | of a => simp
  | inv_of a _ => simp
  | mul x y hx hy => simp [map_mul, hx, hy]

@[simp] lemma BMWGroup.mapHom_inr {A₁ B₁ A₂ B₂ : Type*}
    {D₁ : BMWSquareComplex A₁ B₁} {D₂ : BMWSquareComplex A₂ B₂}
    (fA : A₁ → A₂) (fB : B₁ → B₂) (hphi) (v : FreeGroup B₁) :
    BMWGroup.mapHom (D₁ := D₁) (D₂ := D₂) fA fB hphi (BMWGroup.inr D₁ v) =
      BMWGroup.inr D₂ (FreeGroup.map fB v) := by
  rw [BMWGroup.mapHom, BMWGroup.lift_inr]
  induction v using FreeGroup.induction_on with
  | one => simp
  | of b => simp
  | inv_of b _ => simp
  | mul x y hx hy => simp [map_mul, hx, hy]

lemma BMWGroup.mapHom_step {A₁ B₁ A₂ B₂ : Type*}
    {D₁ : BMWSquareComplex A₁ B₁} {D₂ : BMWSquareComplex A₂ B₂}
    (fA : A₁ → A₂) (fB : B₁ → B₂)
    (hphi : ∀ a b, D₂.phi ((fA a.1, a.2), (fB b.1, b.2)) =
      ((fB (D₁.phi (a, b)).1.1, (D₁.phi (a, b)).1.2),
       (fA (D₁.phi (a, b)).2.1, (D₁.phi (a, b)).2.2)))
    (b : B₁ × Bool) (a : A₁ × Bool) :
    D₂.step (fB b.1, b.2) (fA a.1, a.2) =
      ((fA (D₁.step b a).1.1, (D₁.step b a).1.2),
       (fB (D₁.step b a).2.1, (D₁.step b a).2.2)) := by
  have h := hphi (D₁.step b a).1 (D₁.step b a).2
  have h1 : D₁.phi ((D₁.step b a).1, (D₁.step b a).2) = (b, a) := D₁.phi_step b a
  rw [h1] at h
  have := congrArg D₂.phi.symm h
  simpa [BMWSquareComplex.step_eq, Equiv.symm_apply_apply] using this.symm

lemma BMWGroup.pr₁_mapHom {A₁ B₁ A₂ B₂ : Type*}
    {D₁ : BMWSquareComplex A₁ B₁} {D₂ : BMWSquareComplex A₂ B₂}
    (fA : A₁ → A₂) (fB : B₁ → B₂) (hphi) (g : BMWGroup D₁) (u : FreeGroup A₁) :
    BMWGroup.pr₁ D₂ (BMWGroup.mapHom (D₁ := D₁) (D₂ := D₂) fA fB hphi g) (FreeGroup.map fA u) =
      FreeGroup.map fA (BMWGroup.pr₁ D₁ g u) := by
  have hwalk : ∀ (b : B₁ × Bool) (u : FreeGroup A₁),
      D₂.actB (fB b.1, b.2) (FreeGroup.map fA u) = FreeGroup.map fA (D₁.actB b u) ∧
        D₂.cocB (fB b.1, b.2) (FreeGroup.map fA u) =
          (fB (D₁.cocB b u).1, (D₁.cocB b u).2) := by
    intro b u
    induction u using FreeGroup.induction_on generalizing b with
    | one => simp [BMWSquareComplex.actB_one, BMWSquareComplex.cocB_one]
    | of a =>
      have hmap : FreeGroup.map fA (FreeGroup.of a) = signedGen (fA a, true) := by
        simp [signedGen]
      rw [hmap, ← signedGen_true a, D₂.actB_signedGen, D₂.cocB_signedGen,
        D₁.actB_signedGen, D₁.cocB_signedGen, BMWGroup.mapHom_step fA fB hphi b (a, true)]
      refine ⟨?_, rfl⟩
      cases (D₁.step b (a, true)).1 with | mk x s => cases s <;> simp [signedGen]
    | inv_of a _ =>
      have hmap : FreeGroup.map fA (FreeGroup.of a)⁻¹ = signedGen (fA a, false) := by
        simp [signedGen]
      have hinv : (FreeGroup.of a)⁻¹ = signedGen (a, false) := rfl
      rw [hmap, hinv, D₂.actB_signedGen, D₂.cocB_signedGen, D₁.actB_signedGen, D₁.cocB_signedGen,
        BMWGroup.mapHom_step fA fB hphi b (a, false)]
      refine ⟨?_, rfl⟩
      cases (D₁.step b (a, false)).1 with | mk x s => cases s <;> simp [signedGen]
    | mul u₁ u₂ ih₁ ih₂ =>
      rcases ih₁ b with ⟨ha₁, hc₁⟩
      rcases ih₂ (D₁.cocB b u₁) with ⟨ha₂, hc₂⟩
      rw [map_mul, D₂.actB_mul, D₂.cocB_mul, ha₁, hc₁, ha₂, hc₂, D₁.actB_mul, D₁.cocB_mul, map_mul]
      exact ⟨rfl, rfl⟩
  have hB : ∀ (v : FreeGroup B₁) (u : FreeGroup A₁),
      BMWGroup.pr₁ D₂ (BMWGroup.inr D₂ (FreeGroup.map fB v)) (FreeGroup.map fA u) =
        FreeGroup.map fA (BMWGroup.pr₁ D₁ (BMWGroup.inr D₁ v) u) := by
    intro v
    induction v using FreeGroup.induction_on with
    | one => intro u; simp
    | of b =>
      intro u
      have h1 : FreeGroup.map fB (FreeGroup.of b) = signedGen (fB b, true) := by simp [signedGen]
      rw [h1]
      change BMWGroup.pr₁Perm D₂ (BMWGroup.inr D₂ (signedGen (fB b, true))) (FreeGroup.map fA u) =
        FreeGroup.map fA (BMWGroup.pr₁Perm D₁ (BMWGroup.inr D₁ (signedGen (b, true))) u)
      rw [BMWGroup.pr₁Perm_inr_signedGen, BMWGroup.pr₁Perm_inr_signedGen]
      exact (hwalk (b, true) u).1
    | inv_of b _ =>
      intro u
      have h1 : FreeGroup.map fB (FreeGroup.of b)⁻¹ = signedGen (fB b, false) := by
        simp [signedGen]
      rw [h1]
      change BMWGroup.pr₁Perm D₂ (BMWGroup.inr D₂ (signedGen (fB b, false))) (FreeGroup.map fA u) =
        FreeGroup.map fA (BMWGroup.pr₁Perm D₁ (BMWGroup.inr D₁ (signedGen (b, false))) u)
      rw [BMWGroup.pr₁Perm_inr_signedGen, BMWGroup.pr₁Perm_inr_signedGen]
      exact (hwalk (b, false) u).1
    | mul v₁ v₂ ih₁ ih₂ =>
      intro u
      rw [map_mul (FreeGroup.map fB), map_mul (BMWGroup.inr D₂), map_mul (BMWGroup.inr D₁),
        BMWGroup.pr₁_mul, BMWGroup.pr₁_mul, ih₂ u, ih₁]
  rw [BMWGroup.eq_inl_mul_inr g, map_mul, BMWGroup.mapHom_inl, BMWGroup.mapHom_inr,
    BMWGroup.pr₁_mul, BMWGroup.pr₁_mul, BMWGroup.pr₁_inl, BMWGroup.pr₁_inl, hB, map_mul]

lemma BMWGroup.pr₂_mapHom {A₁ B₁ A₂ B₂ : Type*}
    {D₁ : BMWSquareComplex A₁ B₁} {D₂ : BMWSquareComplex A₂ B₂}
    (fA : A₁ → A₂) (fB : B₁ → B₂) (hphi) (g : BMWGroup D₁) (v : FreeGroup B₁) :
    BMWGroup.pr₂ D₂ (BMWGroup.mapHom (D₁ := D₁) (D₂ := D₂) fA fB hphi g) (FreeGroup.map fB v) =
      FreeGroup.map fB (BMWGroup.pr₂ D₁ g v) := by
  have hphi_symm : ∀ b a, D₂.symm.phi ((fB b.1, b.2), (fA a.1, a.2)) =
      ((fA (D₁.symm.phi (b, a)).1.1, (D₁.symm.phi (b, a)).1.2),
       (fB (D₁.symm.phi (b, a)).2.1, (D₁.symm.phi (b, a)).2.2)) :=
    BMWGroup.mapHom_step fA fB hphi
  have hcomm : BMWGroup.symmEquiv D₂ (BMWGroup.mapHom (D₁ := D₁) (D₂ := D₂) fA fB hphi g) =
      BMWGroup.mapHom (D₁ := D₁.symm) (D₂ := D₂.symm) fB fA hphi_symm
        (BMWGroup.symmEquiv D₁ g) := by
    rw [BMWGroup.eq_inl_mul_inr g]
    simp [map_mul]
  change BMWGroup.pr₁ D₂.symm (BMWGroup.symmEquiv D₂ _) (FreeGroup.map fB v) =
    FreeGroup.map fB (BMWGroup.pr₁ D₁.symm (BMWGroup.symmEquiv D₁ g) v)
  rw [hcomm]
  exact BMWGroup.pr₁_mapHom fB fA hphi_symm (BMWGroup.symmEquiv D₁ g) v

end NonRFComplex

/-! ### 4. Complex Combinators: `idComplex`, `blockDiag`, and `signFixComplex` -/

section Combinators

/-- Trivial commuting BMW square complex on `(A, B)`: every horizontal and vertical letter
commute. -/
def idComplex (A B : Type*) : BMWSquareComplex A B where
  phi := Equiv.prodComm (A × Bool) (B × Bool)
  inv_left _ _ := rfl
  inv_right _ _ := rfl

lemma idComplex_phi (A B : Type*) (a : A × Bool) (b : B × Bool) :
    (idComplex A B).phi (a, b) = (b, a) := rfl

/-- Forward bijection for the block-diagonal sum of two BMW square complexes. -/
def blockDiagPhiFun {A₁ B₁ A₂ B₂ : Type*}
    (D₁ : BMWSquareComplex A₁ B₁) (D₂ : BMWSquareComplex A₂ B₂) :
    ((A₁ ⊕ A₂) × Bool) × ((B₁ ⊕ B₂) × Bool) → ((B₁ ⊕ B₂) × Bool) × ((A₁ ⊕ A₂) × Bool)
  | ((Sum.inl a, sa), (Sum.inl b, sb)) =>
      let p := D₁.phi ((a, sa), (b, sb))
      ((Sum.inl p.1.1, p.1.2), (Sum.inl p.2.1, p.2.2))
  | ((Sum.inr a, sa), (Sum.inr b, sb)) =>
      let p := D₂.phi ((a, sa), (b, sb))
      ((Sum.inr p.1.1, p.1.2), (Sum.inr p.2.1, p.2.2))
  | ((Sum.inl a, sa), (Sum.inr b, sb)) => ((Sum.inr b, sb), (Sum.inl a, sa))
  | ((Sum.inr a, sa), (Sum.inl b, sb)) => ((Sum.inl b, sb), (Sum.inr a, sa))

/-- Inverse bijection for `blockDiagPhiFun`. -/
def blockDiagPhiInv {A₁ B₁ A₂ B₂ : Type*}
    (D₁ : BMWSquareComplex A₁ B₁) (D₂ : BMWSquareComplex A₂ B₂) :
    ((B₁ ⊕ B₂) × Bool) × ((A₁ ⊕ A₂) × Bool) → ((A₁ ⊕ A₂) × Bool) × ((B₁ ⊕ B₂) × Bool)
  | ((Sum.inl b, sb), (Sum.inl a, sa)) =>
      let p := D₁.phi.symm ((b, sb), (a, sa))
      ((Sum.inl p.1.1, p.1.2), (Sum.inl p.2.1, p.2.2))
  | ((Sum.inr b, sb), (Sum.inr a, sa)) =>
      let p := D₂.phi.symm ((b, sb), (a, sa))
      ((Sum.inr p.1.1, p.1.2), (Sum.inr p.2.1, p.2.2))
  | ((Sum.inr b, sb), (Sum.inl a, sa)) => ((Sum.inl a, sa), (Sum.inr b, sb))
  | ((Sum.inl b, sb), (Sum.inr a, sa)) => ((Sum.inr a, sa), (Sum.inl b, sb))

/-- Block-diagonal sum of two BMW square complexes `D₁` and `D₂` on `(A₁ ⊕ A₂, B₁ ⊕ B₂)`. -/
def blockDiag {A₁ B₁ A₂ B₂ : Type*}
    (D₁ : BMWSquareComplex A₁ B₁) (D₂ : BMWSquareComplex A₂ B₂) :
    BMWSquareComplex (A₁ ⊕ A₂) (B₁ ⊕ B₂) where
  phi :=
    { toFun := blockDiagPhiFun D₁ D₂
      invFun := blockDiagPhiInv D₁ D₂
      left_inv := fun ⟨⟨a, sa⟩, ⟨b, sb⟩⟩ ↦ by
        cases a <;> cases b <;>
          simp [blockDiagPhiFun, blockDiagPhiInv, D₁.phi.symm_apply_apply,
            D₂.phi.symm_apply_apply]
      right_inv := fun ⟨⟨b, sb⟩, ⟨a, sa⟩⟩ ↦ by
        cases b <;> cases a <;>
          simp [blockDiagPhiFun, blockDiagPhiInv, D₁.phi.apply_symm_apply,
            D₂.phi.apply_symm_apply] }
  inv_left a b := by
    rcases a with ⟨a, sa⟩
    rcases b with ⟨b, sb⟩
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        have h := D₁.inv_left (a, sa) (b, sb)
        simp only [invLetter_mk, blockDiagPhiFun, Equiv.coe_fn_mk, Prod.mk.eta]
        rw [show ((a, !sa), (D₁.phi ((a, sa), b, sb)).1) =
          (invLetter (a, sa), (D₁.phi ((a, sa), b, sb)).1) from rfl, h]
        rfl
      | inr b => rfl
    | inr a =>
      cases b with
      | inl b => rfl
      | inr b =>
        have h := D₂.inv_left (a, sa) (b, sb)
        simp only [invLetter_mk, blockDiagPhiFun, Equiv.coe_fn_mk, Prod.mk.eta]
        rw [show ((a, !sa), (D₂.phi ((a, sa), b, sb)).1) =
          (invLetter (a, sa), (D₂.phi ((a, sa), b, sb)).1) from rfl, h]
        rfl
  inv_right a b := by
    rcases a with ⟨a, sa⟩
    rcases b with ⟨b, sb⟩
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        have h := D₁.inv_right (a, sa) (b, sb)
        simp only [invLetter_mk, blockDiagPhiFun, Equiv.coe_fn_mk, Prod.mk.eta]
        rw [show ((D₁.phi ((a, sa), b, sb)).2, (b, !sb)) =
          ((D₁.phi ((a, sa), b, sb)).2, invLetter (b, sb)) from rfl, h]
        rfl
      | inr b => rfl
    | inr a =>
      cases b with
      | inl b => rfl
      | inr b =>
        have h := D₂.inv_right (a, sa) (b, sb)
        simp only [invLetter_mk, blockDiagPhiFun, Equiv.coe_fn_mk, Prod.mk.eta]
        rw [show ((D₂.phi ((a, sa), b, sb)).2, (b, !sb)) =
          ((D₂.phi ((a, sa), b, sb)).2, invLetter (b, sb)) from rfl, h]
        rfl

lemma blockDiag_phi_inl {A₁ B₁ A₂ B₂ : Type*}
    (D₁ : BMWSquareComplex A₁ B₁) (D₂ : BMWSquareComplex A₂ B₂)
    (a : A₁ × Bool) (b : B₁ × Bool) :
    (blockDiag D₁ D₂).phi ((Sum.inl a.1, a.2), (Sum.inl b.1, b.2)) =
      ((Sum.inl (D₁.phi (a, b)).1.1, (D₁.phi (a, b)).1.2),
       (Sum.inl (D₁.phi (a, b)).2.1, (D₁.phi (a, b)).2.2)) := rfl

lemma blockDiag_phi_inr {A₁ B₁ A₂ B₂ : Type*}
    (D₁ : BMWSquareComplex A₁ B₁) (D₂ : BMWSquareComplex A₂ B₂)
    (a : A₂ × Bool) (b : B₂ × Bool) :
    (blockDiag D₁ D₂).phi ((Sum.inr a.1, a.2), (Sum.inr b.1, b.2)) =
      ((Sum.inr (D₂.phi (a, b)).1.1, (D₂.phi (a, b)).1.2),
       (Sum.inr (D₂.phi (a, b)).2.1, (D₂.phi (a, b)).2.2)) := rfl

/-- Parity-flip predicate on `B`: true iff `D.stepPermA (b, true)` is an odd permutation. -/
def signFixFlipA {A B : Type*} [Fintype A] [DecidableEq A]
    (D : BMWSquareComplex A B) (b : B) : Bool :=
  decide (Equiv.Perm.sign (D.stepPermA (b, true)) = -1)

/-- Parity-flip predicate on `A`: true iff `D.symm.stepPermA (a, true)` is an odd permutation. -/
def signFixFlipB {A B : Type*} [Fintype B] [DecidableEq B]
    (D : BMWSquareComplex A B) (a : A) : Bool :=
  decide (Equiv.Perm.sign (D.symm.stepPermA (a, true)) = -1)

/-- Forward rewrite map for `signFixComplex D`, correcting odd local permutations on both sides
by attaching a single extra generator `none` with a Klein-bottle orientation flip. -/
def signFixPhiFun {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (D : BMWSquareComplex A B) :
    (Option A × Bool) × (Option B × Bool) → (Option B × Bool) × (Option A × Bool)
  | ((some a, sa), (some b, sb)) =>
      let p := D.phi ((a, sa), (b, sb))
      ((some p.1.1, p.1.2), (some p.2.1, p.2.2))
  | ((none, sa), (some b, sb)) =>
      ((some b, sb), (none, if signFixFlipA D b then !sa else sa))
  | ((some a, sa), (none, sb)) =>
      ((none, if signFixFlipB D a then !sb else sb), (some a, sa))
  | ((none, sa), (none, sb)) => ((none, sb), (none, sa))

/-- Inverse rewrite map for `signFixPhiFun`. -/
def signFixPhiInv {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (D : BMWSquareComplex A B) :
    (Option B × Bool) × (Option A × Bool) → (Option A × Bool) × (Option B × Bool)
  | ((some b, sb), (some a, sa)) =>
      let p := D.phi.symm ((b, sb), (a, sa))
      ((some p.1.1, p.1.2), (some p.2.1, p.2.2))
  | ((some b, sb), (none, sa)) =>
      ((none, if signFixFlipA D b then !sa else sa), (some b, sb))
  | ((none, sb), (some a, sa)) =>
      ((some a, sa), (none, if signFixFlipB D a then !sb else sb))
  | ((none, sb), (none, sa)) => ((none, sa), (none, sb))

/-- Sign-fixing extension of `D` to `(Option A, Option B)` where EVERY vertical and horizontal
generator induces an EVEN permutation on the opposite factor. -/
def signFixComplex {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (D : BMWSquareComplex A B) : BMWSquareComplex (Option A) (Option B) where
  phi :=
    { toFun := signFixPhiFun D
      invFun := signFixPhiInv D
      left_inv := fun ⟨⟨a, sa⟩, ⟨b, sb⟩⟩ ↦ by
        cases a with
        | none =>
          cases b with
          | none => rfl
          | some b =>
            simp only [signFixPhiFun, signFixPhiInv]
            cases signFixFlipA D b <;> cases sa <;> rfl
        | some a =>
          cases b with
          | none =>
            simp only [signFixPhiFun, signFixPhiInv]
            cases signFixFlipB D a <;> cases sb <;> rfl
          | some b =>
            simp [signFixPhiFun, signFixPhiInv, D.phi.symm_apply_apply]
      right_inv := fun ⟨⟨b, sb⟩, ⟨a, sa⟩⟩ ↦ by
        cases b with
        | none =>
          cases a with
          | none => rfl
          | some a =>
            simp only [signFixPhiInv, signFixPhiFun]
            cases signFixFlipB D a <;> cases sb <;> rfl
        | some b =>
          cases a with
          | none =>
            simp only [signFixPhiInv, signFixPhiFun]
            cases signFixFlipA D b <;> cases sa <;> rfl
          | some a =>
            simp [signFixPhiInv, signFixPhiFun, D.phi.apply_symm_apply] }
  inv_left a b := by
    rcases a with ⟨a, sa⟩
    rcases b with ⟨b, sb⟩
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b =>
        simp only [invLetter_mk, signFixPhiFun, Equiv.coe_fn_mk]
        cases signFixFlipA D b <;> cases sa <;> rfl
    | some a =>
      cases b with
      | none =>
        simp only [invLetter_mk, signFixPhiFun, Equiv.coe_fn_mk]
        cases signFixFlipB D a <;> cases sb <;> rfl
      | some b =>
        have h := D.inv_left (a, sa) (b, sb)
        simp only [invLetter_mk, signFixPhiFun, Equiv.coe_fn_mk, Prod.mk.eta]
        rw [show ((a, !sa), (D.phi ((a, sa), b, sb)).1) =
          (invLetter (a, sa), (D.phi ((a, sa), b, sb)).1) from rfl, h]
        rfl
  inv_right a b := by
    rcases a with ⟨a, sa⟩
    rcases b with ⟨b, sb⟩
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b =>
        simp only [invLetter_mk, signFixPhiFun, Equiv.coe_fn_mk]
        cases signFixFlipA D b <;> cases sa <;> rfl
    | some a =>
      cases b with
      | none =>
        simp only [invLetter_mk, signFixPhiFun, Equiv.coe_fn_mk]
        cases signFixFlipB D a <;> cases sb <;> rfl
      | some b =>
        have h := D.inv_right (a, sa) (b, sb)
        simp only [invLetter_mk, signFixPhiFun, Equiv.coe_fn_mk, Prod.mk.eta]
        rw [show ((D.phi ((a, sa), b, sb)).2, (b, !sb)) =
          ((D.phi ((a, sa), b, sb)).2, invLetter (b, sb)) from rfl, h]
        rfl

lemma signFixComplex_phi_some {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (D : BMWSquareComplex A B) (a : A × Bool) (b : B × Bool) :
    (signFixComplex D).phi ((some a.1, a.2), (some b.1, b.2)) =
      ((some (D.phi (a, b)).1.1, (D.phi (a, b)).1.2),
       (some (D.phi (a, b)).2.1, (D.phi (a, b)).2.2)) := rfl

/-- Canonical equivalence `(Option X) × Bool ≃ (X × Bool) ⊕ Bool`. -/
def optionProdBoolEquiv (X : Type*) : Option X × Bool ≃ (X × Bool) ⊕ Bool where
  toFun
    | (some x, s) => Sum.inl (x, s)
    | (none, s) => Sum.inr s
  invFun
    | Sum.inl (x, s) => (some x, s)
    | Sum.inr s => (none, s)
  left_inv := fun ⟨o, s⟩ ↦ by cases o <;> rfl
  right_inv := fun x ↦ by cases x with | inl p => rfl | inr s => rfl

/-- Every vertical letter of `signFixComplex D` induces an EVEN horizontal permutation. -/
theorem signFixComplex_stepPermA_mem_alt {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (D : BMWSquareComplex A B) (b : Option B × Bool) :
    (signFixComplex D).stepPermA b ∈ alternatingGroup (Option A × Bool) := by
  rw [Equiv.Perm.mem_alternatingGroup]
  rcases b with ⟨b, sb⟩
  cases b with
  | none =>
    have h1 : (signFixComplex D).stepPermA (none, sb) = 1 := by
      apply Equiv.ext
      rintro ⟨a, sa⟩
      cases a <;> rfl
    rw [h1, map_one]
  | some b =>
    let e := optionProdBoolEquiv A
    let τB : Equiv.Perm Bool := if signFixFlipA D b then Equiv.swap true false else 1
    have hconj : e.permCongr ((signFixComplex D).stepPermA (some b, sb)) =
        Equiv.Perm.sumCongr (D.stepPermA (b, sb)) τB := by
      apply Equiv.ext
      intro x
      cases x with
      | inl p =>
        rcases p with ⟨a, sa⟩
        rfl
      | inr sa =>
        change optionProdBoolEquiv A
          ((signFixComplex D).stepPermA (some b, sb) (none, sa)) = Sum.inr (τB sa)
        change optionProdBoolEquiv A (none, if signFixFlipA D b then !sa else sa) =
          Sum.inr (τB sa)
        dsimp only [optionProdBoolEquiv, Equiv.coe_fn_mk, τB]
        cases signFixFlipA D b <;> cases sa <;> rfl
    have hsign_eq : Equiv.Perm.sign ((signFixComplex D).stepPermA (some b, sb)) =
        Equiv.Perm.sign (D.stepPermA (b, sb)) * Equiv.Perm.sign τB := by
      rw [← Equiv.Perm.sign_permCongr e, hconj, Equiv.Perm.sign_sumCongr]
    rw [hsign_eq]
    have hsb : Equiv.Perm.sign (D.stepPermA (b, sb)) = Equiv.Perm.sign (D.stepPermA (b, true)) := by
      cases sb
      · have hinv : D.stepPermA (b, false) = (D.stepPermA (b, true))⁻¹ :=
          D.stepPermA_invLetter (b, true)
        rw [hinv, map_inv]
        exact (Int.units_inv_eq_self _).symm
      · rfl
    rw [hsb]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (D.stepPermA (b, true))) with h1 | hm1
    · have hf : signFixFlipA D b = false := by
        simp [signFixFlipA, h1]
      simp [τB, hf, h1]
    · have hf : signFixFlipA D b = true := by
        simp [signFixFlipA, hm1]
      simp [τB, hf, hm1]

/-- Every horizontal letter of `signFixComplex D` induces an EVEN vertical permutation. -/
theorem signFixComplex_symm_stepPermA_mem_alt {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (D : BMWSquareComplex A B) (a : Option A × Bool) :
    (signFixComplex D).symm.stepPermA a ∈ alternatingGroup (Option B × Bool) := by
  rw [Equiv.Perm.mem_alternatingGroup]
  rcases a with ⟨a, sa⟩
  cases a with
  | none =>
    have h1 : (signFixComplex D).symm.stepPermA (none, sa) = 1 := by
      apply Equiv.ext
      rintro ⟨b, sb⟩
      cases b <;> rfl
    rw [h1, map_one]
  | some a =>
    let e := optionProdBoolEquiv B
    let τA : Equiv.Perm Bool := if signFixFlipB D a then Equiv.swap true false else 1
    have hconj : e.permCongr ((signFixComplex D).symm.stepPermA (some a, sa)) =
        Equiv.Perm.sumCongr (D.symm.stepPermA (a, sa)) τA := by
      apply Equiv.ext
      intro x
      cases x with
      | inl p =>
        rcases p with ⟨b, sb⟩
        rfl
      | inr sb =>
        change optionProdBoolEquiv B
          ((signFixComplex D).symm.stepPermA (some a, sa) (none, sb)) = Sum.inr (τA sb)
        change optionProdBoolEquiv B (none, if signFixFlipB D a then !sb else sb) =
          Sum.inr (τA sb)
        dsimp only [optionProdBoolEquiv, Equiv.coe_fn_mk, τA]
        cases signFixFlipB D a <;> cases sb <;> rfl
    have hsign_eq : Equiv.Perm.sign ((signFixComplex D).symm.stepPermA (some a, sa)) =
        Equiv.Perm.sign (D.symm.stepPermA (a, sa)) * Equiv.Perm.sign τA := by
      rw [← Equiv.Perm.sign_permCongr e, hconj, Equiv.Perm.sign_sumCongr]
    rw [hsign_eq]
    have hsa : Equiv.Perm.sign (D.symm.stepPermA (a, sa)) =
        Equiv.Perm.sign (D.symm.stepPermA (a, true)) := by
      cases sa
      · have hinv : D.symm.stepPermA (a, false) = (D.symm.stepPermA (a, true))⁻¹ :=
          D.symm.stepPermA_invLetter (a, true)
        rw [hinv, map_inv]
        exact (Int.units_inv_eq_self _).symm
      · rfl
    rw [hsa]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (D.symm.stepPermA (a, true))) with h1 | hm1
    · have hf : signFixFlipB D a = false := by
        simp [signFixFlipB, h1]
      simp [τA, hf, h1]
    · have hf : signFixFlipB D a = true := by
        simp [signFixFlipB, hm1]
      simp [τA, hf, hm1]

end Combinators

end Group.BurgerMozes
