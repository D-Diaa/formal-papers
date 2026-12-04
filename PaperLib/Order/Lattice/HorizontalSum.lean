module

public import Mathlib.Order.Hom.Basic

/-!
# Horizontal Sums of Bounded Orders and Lattices

This module formalizes the horizontal sum $\boxplus_{i \in I} L_i$ (`HorizontalSum`) of an indexed
family of bounded partially ordered sets and bounded lattices:

1. **Horizontal sums of bounded posets (`HorizontalSum`)**:
   - Glues all summand bottom elements $\bot_{L_i}$ into a global bottom `HorizontalSum.bot` (`⊥`)
     and all summand top elements $\top_{L_i}$ into a global top `HorizontalSum.top` (`⊤`), while
     keeping interior elements $L_i \setminus \{\bot, \top\}$ (`HorizontalSum.mid`) pairwise
     incomparable across distinct indices.
   - Equips `HorizontalSum L` with `PartialOrder`, `BoundedOrder`, canonical monotone summand maps
     `HorizontalSum.inl`, and order embeddings `HorizontalSum.inlOrderEmbedding` for nontrivial
     summands.
2. **Bounded lattice structure (`HorizontalSum.instLattice`)**:
   - Joins and meets interior elements within the same summand via `HorizontalSum.inl` and sends
     incomparable interior elements from distinct summands to `⊤` under join and `⊥` under meet
     (`HorizontalSum.mid_sup_mid_of_ne`, `HorizontalSum.mid_inf_mid_of_ne`), while
     `HorizontalSum.inl` preserves binary joins and meets inside each summand
     (`HorizontalSum.inl_sup_inl_same`, `HorizontalSum.inl_inf_inl_same`).

## Main declarations

- `HorizontalSum`, `HorizontalSum.instPartialOrder`, `HorizontalSum.instBoundedOrder`: horizontal
  sum $\boxplus_{i \in I} L_i$ of bounded posets
- `HorizontalSum.inl`, `HorizontalSum.inlOrderEmbedding`: canonical monotone summand maps and order
  embeddings for nontrivial summands
- `HorizontalSum.instLattice`, `HorizontalSum.inl_sup_inl_same`, `HorizontalSum.inl_inf_inl_same`,
  `HorizontalSum.mid_sup_mid_of_ne`, `HorizontalSum.mid_inf_mid_of_ne`: bounded lattice structure
  and summand/cross-summand join and meet laws
-/

@[expose] public section

section HorizontalSumPartialOrder

/-- The horizontal sum $\boxplus_{i \in I} L_i$ of a family of bounded orders `L : I → Type*`,
gluing all bottom elements into `HorizontalSum.bot` and all top elements into
`HorizontalSum.top`. -/
inductive HorizontalSum {I : Type*} (L : I → Type*) [∀ i, Bot (L i)] [∀ i, Top (L i)] : Type _
  /-- Glued bottom element $0$ of the horizontal sum. -/
  | bot : HorizontalSum L
  /-- Interior element $x \in L_i \setminus \{0, 1\}$ in the $i$-th summand. -/
  | mid (i : I) (x : L i) (hbot : x ≠ ⊥) (htop : x ≠ ⊤) : HorizontalSum L
  /-- Glued top element $1$ of the horizontal sum. -/
  | top : HorizontalSum L

namespace HorizontalSum

variable {I : Type*} {L : I → Type*} [∀ i, PartialOrder (L i)] [∀ i, BoundedOrder (L i)]

/- Safe global instance: `HorizontalSum` is a freshly defined inductive type. -/
/-- Bottom element of `HorizontalSum L`. -/
instance instBot : Bot (HorizontalSum L) :=
  ⟨bot⟩

/- Safe global instance: `HorizontalSum` is a freshly defined inductive type. -/
/-- Top element of `HorizontalSum L`. -/
instance instTop : Top (HorizontalSum L) :=
  ⟨top⟩

/- Safe global instance: `HorizontalSum.bot` and `HorizontalSum.top` are distinct constructors. -/
/-- `HorizontalSum L` is nontrivial because `bot ≠ top`. -/
instance instNontrivial : Nontrivial (HorizontalSum L) :=
  ⟨⟨bot, top, fun h ↦ nomatch h⟩⟩

/-- The constructor `HorizontalSum.bot` equals the bottom element `⊥`. -/
@[simp] lemma bot_eq_bot : bot = (⊥ : HorizontalSum L) := rfl

/-- The constructor `HorizontalSum.top` equals the top element `⊤`. -/
@[simp] lemma top_eq_top : top = (⊤ : HorizontalSum L) := rfl

/-- Every interior element `HorizontalSum.mid` is distinct from `⊥`. -/
@[simp]
lemma mid_ne_bot (i : I) (x : L i) (hbot : x ≠ ⊥) (htop : x ≠ ⊤) :
    (mid i x hbot htop : HorizontalSum L) ≠ ⊥ :=
  fun h ↦ nomatch h

/-- Every interior element `HorizontalSum.mid` is distinct from `⊤`. -/
@[simp]
lemma mid_ne_top (i : I) (x : L i) (hbot : x ≠ ⊥) (htop : x ≠ ⊤) :
    (mid i x hbot htop : HorizontalSum L) ≠ ⊤ :=
  fun h ↦ nomatch h

/-- Partial order relation on `HorizontalSum L`, enumerated without overlapping wildcards. -/
def Le : HorizontalSum L → HorizontalSum L → Prop
  | bot, bot => True
  | bot, mid _ _ _ _ => True
  | bot, top => True
  | mid _ _ _ _, bot => False
  | mid i a _ _, mid j b _ _ => ∃ h : i = j, h ▸ a ≤ b
  | mid _ _ _ _, top => True
  | top, bot => False
  | top, mid _ _ _ _ => False
  | top, top => True

/-- Reflexivity of `HorizontalSum.Le`. -/
lemma le_refl (x : HorizontalSum L) : Le x x := by
  rcases x with _ | ⟨i, a, _, _⟩ | _ <;> first | exact trivial | exact ⟨rfl, _root_.le_refl a⟩

/-- Transitivity of `HorizontalSum.Le`. -/
lemma le_trans {x y z : HorizontalSum L} (hxy : Le x y) (hyz : Le y z) : Le x z := by
  rcases x with _ | ⟨i, a, _, _⟩ | _ <;> rcases y with _ | ⟨j, b, _, _⟩ | _ <;>
    rcases z with _ | ⟨k, c, _, _⟩ | _
  all_goals try exact trivial
  all_goals try exact False.elim hxy
  all_goals try exact False.elim hyz
  rcases hxy with ⟨rfl, hab⟩
  rcases hyz with ⟨rfl, hbc⟩
  exact ⟨rfl, _root_.le_trans hab hbc⟩

/-- Antisymmetry of `HorizontalSum.Le`. -/
lemma le_antisymm {x y : HorizontalSum L} (hxy : Le x y) (hyx : Le y x) : x = y := by
  rcases x with _ | ⟨i, a, ha₁, ha₂⟩ | _ <;> rcases y with _ | ⟨j, b, hb₁, hb₂⟩ | _
  all_goals try rfl
  all_goals try exact False.elim hxy
  all_goals try exact False.elim hyx
  rcases hxy with ⟨rfl, hab⟩
  rcases hyx with ⟨_, hba⟩
  have heq : a = b := _root_.le_antisymm hab hba
  subst heq
  rfl

/- Safe global instance: canonical partial order on `HorizontalSum L`. -/
/-- Partial order on `HorizontalSum L`. -/
instance instPartialOrder : PartialOrder (HorizontalSum L) where
  le := Le
  le_refl := le_refl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ := le_antisymm

/-- Definitional characterization of `≤` on `HorizontalSum L` via `HorizontalSum.Le`. -/
@[grind =]
lemma le_def {x y : HorizontalSum L} : x ≤ y ↔ Le x y := Iff.rfl

/-- Two interior elements of `HorizontalSum L` satisfy `mid i a ≤ mid j b` iff they belong to the
same summand (`i = j`) and `a ≤ b` under the cast. -/
@[simp, grind =]
lemma mid_le_mid_iff {i j : I} {a : L i} {b : L j} {ha₁ : a ≠ ⊥} {ha₂ : a ≠ ⊤} {hb₁ : b ≠ ⊥}
    {hb₂ : b ≠ ⊤} :
    (mid i a ha₁ ha₂ : HorizontalSum L) ≤ mid j b hb₁ hb₂ ↔ ∃ h : i = j, h ▸ a ≤ b :=
  Iff.rfl

/- Safe global instance: `bot` and `top` match `instBot` and `instTop` definitionally. -/
/-- Bounded order on `HorizontalSum L`. -/
instance instBoundedOrder : BoundedOrder (HorizontalSum L) where
  bot := bot
  bot_le x := by rcases x <;> exact trivial
  top := top
  le_top x := by rcases x <;> exact trivial

/-- Auxiliary underlying map sending $x \in L_i$ to `bot` if $x = \bot$, `top` if $x = \top$, and
`mid i x` otherwise. -/
noncomputable def inlAux (i : I) (x : L i) : HorizontalSum L :=
  @dite _ (x = ⊥) (Classical.propDecidable _) (fun _ ↦ bot) fun hbot ↦
    @dite _ (x = ⊤) (Classical.propDecidable _) (fun _ ↦ top) fun htop ↦
      mid i x hbot htop

/-- Definitional formula for `HorizontalSum.inlAux`. -/
lemma inlAux_def (i : I) (x : L i) :
    inlAux i x =
      @dite _ (x = ⊥) (Classical.propDecidable _) (fun _ ↦ bot) fun hbot ↦
        @dite _ (x = ⊤) (Classical.propDecidable _) (fun _ ↦ top) fun htop ↦
          mid i x hbot htop :=
  rfl

/-- `HorizontalSum.inlAux i` sends the bottom element of `L i` to `⊥`. -/
lemma inlAux_bot (i : I) : inlAux i (⊥ : L i) = ⊥ := by
  classical
  simp [inlAux]

/-- When `(⊤ : L i) ≠ ⊥`, `HorizontalSum.inlAux i` sends `⊤` to `⊤`. -/
lemma inlAux_top_of_ne_bot {i : I} (h : (⊤ : L i) ≠ ⊥) : inlAux i (⊤ : L i) = ⊤ := by
  classical
  simp [inlAux, h]

/-- On an interior element `x` of `L i` (`x ≠ ⊥` and `x ≠ ⊤`), `HorizontalSum.inlAux i x` equals
`HorizontalSum.mid i x`. -/
lemma inlAux_of_ne_bot_of_ne_top (i : I) {x : L i} (hbot : x ≠ ⊥) (htop : x ≠ ⊤) :
    inlAux i x = mid i x hbot htop := by
  classical
  simp [inlAux, hbot, htop]

/-- Canonical monotone map from the `i`-th summand `L i` into `HorizontalSum L`. -/
noncomputable def inl (i : I) : L i →o HorizontalSum L where
  toFun := inlAux i
  monotone' a b hab := by
    by_cases ha_bot : a = ⊥
    · rw [ha_bot, inlAux_bot]
      exact bot_le
    · have hb_bot : b ≠ ⊥ := fun hb ↦ ha_bot (le_bot_iff.mp (hb ▸ hab))
      by_cases hb_top : b = ⊤
      · have htop_bot : (⊤ : L i) ≠ ⊥ := hb_top ▸ hb_bot
        rw [hb_top, inlAux_top_of_ne_bot htop_bot]
        exact le_top
      · have ha_top : a ≠ ⊤ := fun ha ↦ hb_top (top_le_iff.mp (ha ▸ hab))
        rw [inlAux_of_ne_bot_of_ne_top i ha_bot ha_top, inlAux_of_ne_bot_of_ne_top i hb_bot hb_top]
        exact ⟨rfl, hab⟩

/-- Definitional evaluation of `HorizontalSum.inl` via `HorizontalSum.inlAux`. -/
lemma inl_def (i : I) (x : L i) : inl i x = inlAux i x := rfl

/-- `HorizontalSum.inl i` maps the bottom element of `L i` to `⊥`. -/
@[simp, grind =]
lemma inl_bot (i : I) : inl i (⊥ : L i) = ⊥ :=
  inlAux_bot i

/-- When `(⊤ : L i) ≠ ⊥`, `HorizontalSum.inl i` maps `⊤` to `⊤`. -/
lemma inl_top_of_ne_bot {i : I} (h : (⊤ : L i) ≠ ⊥) : inl i (⊤ : L i) = ⊤ :=
  inlAux_top_of_ne_bot h

/-- On a nontrivial summand `L i`, `HorizontalSum.inl i` maps `⊤` to `⊤`. -/
@[simp, grind =]
lemma inl_top (i : I) [Nontrivial (L i)] : inl i (⊤ : L i) = ⊤ :=
  inl_top_of_ne_bot top_ne_bot

/-- On an interior element `x` of `L i` (`x ≠ ⊥` and `x ≠ ⊤`), `HorizontalSum.inl i x` equals
`HorizontalSum.mid i x`. -/
@[simp, grind =]
lemma inl_of_ne_bot_of_ne_top (i : I) {x : L i} (hbot : x ≠ ⊥) (htop : x ≠ ⊤) :
    inl i x = mid i x hbot htop :=
  inlAux_of_ne_bot_of_ne_top i hbot htop

/-- An interior element `mid i a` lies below `inl i x` whenever `a ≤ x` in `L i`. -/
lemma mid_le_inl {i : I} {a x : L i} (ha₁ : a ≠ ⊥) (ha₂ : a ≠ ⊤) (hax : a ≤ x) :
    mid i a ha₁ ha₂ ≤ inl i x := by
  have hx_bot : x ≠ ⊥ := fun hx ↦ ha₁ (le_bot_iff.mp (hx ▸ hax))
  by_cases hx_top : x = ⊤
  · rw [hx_top, inl_top_of_ne_bot (hx_top ▸ hx_bot)]
    exact le_top
  · rw [inl_of_ne_bot_of_ne_top i hx_bot hx_top, mid_le_mid_iff]
    exact ⟨rfl, hax⟩

/-- `inl i x` lies below an interior element `mid i c` whenever `x ≤ c` in `L i`. -/
lemma inl_le_mid {i : I} {x c : L i} (hc₁ : c ≠ ⊥) (hc₂ : c ≠ ⊤) (hxc : x ≤ c) :
    inl i x ≤ mid i c hc₁ hc₂ := by
  have hx_top : x ≠ ⊤ := fun hx ↦ hc₂ (top_le_iff.mp (hx ▸ hxc))
  by_cases hx_bot : x = ⊥
  · rw [hx_bot, inl_bot]
    exact bot_le
  · rw [inl_of_ne_bot_of_ne_top i hx_bot hx_top, mid_le_mid_iff]
    exact ⟨rfl, hxc⟩

/-- Canonical order embedding of a nontrivial summand `L i` into `HorizontalSum L`. -/
noncomputable def inlOrderEmbedding (i : I) [Nontrivial (L i)] : L i ↪o HorizontalSum L :=
  OrderEmbedding.ofMapLEIff (inl i) fun {a b} ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ (inl i).monotone h⟩
    by_cases ha_bot : a = ⊥
    · rw [ha_bot]
      exact bot_le
    · by_cases hb_top : b = ⊤
      · rw [hb_top]
        exact le_top
      · by_cases ha_top : a = ⊤
        · rw [ha_top, inl_top] at h
          have hb : inl i b = ⊤ := top_le_iff.mp h
          by_cases hb_bot : b = ⊥
          · rw [hb_bot, inl_bot] at hb
            exact (top_ne_bot hb.symm).elim
          · rw [inl_of_ne_bot_of_ne_top i hb_bot hb_top] at hb
            cases hb
        · by_cases hb_bot : b = ⊥
          · rw [hb_bot, inl_bot, inl_of_ne_bot_of_ne_top i ha_bot ha_top] at h
            exact False.elim (le_def.mp h)
          · rw [inl_of_ne_bot_of_ne_top i ha_bot ha_top, inl_of_ne_bot_of_ne_top i hb_bot hb_top,
              mid_le_mid_iff] at h
            rcases h with ⟨_, hab⟩
            exact hab

/-- The underlying function of `HorizontalSum.inlOrderEmbedding i` equals `HorizontalSum.inl i`. -/
lemma inlOrderEmbedding_def (i : I) [Nontrivial (L i)] :
    (inlOrderEmbedding i : L i → HorizontalSum L) = inl i :=
  rfl

/-- Evaluation of `HorizontalSum.inlOrderEmbedding i` agrees with `HorizontalSum.inl i`. -/
@[simp, grind =]
lemma inlOrderEmbedding_apply (i : I) [Nontrivial (L i)] (x : L i) :
    inlOrderEmbedding i x = inl i x := rfl

end HorizontalSum

end HorizontalSumPartialOrder

section HorizontalSumLattice

namespace HorizontalSum

variable {I : Type*} {L : I → Type*} [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)]

/-- Join operation on `HorizontalSum L`, enumerated with non-overlapping constructor arms. -/
noncomputable def sup : HorizontalSum L → HorizontalSum L → HorizontalSum L
  | bot, bot => bot
  | bot, mid j b hb₁ hb₂ => mid j b hb₁ hb₂
  | bot, top => top
  | mid i a ha₁ ha₂, bot => mid i a ha₁ ha₂
  | mid i a _ _, mid j b _ _ =>
    @dite _ (i = j) (Classical.propDecidable _) (fun h ↦ inl j ((h ▸ a) ⊔ b)) (fun _ ↦ top)
  | mid _ _ _ _, top => top
  | top, bot => top
  | top, mid _ _ _ _ => top
  | top, top => top

/-- Meet operation on `HorizontalSum L`, enumerated with non-overlapping constructor arms. -/
noncomputable def inf : HorizontalSum L → HorizontalSum L → HorizontalSum L
  | bot, bot => bot
  | bot, mid _ _ _ _ => bot
  | bot, top => bot
  | mid _ _ _ _, bot => bot
  | mid i a _ _, mid j b _ _ =>
    @dite _ (i = j) (Classical.propDecidable _) (fun h ↦ inl j ((h ▸ a) ⊓ b)) (fun _ ↦ bot)
  | mid i a ha₁ ha₂, top => mid i a ha₁ ha₂
  | top, bot => bot
  | top, mid j b hb₁ hb₂ => mid j b hb₁ hb₂
  | top, top => top

private lemma sup_comm_aux (x y : HorizontalSum L) : sup x y = sup y x := by
  classical
  rcases x with _ | ⟨i, a, ha₁, ha₂⟩ | _ <;> rcases y with _ | ⟨j, b, hb₁, hb₂⟩ | _
  all_goals try rfl
  by_cases h : i = j
  · subst h
    simp only [sup, dite_true, sup_comm]
  · have hji : j ≠ i := Ne.symm h
    simp only [sup, h, hji, dite_false]

private lemma inf_comm_aux (x y : HorizontalSum L) : inf x y = inf y x := by
  classical
  rcases x with _ | ⟨i, a, ha₁, ha₂⟩ | _ <;> rcases y with _ | ⟨j, b, hb₁, hb₂⟩ | _
  all_goals try rfl
  by_cases h : i = j
  · subst h
    simp only [inf, dite_true, inf_comm]
  · have hji : j ≠ i := Ne.symm h
    simp only [inf, h, hji, dite_false]

private lemma le_sup_left_aux (x y : HorizontalSum L) : x ≤ sup x y := by
  classical
  rcases x with _ | ⟨i, a, ha₁, ha₂⟩ | _ <;> rcases y with _ | ⟨j, b, hb₁, hb₂⟩ | _
  all_goals try exact bot_le
  all_goals try exact le_top
  all_goals try exact le_rfl
  by_cases h : i = j
  · subst h
    simp only [sup, dite_true]
    exact mid_le_inl ha₁ ha₂ le_sup_left
  · simp only [sup, h, dite_false]
    exact le_top

private lemma inf_le_left_aux (x y : HorizontalSum L) : inf x y ≤ x := by
  classical
  rcases x with _ | ⟨i, a, ha₁, ha₂⟩ | _ <;> rcases y with _ | ⟨j, b, hb₁, hb₂⟩ | _
  all_goals try exact bot_le
  all_goals try exact le_top
  all_goals try exact le_rfl
  by_cases h : i = j
  · subst h
    simp only [inf, dite_true]
    exact inl_le_mid ha₁ ha₂ inf_le_left
  · simp only [inf, h, dite_false]
    exact bot_le

/- Safe global instance: canonical `Lattice` structure on `HorizontalSum L`. -/
/-- Bounded lattice structure on `HorizontalSum L`. -/
noncomputable instance instLattice : Lattice (HorizontalSum L) where
  sup := sup
  le_sup_left x y := by exact le_sup_left_aux x y
  le_sup_right x y := by exact sup_comm_aux x y ▸ le_sup_left_aux y x
  sup_le x y z hx hy := by
    classical
    rcases x with _ | ⟨i, a, ha₁, ha₂⟩ | _ <;> rcases y with _ | ⟨j, b, hb₁, hb₂⟩ | _ <;>
      rcases z with _ | ⟨k, c, hc₁, hc₂⟩ | _
    all_goals try exact le_top
    all_goals try exact hx
    all_goals try exact hy
    all_goals try exact False.elim hx
    rcases hx with ⟨rfl, hac⟩
    rcases hy with ⟨rfl, hbc⟩
    simp only [sup, dite_true]
    exact inl_le_mid hc₁ hc₂ (sup_le hac hbc)
  inf := inf
  inf_le_left x y := by exact inf_le_left_aux x y
  inf_le_right x y := by exact inf_comm_aux x y ▸ inf_le_left_aux y x
  le_inf x y z hx hy := by
    classical
    rcases x with _ | ⟨k, c, hc₁, hc₂⟩ | _ <;> rcases y with _ | ⟨i, a, ha₁, ha₂⟩ | _ <;>
      rcases z with _ | ⟨j, b, hb₁, hb₂⟩ | _
    all_goals try exact bot_le
    all_goals try exact hx
    all_goals try exact hy
    all_goals try exact False.elim hx
    rcases hx with ⟨rfl, hca⟩
    rcases hy with ⟨rfl, hcb⟩
    simp only [inf, dite_true]
    exact mid_le_inl hc₁ hc₂ (le_inf hca hcb)

/-- Definitional equation for the join `⊔` on `HorizontalSum L` via `HorizontalSum.sup`. -/
lemma sup_def (x y : HorizontalSum L) : x ⊔ y = sup x y := rfl

/-- Definitional equation for the meet `⊓` on `HorizontalSum L` via `HorizontalSum.inf`. -/
lemma inf_def (x y : HorizontalSum L) : x ⊓ y = inf x y := rfl

private lemma inl_cases (i : I) (x : L i) (P : L i → HorizontalSum L → Prop)
    (hbot : P ⊥ ⊥) (htop : (⊤ : L i) ≠ ⊥ → P ⊤ ⊤)
    (hmid : ∀ (hb : x ≠ ⊥) (ht : x ≠ ⊤), P x (mid i x hb ht)) :
    P x (inl i x) := by
  by_cases hx_bot : x = ⊥
  · subst hx_bot
    rw [inl_bot]
    exact hbot
  · by_cases hx_top : x = ⊤
    · have htb : (⊤ : L i) ≠ ⊥ := hx_top ▸ hx_bot
      subst hx_top
      rw [inl_top_of_ne_bot htb]
      exact htop htb
    · rw [inl_of_ne_bot_of_ne_top i hx_bot hx_top]
      exact hmid hx_bot hx_top

/-- The canonical map `HorizontalSum.inl i` preserves binary joins inside the `i`-th summand. -/
@[simp, grind =]
theorem inl_sup_inl_same (i : I) (x y : L i) : inl i x ⊔ inl i y = inl i (x ⊔ y) := by
  classical
  refine inl_cases i x (fun a u ↦ u ⊔ inl i y = inl i (a ⊔ y)) (by simp)
    (fun htb ↦ by simp [inl_top_of_ne_bot htb]) fun hxb hxt ↦ ?_
  refine inl_cases i y (fun b v ↦ mid i x hxb hxt ⊔ v = inl i (x ⊔ b)) (by simp [hxb, hxt])
    (fun htb ↦ by simp [inl_top_of_ne_bot htb]) fun _ _ ↦ ?_
  simp [sup_def, sup]

/-- The canonical map `HorizontalSum.inl i` preserves binary meets inside the `i`-th summand. -/
@[simp, grind =]
theorem inl_inf_inl_same (i : I) (x y : L i) : inl i x ⊓ inl i y = inl i (x ⊓ y) := by
  classical
  refine inl_cases i x (fun a u ↦ u ⊓ inl i y = inl i (a ⊓ y)) (by simp)
    (fun _ ↦ by simp) fun hxb hxt ↦ ?_
  refine inl_cases i y (fun b v ↦ mid i x hxb hxt ⊓ v = inl i (x ⊓ b)) (by simp)
    (fun _ ↦ by simp [hxb, hxt]) fun _ _ ↦ ?_
  simp [inf_def, inf]

/-- Interior elements from distinct summands join to `⊤` in `HorizontalSum L`. -/
@[simp, grind =]
theorem mid_sup_mid_of_ne {i j : I} (hij : i ≠ j) (a : L i) (ha₁ : a ≠ ⊥) (ha₂ : a ≠ ⊤)
    (b : L j) (hb₁ : b ≠ ⊥) (hb₂ : b ≠ ⊤) :
    (mid i a ha₁ ha₂ : HorizontalSum L) ⊔ mid j b hb₁ hb₂ = ⊤ := by
  classical
  simp [sup_def, sup, hij]

/-- Interior elements from distinct summands meet to `⊥` in `HorizontalSum L`. -/
@[simp, grind =]
theorem mid_inf_mid_of_ne {i j : I} (hij : i ≠ j) (a : L i) (ha₁ : a ≠ ⊥) (ha₂ : a ≠ ⊤)
    (b : L j) (hb₁ : b ≠ ⊥) (hb₂ : b ≠ ⊤) :
    (mid i a ha₁ ha₂ : HorizontalSum L) ⊓ mid j b hb₁ hb₂ = ⊥ := by
  classical
  simp [inf_def, inf, hij]

/-- Non-vacuity witness: on a `Bool`-indexed family of nontrivial four-element Boolean lattices
`Bool × Bool`, `HorizontalSum` admits distinct interior elements in distinct summands that are
incomparable, join to `⊤`, and meet to `⊥`, while `inlOrderEmbedding` embeds each summand. -/
theorem exists_nontrivial_interior_sup_top_inf_bot :
    ∃ (I : Type) (_ : Nontrivial I) (L : I → Type) (_ : ∀ i, Lattice (L i))
      (_ : ∀ i, BoundedOrder (L i)) (_ : ∀ i, Nontrivial (L i))
      (i j : I) (_ : i ≠ j) (u v : HorizontalSum L),
      u ≠ ⊥ ∧ u ≠ ⊤ ∧ v ≠ ⊥ ∧ v ≠ ⊤ ∧ ¬ u ≤ v ∧ ¬ v ≤ u ∧
        u ⊔ v = ⊤ ∧ u ⊓ v = ⊥ ∧
        Function.Injective (inlOrderEmbedding (L := L) i) := by
  have hnt : Nontrivial (Bool × Bool) := ⟨⟨(false, false), (true, true), by decide⟩⟩
  refine ⟨Bool, inferInstance, fun _ ↦ Bool × Bool,
    inferInstance, inferInstance, fun _ ↦ hnt,
    false, true, Bool.false_ne_true,
    mid false (true, false) (by decide) (by decide),
    mid true (false, true) (by decide) (by decide),
    mid_ne_bot _ _ _ _, mid_ne_top _ _ _ _, mid_ne_bot _ _ _ _, mid_ne_top _ _ _ _, ?_, ?_,
    mid_sup_mid_of_ne Bool.false_ne_true _ _ _ _ _ _,
    mid_inf_mid_of_ne Bool.false_ne_true _ _ _ _ _ _,
    (inlOrderEmbedding false).injective⟩
  · rintro ⟨h, _⟩
    exact Bool.false_ne_true h
  · rintro ⟨h, _⟩
    exact Bool.false_ne_true h.symm

end HorizontalSum

end HorizontalSumLattice
