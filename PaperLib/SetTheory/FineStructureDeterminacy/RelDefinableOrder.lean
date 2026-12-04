module

public import PaperLib.SetTheory.FineStructureDeterminacy.RelDefinableCode

/-!
# Canonical Well-Ordering of Relativized Definable Powersets

Building on the 6-tag cylindric coding in `RelDefinableCode.lean`, this module constructs a
canonical end-extending strict well-ordering `ZFSet.nextWellOrder a t Wt` on
`ZFSet.relDefinablePowerset (a : ZFClass) t` from any strict well-ordering `Wt` on a transitive
set `t`:

1. `IsStrictWellOrderOn`, `TermLT0`, `OptRel`, `CodeLex`, `isStrictWellOrderOn_endExtend`.
2. `pairDom`, `wCodeBase`, `wCodeStep`, `wCodeLevel`, `wCodeSeq`, `wCodeAll`, and
   `isStrictWellOrderOn_wCodeAll`.
3. `CodeDefines`, `IsLeastCode`, `exists_unique_isLeastCode`, `nextWellOrder`, and
   `isStrictWellOrderOn_nextWellOrder`.

## Main declarations
* `ZFSet.IsStrictWellOrderOn`, `ZFSet.TermLT0`, `ZFSet.OptRel`, `ZFSet.CodeLex`,
  `ZFSet.isStrictWellOrderOn_endExtend`.
* `ZFSet.pairDom`, `ZFSet.wCodeBase`, `ZFSet.wCodeStep`, `ZFSet.wCodeLevel`, `ZFSet.wCodeSeq`,
  `ZFSet.wCodeAll`, `ZFSet.isStrictWellOrderOn_wCodeLevel`, `ZFSet.isStrictWellOrderOn_wCodeAll`.
* `ZFSet.CodeDefines`, `ZFSet.IsLeastCode`, `ZFSet.exists_unique_isLeastCode`,
  `ZFSet.nextWellOrder`, `ZFSet.isStrictWellOrderOn_nextWellOrder`, `ZFSet.nextWellOrder_endExtend`.
-/

@[expose] public section

namespace ZFSet

universe u

/-! ### Strict well-orders on `ZFSet` and generic lexicographic / end-extension lemmas -/

/-- `W` is a strict well-order on `s` (`W ⊆ s × s`, irreflexive, transitive, total,
well-founded). -/
def IsStrictWellOrderOn (W s : ZFSet.{u}) : Prop :=
  IsRelOn W s ∧
  (∀ x ∈ s, pair x x ∉ W) ∧
  (∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, pair x y ∈ W → pair y z ∈ W → pair x z ∈ W) ∧
  (∀ x ∈ s, ∀ y ∈ s, x = y ∨ pair x y ∈ W ∨ pair y x ∈ W) ∧
  WellFounded (fun x y : {z // z ∈ s} ↦ pair x.1 y.1 ∈ W)

/-- Strict well-order on `insert ∅ (termsSet t)` induced by `Wt` on `t`. -/
def TermLT0 (t Wt u1 u2 : ZFSet.{u}) : Prop :=
  (u1 = ∅ ∧ u2 ∈ termsSet t) ∨
  (∃ i1 ∈ (ZFSet.omega : ZFSet.{u}), ∃ i2 ∈ (ZFSet.omega : ZFSet.{u}),
    u1 = pair (zfNat.{u} 0) i1 ∧ u2 = pair (zfNat.{u} 0) i2 ∧ i1 ∈ i2) ∨
  (∃ i1 ∈ (ZFSet.omega : ZFSet.{u}), ∃ p2 ∈ t,
    u1 = pair (zfNat.{u} 0) i1 ∧ u2 = pair (zfNat.{u} 1) p2) ∨
  (∃ p1 ∈ t, ∃ p2 ∈ t,
    u1 = pair (zfNat.{u} 1) p1 ∧ u2 = pair (zfNat.{u} 1) p2 ∧ pair p1 p2 ∈ Wt)

/-- Option-extension of a relation `W` on `s` adding `∅` as bottom element (`∅ ∉ s`). -/
def OptRel (s W x y : ZFSet.{u}) : Prop :=
  (x = ∅ ∧ y ∈ s) ∨ (x ∈ s ∧ y ∈ s ∧ pair x y ∈ W)

/-- Four-component lexicographic order on quadruples `(t1, n1, a1, b1)` and `(t2, n2, a2, b2)` using
`∈` on the first two components (`ω`) and `r` on the last two components. -/
def CodeLex (r : ZFSet.{u} → ZFSet.{u} → Prop) (c1 c2 : ZFSet.{u}) : Prop :=
  ∃ t1 n1 a1 b1 t2 n2 a2 b2 : ZFSet.{u},
    c1 = quad t1 n1 a1 b1 ∧ c2 = quad t2 n2 a2 b2 ∧
    (t1 ∈ t2 ∨ (t1 = t2 ∧
      (n1 ∈ n2 ∨ (n1 = n2 ∧
        (r a1 a2 ∨ (a1 = a2 ∧ r b1 b2))))))

private lemma wellFounded_lexPair {α β : Type*} {ra : α → α → Prop} {rb : β → β → Prop}
    (ha : WellFounded ra) (hb : WellFounded rb) :
    WellFounded (Prod.Lex ra rb) :=
  WellFounded.prod_lex ha hb

private lemma wellFounded_termLT0 {t Wt : ZFSet.{u}} (hW : IsStrictWellOrderOn Wt t) :
    WellFounded (fun x y : {z // z ∈ insert (∅ : ZFSet.{u}) (termsSet t)} ↦
      TermLT0 t Wt x.1 y.1) := by
  let f : {z // z ∈ insert (∅ : ZFSet.{u}) (termsSet t)} →
      Fin 3 × (ℕ ⊕ {z // z ∈ t}) := fun x ↦ by
    classical
    exact
      if h : ∃ k : ℕ, x.1 = pair (zfNat.{u} 0) (zfNat.{u} k) then
        (1, Sum.inl (Classical.choose h))
      else if h' : ∃ p : {z // z ∈ t}, x.1 = pair (zfNat.{u} 1) p.1 then
        (2, Sum.inr (Classical.choose h'))
      else
        (0, Sum.inl 0)
  let r2 : (ℕ ⊕ {z // z ∈ t}) → (ℕ ⊕ {z // z ∈ t}) → Prop
    | Sum.inl i, Sum.inl j => i < j
    | Sum.inr p, Sum.inr q => pair p.1 q.1 ∈ Wt
    | _, _ => False
  have hr2 : WellFounded r2 := by
    refine WellFounded.intro fun z ↦ ?_
    cases z with
    | inl n =>
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        refine Acc.intro _ fun y hy ↦ ?_
        cases y with
        | inl m => exact ih m hy
        | inr _ => exact False.elim hy
    | inr p =>
      induction p using hW.2.2.2.2.induction with
      | h p ih =>
        refine Acc.intro _ fun y hy ↦ ?_
        cases y with
        | inl _ => exact False.elim hy
        | inr q => exact ih q hy
  have hwf : WellFounded (Prod.Lex (· < · : Fin 3 → Fin 3 → Prop) r2) :=
    wellFounded_lexPair (wellFounded_lt (α := Fin 3)) hr2
  refine Subrelation.wf (r := InvImage (Prod.Lex (· < · : Fin 3 → Fin 3 → Prop) r2) f) ?_
    (InvImage.wf f hwf)
  intro x y hxy
  have hf0 : ∀ z : {z // z ∈ insert (∅ : ZFSet.{u}) (termsSet t)},
      z.1 = ∅ → f z = (0, Sum.inl 0) := by
    intro z hz
    have h1 : ¬ ∃ k : ℕ, z.1 = pair (zfNat.{u} 0) (zfNat.{u} k) := by
      rintro ⟨k, hk⟩; exact pair_ne_empty _ _ (hk.symm.trans hz)
    have h2 : ¬ ∃ p : {z // z ∈ t}, z.1 = pair (zfNat.{u} 1) p.1 := by
      rintro ⟨p, hp⟩; exact pair_ne_empty _ _ (hp.symm.trans hz)
    simp only [f, h1, h2, ↓reduceDIte]
  have hf1 : ∀ (z : {z // z ∈ insert (∅ : ZFSet.{u}) (termsSet t)}) (k : ℕ),
      z.1 = pair (zfNat.{u} 0) (zfNat.{u} k) → f z = (1, Sum.inl k) := by
    intro z k hz
    have h1 : ∃ k' : ℕ, z.1 = pair (zfNat.{u} 0) (zfNat.{u} k') := ⟨k, hz⟩
    have hc : Classical.choose h1 = k :=
      zfNat_injective (pair_inj.mp ((Classical.choose_spec h1).symm.trans hz)).2
    simp only [f, h1, ↓reduceDIte, hc]
  have hf2 : ∀ (z : {z // z ∈ insert (∅ : ZFSet.{u}) (termsSet t)}) (p : {z // z ∈ t}),
      z.1 = pair (zfNat.{u} 1) p.1 → f z = (2, Sum.inr p) := by
    intro z p hz
    have h1 : ¬ ∃ k' : ℕ, z.1 = pair (zfNat.{u} 0) (zfNat.{u} k') := by
      rintro ⟨k', hk'⟩
      exact Nat.one_ne_zero (zfNat_injective (pair_inj.mp (hz.symm.trans hk')).1)
    have h2 : ∃ q : {z // z ∈ t}, z.1 = pair (zfNat.{u} 1) q.1 := ⟨p, hz⟩
    have hc : Classical.choose h2 = p :=
      Subtype.ext (pair_inj.mp ((Classical.choose_spec h2).symm.trans hz)).2
    simp only [f, h1, h2, ↓reduceDIte, hc]
  change Prod.Lex (· < · : Fin 3 → Fin 3 → Prop) r2 (f x) (f y)
  rcases hxy with ⟨hx0, hy⟩ | ⟨i1, hi1, i2, hi2, hx, hy, hij⟩ |
    ⟨i1, hi1, p2, hp2, hx, hy⟩ | ⟨p1, hp1, p2, hp2, hx, hy, hW12⟩
  · rw [hf0 x hx0]
    rcases mem_termsSet_iff.mp hy with ⟨k, hyk⟩ | ⟨p, hp, hyp⟩
    · rw [hf1 y k hyk]; exact Prod.Lex.left _ _ (by decide)
    · rw [hf2 y ⟨p, hp⟩ hyp]; exact Prod.Lex.left _ _ (by decide)
  · obtain ⟨k1, rfl⟩ := mem_omega_iff_exists_zfNat.mp hi1
    obtain ⟨k2, rfl⟩ := mem_omega_iff_exists_zfNat.mp hi2
    rw [hf1 x k1 hx, hf1 y k2 hy]
    exact Prod.Lex.right _ (zfNat_mem_zfNat_iff.mp hij)
  · obtain ⟨k1, rfl⟩ := mem_omega_iff_exists_zfNat.mp hi1
    rw [hf1 x k1 hx, hf2 y ⟨p2, hp2⟩ hy]
    exact Prod.Lex.left _ _ (by decide)
  · rw [hf2 x ⟨p1, hp1⟩ hx, hf2 y ⟨p2, hp2⟩ hy]
    exact Prod.Lex.right _ hW12

private lemma wellFounded_optRel {s W : ZFSet.{u}} (hW : IsStrictWellOrderOn W s)
    (hem : ∅ ∉ s) :
    WellFounded (fun x y : {z // z ∈ insert (∅ : ZFSet.{u}) s} ↦ OptRel s W x.1 y.1) := by
  let f : {z // z ∈ insert (∅ : ZFSet.{u}) s} → Bool × Option {z // z ∈ s} := fun x ↦ by
    classical
    exact if h : x.1 ∈ s then (true, some ⟨x.1, h⟩) else (false, none)
  let ro : Option {z // z ∈ s} → Option {z // z ∈ s} → Prop
    | some p, some q => pair p.1 q.1 ∈ W
    | _, _ => False
  have hro : WellFounded ro := by
    refine WellFounded.intro fun z ↦ ?_
    cases z with
    | none => exact Acc.intro _ fun y hy ↦ by cases y <;> exact False.elim hy
    | some p =>
      induction p using hW.2.2.2.2.induction with
      | h p ih =>
        refine Acc.intro _ fun y hy ↦ ?_
        cases y with
        | none => exact False.elim hy
        | some q => exact ih q hy
  have hwf : WellFounded (Prod.Lex (· < · : Bool → Bool → Prop) ro) :=
    wellFounded_lexPair (wellFounded_lt (α := Bool)) hro
  refine Subrelation.wf (r := InvImage (Prod.Lex (· < · : Bool → Bool → Prop) ro) f) ?_
    (InvImage.wf f hwf)
  intro x y hxy
  rcases hxy with ⟨hx0, hy⟩ | ⟨hx, hy, hWxy⟩
  · have hxn : x.1 ∉ s := by rw [hx0]; exact hem
    simp only [InvImage, f, hxn, hy, ↓reduceDIte]
    exact Prod.Lex.left _ _ (by decide)
  · simp only [InvImage, f, hx, hy, ↓reduceDIte]
    exact Prod.Lex.right _ hWxy

private lemma isStrictWellOrderOn_codeLex {C S : ZFSet.{u}} {r : ZFSet.{u} → ZFSet.{u} → Prop}
    (hshape : ∀ c ∈ C, ∃ t n : ℕ, ∃ a b : ZFSet.{u},
      a ∈ S ∧ b ∈ S ∧ c = quad (zfNat.{u} t) (zfNat.{u} n) a b)
    (hirr : ∀ a ∈ S, ¬ r a a)
    (htrans : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, r a b → r b c → r a c)
    (htot : ∀ a ∈ S, ∀ b ∈ S, a = b ∨ r a b ∨ r b a)
    (hwf : WellFounded (fun a b : {z // z ∈ S} ↦ r a.1 b.1)) :
    IsStrictWellOrderOn ((prod C C).sep fun p ↦ ∃ c1 c2, p = pair c1 c2 ∧ CodeLex r c1 c2) C := by
  let W := (prod C C).sep fun p ↦ ∃ c1 c2, p = pair c1 c2 ∧ CodeLex r c1 c2
  have hmemW : ∀ {c1 c2}, c1 ∈ C → c2 ∈ C → (pair c1 c2 ∈ W ↔ CodeLex r c1 c2) := by
    intro c1 c2 h1 h2
    simp only [W, mem_sep, pair_mem_prod, h1, h2, true_and]
    constructor
    · rintro ⟨a, b, hp, hl⟩
      obtain ⟨rfl, rfl⟩ := pair_inj.mp hp; exact hl
    · intro hl; exact ⟨c1, c2, rfl, hl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact mem_prod.mp (mem_sep.mp hp).1
  · intro x hx hxx
    obtain ⟨t1, n1, a1, b1, ha1, hb1, hxEq⟩ := hshape x hx
    obtain ⟨t1', n1', a1', b1', t2', n2', a2', b2', h1, h2, hlex⟩ := (hmemW hx hx).mp hxx
    obtain ⟨rfl, rfl, rfl, rfl⟩ := quad_inj.mp (hxEq.symm.trans h1)
    obtain ⟨rfl, rfl, rfl, rfl⟩ := quad_inj.mp (hxEq.symm.trans h2)
    rcases hlex with ht | ⟨_, hn | ⟨_, ha | ⟨_, hb⟩⟩⟩
    · exact mem_irrefl _ ht
    · exact mem_irrefl _ hn
    · exact hirr a1 ha1 ha
    · exact hirr b1 hb1 hb
  · intro x hx y hy z hz hxy hyz
    obtain ⟨tx, nx, ax, bx, hax, hbx, hxEq⟩ := hshape x hx
    obtain ⟨ty, ny, ay, by_, hay, hby, hyEq⟩ := hshape y hy
    obtain ⟨tz, nz, az, bz, haz, hbz, hzEq⟩ := hshape z hz
    obtain ⟨_, _, _, _, _, _, _, _, h1, h2, hl1⟩ := (hmemW hx hy).mp hxy
    obtain ⟨rfl, rfl, rfl, rfl⟩ := quad_inj.mp (hxEq.symm.trans h1)
    obtain ⟨rfl, rfl, rfl, rfl⟩ := quad_inj.mp (hyEq.symm.trans h2)
    obtain ⟨_, _, _, _, _, _, _, _, h3, h4, hl2⟩ := (hmemW hy hz).mp hyz
    obtain ⟨rfl, rfl, rfl, rfl⟩ := quad_inj.mp (hyEq.symm.trans h3)
    obtain ⟨rfl, rfl, rfl, rfl⟩ := quad_inj.mp (hzEq.symm.trans h4)
    refine (hmemW hx hz).mpr ⟨_, _, _, _, _, _, _, _, hxEq, hzEq, ?_⟩
    rcases hl1 with htxy | ⟨htxy, hl1⟩
    · rcases hl2 with htyz | ⟨htyz, _⟩
      · exact Or.inl (zfNat_mem_zfNat_iff.mpr
          ((zfNat_mem_zfNat_iff.mp htxy).trans (zfNat_mem_zfNat_iff.mp htyz)))
      · exact Or.inl (htyz ▸ htxy)
    · rw [htxy]
      rcases hl2 with htyz | ⟨htyz, hl2⟩
      · exact Or.inl htyz
      · refine Or.inr ⟨htyz, ?_⟩
        rcases hl1 with hnxy | ⟨hnxy, hl1⟩
        · rcases hl2 with hnyz | ⟨hnyz, _⟩
          · exact Or.inl (zfNat_mem_zfNat_iff.mpr
              ((zfNat_mem_zfNat_iff.mp hnxy).trans (zfNat_mem_zfNat_iff.mp hnyz)))
          · exact Or.inl (hnyz ▸ hnxy)
        · rw [hnxy]
          rcases hl2 with hnyz | ⟨hnyz, hl2⟩
          · exact Or.inl hnyz
          · refine Or.inr ⟨hnyz, ?_⟩
            rcases hl1 with haxy | ⟨haxy, hbxy⟩
            · rcases hl2 with hayz | ⟨hayz, _⟩
              · exact Or.inl (htrans ax hax ay hay az haz haxy hayz)
              · exact Or.inl (hayz ▸ haxy)
            · rw [haxy]
              rcases hl2 with hayz | ⟨hayz, hbyz⟩
              · exact Or.inl hayz
              · exact Or.inr ⟨hayz, htrans bx hbx by_ hby bz hbz hbxy hbyz⟩
  · intro x hx y hy
    obtain ⟨tx, nx, ax, bx, hax, hbx, hxEq⟩ := hshape x hx
    obtain ⟨ty, ny, ay, by_, hay, hby, hyEq⟩ := hshape y hy
    rcases lt_trichotomy tx ty with hlt | rfl | hgt
    · exact Or.inr (Or.inl ((hmemW hx hy).mpr
        ⟨_, _, _, _, _, _, _, _, hxEq, hyEq, Or.inl (zfNat_mem_zfNat_iff.mpr hlt)⟩))
    · rcases lt_trichotomy nx ny with hlt | rfl | hgt
      · exact Or.inr (Or.inl ((hmemW hx hy).mpr
          ⟨_, _, _, _, _, _, _, _, hxEq, hyEq, Or.inr ⟨rfl, Or.inl (zfNat_mem_zfNat_iff.mpr hlt)⟩⟩))
      · rcases htot ax hax ay hay with rfl | hab | hba
        · rcases htot bx hbx by_ hby with rfl | hbb | hbb'
          · exact Or.inl (hxEq.trans hyEq.symm)
          · exact Or.inr (Or.inl ((hmemW hx hy).mpr
              ⟨_, _, _, _, _, _, _, _, hxEq, hyEq, Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, hbb⟩⟩⟩⟩))
          · exact Or.inr (Or.inr ((hmemW hy hx).mpr
              ⟨_, _, _, _, _, _, _, _, hyEq, hxEq, Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, hbb'⟩⟩⟩⟩))
        · exact Or.inr (Or.inl ((hmemW hx hy).mpr
            ⟨_, _, _, _, _, _, _, _, hxEq, hyEq, Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl hab⟩⟩⟩))
        · exact Or.inr (Or.inr ((hmemW hy hx).mpr
            ⟨_, _, _, _, _, _, _, _, hyEq, hxEq, Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl hba⟩⟩⟩))
      · exact Or.inr (Or.inr ((hmemW hy hx).mpr
          ⟨_, _, _, _, _, _, _, _, hyEq, hxEq, Or.inr ⟨rfl, Or.inl (zfNat_mem_zfNat_iff.mpr hgt)⟩⟩))
    · exact Or.inr (Or.inr ((hmemW hy hx).mpr
        ⟨_, _, _, _, _, _, _, _, hyEq, hxEq, Or.inl (zfNat_mem_zfNat_iff.mpr hgt)⟩))
  · have hshape' : ∀ c : {z // z ∈ C},
        ∃ q : ℕ × ℕ × {z // z ∈ S} × {z // z ∈ S},
          c.1 = quad (zfNat.{u} q.1) (zfNat.{u} q.2.1) q.2.2.1.1 q.2.2.2.1 := by
      intro c
      obtain ⟨t, n, a, b, ha, hb, hq⟩ := hshape c.1 c.2
      exact ⟨(t, n, ⟨a, ha⟩, ⟨b, hb⟩), hq⟩
    let f : {z // z ∈ C} → ℕ × ℕ × {z // z ∈ S} × {z // z ∈ S} := fun c ↦
      Classical.choose (hshape' c)
    have hf_spec : ∀ c, c.1 =
        quad (zfNat.{u} (f c).1) (zfNat.{u} (f c).2.1) (f c).2.2.1.1 (f c).2.2.2.1 :=
      fun c ↦ Classical.choose_spec (hshape' c)
    let rS : {z // z ∈ S} → {z // z ∈ S} → Prop := fun a b ↦ r a.1 b.1
    let rAll := Prod.Lex (· < · : ℕ → ℕ → Prop)
      (Prod.Lex (· < · : ℕ → ℕ → Prop) (Prod.Lex rS rS))
    have hwfAll : WellFounded rAll :=
      wellFounded_lexPair (wellFounded_lt (α := ℕ))
        (wellFounded_lexPair (wellFounded_lt (α := ℕ)) (wellFounded_lexPair hwf hwf))
    refine Subrelation.wf (r := InvImage rAll f) ?_ (InvImage.wf f hwfAll)
    intro x y hxy
    have hcl := (hmemW x.2 y.2).mp hxy
    obtain ⟨t1, n1, a1, b1, t2, n2, a2, b2, h1, h2, hl⟩ := hcl
    have hxEq := hf_spec x
    have hyEq := hf_spec y
    change rAll (f x) (f y)
    rcases hfx : f x with ⟨tx, nx, ax, bx⟩
    rcases hfy : f y with ⟨ty, ny, ay, by_⟩
    rw [hfx] at hxEq
    rw [hfy] at hyEq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := quad_inj.mp (hxEq.symm.trans h1)
    obtain ⟨rfl, rfl, rfl, rfl⟩ := quad_inj.mp (hyEq.symm.trans h2)
    rcases hl with ht | ⟨ht, hn | ⟨hn, ha | ⟨ha, hb⟩⟩⟩
    · exact Prod.Lex.left _ _ (zfNat_mem_zfNat_iff.mp ht)
    · obtain rfl := zfNat_injective ht
      exact Prod.Lex.right _ (Prod.Lex.left _ _ (zfNat_mem_zfNat_iff.mp hn))
    · obtain rfl := zfNat_injective ht
      obtain rfl := zfNat_injective hn
      exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ ha))
    · obtain rfl := zfNat_injective ht
      obtain rfl := zfNat_injective hn
      have ha' : ax = ay := Subtype.ext ha
      subst ha'
      exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ hb))

/-- End-extending a strict well-order `W` on `s` by a strict well-order `Wnew` on `s' \ s` yields
a strict well-order on `s'`. -/
lemma isStrictWellOrderOn_endExtend {s s' W Wnew : ZFSet.{u}}
    (_hsub : s ⊆ s')
    (hW : IsStrictWellOrderOn W s)
    (hWnew : IsStrictWellOrderOn Wnew (s' \ s)) :
    IsStrictWellOrderOn
      ((prod s' s').sep fun p ↦ ∃ x y, p = pair x y ∧
        ((x ∈ s ∧ y ∈ s ∧ pair x y ∈ W) ∨
         (x ∈ s ∧ y ∉ s) ∨
         (x ∉ s ∧ y ∉ s ∧ pair x y ∈ Wnew))) s' := by
  let U := (prod s' s').sep fun p ↦ ∃ x y, p = pair x y ∧
    ((x ∈ s ∧ y ∈ s ∧ pair x y ∈ W) ∨
     (x ∈ s ∧ y ∉ s) ∨
     (x ∉ s ∧ y ∉ s ∧ pair x y ∈ Wnew))
  have hmemU : ∀ {x y}, x ∈ s' → y ∈ s' →
      (pair x y ∈ U ↔
        (x ∈ s ∧ y ∈ s ∧ pair x y ∈ W) ∨
        (x ∈ s ∧ y ∉ s) ∨
        (x ∉ s ∧ y ∉ s ∧ pair x y ∈ Wnew)) := by
    intro x y hx hy
    simp only [U, mem_sep, pair_mem_prod, hx, hy, true_and]
    constructor
    · rintro ⟨a, b, hp, h⟩; obtain ⟨rfl, rfl⟩ := pair_inj.mp hp; exact h
    · intro h; exact ⟨x, y, rfl, h⟩
  refine ⟨fun p hp ↦ mem_prod.mp (mem_sep.mp hp).1, ?_, ?_, ?_, ?_⟩
  · intro x hx hxx
    rcases (hmemU hx hx).mp hxx with ⟨hxs, _, hw⟩ | ⟨hxs, hxns⟩ | ⟨hxns, _, hw⟩
    · exact hW.2.1 x hxs hw
    · exact hxns hxs
    · exact hWnew.2.1 x (mem_sdiff.mpr ⟨hx, hxns⟩) hw
  · intro x hx y hy z hz hxy hyz
    refine (hmemU hx hz).mpr ?_
    rcases (hmemU hx hy).mp hxy with ⟨hxs, hys, hw1⟩ | ⟨hxs, hyns⟩ | ⟨hxns, hyns, hw1⟩
    · rcases (hmemU hy hz).mp hyz with ⟨_, hzs, hw2⟩ | ⟨_, hzns⟩ | ⟨hyns, _, _⟩
      · exact Or.inl ⟨hxs, hzs, hW.2.2.1 x hxs y hys z hzs hw1 hw2⟩
      · exact Or.inr (Or.inl ⟨hxs, hzns⟩)
      · exact (hyns hys).elim
    · rcases (hmemU hy hz).mp hyz with ⟨hys, _, _⟩ | ⟨hys, _⟩ | ⟨_, hzns, _⟩
      · exact (hyns hys).elim
      · exact (hyns hys).elim
      · exact Or.inr (Or.inl ⟨hxs, hzns⟩)
    · rcases (hmemU hy hz).mp hyz with ⟨hys, _, _⟩ | ⟨hys, _⟩ | ⟨_, hzns, hw2⟩
      · exact (hyns hys).elim
      · exact (hyns hys).elim
      · exact Or.inr (Or.inr ⟨hxns, hzns,
          hWnew.2.2.1 x (mem_sdiff.mpr ⟨hx, hxns⟩) y (mem_sdiff.mpr ⟨hy, hyns⟩)
            z (mem_sdiff.mpr ⟨hz, hzns⟩) hw1 hw2⟩)
  · intro x hx y hy
    by_cases hxs : x ∈ s <;> by_cases hys : y ∈ s
    · rcases hW.2.2.2.1 x hxs y hys with rfl | hxy | hyx
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ((hmemU hx hy).mpr (Or.inl ⟨hxs, hys, hxy⟩)))
      · exact Or.inr (Or.inr ((hmemU hy hx).mpr (Or.inl ⟨hys, hxs, hyx⟩)))
    · exact Or.inr (Or.inl ((hmemU hx hy).mpr (Or.inr (Or.inl ⟨hxs, hys⟩))))
    · exact Or.inr (Or.inr ((hmemU hy hx).mpr (Or.inr (Or.inl ⟨hys, hxs⟩))))
    · rcases hWnew.2.2.2.1 x (mem_sdiff.mpr ⟨hx, hxs⟩) y (mem_sdiff.mpr ⟨hy, hys⟩) with
        rfl | hxy | hyx
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ((hmemU hx hy).mpr (Or.inr (Or.inr ⟨hxs, hys, hxy⟩))))
      · exact Or.inr (Or.inr ((hmemU hy hx).mpr (Or.inr (Or.inr ⟨hys, hxs, hyx⟩))))
  · let d : ZFSet.{u} := s' \ s
    let f : {z // z ∈ s'} → Bool × ({z // z ∈ s} ⊕ {z // z ∈ d}) := fun x ↦ by
      classical
      exact if h : x.1 ∈ s then (false, Sum.inl ⟨x.1, h⟩)
        else (true, Sum.inr ⟨x.1, mem_sdiff.mpr ⟨x.2, h⟩⟩)
    let r2 : ({z // z ∈ s} ⊕ {z // z ∈ d}) → ({z // z ∈ s} ⊕ {z // z ∈ d}) → Prop
      | Sum.inl a, Sum.inl b => pair a.1 b.1 ∈ W
      | Sum.inr a, Sum.inr b => pair a.1 b.1 ∈ Wnew
      | _, _ => False
    have hr2 : WellFounded r2 := by
      refine WellFounded.intro fun z ↦ ?_
      cases z with
      | inl p =>
        induction p using hW.2.2.2.2.induction with
        | h p ih =>
          refine Acc.intro _ fun y hy ↦ ?_
          cases y with
          | inl q => exact ih q hy
          | inr _ => exact False.elim hy
      | inr p =>
        induction p using hWnew.2.2.2.2.induction with
        | h p ih =>
          refine Acc.intro _ fun y hy ↦ ?_
          cases y with
          | inl _ => exact False.elim hy
          | inr q => exact ih q hy
    have hwfAll : WellFounded (Prod.Lex (· < · : Bool → Bool → Prop) r2) :=
      wellFounded_lexPair (wellFounded_lt (α := Bool)) hr2
    refine Subrelation.wf (r := InvImage (Prod.Lex (· < · : Bool → Bool → Prop) r2) f) ?_
      (InvImage.wf f hwfAll)
    intro x y hxy
    rcases (hmemU x.2 y.2).mp hxy with ⟨hxs, hys, hw⟩ | ⟨hxs, hyns⟩ | ⟨hxns, hyns, hw⟩
    · simp only [InvImage, f, hxs, hys, ↓reduceDIte]
      exact Prod.Lex.right _ hw
    · simp only [InvImage, f, hxs, hyns, ↓reduceDIte]
      exact Prod.Lex.left _ _ (by decide)
    · simp only [InvImage, f, hxns, hyns, ↓reduceDIte]
      exact Prod.Lex.right _ hw

/-! ### Canonical well-ordering of cylindric codes `wCodeSeq` / `wCodeAll` -/

/-- Domain of a set of Kuratowski pairs: `{ c | ∃ R, pair c R ∈ D }`. -/
noncomputable def pairDom (D : ZFSet.{u}) : ZFSet.{u} :=
  (⋃₀ (⋃₀ D)).sep fun c ↦ ∃ R : ZFSet.{u}, pair c R ∈ D

lemma mem_pairDom_iff {D c : ZFSet.{u}} :
    c ∈ pairDom D ↔ ∃ R : ZFSet.{u}, pair c R ∈ D := by
  rw [pairDom, mem_sep]
  refine ⟨fun h ↦ h.2, fun ⟨R, hR⟩ ↦ ⟨?_, ⟨R, hR⟩⟩⟩
  exact mem_sUnion.mpr ⟨{c, R}, mem_sUnion.mpr ⟨pair c R, hR, by simp [pair]⟩, by simp⟩

/-- Base well-order on `pairDom D0`. -/
noncomputable def wCodeBase (t D0 Wt : ZFSet.{u}) : ZFSet.{u} :=
  let C := pairDom D0
  (prod C C).sep fun p ↦ ∃ c1 c2, p = pair c1 c2 ∧ CodeLex (TermLT0 t Wt) c1 c2

/-- End-extending well-order on `pairDom D'` extending `W` on `pairDom D`. -/
noncomputable def wCodeStep (D D' W : ZFSet.{u}) : ZFSet.{u} :=
  let C := pairDom D
  let C' := pairDom D'
  (prod C' C').sep fun p ↦ ∃ c1 c2, p = pair c1 c2 ∧
    ((c1 ∈ C ∧ c2 ∈ C ∧ pair c1 c2 ∈ W) ∨
     (c1 ∈ C ∧ c2 ∉ C) ∨
     (c1 ∉ C ∧ c2 ∉ C ∧ CodeLex (OptRel C W) c1 c2))

lemma mem_wCodeBase_iff {t D0 Wt p : ZFSet.{u}} :
    p ∈ wCodeBase t D0 Wt ↔
      ∃ c1 c2 : ZFSet.{u}, p = pair c1 c2 ∧
        c1 ∈ pairDom D0 ∧ c2 ∈ pairDom D0 ∧ CodeLex (TermLT0 t Wt) c1 c2 := by
  rw [wCodeBase, mem_sep]
  constructor
  · rintro ⟨hpr, c1, c2, rfl, hcl⟩
    obtain ⟨h1, h2⟩ := pair_mem_prod.mp hpr
    exact ⟨c1, c2, rfl, h1, h2, hcl⟩
  · rintro ⟨c1, c2, rfl, h1, h2, hcl⟩
    exact ⟨pair_mem_prod.mpr ⟨h1, h2⟩, c1, c2, rfl, hcl⟩

lemma mem_wCodeStep_iff {D D' W p : ZFSet.{u}} :
    p ∈ wCodeStep D D' W ↔
      ∃ c1 c2 : ZFSet.{u}, p = pair c1 c2 ∧
        c1 ∈ pairDom D' ∧ c2 ∈ pairDom D' ∧
        ((c1 ∈ pairDom D ∧ c2 ∈ pairDom D ∧ pair c1 c2 ∈ W) ∨
         (c1 ∈ pairDom D ∧ c2 ∉ pairDom D) ∨
         (c1 ∉ pairDom D ∧ c2 ∉ pairDom D ∧ CodeLex (OptRel (pairDom D) W) c1 c2)) := by
  rw [wCodeStep, mem_sep]
  constructor
  · rintro ⟨hpr, c1, c2, rfl, h⟩
    obtain ⟨h1, h2⟩ := pair_mem_prod.mp hpr
    exact ⟨c1, c2, rfl, h1, h2, h⟩
  · rintro ⟨c1, c2, rfl, h1, h2, h⟩
    exact ⟨pair_mem_prod.mpr ⟨h1, h2⟩, c1, c2, rfl, h⟩

/-- Level-`k` well-order on `pairDom (defCodeLevel a t k)`. -/
noncomputable def wCodeLevel (a t Wt : ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => wCodeBase t (defCodeLevel a t 0) Wt
  | k + 1 => wCodeStep (defCodeLevel a t k) (defCodeLevel a t (k + 1)) (wCodeLevel a t Wt k)

/-- The `ZFSet` sequence `ω → ZFSet` sending `k ↦ wCodeLevel a t Wt k`. -/
noncomputable def wCodeSeq (a t Wt : ZFSet.{u}) : ZFSet.{u} :=
  mkFnNat (wCodeLevel a t Wt)

/-- The union `⋃_{k < ω} wCodeLevel a t Wt k` well-ordering `pairDom (defCodeAll a t)`. -/
noncomputable def wCodeAll (a t Wt : ZFSet.{u}) : ZFSet.{u} :=
  iUnion fun k : ℕ ↦ wCodeLevel a t Wt k

lemma isFn_wCodeSeq (a t Wt : ZFSet.{u}) : IsFn (wCodeSeq a t Wt) ZFSet.omega :=
  isFn_mkFnNat _

@[simp] lemma pair_mem_wCodeSeq_iff {a t Wt y : ZFSet.{u}} {k : ℕ} :
    pair (zfNat.{u} k) y ∈ wCodeSeq a t Wt ↔ y = wCodeLevel a t Wt k :=
  pair_mem_mkFnNat_iff

@[simp] lemma mem_wCodeAll_iff {a t Wt p : ZFSet.{u}} :
    p ∈ wCodeAll a t Wt ↔ ∃ k : ℕ, p ∈ wCodeLevel a t Wt k := by
  simp [wCodeAll]

lemma pairDom_defCodeAll (a t : ZFSet.{u}) :
    pairDom (defCodeAll a t) = iUnion fun k : ℕ ↦ pairDom (defCodeLevel a t k) := by
  ext c
  simp only [mem_pairDom_iff, mem_defCodeAll_iff, mem_iUnion]
  exact ⟨fun ⟨R, k, h⟩ ↦ ⟨k, R, h⟩, fun ⟨k, R, h⟩ ↦ ⟨R, k, h⟩⟩

/-- For every `k : ℕ`, `wCodeLevel a t Wt k` is a strict well-order on
`pairDom (defCodeLevel a t k)`. -/
lemma isStrictWellOrderOn_wCodeLevel {a t Wt : ZFSet.{u}} (hWt : IsStrictWellOrderOn Wt t)
    (k : ℕ) :
    IsStrictWellOrderOn (wCodeLevel a t Wt k) (pairDom (defCodeLevel a t k)) := by
  induction k with
  | zero =>
    let S : ZFSet.{u} := insert ∅ (termsSet t)
    have hshape : ∀ c ∈ pairDom (defCodeLevel a t 0),
        ∃ tag n : ℕ, ∃ a1 a2 : ZFSet.{u},
          a1 ∈ S ∧ a2 ∈ S ∧ c = quad (zfNat.{u} tag) (zfNat.{u} n) a1 a2 := by
      intro c hc
      obtain ⟨R, hR⟩ := mem_pairDom_iff.mp hc
      obtain ⟨n, c', R', hp, _, hcase⟩ := mem_defCodeBase_iff.mp hR
      obtain ⟨rfl, rfl⟩ := pair_inj.mp hp
      rcases hcase with ⟨rfl, _⟩ | ⟨u1, u2, h1, h2, rfl, _⟩ |
        ⟨u1, u2, h1, h2, rfl, _⟩ | ⟨u1, h1, rfl, _⟩
      · exact ⟨0, n, ∅, ∅, mem_insert_iff.mpr (Or.inl rfl), mem_insert_iff.mpr (Or.inl rfl), rfl⟩
      · exact ⟨1, n, u1, u2, mem_insert_iff.mpr (Or.inr (isTerm_mem_termsSet h1)),
          mem_insert_iff.mpr (Or.inr (isTerm_mem_termsSet h2)), rfl⟩
      · exact ⟨2, n, u1, u2, mem_insert_iff.mpr (Or.inr (isTerm_mem_termsSet h1)),
          mem_insert_iff.mpr (Or.inr (isTerm_mem_termsSet h2)), rfl⟩
      · exact ⟨3, n, u1, ∅, mem_insert_iff.mpr (Or.inr (isTerm_mem_termsSet h1)),
          mem_insert_iff.mpr (Or.inl rfl), rfl⟩
    have hirr : ∀ u ∈ S, ¬ TermLT0 t Wt u u := by
      intro u _ hu
      rcases hu with ⟨rfl, hu'⟩ | ⟨i1, _, i2, _, h1, h2, hij⟩ |
        ⟨i1, _, p2, _, h1, h2⟩ | ⟨p1, hp1, p2, _, h1, h2, hw⟩
      · rcases mem_termsSet_iff.mp hu' with ⟨k, hk⟩ | ⟨p, _, hp⟩
        · exact pair_ne_empty _ _ hk.symm
        · exact pair_ne_empty _ _ hp.symm
      · obtain ⟨_, rfl⟩ := pair_inj.mp (h1.symm.trans h2)
        exact mem_irrefl _ hij
      · exact Nat.zero_ne_one (zfNat_injective (pair_inj.mp (h1.symm.trans h2)).1)
      · obtain ⟨_, rfl⟩ := pair_inj.mp (h1.symm.trans h2)
        exact hWt.2.1 p1 hp1 hw
    have htrans : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S,
        TermLT0 t Wt u v → TermLT0 t Wt v w → TermLT0 t Wt u w := by
      intro u _ v _ w _ huv hvw
      rcases huv with ⟨rfl, hv⟩ | ⟨i1, hi1, i2, hi2, hu, hv, h12⟩ |
        ⟨i1, hi1, p2, hp2, hu, hv⟩ | ⟨p1, hp1, p2, hp2, hu, hv, hw12⟩
      · rcases hvw with ⟨hv0, _⟩ | ⟨_, _, j2, hj2, _, hw, _⟩ |
          ⟨_, _, q2, hq2, _, hw⟩ | ⟨_, _, q2, hq2, _, hw, _⟩
        · rcases mem_termsSet_iff.mp hv with ⟨k, hk⟩ | ⟨p, _, hp⟩
          · exact (pair_ne_empty _ _ (hk.symm.trans hv0)).elim
          · exact (pair_ne_empty _ _ (hp.symm.trans hv0)).elim
        · obtain ⟨k2, rfl⟩ := mem_omega_iff_exists_zfNat.mp hj2
          exact Or.inl ⟨rfl, hw ▸ mem_termsSet_iff.mpr (Or.inl ⟨k2, rfl⟩)⟩
        · exact Or.inl ⟨rfl, hw ▸ mem_termsSet_iff.mpr (Or.inr ⟨q2, hq2, rfl⟩)⟩
        · exact Or.inl ⟨rfl, hw ▸ mem_termsSet_iff.mpr (Or.inr ⟨q2, hq2, rfl⟩)⟩
      · rcases hvw with ⟨hv0, _⟩ | ⟨j1, _, j2, hj2, hv', hw, h23⟩ |
          ⟨_, _, q2, hq2, _, hw⟩ | ⟨_, _, _, _, hv', _, _⟩
        · exact (pair_ne_empty _ _ (hv.symm.trans hv0)).elim
        · obtain ⟨_, rfl⟩ := pair_inj.mp (hv.symm.trans hv')
          obtain ⟨k1, rfl⟩ := mem_omega_iff_exists_zfNat.mp hi1
          obtain ⟨k2, rfl⟩ := mem_omega_iff_exists_zfNat.mp hi2
          obtain ⟨k3, rfl⟩ := mem_omega_iff_exists_zfNat.mp hj2
          exact Or.inr (Or.inl ⟨zfNat k1, hi1, zfNat k3, hj2, hu, hw,
            zfNat_mem_zfNat_iff.mpr
              ((zfNat_mem_zfNat_iff.mp h12).trans (zfNat_mem_zfNat_iff.mp h23))⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨i1, hi1, q2, hq2, hu, hw⟩))
        · exact (Nat.zero_ne_one (zfNat_injective (pair_inj.mp (hv.symm.trans hv')).1)).elim
      · rcases hvw with ⟨hv0, _⟩ | ⟨_, _, _, _, hv', _, _⟩ |
          ⟨_, _, _, _, hv', _⟩ | ⟨_, _, q2, hq2, _, hw, _⟩
        · exact (pair_ne_empty _ _ (hv.symm.trans hv0)).elim
        · exact (Nat.one_ne_zero (zfNat_injective (pair_inj.mp (hv.symm.trans hv')).1)).elim
        · exact (Nat.one_ne_zero (zfNat_injective (pair_inj.mp (hv.symm.trans hv')).1)).elim
        · exact Or.inr (Or.inr (Or.inl ⟨i1, hi1, q2, hq2, hu, hw⟩))
      · rcases hvw with ⟨hv0, _⟩ | ⟨_, _, _, _, hv', _, _⟩ |
          ⟨_, _, _, _, hv', _⟩ | ⟨q1, _, q2, hq2, hv', hw, hw23⟩
        · exact (pair_ne_empty _ _ (hv.symm.trans hv0)).elim
        · exact (Nat.one_ne_zero (zfNat_injective (pair_inj.mp (hv.symm.trans hv')).1)).elim
        · exact (Nat.one_ne_zero (zfNat_injective (pair_inj.mp (hv.symm.trans hv')).1)).elim
        · obtain ⟨_, rfl⟩ := pair_inj.mp (hv.symm.trans hv')
          exact Or.inr (Or.inr (Or.inr ⟨p1, hp1, q2, hq2, hu, hw,
            hWt.2.2.1 p1 hp1 p2 hp2 q2 hq2 hw12 hw23⟩))
    have htot : ∀ u ∈ S, ∀ v ∈ S, u = v ∨ TermLT0 t Wt u v ∨ TermLT0 t Wt v u := by
      intro u hu v hv
      rcases mem_insert_iff.mp hu with rfl | hu' <;> rcases mem_insert_iff.mp hv with rfl | hv'
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inl ⟨rfl, hv'⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, hu'⟩))
      · rcases mem_termsSet_iff.mp hu' with ⟨k1, rfl⟩ | ⟨p1, hp1, rfl⟩ <;>
          rcases mem_termsSet_iff.mp hv' with ⟨k2, rfl⟩ | ⟨p2, hp2, rfl⟩
        · rcases lt_trichotomy k1 k2 with hlt | rfl | hgt
          · exact Or.inr (Or.inl (Or.inr (Or.inl
              ⟨zfNat k1, zfNat_mem_omega k1, zfNat k2, zfNat_mem_omega k2, rfl, rfl,
                zfNat_mem_zfNat_iff.mpr hlt⟩)))
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr (Or.inl
              ⟨zfNat k2, zfNat_mem_omega k2, zfNat k1, zfNat_mem_omega k1, rfl, rfl,
                zfNat_mem_zfNat_iff.mpr hgt⟩)))
        · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl
            ⟨zfNat k1, zfNat_mem_omega k1, p2, hp2, rfl, rfl⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨zfNat k2, zfNat_mem_omega k2, p1, hp1, rfl, rfl⟩))))
        · rcases hWt.2.2.2.1 p1 hp1 p2 hp2 with rfl | h12 | h21
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr ⟨p1, hp1, p2, hp2, rfl, rfl, h12⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p2, hp2, p1, hp1, rfl, rfl, h21⟩))))
    exact isStrictWellOrderOn_codeLex hshape hirr htrans htot (wellFounded_termLT0 hWt)
  | succ k ih =>
    let C := pairDom (defCodeLevel a t k)
    let C' := pairDom (defCodeLevel a t (k + 1))
    have hsub : C ⊆ C' := fun c hc ↦ by
      obtain ⟨R, hR⟩ := mem_pairDom_iff.mp hc
      exact mem_pairDom_iff.mpr ⟨R, defCodeLevel_subset_succ a t k hR⟩
    have hem : ∅ ∉ C := by
      intro h0
      obtain ⟨R, hR⟩ := mem_pairDom_iff.mp h0
      obtain ⟨_, _, _, _, _, _, hpe, _⟩ := defCodeLevel_shape hR
      exact quad_ne_empty _ _ _ _ (pair_inj.mp hpe).1.symm
    let S : ZFSet.{u} := insert ∅ C
    have hshape_new : ∀ c ∈ C' \ C,
        ∃ tag n : ℕ, ∃ a1 a2 : ZFSet.{u},
          a1 ∈ S ∧ a2 ∈ S ∧ c = quad (zfNat.{u} tag) (zfNat.{u} n) a1 a2 := by
      intro c hc
      obtain ⟨hc', hcnc⟩ := mem_sdiff.mp hc
      obtain ⟨R, hR⟩ := mem_pairDom_iff.mp hc'
      rcases mem_defCodeStep_iff.mp hR with hD |
        ⟨n, t1, a1, b1, R1, t2, a2, b2, R2, h1, h2, hpe⟩ |
        ⟨n, t1, a1, b1, R1, h1, hpe⟩
      · exact (hcnc (mem_pairDom_iff.mpr ⟨R, hD⟩)).elim
      · obtain ⟨rfl, _⟩ := pair_inj.mp hpe
        exact ⟨4, n, _, _, mem_insert_iff.mpr (Or.inr (mem_pairDom_iff.mpr ⟨R1, h1⟩)),
          mem_insert_iff.mpr (Or.inr (mem_pairDom_iff.mpr ⟨R2, h2⟩)), rfl⟩
      · obtain ⟨rfl, _⟩ := pair_inj.mp hpe
        exact ⟨5, n, _, ∅, mem_insert_iff.mpr (Or.inr (mem_pairDom_iff.mpr ⟨R1, h1⟩)),
          mem_insert_iff.mpr (Or.inl rfl), rfl⟩
    have hirr : ∀ x ∈ S, ¬ OptRel C (wCodeLevel a t Wt k) x x := by
      intro x _ hx
      rcases hx with ⟨rfl, h0⟩ | ⟨hxC, _, hW⟩
      · exact hem h0
      · exact ih.2.1 x hxC hW
    have htrans : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
        OptRel C (wCodeLevel a t Wt k) x y →
        OptRel C (wCodeLevel a t Wt k) y z →
        OptRel C (wCodeLevel a t Wt k) x z := by
      intro x _ y _ z _ hxy hyz
      rcases hxy with ⟨rfl, hy⟩ | ⟨hx, hy, hW1⟩
      · rcases hyz with ⟨rfl, _⟩ | ⟨_, hz, _⟩
        · exact (hem hy).elim
        · exact Or.inl ⟨rfl, hz⟩
      · rcases hyz with ⟨rfl, _⟩ | ⟨_, hz, hW2⟩
        · exact (hem hy).elim
        · exact Or.inr ⟨hx, hz, ih.2.2.1 x hx y hy z hz hW1 hW2⟩
    have htot : ∀ x ∈ S, ∀ y ∈ S,
        x = y ∨ OptRel C (wCodeLevel a t Wt k) x y ∨ OptRel C (wCodeLevel a t Wt k) y x := by
      intro x hx y hy
      rcases mem_insert_iff.mp hx with rfl | hxC <;> rcases mem_insert_iff.mp hy with rfl | hyC
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inl ⟨rfl, hyC⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, hxC⟩))
      · rcases ih.2.2.2.1 x hxC y hyC with rfl | h12 | h21
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr ⟨hxC, hyC, h12⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨hyC, hxC, h21⟩))
    let Wnew := (prod (C' \ C) (C' \ C)).sep fun p ↦
      ∃ c1 c2, p = pair c1 c2 ∧ CodeLex (OptRel C (wCodeLevel a t Wt k)) c1 c2
    have hWnew : IsStrictWellOrderOn Wnew (C' \ C) :=
      isStrictWellOrderOn_codeLex hshape_new hirr htrans htot (wellFounded_optRel ih hem)
    have hWstep := isStrictWellOrderOn_endExtend hsub ih hWnew
    have hEq : wCodeLevel a t Wt (k + 1) =
        (prod C' C').sep fun p ↦ ∃ x y, p = pair x y ∧
          ((x ∈ C ∧ y ∈ C ∧ pair x y ∈ wCodeLevel a t Wt k) ∨
           (x ∈ C ∧ y ∉ C) ∨
           (x ∉ C ∧ y ∉ C ∧ pair x y ∈ Wnew)) := by
      ext p
      rw [wCodeLevel, wCodeStep, mem_sep, mem_sep]
      refine and_congr_right fun hp ↦ ?_
      obtain ⟨c1, hc1, c2, hc2, rfl⟩ := mem_prod.mp hp
      constructor
      · rintro ⟨a', b', hpe, h⟩
        obtain ⟨rfl, rfl⟩ := pair_inj.mp hpe
        refine ⟨c1, c2, rfl, ?_⟩
        rcases h with h1 | h2 | ⟨h1, h2, hcl⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨h1, h2, mem_sep.mpr
            ⟨pair_mem_prod.mpr ⟨mem_sdiff.mpr ⟨hc1, h1⟩, mem_sdiff.mpr ⟨hc2, h2⟩⟩,
              ⟨c1, c2, rfl, hcl⟩⟩⟩)
      · rintro ⟨a', b', hpe, h⟩
        obtain ⟨rfl, rfl⟩ := pair_inj.mp hpe
        refine ⟨c1, c2, rfl, ?_⟩
        rcases h with h1 | h2 | ⟨h1, h2, hcl⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · obtain ⟨_, d1, d2, hq, hcl'⟩ := mem_sep.mp hcl
          obtain ⟨rfl, rfl⟩ := pair_inj.mp hq
          exact Or.inr (Or.inr ⟨h1, h2, hcl'⟩)
    exact hEq ▸ hWstep

lemma wCodeLevel_endExtend {a t Wt : ZFSet.{u}} {k : ℕ}
    {c1 c2 : ZFSet.{u}} (h1 : c1 ∈ pairDom (defCodeLevel a t k))
    (h2 : c2 ∈ pairDom (defCodeLevel a t k)) :
    pair c1 c2 ∈ wCodeLevel a t Wt (k + 1) ↔ pair c1 c2 ∈ wCodeLevel a t Wt k := by
  have h1' : c1 ∈ pairDom (defCodeLevel a t (k + 1)) := by
    obtain ⟨R, hR⟩ := mem_pairDom_iff.mp h1
    exact mem_pairDom_iff.mpr ⟨R, defCodeLevel_subset_succ a t k hR⟩
  have h2' : c2 ∈ pairDom (defCodeLevel a t (k + 1)) := by
    obtain ⟨R, hR⟩ := mem_pairDom_iff.mp h2
    exact mem_pairDom_iff.mpr ⟨R, defCodeLevel_subset_succ a t k hR⟩
  simp only [wCodeLevel, wCodeStep, mem_sep, pair_mem_prod, h1', h2', true_and]
  constructor
  · rintro ⟨a', b', hp, h⟩
    obtain ⟨rfl, rfl⟩ := pair_inj.mp hp
    rcases h with ⟨_, _, hw⟩ | ⟨_, h2n⟩ | ⟨h1n, _, _⟩
    · exact hw
    · exact (h2n h2).elim
    · exact (h1n h1).elim
  · intro hw
    exact ⟨c1, c2, rfl, Or.inl ⟨h1, h2, hw⟩⟩

lemma wCodeLevel_subset_succ (a t Wt : ZFSet.{u}) (k : ℕ) :
    wCodeLevel a t Wt k ⊆ wCodeLevel a t Wt (k + 1) := by
  intro p hp
  have h1 : IsRelOn (wCodeLevel a t Wt k) (pairDom (defCodeLevel a t k)) := by
    cases k with
    | zero =>
      intro q hq; rw [wCodeLevel, wCodeBase] at hq; exact mem_prod.mp (mem_sep.mp hq).1
    | succ k =>
      intro q hq; rw [wCodeLevel, wCodeStep] at hq; exact mem_prod.mp (mem_sep.mp hq).1
  obtain ⟨c1, hc1, c2, hc2, rfl⟩ := h1 p hp
  exact (wCodeLevel_endExtend hc1 hc2).mpr hp

lemma wCodeLevel_mono (a t Wt : ZFSet.{u}) {k l : ℕ} (h : k ≤ l) :
    wCodeLevel a t Wt k ⊆ wCodeLevel a t Wt l := by
  induction l with
  | zero => obtain rfl := Nat.le_zero.mp h; exact subset_rfl
  | succ l ih =>
    rcases Nat.le_succ_iff.mp h with hkl | rfl
    · exact (ih hkl).trans (wCodeLevel_subset_succ a t Wt l)
    · exact subset_rfl

lemma wCodeLevel_lt_of_mem_not_mem {a t Wt : ZFSet.{u}} {k : ℕ} {c1 c2 : ZFSet.{u}}
    (h1 : c1 ∈ pairDom (defCodeLevel a t k))
    (h2n : c2 ∉ pairDom (defCodeLevel a t k))
    (h2 : c2 ∈ pairDom (defCodeLevel a t (k + 1))) :
    pair c1 c2 ∈ wCodeLevel a t Wt (k + 1) := by
  have h1' : c1 ∈ pairDom (defCodeLevel a t (k + 1)) := by
    obtain ⟨R, hR⟩ := mem_pairDom_iff.mp h1
    exact mem_pairDom_iff.mpr ⟨R, defCodeLevel_subset_succ a t k hR⟩
  simp only [wCodeLevel, wCodeStep, mem_sep, pair_mem_prod, h1', h2, true_and]
  exact ⟨c1, c2, rfl, Or.inr (Or.inl ⟨h1, h2n⟩)⟩

/-- The union relation `wCodeAll a t Wt` is a strict well-order on `pairDom (defCodeAll a t)`. -/
lemma isStrictWellOrderOn_wCodeAll {a t Wt : ZFSet.{u}} (hWt : IsStrictWellOrderOn Wt t) :
    IsStrictWellOrderOn (wCodeAll a t Wt) (pairDom (defCodeAll a t)) := by
  have hsub : ∀ k, pairDom (defCodeLevel a t k) ⊆ pairDom (defCodeAll a t) := fun k c hc ↦ by
    obtain ⟨R, hR⟩ := mem_pairDom_iff.mp hc
    exact mem_pairDom_iff.mpr ⟨R, mem_defCodeAll_iff.mpr ⟨k, hR⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨k, hk⟩ := mem_wCodeAll_iff.mp hp
    obtain ⟨c1, hc1, c2, hc2, rfl⟩ := (isStrictWellOrderOn_wCodeLevel (a := a) hWt k).1 p hk
    exact ⟨c1, hsub k hc1, c2, hsub k hc2, rfl⟩
  · intro c _ hcc
    obtain ⟨k, hk⟩ := mem_wCodeAll_iff.mp hcc
    obtain ⟨_, hc1, _, _, hpe⟩ := (isStrictWellOrderOn_wCodeLevel (a := a) hWt k).1 _ hk
    obtain ⟨rfl, _⟩ := pair_inj.mp hpe
    exact (isStrictWellOrderOn_wCodeLevel (a := a) hWt k).2.1 c hc1 hk
  · intro c1 _ c2 _ c3 _ h12 h23
    obtain ⟨k1, hk1⟩ := mem_wCodeAll_iff.mp h12
    obtain ⟨k2, hk2⟩ := mem_wCodeAll_iff.mp h23
    let k := max k1 k2
    have h12k := wCodeLevel_mono a t Wt (le_max_left k1 k2) hk1
    have h23k := wCodeLevel_mono a t Wt (le_max_right k1 k2) hk2
    have hWk := isStrictWellOrderOn_wCodeLevel (a := a) hWt k
    obtain ⟨_, hc1, _, hc2, hp1⟩ := hWk.1 _ h12k
    obtain ⟨rfl, rfl⟩ := pair_inj.mp hp1
    obtain ⟨_, _, _, hc3, hp2⟩ := hWk.1 _ h23k
    obtain ⟨_, rfl⟩ := pair_inj.mp hp2
    exact mem_wCodeAll_iff.mpr ⟨k, hWk.2.2.1 c1 hc1 c2 hc2 c3 hc3 h12k h23k⟩
  · intro c1 hc1 c2 hc2
    rw [pairDom_defCodeAll, mem_iUnion] at hc1 hc2
    obtain ⟨k1, hk1⟩ := hc1
    obtain ⟨k2, hk2⟩ := hc2
    let k := max k1 k2
    have h1k : c1 ∈ pairDom (defCodeLevel a t k) := by
      obtain ⟨R, hR⟩ := mem_pairDom_iff.mp hk1
      exact mem_pairDom_iff.mpr ⟨R, defCodeLevel_mono a t (le_max_left k1 k2) hR⟩
    have h2k : c2 ∈ pairDom (defCodeLevel a t k) := by
      obtain ⟨R, hR⟩ := mem_pairDom_iff.mp hk2
      exact mem_pairDom_iff.mpr ⟨R, defCodeLevel_mono a t (le_max_right k1 k2) hR⟩
    rcases (isStrictWellOrderOn_wCodeLevel (a := a) hWt k).2.2.2.1 c1 h1k c2 h2k with
        rfl | h12 | h21
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (mem_wCodeAll_iff.mpr ⟨k, h12⟩))
    · exact Or.inr (Or.inr (mem_wCodeAll_iff.mpr ⟨k, h21⟩))
  · classical
    have hc_ex : ∀ c : {z // z ∈ pairDom (defCodeAll a t)},
        ∃ k : ℕ, c.1 ∈ pairDom (defCodeLevel a t k) := fun c ↦
      mem_iUnion.mp (by rw [← pairDom_defCodeAll]; exact c.2)
    let lvl : {z // z ∈ pairDom (defCodeAll a t)} → ℕ := fun c ↦ Nat.find (hc_ex c)
    have hlvl_mem : ∀ c, c.1 ∈ pairDom (defCodeLevel a t (lvl c)) := fun c ↦
      Nat.find_spec (hc_ex c)
    have hlvl_min : ∀ c m, m < lvl c → c.1 ∉ pairDom (defCodeLevel a t m) := fun c m hm ↦
      Nat.find_min (hc_ex c) hm
    have hacc : ∀ k : ℕ, ∀ c : {z // z ∈ pairDom (defCodeAll a t)},
        lvl c = k → Acc (fun x y : {z // z ∈ pairDom (defCodeAll a t)} ↦
          pair x.1 y.1 ∈ wCodeAll a t Wt) c := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ihk =>
        have hstep : ∀ d : {z // z ∈ pairDom (defCodeLevel a t k)},
            ∀ c : {z // z ∈ pairDom (defCodeAll a t)},
            c.1 = d.1 → lvl c = k →
            Acc (fun x y : {z // z ∈ pairDom (defCodeAll a t)} ↦
              pair x.1 y.1 ∈ wCodeAll a t Wt) c := by
          intro d
          induction d using (isStrictWellOrderOn_wCodeLevel (a := a) hWt k).2.2.2.2.induction with
          | h d ihd =>
            intro c hcd hck
            refine Acc.intro c fun x hx ↦ ?_
            have hxk : lvl x ≤ k := by
              by_contra hgt
              have hlt : k < lvl x := Nat.lt_of_not_ge hgt
              have hpos : 0 < lvl x := Nat.lt_of_le_of_lt (Nat.zero_le k) hlt
              let m := lvl x - 1
              have hm_eq : m + 1 = lvl x := Nat.sub_add_cancel hpos
              have hkm : k ≤ m := Nat.le_sub_one_of_lt hlt
              have hc_m : c.1 ∈ pairDom (defCodeLevel a t m) := by
                obtain ⟨R, hR⟩ := mem_pairDom_iff.mp (hcd ▸ d.2)
                exact mem_pairDom_iff.mpr ⟨R, defCodeLevel_mono a t hkm hR⟩
              have hx_nm : x.1 ∉ pairDom (defCodeLevel a t m) := hlvl_min x m (by omega)
              have hx_m1 : x.1 ∈ pairDom (defCodeLevel a t (m + 1)) := hm_eq.symm ▸ hlvl_mem x
              have hcx : pair c.1 x.1 ∈ wCodeAll a t Wt :=
                mem_wCodeAll_iff.mpr ⟨m + 1, wCodeLevel_lt_of_mem_not_mem hc_m hx_nm hx_m1⟩
              obtain ⟨k1, hk1⟩ := mem_wCodeAll_iff.mp hx
              obtain ⟨k2, hk2⟩ := mem_wCodeAll_iff.mp hcx
              let r := max k1 k2
              have hWr := isStrictWellOrderOn_wCodeLevel (a := a) hWt r
              have h1r := wCodeLevel_mono a t Wt (le_max_left k1 k2) hk1
              have h2r := wCodeLevel_mono a t Wt (le_max_right k1 k2) hk2
              obtain ⟨_, hx', _, hc', hp1⟩ := hWr.1 _ h1r
              obtain ⟨rfl, rfl⟩ := pair_inj.mp hp1
              exact hWr.2.1 x.1 hx' (hWr.2.2.1 x.1 hx' c.1 hc' x.1 hx' h1r h2r)
            rcases lt_or_eq_of_le hxk with hlt | heq
            · exact ihk (lvl x) hlt x rfl
            · have hx_k : x.1 ∈ pairDom (defCodeLevel a t k) := heq ▸ hlvl_mem x
              have hxd : pair x.1 d.1 ∈ wCodeLevel a t Wt k := by
                obtain ⟨r, hr⟩ := mem_wCodeAll_iff.mp hx
                rcases le_or_gt r k with hrk | hkr
                · exact hcd ▸ wCodeLevel_mono a t Wt hrk hr
                · have hdown : ∀ m, k ≤ m → pair x.1 c.1 ∈ wCodeLevel a t Wt m →
                      pair x.1 c.1 ∈ wCodeLevel a t Wt k := by
                    intro m
                    induction m with
                    | zero => intro h0 hp; obtain rfl := Nat.le_zero.mp h0; exact hp
                    | succ m ihm =>
                      intro hkm hp
                      rcases eq_or_lt_of_le hkm with rfl | hlt'
                      · exact hp
                      · have hkm' : k ≤ m := Nat.lt_succ_iff.mp hlt'
                        have hx_m : x.1 ∈ pairDom (defCodeLevel a t m) := by
                          obtain ⟨R, hR⟩ := mem_pairDom_iff.mp hx_k
                          exact mem_pairDom_iff.mpr ⟨R, defCodeLevel_mono a t hkm' hR⟩
                        have hc_m : c.1 ∈ pairDom (defCodeLevel a t m) := by
                          obtain ⟨R, hR⟩ := mem_pairDom_iff.mp (hcd ▸ d.2)
                          exact mem_pairDom_iff.mpr ⟨R, defCodeLevel_mono a t hkm' hR⟩
                        exact ihm hkm' ((wCodeLevel_endExtend hx_m hc_m).mp hp)
                  exact hcd ▸ hdown r hkr.le hr
              exact ihd ⟨x.1, hx_k⟩ hxd x rfl heq
        intro c hck
        exact hstep ⟨c.1, hck ▸ hlvl_mem c⟩ c rfl hck
    exact WellFounded.intro fun c ↦ hacc (lvl c) c rfl

/-! ### Canonical end-extending well-ordering `nextWellOrder` on `relDefinablePowerset` -/

/-- `c` is a 1-ary code in `defCodeAll a t` defining subset `x ⊆ t`. -/
def CodeDefines (a t c x : ZFSet.{u}) : Prop :=
  ∃ tag a1 a2 R : ZFSet.{u},
    c = quad tag (zfNat.{u} 1) a1 a2 ∧
    pair c R ∈ defCodeAll a t ∧
    ∀ z ∈ t, z ∈ x ↔ {pair ∅ z} ∈ R

/-- `c` is the `wCodeAll`-least 1-ary code defining `x`. -/
def IsLeastCode (a t Wt c x : ZFSet.{u}) : Prop :=
  CodeDefines a t c x ∧
  ∀ c' : ZFSet.{u}, CodeDefines a t c' x → c' = c ∨ pair c c' ∈ wCodeAll a t Wt

/-- Every set `x ∈ relDefinablePowerset (a : ZFClass) t` has a unique `wCodeAll`-least 1-ary code.
-/
lemma exists_unique_isLeastCode {a t Wt x : ZFSet.{u}}
    (hWt : IsStrictWellOrderOn Wt t)
    (hx : x ∈ relDefinablePowerset (a : ZFClass.{u}) t) :
    ∃! c : ZFSet.{u}, IsLeastCode a t Wt c x := by
  have hWall := isStrictWellOrderOn_wCodeAll (a := a) hWt
  obtain ⟨_, tag, a1, a2, R, hmem, hdef⟩ :=
    mem_relDefinablePowerset_iff_exists_defCodeAll.mp hx
  let P : {z // z ∈ pairDom (defCodeAll a t)} → Prop :=
    fun c ↦ CodeDefines a t c.1 x
  have hne : ({c | P c} : Set {z // z ∈ pairDom (defCodeAll a t)}).Nonempty :=
    ⟨⟨quad tag (zfNat 1) a1 a2, mem_pairDom_iff.mpr ⟨R, hmem⟩⟩,
      ⟨tag, a1, a2, R, rfl, hmem, hdef⟩⟩
  let c0 := hWall.2.2.2.2.min {c | P c} hne
  have hc0_def : CodeDefines a t c0.1 x := hWall.2.2.2.2.min_mem {c | P c} hne
  have hc0_least : IsLeastCode a t Wt c0.1 x := by
    refine ⟨hc0_def, fun c' hc' ↦ ?_⟩
    have ⟨_, _, _, R', _, hmem', _⟩ := hc'
    have hc'dom : c' ∈ pairDom (defCodeAll a t) := mem_pairDom_iff.mpr ⟨R', hmem'⟩
    rcases hWall.2.2.2.1 c0.1 c0.2 c' hc'dom with hEq | hlt | hgt
    · exact Or.inl hEq.symm
    · exact Or.inr hlt
    · exact (WellFounded.not_lt_min hWall.2.2.2.2 {c | P c}
        (x := ⟨c', hc'dom⟩) hc' hgt).elim
  refine ⟨c0.1, hc0_least, fun c1 hc1 ↦ ?_⟩
  rcases hc0_least.2 c1 hc1.1 with rfl | h01
  · rfl
  · rcases hc1.2 c0.1 hc0_def with hEq | h10
    · exact hEq.symm
    · obtain ⟨_, _, _, R1, _, hmem1, _⟩ := hc1.1
      have hc1dom : c1 ∈ pairDom (defCodeAll a t) := mem_pairDom_iff.mpr ⟨R1, hmem1⟩
      exact (hWall.2.1 c0.1 c0.2 (hWall.2.2.1 c0.1 c0.2 c1 hc1dom c0.1 c0.2 h01 h10)).elim

/-- Canonical end-extending well-ordering on `relDefinablePowerset (a : ZFClass) t` induced by
`Wt` on `t`. -/
noncomputable def nextWellOrder (a t Wt : ZFSet.{u}) : ZFSet.{u} :=
  let t' := relDefinablePowerset (a : ZFClass.{u}) t
  (prod t' t').sep fun p ↦ ∃ x y : ZFSet.{u}, p = pair x y ∧
    ((x ∈ t ∧ y ∈ t ∧ pair x y ∈ Wt) ∨
     (x ∈ t ∧ y ∉ t) ∨
     (x ∉ t ∧ y ∉ t ∧
       ∃ cx cy : ZFSet.{u},
         IsLeastCode a t Wt cx x ∧ IsLeastCode a t Wt cy y ∧
         pair cx cy ∈ wCodeAll a t Wt))

lemma mem_nextWellOrder_iff {a t Wt p : ZFSet.{u}} :
    p ∈ nextWellOrder a t Wt ↔
      ∃ x y : ZFSet.{u}, p = pair x y ∧
        x ∈ relDefinablePowerset (a : ZFClass.{u}) t ∧
        y ∈ relDefinablePowerset (a : ZFClass.{u}) t ∧
        ((x ∈ t ∧ y ∈ t ∧ pair x y ∈ Wt) ∨
         (x ∈ t ∧ y ∉ t) ∨
         (x ∉ t ∧ y ∉ t ∧
           ∃ cx cy : ZFSet.{u},
             IsLeastCode a t Wt cx x ∧ IsLeastCode a t Wt cy y ∧
             pair cx cy ∈ wCodeAll a t Wt)) := by
  rw [nextWellOrder, mem_sep]
  constructor
  · rintro ⟨hpr, x, y, rfl, h⟩
    obtain ⟨hx, hy⟩ := pair_mem_prod.mp hpr
    exact ⟨x, y, rfl, hx, hy, h⟩
  · rintro ⟨x, y, rfl, hx, hy, h⟩
    exact ⟨pair_mem_prod.mpr ⟨hx, hy⟩, x, y, rfl, h⟩

/-- If `t` is transitive and `Wt` is a strict well-order on `t`, then `nextWellOrder a t Wt` is a
strict well-order on `relDefinablePowerset (a : ZFClass) t`. -/
lemma isStrictWellOrderOn_nextWellOrder {a t Wt : ZFSet.{u}}
    (ht : t.IsTransitive) (hWt : IsStrictWellOrderOn Wt t) :
    IsStrictWellOrderOn (nextWellOrder a t Wt) (relDefinablePowerset (a : ZFClass.{u}) t) := by
  let t' := relDefinablePowerset (a : ZFClass.{u}) t
  have hsub : t ⊆ t' := fun x hx ↦
    definablePowerset_subset_relDefinablePowerset _ _ (ht.subset_definablePowerset hx)
  have hWall := isStrictWellOrderOn_wCodeAll (a := a) hWt
  -- Build well-order on `t' \ t` via `x ↦ leastCode x` into `pairDom (defCodeAll a t)`
  let Wnew := (prod (t' \ t) (t' \ t)).sep fun p ↦ ∃ x y, p = pair x y ∧
    ∃ cx cy, IsLeastCode a t Wt cx x ∧ IsLeastCode a t Wt cy y ∧ pair cx cy ∈ wCodeAll a t Wt
  have hmemWnew : ∀ {x y}, x ∈ t' \ t → y ∈ t' \ t →
      (pair x y ∈ Wnew ↔
        ∃ cx cy, IsLeastCode a t Wt cx x ∧ IsLeastCode a t Wt cy y ∧
          pair cx cy ∈ wCodeAll a t Wt) := by
    intro x y hx hy
    simp only [Wnew, mem_sep, pair_mem_prod, hx, hy, true_and]
    constructor
    · rintro ⟨a', b', hp, h⟩; obtain ⟨rfl, rfl⟩ := pair_inj.mp hp; exact h
    · intro h; exact ⟨x, y, rfl, h⟩
  have hCode_inj : ∀ {x y c}, x ∈ t' → y ∈ t' →
      CodeDefines a t c x → CodeDefines a t c y → x = y := by
    intro x y c hx hy hcx hcy
    obtain ⟨_, _, _, Rx, _, hmx, hdx⟩ := hcx
    obtain ⟨_, _, _, Ry, _, hmy, hdy⟩ := hcy
    have hR : Rx = Ry := defCodeAll_functional hmx hmy
    ext z
    constructor
    · intro hz
      have hzt := subset_of_mem_relDefinablePowerset hx hz
      exact (hdy z hzt).mpr (hR ▸ (hdx z hzt).mp hz)
    · intro hz
      have hzt := subset_of_mem_relDefinablePowerset hy hz
      exact (hdx z hzt).mpr (hR.symm ▸ (hdy z hzt).mp hz)
  have hWnew : IsStrictWellOrderOn Wnew (t' \ t) := by
    refine ⟨fun p hp ↦ mem_prod.mp (mem_sep.mp hp).1, ?_, ?_, ?_, ?_⟩
    · intro x hx hxx
      obtain ⟨cx, cy, hcx, hcy, hlt⟩ := (hmemWnew hx hx).mp hxx
      have hEq : cx = cy := (exists_unique_isLeastCode hWt (mem_sdiff.mp hx).1).unique hcx hcy
      obtain ⟨_, _, _, Rx, _, hmx, _⟩ := hcx.1
      exact hWall.2.1 cx (mem_pairDom_iff.mpr ⟨Rx, hmx⟩) (hEq ▸ hlt)
    · intro x hx y hy z hz hxy hyz
      obtain ⟨cx, cy1, hcx, hcy1, h1⟩ := (hmemWnew hx hy).mp hxy
      obtain ⟨cy2, cz, hcy2, hcz, h2⟩ := (hmemWnew hy hz).mp hyz
      have hcy : cy1 = cy2 :=
        (exists_unique_isLeastCode hWt (mem_sdiff.mp hy).1).unique hcy1 hcy2
      subst hcy
      obtain ⟨_, _, _, Rx, _, hmx, _⟩ := hcx.1
      obtain ⟨_, _, _, Ry, _, hmy, _⟩ := hcy1.1
      obtain ⟨_, _, _, Rz, _, hmz, _⟩ := hcz.1
      exact (hmemWnew hx hz).mpr ⟨cx, cz, hcx, hcz,
        hWall.2.2.1 cx (mem_pairDom_iff.mpr ⟨Rx, hmx⟩) cy1 (mem_pairDom_iff.mpr ⟨Ry, hmy⟩)
          cz (mem_pairDom_iff.mpr ⟨Rz, hmz⟩) h1 h2⟩
    · intro x hx y hy
      obtain ⟨cx, hcx, _⟩ := exists_unique_isLeastCode hWt (mem_sdiff.mp hx).1
      obtain ⟨cy, hcy, _⟩ := exists_unique_isLeastCode hWt (mem_sdiff.mp hy).1
      obtain ⟨_, _, _, Rx, _, hmx, _⟩ := hcx.1
      obtain ⟨_, _, _, Ry, _, hmy, _⟩ := hcy.1
      rcases hWall.2.2.2.1 cx (mem_pairDom_iff.mpr ⟨Rx, hmx⟩)
          cy (mem_pairDom_iff.mpr ⟨Ry, hmy⟩) with rfl | hlt | hgt
      · exact Or.inl (hCode_inj (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 hcx.1 hcy.1)
      · exact Or.inr (Or.inl ((hmemWnew hx hy).mpr ⟨cx, cy, hcx, hcy, hlt⟩))
      · exact Or.inr (Or.inr ((hmemWnew hy hx).mpr ⟨cy, cx, hcy, hcx, hgt⟩))
    · let f : {z // z ∈ t' \ t} → {z // z ∈ pairDom (defCodeAll a t)} := fun x ↦
        let h := exists_unique_isLeastCode hWt (mem_sdiff.mp x.2).1
        let c := Classical.choose h
        have hc : IsLeastCode a t Wt c x.1 := (Classical.choose_spec h).1
        ⟨c, by obtain ⟨_, _, _, R, _, hm, _⟩ := hc.1; exact mem_pairDom_iff.mpr ⟨R, hm⟩⟩
      refine Subrelation.wf (r := InvImage (fun u v ↦ pair u.1 v.1 ∈ wCodeAll a t Wt) f) ?_
        (InvImage.wf f hWall.2.2.2.2)
      intro x y hxy
      obtain ⟨cx, cy, hcx, hcy, hlt⟩ := (hmemWnew x.2 y.2).mp hxy
      have hfx : (f x).1 = cx :=
        (exists_unique_isLeastCode hWt (mem_sdiff.mp x.2).1).unique
          (Classical.choose_spec (exists_unique_isLeastCode hWt (mem_sdiff.mp x.2).1)).1 hcx
      have hfy : (f y).1 = cy :=
        (exists_unique_isLeastCode hWt (mem_sdiff.mp y.2).1).unique
          (Classical.choose_spec (exists_unique_isLeastCode hWt (mem_sdiff.mp y.2).1)).1 hcy
      change pair (f x).1 (f y).1 ∈ wCodeAll a t Wt
      rw [hfx, hfy]; exact hlt
  have hExt := isStrictWellOrderOn_endExtend hsub hWt hWnew
  have hEq : nextWellOrder a t Wt =
      (prod t' t').sep fun p ↦ ∃ x y, p = pair x y ∧
        ((x ∈ t ∧ y ∈ t ∧ pair x y ∈ Wt) ∨
         (x ∈ t ∧ y ∉ t) ∨
         (x ∉ t ∧ y ∉ t ∧ pair x y ∈ Wnew)) := by
    ext p
    rw [nextWellOrder, mem_sep, mem_sep]
    refine and_congr_right fun hp ↦ ?_
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hp
    constructor
    · rintro ⟨a', b', hpe, h⟩
      obtain ⟨rfl, rfl⟩ := pair_inj.mp hpe
      refine ⟨x, y, rfl, ?_⟩
      rcases h with h1 | h2 | ⟨h1, h2, h3⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨h1, h2,
          (hmemWnew (mem_sdiff.mpr ⟨hx, h1⟩) (mem_sdiff.mpr ⟨hy, h2⟩)).mpr h3⟩)
    · rintro ⟨a', b', hpe, h⟩
      obtain ⟨rfl, rfl⟩ := pair_inj.mp hpe
      refine ⟨x, y, rfl, ?_⟩
      rcases h with h1 | h2 | ⟨h1, h2, h3⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨h1, h2,
          (hmemWnew (mem_sdiff.mpr ⟨hx, h1⟩) (mem_sdiff.mpr ⟨hy, h2⟩)).mp h3⟩)
  exact hEq ▸ hExt

/-- On elements of a transitive set `t`, `nextWellOrder a t Wt` agrees with `Wt`. -/
lemma nextWellOrder_endExtend {a t Wt x y : ZFSet.{u}}
    (ht : t.IsTransitive) (hx : x ∈ t) (hy : y ∈ t) :
    pair x y ∈ nextWellOrder a t Wt ↔ pair x y ∈ Wt := by
  have hx' : x ∈ relDefinablePowerset (a : ZFClass.{u}) t :=
    definablePowerset_subset_relDefinablePowerset _ _ (ht.subset_definablePowerset hx)
  have hy' : y ∈ relDefinablePowerset (a : ZFClass.{u}) t :=
    definablePowerset_subset_relDefinablePowerset _ _ (ht.subset_definablePowerset hy)
  simp only [nextWellOrder, mem_sep, pair_mem_prod, hx', hy', true_and]
  constructor
  · rintro ⟨a', b', hp, h⟩
    obtain ⟨rfl, rfl⟩ := pair_inj.mp hp
    rcases h with ⟨_, _, hw⟩ | ⟨_, hyn⟩ | ⟨hxn, _, _⟩
    · exact hw
    · exact (hyn hy).elim
    · exact (hxn hx).elim
  · intro hw
    exact ⟨x, y, rfl, Or.inl ⟨hx, hy, hw⟩⟩

lemma nextWellOrder_lt_of_mem_not_mem {a t Wt x y : ZFSet.{u}}
    (ht : t.IsTransitive) (hx : x ∈ t)
    (hy : y ∈ relDefinablePowerset (a : ZFClass.{u}) t) (hyn : y ∉ t) :
    pair x y ∈ nextWellOrder a t Wt := by
  have hx' : x ∈ relDefinablePowerset (a : ZFClass.{u}) t :=
    definablePowerset_subset_relDefinablePowerset _ _ (ht.subset_definablePowerset hx)
  simp only [nextWellOrder, mem_sep, pair_mem_prod, hx', hy, true_and]
  exact ⟨x, y, rfl, Or.inr (Or.inl ⟨hx, hyn⟩)⟩

end ZFSet

end
