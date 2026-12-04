module

public import PaperLib.Order.Filter.BoundedUltralimit
public import PaperLib.Order.Filter.FubiniSum
public import Mathlib.Data.PNat.Prime
public import Mathlib.Order.Antichain

/-!
# Weak Relational Extensions, Divisibility on $\beta\alpha$, and Self-Divisibility

This module develops weak relational extensions `Ultrafilter.WeakRelExt` and strict self-relations
`Ultrafilter.StrictRelSelf` on ultrafilters, together with their specialization to divisibility
(`Ultrafilter.DvdRel` and `Ultrafilter.StrictlyDividesSelf`):

1. **Weak relational extensions**: `Ultrafilter.WeakRelExt r p q` holds iff every $A \in p$ and
   $B \in q$ contain $a \in A, b \in B$ with $r(a, b)$, equivalently iff $p$ and $q$ admit a
   coupling ultrafilter $w$ on $\alpha \times \beta$ concentrating on $\{z \mid r(z_1, z_2)\}$.
   We establish reflexivity, transitivity / composition, monotonicity, map pushforward, and
   principal-ultrafilter evaluations.
2. **Strict self-relations and antichain duality**: `Ultrafilter.StrictRelSelf r p` holds iff
   every $A \in p$ contains distinct $a \ne b$ with $r(a, b)$, equivalently iff $p$ contains no
   $r$-antichain (`Ultrafilter.strictRelSelf_iff_not_exists_isAntichain`), forcing $p$ to be free.
3. **Divisibility specialization and $\mathbb{N}_+$ witnesses**: specialization `Ultrafilter.DvdRel`
   and `Ultrafilter.StrictlyDividesSelf` for `[Dvd α]`, together with concrete $\mathbb{N}_+$
   witnesses contrasting a free ultrafilter on the primes (which contains an antichain and does not
   strictly divide itself) with a free ultrafilter on $\{2^k \mid k \in \mathbb{N}_+\}$ (which
   strictly divides itself and contains no antichain).

## Main declarations

- `Ultrafilter.WeakRelExt`, `Ultrafilter.weakRelExt_iff_forall_mem_left`,
  `Ultrafilter.weakRelExt_iff_forall_mem_right`, `Ultrafilter.weakRelExt_iff_exists_prod`,
  `Ultrafilter.WeakRelExt.refl`, `Ultrafilter.WeakRelExt.trans`: weak relational extensions and
  coupling characterizations.
- `Ultrafilter.StrictRelSelf`, `Ultrafilter.strictRelSelf_iff_not_exists_isAntichain`,
  `Ultrafilter.StrictRelSelf.isFree`, `Ultrafilter.StrictRelSelf.weakRelExt`,
  `Ultrafilter.StrictRelSelf.mono`: strict self-relations and antichain duality.
- `Ultrafilter.DvdRel`, `Ultrafilter.StrictlyDividesSelf`,
  `Ultrafilter.strictlyDividesSelf_iff_not_exists_isAntichain`,
  `Ultrafilter.exists_isFree_prime_not_strictlyDividesSelf`,
  `Ultrafilter.exists_isFree_pow_two_strictlyDividesSelf`: divisibility extensions and
  $\mathbb{N}_+$ prime-versus-power witnesses.
-/

public section

open Filter Set

namespace Ultrafilter

section WeakRelExt

variable {α β γ α' β' : Type*}

/-- The weak relational extension of `r : α → β → Prop` to ultrafilters `p : Ultrafilter α`
and `q : Ultrafilter β`: every `A ∈ p` and `B ∈ q` contain `a ∈ A` and `b ∈ B` with `r a b`. -/
@[expose]
def WeakRelExt (r : α → β → Prop) (p : Ultrafilter α) (q : Ultrafilter β) : Prop :=
  ∀ A ∈ p, ∀ B ∈ q, ∃ a ∈ A, ∃ b ∈ B, r a b

/-- Definitional unfolding of `Ultrafilter.WeakRelExt`. -/
theorem weakRelExt_def (r : α → β → Prop) (p : Ultrafilter α) (q : Ultrafilter β) :
    WeakRelExt r p q = (∀ A ∈ p, ∀ B ∈ q, ∃ a ∈ A, ∃ b ∈ B, r a b) :=
  rfl

/-- Logical equivalence characterization of `Ultrafilter.WeakRelExt`. -/
@[grind =]
theorem weakRelExt_iff {r : α → β → Prop} {p : Ultrafilter α} {q : Ultrafilter β} :
    WeakRelExt r p q ↔ ∀ A ∈ p, ∀ B ∈ q, ∃ a ∈ A, ∃ b ∈ B, r a b :=
  Iff.rfl

/-- Left-image characterization of `Ultrafilter.WeakRelExt`: `WeakRelExt r p q` holds iff for
every `A ∈ p`, the set `{b : β | ∃ a ∈ A, r a b}` belongs to `q`. -/
theorem weakRelExt_iff_forall_mem_left {r : α → β → Prop} {p : Ultrafilter α}
    {q : Ultrafilter β} :
    WeakRelExt r p q ↔ ∀ A ∈ p, {b : β | ∃ a ∈ A, r a b} ∈ q := by
  refine ⟨fun h A hA ↦ ?_, fun h A hA B hB ↦ ?_⟩
  · by_contra hnot
    have hB : {b : β | ∃ a ∈ A, r a b}ᶜ ∈ q := compl_mem_iff_notMem.mpr hnot
    obtain ⟨a, haA, b, hbB, hr⟩ := h A hA _ hB
    exact hbB ⟨a, haA, hr⟩
  · obtain ⟨b, hbB, a, haA, hr⟩ := Filter.nonempty_of_mem (Filter.inter_mem hB (h A hA))
    exact ⟨a, haA, b, hbB, hr⟩

/-- Right-preimage characterization of `Ultrafilter.WeakRelExt`: `WeakRelExt r p q` holds iff for
every `B ∈ q`, the set `{a : α | ∃ b ∈ B, r a b}` belongs to `p`. -/
theorem weakRelExt_iff_forall_mem_right {r : α → β → Prop} {p : Ultrafilter α}
    {q : Ultrafilter β} :
    WeakRelExt r p q ↔ ∀ B ∈ q, {a : α | ∃ b ∈ B, r a b} ∈ p := by
  refine ⟨fun h B hB ↦ ?_, fun h A hA B hB ↦ ?_⟩
  · by_contra hnot
    have hA : {a : α | ∃ b ∈ B, r a b}ᶜ ∈ p := compl_mem_iff_notMem.mpr hnot
    obtain ⟨a, haA, b, hbB, hr⟩ := h _ hA B hB
    exact haA ⟨b, hbB, hr⟩
  · obtain ⟨a, haA, b, hbB, hr⟩ := Filter.nonempty_of_mem (Filter.inter_mem hA (h B hB))
    exact ⟨a, haA, b, hbB, hr⟩

/-- Coupling characterization of `Ultrafilter.WeakRelExt`: `WeakRelExt r p q` holds iff there
exists a coupling ultrafilter `w : Ultrafilter (α × β)` projecting to `p` and `q` and concentrating
on `{z : α × β | r z.1 z.2}`. -/
theorem weakRelExt_iff_exists_prod {r : α → β → Prop} {p : Ultrafilter α} {q : Ultrafilter β} :
    WeakRelExt r p q ↔
      ∃ w : Ultrafilter (α × β),
        w.map Prod.fst = p ∧ w.map Prod.snd = q ∧ {z : α × β | r z.1 z.2} ∈ w := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · let R : Set (α × β) := {z : α × β | r z.1 z.2}
    let G : Filter (α × β) :=
      Filter.comap Prod.fst (p : Filter α) ⊓ Filter.comap Prod.snd (q : Filter β)
    have hne : Filter.NeBot (G ⊓ Filter.principal R) := by
      rw [Filter.inf_principal_neBot_iff]
      intro U hU
      rw [Filter.mem_inf_iff] at hU
      rcases hU with ⟨U₁, hU₁, U₂, hU₂, rfl⟩
      rw [Filter.mem_comap] at hU₁ hU₂
      rcases hU₁ with ⟨A, hA, hAsub⟩
      rcases hU₂ with ⟨B, hB, hBsub⟩
      obtain ⟨a, haA, b, hbB, hr⟩ := h A hA B hB
      exact ⟨(a, b), ⟨hAsub haA, hBsub hbB⟩, hr⟩
    let _ := hne
    obtain ⟨w, hw⟩ := Ultrafilter.exists_le (G ⊓ Filter.principal R)
    refine ⟨w, ?_, ?_, ?_⟩
    · exact Ultrafilter.eq_of_le
        (Filter.map_le_iff_le_comap.mpr (hw.trans (inf_le_left.trans inf_le_left)))
    · exact Ultrafilter.eq_of_le
        (Filter.map_le_iff_le_comap.mpr (hw.trans (inf_le_left.trans inf_le_right)))
    · exact (hw.trans inf_le_right) (Filter.mem_principal_self R)
  · rintro ⟨w, hfst, hsnd, hR⟩ A hA B hB
    have hA' : Prod.fst ⁻¹' A ∈ w := by rwa [← Ultrafilter.mem_map, hfst]
    have hB' : Prod.snd ⁻¹' B ∈ w := by rwa [← Ultrafilter.mem_map, hsnd]
    obtain ⟨⟨a, b⟩, haA, hbB, hr⟩ := Filter.nonempty_of_mem
      (Filter.inter_mem hA' (Filter.inter_mem hB' hR))
    exact ⟨a, haA, b, hbB, hr⟩

/-- If `r` holds on a member of the Fubini product `p.fubiniProd q`, then `WeakRelExt r p q`. -/
theorem WeakRelExt.of_mem_fubiniProd {r : α → β → Prop} {p : Ultrafilter α} {q : Ultrafilter β}
    (h : {z : α × β | r z.1 z.2} ∈ p.fubiniProd q) : WeakRelExt r p q :=
  weakRelExt_iff_exists_prod.mpr
    ⟨p.fubiniProd q, map_fst_fubiniProd p q, map_snd_fubiniProd p q, h⟩

/-- Reflexivity of `WeakRelExt` for any reflexive relation. -/
theorem WeakRelExt.refl {r : α → α → Prop} [Std.Refl r] (p : Ultrafilter α) :
    WeakRelExt r p p := by
  intro A hA B hB
  obtain ⟨a, haA, haB⟩ := Filter.nonempty_of_mem (Filter.inter_mem hA hB)
  exact ⟨a, haA, a, haB, Std.Refl.refl a⟩

/-- Composition of `WeakRelExt` along compatible relations. -/
theorem WeakRelExt.comp {r₁ : α → β → Prop} {r₂ : β → γ → Prop} {r₃ : α → γ → Prop}
    (h : ∀ ⦃a b c⦄, r₁ a b → r₂ b c → r₃ a c) {p : Ultrafilter α} {q : Ultrafilter β}
    {s : Ultrafilter γ} (hpq : WeakRelExt r₁ p q) (hqs : WeakRelExt r₂ q s) :
    WeakRelExt r₃ p s := by
  rw [weakRelExt_iff_forall_mem_left] at hpq hqs ⊢
  intro A hA
  refine Filter.mem_of_superset (hqs {b : β | ∃ a ∈ A, r₁ a b} (hpq A hA)) ?_
  rintro c ⟨b, ⟨a, haA, hab⟩, hbc⟩
  exact ⟨a, haA, h hab hbc⟩

/-- Transitivity of `WeakRelExt` for any transitive relation. -/
theorem WeakRelExt.trans {r : α → α → Prop} [IsTrans α r] {p q s : Ultrafilter α}
    (hpq : WeakRelExt r p q) (hqs : WeakRelExt r q s) : WeakRelExt r p s :=
  hpq.comp (fun _ _ _ hab hbc ↦ _root_.trans hab hbc) hqs

/-- Monotonicity of `WeakRelExt` under pointwise implication of relations. -/
theorem WeakRelExt.mono {r₁ r₂ : α → β → Prop} (h : ∀ ⦃a b⦄, r₁ a b → r₂ a b)
    {p : Ultrafilter α} {q : Ultrafilter β} (hpq : WeakRelExt r₁ p q) : WeakRelExt r₂ p q :=
  fun A hA B hB ↦
    let ⟨a, haA, b, hbB, hr⟩ := hpq A hA B hB
    ⟨a, haA, b, hbB, h hr⟩

/-- Equivalence characterizing `WeakRelExt` on pushforward ultrafilters. -/
theorem weakRelExt_map_iff (r' : α' → β' → Prop) (f : α → α') (g : β → β')
    (p : Ultrafilter α) (q : Ultrafilter β) :
    WeakRelExt r' (p.map f) (q.map g) ↔ WeakRelExt (fun a b ↦ r' (f a) (g b)) p q := by
  refine ⟨fun h A hA B hB ↦ ?_, fun h A' hA' B' hB' ↦ ?_⟩
  · have hA' : f '' A ∈ p.map f := by
      rw [Ultrafilter.mem_map]
      exact Filter.mem_of_superset hA (Set.subset_preimage_image f A)
    have hB' : g '' B ∈ q.map g := by
      rw [Ultrafilter.mem_map]
      exact Filter.mem_of_superset hB (Set.subset_preimage_image g B)
    obtain ⟨_, ⟨a, haA, rfl⟩, _, ⟨b, hbB, rfl⟩, hr⟩ := h _ hA' _ hB'
    exact ⟨a, haA, b, hbB, hr⟩
  · rw [Ultrafilter.mem_map] at hA' hB'
    obtain ⟨a, ha, b, hb, hr⟩ := h _ hA' _ hB'
    exact ⟨f a, ha, g b, hb, hr⟩

/-- Preservation of `WeakRelExt` under compatible pushforwards. -/
theorem WeakRelExt.map {r : α → β → Prop} {r' : α' → β' → Prop} {f : α → α'} {g : β → β'}
    (h : ∀ ⦃a b⦄, r a b → r' (f a) (g b)) {p : Ultrafilter α} {q : Ultrafilter β}
    (hpq : WeakRelExt r p q) : WeakRelExt r' (p.map f) (q.map g) :=
  (weakRelExt_map_iff r' f g p q).mpr (hpq.mono h)

/-- Principal-ultrafilter evaluation of `WeakRelExt` on both sides. -/
@[simp]
theorem pure_weakRelExt_pure (r : α → β → Prop) (a : α) (b : β) :
    WeakRelExt r (pure a) (pure b) ↔ r a b := by
  refine ⟨fun h ↦ ?_, fun hr A hA B hB ↦ ⟨a, hA, b, hB, hr⟩⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := h {a} rfl {b} rfl
  rw [Set.mem_singleton_iff] at hx hy
  subst hx hy
  exact hxy

/-- Left principal-ultrafilter characterization of `WeakRelExt`. -/
theorem pure_weakRelExt_iff (r : α → β → Prop) (a : α) (q : Ultrafilter β) :
    WeakRelExt r (pure a) q ↔ {b : β | r a b} ∈ q := by
  rw [weakRelExt_iff_forall_mem_left]
  refine ⟨fun h ↦ ?_, fun h A hA ↦ ?_⟩
  · simpa only [Set.mem_singleton_iff, exists_eq_left] using h {a} rfl
  · refine Filter.mem_of_superset h fun b hb ↦ ⟨a, hA, hb⟩

/-- Right principal-ultrafilter characterization of `WeakRelExt`. -/
theorem weakRelExt_pure_iff (r : α → β → Prop) (p : Ultrafilter α) (b : β) :
    WeakRelExt r p (pure b) ↔ {a : α | r a b} ∈ p := by
  rw [weakRelExt_iff_forall_mem_right]
  refine ⟨fun h ↦ ?_, fun h B hB ↦ ?_⟩
  · simpa only [Set.mem_singleton_iff, exists_eq_left] using h {b} rfl
  · refine Filter.mem_of_superset h fun a ha ↦ ⟨b, hB, ha⟩

end WeakRelExt

section StrictRelSelf

variable {α : Type*}

/-- An ultrafilter `p : Ultrafilter α` satisfies `StrictRelSelf r p` if every member `A ∈ p`
contains two distinct elements `a ≠ b` with `r a b`. -/
@[expose]
def StrictRelSelf (r : α → α → Prop) (p : Ultrafilter α) : Prop :=
  ∀ A ∈ p, ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ r a b

/-- Definitional unfolding of `Ultrafilter.StrictRelSelf`. -/
theorem strictRelSelf_def (r : α → α → Prop) (p : Ultrafilter α) :
    StrictRelSelf r p = (∀ A ∈ p, ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ r a b) :=
  rfl

/-- Logical equivalence characterization of `Ultrafilter.StrictRelSelf`. -/
@[grind =]
theorem strictRelSelf_iff {r : α → α → Prop} {p : Ultrafilter α} :
    StrictRelSelf r p ↔ ∀ A ∈ p, ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ r a b :=
  Iff.rfl

/-- Antichain duality for `Ultrafilter.StrictRelSelf`: `StrictRelSelf r p` holds if and only if
no member `A ∈ p` is an `r`-antichain. -/
theorem strictRelSelf_iff_not_exists_isAntichain (r : α → α → Prop) (p : Ultrafilter α) :
    StrictRelSelf r p ↔ ¬ ∃ A ∈ p, IsAntichain r A := by
  simp only [StrictRelSelf, IsAntichain, Set.Pairwise, Pi.compl_apply, compl_iff_not]
  push Not
  rfl

/-- No principal ultrafilter `pure a` satisfies `StrictRelSelf r`. -/
theorem not_strictRelSelf_pure (r : α → α → Prop) (a : α) : ¬ StrictRelSelf r (pure a) := by
  rw [strictRelSelf_iff_not_exists_isAntichain, not_not]
  exact ⟨{a}, Ultrafilter.mem_pure.mpr rfl, IsAntichain.singleton⟩

/-- Every ultrafilter satisfying `StrictRelSelf r p` is free. -/
theorem StrictRelSelf.isFree {r : α → α → Prop} {p : Ultrafilter α} (hp : StrictRelSelf r p) :
    p.IsFree := by
  rw [isFree_iff_notMem_of_finite]
  intro F hF hFmem
  obtain ⟨a, _, ha⟩ := Ultrafilter.eq_pure_of_finite_mem hF hFmem
  exact not_strictRelSelf_pure r a (ha ▸ hp)

/-- Any ultrafilter satisfying `StrictRelSelf r p` is weakly self-related under `r`. -/
theorem StrictRelSelf.weakRelExt {r : α → α → Prop} {p : Ultrafilter α}
    (hp : StrictRelSelf r p) : WeakRelExt r p p := fun A hA B hB ↦
  let ⟨a, ha, b, hb, _, hr⟩ := hp (A ∩ B) (Filter.inter_mem hA hB)
  ⟨a, ha.1, b, hb.2, hr⟩

/-- Monotonicity of `StrictRelSelf` under pointwise implication of relations. -/
theorem StrictRelSelf.mono {r₁ r₂ : α → α → Prop} (h : ∀ ⦃a b⦄, r₁ a b → r₂ a b)
    {p : Ultrafilter α} (hp : StrictRelSelf r₁ p) : StrictRelSelf r₂ p := fun A hA ↦
  let ⟨a, ha, b, hb, hne, hr⟩ := hp A hA
  ⟨a, ha, b, hb, hne, h hr⟩

end StrictRelSelf

section DvdRel

variable {α : Type*}

/-- Weak extension of the divisibility relation `(· ∣ ·)` to ultrafilters on `α`: `DvdRel p q`
holds iff every `A ∈ p` and `B ∈ q` contain `a ∈ A, b ∈ B` with `a ∣ b`. -/
@[expose]
def DvdRel [Dvd α] (p q : Ultrafilter α) : Prop :=
  WeakRelExt (· ∣ ·) p q

/-- Definitional unfolding of `Ultrafilter.DvdRel` via `Ultrafilter.WeakRelExt`. -/
theorem dvdRel_def [Dvd α] (p q : Ultrafilter α) :
    DvdRel p q = WeakRelExt (· ∣ ·) p q :=
  rfl

/-- Logical equivalence characterization of `Ultrafilter.DvdRel`. -/
@[grind =]
theorem dvdRel_iff [Dvd α] {p q : Ultrafilter α} :
    DvdRel p q ↔ ∀ A ∈ p, ∀ B ∈ q, ∃ a ∈ A, ∃ b ∈ B, a ∣ b :=
  Iff.rfl

/-- Left-multiple characterization of `Ultrafilter.DvdRel`. -/
theorem dvdRel_iff_forall_mem_left [Dvd α] {p q : Ultrafilter α} :
    DvdRel p q ↔ ∀ A ∈ p, {b : α | ∃ a ∈ A, a ∣ b} ∈ q :=
  weakRelExt_iff_forall_mem_left

/-- Right-divisor characterization of `Ultrafilter.DvdRel`. -/
theorem dvdRel_iff_forall_mem_right [Dvd α] {p q : Ultrafilter α} :
    DvdRel p q ↔ ∀ B ∈ q, {a : α | ∃ b ∈ B, a ∣ b} ∈ p :=
  weakRelExt_iff_forall_mem_right

/-- Coupling characterization of `Ultrafilter.DvdRel`. -/
theorem dvdRel_iff_exists_prod [Dvd α] {p q : Ultrafilter α} :
    DvdRel p q ↔
      ∃ w : Ultrafilter (α × α),
        w.map Prod.fst = p ∧ w.map Prod.snd = q ∧ {z : α × α | z.1 ∣ z.2} ∈ w :=
  weakRelExt_iff_exists_prod

/-- Reflexivity of `Ultrafilter.DvdRel` when divisibility is reflexive (in particular on any
`Monoid`). -/
theorem DvdRel.refl [Dvd α] [Std.Refl (Dvd.dvd : α → α → Prop)] (p : Ultrafilter α) :
    DvdRel p p :=
  WeakRelExt.refl p

/-- Transitivity of `Ultrafilter.DvdRel` when divisibility is transitive (in particular on any
`Semigroup`). -/
theorem DvdRel.trans [Dvd α] [IsTrans α (Dvd.dvd : α → α → Prop)] {p q s : Ultrafilter α}
    (hpq : DvdRel p q) (hqs : DvdRel q s) : DvdRel p s :=
  WeakRelExt.trans hpq hqs

/-- Principal-ultrafilter evaluation of `Ultrafilter.DvdRel` on both sides. -/
@[simp]
theorem pure_dvdRel_pure [Dvd α] (a b : α) :
    DvdRel (pure a) (pure b) ↔ a ∣ b :=
  pure_weakRelExt_pure (· ∣ ·) a b

/-- Left principal-ultrafilter characterization of `Ultrafilter.DvdRel`. -/
theorem pure_dvdRel_iff [Dvd α] (a : α) (q : Ultrafilter α) :
    DvdRel (pure a) q ↔ {b : α | a ∣ b} ∈ q :=
  pure_weakRelExt_iff (· ∣ ·) a q

/-- Right principal-ultrafilter characterization of `Ultrafilter.DvdRel`. -/
theorem dvdRel_pure_iff [Dvd α] (p : Ultrafilter α) (b : α) :
    DvdRel p (pure b) ↔ {a : α | a ∣ b} ∈ p :=
  weakRelExt_pure_iff (· ∣ ·) p b

/-- Characterization of `DvdRel p (pure 1)` in terms of divisors of `1`. -/
theorem dvdRel_one [Dvd α] [One α] (p : Ultrafilter α) :
    DvdRel p (pure (1 : α)) ↔ {a : α | a ∣ 1} ∈ p :=
  dvdRel_pure_iff p 1

/-- In a commutative monoid, `DvdRel p (pure 1)` holds if and only if `p` concentrates on
units. -/
theorem dvdRel_one_iff_isUnit [CommMonoid α] (p : Ultrafilter α) :
    DvdRel p (pure (1 : α)) ↔ {a : α | IsUnit a} ∈ p := by
  rw [dvdRel_one]
  simp only [isUnit_iff_dvd_one]

/-- In any monoid, `pure 1` divides every ultrafilter under `Ultrafilter.DvdRel`. -/
theorem one_dvdRel [Monoid α] (q : Ultrafilter α) : DvdRel (pure (1 : α)) q := by
  rw [pure_dvdRel_iff]
  exact Filter.Eventually.of_forall one_dvd

/-- In any `MonoidWithZero`, every ultrafilter divides `pure 0` under `Ultrafilter.DvdRel`. -/
theorem dvdRel_zero [MonoidWithZero α] (p : Ultrafilter α) : DvdRel p (pure (0 : α)) := by
  rw [dvdRel_pure_iff]
  exact Filter.Eventually.of_forall dvd_zero

/-- Preservation of `Ultrafilter.DvdRel` under divisibility-preserving maps. -/
theorem dvdRel_map_of_dvd {β : Type*} [Dvd α] [Dvd β] {f g : α → β}
    (h : ∀ ⦃a b : α⦄, a ∣ b → f a ∣ g b) {p q : Ultrafilter α} (hpq : DvdRel p q) :
    DvdRel (p.map f) (q.map g) :=
  WeakRelExt.map h hpq

/-- Preservation of `Ultrafilter.DvdRel` under monoid homomorphisms. -/
theorem dvdRel_map_hom {β F : Type*} [Monoid α] [Monoid β] [FunLike F α β]
    [MonoidHomClass F α β] (f : F) {p q : Ultrafilter α} (hpq : DvdRel p q) :
    DvdRel (p.map f) (q.map f) :=
  dvdRel_map_of_dvd (fun _ _ hab ↦ map_dvd f hab) hpq

/-- An ultrafilter `p : Ultrafilter α` *strictly divides itself* (`StrictlyDividesSelf p`) if
every member `A ∈ p` contains two distinct elements `a ≠ b` with `a ∣ b`. -/
@[expose]
def StrictlyDividesSelf [Dvd α] (p : Ultrafilter α) : Prop :=
  StrictRelSelf (· ∣ ·) p

/-- Definitional unfolding of `Ultrafilter.StrictlyDividesSelf` via `Ultrafilter.StrictRelSelf`.
-/
theorem strictlyDividesSelf_def [Dvd α] (p : Ultrafilter α) :
    StrictlyDividesSelf p = StrictRelSelf (· ∣ ·) p :=
  rfl

/-- Logical equivalence characterization of `Ultrafilter.StrictlyDividesSelf`. -/
@[grind =]
theorem strictlyDividesSelf_iff [Dvd α] {p : Ultrafilter α} :
    StrictlyDividesSelf p ↔ ∀ A ∈ p, ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a ∣ b :=
  Iff.rfl

/-- Antichain duality for `Ultrafilter.StrictlyDividesSelf`: an ultrafilter strictly divides
itself if and only if it contains no divisibility antichain. -/
theorem strictlyDividesSelf_iff_not_exists_isAntichain [Dvd α] (p : Ultrafilter α) :
    StrictlyDividesSelf p ↔ ¬ ∃ A ∈ p, IsAntichain (· ∣ ·) A :=
  strictRelSelf_iff_not_exists_isAntichain (· ∣ ·) p

/-- No principal ultrafilter `pure a` strictly divides itself. -/
theorem not_strictlyDividesSelf_pure [Dvd α] (a : α) : ¬ StrictlyDividesSelf (pure a) :=
  not_strictRelSelf_pure (· ∣ ·) a

/-- Any ultrafilter satisfying `StrictlyDividesSelf p` is free. -/
theorem StrictlyDividesSelf.isFree [Dvd α] {p : Ultrafilter α} (hp : StrictlyDividesSelf p) :
    p.IsFree :=
  StrictRelSelf.isFree hp

/-- Any ultrafilter satisfying `StrictlyDividesSelf p` satisfies `DvdRel p p`. -/
theorem StrictlyDividesSelf.dvdRel [Dvd α] {p : Ultrafilter α} (hp : StrictlyDividesSelf p) :
    DvdRel p p :=
  StrictRelSelf.weakRelExt hp

end DvdRel

section PNatWitnesses

private theorem pnat_infinite_div : Infinite ℕ+ :=
  Infinite.of_injective Nat.succPNat Nat.succPNat_injective

private theorem isFree_map_div {α β : Type*} {p : Ultrafilter α} (hp : p.IsFree) {f : α → β}
    (hf : Function.Injective f) : (p.map f).IsFree := by
  rw [isFree_iff_compl_mem_of_finite] at hp ⊢
  intro s hs
  rw [Ultrafilter.mem_map]
  simpa only [Set.preimage_compl] using hp (f ⁻¹' s) (hs.preimage hf.injOn)

/-- The set `{p : ℕ+ | p.Prime}` of prime positive integers is a divisibility antichain. -/
theorem isAntichain_dvd_pnat_prime : IsAntichain (· ∣ ·) {p : ℕ+ | p.Prime} := by
  intro p hp q hq hne hdvd
  rcases (PNat.dvd_prime hq).mp hdvd with rfl | rfl
  · exact PNat.not_prime_one hp
  · exact hne rfl

/-- Negative $\mathbb{N}_+$ witness for self-divisibility: there exists a free ultrafilter on
$\mathbb{N}_+$ concentrated on the primes, and hence not strictly dividing itself. -/
theorem exists_isFree_prime_not_strictlyDividesSelf :
    ∃ u : Ultrafilter ℕ+, u.IsFree ∧ {p : ℕ+ | p.Prime} ∈ u ∧ ¬ u.StrictlyDividesSelf := by
  let P : Set ℕ+ := {p : ℕ+ | p.Prime}
  have hP_inf : P.Infinite := by
    refine Set.infinite_of_injective_forall_mem Nat.Primes.coe_pnat_injective ?_
    intro p
    exact p.property
  have hne : Filter.NeBot (Filter.cofinite ⊓ Filter.principal P) := by
    rw [Filter.inf_principal_neBot_iff]
    intro A hA
    rw [Filter.mem_cofinite] at hA
    obtain ⟨x, hxP, hxA⟩ := (hP_inf.sdiff hA).nonempty
    exact ⟨x, not_not.mp hxA, hxP⟩
  let _ := hne
  obtain ⟨u, hu⟩ := Ultrafilter.exists_le (Filter.cofinite ⊓ Filter.principal P)
  have hu_free : u.IsFree := (isFree_iff u).mpr (hu.trans inf_le_left)
  have hu_P : P ∈ u := (hu.trans inf_le_right) (Filter.mem_principal_self P)
  have hnot : ¬ u.StrictlyDividesSelf := by
    rw [strictlyDividesSelf_iff_not_exists_isAntichain, not_not]
    exact ⟨P, hu_P, isAntichain_dvd_pnat_prime⟩
  exact ⟨u, hu_free, hu_P, hnot⟩

/-- Any free ultrafilter on $\mathbb{N}_+$ containing `{(2 : ℕ+) ^ (k : ℕ) | k : ℕ+}` strictly
divides itself. -/
theorem strictlyDividesSelf_of_isFree_pow_two_mem {u : Ultrafilter ℕ+} (hu : u.IsFree)
    (hpow : {(2 : ℕ+) ^ (k : ℕ) | k : ℕ+} ∈ u) : u.StrictlyDividesSelf := by
  rw [strictlyDividesSelf_iff]
  intro A hA
  have hAT : A ∩ {(2 : ℕ+) ^ (k : ℕ) | k : ℕ+} ∈ u := Filter.inter_mem hA hpow
  obtain ⟨a, haA, k₁, hk₁⟩ := Filter.nonempty_of_mem hAT
  have hcompl : ({a} : Set ℕ+)ᶜ ∈ u :=
    (isFree_iff_compl_mem_of_finite u).mp hu {a} (Set.finite_singleton a)
  obtain ⟨b, ⟨hbA, k₂, hk₂⟩, hbne⟩ := Filter.nonempty_of_mem (Filter.inter_mem hAT hcompl)
  have hne : a ≠ b := Ne.symm (Set.mem_compl_singleton_iff.mp hbne)
  rcases le_total (k₁ : ℕ) (k₂ : ℕ) with hle | hle
  · refine ⟨a, haA, b, hbA, hne, ?_⟩
    rw [← hk₁, ← hk₂]
    exact pow_dvd_pow (2 : ℕ+) hle
  · refine ⟨b, hbA, a, haA, hne.symm, ?_⟩
    rw [← hk₁, ← hk₂]
    exact pow_dvd_pow (2 : ℕ+) hle

/-- Positive $\mathbb{N}_+$ witness for self-divisibility: there exists a free ultrafilter on
$\mathbb{N}_+$ concentrated on `{(2 : ℕ+) ^ (k : ℕ) | k : ℕ+}` that strictly divides itself (and
contains no divisibility antichain). -/
theorem exists_isFree_pow_two_strictlyDividesSelf :
    ∃ u : Ultrafilter ℕ+, u.IsFree ∧ {(2 : ℕ+) ^ (k : ℕ) | k : ℕ+} ∈ u ∧
      u.StrictlyDividesSelf := by
  let _ : Infinite ℕ+ := pnat_infinite_div
  let f : ℕ+ → ℕ+ := fun k ↦ (2 : ℕ+) ^ (k : ℕ)
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hval : (2 : ℕ) ^ (a : ℕ) = (2 : ℕ) ^ (b : ℕ) := by
      simpa only [f, PNat.pow_coe, PNat.val_ofNat] using congrArg (fun z : ℕ+ ↦ (z : ℕ)) hab
    exact PNat.coe_inj.mp ((Nat.pow_right_injective (by decide : 2 ≤ 2)) hval)
  let u : Ultrafilter ℕ+ := (Filter.hyperfilter ℕ+).map f
  have hu_free : u.IsFree := isFree_map_div (isFree_hyperfilter ℕ+) hf_inj
  have hpow : {(2 : ℕ+) ^ (k : ℕ) | k : ℕ+} ∈ u := by
    rw [Ultrafilter.mem_map]
    have huniv : f ⁻¹' {(2 : ℕ+) ^ (k : ℕ) | k : ℕ+} = Set.univ := by
      ext k
      exact ⟨fun _ ↦ Set.mem_univ k, fun _ ↦ ⟨k, rfl⟩⟩
    rw [huniv]
    exact Filter.univ_mem
  exact ⟨u, hu_free, hpow, strictlyDividesSelf_of_isFree_pow_two_mem hu_free hpow⟩

end PNatWitnesses

end Ultrafilter
