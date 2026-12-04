module

public import PaperLib.ModelTheory.MultiSorted.Preservation
import PaperLib.ModelTheory.MultiSorted.SandwichStep

/-!
# Multi-Sorted Directed Colimits of Homomorphisms and Positive Preservation

This module constructs directed systems (`IsMSHomDirectedSystem`) and directed colimits
(`MSHomDirectLimit`) of multi-sorted `L`-structures along arbitrary `L`-homomorphisms over an
arbitrary sort type `S : Type w` (allowing empty sort carriers unconditionally), establishes the
universal property for cocones of homomorphisms, proves smallness preservation, and proves
Ben-Yaacov's formula stabilization, positive existential reflection, existential eventual-stage
reflection, and universal/negative sentence preservation along homomorphism directed colimits,
together with nontrivial multi-sorted witnesses (including a genuinely non-injective system).

## Main declarations

- `PaperLib.FirstOrder.MSLanguage.IsMSHomDirectedSystem`,
  `PaperLib.FirstOrder.MSLanguage.natChainHom`:
  directed system predicate for multi-sorted `L`-homomorphisms and `ℕ`-chain homomorphisms.
- `PaperLib.FirstOrder.MSLanguage.msHomDirectLimitSetoid`,
  `PaperLib.FirstOrder.MSLanguage.MSHomDirectLimit`,
  `PaperLib.FirstOrder.MSLanguage.MSHomDirectLimit.ofStage`,
  `PaperLib.FirstOrder.MSLanguage.MSHomDirectLimit.of`,
  `PaperLib.FirstOrder.MSLanguage.MSHomDirectLimit.lift`,
  `PaperLib.FirstOrder.MSLanguage.MSHomDirectLimit.lift_comp_of`,
  `PaperLib.FirstOrder.MSLanguage.MSHomDirectLimit.lift_unique`,
  `PaperLib.FirstOrder.MSLanguage.MSHomDirectLimit.nonempty_of_forall_nonempty`,
  `PaperLib.FirstOrder.MSLanguage.MSHomDirectLimit.small`: homomorphism directed colimit carrier,
  canonical stage homomorphisms, universal cocone lift, sort nonemptiness, and smallness
  preservation.
- `PaperLib.FirstOrder.MSLanguage.MSHomDirectLimit.realize_term_of`,
  `PaperLib.FirstOrder.MSLanguage.MSHomDirectLimit.exists_stage_realize_of_isQF_iff`,
  `PaperLib.FirstOrder.MSLanguage.MSHomDirectLimit.realize_of_isPositiveExistential_iff`,
  `PaperLib.FirstOrder.MSLanguage.MSHomDirectLimit.realize_sentence_of_isPositiveExistential_iff`,
  `PaperLib.FirstOrder.MSLanguage.MSHomDirectLimit.exists_stage_realize_of_isExistential`,
  `PaperLib.FirstOrder.MSLanguage.MSHomDirectLimit.realize_of_isExistential_imp`,
  `PaperLib.FirstOrder.MSLanguage.MSHomDirectLimit.realize_sentence_of_isExistential_imp`,
  `PaperLib.FirstOrder.MSLanguage.MSHomDirectLimit.realize_sentence_of_isUniversal_of_cofinal`,
  `PaperLib.FirstOrder.MSLanguage.MSHomDirectLimit.realize_sentence_of_isUniversal`,
  `PaperLib.FirstOrder.MSLanguage.MSHomDirectLimit.realize_sentence_of_not_isExistential`:
  Ben-Yaacov Lemma 1.14 formula stabilization, positive existential stage reflection, existential
  reflection, and universal/negative preservation along homomorphism directed colimits.

## References

- I. Ben-Yaacov, *Positive Model Theory and Compact Abstract Theories*, J. Math. Logic **3**
  (2003), no. 1, 85–118, doi:10.1142/S0219061303000212.
- I. Ben-Yaacov and B. Poizat, *Fondements de la logique positive*, J. Symbolic Logic **72**
  (2007), no. 4, 1141–1162, doi:10.2178/jsl/1203350777.
- W. Hodges, *Model Theory*, Encyclopedia of Mathematics and its Applications, vol. 42,
  Cambridge University Press, 1993, doi:10.1017/CBO9780511551574.
-/

public section

section HomDirectedColimits

/- Explicit universe variables parameterize symbol, sort, index, and carrier universes. -/
universe u v w z₀ w₁ w₂ w' z₁

namespace PaperLib.FirstOrder.MSLanguage

open _root_.FirstOrder _root_.FirstOrder.MSLanguage
open scoped _root_.FirstOrder.MSLanguage

variable {S : Type w} {L : MSLanguage.{u, v, w} S}

/-- Compatibility predicate asserting that a family of multi-sorted `L`-homomorphisms
`f : ∀ i j, i ≤ j → G i →[L] G j` over a preordered index type `ι` forms a directed system
(identity on `i ≤ i` and functorial under composition `i ≤ j ≤ k`). -/
def IsMSHomDirectedSystem (L : MSLanguage.{u, v, w} S) {ι : Type z₀} [Preorder ι]
    (G : ι → S → Type w₁) [∀ i, L.MSStructure (G i)]
    (f : ∀ i j, i ≤ j → G i →[L] G j) : Prop :=
  (∀ i (hii : i ≤ i) s (x : G i s), f i i hii s x = x) ∧
    (∀ i j k (hij : i ≤ j) (hjk : j ≤ k) s (x : G i s),
      f j k hjk s (f i j hij s x) = f i k (hij.trans hjk) s x)

/-- Definitional characterization of `IsMSHomDirectedSystem`. -/
lemma isMSHomDirectedSystem_def {ι : Type z₀} [Preorder ι]
    (G : ι → S → Type w₁) [∀ i, L.MSStructure (G i)]
    (f : ∀ i j, i ≤ j → G i →[L] G j) :
    IsMSHomDirectedSystem L G f =
      ((∀ i (hii : i ≤ i) s (x : G i s), f i i hii s x = x) ∧
        (∀ i j k (hij : i ≤ j) (hjk : j ≤ k) s (x : G i s),
          f j k hjk s (f i j hij s x) = f i k (hij.trans hjk) s x)) := propext Iff.rfl

/-- `IsMSHomDirectedSystem` unfolds to reflexivity and transitivity of the transition
homomorphisms. -/
@[grind =] lemma isMSHomDirectedSystem_iff {ι : Type z₀} [Preorder ι]
    {G : ι → S → Type w₁} [∀ i, L.MSStructure (G i)]
    {f : ∀ i j, i ≤ j → G i →[L] G j} :
    IsMSHomDirectedSystem L G f ↔
      (∀ i (hii : i ≤ i) s (x : G i s), f i i hii s x = x) ∧
        (∀ i j k (hij : i ≤ j) (hjk : j ≤ k) s (x : G i s),
          f j k hjk s (f i j hij s x) = f i k (hij.trans hjk) s x) := Iff.rfl

/-- Canonical `ℕ`-chain transition homomorphisms built recursively from one-step homomorphisms
`step : ∀ n, G n →[L] G (n + 1)`. -/
@[expose] def natChainHom {G : ℕ → S → Type w₁} [∀ n, L.MSStructure (G n)]
    (step : ∀ n : ℕ, G n →[L] G (n + 1)) (m n : ℕ) (h : m ≤ n) : G m →[L] G n :=
  Nat.leRecOn h (@fun k g ↦ (step k).comp g) (Hom.id L _)

/-- Definitional unfolding of `natChainHom`. -/
lemma natChainHom_def {G : ℕ → S → Type w₁} [∀ n, L.MSStructure (G n)]
    (step : ∀ n : ℕ, G n →[L] G (n + 1)) (m n : ℕ) (h : m ≤ n) :
    natChainHom step m n h = Nat.leRecOn h (@fun k g ↦ (step k).comp g) (Hom.id L _) := rfl

/-- The diagonal transition homomorphism `natChainHom step n n` is `Hom.id`. -/
@[simp, grind =] lemma natChainHom_refl {G : ℕ → S → Type w₁} [∀ n, L.MSStructure (G n)]
    (step : ∀ n : ℕ, G n →[L] G (n + 1)) (n : ℕ) :
    natChainHom step n n (le_refl n) = Hom.id L (G n) := by
  simp [natChainHom, Nat.leRecOn_self]

/-- Advancing `natChainHom step m n` by one step composes with `step n`. -/
@[simp] lemma natChainHom_succ {G : ℕ → S → Type w₁} [∀ n, L.MSStructure (G n)]
    (step : ∀ n : ℕ, G n →[L] G (n + 1)) {m n : ℕ} (h : m ≤ n) :
    natChainHom step m (n + 1) (Nat.le_succ_of_le h) =
      (step n).comp (natChainHom step m n h) := by
  simp [natChainHom, Nat.leRecOn_succ h]

/-- `natChainHom step` always forms a directed system over `ℕ`. -/
lemma isMSHomDirectedSystem_natChainHom {G : ℕ → S → Type w₁} [∀ n, L.MSStructure (G n)]
    (step : ∀ n : ℕ, G n →[L] G (n + 1)) :
    IsMSHomDirectedSystem L G (natChainHom step) := by
  refine ⟨fun i hii s x ↦ by simp, fun i j k hij hjk s x ↦ ?_⟩
  induction hjk with
  | refl => simp
  | @step l hjl ih =>
    have hjl' : j ≤ l := hjl
    have htr : hij.trans (Nat.le_succ_of_le hjl') = Nat.le_succ_of_le (hij.trans hjl') := rfl
    rw [htr, natChainHom_succ step hjl', natChainHom_succ step (hij.trans hjl'),
      Hom.comp_apply, Hom.comp_apply, ih]

/-- Setoid gluing elements `(i, x)` and `(j, y)` of sort `s` along a homomorphism directed system
`(G, f)`. -/
@[expose, instance_reducible]
def msHomDirectLimitSetoid {ι : Type z₀} [Preorder ι] [IsDirectedOrder ι]
    (G : ι → S → Type w₁) [∀ i, L.MSStructure (G i)]
    (f : ∀ i j, i ≤ j → G i →[L] G j) (hf : IsMSHomDirectedSystem L G f) (s : S) :
    Setoid (Σ i : ι, G i s) where
  r p q := ∃ (k : ι) (hpk : p.1 ≤ k) (hqk : q.1 ≤ k), f p.1 k hpk s p.2 = f q.1 k hqk s q.2
  iseqv :=
    ⟨fun p ↦ ⟨p.1, le_rfl, le_rfl, rfl⟩,
      fun ⟨k, hpk, hqk, heq⟩ ↦ ⟨k, hqk, hpk, heq.symm⟩,
      fun {p q r} ⟨k₁, hpk₁, hqk₁, heq₁⟩ ⟨k₂, hqk₂, hrk₂, heq₂⟩ ↦ by
        obtain ⟨k, hk₁, hk₂⟩ := directed_of (· ≤ ·) k₁ k₂
        refine ⟨k, hpk₁.trans hk₁, hrk₂.trans hk₂, ?_⟩
        rw [← hf.2 p.1 k₁ k hpk₁ hk₁, heq₁, hf.2 q.1 k₁ k hqk₁ hk₁,
          ← hf.2 q.1 k₂ k hqk₂ hk₂, heq₂, hf.2 r.1 k₂ k hrk₂ hk₂]⟩

/-- Definitional characterization of the equivalence relation in `msHomDirectLimitSetoid`. -/
lemma msHomDirectLimitSetoid_def {ι : Type z₀} [Preorder ι] [IsDirectedOrder ι]
    (G : ι → S → Type w₁) [∀ i, L.MSStructure (G i)]
    (f : ∀ i j, i ≤ j → G i →[L] G j) (hf : IsMSHomDirectedSystem L G f) (s : S)
    (p q : Σ i : ι, G i s) :
    (msHomDirectLimitSetoid G f hf s).r p q ↔
      ∃ (k : ι) (hpk : p.1 ≤ k) (hqk : q.1 ≤ k), f p.1 k hpk s p.2 = f q.1 k hqk s q.2 := Iff.rfl

/-- Sort-indexed carrier family of the directed colimit of a homomorphism directed system `(G, f)`
(allowing empty sort carriers unconditionally). -/
@[expose] def MSHomDirectLimit {ι : Type z₀} [Preorder ι] [IsDirectedOrder ι]
    (G : ι → S → Type w₁) [∀ i, L.MSStructure (G i)]
    (f : ∀ i j, i ≤ j → G i →[L] G j) (hf : IsMSHomDirectedSystem L G f) (s : S) :
    Type (max z₀ w₁) :=
  Quotient (msHomDirectLimitSetoid G f hf s)

/-- Definitional unfolding of `MSHomDirectLimit`. -/
lemma msHomDirectLimit_def {ι : Type z₀} [Preorder ι] [IsDirectedOrder ι]
    (G : ι → S → Type w₁) [∀ i, L.MSStructure (G i)]
    (f : ∀ i j, i ≤ j → G i →[L] G j) (hf : IsMSHomDirectedSystem L G f) (s : S) :
    MSHomDirectLimit G f hf s = Quotient (msHomDirectLimitSetoid G f hf s) := rfl

namespace MSHomDirectLimit

variable {ι : Type z₀} [Preorder ι] [IsDirectedOrder ι]
  {G : ι → S → Type w₁} [∀ i, L.MSStructure (G i)]
  {f : ∀ i j, i ≤ j → G i →[L] G j} (hf : IsMSHomDirectedSystem L G f)

/-- Raw stage map sending `x : G i s` to its equivalence class in `MSHomDirectLimit G f hf s`. -/
@[expose] def ofStage (i : ι) (s : S) (x : G i s) : MSHomDirectLimit G f hf s :=
  Quotient.mk (msHomDirectLimitSetoid G f hf s) ⟨i, x⟩

/-- Definitional unfolding of `MSHomDirectLimit.ofStage`. -/
lemma ofStage_def (i : ι) (s : S) (x : G i s) :
    ofStage hf i s x = Quotient.mk (msHomDirectLimitSetoid G f hf s) ⟨i, x⟩ := rfl

/-- Transition homomorphisms commute with the raw stage maps `ofStage`. -/
@[simp, grind =] lemma ofStage_map {i j : ι} (hij : i ≤ j) (s : S) (x : G i s) :
    ofStage hf j s (f i j hij s x) = ofStage hf i s x :=
  Quotient.sound ⟨j, le_rfl, hij, hf.1 j le_rfl s _⟩

/-- Two elements from stages `i` and `j` agree in `MSHomDirectLimit` if and only if they have a
common image at some later stage `k`. -/
@[grind =] lemma ofStage_eq_ofStage_iff {i j : ι} {s : S} {x : G i s} {y : G j s} :
    ofStage hf i s x = ofStage hf j s y ↔
      ∃ (k : ι) (hik : i ≤ k) (hjk : j ≤ k), f i k hik s x = f j k hjk s y :=
  Quotient.eq

/-- Every element of `MSHomDirectLimit G f hf s` arises from some stage `i : ι`. -/
lemma exists_ofStage (s : S) (z : MSHomDirectLimit G f hf s) :
    ∃ (i : ι) (x : G i s), ofStage hf i s x = z := by
  obtain ⟨⟨i, x⟩, rfl⟩ := Quotient.exists_rep z
  exact ⟨i, x, rfl⟩

/-- Any finite tuple of elements in `MSHomDirectLimit G f hf` over `[Nonempty ι]` comes from a
common stage `i : ι`. -/
theorem exists_common_stage_fin [Nonempty ι] :
    ∀ {n : ℕ} {σ : Fin n → S} (xs : ∀ l, MSHomDirectLimit G f hf (σ l)),
      ∃ (i : ι) (ys : ∀ l, G i (σ l)), ∀ l, ofStage hf i (σ l) (ys l) = xs l
  | 0, _, _ =>
    let ⟨i₀⟩ := ‹Nonempty ι›
    ⟨i₀, fun l ↦ l.elim0, fun l ↦ l.elim0⟩
  | n + 1, σ, xs => by
    obtain ⟨i₀, y₀, hy₀⟩ := exists_ofStage hf (σ 0) (xs 0)
    obtain ⟨i₁, ys₁, hys₁⟩ := exists_common_stage_fin (σ := fun l ↦ σ l.succ) (fun l ↦ xs l.succ)
    obtain ⟨i, hi₀, hi₁⟩ := directed_of (· ≤ ·) i₀ i₁
    refine ⟨i, Fin.cases (f i₀ i hi₀ (σ 0) y₀) (fun l ↦ f i₁ i hi₁ (σ l.succ) (ys₁ l)),
      Fin.cases ?_ fun l ↦ ?_⟩
    · simp [hy₀]
    · simp [hys₁ l]

/-- Any valuation on `BVar Δ` in `MSHomDirectLimit G f hf` over `[Nonempty ι]` comes from a common
stage `i : ι`. -/
theorem exists_common_stage_bvar [Nonempty ι] :
    ∀ {Δ : List S} (xs : ∀ s, BVar Δ s → MSHomDirectLimit G f hf s),
      ∃ (i : ι) (ys : ∀ s, BVar Δ s → G i s), ∀ s u, ofStage hf i s (ys s u) = xs s u
  | [], _ =>
    let ⟨i₀⟩ := ‹Nonempty ι›
    Exists.intro i₀ (Exists.intro (fun _ u ↦ by cases u) (fun _ u ↦ by cases u))
  | s₀ :: Δ, xs => by
    obtain ⟨i₀, y₀, hy₀⟩ := exists_ofStage hf s₀ (xs s₀ .zero)
    obtain ⟨i₁, ys₁, hys₁⟩ := exists_common_stage_bvar (Δ := Δ) (fun s u ↦ xs s (.succ u))
    obtain ⟨i, hi₀, hi₁⟩ := directed_of (· ≤ ·) i₀ i₁
    refine ⟨i, fun s u ↦ match u with
      | .zero => f i₀ i hi₀ s₀ y₀
      | .succ w => f i₁ i hi₁ s (ys₁ s w), fun s u ↦ ?_⟩
    cases u with
    | zero => simp [hy₀]
    | succ w => simp [hys₁ s w]

/- Global `MSStructure` instance on `MSHomDirectLimit G f hf` over `[Nonempty ι]`. -/
/-- Canonical multi-sorted `L`-structure on the homomorphism directed colimit
`MSHomDirectLimit G f hf` of a nonempty directed system `(G, f)`. -/
noncomputable instance instMSStructure [Nonempty ι] :
    L.MSStructure (MSHomDirectLimit G f hf) where
  funMap {n σ s} fn xs := by
    classical
    let st := Classical.choose (exists_common_stage_fin hf xs)
    let ys := Classical.choose (Classical.choose_spec (exists_common_stage_fin hf xs))
    exact ofStage hf st s (MSStructure.funMap fn ys)
  relMap {n σ} R :=
    { xs | ∃ (i : ι) (ys : ∀ l, G i (σ l)),
        (∀ l, ofStage hf i (σ l) (ys l) = xs l) ∧ ys ∈ MSStructure.relMap R }

private lemma exists_upper_bound_fin {n : ℕ} (st i : ι) (ks : Fin n → ι) :
    ∃ m : ι, st ≤ m ∧ i ≤ m ∧ ∀ l : Fin n, ks l ≤ m := by
  obtain ⟨m₀, hst₀, hi₀⟩ := directed_of (· ≤ ·) st i
  have hfin : ∀ L_fin : List (Fin n), ∃ m : ι, m₀ ≤ m ∧ ∀ l ∈ L_fin, ks l ≤ m := by
    intro L_fin
    induction L_fin with
    | nil => exact ⟨m₀, le_rfl, fun _ hl ↦ nomatch hl⟩
    | cons l₀ tail ih =>
      obtain ⟨m₁, hm₀₁, htail⟩ := ih
      obtain ⟨m₂, hm₁₂, hkl⟩ := directed_of (· ≤ ·) m₁ (ks l₀)
      exact ⟨m₂, hm₀₁.trans hm₁₂, fun l hl ↦
        (List.mem_cons.mp hl).elim (· ▸ hkl) fun ht ↦ (htail l ht).trans hm₁₂⟩
  obtain ⟨m, hm₀m, hall⟩ := hfin (List.finRange n)
  exact ⟨m, hst₀.trans hm₀m, hi₀.trans hm₀m, fun l ↦ hall l (List.mem_finRange l)⟩

private lemma exists_upper_bound_bvar {Δ : List S} (i : ι) (ks : ∀ s, BVar Δ s → ι) :
    ∃ m : ι, i ≤ m ∧ ∀ s (u : BVar Δ s), ks s u ≤ m := by
  induction Δ with
  | nil => exact ⟨i, le_rfl, fun _ u ↦ by cases u⟩
  | cons s₀ Δ ih =>
    obtain ⟨m₀, him₀, htail⟩ := ih (fun s u ↦ ks s (.succ u))
    obtain ⟨m, hm₀m, hk₀m⟩ := directed_of (· ≤ ·) m₀ (ks s₀ .zero)
    refine ⟨m, him₀.trans hm₀m, fun s u ↦ ?_⟩
    cases u with
    | zero => exact hk₀m
    | succ w => exact (htail s w).trans hm₀m

/-- Interpreting a function symbol on stage-`i` elements in `MSHomDirectLimit` agrees with
applying `funMap` at stage `i`. -/
@[simp] lemma funMap_ofStage [Nonempty ι] (i : ι) {n : ℕ} {σ : Fin n → S} {s : S}
    (fn : L.Functions n σ s) (ys : ∀ l, G i (σ l)) :
    MSStructure.funMap (M := MSHomDirectLimit G f hf) fn
        (fun l ↦ ofStage hf i (σ l) (ys l)) =
      ofStage hf i s (MSStructure.funMap fn ys) := by
  classical
  let xs : ∀ l, MSHomDirectLimit G f hf (σ l) := fun l ↦ ofStage hf i (σ l) (ys l)
  let st := Classical.choose (exists_common_stage_fin hf xs)
  let zs := Classical.choose (Classical.choose_spec (exists_common_stage_fin hf xs))
  have hzs : ∀ l, ofStage hf st (σ l) (zs l) = ofStage hf i (σ l) (ys l) :=
    Classical.choose_spec (Classical.choose_spec (exists_common_stage_fin hf xs))
  dsimp only [MSStructure.funMap, instMSStructure]
  choose ks hstk hiks heqs using fun l ↦ (ofStage_eq_ofStage_iff hf).mp (hzs l)
  obtain ⟨m, hstm, him, hksm⟩ := exists_upper_bound_fin st i ks
  rw [← ofStage_map hf hstm, ← ofStage_map hf him, (f st m hstm).map_fun, (f i m him).map_fun]
  congr 1; congr 1; funext l
  rw [← hf.2 st (ks l) m (hstk l) (hksm l), heqs l, hf.2 i (ks l) m (hiks l) (hksm l)]

/-- A tuple of stage-`i` elements satisfies a relation symbol in `MSHomDirectLimit` if and only if
the tuple satisfies that relation symbol at some later stage `j ≥ i`. -/
lemma relMap_ofStage_iff [Nonempty ι] (i : ι) {n : ℕ} {σ : Fin n → S}
    (R : L.Relations n σ) (ys : ∀ l, G i (σ l)) :
    (fun l ↦ ofStage hf i (σ l) (ys l)) ∈ MSStructure.relMap (M := MSHomDirectLimit G f hf) R ↔
      ∃ (j : ι) (hij : i ≤ j), (fun l ↦ f i j hij (σ l) (ys l)) ∈ MSStructure.relMap R := by
  refine ⟨fun ⟨st, zs, hzs, hrm⟩ ↦ ?_, fun ⟨j, hij, hrm⟩ ↦ ?_⟩
  · choose ks hstk hiks heqs using fun l ↦ (ofStage_eq_ofStage_iff hf).mp (hzs l)
    obtain ⟨m, hstm, him, hksm⟩ := exists_upper_bound_fin st i ks
    have heq_m : (fun l ↦ f i m him (σ l) (ys l)) = (fun l ↦ f st m hstm (σ l) (zs l)) := by
      funext l
      rw [← hf.2 i (ks l) m (hiks l) (hksm l), ← heqs l, hf.2 st (ks l) m (hstk l) (hksm l)]
    refine ⟨m, him, ?_⟩
    rw [heq_m]
    exact (f st m hstm).map_rel R zs hrm
  · refine ⟨j, fun l ↦ f i j hij (σ l) (ys l), fun l ↦ ofStage_map hf hij (σ l) (ys l), hrm⟩

/-- Canonical multi-sorted `L`-homomorphism `G i →[L] MSHomDirectLimit G f hf` of stage `i`. -/
@[expose] noncomputable def of [Nonempty ι] (i : ι) : G i →[L] MSHomDirectLimit G f hf where
  toFun := ofStage hf i
  map_fun' fn ys := (funMap_ofStage hf i fn ys).symm
  map_rel' R ys hrm := (relMap_ofStage_iff hf i R ys).mpr ⟨i, le_rfl, by simpa [hf.1 i le_rfl]⟩

/-- The underlying map of `MSHomDirectLimit.of hf i` is `ofStage hf i`. -/
lemma of_def [Nonempty ι] (i : ι) :
    (of hf i : ∀ s, G i s → MSHomDirectLimit G f hf s) = ofStage hf i := rfl

/-- Pointwise evaluation of `MSHomDirectLimit.of hf i`. -/
@[simp, grind =] lemma of_apply [Nonempty ι] (i : ι) (s : S) (x : G i s) :
    of hf i s x = ofStage hf i s x := rfl

/-- Transition homomorphisms commute with canonical colimit homomorphisms `MSHomDirectLimit.of`. -/
@[simp] lemma of_comp_transition [Nonempty ι] {i j : ι} (hij : i ≤ j) :
    (of hf j).comp (f i j hij) = of hf i := by
  ext s x; exact ofStage_map hf hij s x

/-- One-step transition maps in an `ℕ`-chain commute with `ofStage`. -/
@[simp, grind =] lemma ofStage_natChainHom_step {H : ℕ → S → Type w₁}
    [∀ n, L.MSStructure (H n)] (step : ∀ n : ℕ, H n →[L] H (n + 1))
    (n : ℕ) (s : S) (x : H n s) :
    ofStage (isMSHomDirectedSystem_natChainHom step) (n + 1) s (step n s x) =
      ofStage (isMSHomDirectedSystem_natChainHom step) n s x := by
  have hob : step n s x = natChainHom step n (n + 1) (Nat.le_succ n) s x := by
    rw [natChainHom_succ step (le_refl n), natChainHom_refl]; rfl
  rw [hob, ofStage_map]

/-- Universal property of `MSHomDirectLimit`: compatible cocones of homomorphisms `g i : G i →[L] N`
descend to a unique `L`-homomorphism `MSHomDirectLimit G f hf →[L] N`. -/
@[expose] noncomputable def lift [Nonempty ι] {N : S → Type w₂} [L.MSStructure N]
    (g : ∀ i, G i →[L] N)
    (hg : ∀ i j (hij : i ≤ j) s (x : G i s), g j s (f i j hij s x) = g i s x) :
    MSHomDirectLimit G f hf →[L] N where
  toFun s := Quotient.lift (fun p : Σ i, G i s ↦ g p.1 s p.2)
    fun p q ⟨k, hpk, hqk, heq⟩ ↦ by
      rw [← hg p.1 k hpk s p.2, ← hg q.1 k hqk s q.2, heq]
  map_fun' {n σ s} fn xs := by
    obtain ⟨i, ys, hys⟩ := exists_common_stage_fin hf xs
    have hxs : xs = fun l ↦ of hf i (σ l) (ys l) := funext fun l ↦ (hys l).symm
    subst hxs
    rw [← (of hf i).map_fun fn ys]
    exact (g i).map_fun fn ys
  map_rel' {n σ} R xs hxs := by
    rcases hxs with ⟨i, ys, hys, hrm⟩
    have hxs' : xs = fun l ↦ of hf i (σ l) (ys l) := funext fun l ↦ (hys l).symm
    subst hxs'
    exact (g i).map_rel R ys hrm

/-- Definitional unfolding of `MSHomDirectLimit.lift` on sort `s`. -/
lemma lift_def [Nonempty ι] {N : S → Type w₂} [L.MSStructure N]
    (g : ∀ i, G i →[L] N)
    (hg : ∀ i j (hij : i ≤ j) s (x : G i s), g j s (f i j hij s x) = g i s x)
    (s : S) :
    (lift hf g hg s : MSHomDirectLimit G f hf s → N s) =
      @Quotient.lift _ _ (msHomDirectLimitSetoid G f hf s) (fun p : Σ i, G i s ↦ g p.1 s p.2)
        (fun p q ⟨k, hpk, hqk, heq⟩ ↦ by
          rw [← hg p.1 k hpk s p.2, ← hg q.1 k hqk s q.2, heq]) := rfl

/-- Evaluating `lift hf g hg` on `ofStage hf i s x` returns `g i s x`. -/
@[simp, grind =] lemma lift_ofStage_apply [Nonempty ι] {N : S → Type w₂} [L.MSStructure N]
    (g : ∀ i, G i →[L] N)
    (hg : ∀ i j (hij : i ≤ j) s (x : G i s), g j s (f i j hij s x) = g i s x)
    (i : ι) (s : S) (x : G i s) :
    lift hf g hg s (ofStage hf i s x) = g i s x := rfl

/-- Evaluating `lift hf g hg` on `of hf i s x` returns `g i s x`. -/
@[grind =] lemma lift_of_apply [Nonempty ι] {N : S → Type w₂} [L.MSStructure N]
    (g : ∀ i, G i →[L] N)
    (hg : ∀ i j (hij : i ≤ j) s (x : G i s), g j s (f i j hij s x) = g i s x)
    (i : ι) (s : S) (x : G i s) :
    lift hf g hg s (of hf i s x) = g i s x := rfl

/-- Composing `lift hf g hg` with `of hf i` recovers `g i`. -/
@[simp, grind =] lemma lift_comp_of [Nonempty ι] {N : S → Type w₂} [L.MSStructure N]
    (g : ∀ i, G i →[L] N)
    (hg : ∀ i j (hij : i ≤ j) s (x : G i s), g j s (f i j hij s x) = g i s x)
    (i : ι) :
    (lift hf g hg).comp (of hf i) = g i := by
  ext s x; rfl

/-- Two `L`-homomorphisms out of `MSHomDirectLimit G f hf` are equal whenever their compositions
with every canonical stage homomorphism `of hf i` agree. -/
theorem hom_ext [Nonempty ι] {N : S → Type w₂} [L.MSStructure N]
    {h₁ h₂ : MSHomDirectLimit G f hf →[L] N}
    (h : ∀ i, h₁.comp (of hf i) = h₂.comp (of hf i)) : h₁ = h₂ := by
  ext s z
  obtain ⟨i, x, rfl⟩ := exists_ofStage hf s z
  have hi : (h₁.comp (of hf i)) s x = (h₂.comp (of hf i)) s x := by rw [h i]
  exact hi

/-- Uniqueness in the universal property of `MSHomDirectLimit`: `lift hf g hg` is the unique
`L`-homomorphism out of `MSHomDirectLimit G f hf` factoring `g i` through `of hf i` for all `i`. -/
theorem lift_unique [Nonempty ι] {N : S → Type w₂} [L.MSStructure N]
    (g : ∀ i, G i →[L] N)
    (hg : ∀ i j (hij : i ≤ j) s (x : G i s), g j s (f i j hij s x) = g i s x)
    {h : MSHomDirectLimit G f hf →[L] N}
    (hh : ∀ i, h.comp (of hf i) = g i) :
    h = lift hf g hg :=
  hom_ext hf fun i ↦ (hh i).trans (lift_comp_of hf g hg i).symm

/-- If every stage `G i` has nonempty sort `s` (and `ι` is nonempty), then `MSHomDirectLimit` has
nonempty sort `s`. -/
theorem nonempty_of_forall_nonempty [Nonempty ι] {s : S} (hG : ∀ i : ι, Nonempty (G i s)) :
    Nonempty (MSHomDirectLimit G f hf s) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨x⟩ := hG i
  exact ⟨ofStage hf i s x⟩

/-- Smallness preservation: if the index type `ι` and every stage carrier `G i s` are `w'`-small,
then `MSHomDirectLimit G f hf s` is `w'`-small. -/
theorem small [Small.{w'} ι] (s : S) [∀ i, Small.{w'} (G i s)] :
    Small.{w'} (MSHomDirectLimit G f hf s) := by
  have : Small.{w'} (Σ i : ι, G i s) := inferInstance
  exact small_quotient (msHomDirectLimitSetoid G f hf s)

/-! ### Formula Stabilization and Preservation (Ben-Yaacov Lemma 1.14) -/

/-- Term realization in `MSHomDirectLimit` under `ofStage hf i` commutes with `ofStage hf i`. -/
@[simp] theorem realize_term_ofStage [Nonempty ι] (i : ι) {α : S → Type z₁}
    (v' : ∀ s, α s → G i s) {s : S} (t : L.MSTerm α s) :
    t.realize (M := MSHomDirectLimit G f hf) (fun r a ↦ ofStage hf i r (v' r a)) =
      ofStage hf i s (t.realize (M := G i) v') :=
  (of hf i).realize_term v' t

/-- Term realization in `MSHomDirectLimit` under `of hf i` commutes with `of hf i`. -/
theorem realize_term_of [Nonempty ι] (i : ι) {α : S → Type z₁}
    (v' : ∀ s, α s → G i s) {s : S} (t : L.MSTerm α s) :
    t.realize (M := MSHomDirectLimit G f hf) (fun r a ↦ of hf i r (v' r a)) =
      of hf i s (t.realize (M := G i) v') :=
  (of hf i).realize_term v' t

private lemma realize_term_sum_of [Nonempty ι] (i : ι) {Δ Γ : List S}
    (v' : ∀ s, BVar Δ s → G i s) (xs' : ∀ ⦃s⦄, BVar Γ s → G i s) {s : S}
    (t : L.MSTerm (fun r ↦ BVar Δ r ⊕ BVar Γ r) s) :
    t.realize (M := MSHomDirectLimit G f hf)
        (fun r ↦ Sum.elim (fun u ↦ of hf i r (v' r u)) (fun u ↦ of hf i r (xs' u))) =
      of hf i s (t.realize (M := G i) (fun r ↦ Sum.elim (v' r) (@xs' r))) := by
  rw [← (of hf i).realize_term]
  congr 1; funext r x; cases x <;> rfl

omit [IsDirectedOrder ι] in
private lemma realize_term_sum_map {i k : ι} (hik : i ≤ k) {Δ Γ : List S}
    (v' : ∀ s, BVar Δ s → G i s) (xs' : ∀ ⦃s⦄, BVar Γ s → G i s) {s : S}
    (t : L.MSTerm (fun r ↦ BVar Δ r ⊕ BVar Γ r) s) :
    t.realize (M := G k)
        (fun r ↦ Sum.elim (fun u ↦ f i k hik r (v' r u)) (fun u ↦ f i k hik r (xs' u))) =
      f i k hik s (t.realize (M := G i) (fun r ↦ Sum.elim (v' r) (@xs' r))) := by
  rw [← (f i k hik).realize_term]
  congr 1; funext r x; cases x <;> rfl

/-- **Eventual Stabilization of Quantifier-Free Formulas**: for any quantifier-free bounded formula
`φ` over finite contexts `Δ, Γ` and any stage-`i` parameters `(v', xs')`, there is a stage `j ≥ i`
such that satisfaction of `φ` at all stages `k ≥ j` agrees with satisfaction in
`MSHomDirectLimit`. -/
theorem exists_stage_realize_of_isQF_iff [Nonempty ι] {Δ Γ : List S}
    {φ : L.MSBoundedFormula (BVar Δ) Γ} (hφ : φ.IsQF) (i : ι)
    (v' : ∀ s, BVar Δ s → G i s) (xs' : ∀ ⦃s⦄, BVar Γ s → G i s) :
    ∃ (j : ι) (hij : i ≤ j), ∀ (k : ι) (hjk : j ≤ k),
      φ.Realize (M := G k)
          (fun s u ↦ f i k (hij.trans hjk) s (v' s u))
          (fun ⦃s⦄ u ↦ f i k (hij.trans hjk) s (xs' u)) ↔
        φ.Realize (M := MSHomDirectLimit G f hf)
          (fun s u ↦ of hf i s (v' s u)) (fun ⦃s⦄ u ↦ of hf i s (xs' u)) := by
  induction φ with
  | falsum =>
    exact ⟨i, le_rfl, fun _ _ ↦ Iff.rfl⟩
  | @equal _ s t₁ t₂ =>
    let a₁ : G i s := t₁.realize (fun r ↦ Sum.elim (v' r) (@xs' r))
    let a₂ : G i s := t₂.realize (fun r ↦ Sum.elim (v' r) (@xs' r))
    by_cases heq : of hf i s a₁ = of hf i s a₂
    · obtain ⟨j, hij₁, hij₂, heqj⟩ := (ofStage_eq_ofStage_iff hf).mp heq
      have hsame : f i j hij₁ s a₂ = f i j hij₂ s a₂ := rfl
      rw [← hsame] at heqj
      refine ⟨j, hij₁, fun k hjk ↦ ?_⟩
      simp only [MSBoundedFormula.realize_equal, realize_term_sum_of, realize_term_sum_map]
      refine ⟨fun _ ↦ heq, fun _ ↦ ?_⟩
      rw [← hf.2 i j k hij₁ hjk s a₁, ← hf.2 i j k hij₁ hjk s a₂, heqj]
    · refine ⟨i, le_rfl, fun k hik ↦ ?_⟩
      simp only [MSBoundedFormula.realize_equal, realize_term_sum_of, realize_term_sum_map]
      refine ⟨fun hk ↦ False.elim (heq ?_), fun hlim ↦ False.elim (heq hlim)⟩
      rw [of_apply, ← ofStage_map hf (le_rfl.trans hik) s a₁,
        of_apply, ← ofStage_map hf (le_rfl.trans hik) s a₂]
      exact congrArg (ofStage hf k s) hk
  | @rel _ n σ R ts =>
    let as : ∀ l, G i (σ l) := fun l ↦ (ts l).realize (fun r ↦ Sum.elim (v' r) (@xs' r))
    by_cases hrel : (fun l ↦ of hf i (σ l) (as l)) ∈
        MSStructure.relMap (M := MSHomDirectLimit G f hf) R
    · obtain ⟨j, hij, hj⟩ := (relMap_ofStage_iff hf i R as).mp hrel
      refine ⟨j, hij, fun k hjk ↦ ?_⟩
      simp only [MSBoundedFormula.realize_rel, realize_term_sum_of, realize_term_sum_map]
      refine ⟨fun _ ↦ hrel, fun _ ↦ ?_⟩
      have hmap := (f j k hjk).map_rel R (fun l ↦ f i j hij (σ l) (as l)) hj
      simpa [hf.2 i j k hij hjk] using hmap
    · refine ⟨i, le_rfl, fun k hik ↦ ?_⟩
      simp only [MSBoundedFormula.realize_rel, realize_term_sum_of, realize_term_sum_map]
      refine ⟨fun hk ↦ False.elim (hrel ?_), fun hlim ↦ False.elim (hrel hlim)⟩
      exact (relMap_ofStage_iff hf i R as).mpr ⟨k, le_rfl.trans hik, hk⟩
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [MSBoundedFormula.isQF_iff, MSBoundedFormula.isQFBool_imp, Bool.and_eq_true] at hφ
    obtain ⟨j₁, hij₁, hstab₁⟩ := ih₁ hφ.1 xs'
    obtain ⟨j₂, _hij₂, hstab₂⟩ := ih₂ hφ.2 xs'
    obtain ⟨j, hj₁, hj₂⟩ := directed_of (· ≤ ·) j₁ j₂
    refine ⟨j, hij₁.trans hj₁, fun k hjk ↦ ?_⟩
    simp only [MSBoundedFormula.realize_imp]
    exact imp_congr (hstab₁ k (hj₁.trans hjk)) (hstab₂ k (hj₂.trans hjk))
  | all _ _ => simp at hφ

private lemma lift_to_common_stage [Nonempty ι] {Δ Γ : List S}
    (v : ∀ s, BVar Δ s → MSHomDirectLimit G f hf s)
    (xs : ∀ ⦃s⦄, BVar Γ s → MSHomDirectLimit G f hf s) :
    ∃ (i : ι) (v₀ : ∀ s, BVar Δ s → G i s) (xs₀ : ∀ ⦃s⦄, BVar Γ s → G i s),
      (∀ s u, of hf i s (v₀ s u) = v s u) ∧
      (∀ ⦃s⦄ u, of hf i s (xs₀ u) = xs u) := by
  obtain ⟨i₁, v', hv'⟩ := exists_common_stage_bvar hf v
  obtain ⟨i₂, xs', hxs'⟩ := exists_common_stage_bvar hf fun s u ↦ xs u
  obtain ⟨i, hi₁, hi₂⟩ := directed_of (· ≤ ·) i₁ i₂
  refine ⟨i, fun s u ↦ f i₁ i hi₁ s (v' s u), fun ⦃s⦄ u ↦ f i₂ i hi₂ s (xs' s u), ?_, ?_⟩
  · intro s u; simp [hv' s u]
  · intro s u; simp [hxs' s u]

private lemma realize_of_isQF_stage_lift [Nonempty ι] {Δ Γ : List S}
    {φ : L.MSBoundedFormula (BVar Δ) Γ} (hφ : φ.IsQF)
    (v : ∀ s, BVar Δ s → MSHomDirectLimit G f hf s)
    (xs : ∀ ⦃s⦄, BVar Γ s → MSHomDirectLimit G f hf s)
    (h : φ.Realize (M := MSHomDirectLimit G f hf) v xs) :
    ∃ (i : ι) (v' : ∀ s, BVar Δ s → G i s) (xs' : ∀ ⦃s⦄, BVar Γ s → G i s),
      (∀ s u, of hf i s (v' s u) = v s u) ∧
      (∀ ⦃s⦄ u, of hf i s (xs' u) = xs u) ∧
      φ.Realize (M := G i) v' xs' := by
  obtain ⟨i₀, v₀, xs₀, hv₀, hxs₀⟩ := lift_to_common_stage hf v xs
  have hlim : φ.Realize (M := MSHomDirectLimit G f hf)
      (fun r u ↦ of hf i₀ r (v₀ r u)) (fun ⦃r⦄ u ↦ of hf i₀ r (xs₀ u)) := by
    refine Eq.mp (congrArg₂ φ.Realize ?_ ?_) h
    · funext r u; exact (hv₀ r u).symm
    · funext r u; exact (hxs₀ u).symm
  obtain ⟨k, hik, hstab⟩ := exists_stage_realize_of_isQF_iff hf hφ i₀ v₀ xs₀
  refine ⟨k, fun r u ↦ f i₀ k hik r (v₀ r u), fun ⦃r⦄ u ↦ f i₀ k hik r (xs₀ u), ?_, ?_, ?_⟩
  · intro r u; rw [of_apply, ofStage_map]; exact hv₀ r u
  · intro r u; rw [of_apply, ofStage_map]; exact hxs₀ u
  · exact (hstab k le_rfl).mpr hlim

/-- **Stage Characterization of Positive Existential Satisfaction**: a positive existential bounded
formula `φ` holds in `MSHomDirectLimit G f hf` at parameters `(v, xs)` if and only if there is a
stage `i` with preimages `(v', xs')` of `(v, xs)` at which `φ` already holds in `G i`. -/
theorem realize_of_isPositiveExistential_iff [Nonempty ι] {Δ Γ : List S}
    {φ : L.MSBoundedFormula (BVar Δ) Γ} (hφ : φ.IsPositiveExistential)
    (v : ∀ s, BVar Δ s → MSHomDirectLimit G f hf s)
    (xs : ∀ ⦃s⦄, BVar Γ s → MSHomDirectLimit G f hf s) :
    φ.Realize (M := MSHomDirectLimit G f hf) v xs ↔
      ∃ (i : ι) (v' : ∀ s, BVar Δ s → G i s) (xs' : ∀ ⦃s⦄, BVar Γ s → G i s),
        (∀ s u, of hf i s (v' s u) = v s u) ∧
        (∀ ⦃s⦄ u, of hf i s (xs' u) = xs u) ∧
        φ.Realize (M := G i) v' xs' := by
  refine ⟨?_, ?_⟩
  · induction hφ with
    | bot => intro h; exact False.elim h
    | top =>
      intro _
      obtain ⟨i, v₀, xs₀, hv₀, hxs₀⟩ := lift_to_common_stage hf v xs
      exact ⟨i, v₀, xs₀, hv₀, hxs₀, by simp⟩
    | equal t₁ t₂ =>
      exact realize_of_isQF_stage_lift hf (MSBoundedFormula.isAtomic_equal t₁ t₂).isQF v xs
    | rel R ts =>
      exact realize_of_isQF_stage_lift hf (MSBoundedFormula.isAtomic_rel R ts).isQF v xs
    | @inf Γ' φ₁ φ₂ h₁ h₂ ih₁ ih₂ =>
      intro hr
      rw [MSBoundedFormula.realize_inf] at hr
      obtain ⟨i₁, v₁, xs₁, hv₁, hxs₁, hr₁⟩ := ih₁ xs hr.1
      obtain ⟨i₂, v₂, xs₂, hv₂, hxs₂, hr₂⟩ := ih₂ xs hr.2
      have hv_eq : ∀ s (u : BVar Δ s),
          ∃ m, ∃ hi₁m : i₁ ≤ m, ∃ hi₂m : i₂ ≤ m,
            f i₁ m hi₁m s (v₁ s u) = f i₂ m hi₂m s (v₂ s u) := fun s u ↦
        (ofStage_eq_ofStage_iff hf).mp ((hv₁ s u).trans (hv₂ s u).symm)
      have hxs_eq : ∀ s (u : BVar Γ' s),
          ∃ m, ∃ hi₁m : i₁ ≤ m, ∃ hi₂m : i₂ ≤ m,
            f i₁ m hi₁m s (xs₁ u) = f i₂ m hi₂m s (xs₂ u) := fun s u ↦
        (ofStage_eq_ofStage_iff hf).mp ((hxs₁ u).trans (hxs₂ u).symm)
      choose kv hv_1 hv_2 hv_eq' using hv_eq
      choose kxs hxs_1 hxs_2 hxs_eq' using hxs_eq
      obtain ⟨m₀, hi₁₀, hi₂₀⟩ := directed_of (· ≤ ·) i₁ i₂
      obtain ⟨m₁, hm₀₁, hkv⟩ := exists_upper_bound_bvar m₀ kv
      obtain ⟨m, hm₁m, hkxs⟩ := exists_upper_bound_bvar m₁ kxs
      have hi₁m : i₁ ≤ m := hi₁₀.trans (hm₀₁.trans hm₁m)
      have hi₂m : i₂ ≤ m := hi₂₀.trans (hm₀₁.trans hm₁m)
      refine ⟨m, fun s u ↦ f i₁ m hi₁m s (v₁ s u), fun ⦃s⦄ u ↦ f i₁ m hi₁m s (xs₁ u), ?_, ?_, ?_⟩
      · intro s u; rw [of_apply, ofStage_map]; exact hv₁ s u
      · intro s u; rw [of_apply, ofStage_map]; exact hxs₁ u
      · rw [MSBoundedFormula.realize_inf]
        refine ⟨(f i₁ m hi₁m).realize_of_isPositiveExistential h₁ v₁ xs₁ hr₁, ?_⟩
        have h₂m := (f i₂ m hi₂m).realize_of_isPositiveExistential h₂ v₂ xs₂ hr₂
        refine Eq.mp (congrArg₂ φ₂.Realize ?_ ?_) h₂m
        · funext s u
          have hm_v : kv s u ≤ m := (hkv s u).trans hm₁m
          rw [← hf.2 i₂ (kv s u) m (hv_2 s u) hm_v, ← hv_eq' s u,
            hf.2 i₁ (kv s u) m (hv_1 s u) hm_v]
        · funext s u
          have hm_xs : kxs s u ≤ m := hkxs s u
          rw [← hf.2 i₂ (kxs s u) m (hxs_2 s u) hm_xs, ← hxs_eq' s u,
            hf.2 i₁ (kxs s u) m (hxs_1 s u) hm_xs]
    | sup _ _ ih₁ ih₂ =>
      intro hr
      rw [MSBoundedFormula.realize_sup] at hr
      rcases hr with hr₁ | hr₂
      · obtain ⟨i, v', xs', hv', hxs', hi⟩ := ih₁ xs hr₁
        exact ⟨i, v', xs', hv', hxs', MSBoundedFormula.realize_sup.mpr (Or.inl hi)⟩
      · obtain ⟨i, v', xs', hv', hxs', hi⟩ := ih₂ xs hr₂
        exact ⟨i, v', xs', hv', hxs', MSBoundedFormula.realize_sup.mpr (Or.inr hi)⟩
    | @ex Γ' s₀ θ _ ih =>
      intro hr
      rw [MSBoundedFormula.realize_ex] at hr
      obtain ⟨a_lim, ha_lim⟩ := hr
      obtain ⟨i, v', xsa', hv', hxsa', hi⟩ := ih (BVar.cons a_lim xs) ha_lim
      refine ⟨i, v', fun ⦃s⦄ u ↦ xsa' (.succ u), hv', fun ⦃s⦄ u ↦ hxsa' (.succ u),
        MSBoundedFormula.realize_ex.mpr ⟨xsa' .zero, ?_⟩⟩
      have hcons : BVar.cons (M := G i) (xsa' .zero) (fun ⦃s⦄ u ↦ xsa' (.succ u)) = xsa' := by
        funext s u; cases u <;> rfl
      rwa [hcons]
  · rintro ⟨i, v', xs', hv', hxs', hi⟩
    have hlim := (of hf i).realize_of_isPositiveExistential hφ v' xs' hi
    refine Eq.mp (congrArg₂ φ.Realize ?_ ?_) hlim
    · funext s u; exact hv' s u
    · funext s u; exact hxs' u

private lemma isPositiveExistential_mapVars {α : S → Type z₁} {β : S → Type*}
    {Γ Δ : List S} (g : ∀ ⦃s⦄, α s ⊕ BVar Γ s → β s ⊕ BVar Δ s)
    {φ : L.MSBoundedFormula α Γ} (hφ : φ.IsPositiveExistential) :
    (φ.mapVars g).IsPositiveExistential := by
  induction hφ generalizing Δ with
  | bot => exact .bot
  | top => exact .top
  | equal t₁ t₂ => exact .equal _ _
  | rel R ts => exact .rel R _
  | inf _ _ ih₁ ih₂ => exact .inf (ih₁ g) (ih₂ g)
  | sup _ _ ih₁ ih₂ => exact .sup (ih₁ g) (ih₂ g)
  | ex s _ ih => exact .ex s (ih (BVar.liftVarMap g))

private lemma realize_sentence_relabel_bvar_iff {M : S → Type*} [L.MSStructure M]
    (φ : L.MSSentence) (v : ∀ s, BVar ([] : List S) s → M s)
    (xs : ∀ ⦃s⦄, BVar ([] : List S) s → M s) :
    (φ.relabelFree fun ⦃_⦄ (a : Empty) ↦ a.elim).Realize v xs ↔ M ⊨ φ := by
  rw [MSBoundedFormula.realize_relabelFree, MSSentence.realize_iff]
  refine Eq.to_iff (congrArg₂ (MSBoundedFormula.Realize (M := M) φ) ?_ (BVar.eq_elimNil xs))
  funext _ a; exact a.elim

/-- **Sentence Characterization of Positive Existential Satisfaction**: a positive existential
sentence `φ` holds in `MSHomDirectLimit G f hf` if and only if `φ` holds in some stage `G i`. -/
theorem realize_sentence_of_isPositiveExistential_iff [Nonempty ι] {φ : L.MSSentence}
    (hφ : φ.IsPositiveExistential) :
    MSHomDirectLimit G f hf ⊨ φ ↔ ∃ i : ι, G i ⊨ φ := by
  refine ⟨fun hlim ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · let g : ∀ ⦃s⦄, Empty → BVar ([] : List S) s := fun ⦃_⦄ a ↦ a.elim
    have hlim' := (realize_sentence_relabel_bvar_iff φ (fun _ u ↦ BVar.elimNil u) BVar.elimNil).mpr
      hlim
    have hφ' : (φ.relabelFree g : L.MSFormula (BVar [])).IsPositiveExistential := by
      change (φ.mapVars fun _ ↦ Sum.map (fun a ↦ g a) id).IsPositiveExistential
      exact isPositiveExistential_mapVars _ hφ
    obtain ⟨i, _, _, _, _, hi⟩ :=
      (realize_of_isPositiveExistential_iff hf hφ'
        (fun _ u ↦ BVar.elimNil u) BVar.elimNil).mp hlim'
    exact ⟨i, (realize_sentence_relabel_bvar_iff φ _ _).mp hi⟩
  · have hlim := (of hf i).realize_of_isPositiveExistential hφ (fun _ ↦ Empty.elim) BVar.elimNil hi
    have hv : (fun s (a : Empty) ↦ of hf i s (Empty.elim a)) = fun _ ↦ Empty.elim :=
      funext fun _ ↦ funext fun a ↦ a.elim
    rwa [hv, BVar.eq_elimNil (fun ⦃s⦄ u ↦ of hf i s (BVar.elimNil u))] at hlim

/-- **Eventual-Stage Reflection of Existential Formulas**: if an existential bounded formula `φ`
holds in `MSHomDirectLimit G f hf` at stage-`i` parameters `(v', xs')`, then there exists `j ≥ i`
such that `φ` holds in `G k` at pushed-forward parameters for every `k ≥ j`. -/
theorem exists_stage_realize_of_isExistential [Nonempty ι] {Δ Γ : List S}
    {φ : L.MSBoundedFormula (BVar Δ) Γ} (hφ : φ.IsExistential) (i : ι)
    (v' : ∀ s, BVar Δ s → G i s) (xs' : ∀ ⦃s⦄, BVar Γ s → G i s)
    (hlim : φ.Realize (M := MSHomDirectLimit G f hf)
      (fun s u ↦ of hf i s (v' s u)) (fun ⦃s⦄ u ↦ of hf i s (xs' u))) :
    ∃ (j : ι) (hij : i ≤ j), ∀ (k : ι) (hjk : j ≤ k),
      φ.Realize (M := G k)
        (fun s u ↦ f i k (hij.trans hjk) s (v' s u))
        (fun ⦃s⦄ u ↦ f i k (hij.trans hjk) s (xs' u)) := by
  induction hφ generalizing i with
  | of_isQF hq =>
    obtain ⟨j, hij, hstab⟩ := exists_stage_realize_of_isQF_iff hf hq i v' xs'
    exact ⟨j, hij, fun k hjk ↦ (hstab k hjk).mpr hlim⟩
  | bot => exact False.elim hlim
  | top => exact ⟨i, le_rfl, fun _ _ ↦ by simp⟩
  | inf _ _ ih₁ ih₂ =>
    rw [MSBoundedFormula.realize_inf] at hlim
    obtain ⟨j₁, hij₁, hk₁⟩ := ih₁ i v' xs' hlim.1
    obtain ⟨j₂, _hij₂, hk₂⟩ := ih₂ i v' xs' hlim.2
    obtain ⟨j, hj₁, hj₂⟩ := directed_of (· ≤ ·) j₁ j₂
    refine ⟨j, hij₁.trans hj₁, fun k hjk ↦ ?_⟩
    rw [MSBoundedFormula.realize_inf]
    exact ⟨hk₁ k (hj₁.trans hjk), hk₂ k (hj₂.trans hjk)⟩
  | sup _ _ ih₁ ih₂ =>
    rw [MSBoundedFormula.realize_sup] at hlim
    rcases hlim with hr₁ | hr₂
    · obtain ⟨j, hij, hk⟩ := ih₁ i v' xs' hr₁
      exact ⟨j, hij, fun k hjk ↦ MSBoundedFormula.realize_sup.mpr (Or.inl (hk k hjk))⟩
    · obtain ⟨j, hij, hk⟩ := ih₂ i v' xs' hr₂
      exact ⟨j, hij, fun k hjk ↦ MSBoundedFormula.realize_sup.mpr (Or.inr (hk k hjk))⟩
  | @ex Γ' s₀ θ _ ih =>
    rw [MSBoundedFormula.realize_ex] at hlim
    obtain ⟨a_lim, ha_lim⟩ := hlim
    obtain ⟨i_a, a₀, rfl⟩ := exists_ofStage hf s₀ a_lim
    obtain ⟨m, him, hi_am⟩ := directed_of (· ≤ ·) i i_a
    let v_m : ∀ s, BVar Δ s → G m s := fun s u ↦ f i m him s (v' s u)
    let xs_m : ∀ ⦃s⦄, BVar (s₀ :: Γ') s → G m s :=
      BVar.cons (f i_a m hi_am s₀ a₀) (fun ⦃s⦄ u ↦ f i m him s (xs' u))
    have ha_m : θ.Realize (M := MSHomDirectLimit G f hf)
        (fun s u ↦ of hf m s (v_m s u)) (fun ⦃s⦄ u ↦ of hf m s (xs_m u)) := by
      refine Eq.mp (congrArg₂ θ.Realize ?_ ?_) ha_lim
      · funext s u; exact (ofStage_map hf him s (v' s u)).symm
      · funext s u; cases u with
        | zero => exact (ofStage_map hf hi_am s₀ a₀).symm
        | succ w => exact (ofStage_map hf him s (xs' w)).symm
    obtain ⟨j, hmj, hkj⟩ := ih m v_m xs_m ha_m
    refine ⟨j, him.trans hmj, fun k hjk ↦ MSBoundedFormula.realize_ex.mpr
      ⟨f m k (hmj.trans hjk) s₀ (f i_a m hi_am s₀ a₀), ?_⟩⟩
    refine Eq.mp (congrArg₂ θ.Realize ?_ ?_) (hkj k hjk)
    · funext s u; exact hf.2 i m k him (hmj.trans hjk) s (v' s u)
    · funext s u; cases u with
      | zero => rfl
      | succ w => exact hf.2 i m k him (hmj.trans hjk) s (xs' w)

/-- **Stage Reflection of Existential Formulas**: if an existential bounded formula `φ` holds in
`MSHomDirectLimit G f hf` at `(v, xs)`, then there exists a stage `j` with preimages `(v', xs')`
of `(v, xs)` at which `φ` holds in `G j`. -/
theorem realize_of_isExistential_imp [Nonempty ι] {Δ Γ : List S}
    {φ : L.MSBoundedFormula (BVar Δ) Γ} (hφ : φ.IsExistential)
    (v : ∀ s, BVar Δ s → MSHomDirectLimit G f hf s)
    (xs : ∀ ⦃s⦄, BVar Γ s → MSHomDirectLimit G f hf s)
    (hlim : φ.Realize (M := MSHomDirectLimit G f hf) v xs) :
    ∃ (j : ι) (v' : ∀ s, BVar Δ s → G j s) (xs' : ∀ ⦃s⦄, BVar Γ s → G j s),
      (∀ s u, of hf j s (v' s u) = v s u) ∧
      (∀ ⦃s⦄ u, of hf j s (xs' u) = xs u) ∧
      φ.Realize (M := G j) v' xs' := by
  obtain ⟨i, v₀, xs₀, hv₀, hxs₀⟩ := lift_to_common_stage hf v xs
  have hlim' : φ.Realize (M := MSHomDirectLimit G f hf)
      (fun s u ↦ of hf i s (v₀ s u)) (fun ⦃s⦄ u ↦ of hf i s (xs₀ u)) := by
    refine Eq.mp (congrArg₂ φ.Realize ?_ ?_) hlim
    · funext s u; exact (hv₀ s u).symm
    · funext s u; exact (hxs₀ u).symm
  obtain ⟨j, hij, hj⟩ := exists_stage_realize_of_isExistential hf hφ i v₀ xs₀ hlim'
  refine ⟨j, fun s u ↦ f i j hij s (v₀ s u), fun ⦃s⦄ u ↦ f i j hij s (xs₀ u), ?_, ?_, ?_⟩
  · intro s u; rw [of_apply, ofStage_map]; exact hv₀ s u
  · intro s u; rw [of_apply, ofStage_map]; exact hxs₀ u
  · exact hj j le_rfl

/-- **Sentence Reflection of Existential Sentences**: if an existential sentence `φ` holds in
`MSHomDirectLimit G f hf`, then `φ` holds in some stage `G i`. -/
theorem realize_sentence_of_isExistential_imp [Nonempty ι] {φ : L.MSSentence}
    (hφ : φ.IsExistential) (hlim : MSHomDirectLimit G f hf ⊨ φ) :
    ∃ i : ι, G i ⊨ φ := by
  let g : ∀ ⦃s⦄, Empty → BVar ([] : List S) s := fun ⦃_⦄ a ↦ a.elim
  have hlim' := (realize_sentence_relabel_bvar_iff φ (fun _ u ↦ BVar.elimNil u) BVar.elimNil).mpr
    hlim
  have hφ' : (φ.relabelFree g : L.MSFormula (BVar [])).IsExistential := by
    change (φ.mapVars fun _ ↦ Sum.map (fun a ↦ g a) id).IsExistential
    exact hφ.mapVars _
  obtain ⟨j, _, _, _, _, hj⟩ :=
    realize_of_isExistential_imp hf hφ' (fun _ u ↦ BVar.elimNil u) BVar.elimNil hlim'
  exact ⟨j, (realize_sentence_relabel_bvar_iff φ _ _).mp hj⟩

/-- **Cofinal Preservation of Universal Sentences**: if a universal sentence `φ` holds cofinally in
`(G i)` (for every `k : ι`, there exists `m ≥ k` with `G m ⊨ φ`), then `φ` holds in
`MSHomDirectLimit G f hf`. -/
theorem realize_sentence_of_isUniversal_of_cofinal [Nonempty ι] {φ : L.MSSentence}
    (hφ : φ.IsUniversal) (hcof : ∀ k : ι, ∃ m : ι, k ≤ m ∧ G m ⊨ φ) :
    MSHomDirectLimit G f hf ⊨ φ := by
  by_contra hnot
  obtain ⟨ψ, hψ_E, hψ_iff⟩ :=
    MSBoundedFormula.IsUniversal.exists_isExistential_not.{u, v, w, max z₀ w₁, 0} hφ
  have hψ_lim : MSHomDirectLimit G f hf ⊨ ψ := by
    rw [MSSentence.realize_iff]
    exact (hψ_iff (MSHomDirectLimit G f hf) (fun _ ↦ Empty.elim) BVar.elimNil).mpr hnot
  let g : ∀ ⦃s⦄, Empty → BVar ([] : List S) s := fun ⦃_⦄ a ↦ a.elim
  let ψ₀ : L.MSFormula (BVar []) := ψ.relabelFree g
  have hψ₀_E : ψ₀.IsExistential := by
    change (ψ.mapVars fun _ ↦ Sum.map (fun a ↦ g a) id).IsExistential
    exact hψ_E.mapVars _
  let i₀ := Classical.arbitrary ι
  have hψ₀_lim : MSBoundedFormula.Realize (M := MSHomDirectLimit G f hf) ψ₀
      (fun s u ↦ of hf i₀ s (BVar.elimNil u)) (fun ⦃s⦄ u ↦ of hf i₀ s (BVar.elimNil u)) := by
    dsimp only [ψ₀]
    rw [MSBoundedFormula.realize_relabelFree]
    refine Eq.mp (congrArg₂ (MSBoundedFormula.Realize (M := MSHomDirectLimit G f hf) ψ) ?_
      (BVar.eq_elimNil _).symm) hψ_lim
    funext _ a; exact a.elim
  obtain ⟨j, _, hj⟩ := exists_stage_realize_of_isExistential hf hψ₀_E i₀
    (fun _ u ↦ BVar.elimNil u) BVar.elimNil hψ₀_lim
  obtain ⟨m, hjm, hm⟩ := hcof j
  have hψ_m : G m ⊨ ψ := by
    have hm' := hj m hjm
    dsimp only [ψ₀] at hm'
    rw [MSBoundedFormula.realize_relabelFree] at hm'
    refine Eq.mp (congrArg₂ (MSBoundedFormula.Realize (M := G m) ψ) ?_ (BVar.eq_elimNil _)) hm'
    funext _ a; exact a.elim
  let instUL : L.MSStructure (fun s ↦ ULift.{z₀} (G m s)) :=
    Equiv.inducedStructure (L := L) (fun _ ↦ _root_.Equiv.ulift.symm)
  let eqUL : G m ≃[L] fun s ↦ ULift.{z₀} (G m s) :=
    @Equiv.ofEquiv _ L (G m) (fun s ↦ ULift.{z₀} (G m s)) _ (fun _ ↦ _root_.Equiv.ulift.symm)
  have hψ_ul : @MSSentence.Realize S L (fun s ↦ ULift.{z₀} (G m s)) instUL ψ :=
    (@Equiv.realize_sentence _ L (G m) (fun s ↦ ULift.{z₀} (G m s)) _ instUL eqUL ψ).mp hψ_m
  have hm_ul : @MSSentence.Realize S L (fun s ↦ ULift.{z₀} (G m s)) instUL φ :=
    (@Equiv.realize_sentence _ L (G m) (fun s ↦ ULift.{z₀} (G m s)) _ instUL eqUL φ).mp hm
  exact (@hψ_iff (fun s ↦ ULift.{z₀} (G m s)) instUL (fun _ ↦ Empty.elim) BVar.elimNil).mp
    hψ_ul hm_ul

/-- **Global Preservation of Universal Sentences**: if a universal sentence `φ` holds in every stage
`G i`, then `φ` holds in `MSHomDirectLimit G f hf`. -/
theorem realize_sentence_of_isUniversal [Nonempty ι] {φ : L.MSSentence}
    (hφ : φ.IsUniversal) (hG : ∀ i : ι, G i ⊨ φ) :
    MSHomDirectLimit G f hf ⊨ φ :=
  realize_sentence_of_isUniversal_of_cofinal hf hφ fun k ↦ ⟨k, le_rfl, hG k⟩

/-- **Preservation of Negated Existential (Including Negative) Sentences**: if `ψ` is existential
and every stage `G i` satisfies `∼ψ`, then `MSHomDirectLimit G f hf ⊨ ∼ψ`. -/
theorem realize_sentence_of_not_isExistential [Nonempty ι] {ψ : L.MSSentence}
    (hψ : ψ.IsExistential) (hG : ∀ i : ι, G i ⊨ ∼ψ) :
    MSHomDirectLimit G f hf ⊨ ∼ψ := fun hlim ↦
  let ⟨i, hi⟩ := realize_sentence_of_isExistential_imp hf hψ hlim
  hG i hi

end MSHomDirectLimit

end PaperLib.FirstOrder.MSLanguage

end HomDirectedColimits

section HomDirectedLimitWitnesses

/- Explicit universe variables parameterize symbol, sort, and carrier universes. -/
universe u v w w₁

namespace PaperLib.FirstOrder.MSLanguage

open _root_.FirstOrder _root_.FirstOrder.MSLanguage
open scoped _root_.FirstOrder.MSLanguage

@[instance_reducible] private def instBinRelFinLe (S₀ : Type w) (n : ℕ) :
    (binaryRelLang.{u, v, w} S₀).MSStructure (fun _ ↦ ULift.{w₁} (Fin (n + 2))) where
  funMap fn _ := fn.elim
  relMap {m _} _ :=
    { xs | if hm : m = 2 then (xs (hm ▸ 0)).down.1 ≤ (xs (hm ▸ 1)).down.1 else False }

@[instance_reducible] private def instBinRelNatEq (S₀ : Type w) :
    (binaryRelLang.{u, v, w} S₀).MSStructure (fun _ ↦ ULift.{w₁} ℕ) where
  funMap fn _ := fn.elim
  relMap {m _} _ :=
    { xs | if hm : m = 2 then (xs (hm ▸ 0)).down = (xs (hm ▸ 1)).down else False }

attribute [local instance] instBinRelFinLe in
/-- Positive witness for `IsMSHomDirectedSystem` and `MSHomDirectLimit`: a genuinely non-injective
`ℕ`-chain of finite structures where each one-step homomorphism collapses two distinct elements
`(0, 1 ↦ 0)` so that the directed colimit identifies distinct stage-`0` elements
(`of 0 s 0 = of 0 s 1`), unlike any embedding directed limit. -/
theorem exists_isMSHomDirectedSystem_noninjective :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (G : ℕ → S → Type w₁) (_ : ∀ n s, Nontrivial (G n s)) (inst : ∀ n, L.MSStructure (G n))
      (f : ∀ m n, m ≤ n → @Hom S L (G m) (G n) (inst m) (inst n))
      (hf : @IsMSHomDirectedSystem S L ℕ _ G inst f),
      (∀ n s, ¬ Function.Injective (f n (n + 1) (Nat.le_succ n) s)) ∧
      (∀ s, ∃ x y : G 0 s, x ≠ y ∧
        @MSHomDirectLimit.of S L ℕ _ _ G inst f hf _ 0 s x =
          @MSHomDirectLimit.of S L ℕ _ _ G inst f hf _ 0 s y) := by
  let S₀ := ULift.{w} ℕ
  let L₀ := binaryRelLang.{u, v, w} S₀
  let G₀ : ℕ → S₀ → Type w₁ := fun n _ ↦ ULift.{w₁} (Fin (n + 2))
  have hntG : ∀ n s, Nontrivial (G₀ n s) := fun n _ ↦
    ⟨⟨ULift.up 0, ULift.up 1, fun h ↦ by
      have h' := Fin.ext_iff.mp (ULift.up.inj h)
      simp at h'⟩⟩
  let collapseStep : ∀ n : ℕ, G₀ n →[L₀] G₀ (n + 1) := fun n ↦
    { toFun := fun _ x ↦
        if x.down.1 = 1 then ULift.up (0 : Fin (n + 3)) else ULift.up x.down.castSucc
      map_fun' := fun fn _ ↦ fn.elim
      map_rel' := fun {m _} _ xs hxs ↦ by
        dsimp only [MSStructure.relMap, instBinRelFinLe] at hxs ⊢
        rw [Set.mem_ofPred] at hxs ⊢
        split_ifs at hxs ⊢ with hm
        · subst hm
          by_cases h0 : (xs 0).down.1 = 1 <;> by_cases h1 : (xs 1).down.1 = 1
          · simp [h0, h1]
          · simp only [h0, h1, ↓reduceIte, Fin.val_zero, Fin.val_castSucc]
            exact Nat.zero_le _
          · simp only [h0, h1, ↓reduceIte, Fin.val_zero, Fin.val_castSucc]
            have hle : (xs 0).down.1 ≤ 1 := by simpa [h1] using hxs
            have hne : (xs 0).down.1 ≠ 1 := h0
            omega
          · simp only [h0, h1, ↓reduceIte, Fin.val_castSucc]
            exact hxs }
  let f := @natChainHom S₀ L₀ G₀ (instBinRelFinLe S₀) collapseStep
  have hf : @IsMSHomDirectedSystem S₀ L₀ ℕ _ G₀ (instBinRelFinLe S₀) f :=
    @isMSHomDirectedSystem_natChainHom S₀ L₀ G₀ (instBinRelFinLe S₀) collapseStep
  refine ⟨S₀, nontrivial_ulift_nat, L₀, G₀, hntG, instBinRelFinLe S₀, f, hf, ?_, ?_⟩
  · intro n s hinj
    have hstep_eq : f n (n + 1) (Nat.le_succ n) s (ULift.up 0) =
        f n (n + 1) (Nat.le_succ n) s (ULift.up 1) := by
      have hsucc := @natChainHom_succ S₀ L₀ G₀ (instBinRelFinLe S₀) collapseStep n n (le_refl n)
      have hrefl := @natChainHom_refl S₀ L₀ G₀ (instBinRelFinLe S₀) collapseStep n
      have h0 : f n (n + 1) (Nat.le_succ n) s (ULift.up 0) = collapseStep n s (ULift.up 0) := by
        dsimp only [f]; rw [hsucc, Hom.comp_apply, hrefl, Hom.id_apply]
      have h1 : f n (n + 1) (Nat.le_succ n) s (ULift.up 1) = collapseStep n s (ULift.up 1) := by
        dsimp only [f]; rw [hsucc, Hom.comp_apply, hrefl, Hom.id_apply]
      rw [h0, h1]
      dsimp only [collapseStep]
      change (if ((0 : Fin (n + 2)) : ℕ) = 1 then ULift.up (0 : Fin (n + 3))
          else ULift.up (0 : Fin (n + 2)).castSucc) =
        if ((1 : Fin (n + 2)) : ℕ) = 1 then ULift.up (0 : Fin (n + 3))
          else ULift.up (1 : Fin (n + 2)).castSucc
      simp
    have h01 := hinj hstep_eq
    have h01' := Fin.ext_iff.mp (ULift.up.inj h01)
    simp at h01'
  · intro s
    refine ⟨ULift.up 0, ULift.up 1, fun h ↦ ?_, ?_⟩
    · have h' := Fin.ext_iff.mp (ULift.up.inj h)
      simp at h'
    · rw [@MSHomDirectLimit.of_apply S₀ L₀ ℕ _ _ G₀ (instBinRelFinLe S₀) f hf _ 0 s,
        @MSHomDirectLimit.of_apply S₀ L₀ ℕ _ _ G₀ (instBinRelFinLe S₀) f hf _ 0 s,
        @MSHomDirectLimit.ofStage_eq_ofStage_iff S₀ L₀ ℕ _ _ G₀ (instBinRelFinLe S₀) f hf]
      refine ⟨1, Nat.le_succ 0, Nat.le_succ 0, ?_⟩
      have hsucc := @natChainHom_succ S₀ L₀ G₀ (instBinRelFinLe S₀) collapseStep 0 0 (le_refl 0)
      have hrefl := @natChainHom_refl S₀ L₀ G₀ (instBinRelFinLe S₀) collapseStep 0
      have h0 : f 0 1 (Nat.le_succ 0) s (ULift.up 0) = collapseStep 0 s (ULift.up 0) := by
        dsimp only [f]; rw [hsucc, Hom.comp_apply, hrefl, Hom.id_apply]
      have h1 : f 0 1 (Nat.le_succ 0) s (ULift.up 1) = collapseStep 0 s (ULift.up 1) := by
        dsimp only [f]; rw [hsucc, Hom.comp_apply, hrefl, Hom.id_apply]
      rw [h0, h1]
      dsimp only [collapseStep]
      change (if ((0 : Fin 2) : ℕ) = 1 then ULift.up (0 : Fin 3)
          else ULift.up (0 : Fin 2).castSucc) =
        if ((1 : Fin 2) : ℕ) = 1 then ULift.up (0 : Fin 3)
          else ULift.up (1 : Fin 2).castSucc
      simp

attribute [local instance] instBinRelNatEq in
/-- Negative witness for `IsMSHomDirectedSystem`: the strict successor homomorphism `x ↦ x + 1` on
`(ULift ℕ, =)` fails reflexivity on `0 ≤ 0`. -/
theorem exists_not_isMSHomDirectedSystem :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (G : ℕ → S → Type w₁) (_ : ∀ n s, Nontrivial (G n s)) (inst : ∀ n, L.MSStructure (G n))
      (f : ∀ m n, m ≤ n → @Hom S L (G m) (G n) (inst m) (inst n)),
      ¬ @IsMSHomDirectedSystem S L ℕ _ G inst f := by
  let S₀ := ULift.{w} ℕ
  let L₀ := binaryRelLang.{u, v, w} S₀
  let M₀ : S₀ → Type w₁ := fun _ ↦ ULift.{w₁} ℕ
  let shiftHom : M₀ →[L₀] M₀ :=
    { toFun := fun _ x ↦ ULift.up (x.down + 1)
      map_fun' := fun fn _ ↦ fn.elim
      map_rel' := fun {m _} _ xs hxs ↦ by
        dsimp only [MSStructure.relMap, instBinRelNatEq] at hxs ⊢
        rw [Set.mem_ofPred] at hxs ⊢
        split_ifs at hxs ⊢ with hm
        · exact congrArg (· + 1) hxs }
  refine ⟨S₀, nontrivial_ulift_nat, L₀, fun _ ↦ M₀, fun _ _ ↦ nontrivial_ulift_nat,
    fun _ ↦ instBinRelNatEq S₀, fun _ _ _ ↦ shiftHom, fun hf ↦ ?_⟩
  have h : ULift.up ((0 : ℕ) + 1) = ULift.up 0 := hf.1 0 le_rfl (ULift.up 0) (ULift.up 0)
  exact Nat.succ_ne_zero 0 (ULift.up.inj h)

end PaperLib.FirstOrder.MSLanguage

end HomDirectedLimitWitnesses
