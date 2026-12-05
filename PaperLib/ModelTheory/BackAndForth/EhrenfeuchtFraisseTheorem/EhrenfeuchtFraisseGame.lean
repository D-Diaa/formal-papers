module

public import PaperLib.ModelTheory.BackAndForth.EhrenfeuchtFraisse
public import PaperLib.ModelTheory.BackAndForth.PartialIsomorphism

import PaperLib.ModelTheory.BackAndForth.QuantifierRank
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Syntax
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Tactic.TFAE
import TauCeti.ModelTheory.BackAndForth.Equivalence
import TauCeti.ModelTheory.BackAndForth.Game.Finite
import TauCeti.ModelTheory.BackAndForth.Karp
import TauCeti.ModelTheory.Infinitary.Semantics
import TauCeti.ModelTheory.Scott.NatPredicate

/-!
# Finite Ehrenfeucht–Fraïssé Games, Partial-Isomorphism Systems, and Disjoint-Sum Composition

This module develops finite-round Ehrenfeucht–Fraïssé partial-isomorphism systems
(`PaperLib.ModelTheory.HintikkaEFPreservation.IsPartialIsoSystem`), explicit winning game
strategies (`PaperLib.ModelTheory.HintikkaEFPreservation.EFGameStrategy`), Duplicator victory
(`PaperLib.ModelTheory.HintikkaEFPreservation.EFDuplicatorWins`), and rank-bounded elementary
equivalence (`PaperLib.ModelTheory.HintikkaEFPreservation.RankKElemEquiv`) across arbitrary
first-order languages and independent universe levels, under standard Lean axioms.

## Main declarations

- **Partial-isomorphism systems and games**: `IsPartialIsoSystem`, `EFGameStrategy`,
  `EFDuplicatorWins`, `RankKElemEquiv`, arbitrary-signature sufficiency
  (`EFDuplicatorWins.rankKElemEquiv`), the six-way finite relational Ehrenfeucht–Fraïssé theorem
  (`ehrenfeuchtFraisse_tfae`, `ehrenfeuchtFraisse_iff_rankKElemEquiv`,
  `forall_efDuplicatorWins_iff_elementarilyEquivalent`), and the infinite-vocabulary sharpness
  witness (`exists_infiniteRelational_rankKElemEquiv_not_efDuplicatorWins`).
- **Feferman–Vaught disjoint-sum composition**: `DisjointSum`, `FinitePartialIso.disjointSum`,
  `efDuplicatorWins_prod`, `disjointSum_efDuplicatorWins`, and `disjointSum_rankKElemEquiv`.
-/

open _root_.FirstOrder _root_.FirstOrder.Language _root_.FirstOrder.Language.BoundedFormula

namespace PaperLib.ModelTheory.HintikkaEFPreservation

public section

universe u v w w' w'' w₃ w₄ o

/-! ### Partial-isomorphism systems and finite Ehrenfeucht–Fraïssé games -/

/-- A `k`-round Ehrenfeucht–Fraïssé partial-isomorphism system `(I₀ ⊇ I₁ ⊇ ⋯ ⊇ I_k)` between
`L`-structures `M` and `N`: nonempty at the top level `I_k`, downward inclusive, and closed under
one-step forth and back extensions from `I_{i+1}` into `I_i`. -/
@[expose] def IsPartialIsoSystem {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (k : ℕ)
    (I : Fin (k + 1) → Set (FinitePartialIso L M N)) : Prop :=
  (I ⟨k, Nat.lt_succ_self k⟩).Nonempty ∧
  (∀ ⦃i j : Fin (k + 1)⦄, i ≤ j → I j ⊆ I i) ∧
  (∀ (i : Fin k), ∀ f ∈ I i.succ, ∀ x : M, ∃ g ∈ I i.castSucc, f ≤ g ∧ x ∈ g.dom) ∧
  (∀ (i : Fin k), ∀ f ∈ I i.succ, ∀ y : N, ∃ g ∈ I i.castSucc, f ≤ g ∧ y ∈ g.cod)

section PartialIsoSystemAPI
variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

namespace IsPartialIsoSystem
section
variable {k : ℕ} {I : Fin (k + 1) → Set (FinitePartialIso L M N)}

/-- Construct an `IsPartialIsoSystem` from its four conditions. -/
theorem mk (nonempty : (I ⟨k, Nat.lt_succ_self k⟩).Nonempty)
    (antitone : ∀ ⦃i j : Fin (k + 1)⦄, i ≤ j → I j ⊆ I i)
    (forth : ∀ (i : Fin k), ∀ f ∈ I i.succ, ∀ x : M, ∃ g ∈ I i.castSucc, f ≤ g ∧ x ∈ g.dom)
    (back : ∀ (i : Fin k), ∀ f ∈ I i.succ, ∀ y : N, ∃ g ∈ I i.castSucc, f ≤ g ∧ y ∈ g.cod) :
    IsPartialIsoSystem k I := ⟨nonempty, antitone, forth, back⟩

/-- The top level `I k` of a partial-isomorphism system is nonempty. -/
theorem nonempty (hI : IsPartialIsoSystem k I) : (I ⟨k, Nat.lt_succ_self k⟩).Nonempty := hI.1

/-- Levels of a partial-isomorphism system are downward inclusive. -/
theorem antitone (hI : IsPartialIsoSystem k I) : ∀ ⦃i j : Fin (k + 1)⦄, i ≤ j → I j ⊆ I i := hI.2.1

/-- Forth extension property of a partial-isomorphism system. -/
theorem forth (hI : IsPartialIsoSystem k I) :
    ∀ (i : Fin k), ∀ f ∈ I i.succ, ∀ x : M, ∃ g ∈ I i.castSucc, f ≤ g ∧ x ∈ g.dom := hI.2.2.1

/-- Back extension property of a partial-isomorphism system. -/
theorem back (hI : IsPartialIsoSystem k I) :
    ∀ (i : Fin k), ∀ f ∈ I i.succ, ∀ y : N, ∃ g ∈ I i.castSucc, f ≤ g ∧ y ∈ g.cod := hI.2.2.2
end

/-- Restricting a `k`-round partial-isomorphism system to `k' ≤ k` rounds. -/
theorem mono {k k' : ℕ} {I : Fin (k + 1) → Set (FinitePartialIso L M N)}
    (hI : IsPartialIsoSystem k I) (hk : k' ≤ k) :
    IsPartialIsoSystem k' (fun i ↦ I (Fin.castLE (Nat.succ_le_succ hk) i)) :=
  mk (let ⟨f, hf⟩ := hI.nonempty; ⟨f, hI.antitone (Fin.le_def.mpr hk) hf⟩)
    (fun _ _ hij ↦ hI.antitone hij) (fun i ↦ hI.forth (Fin.castLE hk i))
    (fun i ↦ hI.back (Fin.castLE hk i))

/-- Symmetry of a partial-isomorphism system. -/
theorem symm {k : ℕ} {I : Fin (k + 1) → Set (FinitePartialIso L M N)}
    (hI : IsPartialIsoSystem k I) :
    IsPartialIsoSystem k (fun i ↦ { g : FinitePartialIso L N M | g.symm ∈ I i }) :=
  mk (let ⟨f, hf⟩ :=
    hI.nonempty; ⟨f.symm, by simpa using hf⟩) (fun _ _ hij _ hg ↦ hI.antitone hij hg)
    (fun i g hg y ↦ let ⟨f, hf, hgf, hy⟩ := hI.back i g.symm hg y
      ⟨f.symm, by simpa using hf, FinitePartialIso.symm_le_iff.mp hgf,
        (FinitePartialIso.symm_dom f).symm ▸ hy⟩)
    (fun i g hg x ↦ let ⟨f, hf, hgf, hx⟩ := hI.forth i g.symm hg x
      ⟨f.symm, by simpa using hf, FinitePartialIso.symm_le_iff.mp hgf,
        (FinitePartialIso.symm_cod f).symm ▸ hx⟩)

end IsPartialIsoSystem

/-- Unfolding equivalence for `IsPartialIsoSystem`. -/
theorem isPartialIsoSystem_iff {k : ℕ} {I : Fin (k + 1) → Set (FinitePartialIso L M N)} :
    IsPartialIsoSystem k I ↔
      (I ⟨k, Nat.lt_succ_self k⟩).Nonempty ∧ (∀ ⦃i j : Fin (k + 1)⦄, i ≤ j → I j ⊆ I i) ∧
      (∀ (i : Fin k), ∀ f ∈ I i.succ, ∀ x : M, ∃ g ∈ I i.castSucc, f ≤ g ∧ x ∈ g.dom) ∧
      (∀ (i : Fin k), ∀ f ∈ I i.succ, ∀ y : N, ∃ g ∈ I i.castSucc, f ≤ g ∧ y ∈ g.cod) := Iff.rfl

/-- Definitional unfolding of `IsPartialIsoSystem`. -/
theorem isPartialIsoSystem_def (k : ℕ) (I : Fin (k + 1) → Set (FinitePartialIso L M N)) :
    IsPartialIsoSystem k I =
      ((I ⟨k, Nat.lt_succ_self k⟩).Nonempty ∧ (∀ ⦃i j : Fin (k + 1)⦄, i ≤ j → I j ⊆ I i) ∧
      (∀ (i : Fin k), ∀ f ∈ I i.succ, ∀ x : M, ∃ g ∈ I i.castSucc, f ≤ g ∧ x ∈ g.dom) ∧
      (∀ (i : Fin k), ∀ f ∈ I i.succ, ∀ y : N, ∃ g ∈ I i.castSucc, f ≤ g ∧ y ∈ g.cod)) := rfl

end PartialIsoSystemAPI

/-- Explicit winning Duplicator strategy for `k` remaining rounds starting from a finite partial
`L`-isomorphism `f`, valid in arbitrary first-order signatures `L`. -/
inductive EFGameStrategy (L : Language.{u, v}) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] : ℕ → FinitePartialIso L M N → Type (max w w') where
  /-- Zero rounds remaining: any finite partial isomorphism `f` wins immediately. -/
  | zero (f : FinitePartialIso L M N) : EFGameStrategy L 0 f
  /-- One-step round: extend `f` to include any Spoiler choice in `M` or `N` and continue. -/
  | succ {k : ℕ} {f : FinitePartialIso L M N}
      (forth : M → FinitePartialIso L M N) (back : N → FinitePartialIso L M N)
      (forth_le : ∀ x : M, f ≤ forth x) (forth_mem : ∀ x : M, x ∈ (forth x).dom)
      (back_le : ∀ y : N, f ≤ back y) (back_mem : ∀ y : N, y ∈ (back y).cod)
      (forth_cont : ∀ x : M, EFGameStrategy L k (forth x))
      (back_cont : ∀ y : N, EFGameStrategy L k (back y)) : EFGameStrategy L (k + 1) f

namespace EFGameStrategy
section StrategyAPI
variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

/-- Discard the final round of a `(k + 1)`-round `EFGameStrategy`. -/
@[expose] def dropLast :
    ∀ {k : ℕ} {f : FinitePartialIso L M N}, EFGameStrategy L (k + 1) f → EFGameStrategy L k f
  | 0, f, .succ _ _ _ _ _ _ _ _ => .zero f
  | _ + 1, _, .succ f g hfl hfm hbl hbm fc bc =>
    .succ f g hfl hfm hbl hbm (fun x ↦ dropLast (fc x)) (fun y ↦ dropLast (bc y))

/-- Symmetry of a finite-round Duplicator strategy. -/
@[expose] def symm :
    ∀ {k : ℕ} {f : FinitePartialIso L M N}, EFGameStrategy L k f → EFGameStrategy L k f.symm
  | 0, f, .zero _ => .zero f.symm
  | _ + 1, _, .succ forth back hfl hfm hbl hbm fc bc =>
    .succ (fun y ↦ (back y).symm) (fun x ↦ (forth x).symm)
      (fun y ↦ FinitePartialIso.symm_le_symm (hbl y))
      (fun y ↦ (FinitePartialIso.symm_dom (back y)).symm ▸ hbm y)
      (fun x ↦ FinitePartialIso.symm_le_symm (hfl x))
      (fun x ↦ (FinitePartialIso.symm_cod (forth x)).symm ▸ hfm x)
      (fun y ↦ symm (bc y)) (fun x ↦ symm (fc x))

@[simp] theorem symm_zero (f : FinitePartialIso L M N) :
    symm (.zero f : EFGameStrategy L 0 f) = .zero f.symm := rfl

section SimpLemmas
variable {k : ℕ} {f : FinitePartialIso L M N}
  (forth : M → FinitePartialIso L M N) (back : N → FinitePartialIso L M N)
  (hfl : ∀ x, f ≤ forth x) (hfm : ∀ x, x ∈ (forth x).dom)
  (hbl : ∀ y, f ≤ back y) (hbm : ∀ y, y ∈ (back y).cod)

@[simp] theorem dropLast_one (fc : ∀ x, EFGameStrategy L 0 (forth x))
    (bc : ∀ y, EFGameStrategy L 0 (back y)) :
    dropLast (.succ forth back hfl hfm hbl hbm fc bc) = .zero f := rfl

@[simp] theorem dropLast_succ (fc : ∀ x, EFGameStrategy L (k + 1) (forth x))
    (bc : ∀ y, EFGameStrategy L (k + 1) (back y)) :
    dropLast (.succ forth back hfl hfm hbl hbm fc bc) =
      .succ forth back hfl hfm hbl hbm (fun x ↦ dropLast (fc x)) (fun y ↦ dropLast (bc y)) := rfl

@[simp] theorem symm_succ (fc : ∀ x, EFGameStrategy L k (forth x))
    (bc : ∀ y, EFGameStrategy L k (back y)) :
    symm (.succ forth back hfl hfm hbl hbm fc bc) =
      .succ (fun y ↦ (back y).symm) (fun x ↦ (forth x).symm)
        (fun y ↦ FinitePartialIso.symm_le_symm (hbl y))
        (fun y ↦ (FinitePartialIso.symm_dom (back y)).symm ▸ hbm y)
        (fun x ↦ FinitePartialIso.symm_le_symm (hfl x))
        (fun x ↦ (FinitePartialIso.symm_cod (forth x)).symm ▸ hfm x)
        (fun y ↦ symm (bc y)) (fun x ↦ symm (fc x)) := rfl

end SimpLemmas
end StrategyAPI
end EFGameStrategy

/-- Duplicator has a winning `k`-round Ehrenfeucht–Fraïssé strategy between `M` and `N` if there
exists a `k`-round partial-isomorphism system between them. -/
@[expose] def EFDuplicatorWins (L : Language.{u, v}) (k : ℕ) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] : Prop :=
  ∃ I : Fin (k + 1) → Set (FinitePartialIso L M N), IsPartialIsoSystem k I

/-- Definitional unfolding of `EFDuplicatorWins`. -/
theorem efDuplicatorWins_def (L : Language.{u, v}) (k : ℕ) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] :
    EFDuplicatorWins L k M N =
      (∃ I : Fin (k + 1) → Set (FinitePartialIso L M N), IsPartialIsoSystem k I) := rfl

/-- Unfolding characterization of `EFDuplicatorWins`. -/
theorem efDuplicatorWins_iff {L : Language.{u, v}} {k : ℕ} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] :
    EFDuplicatorWins L k M N ↔
      ∃ I : Fin (k + 1) → Set (FinitePartialIso L M N), IsPartialIsoSystem k I := Iff.rfl

private inductive ReachedStrategy {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {k₀ : ℕ} {f₀ : FinitePartialIso L M N}
    (s : EFGameStrategy L k₀ f₀) :
    ∀ {m : ℕ} {g : FinitePartialIso L M N}, EFGameStrategy L m g → Prop
  | init : ReachedStrategy s s
  | drop {m : ℕ} {g : FinitePartialIso L M N} {t : EFGameStrategy L (m + 1) g} :
      ReachedStrategy s t → ReachedStrategy s t.dropLast
  | forth {m : ℕ} {g : FinitePartialIso L M N} {forth : M → FinitePartialIso L M N}
      {back : N → FinitePartialIso L M N} {hfl : ∀ x, g ≤ forth x} {hfm : ∀ x, x ∈ (forth x).dom}
      {hbl : ∀ y, g ≤ back y} {hbm : ∀ y, y ∈ (back y).cod}
      {fc : ∀ x, EFGameStrategy L m (forth x)} {bc : ∀ y, EFGameStrategy L m (back y)} :
      ReachedStrategy s (.succ forth back hfl hfm hbl hbm fc bc) → ∀ x : M, ReachedStrategy s (fc x)
  | back {m : ℕ} {g : FinitePartialIso L M N} {forth : M → FinitePartialIso L M N}
      {back : N → FinitePartialIso L M N} {hfl : ∀ x, g ≤ forth x} {hfm : ∀ x, x ∈ (forth x).dom}
      {hbl : ∀ y, g ≤ back y} {hbm : ∀ y, y ∈ (back y).cod}
      {fc : ∀ x, EFGameStrategy L m (forth x)} {bc : ∀ y, EFGameStrategy L m (back y)} :
      ReachedStrategy s (.succ forth back hfl hfm hbl hbm fc bc) → ∀ y : N, ReachedStrategy s (bc y)

private theorem reachedStrategy_drop_le {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {k₀ : ℕ} {f₀ : FinitePartialIso L M N}
    {s : EFGameStrategy L k₀ f₀} :
    ∀ {m n : ℕ} {g : FinitePartialIso L M N}, m ≤ n →
      (∃ t : EFGameStrategy L n g, ReachedStrategy s t) →
      ∃ t' : EFGameStrategy L m g, ReachedStrategy s t' := by
  intro m n g hmn ⟨t, ht⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => exact ⟨t, ht⟩
  | succ d ih => exact ih (by omega) t.dropLast (ReachedStrategy.drop ht)

/-- Existence of a `k`-round partial-isomorphism system is equivalent to existence of an explicit
winning `k`-round Duplicator strategy, for any first-order signature `L`. -/
theorem efDuplicatorWins_iff_nonempty_efGameStrategy {L : Language.{u, v}} {k : ℕ}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
    EFDuplicatorWins L k M N ↔ Nonempty (Σ f : FinitePartialIso L M N, EFGameStrategy L k f) := by
  constructor
  · rintro ⟨I, hI⟩
    have hrec : ∀ m : ℕ, m ≤ k → ∀ i : Fin (k + 1), i.1 = m →
        ∀ f ∈ I i, Nonempty (EFGameStrategy L m f) := by
      intro m; induction m with
      | zero => intro _ _ _ f _; exact ⟨.zero f⟩
      | succ m ih =>
        intro hm i hi f hf
        have hmk : m < k := Nat.lt_of_succ_le hm
        have hsucc : (⟨m, hmk⟩ : Fin k).succ = i := Fin.ext hi.symm
        choose forth hfm hfl hfd using fun x ↦ hI.forth ⟨m, hmk⟩ f (hsucc ▸ hf) x
        choose back hbm hbl hbc using fun y ↦ hI.back ⟨m, hmk⟩ f (hsucc ▸ hf) y
        exact ⟨.succ forth back hfl hfd hbl hbc
          (fun x ↦ Classical.choice (ih hmk.le ⟨m, Nat.lt_succ_of_le hmk.le⟩ rfl _ (hfm x)))
          (fun y ↦ Classical.choice (ih hmk.le ⟨m, Nat.lt_succ_of_le hmk.le⟩ rfl _ (hbm y)))⟩
    obtain ⟨f, hf⟩ := hI.nonempty
    exact ⟨⟨f, Classical.choice (hrec k le_rfl ⟨k, Nat.lt_succ_self k⟩ rfl f hf)⟩⟩
  · rintro ⟨⟨f₀, s⟩⟩
    refine ⟨fun i ↦ { g | ∃ t : EFGameStrategy L i.1 g, ReachedStrategy s t },
      ⟨f₀, s, ReachedStrategy.init⟩, fun _ _ hij _ ht ↦ reachedStrategy_drop_le hij ht, ?_, ?_⟩
    · rintro _ _ ⟨t, ht⟩ x; cases t with
      | succ forth _ hfl hfm _ _ fc _ => exact ⟨forth x, ⟨fc x, .forth ht x⟩, hfl x, hfm x⟩
    · rintro _ _ ⟨t, ht⟩ y; cases t with
      | succ _ back _ _ hbl hbm _ bc => exact ⟨back y, ⟨bc y, .back ht y⟩, hbl y, hbm y⟩

/-- Existence of a `k`-round partial-isomorphism system is equivalent to existence of a finite
back-and-forth sequence of ordinal depth `(k : Ordinal.{o})`, for any language `L`. -/
theorem efDuplicatorWins_iff_isFiniteBackAndForthSeq {L : Language.{u, v}} {k : ℕ}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
    EFDuplicatorWins L k M N ↔
      ∃ P : Ordinal.{o} → Set (FinitePartialIso L M N),
        IsFiniteBackAndForthSeq (k : Ordinal.{o}) P := by
  constructor
  · rintro ⟨I, hI⟩
    let P : Ordinal.{o} → Set (FinitePartialIso L M N) := fun α ↦
      { f | ∃ (m : ℕ) (hm : m ≤ k), (m : Ordinal.{o}) = α ∧ f ∈ I ⟨m, Nat.lt_succ_of_le hm⟩ }
    have hsucc : ∀ {β : Ordinal.{o}} {n : ℕ}, β < (k : Ordinal.{o}) →
        (n : Ordinal.{o}) = β + 1 → ∃ m, m < k ∧ m + 1 = n ∧ (m : Ordinal.{o}) = β := by
      intro β n hβ hsn
      obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp (hβ.trans (Ordinal.natCast_lt_omega0 k))
      exact ⟨m, Nat.cast_lt.mp hβ,
        Nat.cast_injective (by simpa only [Nat.cast_add, Nat.cast_one] using hsn.symm), rfl⟩
    refine ⟨P, ⟨hI.nonempty.choose, k, le_rfl, rfl, hI.nonempty.choose_spec⟩, ?_, ?_, ?_⟩
    · intro β γ hβγ hγα f ⟨n, hn, hgn, hf⟩
      obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp
        (hβγ.trans_lt (hγα.trans_lt (Ordinal.natCast_lt_omega0 k)))
      have hmn : m ≤ n := by rwa [← hgn, Nat.cast_le] at hβγ
      exact ⟨m, hmn.trans hn, rfl, hI.antitone hmn hf⟩
    · intro β hβ f ⟨n, _, hsn, hf⟩ x; obtain ⟨m, hmk, rfl, rfl⟩ := hsucc hβ hsn
      obtain ⟨g, hg, hfg, hdom⟩ :=
        hI.forth ⟨m, hmk⟩ f hf x; exact ⟨g, ⟨m, hmk.le, rfl, hg⟩, hfg, hdom⟩
    · intro β hβ f ⟨n, _, hsn, hf⟩ y; obtain ⟨m, hmk, rfl, rfl⟩ := hsucc hβ hsn
      obtain ⟨g, hg, hfg, hcod⟩ :=
        hI.back ⟨m, hmk⟩ f hf y; exact ⟨g, ⟨m, hmk.le, rfl, hg⟩, hfg, hcod⟩
  · rintro ⟨P, hP⟩
    refine ⟨fun i ↦ P (i.1 : Ordinal.{o}), hP.nonempty,
      fun i j hij ↦ hP.antitone (Nat.cast_le.mpr hij) (Nat.cast_le.mpr (Nat.le_of_lt_succ j.2)),
      fun i f hf x ↦ hP.forth (Nat.cast_lt.mpr i.2) f
        (by simpa [Fin.val_succ, Nat.cast_add] using hf) x,
      fun i f hf y ↦ hP.back (Nat.cast_lt.mpr i.2) f
        (by simpa [Fin.val_succ, Nat.cast_add] using hf) y⟩

private theorem equiv_realize_term {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) {ι : Type*} (t : L.Term ι) (a : ι → M) :
    t.realize (e ∘ a) = e (t.realize a) := by
  induction t with
  | var _ => rfl
  | func fn ts ih => simp only [Term.realize_func, e.map_fun]; congr 1; exact funext ih

private theorem equiv_realize_comp {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) {n : ℕ} {ι : Type*}
    (ts : Fin n → L.Term ι) (a : ι → M) :
    (fun i ↦ (ts i).realize (e ∘ a)) = e ∘ fun i ↦ (ts i).realize a :=
  funext fun i ↦ equiv_realize_term e (ts i) a

private noncomputable def finitePartialIsoOfEquiv {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) {s : Set M} (hs : s.Finite) :
    FinitePartialIso L M N where
  dom := s; cod := e '' s; dom_finite := hs; toEquiv := Equiv.Set.image e s e.injective
  map_term_eq {n} a t₁ t₂ := by
    have hN : (fun i ↦ ((Equiv.Set.image e s e.injective (a i) : e '' s) : N)) =
        e ∘ fun i ↦ (a i : M) := rfl
    rw [hN, equiv_realize_term, equiv_realize_term, e.injective.eq_iff]
  map_rel {n l} R a ts := by
    have hN : (fun i ↦ ((Equiv.Set.image e s e.injective (a i) : e '' s) : N)) =
        e ∘ fun i ↦ (a i : M) := rfl
    rw [hN, equiv_realize_comp, e.map_rel]

private noncomputable def mapEquivFinitePartialIso {L : Language.{u, v}}
    {M₁ : Type w} {M₂ : Type w''} {N₁ : Type w'} {N₂ : Type w₃}
    [L.Structure M₁] [L.Structure M₂] [L.Structure N₁] [L.Structure N₂]
    (e₁ : M₁ ≃[L] M₂) (e₂ : N₁ ≃[L] N₂) (f : FinitePartialIso L M₁ N₁) :
    FinitePartialIso L M₂ N₂ :=
  let q₁ : f.dom ≃ e₁ '' f.dom := Equiv.Set.image e₁ f.dom e₁.injective
  let e : e₁ '' f.dom ≃ e₂ '' f.cod :=
    q₁.symm.trans (f.toEquiv.trans (Equiv.Set.image e₂ f.cod e₂.injective))
  { dom := e₁ '' f.dom, cod := e₂ '' f.cod, dom_finite := f.dom_finite.image e₁, toEquiv := e
    map_term_eq {n} a t₁ t₂ := by
      let a₀ : Fin n → f.dom := fun i ↦ q₁.symm (a i)
      have hM : (fun i ↦ (a i : M₂)) = e₁ ∘ fun i ↦ (a₀ i : M₁) :=
        funext fun i ↦ congrArg Subtype.val (q₁.apply_symm_apply (a i)).symm
      have h₁ := congrFun (equiv_realize_comp e₁ ![t₁, t₂] (fun i ↦ (a₀ i : M₁))) 0
      have h₂ := congrFun (equiv_realize_comp e₁ ![t₁, t₂] (fun i ↦ (a₀ i : M₁))) 1
      have h₃ := congrFun (equiv_realize_comp e₂ ![t₁, t₂] (fun i ↦ (f.toEquiv (a₀ i) : N₁))) 0
      have h₄ := congrFun (equiv_realize_comp e₂ ![t₁, t₂] (fun i ↦ (f.toEquiv (a₀ i) : N₁))) 1
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h₁ h₂ h₃ h₄
      rw [hM, show (fun i ↦ (e (a i) : N₂)) = e₂ ∘ fun i ↦ (f.toEquiv (a₀ i) : N₁) from rfl,
        h₁, h₂, h₃, h₄, e₁.injective.eq_iff, e₂.injective.eq_iff]
      exact f.map_term_eq a₀ t₁ t₂
    map_rel {n l} R a ts := by
      let a₀ : Fin n → f.dom := fun i ↦ q₁.symm (a i)
      have hM : (fun i ↦ (a i : M₂)) = e₁ ∘ fun i ↦ (a₀ i : M₁) :=
        funext fun i ↦ congrArg Subtype.val (q₁.apply_symm_apply (a i)).symm
      rw [hM, show (fun i ↦ (e (a i) : N₂)) = e₂ ∘ fun i ↦ (f.toEquiv (a₀ i) : N₁) from rfl,
        equiv_realize_comp, equiv_realize_comp, e₁.map_rel, e₂.map_rel]
      exact f.map_rel R a₀ ts }

private theorem mapEquivFinitePartialIso_le {L : Language.{u, v}}
    {A : Type w} {B : Type w''} {C : Type w'} {D : Type w₃}
    [L.Structure A] [L.Structure B] [L.Structure C] [L.Structure D]
    (eA : A ≃[L] B) (eC : C ≃[L] D) {f f' : FinitePartialIso L A C} (hff' : f ≤ f') :
    mapEquivFinitePartialIso eA eC f ≤ mapEquivFinitePartialIso eA eC f' := by
  refine ⟨Set.image_mono hff'.1, fun z ↦ congrArg (eC ·) ?_⟩
  have hpt : (Equiv.Set.image eA f'.dom eA.injective).symm ⟨z.1, Set.image_mono hff'.1 z.2⟩ =
      ⟨((Equiv.Set.image eA f.dom eA.injective).symm z).1,
        hff'.1 ((Equiv.Set.image eA f.dom eA.injective).symm z).2⟩ :=
    Subtype.ext (eA.injective ((congrArg Subtype.val
      ((Equiv.Set.image eA f'.dom eA.injective).apply_symm_apply
        ⟨z.1, Set.image_mono hff'.1 z.2⟩)).trans (congrArg Subtype.val
          ((Equiv.Set.image eA f.dom eA.injective).apply_symm_apply z)).symm))
  change (f.toEquiv ((Equiv.Set.image eA f.dom eA.injective).symm z) : C) =
    (f'.toEquiv ((Equiv.Set.image eA f'.dom eA.injective).symm
      ⟨z.1, Set.image_mono hff'.1 z.2⟩) : C)
  rw [hpt]; exact (FinitePartialIso.toEquiv_apply_of_le hff' _).symm

private theorem efDuplicatorWins_map_equiv {L : Language.{u, v}} {k : ℕ}
    {A : Type w} {B : Type w''} {C : Type w'} {D : Type w₃}
    [L.Structure A] [L.Structure B] [L.Structure C] [L.Structure D]
    (eA : A ≃[L] B) (eC : C ≃[L] D) (h : EFDuplicatorWins L k A C) :
    EFDuplicatorWins L k B D := by
  obtain ⟨I, hI⟩ := h
  refine ⟨fun i ↦ { g | ∃ f ∈ I i, g = mapEquivFinitePartialIso eA eC f },
    ⟨_, _, hI.nonempty.choose_spec, rfl⟩,
    fun _ _ hij _ ⟨f, hf, hfe⟩ ↦ ⟨f, hI.antitone hij hf, hfe⟩, ?_, ?_⟩
  · rintro i _ ⟨f, hf, rfl⟩ x; obtain ⟨f', hf', hff', hx⟩ := hI.forth i f hf (eA.symm x)
    exact ⟨_, ⟨f', hf', rfl⟩, mapEquivFinitePartialIso_le eA eC hff',
      ⟨eA.symm x, hx, eA.apply_symm_apply x⟩⟩
  · rintro i _ ⟨f, hf, rfl⟩ y; obtain ⟨f', hf', hff', hy⟩ := hI.back i f hf (eC.symm y)
    exact ⟨_, ⟨f', hf', rfl⟩, mapEquivFinitePartialIso_le eA eC hff',
      ⟨eC.symm y, hy, eC.apply_symm_apply y⟩⟩

namespace EFDuplicatorWins

/-- Any `L`-isomorphism `M ≃[L] N` induces a winning `k`-round EF game for every `k`. -/
theorem of_equiv {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) (k : ℕ) : EFDuplicatorWins L k M N := by
  classical
  refine ⟨fun _ ↦ { f | ∃ (s : Set M) (hs : s.Finite), f = finitePartialIsoOfEquiv e hs },
    ⟨_, ∅, Set.finite_empty, rfl⟩, fun _ _ _ ↦ Set.Subset.rfl, ?_, ?_⟩
  · rintro i _ ⟨s, hs, rfl⟩ x
    exact ⟨_, ⟨insert x s, hs.insert x, rfl⟩, ⟨Set.subset_insert x s, fun _ ↦ rfl⟩,
      Set.mem_insert x s⟩
  · rintro i _ ⟨s, hs, rfl⟩ y
    exact ⟨_, ⟨insert (e.symm y) s, hs.insert _, rfl⟩, ⟨Set.subset_insert _ s, fun _ ↦ rfl⟩,
      ⟨e.symm y, Set.mem_insert _ s, e.apply_symm_apply y⟩⟩

/-- Reflexivity of `EFDuplicatorWins`. -/
@[refl] theorem refl (L : Language.{u, v}) (k : ℕ) (M : Type w) [L.Structure M] :
    EFDuplicatorWins L k M M := of_equiv (Language.Equiv.refl L M) k

/-- Symmetry of `EFDuplicatorWins`. -/
@[symm] theorem symm {L : Language.{u, v}} {k : ℕ} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (h : EFDuplicatorWins L k M N) :
    EFDuplicatorWins L k N M := let ⟨_, hI⟩ := h; ⟨_, hI.symm⟩

/-- Downward monotonicity of `EFDuplicatorWins` in the number of rounds. -/
theorem mono {L : Language.{u, v}} {k₁ k₂ : ℕ} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (h : EFDuplicatorWins L k₂ M N) (hk : k₁ ≤ k₂) :
    EFDuplicatorWins L k₁ M N := let ⟨_, hI⟩ := h; ⟨_, hI.mono hk⟩

/-- Transport `EFDuplicatorWins` along `L`-isomorphisms on both structures. -/
theorem congr {L : Language.{u, v}} {k : ℕ}
    {M₁ : Type w} {M₂ : Type w''} {N₁ : Type w'} {N₂ : Type w₃}
    [L.Structure M₁] [L.Structure M₂] [L.Structure N₁] [L.Structure N₂]
    (e₁ : M₁ ≃[L] M₂) (e₂ : N₁ ≃[L] N₂) :
    EFDuplicatorWins L k M₁ N₁ ↔ EFDuplicatorWins L k M₂ N₂ :=
  ⟨efDuplicatorWins_map_equiv e₁ e₂, efDuplicatorWins_map_equiv e₁.symm e₂.symm⟩

end EFDuplicatorWins

/-- Rank-`k` first-order elementary equivalence between `L`-structures `M` and `N`: agreement
on all `L`-sentences of quantifier rank at most `k`. -/
@[expose] def RankKElemEquiv (L : Language.{u, v}) (k : ℕ) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] : Prop :=
  ∀ φ : L.Sentence, φ.quantifierRank ≤ k → (M ⊨ φ ↔ N ⊨ φ)

/-- Definitional unfolding of `RankKElemEquiv`. -/
theorem rankKElemEquiv_def (L : Language.{u, v}) (k : ℕ) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] :
    RankKElemEquiv L k M N = (∀ φ : L.Sentence, φ.quantifierRank ≤ k → (M ⊨ φ ↔ N ⊨ φ)) := rfl

/-- Unfolding characterization of `RankKElemEquiv`. -/
theorem rankKElemEquiv_iff {L : Language.{u, v}} {k : ℕ} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] :
    RankKElemEquiv L k M N ↔ ∀ φ : L.Sentence, φ.quantifierRank ≤ k → (M ⊨ φ ↔ N ⊨ φ) := Iff.rfl

/-- `RankKElemEquiv L k M N` coincides with `L.BoundedRankEquiv k` on empty tuples. -/
theorem rankKElemEquiv_iff_boundedRankEquiv {L : Language.{u, v}} {k : ℕ}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
    RankKElemEquiv L k M N ↔
      L.BoundedRankEquiv k (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) := by
  simp only [rankKElemEquiv_iff, boundedRankEquiv_iff, Sentence.Realize, Formula.Realize]
  constructor <;> intro h φ hφ <;>
    simpa only [Subsingleton.elim (default : Empty → M) Empty.elim,
      Subsingleton.elim (default : Empty → N) Empty.elim,
      Subsingleton.elim (default : Fin 0 → M) Fin.elim0,
      Subsingleton.elim (default : Fin 0 → N) Fin.elim0] using h φ hφ

namespace RankKElemEquiv

@[refl] theorem refl (L : Language.{u, v}) (k : ℕ) (M : Type w) [L.Structure M] :
    RankKElemEquiv L k M M := fun _ _ ↦ Iff.rfl

@[symm] theorem symm {L : Language.{u, v}} {k : ℕ} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (h : RankKElemEquiv L k M N) :
    RankKElemEquiv L k N M := fun φ hφ ↦ (h φ hφ).symm

@[trans] theorem trans {L : Language.{u, v}} {k : ℕ} {M : Type w} {P : Type w''} {N : Type w'}
    [L.Structure M] [L.Structure P] [L.Structure N]
    (h₁ : RankKElemEquiv L k M P) (h₂ : RankKElemEquiv L k P N) :
    RankKElemEquiv L k M N := fun φ hφ ↦ (h₁ φ hφ).trans (h₂ φ hφ)

theorem mono {L : Language.{u, v}} {k₁ k₂ : ℕ} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (h : RankKElemEquiv L k₂ M N) (hk : k₁ ≤ k₂) :
    RankKElemEquiv L k₁ M N := fun φ hφ ↦ h φ (hφ.trans hk)

theorem of_equiv {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) (k : ℕ) : RankKElemEquiv L k M N :=
  rankKElemEquiv_iff_boundedRankEquiv.mpr (by
    simpa only [Subsingleton.elim (e ∘ (Fin.elim0 : Fin 0 → M)) Fin.elim0] using
      Equiv.boundedRankEquiv e k Fin.elim0)

theorem congr {L : Language.{u, v}} {k : ℕ}
    {M₁ : Type w} {M₂ : Type w''} {N₁ : Type w'} {N₂ : Type w₃}
    [L.Structure M₁] [L.Structure M₂] [L.Structure N₁] [L.Structure N₂]
    (e₁ : M₁ ≃[L] M₂) (e₂ : N₁ ≃[L] N₂) :
    RankKElemEquiv L k M₁ N₁ ↔ RankKElemEquiv L k M₂ N₂ :=
  ⟨fun h ↦ (of_equiv e₁.symm k).trans (h.trans (of_equiv e₂ k)),
   fun h ↦ (of_equiv e₁ k).trans (h.trans (of_equiv e₂.symm k))⟩

end RankKElemEquiv

/-- **Arbitrary-signature sufficiency of the Ehrenfeucht–Fraïssé game**: if Duplicator has a
winning `k`-round partial-isomorphism system between `M` and `N` in *any* signature `L`, then
`M` and `N` agree on all `L`-sentences of quantifier rank at most `k`. -/
theorem EFDuplicatorWins.rankKElemEquiv {L : Language.{u, v}} {k : ℕ}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (h : EFDuplicatorWins L k M N) : RankKElemEquiv L k M N := by
  obtain ⟨P, hP⟩ := efDuplicatorWins_iff_isFiniteBackAndForthSeq.{u, v, w, w', 0}.mp h
  intro φ hφ
  rw [← Sentence.realize_toInf (ι := PUnit.{1}) (M := M),
    ← Sentence.realize_toInf (ι := PUnit.{1}) (M := N)]
  refine hP.realize_sentenceInf_iff_of_qrank_le (BoundedFormula.toInf (ι := PUnit.{1}) φ) ?_
  simpa only [BoundedFormula.qrank_toInf_eq_natCast, Ordinal.lift_natCast, Nat.cast_le] using hφ

/-- Over any relational language `L`, Duplicator winning the `k`-round partial-isomorphism game
is equivalent to existence of a winning `TauCeti.EFStrategy`. -/
theorem efDuplicatorWins_iff_nonempty_efStrategy {L : Language.{u, v}} [L.IsRelational]
    {k : ℕ} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
    EFDuplicatorWins L k M N ↔
      Nonempty (TauCeti.EFStrategy L k (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N)) := by
  rw [efDuplicatorWins_iff_isFiniteBackAndForthSeq.{u, v, w, w', 0},
    ← bfEquiv_iff_exists_isFiniteBackAndForthSeq, ← TauCeti.EFStrategy.nonempty_iff_bfEquiv]

/-- **Six-way finite relational Ehrenfeucht–Fraïssé theorem**: over any finite relational
language `L`, Duplicator winning the `k`-round EF game, existence of an explicit `EFGameStrategy`,
existence of a `TauCeti.EFStrategy`, depth-`k` back-and-forth equivalence, rank-`k` elementary
equivalence, and realization of the depth-`k` Hintikka sentence are all equivalent. -/
theorem ehrenfeuchtFraisse_tfae {L : Language.{u, v}} [L.IsRelational]
    [Finite (Σ l, L.Relations l)] {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (k : ℕ) :
    List.TFAE [
      EFDuplicatorWins L k M N,
      Nonempty (Σ f : FinitePartialIso L M N, EFGameStrategy L k f),
      Nonempty (TauCeti.EFStrategy L k (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N)),
      TauCeti.BFEquiv (L := L) (k : Ordinal.{0}) 0
        (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N),
      RankKElemEquiv L k M N,
      (L.hintikkaFormula k (Fin.elim0 : Fin 0 → M)).Realize
        Empty.elim (Fin.elim0 : Fin 0 → N)] := by
  have ht := ehrenfeucht_fraisse_tfae.{u, v, w, w', 0} (L := L) k
    (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N)
  tfae_have 1 ↔ 2 := efDuplicatorWins_iff_nonempty_efGameStrategy
  tfae_have 1 ↔ 3 := efDuplicatorWins_iff_nonempty_efStrategy
  tfae_have 3 ↔ 4 := TauCeti.EFStrategy.nonempty_iff_bfEquiv
  tfae_have 4 ↔ 5 := by rw [rankKElemEquiv_iff_boundedRankEquiv]; exact ht.out 1 3
  tfae_have 4 ↔ 6 := ht.out 1 4
  tfae_finish

/-- Over a finite relational language, `EFDuplicatorWins L k M N` is equivalent to
`RankKElemEquiv L k M N`. -/
theorem ehrenfeuchtFraisse_iff_rankKElemEquiv {L : Language.{u, v}} [L.IsRelational]
    [Finite (Σ l, L.Relations l)] {k : ℕ} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] :
    EFDuplicatorWins L k M N ↔ RankKElemEquiv L k M N :=
  (ehrenfeuchtFraisse_tfae k).out 1 5

/-- Over a finite relational language, winning every finite-round EF game is equivalent to
first-order elementary equivalence `M ≅[L] N`. -/
theorem forall_efDuplicatorWins_iff_elementarilyEquivalent {L : Language.{u, v}}
    [L.IsRelational] [Finite (Σ l, L.Relations l)] {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] :
    (∀ k : ℕ, EFDuplicatorWins L k M N) ↔ M ≅[L] N := by
  simp only [ehrenfeuchtFraisse_iff_rankKElemEquiv, rankKElemEquiv_iff_boundedRankEquiv]
  exact forall_boundedRankEquiv_elim0_iff_elementarilyEquivalent

/-- **Sharpness of finite relational vocabulary**: over the infinite unary relational language
`TauCeti.natPredicateLanguage`, `FinSuppBits` and `FinSuppBitsWithAllTrue` satisfy
`RankKElemEquiv` for every finite rank `k : ℕ` (in fact `M ≅[L] N`), yet Duplicator loses the
`1`-round Ehrenfeucht–Fraïssé game. -/
theorem exists_infiniteRelational_rankKElemEquiv_not_efDuplicatorWins :
    ∃ (L : Language.{0, 0}) (_ : L.IsRelational) (M N : Type)
      (_ : L.Structure M) (_ : L.Structure N),
      Infinite (L.Relations 1) ∧ (∀ l ≠ 1, IsEmpty (L.Relations l)) ∧
        Countable M ∧ Countable N ∧
        (∀ k : ℕ, RankKElemEquiv L k M N) ∧ ¬ EFDuplicatorWins L 1 M N := by
  refine ⟨TauCeti.natPredicateLanguage, inferInstance, FinSuppBits, FinSuppBitsWithAllTrue,
    inferInstance, inferInstance,
    Infinite.of_injective TauCeti.NatPredicateRel.pred (fun _ _ h ↦ by cases h; rfl),
    fun l hl ↦ ⟨fun R ↦ by cases R; exact hl rfl⟩,
    inferInstance, inferInstance,
    fun k ↦ rankKElemEquiv_iff_boundedRankEquiv.mpr
      (forall_boundedRankEquiv_elim0_iff_elementarilyEquivalent.mpr
        elementarilyEquivalent_finSuppBits_finSuppBitsWithAllTrue k), fun h ↦ ?_⟩
  obtain ⟨hstrategy⟩ := efDuplicatorWins_iff_nonempty_efStrategy.mp h
  exact not_bfEquiv_one_finSuppBits_finSuppBitsWithAllTrue.{0}
    (by simpa only [Nat.cast_one] using TauCeti.EFStrategy.bfEquiv.{0, 0, 0, 0, 0} hstrategy)

/-! ### Feferman–Vaught disjoint-sum and ordered-sum composition -/

/-- Dedicated disjoint-sum carrier `M₁ ⊔ M₂` supporting relational and ordered sum structures
without introducing orphan instances on `Sum`. -/
inductive DisjointSum (M₁ : Type w) (M₂ : Type w') : Type (max w w')
  | inl : M₁ → DisjointSum M₁ M₂
  | inr : M₂ → DisjointSum M₁ M₂

namespace DisjointSum

/-- Canonical equivalence between `DisjointSum M₁ M₂` and `M₁ ⊕ M₂`. -/
@[expose] def equivSum (M₁ : Type w) (M₂ : Type w') : DisjointSum M₁ M₂ ≃ M₁ ⊕ M₂ where
  toFun | .inl x => .inl x | .inr y => .inr y
  invFun | .inl x => .inl x | .inr y => .inr y
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

@[simp] theorem equivSum_inl {M₁ : Type w} {M₂ : Type w'} (x : M₁) :
    equivSum M₁ M₂ (.inl x) = .inl x := rfl

@[simp] theorem equivSum_inr {M₁ : Type w} {M₂ : Type w'} (y : M₂) :
    equivSum M₁ M₂ (.inr y) = .inr y := rfl

@[simp] theorem equivSum_symm_inl {M₁ : Type w} {M₂ : Type w'} (x : M₁) :
    (equivSum M₁ M₂).symm (.inl x) = .inl x := rfl

@[simp] theorem equivSum_symm_inr {M₁ : Type w} {M₂ : Type w'} (y : M₂) :
    (equivSum M₁ M₂).symm (.inr y) = .inr y := rfl

theorem inl_injective {M₁ : Type w} {M₂ : Type w'} :
    Function.Injective (@DisjointSum.inl M₁ M₂) := fun _ _ h ↦ by cases h; rfl

theorem inr_injective {M₁ : Type w} {M₂ : Type w'} :
    Function.Injective (@DisjointSum.inr M₁ M₂) := fun _ _ h ↦ by cases h; rfl

@[simp] theorem inl_ne_inr {M₁ : Type w} {M₂ : Type w'} (x : M₁) (y : M₂) :
    DisjointSum.inl x ≠ DisjointSum.inr y := fun h ↦ by cases h

@[simp] theorem inr_ne_inl {M₁ : Type w} {M₂ : Type w'} (y : M₂) (x : M₁) :
    DisjointSum.inr y ≠ DisjointSum.inl x := fun h ↦ by cases h

/-- Disjoint-union `L`-structure on `DisjointSum M₁ M₂` for relational languages without `0`-ary
relations: a tuple satisfies `R` iff it lies wholly inside `M₁` or wholly inside `M₂`. -/
instance instStructure {L : Language.{u, v}} [L.IsRelational] [IsEmpty (L.Relations 0)]
    {M₁ : Type w} {M₂ : Type w'} [L.Structure M₁] [L.Structure M₂] :
    L.Structure (DisjointSum M₁ M₂) where
  funMap f := isEmptyElim f
  RelMap {l} R x := match l, x with
    | 0, _ => isEmptyElim R
    | _ + 1, x => (∃ a : Fin (_ + 1) → M₁, x = DisjointSum.inl ∘ a ∧ Structure.RelMap R a) ∨
        (∃ b : Fin (_ + 1) → M₂, x = DisjointSum.inr ∘ b ∧ Structure.RelMap R b)

end DisjointSum

@[simp] theorem disjointSum_relMap_inl {L : Language.{u, v}} [L.IsRelational]
    [IsEmpty (L.Relations 0)] {M₁ : Type w} {M₂ : Type w'} [L.Structure M₁] [L.Structure M₂]
    {l : ℕ} (R : L.Relations l) (a : Fin l → M₁) :
    Structure.RelMap R (DisjointSum.inl ∘ a : Fin l → DisjointSum M₁ M₂) ↔
      Structure.RelMap R a := by
  cases l with
  | zero => exact isEmptyElim R
  | succ l =>
    refine ⟨?_, fun h ↦ Or.inl ⟨a, rfl, h⟩⟩
    rintro (⟨a', ha, h⟩ | ⟨_, hb, _⟩)
    · rwa [show a = a' from funext fun i ↦ DisjointSum.inl_injective (congrFun ha i)]
    · exact absurd (congrFun hb 0) (DisjointSum.inl_ne_inr _ _)

@[simp] theorem disjointSum_relMap_inr {L : Language.{u, v}} [L.IsRelational]
    [IsEmpty (L.Relations 0)] {M₁ : Type w} {M₂ : Type w'} [L.Structure M₁] [L.Structure M₂]
    {l : ℕ} (R : L.Relations l) (b : Fin l → M₂) :
    Structure.RelMap R (DisjointSum.inr ∘ b : Fin l → DisjointSum M₁ M₂) ↔
      Structure.RelMap R b := by
  cases l with
  | zero => exact isEmptyElim R
  | succ l =>
    refine ⟨?_, fun h ↦ Or.inr ⟨b, rfl, h⟩⟩
    rintro (⟨_, ha, _⟩ | ⟨b', hb, h⟩)
    · exact absurd (congrFun ha 0) (DisjointSum.inr_ne_inl _ _)
    · rwa [show b = b' from funext fun i ↦ DisjointSum.inr_injective (congrFun hb i)]

theorem not_disjointSum_relMap_mixed {L : Language.{u, v}} [L.IsRelational]
    [IsEmpty (L.Relations 0)] {M₁ : Type w} {M₂ : Type w'} [L.Structure M₁] [L.Structure M₂]
    {l : ℕ} (R : L.Relations l) {x : Fin l → DisjointSum M₁ M₂}
    {i j : Fin l} {u : M₁} {v : M₂} (hi : x i = .inl u) (hj : x j = .inr v) :
    ¬ Structure.RelMap R x := by
  cases l with
  | zero => exact isEmptyElim R
  | succ l =>
    rintro (⟨_, ha, _⟩ | ⟨_, hb, _⟩)
    · exact DisjointSum.inr_ne_inl _ _ (hj ▸ congrFun ha j)
    · exact DisjointSum.inl_ne_inr _ _ (hi ▸ congrFun hb i)

@[simp] theorem disjointSum_relMap_inl_inr {L : Language.{u, v}} [L.IsRelational]
    [IsEmpty (L.Relations 0)] {M₁ : Type w} {M₂ : Type w'} [L.Structure M₁] [L.Structure M₂]
    (R : L.Relations 2) (u : M₁) (v : M₂) :
    ¬ Structure.RelMap R ![DisjointSum.inl u, DisjointSum.inr v] :=
  not_disjointSum_relMap_mixed R (i := 0) (j := 1) rfl rfl

@[simp] theorem disjointSum_relMap_inr_inl {L : Language.{u, v}} [L.IsRelational]
    [IsEmpty (L.Relations 0)] {M₁ : Type w} {M₂ : Type w'} [L.Structure M₁] [L.Structure M₂]
    (R : L.Relations 2) (v : M₂) (u : M₁) :
    ¬ Structure.RelMap R ![DisjointSum.inr v, DisjointSum.inl u] :=
  not_disjointSum_relMap_mixed R (i := 1) (j := 0) rfl rfl

/-- In any relational signature, every term in `Fin n` is a variable. -/
theorem relTerm_var_eq {L : Language.{u, v}} [L.IsRelational] {n : ℕ}
    (t : L.Term (Fin n)) : ∃ i : Fin n, t = .var i := by
  cases t with | var i => exact ⟨i, rfl⟩ | func fn _ => exact isEmptyElim fn

private def disjointSumDom {M₁ : Type w} {M₂ : Type w'} (d₁ : Set M₁) (d₂ : Set M₂) :
    Set (DisjointSum M₁ M₂) :=
  { x | match x with | .inl u => u ∈ d₁ | .inr v => v ∈ d₂ }

private theorem disjointSumDom_finite {M₁ : Type w} {M₂ : Type w'} {d₁ : Set M₁} {d₂ : Set M₂}
    (h₁ : d₁.Finite) (h₂ : d₂.Finite) : (disjointSumDom d₁ d₂).Finite := by
  have heq : disjointSumDom d₁ d₂ = DisjointSum.inl '' d₁ ∪ DisjointSum.inr '' d₂ := by
    ext (u | v) <;> simp [disjointSumDom, DisjointSum.inl_injective.eq_iff,
      DisjointSum.inr_injective.eq_iff]
  rw [heq]; exact (h₁.image _).union (h₂.image _)

private def disjointSumEquiv {M₁ : Type w} {M₂ : Type w'} {N₁ : Type w''} {N₂ : Type w₃}
    {d₁ : Set M₁} {c₁ : Set N₁} {d₂ : Set M₂} {c₂ : Set N₂} (e₁ : d₁ ≃ c₁) (e₂ : d₂ ≃ c₂) :
    ↥(disjointSumDom d₁ d₂) ≃ ↥(disjointSumDom c₁ c₂) where
  toFun | ⟨.inl u, hu⟩ => ⟨.inl (e₁ ⟨u, hu⟩ : N₁), (e₁ ⟨u, hu⟩).2⟩
        | ⟨.inr v, hv⟩ => ⟨.inr (e₂ ⟨v, hv⟩ : N₂), (e₂ ⟨v, hv⟩).2⟩
  invFun | ⟨.inl u, hu⟩ => ⟨.inl (e₁.symm ⟨u, hu⟩ : M₁), (e₁.symm ⟨u, hu⟩).2⟩
         | ⟨.inr v, hv⟩ => ⟨.inr (e₂.symm ⟨v, hv⟩ : M₂), (e₂.symm ⟨v, hv⟩).2⟩
  left_inv := fun | ⟨.inl _, _⟩ => by simp | ⟨.inr _, _⟩ => by simp
  right_inv := fun | ⟨.inl _, _⟩ => by simp | ⟨.inr _, _⟩ => by simp

private lemma disjointSum_map_rel_aux {L : Language.{u, v}} [L.IsRelational]
    [IsEmpty (L.Relations 0)] {M₁ : Type w} {M₂ : Type w'} {N₁ : Type w''} {N₂ : Type w₃}
    [L.Structure M₁] [L.Structure M₂] [L.Structure N₁] [L.Structure N₂]
    (f₁ : FinitePartialIso L M₁ N₁) (f₂ : FinitePartialIso L M₂ N₂)
    {l : ℕ} (R : L.Relations l) (x : Fin l → disjointSumDom f₁.dom f₂.dom) :
    Structure.RelMap R (fun i ↦ (x i : DisjointSum M₁ M₂)) ↔
      Structure.RelMap R (fun i ↦ (disjointSumEquiv f₁.toEquiv f₂.toEquiv (x i) :
        DisjointSum N₁ N₂)) := by
  classical
  by_cases h1 : ∀ i, ∃ u : M₁, (x i : DisjointSum M₁ M₂) = .inl u
  · choose u hu using h1
    let u' : Fin l → f₁.dom := fun i ↦ ⟨u i, by have h := (x i).2; rw [hu i] at h; exact h⟩
    have hsub : ∀ i, x i = ⟨.inl (u' i : M₁), (u' i).2⟩ := fun i ↦ Subtype.ext (hu i)
    rw [show (fun i ↦ (x i : DisjointSum M₁ M₂)) = DisjointSum.inl ∘ fun i ↦ (u' i : M₁) from
        funext fun i ↦ congrArg Subtype.val (hsub i),
      show (fun i ↦ (disjointSumEquiv f₁.toEquiv f₂.toEquiv (x i) : DisjointSum N₁ N₂)) =
        DisjointSum.inl ∘ fun i ↦ (f₁.toEquiv (u' i) : N₁) from by ext i; rw [hsub i]; rfl,
      disjointSum_relMap_inl, disjointSum_relMap_inl]
    exact f₁.map_rel R u' (fun i ↦ .var i)
  · push Not at h1; obtain ⟨j, hj⟩ := h1
    rcases hjv : x j with ⟨u₀ | v, hv⟩
    · exact absurd (congrArg Subtype.val hjv) (hj u₀)
    · by_cases h2 : ∀ i, ∃ w : M₂, (x i : DisjointSum M₁ M₂) = .inr w
      · choose w hw using h2
        let w' : Fin l → f₂.dom := fun i ↦ ⟨w i, by have h := (x i).2; rw [hw i] at h; exact h⟩
        have hsub : ∀ i, x i = ⟨.inr (w' i : M₂), (w' i).2⟩ := fun i ↦ Subtype.ext (hw i)
        rw [show (fun i ↦ (x i : DisjointSum M₁ M₂)) = DisjointSum.inr ∘ fun i ↦ (w' i : M₂) from
            funext fun i ↦ congrArg Subtype.val (hsub i),
          show (fun i ↦ (disjointSumEquiv f₁.toEquiv f₂.toEquiv (x i) : DisjointSum N₁ N₂)) =
            DisjointSum.inr ∘ fun i ↦ (f₂.toEquiv (w' i) : N₂) from by ext i; rw [hsub i]; rfl,
          disjointSum_relMap_inr, disjointSum_relMap_inr]
        exact f₂.map_rel R w' (fun i ↦ .var i)
      · push Not at h2; obtain ⟨i, hi⟩ := h2
        rcases hiu : x i with ⟨u | w₀, hu⟩
        · exact iff_of_false
            (not_disjointSum_relMap_mixed R (congrArg Subtype.val hiu) (congrArg Subtype.val hjv))
            (not_disjointSum_relMap_mixed R
              (show (disjointSumEquiv f₁.toEquiv f₂.toEquiv (x i) : DisjointSum N₁ N₂) =
                .inl (f₁.toEquiv ⟨u, hu⟩ : N₁) by simp [hiu, disjointSumEquiv])
              (show (disjointSumEquiv f₁.toEquiv f₂.toEquiv (x j) : DisjointSum N₁ N₂) =
                .inr (f₂.toEquiv ⟨v, hv⟩ : N₂) by simp [hjv, disjointSumEquiv]))
        · exact absurd (congrArg Subtype.val hiu) (hi w₀)

/-- Disjoint sum of two finite partial `L`-isomorphisms `f₁ : M₁ ≃ₚ N₁` and `f₂ : M₂ ≃ₚ N₂`. -/
def FinitePartialIso.disjointSum {L : Language.{u, v}} [L.IsRelational] [IsEmpty (L.Relations 0)]
    {M₁ : Type w} {M₂ : Type w'} {N₁ : Type w''} {N₂ : Type w₃}
    [L.Structure M₁] [L.Structure M₂] [L.Structure N₁] [L.Structure N₂]
    (f₁ : FinitePartialIso L M₁ N₁) (f₂ : FinitePartialIso L M₂ N₂) :
    FinitePartialIso L (DisjointSum M₁ M₂) (DisjointSum N₁ N₂) where
  dom := disjointSumDom f₁.dom f₂.dom
  cod := disjointSumDom f₁.cod f₂.cod
  dom_finite := disjointSumDom_finite f₁.dom_finite f₂.dom_finite
  toEquiv := disjointSumEquiv f₁.toEquiv f₂.toEquiv
  map_term_eq {n} a t₁ t₂ := by
    obtain ⟨i, rfl⟩ := relTerm_var_eq (L := L) t₁; obtain ⟨j, rfl⟩ := relTerm_var_eq (L := L) t₂
    simp only [Term.realize_var]
    exact ⟨fun h ↦ congrArg Subtype.val
      (congrArg (disjointSumEquiv f₁.toEquiv f₂.toEquiv) (Subtype.ext h)),
      fun h ↦ congrArg Subtype.val
        ((disjointSumEquiv f₁.toEquiv f₂.toEquiv).injective (Subtype.ext h))⟩
  map_rel {n l} R a ts := by
    classical
    choose g hg using fun i ↦ relTerm_var_eq (L := L) (ts i)
    obtain rfl : ts = fun i ↦ Term.var (g i) := funext hg
    simp only [Term.realize_var]
    exact disjointSum_map_rel_aux f₁ f₂ R (a ∘ g)

private theorem disjointSum_le_disjointSum {L : Language.{u, v}} [L.IsRelational]
    [IsEmpty (L.Relations 0)] {M₁ : Type w} {M₂ : Type w'} {N₁ : Type w''} {N₂ : Type w₃}
    [L.Structure M₁] [L.Structure M₂] [L.Structure N₁] [L.Structure N₂]
    {f₁ g₁ : FinitePartialIso L M₁ N₁} {f₂ g₂ : FinitePartialIso L M₂ N₂}
    (h₁ : f₁ ≤ g₁) (h₂ : f₂ ≤ g₂) :
    FinitePartialIso.disjointSum f₁ f₂ ≤ FinitePartialIso.disjointSum g₁ g₂ := by
  refine ⟨fun | .inl _, hx => h₁.1 hx | .inr _, hx => h₂.1 hx, fun x ↦ ?_⟩
  rcases x with ⟨u | v, hx⟩
  · exact congrArg DisjointSum.inl (FinitePartialIso.toEquiv_apply_of_le h₁ hx).symm
  · exact congrArg DisjointSum.inr (FinitePartialIso.toEquiv_apply_of_le h₂ hx).symm

/-- Product/sum composition principle for `k`-round Ehrenfeucht–Fraïssé games. -/
theorem efDuplicatorWins_prod {L : Language.{u, v}} {k : ℕ}
    {M₁ : Type w} {M₂ : Type w'} {N₁ : Type w''} {N₂ : Type w₃} {M : Type w₄} {N : Type o}
    [L.Structure M₁] [L.Structure M₂] [L.Structure N₁] [L.Structure N₂]
    [L.Structure M] [L.Structure N]
    (op : FinitePartialIso L M₁ N₁ → FinitePartialIso L M₂ N₂ → FinitePartialIso L M N)
    (hop_le : ∀ {f₁ g₁ f₂ g₂}, f₁ ≤ g₁ → f₂ ≤ g₂ → op f₁ f₂ ≤ op g₁ g₂)
    (hforth : ∀ f₁ f₂ (x : M), (∃ x₁ : M₁, ∀ g₁, x₁ ∈ g₁.dom → x ∈ (op g₁ f₂).dom) ∨
      (∃ x₂ : M₂, ∀ g₂, x₂ ∈ g₂.dom → x ∈ (op f₁ g₂).dom))
    (hback : ∀ f₁ f₂ (y : N), (∃ y₁ : N₁, ∀ g₁, y₁ ∈ g₁.cod → y ∈ (op g₁ f₂).cod) ∨
      (∃ y₂ : N₂, ∀ g₂, y₂ ∈ g₂.cod → y ∈ (op f₁ g₂).cod))
    (h₁ : EFDuplicatorWins L k M₁ N₁) (h₂ : EFDuplicatorWins L k M₂ N₂) :
    EFDuplicatorWins L k M N := by
  obtain ⟨I₁, hI₁⟩ := h₁; obtain ⟨I₂, hI₂⟩ := h₂
  refine ⟨fun i ↦ { f | ∃ f₁ ∈ I₁ i, ∃ f₂ ∈ I₂ i, f = op f₁ f₂ },
    ⟨_, _, hI₁.nonempty.choose_spec, _, hI₂.nonempty.choose_spec, rfl⟩,
    fun _ _ hij _ ⟨f₁, hf₁, f₂, hf₂, hfe⟩ ↦
      ⟨f₁, hI₁.antitone hij hf₁, f₂, hI₂.antitone hij hf₂, hfe⟩,
    ?_, ?_⟩
  · rintro i _ ⟨f₁, hf₁, f₂, hf₂, rfl⟩ x
    rcases hforth f₁ f₂ x with ⟨x₁, hx₁⟩ | ⟨x₂, hx₂⟩
    · obtain ⟨g₁, hg₁, hfg₁, hm⟩ := hI₁.forth i f₁ hf₁ x₁
      exact ⟨_, ⟨g₁, hg₁, f₂, hI₂.antitone (Fin.castSucc_le_succ i) hf₂, rfl⟩,
        hop_le hfg₁ le_rfl, hx₁ g₁ hm⟩
    · obtain ⟨g₂, hg₂, hfg₂, hm⟩ := hI₂.forth i f₂ hf₂ x₂
      exact ⟨_, ⟨f₁, hI₁.antitone (Fin.castSucc_le_succ i) hf₁, g₂, hg₂, rfl⟩,
        hop_le le_rfl hfg₂, hx₂ g₂ hm⟩
  · rintro i _ ⟨f₁, hf₁, f₂, hf₂, rfl⟩ y
    rcases hback f₁ f₂ y with ⟨y₁, hy₁⟩ | ⟨y₂, hy₂⟩
    · obtain ⟨g₁, hg₁, hfg₁, hm⟩ := hI₁.back i f₁ hf₁ y₁
      exact ⟨_, ⟨g₁, hg₁, f₂, hI₂.antitone (Fin.castSucc_le_succ i) hf₂, rfl⟩,
        hop_le hfg₁ le_rfl, hy₁ g₁ hm⟩
    · obtain ⟨g₂, hg₂, hfg₂, hm⟩ := hI₂.back i f₂ hf₂ y₂
      exact ⟨_, ⟨f₁, hI₁.antitone (Fin.castSucc_le_succ i) hf₁, g₂, hg₂, rfl⟩,
        hop_le le_rfl hfg₂, hy₂ g₂ hm⟩

/-- **Feferman–Vaught disjoint-sum composition for EF games**: if Duplicator wins `k` rounds
between `M₁, N₁` and between `M₂, N₂`, then Duplicator wins `k` rounds between
`DisjointSum M₁ M₂` and `DisjointSum N₁ N₂`. -/
theorem disjointSum_efDuplicatorWins {L : Language.{u, v}} [L.IsRelational]
    [IsEmpty (L.Relations 0)] {k : ℕ}
    {M₁ : Type w} {M₂ : Type w'} {N₁ : Type w''} {N₂ : Type w₃}
    [L.Structure M₁] [L.Structure M₂] [L.Structure N₁] [L.Structure N₂]
    (h₁ : EFDuplicatorWins L k M₁ N₁) (h₂ : EFDuplicatorWins L k M₂ N₂) :
    EFDuplicatorWins L k (DisjointSum M₁ M₂) (DisjointSum N₁ N₂) :=
  efDuplicatorWins_prod FinitePartialIso.disjointSum disjointSum_le_disjointSum
    (fun _ _ x ↦ match x with
      | .inl u => Or.inl ⟨u, fun _ hu ↦ hu⟩ | .inr v => Or.inr ⟨v, fun _ hv ↦ hv⟩)
    (fun _ _ y ↦ match y with
      | .inl u => Or.inl ⟨u, fun _ hu ↦ hu⟩ | .inr v => Or.inr ⟨v, fun _ hv ↦ hv⟩) h₁ h₂

/-- **Feferman–Vaught disjoint-sum composition for rank-`k` elementary equivalence** over a
finite relational language without `0`-ary relations. -/
theorem disjointSum_rankKElemEquiv {L : Language.{u, v}} [L.IsRelational]
    [Finite (Σ l, L.Relations l)] [IsEmpty (L.Relations 0)] {k : ℕ}
    {M₁ : Type w} {M₂ : Type w'} {N₁ : Type w''} {N₂ : Type w₃}
    [L.Structure M₁] [L.Structure M₂] [L.Structure N₁] [L.Structure N₂]
    (h₁ : RankKElemEquiv L k M₁ N₁) (h₂ : RankKElemEquiv L k M₂ N₂) :
    RankKElemEquiv L k (DisjointSum M₁ M₂) (DisjointSum N₁ N₂) :=
  ehrenfeuchtFraisse_iff_rankKElemEquiv.mp (disjointSum_efDuplicatorWins
    (ehrenfeuchtFraisse_iff_rankKElemEquiv.mpr h₁) (ehrenfeuchtFraisse_iff_rankKElemEquiv.mpr h₂))

/-- Non-vacuity and separation witness for `EFGameStrategy`, `DisjointSum`, and `EFDuplicatorWins`:
Duplicator wins `1` round on `DisjointSum (Fin 1) (Fin 1)`, yielding a nonempty `EFGameStrategy`,
whereas Duplicator loses the `2`-round game between `Fin 1` and `DisjointSum (Fin 1) (Fin 1)`. -/
private theorem exists_efGameStrategy_and_disjointSum_witness :
    @EFDuplicatorWins Language.empty 1 (DisjointSum (Fin 1) (Fin 1))
      (DisjointSum (Fin 1) (Fin 1))
      (@DisjointSum.instStructure Language.empty _ _ (Fin 1) (Fin 1)
        Language.emptyStructure Language.emptyStructure)
      (@DisjointSum.instStructure Language.empty _ _ (Fin 1) (Fin 1)
        Language.emptyStructure Language.emptyStructure) ∧
    Nonempty (Σ f : @FinitePartialIso Language.empty (DisjointSum (Fin 1) (Fin 1))
      (DisjointSum (Fin 1) (Fin 1))
      (@DisjointSum.instStructure Language.empty _ _ (Fin 1) (Fin 1)
        Language.emptyStructure Language.emptyStructure)
      (@DisjointSum.instStructure Language.empty _ _ (Fin 1) (Fin 1)
        Language.emptyStructure Language.emptyStructure),
      @EFGameStrategy Language.empty (DisjointSum (Fin 1) (Fin 1))
        (DisjointSum (Fin 1) (Fin 1))
        (@DisjointSum.instStructure Language.empty _ _ (Fin 1) (Fin 1)
          Language.emptyStructure Language.emptyStructure)
        (@DisjointSum.instStructure Language.empty _ _ (Fin 1) (Fin 1)
          Language.emptyStructure Language.emptyStructure) 1 f) ∧
    ¬ @EFDuplicatorWins Language.empty 2 (Fin 1) (DisjointSum (Fin 1) (Fin 1))
      Language.emptyStructure
      (@DisjointSum.instStructure Language.empty _ _ (Fin 1) (Fin 1)
        Language.emptyStructure Language.emptyStructure) := by
  let _ : Language.empty.Structure (Fin 1) := Language.emptyStructure
  have hdisj : @EFDuplicatorWins Language.empty 1 (DisjointSum (Fin 1) (Fin 1))
      (DisjointSum (Fin 1) (Fin 1)) DisjointSum.instStructure DisjointSum.instStructure :=
    disjointSum_efDuplicatorWins (EFDuplicatorWins.refl _ 1 _) (EFDuplicatorWins.refl _ 1 _)
  refine ⟨hdisj, efDuplicatorWins_iff_nonempty_efGameStrategy.mp hdisj, fun hwin ↦ ?_⟩
  let φ : Language.empty.Sentence :=
    ∃' ∃' ∼((&0 : Language.empty.Term (Empty ⊕ Fin 2)).bdEqual &1)
  have hqr : φ.quantifierRank ≤ 2 := by simp [φ]
  have hiff := hwin.rankKElemEquiv φ hqr
  have hR : DisjointSum (Fin 1) (Fin 1) ⊨ φ := by
    simp only [φ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
      BoundedFormula.realize_not, BoundedFormula.realize_bdEqual]
    exact ⟨DisjointSum.inl 0, DisjointSum.inr 0, by simp [Fin.snoc]⟩
  have hL := hiff.mpr hR
  simp only [φ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_not, BoundedFormula.realize_bdEqual] at hL
  rcases hL with ⟨x, y, hxy⟩
  exact hxy (by simp [Fin.snoc, Subsingleton.elim x y])

end

end PaperLib.ModelTheory.HintikkaEFPreservation
