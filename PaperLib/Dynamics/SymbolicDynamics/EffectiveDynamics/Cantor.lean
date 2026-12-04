module

public import PaperLib.Computability.ComputableAnalysis.WordMachine
public import PaperLib.Computability.Halting.Completeness
public import Mathlib.Dynamics.SymbolicDynamics.Basic

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import PaperLib.Computability.TuringDegree.Enumeration.Basic
import TauCeti.Computability.Primrec.List

/-!
# Effectively Closed Subsets and Computable Maps on Cantor Spaces

Effective descriptive dynamics on Cantor spaces `ℕ → A` and product spaces `α → Bool`:
effective bijections to `ℕ` (`PaperLib.Computability.equivNatOfInfinite`,
`PaperLib.Computability.prodNatEquivNat`), canonical `Primcodable` encoding and cylinders for
`SymbolicDynamics.FullShift.Pattern`, effectively closed sets
`PaperLib.Dynamics.IsEffectivelyClosed` with compactness and closure properties, computable
Cantor maps `PaperLib.Dynamics.IsComputableCantorMap` with image and graph-disagreement theorems,
pattern-based effective closedness `PaperLib.Dynamics.IsEffectivelyClosedPi` with bridge and
invariance theorems, and positive/negative singleton benchmarks.

## Main declarations

- `PaperLib.Computability.equivNatOfInfinite`,
  `PaperLib.Computability.primrec_equivNatOfInfinite`,
  `PaperLib.Computability.computable_equivNatOfInfinite`,
  `PaperLib.Computability.computable_equivNatOfInfinite_symm`,
  `PaperLib.Computability.prodNatEquivNat`,
  `PaperLib.Computability.computable_prodNatEquivNat`,
  `PaperLib.Computability.computable_prodNatEquivNat_symm`.
- `PaperLib.SymbolicDynamics.FullShift.Pattern.toSortedList`,
  `PaperLib.SymbolicDynamics.FullShift.Pattern.ofAssocList`,
  `PaperLib.SymbolicDynamics.FullShift.Pattern.instPrimcodable`,
  `PaperLib.SymbolicDynamics.FullShift.Pattern.primrec_toSortedList`,
  `PaperLib.SymbolicDynamics.FullShift.Pattern.computable_ofAssocList`,
  `PaperLib.SymbolicDynamics.FullShift.Pattern.mem_support_iff_mem_map_fst_toSortedList`,
  `PaperLib.SymbolicDynamics.FullShift.Pattern.patternCylinder`,
  `PaperLib.SymbolicDynamics.FullShift.Pattern.isOpen_patternCylinder`,
  `PaperLib.SymbolicDynamics.FullShift.Pattern.isClosed_patternCylinder`.
- `PaperLib.Dynamics.IsEffectivelyClosed`, `PaperLib.Dynamics.IsEffectivelyClosed.isClosed`,
  `PaperLib.Dynamics.IsEffectivelyClosed.isCompact`,
  `PaperLib.Dynamics.isEffectivelyClosed_empty`, `PaperLib.Dynamics.isEffectivelyClosed_univ`,
  `PaperLib.Dynamics.isEffectivelyClosed_wordCylinder`,
  `PaperLib.Dynamics.isEffectivelyClosed_compl_wordCylinder`,
  `PaperLib.Dynamics.IsEffectivelyClosed.inter`, `PaperLib.Dynamics.IsEffectivelyClosed.union`,
  `PaperLib.Dynamics.isEffectivelyClosed_iInter_uniform`,
  `PaperLib.Dynamics.IsEffectivelyClosed.rePred_disjoint_wordCylinder`,
  `PaperLib.Dynamics.isEffectivelyClosed_iff_isClosed_and_rePred_disjoint_wordCylinder`.
- `PaperLib.Dynamics.IsComputableCantorMap`,
  `PaperLib.Dynamics.IsComputableCantorMap.of_coord_partrec`,
  `PaperLib.Dynamics.IsComputableCantorMap.continuous`,
  `PaperLib.Dynamics.isComputableCantorMap_id`, `PaperLib.Dynamics.isComputableCantorMap_const`,
  `PaperLib.Dynamics.isComputableCantorMap_precomp`, `PaperLib.Dynamics.IsComputableCantorMap.comp`,
  `PaperLib.Dynamics.IsEffectivelyClosed.range_of_isComputableCantorMap`,
  `PaperLib.Dynamics.IsComputableCantorMap.exists_rePred_disagree`.
- `PaperLib.Dynamics.IsEffectivelyClosedPi`,
  `PaperLib.Dynamics.isEffectivelyClosedPi_iff_isEffectivelyClosed_comp`,
  `PaperLib.Dynamics.isEffectivelyClosedPi_iff_of_computableEquiv`,
  `PaperLib.Dynamics.isEffectivelyClosedPi_nat_iff_isEffectivelyClosed`,
  `PaperLib.Dynamics.IsEffectivelyClosedPi.isClosed`,
  `PaperLib.Dynamics.IsEffectivelyClosedPi.isCompact`,
  `PaperLib.Dynamics.isEffectivelyClosedPi_empty`, `PaperLib.Dynamics.isEffectivelyClosedPi_univ`,
  `PaperLib.Dynamics.IsEffectivelyClosedPi.inter`,
  `PaperLib.Dynamics.isEffectivelyClosedPi_iInter_uniform`.
- `PaperLib.Dynamics.isEffectivelyClosed_singleton_const_false`,
  `PaperLib.Dynamics.not_isEffectivelyClosed_singleton_diagonalHaltingSet`.

## References

- T. Ceccherini-Silberstein and M. Coornaert, *Cellular Automata and Groups*, Springer-Verlag,
  Berlin, 2010, doi:10.1007/978-3-642-14034-1.
- A. S. Kechris, *Classical Descriptive Set Theory*, Springer-Verlag, New York, 1995,
  doi:10.1007/978-1-4612-4190-4.
- M. Hochman, *On the dynamics and recursive properties of multidimensional symbolic systems*,
  Inventiones mathematicae (2008), doi:10.1007/s00222-008-0161-7.
- S. Barbieri, M. Sablik, and V. Salo, *Soficity of free extensions of effective subshifts*,
  Discrete and Continuous Dynamical Systems (2024), doi:10.3934/dcds.2024125.
-/

public section

namespace PaperLib

open Set Function Encodable

/-! ### Effective bijections to `ℕ` -/

namespace Computability

section EffectiveBijections

private def codeRank (α : Type*) [Encodable α] (n : ℕ) : ℕ :=
  ((List.range n).filter fun j ↦ (decode₂ α j).isSome).length

private lemma codeRank_succ (α : Type*) [Encodable α] (n : ℕ) :
    codeRank α (n + 1) = codeRank α n + if (decode₂ α n).isSome then 1 else 0 := by
  simp only [codeRank, List.range_succ, List.filter_append, List.length_append, List.filter_cons,
    List.filter_nil]
  cases (decode₂ α n).isSome <;> simp

private lemma codeRank_mono (α : Type*) [Encodable α] : Monotone (codeRank α) :=
  monotone_nat_of_le_succ fun n ↦ by rw [codeRank_succ]; omega

private lemma codeRank_encode_bijective (α : Type*) [Encodable α] [Infinite α] :
    Bijective fun a : α ↦ codeRank α (encode a) := by
  have hlt : ∀ {m n}, (decode₂ α m).isSome = true → m < n → codeRank α m < codeRank α n :=
    fun hm hmn ↦ lt_of_lt_of_le (by rw [codeRank_succ, hm]; simp)
      (codeRank_mono α (Nat.succ_le_of_lt hmn))
  refine ⟨fun a b hab ↦ ?_, fun k ↦ ?_⟩
  · rcases lt_trichotomy (encode a) (encode b) with h | h | h
    · exact absurd hab (hlt (by simp [decode₂_encode]) h).ne
    · exact encode_injective h
    · exact absurd hab.symm (hlt (by simp [decode₂_encode]) h).ne
  · have hex : ∀ m : ℕ, ∃ n : ℕ, m < codeRank α n := by
      intro m; induction m with
      | zero =>
        obtain ⟨a⟩ := (inferInstance : Nonempty α)
        exact ⟨encode a + 1, by rw [codeRank_succ, decode₂_encode]; simp⟩
      | succ m ih =>
        obtain ⟨N, hN⟩ := ih
        obtain ⟨_, ⟨a, rfl⟩, hgt⟩ :=
          (Set.infinite_range_of_injective (encode_injective (α := α))).exists_gt N
        have hle := Nat.succ_le_of_lt (lt_of_lt_of_le hN (codeRank_mono α hgt.le))
        exact ⟨encode a + 1,
          by rw [codeRank_succ, decode₂_encode]; simpa using Nat.lt_succ_of_le hle⟩
    classical
    have hM := Nat.find_spec (hex k)
    cases hM0 : Nat.find (hex k) with
    | zero => rw [hM0] at hM; exact absurd hM (Nat.not_lt_zero _)
    | succ m =>
      have hm_le : codeRank α m ≤ k := not_lt.mp (Nat.find_min (hex k) (m := m) (by omega))
      rw [hM0, codeRank_succ] at hM
      cases hsome : (decode₂ α m).isSome with
      | false => rw [hsome] at hM; simp at hM; omega
      | true =>
        rw [hsome] at hM; simp only [↓reduceIte] at hM
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hsome
        exact ⟨a, by dsimp only; rw [mem_decode₂.mp ha]; omega⟩

/-- Canonical effective bijection from an infinite `Primcodable` type `α` to `ℕ`, mapping each
`a : α` to the number of valid codes strictly below `encode a`. -/
noncomputable def equivNatOfInfinite (α : Type*) [Primcodable α] [Infinite α] : α ≃ ℕ :=
  Equiv.ofBijective (fun a : α ↦ codeRank α (encode a)) (codeRank_encode_bijective α)

/-- Evaluation formula for `equivNatOfInfinite`. -/
theorem equivNatOfInfinite_apply (α : Type*) [Primcodable α] [Infinite α] (a : α) :
    equivNatOfInfinite α a =
      ((List.range (encode a)).filter fun j ↦ (decode₂ α j).isSome).length := by rfl

/-- The forward direction of `equivNatOfInfinite α` is primitive recursive. -/
theorem primrec_equivNatOfInfinite (α : Type*) [Primcodable α] [Infinite α] :
    Primrec (equivNatOfInfinite α) := by
  have hpred : PrimrecPred fun j : ℕ ↦ (decode₂ α j).isSome = true :=
    Primrec.eq.comp (Primrec.option_isSome.comp Primrec.decode₂) (Primrec.const true)
  exact (Primrec.list_length.comp
    ((Primrec.listFilter hpred).comp (Primrec.list_range.comp Primrec.encode))).of_eq fun a ↦ by
      simp [equivNatOfInfinite_apply]

/-- The forward direction of `equivNatOfInfinite α` is computable. -/
theorem computable_equivNatOfInfinite (α : Type*) [Primcodable α] [Infinite α] :
    Computable (equivNatOfInfinite α) := (primrec_equivNatOfInfinite α).to_comp

/-- The inverse of `equivNatOfInfinite α` is computable. -/
theorem computable_equivNatOfInfinite_symm (α : Type*) [Primcodable α] [Infinite α] :
    Computable (equivNatOfInfinite α).symm := by
  rw [computable_iff_rePred_graph]
  exact ((Primrec.eq.comp
    ((primrec_equivNatOfInfinite α).comp Primrec.snd) Primrec.fst).computablePred.to_re).of_eq
    fun _ ↦ ⟨fun h ↦ (equivNatOfInfinite α).symm_apply_eq.mpr h.symm,
      fun h ↦ ((equivNatOfInfinite α).symm_apply_eq.mp h).symm⟩

/-- Canonical effective bijection `G × ℕ ≃ ℕ` for any nonempty `Primcodable` type `G`. -/
noncomputable def prodNatEquivNat (G : Type*) [Primcodable G] [Nonempty G] : G × ℕ ≃ ℕ :=
  equivNatOfInfinite (G × ℕ)

/-- Definitional equality for `prodNatEquivNat`. -/
theorem prodNatEquivNat_def (G : Type*) [Primcodable G] [Nonempty G] :
    prodNatEquivNat G = equivNatOfInfinite (G × ℕ) := by rfl

/-- The forward direction of `prodNatEquivNat G` is computable. -/
theorem computable_prodNatEquivNat (G : Type*) [Primcodable G] [Nonempty G] :
    Computable (prodNatEquivNat G) := computable_equivNatOfInfinite (G × ℕ)

/-- The inverse of `prodNatEquivNat G` is computable. -/
theorem computable_prodNatEquivNat_symm (G : Type*) [Primcodable G] [Nonempty G] :
    Computable (prodNatEquivNat G).symm := computable_equivNatOfInfinite_symm (G × ℕ)

end EffectiveBijections

end Computability

/-! ### Effective encoding and cylinders for `SymbolicDynamics.FullShift.Pattern` -/

namespace SymbolicDynamics.FullShift

open _root_.SymbolicDynamics.FullShift (Pattern)

namespace Pattern

section Encoding

variable {A α : Type*}

private def isSortedBool [Primcodable α] : List (α × A) → Bool
  | [] => true
  | x :: tl => tl.all (fun y ↦ decide (encode x.1 < encode y.1)) && isSortedBool tl

private lemma primrecPred_pairwise_encode [Primcodable A] [Primcodable α] :
    PrimrecPred fun l : List (α × A) ↦ l.Pairwise fun x y ↦ encode x.1 < encode y.1 := by
  have hall : PrimrecPred fun p : List (α × A) × (α × A) ↦ ∀ y ∈ p.1, encode p.2.1 < encode y.1 :=
    PrimrecRel.forall_mem_list
      ((Primrec.nat_lt.comp (Primrec.encode.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.encode.comp (Primrec.fst.comp Primrec.fst))).primrecRel)
  have hrec : Primrec fun l : List (α × A) ↦
      List.recOn (motive := fun _ ↦ Bool) l true fun x tl ih ↦
        decide (∀ y ∈ tl, encode x.1 < encode y.1) && ih :=
    Primrec.list_rec Primrec.id (Primrec.const true)
      (Primrec.and.comp
        (hall.decide.comp
          ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair (Primrec.fst.comp Primrec.snd)))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to₂
  have hbool : Primrec (isSortedBool (A := A) (α := α)) := hrec.of_eq fun l ↦ by
    induction l with
    | nil => rfl
    | cons x tl ih =>
      dsimp only [List.recOn] at ih ⊢
      rw [ih]; simp only [isSortedBool]; congr 1
      apply Bool.eq_iff_iff.mpr; simp
  exact (Primrec.eq.comp hbool (Primrec.const true)).of_eq fun l ↦ by
    induction l with
    | nil => simp [isSortedBool]
    | cons x tl ih => simp [isSortedBool, List.pairwise_cons, ih]

/-- Canonical serialization of `p : Pattern A α` as `(site, value)` pairs ordered strictly by
`Encodable.encode` of the site. -/
def toSortedList [Inhabited A] [Primcodable α] (p : Pattern A α) : List (α × A) :=
  ((p.support.image encode).sort (· ≤ ·)).filterMap fun k ↦
    (decode₂ α k).map fun g ↦ (g, p.config g)

/-- Definitional equality for `Pattern.toSortedList`. -/
theorem toSortedList_def [Inhabited A] [Primcodable α] (p : Pattern A α) :
    toSortedList p =
      ((p.support.image encode).sort (· ≤ ·)).filterMap fun k ↦
        (decode₂ α k).map fun g ↦ (g, p.config g) := by rfl

/-- Membership characterization for `Pattern.toSortedList`. -/
@[simp, grind =]
theorem mem_toSortedList_iff [Inhabited A] [Primcodable α] {p : Pattern A α} {kv : α × A} :
    kv ∈ toSortedList p ↔ kv.1 ∈ p.support ∧ kv.2 = p.config kv.1 := by
  simp only [toSortedList, List.mem_filterMap, Finset.mem_sort, Finset.mem_image,
    Option.map_eq_some_iff]
  refine ⟨?_, fun ⟨hmem, hval⟩ ↦
    ⟨encode kv.1, ⟨kv.1, hmem, rfl⟩, kv.1, decode₂_encode kv.1, Prod.ext rfl hval.symm⟩⟩
  rintro ⟨_, ⟨g, hg, rfl⟩, g', hdec, hpair⟩
  have hgg : g = g' := by simpa [decode₂_encode] using hdec
  subst hgg; cases hpair; exact ⟨hg, rfl⟩

/-- A site belongs to `p.support` iff it appears as a key in `p.toSortedList`. -/
theorem mem_support_iff_mem_map_fst_toSortedList [Inhabited A] [Primcodable α]
    {p : Pattern A α} {g : α} : g ∈ p.support ↔ g ∈ (toSortedList p).map Prod.fst := by
  simp only [List.mem_map, mem_toSortedList_iff]
  exact ⟨fun hg ↦ ⟨(g, p.config g), ⟨hg, rfl⟩, rfl⟩, fun ⟨_, ⟨hg, _⟩, h⟩ ↦ h ▸ hg⟩

private lemma pairwise_filterMap_of_lt [Encodable α] {f : α → A} {ks : List ℕ}
    (hks : ks.Pairwise (· < ·)) :
    (ks.filterMap fun k ↦ (decode₂ α k).map fun g ↦ (g, f g)).Pairwise
      fun x y ↦ encode x.1 < encode y.1 := by
  induction ks with
  | nil => simp
  | cons k tl ih =>
    rw [List.pairwise_cons] at hks; simp only [List.filterMap_cons]
    cases hdec : decode₂ α k with
    | none => simpa using ih hks.2
    | some g =>
      refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, ih hks.2⟩
      obtain ⟨k', hk', g', hdec', rfl⟩ := by
        simpa only [List.mem_filterMap, Option.map_eq_some_iff] using hy
      rw [mem_decode₂.mp hdec, mem_decode₂.mp hdec']; exact hks.1 k' hk'

/-- `p.toSortedList` is strictly sorted by `Encodable.encode` of its keys. -/
theorem pairwise_toSortedList [Inhabited A] [Primcodable α] (p : Pattern A α) :
    (toSortedList p).Pairwise fun x y ↦ encode x.1 < encode y.1 :=
  pairwise_filterMap_of_lt <| ((Finset.pairwise_sort _ (· ≤ ·)).and
    (Finset.sort_nodup _ (· ≤ ·))).imp fun ⟨h₁, h₂⟩ ↦ lt_of_le_of_ne h₁ h₂

/-- Reconstructs a `Pattern A α` from an association list `l : List (α × A)`, taking the first
value listed for each key and `default` outside the listed keys. -/
noncomputable def ofAssocList [Inhabited A] (l : List (α × A)) : Pattern A α := by
  classical
  exact
    { config := fun g ↦ (l.find? fun kv ↦ decide (kv.1 = g)).elim default Prod.snd
      support := (l.map Prod.fst).toFinset
      condition := fun g hg ↦ by
        have hnone : l.find? (fun kv ↦ decide (kv.1 = g)) = none := by
          rw [List.find?_eq_none]; intro kv hkv; simp only [decide_eq_true_eq]
          rintro rfl; exact hg (List.mem_toFinset.mpr (List.mem_map_of_mem hkv))
        simp [hnone] }

/-- Membership in `(ofAssocList l).support` coincides with key membership in `l`. -/
@[simp, grind =]
theorem mem_support_ofAssocList_iff [Inhabited A] {l : List (α × A)} {g : α} :
    g ∈ (ofAssocList l).support ↔ g ∈ l.map Prod.fst := by classical simp [ofAssocList]

private lemma mem_find?_eq_of_nodup {l : List (α × A)} (hnd : (l.map Prod.fst).Nodup)
    {g : α} {a : A} (hmem : (g, a) ∈ l) {kv : α × A} (hkv : kv ∈ l) (hkey : kv.1 = g) :
    kv = (g, a) := by
  induction l with
  | nil => cases hmem
  | cons hd tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hkv with rfl | hkv_tl <;> rcases List.mem_cons.mp hmem with h | h
    · exact h.symm
    · exact absurd (hkey ▸ List.mem_map_of_mem (f := Prod.fst) h) hnd.1
    · have hhd1 : hd.1 = kv.1 := (congrArg Prod.fst h.symm).trans hkey.symm
      exact absurd (hhd1 ▸ List.mem_map_of_mem (f := Prod.fst) hkv_tl) hnd.1
    · exact ih hnd.2 h hkv_tl

/-- On an association list with duplicate-free keys, `ofAssocList l` assigns `a` at `(g, a) ∈ l`. -/
theorem config_ofAssocList_of_nodup [Inhabited A] {l : List (α × A)}
    (hnd : (l.map Prod.fst).Nodup) {g : α} {a : A} (hmem : (g, a) ∈ l) :
    (ofAssocList l).config g = a := by
  classical
  have hex : ∃ kv ∈ l, @decide (kv.1 = g) (Classical.propDecidable _) = true :=
    ⟨(g, a), hmem, by simp⟩
  obtain ⟨kv, hfind⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  have hkv_eq : kv.1 = g := by simpa using List.find?_some hfind
  have hpair := mem_find?_eq_of_nodup hnd hmem (List.mem_of_find?_eq_some hfind) hkv_eq
  simp only [ofAssocList, hfind, Option.elim_some, hpair]

private lemma pattern_ext [Inhabited A] {p q : Pattern A α}
    (hsupp : p.support = q.support) (hcfg : ∀ g ∈ p.support, p.config g = q.config g) : p = q := by
  rcases p with ⟨cp, sp, hcp⟩; rcases q with ⟨cq, sq, hcq⟩
  simp only at hsupp hcfg; subst hsupp; congr; funext g
  by_cases hg : g ∈ sp
  · exact hcfg g hg
  · rw [hcp g hg, hcq g hg]

/-- Reconstructing a pattern from `p.toSortedList` recovers `p`. -/
@[simp, grind =]
theorem ofAssocList_toSortedList [Inhabited A] [Primcodable α] (p : Pattern A α) :
    ofAssocList (toSortedList p) = p := by
  refine pattern_ext (by ext g; rw [mem_support_ofAssocList_iff,
    ← mem_support_iff_mem_map_fst_toSortedList]) fun g hg ↦ ?_
  have hnd : ((toSortedList p).map Prod.fst).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact (pairwise_toSortedList p).imp fun h heq ↦ ne_of_lt h (congrArg encode heq)
  exact config_ofAssocList_of_nodup hnd (mem_toSortedList_iff.mpr
    ⟨mem_support_iff_mem_map_fst_toSortedList.mpr (mem_support_ofAssocList_iff.mp hg), rfl⟩)

/-- Serializing `ofAssocList l` recovers `l` when `l` is strictly sorted by `encode`. -/
theorem toSortedList_ofAssocList [Inhabited A] [Primcodable α] {l : List (α × A)}
    (hl : l.Pairwise fun x y ↦ encode x.1 < encode y.1) : toSortedList (ofAssocList l) = l := by
  have hnd : (l.map Prod.fst).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact hl.imp fun h heq ↦ ne_of_lt h (congrArg encode heq)
  let : Std.Antisymm (fun x y : α × A ↦ encode x.1 < encode y.1) :=
    ⟨fun _ _ h₁ h₂ ↦ (lt_asymm h₁ h₂).elim⟩
  let : Std.Irrefl (fun x y : α × A ↦ encode x.1 < encode y.1) := ⟨fun _ h ↦ lt_irrefl _ h⟩
  refine (pairwise_toSortedList _).eq_of_mem_iff hl fun ⟨g, a⟩ ↦ ?_
  rw [mem_toSortedList_iff, mem_support_ofAssocList_iff]
  refine ⟨fun ⟨hg, ha⟩ ↦ ?_,
    fun h ↦ ⟨List.mem_map_of_mem h, (config_ofAssocList_of_nodup hnd h).symm⟩⟩
  obtain ⟨⟨g', a'⟩, hmem, hge⟩ := List.mem_map.mp hg
  dsimp only at hge ha; subst hge; rwa [ha, config_ofAssocList_of_nodup hnd hmem]

/-- Canonical `Primcodable` structure on `Pattern A α` induced by `Pattern.toSortedList`. -/
@[instance_reducible]
noncomputable def instPrimcodable [Primcodable A] [Inhabited A] [Primcodable α] :
    Primcodable (Pattern A α) where
  encode p := encode (toSortedList p)
  decode n := (decode (α := List (α × A)) n).bind fun l ↦
    if l.Pairwise fun x y ↦ encode x.1 < encode y.1 then some (ofAssocList l) else none
  encodek p := by simp [encodek, pairwise_toSortedList]
  prim := by
    let q : List (α × A) → Option (List (α × A)) := fun l ↦
      if l.Pairwise fun x y ↦ encode x.1 < encode y.1 then some l else none
    have hq : Primrec q :=
      Primrec.ite (primrecPred_pairwise_encode (A := A) (α := α))
        (Primrec.option_some.comp Primrec.id) (Primrec.const none)
    have hp : Primrec fun n : ℕ ↦ encode ((decode (α := List (α × A)) n).bind q) :=
      Primrec.encode.comp (Primrec.option_bind Primrec.decode (hq.comp Primrec.snd).to₂)
    refine (Primrec.nat_iff.mp hp).of_eq fun n ↦ ?_
    cases hdec : decode (α := List (α × A)) n with
    | none => rfl
    | some l =>
      by_cases hl : l.Pairwise fun x y ↦ encode x.1 < encode y.1
      · simp only [q, Option.bind_some, hl, ↓reduceIte, encode_some]
        exact congrArg (· + 1) (congrArg encode (toSortedList_ofAssocList hl).symm)
      · simp [q, hl]

scoped[PaperLib.SymbolicDynamics.FullShift.EffectiveDynamics]
attribute [instance] PaperLib.SymbolicDynamics.FullShift.Pattern.instPrimcodable

section ScopedEncoding

open scoped PaperLib.SymbolicDynamics.FullShift.EffectiveDynamics

/-- Canonical serialization `Pattern.toSortedList` is primitive recursive. -/
theorem primrec_toSortedList [Primcodable A] [Inhabited A] [Primcodable α] :
    Primrec (toSortedList (A := A) (α := α)) :=
  Primrec.encode_iff.mp (Primrec.encode.of_eq fun _ ↦ rfl)

/-- Reconstructing a pattern from an association list via `Pattern.ofAssocList` is computable. -/
theorem computable_ofAssocList [Primcodable A] [Inhabited A] [Primcodable α] :
    Computable (ofAssocList (A := A) (α := α)) := by
  rw [computable_iff_rePred_graph]
  have h1 : PrimrecPred fun lp : List (α × A) × Pattern A α ↦
      ∀ kv ∈ lp.1, ∃ q ∈ toSortedList lp.2, encode q.1 = encode kv.1 :=
    (PrimrecRel.forall_mem_list
      (((PrimrecRel.exists_mem_list
        (Primrec.eq.comp (Primrec.encode.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.encode.comp (Primrec.fst.comp Primrec.snd))).primrecRel).comp
        (primrec_toSortedList.comp (Primrec.snd.comp Primrec.snd)) Primrec.fst).primrecRel)).comp
      Primrec.fst Primrec.id
  have hfind : Primrec fun p : (α × A) × (List (α × A) × Pattern A α) ↦
      p.2.1.find? fun q ↦ decide (encode q.1 = encode p.1.1) :=
    Primrec.list_find? (Primrec.fst.comp Primrec.snd)
      (Primrec.eq.decide.comp (Primrec.encode.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.encode.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).to₂
  have h2 : PrimrecPred fun lp : List (α × A) × Pattern A α ↦
      ∀ kv ∈ toSortedList lp.2,
        encode (lp.1.find? fun q ↦ decide (encode q.1 = encode kv.1)) = encode (some kv) :=
    (PrimrecRel.forall_mem_list
      (Primrec.eq.comp (Primrec.encode.comp hfind)
        (Primrec.encode.comp (Primrec.option_some.comp Primrec.fst))).primrecRel).comp
      (primrec_toSortedList.comp Primrec.snd) Primrec.id
  refine (h1.and h2).computablePred.to_re.of_eq fun lp ↦ ?_
  rcases lp with ⟨l, p⟩; classical
  have hpeq : ∀ g : α, (fun q : α × A ↦ decide (encode q.1 = encode g)) =
      (fun q : α × A ↦ @decide (q.1 = g) (Classical.propDecidable _)) := fun g ↦
    funext fun q ↦ by simp [encode_injective.eq_iff]
  refine ⟨fun ⟨hk1, hk2⟩ ↦ pattern_ext (by
    ext g; rw [mem_support_ofAssocList_iff, mem_support_iff_mem_map_fst_toSortedList]
    simp only [List.mem_map]
    exact ⟨fun ⟨kv, hkv, h⟩ ↦
        let ⟨q, hq, heq⟩ := hk1 kv hkv; ⟨q, hq, (encode_injective heq).trans h⟩,
      fun ⟨q, hq, h⟩ ↦ ⟨q, List.mem_of_find?_eq_some (encode_injective (hk2 q hq)), h⟩⟩)
    fun g hg ↦ ?_, fun hp ↦ ?_⟩
  · obtain ⟨kv, hkv, rfl⟩ := List.mem_map.mp (mem_support_ofAssocList_iff.mp hg)
    obtain ⟨q, hq, heq⟩ := hk1 kv hkv
    have hgp : kv.1 ∈ p.support := encode_injective heq ▸ (mem_toSortedList_iff.mp hq).1
    have hf := encode_injective (hk2 (kv.1, p.config kv.1) (mem_toSortedList_iff.mpr ⟨hgp, rfl⟩))
    rw [hpeq kv.1] at hf; simp [ofAssocList, hf]
  · dsimp only at hp ⊢; subst hp
    refine ⟨fun kv hkv ↦ ⟨(kv.1, (ofAssocList l).config kv.1), mem_toSortedList_iff.mpr
      ⟨mem_support_ofAssocList_iff.mpr (List.mem_map.mpr ⟨kv, hkv, rfl⟩), rfl⟩, rfl⟩,
      fun kv hkv ↦ ?_⟩
    obtain ⟨hsupp, hval⟩ := mem_toSortedList_iff.mp hkv
    obtain ⟨q₀, hq₀, hq₀_eq⟩ := List.mem_map.mp (mem_support_ofAssocList_iff.mp hsupp)
    have hex : ∃ q ∈ l, @decide (q.1 = kv.1) (Classical.propDecidable _) = true :=
      ⟨q₀, hq₀, by simp [hq₀_eq]⟩
    obtain ⟨q, hfind⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
    have hq1 : q.1 = kv.1 := by simpa using List.find?_some hfind
    have hq2 : kv.2 = q.2 := by simpa [ofAssocList, hfind] using hval
    rw [hpeq kv.1, hfind, Prod.ext hq1 hq2.symm]

end ScopedEncoding

end Encoding

section PatternCylinder

variable {A α : Type*} [Inhabited A]

/-- The cylinder set of a finite pattern `p : Pattern A α`: configurations agreeing with
`p.config` on `p.support`. -/
def patternCylinder (p : Pattern A α) : Set (α → A) :=
  { x | ∀ g ∈ p.support, x g = p.config g }

/-- Definitional equality for `Pattern.patternCylinder`. -/
theorem patternCylinder_def (p : Pattern A α) :
    patternCylinder p = { x | ∀ g ∈ p.support, x g = p.config g } := by rfl

/-- Membership in `Pattern.patternCylinder p` means agreeing with `p.config` on `p.support`. -/
@[grind =]
theorem mem_patternCylinder_iff {p : Pattern A α} {x : α → A} :
    x ∈ patternCylinder p ↔ ∀ g ∈ p.support, x g = p.config g := by rfl

/-- Every pattern cylinder is open in the product topology when the alphabet is discrete. -/
theorem isOpen_patternCylinder [TopologicalSpace A] [DiscreteTopology A] (p : Pattern A α) :
    IsOpen (patternCylinder p) :=
  _root_.SymbolicDynamics.FullShift.isOpen_cylinder p.support p.config

/-- Every pattern cylinder is closed in the product topology when the alphabet is `T₁`. -/
theorem isClosed_patternCylinder [TopologicalSpace A] [T1Space A] (p : Pattern A α) :
    IsClosed (patternCylinder p) :=
  _root_.SymbolicDynamics.FullShift.isClosed_cylinder p.support p.config

end PatternCylinder

end Pattern

end SymbolicDynamics.FullShift

/-! ### Effectively closed subsets of Cantor space `ℕ → A` -/

namespace Dynamics

open _root_.Computability

section CantorHelpers

private lemma primrecRel_isPrefix {A : Type*} [Primcodable A] :
    PrimrecRel ((· <+: ·) : List A → List A → Prop) := by
  have heq : PrimrecPred fun p : List A × List A ↦
      p.1.length ≤ p.2.length ∧ encode (p.2.take p.1.length) = encode p.1 :=
    (Primrec.nat_le.comp (Primrec.list_length.comp Primrec.fst)
      (Primrec.list_length.comp Primrec.snd)).and
      (Primrec.eq.comp (Primrec.encode.comp
        (Primrec.list_take.comp (Primrec.list_length.comp Primrec.fst) Primrec.snd))
        (Primrec.encode.comp Primrec.fst))
  refine heq.primrecRel.of_eq fun u v ↦ ?_
  rw [encode_injective.eq_iff, List.prefix_iff_eq_take]
  exact ⟨fun ⟨_, h⟩ ↦ h.symm,
    fun h ↦ ⟨by have := congrArg List.length h; simp at this; omega, h.symm⟩⟩

private def allWordsOver {A : Type*} (lA : List A) : ℕ → List (List A)
  | 0 => [[]]
  | d + 1 => (allWordsOver lA d).flatMap fun u ↦ lA.map fun a ↦ a :: u

private lemma mem_allWordsOver_iff {A : Type*} {lA : List A} (hlA : ∀ a : A, a ∈ lA)
    {w : List A} {d : ℕ} : w ∈ allWordsOver lA d ↔ w.length = d := by
  induction d generalizing w with
  | zero => simp [allWordsOver, List.length_eq_zero_iff]
  | succ d ih =>
    simp only [allWordsOver, List.mem_flatMap, List.mem_map]
    cases w with
    | nil => simp
    | cons a u =>
      exact ⟨fun ⟨v, hv, _, _, h⟩ ↦ by injection h with _ hvu; subst hvu; simp [ih.mp hv],
        fun hlen ↦ ⟨u, ih.mpr (by simpa using hlen), a, hlA a, rfl⟩⟩

private lemma primrec_allWordsOver {A : Type*} [Primcodable A] (lA : List A) :
    Primrec (allWordsOver lA) := by
  have hstep : Primrec fun p : ℕ × List (List A) ↦ p.2.flatMap fun u ↦ lA.map fun a ↦ a :: u :=
    Primrec.list_flatMap Primrec.snd
      (Primrec.list_map (Primrec.const lA)
        (Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂).to₂
  exact (Primrec.nat_rec₁ [[]] hstep.to₂).of_eq fun d ↦ by
    induction d with | zero => rfl | succ d ih => simp [allWordsOver, ih]

private lemma exists_exhaustive_list (A : Type*) [Finite A] : ∃ lA : List A, ∀ a : A, a ∈ lA := by
  cases nonempty_fintype A
  exact ⟨Finset.univ.toList, fun a ↦ Finset.mem_toList.mpr (Finset.mem_univ a)⟩

private lemma prefixWord_eq_of_mem_wordCylinder {A : Type*} {x : ℕ → A} {w : List A}
    (hx : x ∈ PiNat.wordCylinder w) : prefixWord x w.length = w :=
  ((mem_wordCylinder_iff_isPrefix_prefixWord.mp hx).eq_of_length_le (by simp)).symm

private lemma mem_wordCylinder_prefixWord {A : Type*} (x : ℕ → A) (n : ℕ) :
    x ∈ PiNat.wordCylinder (prefixWord x n) :=
  PiNat.mem_wordCylinder_iff.mpr fun _ _ ↦ by simp

private lemma take_prefixWord {A : Type*} (x : ℕ → A) {m n : ℕ} (hmn : m ≤ n) :
    (prefixWord x n).take m = prefixWord x m :=
  List.ext_getElem (by simp; omega) fun _ _ _ ↦ by simp [List.getElem_take]

private lemma exists_prefixWord_disjoint_of_isClosed {A : Type*} [TopologicalSpace A]
    {X : Set (ℕ → A)} (hX : IsClosed X) {x : ℕ → A} (hx : x ∉ X) :
    ∃ N : ℕ, Disjoint X (PiNat.wordCylinder (prefixWord x N)) := by
  obtain ⟨I, U, hU, hsub⟩ := isOpen_pi_iff.mp hX.isOpen_compl x hx
  refine ⟨I.sup id + 1, Set.disjoint_left.mpr fun y hyX hyw ↦ hsub (fun i hi ↦ ?_) hyX⟩
  have hilt : i < (prefixWord x (I.sup id + 1)).length := by
    have hle : i ≤ I.sup id := Finset.le_sup (f := id) hi; simp; omega
  have hyi : y i = x i := by simpa using PiNat.mem_wordCylinder_iff.mp hyw i hilt
  rw [hyi]; exact (hU i hi).2

private lemma exists_level_prefix_of_open_cover {A : Type*} [Finite A] [Nonempty A]
    {lA : List A} (hlA : ∀ a : A, a ∈ lA) {S : Set (List A)} {w : List A}
    (hcov : PiNat.wordCylinder w ⊆ ⋃ u ∈ S, PiNat.wordCylinder u) :
    ∃ d : ℕ, ∀ v ∈ allWordsOver lA d, ∃ u ∈ S, u <+: w ++ v := by
  let : TopologicalSpace A := ⊥; have : DiscreteTopology A := ⟨rfl⟩
  obtain ⟨F, hFS, hFfin, hFcov⟩ :=
    (PiNat.isClosed_wordCylinder w).isCompact.elim_finite_subcover_image
      (fun u _ ↦ PiNat.isOpen_wordCylinder u) hcov
  refine ⟨hFfin.toFinset.sup List.length, fun v hv ↦ ?_⟩
  have hvlen : v.length = hFfin.toFinset.sup List.length := (mem_allWordsOver_iff hlA).mp hv
  obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
  let x : ℕ → A := PiNat.prependWord (w ++ v) (fun _ ↦ a₀)
  have hxwv : x ∈ PiNat.wordCylinder (w ++ v) := PiNat.prependWord_mem_wordCylinder _ _
  obtain ⟨u, huF, hxu⟩ := Set.mem_iUnion₂.mp
    (hFcov ((List.prefix_append w v).wordCylinder_subset hxwv))
  refine ⟨u, hFS huF, ?_⟩
  have hule : u.length ≤ (w ++ v).length := by
    have h1 := Finset.le_sup (f := List.length) (hFfin.mem_toFinset.mpr huF)
    rw [List.length_append, hvlen]; omega
  rcases PiNat.prefix_or_prefix_of_mem_wordCylinder hxu hxwv with hpre | hpre
  · exact hpre
  · rw [hpre.eq_of_length_le hule]

end CantorHelpers

section EffectivelyClosed

variable {A : Type*} [Primcodable A]

/-- A subset `X ⊆ (ℕ → A)` is *effectively closed* if it is the complement of a union of word
cylinders indexed by a computably enumerable language `L ⊆ List A`. -/
def IsEffectivelyClosed (X : Set (ℕ → A)) : Prop :=
  ∃ L : Set (List A), REPred (· ∈ L) ∧ X = (⋃ w ∈ L, PiNat.wordCylinder w)ᶜ

/-- Definitional equality for `IsEffectivelyClosed`. -/
theorem isEffectivelyClosed_def (X : Set (ℕ → A)) :
    IsEffectivelyClosed X =
      ∃ L : Set (List A), REPred (· ∈ L) ∧ X = (⋃ w ∈ L, PiNat.wordCylinder w)ᶜ := by rfl

/-- Unfolding equivalence for `IsEffectivelyClosed`. -/
@[grind =]
theorem isEffectivelyClosed_iff {X : Set (ℕ → A)} :
    IsEffectivelyClosed X ↔
      ∃ L : Set (List A), REPred (· ∈ L) ∧ X = (⋃ w ∈ L, PiNat.wordCylinder w)ᶜ := by rfl

/-- Every effectively closed subset of `ℕ → A` is closed in the product of the discrete topology. -/
theorem IsEffectivelyClosed.isClosed [TopologicalSpace A] [DiscreteTopology A] {X : Set (ℕ → A)}
    (hX : IsEffectivelyClosed X) : IsClosed X := by
  obtain ⟨L, -, rfl⟩ := hX
  exact (isOpen_biUnion fun w _ ↦ PiNat.isOpen_wordCylinder w).isClosed_compl

/-- Over a finite discrete alphabet, every effectively closed subset of `ℕ → A` is compact. -/
theorem IsEffectivelyClosed.isCompact [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    {X : Set (ℕ → A)} (hX : IsEffectivelyClosed X) : IsCompact X := hX.isClosed.isCompact

/-- The empty subset of `ℕ → A` is effectively closed. -/
theorem isEffectivelyClosed_empty : IsEffectivelyClosed (∅ : Set (ℕ → A)) :=
  ⟨{[]}, REPred.finite (Set.finite_singleton []), by simp⟩

/-- The full space `Set.univ : Set (ℕ → A)` is effectively closed. -/
theorem isEffectivelyClosed_univ : IsEffectivelyClosed (Set.univ : Set (ℕ → A)) :=
  ⟨∅, REPred.empty, by simp⟩

/-- Every word cylinder `PiNat.wordCylinder w` is effectively closed. -/
theorem isEffectivelyClosed_wordCylinder (w : List A) :
    IsEffectivelyClosed (PiNat.wordCylinder w) := by
  refine ⟨{ v | v.length = w.length ∧ encode v ≠ encode w },
    ((Primrec.eq.comp Primrec.list_length (Primrec.const w.length)).and
      (Primrec.eq.comp Primrec.encode (Primrec.const (encode w))).not).computablePred.to_re,
    Set.ext fun x ↦ ?_⟩
  simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists, Set.mem_ofPred_eq]
  refine ⟨fun hx v ⟨hlen, hne⟩ hxv ↦ hne (congrArg encode ?_), fun hall ↦ ?_⟩
  · have h2 := prefixWord_eq_of_mem_wordCylinder hxv
    rw [hlen] at h2; exact h2.symm.trans (prefixWord_eq_of_mem_wordCylinder hx)
  · by_contra hx
    exact hall (prefixWord x w.length)
      ⟨by simp, fun h ↦ hx ((encode_injective h) ▸ mem_wordCylinder_prefixWord x w.length)⟩
      (mem_wordCylinder_prefixWord x w.length)

/-- The complement of any word cylinder is effectively closed. -/
theorem isEffectivelyClosed_compl_wordCylinder (w : List A) :
    IsEffectivelyClosed (PiNat.wordCylinder w)ᶜ :=
  ⟨{w}, REPred.finite (Set.finite_singleton w), by simp⟩

/-- The intersection of two effectively closed sets is effectively closed. -/
theorem IsEffectivelyClosed.inter {X Y : Set (ℕ → A)}
    (hX : IsEffectivelyClosed X) (hY : IsEffectivelyClosed Y) : IsEffectivelyClosed (X ∩ Y) := by
  obtain ⟨L₁, hL₁, rfl⟩ := hX; obtain ⟨L₂, hL₂, rfl⟩ := hY
  refine ⟨L₁ ∪ L₂, hL₁.or hL₂, Set.ext fun x ↦ ?_⟩
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_union, not_exists]
  exact ⟨fun ⟨h1, h2⟩ w hw ↦ hw.elim (h1 w) (h2 w),
    fun h ↦ ⟨fun w hw ↦ h w (Or.inl hw), fun w hw ↦ h w (Or.inr hw)⟩⟩

/-- The union of two effectively closed sets is effectively closed. -/
theorem IsEffectivelyClosed.union {X Y : Set (ℕ → A)}
    (hX : IsEffectivelyClosed X) (hY : IsEffectivelyClosed Y) : IsEffectivelyClosed (X ∪ Y) := by
  obtain ⟨L₁, hL₁, rfl⟩ := hX; obtain ⟨L₂, hL₂, rfl⟩ := hY
  have hP₁ : REPred fun w : List A ↦ ∃ w₁ : List A, w₁ ∈ L₁ ∧ w₁ <+: w :=
    REPred.exists_primcodable ((REPred.preimage Computable.snd hL₁).and
      (primrecRel_isPrefix.comp Primrec.snd Primrec.fst).computablePred.to_re)
  have hP₂ : REPred fun w : List A ↦ ∃ w₂ : List A, w₂ ∈ L₂ ∧ w₂ <+: w :=
    REPred.exists_primcodable ((REPred.preimage Computable.snd hL₂).and
      (primrecRel_isPrefix.comp Primrec.snd Primrec.fst).computablePred.to_re)
  refine ⟨{ w | (w ∈ L₁ ∧ ∃ w₂ ∈ L₂, w₂ <+: w) ∨ (w ∈ L₂ ∧ ∃ w₁ ∈ L₁, w₁ <+: w) },
    (hL₁.and hP₂).or (hL₂.and hP₁), Set.ext fun x ↦ ?_⟩
  simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
  rw [← not_and_or]; refine not_congr ⟨?_, ?_⟩
  · rintro ⟨⟨w₁, hw₁, hx₁⟩, ⟨w₂, hw₂, hx₂⟩⟩
    rcases PiNat.prefix_or_prefix_of_mem_wordCylinder hx₁ hx₂ with h12 | h21
    · exact ⟨w₂, Or.inr ⟨hw₂, w₁, hw₁, h12⟩, hx₂⟩
    · exact ⟨w₁, Or.inl ⟨hw₁, w₂, hw₂, h21⟩, hx₁⟩
  · rintro ⟨w, ⟨hw₁, w₂, hw₂, h2⟩ | ⟨hw₂, w₁, hw₁, h1⟩, hxw⟩
    · exact ⟨⟨w, hw₁, hxw⟩, ⟨w₂, hw₂, h2.wordCylinder_subset hxw⟩⟩
    · exact ⟨⟨w₁, hw₁, h1.wordCylinder_subset hxw⟩, ⟨w, hw₂, hxw⟩⟩

/-- A uniform countable intersection of effectively closed sets is effectively closed. -/
theorem isEffectivelyClosed_iInter_uniform {L : ℕ → Set (List A)}
    (hL : REPred fun p : ℕ × List A ↦ p.2 ∈ L p.1) :
    IsEffectivelyClosed (⋂ n : ℕ, (⋃ w ∈ L n, PiNat.wordCylinder w)ᶜ) := by
  refine ⟨{ w | ∃ n : ℕ, w ∈ L n }, REPred.exists_primcodable
    (REPred.preimage (Computable.snd.pair Computable.fst) hL), Set.ext fun x ↦ ?_⟩
  simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq]; aesop

/-- Over a finite alphabet, the set of words whose cylinder is disjoint from an effectively closed
set `X` is computably enumerable. -/
theorem IsEffectivelyClosed.rePred_disjoint_wordCylinder [Finite A] {X : Set (ℕ → A)}
    (hX : IsEffectivelyClosed X) : REPred fun w : List A ↦ Disjoint X (PiNat.wordCylinder w) := by
  obtain ⟨L, hL, rfl⟩ := hX; obtain ⟨lA, hlA⟩ := exists_exhaustive_list A
  have hR₁ : REPred fun p : (List A × ℕ) × List A ↦ ∃ u : List A, u ∈ L ∧ u <+: p.1.1 ++ p.2 :=
    REPred.exists_primcodable ((REPred.preimage Computable.snd hL).and
      (primrecRel_isPrefix.comp Primrec.snd (Primrec.list_append.comp
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.fst))).computablePred.to_re)
  refine (REPred.exists_primcodable (REPred.forall_mem_list
    ((primrec_allWordsOver lA).to_comp.comp Computable.snd) hR₁)).of_eq
    fun w ↦ ⟨fun ⟨d, hd⟩ ↦ Set.disjoint_left.mpr fun x hxX hxw ↦ ?_, fun hdisj ↦ ?_⟩
  · let v : List A := List.ofFn fun i : Fin d ↦ x (w.length + i)
    obtain ⟨u, huL, huv⟩ := hd v ((mem_allWordsOver_iff hlA).mpr (by simp [v]))
    have hxwv : x ∈ PiNat.wordCylinder (w ++ v) := PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ by
      rw [List.length_append] at hi
      rcases lt_or_ge i w.length with hlt | hge
      · rw [List.getElem_append_left hlt]; exact PiNat.mem_wordCylinder_iff.mp hxw i hlt
      · rw [List.getElem_append_right hge]; simp [v, Nat.add_sub_cancel' hge]
    exact hxX (Set.mem_iUnion₂.mpr ⟨u, huL, huv.wordCylinder_subset hxwv⟩)
  · rcases isEmpty_or_nonempty A with hE | _
    · exact ⟨1, fun v hv ↦ by cases v with
        | nil => exact absurd ((mem_allWordsOver_iff hlA).mp hv) (by simp)
        | cons a _ => exact hE.elim a⟩
    · exact exists_level_prefix_of_open_cover hlA fun x hxw ↦ by
        by_contra hxX; exact Set.disjoint_left.mp hdisj hxX hxw

/-- Compactness characterization of effectively closed sets over a finite discrete alphabet. -/
theorem isEffectivelyClosed_iff_isClosed_and_rePred_disjoint_wordCylinder
    [Finite A] [TopologicalSpace A] [DiscreteTopology A] {X : Set (ℕ → A)} :
    IsEffectivelyClosed X ↔
      IsClosed X ∧ REPred fun w : List A ↦ Disjoint X (PiNat.wordCylinder w) := by
  refine ⟨fun hX ↦ ⟨hX.isClosed, hX.rePred_disjoint_wordCylinder⟩, fun ⟨hclosed, hre⟩ ↦ ?_⟩
  refine ⟨{ w : List A | Disjoint X (PiNat.wordCylinder w) }, hre, Set.ext fun x ↦ ?_⟩
  simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists]
  refine ⟨fun hx w hdisj hxw ↦ Set.disjoint_left.mp hdisj hx hxw, fun hall ↦ ?_⟩
  by_contra hx
  obtain ⟨N, hN⟩ := exists_prefixWord_disjoint_of_isClosed hclosed hx
  exact hall (prefixWord x N) hN (mem_wordCylinder_prefixWord x N)

/-- Every effectively closed singleton `{x}` in `ℕ → A` over a finite alphabet is computable. -/
theorem IsEffectivelyClosed.computable_of_singleton [Finite A] {x : ℕ → A}
    (hX : IsEffectivelyClosed ({x} : Set (ℕ → A))) : Computable x := by
  obtain ⟨lA, hlA⟩ := exists_exhaustive_list A
  have hstep : REPred fun p : (ℕ × A) × List A ↦
      p.2[p.1.1]? = some p.1.2 ∨ Disjoint ({x} : Set (ℕ → A)) (PiNat.wordCylinder p.2) :=
    ((Primrec.eq.comp
      (Primrec.encode.comp (Primrec.list_getElem?.comp Primrec.snd (Primrec.fst.comp Primrec.fst)))
      (Primrec.encode.comp (Primrec.option_some.comp (Primrec.snd.comp Primrec.fst)))
      ).computablePred.to_re.of_eq fun _ ↦ encode_injective.eq_iff).or
      (REPred.preimage
        (Q := fun w ↦ Disjoint ({x} : Set (ℕ → A)) (PiNat.wordCylinder w))
        Computable.snd hX.rePred_disjoint_wordCylinder)
  rw [computable_iff_rePred_graph]
  refine (REPred.forall_mem_list
    ((primrec_allWordsOver lA).to_comp.comp (Computable.succ.comp Computable.fst)) hstep).of_eq
    fun ⟨n, a⟩ ↦ ⟨fun hall ↦ ?_, fun hxa w hw ↦ ?_⟩
  · rcases hall (prefixWord x (n + 1)) ((mem_allWordsOver_iff hlA).mpr (by simp))
      with hsome | hdis
    · have hlt : n < (prefixWord x (n + 1)).length := by simp
      rw [List.getElem?_eq_getElem hlt, getElem_prefixWord] at hsome
      exact Option.some.inj hsome
    · exact absurd (mem_wordCylinder_prefixWord x (n + 1)) (Set.disjoint_left.mp hdis rfl)
  · have hlt : n < w.length := by rw [(mem_allWordsOver_iff hlA).mp hw]; omega
    by_cases heq : w[n]'hlt = a
    · exact Or.inl (by rw [List.getElem?_eq_getElem hlt, heq])
    · exact Or.inr (Set.disjoint_left.mpr fun y hy hyw ↦
        heq ((PiNat.mem_wordCylinder_iff.mp hyw n hlt).symm.trans (hy ▸ hxa)))

end EffectivelyClosed

/-! ### Computable maps on subsets of Cantor space -/

section ComputableCantorMaps

variable {A B : Type*} [Primcodable A] [Primcodable B]

/-- A map `f : X → (ℕ → B)` from `X ⊆ (ℕ → A)` into Cantor space `ℕ → B` is *computable* if some
partial computable word map `g : List A →. List B` is defined on all nonempty prefixes of `x ∈ X`
and produces nested cylinders intersecting in `{f x}`. -/
def IsComputableCantorMap {X : Set (ℕ → A)} (f : X → (ℕ → B)) : Prop :=
  ∃ g : List A →. List B, Partrec g ∧
    ∀ x : X, ∃ hdom : ∀ n : ℕ, (g (prefixWord x.1 (n + 1))).Dom,
      (∀ m n : ℕ, m ≤ n →
        PiNat.wordCylinder ((g (prefixWord x.1 (n + 1))).get (hdom n)) ⊆
          PiNat.wordCylinder ((g (prefixWord x.1 (m + 1))).get (hdom m))) ∧
      ({f x} : Set (ℕ → B)) =
        ⋂ n : ℕ, PiNat.wordCylinder ((g (prefixWord x.1 (n + 1))).get (hdom n))

/-- Definitional equality for `IsComputableCantorMap`. -/
theorem isComputableCantorMap_def {X : Set (ℕ → A)} (f : X → (ℕ → B)) :
    IsComputableCantorMap f =
      ∃ g : List A →. List B, Partrec g ∧
        ∀ x : X, ∃ hdom : ∀ n : ℕ, (g (prefixWord x.1 (n + 1))).Dom,
          (∀ m n : ℕ, m ≤ n →
            PiNat.wordCylinder ((g (prefixWord x.1 (n + 1))).get (hdom n)) ⊆
              PiNat.wordCylinder ((g (prefixWord x.1 (m + 1))).get (hdom m))) ∧
          ({f x} : Set (ℕ → B)) =
            ⋂ n : ℕ, PiNat.wordCylinder
              ((g (prefixWord x.1 (n + 1))).get (hdom n)) := by rfl

/-- Unfolding equivalence for `IsComputableCantorMap`. -/
@[grind =]
theorem isComputableCantorMap_iff {X : Set (ℕ → A)} {f : X → (ℕ → B)} :
    IsComputableCantorMap f ↔
      ∃ g : List A →. List B, Partrec g ∧
        ∀ x : X, ∃ hdom : ∀ n : ℕ, (g (prefixWord x.1 (n + 1))).Dom,
          (∀ m n : ℕ, m ≤ n →
            PiNat.wordCylinder ((g (prefixWord x.1 (n + 1))).get (hdom n)) ⊆
              PiNat.wordCylinder ((g (prefixWord x.1 (m + 1))).get (hdom m))) ∧
          ({f x} : Set (ℕ → B)) =
            ⋂ n : ℕ, PiNat.wordCylinder
              ((g (prefixWord x.1 (n + 1))).get (hdom n)) := by rfl

omit [Primcodable B] in
private lemma exists_lt_length_of_iInter_eq_singleton [Nontrivial B] {w : ℕ → List B} {y : ℕ → B}
    (hy : ({y} : Set (ℕ → B)) = ⋂ n : ℕ, PiNat.wordCylinder (w n)) (k : ℕ) :
    ∃ n : ℕ, k < (w n).length := by
  by_contra hall; push Not at hall
  obtain ⟨b', hb'⟩ := exists_ne (y k)
  have hy'_mem : Function.update y k b' ∈ ⋂ n : ℕ, PiNat.wordCylinder (w n) :=
    Set.mem_iInter.mpr fun n ↦ PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ by
      have hyw : y ∈ PiNat.wordCylinder (w n) := Set.mem_iInter.mp (hy ▸ Set.mem_singleton y) n
      rw [Function.update_of_ne (ne_of_lt (lt_of_lt_of_le hi (hall n))),
        PiNat.mem_wordCylinder_iff.mp hyw i hi]
  rw [← hy, Set.mem_singleton_iff] at hy'_mem
  exact hb' (by simpa using congrFun hy'_mem k)

private def takeSomePrefix : List (Option B) → List B
  | [] => []
  | none :: _ => []
  | some b :: tl => b :: takeSomePrefix tl

private lemma primrec_takeSomePrefix : Primrec (takeSomePrefix (B := B)) :=
  (Primrec.list_rec Primrec.id (Primrec.const [])
    (Primrec.option_casesOn (Primrec.fst.comp Primrec.snd) (Primrec.const [])
      (Primrec.list_cons.comp Primrec.snd
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).to₂).to₂).of_eq
    fun l ↦ by
      induction l with
      | nil => rfl
      | cons o tl ih =>
        dsimp only [List.recOn, id_eq] at ih ⊢
        cases o <;> simp [takeSomePrefix, ih]

omit [Primcodable B] in
private lemma getElem?_of_lt_takeSomePrefix (l : List (Option B)) {k : ℕ}
    (hk : k < (takeSomePrefix l).length) : l[k]? = some (some ((takeSomePrefix l)[k]'hk)) := by
  induction l generalizing k with
  | nil => simp [takeSomePrefix] at hk
  | cons o tl ih =>
    cases o with
    | none => simp [takeSomePrefix] at hk
    | some b => cases k with
      | zero => simp [takeSomePrefix]
      | succ k =>
        simp only [takeSomePrefix, List.length_cons, Nat.add_lt_add_iff_right] at hk
        simpa [takeSomePrefix] using ih hk

omit [Primcodable B] in
private lemma le_length_takeSomePrefix {l : List (Option B)} {m : ℕ}
    (hm : m ≤ l.length) (hall : ∀ k < m, ∃ b : B, l[k]? = some (some b)) :
    m ≤ (takeSomePrefix l).length := by
  induction m generalizing l with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    cases l with
    | nil => simp at hm
    | cons o tl =>
      obtain ⟨b, hb⟩ := hall 0 (Nat.zero_lt_succ m)
      have ho : o = some b := Option.some.inj (by simpa using hb); subst ho
      simp only [takeSomePrefix, List.length_cons, Nat.add_le_add_iff_right]
      exact ih (by simpa using hm) fun k hk ↦ by
        simpa using hall (k + 1) (Nat.add_lt_add_right hk 1)

omit [Primcodable B] in
private lemma takeSomePrefix_isPrefix_of_agree {l₁ l₂ : List (Option B)}
    (hlen : l₁.length ≤ l₂.length)
    (hagree : ∀ k (hk₁ : k < l₁.length) (hk₂ : k < l₂.length) (b : B),
      l₁[k]'hk₁ = some b → l₂[k]'hk₂ = some b) :
    takeSomePrefix l₁ <+: takeSomePrefix l₂ := by
  induction l₁ generalizing l₂ with
  | nil => simp [takeSomePrefix]
  | cons o₁ tl₁ ih =>
    cases o₁ with
    | none => simp [takeSomePrefix]
    | some b =>
      cases l₂ with
      | nil => simp at hlen
      | cons o₂ tl₂ =>
        have ho : o₂ = some b := by
          have h0 := hagree 0 (by simp) (by simp) b rfl
          simpa only [List.getElem_cons_zero] using h0
        subst ho; simp only [takeSomePrefix, List.cons_prefix_cons, true_and]
        exact ih (by simpa using hlen) fun k hk₁ hk₂ b' hb' ↦
          hagree (k + 1) (by simpa using hk₁) (by simpa using hk₂) b' hb'

/-- Synthesis criterion for `IsComputableCantorMap`: a partial computable coordinate evaluator
`e : ℕ × List A →. B` computing `f x k` on nonempty prefixes of `x ∈ X` induces a computable
Cantor map. -/
theorem IsComputableCantorMap.of_coord_partrec {X : Set (ℕ → A)} {f : X → (ℕ → B)}
    {e : ℕ × List A →. B} (he : Partrec e)
    (hdom : ∀ (x : X) (k : ℕ), ∃ n : ℕ, f x k ∈ e (k, prefixWord x.1 (n + 1)))
    (hsound : ∀ (x : X) (k n : ℕ) (b : B),
      b ∈ e (k, prefixWord x.1 (n + 1)) → b = f x k) :
    IsComputableCantorMap f := by
  obtain ⟨c, hc⟩ := _root_.Nat.Partrec.Code.exists_code.mp <| Partrec.nat_iff.mp
    ((Computable.decode.ofOption.bind (he.comp Computable.snd).to₂).map
      (Computable.encode.comp Computable.snd).to₂)
  let tryPref : (List A × ℕ) → ℕ → Option B := fun wk j ↦
    (_root_.Nat.Partrec.Code.evaln wk.1.length c (encode (wk.2, wk.1.take (j + 1)))).bind
      (decode (α := B))
  have htry : Primrec₂ tryPref :=
    (Primrec.option_bind
      (_root_.Nat.Partrec.Code.primrec_evaln.comp
        (((Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)).pair (Primrec.const c)).pair
          (Primrec.encode.comp ((Primrec.snd.comp Primrec.fst).pair
            (Primrec.list_take.comp (Primrec.succ.comp Primrec.snd)
              (Primrec.fst.comp Primrec.fst))))))
      (Primrec.decode.comp Primrec.snd).to₂).to₂
  let step : List A → ℕ → Option B := fun w k ↦
    ((List.range w.length).filterMap (tryPref (w, k))).head?
  let φ : List A → List B := fun w ↦ takeSomePrefix ((List.range w.length).map (step w))
  have hφ : Primrec φ := primrec_takeSomePrefix.comp <| Primrec.list_map
    (Primrec.list_range.comp Primrec.list_length)
    (Primrec.list_head?.comp (Primrec.listFilterMap
      (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst)) htry)).to₂
  have hstep_sound : ∀ (x : X) (n k : ℕ) (b : B),
      step (prefixWord x.1 (n + 1)) k = some b → b = f x k := by
    intro x n k b hb
    obtain ⟨j, hj, htryj⟩ := List.mem_filterMap.mp (List.mem_of_head? hb)
    rw [List.mem_range, length_prefixWord] at hj
    obtain ⟨r, hr, hdec⟩ := Option.bind_eq_some_iff.mp htryj
    rw [length_prefixWord, take_prefixWord x.1 (by omega)] at hr
    have heval := _root_.Nat.Partrec.Code.evaln_sound hr
    rw [hc] at heval
    simp only [Part.mem_bind_iff, Part.mem_coe, Option.mem_def, encodek, Option.some.injEq,
      Part.mem_map_iff] at heval
    obtain ⟨b', ⟨_, rfl, hb'⟩, rfl⟩ := heval
    rw [encodek, Option.some.injEq] at hdec; exact hdec ▸ hsound x k j b' hb'
  have hhead_some : ∀ {l : List B}, l ≠ [] → ∃ b, l.head? = some b := fun {l} h ↦ by
    cases l with | nil => exact absurd rfl h | cons b _ => exact ⟨b, rfl⟩
  have hstep_of_try : ∀ (x : X) (n k j : ℕ) (b : B), j < n + 1 →
      tryPref (prefixWord x.1 (n + 1), k) j = some b →
      step (prefixWord x.1 (n + 1)) k = some (f x k) := by
    intro x n k j b hj htr
    obtain ⟨b', hb'⟩ := hhead_some (List.ne_nil_of_mem
      ((List.mem_filterMap (l := List.range (prefixWord x.1 (n + 1)).length)).mpr
        ⟨j, List.mem_range.mpr (by rw [length_prefixWord]; exact hj), htr⟩))
    exact hstep_sound x n k b' hb' ▸ hb'
  have hstep_mono : ∀ (x : X) {m n : ℕ}, m ≤ n → ∀ k b,
      step (prefixWord x.1 (m + 1)) k = some b →
      step (prefixWord x.1 (n + 1)) k = some b := by
    intro x m n hmn k b hb
    obtain ⟨j, hj, htryj⟩ := List.mem_filterMap.mp (List.mem_of_head? hb)
    rw [List.mem_range, length_prefixWord] at hj
    obtain ⟨r, hr, hdec⟩ := Option.bind_eq_some_iff.mp htryj
    rw [length_prefixWord, take_prefixWord x.1 (by omega)] at hr
    have hrn : tryPref (prefixWord x.1 (n + 1), k) j = some b := by
      dsimp only [tryPref]
      rw [length_prefixWord, take_prefixWord x.1 (by omega), Option.bind_eq_some_iff]
      exact ⟨r, _root_.Nat.Partrec.Code.evaln_mono (Nat.add_le_add_right hmn 1) hr, hdec⟩
    exact (hstep_sound x m k b hb).symm ▸ hstep_of_try x n k j b (by omega) hrn
  have hstep_ev : ∀ (x : X) (k : ℕ), ∃ N : ℕ,
      step (prefixWord x.1 (N + 1)) k = some (f x k) := by
    intro x k; obtain ⟨n₀, hn₀⟩ := hdom x k
    have hev : encode (f x k) ∈ c.eval (encode (k, prefixWord x.1 (n₀ + 1))) := by
      rw [hc]; simp only [Part.mem_bind_iff, Part.mem_coe, Option.mem_def, encodek,
        Option.some.injEq, Part.mem_map_iff]; exact ⟨f x k, ⟨_, rfl, hn₀⟩, rfl⟩
    obtain ⟨s, hs⟩ := _root_.Nat.Partrec.Code.evaln_complete.mp hev
    refine ⟨max n₀ s, hstep_of_try x (max n₀ s) k n₀ (f x k) (by omega) ?_⟩
    dsimp only [tryPref]
    rw [length_prefixWord, take_prefixWord x.1 (by omega), Option.bind_eq_some_iff]
    exact ⟨encode (f x k), _root_.Nat.Partrec.Code.evaln_mono (by omega) hs, encodek (f x k)⟩
  refine ⟨fun w ↦ Part.some (φ w), hφ.to_comp.partrec, fun x ↦ ⟨fun _ ↦ trivial, ?_, ?_⟩⟩
  · intro m n hmn
    refine List.IsPrefix.wordCylinder_subset <|
      takeSomePrefix_isPrefix_of_agree (by simp; omega) fun k hk₁ hk₂ b hb ↦ ?_
    simp only [List.length_map, List.length_range, length_prefixWord] at hk₁ hk₂
    simp only [List.getElem_map, List.getElem_range] at hb ⊢; exact hstep_mono x hmn k b hb
  · ext y; simp only [Set.mem_singleton_iff, Set.mem_iInter]
    refine ⟨?_, fun hy ↦ funext fun k ↦ ?_⟩
    · rintro rfl n; refine PiNat.mem_wordCylinder_iff.mpr fun k hk ↦ ?_
      obtain ⟨_, hval⟩ := List.getElem?_eq_some_iff.mp (getElem?_of_lt_takeSomePrefix _ hk)
      simp only [List.getElem_map, List.getElem_range] at hval
      exact (hstep_sound x n k _ hval).symm
    · have hbatch : ∀ m : ℕ, ∃ N : ℕ, m ≤ N + 1 ∧
          ∀ j < m, step (prefixWord x.1 (N + 1)) j = some (f x j) := by
        intro m; induction m with
        | zero => exact ⟨0, by omega, fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
        | succ m ih =>
          obtain ⟨N₁, _, hall₁⟩ := ih; obtain ⟨N₂, hN₂⟩ := hstep_ev x m
          refine ⟨max m (max N₁ N₂), by omega, fun j hj ↦ ?_⟩
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
          · exact hstep_mono x ((le_max_left N₁ N₂).trans (le_max_right _ _)) j _ (hall₁ j hlt)
          · exact hstep_mono x ((le_max_right N₁ N₂).trans (le_max_right _ _)) j _ hN₂
      obtain ⟨N, hNle, hallN⟩ := hbatch (k + 1)
      have hklt : k < (φ (prefixWord x.1 (N + 1))).length := by
        refine Nat.lt_of_succ_le
          (le_length_takeSomePrefix (by simpa using hNle) fun j hj ↦ ⟨f x j, ?_⟩)
        have hjlt : j < ((List.range (prefixWord x.1 (N + 1)).length).map
            (step (prefixWord x.1 (N + 1)))).length := by simp; omega
        rw [List.getElem?_eq_getElem hjlt]; simpa using hallN j hj
      obtain ⟨_, hval⟩ := List.getElem?_eq_some_iff.mp (getElem?_of_lt_takeSomePrefix _ hklt)
      simp only [List.getElem_map, List.getElem_range] at hval
      rw [PiNat.mem_wordCylinder_iff.mp (hy N) k hklt]; exact hstep_sound x N k _ hval

/-- Every computable map on a subset of Cantor space is continuous. -/
theorem IsComputableCantorMap.continuous [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace B] {X : Set (ℕ → A)} {f : X → (ℕ → B)}
    (hf : IsComputableCantorMap f) : Continuous f := by
  refine continuous_pi fun k ↦ ?_
  rcases subsingleton_or_nontrivial B with _ | _
  · exact continuous_of_const fun _ _ ↦ Subsingleton.elim _ _
  · obtain ⟨g, -, hg⟩ := hf
    refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
    obtain ⟨hdom₀, -, heq₀⟩ := hg x₀
    obtain ⟨n, hn⟩ := exists_lt_length_of_iInter_eq_singleton heq₀ k
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [((PiNat.isOpen_wordCylinder _).preimage continuous_subtype_val).mem_nhds
      (mem_wordCylinder_prefixWord x₀.1 (n + 1))] with x hx
    obtain ⟨hdom, -, heq⟩ := hg x
    have hpfx : prefixWord x.1 (n + 1) = prefixWord x₀.1 (n + 1) := by
      simpa using prefixWord_eq_of_mem_wordCylinder hx
    have hweq : (g (prefixWord x.1 (n + 1))).get (hdom n) =
        (g (prefixWord x₀.1 (n + 1))).get (hdom₀ n) :=
      Part.mem_unique (hpfx ▸ Part.get_mem (hdom n)) (Part.get_mem (hdom₀ n))
    have hfx₀ := Set.mem_iInter.mp (heq₀ ▸ Set.mem_singleton (f x₀)) n
    have hfx := hweq ▸ Set.mem_iInter.mp (heq ▸ Set.mem_singleton (f x)) n
    rw [PiNat.mem_wordCylinder_iff.mp hfx₀ k hn, PiNat.mem_wordCylinder_iff.mp hfx k hn]

/-- The inclusion map `x ↦ x.1` on any subset `X ⊆ (ℕ → A)` is a computable Cantor map. -/
theorem isComputableCantorMap_id {X : Set (ℕ → A)} : IsComputableCantorMap (fun x : X ↦ x.1) :=
  IsComputableCantorMap.of_coord_partrec (e := fun p : ℕ × List A ↦ (p.2[p.1]? : Part A))
    (Computable.ofOption (Computable.list_getElem?.comp Computable.snd Computable.fst))
    (fun _ k ↦ ⟨k, by simp⟩) fun _ _ _ _ ha ↦ by
      simp only [Part.mem_coe, Option.mem_def] at ha
      obtain ⟨_, hval⟩ := List.getElem?_eq_some_iff.mp ha; simpa using hval.symm

/-- Any constant map `x ↦ y` with a computable stream `y : ℕ → B` is a computable Cantor map. -/
theorem isComputableCantorMap_const {X : Set (ℕ → A)} {y : ℕ → B} (hy : Computable y) :
    IsComputableCantorMap (fun _ : X ↦ y) :=
  IsComputableCantorMap.of_coord_partrec (e := fun p : ℕ × List A ↦ Part.some (y p.1))
    (hy.comp Computable.fst).partrec (fun _ k ↦ ⟨0, Part.mem_some (y k)⟩)
    fun _ _ _ _ hb ↦ by simpa using Part.mem_some_iff.mp hb

/-- Precomposing streams on `X ⊆ (ℕ → A)` with a computable `σ : ℕ → ℕ` is computable. -/
theorem isComputableCantorMap_precomp {X : Set (ℕ → A)} {σ : ℕ → ℕ} (hσ : Computable σ) :
    IsComputableCantorMap (fun x : X ↦ fun k : ℕ ↦ x.1 (σ k)) :=
  IsComputableCantorMap.of_coord_partrec (e := fun p : ℕ × List A ↦ (p.2[σ p.1]? : Part A))
    (Computable.ofOption (Computable.list_getElem?.comp Computable.snd (hσ.comp Computable.fst)))
    (fun _ k ↦ ⟨σ k, by simp⟩) fun _ _ _ _ ha ↦ by
      simp only [Part.mem_coe, Option.mem_def] at ha
      obtain ⟨_, hval⟩ := List.getElem?_eq_some_iff.mp ha; simpa using hval.symm

/-- A computable Cantor map sends every computable point `x ∈ X` to a computable stream `f x`. -/
theorem IsComputableCantorMap.computable_apply {X : Set (ℕ → A)} {f : X → (ℕ → B)}
    (hf : IsComputableCantorMap f) (x : X) (hx : Computable x.1) : Computable (f x) := by
  rcases subsingleton_or_nontrivial B with _ | _
  · exact (Computable.const (f x 0)).of_eq fun _ ↦ Subsingleton.elim _ _
  · obtain ⟨g, hg, hspec⟩ := hf; obtain ⟨hdom, -, heq⟩ := hspec x
    rw [computable_iff_rePred_graph]
    have hpfx := (computable_prefixWord hx).comp Computable.succ
    have hstep : REPred fun p : (ℕ × B) × ℕ ↦
        ∃ v ∈ g (prefixWord x.1 (p.2 + 1)), v[p.1.1]? = some p.1.2 :=
      (REPred.preimage_partrec ((hg.comp (hpfx.comp Computable.snd)).map
          ((Computable.encode.comp (Computable.list_getElem?.comp Computable.snd
              (Computable.fst.comp (Computable.fst.comp Computable.fst)))).pair
            (Computable.encode.comp (Computable.option_some.comp
              (Computable.snd.comp (Computable.fst.comp Computable.fst))))).to₂)
        (Primrec.eq.comp Primrec.fst Primrec.snd).computablePred.to_re).of_eq fun _ ↦ by
          simp only [Part.mem_map_iff, exists_exists_and_eq_and, encode_injective.eq_iff]
    refine (REPred.exists_primcodable hstep).of_eq fun ⟨k, b⟩ ↦ ⟨?_, fun hfxk ↦ ?_⟩
    · rintro ⟨n, v, hv, hvk⟩
      have hfx : f x ∈ PiNat.wordCylinder v :=
        (Part.mem_unique hv (Part.get_mem (hdom n))) ▸
          Set.mem_iInter.mp (heq ▸ Set.mem_singleton _) n
      obtain ⟨hk, hval⟩ := List.getElem?_eq_some_iff.mp hvk
      exact (PiNat.mem_wordCylinder_iff.mp hfx k hk).trans hval
    · obtain ⟨n, hn⟩ := exists_lt_length_of_iInter_eq_singleton heq k
      let v : List B := (g (prefixWord x.1 (n + 1))).get (hdom n)
      have hfx : f x ∈ PiNat.wordCylinder v := Set.mem_iInter.mp (heq ▸ Set.mem_singleton _) n
      exact ⟨n, v, Part.get_mem (hdom n), by
        rw [List.getElem?_eq_getElem hn, ← PiNat.mem_wordCylinder_iff.mp hfx k hn, hfxk]⟩

/-- Computable maps on subsets of Cantor space are closed under composition (handling both
nontrivial and subsingleton intermediate alphabets). -/
theorem IsComputableCantorMap.comp {C : Type*} [Primcodable C]
    {X : Set (ℕ → A)} {Y : Set (ℕ → B)} {f : X → (ℕ → B)} {h : Y → (ℕ → C)}
    (hh : IsComputableCantorMap h) (hf : IsComputableCantorMap f) (hmaps : ∀ x : X, f x ∈ Y) :
    IsComputableCantorMap (fun x : X ↦ h ⟨f x, hmaps x⟩) := by
  rcases isEmpty_or_nonempty X with hEmpty | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ ↦ Part.some [], (Computable.const []).partrec, fun x ↦ hEmpty.elim x⟩
  rcases subsingleton_or_nontrivial C with _ | _
  · have : (fun x : X ↦ h ⟨f x, hmaps x⟩) = fun _ : X ↦ fun _ : ℕ ↦ h ⟨f x₀, hmaps x₀⟩ 0 :=
      funext fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _
    rw [this]; exact isComputableCantorMap_const (Computable.const _)
  rcases subsingleton_or_nontrivial B with _ | _
  · have hy₀ : Computable (f x₀) := (Computable.const (f x₀ 0)).of_eq fun _ ↦ Subsingleton.elim _ _
    have : (fun x : X ↦ h ⟨f x, hmaps x⟩) = fun _ : X ↦ h ⟨f x₀, hmaps x₀⟩ :=
      funext fun _ ↦ congrArg h (Subtype.ext (funext fun _ ↦ Subsingleton.elim _ _))
    rw [this]; exact isComputableCantorMap_const (hh.computable_apply ⟨f x₀, hmaps x₀⟩ hy₀)
  obtain ⟨g₁, hg₁, hspec₁⟩ := hf; obtain ⟨g₂, hg₂, hspec₂⟩ := hh
  let e : ℕ × List A →. C := fun p ↦ (g₁ p.2).bind fun u ↦
    cond (decide (u.length = 0)) Part.none ((g₂ u).bind fun v ↦ (v[p.1]? : Part C))
  have he : Partrec e := (hg₁.comp Computable.snd).bind (Partrec.cond
    (Primrec.eq.decide.to_comp.comp
      (Computable.list_length.comp Computable.snd) (Computable.const 0))
    Partrec.none ((hg₂.comp Computable.snd).bind (Computable.ofOption
      (Computable.list_getElem?.comp Computable.snd
        (Computable.fst.comp (Computable.fst.comp Computable.fst)))).to₂)).to₂
  refine IsComputableCantorMap.of_coord_partrec he (fun x k ↦ ?_) (fun x k n c hc ↦ ?_)
  · obtain ⟨hdom₁, -, heq₁⟩ := hspec₁ x; obtain ⟨hdom₂, hmono₂, heq₂⟩ := hspec₂ ⟨f x, hmaps x⟩
    obtain ⟨m, hm⟩ := exists_lt_length_of_iInter_eq_singleton heq₂ k
    obtain ⟨n, hn⟩ := exists_lt_length_of_iInter_eq_singleton heq₁ m
    let u : List B := (g₁ (prefixWord x.1 (n + 1))).get (hdom₁ n)
    have hulen : m < u.length := hn
    have hfx_u : f x ∈ PiNat.wordCylinder u := Set.mem_iInter.mp (heq₁ ▸ Set.mem_singleton _) n
    let M : ℕ := u.length - 1
    have hu_pfx : u = prefixWord (f x) (M + 1) := by
      have hM1 : M + 1 = u.length := by omega
      rw [hM1]; exact (prefixWord_eq_of_mem_wordCylinder hfx_u).symm
    let v : List C := (g₂ (prefixWord (f x) (M + 1))).get (hdom₂ M)
    have hk_v : k < v.length := lt_of_lt_of_le hm
      (PiNat.wordCylinder_subset_wordCylinder_iff.mp (hmono₂ m M (by omega))).length_le
    have hhy_v : h ⟨f x, hmaps x⟩ ∈ PiNat.wordCylinder v :=
      Set.mem_iInter.mp (heq₂ ▸ Set.mem_singleton _) M
    refine ⟨n, Part.mem_bind_iff.mpr ⟨u, Part.get_mem (hdom₁ n), ?_⟩⟩
    rw [decide_eq_false (by omega), Bool.cond_false, Part.mem_bind_iff]
    refine ⟨v, hu_pfx ▸ Part.get_mem (hdom₂ M), ?_⟩
    simp only [Part.mem_coe, Option.mem_def, List.getElem?_eq_getElem hk_v, Option.some.injEq]
    exact (PiNat.mem_wordCylinder_iff.mp hhy_v k hk_v).symm
  · obtain ⟨hdom₁, -, heq₁⟩ := hspec₁ x; obtain ⟨hdom₂, -, heq₂⟩ := hspec₂ ⟨f x, hmaps x⟩
    obtain ⟨u, hu, hc⟩ := Part.mem_bind_iff.mp hc
    have hueq : u = (g₁ (prefixWord x.1 (n + 1))).get (hdom₁ n) :=
      Part.mem_unique hu (Part.get_mem (hdom₁ n))
    cases hz : decide (u.length = 0) with
    | true => rw [hz, Bool.cond_true] at hc; simp at hc
    | false =>
      rw [hz, Bool.cond_false, Part.mem_bind_iff] at hc
      obtain ⟨v, hv, hvk⟩ := hc
      have hpos : 0 < u.length := Nat.pos_of_ne_zero (of_decide_eq_false hz)
      let M : ℕ := u.length - 1
      have hfx_u : f x ∈ PiNat.wordCylinder u :=
        hueq ▸ Set.mem_iInter.mp (heq₁ ▸ Set.mem_singleton _) n
      have hu_pfx : u = prefixWord (f x) (M + 1) := by
        have hM1 : M + 1 = u.length := by omega
        rw [hM1]; exact (prefixWord_eq_of_mem_wordCylinder hfx_u).symm
      have hhy_v : h ⟨f x, hmaps x⟩ ∈ PiNat.wordCylinder v :=
        (Part.mem_unique (hu_pfx ▸ hv) (Part.get_mem (hdom₂ M))) ▸
          Set.mem_iInter.mp (heq₂ ▸ Set.mem_singleton _) M
      simp only [Part.mem_coe, Option.mem_def] at hvk
      obtain ⟨hk, hval⟩ := List.getElem?_eq_some_iff.mp hvk
      exact hval.symm.trans (PiNat.mem_wordCylinder_iff.mp hhy_v k hk).symm

/-- **Image theorem**: over finite alphabets `A, B`, the image of an effectively closed set under
a computable Cantor map is effectively closed. -/
theorem IsEffectivelyClosed.range_of_isComputableCantorMap [Finite A] [Finite B]
    {X : Set (ℕ → A)} {f : X → (ℕ → B)} (hX : IsEffectivelyClosed X)
    (hf : IsComputableCantorMap f) : IsEffectivelyClosed (Set.range f) := by
  let : TopologicalSpace A := ⊥; have : DiscreteTopology A := ⟨rfl⟩
  let : TopologicalSpace B := ⊥; have : DiscreteTopology B := ⟨rfl⟩
  rw [isEffectivelyClosed_iff_isClosed_and_rePred_disjoint_wordCylinder]
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX.isCompact
  refine ⟨(isCompact_range hf.continuous).isClosed, ?_⟩
  rcases isEmpty_or_nonempty A with hEA | _
  · rw [Set.range_eq_empty_iff.mpr ⟨fun x ↦ hEA.elim (x.1 0)⟩]
    exact REPred.true.of_eq fun _ ↦ by simp
  rcases subsingleton_or_nontrivial B with _ | _
  · rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · rw [Set.range_eq_empty_iff.mpr ⟨fun x ↦ x.2⟩]
      exact REPred.true.of_eq fun _ ↦ by simp
    · exact REPred.false.of_eq fun _ ↦ ⟨False.elim, fun hdisj ↦
        Set.disjoint_left.mp hdisj ⟨⟨x₀, hx₀⟩, rfl⟩
          (PiNat.mem_wordCylinder_iff.mpr fun _ _ ↦ Subsingleton.elim _ _)⟩
  obtain ⟨g, hg, hspec⟩ := hf; obtain ⟨lA, hlA⟩ := exists_exhaustive_list A
  let K : List B → Set (List A) := fun v ↦
    { u | Disjoint X (PiNat.wordCylinder u) ∨ (0 < u.length ∧ ∃ w ∈ g u, ¬ (w <+: v ∨ v <+: w)) }
  have hK : REPred fun p : List B × List A ↦ p.2 ∈ K p.1 :=
    (REPred.preimage (Q := fun w ↦ Disjoint X (PiNat.wordCylinder w))
      Computable.snd hX.rePred_disjoint_wordCylinder).or <|
    ((Primrec.nat_lt.comp (Primrec.const 0)
        (Primrec.list_length.comp Primrec.snd)).computablePred.to_re).and <|
      (REPred.preimage_partrec ((hg.comp Computable.snd).map
          (Computable.snd.pair (Computable.fst.comp Computable.fst)).to₂)
        ((primrecRel_isPrefix.comp Primrec.fst Primrec.snd).or
          (primrecRel_isPrefix.comp Primrec.snd Primrec.fst)).not.computablePred.to_re).of_eq
        fun _ ↦ by simp only [Part.mem_map_iff, exists_exists_and_eq_and]
  have hK' : REPred fun p : (List B × ℕ) × List A ↦ ∃ u' : List A, u' ∈ K p.1.1 ∧ u' <+: p.2 :=
    REPred.exists_primcodable ((REPred.preimage
      ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair Computable.snd) hK).and
      (primrecRel_isPrefix.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).computablePred.to_re)
  refine (REPred.exists_primcodable (REPred.forall_mem_list
    ((primrec_allWordsOver lA).to_comp.comp Computable.snd) hK')).of_eq
    fun v ↦ ⟨fun ⟨d, hd⟩ ↦ Set.disjoint_left.mpr ?_, fun hdisj ↦ ?_⟩
  · rintro _ ⟨x, rfl⟩ hfxv
    obtain ⟨u', hu'K, hu'pre⟩ :=
      hd (prefixWord x.1 d) ((mem_allWordsOver_iff hlA).mpr (by simp))
    have hxu' : x.1 ∈ PiNat.wordCylinder u' :=
      hu'pre.wordCylinder_subset (mem_wordCylinder_prefixWord x.1 d)
    rcases hu'K with hdis | ⟨hpos, w, hw, hincomp⟩
    · exact Set.disjoint_left.mp hdis x.2 hxu'
    · let m : ℕ := u'.length - 1
      have hu'_eq : u' = prefixWord x.1 (m + 1) := by
        have hm1 : m + 1 = u'.length := by omega
        rw [hm1]; exact (prefixWord_eq_of_mem_wordCylinder hxu').symm
      obtain ⟨hdom, -, heq⟩ := hspec x
      have hfxw : f x ∈ PiNat.wordCylinder w :=
        (Part.mem_unique (hu'_eq ▸ hw) (Part.get_mem (hdom m))) ▸
          Set.mem_iInter.mp (heq ▸ Set.mem_singleton (f x)) m
      exact hincomp (PiNat.prefix_or_prefix_of_mem_wordCylinder hfxw hfxv)
  · have hcov : PiNat.wordCylinder ([] : List A) ⊆ ⋃ u ∈ K v, PiNat.wordCylinder u := by
      intro x _
      by_cases hx : x ∈ X
      · have hnotv : f ⟨x, hx⟩ ∉ PiNat.wordCylinder v := Set.disjoint_left.mp hdisj ⟨⟨x, hx⟩, rfl⟩
        rw [PiNat.mem_wordCylinder_iff] at hnotv; push Not at hnotv
        obtain ⟨i, hi, hne⟩ := hnotv; obtain ⟨hdom, -, heq⟩ := hspec ⟨x, hx⟩
        obtain ⟨n, hn⟩ := exists_lt_length_of_iInter_eq_singleton heq i
        let w : List B := (g (prefixWord x (n + 1))).get (hdom n)
        have hfxw : f ⟨x, hx⟩ ∈ PiNat.wordCylinder w :=
          Set.mem_iInter.mp (heq ▸ Set.mem_singleton _) n
        refine Set.mem_iUnion₂.mpr ⟨prefixWord x (n + 1),
          Or.inr ⟨by simp, w, Part.get_mem (hdom n), ?_⟩, mem_wordCylinder_prefixWord x (n + 1)⟩
        rintro (hwv | hvw)
        · exact hne ((PiNat.mem_wordCylinder_iff.mp hfxw i hn).trans (hwv.getElem hn))
        · exact hne ((PiNat.mem_wordCylinder_iff.mp hfxw i hn).trans (hvw.getElem hi).symm)
      · obtain ⟨N, hN⟩ := exists_prefixWord_disjoint_of_isClosed hX.isClosed hx
        exact Set.mem_iUnion₂.mpr
          ⟨prefixWord x N, Or.inl hN, mem_wordCylinder_prefixWord x N⟩
    simpa using exists_level_prefix_of_open_cover hlA hcov

/-- **Graph disagreement lemma**: for any computable Cantor map `f : X → (ℕ → B)`, coordinate
disagreement `f x k ≠ b` is witnessed along nonempty prefixes of `x` by a c.e. relation `R`. -/
theorem IsComputableCantorMap.exists_rePred_disagree {X : Set (ℕ → A)} {f : X → (ℕ → B)}
    (hf : IsComputableCantorMap f) :
    ∃ R : List A × ℕ × B → Prop, REPred R ∧
      ∀ (x : X) (k : ℕ) (b : B),
        f x k ≠ b ↔ ∃ n : ℕ, R (prefixWord x.1 (n + 1), k, b) := by
  rcases subsingleton_or_nontrivial B with _ | _
  · exact ⟨fun _ ↦ False, REPred.false, fun x k b ↦ by simp [Subsingleton.elim (f x k) b]⟩
  obtain ⟨g, hg, hspec⟩ := hf
  let R : List A × ℕ × B → Prop := fun p ↦ ∃ v ∈ g p.1, ∃ b' : B, v[p.2.1]? = some b' ∧ b' ≠ p.2.2
  have hR : REPred R := by
    let test : Option B × B → Bool := fun q ↦
      Option.casesOn q.1 false fun b' ↦ decide (encode b' ≠ encode q.2)
    have htest : Primrec test := Primrec.option_casesOn Primrec.fst (Primrec.const false)
      ((Primrec.eq.comp (Primrec.encode.comp Primrec.snd)
        (Primrec.encode.comp (Primrec.snd.comp Primrec.fst))).not.decide).to₂
    have hcheck : ComputablePred fun q : Option B × B ↦ ∃ b' : B, q.1 = some b' ∧ b' ≠ q.2 :=
      (Primrec.eq.comp htest (Primrec.const true)).computablePred.of_eq fun ⟨o, b⟩ ↦ by
        cases o <;> simp [test, encode_injective.eq_iff]
    exact (REPred.preimage_partrec ((hg.comp Computable.fst).map
        ((Computable.list_getElem?.comp Computable.snd
            (Computable.fst.comp (Computable.snd.comp Computable.fst))).pair
          (Computable.snd.comp (Computable.snd.comp Computable.fst))).to₂) hcheck.to_re).of_eq
      fun _ ↦ by simp only [Part.mem_map_iff, exists_exists_and_eq_and, R]
  refine ⟨R, hR, fun x k b ↦ ?_⟩
  obtain ⟨hdom, -, heq⟩ := hspec x
  refine ⟨fun hne ↦ ?_, fun ⟨n, v, hv, b', hvk, hne⟩ ↦ ?_⟩
  · obtain ⟨n, hn⟩ := exists_lt_length_of_iInter_eq_singleton heq k
    let v : List B := (g (prefixWord x.1 (n + 1))).get (hdom n)
    have hfx : f x ∈ PiNat.wordCylinder v := Set.mem_iInter.mp (heq ▸ Set.mem_singleton _) n
    exact ⟨n, v, Part.get_mem (hdom n), f x k,
      by rw [List.getElem?_eq_getElem hn, PiNat.mem_wordCylinder_iff.mp hfx k hn], hne⟩
  · have hfx : f x ∈ PiNat.wordCylinder v :=
      (Part.mem_unique hv (Part.get_mem (hdom n))) ▸ Set.mem_iInter.mp (heq ▸ Set.mem_singleton _) n
    obtain ⟨hk, hval⟩ := List.getElem?_eq_some_iff.mp hvk
    rwa [PiNat.mem_wordCylinder_iff.mp hfx k hk, hval]

end ComputableCantorMaps

/-! ### Effectively closed subsets of `α → Bool`, bridges, and benchmarks -/

section EffectivelyClosedPi

open _root_.SymbolicDynamics.FullShift (Pattern)
open _root_.PaperLib.SymbolicDynamics.FullShift.Pattern
open scoped PaperLib.SymbolicDynamics.FullShift.EffectiveDynamics

variable {α : Type*} [Primcodable α]

/-- A subset `X ⊆ (α → Bool)` is *effectively closed* if it is the complement of a union of
pattern cylinders indexed by a computably enumerable set of patterns `F ⊆ Pattern Bool α`. -/
def IsEffectivelyClosedPi (X : Set (α → Bool)) : Prop :=
  ∃ F : Set (Pattern Bool α), REPred (· ∈ F) ∧ X = (⋃ p ∈ F, patternCylinder p)ᶜ

/-- Definitional equality for `IsEffectivelyClosedPi`. -/
theorem isEffectivelyClosedPi_def (X : Set (α → Bool)) :
    IsEffectivelyClosedPi X =
      ∃ F : Set (Pattern Bool α), REPred (· ∈ F) ∧ X = (⋃ p ∈ F, patternCylinder p)ᶜ := by rfl

/-- Unfolding equivalence for `IsEffectivelyClosedPi`. -/
@[grind =]
theorem isEffectivelyClosedPi_iff {X : Set (α → Bool)} :
    IsEffectivelyClosedPi X ↔
      ∃ F : Set (Pattern Bool α), REPred (· ∈ F) ∧ X = (⋃ p ∈ F, patternCylinder p)ᶜ := by rfl

/-- Every effectively closed subset of `α → Bool` is closed in the product topology. -/
theorem IsEffectivelyClosedPi.isClosed {X : Set (α → Bool)} (hX : IsEffectivelyClosedPi X) :
    IsClosed X := by
  obtain ⟨F, -, rfl⟩ := hX
  exact (isOpen_biUnion fun p _ ↦ isOpen_patternCylinder p).isClosed_compl

/-- Every effectively closed subset of `α → Bool` is compact in the product topology. -/
theorem IsEffectivelyClosedPi.isCompact {X : Set (α → Bool)} (hX : IsEffectivelyClosedPi X) :
    IsCompact X := hX.isClosed.isCompact

/-- The empty subset of `α → Bool` is effectively closed. -/
theorem isEffectivelyClosedPi_empty : IsEffectivelyClosedPi (∅ : Set (α → Bool)) := by
  let p₀ : Pattern Bool α := ⟨fun _ ↦ false, ∅, fun _ _ ↦ rfl⟩
  exact ⟨{p₀}, REPred.finite (Set.finite_singleton p₀),
    Set.ext fun _ ↦ by simp [p₀, mem_patternCylinder_iff]⟩

/-- The full space `Set.univ : Set (α → Bool)` is effectively closed. -/
theorem isEffectivelyClosedPi_univ : IsEffectivelyClosedPi (Set.univ : Set (α → Bool)) :=
  ⟨∅, REPred.empty, by simp⟩

/-- The intersection of two effectively closed subsets of `α → Bool` is effectively closed. -/
theorem IsEffectivelyClosedPi.inter {X Y : Set (α → Bool)}
    (hX : IsEffectivelyClosedPi X) (hY : IsEffectivelyClosedPi Y) :
    IsEffectivelyClosedPi (X ∩ Y) := by
  obtain ⟨F₁, hF₁, rfl⟩ := hX; obtain ⟨F₂, hF₂, rfl⟩ := hY
  refine ⟨F₁ ∪ F₂, hF₁.or hF₂, Set.ext fun x ↦ ?_⟩
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_union, not_exists]
  exact ⟨fun ⟨h1, h2⟩ p hp ↦ hp.elim (h1 p) (h2 p),
    fun h ↦ ⟨fun p hp ↦ h p (Or.inl hp), fun p hp ↦ h p (Or.inr hp)⟩⟩

/-- A uniform countable intersection of effectively closed subsets of `α → Bool` is effectively
closed. -/
theorem isEffectivelyClosedPi_iInter_uniform {F : ℕ → Set (Pattern Bool α)}
    (hF : REPred fun p : ℕ × Pattern Bool α ↦ p.2 ∈ F p.1) :
    IsEffectivelyClosedPi (⋂ n : ℕ, (⋃ p ∈ F n, patternCylinder p)ᶜ) := by
  refine ⟨{ p | ∃ n : ℕ, p ∈ F n }, REPred.exists_primcodable
    (REPred.preimage (Computable.snd.pair Computable.fst) hF), Set.ext fun x ↦ ?_⟩
  simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq]; aesop

private lemma mem_patternCylinder_ofAssocList_of_nodup {A γ : Type*} [Inhabited A]
    {l : List (γ × A)} (hnd : (l.map Prod.fst).Nodup) {x : γ → A} :
    x ∈ patternCylinder (ofAssocList l) ↔ ∀ kv ∈ l, x kv.1 = kv.2 := by
  rw [mem_patternCylinder_iff]
  refine ⟨fun h ⟨g, a⟩ hga ↦ ?_, fun h g hg ↦ ?_⟩
  · rw [h g (mem_support_ofAssocList_iff.mpr (List.mem_map_of_mem hga)),
      config_ofAssocList_of_nodup hnd hga]
  · obtain ⟨⟨g', a⟩, hmem, rfl⟩ := List.mem_map.mp (mem_support_ofAssocList_iff.mp hg)
    rw [config_ofAssocList_of_nodup hnd hmem]; exact h (g', a) hmem

/-- Bridge between pattern-based effective closedness on `α → Bool` and word-cylinder effective
closedness on `ℕ → Bool` along any computable bijection `e : α ≃ ℕ`. -/
theorem isEffectivelyClosedPi_iff_isEffectivelyClosed_comp {X : Set (α → Bool)}
    (e : α ≃ ℕ) (he : Computable e) (he' : Computable e.symm) :
    IsEffectivelyClosedPi X ↔ IsEffectivelyClosed ((fun y : ℕ → Bool ↦ y ∘ e) ⁻¹' X) := by
  constructor
  · rintro ⟨F, hF, rfl⟩
    have hmatch : REPred fun q : (List Bool × Pattern Bool α) × (α × Bool) ↦
        q.1.1[e q.2.1]? = some q.2.2 :=
      ((Primrec.eq.decide.to_comp.comp
        (Computable.encode.comp (Computable.list_getElem?.comp (Computable.fst.comp Computable.fst)
          (he.comp (Computable.fst.comp Computable.snd))))
        (Computable.encode.comp (Computable.option_some.comp
          (Computable.snd.comp Computable.snd)))).computablePred.to_re).of_eq fun _ ↦ by
        simp only [encode_injective.eq_iff]
    refine ⟨{ w | ∃ p ∈ F, ∀ kv ∈ toSortedList p, w[e kv.1]? = some kv.2 },
      REPred.exists_primcodable ((REPred.preimage Computable.snd hF).and
        (REPred.forall_mem_list
          (primrec_toSortedList.to_comp.comp Computable.snd) hmatch)),
      Set.ext fun y ↦ ?_⟩
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_iUnion, mem_patternCylinder_iff,
      Set.mem_ofPred_eq]
    refine not_congr ⟨fun ⟨p, hpF, hpy⟩ ↦ ?_, fun ⟨w, ⟨p, hpF, hwp⟩, hyw⟩ ↦ ?_⟩
    · refine ⟨prefixWord y (p.support.sup e + 1), ⟨p, hpF, fun kv hkv ↦ ?_⟩,
        mem_wordCylinder_prefixWord y _⟩
      obtain ⟨hsupp, hval⟩ := mem_toSortedList_iff.mp hkv
      have hlt : e kv.1 < (prefixWord y (p.support.sup e + 1)).length := by
        have hle : e kv.1 ≤ p.support.sup e := Finset.le_sup hsupp; simp; omega
      rw [List.getElem?_eq_getElem hlt, getElem_prefixWord, hval]
      exact congrArg some (hpy kv.1 hsupp)
    · refine ⟨p, hpF, fun g hg ↦ ?_⟩
      obtain ⟨hlt, hval⟩ := List.getElem?_eq_some_iff.mp
        (hwp (g, p.config g) (mem_toSortedList_iff.mpr ⟨hg, rfl⟩))
      exact (PiNat.mem_wordCylinder_iff.mp hyw (e g) hlt).trans hval
  · rintro ⟨L, hL, hpre⟩
    let wordToPat : List Bool → Pattern Bool α := fun w ↦
      ofAssocList ((List.range w.length).map fun i ↦ (e.symm i, w.getD i false))
    have hw2p : Computable wordToPat := computable_ofAssocList.comp
      (Computable.list_map (Primrec.list_range.to_comp.comp Computable.list_length)
        ((he'.comp Computable.snd).pair
          ((Primrec.list_getD false).to_comp.comp Computable.fst Computable.snd)).to₂)
    have hcyl : ∀ (w : List Bool) (y : ℕ → Bool),
        y ∘ e ∈ patternCylinder (wordToPat w) ↔ y ∈ PiNat.wordCylinder w := fun w y ↦ by
      have hnd : (((List.range w.length).map fun i ↦ (e.symm i, w.getD i false)).map
          Prod.fst).Nodup := by rw [List.map_map]; exact List.nodup_range.map e.symm.injective
      rw [mem_patternCylinder_ofAssocList_of_nodup hnd, PiNat.mem_wordCylinder_iff]
      simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂, Function.comp_apply, Equiv.apply_symm_apply]
      exact forall_congr' fun i ↦ forall_congr' fun hi ↦ by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    refine ⟨wordToPat '' L, REPred.image hL hw2p, Set.ext fun x ↦ ?_⟩
    have hcomp : (x ∘ e.symm) ∘ e = x := by ext g; simp
    have hx_eq : x ∈ X ↔ x ∘ e.symm ∈ (fun y : ℕ → Bool ↦ y ∘ e) ⁻¹' X := by
      simp [Set.mem_preimage, hcomp]
    rw [hx_eq, hpre]; simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_image]
    exact not_congr
      ⟨fun ⟨w, hwL, hxw⟩ ↦ ⟨wordToPat w, ⟨w, hwL, rfl⟩, hcomp ▸ (hcyl w (x ∘ e.symm)).mpr hxw⟩,
        fun ⟨_, ⟨w, hwL, rfl⟩, hxp⟩ ↦ ⟨w, hwL, (hcyl w (x ∘ e.symm)).mp (hcomp.symm ▸ hxp)⟩⟩

private lemma isEffectivelyClosedPi_precomp_computableEquiv {β : Type*} [Primcodable β]
    {X : Set (α → Bool)} (hX : IsEffectivelyClosedPi X) (e : α ≃ β) (he : Computable e) :
    IsEffectivelyClosedPi ((fun y : β → Bool ↦ y ∘ e) ⁻¹' X) := by
  obtain ⟨F, hF, rfl⟩ := hX
  let mapPat : Pattern Bool α → Pattern Bool β := fun p ↦
    ofAssocList ((toSortedList p).map fun kv ↦ (e kv.1, kv.2))
  have hmap : Computable mapPat := computable_ofAssocList.comp
    (Computable.list_map primrec_toSortedList.to_comp
      ((he.comp (Computable.fst.comp Computable.snd)).pair
        (Computable.snd.comp Computable.snd)).to₂)
  have hcyl : ∀ (p : Pattern Bool α) (y : β → Bool),
      y ∘ e ∈ patternCylinder p ↔ y ∈ patternCylinder (mapPat p) := fun p y ↦ by
    have hnd_p : ((toSortedList p).map Prod.fst).Nodup := by
      rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      exact (pairwise_toSortedList p).imp fun h heq ↦ ne_of_lt h (congrArg encode heq)
    have hnd : (((toSortedList p).map fun kv ↦ (e kv.1, kv.2)).map Prod.fst).Nodup := by
      have : ((toSortedList p).map fun kv ↦ (e kv.1, kv.2)).map Prod.fst =
          ((toSortedList p).map Prod.fst).map e := by simp [List.map_map, Function.comp_def]
      rw [this]; exact hnd_p.map e.injective
    rw [mem_patternCylinder_ofAssocList_of_nodup hnd, mem_patternCylinder_iff]
    refine ⟨fun h kv hkv ↦ ?_, fun h g hg ↦ ?_⟩
    · obtain ⟨⟨g, a⟩, hmem, rfl⟩ := List.mem_map.mp hkv
      obtain ⟨hg, ha⟩ := mem_toSortedList_iff.mp hmem
      dsimp only at hg ha ⊢; rw [ha]; exact h g hg
    · exact h (e g, p.config g)
        (List.mem_map.mpr ⟨(g, p.config g), mem_toSortedList_iff.mpr ⟨hg, rfl⟩, rfl⟩)
  refine ⟨mapPat '' F, REPred.image hF hmap, Set.ext fun y ↦ ?_⟩
  simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_image]
  exact not_congr
    ⟨fun ⟨p, hpF, hyp⟩ ↦ ⟨mapPat p, ⟨p, hpF, rfl⟩, (hcyl p y).mp hyp⟩,
      fun ⟨_, ⟨p, hpF, rfl⟩, hyq⟩ ↦ ⟨p, hpF, (hcyl p y).mpr hyq⟩⟩

/-- Pattern-based effective closedness is invariant under any computable bijection `e : α ≃ β`. -/
theorem isEffectivelyClosedPi_iff_of_computableEquiv {β : Type*} [Primcodable β]
    {X : Set (α → Bool)} (e : α ≃ β) (he : Computable e) (he' : Computable e.symm) :
    IsEffectivelyClosedPi X ↔ IsEffectivelyClosedPi ((fun y : β → Bool ↦ y ∘ e) ⁻¹' X) := by
  refine ⟨fun hX ↦ isEffectivelyClosedPi_precomp_computableEquiv hX e he, fun hY ↦ ?_⟩
  have hX := isEffectivelyClosedPi_precomp_computableEquiv hY e.symm he'
  have heq : (fun x : α → Bool ↦ x ∘ e.symm) ⁻¹' ((fun y : β → Bool ↦ y ∘ e) ⁻¹' X) = X := by
    ext x; have hcomp : (x ∘ e.symm) ∘ e = x := by ext g; simp
    simp [Set.mem_preimage, hcomp]
  rwa [heq] at hX

/-- On `ℕ → Bool`, pattern-based effective closedness coincides with `IsEffectivelyClosed`. -/
theorem isEffectivelyClosedPi_nat_iff_isEffectivelyClosed {X : Set (ℕ → Bool)} :
    IsEffectivelyClosedPi X ↔ IsEffectivelyClosed X := by
  simpa using isEffectivelyClosedPi_iff_isEffectivelyClosed_comp (X := X)
    (Equiv.refl ℕ) Computable.id Computable.id

/-! ### Benchmark witnesses -/

/-- Positive benchmark: `{fun _ ↦ false}` is effectively closed in Cantor space `ℕ → Bool`. -/
theorem isEffectivelyClosed_singleton_const_false :
    IsEffectivelyClosed ({fun _ : ℕ ↦ false} : Set (ℕ → Bool)) := by
  refine ⟨{ w | ∃ b ∈ w, b = true },
    (PrimrecPred.exists_mem_list
      (Primrec.eq.comp Primrec.id (Primrec.const true))).computablePred.to_re,
    Set.ext fun x ↦ ?_⟩
  simp only [Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion, not_exists,
    Set.mem_ofPred_eq]
  refine ⟨?_, fun hall ↦ funext fun n ↦ ?_⟩
  · rintro rfl w ⟨b, hb, rfl⟩ hxw
    obtain ⟨i, hi, hwi⟩ := List.mem_iff_getElem.mp hb
    exact Bool.false_ne_true (hwi ▸ PiNat.mem_wordCylinder_iff.mp hxw i hi)
  · cases hxn : x n with
    | false => rfl
    | true =>
      exact absurd (mem_wordCylinder_prefixWord x (n + 1))
        (hall (prefixWord x (n + 1))
          ⟨true, List.mem_iff_getElem.mpr ⟨n, by simp, by simp [hxn]⟩, rfl⟩)

/-- Negative benchmark: no singleton `{x}` whose characteristic stream decides
`Nat.Partrec.diagonalHaltingSet` is effectively closed in Cantor space `ℕ → Bool`. -/
theorem not_isEffectivelyClosed_singleton_diagonalHaltingSet {x : ℕ → Bool}
    (hx : ∀ n : ℕ, x n = true ↔ n ∈ _root_.Nat.Partrec.diagonalHaltingSet) :
    ¬ IsEffectivelyClosed ({x} : Set (ℕ → Bool)) := fun hX ↦
  Nat.Partrec.not_computablePred_mem_diagonalHaltingSet
    (hX.computable_of_singleton.computablePred.of_eq hx)

/-- Existence witness: there is a closed subset of `ℕ → Bool` that is not effectively closed. -/
theorem exists_isClosed_not_isEffectivelyClosed :
    ∃ X : Set (ℕ → Bool), IsClosed X ∧ ¬ IsEffectivelyClosed X := by
  classical
  exact ⟨{fun n ↦ decide (n ∈ _root_.Nat.Partrec.diagonalHaltingSet)}, isClosed_singleton,
    not_isEffectivelyClosed_singleton_diagonalHaltingSet fun n ↦ by simp⟩

end EffectivelyClosedPi

end Dynamics

end PaperLib
