/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Order.SuccPred.Limit
public import PaperLib.SetTheory.Forcing.Basic
public import PaperLib.SetTheory.Forcing.ChainCondition
public import PaperLib.SetTheory.Forcing.Closure
public import PaperLib.SetTheory.IteratedProperForcing.MartinsAxiomConsequences

/-!
# Club-Shooting, Almost-Disjoint Coding, and Independent Suslin Trees

This module formalizes three canonical forcing and tree-combinatorial constructions over
$\omega_1$, together with their structural, chain-condition, distributivity, and generic-object
properties under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Baumgartner–Harrington–Kleinberg club-shooting forcing (`PaperLib.Forcing.ClubShootCond`)**:
   For a linear order $\Omega$ and $S \subseteq \Omega$, conditions in $\mathbb{P}_S$ are
   subsets $p \subseteq S$ closed under existing nonempty directed suprema (`DirSupClosed p`)
   that are either empty or have a greatest element (`p.Nonempty → ∃ m, IsGreatest p m`),
   ordered by end-extension. We prove `SetLike`, `PartialOrder`, `OrderTop` (`⊤ = ∅`),
   equivalence with boundedness above (`ofBddAbove`,
   `exists_greatest_iff_bddAbove_of_dirSupClosed`), countability on $\omega_1$, one-point
   extensions, cofinal density, splitting, generic club closure (`genericClub`), the forcing
   $\omega_1$-club name `genericClubName`, non-preservation of stationary subsets on
   costationary sets, $\omega$-closure on clubs, Baumgartner–Harrington–Kleinberg
   $\omega$-distributivity on stationary subsets of $\omega_1$, and a sharpness witness on
   non-limit countable ordinals.

2. **Jensen–Solovay almost-disjoint coding forcing (`PaperLib.Forcing.ADCodeCond`)**:
   Given an indexed almost-disjoint family $F = (f_\alpha)_{\alpha \in I}$ of infinite subsets of
   $\mathbb{N}$ (with witness `isIndexedADFamily_odd_pow_two`) and $X \subseteq I$, conditions are
   pairs $(r, R) \in \mathrm{Finset}\;\mathbb{N} \times \mathrm{Finset}\;I$ with the standard
   restraint order. We prove `Preorder`, `OrderTop`, `[Nontrivial]`, `IsKnaster`, `HasCCC`,
   density, and the generic coding equivalence `finite_codingReal_inter_iff`.

3. **Normal linear-order maps and independent families of Suslin trees
   (`PaperLib.Order.FinTreeProd`, `PaperLib.Order.IsIndependentSuslinFamily`)**:
   Equivalence of `Order.IsNormal` with `StrictMono` and `LeftOrdContinuous`, clubness of
   normal ranges on well-founded linear orders (`isClub_range_of_isNormal`), order-isomorphism
   invariance of Suslin trees (`isSuslinTree_of_orderIso`, `isSuslinTree_iff_of_orderIso`),
   levelwise finite tree products `FinTreeProd`, and `IsIndependentSuslinFamily`.

## Main definitions

- `PaperLib.Forcing.ClubShootCond`, `PaperLib.Forcing.ClubShootCond.ofBddAbove`,
  `PaperLib.Forcing.ClubShootCond.genericClub`,
  `PaperLib.Forcing.ClubShootCond.genericClubName`.
- `PaperLib.Forcing.IsIndexedADFamily`, `PaperLib.Forcing.ADCodeCond`,
  `PaperLib.Forcing.ADCodeCond.codingReal`.
- `PaperLib.Order.FinTreeProd`, `PaperLib.Order.IsIndependentSuslinFamily`.

## Main results

- `PaperLib.Forcing.ClubShootCond.exists_greatest_iff_bddAbove_of_dirSupClosed`,
  `PaperLib.Forcing.ClubShootCond.countable_of_omegaOne`,
  `PaperLib.Forcing.ClubShootCond.exists_le_with_point`,
  `PaperLib.Forcing.ClubShootCond.isDense_exists_ge`,
  `PaperLib.Forcing.ClubShootCond.isDense_exists_gt`,
  `PaperLib.Forcing.ClubShootCond.isSplitting_of_isCofinal`,
  `PaperLib.Forcing.ClubShootCond.isClub_genericClub`,
  `PaperLib.Forcing.ClubShootCond.isForcingClubName_genericClubName`,
- `PaperLib.Forcing.ClubShootCond.not_preservesStationaryOmegaOne`,
  `PaperLib.Forcing.ClubShootCond.isOmegaClosed_of_isClub`,
  `PaperLib.Forcing.ClubShootCond.isOmegaDistributive_of_isStationary`,
  `PaperLib.Forcing.ClubShootCond.not_isOmegaDistributive_notIsSuccLimit_omegaOne`.
- `PaperLib.Forcing.isIndexedADFamily_odd_pow_two`,
  `PaperLib.Forcing.ADCodeCond.instIsKnaster`, `PaperLib.Forcing.ADCodeCond.instHasCCC`,
  `PaperLib.Forcing.ADCodeCond.finite_codingReal_inter_iff`.
- `PaperLib.Order.isNormal_iff_strictMono_and_leftOrdContinuous`,
  `PaperLib.Order.isClub_range_of_isNormal`, `PaperLib.Order.isSuslinTree_iff_of_orderIso`,
  `PaperLib.Order.isSetTheoreticTree_finTreeProd`,
  `PaperLib.Order.IsIndependentSuslinFamily.isSuslinTree`,
  `PaperLib.Order.IsIndependentSuslinFamily.comp_injective`.

## References

- J. E. Baumgartner, L. A. Harrington, and E. M. Kleinberg, *Adding a closed unbounded set*,
  J. Symbolic Logic **41** (1976), no. 2, 481–482, `doi:10.1017/s0022481200051550`.
- Ronald B. Jensen and Robert M. Solovay, *Some applications of almost disjoint sets*, in
  *Mathematical Logic and Foundations of Set Theory* (Studies in Logic and the Foundations of
  Mathematics), North-Holland, 1970, pp. 84–104, `doi:10.1016/s0049-237x(08)71932-3`.
- Thomas Jech, *Set Theory*, 3rd millennium ed., Springer Monographs in Mathematics,
  Springer-Verlag, Berlin, 2003, `doi:10.1007/3-540-44761-x`, ISBN `978-3-540-44085-7`.

## Tags

forcing, club shooting, almost-disjoint coding, Knaster condition, Suslin tree
-/

public section

open scoped Cardinal Ordinal
open Cardinal Order Ordinal Set

universe u v w

namespace PaperLib

namespace Forcing

open _root_.Forcing

/-! ### 1. Baumgartner–Harrington–Kleinberg Club-Shooting Forcing -/

section OmegaOneHelpers

private lemma isSuccLimit_omega_one :
    _root_.Order.IsSuccLimit (Ordinal.omega 1 : Ordinal.{u}) :=
  (Cardinal.ord_aleph 1) ▸ Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)

private lemma zero_lt_omega_one : (0 : Ordinal.{u}) < ω_ 1 := isSuccLimit_omega_one.bot_lt

private lemma nonempty_omegaOne : Nonempty (Set.Iio (Ordinal.omega 1 : Ordinal.{u})) :=
  ⟨⟨0, zero_lt_omega_one⟩⟩

private noncomputable def succOmegaOne (α : Set.Iio (Ordinal.omega 1 : Ordinal.{u})) :
    Set.Iio (Ordinal.omega 1 : Ordinal.{u}) :=
  ⟨_root_.Order.succ α.1, isSuccLimit_omega_one.succ_lt α.2⟩

private lemma lt_succOmegaOne (α : Set.Iio (Ordinal.omega 1 : Ordinal.{u})) :
    α < succOmegaOne α :=
  Subtype.mk_lt_mk.mpr (_root_.Order.lt_succ α.1)

private lemma noMaxOrder_omegaOne : NoMaxOrder (Set.Iio (Ordinal.omega 1 : Ordinal.{u})) :=
  ⟨fun α ↦ ⟨succOmegaOne α, lt_succOmegaOne α⟩⟩

private lemma countable_Iio_omegaOne (α : Set.Iio (Ordinal.omega 1 : Ordinal.{u})) :
    (Set.Iio α : Set (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))).Countable := by
  have hle : α.1.card ≤ ℵ₀ := Cardinal.lt_aleph_one_iff.mp <|
    Cardinal.lt_ord.mp ((Cardinal.ord_aleph 1).symm ▸ α.2)
  have hinj : Function.Injective (fun x : Set.Iio α ↦ (⟨x.1.1, x.2⟩ : Set.Iio α.1)) :=
    fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : Set.Iio α.1 → Ordinal.{u}) h))
  refine Cardinal.le_aleph0_iff_set_countable.mp ?_
  calc #(Set.Iio α) ≤ #(Set.Iio α.1) := Cardinal.mk_le_of_injective hinj
    _ = Cardinal.lift.{u + 1} α.1.card := Ordinal.cardinalMk_Iio α.1
    _ ≤ Cardinal.lift.{u + 1} ℵ₀ := Cardinal.lift_le.mpr hle
    _ = ℵ₀ := Cardinal.lift_aleph0

private lemma exists_upperBound_countable_omegaOne
    {A : Set (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))} (hA : A.Countable) :
    ∃ γ : Set.Iio (Ordinal.omega 1 : Ordinal.{u}), ∀ α ∈ A, α ≤ γ := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨⟨0, zero_lt_omega_one⟩, fun _ h ↦ False.elim h⟩
  · obtain ⟨e, he⟩ := hA.exists_eq_range hne
    refine ⟨⟨⨆ n : ℕ, (e n).1, Ordinal.iSup_lt_omega_one fun n ↦ (e n).2⟩, fun α hα ↦ ?_⟩
    obtain ⟨n, rfl⟩ : α ∈ Set.range e := he ▸ hα
    exact Subtype.mk_le_mk.mpr (Ordinal.le_iSup (fun k ↦ (e k).1) n)

private lemma isSuccLimit_val_of_isLUB_notMem
    {t : Set (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))}
    {δ : Set.Iio (Ordinal.omega 1 : Ordinal.{u})}
    (htne : t.Nonempty) (hδ : IsLUB t δ) (hδt : δ ∉ t) :
    _root_.Order.IsSuccLimit δ.1 := by
  obtain ⟨x₀, hx₀⟩ := htne
  have hx₀_coe : x₀.1 < δ.1 :=
    Subtype.coe_lt_coe.mpr (lt_of_le_of_ne (hδ.1 hx₀) fun h ↦ hδt (h ▸ hx₀))
  refine ⟨fun hmin ↦ hx₀_coe.not_ge (hmin hx₀_coe.le), fun γ hγ ↦ ?_⟩
  have hnot_ub : ¬ (⟨γ, hγ.1.trans δ.2⟩ : Set.Iio (Ordinal.omega 1 : Ordinal.{u})) ∈
      upperBounds t := fun hub ↦ (Subtype.mk_lt_mk.mpr hγ.1).not_ge (hδ.2 hub)
  rw [mem_upperBounds] at hnot_ub; push Not at hnot_ub
  obtain ⟨x, hxt, hγx⟩ := hnot_ub
  exact hγ.2 (Subtype.mk_lt_mk.mp hγx)
    (Subtype.coe_lt_coe.mpr (lt_of_le_of_ne (hδ.1 hxt) fun h ↦ hδt (h ▸ hxt)))

private lemma lift_omega_one :
    Ordinal.lift.{v, u} (Ordinal.omega 1 : Ordinal.{u}) =
      (Ordinal.omega 1 : Ordinal.{max u v}) := by simp [Ordinal.lift_omega]

private noncomputable def liftOmegaOneOrderIso :
    Set.Iio (Ordinal.omega 1 : Ordinal.{u}) ≃o
      Set.Iio (Ordinal.omega 1 : Ordinal.{max u v}) where
  toFun α := ⟨Ordinal.lift.{v, u} α.1, lift_omega_one.{u, v} ▸ Ordinal.lift_lt.mpr α.2⟩
  invFun β :=
    have hlt : β.1 < Ordinal.lift.{v, u} (Ordinal.omega 1 : Ordinal.{u}) :=
      lift_omega_one.{u, v}.symm ▸ β.2
    have hmem : β.1 ∈ Set.range Ordinal.lift.{v, u} := Ordinal.mem_range_lift_of_le hlt.le
    ⟨Classical.choose hmem,
      Ordinal.lift_lt.{v, u}.mp (by rw [Classical.choose_spec hmem]; exact hlt)⟩
  left_inv α := Subtype.ext <| Ordinal.lift_inj.mp <| Classical.choose_spec
    (Ordinal.mem_range_lift_of_le (Ordinal.lift_lt.mpr α.2).le)
  right_inv β := by
    have hlt : β.1 < Ordinal.lift.{v, u} (Ordinal.omega 1 : Ordinal.{u}) :=
      lift_omega_one.{u, v}.symm ▸ β.2
    exact Subtype.ext (Classical.choose_spec (Ordinal.mem_range_lift_of_le hlt.le))
  map_rel_iff' := Ordinal.lift_le

private lemma exists_cofinal_strictMono_Iio_omegaOne
    {lam : Set.Iio (Ordinal.omega 1 : Ordinal.{u})} (hlim : _root_.Order.IsSuccLimit lam.1) :
    ∃ seq : ℕ → Set.Iio lam, StrictMono seq ∧ ∀ η : Set.Iio lam, ∃ n : ℕ, η < seq n := by
  have hne : (Set.Iio lam : Set (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))).Nonempty :=
    ⟨⟨0, zero_lt_omega_one⟩,
      show (⟨0, zero_lt_omega_one⟩ : Set.Iio (Ordinal.omega 1 : Ordinal.{u})) < lam from
        Subtype.mk_lt_mk.mpr hlim.bot_lt⟩
  obtain ⟨e, he⟩ := (countable_Iio_omegaOne lam).exists_eq_range hne
  have he_lt : ∀ n : ℕ, e n < lam := fun n ↦ show e n ∈ Set.Iio lam from he.symm ▸ ⟨n, rfl⟩
  let step : Set.Iio lam → Set.Iio lam := fun x ↦
    ⟨succOmegaOne x.1, show succOmegaOne x.1 < lam from
      Subtype.mk_lt_mk.mpr (hlim.succ_lt (Subtype.coe_lt_coe.mpr x.2))⟩
  have hstep_gt : ∀ x : Set.Iio lam, x < step x := fun x ↦
    Subtype.mk_lt_mk.mpr (lt_succOmegaOne x.1)
  let seq : ℕ → Set.Iio lam :=
    Nat.rec ⟨e 0, he_lt 0⟩ fun n cur ↦ step (max cur ⟨e (n + 1), he_lt (n + 1)⟩)
  have hstrict : StrictMono seq :=
    strictMono_nat_of_lt_succ fun n ↦ lt_of_le_of_lt (le_max_left _ _) (hstep_gt _)
  refine ⟨seq, hstrict, fun η ↦ ?_⟩
  obtain ⟨n, hn⟩ : η.1 ∈ Set.range e := he ▸ η.2
  cases n with
  | zero => exact ⟨1, (Subtype.ext hn.symm : η = seq 0) ▸ hstrict Nat.zero_lt_one⟩
  | succ m => exact ⟨m + 1, lt_of_le_of_lt
      (le_trans (Subtype.mk_le_mk.mpr (le_of_eq hn.symm)) (le_max_right _ _)) (hstep_gt _)⟩

private lemma isClub_closedUnder_omegaOne
    (f : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → Set.Iio (Ordinal.omega 1 : Ordinal.{u})) :
    IsClub {δ : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) |
      _root_.Order.IsSuccLimit δ.1 ∧ ∀ α < δ, f α < δ} := by
  let Ω₁ := Set.Iio (Ordinal.omega 1 : Ordinal.{u})
  refine ⟨dirSupClosed_iff_of_linearOrder.mpr fun t ht htne δ hδ ↦ ?_, fun α₀ ↦ ?_⟩
  · by_cases hδt : δ ∈ t
    · exact ht hδt
    · refine ⟨isSuccLimit_val_of_isLUB_notMem htne hδ hδt, fun α hαδ ↦ ?_⟩
      obtain ⟨x, hxt, hαx⟩ : ∃ x ∈ t, α < x := by
        by_contra! hall; exact hαδ.not_ge (hδ.2 hall)
      exact lt_of_lt_of_le ((ht hxt).2 α hαx) (hδ.1 hxt)
  · have hstep_ex : ∀ γ : Ω₁, ∃ γ' : Ω₁, γ < γ' ∧ ∀ α ≤ γ, f α < γ' := fun γ ↦ by
      have hIic : (Set.Iic γ : Set Ω₁).Countable :=
        (show (Set.Iic γ : Set Ω₁) = insert γ (Set.Iio γ) by ext; simp [le_iff_eq_or_lt]) ▸
          (countable_Iio_omegaOne γ).insert γ
      obtain ⟨u, hu⟩ := exists_upperBound_countable_omegaOne (hIic.image f)
      exact ⟨succOmegaOne (max γ u), lt_of_le_of_lt (le_max_left γ u) (lt_succOmegaOne _),
        fun α hαγ ↦ lt_of_le_of_lt
          ((hu _ (Set.mem_image_of_mem f hαγ)).trans (le_max_right γ u)) (lt_succOmegaOne _)⟩
    choose step hstep_gt hstep_bound using hstep_ex
    let g : ℕ → Ω₁ := Nat.rec α₀ fun _ cur ↦ step cur
    have hg_strict : StrictMono g := strictMono_nat_of_lt_succ fun n ↦ hstep_gt (g n)
    let δ : Ω₁ := ⟨⨆ n : ℕ, (g n).1, Ordinal.iSup_lt_omega_one fun n ↦ (g n).2⟩
    have hg_le : ∀ n : ℕ, g n ≤ δ := fun n ↦
      Subtype.mk_le_mk.mpr (Ordinal.le_iSup (fun k ↦ (g k).1) n)
    have hδ_lub : IsLUB (Set.range g) δ :=
      ⟨by rintro _ ⟨n, rfl⟩; exact hg_le n,
       fun u hu ↦ Subtype.mk_le_mk.mpr (Ordinal.iSup_le fun n ↦ hu (Set.mem_range_self n))⟩
    have hδ_notMem : δ ∉ Set.range g := by
      rintro ⟨n, hn⟩; exact (hg_strict (Nat.lt_succ_self n)).not_ge (hn.symm ▸ hg_le (n + 1))
    refine ⟨δ, ⟨isSuccLimit_val_of_isLUB_notMem (Set.range_nonempty g) hδ_lub hδ_notMem,
      fun α hαδ ↦ ?_⟩, hg_le 0⟩
    obtain ⟨n, hn⟩ : ∃ n : ℕ, α < g n := by
      by_contra! hall; exact hαδ.not_ge (hδ_lub.2 (by rintro _ ⟨n, rfl⟩; exact hall n))
    exact lt_of_lt_of_le (hstep_bound (g n) α hn.le) (hg_le (n + 1))

end OmegaOneHelpers

section ClubShoot

variable {Ω : Type u} [LinearOrder Ω]

/-- A condition in the **Baumgartner–Harrington–Kleinberg club-shooting forcing** $\mathbb{P}_S$
for a subset `S : Set Ω` of a linear order `Ω`: a subset `carrier ⊆ S` closed under existing
nonempty directed suprema (`DirSupClosed`) that is either empty or possesses a greatest element in
`Ω`. -/
structure ClubShootCond (S : Set Ω) where
  /-- Underlying subset of `Ω`. -/
  carrier : Set Ω
  /-- Every element of `carrier` belongs to `S`. -/
  subset_target : carrier ⊆ S
  /-- `carrier` is closed under existing nonempty directed suprema in `Ω`. -/
  dirSupClosed : DirSupClosed carrier
  /-- If `carrier` is nonempty, it has a greatest element in `Ω`. -/
  exists_greatest : carrier.Nonempty → ∃ m, IsGreatest carrier m

namespace ClubShootCond

variable {S : Set Ω}

/-- `SetLike` instance identifying each condition `p : ClubShootCond S` with its underlying subset
`p.carrier : Set Ω`. -/
instance instSetLike : SetLike (ClubShootCond S) Ω where
  coe := carrier
  coe_injective a b h := by cases a; cases b; congr

/-- Coercion to `Set Ω` agrees with the `carrier` field. -/
@[simp, grind =]
theorem carrier_eq_coe (p : ClubShootCond S) : p.carrier = (p : Set Ω) := rfl

/-- Underlying set of a `ClubShootCond.mk` condition. -/
@[simp, norm_cast, grind =]
theorem coe_mk (s : Set Ω) (hs : s ⊆ S) (hclosed : DirSupClosed s)
    (hmax : s.Nonempty → ∃ m, IsGreatest s m) :
    ((⟨s, hs, hclosed, hmax⟩ : ClubShootCond S) : Set Ω) = s := rfl

/-- Membership characterization for `ClubShootCond.mk`. -/
@[simp, grind =]
theorem mem_mk {s : Set Ω} {hs : s ⊆ S} {hclosed : DirSupClosed s}
    {hmax : s.Nonempty → ∃ m, IsGreatest s m} {x : Ω} :
    x ∈ (⟨s, hs, hclosed, hmax⟩ : ClubShootCond S) ↔ x ∈ s := Iff.rfl

/-- Two club-shooting conditions are equal if and only if they have the same elements. -/
@[ext]
theorem ext {p q : ClubShootCond S} (h : ∀ x, x ∈ p ↔ x ∈ q) : p = q := SetLike.ext h

/-- Every element of a club-shooting condition `p : ClubShootCond S` lies in `S`. -/
theorem coe_subset (p : ClubShootCond S) : (p : Set Ω) ⊆ S := p.subset_target

/-- Every club-shooting condition `p : ClubShootCond S` on a nonempty linear order is bounded above
in `Ω`. -/
theorem bddAbove [Nonempty Ω] (p : ClubShootCond S) : BddAbove (p : Set Ω) := by
  rcases (p : Set Ω).eq_empty_or_nonempty with h | h
  · exact h ▸ bddAbove_empty
  · exact let ⟨m, hm⟩ := p.exists_greatest h; ⟨m, hm.2⟩

/-- On a nonempty well-founded linear order `[WellFoundedLT Ω]`, a `DirSupClosed` subset
`s : Set Ω` is either empty or has a greatest element iff `s` is bounded above. -/
theorem exists_greatest_iff_bddAbove_of_dirSupClosed [Nonempty Ω] [WellFoundedLT Ω] {s : Set Ω}
    (hclosed : DirSupClosed s) :
    (s.Nonempty → ∃ m, IsGreatest s m) ↔ BddAbove s := by
  refine ⟨fun h ↦ ?_, fun hbdd hne ↦ ?_⟩
  · rcases s.eq_empty_or_nonempty with rfl | hne
    · exact bddAbove_empty
    · exact let ⟨m, hm⟩ := h hne; ⟨m, hm.2⟩
  · obtain ⟨m, hm_ub, hm_min⟩ := wellFounded_lt.has_min (upperBounds s) hbdd
    have hmLUB : IsLUB s m := ⟨hm_ub, fun u hu ↦ not_lt.mp (hm_min u hu)⟩
    exact ⟨m, hclosed Subset.rfl hne (.of_linearOrder s) hmLUB, hm_ub⟩

/-- Construct a `ClubShootCond S` on a well-founded linear order `[WellFoundedLT Ω]` from a
`DirSupClosed` bounded-above subset `s ⊆ S`. -/
@[expose]
def ofBddAbove [WellFoundedLT Ω] {s : Set Ω} (hs : s ⊆ S) (hclosed : DirSupClosed s)
    (hbdd : BddAbove s) : ClubShootCond S :=
  ⟨s, hs, hclosed,
    let _ : Nonempty Ω := ⟨hbdd.some⟩
    (exists_greatest_iff_bddAbove_of_dirSupClosed hclosed).mpr hbdd⟩

/-- Underlying set of `ClubShootCond.ofBddAbove`. -/
@[simp, norm_cast, grind =]
theorem coe_ofBddAbove [WellFoundedLT Ω] {s : Set Ω} (hs : s ⊆ S) (hclosed : DirSupClosed s)
    (hbdd : BddAbove s) :
    ((ofBddAbove hs hclosed hbdd : ClubShootCond S) : Set Ω) = s := rfl

/-- Every club-shooting condition over `ω₁ = Set.Iio (Ordinal.omega 1 : Ordinal.{u})` is a
countable subset of `ω₁`. -/
theorem countable_of_omegaOne {S : Set (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))}
    (p : ClubShootCond S) :
    (p : Set (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))).Countable := by
  rcases (p : Set (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))).eq_empty_or_nonempty with h | hne
  · exact h ▸ Set.countable_empty
  · obtain ⟨m, hm⟩ := p.exists_greatest hne
    have hIic : (Set.Iic m : Set (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))).Countable := by
      have heq : (Set.Iic m : Set (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))) =
          insert m (Set.Iio m) := by ext x; simp [le_iff_eq_or_lt]
      exact heq ▸ (countable_Iio_omegaOne m).insert m
    exact hIic.mono fun _ hx ↦ hm.2 hx

/-- End-extension partial order on `ClubShootCond S`: `q ≤ p` iff `(p : Set Ω) ⊆ (q : Set Ω)` and
every new element `x ∈ q \ p` satisfies `y < x` for all `y ∈ p`. -/
instance instPartialOrder : PartialOrder (ClubShootCond S) where
  le q p := (p : Set Ω) ⊆ (q : Set Ω) ∧ ∀ x ∈ q, x ∉ p → ∀ y ∈ p, y < x
  le_refl _ := ⟨Subset.rfl, fun _ _ hnot ↦ (hnot ‹_›).elim⟩
  le_trans _ q _ hrq hqp :=
    ⟨hqp.1.trans hrq.1, fun x hxr hxnp y hyp ↦ by
      by_cases hxq : x ∈ q
      · exact hqp.2 x hxq hxnp y hyp
      · exact hrq.2 x hxr hxq y (hqp.1 hyp)⟩
  le_antisymm _ _ hqp hpq := SetLike.ext' (Subset.antisymm hpq.1 hqp.1)

/-- Characterization of the end-extension partial order `q ≤ p` on `ClubShootCond S`. -/
theorem le_iff {q p : ClubShootCond S} :
    q ≤ p ↔ (p : Set Ω) ⊆ (q : Set Ω) ∧ ∀ x ∈ q, x ∉ p → ∀ y ∈ p, y < x := Iff.rfl

/-- Greatest element `⊤` of `ClubShootCond S`, given by the empty subset `∅`. -/
instance instOrderTop : OrderTop (ClubShootCond S) where
  top := ⟨∅, Set.empty_subset S, DirSupClosed.empty, fun h ↦ absurd h Set.not_nonempty_empty⟩
  le_top _ := ⟨Set.empty_subset _, fun _ _ _ _ hy ↦ False.elim hy⟩

/-- The underlying set of the top condition `⊤ : ClubShootCond S` is empty. -/
@[simp, norm_cast]
theorem coe_top : ((⊤ : ClubShootCond S) : Set Ω) = ∅ := rfl

/-- No element belongs to the top condition `⊤ : ClubShootCond S`. -/
@[simp]
theorem notMem_top {x : Ω} : x ∉ (⊤ : ClubShootCond S) := id

/-- If `S` is nonempty, `ClubShootCond S` is nontrivial. -/
theorem nontrivial_of_nonempty (hS : S.Nonempty) : Nontrivial (ClubShootCond S) := by
  obtain ⟨s, hs⟩ := hS
  have hclosed : DirSupClosed ({s} : Set Ω) :=
    dirSupClosed_iff_of_linearOrder.mpr fun d hd hdne _ ha ↦
      (ha.unique ((Set.Nonempty.subset_singleton_iff hdne).mp hd ▸ isLUB_singleton)).symm ▸
        Set.mem_singleton s
  let p : ClubShootCond S :=
    ⟨{s}, Set.singleton_subset_iff.mpr hs, hclosed, fun _ ↦ ⟨s, isGreatest_singleton⟩⟩
  refine ⟨p, ⊤, fun h ↦ ?_⟩
  have hmem : s ∈ p := Set.mem_singleton s
  exact notMem_top (h ▸ hmem)

/-- Sharpness witness: for `S = ∅`, `ClubShootCond ∅` is a subsingleton (only `⊤`). -/
theorem subsingleton_empty : Subsingleton (ClubShootCond (∅ : Set Ω)) :=
  ⟨fun p q ↦ ClubShootCond.ext fun _ ↦
    ⟨fun hx ↦ False.elim (p.subset_target hx), fun hx ↦ False.elim (q.subset_target hx)⟩⟩

/-- One-point extension of `p : ClubShootCond S` by an element `a ∈ S` strictly above all
elements of `p`: `insert a (p : Set Ω)` forms a valid condition `q ≤ p`. -/
theorem exists_le_with_point (p : ClubShootCond S) {a : Ω}
    (haS : a ∈ S) (ha : ∀ y ∈ p, y < a) :
    ∃ q ≤ p, (q : Set Ω) = insert a (p : Set Ω) := by
  have hclosed : DirSupClosed (insert a (p : Set Ω)) :=
    dirSupClosed_iff_of_linearOrder.mpr fun d hd hdne b hb ↦ by
      by_cases had : a ∈ d
      · have hmax : IsGreatest d a := ⟨had, fun x hx ↦
          (hd hx).elim (fun h ↦ h ▸ le_rfl) fun hxp ↦ (ha x hxp).le⟩
        exact (hb.unique hmax.isLUB) ▸ Set.mem_insert a (p : Set Ω)
      · have hdp : d ⊆ (p : Set Ω) := fun x hx ↦ (hd hx).resolve_left (fun h ↦ had (h ▸ hx))
        exact Set.mem_insert_of_mem a (p.dirSupClosed hdp hdne (.of_linearOrder d) hb)
  let q : ClubShootCond S := ⟨insert a (p : Set Ω), Set.insert_subset haS p.subset_target,
    hclosed, fun _ ↦ ⟨a, Set.mem_insert a _, fun x hx ↦
      hx.elim (fun h ↦ h ▸ le_rfl) fun hxp ↦ (ha x hxp).le⟩⟩
  refine ⟨q, ⟨Set.subset_insert a _, fun x hxq hxnp y hyp ↦ ?_⟩, rfl⟩
  exact (hxq.elim (fun h ↦ h ▸ ha y hyp) fun hxp ↦ absurd hxp hxnp)

/-- The set `{p : ClubShootCond S | ∃ b ∈ p, a ≤ b}` of conditions reaching at least `a` is
downward closed in `ClubShootCond S`. -/
theorem isLowerSet_exists_ge (a : Ω) :
    IsLowerSet {p : ClubShootCond S | ∃ b ∈ p, a ≤ b} :=
  fun _ _ hqp ⟨b, hbp, hab⟩ ↦ ⟨b, hqp.1 hbp, hab⟩

/-- If `S` is cofinal in `Ω`, then `{p : ClubShootCond S | ∃ b ∈ p, a ≤ b}` is dense in
`ClubShootCond S` for every `a : Ω`. -/
theorem isDense_exists_ge (hS : IsCofinal S) (a : Ω) :
    _root_.Forcing.IsDense {p : ClubShootCond S | ∃ b ∈ p, a ≤ b} := by
  intro p
  by_cases hreach : ∃ b ∈ p, a ≤ b
  · exact ⟨p, le_rfl, hreach⟩
  · push Not at hreach
    obtain ⟨b, hbS, hab⟩ := hS a
    obtain ⟨q, hqp, hq_eq⟩ := exists_le_with_point p hbS fun y hyp ↦ (hreach y hyp).trans_le hab
    exact ⟨q, hqp, b, SetLike.mem_coe.mp (hq_eq ▸ Set.mem_insert b _), hab⟩

/-- If `Ω` has no greatest element and `S` is cofinal in `Ω`, then
`{p : ClubShootCond S | ∃ b ∈ p, a < b}` is dense in `ClubShootCond S` for every `a : Ω`. -/
theorem isDense_exists_gt [NoMaxOrder Ω] (hS : IsCofinal S) (a : Ω) :
    _root_.Forcing.IsDense {p : ClubShootCond S | ∃ b ∈ p, a < b} := by
  intro p
  obtain ⟨a', ha'⟩ := exists_gt a
  obtain ⟨q, hqp, b, hbq, ha'b⟩ := isDense_exists_ge hS a' p
  exact ⟨q, hqp, b, hbq, ha'.trans_le ha'b⟩

/-- Over `ω₁ = Set.Iio (Ordinal.omega 1 : Ordinal.{u})`, if `S` is cofinal, then
`{p : ClubShootCond S | ∃ b ∈ p, a < b}` is dense in `ClubShootCond S` for every `a`. -/
theorem isDense_exists_gt_omegaOne {S : Set (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))}
    (hS : IsCofinal S) (a : Set.Iio (Ordinal.omega 1 : Ordinal.{u})) :
    _root_.Forcing.IsDense {p : ClubShootCond S | ∃ b ∈ p, a < b} :=
  let _ : NoMaxOrder (Set.Iio (Ordinal.omega 1 : Ordinal.{u})) := noMaxOrder_omegaOne
  isDense_exists_gt hS a

/-- If `Ω` is nonempty without a greatest element and `S` is cofinal in `Ω`, then `ClubShootCond S`
is splitting (atomless). -/
theorem isSplitting_of_isCofinal [Nonempty Ω] [NoMaxOrder Ω] (hS : IsCofinal S) :
    _root_.Forcing.IsSplitting (ClubShootCond S) := by
  refine ⟨fun p ↦ ?_⟩
  obtain ⟨m, hm⟩ : ∃ m : Ω, ∀ y ∈ p, y ≤ m := by
    rcases (p : Set Ω).eq_empty_or_nonempty with h | hne
    · obtain ⟨y₀⟩ := ‹Nonempty Ω›
      exact ⟨y₀, fun y hy ↦ by
        have hy' : y ∈ (p : Set Ω) := hy
        rw [h] at hy'
        exact False.elim hy'⟩
    · obtain ⟨m, _, hm_ub⟩ := p.exists_greatest hne
      exact ⟨m, fun y hy ↦ hm_ub hy⟩
  obtain ⟨u, hmu⟩ := exists_gt m
  obtain ⟨a, haS, hua⟩ := hS u
  have ha_gt : ∀ y ∈ p, y < a := fun y hy ↦ (hm y hy).trans_lt (hmu.trans_le hua)
  obtain ⟨v, hav⟩ := exists_gt a
  obtain ⟨b, hbS, hvb⟩ := hS v
  have hab : a < b := hav.trans_le hvb
  obtain ⟨q₁, hq₁p, hq₁_eq⟩ := exists_le_with_point p haS ha_gt
  obtain ⟨q₂, hq₂p, hq₂_eq⟩ :=
    exists_le_with_point p hbS fun y hy ↦ (ha_gt y hy).trans hab
  refine ⟨q₁, q₂, hq₁p, hq₂p, ?_⟩
  rintro ⟨r, hrq₁, hrq₂⟩
  have ha_nq₂ : a ∉ q₂ := by
    change a ∉ (q₂ : Set Ω)
    rw [hq₂_eq, Set.mem_insert_iff]
    rintro (rfl | hap)
    · exact hab.false
    · exact (ha_gt a hap).false
  exact hab.not_gt
    (hrq₂.2 a (hrq₁.1 (SetLike.mem_coe.mp (hq₁_eq ▸ Set.mem_insert a _)))
      ha_nq₂ b (SetLike.mem_coe.mp (hq₂_eq ▸ Set.mem_insert b _)))

/-- Over `ω₁ = Set.Iio (Ordinal.omega 1 : Ordinal.{u})`, if `S` is cofinal, then `ClubShootCond S`
is splitting (atomless). -/
theorem isSplitting_of_isCofinal_omegaOne {S : Set (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))}
    (hS : IsCofinal S) :
    _root_.Forcing.IsSplitting (ClubShootCond S) :=
  let _ : Nonempty (Set.Iio (Ordinal.omega 1 : Ordinal.{u})) := nonempty_omegaOne
  let _ : NoMaxOrder (Set.Iio (Ordinal.omega 1 : Ordinal.{u})) := noMaxOrder_omegaOne
  isSplitting_of_isCofinal hS

/-- The generic club $C_G = \bigcup \{p \mid p \in G\} \subseteq \Omega$ extracted from a filter
`G : Order.PFilter (ClubShootCond S)`. -/
@[expose]
def genericClub (G : _root_.Order.PFilter (ClubShootCond S)) : Set Ω :=
  {x : Ω | ∃ p ∈ G, x ∈ p}

/-- Membership characterization for `PaperLib.Forcing.ClubShootCond.genericClub`. -/
@[grind =]
theorem mem_genericClub_iff {G : _root_.Order.PFilter (ClubShootCond S)} {x : Ω} :
    x ∈ genericClub G ↔ ∃ p ∈ G, x ∈ p := Iff.rfl

/-- The generic club `genericClub G` is contained in `S`. -/
theorem genericClub_subset (G : _root_.Order.PFilter (ClubShootCond S)) :
    genericClub G ⊆ S :=
  fun _ ⟨p, _, hxp⟩ ↦ p.subset_target hxp

/-- If `genericClub G` is cofinal in `Ω`, then it is closed under existing nonempty directed
suprema in `Ω`. -/
theorem dirSupClosed_genericClub_of_isCofinal (G : _root_.Order.PFilter (ClubShootCond S))
    (hCof : IsCofinal (genericClub G)) :
    DirSupClosed (genericClub G) := by
  refine dirSupClosed_iff_of_linearOrder.mpr fun A hA hAne y hy ↦ ?_
  obtain ⟨z, ⟨p, hpG, hzp⟩, hyz⟩ := hCof y
  have hAp : A ⊆ (p : Set Ω) := fun a haA ↦ by
    obtain ⟨q, hqG, haq⟩ := hA haA
    obtain ⟨r, -, hrp, hrq⟩ := G.directed p hpG q hqG
    by_contra hap
    exact (hrp.2 a (hrq.1 haq) hap z hzp).not_ge ((hy.1 haA).trans hyz)
  exact ⟨p, hpG, p.dirSupClosed hAp hAne (.of_linearOrder A) hy⟩

/-- If a filter `G : Order.PFilter (ClubShootCond S)` meets `{p | ∃ b ∈ p, a ≤ b}` for every
`a : Ω`, then `genericClub G` is a club subset of `Ω`. -/
theorem isClub_genericClub (G : _root_.Order.PFilter (ClubShootCond S))
    (hMeet : ∀ a : Ω, ∃ p ∈ G, ∃ b ∈ p, a ≤ b) :
    IsClub (genericClub G) :=
  have hCof : IsCofinal (genericClub G) := fun a ↦
    let ⟨p, hpG, b, hbp, hab⟩ := hMeet a
    ⟨b, ⟨p, hpG, hbp⟩, hab⟩
  ⟨dirSupClosed_genericClub_of_isCofinal G hCof, hCof⟩

/-- Canonical forcing `ω₁`-club name on `ClubShootCond S` (for `S ⊆ ω₁`), collecting conditions
containing the corresponding ordinal `α` under universe lifting. -/
@[expose]
noncomputable def genericClubName
    (S : Set (Set.Iio (Ordinal.omega 1 : Ordinal.{u})))
    (α : Set.Iio (Ordinal.omega 1 : Ordinal.{u + 1})) :
    Set (ClubShootCond S) :=
  {p : ClubShootCond S | ∃ x ∈ p, Ordinal.lift.{u + 1, u} x.1 = α.1}

/-- Membership characterization for `PaperLib.Forcing.ClubShootCond.genericClubName`. -/
@[grind =]
theorem mem_genericClubName_iff
    {S : Set (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))}
    {α : Set.Iio (Ordinal.omega 1 : Ordinal.{u + 1})} {p : ClubShootCond S} :
    p ∈ genericClubName S α ↔ ∃ x ∈ p, Ordinal.lift.{u + 1, u} x.1 = α.1 := Iff.rfl

private lemma mem_genericClubName_iff_symm
    {S : Set (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))}
    {α : Set.Iio (Ordinal.omega 1 : Ordinal.{u + 1})} {p : ClubShootCond S} :
    p ∈ genericClubName S α ↔ liftOmegaOneOrderIso.{u, u + 1}.symm α ∈ p := by
  constructor
  · rintro ⟨x, hxp, hxα⟩
    have hex : liftOmegaOneOrderIso.{u, u + 1} x = α := Subtype.ext hxα
    rw [← hex, liftOmegaOneOrderIso.symm_apply_apply]
    exact hxp
  · intro hmem
    exact ⟨_, hmem, congrArg Subtype.val (liftOmegaOneOrderIso.{u, u + 1}.apply_symm_apply α)⟩

/-- For any cofinal `S ⊆ ω₁`, `genericClubName S` is a forcing `ω₁`-club name on
`ClubShootCond S`. -/
theorem isForcingClubName_genericClubName
    {S : Set (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))} (hS : IsCofinal S) :
    _root_.Forcing.IsForcingClubName (genericClubName S) := by
  let e := liftOmegaOneOrderIso.{u, u + 1}
  refine isForcingClubName_iff.mpr ⟨?_, ?_, ?_⟩
  · intro α p q hqp hp
    rw [mem_genericClubName_iff_symm] at hp ⊢
    exact hqp.1 hp
  · intro α p
    obtain ⟨q, hqp, x, hxq, hle⟩ := isDense_exists_ge hS (e.symm α) p
    refine ⟨q, hqp, Set.mem_iUnion₂.mpr ⟨e x, ?_, ?_⟩⟩
    · simpa using e.le_iff_le.mpr hle
    · rw [mem_genericClubName_iff_symm, e.symm_apply_apply]
      exact hxq
  · intro α hlim p hdense q hqp
    let α₀ := e.symm α
    have hα₀_bot : (⟨0, zero_lt_omega_one⟩ : Set.Iio (Ordinal.omega 1 : Ordinal.{u})) < α₀ := by
      have he0 : e ⟨0, zero_lt_omega_one⟩ = ⟨0, zero_lt_omega_one⟩ :=
        Subtype.ext (by simp [e, liftOmegaOneOrderIso])
      exact e.lt_iff_lt.mp (by
        rw [he0, e.apply_symm_apply]
        exact Subtype.mk_lt_mk.mpr hlim.bot_lt)
    have hα₀_succ : ∀ x < α₀, succOmegaOne x < α₀ := fun x hx ↦ by
      have hx' : e x < α := (e.apply_symm_apply α) ▸ e.lt_iff_lt.mpr hx
      have hsucc_eq : e (succOmegaOne x) = succOmegaOne (e x) := by
        ext
        simp [e, liftOmegaOneOrderIso, succOmegaOne, _root_.Order.succ_eq_add_one]
      exact e.lt_iff_lt.mp (by
        rw [hsucc_eq, e.apply_symm_apply]
        exact Subtype.mk_lt_mk.mpr (hlim.succ_lt (Subtype.coe_lt_coe.mpr hx')))
    by_cases hlt_all : ∀ y ∈ q, y < α₀
    · exfalso
      obtain ⟨s, hsS, hs_gt⟩ := hS (succOmegaOne α₀)
      have hα₀_lt_s : α₀ < s := (lt_succOmegaOne α₀).trans_le hs_gt
      obtain ⟨q', hq'q, hq'_eq⟩ :=
        exists_le_with_point q hsS fun y hy ↦ (hlt_all y hy).trans hα₀_lt_s
      obtain ⟨β₀, hβ₀_gt, hβ₀_lt⟩ : ∃ β₀ < α₀, ∀ y ∈ q, y < β₀ := by
        rcases (q : Set (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))).eq_empty_or_nonempty with
            hq_emp | hq_ne
        · exact ⟨⟨0, zero_lt_omega_one⟩, hα₀_bot, fun y hy ↦ by
            change y ∈ (q : Set _) at hy
            rw [hq_emp] at hy
            exact False.elim hy⟩
        · obtain ⟨m, hm_mem, hm_ub⟩ := q.exists_greatest hq_ne
          exact ⟨succOmegaOne m, hα₀_succ m (hlt_all m hm_mem),
            fun y hy ↦ (hm_ub hy).trans_lt (lt_succOmegaOne m)⟩
      have hβ_lt : e β₀ < α := (e.apply_symm_apply α) ▸ e.lt_iff_lt.mpr hβ₀_gt
      obtain ⟨r, hrq', hr_mem⟩ := hdense (e β₀) hβ_lt q' (hq'q.trans hqp)
      obtain ⟨γ, ⟨hβγ, hγα⟩, hrγ⟩ := Set.mem_iUnion₂.mp hr_mem
      rw [mem_genericClubName_iff_symm] at hrγ
      have hγ₀_ge : β₀ ≤ e.symm γ := by
        simpa [e.symm_apply_apply] using e.symm.le_iff_le.mpr hβγ
      have hγ₀_lt : e.symm γ < α₀ := e.symm.lt_iff_lt.mpr hγα
      have hγ₀_nq' : e.symm γ ∉ q' := by
        change e.symm γ ∉ (q' : Set _)
        rw [hq'_eq, Set.mem_insert_iff]
        rintro (heq | hq_mem)
        · exact hα₀_lt_s.not_gt (heq ▸ hγ₀_lt)
        · exact (hβ₀_lt _ hq_mem).not_ge hγ₀_ge
      exact (hγ₀_lt.trans hα₀_lt_s).not_gt
        (hrq'.2 (e.symm γ) hrγ hγ₀_nq' s (SetLike.mem_coe.mp (hq'_eq ▸ Set.mem_insert s _)))
    · push Not at hlt_all
      obtain ⟨b, hbq, hα₀b⟩ := hlt_all
      have hmem_of_lt : ∀ β₀ < α₀, ∃ γ₀ ∈ q, β₀ ≤ γ₀ ∧ γ₀ < α₀ := fun β₀ hβ₀ ↦ by
        have hβ_lt : e β₀ < α := (e.apply_symm_apply α) ▸ e.lt_iff_lt.mpr hβ₀
        obtain ⟨r, hrq, hr_mem⟩ := hdense (e β₀) hβ_lt q hqp
        obtain ⟨γ, ⟨hβγ, hγα⟩, hrγ⟩ := Set.mem_iUnion₂.mp hr_mem
        rw [mem_genericClubName_iff_symm] at hrγ
        have hγ₀_lt : e.symm γ < α₀ := e.symm.lt_iff_lt.mpr hγα
        have hγ₀_mem : e.symm γ ∈ q := by
          by_contra hnot
          exact hα₀b.not_gt ((hrq.2 (e.symm γ) hrγ hnot b hbq).trans hγ₀_lt)
        exact ⟨e.symm γ, hγ₀_mem, by simpa [e.symm_apply_apply] using e.symm.le_iff_le.mpr hβγ,
          hγ₀_lt⟩
      let A : Set (Set.Iio (Ordinal.omega 1 : Ordinal.{u})) := {y ∈ q | y < α₀}
      obtain ⟨γ₀, hγ₀_mem, _, hγ₀_lt⟩ := hmem_of_lt ⟨0, zero_lt_omega_one⟩ hα₀_bot
      have hAne : A.Nonempty := ⟨γ₀, hγ₀_mem, hγ₀_lt⟩
      have hA_lub : IsLUB A α₀ := ⟨fun _ hy ↦ hy.2.le, fun u hu ↦ by
        by_contra! hu_lt
        obtain ⟨γ₁, hγ₁_mem, hγ₁_ge, hγ₁_lt⟩ := hmem_of_lt (succOmegaOne u) (hα₀_succ u hu_lt)
        exact ((lt_succOmegaOne u).trans_le hγ₁_ge).not_ge (hu ⟨hγ₁_mem, hγ₁_lt⟩)⟩
      exact ⟨q, le_rfl, mem_genericClubName_iff_symm.mpr
        (q.dirSupClosed (show A ⊆ (q : Set _) from fun _ ⟨hy, _⟩ ↦ hy)
          hAne (.of_linearOrder A) hA_lub)⟩

/-- If `S ⊆ ω₁` is cofinal and `Sᶜ` is stationary in `ω₁`, then `ClubShootCond S` does not
preserve stationary subsets of `ω₁`. -/
theorem not_preservesStationaryOmegaOne
    {S : Set (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))}
    (hS : IsCofinal S) (hStat : IsStationary Sᶜ) :
    ¬ _root_.Forcing.PreservesStationaryOmegaOne (ClubShootCond S) := by
  intro hPres
  let e := liftOmegaOneOrderIso.{u, u + 1}
  have hStat' : IsStationary (e '' Sᶜ) := fun C hC ↦ by
    have hpre_club : IsClub (e ⁻¹' C) := by
      refine ⟨dirSupClosed_iff_of_linearOrder.mpr fun t ht htne a ha ↦ ?_, fun x ↦ ?_⟩
      · exact hC.dirSupClosed (Set.image_subset_iff.mpr ht) (htne.image e)
          (.of_linearOrder (e '' t)) (e.isLUB_image'.mpr ha)
      · obtain ⟨y, hyC, hxy⟩ := hC.isCofinal (e x)
        exact ⟨e.symm y, by simpa using hyC, by simpa using e.symm.le_iff_le.mpr hxy⟩
    obtain ⟨x, hxS, hxC⟩ := hStat hpre_club
    exact ⟨e x, Set.mem_image_of_mem e hxS, hxC⟩
  obtain ⟨q, -, α, ⟨x, hxS, rfl⟩, hq_mem⟩ :=
    hPres.preserves_stationary (e '' Sᶜ) hStat' (genericClubName S)
      (isForcingClubName_genericClubName hS) ⊤
  rw [mem_genericClubName_iff_symm, e.symm_apply_apply] at hq_mem
  exact hxS (q.subset_target hq_mem)

/-- Any descending `ℕ`-chain `f : ℕ → ClubShootCond S` whose union `⋃ n, (f n : Set Ω)` has a
least upper bound `δ ∈ S` admits a lower bound `q : ClubShootCond S` with
`(q : Set Ω) = insert δ (⋃ n, (f n : Set Ω))`. -/
theorem omegaChain_lowerBound_of_isLUB {f : ℕ → ClubShootCond S} (hf : Antitone f)
    {δ : Ω} (hδS : δ ∈ S) (hδ : IsLUB (⋃ n, (f n : Set Ω)) δ) :
    ∃ q : ClubShootCond S,
      (q : Set Ω) = insert δ (⋃ n, (f n : Set Ω)) ∧ ∀ n : ℕ, q ≤ f n := by
  let U : Set Ω := ⋃ n, (f n : Set Ω)
  have h_end : ∀ (n : ℕ) {x : Ω}, x ∈ U → x ∉ f n → ∀ y ∈ f n, y < x := by
    intro n x hxU hxn y hyn
    obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp hxU
    exact (hf (le_max_right m n)).2 x ((hf (le_max_left m n)).1 hxm) hxn y hyn
  have hclosed : DirSupClosed (insert δ U) :=
    dirSupClosed_iff_of_linearOrder.mpr fun A hA hAne a ha ↦ by
      by_cases hδA : δ ∈ A
      · have hmax : IsGreatest A δ := ⟨hδA, fun x hx ↦
          (hA hx).elim (fun h ↦ h ▸ le_rfl) fun hxU ↦ hδ.1 hxU⟩
        exact (ha.unique hmax.isLUB).symm ▸ Set.mem_insert δ U
      · have hAU : A ⊆ U := fun x hx ↦ (hA hx).resolve_left (fun h ↦ hδA (h ▸ hx))
        by_cases hbdd : ∃ n : ℕ, ∃ y ∈ f n, ∀ x ∈ A, x ≤ y
        · obtain ⟨n, y, hyn, hAy⟩ := hbdd
          have hAn : A ⊆ (f n : Set Ω) := fun x hxA ↦ by
            by_contra hxn
            exact (hAy x hxA).not_gt (h_end n (hAU hxA) hxn y hyn)
          exact Set.mem_insert_of_mem δ
            (Set.mem_iUnion.mpr ⟨n, (f n).dirSupClosed hAn hAne (.of_linearOrder A) ha⟩)
        · push Not at hbdd
          have hA_lub : IsLUB A δ := ⟨fun _ hx ↦ hδ.1 (hAU hx), fun _ hb ↦ hδ.2 fun y hyU ↦ by
            obtain ⟨n, hyn⟩ := Set.mem_iUnion.mp hyU
            obtain ⟨x, hxA, hyx⟩ := hbdd n y hyn
            exact hyx.le.trans (hb hxA)⟩
          exact (ha.unique hA_lub).symm ▸ Set.mem_insert δ U
  let q : ClubShootCond S :=
    ⟨insert δ U, Set.insert_subset hδS (Set.iUnion_subset fun n ↦ (f n).subset_target),
      hclosed, fun _ ↦ ⟨δ, Set.mem_insert δ U, fun _ hx ↦
        hx.elim (fun h ↦ h ▸ le_rfl) fun hxU ↦ hδ.1 hxU⟩⟩
  refine ⟨q, rfl, fun n ↦ ⟨(Set.subset_iUnion _ n).trans (Set.subset_insert δ U),
    fun x hxq hxn y hyn ↦ ?_⟩⟩
  rcases hxq with rfl | hxU
  · exact lt_of_le_of_ne (hδ.1 (Set.mem_iUnion.mpr ⟨n, hyn⟩)) fun h ↦ hxn (h ▸ hyn)
  · exact h_end n hxU hxn y hyn

/-- If `S ⊆ ω₁` is a club subset of `ω₁`, then `ClubShootCond S` is `ω`-closed. -/
theorem isOmegaClosed_of_isClub {S : Set (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))}
    (hS : IsClub S) :
    _root_.Forcing.IsOmegaClosed (ClubShootCond S) where
  exists_lowerBound_nat f hf := by
    let Ω₁ := Set.Iio (Ordinal.omega 1 : Ordinal.{u})
    let U : Set Ω₁ := ⋃ n : ℕ, (f n : Set Ω₁)
    rcases U.eq_empty_or_nonempty with hU_emp | hUne
    · refine ⟨⊤, fun n ↦ ?_⟩
      have hfn : (f n : Set Ω₁) = ∅ :=
        Set.subset_empty_iff.mp (hU_emp ▸ Set.subset_iUnion (fun k ↦ (f k : Set Ω₁)) n)
      exact ⟨by rw [hfn]; exact Set.empty_subset _, fun _ _ _ _ hy ↦ by
        change _ ∈ (f n : Set Ω₁) at hy
        rw [hfn] at hy
        exact False.elim hy⟩
    · obtain ⟨γ, hγ⟩ := exists_upperBound_countable_omegaOne
        (Set.countable_iUnion fun n ↦ countable_of_omegaOne (f n))
      obtain ⟨δ, hδ_ub, hδ_min⟩ := wellFounded_lt.has_min (upperBounds U) ⟨γ, hγ⟩
      have hδ_lub : IsLUB U δ := ⟨hδ_ub, fun u hu ↦ not_lt.mp (hδ_min u hu)⟩
      have hδS : δ ∈ S := hS.dirSupClosed (Set.iUnion_subset fun n ↦ (f n).subset_target)
        hUne (.of_linearOrder U) hδ_lub
      obtain ⟨q, -, hq_le⟩ := omegaChain_lowerBound_of_isLUB hf hδS hδ_lub
      exact ⟨q, hq_le⟩

private lemma isCofinal_of_isStationary {S : Set (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))}
    (hS : IsStationary S) : IsCofinal S := fun α ↦
  let ⟨β, hβS, hαβ⟩ := hS ⟨DirSupClosed.Ici α, IsCofinal.Ici α⟩
  ⟨β, hβS, hαβ⟩

/-- **Baumgartner–Harrington–Kleinberg Theorem (1976)**: for every stationary subset `S ⊆ ω₁`,
the club-shooting forcing `ClubShootCond S` is `ω`-distributive. -/
theorem isOmegaDistributive_of_isStationary
    {S : Set (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))} (hS : IsStationary S) :
    _root_.Forcing.IsOmegaDistributive (ClubShootCond S) where
  isDense_iInter_nat D hd hlow p₀ := by
    let Ω₁ := Set.Iio (Ordinal.omega 1 : Ordinal.{u})
    have hS_cof : IsCofinal S := isCofinal_of_isStationary hS
    let extDense (p : ClubShootCond S) (n : ℕ) : ClubShootCond S := Classical.choose (hd n p)
    let extAbove (p : ClubShootCond S) (α : Ω₁) : ClubShootCond S :=
      Classical.choose (isDense_exists_gt_omegaOne hS_cof α p)
    let step (B : Set (ClubShootCond S)) (ξ : Ω₁) : Set (ClubShootCond S) :=
      B ∪ (⋃ n : ℕ, (fun p ↦ extDense p n) '' B) ∪
        (⋃ α : Set.Iio ξ, (fun p ↦ extAbove p α.1) '' B)
    let M : Ω₁ → Set (ClubShootCond S) :=
      wellFounded_lt.fix fun ξ rec ↦ step (insert p₀ (⋃ η : Set.Iio ξ, rec η.1 η.2)) ξ
    have hM_eq : ∀ ξ : Ω₁, M ξ = step (insert p₀ (⋃ η : Set.Iio ξ, M η.1)) ξ :=
      fun ξ ↦ wellFounded_lt.fix_eq _ ξ
    have hM_cnt : ∀ ξ : Ω₁, (M ξ).Countable := fun ξ ↦ by
      refine wellFounded_lt.induction (C := fun x ↦ (M x).Countable) ξ fun x ih ↦ ?_
      rw [hM_eq x]
      have : Countable (Set.Iio x) := (countable_Iio_omegaOne x).to_subtype
      have hB : (insert p₀ (⋃ η : Set.Iio x, M η.1)).Countable :=
        (Set.countable_iUnion fun η : Set.Iio x ↦ ih η.1 η.2).insert p₀
      exact (hB.union (Set.countable_iUnion fun _ ↦ hB.image _)).union
        (Set.countable_iUnion fun _ ↦ hB.image _)
    have hp₀_M0 : p₀ ∈ M ⟨0, zero_lt_omega_one⟩ := by
      rw [hM_eq]; exact Or.inl (Or.inl (Set.mem_insert p₀ _))
    have hextAbove_M : ∀ {p : ClubShootCond S} {ξ α η : Ω₁},
        p ∈ M ξ → ξ < η → α < η → extAbove p α ∈ M η := by
      intro p ξ α η hp hξη hαη
      rw [hM_eq η]
      exact Or.inr (Set.mem_iUnion.mpr
        ⟨⟨α, hαη⟩, _, Set.mem_insert_of_mem p₀ (Set.mem_iUnion.mpr ⟨⟨ξ, hξη⟩, hp⟩), rfl⟩)
    have hextDense_M : ∀ {p : ClubShootCond S} {ξ η : Ω₁} (n : ℕ),
        p ∈ M ξ → ξ < η → extDense p n ∈ M η := by
      intro p ξ η n hp hξη
      rw [hM_eq η]
      exact Or.inl (Or.inr (Set.mem_iUnion.mpr
        ⟨n, _, Set.mem_insert_of_mem p₀ (Set.mem_iUnion.mpr ⟨⟨ξ, hξη⟩, hp⟩), rfl⟩))
    have hf_ex : ∀ ξ : Ω₁, ∃ γ : Ω₁, ∀ p ∈ M ξ, ∀ x ∈ p, x ≤ γ := fun ξ ↦ by
      obtain ⟨γ, hγ⟩ := exists_upperBound_countable_omegaOne
        ((hM_cnt ξ).biUnion fun p _ ↦ countable_of_omegaOne p)
      exact ⟨γ, fun p hp x hx ↦ hγ x (Set.mem_biUnion hp hx)⟩
    choose f hf using hf_ex
    obtain ⟨δ, hδS, hδ_lim, hδ_closed⟩ := hS (isClub_closedUnder_omegaOne f)
    obtain ⟨seq, _, hseq_cof⟩ := exists_cofinal_strictMono_Iio_omegaOne hδ_lim
    let ChainNode := {q : ClubShootCond S // ∃ ξ < δ, q ∈ M ξ}
    let stepChain : ℕ → ChainNode → ChainNode := fun k cur ↦
      let ξk := cur.2.choose
      let η := succOmegaOne (max ξk (seq k).1)
      have hη_lt : η < δ := Subtype.mk_lt_mk.mpr <| hδ_lim.succ_lt <|
        Subtype.coe_lt_coe.mpr (max_lt cur.2.choose_spec.1 (seq k).2)
      let p' := extAbove cur.1 (seq k).1
      have hp'_M : p' ∈ M η := hextAbove_M cur.2.choose_spec.2
        ((le_max_left _ _).trans_lt (lt_succOmegaOne _))
        ((le_max_right _ _).trans_lt (lt_succOmegaOne _))
      ⟨extDense p' k, succOmegaOne η,
        Subtype.mk_lt_mk.mpr (hδ_lim.succ_lt (Subtype.coe_lt_coe.mpr hη_lt)),
        hextDense_M k hp'_M (lt_succOmegaOne η)⟩
    let chain : ℕ → ChainNode :=
      Nat.rec ⟨p₀, ⟨0, zero_lt_omega_one⟩, Subtype.mk_lt_mk.mpr hδ_lim.bot_lt, hp₀_M0⟩ stepChain
    have hchain_anti : Antitone (fun k ↦ (chain k).1) := antitone_nat_of_succ_le fun k ↦
      (Classical.choose_spec (hd k _)).1.trans
        (Classical.choose_spec (isDense_exists_gt_omegaOne hS_cof (seq k).1 (chain k).1)).1
    have hU_lub : IsLUB (⋃ k : ℕ, ((chain k).1 : Set Ω₁)) δ := by
      refine ⟨fun x hx ↦ ?_, fun u hu ↦ ?_⟩
      · obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
        obtain ⟨ξ, hξ_lt, hpk_M⟩ := (chain k).2
        exact (hf ξ (chain k).1 hpk_M x hxk).trans (hδ_closed ξ hξ_lt).le
      · by_contra! hu_lt
        obtain ⟨k, hk⟩ := hseq_cof ⟨u, hu_lt⟩
        obtain ⟨b, hb, hkb⟩ :=
          (Classical.choose_spec (isDense_exists_gt_omegaOne hS_cof (seq k).1 (chain k).1)).2
        have hb' : b ∈ (chain (k + 1)).1 := (Classical.choose_spec (hd k _)).1.1 hb
        exact (lt_trans (Subtype.coe_lt_coe.mp hk) hkb).not_ge
          (hu (Set.mem_iUnion.mpr ⟨k + 1, hb'⟩))
    obtain ⟨q, -, hq_le⟩ := omegaChain_lowerBound_of_isLUB hchain_anti hδS hU_lub
    exact ⟨q, hq_le 0, Set.mem_iInter.mpr fun k ↦
      hlow k (hq_le (k + 1)) (Classical.choose_spec (hd k _)).2⟩

/-- Sharpness witness for Baumgartner–Harrington–Kleinberg's theorem: for the cofinal
non-stationary subset `S₀ = {α < ω₁ | ¬ Order.IsSuccLimit α}` of non-limit countable ordinals,
`ClubShootCond S₀` is **not** `ω`-distributive. -/
theorem not_isOmegaDistributive_notIsSuccLimit_omegaOne :
    ¬ _root_.Forcing.IsOmegaDistributive
      (ClubShootCond {α : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) |
        ¬ _root_.Order.IsSuccLimit α.1}) := by
  intro hDist
  let Ω₁ := Set.Iio (Ordinal.omega 1 : Ordinal.{u})
  let S₀ : Set Ω₁ := {α : Ω₁ | ¬ _root_.Order.IsSuccLimit α.1}
  let E : ℕ → Set (ClubShootCond S₀) := fun n ↦
    {p : ClubShootCond S₀ | ∃ s : Fin n → Ω₁, StrictMono s ∧ ∀ i, s i ∈ p}
  have hE_low : ∀ n : ℕ, IsLowerSet (E n) := fun n _ _ hqp ⟨s, hs, hmem⟩ ↦
    ⟨s, hs, fun i ↦ hqp.1 (hmem i)⟩
  have hE_dense : ∀ n : ℕ, _root_.Forcing.IsDense (E n) := by
    intro n
    induction n with
    | zero => exact fun p ↦ ⟨p, le_rfl, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    | succ n ih =>
      intro p
      obtain ⟨q₀, hq₀p, s₀, hs₀_mono, hs₀_mem⟩ := ih p
      obtain ⟨m, hm⟩ : ∃ m : Ω₁, ∀ y ∈ q₀, y ≤ m := by
        rcases (q₀ : Set Ω₁).eq_empty_or_nonempty with h | hne
        · exact ⟨⟨0, zero_lt_omega_one⟩, fun y hy ↦ by
            change y ∈ (q₀ : Set Ω₁) at hy
            rw [h] at hy
            exact False.elim hy⟩
        · obtain ⟨m, _, hm_ub⟩ := q₀.exists_greatest hne; exact ⟨m, fun y hy ↦ hm_ub hy⟩
      have ha_gt : ∀ y ∈ q₀, y < succOmegaOne m :=
        fun y hy ↦ (hm y hy).trans_lt (lt_succOmegaOne m)
      obtain ⟨q, hqq₀, hq_eq⟩ :=
        exists_le_with_point q₀ (_root_.Order.not_isSuccLimit_succ m.1) ha_gt
      let s : Fin (n + 1) → Ω₁ := Fin.snoc s₀ (succOmegaOne m)
      refine ⟨q, hqq₀.trans hq₀p, s, fun i j hij ↦ ?_, fun i ↦ ?_⟩
      · revert i hij
        refine Fin.lastCases ?_ (fun j' i hij ↦ ?_) j
        · intro i hij
          obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hij.ne_top
          simpa [s] using ha_gt (s₀ i') (hs₀_mem i')
        · revert hij
          refine Fin.lastCases ?_ (fun i' ↦ ?_) i
          · intro hlt; exact absurd hlt (Fin.castSucc_lt_last j').not_gt
          · intro hlt; simpa [s] using hs₀_mono (Fin.castSucc_lt_castSucc_iff.mp hlt)
      · change s i ∈ (q : Set Ω₁)
        rw [hq_eq]
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · simp [s]
        · simpa [s] using Set.mem_insert_of_mem (succOmegaOne m) (hs₀_mem i')
  obtain ⟨q, -, hq_all⟩ := (isOmegaDistributive_iff _).mp hDist E hE_dense hE_low ⊤
  have hq_inf : (q : Set Ω₁).Infinite := fun hfin ↦ by
    obtain ⟨s, hs_mono, hs_mem⟩ := Set.mem_iInter.mp hq_all (hfin.toFinset.card + 1)
    have hcard := Fintype.card_le_of_injective
      (fun i ↦ (⟨s i, hfin.mem_toFinset.mpr (hs_mem i)⟩ : hfin.toFinset))
      fun i j hij ↦ hs_mono.injective (congrArg Subtype.val hij)
    simp only [Fintype.card_fin, Fintype.card_coe] at hcard; omega
  let T : Set Ω₁ := {x : Ω₁ | x ∈ q ∧ {y : Ω₁ | y ∈ q ∧ y ≤ x}.Infinite}
  obtain ⟨δ, ⟨hδq, hδ_inf⟩, hδ_min⟩ := wellFounded_lt.has_min T <| by
    obtain ⟨s, _, hs_mem⟩ := Set.mem_iInter.mp hq_all 1
    obtain ⟨m, hm_mem, hm_ub⟩ := q.exists_greatest ⟨s 0, hs_mem 0⟩
    exact ⟨m, hm_mem, hq_inf.mono fun y hy ↦ ⟨hy, hm_ub hy⟩⟩
  let A : Set Ω₁ := {y : Ω₁ | y ∈ q ∧ y < δ}
  have hA_eq : insert δ A = {y : Ω₁ | y ∈ q ∧ y ≤ δ} := by
    ext y; simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, A, le_iff_eq_or_lt]
    exact ⟨fun h ↦ h.elim (fun heq ↦ ⟨heq ▸ hδq, Or.inl heq⟩) fun h' ↦ ⟨h'.1, Or.inr h'.2⟩,
      fun ⟨hyq, hle⟩ ↦ hle.elim Or.inl fun hlt ↦ Or.inr ⟨hyq, hlt⟩⟩
  have hA_inf : A.Infinite := fun hA_fin ↦ hδ_inf (hA_eq ▸ hA_fin.insert δ)
  obtain ⟨γ, hγ_ub, hγ_min⟩ := wellFounded_lt.has_min (upperBounds A) ⟨δ, fun _ hy ↦ hy.2.le⟩
  have hγ_lub : IsLUB A γ := ⟨hγ_ub, fun u hu ↦ not_lt.mp (hγ_min u hu)⟩
  have hγq : γ ∈ q :=
    q.dirSupClosed (show A ⊆ (q : Set Ω₁) from fun _ hx ↦ hx.1)
      hA_inf.nonempty (.of_linearOrder A) hγ_lub
  have hγ_eq_δ : γ = δ := le_antisymm (hγ_lub.2 fun _ hy ↦ hy.2.le) <| not_lt.mp fun hlt ↦
    have hsub : A ⊆ {y : Ω₁ | y ∈ q ∧ y ≤ γ} := fun _ hy ↦ ⟨hy.1, hγ_lub.1 hy⟩
    hδ_min γ ⟨hγq, hA_inf.mono hsub⟩ hlt
  exact q.subset_target hδq <|
    isSuccLimit_val_of_isLUB_notMem hA_inf.nonempty (hγ_eq_δ ▸ hγ_lub) (fun h ↦ h.2.false)

private theorem clubShootCond_isSuccLimit_omegaOne_witness :
    let S : Set (Set.Iio (Ordinal.omega 1 : Ordinal.{u})) :=
      {δ | _root_.Order.IsSuccLimit δ.1}
    IsClub S ∧ IsStationary S ∧ Nontrivial (ClubShootCond S) ∧
      _root_.Forcing.IsSplitting (ClubShootCond S) ∧
      _root_.Forcing.IsOmegaClosed (ClubShootCond S) ∧
      _root_.Forcing.IsOmegaDistributive (ClubShootCond S) := by
  let Ω₁ := Set.Iio (Ordinal.omega 1 : Ordinal.{u})
  let S : Set Ω₁ := {δ | _root_.Order.IsSuccLimit δ.1}
  have hbase := isClub_closedUnder_omegaOne (fun _ : Ω₁ ↦ ⟨0, zero_lt_omega_one⟩)
  have hS_club : IsClub S :=
    ⟨dirSupClosed_iff_of_linearOrder.mpr fun t ht htne δ hδ ↦
      (hbase.dirSupClosed (fun x hx ↦ ⟨ht hx, fun _ _ ↦ Subtype.mk_lt_mk.mpr (ht hx).bot_lt⟩)
        htne (.of_linearOrder t) hδ).1,
     fun α ↦ let ⟨δ, hδ, hαδ⟩ := hbase.isCofinal α; ⟨δ, hδ.1, hαδ⟩⟩
  have hS_stat : IsStationary S := fun C hC ↦ by
    choose nxt hnxt_mem hnxt_gt using fun γ : Ω₁ ↦ hC.isCofinal (succOmegaOne γ)
    let g : ℕ → Ω₁ := Nat.rec (nxt ⟨0, zero_lt_omega_one⟩) fun _ cur ↦ nxt cur
    have hg_strict : StrictMono g :=
      strictMono_nat_of_lt_succ fun n ↦ (lt_succOmegaOne (g n)).trans_le (hnxt_gt (g n))
    let δ : Ω₁ := ⟨⨆ n : ℕ, (g n).1, Ordinal.iSup_lt_omega_one fun n ↦ (g n).2⟩
    have hg_le : ∀ n : ℕ, g n ≤ δ := fun n ↦
      Subtype.mk_le_mk.mpr (Ordinal.le_iSup (fun k ↦ (g k).1) n)
    have hδ_lub : IsLUB (Set.range g) δ :=
      ⟨by rintro _ ⟨n, rfl⟩; exact hg_le n,
       fun u hu ↦ Subtype.mk_le_mk.mpr (Ordinal.iSup_le fun n ↦ hu (Set.mem_range_self n))⟩
    have hδ_notMem : δ ∉ Set.range g := by
      rintro ⟨n, hn⟩; exact (hg_strict (Nat.lt_succ_self n)).not_ge (hn.symm ▸ hg_le (n + 1))
    refine ⟨δ, isSuccLimit_val_of_isLUB_notMem (Set.range_nonempty g) hδ_lub hδ_notMem, ?_⟩
    exact hC.dirSupClosed (by rintro _ ⟨n, rfl⟩; cases n <;> exact hnxt_mem _)
      (Set.range_nonempty g) (.of_linearOrder _) hδ_lub
  have hS_ne : S.Nonempty :=
    let ⟨δ, hδ, _⟩ := hS_club.isCofinal ⟨0, zero_lt_omega_one⟩
    ⟨δ, hδ⟩
  exact ⟨hS_club, hS_stat, nontrivial_of_nonempty hS_ne,
    isSplitting_of_isCofinal_omegaOne hS_club.isCofinal,
    isOmegaClosed_of_isClub hS_club,
    isOmegaDistributive_of_isStationary hS_stat⟩

end ClubShootCond

end ClubShoot

/-! ### 2. Jensen–Solovay Almost-Disjoint Coding Forcing $\mathbb{A}_F(X)$ -/

section AlmostDisjointCoding

variable {I : Type u}

/-- An indexed family `F : I → Set ℕ` is an *indexed almost-disjoint family* if every `F i` is
infinite and any two distinct indices `i ≠ j` have finite intersection `(F i ∩ F j).Finite`. -/
@[expose]
def IsIndexedADFamily (F : I → Set ℕ) : Prop :=
  (∀ i : I, (F i).Infinite) ∧ Pairwise fun i j ↦ (F i ∩ F j).Finite

/-- Characterization of `PaperLib.Forcing.IsIndexedADFamily`. -/
@[grind =]
theorem isIndexedADFamily_iff {F : I → Set ℕ} :
    IsIndexedADFamily F ↔
      (∀ i : I, (F i).Infinite) ∧ Pairwise fun i j ↦ (F i ∩ F j).Finite := Iff.rfl

/-- Each member of an indexed almost-disjoint family is infinite. -/
theorem IsIndexedADFamily.infinite {F : I → Set ℕ} (hF : IsIndexedADFamily F) (i : I) :
    (F i).Infinite :=
  hF.1 i

/-- Distinct members of an indexed almost-disjoint family have finite intersection. -/
theorem IsIndexedADFamily.finite_inter {F : I → Set ℕ} (hF : IsIndexedADFamily F) {i j : I}
    (hij : i ≠ j) : (F i ∩ F j).Finite :=
  hF.2 hij

/-- Canonical indexed almost-disjoint family of infinite subsets of `ℕ`, given by
$i \mapsto \{2^i (2k + 1) \mid k \in \mathbb{N}\}$. -/
theorem isIndexedADFamily_odd_pow_two :
    IsIndexedADFamily (fun i : ℕ ↦ Set.range (fun k : ℕ ↦ 2 ^ i * (2 * k + 1))) := by
  refine ⟨fun i ↦ Set.infinite_range_of_injective (fun k₁ k₂ h ↦ ?_), fun i j hij ↦ ?_⟩
  · have hpos : 0 < 2 ^ i := pow_pos (by decide) i
    have hmul := Nat.eq_of_mul_eq_mul_left hpos h
    omega
  · suffices hEmpty :
        Set.range (fun k : ℕ ↦ 2 ^ i * (2 * k + 1)) ∩
          Set.range (fun k : ℕ ↦ 2 ^ j * (2 * k + 1)) = ∅ by
      dsimp only
      rw [hEmpty]
      exact Set.finite_empty
    ext n
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨k₁, rfl⟩, ⟨k₂, hk⟩⟩
    wlog hlt : i < j generalizing i j k₁ k₂
    · exact this j i hij.symm k₂ k₁ hk.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt) hij.symm)
    have hpow : 2 ^ j = 2 ^ i * 2 ^ (j - i) := by
      rw [← pow_add, Nat.add_sub_cancel' hlt.le]
    have h2 : 2 ∣ 2 ^ (j - i) := dvd_pow_self 2 (Nat.sub_ne_zero_of_lt hlt)
    have hmul : 2 ^ i * (2 * k₁ + 1) = 2 ^ i * (2 ^ (j - i) * (2 * k₂ + 1)) := by
      rw [← mul_assoc, ← hpow, hk]
    have hodd : 2 * k₁ + 1 = 2 ^ (j - i) * (2 * k₂ + 1) :=
      Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) i) hmul
    have hdvd : 2 ∣ 2 * k₁ + 1 := hodd ▸ dvd_mul_of_dvd_left h2 (2 * k₂ + 1)
    omega

/-- Conditions of **Jensen–Solovay almost-disjoint coding forcing** $\mathbb{A}_F(X)$ for an
indexed almost-disjoint family `F : I → Set ℕ` and a target set `X : Set I`:
a pair `(stem, side)` where `stem : Finset ℕ` is a finite subset of `ℕ` and `side : Finset I` is a
finite set of indices whose `X`-members are frozen outside `stem`. -/
@[ext]
structure ADCodeCond (F : I → Set ℕ) (X : Set I) where
  /-- Finite approximation to the coding real `x ⊆ ℕ`. -/
  stem : Finset ℕ
  /-- Finite set of indices restrained outside `stem` (for those in `X`). -/
  side : Finset I

namespace ADCodeCond

variable {F : I → Set ℕ} {X : Set I}

/-- Downward forcing preorder on `ADCodeCond F X`: `(s, S) ≤ (r, R)` iff `r ⊆ s`, `R ⊆ S`, and
for every `α ∈ R` with `α ∈ X`, `(s : Set ℕ) ∩ F α = (r : Set ℕ) ∩ F α` (equivalently, no new
element of `s \ r` belongs to `F α`). -/
instance instPreorder : Preorder (ADCodeCond F X) where
  le q p := p.stem ⊆ q.stem ∧ p.side ⊆ q.side ∧
    ∀ α ∈ p.side, α ∈ X → (q.stem : Set ℕ) ∩ F α = (p.stem : Set ℕ) ∩ F α
  le_refl p := ⟨Finset.Subset.refl _, Finset.Subset.refl _, fun _ _ _ ↦ rfl⟩
  le_trans r q p hrq hqp :=
    ⟨hqp.1.trans hrq.1, hqp.2.1.trans hrq.2.1, fun α hα hαX ↦
      (hrq.2.2 α (hqp.2.1 hα) hαX).trans (hqp.2.2 α hα hαX)⟩

/-- Characterization of the forcing preorder `q ≤ p` on `ADCodeCond F X`. -/
theorem le_iff {q p : ADCodeCond F X} :
    q ≤ p ↔ p.stem ⊆ q.stem ∧ p.side ⊆ q.side ∧
      ∀ α ∈ p.side, α ∈ X → (q.stem : Set ℕ) ∩ F α = (p.stem : Set ℕ) ∩ F α := Iff.rfl

/-- Greatest element `⊤ = ⟨∅, ∅⟩` of `ADCodeCond F X`. -/
instance instOrderTop : OrderTop (ADCodeCond F X) where
  top := ⟨∅, ∅⟩
  le_top _ := ⟨Finset.empty_subset _, Finset.empty_subset _,
    fun _ h ↦ (Finset.notMem_empty _ h).elim⟩

/-- The stem of the top condition `⊤ : ADCodeCond F X` is empty. -/
@[simp]
theorem stem_top : (⊤ : ADCodeCond F X).stem = ∅ := rfl

/-- The side restraint of the top condition `⊤ : ADCodeCond F X` is empty. -/
@[simp]
theorem side_top : (⊤ : ADCodeCond F X).side = ∅ := rfl

/-- `ADCodeCond F X` is nontrivial for every `F` and `X`, witnessed by `⟨∅, ∅⟩ ≠ ⟨{0}, ∅⟩`. -/
instance instNontrivial : Nontrivial (ADCodeCond F X) :=
  ⟨⟨∅, ∅⟩, ⟨{0}, ∅⟩, fun h ↦ by
    have hstem : (∅ : Finset ℕ) = {0} := congrArg ADCodeCond.stem h
    exact Finset.singleton_ne_empty 0 hstem.symm⟩

/-- Any two conditions in `ADCodeCond F X` with the same finite stem are compatible. -/
theorem compatible_of_stem_eq {p q : ADCodeCond F X} (h : p.stem = q.stem) : Compat p q := by
  classical
  refine compat_iff.mpr ⟨⟨p.stem, p.side ∪ q.side⟩,
    ⟨Finset.Subset.refl _, Finset.subset_union_left, fun _ _ _ ↦ rfl⟩,
    ⟨h ▸ Finset.Subset.refl _, Finset.subset_union_right, fun _ _ _ ↦ by rw [h]⟩⟩

/-- **Knaster property of $\mathbb{A}_F(X)$**: every uncountable subset of `ADCodeCond F X`
contains an uncountable pairwise compatible subset (via countability of `Finset ℕ`). -/
instance instIsKnaster : IsKnaster (ADCodeCond F X) := by
  refine ⟨fun S hS ↦ ?_⟩
  by_contra hAll
  push Not at hAll
  have hCover : S ⊆ ⋃ s : Finset ℕ, S ∩ {p : ADCodeCond F X | p.stem = s} := fun p hp ↦
    Set.mem_iUnion.mpr ⟨p.stem, hp, rfl⟩
  have hCnt : (⋃ s : Finset ℕ, S ∩ {p : ADCodeCond F X | p.stem = s}).Countable :=
    Set.countable_iUnion fun s ↦ by
      by_contra hUnc
      exact hAll (S ∩ {p : ADCodeCond F X | p.stem = s}) Set.inter_subset_left hUnc
        fun p hp q hq _ ↦ compatible_of_stem_eq (hp.2.trans hq.2.symm)
  exact hS (hCnt.mono hCover)

/-- **Countable chain condition of $\mathbb{A}_F(X)$**: follows immediately from Knaster. -/
instance instHasCCC : HasCCC (ADCodeCond F X) :=
  inferInstance

/-- For every `α : I`, the set of conditions containing `α` in their side restraint is dense. -/
theorem isDense_mem_side (α : I) :
    IsDense {p : ADCodeCond F X | α ∈ p.side} := by
  classical
  intro p
  exact ⟨⟨p.stem, insert α p.side⟩,
    ⟨Finset.Subset.refl _, Finset.subset_insert _ _, fun _ _ _ ↦ rfl⟩,
    Finset.mem_insert_self _ _⟩

/-- For an almost-disjoint family `F`, any `α ∉ X`, and any `n : ℕ`, the set of conditions whose
stem meets `F α` at some element `m ≥ n` is dense in `ADCodeCond F X`. -/
theorem isDense_exists_ge_mem_stem_inter (hF : IsIndexedADFamily F) {α : I} (hα : α ∉ X) (n : ℕ) :
    IsDense {p : ADCodeCond F X | ∃ m ≥ n, m ∈ p.stem ∧ m ∈ F α} := by
  classical
  intro p
  let bad : Set ℕ :=
    (Finset.range n : Set ℕ) ∪ ⋃ β ∈ p.side.filter (· ≠ α), (F α ∩ F β)
  have hBadFin : bad.Finite :=
    (Finset.finite_toSet _).union <|
      (p.side.filter (· ≠ α)).finite_toSet.biUnion fun β hβ ↦
        hF.finite_inter (Ne.symm (Finset.mem_filter.mp hβ).2)
  have hInf : (F α \ bad).Infinite := (hF.infinite α).sdiff hBadFin
  obtain ⟨m, hmF, hmnBad⟩ := hInf.nonempty
  have hge : n ≤ m := by
    by_contra hlt
    exact hmnBad (Or.inl (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_of_not_ge hlt))))
  have hmNotOther : ∀ β ∈ p.side, β ∈ X → m ∉ F β := fun β hβp hβX hmβ ↦ by
    have hne : β ≠ α := fun hEq ↦ hα (hEq ▸ hβX)
    exact hmnBad (Or.inr (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hβp, hne⟩) ⟨hmF, hmβ⟩))
  refine ⟨⟨insert m p.stem, p.side⟩, ⟨Finset.subset_insert _ _, Finset.Subset.refl _,
    fun β hβp hβX ↦ ?_⟩, m, hge, Finset.mem_insert_self _ _, hmF⟩
  ext k
  simp only [Finset.coe_insert, Set.mem_inter_iff, Set.mem_insert_iff]
  constructor
  · rintro ⟨rfl | hk, hkβ⟩
    · exact (hmNotOther β hβp hβX hkβ).elim
    · exact ⟨hk, hkβ⟩
  · rintro ⟨hk, hkβ⟩
    exact ⟨Or.inr hk, hkβ⟩

/-- The generic coding real $x_G = \bigcup \{p.\mathrm{stem} \mid p \in G\} \subseteq \mathbb{N}$
extracted from a filter `G : Order.PFilter (ADCodeCond F X)`. -/
@[expose]
def codingReal (G : _root_.Order.PFilter (ADCodeCond F X)) : Set ℕ :=
  {n : ℕ | ∃ p ∈ G, n ∈ p.stem}

/-- Membership characterization for `PaperLib.Forcing.ADCodeCond.codingReal`. -/
@[grind =]
theorem mem_codingReal_iff {G : _root_.Order.PFilter (ADCodeCond F X)} {n : ℕ} :
    n ∈ codingReal G ↔ ∃ p ∈ G, n ∈ p.stem := Iff.rfl

/-- If `G` meets the dense set `{p | α ∈ p.side}` and `α ∈ X`, then `codingReal G ∩ F α` is
finite (in fact contained in `p.stem` for any witness `p ∈ G` with `α ∈ p.side`). -/
theorem finite_codingReal_inter_of_mem {G : _root_.Order.PFilter (ADCodeCond F X)} {α : I}
    (hα : α ∈ X) {p : ADCodeCond F X} (hpG : p ∈ G) (hαp : α ∈ p.side) :
    (codingReal G ∩ F α).Finite := by
  refine (p.stem.finite_toSet).subset fun n ⟨⟨q, hqG, hnq⟩, hnα⟩ ↦ ?_
  obtain ⟨r, -, hrp, hrq⟩ := G.directed p hpG q hqG
  have hnr : n ∈ (r.stem : Set ℕ) ∩ F α := ⟨hrq.1 hnq, hnα⟩
  rw [hrp.2.2 α hαp hα] at hnr
  exact hnr.1

/-- If `G` meets the dense sets `isDense_exists_ge_mem_stem_inter` for all `n : ℕ` (for `α ∉ X`),
then `codingReal G ∩ F α` is infinite. -/
theorem infinite_codingReal_inter_of_notMem {G : _root_.Order.PFilter (ADCodeCond F X)} {α : I}
    (hMeet : ∀ n : ℕ, ∃ p ∈ G, ∃ m ≥ n, m ∈ p.stem ∧ m ∈ F α) :
    (codingReal G ∩ F α).Infinite :=
  Set.infinite_of_forall_exists_gt fun n ↦ by
    obtain ⟨p, hpG, m, hm, hmp, hmF⟩ := hMeet (n + 1)
    exact ⟨m, ⟨⟨p, hpG, hmp⟩, hmF⟩, Nat.lt_of_succ_le hm⟩

/-- Generic almost-disjoint coding equivalence: if `G` meets `{p | α ∈ p.side}` when `α ∈ X`
and meets `{p | ∃ m ≥ n, m ∈ p.stem ∧ m ∈ F α}` for all `n` when `α ∉ X`, then
`(codingReal G ∩ F α).Finite ↔ α ∈ X`. -/
theorem finite_codingReal_inter_iff {G : _root_.Order.PFilter (ADCodeCond F X)} {α : I}
    (hMem : α ∈ X → ∃ p ∈ G, α ∈ p.side)
    (hNotMem : α ∉ X → ∀ n : ℕ, ∃ p ∈ G, ∃ m ≥ n, m ∈ p.stem ∧ m ∈ F α) :
    (codingReal G ∩ F α).Finite ↔ α ∈ X :=
  ⟨fun hfin ↦ by
     by_contra hα
     exact (infinite_codingReal_inter_of_notMem (hNotMem hα)) hfin,
   fun hα ↦
     let ⟨p, hpG, hαp⟩ := hMem hα
     finite_codingReal_inter_of_mem hα hpG hαp⟩

end ADCodeCond

end AlmostDisjointCoding

end Forcing

/-! ### 3. Normal Linear-Order Maps and Independent Families of Suslin Trees -/

namespace Order

open _root_.Order

section NormalAndClub

/-- On linear orders, Mathlib's `Order.IsNormal f` is equivalent to `StrictMono f` together with
preservation of nonempty least upper bounds (`LeftOrdContinuous f`). -/
theorem isNormal_iff_strictMono_and_leftOrdContinuous {α : Type u} {β : Type v}
    [LinearOrder α] [LinearOrder β] {f : α → β} :
    _root_.Order.IsNormal f ↔ StrictMono f ∧ LeftOrdContinuous f := by
  refine ⟨fun hf ↦ ⟨hf.strictMono, hf.leftOrdContinuous⟩, fun ⟨hmono, hcont⟩ ↦ ?_⟩
  rw [_root_.Order.isNormal_iff]
  refine ⟨hmono, fun o ho b hb ↦ ?_⟩
  exact (hcont ho.nonempty_Iio ho.isLUB_Iio).2 fun y ⟨x, hx, hy⟩ ↦ hy ▸ hb x hx

/-- On any well-founded linear order `[WellFoundedLT Ω]`, the range of a normal map
`f : Ω → Ω` (`Order.IsNormal f`) is a club subset of `Ω`. -/
theorem isClub_range_of_isNormal {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
    {f : Ω → Ω} (hf : _root_.Order.IsNormal f) : IsClub (Set.range f) := by
  refine ⟨dirSupClosed_iff_of_linearOrder.mpr fun A hA hAne y hy ↦ ?_,
    fun x ↦ ⟨f x, Set.mem_range_self x, hf.strictMono.id_le x⟩⟩
  let B : Set Ω := f ⁻¹' A
  obtain ⟨a, haA⟩ := hAne
  obtain ⟨x₀, hx₀⟩ := hA haA
  have hBne : B.Nonempty := ⟨x₀, show f x₀ ∈ A from hx₀.symm ▸ haA⟩
  have hBbdd : BddAbove B := ⟨y, fun x hxB ↦ (hf.strictMono.id_le x).trans (hy.1 hxB)⟩
  obtain ⟨b, hb_ub, hb_min⟩ := wellFounded_lt.has_min (upperBounds B) hBbdd
  have hbLUB : IsLUB B b := ⟨hb_ub, fun c hc ↦ not_lt.mp (hb_min c hc)⟩
  have hfB : IsLUB (f '' B) (f b) := hf.leftOrdContinuous hBne hbLUB
  have himg : f '' B = A := Set.image_preimage_eq_iff.mpr hA
  rw [himg] at hfB
  exact ⟨b, hfB.unique hy⟩

end NormalAndClub

section IndependentSuslinFamily

/-- Order-isomorphic preimage of a Suslin tree is a Suslin tree. -/
theorem isSuslinTree_of_orderIso {A : Type u} {B : Type v}
    [PartialOrder A] [PartialOrder B] (e : A ≃o B) (hB : IsSuslinTree B) :
    IsSuslinTree A := by
  have hTree : IsSetTheoreticTree A := fun t ↦ by
    have hwo : IsWellOrder (Set.Iio (e t)) (fun x y ↦ x.1 < y.1) := hB.1 (e t)
    refine {
      trichotomous := fun x y hxy hyx ↦ by
        have h1 : ¬ e x.1 < e y.1 := fun hlt ↦ hxy (e.lt_iff_lt.mp hlt)
        have h2 : ¬ e y.1 < e x.1 := fun hlt ↦ hyx (e.lt_iff_lt.mp hlt)
        have heq := hwo.trichotomous ⟨e x.1, e.lt_iff_lt.mpr x.2⟩
          ⟨e y.1, e.lt_iff_lt.mpr y.2⟩ h1 h2
        exact Subtype.ext (e.injective (congrArg Subtype.val heq))
      wf := Subrelation.wf (fun {x y} hlt ↦ e.lt_iff_lt.mpr hlt)
        (InvImage.wf (fun x : Set.Iio t ↦ (⟨e x.1, e.lt_iff_lt.mpr x.2⟩ : Set.Iio (e t)))
          hwo.wf)
    }
  refine ⟨hTree, ?_, ?_, ?_⟩
  · have h1 : Cardinal.lift.{v, u} (Cardinal.aleph.{u} 1) =
        Cardinal.lift.{u, v} (Cardinal.aleph.{v} 1) := by
      simp [Cardinal.lift_aleph]
    have hmk : Cardinal.lift.{v, u} #A = Cardinal.lift.{u, v} #B :=
      Cardinal.lift_mk_eq.{u, v, 0}.mpr ⟨e.toEquiv⟩
    rw [← Cardinal.lift_le.{v, u}, hmk, h1, Cardinal.lift_le]
    exact hB.2.1
  · intro C hC
    have hCe : IsTreeChain (e '' C) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
      rcases hC hx hy (fun hEq ↦ hne (congrArg e hEq)) with hxy | hyx
      · exact Or.inl (e.monotone hxy)
      · exact Or.inr (e.monotone hyx)
    exact Set.countable_of_injective_of_countable_image e.injective.injOn (hB.2.2.1 (e '' C) hCe)
  · intro D hD
    have hDe : IsTreeAntichain (e '' D) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hle
      exact hD hx hy (fun hEq ↦ hne (congrArg e hEq)) (e.le_iff_le.mp hle)
    exact Set.countable_of_injective_of_countable_image e.injective.injOn (hB.2.2.2 (e '' D) hDe)

/-- Being a Suslin tree is invariant under order-isomorphisms between partial orders. -/
theorem isSuslinTree_iff_of_orderIso {A : Type u} {B : Type v}
    [PartialOrder A] [PartialOrder B] (e : A ≃o B) :
    IsSuslinTree A ↔ IsSuslinTree B :=
  ⟨fun hA ↦ isSuslinTree_of_orderIso e.symm hA, fun hB ↦ isSuslinTree_of_orderIso e hB⟩

/-- **Levelwise finite tree product** $\bigotimes_{i \in e} T_i$ of a family of set-theoretic
trees `T : ι → Type v`: tuples `toFun : ∀ i : e, T i` whose coordinates all have equal tree
height `Order.treeHeight`, ordered coordinatewise. -/
@[ext]
structure FinTreeProd {ι : Type u} (T : ι → Type v) [∀ i, PartialOrder (T i)]
    (hT : ∀ i, IsSetTheoreticTree (T i)) (e : Finset ι) : Type (max u v) where
  /-- Coordinate tuple of tree nodes indexed by `e`. -/
  toFun : ∀ i : e, T i
  /-- All coordinates lie at the same tree height `Order.treeHeight`. -/
  same_height : ∀ i j : e,
    treeHeight (hT i.1) (toFun i) = treeHeight (hT j.1) (toFun j)

namespace FinTreeProd

variable {ι : Type u} {T : ι → Type v} [∀ i, PartialOrder (T i)]
  {hT : ∀ i, IsSetTheoreticTree (T i)} {e : Finset ι}

/-- Coordinatewise partial order on the levelwise finite tree product `FinTreeProd T hT e`. -/
instance instPartialOrder : PartialOrder (FinTreeProd T hT e) where
  le p q := ∀ i : e, p.toFun i ≤ q.toFun i
  le_refl _ _ := le_rfl
  le_trans _ _ _ hpq hqr i := (hpq i).trans (hqr i)
  le_antisymm _ _ hpq hqp := FinTreeProd.ext (funext fun i ↦ le_antisymm (hpq i) (hqp i))

/-- Characterization of the coordinatewise order `p ≤ q` on `FinTreeProd T hT e`. -/
theorem le_iff {p q : FinTreeProd T hT e} :
    p ≤ q ↔ ∀ i : e, p.toFun i ≤ q.toFun i := Iff.rfl

end FinTreeProd

/-- Every levelwise finite tree product `FinTreeProd T hT e` of set-theoretic trees is itself a
set-theoretic tree. -/
theorem isSetTheoreticTree_finTreeProd {ι : Type u} {T : ι → Type v} [∀ i, PartialOrder (T i)]
    (hT : ∀ i, IsSetTheoreticTree (T i)) (e : Finset ι) :
    IsSetTheoreticTree (FinTreeProd T hT e) := by
  intro p
  rcases e.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · refine
      { trichotomous := fun x y _ _ ↦
          Subtype.ext (FinTreeProd.ext (funext fun i ↦ (Finset.notMem_empty _ i.2).elim))
        wf := ⟨fun x ↦ Acc.intro x fun y hlt ↦
          absurd (FinTreeProd.ext (funext fun i ↦ (Finset.notMem_empty _ i.2).elim) :
            y.1 = x.1) (ne_of_lt hlt)⟩ }
  · let ht : FinTreeProd T hT e → Ordinal.{v} := fun q ↦ treeHeight (hT i₀) (q.toFun ⟨i₀, hi₀⟩)
    have ht_eq : ∀ (q : FinTreeProd T hT e) (i : e),
        treeHeight (hT i.1) (q.toFun i) = ht q := fun q i ↦ q.same_height i ⟨i₀, hi₀⟩
    have hlt_ht : ∀ {a b : FinTreeProd T hT e}, a < b → ht a < ht b := by
      intro a b hab
      obtain ⟨hle, hnle⟩ := lt_iff_le_not_ge.mp hab
      have hex : ∃ j : e, ¬ b.toFun j ≤ a.toFun j := by
        by_contra hAll
        push Not at hAll
        exact hnle hAll
      obtain ⟨j, hj⟩ := hex
      have hj_lt : a.toFun j < b.toFun j := lt_of_le_not_ge (hle j) hj
      calc ht a = treeHeight (hT j.1) (a.toFun j) := (ht_eq a j).symm
        _ < treeHeight (hT j.1) (b.toFun j) := (hT j.1).treeHeight_lt_of_lt hj_lt
        _ = ht b := ht_eq b j
    have hle_of_ht_le : ∀ {x y : Set.Iio p}, ht x.1 ≤ ht y.1 → x.1 ≤ y.1 := by
      intro x y hxy i
      have hcomp := (hT i.1).comparable_of_le_common
        (FinTreeProd.le_iff.mp (Set.mem_Iio.mp x.2).le i)
        (FinTreeProd.le_iff.mp (Set.mem_Iio.mp y.2).le i)
      rcases hcomp with hle | hge
      · exact hle
      · rcases eq_or_lt_of_le hge with heq | hlt
        · exact heq.symm.le
        · have hlt' : ht y.1 < ht x.1 := by
            calc ht y.1 = treeHeight (hT i.1) (y.1.toFun i) := (ht_eq y.1 i).symm
              _ < treeHeight (hT i.1) (x.1.toFun i) := (hT i.1).treeHeight_lt_of_lt hlt
              _ = ht x.1 := ht_eq x.1 i
          exact absurd hlt' (not_lt.mpr hxy)
    refine
      { trichotomous := fun x y hxy hyx ↦ by
          rcases le_total (ht x.1) (ht y.1) with h1 | h2
          · by_cases hyx_le : y.1 ≤ x.1
            · exact Subtype.ext (le_antisymm (hle_of_ht_le h1) hyx_le)
            · exact absurd (lt_of_le_not_ge (hle_of_ht_le h1) hyx_le) hxy
          · by_cases hxy_le : x.1 ≤ y.1
            · exact Subtype.ext (le_antisymm hxy_le (hle_of_ht_le h2))
            · exact absurd (lt_of_le_not_ge (hle_of_ht_le h2) hxy_le) hyx
        wf := Subrelation.wf (fun {x y} hlt ↦ hlt_ht hlt)
          (InvImage.wf (fun x : Set.Iio p ↦ ht x.1) wellFounded_lt) }

/-- A family of trees `T : ι → Type v` (each equipped with a partial order) is an **independent
family of Suslin trees** if each `T i` is a set-theoretic tree and for every nonempty finite
subset `e : Finset ι`, the levelwise finite product tree `FinTreeProd T hT e` is a Suslin tree
(`Order.IsSuslinTree`). -/
@[expose]
def IsIndependentSuslinFamily {ι : Type u} (T : ι → Type v) [∀ i, PartialOrder (T i)] : Prop :=
  ∃ hT : ∀ i, IsSetTheoreticTree (T i),
    ∀ e : Finset ι, e.Nonempty → IsSuslinTree (FinTreeProd T hT e)

/-- Characterization of `PaperLib.Order.IsIndependentSuslinFamily`. -/
@[grind =]
theorem isIndependentSuslinFamily_iff {ι : Type u} {T : ι → Type v} [∀ i, PartialOrder (T i)] :
    IsIndependentSuslinFamily T ↔
      ∃ hT : ∀ i, IsSetTheoreticTree (T i),
        ∀ e : Finset ι, e.Nonempty → IsSuslinTree (FinTreeProd T hT e) :=
  Iff.rfl

/-- Every member of an independent family of Suslin trees is a set-theoretic tree. -/
theorem IsIndependentSuslinFamily.isSetTheoreticTree {ι : Type u} {T : ι → Type v}
    [∀ i, PartialOrder (T i)] (h : IsIndependentSuslinFamily T) (i : ι) :
    IsSetTheoreticTree (T i) :=
  let ⟨hT, _⟩ := h
  hT i

private theorem treeHeight_cast {α : Type u} {T : α → Type v} [∀ a, PartialOrder (T a)]
    {hT : ∀ a, IsSetTheoreticTree (T a)} {x y : α} (hxy : x = y) (u : T x) :
    treeHeight (hT y) (cast (congrArg T hxy) u) = treeHeight (hT x) u := by
  subst hxy
  rfl

/-- Every member of an independent family of Suslin trees is itself a Suslin tree. -/
theorem IsIndependentSuslinFamily.isSuslinTree {ι : Type u} {T : ι → Type v}
    [∀ i, PartialOrder (T i)] (h : IsIndependentSuslinFamily T) (i : ι) :
    IsSuslinTree (T i) := by
  classical
  obtain ⟨hT, hInd⟩ := h
  have hS := hInd {i} (Finset.singleton_nonempty i)
  let e : T i ≃o FinTreeProd T hT {i} :=
    { toFun := fun x ↦
        ⟨fun j ↦ cast (congrArg T (Finset.mem_singleton.mp j.2).symm) x,
         fun j k ↦ by
           rw [treeHeight_cast (hT := hT) (Finset.mem_singleton.mp j.2).symm,
             treeHeight_cast (hT := hT) (Finset.mem_singleton.mp k.2).symm]⟩
      invFun := fun f ↦ f.toFun ⟨i, Finset.mem_singleton_self i⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ by
        refine FinTreeProd.ext (funext fun ⟨j, hj⟩ ↦ ?_)
        have hEq : j = i := Finset.mem_singleton.mp hj
        subst hEq
        rfl
      map_rel_iff' := by
        intro a b
        constructor
        · intro hab
          exact hab ⟨i, Finset.mem_singleton_self i⟩
        · intro hab ⟨j, hj⟩
          have hEq : j = i := Finset.mem_singleton.mp hj
          subst hEq
          exact hab }
  exact isSuslinTree_of_orderIso e hS

private theorem cast_apply_eq {β : Type w} {F : β → Type v}
    (f : ∀ x, F x) {x' x : β} (hx : x' = x) (hF : F x' = F x) :
    cast hF (f x') = f x := by
  subst hx
  rfl

private theorem cast_le_of_eq {β : Type w} {F : β → Type v}
    {a b : ∀ x, F x} {x' x : β} (hx : x' = x) (hF : F x' = F x) [PartialOrder (F x)]
    (h : cast hF (a x') ≤ cast hF (b x')) : a x ≤ b x := by
  subst hx
  exact h

private theorem le_cast_of_eq {α : Type u} {T : α → Type v} [∀ a, PartialOrder (T a)]
    {x y : α} (hxy : x = y) {u v : T x} (h : u ≤ v) :
    cast (congrArg T hxy) u ≤ cast (congrArg T hxy) v := by
  subst hxy
  exact h

/-- Restriction of an independent family of Suslin trees along any injective reindexing remains
independent. -/
theorem IsIndependentSuslinFamily.comp_injective {ι : Type u} {ι' : Type w} {T : ι → Type v}
    [∀ i, PartialOrder (T i)] (h : IsIndependentSuslinFamily T) {g : ι' → ι}
    (hg : Function.Injective g) :
    IsIndependentSuslinFamily (fun j ↦ T (g j)) := by
  classical
  obtain ⟨hT, hInd⟩ := h
  refine ⟨fun j ↦ hT (g j), fun e he ↦ ?_⟩
  have hS := hInd (e.image g) (he.image g)
  let toIndex : (k : e.image g) → e := fun k ↦
    ⟨(Finset.mem_image.mp k.2).choose, (Finset.mem_image.mp k.2).choose_spec.1⟩
  have htoIndex : ∀ k : e.image g, g (toIndex k).1 = k.1 := fun k ↦
    (Finset.mem_image.mp k.2).choose_spec.2
  have htoIndex_mk : ∀ j : e, toIndex ⟨g j.1, Finset.mem_image_of_mem g j.2⟩ = j := fun j ↦
    Subtype.ext (hg (htoIndex ⟨g j.1, Finset.mem_image_of_mem g j.2⟩))
  let eqv : FinTreeProd (fun j ↦ T (g j)) (fun j ↦ hT (g j)) e ≃o
      FinTreeProd T hT (e.image g) :=
    { toFun := fun f ↦
        ⟨fun k ↦ cast (congrArg T (htoIndex k)) (f.toFun (toIndex k)),
         fun k₁ k₂ ↦ by
           rw [treeHeight_cast (hT := hT) (htoIndex k₁),
             treeHeight_cast (hT := hT) (htoIndex k₂)]
           exact f.same_height (toIndex k₁) (toIndex k₂)⟩
      invFun := fun f ↦
        ⟨fun j ↦ f.toFun ⟨g j.1, Finset.mem_image_of_mem g j.2⟩,
         fun j₁ j₂ ↦ f.same_height ⟨g j₁.1, Finset.mem_image_of_mem g j₁.2⟩
           ⟨g j₂.1, Finset.mem_image_of_mem g j₂.2⟩⟩
      left_inv := fun f ↦ FinTreeProd.ext (by
        funext j
        exact cast_apply_eq (F := fun x : e ↦ T (g x.1)) f.toFun (htoIndex_mk j)
          (congrArg T (htoIndex ⟨g j.1, Finset.mem_image_of_mem g j.2⟩)))
      right_inv := fun f ↦ FinTreeProd.ext (by
        funext k
        exact cast_apply_eq (F := fun x : e.image g ↦ T x.1) f.toFun
          (Subtype.ext (htoIndex k)) (congrArg T (htoIndex k)))
      map_rel_iff' := by
        intro a b
        constructor
        · intro hab j
          exact cast_le_of_eq (F := fun x : e ↦ T (g x.1)) (htoIndex_mk j)
            (congrArg T (htoIndex ⟨g j.1, Finset.mem_image_of_mem g j.2⟩))
            (hab ⟨g j.1, Finset.mem_image_of_mem g j.2⟩)
        · intro hab k
          exact le_cast_of_eq (htoIndex k) (hab (toIndex k)) }
  exact isSuslinTree_of_orderIso eqv hS

private theorem isSetTheoreticTree_nat : IsSetTheoreticTree ℕ := fun n ↦
  { trichotomous := fun x y hxy hyx ↦
      Subtype.ext (Nat.lt_trichotomy x.1 y.1 |>.resolve_left hxy |>.resolve_right hyx)
    wf := Subrelation.wf (fun {x y : Set.Iio n} (h : x.1 < y.1) ↦ h)
      (InvImage.wf Subtype.val Nat.lt_wfRel.wf) }

private theorem finTreeProd_bool_nat_nontrivial :
    IsSetTheoreticTree
        (FinTreeProd (fun _ : Bool ↦ ℕ) (fun _ ↦ isSetTheoreticTree_nat) Finset.univ) ∧
      Nontrivial
        (FinTreeProd (fun _ : Bool ↦ ℕ) (fun _ ↦ isSetTheoreticTree_nat) Finset.univ) :=
  ⟨isSetTheoreticTree_finTreeProd (fun _ ↦ isSetTheoreticTree_nat) Finset.univ,
   ⟨⟨fun _ ↦ 0, fun _ _ ↦ rfl⟩, ⟨fun _ ↦ 1, fun _ _ ↦ rfl⟩, fun h ↦ by
     have := congrArg (fun p ↦ p.toFun ⟨true, Finset.mem_univ _⟩) h
     exact Nat.zero_ne_one this⟩⟩

end IndependentSuslinFamily

end Order

end PaperLib
