module

public import PaperLib.Order.Heyting.Brouwerian
public import Mathlib.Basic.Countable.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Set.Countable
public import Mathlib.Order.CompactlyGenerated.Basic
public import Mathlib.Order.CompleteBooleanAlgebra

/-!
# Meet-Continuous Complete Lattices

This module defines meet-continuous complete lattices (`CompleteLattice.IsMeetContinuous`),
establishes their basic infimum-supremum distribution identities and closure under frames,
algebraic (compactly generated) lattices, finite complete lattices, binary and indexed products,
and order isomorphisms, and equips the completion of finite subsets `Order.FiniteOrUniv α`
($\mathrm{Fin}(\alpha) \cup \{\alpha\}$, from `PaperLib.Order.Heyting.Brouwerian`) with its
canonical `CompleteLattice` and `Countable` instances, proving that `Order.FiniteOrUniv α` is
meet-continuous if and only if `α` is finite.

## Main declarations

- `CompleteLattice.IsMeetContinuous`, `CompleteLattice.isMeetContinuous_def`,
  `CompleteLattice.isMeetContinuous_iff`: typeclass characterizing complete lattices `L` in which
  binary meet distributes over nonempty directed suprema (`x ⊓ sSup D = ⨆ d ∈ D, x ⊓ d`).
- `CompleteLattice.IsMeetContinuous.inf_sSup_eq_of_directedOn`,
  `CompleteLattice.IsMeetContinuous.sSup_inf_eq`,
  `CompleteLattice.IsMeetContinuous.sSup_inf_eq_of_directedOn`,
  `CompleteLattice.IsMeetContinuous.inf_iSup_eq`,
  `CompleteLattice.IsMeetContinuous.iSup_inf_eq`: one-sided and indexed directed-supremum
  distribution laws.
- `CompleteLattice.IsMeetContinuous.instOfFrame`,
  `CompleteLattice.IsMeetContinuous.instOfIsCompactlyGenerated`,
  `CompleteLattice.IsMeetContinuous.instProd`, `CompleteLattice.IsMeetContinuous.instPi`,
  `CompleteLattice.IsMeetContinuous.of_finite`,
  `CompleteLattice.IsMeetContinuous.of_orderIso`: standard instances and permanence properties.
- `CompleteLattice.isMeetContinuous_set`, `Order.FiniteOrUniv.instCountable`,
  `Order.FiniteOrUniv.instNontrivial`, `Order.FiniteOrUniv.instCompleteLattice`,
  `CompleteLattice.isMeetContinuous_finiteOrUniv_of_finite`,
  `CompleteLattice.not_isMeetContinuous_finiteOrUniv`,
  `CompleteLattice.isMeetContinuous_finiteOrUniv_iff_finite`: positive and negative witnesses on
  powersets and `Order.FiniteOrUniv α`.
-/

public section

namespace CompleteLattice

/-- A complete lattice `L` is *meet-continuous* if meeting with any fixed element distributes
over nonempty upward-directed suprema: `x ⊓ sSup D = ⨆ d ∈ D, x ⊓ d` for every `x : L` and
every nonempty `DirectedOn (· ≤ ·) D`. -/
class IsMeetContinuous (L : Type*) [_root_.CompleteLattice L] : Prop where
  /-- Binary meet distributes over nonempty directed suprema. -/
  inf_sSup_eq :
    ∀ (x : L) {D : Set L}, D.Nonempty → DirectedOn (· ≤ ·) D → x ⊓ sSup D = ⨆ d ∈ D, x ⊓ d

/-- Characterization of `CompleteLattice.IsMeetContinuous`. -/
@[simp, grind =]
theorem isMeetContinuous_iff (L : Type*) [_root_.CompleteLattice L] :
    IsMeetContinuous L ↔
      ∀ (x : L) {D : Set L}, D.Nonempty → DirectedOn (· ≤ ·) D → x ⊓ sSup D = ⨆ d ∈ D, x ⊓ d :=
  ⟨fun h ↦ h.inf_sSup_eq, fun h ↦ ⟨h⟩⟩

/-- Unfolding equation for `CompleteLattice.IsMeetContinuous`. -/
theorem isMeetContinuous_def (L : Type*) [_root_.CompleteLattice L] :
    IsMeetContinuous L =
      (∀ (x : L) {D : Set L}, D.Nonempty → DirectedOn (· ≤ ·) D → x ⊓ sSup D = ⨆ d ∈ D, x ⊓ d) :=
  propext (isMeetContinuous_iff L)

namespace IsMeetContinuous

section Basic
variable {L : Type*} [_root_.CompleteLattice L] [IsMeetContinuous L]

/-- In a meet-continuous complete lattice, `x ⊓ sSup D = ⨆ d ∈ D, x ⊓ d` holds for every
directed set `D`, including the empty set. -/
theorem inf_sSup_eq_of_directedOn (x : L) {D : Set L} (hD : DirectedOn (· ≤ ·) D) :
    x ⊓ sSup D = ⨆ d ∈ D, x ⊓ d := by
  rcases D.eq_empty_or_nonempty with rfl | hne
  · simp
  · exact IsMeetContinuous.inf_sSup_eq x hne hD

/-- Right-handed meet-continuity for nonempty directed subsets. -/
theorem sSup_inf_eq {D : Set L} (hne : D.Nonempty) (hD : DirectedOn (· ≤ ·) D) (x : L) :
    sSup D ⊓ x = ⨆ d ∈ D, d ⊓ x := by
  simp_rw [inf_comm _ x]
  exact IsMeetContinuous.inf_sSup_eq x hne hD

/-- Right-handed meet-continuity for arbitrary directed subsets, including empty sets. -/
theorem sSup_inf_eq_of_directedOn {D : Set L} (hD : DirectedOn (· ≤ ·) D) (x : L) :
    sSup D ⊓ x = ⨆ d ∈ D, d ⊓ x := by
  simp_rw [inf_comm _ x]
  exact inf_sSup_eq_of_directedOn x hD

/-- Meet-continuity for indexed directed families `f : ι → L`. -/
theorem inf_iSup_eq {ι : Type*} [Nonempty ι] (x : L) {f : ι → L} (hf : Directed (· ≤ ·) f) :
    (x ⊓ ⨆ i, f i) = ⨆ i, x ⊓ f i := by
  rw [iSup, IsMeetContinuous.inf_sSup_eq x (Set.range_nonempty f) hf.directedOn_range, iSup_range]

/-- Right-handed meet-continuity for indexed directed families `f : ι → L`. -/
theorem iSup_inf_eq {ι : Type*} [Nonempty ι] {f : ι → L} (hf : Directed (· ≤ ·) f) (x : L) :
    (⨆ i, f i) ⊓ x = ⨆ i, f i ⊓ x := by
  simp_rw [inf_comm _ x]
  exact inf_iSup_eq x hf

end Basic

/-- Every frame is a meet-continuous complete lattice. -/
instance instOfFrame {L : Type*} [Order.Frame L] : IsMeetContinuous L where
  inf_sSup_eq x D _ _ := _root_.inf_sSup_eq (s := D) (a := x)

/-- Every algebraic (compactly generated) complete lattice is meet-continuous. -/
instance instOfIsCompactlyGenerated {L : Type*} [_root_.CompleteLattice L]
    [IsCompactlyGenerated L] : IsMeetContinuous L where
  inf_sSup_eq _ D _ hD := DirectedOn.inf_sSup_eq (s := D) hD

private theorem exists_mem_isGreatest_of_finite_directedOn {L : Type*} [PartialOrder L]
    {D : Set L} (hfin : D.Finite) (hne : D.Nonempty) (hD : DirectedOn (· ≤ ·) D) :
    ∃ m ∈ D, ∀ d ∈ D, d ≤ m := by
  have hfinD : Finite D := hfin.to_subtype
  have hneD : Nonempty D := hne.to_subtype
  obtain ⟨m, _, hm⟩ := (@wellFounded_gt D _ _).has_min Set.univ Set.univ_nonempty
  refine ⟨m.1, m.2, fun d hd ↦ ?_⟩
  obtain ⟨u, huD, hmu, hdu⟩ := hD m.1 m.2 d hd
  have hum : u ≤ m.1 := by
    by_contra hnot
    exact hm ⟨u, huD⟩ trivial (lt_of_le_of_ne hmu fun heq ↦ hnot (heq ▸ le_rfl))
  exact le_trans hdu hum

/-- Every finite complete lattice is meet-continuous. -/
theorem of_finite {L : Type*} [_root_.CompleteLattice L] [Finite L] : IsMeetContinuous L where
  inf_sSup_eq x D hne hD := by
    obtain ⟨m, hmD, hmmax⟩ := exists_mem_isGreatest_of_finite_directedOn (Set.toFinite D) hne hD
    have hsup : sSup D = m := le_antisymm (sSup_le hmmax) (le_sSup hmD)
    refine le_antisymm ?_ (iSup₂_le fun d hd ↦ inf_le_inf_left x (le_sSup hd))
    rw [hsup]
    exact le_iSup₂ (f := fun d _ ↦ x ⊓ d) m hmD

/-- Meet-continuity is preserved under order isomorphisms of complete lattices. -/
theorem of_orderIso {K L : Type*} [_root_.CompleteLattice K] [_root_.CompleteLattice L]
    (e : K ≃o L) [IsMeetContinuous K] : IsMeetContinuous L where
  inf_sSup_eq y D hne hD := by
    have hne' : (e.symm '' D).Nonempty := hne.image e.symm
    have hD' : DirectedOn (· ≤ ·) (e.symm '' D) :=
      directedOn_image.mpr (hD.mono fun _ _ h ↦ e.symm.monotone h)
    have h1 := IsMeetContinuous.inf_sSup_eq (e.symm y) hne' hD'
    have h2 := congrArg e h1
    rw [map_inf, e.apply_symm_apply] at h2
    have hsup_eq : e (sSup (e.symm '' D)) = sSup D := by
      refine le_antisymm (e.le_symm_apply.mp (sSup_le ?_)) (sSup_le fun d hd ↦ ?_)
      · rintro _ ⟨d, hd, rfl⟩
        exact e.symm.monotone (le_sSup hd)
      · exact e.symm_apply_le.mp (le_sSup ⟨d, hd, rfl⟩)
    rw [hsup_eq] at h2
    rw [h2]
    refine le_antisymm (e.le_symm_apply.mp (iSup₂_le fun w hw ↦ ?_))
      (iSup₂_le fun d hd ↦ ?_)
    · rcases hw with ⟨d, hd, rfl⟩
      have hmin : e.symm (y ⊓ d) = e.symm y ⊓ e.symm d := by
        refine le_antisymm (le_inf (e.symm.monotone inf_le_left) (e.symm.monotone inf_le_right))
          (e.le_symm_apply.mpr (le_inf ?_ ?_))
        · exact (e.monotone inf_le_left).trans (e.apply_symm_apply y).le
        · exact (e.monotone inf_le_right).trans (e.apply_symm_apply d).le
      rw [← hmin]
      exact e.symm.monotone (le_iSup₂ (f := fun d' _ ↦ y ⊓ d') d hd)
    · have hle : e.symm y ⊓ e.symm d ≤ ⨆ w ∈ e.symm '' D, e.symm y ⊓ w :=
        le_iSup₂ (f := fun w _ ↦ e.symm y ⊓ w) (e.symm d) ⟨d, hd, rfl⟩
      have hle' := e.monotone hle
      rw [map_inf, e.apply_symm_apply, e.apply_symm_apply] at hle'
      exact hle'

/-- Binary products of meet-continuous complete lattices are meet-continuous. -/
instance instProd {K L : Type*} [_root_.CompleteLattice K] [_root_.CompleteLattice L]
    [IsMeetContinuous K] [IsMeetContinuous L] : IsMeetContinuous (K × L) where
  inf_sSup_eq p D hne hD := by
    have hne₁ : (Prod.fst '' D).Nonempty := hne.image Prod.fst
    have hne₂ : (Prod.snd '' D).Nonempty := hne.image Prod.snd
    have hD₁ : DirectedOn (· ≤ ·) (Prod.fst '' D) :=
      directedOn_image.mpr (hD.mono fun _ _ h ↦ h.1)
    have hD₂ : DirectedOn (· ≤ ·) (Prod.snd '' D) :=
      directedOn_image.mpr (hD.mono fun _ _ h ↦ h.2)
    refine le_antisymm ?_ (iSup₂_le fun d hd ↦ inf_le_inf_left p (le_sSup hd))
    refine Prod.le_def.mpr ⟨?_, ?_⟩
    · change p.1 ⊓ sSup (Prod.fst '' D) ≤ (⨆ d ∈ D, p ⊓ d).1
      rw [IsMeetContinuous.inf_sSup_eq p.1 hne₁ hD₁]
      refine iSup₂_le fun a ha ↦ ?_
      rcases ha with ⟨d, hd, rfl⟩
      exact (le_iSup₂ (f := fun q _ ↦ p ⊓ q) d hd).1
    · change p.2 ⊓ sSup (Prod.snd '' D) ≤ (⨆ d ∈ D, p ⊓ d).2
      rw [IsMeetContinuous.inf_sSup_eq p.2 hne₂ hD₂]
      refine iSup₂_le fun b hb ↦ ?_
      rcases hb with ⟨d, hd, rfl⟩
      exact (le_iSup₂ (f := fun q _ ↦ p ⊓ q) d hd).2

/-- Arbitrary indexed products of meet-continuous complete lattices are meet-continuous. -/
instance instPi {ι : Type*} {K : ι → Type*} [∀ i, _root_.CompleteLattice (K i)]
    [∀ i, IsMeetContinuous (K i)] : IsMeetContinuous (∀ i, K i) where
  inf_sSup_eq x D hne hD := by
    refine le_antisymm ?_ (iSup₂_le fun d hd ↦ inf_le_inf_left x (le_sSup hd))
    intro i
    have hnei : ((fun f : ∀ j, K j ↦ f i) '' D).Nonempty := hne.image _
    have hDi : DirectedOn (· ≤ ·) ((fun f : ∀ j, K j ↦ f i) '' D) :=
      directedOn_image.mpr (hD.mono fun _ _ h ↦ h i)
    have hi : (x ⊓ sSup D) i = x i ⊓ sSup ((fun f : ∀ j, K j ↦ f i) '' D) := by
      rw [Pi.inf_apply, sSup_apply, sSup_image, iSup_subtype']
    rw [hi, IsMeetContinuous.inf_sSup_eq (x i) hnei hDi]
    refine iSup₂_le fun a ha ↦ ?_
    rcases ha with ⟨d, hd, rfl⟩
    have hle := le_iSup₂ (f := fun q _ ↦ x ⊓ q) d hd
    exact hle i

end IsMeetContinuous

/-- Every powerset `Set α` is a meet-continuous complete lattice. -/
theorem isMeetContinuous_set (α : Type*) : IsMeetContinuous (Set α) :=
  inferInstance

end CompleteLattice

/-! ### Canonical Positive and Negative Witnesses (`Set α` and `Order.FiniteOrUniv α`) -/

namespace Order

namespace FiniteOrUniv

/-- When `α` is countable, `Order.FiniteOrUniv α` is countable via injection into
`Option (Finset α)`. -/
instance instCountable {α : Type*} [Countable α] : Countable (FiniteOrUniv α) := by
  classical
  refine Function.Injective.countable
    (f := fun a : FiniteOrUniv α ↦
      if h : (a : Set α).Finite then some h.toFinset else none) ?_
  intro a b hab
  dsimp only at hab
  by_cases ha : (a : Set α).Finite <;> by_cases hb : (b : Set α).Finite
  · simp only [ha, hb, ↓reduceDIte, Option.some.injEq] at hab
    apply Subtype.ext
    ext x
    have h := Finset.ext_iff.mp hab x
    simpa only [Set.Finite.mem_toFinset] using h
  · simp only [ha, hb, ↓reduceDIte, reduceCtorEq] at hab
  · simp only [ha, hb, ↓reduceDIte, reduceCtorEq] at hab
  · exact Subtype.ext ((a.2.resolve_left ha).trans (b.2.resolve_left hb).symm)

/-- When `α` is nonempty, `Order.FiniteOrUniv α` is nontrivial (`⊥ ≠ ⊤`). -/
instance instNontrivial {α : Type*} [Nonempty α] : Nontrivial (FiniteOrUniv α) where
  exists_pair_ne := ⟨⊥, ⊤, fun h ↦ Set.empty_ne_univ (congrArg Subtype.val h)⟩

/-- Complete lattice structure on `Order.FiniteOrUniv α` ($\mathrm{Fin}(\alpha) \cup \{\alpha\}$
ordered by inclusion), extending its existing `DistribLattice` and `BoundedOrder` instances. -/
noncomputable instance instCompleteLattice (α : Type*) : CompleteLattice (FiniteOrUniv α) where
  toLattice := (instDistribLattice α).toLattice
  top := (instBoundedOrder α).top
  bot := (instBoundedOrder α).bot
  le_top := (instBoundedOrder α).le_top
  bot_le := (instBoundedOrder α).bot_le
  sSup S := by
    classical
    exact if h : (⋃ s ∈ S, (s : Set α)).Finite then ⟨⋃ s ∈ S, (s : Set α), Or.inl h⟩
      else ⟨Set.univ, Or.inr rfl⟩
  sInf S := by
    classical
    exact if h : ∃ s ∈ S, (s : Set α).Finite then
      ⟨⋂ s ∈ S, (s : Set α), Or.inl (by
        obtain ⟨s₀, hs₀S, hs₀fin⟩ := h
        exact hs₀fin.subset (Set.biInter_subset_of_mem hs₀S))⟩
    else ⟨Set.univ, Or.inr rfl⟩
  isLUB_sSup S := by
    classical
    refine ⟨fun a haS ↦ ?_, fun b hb ↦ ?_⟩
    · rw [← coe_le_coe]
      change (a : Set α) ⊆ ↑(if h : (⋃ s ∈ S, (s : Set α)).Finite then
        (⟨⋃ s ∈ S, (s : Set α), Or.inl h⟩ : FiniteOrUniv α) else ⟨Set.univ, Or.inr rfl⟩)
      split_ifs with hfin
      · exact Set.subset_biUnion_of_mem haS
      · exact Set.subset_univ _
    · rw [← coe_le_coe]
      change ↑(if h : (⋃ s ∈ S, (s : Set α)).Finite then
        (⟨⋃ s ∈ S, (s : Set α), Or.inl h⟩ : FiniteOrUniv α) else ⟨Set.univ, Or.inr rfl⟩) ⊆
        (b : Set α)
      split_ifs with hfin
      · exact Set.iUnion₂_subset hb
      · by_contra hnot
        rcases b.2 with hbfin | hbuniv
        · exact hfin (hbfin.subset (Set.iUnion₂_subset hb))
        · exact hnot (fun x _ ↦ by rw [hbuniv]; trivial)
  isGLB_sInf S := by
    classical
    refine ⟨fun a haS ↦ ?_, fun b hb ↦ ?_⟩
    · rw [← coe_le_coe]
      change ↑(if h : ∃ s ∈ S, (s : Set α).Finite then
        (⟨⋂ s ∈ S, (s : Set α), Or.inl (by
          obtain ⟨s₀, hs₀S, hs₀fin⟩ := h
          exact hs₀fin.subset (Set.biInter_subset_of_mem hs₀S))⟩ : FiniteOrUniv α)
        else ⟨Set.univ, Or.inr rfl⟩) ⊆ (a : Set α)
      split_ifs with hex
      · exact Set.biInter_subset_of_mem haS
      · push Not at hex
        have ha_univ : (a : Set α) = Set.univ := a.2.resolve_left (hex a haS)
        exact fun x _ ↦ by rw [ha_univ]; trivial
    · rw [← coe_le_coe]
      change (b : Set α) ⊆ ↑(if h : ∃ s ∈ S, (s : Set α).Finite then
        (⟨⋂ s ∈ S, (s : Set α), Or.inl (by
          obtain ⟨s₀, hs₀S, hs₀fin⟩ := h
          exact hs₀fin.subset (Set.biInter_subset_of_mem hs₀S))⟩ : FiniteOrUniv α)
        else ⟨Set.univ, Or.inr rfl⟩)
      split_ifs with hex
      · exact Set.subset_iInter₂ hb
      · exact Set.subset_univ _

end FiniteOrUniv

end Order

namespace CompleteLattice

open Order (FiniteOrUniv)

/-- When `α` is finite, `Order.FiniteOrUniv α` is finite and therefore meet-continuous. -/
theorem isMeetContinuous_finiteOrUniv_of_finite {α : Type*} [Finite α] :
    IsMeetContinuous (FiniteOrUniv α) := by
  have : Finite (FiniteOrUniv α) :=
    Finite.of_injective (fun a : FiniteOrUniv α ↦ (a : Set α)) Subtype.coe_injective
  exact IsMeetContinuous.of_finite

/-- For any infinite type `α`, the complete lattice `Order.FiniteOrUniv α` is not
meet-continuous. -/
theorem not_isMeetContinuous_finiteOrUniv {α : Type*} [Infinite α] :
    ¬ IsMeetContinuous (FiniteOrUniv α) := by
  classical
  intro hmc
  let f : ℕ ↪ α := Infinite.natEmbedding α
  let p : ℕ → FiniteOrUniv α :=
    fun n ↦ ⟨((Finset.range (n + 1)).image (fun k ↦ f (2 * k)) : Set α),
      Or.inl (Finset.finite_toSet _)⟩
  have hmono : Monotone p := by
    intro m n hmn
    rw [← FiniteOrUniv.coe_le_coe]
    intro x hx
    simp only [p, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx ⊢
    obtain ⟨k, hk, rfl⟩ := hx
    exact ⟨k, Nat.lt_of_lt_of_le hk (Nat.succ_le_succ hmn), rfl⟩
  have hsup : (⨆ n, p n) = ⊤ := by
    refine eq_top_iff.mpr ?_
    by_contra hnot
    have hnot_univ : ((⨆ n, p n : FiniteOrUniv α) : Set α) ≠ Set.univ :=
      fun heq ↦ hnot (FiniteOrUniv.coe_le_coe.mp fun x _ ↦ by rw [heq]; trivial)
    have hfin : ((⨆ n, p n : FiniteOrUniv α) : Set α).Finite :=
      (⨆ n, p n).2.resolve_right hnot_univ
    let g : ℕ → ((⨆ n, p n : FiniteOrUniv α) : Set α) := fun k ↦
      ⟨f (2 * k), (FiniteOrUniv.coe_le_coe.mpr (le_iSup p k)) (by
        simp only [p, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
        exact ⟨k, Nat.lt_succ_self k, rfl⟩)⟩
    have hg_inj : Function.Injective g := by
      intro i j hij
      have hfeq : f (2 * i) = f (2 * j) := congrArg Subtype.val hij
      have h2 := f.injective hfeq
      omega
    have : Finite ((⨆ n, p n : FiniteOrUniv α) : Set α) := hfin.to_subtype
    have : Finite ℕ := Finite.of_injective g hg_inj
    exact not_finite ℕ
  let x : FiniteOrUniv α := FiniteOrUniv.singleton (f 1)
  have heq := hmc.inf_iSup_eq x hmono.directed_le
  rw [hsup, inf_top_eq] at heq
  have hzero : ∀ n, x ⊓ p n = ⊥ := by
    intro n
    rw [← FiniteOrUniv.coe_inj, FiniteOrUniv.coe_inf, FiniteOrUniv.coe_bot]
    ext a
    simp only [x, FiniteOrUniv.coe_singleton, p, Finset.coe_image, Finset.coe_range,
      Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_image, Set.mem_Iio,
      Set.mem_empty_iff_false, iff_false, not_and]
    rintro rfl ⟨k, _, h2k⟩
    have hk1 := f.injective h2k
    omega
  simp_rw [hzero, iSup_const] at heq
  have h1 : f 1 ∈ (x : Set α) := Set.mem_singleton (f 1)
  rw [heq, FiniteOrUniv.coe_bot] at h1
  exact h1

/-- `Order.FiniteOrUniv α` is meet-continuous if and only if `α` is finite. -/
theorem isMeetContinuous_finiteOrUniv_iff_finite {α : Type*} :
    IsMeetContinuous (FiniteOrUniv α) ↔ Finite α := by
  constructor
  · intro hmc
    by_contra hinf
    have : Infinite α := not_finite_iff_infinite.mp hinf
    exact not_isMeetContinuous_finiteOrUniv hmc
  · intro _
    exact isMeetContinuous_finiteOrUniv_of_finite

end CompleteLattice
