module

public import PaperLib.SetTheory.IteratedProperForcing.LaverDefinability

/-!
# Universe Bridges for Laver's First-Order Predicates

Equivalence between the first-order predicates of `LaverDefinability` evaluated in `Set.univ`
and their standard mathematical counterparts in ZFC:

1. **Cardinality and transitive-closure bridges**: `exists_isZFInj_iff`, `exists_isZFBij_iff`,
   `isCardIn_univ_iff`, `isUncountableCardIn_univ_iff`, and `hasSmallTCIn_univ_iff`.
2. **Fine normal ultrafilter and collapse-witness bridge**: `smallSubsetsZFSet`,
   `isSmallSubsetsSetIn_univ_iff`, and the full equivalence `guessedByFineNormalIn_univ_iff`
   connecting `LaverDef.GuessedByFineNormalIn Set.univ` with the existence of a fine normal
   ultrafilter `U` on `Cardinal.SmallSubsets α lam` whose collapsed ultrapower embedding satisfies
   `ZFSet.pair α.ord.toZFSet x ∈ Ultrafilter.ultEmbed U hwf F`.

## Main declarations

- `LaverDef.exists_isZFInj_iff`, `LaverDef.exists_isZFBij_iff`,
  `LaverDef.isCardIn_univ_iff`, `LaverDef.isUncountableCardIn_univ_iff`,
  `LaverDef.hasSmallTCIn_univ_iff`.
- `LaverDef.smallSubsetsZFSet`, `LaverDef.isSmallSubsetsSetIn_univ_iff`,
  `LaverDef.guessedByFineNormalIn_univ_iff`.
-/

@[expose] public section

universe u

open scoped Cardinal Ordinal
open Cardinal Ordinal Ultrafilter

namespace LaverDef

private noncomputable def toOrd {o : Ordinal.{u}} (x : o.ToType) : Ordinal.{u} :=
  ((Ordinal.ToType.mk (o := o)).symm x).1

private noncomputable abbrev mkOrd {o : Ordinal.{u}} (a : Ordinal.{u}) (ha : a < o) : o.ToType :=
  Ordinal.ToType.mk ⟨a, ha⟩

private lemma toOrd_lt {o : Ordinal.{u}} (x : o.ToType) : toOrd x < o :=
  ((Ordinal.ToType.mk (o := o)).symm x).2

@[simp] private lemma toOrd_mk {o a : Ordinal.{u}} (ha : a < o) :
    toOrd (mkOrd a ha) = a := by simp [toOrd]

private lemma toOrd_injective {o : Ordinal.{u}} : Function.Injective (toOrd (o := o)) :=
  fun _ _ h ↦ (Ordinal.ToType.mk (o := o)).symm.injective (Subtype.ext h)

private lemma mk_shrink_eq_card (x : ZFSet.{u}) : #(Shrink.{u} x) = x.card :=
  Cardinal.lift_inj.mp ((Cardinal.lift_mk_shrink''.{u + 1, u} x).trans ZFSet.cardinalMk_coe_sort)

/-! ### 1. Cardinal, Injection, Bijection, and Transitive-Closure Bridges -/

section CardinalBridges

/-- Set-theoretic injections `A ↪ B` exist iff `A.card ≤ B.card`. -/
theorem exists_isZFInj_iff {A B : ZFSet.{u}} :
    (∃ f : ZFSet.{u}, IsZFInj A B f) ↔ A.card ≤ B.card := by
  classical
  constructor
  · rintro ⟨f, hf⟩
    let φ : Shrink.{u} A → Shrink.{u} B := fun a ↦
      let ha := ((equivShrink.{u} A).symm a).2
      let b := Classical.choose (hf.1.2 _ ha)
      equivShrink.{u} B ⟨b, (Classical.choose_spec (hf.1.2 _ ha)).1⟩
    have hφ_inj : Function.Injective φ := fun a₁ a₂ hEq ↦ by
      have h1 := Classical.choose_spec (hf.1.2 _ ((equivShrink.{u} A).symm a₁).2)
      have h2 := Classical.choose_spec (hf.1.2 _ ((equivShrink.{u} A).symm a₂).2)
      have hbEq : Classical.choose (hf.1.2 _ ((equivShrink.{u} A).symm a₁).2) =
          Classical.choose (hf.1.2 _ ((equivShrink.{u} A).symm a₂).2) :=
        congrArg Subtype.val ((equivShrink.{u} B).injective hEq)
      have hval := hf.2 _ ((equivShrink.{u} A).symm a₁).2 _ ((equivShrink.{u} A).symm a₂).2 _
        h1.1 h1.2.1 (hbEq ▸ h2.2.1)
      exact (equivShrink.{u} A).symm.injective (Subtype.ext hval)
    rw [← mk_shrink_eq_card A, ← mk_shrink_eq_card B]
    exact Cardinal.mk_le_of_injective hφ_inj
  · intro hle
    rw [← mk_shrink_eq_card A, ← mk_shrink_eq_card B] at hle
    obtain ⟨ι⟩ := (Cardinal.le_def _ _).mp hle
    let f : ZFSet.{u} := ZFSet.iUnion fun a : Shrink.{u} A ↦
      {ZFSet.pair ((equivShrink.{u} A).symm a).1 ((equivShrink.{u} B).symm (ι a)).1}
    have hf_mem : ∀ {x y : ZFSet.{u}}, ZFSet.pair x y ∈ f ↔
        ∃ a : Shrink.{u} A,
          x = ((equivShrink.{u} A).symm a).1 ∧ y = ((equivShrink.{u} B).symm (ι a)).1 :=
      fun {x y} ↦ by
        simp only [f, ZFSet.mem_iUnion, ZFSet.mem_singleton]
        exact ⟨fun ⟨a, hp⟩ ↦ ⟨a, ZFSet.pair_injective hp⟩,
          fun ⟨a, h1, h2⟩ ↦ ⟨a, by rw [h1, h2]⟩⟩
    refine ⟨f, ⟨fun p hp ↦ ?_, fun a ha ↦ ?_⟩, fun a₁ _ a₂ _ b _ h1 h2 ↦ ?_⟩
    · obtain ⟨s, hs⟩ := ZFSet.mem_iUnion.mp hp
      exact ⟨_, ((equivShrink.{u} A).symm s).2, _, ((equivShrink.{u} B).symm (ι s)).2,
        ZFSet.mem_singleton.mp hs⟩
    · let s := equivShrink.{u} A ⟨a, ha⟩
      refine ⟨((equivShrink.{u} B).symm (ι s)).1, ((equivShrink.{u} B).symm (ι s)).2,
        hf_mem.mpr ⟨s, by simp [s], rfl⟩, fun b' _ hb' ↦ ?_⟩
      obtain ⟨s', hs1, hs2⟩ := hf_mem.mp hb'
      have hsEq : s' = s := (equivShrink.{u} A).symm.injective (Subtype.ext (by
        simpa [s] using hs1.symm))
      rw [hs2, hsEq]
    · obtain ⟨s₁, ha₁, hb₁⟩ := hf_mem.mp h1
      obtain ⟨s₂, ha₂, hb₂⟩ := hf_mem.mp h2
      have hsEq : s₁ = s₂ := ι.injective ((equivShrink.{u} B).symm.injective
        (Subtype.ext (hb₁.symm.trans hb₂)))
      rw [ha₁, ha₂, hsEq]

/-- Set-theoretic bijections `A ≃ B` exist iff `A.card = B.card`. -/
theorem exists_isZFBij_iff {A B : ZFSet.{u}} :
    (∃ f : ZFSet.{u}, IsZFBij A B f) ↔ A.card = B.card := by
  classical
  constructor
  · rintro ⟨f, hf⟩
    let φ : Shrink.{u} A → Shrink.{u} B := fun a ↦
      let ha := ((equivShrink.{u} A).symm a).2
      let b := Classical.choose (hf.1.1.2 _ ha)
      equivShrink.{u} B ⟨b, (Classical.choose_spec (hf.1.1.2 _ ha)).1⟩
    have hφ_inj : Function.Injective φ := fun a₁ a₂ hEq ↦ by
      have h1 := Classical.choose_spec (hf.1.1.2 _ ((equivShrink.{u} A).symm a₁).2)
      have h2 := Classical.choose_spec (hf.1.1.2 _ ((equivShrink.{u} A).symm a₂).2)
      have hbEq : Classical.choose (hf.1.1.2 _ ((equivShrink.{u} A).symm a₁).2) =
          Classical.choose (hf.1.1.2 _ ((equivShrink.{u} A).symm a₂).2) :=
        congrArg Subtype.val ((equivShrink.{u} B).injective hEq)
      have hval := hf.1.2 _ ((equivShrink.{u} A).symm a₁).2 _ ((equivShrink.{u} A).symm a₂).2 _
        h1.1 h1.2.1 (hbEq ▸ h2.2.1)
      exact (equivShrink.{u} A).symm.injective (Subtype.ext hval)
    have hφ_surj : Function.Surjective φ := fun b ↦ by
      obtain ⟨a, ha, hab⟩ := hf.2 _ ((equivShrink.{u} B).symm b).2
      refine ⟨equivShrink.{u} A ⟨a, ha⟩, ?_⟩
      have hspec := Classical.choose_spec
        (hf.1.1.2 _ ((equivShrink.{u} A).symm (equivShrink.{u} A ⟨a, ha⟩)).2)
      have hmem : ZFSet.pair ((equivShrink.{u} A).symm (equivShrink.{u} A ⟨a, ha⟩)).1
          ((equivShrink.{u} B).symm b).1 ∈ f := by simpa using hab
      have hEq := hspec.2.2 _ ((equivShrink.{u} B).symm b).2 hmem
      dsimp only [φ]
      have hsub : (⟨Classical.choose
          (hf.1.1.2 _ ((equivShrink.{u} A).symm (equivShrink.{u} A ⟨a, ha⟩)).2),
          hspec.1⟩ : B) = (equivShrink.{u} B).symm b := Subtype.ext hEq.symm
      rw [hsub]
      simp
    rw [← mk_shrink_eq_card A, ← mk_shrink_eq_card B]
    exact Cardinal.mk_congr (Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩)
  · intro hEq
    rw [← mk_shrink_eq_card A, ← mk_shrink_eq_card B] at hEq
    obtain ⟨e⟩ := Cardinal.eq.mp hEq
    let f : ZFSet.{u} := ZFSet.iUnion fun a : Shrink.{u} A ↦
      {ZFSet.pair ((equivShrink.{u} A).symm a).1 ((equivShrink.{u} B).symm (e a)).1}
    have hf_mem : ∀ {x y : ZFSet.{u}}, ZFSet.pair x y ∈ f ↔
        ∃ a : Shrink.{u} A,
          x = ((equivShrink.{u} A).symm a).1 ∧ y = ((equivShrink.{u} B).symm (e a)).1 :=
      fun {x y} ↦ by
        simp only [f, ZFSet.mem_iUnion, ZFSet.mem_singleton]
        exact ⟨fun ⟨a, hp⟩ ↦ ⟨a, ZFSet.pair_injective hp⟩,
          fun ⟨a, h1, h2⟩ ↦ ⟨a, by rw [h1, h2]⟩⟩
    refine ⟨f, ⟨⟨fun p hp ↦ ?_, fun a ha ↦ ?_⟩, fun a₁ _ a₂ _ b _ h1 h2 ↦ ?_⟩, fun b hb ↦ ?_⟩
    · obtain ⟨s, hs⟩ := ZFSet.mem_iUnion.mp hp
      exact ⟨_, ((equivShrink.{u} A).symm s).2, _, ((equivShrink.{u} B).symm (e s)).2,
        ZFSet.mem_singleton.mp hs⟩
    · let s := equivShrink.{u} A ⟨a, ha⟩
      refine ⟨((equivShrink.{u} B).symm (e s)).1, ((equivShrink.{u} B).symm (e s)).2,
        hf_mem.mpr ⟨s, by simp [s], rfl⟩, fun b' _ hb' ↦ ?_⟩
      obtain ⟨s', hs1, hs2⟩ := hf_mem.mp hb'
      have hsEq : s' = s := (equivShrink.{u} A).symm.injective (Subtype.ext (by
        simpa [s] using hs1.symm))
      rw [hs2, hsEq]
    · obtain ⟨s₁, ha₁, hb₁⟩ := hf_mem.mp h1
      obtain ⟨s₂, ha₂, hb₂⟩ := hf_mem.mp h2
      have hsEq : s₁ = s₂ := e.injective ((equivShrink.{u} B).symm.injective
        (Subtype.ext (hb₁.symm.trans hb₂)))
      rw [ha₁, ha₂, hsEq]
    · let s := e.symm (equivShrink.{u} B ⟨b, hb⟩)
      refine ⟨((equivShrink.{u} A).symm s).1, ((equivShrink.{u} A).symm s).2,
        hf_mem.mpr ⟨s, rfl, by simp [s]⟩⟩

/-- `IsCardIn Set.univ c` holds iff `c = κ.ord.toZFSet` for some cardinal `κ`. -/
theorem isCardIn_univ_iff {c : ZFSet.{u}} :
    IsCardIn Set.univ c ↔ ∃ κ : Cardinal.{u}, c = κ.ord.toZFSet := by
  constructor
  · rintro ⟨hord, hnb⟩
    let κ : Cardinal.{u} := c.rank.card
    refine ⟨κ, ?_⟩
    have hle : κ.ord ≤ c.rank := Cardinal.ord_card_le c.rank
    rcases hle.eq_or_lt with hEq | hlt
    · rw [hEq, hord.toZFSet_rank_eq]
    · exfalso
      have hmem : κ.ord.toZFSet ∈ c := by
        rw [← hord.toZFSet_rank_eq]
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt
      have hcard : κ.ord.toZFSet.card = c.card := by
        rw [Ordinal.card_toZFSet, Cardinal.card_ord, ← hord.toZFSet_rank_eq, Ordinal.card_toZFSet]
      obtain ⟨f, hf⟩ := exists_isZFBij_iff.mpr hcard
      exact hnb _ hmem ⟨f, trivial, hf⟩
  · rintro ⟨κ, rfl⟩
    refine ⟨ZFSet.isOrdinal_toZFSet κ.ord, fun β hβ ⟨f, _, hf⟩ ↦ ?_⟩
    obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβ
    have hcard := exists_isZFBij_iff.mp ⟨f, hf⟩
    rw [Ordinal.card_toZFSet, Ordinal.card_toZFSet, Cardinal.card_ord] at hcard
    exact (Cardinal.lt_ord.mp hα).ne hcard

/-- `IsUncountableCardIn Set.univ c` holds iff `c = κ.ord.toZFSet` for some `κ > ℵ₀`. -/
theorem isUncountableCardIn_univ_iff {c : ZFSet.{u}} :
    IsUncountableCardIn Set.univ c ↔ ∃ κ : Cardinal.{u}, ℵ₀ < κ ∧ c = κ.ord.toZFSet := by
  constructor
  · rintro ⟨hcard, w, hwc, hw_ord, ⟨z, hzw, rfl⟩, hlim⟩
    obtain ⟨κ, rfl⟩ := isCardIn_univ_iff.mp hcard
    obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hwc
    have hnat : ∀ n : ℕ, (n : Ordinal.{u}) < o := by
      intro n
      induction n with
      | zero =>
        rw [Nat.cast_zero, ← Ordinal.toZFSet_mem_toZFSet_iff, Ordinal.toZFSet_zero]
        exact hzw
      | succ n ih =>
        obtain ⟨β, hβw, hnβ⟩ := hlim (n : Ordinal.{u}).toZFSet
          (Ordinal.toZFSet_mem_toZFSet_iff.mpr ih)
        obtain ⟨b, hbo, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβw
        have hlt : (n : Ordinal.{u}) < b := Ordinal.toZFSet_mem_toZFSet_iff.mp hnβ
        have hle : ((n + 1 : ℕ) : Ordinal.{u}) ≤ b := by
          rw [Nat.cast_succ, ← Order.succ_eq_add_one]
          exact Order.succ_le_of_lt hlt
        exact hle.trans_lt hbo
    have hωo : Ordinal.omega0 ≤ o := Ordinal.omega0_le.mpr fun n ↦ (hnat n).le
    refine ⟨κ, ?_, rfl⟩
    rw [← Cardinal.ord_lt_ord, Cardinal.ord_aleph0]
    exact hωo.trans_lt ho
  · rintro ⟨κ, hω, rfl⟩
    have hωlt : Ordinal.omega0 < κ.ord := by
      rw [← Cardinal.ord_aleph0]; exact Cardinal.ord_lt_ord.mpr hω
    have hzero : (∅ : ZFSet.{u}) ∈ Ordinal.omega0.toZFSet := by
      rw [← Ordinal.toZFSet_zero]
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 0)
    refine ⟨isCardIn_univ_iff.mpr ⟨κ, rfl⟩, Ordinal.omega0.toZFSet,
      Ordinal.toZFSet_mem_toZFSet_iff.mpr hωlt, ZFSet.isOrdinal_toZFSet _,
      ⟨∅, hzero, rfl⟩, fun α hα ↦ ?_⟩
    obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hα
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp ha
    refine ⟨((n + 1 : ℕ) : Ordinal.{u}).toZFSet,
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 (n + 1)),
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (by simp)⟩

/-- `HasSmallTCIn Set.univ lam.ord.toZFSet x` holds iff `x.transitiveClosure.card ≤ lam`. -/
theorem hasSmallTCIn_univ_iff {lam : Cardinal.{u}} (hlam : ℵ₀ ≤ lam) {x : ZFSet.{u}} :
    HasSmallTCIn Set.univ lam.ord.toZFSet x ↔ x.transitiveClosure.card ≤ lam := by
  constructor
  · rintro ⟨T, _, hT, hxT, f, _, hf⟩
    have hsub : x.transitiveClosure ⊆ T :=
      ZFSet.transitiveClosure_subset hT fun z hz ↦ hT.mem_trans hz hxT
    calc x.transitiveClosure.card ≤ T.card := ZFSet.card_mono hsub
      _ ≤ lam.ord.toZFSet.card := exists_isZFInj_iff.mp ⟨f, hf⟩
      _ = lam := by rw [Ordinal.card_toZFSet, Cardinal.card_ord]
  · intro hcard
    let T : ZFSet.{u} := insert x x.transitiveClosure
    have hT_card : T.card ≤ lam.ord.toZFSet.card := by
      rw [Ordinal.card_toZFSet, Cardinal.card_ord]
      calc T.card ≤ x.transitiveClosure.card + 1 := ZFSet.card_insert_le
        _ ≤ lam + 1 := add_le_add_left hcard 1
        _ = lam := Cardinal.add_eq_left hlam (one_le_aleph0.trans hlam)
    obtain ⟨f, hf⟩ := exists_isZFInj_iff.mpr hT_card
    exact ⟨T, trivial, isTransitive_insert_transitiveClosure x, ZFSet.mem_insert_iff.mpr (.inl rfl),
      f, trivial, hf⟩

end CardinalBridges

/-! ### 2. Fine Normal Ultrafilter and Guessing-Witness Bridge -/

section GuessingBridge

/-- The canonical ZFSet realization of `Cardinal.SmallSubsets α lam`. -/
noncomputable def smallSubsetsZFSet (α lam : Cardinal.{u}) : ZFSet.{u} :=
  ZFSet.iUnion fun s : Cardinal.SmallSubsets α lam ↦ {ZFSet.ofOrdinalSub lam.ord s.1}

@[simp]
theorem mem_smallSubsetsZFSet_iff {α lam : Cardinal.{u}} {s : ZFSet.{u}} :
    s ∈ smallSubsetsZFSet α lam ↔
      ∃ x : Cardinal.SmallSubsets α lam, s = ZFSet.ofOrdinalSub lam.ord x.1 := by
  simp only [smallSubsetsZFSet, ZFSet.mem_iUnion, ZFSet.mem_singleton]

/-- `ZFSet.ofOrdinalSub o` is injective on subsets of `o.ToType`. -/
theorem ofOrdinalSub_injective {o : Ordinal.{u}} :
    Function.Injective (ZFSet.ofOrdinalSub o) := by
  intro X Y hEq
  ext a
  have hmem : (toOrd a).toZFSet ∈ ZFSet.ofOrdinalSub o X ↔
      (toOrd a).toZFSet ∈ ZFSet.ofOrdinalSub o Y := by rw [hEq]
  simp only [ZFSet.mem_ofOrdinalSub_iff] at hmem
  constructor
  · intro ha
    obtain ⟨b, hb, hba⟩ := hmem.mp ⟨a, ha, rfl⟩
    have : b = a := toOrd_injective (Ordinal.toZFSet_injective hba.symm)
    exact this ▸ hb
  · intro ha
    obtain ⟨b, hb, hba⟩ := hmem.mpr ⟨a, ha, rfl⟩
    have : b = a := toOrd_injective (Ordinal.toZFSet_injective hba.symm)
    exact this ▸ hb

/-- In `Set.univ`, `IsSmallSubsetsSetIn` uniquely characterizes `smallSubsetsZFSet α lam`. -/
theorem isSmallSubsetsSetIn_univ_iff {α lam : Cardinal.{u}} {pSet : ZFSet.{u}} :
    IsSmallSubsetsSetIn Set.univ α.ord.toZFSet lam.ord.toZFSet pSet ↔
      pSet = smallSubsetsZFSet α lam := by
  have hchar : ∀ s : ZFSet.{u},
      (s ⊆ lam.ord.toZFSet ∧ ∃ β ∈ α.ord.toZFSet, ∃ b : ZFSet.{u}, IsZFBij β s b) ↔
        s ∈ smallSubsetsZFSet α lam := fun s ↦ by
    rw [mem_smallSubsetsZFSet_iff]
    constructor
    · rintro ⟨hsub, β, hβ, b, hb⟩
      obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβ
      have hscard : s.card < α := by
        have hEq := (exists_isZFBij_iff.mp ⟨b, hb⟩).symm
        rw [Ordinal.card_toZFSet] at hEq
        exact hEq ▸ Cardinal.lt_ord.mp hγ
      let X : Set lam.ord.ToType := {a | (toOrd a).toZFSet ∈ s}
      have hXcard : #X < α := by
        let ι : X → Shrink.{u} s := fun a ↦ equivShrink.{u} s ⟨(toOrd a.1).toZFSet, a.2⟩
        have hι : Function.Injective ι := fun a₁ a₂ h ↦ Subtype.ext <| toOrd_injective <|
          Ordinal.toZFSet_injective <| congrArg Subtype.val ((equivShrink.{u} s).injective h)
        exact ((Cardinal.mk_le_of_injective hι).trans_eq (mk_shrink_eq_card s)).trans_lt hscard
      refine ⟨⟨X, hXcard⟩, ZFSet.ext fun z ↦ ?_⟩
      rw [ZFSet.mem_ofOrdinalSub_iff]
      constructor
      · intro hz
        obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (hsub hz)
        exact ⟨mkOrd o ho, by simpa [X] using hz, by simp⟩
      · rintro ⟨a, ha, rfl⟩
        exact ha
    · rintro ⟨x, rfl⟩
      refine ⟨fun z hz ↦ ?_, ?_⟩
      · obtain ⟨a, _, rfl⟩ := ZFSet.mem_ofOrdinalSub_iff.mp hz
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (toOrd_lt a)
      · have hcard_lt : (ZFSet.ofOrdinalSub lam.ord x.1).card < α := by
          let ι : Shrink.{u} (ZFSet.ofOrdinalSub lam.ord x.1) → x.1 := fun y ↦
            have hex := ZFSet.mem_ofOrdinalSub_iff.mp ((equivShrink.{u} _).symm y).2
            ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩
          have hι : Function.Injective ι := fun y₁ y₂ h ↦ by
            have h1 := (Classical.choose_spec (ZFSet.mem_ofOrdinalSub_iff.mp
              ((equivShrink.{u} _).symm y₁).2)).2
            have h2 := (Classical.choose_spec (ZFSet.mem_ofOrdinalSub_iff.mp
              ((equivShrink.{u} _).symm y₂).2)).2
            have hc : Classical.choose (ZFSet.mem_ofOrdinalSub_iff.mp
                ((equivShrink.{u} _).symm y₁).2) =
                Classical.choose (ZFSet.mem_ofOrdinalSub_iff.mp
                ((equivShrink.{u} _).symm y₂).2) := congrArg Subtype.val h
            exact (equivShrink.{u} _).symm.injective (Subtype.ext (h1.trans (hc ▸ h2.symm)))
          rw [← mk_shrink_eq_card]
          exact (Cardinal.mk_le_of_injective hι).trans_lt x.2
        let β := (ZFSet.ofOrdinalSub lam.ord x.1).card.ord.toZFSet
        have hβ : β ∈ α.ord.toZFSet :=
          Ordinal.toZFSet_mem_toZFSet_iff.mpr (Cardinal.ord_lt_ord.mpr hcard_lt)
        have hcardEq : β.card = (ZFSet.ofOrdinalSub lam.ord x.1).card := by
          simp [β, Ordinal.card_toZFSet]
        obtain ⟨b, hb⟩ := exists_isZFBij_iff.mpr hcardEq
        exact ⟨β, hβ, b, hb⟩
  constructor
  · intro h
    ext s
    rw [← hchar s]
    simpa only [Set.mem_univ, true_and, exists_prop] using h s trivial
  · rintro rfl s _
    simpa only [Set.mem_univ, true_and, exists_prop] using (hchar s).symm

/-- Embed a subset `A : Set (SmallSubsets α lam)` as a subset of `smallSubsetsZFSet α lam`. -/
noncomputable def toZFSetSub {α lam : Cardinal.{u}}
    (A : Set (Cardinal.SmallSubsets α lam)) : ZFSet.{u} :=
  ZFSet.iUnion fun x : A ↦ {ZFSet.ofOrdinalSub lam.ord x.1.1}

@[simp]
theorem mem_toZFSetSub_iff {α lam : Cardinal.{u}} {A : Set (Cardinal.SmallSubsets α lam)}
    {s : ZFSet.{u}} :
    s ∈ toZFSetSub A ↔ ∃ x ∈ A, s = ZFSet.ofOrdinalSub lam.ord x.1 := by
  simp only [toZFSetSub, ZFSet.mem_iUnion, ZFSet.mem_singleton]
  exact ⟨fun ⟨⟨x, hx⟩, h⟩ ↦ ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ ↦ ⟨⟨x, hx⟩, h⟩⟩

theorem ofOrdinalSub_mem_toZFSetSub_iff {α lam : Cardinal.{u}}
    {A : Set (Cardinal.SmallSubsets α lam)} {x : Cardinal.SmallSubsets α lam} :
    ZFSet.ofOrdinalSub lam.ord x.1 ∈ toZFSetSub A ↔ x ∈ A := by
  rw [mem_toZFSetSub_iff]
  exact ⟨fun ⟨y, hy, hEq⟩ ↦ (Subtype.ext (ofOrdinalSub_injective hEq)) ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

theorem toZFSetSub_subset {α lam : Cardinal.{u}} (A : Set (Cardinal.SmallSubsets α lam)) :
    toZFSetSub A ⊆ smallSubsetsZFSet α lam := fun _ hs ↦ by
  obtain ⟨x, _, rfl⟩ := mem_toZFSetSub_iff.mp hs
  exact mem_smallSubsetsZFSet_iff.mpr ⟨x, rfl⟩

theorem toZFSetSub_mono {α lam : Cardinal.{u}} {A B : Set (Cardinal.SmallSubsets α lam)}
    (h : A ⊆ B) : toZFSetSub A ⊆ toZFSetSub B := fun _ hs ↦ by
  obtain ⟨x, hx, rfl⟩ := mem_toZFSetSub_iff.mp hs
  exact mem_toZFSetSub_iff.mpr ⟨x, h hx, rfl⟩

theorem toZFSetSub_eq_of_subset {α lam : Cardinal.{u}} {B : ZFSet.{u}}
    (hB : B ⊆ smallSubsetsZFSet α lam) :
    toZFSetSub {x : Cardinal.SmallSubsets α lam | ZFSet.ofOrdinalSub lam.ord x.1 ∈ B} = B := by
  ext s
  rw [mem_toZFSetSub_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx
  · intro hs
    obtain ⟨x, rfl⟩ := mem_smallSubsetsZFSet_iff.mp (hB hs)
    exact ⟨x, hs, rfl⟩

theorem toZFSetSub_univ {α lam : Cardinal.{u}} :
    toZFSetSub (Set.univ : Set (Cardinal.SmallSubsets α lam)) = smallSubsetsZFSet α lam := by
  ext s
  simp only [mem_toZFSetSub_iff, Set.mem_univ, true_and, mem_smallSubsetsZFSet_iff]

theorem toZFSetSub_empty {α lam : Cardinal.{u}} :
    toZFSetSub (∅ : Set (Cardinal.SmallSubsets α lam)) = ∅ := by
  ext s
  simp only [mem_toZFSetSub_iff, Set.mem_empty_iff_false, false_and, exists_false,
    ZFSet.notMem_empty]

/-- Construct a `ZFSet` function graph on `smallSubsetsZFSet α lam` from a Lean function
`g : SmallSubsets α lam → ZFSet.{u}`. -/
private noncomputable def graphOfSmall {α lam : Cardinal.{u}}
    (g : Cardinal.SmallSubsets α lam → ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.iUnion fun x : Cardinal.SmallSubsets α lam ↦
    {ZFSet.pair (ZFSet.ofOrdinalSub lam.ord x.1) (g x)}

private lemma pair_mem_graphOfSmall_iff {α lam : Cardinal.{u}}
    {g : Cardinal.SmallSubsets α lam → ZFSet.{u}} {x : Cardinal.SmallSubsets α lam}
    {w : ZFSet.{u}} :
    ZFSet.pair (ZFSet.ofOrdinalSub lam.ord x.1) w ∈ graphOfSmall g ↔ w = g x := by
  simp only [graphOfSmall, ZFSet.mem_iUnion, ZFSet.mem_singleton]
  constructor
  · rintro ⟨y, hp⟩
    obtain ⟨h1, h2⟩ := ZFSet.pair_injective hp
    have hxy : x = y := Subtype.ext (ofOrdinalSub_injective h1)
    exact hxy ▸ h2
  · rintro rfl
    exact ⟨x, rfl⟩

private lemma isFunc_graphOfSmall {α lam : Cardinal.{u}} {R : ZFSet.{u}}
    {g : Cardinal.SmallSubsets α lam → ZFSet.{u}} (hg : ∀ x, g x ∈ R) :
    IsFunc (smallSubsetsZFSet α lam) R (graphOfSmall g) := by
  refine ⟨fun p hp ↦ ?_, fun s hs ↦ ?_⟩
  · obtain ⟨x, hx⟩ := ZFSet.mem_iUnion.mp hp
    exact ⟨_, mem_smallSubsetsZFSet_iff.mpr ⟨x, rfl⟩, g x, hg x, ZFSet.mem_singleton.mp hx⟩
  · obtain ⟨x, rfl⟩ := mem_smallSubsetsZFSet_iff.mp hs
    exact ⟨g x, hg x, pair_mem_graphOfSmall_iff.mpr rfl,
      fun b' _ hb' ↦ pair_mem_graphOfSmall_iff.mp hb'⟩

/-- Extract a fine normal `Ultrafilter (Cardinal.SmallSubsets α lam)` from a set-theoretic witness
`IsSetFineNormalUFIn Set.univ`. -/
private theorem ultrafilter_of_isSetFineNormalUFIn {α lam : Cardinal.{u}} {uSet : ZFSet.{u}}
    (hu : IsSetFineNormalUFIn Set.univ α.ord.toZFSet lam.ord.toZFSet
      (smallSubsetsZFSet α lam) uSet) :
    ∃ U : Ultrafilter (Cardinal.SmallSubsets α lam),
      U.IsFineNormalOnSmallSubsets ∧
      ∀ A : Set (Cardinal.SmallSubsets α lam), A ∈ U ↔ toZFSetSub A ∈ uSet := by
  classical
  obtain ⟨hsub, hne, huniv, hinter, hup, hult, hpart, hfine, hnorm⟩ := hu
  let F : Filter (Cardinal.SmallSubsets α lam) :=
    { sets := {A | toZFSetSub A ∈ uSet}
      univ_sets := by rw [Set.mem_ofPred_eq, toZFSetSub_univ]; exact huniv
      sets_of_superset := fun hA hAB ↦
        hup _ (Set.mem_ofPred_eq.mp hA) _ trivial (toZFSetSub_subset _) (toZFSetSub_mono hAB)
      inter_sets := fun hA hB ↦ by
        obtain ⟨C, hC, hCA, hCB⟩ :=
          hinter _ (Set.mem_ofPred_eq.mp hA) _ (Set.mem_ofPred_eq.mp hB)
        refine hup C hC (toZFSetSub _) trivial (toZFSetSub_subset _) fun s hs ↦ ?_
        obtain ⟨x, hxA, rfl⟩ := mem_toZFSetSub_iff.mp (hCA hs)
        have hxB : x ∈ _ := ofOrdinalSub_mem_toZFSetSub_iff.mp (hCB hs)
        exact ofOrdinalSub_mem_toZFSetSub_iff.mpr ⟨hxA, hxB⟩ }
  have hcompl : ∀ A : Set (Cardinal.SmallSubsets α lam), Aᶜ ∉ F ↔ A ∈ F := fun A ↦ by
    constructor
    · intro hnc
      rcases hult (toZFSetSub A) trivial (toZFSetSub_subset A) with hA | ⟨B, hB, hdisj⟩
      · exact hA
      · exfalso
        apply hnc
        refine hup B hB (toZFSetSub Aᶜ) trivial (toZFSetSub_subset _) fun s hs ↦ ?_
        obtain ⟨x, rfl⟩ := mem_smallSubsetsZFSet_iff.mp (hsub B hB hs)
        refine ofOrdinalSub_mem_toZFSetSub_iff.mpr fun hxA ↦
          hdisj _ (ofOrdinalSub_mem_toZFSetSub_iff.mpr hxA) hs
    · intro hA hAc
      obtain ⟨C, hC, hCA, hCAc⟩ :=
        hinter _ (Set.mem_ofPred_eq.mp hA) _ (Set.mem_ofPred_eq.mp hAc)
      refine hne ⟨C, hC, ZFSet.ext fun s ↦ ⟨fun hs ↦ ?_, fun hs ↦ (ZFSet.notMem_empty s hs).elim⟩⟩
      obtain ⟨x, hxA, rfl⟩ := mem_toZFSetSub_iff.mp (hCA hs)
      exact (ofOrdinalSub_mem_toZFSetSub_iff.mp (hCAc hs) hxA).elim
  let U : Ultrafilter (Cardinal.SmallSubsets α lam) := Ultrafilter.ofComplNotMemIff F hcompl
  have hU_mem : ∀ A : Set (Cardinal.SmallSubsets α lam), A ∈ U ↔ toZFSetSub A ∈ uSet :=
    fun _ ↦ Iff.rfl
  have hU_spec : U.IsFineNormalOnSmallSubsets := by
    rw [Ultrafilter.isFineNormalOnSmallSubsets_iff_regressive]
    refine ⟨?_, ?_, ?_⟩
    · -- `α`-completeness from partition completeness
      intro ι hι G hG
      by_contra hnot
      have hDc : (⋂ i, G i)ᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr hnot
      by_cases hneι : Nonempty ι
      · obtain ⟨i₀⟩ := hneι
        let γ : Ordinal.{u} := (#ι).ord
        have hγ : γ < α.ord := Cardinal.ord_lt_ord.mpr hι
        obtain ⟨e⟩ := Cardinal.eq.mp (Cardinal.mk_ord_toType (#ι))
        have hex : ∀ s ∈ (⋂ i, G i)ᶜ, ∃ j : γ.ToType, s ∉ G (e j) := fun s hs ↦ by
          rw [Set.mem_compl_iff, Set.mem_iInter] at hs
          push Not at hs
          obtain ⟨i, hi⟩ := hs
          exact ⟨e.symm i, by simpa using hi⟩
        let fn : Cardinal.SmallSubsets α lam → ZFSet.{u} := fun s ↦
          if hs : s ∈ (⋂ i, G i)ᶜ then (toOrd (Classical.choose (hex s hs))).toZFSet
          else (toOrd (e.symm i₀)).toZFSet
        have hfn_mem : ∀ s, fn s ∈ γ.toZFSet := fun s ↦ by
          dsimp only [fn]
          split_ifs
          · exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (toOrd_lt _)
          · exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (toOrd_lt _)
        obtain ⟨β, hβ, A, hA, hall⟩ := hpart γ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hγ)
          (graphOfSmall fn) trivial (isFunc_graphOfSmall hfn_mem)
        obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβ
        let A' : Set (Cardinal.SmallSubsets α lam) :=
          {x | ZFSet.ofOrdinalSub lam.ord x.1 ∈ A}
        have hA'U : A' ∈ U := by
          rw [hU_mem, toZFSetSub_eq_of_subset (hsub A hA)]
          exact hA
        let j : γ.ToType := mkOrd o ho
        obtain ⟨s, ⟨hsA', hsD⟩, hsG⟩ :=
          U.nonempty_of_mem (Filter.inter_mem (Filter.inter_mem hA'U hDc) (hG (e j)))
        have hpair := hall _ (Set.mem_ofPred_eq.mp hsA')
        have hfnEq : o.toZFSet = fn s := pair_mem_graphOfSmall_iff.mp hpair
        have hchoose : Classical.choose (hex s hsD) = j := toOrd_injective <|
          Ordinal.toZFSet_injective <| by
            dsimp only [fn] at hfnEq
            rw [dite_eq_left hsD] at hfnEq
            simpa [j] using hfnEq.symm
        exact hchoose ▸ (Classical.choose_spec (hex s hsD)) <| hsG
      · have hI : (⋂ i : ι, G i) = Set.univ := by
          ext s; simp only [Set.mem_iInter, Set.mem_univ, iff_true]
          intro i; exact (hneι ⟨i⟩).elim
        exact hnot (hI ▸ U.univ_sets)
    · -- Fineness
      intro a
      obtain ⟨A, hA, hall⟩ := hfine (toOrd a).toZFSet
        (Ordinal.toZFSet_mem_toZFSet_iff.mpr (toOrd_lt a))
      let A' : Set (Cardinal.SmallSubsets α lam) := {x | ZFSet.ofOrdinalSub lam.ord x.1 ∈ A}
      have hA'U : A' ∈ U := by
        rw [hU_mem, toZFSetSub_eq_of_subset (hsub A hA)]
        exact hA
      exact Filter.mem_of_superset hA'U fun x hx ↦ by
        obtain ⟨b, hb, hEq⟩ := ZFSet.mem_ofOrdinalSub_iff.mp (hall _ (Set.mem_ofPred_eq.mp hx))
        have hba : b = a := toOrd_injective (Ordinal.toZFSet_injective hEq.symm)
        exact hba ▸ hb
    · -- Normality (regressive functions)
      intro f hf
      let g : Cardinal.SmallSubsets α lam → ZFSet.{u} := fun x ↦ (toOrd (f x)).toZFSet
      have hg_mem : ∀ x, g x ∈ lam.ord.toZFSet := fun x ↦
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (toOrd_lt (f x))
      have hprem : ∃ A ∈ uSet, ∀ s ∈ A, ∃ a ∈ s, ZFSet.pair s a ∈ graphOfSmall g := by
        refine ⟨toZFSetSub {x | f x ∈ x.1}, (hU_mem _).mp hf, fun s hs ↦ ?_⟩
        obtain ⟨x, hx, rfl⟩ := mem_toZFSetSub_iff.mp hs
        exact ⟨g x, ZFSet.mem_ofOrdinalSub_iff.mpr ⟨f x, hx, rfl⟩,
          pair_mem_graphOfSmall_iff.mpr rfl⟩
      obtain ⟨a_zf, ha_zf, B, hB, hall⟩ := hnorm (graphOfSmall g) trivial
        (isFunc_graphOfSmall hg_mem) hprem
      obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha_zf
      let B' : Set (Cardinal.SmallSubsets α lam) := {x | ZFSet.ofOrdinalSub lam.ord x.1 ∈ B}
      have hB'U : B' ∈ U := by
        rw [hU_mem, toZFSetSub_eq_of_subset (hsub B hB)]
        exact hB
      refine ⟨mkOrd o ho, Filter.mem_of_superset hB'U fun x hx ↦ ?_⟩
      have hEq : o.toZFSet = g x := pair_mem_graphOfSmall_iff.mp (hall _ (Set.mem_ofPred_eq.mp hx))
      exact toOrd_injective (Ordinal.toZFSet_injective (by simpa [g] using hEq.symm))
  exact ⟨U, hU_spec, hU_mem⟩

/-- Encode a fine normal `Ultrafilter (Cardinal.SmallSubsets α lam)` as a `ZFSet` witness
satisfying `IsSetFineNormalUFIn Set.univ`. -/
private theorem isSetFineNormalUFIn_of_ultrafilter {α lam : Cardinal.{u}}
    {U : Ultrafilter (Cardinal.SmallSubsets α lam)} (hU : U.IsFineNormalOnSmallSubsets) :
    ∃ uSet : ZFSet.{u},
      IsSetFineNormalUFIn Set.univ α.ord.toZFSet lam.ord.toZFSet
        (smallSubsetsZFSet α lam) uSet ∧
      ∀ A : Set (Cardinal.SmallSubsets α lam), A ∈ U ↔ toZFSetSub A ∈ uSet := by
  classical
  let uSet : ZFSet.{u} :=
    ZFSet.iUnion fun A : {A : Set (Cardinal.SmallSubsets α lam) // A ∈ U} ↦ {toZFSetSub A.1}
  have huSet_mem : ∀ {S : ZFSet.{u}}, S ∈ uSet ↔
      ∃ A : Set (Cardinal.SmallSubsets α lam), A ∈ U ∧ S = toZFSetSub A := fun {S} ↦ by
    simp only [uSet, ZFSet.mem_iUnion, ZFSet.mem_singleton]
    exact ⟨fun ⟨⟨A, hA⟩, h⟩ ↦ ⟨A, hA, h⟩, fun ⟨A, hA, h⟩ ↦ ⟨⟨A, hA⟩, h⟩⟩
  have hU_mem : ∀ A : Set (Cardinal.SmallSubsets α lam), A ∈ U ↔ toZFSetSub A ∈ uSet := fun A ↦ by
    rw [huSet_mem]
    constructor
    · intro hA; exact ⟨A, hA, rfl⟩
    · rintro ⟨B, hB, hEq⟩
      have hAB : A = B := by
        ext x
        rw [← ofOrdinalSub_mem_toZFSetSub_iff, hEq, ofOrdinalSub_mem_toZFSetSub_iff]
      exact hAB ▸ hB
  have hreg := (Ultrafilter.isFineNormalOnSmallSubsets_iff_regressive.mp hU).2.2
  refine ⟨uSet, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hU_mem⟩
  · -- `A ∈ uSet → A ⊆ pSet`
    intro A hA
    obtain ⟨A', _, rfl⟩ := huSet_mem.mp hA
    exact toZFSetSub_subset A'
  · -- `∅ ∉ uSet`
    rintro ⟨e, he, rfl⟩
    obtain ⟨A', hA', hEq⟩ := huSet_mem.mp he
    have hA'e : A' = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      ZFSet.notMem_empty (ZFSet.ofOrdinalSub lam.ord x.1)
        (hEq ▸ ofOrdinalSub_mem_toZFSetSub_iff.mpr hx)
    exact U.empty_notMem (hA'e ▸ hA')
  · -- `pSet ∈ uSet`
    rw [← toZFSetSub_univ, ← hU_mem]
    exact U.univ_sets
  · -- intersection base
    intro A hA B hB
    obtain ⟨A', hA', rfl⟩ := huSet_mem.mp hA
    obtain ⟨B', hB', rfl⟩ := huSet_mem.mp hB
    exact ⟨toZFSetSub (A' ∩ B'), (hU_mem _).mp (Filter.inter_mem hA' hB'),
      toZFSetSub_mono Set.inter_subset_left, toZFSetSub_mono Set.inter_subset_right⟩
  · -- upward closure in `P(pSet)`
    intro A hA B _ hBp hAB
    obtain ⟨A', hA', rfl⟩ := huSet_mem.mp hA
    let B' : Set (Cardinal.SmallSubsets α lam) := {x | ZFSet.ofOrdinalSub lam.ord x.1 ∈ B}
    have hB_eq : toZFSetSub B' = B := toZFSetSub_eq_of_subset hBp
    rw [← hB_eq, ← hU_mem]
    exact Filter.mem_of_superset hA' fun x hx ↦ hAB (ofOrdinalSub_mem_toZFSetSub_iff.mpr hx)
  · -- ultrafilter dichotomy
    intro A _ hAp
    let A' : Set (Cardinal.SmallSubsets α lam) := {x | ZFSet.ofOrdinalSub lam.ord x.1 ∈ A}
    have hA_eq : toZFSetSub A' = A := toZFSetSub_eq_of_subset hAp
    rcases U.mem_or_compl_mem A' with h | h
    · exact .inl (hA_eq ▸ (hU_mem A').mp h)
    · refine .inr ⟨toZFSetSub A'ᶜ, (hU_mem _).mp h, fun s hs hsB ↦ ?_⟩
      obtain ⟨x, hxA', rfl⟩ := mem_toZFSetSub_iff.mp (hA_eq.symm ▸ hs)
      exact ofOrdinalSub_mem_toZFSetSub_iff.mp hsB hxA'
  · -- `α`-completeness (partitions)
    intro γ hγ f _ hf
    obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hγ
    by_contra! hnot
    have hS : ∀ a : o.ToType,
        {x : Cardinal.SmallSubsets α lam |
          ZFSet.pair (ZFSet.ofOrdinalSub lam.ord x.1) (toOrd a).toZFSet ∈ f}ᶜ ∈ U := fun a ↦ by
      refine Ultrafilter.compl_mem_iff_notMem.mpr fun hmem ↦ ?_
      have h1 := hnot (toOrd a).toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr (toOrd_lt a))
        (toZFSetSub {x | ZFSet.pair (ZFSet.ofOrdinalSub lam.ord x.1) (toOrd a).toZFSet ∈ f})
        ((hU_mem _).mp hmem)
      obtain ⟨s, hs, hns⟩ := h1
      obtain ⟨x, hx, rfl⟩ := mem_toZFSetSub_iff.mp hs
      exact hns hx
    have hcard : #o.ToType < α := by
      rw [Cardinal.mk_toType]; exact Cardinal.lt_ord.mp ho
    obtain ⟨x, hx⟩ := U.nonempty_of_mem (hU.1 hcard _ hS)
    obtain ⟨β, hβ, hpf, _⟩ := hf.2 _ (mem_smallSubsetsZFSet_iff.mpr ⟨x, rfl⟩)
    obtain ⟨o', ho', rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβ
    have hcontra := Set.mem_iInter.mp hx (mkOrd o' ho')
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq] at hcontra
    exact hcontra (by simpa using hpf)
  · -- fineness
    intro a ha
    obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
    refine ⟨toZFSetSub {x | mkOrd o ho ∈ x.1}, (hU_mem _).mp (hU.2.1 (mkOrd o ho)), fun s hs ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := mem_toZFSetSub_iff.mp hs
    exact ZFSet.mem_ofOrdinalSub_iff.mpr ⟨mkOrd o ho, hx, by simp⟩
  · -- normality (regressive)
    intro f _ hf ⟨A, hA, hall⟩
    obtain ⟨A', hA', rfl⟩ := huSet_mem.mp hA
    have hex : ∀ x : Cardinal.SmallSubsets α lam,
        ∃ a : lam.ord.ToType, ZFSet.pair (ZFSet.ofOrdinalSub lam.ord x.1) (toOrd a).toZFSet ∈ f :=
      fun x ↦ by
        obtain ⟨b, hb, hbf, _⟩ := hf.2 _ (mem_smallSubsetsZFSet_iff.mpr ⟨x, rfl⟩)
        obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb
        exact ⟨mkOrd o ho, by simpa using hbf⟩
    let r : Cardinal.SmallSubsets α lam → lam.ord.ToType := fun x ↦ Classical.choose (hex x)
    have hr_reg : {x | r x ∈ x.1} ∈ U := Filter.mem_of_superset hA' fun x hx ↦ by
      obtain ⟨a_zf, ha_mem, hpf⟩ := hall _ (ofOrdinalSub_mem_toZFSetSub_iff.mpr hx)
      obtain ⟨a, hax, rfl⟩ := ZFSet.mem_ofOrdinalSub_iff.mp ha_mem
      have huniq := (hf.2 _ (mem_smallSubsetsZFSet_iff.mpr ⟨x, rfl⟩))
      have hEq : (toOrd (r x)).toZFSet = (toOrd a).toZFSet := by
        obtain ⟨b, hb, hbf, hu⟩ := huniq
        have h1 := hu _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr (toOrd_lt (r x)))
          (Classical.choose_spec (hex x))
        have h2 := hu _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr (toOrd_lt a)) hpf
        exact h1.trans h2.symm
      have hra : r x = a := toOrd_injective (Ordinal.toZFSet_injective hEq)
      exact show r x ∈ x.1 from hra ▸ hax
    obtain ⟨a, ha⟩ := hreg r hr_reg
    refine ⟨(toOrd a).toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr (toOrd_lt a),
      toZFSetSub {x | r x = a}, (hU_mem _).mp ha, fun s hs ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := mem_toZFSetSub_iff.mp hs
    have hspec := Classical.choose_spec (hex x)
    change ZFSet.pair (ZFSet.ofOrdinalSub lam.ord x.1) (toOrd (r x)).toZFSet ∈ f at hspec
    rw [hx] at hspec
    exact hspec

private lemma isInterEq_diagSubFun {α lam : Cardinal.{u}} (hαlam : α ≤ lam)
    (x : Cardinal.SmallSubsets α lam) :
    IsInterEq (ZFSet.ofOrdinalSub lam.ord x.1) α.ord.toZFSet (diagSubFun hαlam x) :=
  isInterEq_iff.mpr (Ultrafilter.mem_diagSubFun_iff hαlam x)

/-- **Main Universe Bridge**: in `Set.univ`, `GuessedByFineNormalIn` is equivalent to the
existence of a fine normal ultrafilter `U` on `Cardinal.SmallSubsets α lam` whose collapsed
ultrapower embedding satisfies `ZFSet.pair α.ord.toZFSet x ∈ ultEmbed U hwf F`. -/
theorem guessedByFineNormalIn_univ_iff {α lam : Cardinal.{u}} (hω : ℵ₀ < α) (hαlam : α ≤ lam)
    {F x : ZFSet.{u}} :
    GuessedByFineNormalIn Set.univ α.ord.toZFSet lam.ord.toZFSet F x ↔
      ∃ (U : Ultrafilter (Cardinal.SmallSubsets α lam)) (hU : U.IsFineNormalOnSmallSubsets),
        ZFSet.pair α.ord.toZFSet x ∈
          Ultrafilter.ultEmbed U (Ultrafilter.wellFounded_ultMem U hω hU.1) F := by
  classical
  constructor
  · rintro ⟨pSet, _, uSet, _, R, _, T, _, Ψ, _, hp, hu, hR, hw⟩
    obtain rfl : pSet = smallSubsetsZFSet α lam := isSmallSubsetsSetIn_univ_iff.mp hp
    obtain ⟨U, hU, hU_mem⟩ := ultrafilter_of_isSetFineNormalUFIn hu
    let hwf := Ultrafilter.wellFounded_ultMem U hω hU.1
    have hR_tr : R.IsTransitive := hR.1
    have hR_emp : (∅ : ZFSet.{u}) ∈ R := by obtain ⟨e, he, rfl⟩ := hR.2.1; exact he
    have huSet_sub : ∀ A ∈ uSet, A ⊆ smallSubsetsZFSet α lam := hu.1
    -- Extract a Lean function `SmallSubsets α lam → ZFSet` from any `g` with `IsFunc pSet R g`.
    let evalG : ∀ g : ZFSet.{u}, IsFunc (smallSubsetsZFSet α lam) R g →
        Cardinal.SmallSubsets α lam → ZFSet.{u} := fun g hg s ↦
      Classical.choose (hg.2 _ (mem_smallSubsetsZFSet_iff.mpr ⟨s, rfl⟩))
    have hevalG_spec : ∀ {g : ZFSet.{u}} (hg : IsFunc (smallSubsetsZFSet α lam) R g)
        (s : Cardinal.SmallSubsets α lam),
        evalG g hg s ∈ R ∧ ZFSet.pair (ZFSet.ofOrdinalSub lam.ord s.1) (evalG g hg s) ∈ g :=
      fun {g} hg s ↦
        let hs := Classical.choose_spec (hg.2 _ (mem_smallSubsetsZFSet_iff.mpr ⟨s, rfl⟩))
        ⟨hs.1, hs.2.1⟩
    have hevalG_eq : ∀ {g : ZFSet.{u}} (hg : IsFunc (smallSubsetsZFSet α lam) R g)
        {s : Cardinal.SmallSubsets α lam} {w : ZFSet.{u}},
        w ∈ R → ZFSet.pair (ZFSet.ofOrdinalSub lam.ord s.1) w ∈ g → w = evalG g hg s :=
      fun {g} hg {s w} hwR hpair ↦
        (Classical.choose_spec (hg.2 _ (mem_smallSubsetsZFSet_iff.mpr ⟨s, rfl⟩))).2.2
          w hwR hpair
    -- By `∈`-induction on `z ∈ T`, any `g` with `pair z g ∈ Ψ` collapses to `z`!
    have hcol : ∀ z : ZFSet.{u}, z ∈ T → ∀ g : ZFSet.{u}, ZFSet.pair z g ∈ Ψ →
        ∀ (hg : IsFunc (smallSubsetsZFSet α lam) R g),
          Ultrafilter.ultCollapse U hwf (Quotient.mk (ultSetoid U) (evalG g hg)) = z := by
      intro z
      induction z using ZFSet.mem_wf.induction with
      | h z ih =>
        intro hz g hzg hg
        ext w
        constructor
        · intro hw_mem
          obtain ⟨h, hh, rfl⟩ := (Ultrafilter.mem_ultCollapse_mk_iff U hwf).mp hw_mem
          let h' : Cardinal.SmallSubsets α lam → ZFSet.{u} := fun s ↦
            if h s ∈ R then h s else ∅
          have hh'_mem : ∀ s, h' s ∈ R := fun s ↦ by
            dsimp only [h']
            split_ifs with h1
            · exact h1
            · exact hR_emp
          have hh'_eq : {s | h' s = h s} ∈ U :=
            Filter.mem_of_superset hh fun s hs ↦ by
              dsimp only [Set.mem_ofPred_eq] at hs ⊢
              have hsR : h s ∈ R := hR_tr.mem_trans hs (hevalG_spec hg s).1
              simp [h', hsR]
          have hcol_h' : Ultrafilter.ultCollapse U hwf (Quotient.mk (ultSetoid U) h) =
              Ultrafilter.ultCollapse U hwf (Quotient.mk (ultSetoid U) h') :=
            (Ultrafilter.ultCollapse_inj U hwf).mpr ((Ultrafilter.ult_mk_eq U).mpr
              (Filter.mem_of_superset hh'_eq fun _ hx ↦ hx.symm))
          have hh'_lt : {s | h' s ∈ evalG g hg s} ∈ U :=
            Filter.mem_of_superset (Filter.inter_mem hh hh'_eq) fun s ⟨h1, h2⟩ ↦ by
              dsimp only [Set.mem_ofPred_eq] at h1 h2 ⊢
              exact h2.symm ▸ h1
          have hprem : ∃ A ∈ uSet, ∀ s ∈ A, PairMemAt R (graphOfSmall h') g s := by
            refine ⟨toZFSetSub {s | h' s ∈ evalG g hg s}, (hU_mem _).mp hh'_lt, fun s hs ↦ ?_⟩
            obtain ⟨s', hs', rfl⟩ := mem_toZFSetSub_iff.mp hs
            exact ⟨h' s', hh'_mem s', evalG g hg s', (hevalG_spec hg s').1,
              pair_mem_graphOfSmall_iff.mpr rfl, (hevalG_spec hg s').2, hs'⟩
          obtain ⟨y, hyz, hyall⟩ :=
            hw.2.2.2.2 z hz g trivial hzg (graphOfSmall h') trivial (isFunc_graphOfSmall hh'_mem)
              hprem
          have hyT : y ∈ T := hw.1.2.mem_trans hyz hz
          obtain ⟨gy, _, hgyΨ, hgy_fn, _⟩ := hw.2.1 y hyT
          obtain ⟨B, hB, hBall⟩ := hyall gy trivial hgyΨ
          let B' : Set (Cardinal.SmallSubsets α lam) := {s | ZFSet.ofOrdinalSub lam.ord s.1 ∈ B}
          have hB'U : B' ∈ U := by
            rw [hU_mem, toZFSetSub_eq_of_subset (huSet_sub B hB)]
            exact hB
          have hh'_eq_gy : {s | h' s = evalG gy hgy_fn s} ∈ U :=
            Filter.mem_of_superset hB'U fun s hs ↦ by
              obtain ⟨u, huR, hu1, hu2⟩ := hBall _ (Set.mem_ofPred_eq.mp hs)
              have h1 : u = h' s := pair_mem_graphOfSmall_iff.mp hu1
              have h2 : u = evalG gy hgy_fn s := hevalG_eq hgy_fn huR hu2
              exact h1.symm.trans h2
          rw [hcol_h', (Ultrafilter.ultCollapse_inj U hwf).mpr
              ((Ultrafilter.ult_mk_eq U).mpr hh'_eq_gy),
            ih y hyz hyT gy hgyΨ hgy_fn]
          exact hyz
        · intro hwz
          have hwT : w ∈ T := hw.1.2.mem_trans hwz hz
          obtain ⟨gw, _, hgwΨ, hgw_fn, _⟩ := hw.2.1 w hwT
          rw [← ih w hwz hwT gw hgwΨ hgw_fn, Ultrafilter.ultCollapse_mem_iff,
            Ultrafilter.ultMem_mk]
          obtain ⟨A, hA, hAall⟩ := hw.2.2.2.1 w hwT z hz hwz gw trivial g trivial hgwΨ hzg
          let A' : Set (Cardinal.SmallSubsets α lam) := {s | ZFSet.ofOrdinalSub lam.ord s.1 ∈ A}
          have hA'U : A' ∈ U := by
            rw [hU_mem, toZFSetSub_eq_of_subset (huSet_sub A hA)]
            exact hA
          exact Filter.mem_of_superset hA'U fun s hs ↦ by
            obtain ⟨u, huR, v, hvR, hu1, hv2, huv⟩ := hAall _ (Set.mem_ofPred_eq.mp hs)
            rw [Set.mem_ofPred_eq, ← hevalG_eq hgw_fn huR hu1, ← hevalG_eq hg hvR hv2]
            exact huv
    -- Apply `hcol` to `x ∈ T` and use clause 3 of `IsCollapseWitnessIn`!
    obtain ⟨gx, _, hgxΨ, hgx_fn, _⟩ := hw.2.1 x hw.1.1
    have hgx_col := hcol x hw.1.1 gx hgxΨ hgx_fn
    obtain ⟨A, hA, hAall⟩ := hw.2.2.1 gx trivial hgxΨ
    let A' : Set (Cardinal.SmallSubsets α lam) := {s | ZFSet.ofOrdinalSub lam.ord s.1 ∈ A}
    have hA'U : A' ∈ U := by
      rw [hU_mem, toZFSetSub_eq_of_subset (huSet_sub A hA)]
      exact hA
    refine ⟨U, hU, ?_⟩
    rw [← Ultrafilter.ultCollapse_diagSubFun hω hαlam hU hwf, ← hgx_col,
      ← Ultrafilter.ultCollapse_pair, Ultrafilter.ultEmbed_def, Ultrafilter.ultCollapse_mem_iff,
      Ultrafilter.ultMem_mk]
    refine Filter.mem_of_superset hA'U fun s hs ↦ ?_
    obtain ⟨w, hwR, t, _, hsw, ht, htwF⟩ := hAall _ (Set.mem_ofPred_eq.mp hs)
    have hwEq : w = evalG gx hgx_fn s := hevalG_eq hgx_fn hwR hsw
    have htEq : t = diagSubFun hαlam s := by
      ext u
      rw [(isInterEq_iff.mp ht) u, ← (isInterEq_iff.mp (isInterEq_diagSubFun hαlam s)) u]
    rw [Set.mem_ofPred_eq]
    exact htEq ▸ hwEq ▸ htwF
  · -- Reverse direction: build `(pSet, uSet, R, T, Ψ)` from `(U, hU, hmem)`
    rintro ⟨U, hU, hmem⟩
    let hwf := Ultrafilter.wellFounded_ultMem U hω hU.1
    obtain ⟨uSet, huSet_spec, hU_mem⟩ := isSetFineNormalUFIn_of_ultrafilter hU
    let pSet : ZFSet.{u} := smallSubsetsZFSet α lam
    let R : ZFSet.{u} := insert ∅ F.transitiveClosure
    have hR_spec : IsMinTransClosureIn Set.univ F R := isMinTransClosureIn_univ_iff.mpr rfl
    have hR_tr : R.IsTransitive := hR_spec.1
    have hR_emp : (∅ : ZFSet.{u}) ∈ R := ZFSet.mem_insert_iff.mpr (.inl rfl)
    have hFR : F ⊆ R := hR_spec.2.2.1
    -- Construct `gx : SmallSubsets α lam → ZFSet` with `gx s ∈ R`, collapsing to `x`,
    -- and `{s | pair (diagSubFun hαlam s) (gx s) ∈ F} ∈ U`.
    have hxM : x ∈ Ultrafilter.ultModel U hwf :=
      (Ultrafilter.isTransitiveClass_ultModel U hwf).mem_of_mem
        ((Ultrafilter.isTransitiveClass_ultModel U hwf).mem_of_mem
          ((Ultrafilter.isTransitiveClass_ultModel U hwf).mem_of_mem
            (Ultrafilter.ultEmbed_mem_ultModel U hwf F) hmem)
          (ZFSet.mem_pair.mpr (.inr rfl)))
        (ZFSet.mem_pair.mpr (.inr rfl))
    obtain ⟨gx₀, hgx₀⟩ := (Ultrafilter.mem_ultModel_iff U hwf).mp hxM
    have hAx : {s | ZFSet.pair (diagSubFun hαlam s) (gx₀ s) ∈ F} ∈ U := by
      rw [← Ultrafilter.ultCollapse_diagSubFun hω hαlam hU hwf, ← hgx₀,
        ← Ultrafilter.ultCollapse_pair, Ultrafilter.ultEmbed_def, Ultrafilter.ultCollapse_mem_iff,
        Ultrafilter.ultMem_mk] at hmem
      exact hmem
    let gx : Cardinal.SmallSubsets α lam → ZFSet.{u} := fun s ↦
      if gx₀ s ∈ R then gx₀ s else ∅
    have hgx_R : ∀ s, gx s ∈ R := fun s ↦ by
      dsimp only [gx]
      split_ifs with h
      · exact h
      · exact hR_emp
    have hgx_eq : {s | gx s = gx₀ s} ∈ U :=
      Filter.mem_of_superset hAx fun s hs ↦ by
        dsimp only [Set.mem_ofPred_eq] at hs ⊢
        have hmemR : gx₀ s ∈ R :=
          hR_tr.mem_trans (ZFSet.mem_pair.mpr (.inr rfl))
            (hR_tr.mem_trans (ZFSet.mem_pair.mpr (.inr rfl)) (hFR hs))
        simp [gx, hmemR]
    have hgx_col : Ultrafilter.ultCollapse U hwf (Quotient.mk (ultSetoid U) gx) = x :=
      ((Ultrafilter.ultCollapse_inj U hwf).mpr ((Ultrafilter.ult_mk_eq U).mpr hgx_eq)).trans hgx₀
    have hgx_F : {s | ZFSet.pair (diagSubFun hαlam s) (gx s) ∈ F} ∈ U :=
      Filter.mem_of_superset (Filter.inter_mem hAx hgx_eq) fun s ⟨h1, h2⟩ ↦ by
        dsimp only [Set.mem_ofPred_eq] at h1 h2 ⊢
        exact h2.symm ▸ h1
    -- Every `z ∈ T := insert x x.transitiveClosure` has a rep `g : SmallSubsets α lam → R`.
    let T : ZFSet.{u} := insert x x.transitiveClosure
    have hiter : ∀ n : ℕ, ∀ z ∈ ZFSet.sUnion^[n] ({x} : ZFSet.{u}),
        ∃ g : Cardinal.SmallSubsets α lam → ZFSet.{u},
          (∀ s, g s ∈ R) ∧ Ultrafilter.ultCollapse U hwf (Quotient.mk (ultSetoid U) g) = z := by
      intro n
      induction n with
      | zero =>
        intro z hz
        rw [Function.iterate_zero_apply, ZFSet.mem_singleton] at hz
        exact ⟨gx, hgx_R, hz ▸ hgx_col⟩
      | succ n ih =>
        intro z hz
        rw [Function.iterate_succ_apply'] at hz
        obtain ⟨y, hy, hzy⟩ := ZFSet.mem_sUnion.mp hz
        obtain ⟨gy, hgyR, hgyCol⟩ := ih y hy
        obtain ⟨h, hh, hhCol⟩ := (Ultrafilter.mem_ultCollapse_mk_iff U hwf).mp (hgyCol ▸ hzy)
        let g : Cardinal.SmallSubsets α lam → ZFSet.{u} := fun s ↦ if h s ∈ R then h s else ∅
        have hgR : ∀ s, g s ∈ R := fun s ↦ by
          dsimp only [g]
          split_ifs with h1
          · exact h1
          · exact hR_emp
        have hgEq : {s | g s = h s} ∈ U :=
          Filter.mem_of_superset hh fun s hs ↦ by
            dsimp only [Set.mem_ofPred_eq] at hs ⊢
            have hsR : h s ∈ R := hR_tr.mem_trans hs (hgyR s)
            simp [g, hsR]
        exact ⟨g, hgR, ((Ultrafilter.ultCollapse_inj U hwf).mpr
          ((Ultrafilter.ult_mk_eq U).mpr hgEq)).trans hhCol⟩
    have hT_rep : ∀ z ∈ T, ∃ g : Cardinal.SmallSubsets α lam → ZFSet.{u},
        (∀ s, g s ∈ R) ∧ Ultrafilter.ultCollapse U hwf (Quotient.mk (ultSetoid U) g) = z := by
      intro z hz
      rcases ZFSet.mem_insert_iff.mp hz with rfl | htc
      · exact ⟨gx, hgx_R, hgx_col⟩
      · rw [ZFSet.transitiveClosure_eq_iUnion_iterate_sUnion] at htc
        obtain ⟨n, hn⟩ := ZFSet.mem_iUnion.mp htc
        have hstep : ZFSet.sUnion^[n + 1] ({x} : ZFSet.{u}) = ZFSet.sUnion^[n] x := by
          rw [Function.iterate_succ_apply, ZFSet.sUnion_singleton]
        exact hiter (n + 1) z (hstep ▸ hn)
    let repFun : ∀ z : ZFSet.{u}, z ∈ T → Cardinal.SmallSubsets α lam → ZFSet.{u} := fun z hz ↦
      if z = x then gx else Classical.choose (hT_rep z hz)
    have hrep_R : ∀ (z : ZFSet.{u}) (hz : z ∈ T) (s : Cardinal.SmallSubsets α lam),
        repFun z hz s ∈ R := fun z hz s ↦ by
      dsimp only [repFun]
      split_ifs
      · exact hgx_R s
      · exact (Classical.choose_spec (hT_rep z hz)).1 s
    have hrep_col : ∀ (z : ZFSet.{u}) (hz : z ∈ T),
        Ultrafilter.ultCollapse U hwf (Quotient.mk (ultSetoid U) (repFun z hz)) = z := fun z hz ↦ by
      dsimp only [repFun]
      split_ifs with hzx
      · exact hzx ▸ hgx_col
      · exact (Classical.choose_spec (hT_rep z hz)).2
    let Ψ : ZFSet.{u} := ZFSet.iUnion fun z : Shrink.{u} T ↦
      {ZFSet.pair ((equivShrink.{u} T).symm z).1
        (graphOfSmall (repFun ((equivShrink.{u} T).symm z).1 ((equivShrink.{u} T).symm z).2))}
    have hΨ_mem : ∀ {z g : ZFSet.{u}}, ZFSet.pair z g ∈ Ψ ↔
        ∃ hz : z ∈ T, g = graphOfSmall (repFun z hz) := fun {z g} ↦ by
      simp only [Ψ, ZFSet.mem_iUnion, ZFSet.mem_singleton]
      constructor
      · rintro ⟨s, hp⟩
        obtain ⟨hzEq, hgEq⟩ := ZFSet.pair_injective hp
        have hz : z ∈ T := hzEq ▸ ((equivShrink.{u} T).symm s).2
        refine ⟨hz, ?_⟩
        subst hzEq
        exact hgEq
      · rintro ⟨hz, rfl⟩
        refine ⟨equivShrink.{u} T ⟨z, hz⟩, ?_⟩
        rw [Equiv.symm_apply_apply]
    refine ⟨pSet, trivial, uSet, trivial, R, trivial, T, trivial, Ψ, trivial,
      isSmallSubsetsSetIn_univ_iff.mpr rfl, huSet_spec, hR_spec,
      ⟨ZFSet.mem_insert_iff.mpr (.inl rfl), isTransitive_insert_transitiveClosure x⟩,
      ?_, ?_, ?_, ?_⟩
    · -- Clause 2: unique function `g_z : pSet → R` for each `z ∈ T`
      intro z hz
      refine ⟨graphOfSmall (repFun z hz), trivial, hΨ_mem.mpr ⟨hz, rfl⟩,
        isFunc_graphOfSmall (hrep_R z hz), fun g' _ hg' ↦ (hΨ_mem.mp hg').2⟩
    · -- Clause 3: at `x`, `⟨s ∩ α, g_x(s)⟩ ∈ F` a.e.
      intro g _ hxg
      obtain ⟨hxT, rfl⟩ := hΨ_mem.mp hxg
      have hrep_x : repFun x hxT = gx := by dsimp only [repFun]; simp
      rw [hrep_x]
      refine ⟨toZFSetSub {s | ZFSet.pair (diagSubFun hαlam s) (gx s) ∈ F},
        (hU_mem _).mp hgx_F, fun s hs ↦ ?_⟩
      obtain ⟨s', hs', rfl⟩ := mem_toZFSetSub_iff.mp hs
      exact ⟨gx s', hgx_R s', diagSubFun hαlam s', trivial,
        pair_mem_graphOfSmall_iff.mpr rfl, isInterEq_diagSubFun hαlam s', hs'⟩
    · -- Clause 4: `y ∈ z` implies `g_y(s) ∈ g_z(s)` a.e.
      intro y hy z hz hyz g₁ _ g₂ _ h1 h2
      obtain ⟨_, rfl⟩ := hΨ_mem.mp h1
      obtain ⟨_, rfl⟩ := hΨ_mem.mp h2
      have hmemU : {s | repFun y hy s ∈ repFun z hz s} ∈ U := by
        rw [← Ultrafilter.ultMem_mk U, ← Ultrafilter.ultCollapse_mem_iff U hwf,
          hrep_col y hy, hrep_col z hz]
        exact hyz
      refine ⟨toZFSetSub {s | repFun y hy s ∈ repFun z hz s}, (hU_mem _).mp hmemU, fun s hs ↦ ?_⟩
      obtain ⟨s', hs', rfl⟩ := mem_toZFSetSub_iff.mp hs
      exact ⟨repFun y hy s', hrep_R y hy s', repFun z hz s', hrep_R z hz s',
        pair_mem_graphOfSmall_iff.mpr rfl, pair_mem_graphOfSmall_iff.mpr rfl, hs'⟩
    · -- Clause 5: any `g₁ : pSet → R` with `g₁ ∈_U g_z` equals `g_y` a.e. for some `y ∈ z`
      intro z hz g₂ _ h2 g₁ _ hg₁ ⟨A, hA, hAall⟩
      obtain ⟨_, rfl⟩ := hΨ_mem.mp h2
      let f₁ : Cardinal.SmallSubsets α lam → ZFSet.{u} := fun s ↦
        Classical.choose (hg₁.2 _ (mem_smallSubsetsZFSet_iff.mpr ⟨s, rfl⟩))
      have hf₁_spec : ∀ s, f₁ s ∈ R ∧ ZFSet.pair (ZFSet.ofOrdinalSub lam.ord s.1) (f₁ s) ∈ g₁ :=
        fun s ↦
          let hs := Classical.choose_spec (hg₁.2 _ (mem_smallSubsetsZFSet_iff.mpr ⟨s, rfl⟩))
          ⟨hs.1, hs.2.1⟩
      have hf₁_eq : ∀ {s w}, w ∈ R → ZFSet.pair (ZFSet.ofOrdinalSub lam.ord s.1) w ∈ g₁ →
          w = f₁ s := fun {s w} hwR hp ↦
        (Classical.choose_spec (hg₁.2 _ (mem_smallSubsetsZFSet_iff.mpr ⟨s, rfl⟩))).2.2 w hwR hp
      let A' : Set (Cardinal.SmallSubsets α lam) := {s | ZFSet.ofOrdinalSub lam.ord s.1 ∈ A}
      have hA'U : A' ∈ U := by
        rw [hU_mem, toZFSetSub_eq_of_subset (huSet_spec.1 A hA)]
        exact hA
      have hf₁_lt : {s | f₁ s ∈ repFun z hz s} ∈ U :=
        Filter.mem_of_superset hA'U fun s hs ↦ by
          obtain ⟨u, huR, v, hvR, hu1, hv2, huv⟩ := hAall _ (Set.mem_ofPred_eq.mp hs)
          rw [Set.mem_ofPred_eq, ← hf₁_eq huR hu1, ← pair_mem_graphOfSmall_iff.mp hv2]
          exact huv
      let y : ZFSet.{u} := Ultrafilter.ultCollapse U hwf (Quotient.mk (ultSetoid U) f₁)
      have hyz : y ∈ z := by
        rw [← hrep_col z hz, Ultrafilter.ultCollapse_mem_iff, Ultrafilter.ultMem_mk]
        exact hf₁_lt
      have hyT : y ∈ T := (isTransitive_insert_transitiveClosure x).mem_trans hyz hz
      refine ⟨y, hyz, fun g₀ _ h0 ↦ ?_⟩
      obtain ⟨_, rfl⟩ := hΨ_mem.mp h0
      have heqU : {s | f₁ s = repFun y hyT s} ∈ U := by
        rw [← Ultrafilter.ult_mk_eq U, ← Ultrafilter.ultCollapse_inj U hwf, hrep_col y hyT]
      refine ⟨toZFSetSub {s | f₁ s = repFun y hyT s}, (hU_mem _).mp heqU, fun s hs ↦ ?_⟩
      obtain ⟨s', hs', rfl⟩ := mem_toZFSetSub_iff.mp hs
      exact ⟨f₁ s', (hf₁_spec s').1, (hf₁_spec s').2, pair_mem_graphOfSmall_iff.mpr hs'⟩

end GuessingBridge

end LaverDef
