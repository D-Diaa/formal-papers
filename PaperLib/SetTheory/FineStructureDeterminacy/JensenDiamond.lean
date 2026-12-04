module

public import PaperLib.SetTheory.FineStructureDeterminacy.JensenGCH
public import PaperLib.SetTheory.FineStructureDeterminacy.JensenUnif
public import PaperLib.SetTheory.FineStructureDeterminacy.CombinatorialPrinciples

/-!
# Jensen's Stationary Diamond Principle $\Diamond_\kappa(S)$ in $L$

This module proves Pillar C8a of `ZFSet.godel_jensen_fine_structure`: assuming
`constructibleClass.{u} = Set.univ` ($V = L$), for every regular uncountable cardinal `κ`
(`κ.IsRegular`, `ℵ₀ < κ`) and every stationary subset `S ⊆ κ.ord.ToType`, the stationary diamond
principle `Cardinal.HasDiamondOn κ S` holds.

## Proof outline
1. Prove monotonicity and directed-union commutation of `ZFSet.skolemHull`, plus the cardinality
   bound `(skolemHull U R A).card ≤ μ` under `V = L` via `exists_isZFInjection_skolemHull`.
2. Define $\Delta_0$ predicates `IsClubZF`, `IsCounterexample`, and `IsSubFn` over `(ZFSet, ∈)` and
   establish their equivalence with `IsClub` on `κ.ord.ToType`.
3. Define the guessing sequence `ξ ↦ A_ξ` (`ξ < κ.ord`) by transfinite recursion as the first
   coordinate of the `<_L`-least counterexample `(A, C)` at `ξ` relative to `S`, or `∅` if none
   exists.
4. Given a purported counterexample at `κ.ord`, choose the `<_L`-least one `p₀ = ⟨X₀, C₀⟩`, place
   `{κ.ord, S_zf, f, p₀}` inside `jensen θ`, build the club `D` of ordinals `α < κ.ord` with
   `H(α) ∩ κ.ord = α` for the canonical Skolem hull `H(α)` of `α ∪ {κ.ord, S_zf, f, p₀}`,
   pick `α ∈ S ∩ C₀ ∩ D`, and collapse `H(α) ≅ jensen β` via
   `exists_jensen_iso_of_elementary_subset`.
   By elementarity and initial-segment absoluteness of `<_L` (`initSeg_jensen_phiGlobalWL`),
   `⟨X₀ ∩ α, C₀ ∩ α⟩` is the `<_L`-least counterexample at `α`, so `A_α = X₀ ∩ α`, contradicting
   `α ∈ C₀ ∩ S`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Order Cardinal

universe u

namespace ZFSet

/-! ### 1. Monotonicity, Directed Unions, and Cardinality of `skolemHull` -/

/-- `skolemStep U R B` is monotone in `B`. -/
theorem skolemStep_mono_set {U R B₁ B₂ : ZFSet.{u}} (h : B₁ ⊆ B₂) :
    skolemStep U R B₁ ⊆ skolemStep U R B₂ := by
  intro w hw
  rcases mem_skolemStep_iff.mp hw with hB | ⟨hU, c, hc, s, hsU, n, hn, hfin, hex, hmin⟩
  · exact mem_skolemStep_iff.mpr (Or.inl (h hB))
  · refine mem_skolemStep_iff.mpr (Or.inr ⟨hU, c, hc, s, hsU, n, hn, ?_, hex, hmin⟩)
    obtain ⟨m, rfl, xs, rfl⟩ := isFinSeq_iff.mp hfin
    exact isFinSeq_iff.mpr ⟨m, rfl, fun i ↦ ⟨(xs i).1, h (xs i).2⟩, rfl⟩

/-- `skolemIter U R A n` is monotone in `A`. -/
theorem skolemIter_mono_set {U R A₁ A₂ : ZFSet.{u}} (h : A₁ ⊆ A₂) (n : ℕ) :
    skolemIter U R A₁ n ⊆ skolemIter U R A₂ n := by
  induction n with
  | zero => exact h
  | succ n ih => exact skolemStep_mono_set ih

/-- `skolemHull U R A` is monotone in `A`. -/
theorem skolemHull_mono_set {U R A₁ A₂ : ZFSet.{u}} (h : A₁ ⊆ A₂) :
    skolemHull U R A₁ ⊆ skolemHull U R A₂ := by
  intro x hx
  obtain ⟨n, hn⟩ := mem_skolemHull_iff.mp hx
  exact mem_skolemHull_iff.mpr ⟨n, skolemIter_mono_set h n hn⟩

/-- `skolemHull` commutes with nonempty linearly-ordered directed unions. -/
theorem skolemHull_iUnion_of_monotone {ι : Type*} [Small.{u} ι] [LinearOrder ι] [Nonempty ι]
    {U R : ZFSet.{u}} {B : ι → ZFSet.{u}} (hB : Monotone B) :
    skolemHull U R (⋃ i, B i) = ⋃ i, skolemHull U R (B i) := by
  ext x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := mem_skolemHull_iff.mp hx
    suffices hIter : ∀ k : ℕ, skolemIter U R (⋃ i, B i) k ⊆ ⋃ i, skolemHull U R (B i) from
      hIter n hn
    intro k
    induction k with
    | zero =>
      intro z hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨i, subset_skolemHull U R (B i) hi⟩
    | succ k ih =>
      intro w hw
      rcases mem_skolemStep_iff.mp hw with hprev | ⟨hU, c, hc, s, hsU, m, hm, hfin, hex, hmin⟩
      · exact ih hprev
      · obtain ⟨d, rfl, xs, rfl⟩ := isFinSeq_iff.mp hfin
        have hxsU : ∀ j : Fin d, ∃ i : ι, ∃ t : ℕ, (xs j).1 ∈ skolemIter U R (B i) t := fun j ↦ by
          obtain ⟨i, hi⟩ := mem_iUnion.mp (ih (xs j).2)
          obtain ⟨t, ht⟩ := mem_skolemHull_iff.mp hi
          exact ⟨i, t, ht⟩
        choose idx tim hmem using hxsU
        have hFinMax : ∀ (k₀ : ℕ) (f : Fin k₀ → ι) (g : Fin k₀ → ℕ),
            ∃ (i₀ : ι) (t₀ : ℕ), ∀ j : Fin k₀, f j ≤ i₀ ∧ g j ≤ t₀ := by
          intro k₀
          induction k₀ with
          | zero => intro _ _; exact ⟨Classical.arbitrary ι, 0, fun j ↦ j.elim0⟩
          | succ k₀ ihk =>
            intro f g
            obtain ⟨i₁, t₁, h1⟩ := ihk (fun j ↦ f j.succ) (fun j ↦ g j.succ)
            refine ⟨max (f 0) i₁, max (g 0) t₁, fun j ↦ ?_⟩
            cases j using Fin.cases with
            | zero => exact ⟨le_max_left _ _, le_max_left _ _⟩
            | succ j' => exact ⟨(h1 j').1.trans (le_max_right _ _),
                (h1 j').2.trans (le_max_right _ _)⟩
        obtain ⟨i₀, t₀, hle⟩ := hFinMax d idx tim
        have hfin' : IsFinSeq (natZF d) (skolemIter U R (B i₀) t₀) (encodeTuple xs) := by
          refine isFinSeq_iff.mpr ⟨d, rfl, fun j ↦ ⟨(xs j).1, ?_⟩, rfl⟩
          exact skolemIter_mono (hle j).2 (skolemIter_mono_set (hB (hle j).1) (tim j) (hmem j))
        have hwStep : w ∈ skolemStep U R (skolemIter U R (B i₀) t₀) :=
          mem_skolemStep_iff.mpr (Or.inr ⟨hU, c, hc, encodeTuple xs, hsU, natZF d, hm, hfin',
            hex, hmin⟩)
        exact mem_iUnion.mpr ⟨i₀, mem_skolemHull_iff.mpr ⟨t₀ + 1, hwStep⟩⟩
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact skolemHull_mono_set (fun z hz ↦ mem_iUnion.mpr ⟨i, hz⟩) hi

/-- Any Lean injection `A → B` between ZFC sets yields an `IsZFInjection A B f`. -/
private lemma exists_isZFInjection_of_inj {A B : ZFSet.{u}} {g : A → B}
    (hg : Function.Injective g) : ∃ f : ZFSet.{u}, IsZFInjection A B f := by
  let f : ZFSet.{u} := ⋃ x : A, ({pair x.1 (g x).1} : ZFSet.{u})
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨x, hx⟩ := mem_iUnion.mp hp
    rw [mem_singleton.mp hx]
    exact pair_mem_prod.mpr ⟨x.2, (g x).2⟩
  · intro x hx
    refine ⟨(g ⟨x, hx⟩).1, mem_iUnion.mpr ⟨⟨x, hx⟩, mem_singleton.mpr rfl⟩, fun y hy ↦ ?_⟩
    obtain ⟨a, ha⟩ := mem_iUnion.mp hy
    obtain ⟨hxa, hya⟩ := pair_injective (mem_singleton.mp ha)
    have haEq : a = ⟨x, hx⟩ := Subtype.ext hxa.symm
    rw [hya, haEq]
  · intro x₁ _ x₂ _ y h1 h2
    obtain ⟨a₁, ha₁⟩ := mem_iUnion.mp h1
    obtain ⟨a₂, ha₂⟩ := mem_iUnion.mp h2
    obtain ⟨hx1, hy1⟩ := pair_injective (mem_singleton.mp ha₁)
    obtain ⟨hx2, hy2⟩ := pair_injective (mem_singleton.mp ha₂)
    have hga : g a₁ = g a₂ := Subtype.ext (hy1.symm.trans hy2)
    rw [hx1, hx2, hg hga]

/-- Under `V = L`, every infinite cardinal `μ` satisfies `(skolemHull U R A).card ≤ μ` whenever
`A.card ≤ μ`. -/
theorem card_skolemHull_le (hVL : constructibleClass.{u} = Set.univ)
    {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ)
    {U R A : ZFSet.{u}} (hAU : A ⊆ U)
    (hwo : IsWellOrder U (fun x y : U ↦ pair x.1 y.1 ∈ R))
    (hA : A.card ≤ μ) : (skolemHull U R A).card ≤ μ := by
  have hmemL : ∀ x : ZFSet.{u}, x ∈ constructibleClass.{u} := fun x ↦ by
    rw [hVL]; exact Set.mem_univ x
  have hordCard : constructibleClass.{u}.IsInnerModelCardinal μ.ord :=
    ZFClass.isInnerModelCardinal_ord μ (hmemL μ.ord.toZFSet)
  have hAord : #A ≤ #μ.ord.toZFSet := by
    rw [cardinalMk_coe_sort, cardinalMk_coe_sort, Ordinal.card_toZFSet, Cardinal.card_ord]
    exact Cardinal.lift_le.mpr hA
  obtain ⟨⟨e, he⟩⟩ := (Cardinal.le_def A μ.ord.toZFSet).mp hAord
  obtain ⟨f₀, hf₀⟩ := exists_isZFInjection_of_inj he
  have hω : Ordinal.omega0 ≤ μ.ord := by
    rw [← Cardinal.ord_aleph0]; exact Cardinal.ord_le_ord.mpr hμ
  obtain ⟨f, _, hf⟩ := exists_isZFInjection_skolemHull isInnerModelZFC_constructibleClass_aux hω
    hordCard (hmemL U) (hmemL R) (hmemL A) hAU hwo ⟨f₀, hmemL f₀, hf₀⟩
  calc (skolemHull U R A).card ≤ μ.ord.toZFSet.card := card_le_of_isZFInjection hf
    _ = μ := by rw [Ordinal.card_toZFSet, Cardinal.card_ord]

/-! ### 2. $\Delta_0$ Predicates for Clubs, Counterexamples, and Diamond Sequences -/

private lemma mem_trans_of_pair_mem {u x y : ZFSet.{u}} (hu : u.IsTransitive)
    (h : pair x y ∈ u) : x ∈ u ∧ y ∈ u :=
  ⟨hu.mem_trans (mem_singleton.mpr rfl)
    (hu.mem_trans (show ({x} : ZFSet.{u}) ∈ pair x y by simp [pair]) h),
   hu.mem_trans (mem_insert_iff.mpr (Or.inr (mem_singleton.mpr rfl)))
    (hu.mem_trans (show ({x, y} : ZFSet.{u}) ∈ pair x y by simp [pair]) h)⟩

private lemma toZFSet_subset_of_le {a b : Ordinal.{u}} (h : a ≤ b) :
    a.toZFSet ⊆ b.toZFSet := fun _ hz ↦ by
  obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_of_lt_of_le hγ h)

/-- `IsClubZF α C` asserts that `C ⊆ α` is unbounded in `α` and closed under limit points `< α`. -/
private def IsClubZF (α C : ZFSet.{u}) : Prop :=
  C ⊆ α ∧
  (∀ ξ ∈ α, ∃ η ∈ C, ξ ∈ η) ∧
  (∀ β ∈ α, (∃ _ ∈ β, True) → (∀ ξ ∈ β, ∃ η ∈ C, ξ ∈ η ∧ η ∈ β) → β ∈ C)

/-- `IsCounterexample α S f p` asserts that `p = pair A C` where `A ⊆ α`, `IsClubZF α C`, and
`A ∩ β ≠ a` whenever `β ∈ C ∩ S` and `pair β a ∈ f`. -/
private def IsCounterexample (α S f p : ZFSet.{u}) : Prop :=
  ∃ A C : ZFSet.{u}, p = pair A C ∧ A ⊆ α ∧ IsClubZF α C ∧
    ∀ β ∈ C, β ∈ S → ∀ β' a : ZFSet.{u}, pair β' a ∈ f → β' = β →
      (∃ x ∈ A, x ∈ β ∧ x ∉ a) ∨ (∃ x ∈ a, ¬ (x ∈ A ∧ x ∈ β))

/-- `IsSubFn α f` asserts that `f` consists of pairs `(ξ, a)` with `ξ ∈ α` and `a ⊆ ξ`, and has
every `ξ ∈ α` in its domain. -/
private def IsSubFn (α f : ZFSet.{u}) : Prop :=
  (∀ q ∈ f, ∃ ξ a : ZFSet.{u}, q = pair ξ a ∧ ξ ∈ α ∧ a ⊆ ξ) ∧
  (∀ ξ ∈ α, ∃ ξ' a : ZFSet.{u}, pair ξ' a ∈ f ∧ ξ' = ξ)

private lemma isD0_isClubZF :
    IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦ IsClubZF (xs 0) (xs 1)) := by
  have h1 : IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦ xs 1 ⊆ xs 0) :=
    isD0_subset.relabel ![1, 0]
  have h2 : IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦ ∀ ξ ∈ xs 0, ∃ η ∈ xs 1, ξ ∈ η) :=
    (IsD0.bdAll (0 : Fin 2) (IsD0.bdEx (2 : Fin 3) (IsD0.of_mem (n := 4) 1 0))).congr
      fun _ ↦ Iff.rfl
  have h3 : IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦
      ∀ β ∈ xs 0, (∃ _ ∈ β, True) → (∀ ξ ∈ β, ∃ η ∈ xs 1, ξ ∈ η ∧ η ∈ β) → β ∈ xs 1) := by
    have h := IsD0.bdAll (0 : Fin 2) <|
      (IsD0.bdEx (0 : Fin 3) (IsD0.top (n := 4))).imp <|
      (IsD0.bdAll (0 : Fin 3) <| IsD0.bdEx (3 : Fin 4) <|
        (IsD0.of_mem (n := 5) 1 0).and (IsD0.of_mem (n := 5) 0 2)).imp <|
      IsD0.of_mem (n := 3) 0 2
    exact h.congr fun _ ↦ Iff.rfl
  exact (h1.and (h2.and h3)).congr fun _ ↦ Iff.rfl

private lemma isD0_isCounterexample :
    IsD0 4 (fun xs : Fin 4 → ZFSet.{u} ↦ IsCounterexample (xs 0) (xs 1) (xs 2) (xs 3)) := by
  have hA : IsD0 6 (fun xs : Fin 6 → ZFSet.{u} ↦ xs 0 ⊆ xs 2) :=
    isD0_subset.relabel (![0, 2] : Fin 2 → Fin 6)
  have hC : IsD0 6 (fun xs : Fin 6 → ZFSet.{u} ↦ IsClubZF (xs 2) (xs 1)) :=
    isD0_isClubZF.relabel (![2, 1] : Fin 2 → Fin 6)
  have hFail : IsD0 6 (fun xs : Fin 6 → ZFSet.{u} ↦
      ∀ β ∈ xs 1, β ∈ xs 3 → ∀ β' a : ZFSet.{u}, pair β' a ∈ xs 4 → β' = β →
        (∃ x ∈ xs 0, x ∈ β ∧ x ∉ a) ∨ (∃ x ∈ a, ¬ (x ∈ xs 0 ∧ x ∈ β))) := by
    have h := IsD0.bdAll (1 : Fin 6) <| (IsD0.of_mem (n := 7) 0 4).imp <|
      IsD0.bdAll_pair_mem (5 : Fin 7) <| (IsD0.of_eq (n := 9) 0 2).imp <|
      (IsD0.bdEx (3 : Fin 9) <|
        (IsD0.of_mem (n := 10) 0 3).and (IsD0.of_mem (n := 10) 0 2).not).or
      (IsD0.bdEx (1 : Fin 9) <|
        ((IsD0.of_mem (n := 10) 0 4).and (IsD0.of_mem (n := 10) 0 3)).not)
    exact h.congr fun _ ↦ Iff.rfl
  exact (IsD0.bdEx_eq_pair (3 : Fin 4) (hA.and (hC.and hFail))).congr fun _ ↦ Iff.rfl

private lemma isD0_isSubFn :
    IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦ IsSubFn (xs 0) (xs 1)) := by
  have h1 : IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦
      ∀ q ∈ xs 1, ∃ ξ a : ZFSet.{u}, q = pair ξ a ∧ ξ ∈ xs 0 ∧ a ⊆ ξ) := by
    have h := IsD0.bdAll (1 : Fin 2) <| IsD0.bdEx_eq_pair (0 : Fin 3) <|
      (IsD0.of_mem (n := 5) 0 3).and (isD0_subset.relabel (![1, 0] : Fin 2 → Fin 5))
    exact h.congr fun _ ↦ Iff.rfl
  have h2 : IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦
      ∀ ξ ∈ xs 0, ∃ ξ' a : ZFSet.{u}, pair ξ' a ∈ xs 1 ∧ ξ' = ξ) := by
    have h := IsD0.bdAll (0 : Fin 2) <| IsD0.bdEx_pair_mem (2 : Fin 3) <|
      IsD0.of_eq (n := 5) 0 2
    exact h.congr fun _ ↦ Iff.rfl
  exact (h1.and h2).congr fun _ ↦ Iff.rfl

private lemma isCounterexample_iff {α S f p : ZFSet.{u}} :
    IsCounterexample α S f p ↔
      ∃ A C : ZFSet.{u}, p = pair A C ∧ A ⊆ α ∧ IsClubZF α C ∧
        ∀ β ∈ C, β ∈ S → ∀ a : ZFSet.{u}, pair β a ∈ f → A ∩ β ≠ a := by
  constructor
  · rintro ⟨A, C, rfl, hA, hC, hFail⟩
    refine ⟨A, C, rfl, hA, hC, fun β hβC hβS a hpa hEq ↦ ?_⟩
    rcases hFail β hβC hβS β a hpa rfl with ⟨x, hxA, hxβ, hxa⟩ | ⟨x, hxa, hnot⟩
    · exact hxa (hEq ▸ mem_inter.mpr ⟨hxA, hxβ⟩)
    · exact hnot (mem_inter.mp (hEq.symm ▸ hxa))
  · rintro ⟨A, C, rfl, hA, hC, hFail⟩
    refine ⟨A, C, rfl, hA, hC, fun β hβC hβS β' a hpa hEq ↦ ?_⟩
    subst hEq
    have hne : A ∩ β' ≠ a := hFail β' hβC hβS a hpa
    by_contra hnot
    push Not at hnot
    apply hne; ext x
    exact ⟨fun hx ↦ hnot.1 x (mem_inter.mp hx).1 (mem_inter.mp hx).2,
      fun hx ↦ mem_inter.mpr (hnot.2 x hx)⟩

/-! ### 3. Translation Between `κ.ord.ToType` and `κ.ord.toZFSet` -/

private lemma toType_symm_lt_iff {o : Ordinal.{u}} {x y : o.ToType} :
    x < y ↔ (Ordinal.ToType.mk.symm x).1 < (Ordinal.ToType.mk.symm y).1 :=
  Ordinal.ToType.mk.symm.lt_iff_lt.symm

private lemma toType_symm_le_iff {o : Ordinal.{u}} {x y : o.ToType} :
    x ≤ y ↔ (Ordinal.ToType.mk.symm x).1 ≤ (Ordinal.ToType.mk.symm y).1 :=
  Ordinal.ToType.mk.symm.le_iff_le.symm

private lemma toType_mk_symm_val {o : Ordinal.{u}} {a : Ordinal.{u}} (ha : a < o) :
    (Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨a, ha⟩)).1 = a := by
  simp

private lemma toType_mk_eta {o : Ordinal.{u}} (x : o.ToType) :
    Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm x).1, (Ordinal.ToType.mk.symm x).2⟩ = x := by
  rw [Subtype.eta, OrderIso.apply_symm_apply]

/-- Canonical encoding of a subset `X : Set o.ToType` as a `ZFSet` subset of `o.toZFSet`. -/
private noncomputable def toZFSub {o : Ordinal.{u}} (X : Set o.ToType) : ZFSet.{u} :=
  o.toZFSet.sep (fun z ↦ ∃ h : z.rank < o, Ordinal.ToType.mk ⟨z.rank, h⟩ ∈ X)

private lemma toZFSub_subset {o : Ordinal.{u}} (X : Set o.ToType) :
    toZFSub X ⊆ o.toZFSet := fun _ hz ↦ (mem_sep.mp hz).1

private lemma mem_toZFSub_iff {o : Ordinal.{u}} {X : Set o.ToType} {γ : Ordinal.{u}}
    (hγ : γ < o) : γ.toZFSet ∈ toZFSub X ↔ Ordinal.ToType.mk ⟨γ, hγ⟩ ∈ X := by
  simp only [toZFSub, mem_sep, Ordinal.toZFSet_mem_toZFSet_iff, Ordinal.rank_toZFSet]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hγ, hγ, h⟩⟩

/-- Canonical decoding of a `ZFSet` `Y` into a subset of `o.ToType`. -/
private noncomputable def ofZFSub {o : Ordinal.{u}} (Y : ZFSet.{u}) : Set o.ToType :=
  {x : o.ToType | (Ordinal.ToType.mk.symm x).1.toZFSet ∈ Y}

private lemma isClubZF_toZFSub {o : Ordinal.{u}} (ho : Order.IsSuccLimit o) {C : Set o.ToType}
    (hC : IsClub C) : IsClubZF o.toZFSet (toZFSub C) := by
  refine ⟨toZFSub_subset C, ?_, ?_⟩
  · intro ξ hξ
    obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hξ
    have hα1 : α + 1 < o := ho.add_one_lt hα
    obtain ⟨η, hηC, hle⟩ := hC.isCofinal (Ordinal.ToType.mk ⟨α + 1, hα1⟩)
    let β : Ordinal.{u} := (Ordinal.ToType.mk.symm η).1
    have hβo : β < o := (Ordinal.ToType.mk.symm η).2
    have hαβ : α < β := by
      have h1 : α + 1 ≤ β := by
        have := toType_symm_le_iff.mp hle
        rwa [toType_mk_symm_val hα1] at this
      exact lt_of_lt_of_le (lt_add_of_pos_right α zero_lt_one) h1
    refine ⟨β.toZFSet, (mem_toZFSub_iff hβo).mpr ?_, Ordinal.toZFSet_mem_toZFSet_iff.mpr hαβ⟩
    rwa [toType_mk_eta η]
  · intro β hβ ⟨ξ₀, hξ₀, _⟩ hlim
    obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβ
    obtain ⟨δ₀, hδ₀, _⟩ := Ordinal.mem_toZFSet_iff.mp hξ₀
    have hγpos : 0 < γ := lt_of_le_of_lt zero_le hδ₀
    let xγ : o.ToType := Ordinal.ToType.mk ⟨γ, hγ⟩
    let t : Set o.ToType := C ∩ Set.Iio xγ
    have htSub : t ⊆ C := Set.inter_subset_left
    have htNe : t.Nonempty := by
      obtain ⟨η, hηC, _, hηγ⟩ := hlim (0 : Ordinal.{u}).toZFSet
        (Ordinal.toZFSet_mem_toZFSet_iff.mpr hγpos)
      obtain ⟨δ, hδo, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (toZFSub_subset C hηC)
      refine ⟨Ordinal.ToType.mk ⟨δ, hδo⟩, (mem_toZFSub_iff hδo).mp hηC, ?_⟩
      exact Ordinal.ToType.mk.lt_iff_lt.mpr (Ordinal.toZFSet_mem_toZFSet_iff.mp hηγ)
    have hLUB : IsLUB t xγ := by
      refine ⟨fun y hy ↦ le_of_lt hy.2, fun u hu ↦ ?_⟩
      by_contra hnot
      have huγ : u < xγ := not_le.mp hnot
      let μ : Ordinal.{u} := (Ordinal.ToType.mk.symm u).1
      have hμγ : μ < γ := by
        have := toType_symm_lt_iff.mp huγ
        rwa [toType_mk_symm_val hγ] at this
      obtain ⟨η, hηC, hμη, hηγ⟩ := hlim μ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hμγ)
      obtain ⟨δ, hδo, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (toZFSub_subset C hηC)
      let y : o.ToType := Ordinal.ToType.mk ⟨δ, hδo⟩
      have hyT : y ∈ t := ⟨(mem_toZFSub_iff hδo).mp hηC,
        Ordinal.ToType.mk.lt_iff_lt.mpr (Ordinal.toZFSet_mem_toZFSet_iff.mp hηγ)⟩
      have huy : u < y := toType_symm_lt_iff.mpr (by
        rw [toType_mk_symm_val hδo]; exact Ordinal.toZFSet_mem_toZFSet_iff.mp hμη)
      exact not_lt.mpr (hu hyT) huy
    exact (mem_toZFSub_iff hγ).mpr (hC.isLUB_mem htSub htNe hLUB)

private lemma isClub_ofZFSub {o : Ordinal.{u}} {C : ZFSet.{u}}
    (hC : IsClubZF o.toZFSet C) : IsClub (ofZFSub (o := o) C) := by
  refine ⟨dirSupClosed_iff_of_linearOrder.mpr fun t ht htNe x hx ↦ ?_, fun a ↦ ?_⟩
  · by_cases hxt : x ∈ t
    · exact ht hxt
    · let γ : Ordinal.{u} := (Ordinal.ToType.mk.symm x).1
      have hγo : γ < o := (Ordinal.ToType.mk.symm x).2
      obtain ⟨y₀, hy₀t⟩ := htNe
      have hy₀x : y₀ < x := lt_of_le_of_ne (hx.1 hy₀t) (fun h ↦ hxt (h ▸ hy₀t))
      have hγpos : 0 < γ := lt_of_le_of_lt zero_le (toType_symm_lt_iff.mp hy₀x)
      refine hC.2.2 γ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hγo)
        ⟨(0 : Ordinal.{u}).toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hγpos, trivial⟩
        fun ξ hξ ↦ ?_
      obtain ⟨δ, hδγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hξ
      let u : o.ToType := Ordinal.ToType.mk ⟨δ, lt_trans hδγ hγo⟩
      have hux : u < x := toType_symm_lt_iff.mpr (by rw [toType_mk_symm_val]; exact hδγ)
      have hnotUB : ¬ (∀ y ∈ t, y ≤ u) := fun hub ↦ not_lt.mpr (hx.2 hub) hux
      push Not at hnotUB
      obtain ⟨y, hyt, huy⟩ := hnotUB
      have hyx : y < x := lt_of_le_of_ne (hx.1 hyt) (fun h ↦ hxt (h ▸ hyt))
      refine ⟨(Ordinal.ToType.mk.symm y).1.toZFSet, ht hyt, ?_, ?_⟩
      · have hδy : δ < (Ordinal.ToType.mk.symm y).1 := by
          have := toType_symm_lt_iff.mp huy
          rwa [toType_mk_symm_val] at this
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hδy
      · exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (toType_symm_lt_iff.mp hyx)
  · let γ : Ordinal.{u} := (Ordinal.ToType.mk.symm a).1
    have hγo : γ < o := (Ordinal.ToType.mk.symm a).2
    obtain ⟨η, hηC, hγη⟩ := hC.2.1 γ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hγo)
    obtain ⟨δ, hδo, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (hC.1 hηC)
    refine ⟨Ordinal.ToType.mk ⟨δ, hδo⟩, ?_, ?_⟩
    · change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨δ, hδo⟩)).1.toZFSet ∈ C
      rw [toType_mk_symm_val hδo]; exact hηC
    · exact le_of_lt (toType_symm_lt_iff.mpr (by
        rw [toType_mk_symm_val hδo]; exact Ordinal.toZFSet_mem_toZFSet_iff.mp hγη))

/-! ### 4. Global `<_L`-Well-Order and Transfinite Diamond Recursion -/

/-- Under `V = L`, the global constructible well-order relation `x <_L y`. -/
private def ltL (hVL : constructibleClass.{u} = Set.univ) (x y : ZFSet.{u}) : Prop :=
  phiGlobalWL.{u}.Realize Empty.elim
    ![(⟨x, hVL.symm ▸ Set.mem_univ x⟩ : constructibleClass.{u}),
      (⟨y, hVL.symm ▸ Set.mem_univ y⟩ : constructibleClass.{u})]

private lemma wf_ltL (hVL : constructibleClass.{u} = Set.univ) : WellFounded (ltL hVL) := by
  have hwo := isWellOrder_phiGlobalWL_constructibleClass.{u}
  refine Subrelation.wf (r := InvImage (fun a b : constructibleClass.{u} ↦
      phiGlobalWL.{u}.Realize Empty.elim ![a, b])
      (fun x : ZFSet.{u} ↦ (⟨x, hVL.symm ▸ Set.mem_univ x⟩ : constructibleClass.{u})))
    (fun h ↦ h) (InvImage.wf _ hwo.wf)

private lemma ltL_iff_mem_sOrder {hVL : constructibleClass.{u} = Set.univ}
    {θ : Ordinal.{u}} {x y : ZFSet.{u}} (hy : y ∈ jensen θ) :
    ltL hVL x y ↔ pair x y ∈ sOrder (Ordinal.omega0 * θ) := by
  have hyS : (⟨y, hVL.symm ▸ Set.mem_univ y⟩ : constructibleClass.{u}).1 ∈
      sStage (Ordinal.omega0 * θ) :=
    (ZFSet.ext_iff.mp (sStage_omega0_mul θ) y).mpr hy
  exact realize_phiGlobalWL_iff_mem_sOrder hyS

private lemma mem_jensen_of_ltL {hVL : constructibleClass.{u} = Set.univ}
    {β : Ordinal.{u}} {x y : ZFSet.{u}} (hy : y ∈ jensen β) (hxy : ltL hVL x y) :
    x ∈ jensen β :=
  initSeg_jensen_phiGlobalWL β ⟨y, hVL.symm ▸ Set.mem_univ y⟩ hy
    ⟨x, hVL.symm ▸ Set.mem_univ x⟩ hxy

/-- Given `S_zf : ZFSet`, the `<_L`-least diamond guessing value `A_α ⊆ α.toZFSet` defined by
transfinite recursion on `α : Ordinal`. -/
private noncomputable def diamondVal (hVL : constructibleClass.{u} = Set.univ)
    (S_zf : ZFSet.{u}) : Ordinal.{u} → ZFSet.{u} :=
  WellFounded.fix wellFounded_lt fun α rec ↦ by
    classical
    let fα : ZFSet.{u} := ⋃ β : Set.Iio α, ({pair β.1.toZFSet (rec β.1 β.2)} : ZFSet.{u})
    exact if h : ({p : ZFSet.{u} | IsCounterexample α.toZFSet S_zf fα p}).Nonempty then
      Classical.choose (isCounterexample_iff.mp
        (WellFounded.min_mem (wf_ltL hVL)
          {p : ZFSet.{u} | IsCounterexample α.toZFSet S_zf fα p} h))
    else ∅

/-- Graph `f_α = {(β, A_β) | β < α}` of `diamondVal` restricted to `α`. -/
private noncomputable def diamondGraph (hVL : constructibleClass.{u} = Set.univ)
    (S_zf : ZFSet.{u}) (α : Ordinal.{u}) : ZFSet.{u} :=
  ⋃ β : Set.Iio α, ({pair β.1.toZFSet (diamondVal hVL S_zf β.1)} : ZFSet.{u})

private lemma pair_mem_diamondGraph_iff {hVL : constructibleClass.{u} = Set.univ}
    {S_zf : ZFSet.{u}} {α : Ordinal.{u}} {x y : ZFSet.{u}} :
    pair x y ∈ diamondGraph hVL S_zf α ↔
      ∃ β < α, x = β.toZFSet ∧ y = diamondVal hVL S_zf β := by
  simp only [diamondGraph, mem_iUnion, mem_singleton]
  constructor
  · rintro ⟨⟨β, hβ⟩, hEq⟩
    obtain ⟨hx, hy⟩ := pair_injective hEq
    exact ⟨β, hβ, hx, hy⟩
  · rintro ⟨β, hβ, rfl, rfl⟩
    exact ⟨⟨β, hβ⟩, rfl⟩

private lemma diamondVal_subset {hVL : constructibleClass.{u} = Set.univ}
    (S_zf : ZFSet.{u}) (α : Ordinal.{u}) :
    diamondVal hVL S_zf α ⊆ α.toZFSet := by
  classical
  rw [diamondVal, WellFounded.fix_eq]
  dsimp only
  split_ifs with h
  · exact (Classical.choose_spec (isCounterexample_iff.mp
      (WellFounded.min_mem (wf_ltL hVL) _ h))).choose_spec.2.1
  · exact fun _ hx ↦ (notMem_empty _ hx).elim

private lemma diamondVal_eq_of_min_counterexample {hVL : constructibleClass.{u} = Set.univ}
    {S_zf : ZFSet.{u}} {α : Ordinal.{u}} {A C : ZFSet.{u}}
    (hCE : IsCounterexample α.toZFSet S_zf (diamondGraph hVL S_zf α) (pair A C))
    (hMin : ∀ p' : ZFSet.{u}, ltL hVL p' (pair A C) →
      ¬ IsCounterexample α.toZFSet S_zf (diamondGraph hVL S_zf α) p') :
    diamondVal hVL S_zf α = A := by
  classical
  have hEx : ({p : ZFSet.{u} |
      IsCounterexample α.toZFSet S_zf (diamondGraph hVL S_zf α) p}).Nonempty :=
    ⟨pair A C, hCE⟩
  have hEqFix : diamondVal hVL S_zf α =
      Classical.choose (isCounterexample_iff.mp
        (WellFounded.min_mem (wf_ltL hVL)
          {p : ZFSet.{u} | IsCounterexample α.toZFSet S_zf (diamondGraph hVL S_zf α) p} hEx)) := by
    conv_lhs => rw [diamondVal, WellFounded.fix_eq]
    dsimp only
    split_ifs with h
    · rfl
    · exact (h hEx).elim
  rw [hEqFix]
  let pMin := WellFounded.min (wf_ltL hVL)
    {p : ZFSet.{u} | IsCounterexample α.toZFSet S_zf (diamondGraph hVL S_zf α) p} hEx
  have hpMinMem : IsCounterexample α.toZFSet S_zf (diamondGraph hVL S_zf α) pMin :=
    WellFounded.min_mem (wf_ltL hVL) _ hEx
  have hNotLt1 : ¬ ltL hVL pMin (pair A C) := fun hlt ↦ hMin pMin hlt hpMinMem
  have hNotLt2 : ¬ ltL hVL (pair A C) pMin :=
    WellFounded.not_lt_min (wf_ltL hVL) _ (x := pair A C) hCE
  have hwo := isWellOrder_phiGlobalWL_constructibleClass.{u}
  have hpEq : pMin = pair A C :=
    congrArg Subtype.val (hwo.trichotomous ⟨pMin, hVL.symm ▸ Set.mem_univ pMin⟩
      ⟨pair A C, hVL.symm ▸ Set.mem_univ (pair A C)⟩ hNotLt1 hNotLt2)
  obtain ⟨C', hpairEq, _⟩ := Classical.choose_spec (isCounterexample_iff.mp hpMinMem)
  exact (pair_injective (hpairEq.symm.trans hpEq)).1

private lemma isCounterexample_graph_mono {hVL : constructibleClass.{u} = Set.univ}
    {S_zf : ZFSet.{u}} {α κ : Ordinal.{u}} (hακ : α ≤ κ) {p : ZFSet.{u}} :
    IsCounterexample α.toZFSet S_zf (diamondGraph hVL S_zf α) p ↔
      IsCounterexample α.toZFSet S_zf (diamondGraph hVL S_zf κ) p := by
  simp only [isCounterexample_iff]
  refine exists_congr fun A ↦ exists_congr fun C ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hC ↦
    forall_congr' fun β ↦ imp_congr_right fun hβC ↦ imp_congr_right fun _ ↦
    forall_congr' fun a ↦ imp_congr_left ?_
  obtain ⟨γ, hγα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (hC.1 hβC)
  simp only [pair_mem_diamondGraph_iff]
  constructor
  · rintro ⟨δ, hδα, hEq, ha⟩; exact ⟨δ, lt_of_lt_of_le hδα hακ, hEq, ha⟩
  · rintro ⟨δ, _, hEq, ha⟩
    have hγδ : γ = δ := Ordinal.toZFSet_injective hEq
    subst hγδ
    exact ⟨γ, hγα, rfl, ha⟩

private lemma isSubFn_diamondGraph {hVL : constructibleClass.{u} = Set.univ}
    (S_zf : ZFSet.{u}) (κ : Ordinal.{u}) :
    IsSubFn κ.toZFSet (diamondGraph hVL S_zf κ) := by
  refine ⟨fun q hq ↦ ?_, fun ξ hξ ↦ ?_⟩
  · obtain ⟨⟨β, hβκ⟩, hEq⟩ := mem_iUnion.mp hq
    rw [mem_singleton.mp hEq]
    exact ⟨β.toZFSet, diamondVal hVL S_zf β, rfl,
      Ordinal.toZFSet_mem_toZFSet_iff.mpr hβκ, diamondVal_subset S_zf β⟩
  · obtain ⟨β, hβκ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hξ
    exact ⟨β.toZFSet, diamondVal hVL S_zf β,
      pair_mem_diamondGraph_iff.mpr ⟨β, hβκ, rfl, rfl⟩, rfl⟩

/-! ### 5. Main Theorem: Stationary Diamond $\Diamond_\kappa(S)$ in $L$ -/

/-- **Jensen's Stationary Diamond in $L$ (Pillar C8a)**: assuming $V = L$, for every uncountable
regular cardinal `κ` and every stationary subset `S ⊆ κ.ord.ToType`, $\Diamond_\kappa(S)$ holds. -/
theorem hasDiamondOn_of_constructibleClass_eq_univ_aux
    (hVL : constructibleClass.{u} = Set.univ)
    {κ : Cardinal.{u}} {S : Set κ.ord.ToType}
    (hreg : κ.IsRegular) (hκ : ℵ₀ < κ) (hS : IsStationary S) :
    Cardinal.HasDiamondOn κ S := by
  classical
  have hκlim : Order.IsSuccLimit κ.ord := Cardinal.isSuccLimit_ord (le_of_lt hκ)
  have hcof : Order.cof κ.ord.ToType = κ := by rw [Ordinal.cof_toType, hreg.cof_ord]
  let S_zf : ZFSet.{u} := toZFSub S
  let f : ZFSet.{u} := diamondGraph hVL S_zf κ.ord
  let Aseq : (α : κ.ord.ToType) → Set (Set.Iio α) := fun α ↦
    {x : Set.Iio α | (Ordinal.ToType.mk.symm x.1).1.toZFSet ∈
      diamondVal hVL S_zf (Ordinal.ToType.mk.symm α).1}
  refine Cardinal.hasDiamondOn_iff.mpr ⟨Aseq, fun X ↦ ?_⟩
  by_contra hNotStat
  obtain ⟨C, hCclub, hDisj⟩ := not_isStationary_iff.mp hNotStat
  have hExCE : ({p : ZFSet.{u} | IsCounterexample κ.ord.toZFSet S_zf f p}).Nonempty := by
    refine ⟨pair (toZFSub X) (toZFSub C), isCounterexample_iff.mpr
      ⟨toZFSub X, toZFSub C, rfl, toZFSub_subset X, isClubZF_toZFSub hκlim hCclub, ?_⟩⟩
    intro β hβC hβS a hpa hEq
    obtain ⟨α, hακ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (toZFSub_subset C hβC)
    obtain ⟨α', _, hαEq, rfl⟩ := pair_mem_diamondGraph_iff.mp hpa
    have hα'Eq : α = α' := Ordinal.toZFSet_injective hαEq
    subst hα'Eq
    let xα : κ.ord.ToType := Ordinal.ToType.mk ⟨α, hακ⟩
    have hxC : xα ∈ C := (mem_toZFSub_iff hακ).mp hβC
    have hxS : xα ∈ S := (mem_toZFSub_iff hακ).mp hβS
    have hAeq : Subtype.val ⁻¹' X = Aseq xα := by
      ext ⟨y, hy⟩
      let γ : Ordinal.{u} := (Ordinal.ToType.mk.symm y).1
      have hγ : γ < κ.ord := (Ordinal.ToType.mk.symm y).2
      have hγα : γ < α := by
        have := toType_symm_lt_iff.mp hy
        rwa [toType_mk_symm_val hακ] at this
      have hyEq : Ordinal.ToType.mk ⟨γ, hγ⟩ = y := toType_mk_eta y
      have hmemEq : γ.toZFSet ∈ toZFSub X ∩ α.toZFSet ↔ γ.toZFSet ∈ diamondVal hVL S_zf α := by
        rw [hEq]
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Aseq, xα, toType_mk_symm_val hακ]
      rw [← hmemEq, mem_inter, mem_toZFSub_iff hγ, Ordinal.toZFSet_mem_toZFSet_iff, hyEq]
      exact ⟨fun h ↦ ⟨h, hγα⟩, fun h ↦ h.1⟩
    exact Set.disjoint_left.mp hDisj ⟨hxS, hAeq⟩ hxC
  let p₀ : ZFSet.{u} := WellFounded.min (wf_ltL hVL)
    {p : ZFSet.{u} | IsCounterexample κ.ord.toZFSet S_zf f p} hExCE
  have hp₀CE : IsCounterexample κ.ord.toZFSet S_zf f p₀ :=
    WellFounded.min_mem (wf_ltL hVL) _ hExCE
  have hp₀Min : ∀ p' : ZFSet.{u}, ltL hVL p' p₀ → ¬ IsCounterexample κ.ord.toZFSet S_zf f p' :=
    fun p' hlt hCE ↦ WellFounded.not_lt_min (wf_ltL hVL) _ (x := p') hCE hlt
  obtain ⟨X₀, C₀, hp₀Eq, hX₀sub, hC₀clubZF, _⟩ := isCounterexample_iff.mp hp₀CE
  have hmemJ : ∀ z : ZFSet.{u}, ∃ γ : Ordinal.{u}, z ∈ jensen γ := fun z ↦ by
    have hzL : z ∈ constructibleClass.{u} := by rw [hVL]; exact Set.mem_univ z
    rw [constructibleClass_eq_jensenClass_aux] at hzL
    exact mem_jensenClass_iff.mp hzL
  obtain ⟨γ₁, hγ₁⟩ := hmemJ κ.ord.toZFSet
  obtain ⟨γ₂, hγ₂⟩ := hmemJ S_zf
  obtain ⟨γ₃, hγ₃⟩ := hmemJ f
  obtain ⟨γ₄, hγ₄⟩ := hmemJ p₀
  let θ : Ordinal.{u} := max 1 (max γ₁ (max γ₂ (max γ₃ γ₄)))
  have hθ : 0 < θ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hκJ : κ.ord.toZFSet ∈ jensen θ := jensen_subset_of_le
    ((le_max_left _ _).trans (le_max_right _ _)) hγ₁
  have hSJ : S_zf ∈ jensen θ := jensen_subset_of_le
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hγ₂
  have hfJ : f ∈ jensen θ := jensen_subset_of_le
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)) hγ₃
  have hp₀J : p₀ ∈ jensen θ := jensen_subset_of_le
    ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)) hγ₄
  let P₀ : ZFSet.{u} := {κ.ord.toZFSet, S_zf, f, p₀}
  have hP0sub : P₀ ⊆ jensen θ := by
    intro z hz
    simp only [P₀, mem_insert_iff, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  let B : Ordinal.{u} → ZFSet.{u} := fun ξ ↦ ξ.toZFSet ∪ P₀
  let H : Ordinal.{u} → ZFSet.{u} := fun ξ ↦
    skolemHull (jensen θ) (sOrder (Ordinal.omega0 * θ)) (B ξ)
  have hBU : ∀ ξ ≤ κ.ord, B ξ ⊆ jensen θ := fun ξ hξ z hz ↦ by
    rcases mem_union.mp hz with h1 | h2
    · exact (isTransitive_jensen θ).mem_trans
        (toZFSet_subset_of_le hξ h1) hκJ
    · exact hP0sub h2
  have hwo : IsWellOrder (jensen θ)
      (fun a b : jensen θ ↦ pair a.1 b.1 ∈ sOrder (Ordinal.omega0 * θ)) := by
    rw [← sStage_omega0_mul θ]; exact isWellOrder_sOrder (Ordinal.omega0 * θ)
  have hHcard : ∀ ξ < κ.ord, (H ξ).card < κ := by
    intro ξ hξ
    let μ : Cardinal.{u} := max ℵ₀ ξ.card
    have hμlt : μ < κ := max_lt hκ (Cardinal.lt_ord.mp hξ)
    have hP0card : P₀.card ≤ ℵ₀ := by
      have hfin : Set.Finite {z : ZFSet.{u} | z ∈ P₀} := by
        have hEq : {z : ZFSet.{u} | z ∈ P₀} = ({κ.ord.toZFSet, S_zf, f, p₀} : Set ZFSet.{u}) := by
          ext z; simp [P₀]
        rw [hEq]; exact Set.toFinite _
      have hlt : #P₀ < Cardinal.lift.{u + 1, u} ℵ₀ := by
        rw [Cardinal.lift_aleph0]
        exact Cardinal.lt_aleph0_iff_finite.mpr hfin.to_subtype
      rw [cardinalMk_coe_sort, Cardinal.lift_lt] at hlt
      exact le_of_lt hlt
    have hBcard : (B ξ).card ≤ μ := by
      let g : B ξ → ξ.toZFSet ⊕ P₀ := fun z ↦
        if h1 : z.1 ∈ ξ.toZFSet then Sum.inl ⟨z.1, h1⟩
        else Sum.inr ⟨z.1, (mem_union.mp z.2).resolve_left h1⟩
      have hg : Function.Injective g := fun z₁ z₂ hEq ↦ by
        by_cases h1 : z₁.1 ∈ ξ.toZFSet <;> by_cases h2 : z₂.1 ∈ ξ.toZFSet <;>
          simp only [g, h1, h2, ↓reduceDIte, Sum.inl.injEq, Sum.inr.injEq,
            Subtype.mk.injEq, reduceCtorEq] at hEq
        · exact Subtype.ext hEq
        · exact Subtype.ext hEq
      have hInj : (B ξ).card ≤ ξ.toZFSet.card + P₀.card := by
        have h1 := Cardinal.mk_le_of_injective hg
        simp only [Cardinal.mk_sum, Cardinal.lift_id, cardinalMk_coe_sort,
          ← Cardinal.lift_add, Cardinal.lift_le] at h1
        exact h1
      calc (B ξ).card ≤ ξ.toZFSet.card + P₀.card := hInj
        _ ≤ μ + μ := add_le_add (by rw [Ordinal.card_toZFSet]; exact le_max_right _ _)
            (hP0card.trans (le_max_left _ _))
        _ = μ := Cardinal.add_eq_self (le_max_left _ _)
    exact lt_of_le_of_lt (card_skolemHull_le hVL (le_max_left _ _) (hBU ξ hξ.le) hwo hBcard) hμlt
  have hHmono : ∀ {ξ₁ ξ₂ : Ordinal.{u}}, ξ₁ ≤ ξ₂ → H ξ₁ ⊆ H ξ₂ := fun hle ↦
    skolemHull_mono_set fun z hz ↦ mem_union.mpr ((mem_union.mp hz).elim
      (fun h1 ↦ Or.inl (toZFSet_subset_of_le hle h1)) Or.inr)
  let Tset : Ordinal.{u} → Set Ordinal.{u} := fun ξ ↦
    Set.Iic ξ ∪ {η : Ordinal.{u} | η < κ.ord ∧ η.toZFSet ∈ H ξ}
  have hTbd : ∀ ξ < κ.ord, ∃ b < κ.ord, ∀ η ∈ Tset ξ, η < b := by
    intro ξ hξ
    let U : Set κ.ord.ToType :=
      {y : κ.ord.ToType | (Ordinal.ToType.mk.symm y).1.toZFSet ∈ H ξ}
    have hUcard : #U < κ := by
      let g : U → H ξ := fun y ↦ ⟨(Ordinal.ToType.mk.symm y.1).1.toZFSet, y.2⟩
      have hg : Function.Injective g := fun y₁ y₂ hEq ↦ Subtype.ext <|
        Ordinal.ToType.mk.symm.injective (Subtype.ext
          (Ordinal.toZFSet_injective (congrArg Subtype.val hEq)))
      have hle : Cardinal.lift.{u + 1, u} #U ≤ Cardinal.lift.{u, u + 1} #(H ξ) :=
        Cardinal.lift_mk_le'.mpr ⟨⟨g, hg⟩⟩
      simp only [cardinalMk_coe_sort, Cardinal.lift_lift, Cardinal.lift_le] at hle
      exact lt_of_le_of_lt hle (hHcard ξ hξ)
    have hNotCof : ¬ IsCofinal U := fun hcofU ↦
      not_lt.mpr (Order.cof_le hcofU) (by rw [hcof]; exact hUcard)
    obtain ⟨b₀, hb₀⟩ := not_isCofinal_iff.mp hNotCof
    let b1 : Ordinal.{u} := max (ξ + 1) ((Ordinal.ToType.mk.symm b₀).1 + 1)
    have hb1 : b1 < κ.ord := max_lt (hκlim.add_one_lt hξ)
      (hκlim.add_one_lt (Ordinal.ToType.mk.symm b₀).2)
    refine ⟨b1, hb1, fun η hη ↦ ?_⟩
    rcases hη with hle | ⟨hηκ, hηH⟩
    · exact lt_of_le_of_lt hle (lt_of_lt_of_le (lt_add_of_pos_right ξ zero_lt_one)
        (le_max_left _ _))
    · have hltB : Ordinal.ToType.mk ⟨η, hηκ⟩ < b₀ :=
        hb₀ (Ordinal.ToType.mk ⟨η, hηκ⟩) (by
          change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨η, hηκ⟩)).1.toZFSet ∈ H ξ
          rwa [toType_mk_symm_val hηκ])
      have hηlt : η < (Ordinal.ToType.mk.symm b₀).1 := by
        have := toType_symm_lt_iff.mp hltB
        rwa [toType_mk_symm_val hηκ] at this
      exact lt_trans hηlt (lt_of_lt_of_le (lt_add_of_pos_right _ zero_lt_one) (le_max_right _ _))
  let F : Ordinal.{u} → Ordinal.{u} := fun ξ ↦ sInf {b : Ordinal.{u} | ∀ η ∈ Tset ξ, η < b}
  have hFspec : ∀ ξ < κ.ord, F ξ < κ.ord ∧ ∀ η ∈ Tset ξ, η < F ξ := fun ξ hξ ↦ by
    obtain ⟨b, hbκ, hb⟩ := hTbd ξ hξ
    have hne : {b : Ordinal.{u} | ∀ η ∈ Tset ξ, η < b}.Nonempty := ⟨b, hb⟩
    exact ⟨lt_of_le_of_lt (csInf_le (OrderBot.bddBelow _) hb) hbκ, csInf_mem hne⟩
  have hFmono : ∀ {ξ₁ ξ₂ : Ordinal.{u}}, ξ₁ ≤ ξ₂ → ξ₂ < κ.ord → F ξ₁ ≤ F ξ₂ := by
    intro ξ₁ ξ₂ hle hξ₂
    have hsub : {b : Ordinal.{u} | ∀ η ∈ Tset ξ₂, η < b} ⊆
        {b : Ordinal.{u} | ∀ η ∈ Tset ξ₁, η < b} := fun b hb η hη ↦ by
      apply hb
      rcases hη with h1 | ⟨h2, h3⟩
      · exact Or.inl (le_trans h1 hle)
      · exact Or.inr ⟨h2, hHmono hle h3⟩
    obtain ⟨b, _, hb⟩ := hTbd ξ₂ hξ₂
    exact csInf_le_csInf (OrderBot.bddBelow _) ⟨b, hb⟩ hsub
  let D : Set κ.ord.ToType := {a : κ.ord.ToType |
    0 < (Ordinal.ToType.mk.symm a).1 ∧
    ∀ ξ < (Ordinal.ToType.mk.symm a).1, F ξ < (Ordinal.ToType.mk.symm a).1}
  have hDclub : IsClub D := by
    refine ⟨dirSupClosed_iff_of_linearOrder.mpr fun t ht htNe x hx ↦ ?_, fun a ↦ ?_⟩
    · obtain ⟨y₀, hy₀t⟩ := htNe
      have hpos : 0 < (Ordinal.ToType.mk.symm x).1 :=
        lt_of_lt_of_le (ht hy₀t).1 (toType_symm_le_iff.mp (hx.1 hy₀t))
      refine ⟨hpos, fun ξ hξ ↦ ?_⟩
      let u : κ.ord.ToType := Ordinal.ToType.mk ⟨ξ, lt_trans hξ (Ordinal.ToType.mk.symm x).2⟩
      have hux : u < x := toType_symm_lt_iff.mpr (by rw [toType_mk_symm_val]; exact hξ)
      have hnotUB : ¬ (∀ y ∈ t, y ≤ u) := fun hub ↦ not_lt.mpr (hx.2 hub) hux
      push Not at hnotUB
      obtain ⟨y, hyt, huy⟩ := hnotUB
      have hξy : ξ < (Ordinal.ToType.mk.symm y).1 := by
        have := toType_symm_lt_iff.mp huy
        rwa [toType_mk_symm_val] at this
      exact lt_of_lt_of_le ((ht hyt).2 ξ hξy) (toType_symm_le_iff.mp (hx.1 hyt))
    · let u : ℕ → Ordinal.{u} := Nat.rec ((Ordinal.ToType.mk.symm a).1 + 1) (fun _ prev ↦ F prev)
      have huLt : ∀ n : ℕ, u n < κ.ord := by
        intro n
        induction n with
        | zero => exact hκlim.add_one_lt (Ordinal.ToType.mk.symm a).2
        | succ n ih => exact (hFspec (u n) ih).1
      have huStep : ∀ n : ℕ, u n < u (n + 1) := fun n ↦
        (hFspec (u n) (huLt n)).2 (u n) (Or.inl (Set.mem_Iic.mpr le_rfl))
      let ranU : Set κ.ord.ToType := Set.range fun n : ℕ ↦ Ordinal.ToType.mk ⟨u n, huLt n⟩
      have hranCard : #ranU < κ := by
        have hcnt : Countable ranU := (Set.countable_range _).to_subtype
        exact lt_of_le_of_lt (@Cardinal.mk_le_aleph0 ranU hcnt) hκ
      have hNotCof : ¬ IsCofinal ranU := fun hcofU ↦
        not_lt.mpr (Order.cof_le hcofU) (by rw [hcof]; exact hranCard)
      obtain ⟨b₀, hb₀⟩ := not_isCofinal_iff.mp hNotCof
      have hbdd : BddAbove (Set.range u) := ⟨(Ordinal.ToType.mk.symm b₀).1, by
        rintro _ ⟨n, rfl⟩
        have hlt : Ordinal.ToType.mk ⟨u n, huLt n⟩ < b₀ :=
          hb₀ (Ordinal.ToType.mk ⟨u n, huLt n⟩) ⟨n, rfl⟩
        have hlt' := toType_symm_lt_iff.mp hlt
        rw [toType_mk_symm_val (huLt n)] at hlt'
        exact le_of_lt hlt'⟩
      let α : Ordinal.{u} := sSup (Set.range u)
      have hαlt : α < κ.ord := by
        have hle : α ≤ (Ordinal.ToType.mk.symm b₀).1 :=
          csSup_le (Set.range_nonempty u) (by
            rintro _ ⟨n, rfl⟩
            have hlt : Ordinal.ToType.mk ⟨u n, huLt n⟩ < b₀ :=
              hb₀ (Ordinal.ToType.mk ⟨u n, huLt n⟩) ⟨n, rfl⟩
            have hlt' := toType_symm_lt_iff.mp hlt
            rw [toType_mk_symm_val (huLt n)] at hlt'
            exact le_of_lt hlt')
        exact lt_of_le_of_lt hle (Ordinal.ToType.mk.symm b₀).2
      refine ⟨Ordinal.ToType.mk ⟨α, hαlt⟩, ⟨?_, ?_⟩, ?_⟩
      · rw [toType_mk_symm_val hαlt]
        have h0 : 0 < u 0 := lt_of_le_of_lt zero_le (lt_add_of_pos_right _ zero_lt_one)
        exact lt_of_lt_of_le h0 (le_csSup hbdd ⟨0, rfl⟩)
      · rw [toType_mk_symm_val hαlt]
        intro ξ hξ
        have hExN : ∃ n : ℕ, ξ < u n := by
          by_contra hnot
          push Not at hnot
          exact not_le.mpr hξ (csSup_le (Set.range_nonempty u) (by rintro _ ⟨n, rfl⟩; exact hnot n))
        obtain ⟨n, hξn⟩ := hExN
        have hle1 : F ξ ≤ u (n + 1) := hFmono hξn.le (huLt n)
        have hlt2 : u (n + 1) < α := lt_of_lt_of_le (huStep (n + 1)) (le_csSup hbdd ⟨n + 2, rfl⟩)
        exact lt_of_le_of_lt hle1 hlt2
      · exact toType_symm_le_iff.mpr (by
          rw [toType_mk_symm_val hαlt]
          exact le_trans (le_of_lt (lt_add_of_pos_right _ zero_lt_one)) (le_csSup hbdd ⟨0, rfl⟩))
  have hC₀club : IsClub (ofZFSub (o := κ.ord) C₀) := isClub_ofZFSub hC₀clubZF
  have hInterClub : IsClub (ofZFSub (o := κ.ord) C₀ ∩ D) :=
    hC₀club.inter (by rw [hcof]; exact ne_of_gt hκ) hDclub
  obtain ⟨a₀, ha₀S, ha₀C₀, ha₀D⟩ := hS hInterClub
  let α : Ordinal.{u} := (Ordinal.ToType.mk.symm a₀).1
  have hακ : α < κ.ord := (Ordinal.ToType.mk.symm a₀).2
  have hαpos : 0 < α := ha₀D.1
  have hαclosed : ∀ ξ < α, F ξ < α := ha₀D.2
  have hαlim : Order.IsSuccLimit α :=
    Ordinal.isSuccLimit_iff.mpr ⟨ne_of_gt hαpos, Order.isSuccPrelimit_iff_succ_lt.mpr fun ξ hξ ↦
      lt_of_le_of_lt (Order.succ_le_of_lt
        ((hFspec ξ (lt_trans hξ hακ)).2 ξ (Or.inl (Set.mem_Iic.mpr le_rfl))))
        (hαclosed ξ hξ)⟩
  have hBUnion : B α = ⋃ ξ : Set.Iio α, B ξ.1 := by
    ext z
    simp only [B, mem_union, mem_iUnion]
    constructor
    · rintro (hzα | hzP)
      · obtain ⟨ξ, hξα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hzα
        exact ⟨⟨ξ + 1, hαlim.add_one_lt hξα⟩, Or.inl (Ordinal.toZFSet_mem_toZFSet_iff.mpr
          (lt_add_of_pos_right ξ zero_lt_one))⟩
      · exact ⟨⟨0, hαpos⟩, Or.inr hzP⟩
    · rintro ⟨⟨ξ, hξα⟩, hzξ | hzP⟩
      · exact Or.inl (toZFSet_subset_of_le hξα.le hzξ)
      · exact Or.inr hzP
  have hneI : Nonempty (Set.Iio α) := ⟨⟨0, hαpos⟩⟩
  have hHUnion : H α = ⋃ ξ : Set.Iio α, H ξ.1 := by
    change skolemHull (jensen θ) (sOrder (Ordinal.omega0 * θ)) (B α) =
      ⋃ ξ : Set.Iio α, skolemHull (jensen θ) (sOrder (Ordinal.omega0 * θ)) (B ξ.1)
    rw [hBUnion]
    exact @skolemHull_iUnion_of_monotone (Set.Iio α) _ _ hneI _ _ (fun ξ ↦ B ξ.1)
      fun ξ₁ ξ₂ hle z hz ↦ mem_union.mpr ((mem_union.mp hz).elim
        (fun h1 ↦ Or.inl (toZFSet_subset_of_le hle h1)) Or.inr)
  have hHcap : ∀ z : ZFSet.{u}, z ∈ H α → z ∈ κ.ord.toZFSet → z ∈ α.toZFSet := by
    intro z hzH hzκ
    obtain ⟨η, hηκ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hzκ
    rw [hHUnion] at hzH
    obtain ⟨⟨ξ, hξα⟩, hηHξ⟩ := mem_iUnion.mp hzH
    have hηlt : η < F ξ := (hFspec ξ (lt_trans hξα hακ)).2 η (Or.inr ⟨hηκ, hηHξ⟩)
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_trans hηlt (hαclosed ξ hξα))
  have hHU : H α ⊆ jensen θ := skolemHull_subset (hBU α hακ.le)
  obtain ⟨β, π, hmap, hβpos, _, hsurj, hinj, hmem, hfix, _, hπElem⟩ :=
    exists_jensen_iso_of_elementary_subset hθ hHU
      (fun {k} φ xs ↦ skolemHull_isElementary (hBU α hακ.le) hwo φ xs)
  have hαSubH : α.toZFSet ⊆ H α := fun z hz ↦
    subset_skolemHull _ _ _ (mem_union.mpr (Or.inl hz))
  have hαFix := (hfix α.toZFSet (isOrdinal_toZFSet α).isTransitive hαSubH).1
  have hInH : ∀ w ∈ P₀, w ∈ H α := fun w hw ↦
    subset_skolemHull _ _ _ (mem_union.mpr (Or.inr hw))
  obtain ⟨κBar, hκBarB, hκBarEq⟩ := hsurj κ.ord.toZFSet
    (hInH _ (by simp [P₀]))
  obtain ⟨SBar, hSBarB, hSBarEq⟩ := hsurj S_zf
    (hInH _ (by simp [P₀]))
  obtain ⟨fBar, hfBarB, hfBarEq⟩ := hsurj f
    (hInH _ (by simp [P₀]))
  obtain ⟨pBar, hpBarB, hpBarEq⟩ := hsurj p₀
    (hInH _ (by simp [P₀]))
  have hκBarVal : κBar = α.toZFSet := by
    ext z
    constructor
    · intro hz
      have hzB : z ∈ jensen β := (isTransitive_jensen β).mem_trans hz hκBarB
      have hπzκ : π z ∈ κ.ord.toZFSet := hκBarEq ▸ (hmem z hzB κBar hκBarB).mp hz
      have hπzα : π z ∈ α.toZFSet := hHcap (π z) (hmap z hzB) hπzκ
      obtain ⟨hMemB, hFix⟩ := hαFix (π z) hπzα
      have hzEq : z = π z := hinj z hzB (π z) hMemB hFix.symm
      rw [hzEq]; exact hπzα
    · intro hz
      obtain ⟨hzB, hzFix⟩ := hαFix z hz
      exact (hmem z hzB κBar hκBarB).mpr (by
        rw [hzFix, hκBarEq]; exact toZFSet_subset_of_le hακ.le hz)
  have hSubPre : ∀ Y : ZFSet.{u}, Y ⊆ κ.ord.toZFSet → ∀ YBar ∈ jensen β, π YBar = Y →
      YBar = Y ∩ α.toZFSet := by
    intro Y hY YBar hYBarB hYBarEq
    ext z
    simp only [mem_inter]
    constructor
    · intro hz
      have hzB : z ∈ jensen β := (isTransitive_jensen β).mem_trans hz hYBarB
      have hπzY : π z ∈ Y := hYBarEq ▸ (hmem z hzB YBar hYBarB).mp hz
      have hπzα : π z ∈ α.toZFSet := hHcap (π z) (hmap z hzB) (hY hπzY)
      obtain ⟨hMemB, hFix⟩ := hαFix (π z) hπzα
      have hzEq : z = π z := hinj z hzB (π z) hMemB hFix.symm
      rw [hzEq]; exact ⟨hπzY, hπzα⟩
    · rintro ⟨hzY, hzα⟩
      obtain ⟨hzB, hzFix⟩ := hαFix z hzα
      exact (hmem z hzB YBar hYBarB).mpr (by rw [hzFix, hYBarEq]; exact hzY)
  have hSBarVal : SBar = S_zf ∩ α.toZFSet := hSubPre S_zf (toZFSub_subset S) SBar hSBarB hSBarEq
  have hPairPres : ∀ x y z : ZFSet.{u}, x ∈ jensen β → y ∈ jensen β → z ∈ jensen β →
      (z = pair x y ↔ π z = pair (π x) (π y)) := by
    intro x y z hx hy hz
    obtain ⟨φP, _, hφPR⟩ := IsD0.exists_boundedFormula_jensen isD0_eq_pair.{u}
    have hE := hπElem φP ![⟨z, hz⟩, ⟨x, hx⟩, ⟨y, hy⟩]
    rw [hφPR β, hφPR θ] at hE
    simpa using hE
  obtain ⟨φSF, _, hφSFR⟩ := IsD0.exists_boundedFormula_jensen isD0_isSubFn.{u}
  have hfBarSubFn : IsSubFn α.toZFSet fBar := by
    have hE := hπElem φSF ![⟨κBar, hκBarB⟩, ⟨fBar, hfBarB⟩]
    rw [hφSFR β, hφSFR θ] at hE
    have hR : IsSubFn κ.ord.toZFSet f := isSubFn_diamondGraph S_zf κ.ord
    have hL : IsSubFn κBar fBar := hE.mpr (by simpa [hκBarEq, hfBarEq] using hR)
    rwa [hκBarVal] at hL
  have hFixSubOrd : ∀ (ξ : Ordinal.{u}), ξ < α → ∀ a ∈ jensen β, a ⊆ ξ.toZFSet → π a = a := by
    intro ξ hξα a haB haSub
    have hξB : ξ.toZFSet ∈ jensen β :=
      (hαFix ξ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hξα)).1
    have hξFix : π ξ.toZFSet = ξ.toZFSet :=
      (hαFix ξ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hξα)).2
    obtain ⟨φSub, _, hφSubR⟩ := IsD0.exists_boundedFormula_jensen isD0_subset.{u}
    have hE := hπElem φSub ![⟨a, haB⟩, ⟨ξ.toZFSet, hξB⟩]
    rw [hφSubR β, hφSubR θ] at hE
    have hπaSub : π a ⊆ ξ.toZFSet := by
      have := hE.mp (by simpa using haSub)
      simpa [hξFix] using this
    ext w
    constructor
    · intro hw
      have hwα : w ∈ α.toZFSet := toZFSet_subset_of_le hξα.le (hπaSub hw)
      obtain ⟨hwB, hwFix⟩ := hαFix w hwα
      exact (hmem w hwB a haB).mpr (hwFix.symm ▸ hw)
    · intro hw
      have hwα : w ∈ α.toZFSet := toZFSet_subset_of_le hξα.le (haSub hw)
      obtain ⟨hwB, hwFix⟩ := hαFix w hwα
      exact hwFix ▸ (hmem w hwB a haB).mp hw
  have hfBarAgree : ∀ ξ < α, ∀ a : ZFSet.{u}, pair ξ.toZFSet a ∈ fBar ↔ pair ξ.toZFSet a ∈ f := by
    intro ξ hξα a
    constructor
    · intro hmemF
      have hξB : ξ.toZFSet ∈ jensen β :=
        (hαFix ξ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hξα)).1
      have hξFix : π ξ.toZFSet = ξ.toZFSet :=
        (hαFix ξ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hξα)).2
      have haSub : a ⊆ ξ.toZFSet := by
        obtain ⟨ξ', a', hEq, _, hsub⟩ := hfBarSubFn.1 _ hmemF
        obtain ⟨h1, h2⟩ := pair_injective hEq
        rw [h2, h1]; exact hsub
      have hPairB : pair ξ.toZFSet a ∈ jensen β := (isTransitive_jensen β).mem_trans hmemF hfBarB
      have haB : a ∈ jensen β := (mem_trans_of_pair_mem (isTransitive_jensen β) hPairB).2
      have haFix : π a = a := hFixSubOrd ξ hξα a haB haSub
      have hπPair : π (pair ξ.toZFSet a) = pair ξ.toZFSet a := by
        have := (hPairPres ξ.toZFSet a (pair ξ.toZFSet a) hξB haB hPairB).mp rfl
        rwa [hξFix, haFix] at this
      have hmemπ : π (pair ξ.toZFSet a) ∈ π fBar := (hmem _ hPairB fBar hfBarB).mp hmemF
      rwa [hπPair, hfBarEq] at hmemπ
    · intro hmemF
      obtain ⟨ξ', a', hmemF', hEqξ'⟩ :=
        hfBarSubFn.2 ξ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hξα)
      rw [hEqξ'] at hmemF'
      have hξB : ξ.toZFSet ∈ jensen β :=
        (hαFix ξ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hξα)).1
      have hξFix : π ξ.toZFSet = ξ.toZFSet :=
        (hαFix ξ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hξα)).2
      have ha'Sub : a' ⊆ ξ.toZFSet := by
        obtain ⟨ξ'', a'', hEq, _, hsub⟩ := hfBarSubFn.1 _ hmemF'
        obtain ⟨h1, h2⟩ := pair_injective hEq
        rw [h2, h1]; exact hsub
      have hPairB : pair ξ.toZFSet a' ∈ jensen β := (isTransitive_jensen β).mem_trans hmemF' hfBarB
      have ha'B : a' ∈ jensen β := (mem_trans_of_pair_mem (isTransitive_jensen β) hPairB).2
      have ha'Fix : π a' = a' := hFixSubOrd ξ hξα a' ha'B ha'Sub
      have hπPair : π (pair ξ.toZFSet a') = pair ξ.toZFSet a' := by
        have := (hPairPres ξ.toZFSet a' (pair ξ.toZFSet a') hξB ha'B hPairB).mp rfl
        rwa [hξFix, ha'Fix] at this
      have ha'InF : pair ξ.toZFSet a' ∈ f := by
        have := (hmem _ hPairB fBar hfBarB).mp hmemF'
        rwa [hπPair, hfBarEq] at this
      obtain ⟨ξ₁, _, h1, ha1⟩ := pair_mem_diamondGraph_iff.mp hmemF
      obtain ⟨ξ₂, _, h2, ha2⟩ := pair_mem_diamondGraph_iff.mp ha'InF
      have hEqξ : ξ₁ = ξ₂ := Ordinal.toZFSet_injective (h1.symm.trans h2)
      have haEq : a' = a := by rw [ha2, ← hEqξ, ← ha1]
      exact haEq ▸ hmemF'
  have hCEequiv : ∀ p' : ZFSet.{u},
      IsCounterexample α.toZFSet SBar fBar p' ↔
        IsCounterexample α.toZFSet S_zf (diamondGraph hVL S_zf α) p' := by
    intro p'
    rw [isCounterexample_graph_mono hακ.le]
    simp only [isCounterexample_iff, hSBarVal]
    refine exists_congr fun A ↦ exists_congr fun C ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hC ↦
      forall_congr' fun β' ↦ imp_congr_right fun hβ'C ↦ ?_
    obtain ⟨ξ, hξα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (hC.1 hβ'C)
    have hξmem : ξ.toZFSet ∈ α.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hξα
    simp only [mem_inter, hξmem, and_true]
    exact imp_congr_right fun _ ↦ forall_congr' fun a ↦
      imp_congr_left (hfBarAgree ξ hξα a)
  obtain ⟨φCE, _, hφCER⟩ := IsD0.exists_boundedFormula_jensen isD0_isCounterexample.{u}
  let fWL : Fin 2 → Fin 5 := ![4, 3]
  let fCE' : Fin 4 → Fin 5 := ![0, 1, 2, 4]
  let φMin : Language.set.BoundedFormula Empty 4 :=
    φCE ⊓ (mapVars fWL phiGlobalWL ⟹ (mapVars fCE' φCE).not).all
  let xsθ : Fin 4 → (jensen θ : ZFClass.{u}) :=
    ![⟨κ.ord.toZFSet, hκJ⟩, ⟨S_zf, hSJ⟩, ⟨f, hfJ⟩, ⟨p₀, hp₀J⟩]
  let xsβ : Fin 4 → (jensen β : ZFClass.{u}) :=
    ![⟨κBar, hκBarB⟩, ⟨SBar, hSBarB⟩, ⟨fBar, hfBarB⟩, ⟨pBar, hpBarB⟩]
  have hφMinθ : φMin.Realize Empty.elim xsθ := by
    simp only [φMin, BoundedFormula.realize_inf, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_not, mapVars_realize, hφCER θ]
    refine ⟨by simpa [xsθ] using hp₀CE, fun p' hWL hCE' ↦ ?_⟩
    have hWL' : phiGlobalWL.{u}.Realize Empty.elim ![p', ⟨p₀, hp₀J⟩] := by
      have harg : (Fin.snoc xsθ p' ∘ fWL) = ![p', ⟨p₀, hp₀J⟩] := by
        funext i; match i with | 0 => rfl | 1 => rfl
      rwa [harg] at hWL
    rw [realize_phiGlobalWL_jensen_iff hθ] at hWL'
    have hlt : ltL hVL p'.1 p₀ := (ltL_iff_mem_sOrder hp₀J).mpr hWL'
    exact hp₀Min p'.1 hlt (by simpa [xsθ, fCE'] using hCE')
  have hφMinβ : φMin.Realize Empty.elim xsβ := by
    rw [hπElem φMin xsβ]
    have hArg : (fun i : Fin 4 ↦
        (⟨π (xsβ i).1, hHU (hmap _ (xsβ i).2)⟩ : (jensen θ : ZFClass.{u}))) = xsθ := by
      funext i
      match i with
      | 0 => exact Subtype.ext hκBarEq
      | 1 => exact Subtype.ext hSBarEq
      | 2 => exact Subtype.ext hfBarEq
      | 3 => exact Subtype.ext hpBarEq
    rwa [hArg]
  simp only [φMin, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_not, mapVars_realize, hφCER β] at hφMinβ
  have hpBarCE : IsCounterexample α.toZFSet S_zf (diamondGraph hVL S_zf α) pBar :=
    (hCEequiv pBar).mp (by simpa [xsβ, hκBarVal] using hφMinβ.1)
  have hpBarMin : ∀ p' : ZFSet.{u}, ltL hVL p' pBar →
      ¬ IsCounterexample α.toZFSet S_zf (diamondGraph hVL S_zf α) p' := by
    intro p' hlt hCE'
    have hp'B : p' ∈ jensen β := mem_jensen_of_ltL hpBarB hlt
    have hOrd : pair p' pBar ∈ sOrder (Ordinal.omega0 * β) :=
      (ltL_iff_mem_sOrder hpBarB).mp hlt
    have hWL : phiGlobalWL.{u}.Realize Empty.elim (Fin.snoc xsβ ⟨p', hp'B⟩ ∘ fWL) := by
      have harg : (Fin.snoc xsβ ⟨p', hp'B⟩ ∘ fWL) = ![⟨p', hp'B⟩, ⟨pBar, hpBarB⟩] := by
        funext i; match i with | 0 => rfl | 1 => rfl
      rw [harg, realize_phiGlobalWL_jensen_iff hβpos]
      exact hOrd
    exact hφMinβ.2 ⟨p', hp'B⟩ hWL (by simpa [xsβ, fCE', hκBarVal] using (hCEequiv p').mpr hCE')
  obtain ⟨XBar, CBar, hpBarEq', _, _, _⟩ := isCounterexample_iff.mp hpBarCE
  obtain ⟨hXBarB, hCBarB⟩ :=
    mem_trans_of_pair_mem (isTransitive_jensen β) (hpBarEq' ▸ hpBarB)
  have hπPair0 : pair X₀ C₀ = pair (π XBar) (π CBar) := by
    rw [← hp₀Eq, ← hpBarEq]
    exact (hPairPres XBar CBar pBar hXBarB hCBarB hpBarB).mp hpBarEq'
  obtain ⟨hX₀Eq, _⟩ := pair_injective hπPair0
  have hXBarVal : XBar = X₀ ∩ α.toZFSet := hSubPre X₀ hX₀sub XBar hXBarB hX₀Eq.symm
  have hValEq : diamondVal hVL S_zf α = X₀ ∩ α.toZFSet := by
    rw [← hXBarVal]
    exact diamondVal_eq_of_min_counterexample (hpBarEq' ▸ hpBarCE)
      (fun p' hlt ↦ hpBarMin p' (hpBarEq' ▸ hlt))
  have hαInC₀ : α.toZFSet ∈ C₀ := ha₀C₀
  have hαInS : α.toZFSet ∈ S_zf :=
    (mem_toZFSub_iff hακ).mpr (by rw [toType_mk_eta a₀]; exact ha₀S)
  have hαPairF : pair α.toZFSet (diamondVal hVL S_zf α) ∈ f :=
    pair_mem_diamondGraph_iff.mpr ⟨α, hακ, rfl, rfl⟩
  obtain ⟨X₀', C₀', hpEq', _, _, hFail0⟩ := isCounterexample_iff.mp hp₀CE
  obtain ⟨rfl, rfl⟩ := pair_injective (hp₀Eq.symm.trans hpEq')
  exact hFail0 α.toZFSet hαInC₀ hαInS (diamondVal hVL S_zf α) hαPairF hValEq.symm

end ZFSet
