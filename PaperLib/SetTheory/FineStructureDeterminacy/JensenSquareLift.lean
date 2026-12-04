module

public import PaperLib.SetTheory.FineStructureDeterminacy.JensenSquareLow

@[expose] public section

/-!
# Branch 2A Infrastructure: Boundedness and Closure $\Sigma_1$-Definability

This file establishes the fine-structural infrastructure required for Branch 2A (`α < ρ_n` with
`IsSuccLimit ρ_n`) of Jensen's $\Box_\kappa$ construction in $L$:

1. **Exact Arity-4 `StrictHullA` Characterization (`mem_strictHullA_ordSeg_union_iff_delta0A4`)**
   via suffix-closed ordinal tuples and `omega0_mem_of_isSigma1SubA`.
2. **Local Satisfaction Decoding & Branch 2A Boundedness (`strictHullA_bounded_of_lt_limit`)**:
   for `τ < ρ`, `StrictHullA τ (A ∩ J_τ) (ordSeg δ ∪ ordListSet q) ∩ α` is bounded `< α`, yielding
   `exists_cofinal_nat_seq_of_cofinal_nat_level` (`cof(ρ) = ω → cof(α) = ω`).
3. **$\omega$-Closure Operator (`alphaStep`, `alphaIter`, `alphaClosure`) & Definability**:
   `alphaClosure_mem_isSigma1SubA` proves `α(τ') ∈ H` inside any limit `⟨J_{τ_lam}, A_lam⟩`.
-/

namespace ZFSet

universe u

open Order Ordinal

/-! ### 1. Suffix-Closed Ordinal Tuples and Exact Arity-4 Hull Characterization -/

private lemma le_omega0_mul (α : Ordinal.{u}) : α ≤ Ordinal.omega0 * α := by
  simpa only [one_mul] using mul_le_mul_left Ordinal.one_lt_omega0.le α

private lemma pos_add_one (δ : Ordinal.{u}) : 0 < δ + 1 := by
  rw [← Order.succ_eq_add_one]; exact Order.bot_lt_succ δ

private lemma natZF_mem_omega0 (m : ℕ) : natZF.{u} m ∈ Ordinal.omega0.toZFSet := by
  rw [natZF_def]
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 m)

private lemma omega0_mul_div_of_isSuccLimit {ν : Ordinal.{u}} (hν : IsSuccLimit ν) :
    Ordinal.omega0 * (ν / Ordinal.omega0) = ν := by
  have hMod : ν % Ordinal.omega0 = 0 := by
    by_contra hne
    obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp (Ordinal.mod_lt ν Ordinal.omega0_pos.ne')
    rcases k with _ | m
    · rw [Nat.cast_zero] at hk; exact hne hk
    · have hEq : ν = Ordinal.omega0 * (ν / Ordinal.omega0) + (m : Ordinal.{u}) + 1 := by
        have h1 := Ordinal.div_add_mod ν Ordinal.omega0
        rw [hk, Nat.cast_succ, ← add_assoc] at h1; exact h1.symm
      exact hν.succ_ne (Ordinal.omega0 * (ν / Ordinal.omega0) + (m : Ordinal.{u}))
        (Order.succ_eq_add_one (Ordinal.omega0 * (ν / Ordinal.omega0) + (m : Ordinal.{u})) ▸
          hEq.symm)
  have h1 := Ordinal.div_add_mod ν Ordinal.omega0
  rw [hMod, add_zero] at h1; exact h1

/-- `S` is a suffix-closed set of right-nested Kuratowski tuples with entries in `δz`. -/
private def IsOrdTupleSet (δz S : ZFSet.{u}) : Prop :=
  ∀ t ∈ S, t = ∅ ∨ ∃ a ∈ δz, ∃ b ∈ S, t = pair a b

private theorem isD0_isOrdTupleSet :
    IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦ IsOrdTupleSet (xs 0) (xs 1)) := by
  refine (IsD0.bdAll 1 ((isD0_eq_empty.relabel ![0]).or
    (IsD0.bdEx 1 (IsD0.bdEx 3 (isD0_eq_pair.relabel ![2, 1, 0]))))).congr fun xs ↦ ?_
  rfl

/-- Set of all non-empty suffixes of `ordListToTuple L` (including `∅`). -/
private noncomputable def ordListSuffixes : List Ordinal.{u} → ZFSet.{u}
  | [] => {∅}
  | ζ :: L => insert (ordListToTuple (ζ :: L)) (ordListSuffixes L)

private theorem ordListToTuple_mem_ordListSuffixes :
    ∀ L : List Ordinal.{u}, ordListToTuple L ∈ ordListSuffixes L
  | [] => mem_singleton.mpr rfl
  | _ :: _ => mem_insert_iff.mpr (Or.inl rfl)

private theorem isOrdTupleSet_ordListSuffixes {δ : Ordinal.{u}} :
    ∀ {L : List Ordinal.{u}}, (∀ ζ ∈ L, ζ < δ) →
      IsOrdTupleSet δ.toZFSet (ordListSuffixes L)
  | [], _ => fun t ht ↦ Or.inl (mem_singleton.mp ht)
  | ζ :: L, hL => fun t ht ↦ by
    rcases mem_insert_iff.mp ht with rfl | hmem
    · refine Or.inr ⟨ζ.toZFSet,
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (hL ζ (List.mem_cons_self ..)),
        ordListToTuple L, mem_insert_of_mem _ (ordListToTuple_mem_ordListSuffixes L), rfl⟩
    · rcases isOrdTupleSet_ordListSuffixes (fun o ho ↦ hL o (List.mem_cons_of_mem ζ ho)) t hmem
        with rfl | ⟨a, ha, b, hb, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨a, ha, b, mem_insert_of_mem _ hb, rfl⟩

private theorem ordListSuffixes_mem_jensen {ρ : Ordinal.{u}} (hρ : 0 < ρ) :
    ∀ {L : List Ordinal.{u}}, (∀ ζ ∈ L, ζ < Ordinal.omega0 * ρ) →
      ordListSuffixes L ∈ jensen ρ
  | [], _ => (isRudClosedSet_jensen_of_pos hρ).singleton_mem
      (isRudClosedSet_jensen_of_pos hρ).empty_mem
  | ζ :: _, hL => (isRudClosedSet_jensen_of_pos hρ).insert_mem
      (ordListToTuple_mem_jensen hρ hL)
      (ordListSuffixes_mem_jensen hρ fun o ho ↦ hL o (List.mem_cons_of_mem ζ ho))

/-- Every element of a suffix-closed set `S` over `δ.toZFSet` is `ordListToTuple L` for some
list `L` of ordinals `< δ`. -/
private theorem exists_ordList_of_isOrdTupleSet {δ : Ordinal.{u}} {S : ZFSet.{u}}
    (hS : IsOrdTupleSet δ.toZFSet S) :
    ∀ t ∈ S, ∃ L : List Ordinal.{u}, (∀ ζ ∈ L, ζ < δ) ∧ t = ordListToTuple L := by
  have hInd : ∀ r : Ordinal.{u}, ∀ t ∈ S, t.rank = r →
      ∃ L : List Ordinal.{u}, (∀ ζ ∈ L, ζ < δ) ∧ t = ordListToTuple L := by
    intro r
    induction r using WellFoundedLT.induction with
    | ind r ih =>
      intro t ht hr
      rcases hS t ht with rfl | ⟨a, ha, b, hb, rfl⟩
      · exact ⟨[], fun _ h ↦ (List.not_mem_nil h).elim, rfl⟩
      · obtain ⟨ζ, hζδ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
        have hlt : b.rank < (pair ζ.toZFSet b).rank := by
          have h1 : b ∈ ({ζ.toZFSet, b} : ZFSet.{u}) := by simp
          have h2 : ({ζ.toZFSet, b} : ZFSet.{u}) ∈ pair ζ.toZFSet b := by simp [pair]
          exact (ZFSet.rank_lt_of_mem h1).trans (ZFSet.rank_lt_of_mem h2)
        obtain ⟨L, hL, rfl⟩ := ih b.rank (hr ▸ hlt) b hb rfl
        refine ⟨ζ :: L, fun o ho ↦ ?_, rfl⟩
        rcases List.mem_cons.mp ho with rfl | hmem
        · exact hζδ
        · exact hL o hmem
  exact fun t ht ↦ hInd t.rank t ht rfl

/-- First projection of a Kuratowski pair in a $\Sigma_1(A)$-elementary submodel stays in it. -/
private lemma fst_mem_of_pair_mem_subA {ρ : Ordinal.{u}} {A H : Set ZFSet.{u}}
    (hH : IsSigma1SubA ρ A H) {a b : ZFSet.{u}} (hab : pair a b ∈ H) : a ∈ H := by
  have haJ : a ∈ jensen ρ :=
    (isTransitive_jensen ρ).mem_trans (mem_singleton.mpr rfl)
      ((isTransitive_jensen ρ).mem_trans (by simp [pair]) (hH.1 _ hab))
  have hD0Fst : IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦ ∃ c, xs 0 = pair (xs 1) c) :=
    (IsD0.bdEx_eq_pair (n := 2) 0 (IsD0.of_eq 0 3)).congr fun xs ↦
      ⟨fun ⟨c, hEq⟩ ↦ ⟨xs 1, c, hEq, rfl⟩,
        fun ⟨a', c, hEq, ha'⟩ ↦ ⟨c, by change a' = xs 1 at ha'; rw [hEq, ha']⟩⟩
  exact mem_of_isSigma1SubA_isD0_unique hH hD0Fst (xs := ![pair a b])
    (fun i ↦ by match i with | 0 => exact hab) haJ ⟨b, rfl⟩
    (fun y' _ ⟨c, hEq⟩ ↦ by
      change pair a b = pair y' c at hEq; exact (pair_inj.mp hEq).1.symm)

/-- **Exact Arity-4 Hull Characterization**: `y ∈ StrictHullA τ B (ordSeg δ ∪ ordListSet q)`
iff `y ∈ jensen τ` and some `θ : Delta0A 4` and list `L` of ordinals `< δ` uniquely define `y`
in `⟨jensen τ, B⟩` from `![ordListToTuple q, ordListToTuple L]`. -/
theorem mem_strictHullA_ordSeg_union_iff_delta0A4 {τ δ : Ordinal.{u}} {B : Set ZFSet.{u}}
    {q : List Ordinal.{u}} (hτ : 0 < τ) (hδ : δ ≤ Ordinal.omega0 * τ)
    (hq : ∀ o ∈ q, o < Ordinal.omega0 * τ) {y : ZFSet.{u}} :
    y ∈ StrictHullA τ B (ordSeg δ ∪ ordListSet q) ↔
      y ∈ jensen τ ∧
      ∃ (θ : Delta0A 4) (L : List Ordinal.{u}), (∀ ζ ∈ L, ζ < δ) ∧
        (∃ v ∈ jensen τ, θ.Eval B ![ordListToTuple q, ordListToTuple L, y, v]) ∧
        (∀ y' ∈ jensen τ,
          (∃ v' ∈ jensen τ, θ.Eval B ![ordListToTuple q, ordListToTuple L, y', v']) → y' = y) := by
  constructor
  · intro hy
    obtain ⟨L, hLlt, hyL⟩ := exists_list_strictHullA_ordSeg_union hy
    obtain ⟨θ, ⟨v, hv, hθv⟩, hUniq⟩ := exists_delta0A4_unique_of_mem_strictHullA_two_lists hyL
    exact ⟨hy.1, θ, L, hLlt, ⟨v, hv, hθv⟩, fun y' hy' ⟨v', hv', hθ'⟩ ↦ hUniq y' hy' v' hv' hθ'⟩
  · rintro ⟨hyJ, θ, L, hLlt, ⟨v, hvJ, hθv⟩, hUniq⟩
    set H := StrictHullA τ B (ordSeg δ ∪ ordListSet q)
    have hH : IsSigma1SubA τ B H := strictHullA_tarskiVaught hτ
    have hJ1 : ∀ w ∈ jensen (1 : Ordinal.{u}), w ∈ H := fun w hw ↦
      strictHullA_mono (Set.empty_subset _) (jensen_one_subset_strictHullA_empty hτ w hw)
    have hqH : ordListToTuple q ∈ H := ordListToTuple_mem_of_isSigma1SubA hτ hH hJ1 fun o ho ↦
      subset_strictHullA hτ (Or.inr ⟨o, ho, rfl⟩) (toZFSet_mem_jensen_iff.mpr (hq o ho))
    have hLH : ordListToTuple L ∈ H := ordListToTuple_mem_of_isSigma1SubA hτ hH hJ1 fun ζ hζ ↦
      subset_strictHullA hτ (Or.inl ⟨ζ, hLlt ζ hζ, rfl⟩)
        (toZFSet_mem_jensen_iff.mpr ((hLlt ζ hζ).trans_le hδ))
    let φP : Delta0A 3 :=
      Delta0A.bdEx (Fin.last 2) (Delta0A.bdEx (Fin.last 3)
        (Delta0A.bdEx (Fin.last 2).castSucc.castSucc (Delta0A.bdEx (Fin.last 5)
          ((d0AEqPair.mapVars ![(2 : Fin 7), 4, 6]).and
            (θ.mapVars ![(0 : Fin 7), 1, 4, 6])))))
    have hφP : ∀ w : ZFSet.{u},
        φP.Eval B (Fin.snoc ![ordListToTuple q, ordListToTuple L] w) ↔
        ∃ y' v' : ZFSet.{u}, w = pair y' v' ∧
          θ.Eval B ![ordListToTuple q, ordListToTuple L, y', v'] := by
      intro w
      simp only [φP, Delta0A.eval_bdEx, Delta0A.eval_and, Delta0A.mapVars_eval]
      constructor
      · rintro ⟨w₁, _, y', _, w₂, _, v', _, hEq, hT⟩
        let env : Fin 7 → ZFSet.{u} :=
          Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
            ![ordListToTuple q, ordListToTuple L] w) w₁) y') w₂) v'
        have h1 : env ∘ ![(2 : Fin 7), 4, 6] = ![w, y', v'] :=
          funext fun r ↦ by match r with | 0 | 1 | 2 => rfl
        have h2 : env ∘ ![(0 : Fin 7), 1, 4, 6] = ![ordListToTuple q, ordListToTuple L, y', v'] :=
          funext fun r ↦ by match r with | 0 | 1 | 2 | 3 => rfl
        change d0AEqPair.Eval B (env ∘ ![(2 : Fin 7), 4, 6]) at hEq
        change θ.Eval B (env ∘ ![(0 : Fin 7), 1, 4, 6]) at hT
        rw [h1, eval_d0A_eq_pair] at hEq; rw [h2] at hT
        exact ⟨y', v', hEq, hT⟩
      · rintro ⟨y', v', rfl, hT⟩
        refine ⟨{y'}, by change {y'} ∈ pair y' v'; simp [pair], y',
          by change y' ∈ ({y'} : ZFSet.{u}); simp, {y', v'},
          by change {y', v'} ∈ pair y' v'; simp [pair], v',
          by change v' ∈ ({y', v'} : ZFSet.{u}); simp, ?_, ?_⟩
        · let env : Fin 7 → ZFSet.{u} :=
            Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
              ![ordListToTuple q, ordListToTuple L] (pair y' v')) {y'}) y') {y', v'}) v'
          have h1 : env ∘ ![(2 : Fin 7), 4, 6] = ![pair y' v', y', v'] :=
            funext fun r ↦ by match r with | 0 | 1 | 2 => rfl
          change d0AEqPair.Eval B (env ∘ ![(2 : Fin 7), 4, 6]); rw [h1, eval_d0A_eq_pair]
        · let env : Fin 7 → ZFSet.{u} :=
            Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
              ![ordListToTuple q, ordListToTuple L] (pair y' v')) {y'}) y') {y', v'}) v'
          have h2 : env ∘ ![(0 : Fin 7), 1, 4, 6] =
              ![ordListToTuple q, ordListToTuple L, y', v'] :=
            funext fun r ↦ by match r with | 0 | 1 | 2 | 3 => rfl
          change θ.Eval B (env ∘ ![(0 : Fin 7), 1, 4, 6]); rw [h2]; exact hT
    obtain ⟨w, hwH, hwEv⟩ := hH.2 2 φP ![ordListToTuple q, ordListToTuple L]
      (fun i ↦ by match i with | 0 => exact hqH | 1 => exact hLH)
      ⟨pair y v, (isRudClosedSet_jensen_of_pos hτ).pair_mem hyJ hvJ,
        (hφP _).mpr ⟨y, v, rfl, hθv⟩⟩
    obtain ⟨y', v', hwEq, hT'⟩ := (hφP w).mp hwEv
    have hwJ : pair y' v' ∈ jensen τ := hwEq ▸ hH.1 w hwH
    have hy'J : y' ∈ jensen τ :=
      (isTransitive_jensen τ).mem_trans (mem_singleton.mpr rfl)
        ((isTransitive_jensen τ).mem_trans (by simp [pair]) hwJ)
    have hv'J : v' ∈ jensen τ :=
      (isTransitive_jensen τ).mem_trans (by simp : v' ∈ ({y', v'} : ZFSet.{u}))
        ((isTransitive_jensen τ).mem_trans (by simp [pair]) hwJ)
    have hyEq : y' = y := hUniq y' hy'J ⟨v', hv'J, hT'⟩
    subst hyEq
    exact fst_mem_of_pair_mem_subA hH (hwEq ▸ hwH)

/-- `IsLimitOrd x`: `x` is a nonzero limit ordinal. -/
private def IsLimitOrd (x : ZFSet.{u}) : Prop :=
  x.IsOrdinal ∧ (∃ w ∈ x, w = ∅) ∧ ∀ z ∈ x, ∃ s ∈ x, s = insert z z

private theorem isLimitOrd_iff_isSuccLimit (ν : Ordinal.{u}) :
    IsLimitOrd ν.toZFSet ↔ IsSuccLimit ν := by
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, hSucc⟩
    have hpos : 0 < ν := Ordinal.toZFSet_mem_toZFSet_iff.mp (Ordinal.toZFSet_zero.symm ▸ hw)
    refine ⟨not_isMin_iff.mpr ⟨0, hpos⟩, fun b hb ↦ ?_⟩
    obtain ⟨s, hs, hsEq⟩ := hSucc b.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hb.lt)
    have hsEq' : s = (Order.succ b).toZFSet := by
      rw [hsEq, Order.succ_eq_add_one, toZFSet_add_one_eq_insert]
    have hlt : Order.succ b < ν := Ordinal.toZFSet_mem_toZFSet_iff.mp (hsEq' ▸ hs)
    exact hb.2 (Order.lt_succ b) hlt
  · intro hLim
    refine ⟨isOrdinal_toZFSet ν,
      ⟨∅, Ordinal.toZFSet_zero ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hLim.bot_lt, rfl⟩,
      fun z hz ↦ ?_⟩
    obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    refine ⟨(b + 1).toZFSet,
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.succ_eq_add_one b ▸ hLim.succ_lt hb),
      toZFSet_add_one_eq_insert b⟩

private theorem isD0_isLimitOrd :
    IsD0 1 (fun xs : Fin 1 → ZFSet.{u} ↦ IsLimitOrd (xs 0)) := by
  refine (isD0_isOrdinal.and <|
    (IsD0.bdEx 0 (isD0_eq_empty.relabel ![0])).and <|
    IsD0.bdAll 0 (IsD0.bdEx 1 (isD0_eq_insert.relabel ![0, 1, 1]))).congr fun xs ↦ ?_
  rfl

/-- `Ordinal.omega0.toZFSet` belongs to every `IsSigma1SubA ρ A H` whenever `1 < ρ`. -/
theorem omega0_mem_of_isSigma1SubA {ρ : Ordinal.{u}} {A H : Set ZFSet.{u}}
    (h1ρ : 1 < ρ) (hH : IsSigma1SubA ρ A H) :
    Ordinal.omega0.toZFSet ∈ H := by
  have hωJ : Ordinal.omega0.toZFSet ∈ jensen ρ :=
    toZFSet_mem_jensen_iff.mpr
      (by simpa [mul_one] using mul_lt_mul_of_pos_left h1ρ Ordinal.omega0_pos)
  let P : (Fin 1 → ZFSet.{u}) → Prop := fun xs ↦
    IsLimitOrd (xs 0) ∧ ∀ z ∈ xs 0, z = ∅ ∨ ∃ y ∈ z, z = insert y y
  have hD0 : IsD0 1 P :=
    isD0_isLimitOrd.and <| IsD0.bdAll 0 <|
      (isD0_eq_empty.relabel ![0]).or (IsD0.bdEx 0 (isD0_eq_insert.relabel ![1, 0, 0]))
  have hPω : P ![Ordinal.omega0.toZFSet] := by
    refine ⟨(isLimitOrd_iff_isSuccLimit _).mpr Ordinal.isSuccLimit_omega0, fun z hz ↦ ?_⟩
    obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp ho
    cases k with
    | zero => exact Or.inl (by simp)
    | succ m =>
      refine Or.inr ⟨(m : Ordinal.{u}).toZFSet,
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (by rw [Nat.cast_succ]; exact Order.lt_succ _), ?_⟩
      rw [Nat.cast_succ, toZFSet_add_one_eq_insert]
  refine mem_of_isSigma1SubA_isD0_unique hH hD0 (xs := ![]) (fun i ↦ Fin.elim0 i) hωJ hPω ?_
  intro y' _ hy'
  obtain ⟨hLim', hPred⟩ := hy'
  obtain ⟨ν, rfl⟩ : ∃ ν : Ordinal.{u}, ν.toZFSet = y' := ⟨y'.rank, hLim'.1.toZFSet_rank_eq⟩
  have hνLim : IsSuccLimit ν := (isLimitOrd_iff_isSuccLimit ν).mp hLim'
  have hωle : Ordinal.omega0 ≤ ν := Ordinal.omega0_le_of_isSuccLimit hνLim
  rcases hωle.eq_or_lt with hEq | hlt
  · rw [hEq]
  · rcases hPred Ordinal.omega0.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt) with
      h0 | ⟨y, hy, hEq⟩
    · exact False.elim (Ordinal.omega0_pos.ne'
        (Ordinal.toZFSet_injective (h0.trans Ordinal.toZFSet_zero.symm)))
    · obtain ⟨k, hk, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
      have h1 : Ordinal.omega0 = k + 1 :=
        Ordinal.toZFSet_injective (hEq.trans (toZFSet_add_one_eq_insert k).symm)
      exact False.elim (Ordinal.isSuccLimit_omega0.succ_ne k (Order.succ_eq_add_one k ▸ h1.symm))

/-! ### 2. Local Satisfaction Decoding and Branch 2A Boundedness Lemma -/

/-- Parameterized $\Delta_0$ relation for `LocalCodeSat4` (with `n0..n5` as explicit arguments). -/
private def LocalCodeSat4Rel (u a M qTup c x y n0 n1 n2 n3 n4 n5 : ZFSet.{u}) : Prop :=
  ∃ v ∈ u, ∃ D ∈ M, ∃ F ∈ M, ∃ T ∈ M, ∃ D4 ∈ M, ∃ ck ∈ M, ∃ t ∈ M,
    IsLocalSat u a D F T ∧
    (∀ q ∈ F, ∀ c' k', q = pair c' k' →
      (∃ pl, c' = pair n0 pl ∧ pl = ∅) ∨
      (∃ pl, c' = pair n1 pl ∧ ∃ i j, pl = pair i j ∧ i ∈ k' ∧ j ∈ k') ∨
      (∃ pl, c' = pair n2 pl ∧ ∃ i j, pl = pair i j ∧ i ∈ k' ∧ j ∈ k') ∨
      (∃ i, c' = pair n3 i ∧ i ∈ k') ∨
      (∃ pl, c' = pair n4 pl ∧
        ∃ c₁ c₂, pl = pair c₁ c₂ ∧ pair c₁ k' ∈ F ∧ pair c₂ k' ∈ F) ∨
      (∃ pl, c' = pair n5 pl ∧
        ∃ b c₁, pl = pair b c₁ ∧ b ∈ k' ∧ pair c₁ (insert k' k') ∈ F)) ∧
    ck = pair c n4 ∧ ck ∈ F ∧ pair n4 D4 ∈ D ∧
    t ∈ D4 ∧
    ((∀ q ∈ t, q = pair n0 qTup ∨ q = pair n1 x ∨ q = pair n2 y ∨ q = pair n3 v) ∧
      pair n0 qTup ∈ t ∧ pair n1 x ∈ t ∧ pair n2 y ∈ t ∧ pair n3 v ∈ t) ∧
    pair ck t ∈ T

private def LocalCodeUniq4Rel (u a M qTup c x y n0 n1 n2 n3 n4 n5 : ZFSet.{u}) : Prop :=
  LocalCodeSat4Rel u a M qTup c x y n0 n1 n2 n3 n4 n5 ∧
    ∀ y' ∈ u, LocalCodeSat4Rel u a M qTup c x y' n0 n1 n2 n3 n4 n5 → y' = y

private def InHullRel (o u a M qTup γz n0 n1 n2 n3 n4 n5 : ZFSet.{u}) : Prop :=
  ∃ S ∈ u, ∃ x ∈ S, ∃ c ∈ M, IsOrdTupleSet γz S ∧
    LocalCodeUniq4Rel u a M qTup c x o n0 n1 n2 n3 n4 n5

private def AlphaStepRelRaw (u a M αz qTup γz δz n0 n1 n2 n3 n4 n5 : ZFSet.{u}) : Prop :=
  δz.IsOrdinal ∧
  (∀ o ∈ αz, InHullRel o u a M qTup γz n0 n1 n2 n3 n4 n5 → o ∈ δz) ∧
  (∀ ζ ∈ δz, ∃ o ∈ αz, (ζ = o ∨ ζ ∈ o) ∧ InHullRel o u a M qTup γz n0 n1 n2 n3 n4 n5)

private def LocalCodeSat4 (u a M qTup c x y : ZFSet.{u}) : Prop :=
  ∃ v ∈ u, ∃ D ∈ M, ∃ F ∈ M, ∃ T ∈ M, ∃ D4 ∈ M, ∃ ck ∈ M, ∃ t ∈ M,
    IsLocalSat u a D F T ∧ IsGoodCodeSet F ∧
    ck = pair c (natZF.{u} 4) ∧ ck ∈ F ∧ pair (natZF.{u} 4) D4 ∈ D ∧
    t ∈ D4 ∧ t = encodeVec ![qTup, x, y, v] ∧ pair ck t ∈ T

private def LocalCodeUniq4 (u a M qTup c x y : ZFSet.{u}) : Prop :=
  LocalCodeSat4 u a M qTup c x y ∧
    ∀ y' ∈ u, LocalCodeSat4 u a M qTup c x y' → y' = y

private theorem isD0_localCodeSat4Rel :
    IsD0 13 (fun xs : Fin 13 → ZFSet.{u} ↦
      LocalCodeSat4Rel (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) (xs 6)
        (xs 7) (xs 8) (xs 9) (xs 10) (xs 11) (xs 12)) := by
  refine (IsD0.bdEx 0 <| IsD0.bdEx 3 <| IsD0.bdEx 4 <| IsD0.bdEx 5 <|
    IsD0.bdEx 6 <| IsD0.bdEx 7 <| IsD0.bdEx 8 <|
      (isD0_isLocalSat.relabel ![7, 8, 5, 4, 3]).and <|
      (isD0_isGoodCodeSet.relabel ![4, 14, 15, 16, 17, 18, 19]).and <|
      (isD0_eq_pair.relabel ![1, 11, 18]).and <|
      (IsD0.of_mem 1 4).and <|
      (isD0_pair_mem.relabel ![18, 2, 5]).and <|
      (IsD0.of_mem 0 2).and <|
      (isD0_eq_encodeVec4_rel.relabel ![0, 10, 12, 13, 6, 14, 15, 16, 17]).and <|
      (isD0_pair_mem.relabel ![1, 0, 3])).congr fun _ ↦ Iff.rfl

private theorem isD0_localCodeUniq4Rel :
    IsD0 13 (fun xs : Fin 13 → ZFSet.{u} ↦
      LocalCodeUniq4Rel (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) (xs 6)
        (xs 7) (xs 8) (xs 9) (xs 10) (xs 11) (xs 12)) :=
  (isD0_localCodeSat4Rel.and <| IsD0.bdAll 0 <|
    (isD0_localCodeSat4Rel.relabel ![1, 2, 3, 4, 5, 6, 0, 8, 9, 10, 11, 12, 13]).imp
      (IsD0.of_eq 0 7)).congr fun _ ↦ Iff.rfl

private theorem isD0_inHullRel :
    IsD0 12 (fun zs : Fin 12 → ZFSet.{u} ↦
      InHullRel (zs 0) (zs 1) (zs 2) (zs 3) (zs 4) (zs 5)
        (zs 6) (zs 7) (zs 8) (zs 9) (zs 10) (zs 11)) :=
  (IsD0.bdEx 1 <| IsD0.bdEx 0 <| IsD0.bdEx 5 <|
    (isD0_isOrdTupleSet.relabel ![8, 2]).and <|
      isD0_localCodeUniq4Rel.relabel ![4, 5, 6, 7, 0, 1, 3, 9, 10, 11, 12, 13, 14]).congr
    fun _ ↦ Iff.rfl

private theorem isD0_alphaStepRelRaw :
    IsD0 13 (fun xs : Fin 13 → ZFSet.{u} ↦
      AlphaStepRelRaw (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) (xs 6)
        (xs 7) (xs 8) (xs 9) (xs 10) (xs 11) (xs 12)) :=
  ((isD0_isOrdinal.relabel ![6]).and <|
    (IsD0.bdAll 3 <|
      (isD0_inHullRel.relabel ![0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13]).imp
        (IsD0.of_mem 0 7)).and <|
    (IsD0.bdAll 6 <| IsD0.bdEx 4 <|
      ((IsD0.of_eq 1 0).or (IsD0.of_mem 1 0)).and <|
        isD0_inHullRel.relabel ![0, 2, 3, 4, 6, 7, 9, 10, 11, 12, 13, 14])).congr
    fun _ ↦ Iff.rfl

private theorem localCodeSat4_iff_rel (u a M qTup c x y : ZFSet.{u}) :
    LocalCodeSat4 u a M qTup c x y ↔
      LocalCodeSat4Rel u a M qTup c x y
        (natZF.{u} 0) (natZF.{u} 1) (natZF.{u} 2) (natZF.{u} 3) (natZF.{u} 4) (natZF.{u} 5) := by
  refine exists_congr fun v ↦ and_congr_right fun _ ↦
    exists_congr fun D ↦ and_congr_right fun _ ↦
    exists_congr fun F ↦ and_congr_right fun _ ↦
    exists_congr fun T ↦ and_congr_right fun _ ↦
    exists_congr fun D4 ↦ and_congr_right fun _ ↦
    exists_congr fun ck ↦ and_congr_right fun _ ↦
    exists_congr fun t ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_left fun _ ↦ eq_encodeVec4_iff t qTup x y v

private theorem localCodeUniq4_iff_rel (u a M qTup c x y : ZFSet.{u}) :
    LocalCodeUniq4 u a M qTup c x y ↔
      LocalCodeUniq4Rel u a M qTup c x y
        (natZF.{u} 0) (natZF.{u} 1) (natZF.{u} 2) (natZF.{u} 3) (natZF.{u} 4) (natZF.{u} 5) := by
  refine and_congr (localCodeSat4_iff_rel u a M qTup c x y)
    (forall_congr' fun y' ↦ imp_congr_right fun _ ↦
      imp_congr_left (localCodeSat4_iff_rel u a M qTup c x y'))

/-- Soundness and completeness of `LocalCodeSat4` when `u = jensen τ`, `M = jensen σ` (`τ < σ`),
and `a = (jensen τ).sep (· ∈ A) ∈ jensen σ`. -/
private theorem localCodeSat4_iff {τ σ : Ordinal.{u}} {A : Set ZFSet.{u}}
    (hτ : 0 < τ) (hτσ : τ < σ)
    (haσ : (jensen τ).sep (· ∈ A) ∈ jensen σ)
    {qTup c x y : ZFSet.{u}} (hq : qTup ∈ jensen τ) (hx : x ∈ jensen τ) (hy : y ∈ jensen τ) :
    LocalCodeSat4 (jensen τ) ((jensen τ).sep (· ∈ A)) (jensen σ) qTup c x y ↔
      ∃ θ : Delta0A 4, c = θ.toZFCode.{u} ∧
        ∃ v ∈ jensen τ, θ.Eval (A ∩ {z | z ∈ jensen τ}) ![qTup, x, y, v] := by
  set u := jensen τ
  set a := u.sep (· ∈ A)
  set M := jensen σ
  set B : Set ZFSet.{u} := A ∩ {z | z ∈ u}
  have hσPos : 0 < σ := hτ.trans hτσ
  have hrcσ := isRudClosedSet_jensen_of_pos hσPos
  have haEqB : a = u.sep (· ∈ B) := by
    ext z; simp only [a, B, mem_sep, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  constructor
  · rintro ⟨v, hvu, D, _, F, _, T, _, D4, _, ck, _, t, _,
      hSat, hGood, hckEq, hckF, hD4D, htD4, htEq, hT⟩
    obtain ⟨θ, rfl⟩ := exists_delta0A_of_isGoodCodeSet hGood c 4 (hckEq ▸ hckF)
    have hEv := (isLocalSat_sound (isTransitive_jensen τ) haEqB hSat θ
      (hckEq ▸ hckF) hD4D ![qTup, x, y, v]
      (fun i ↦ by match i with | 0 => exact hq | 1 => exact hx | 2 => exact hy | 3 => exact hvu)
      (htEq ▸ htD4)).mp (hckEq ▸ htEq ▸ hT)
    exact ⟨θ, rfl, v, hvu, hEv⟩
  · rintro ⟨θ, rfl, v, hvu, hEv⟩
    have huM : u ∈ M := by
      change jensen τ ∈ jensen σ; rw [← sStage_omega0_mul τ]
      exact (sStage_sOrder_mem_jensen (mul_lt_mul_of_pos_left hτσ Ordinal.omega0_pos)).1
    have hBam : IsAmenable σ B := by
      refine ⟨fun z hz ↦ jensen_subset_of_le hτσ.le hz.2, fun w hw ↦ ?_⟩
      have hEq : w.sep (· ∈ B) = w ∩ a := by
        ext z; simp only [a, B, mem_sep, mem_inter, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
      rw [hEq]; exact hrcσ.inter_mem hw haσ
    obtain ⟨D, hDM, F, hFM, T, hTM, hFeq, hSat, hckF, hD4D, hTiff⟩ :=
      exists_isLocalSat hσPos hBam huM (isTransitive_jensen τ) θ
    rw [← haEqB] at hSat
    have hD4M : finSeqsOfLen 4 u ∈ M := finSeqsOfLen_mem_jensen hσPos huM 4
    have hckM : pair θ.toZFCode.{u} (natZF.{u} 4) ∈ M :=
      hrcσ.pair_mem (θ.toZFCode_mem_jensen hσPos) (natZF_mem_jensen hσPos 4)
    have htM : encodeVec ![qTup, x, y, v] ∈ M := encodeVec_mem_jensen hσPos ![qTup, x, y, v]
      (fun i ↦ jensen_subset_of_le hτσ.le (by
        match i with | 0 => exact hq | 1 => exact hx | 2 => exact hy | 3 => exact hvu))
    have htD4 : encodeVec ![qTup, x, y, v] ∈ finSeqsOfLen 4 u :=
      (mem_finSeqsOfLen_iff 4 _).mpr ⟨![qTup, x, y, v], fun i ↦ by
        match i with | 0 => exact hq | 1 => exact hx | 2 => exact hy | 3 => exact hvu, rfl⟩
    have hT : pair (pair θ.toZFCode.{u} (natZF.{u} 4)) (encodeVec ![qTup, x, y, v]) ∈ T :=
      (hTiff ![qTup, x, y, v] fun i ↦ by
        match i with | 0 => exact hq | 1 => exact hx | 2 => exact hy | 3 => exact hvu).mpr hEv
    exact ⟨v, hvu, D, hDM, F, hFM, T, hTM, finSeqsOfLen 4 u, hD4M,
      pair θ.toZFCode.{u} (natZF.{u} 4), hckM, encodeVec ![qTup, x, y, v], htM,
      hSat, hFeq ▸ isGoodCodeSet_subformSet θ, rfl, hckF, hD4D, htD4, rfl, hT⟩

/-- Exact characterization of `StrictHullA τ (A ∩ J_τ) (ordSeg δ ∪ ordListSet q)` via
`IsOrdTupleSet` and `LocalCodeUniq4`. -/
private theorem mem_strictHullA_iff_localCodeUniq4 {τ σ δ : Ordinal.{u}} {A : Set ZFSet.{u}}
    {q : List Ordinal.{u}} (hτ : 0 < τ) (hτσ : τ < σ)
    (haσ : (jensen τ).sep (· ∈ A) ∈ jensen σ)
    (hδ : δ ≤ Ordinal.omega0 * τ) (hq : ∀ o ∈ q, o < Ordinal.omega0 * τ)
    {y : ZFSet.{u}} (hy : y ∈ jensen τ) :
    y ∈ StrictHullA τ (A ∩ {z | z ∈ jensen τ}) (ordSeg δ ∪ ordListSet q) ↔
      ∃ S ∈ jensen τ, ∃ x ∈ S, ∃ c ∈ jensen σ,
        IsOrdTupleSet δ.toZFSet S ∧
        LocalCodeUniq4 (jensen τ) ((jensen τ).sep (· ∈ A)) (jensen σ)
          (ordListToTuple q) c x y := by
  have hσPos : 0 < σ := hτ.trans hτσ
  have hqJ : ordListToTuple q ∈ jensen τ := ordListToTuple_mem_jensen hτ hq
  rw [mem_strictHullA_ordSeg_union_iff_delta0A4 hτ hδ hq]
  constructor
  · rintro ⟨_, θ, L, hLlt, ⟨v, hv, hEv⟩, hUniq⟩
    have hLω : ∀ ζ ∈ L, ζ < Ordinal.omega0 * τ := fun ζ hζ ↦ (hLlt ζ hζ).trans_le hδ
    have hxJ : ordListToTuple L ∈ jensen τ := ordListToTuple_mem_jensen hτ hLω
    refine ⟨ordListSuffixes L, ordListSuffixes_mem_jensen hτ hLω,
      ordListToTuple L, ordListToTuple_mem_ordListSuffixes L,
      θ.toZFCode.{u}, θ.toZFCode_mem_jensen hσPos,
      isOrdTupleSet_ordListSuffixes hLlt, ?_, ?_⟩
    · exact (localCodeSat4_iff hτ hτσ haσ hqJ hxJ hy).mpr ⟨θ, rfl, v, hv, hEv⟩
    · intro y' hy' hSat'
      obtain ⟨θ', hcEq, v', hv', hEv'⟩ := (localCodeSat4_iff hτ hτσ haσ hqJ hxJ hy').mp hSat'
      have hθEq : θ' = θ := Delta0A.toZFCode_injective hcEq.symm
      subst hθEq
      exact hUniq y' hy' ⟨v', hv', hEv'⟩
  · rintro ⟨S, hSJ, x, hxS, c, _, hOrdTup, hSat, hUniq⟩
    have hxJ : x ∈ jensen τ := (isTransitive_jensen τ).mem_trans hxS hSJ
    obtain ⟨L, hLlt, rfl⟩ := exists_ordList_of_isOrdTupleSet hOrdTup x hxS
    obtain ⟨θ, rfl, v, hv, hEv⟩ := (localCodeSat4_iff hτ hτσ haσ hqJ hxJ hy).mp hSat
    refine ⟨hy, θ, L, hLlt, ⟨v, hv, hEv⟩, fun y' hy' ⟨v', hv', hEv'⟩ ↦ ?_⟩
    exact hUniq y' hy' ((localCodeSat4_iff hτ hτσ haσ hqJ hxJ hy').mpr ⟨θ, rfl, v', hv', hEv'⟩)

/-- **Branch 2A Boundedness Lemma**: if `IsRegularInJensen α β`, `IsSuccLimit ρ`, `α < ρ ≤ β`,
and `IsAmenable ρ A`, then for any `0 < τ < ρ`, `δ < α`, and `q` below `ω * τ`, the ordinals
below `α` in `StrictHullA τ (A ∩ J_τ) (ordSeg δ ∪ ordListSet q)` are bounded strictly below `α`. -/
theorem strictHullA_bounded_of_lt_limit {α β ρ τ δ : Ordinal.{u}} {A : Set ZFSet.{u}}
    {q : List Ordinal.{u}}
    (hM : IsMultIndec α) (hReg : IsRegularInJensen α β) (hρLim : IsSuccLimit ρ)
    (hαltρ : α < ρ) (hρleβ : ρ ≤ β) (hA : IsAmenable ρ A)
    (hτ : 0 < τ) (hτρ : τ < ρ) (hδα : δ < α) (hq : ∀ o ∈ q, o < Ordinal.omega0 * τ) :
    ∃ η < α, ∀ o < α,
      o.toZFSet ∈ StrictHullA τ (A ∩ {z | z ∈ jensen τ}) (ordSeg δ ∪ ordListSet q) → o < η := by
  by_cases hτα : τ < α
  · refine ⟨Ordinal.omega0 * τ, hM.2 hM.1 hτα, fun o _ hoH ↦ ?_⟩
    exact toZFSet_mem_jensen_iff.mp hoH.1
  · have hαleτ : α ≤ τ := not_lt.mp hτα
    have hρPos : 0 < ρ := hρLim.bot_lt
    have hrcρ := isRudClosedSet_jensen_of_pos hρPos
    have hαPos : 0 < α := Ordinal.omega0_pos.trans hM.1
    have hrcα := isRudClosedSet_jensen_of_pos hαPos
    set u := jensen τ
    have huρ : u ∈ jensen ρ := by
      change jensen τ ∈ jensen ρ; rw [← sStage_omega0_mul τ]
      exact (sStage_sOrder_mem_jensen (mul_lt_mul_of_pos_left hτρ Ordinal.omega0_pos)).1
    set a := u.sep (· ∈ A)
    have haρ : a ∈ jensen ρ := hA.2 u huρ
    rw [jensen_of_isSuccLimit hρLim, mem_iUnion] at haρ
    obtain ⟨⟨σ₁, hσ₁ρ⟩, haσ₁⟩ := haρ
    set σ := max (τ + 1) σ₁
    have hσρ : σ < ρ := max_lt (Order.succ_eq_add_one τ ▸ hρLim.succ_lt hτρ) hσ₁ρ
    have hτσ : τ < σ := (Order.succ_eq_add_one τ ▸ Order.lt_succ τ).trans_le (le_max_left _ _)
    have haσ : a ∈ jensen σ := jensen_subset_of_le (le_max_right _ _) haσ₁
    set M := jensen σ
    have hMρ : M ∈ jensen ρ := by
      change jensen σ ∈ jensen ρ; rw [← sStage_omega0_mul σ]
      exact (sStage_sOrder_mem_jensen (mul_lt_mul_of_pos_left hσρ Ordinal.omega0_pos)).1
    have hδ1α : δ + 1 < α := Order.succ_eq_add_one δ ▸ hM.isSuccLimit.succ_lt hδα
    set Jδ := jensen (δ + 1)
    have hJδα : Jδ ∈ jensen α := by
      change jensen (δ + 1) ∈ jensen α; rw [← sStage_omega0_mul (δ + 1)]
      exact (sStage_sOrder_mem_jensen (hM.omega0_mul_eq.symm ▸ hM.2 hM.1 hδ1α)).1
    set U := Jδ.prod Jδ
    have hUα : U ∈ jensen α := hrcα.prod_mem hJδα hJδα
    have hUρ : U ∈ jensen ρ := jensen_subset_of_le hαltρ.le hUα
    have hαzρ : α.toZFSet ∈ jensen ρ :=
      toZFSet_mem_jensen_iff.mpr (hαltρ.trans_le (le_omega0_mul ρ))
    have hqJ : ordListToTuple q ∈ jensen τ := ordListToTuple_mem_jensen hτ hq
    have hqρ : ordListToTuple q ∈ jensen ρ := jensen_subset_of_le hτρ.le hqJ
    -- Separate the decoding graph `f ⊆ U × α.toZFSet` inside `jensen ρ` via pure `IsD0`.
    have hRaw : IsD0 13 (fun xs : Fin 13 → ZFSet.{u} ↦
        ∃ c ∈ xs 1, ∃ x ∈ xs 1, ∃ y ∈ xs 2,
          (∃ cx y₀, xs 0 = pair cx y₀ ∧ y₀ = y ∧ cx = pair c x) ∧
          LocalCodeUniq4Rel (xs 3) (xs 4) (xs 5) (xs 6) c x y
            (xs 7) (xs 8) (xs 9) (xs 10) (xs 11) (xs 12)) :=
      (IsD0.bdEx 1 <| IsD0.bdEx 2 <| IsD0.bdEx 4 <|
        (IsD0.bdEx_eq_pair 3 <| (IsD0.of_eq 1 2).and (isD0_eq_pair.relabel ![0, 4, 3])).and <|
          isD0_localCodeUniq4Rel.relabel ![6, 7, 8, 9, 2, 1, 0, 10, 11, 12, 13, 14, 15]).congr
        fun _ ↦ Iff.rfl
    let f : ZFSet.{u} := (U.prod α.toZFSet).sep (fun p ↦
      ∃ c ∈ Jδ, ∃ x ∈ Jδ, ∃ y ∈ α.toZFSet,
        p = pair (pair c x) y ∧ LocalCodeUniq4 u a M (ordListToTuple q) c x y)
    have hfρ : f ∈ jensen ρ := by
      have hSepMem := hrcρ hRaw.isRudimentary_sep
        ![U.prod α.toZFSet, Jδ, α.toZFSet, u, a, M, ordListToTuple q,
          natZF.{u} 0, natZF.{u} 1, natZF.{u} 2, natZF.{u} 3, natZF.{u} 4, natZF.{u} 5]
        (fun i ↦ match i with
          | 0 => hrcρ.prod_mem hUρ hαzρ
          | 1 => jensen_subset_of_le hαltρ.le hJδα
          | 2 => hαzρ
          | 3 => huρ
          | 4 => jensen_subset_of_le hσρ.le haσ
          | 5 => hMρ
          | 6 => hqρ
          | 7 => natZF_mem_jensen hρPos 0
          | 8 => natZF_mem_jensen hρPos 1
          | 9 => natZF_mem_jensen hρPos 2
          | 10 => natZF_mem_jensen hρPos 3
          | 11 => natZF_mem_jensen hρPos 4
          | 12 => natZF_mem_jensen hρPos 5)
      convert hSepMem using 1
      ext p; simp only [f, mem_sep]
      refine and_congr_right fun _ ↦
        exists_congr fun c ↦ and_congr_right fun _ ↦
        exists_congr fun x ↦ and_congr_right fun _ ↦
        exists_congr fun y ↦ and_congr_right fun _ ↦
        and_congr
          ⟨fun h ↦ ⟨pair c x, y, h, rfl, rfl⟩, fun ⟨_, _, h1, rfl, rfl⟩ ↦ h1⟩
          (localCodeUniq4_iff_rel u a M (ordListToTuple q) c x y)
    by_contra hUnb
    push Not at hUnb
    have hCof : IsCofinalMapOn f U α.toZFSet := by
      refine ⟨fun w _ y₁ hy₁ y₂ hy₂ h1 h2 ↦ ?_, fun ξ hξ ↦ ?_⟩
      · obtain ⟨_, c₁, _, x₁, _, y₁', _, hEq₁, hU₁⟩ := mem_sep.mp h1
        obtain ⟨_, c₂, _, x₂, _, y₂', _, hEq₂, hU₂⟩ := mem_sep.mp h2
        obtain ⟨hw₁, rfl⟩ := pair_inj.mp hEq₁
        obtain ⟨hw₂, rfl⟩ := pair_inj.mp hEq₂
        obtain ⟨rfl, rfl⟩ := pair_inj.mp (hw₁.symm.trans hw₂)
        obtain ⟨o₂, ho₂α, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy₂
        have hy₂u : o₂.toZFSet ∈ u :=
          jensen_subset_of_le hαleτ (toZFSet_mem_jensen_iff.mpr (hM.omega0_mul_eq.symm ▸ ho₂α))
        exact (hU₁.2 o₂.toZFSet hy₂u hU₂.1).symm
      · obtain ⟨ξo, hξα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hξ
        obtain ⟨o, hoα, hoH, hξo⟩ := hUnb ξo hξα
        have hoJ : o.toZFSet ∈ jensen τ :=
          jensen_subset_of_le hαleτ (toZFSet_mem_jensen_iff.mpr (hM.omega0_mul_eq.symm ▸ hoα))
        obtain ⟨_, θ, L, hLlt, ⟨v, hv, hEv⟩, hUniq⟩ :=
          (mem_strictHullA_ordSeg_union_iff_delta0A4 hτ
            (hδα.le.trans (hαleτ.trans (le_omega0_mul τ))) hq).mp hoH
        have hcJδ : θ.toZFCode.{u} ∈ Jδ := θ.toZFCode_mem_jensen (pos_add_one δ)
        have hLωδ : ∀ ζ ∈ L, ζ < Ordinal.omega0 * (δ + 1) := fun ζ hζ ↦
          (hLlt ζ hζ).trans ((Order.succ_eq_add_one δ ▸ Order.lt_succ δ).trans_le
            (le_omega0_mul (δ + 1)))
        have hxJδ : ordListToTuple L ∈ Jδ := ordListToTuple_mem_jensen (pos_add_one δ) hLωδ
        have hxJτ : ordListToTuple L ∈ u := jensen_subset_of_le (hδ1α.le.trans hαleτ) hxJδ
        refine ⟨pair θ.toZFCode.{u} (ordListToTuple L), pair_mem_prod.mpr ⟨hcJδ, hxJδ⟩,
          o.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hoα,
          hξo.eq_or_lt.imp (congrArg Ordinal.toZFSet) Ordinal.toZFSet_mem_toZFSet_iff.mpr,
          mem_sep.mpr ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨hcJδ, hxJδ⟩,
            Ordinal.toZFSet_mem_toZFSet_iff.mpr hoα⟩,
            θ.toZFCode.{u}, hcJδ, ordListToTuple L, hxJδ, o.toZFSet,
            Ordinal.toZFSet_mem_toZFSet_iff.mpr hoα, rfl,
            (localCodeSat4_iff hτ hτσ haσ hqJ hxJτ hoJ).mpr ⟨θ, rfl, v, hv, hEv⟩,
            fun y' hy' hSat' ↦ ?_⟩⟩
        obtain ⟨θ', hcEq, v', hv', hEv'⟩ := (localCodeSat4_iff hτ hτσ haσ hqJ hxJτ hy').mp hSat'
        have hθEq : θ' = θ := Delta0A.toZFCode_injective hcEq.symm
        subst hθEq
        exact hUniq y' hy' ⟨v', hv', hEv'⟩
    exact hReg U hUα f (jensen_subset_of_le hρleβ hfρ) hCof

/-- **Cofinality Transfer (`cof(ρ) = ω → cof(α) = ω`)**: under Branch 2A hypotheses, any
cofinal `ℕ`-sequence in `ρ` induces a cofinal `ℕ`-sequence in `α`. -/
theorem exists_cofinal_nat_seq_of_cofinal_nat_level {α β ρ : Ordinal.{u}} {A : Set ZFSet.{u}}
    (hM : IsMultIndec α) (hReg : IsRegularInJensen α β) (hρLim : IsSuccLimit ρ)
    (hαltρ : α < ρ) (hρleβ : ρ ≤ β) (hA : IsAmenable ρ A) (hSing : IsSigma1SingA ρ A α)
    {g : ℕ → Ordinal.{u}} (hgLt : ∀ m, g m < ρ) (hgCof : ∀ ξ < ρ, ∃ m, ξ ≤ g m) :
    ∃ h : ℕ → Ordinal.{u}, (∀ m, h m < α) ∧ ∀ ξ < α, ∃ m, ξ ≤ h m := by
  classical
  obtain ⟨δ, q, hδα, hq, hCof⟩ := hSing
  have hExτq : ∃ τq < ρ, 0 < τq ∧ ∀ o ∈ q, o < Ordinal.omega0 * τq := by
    clear hCof
    induction q with
    | nil =>
      refine ⟨1, ?_, zero_lt_one, fun _ h ↦ (List.not_mem_nil h).elim⟩
      rw [← zero_add (1 : Ordinal.{u}), ← Order.succ_eq_add_one]
      exact hρLim.succ_lt hρLim.bot_lt
    | cons a rest ih =>
      obtain ⟨τ₁, hτ₁ρ, hτ₁Pos, hrest⟩ := ih fun o ho ↦ hq o (List.mem_cons_of_mem a ho)
      have haJ : a.toZFSet ∈ jensen ρ :=
        toZFSet_mem_jensen_iff.mpr (hq a (List.mem_cons_self ..))
      rw [jensen_of_isSuccLimit hρLim, mem_iUnion] at haJ
      obtain ⟨⟨τ₂, hτ₂ρ⟩, haτ₂⟩ := haJ
      refine ⟨max τ₁ τ₂, max_lt hτ₁ρ hτ₂ρ, lt_max_of_lt_left hτ₁Pos, fun o ho ↦ ?_⟩
      rcases List.mem_cons.mp ho with rfl | hmem
      · exact (toZFSet_mem_jensen_iff.mp haτ₂).trans_le
          (mul_le_mul_right (le_max_right _ _) Ordinal.omega0)
      · exact (hrest o hmem).trans_le (mul_le_mul_right (le_max_left _ _) Ordinal.omega0)
  obtain ⟨τq, hτqρ, hτqPos, hqτq⟩ := hExτq
  let τm : ℕ → Ordinal.{u} := fun m ↦ max τq (g m)
  have hBnd : ∀ m : ℕ, ∃ η < α, ∀ o < α,
      o.toZFSet ∈ StrictHullA (τm m) (A ∩ {z | z ∈ jensen (τm m)}) (ordSeg δ ∪ ordListSet q) →
        o < η := fun m ↦
    strictHullA_bounded_of_lt_limit hM hReg hρLim hαltρ hρleβ hA
      (lt_max_of_lt_left hτqPos) (max_lt hτqρ (hgLt m)) hδα
      (fun o ho ↦ (hqτq o ho).trans_le (mul_le_mul_right (le_max_left _ _) Ordinal.omega0))
  choose h hhLt hhBnd using hBnd
  refine ⟨h, hhLt, fun ξ hξα ↦ ?_⟩
  obtain ⟨o, hoα, hξo, hoH⟩ := hCof ξ hξα
  obtain ⟨hoJ, m0, φ, xs, hxs, u, huJ, hev⟩ := hoH
  have hxsJ : ∀ i, xs i ∈ jensen ρ := fun i ↦ (hxs i).2
  have huS : ∃ τ₁ < ρ, o.toZFSet ∈ jensen τ₁ ∧ u ∈ jensen τ₁ ∧ ∀ i, xs i ∈ jensen τ₁ := by
    rw [jensen_of_isSuccLimit hρLim, mem_iUnion] at hoJ huJ
    obtain ⟨⟨σ₁, hσ₁⟩, ho₁⟩ := hoJ
    obtain ⟨⟨σ₂, hσ₂⟩, hu₂⟩ := huJ
    have hExI : ∀ i : Fin m0, ∃ σ < ρ, xs i ∈ jensen σ := fun i ↦ by
      have hi := hxsJ i; rw [jensen_of_isSuccLimit hρLim, mem_iUnion] at hi
      obtain ⟨⟨σ, hσ⟩, hxσ⟩ := hi; exact ⟨σ, hσ, hxσ⟩
    choose σs hσsLt hσsMem using hExI
    let σAll := max (max σ₁ σ₂) (Finset.univ.sup σs)
    refine ⟨σAll, max_lt (max_lt hσ₁ hσ₂)
        ((Finset.sup_lt_iff hρLim.bot_lt).mpr fun i _ ↦ hσsLt i),
      jensen_subset_of_le (le_trans (le_max_left _ _) (le_max_left _ _)) ho₁,
      jensen_subset_of_le (le_trans (le_max_right _ _) (le_max_left _ _)) hu₂,
      fun i ↦ jensen_subset_of_le ((Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _))
        (hσsMem i)⟩
  obtain ⟨τ₁, hτ₁ρ, ho₁, hu₁, hxs₁⟩ := huS
  obtain ⟨m, hm⟩ := hgCof τ₁ hτ₁ρ
  have hle : τ₁ ≤ τm m := hm.trans (le_max_right _ _)
  have hoHm : o.toZFSet ∈ StrictHullA (τm m) (A ∩ {z | z ∈ jensen (τm m)})
      (ordSeg δ ∪ ordListSet q) := by
    refine ⟨jensen_subset_of_le hle ho₁, m0, φ, xs,
      fun i ↦ ⟨(hxs i).1, jensen_subset_of_le hle (hxs₁ i)⟩, u, jensen_subset_of_le hle hu₁, ?_⟩
    exact (Delta0A.eval_congr_of_isTransitive (isTransitive_jensen (τm m))
      (A₁ := A ∩ {z | z ∈ jensen (τm m)}) (A₂ := A)
      (fun _ hx ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx⟩⟩) (unifDelta0A.{u} φ) fun idx ↦ by
        cases idx using Fin.lastCases with
        | last => simpa using jensen_subset_of_le hle hu₁
        | cast j =>
          cases j using Fin.lastCases with
          | last => simpa using jensen_subset_of_le hle ho₁
          | cast i => simpa using jensen_subset_of_le hle (hxs₁ i)).mpr hev
  exact ⟨m, hξo.trans (hhBnd m o hoα hoHm).le⟩

/-! ### 3. $\omega$-Closure Operator `alphaClosure` and $\Sigma_1$-Definability -/

/-- One hull-closure step below `α` at level `τ` with parameters `q`. -/
noncomputable def alphaStep (α τ : Ordinal.{u}) (A : Set ZFSet.{u}) (q : List Ordinal.{u})
    (γ : Ordinal.{u}) : Ordinal.{u} :=
  sSup {μ : Ordinal.{u} | ∃ o < α, μ = o + 1 ∧
    o.toZFSet ∈ StrictHullA τ (A ∩ {z | z ∈ jensen τ}) (ordSeg γ ∪ ordListSet q)}

/-- `m`-th iterate of `alphaStep` starting from `η₁`. -/
noncomputable def alphaIter (α τ : Ordinal.{u}) (A : Set ZFSet.{u}) (q : List Ordinal.{u})
    (η₁ : Ordinal.{u}) : ℕ → Ordinal.{u}
  | 0 => η₁
  | m + 1 => alphaStep α τ A q (alphaIter α τ A q η₁ m)

@[simp] theorem alphaIter_zero (α τ : Ordinal.{u}) (A : Set ZFSet.{u}) (q : List Ordinal.{u})
    (η₁ : Ordinal.{u}) : alphaIter α τ A q η₁ 0 = η₁ := rfl

@[simp] theorem alphaIter_succ (α τ : Ordinal.{u}) (A : Set ZFSet.{u}) (q : List Ordinal.{u})
    (η₁ : Ordinal.{u}) (m : ℕ) :
    alphaIter α τ A q η₁ (m + 1) = alphaStep α τ A q (alphaIter α τ A q η₁ m) := rfl

/-- `ω`-closure `⨆ m : ℕ, alphaIter α τ A q η₁ m`. -/
noncomputable def alphaClosure (α τ : Ordinal.{u}) (A : Set ZFSet.{u}) (q : List Ordinal.{u})
    (η₁ : Ordinal.{u}) : Ordinal.{u} :=
  ⨆ m : ℕ, alphaIter α τ A q η₁ m

private lemma alphaStep_bddAbove (α τ γ : Ordinal.{u}) (A : Set ZFSet.{u}) (q : List Ordinal.{u}) :
    BddAbove {μ : Ordinal.{u} | ∃ o < α, μ = o + 1 ∧
      o.toZFSet ∈ StrictHullA τ (A ∩ {z | z ∈ jensen τ}) (ordSeg γ ∪ ordListSet q)} :=
  ⟨α + 1, fun _ ⟨_, ho, hμ, _⟩ ↦ hμ ▸ add_le_add ho.le le_rfl⟩

theorem alphaStep_mono {α τ₁ τ₂ γ₁ γ₂ : Ordinal.{u}} {A : Set ZFSet.{u}} {q : List Ordinal.{u}}
    (hτ : τ₁ ≤ τ₂) (hγ : γ₁ ≤ γ₂) :
    alphaStep α τ₁ A q γ₁ ≤ alphaStep α τ₂ A q γ₂ := by
  refine csSup_le' ?_
  rintro μ ⟨o, hoα, rfl, hoH⟩
  have h1 : o.toZFSet ∈ StrictHullA τ₂ (A ∩ {z | z ∈ jensen τ₂}) (ordSeg γ₂ ∪ ordListSet q) :=
    strictHullA_mono_level hτ
      (A₁ := A ∩ {z | z ∈ jensen τ₁}) (A₂ := A ∩ {z | z ∈ jensen τ₂})
      (fun x hx ↦ ⟨fun h ↦ ⟨h.1, jensen_subset_of_le hτ hx⟩, fun h ↦ ⟨h.1, hx⟩⟩)
      (strictHullA_mono (Set.union_subset_union_left _ (ordSeg_mono hγ)) hoH)
  exact le_csSup (alphaStep_bddAbove α τ₂ γ₂ A q) ⟨o, hoα, rfl, h1⟩

theorem le_alphaStep {α τ γ : Ordinal.{u}} {A : Set ZFSet.{u}} {q : List Ordinal.{u}}
    (hτ : 0 < τ) (hγα : γ ≤ α) (hατ : α ≤ τ) :
    γ ≤ alphaStep α τ A q γ := by
  by_contra hlt
  have hStepLt : alphaStep α τ A q γ < γ := lt_of_not_ge hlt
  have hoα : alphaStep α τ A q γ < α := hStepLt.trans_le hγα
  have hoH : (alphaStep α τ A q γ).toZFSet ∈
      StrictHullA τ (A ∩ {z | z ∈ jensen τ}) (ordSeg γ ∪ ordListSet q) :=
    subset_strictHullA hτ (Or.inl ⟨_, hStepLt, rfl⟩)
      (toZFSet_mem_jensen_iff.mpr ((hoα.trans_le hατ).trans_le (le_omega0_mul τ)))
  have hle : alphaStep α τ A q γ + 1 ≤ alphaStep α τ A q γ :=
    le_csSup (alphaStep_bddAbove α τ γ A q) ⟨_, hoα, rfl, hoH⟩
  exact (Order.succ_eq_add_one (alphaStep α τ A q γ) ▸
    Order.lt_succ (alphaStep α τ A q γ)).not_ge hle

theorem alphaStep_lt_of_bounded {α τ γ b : Ordinal.{u}} {A : Set ZFSet.{u}} {q : List Ordinal.{u}}
    (hBnd : ∀ o < α,
      o.toZFSet ∈ StrictHullA τ (A ∩ {z | z ∈ jensen τ}) (ordSeg γ ∪ ordListSet q) → o < b) :
    alphaStep α τ A q γ ≤ b := by
  refine csSup_le' ?_
  rintro μ ⟨o, hoα, rfl, hoH⟩
  exact Order.succ_eq_add_one o ▸ Order.succ_le_of_lt (hBnd o hoα hoH)

theorem alphaIter_mono_level {α τ₁ τ₂ η₁ : Ordinal.{u}} {A : Set ZFSet.{u}}
    {q : List Ordinal.{u}} (hτ : τ₁ ≤ τ₂) :
    ∀ m : ℕ, alphaIter α τ₁ A q η₁ m ≤ alphaIter α τ₂ A q η₁ m
  | 0 => le_rfl
  | m + 1 => alphaStep_mono hτ (alphaIter_mono_level hτ m)

theorem alphaClosure_mono_level {α τ₁ τ₂ η₁ : Ordinal.{u}} {A : Set ZFSet.{u}}
    {q : List Ordinal.{u}} (hτ : τ₁ ≤ τ₂) :
    alphaClosure α τ₁ A q η₁ ≤ alphaClosure α τ₂ A q η₁ :=
  ciSup_le' fun m ↦ (alphaIter_mono_level hτ m).trans (le_ciSup Ordinal.bddAbove_of_small m)

theorem alphaIter_mono_nat {α τ η₁ : Ordinal.{u}} {A : Set ZFSet.{u}} {q : List Ordinal.{u}}
    (hτ : 0 < τ) (hατ : α ≤ τ) (hLeα : ∀ m, alphaIter α τ A q η₁ m ≤ α) :
    Monotone (alphaIter α τ A q η₁) :=
  monotone_nat_of_le_succ fun m ↦ le_alphaStep hτ (hLeα m) hατ

/-- Closure property of `alphaClosure`: every `o < α` in the hull generated by
`ordSeg (alphaClosure ...) ∪ ordListSet q` lies strictly below `alphaClosure`. -/
theorem lt_alphaClosure_of_mem_strictHullA {α τ η₁ : Ordinal.{u}} {A : Set ZFSet.{u}}
    {q : List Ordinal.{u}} (hτ : 0 < τ) (hατ : α ≤ τ)
    (hLeα : ∀ m, alphaIter α τ A q η₁ m ≤ α) {o : Ordinal.{u}} (hoα : o < α)
    (hoH : o.toZFSet ∈ StrictHullA τ (A ∩ {z | z ∈ jensen τ})
      (ordSeg (alphaClosure α τ A q η₁) ∪ ordListSet q)) :
    o < alphaClosure α τ A q η₁ := by
  obtain ⟨L, hLlt, hoL⟩ := exists_list_strictHullA_ordSeg_union hoH
  have hMono := alphaIter_mono_nat hτ hατ hLeα
  have hExM : ∃ m : ℕ, ∀ ζ ∈ L, ζ < alphaIter α τ A q η₁ m := by
    clear hoL
    induction L with
    | nil => exact ⟨0, fun _ h ↦ (List.not_mem_nil h).elim⟩
    | cons a rest ih =>
      obtain ⟨m₁, hm₁⟩ := ih fun ζ hζ ↦ hLlt ζ (List.mem_cons_of_mem a hζ)
      have ha : a < ⨆ m : ℕ, alphaIter α τ A q η₁ m := hLlt a (List.mem_cons_self ..)
      have hExA : ∃ m₂ : ℕ, a < alphaIter α τ A q η₁ m₂ := by
        by_contra hNo; push Not at hNo
        exact ha.not_ge (ciSup_le' hNo)
      obtain ⟨m₂, hm₂⟩ := hExA
      refine ⟨max m₁ m₂, fun ζ hζ ↦ ?_⟩
      rcases List.mem_cons.mp hζ with rfl | hmem
      · exact hm₂.trans_le (hMono (le_max_right m₁ m₂))
      · exact (hm₁ ζ hmem).trans_le (hMono (le_max_left m₁ m₂))
  obtain ⟨m, hm⟩ := hExM
  have hSubM : ordListSet L ⊆ ordSeg (alphaIter α τ A q η₁ m) := by
    rintro _ ⟨ζ, hζ, rfl⟩; exact ⟨ζ, hm ζ hζ, rfl⟩
  have hoM : o.toZFSet ∈ StrictHullA τ (A ∩ {z | z ∈ jensen τ})
      (ordSeg (alphaIter α τ A q η₁ m) ∪ ordListSet q) :=
    strictHullA_mono (Set.union_subset_union_left _ hSubM) hoL
  have hle : o + 1 ≤ alphaIter α τ A q η₁ (m + 1) :=
    le_csSup (alphaStep_bddAbove α τ (alphaIter α τ A q η₁ m) A q) ⟨o, hoα, rfl, hoM⟩
  exact (Order.succ_eq_add_one o ▸ Order.lt_succ o).trans_le
    (hle.trans (le_ciSup Ordinal.bddAbove_of_small (m + 1)))

/-- Inside any `IsSigma1SubA τLam ALam H` at a limit ordinal `τLam`, if `o < τLam = hullSupOrd H`
there is a limit ordinal `ν.toZFSet ∈ H` with `ω * o ≤ ν < ω * τLam` (so `ν = ω * τ'` for
some `o ≤ τ' < τLam`). -/
theorem exists_limit_ord_mem_of_lt_hullSupOrd {τLam o : Ordinal.{u}} {ALam H : Set ZFSet.{u}}
    (hτLim : IsSuccLimit τLam) (hH : IsSigma1SubA τLam ALam H)
    (hSup : hullSupOrd H = τLam) (ho : o < τLam) :
    ∃ τ' : Ordinal.{u}, o ≤ τ' ∧ τ' < τLam ∧ (Ordinal.omega0 * τ').toZFSet ∈ H := by
  have hτPos : 0 < τLam := hτLim.bot_lt
  obtain ⟨o₁, ho₁ge, ho₁lt, ho₁H⟩ := exists_ord_mem_of_lt_hullSupOrd hτPos hH (hSup.symm ▸ ho)
  obtain ⟨φLim, hφLim⟩ := Delta0A.exists_delta0A_of_isD0
    ((isD0_isLimitOrd.relabel ![(1 : Fin 2)]).and ((IsD0.of_eq 0 1).or (IsD0.of_mem 0 1)))
  have hExIn : ∃ w ∈ jensen τLam, φLim.Eval ALam (Fin.snoc ![o₁.toZFSet] w) := by
    have h1 : o₁.toZFSet ∈ jensen τLam := toZFSet_mem_jensen_iff.mpr (hSup ▸ ho₁lt)
    rw [jensen_of_isSuccLimit hτLim, mem_iUnion] at h1
    obtain ⟨⟨σ, hστ⟩, ho₁σ⟩ := h1
    dsimp only at ho₁σ
    have hσPos : 0 < σ := by
      by_contra h0
      have hσ0 : σ = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
      rw [hσ0, jensen_zero] at ho₁σ; exact notMem_empty _ ho₁σ
    have hlt : o₁ < Ordinal.omega0 * σ := toZFSet_mem_jensen_iff.mp ho₁σ
    refine ⟨(Ordinal.omega0 * σ).toZFSet,
      toZFSet_mem_jensen_iff.mpr (mul_lt_mul_of_pos_left hστ Ordinal.omega0_pos),
      (hφLim ALam _).mpr ⟨(isLimitOrd_iff_isSuccLimit _).mpr
        (Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 hσPos),
        Or.inr (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)⟩⟩
  obtain ⟨w, hwH, hwEv⟩ := hH.2 1 φLim ![o₁.toZFSet]
    (fun i ↦ by match i with | 0 => exact ho₁H) hExIn
  obtain ⟨hLimW, hLeW⟩ := (hφLim ALam _).mp hwEv
  obtain ⟨ν, rfl⟩ : ∃ ν : Ordinal.{u}, ν.toZFSet = w := ⟨w.rank, hLimW.1.toZFSet_rank_eq⟩
  have hνLim : IsSuccLimit ν := (isLimitOrd_iff_isSuccLimit ν).mp hLimW
  have hνLt : ν < Ordinal.omega0 * τLam := toZFSet_mem_jensen_iff.mp (hH.1 _ hwH)
  set τ' := ν / Ordinal.omega0
  have hνEq : Ordinal.omega0 * τ' = ν := omega0_mul_div_of_isSuccLimit hνLim
  have hτ'Lt : τ' < τLam := by
    by_contra hge
    exact hνLt.not_ge (hνEq ▸ mul_le_mul_right (not_lt.mp hge) Ordinal.omega0)
  have ho₁leν : o₁ ≤ ν := by
    rcases hLeW with hEq | hMem
    · exact (Ordinal.toZFSet_injective hEq).le
    · exact (Ordinal.toZFSet_mem_toZFSet_iff.mp hMem).le
  have hoLeτ' : o ≤ τ' := by
    by_contra hlt
    have h1 : Ordinal.omega0 * τ' < Ordinal.omega0 * o :=
      mul_lt_mul_of_pos_left (lt_of_not_ge hlt) Ordinal.omega0_pos
    exact h1.not_ge (hνEq.symm ▸ ho₁ge.trans ho₁leν)
  exact ⟨τ', hoLeτ', hτ'Lt, hνEq.symm ▸ hwH⟩

/-- First-order `IsD0` relation expressing `δz = (alphaStep α τ A q γ).toZFSet`. -/
private def IsAlphaStepRel (u a M αz qTup γz δz : ZFSet.{u}) : Prop :=
  δz.IsOrdinal ∧
  (∀ o ∈ αz, (∃ S ∈ u, ∃ x ∈ S, ∃ c ∈ M,
      IsOrdTupleSet γz S ∧ LocalCodeUniq4 u a M qTup c x o) → o ∈ δz) ∧
  (∀ ζ ∈ δz, ∃ o ∈ αz, (ζ = o ∨ ζ ∈ o) ∧
    ∃ S ∈ u, ∃ x ∈ S, ∃ c ∈ M, IsOrdTupleSet γz S ∧ LocalCodeUniq4 u a M qTup c x o)

private theorem isAlphaStepRel_iff_raw (u a M αz qTup γz δz : ZFSet.{u}) :
    IsAlphaStepRel u a M αz qTup γz δz ↔
      AlphaStepRelRaw u a M αz qTup γz δz
        (natZF.{u} 0) (natZF.{u} 1) (natZF.{u} 2) (natZF.{u} 3) (natZF.{u} 4) (natZF.{u} 5) := by
  have hIn : ∀ o : ZFSet.{u},
      (∃ S ∈ u, ∃ x ∈ S, ∃ c ∈ M, IsOrdTupleSet γz S ∧ LocalCodeUniq4 u a M qTup c x o) ↔
      InHullRel o u a M qTup γz
        (natZF.{u} 0) (natZF.{u} 1) (natZF.{u} 2) (natZF.{u} 3) (natZF.{u} 4) (natZF.{u} 5) :=
    fun o ↦ exists_congr fun S ↦ and_congr_right fun _ ↦
      exists_congr fun x ↦ and_congr_right fun _ ↦
      exists_congr fun c ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ localCodeUniq4_iff_rel u a M qTup c x o
  refine and_congr_right fun _ ↦ and_congr
    (forall_congr' fun o ↦ imp_congr_right fun _ ↦ imp_congr_left (hIn o))
    (forall_congr' fun ζ ↦ imp_congr_right fun _ ↦
      exists_congr fun o ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ hIn o)

private theorem isAlphaStepRel_iff {α τ σ γ δ : Ordinal.{u}} {A : Set ZFSet.{u}}
    {q : List Ordinal.{u}}
    (hM : IsMultIndec α) (hτ : 0 < τ) (hτσ : τ < σ)
    (haσ : (jensen τ).sep (· ∈ A) ∈ jensen σ) (hατ : α ≤ τ)
    (hγα : γ < α) (hq : ∀ o ∈ q, o < Ordinal.omega0 * τ) :
    IsAlphaStepRel (jensen τ) ((jensen τ).sep (· ∈ A)) (jensen σ) α.toZFSet
        (ordListToTuple q) γ.toZFSet δ.toZFSet ↔
      δ = alphaStep α τ A q γ := by
  have hγle : γ ≤ Ordinal.omega0 * τ := (hγα.le.trans hατ).trans (le_omega0_mul τ)
  have hMem : ∀ o < α,
      (∃ S ∈ jensen τ, ∃ x ∈ S, ∃ c ∈ jensen σ,
        IsOrdTupleSet γ.toZFSet S ∧
        LocalCodeUniq4 (jensen τ) ((jensen τ).sep (· ∈ A)) (jensen σ)
          (ordListToTuple q) c x o.toZFSet) ↔
      o.toZFSet ∈ StrictHullA τ (A ∩ {z | z ∈ jensen τ}) (ordSeg γ ∪ ordListSet q) := by
    intro o hoα
    have hoJ : o.toZFSet ∈ jensen τ :=
      jensen_subset_of_le hατ (toZFSet_mem_jensen_iff.mpr (hM.omega0_mul_eq.symm ▸ hoα))
    exact (mem_strictHullA_iff_localCodeUniq4 hτ hτσ haσ hγle hq hoJ).symm
  constructor
  · rintro ⟨_, hUp, hMin⟩
    refine le_antisymm ?_ ?_
    · by_contra hgt
      have hlt : alphaStep α τ A q γ < δ := lt_of_not_ge hgt
      obtain ⟨oz, hozα, hle, hEx⟩ := hMin _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)
      obtain ⟨o, hoα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hozα
      have hoH := (hMem o hoα).mp hEx
      have ho1 : o + 1 ≤ alphaStep α τ A q γ :=
        le_csSup (alphaStep_bddAbove α τ γ A q) ⟨o, hoα, rfl, hoH⟩
      rcases hle with hEq | hMem'
      · exact (Order.succ_eq_add_one o ▸ Order.lt_succ o).not_ge
          ((Ordinal.toZFSet_injective hEq) ▸ ho1)
      · exact (Order.succ_eq_add_one o ▸ Order.lt_succ o).not_ge
          (ho1.trans (Ordinal.toZFSet_mem_toZFSet_iff.mp hMem').le)
    · refine csSup_le' ?_
      rintro μ ⟨o, hoα, rfl, hoH⟩
      have hoδ : o < δ := Ordinal.toZFSet_mem_toZFSet_iff.mp
        (hUp o.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hoα) ((hMem o hoα).mpr hoH))
      exact Order.succ_eq_add_one o ▸ Order.succ_le_of_lt hoδ
  · rintro rfl
    refine ⟨isOrdinal_toZFSet _, fun oz hozα hEx ↦ ?_, fun ζz hζz ↦ ?_⟩
    · obtain ⟨o, hoα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hozα
      have hoH := (hMem o hoα).mp hEx
      have h1 : o + 1 ≤ alphaStep α τ A q γ :=
        le_csSup (alphaStep_bddAbove α τ γ A q) ⟨o, hoα, rfl, hoH⟩
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr
        ((Order.succ_eq_add_one o ▸ Order.lt_succ o).trans_le h1)
    · obtain ⟨ζ, hζlt, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hζz
      have hExO : ∃ o < α,
          o.toZFSet ∈ StrictHullA τ (A ∩ {z | z ∈ jensen τ}) (ordSeg γ ∪ ordListSet q) ∧
          ζ < o + 1 := by
        by_contra hNo; push Not at hNo
        exact hζlt.not_ge (csSup_le' fun μ ⟨o, hoα, hμ, hoH⟩ ↦ hμ ▸ hNo o hoα hoH)
      obtain ⟨o, hoα, hoH, hζo1⟩ := hExO
      have hζle : ζ ≤ o := Order.le_of_lt_succ (Order.succ_eq_add_one o ▸ hζo1)
      exact ⟨o.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hoα,
        hζle.eq_or_lt.imp (congrArg Ordinal.toZFSet) Ordinal.toZFSet_mem_toZFSet_iff.mpr,
        (hMem o hoα).mpr hoH⟩

private def IsStagePair (ν F S R : ZFSet.{u}) : Prop :=
  IsSOrdSeq ν F ∧ ∃ p ∈ F, ∃ a b, p = pair a b ∧ a = ν ∧ b = pair S R

private noncomputable def alphaIterFinSeq (α τ' : Ordinal.{u}) (ALam : Set ZFSet.{u})
    (q : List Ordinal.{u}) (η₁ : Ordinal.{u}) : ℕ → ZFSet.{u}
  | 0 => {pair (natZF.{u} 0) η₁.toZFSet}
  | k + 1 => insert (pair (natZF.{u} (k + 1)) (alphaIter α τ' ALam q η₁ (k + 1)).toZFSet)
      (alphaIterFinSeq α τ' ALam q η₁ k)

/-- **$\Sigma_1$-Definability of `alphaClosure`**: inside a limit level `⟨jensen τLam, ALam⟩`
with `IsAmenable τLam ALam` and `H ≺_{Σ₁} ⟨jensen τLam, ALam⟩`, if `α ≤ τ' < τLam`,
`α.toZFSet, (ω * τ').toZFSet, η₁.toZFSet, ordListToTuple q ∈ H`, and
`alphaClosure α τ' ALam q η₁ < α`, then `(alphaClosure α τ' ALam q η₁).toZFSet ∈ H`. -/
theorem alphaClosure_mem_isSigma1SubA {α τ' τLam η₁ : Ordinal.{u}} {ALam H : Set ZFSet.{u}}
    {q : List Ordinal.{u}}
    (hM : IsMultIndec α) (hτLim : IsSuccLimit τLam) (hAm : IsAmenable τLam ALam)
    (hH : IsSigma1SubA τLam ALam H) (hJ1 : ∀ w ∈ jensen (1 : Ordinal.{u}), w ∈ H)
    (hτ'Pos : 0 < τ') (hατ' : α ≤ τ') (hτ'Lt : τ' < τLam)
    (hq : ∀ o ∈ q, o < Ordinal.omega0 * τ') (hη₁α : η₁ < α)
    (hClosLt : alphaClosure α τ' ALam q η₁ < α)
    (hαH : α.toZFSet ∈ H) (hνH : (Ordinal.omega0 * τ').toZFSet ∈ H)
    (hη₁H : η₁.toZFSet ∈ H) (hqH : ordListToTuple q ∈ H) :
    (alphaClosure α τ' ALam q η₁).toZFSet ∈ H := by
  have hτLamPos : 0 < τLam := hτLim.bot_lt
  have hrcLam := isRudClosedSet_jensen_of_pos hτLamPos
  have hαPos : 0 < α := Ordinal.omega0_pos.trans hM.1
  have hrcα := isRudClosedSet_jensen_of_pos hαPos
  have h1ltLam : 1 < τLam := (Order.one_le_iff_pos.mpr hτ'Pos).trans_lt hτ'Lt
  have hωH : Ordinal.omega0.toZFSet ∈ H := omega0_mem_of_isSigma1SubA h1ltLam hH
  have hIterLt : ∀ m : ℕ, alphaIter α τ' ALam q η₁ m < α := fun m ↦
    (le_ciSup Ordinal.bddAbove_of_small m).trans_lt hClosLt
  set u₀ := jensen τ'
  have hu₀Lam : u₀ ∈ jensen τLam := by
    change jensen τ' ∈ jensen τLam; rw [← sStage_omega0_mul τ']
    exact (sStage_sOrder_mem_jensen (mul_lt_mul_of_pos_left hτ'Lt Ordinal.omega0_pos)).1
  set a₀ := u₀.sep (· ∈ ALam)
  have ha₀Lam : a₀ ∈ jensen τLam := hAm.2 u₀ hu₀Lam
  rw [jensen_of_isSuccLimit hτLim, mem_iUnion] at ha₀Lam
  obtain ⟨⟨σ₁, hσ₁Lam⟩, ha₀σ₁⟩ := ha₀Lam
  set σ' := max (τ' + 1) σ₁
  have hσ'Lam : σ' < τLam := max_lt (Order.succ_eq_add_one τ' ▸ hτLim.succ_lt hτ'Lt) hσ₁Lam
  have hτ'σ' : τ' < σ' := (Order.succ_eq_add_one τ' ▸ Order.lt_succ τ').trans_le (le_max_left _ _)
  have hσ'Pos : 0 < σ' := hτ'Pos.trans hτ'σ'
  have ha₀σ' : a₀ ∈ jensen σ' := jensen_subset_of_le (le_max_right _ _) ha₀σ₁
  have hσ'1Lam : σ' + 1 < τLam := Order.succ_eq_add_one σ' ▸ hτLim.succ_lt hσ'Lam
  have hrcσ'1 := isRudClosedSet_jensen_of_pos (pos_add_one σ')
  let finSeq := alphaIterFinSeq α τ' ALam q η₁
  have hFinSeqMem : ∀ k j : ℕ, j ≤ k →
      pair (natZF.{u} j) (alphaIter α τ' ALam q η₁ j).toZFSet ∈ finSeq k := by
    intro k; induction k with
    | zero =>
      intro j hj; rw [Nat.le_zero.mp hj]; exact mem_singleton.mpr rfl
    | succ k ih =>
      intro j hj
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · exact mem_insert_iff.mpr (Or.inl rfl)
      · exact mem_insert_of_mem _ (ih j (Nat.le_of_lt_succ hlt))
  have hFinSeqFunc : ∀ k j : ℕ, ∀ x : ZFSet.{u},
      pair (natZF.{u} j) x ∈ finSeq k → x = (alphaIter α τ' ALam q η₁ j).toZFSet := by
    intro k; induction k with
    | zero =>
      intro j x hx
      obtain ⟨h1, h2⟩ := pair_inj.mp (mem_singleton.mp hx)
      have hj0 : j = 0 := natZF_injective h1
      subst hj0; exact h2
    | succ k ih =>
      intro j x hx
      rcases mem_insert_iff.mp hx with hEq | hmem
      · obtain ⟨h1, h2⟩ := pair_inj.mp hEq
        have hj : j = k + 1 := natZF_injective h1
        subst hj; exact h2
      · exact ih j x hmem
  have hFinSeqJ : ∀ k : ℕ, finSeq k ∈ jensen σ' := fun k ↦ by
    have hInα : ∀ k : ℕ, finSeq k ∈ jensen α := by
      intro k; induction k with
      | zero =>
        exact hrcα.singleton_mem (hrcα.pair_mem (natZF_mem_jensen hαPos 0)
          (toZFSet_mem_jensen_iff.mpr (hM.omega0_mul_eq.symm ▸ hη₁α)))
      | succ k ih =>
        exact hrcα.insert_mem (hrcα.pair_mem (natZF_mem_jensen hαPos (k + 1))
          (toZFSet_mem_jensen_iff.mpr (hM.omega0_mul_eq.symm ▸ hIterLt (k + 1)))) ih
    exact jensen_subset_of_le (hατ'.trans hτ'σ'.le) (hInα k)
  -- `IsD0` predicate for a complete `ℕ`-iteration sequence `seq` with supremum `y`.
  -- Vars: 0=seq, 1=u, 2=a, 3=M, 4=αz, 5=qTup, 6=η₁z, 7=ωz, 8..13=n0..n5, 14=y.
  have hD0Seq : IsD0 15 (fun xs : Fin 15 → ZFSet.{u} ↦
      pair (xs 8) (xs 6) ∈ xs 0 ∧
      (∀ m ∈ xs 7, ∀ x₁ ∈ xs 4, ∀ x₂ ∈ xs 4,
        pair m x₁ ∈ xs 0 → pair m x₂ ∈ xs 0 → x₁ = x₂) ∧
      (∀ m ∈ xs 7, ∃ g₁ ∈ xs 4, ∃ g₂ ∈ xs 4,
        pair m g₁ ∈ xs 0 ∧ (∃ m1 ∈ xs 7, m1 = insert m m ∧ pair m1 g₂ ∈ xs 0) ∧
        AlphaStepRelRaw (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) g₁ g₂
          (xs 8) (xs 9) (xs 10) (xs 11) (xs 12) (xs 13)) ∧
      xs 14 ∈ xs 4 ∧ (xs 14).IsOrdinal ∧
      (∀ m ∈ xs 7, ∀ g ∈ xs 4, pair m g ∈ xs 0 → g = xs 14 ∨ g ∈ xs 14) ∧
      (∀ ζ ∈ xs 14, ∃ m ∈ xs 7, ∃ g ∈ xs 4, pair m g ∈ xs 0 ∧ ζ ∈ g)) :=
    ((isD0_pair_mem.relabel ![8, 6, 0]).and <|
      (IsD0.bdAll 7 <| IsD0.bdAll 5 <| IsD0.bdAll 6 <|
        (isD0_pair_mem.relabel ![2, 1, 3]).imp <|
          (isD0_pair_mem.relabel ![2, 0, 3]).imp (IsD0.of_eq 1 0)).and <|
      (IsD0.bdAll 7 <| IsD0.bdEx 5 <| IsD0.bdEx 6 <|
        (isD0_pair_mem.relabel ![2, 1, 3]).and <|
        (IsD0.bdEx 10 <| (isD0_eq_insert.relabel ![0, 3, 3]).and
          (isD0_pair_mem.relabel ![0, 1, 4])).and <|
        isD0_alphaStepRelRaw.relabel ![4, 5, 6, 7, 8, 1, 0, 11, 12, 13, 14, 15, 16]).and <|
      (IsD0.of_mem 14 4).and <|
      (isD0_isOrdinal.relabel ![14]).and <|
      (IsD0.bdAll 7 <| IsD0.bdAll 5 <|
        (isD0_pair_mem.relabel ![1, 0, 2]).imp ((IsD0.of_eq 0 16).or (IsD0.of_mem 0 16))).and <|
      (IsD0.bdAll 14 <| IsD0.bdEx 8 <| IsD0.bdEx 6 <|
        (isD0_pair_mem.relabel ![1, 0, 3]).and (IsD0.of_mem 2 0))).congr fun _ ↦ Iff.rfl
  -- Build `seq₀ ∈ jensen (σ' + 1)` via `IsD0` separation on `ω.toZFSet × α.toZFSet`.
  -- Vars: 0=p, 1=u, 2=a, 3=M, 4=αz, 5=qTup, 6=η₁z, 7=ωz, 8..13=n0..n5.
  have hD0SeqMem : IsD0 14 (fun xs : Fin 14 → ZFSet.{u} ↦
      ∃ m ∈ xs 7, ∃ δ ∈ xs 4, xs 0 = pair m δ ∧
        ∃ f ∈ xs 3, pair (xs 8) (xs 6) ∈ f ∧ pair m δ ∈ f ∧
          (∀ j ∈ xs 7, ∀ x₁ ∈ xs 4, ∀ x₂ ∈ xs 4,
            pair j x₁ ∈ f → pair j x₂ ∈ f → x₁ = x₂) ∧
          (∀ j ∈ m, ∃ g₁ ∈ xs 4, ∃ g₂ ∈ xs 4,
            pair j g₁ ∈ f ∧ (∃ j1 ∈ xs 7, j1 = insert j j ∧ pair j1 g₂ ∈ f) ∧
            AlphaStepRelRaw (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) g₁ g₂
              (xs 8) (xs 9) (xs 10) (xs 11) (xs 12) (xs 13))) :=
    (IsD0.bdEx 7 <| IsD0.bdEx 5 <|
      (isD0_eq_pair.relabel ![2, 1, 0]).and <|
      IsD0.bdEx 5 <|
        (isD0_pair_mem.relabel ![11, 9, 0]).and <|
        (isD0_pair_mem.relabel ![2, 1, 0]).and <|
        (IsD0.bdAll 10 <| IsD0.bdAll 8 <| IsD0.bdAll 9 <|
          (isD0_pair_mem.relabel ![2, 1, 3]).imp <|
            (isD0_pair_mem.relabel ![2, 0, 3]).imp (IsD0.of_eq 1 0)).and <|
        (IsD0.bdAll 2 <| IsD0.bdEx 8 <| IsD0.bdEx 9 <|
          (isD0_pair_mem.relabel ![2, 1, 3]).and <|
          (IsD0.bdEx 13 <| (isD0_eq_insert.relabel ![0, 3, 3]).and
            (isD0_pair_mem.relabel ![0, 1, 4])).and <|
          isD0_alphaStepRelRaw.relabel ![7, 8, 9, 10, 11, 1, 0, 14, 15, 16, 17, 18, 19])).congr
      fun _ ↦ Iff.rfl
  let seq₀ : ZFSet.{u} := (Ordinal.omega0.toZFSet.prod α.toZFSet).sep (fun p ↦
    ∃ m : ℕ, p = pair (natZF.{u} m) (alphaIter α τ' ALam q η₁ m).toZFSet)
  have hSeq₀Mem : seq₀ ∈ jensen (σ' + 1) := by
    have hMσ'1 : jensen σ' ∈ jensen (σ' + 1) := sStage_omega0_mul σ' ▸
      (sStage_sOrder_mem_jensen (mul_lt_mul_of_pos_left
        (Order.succ_eq_add_one σ' ▸ Order.lt_succ σ') Ordinal.omega0_pos)).1
    have hωσ'1 : Ordinal.omega0.toZFSet ∈ jensen (σ' + 1) :=
      toZFSet_mem_jensen_iff.mpr (by
        have h1 : 1 < σ' + 1 := Order.succ_eq_add_one σ' ▸
          (Order.one_le_iff_pos.mpr hσ'Pos).trans_lt (Order.lt_succ σ')
        simpa [mul_one] using mul_lt_mul_of_pos_left h1 Ordinal.omega0_pos)
    have hασ'1 : α.toZFSet ∈ jensen (σ' + 1) :=
      toZFSet_mem_jensen_iff.mpr
        ((hατ'.trans_lt (hτ'σ'.trans (Order.succ_eq_add_one σ' ▸ Order.lt_succ σ'))).trans_le
          (le_omega0_mul (σ' + 1)))
    have hσ'le1 : σ' ≤ σ' + 1 := Order.succ_eq_add_one σ' ▸ Order.le_succ σ'
    have hu₀σ'1 : u₀ ∈ jensen (σ' + 1) := by
      refine jensen_subset_of_le hσ'le1 ?_
      change jensen τ' ∈ jensen σ'; rw [← sStage_omega0_mul τ']
      exact (sStage_sOrder_mem_jensen (mul_lt_mul_of_pos_left hτ'σ' Ordinal.omega0_pos)).1
    have hSep := hrcσ'1 hD0SeqMem.isRudimentary_sep
      ![Ordinal.omega0.toZFSet.prod α.toZFSet, u₀, a₀, jensen σ', α.toZFSet, ordListToTuple q,
        η₁.toZFSet, Ordinal.omega0.toZFSet, natZF.{u} 0, natZF.{u} 1, natZF.{u} 2,
        natZF.{u} 3, natZF.{u} 4, natZF.{u} 5]
      (fun i ↦ match i with
        | 0 => hrcσ'1.prod_mem hωσ'1 hασ'1
        | 1 => hu₀σ'1
        | 2 => jensen_subset_of_le hσ'le1 ha₀σ'
        | 3 => hMσ'1
        | 4 => hασ'1
        | 5 => jensen_subset_of_le (hτ'σ'.le.trans hσ'le1)
            (ordListToTuple_mem_jensen hτ'Pos hq)
        | 6 => toZFSet_mem_jensen_iff.mpr
            (hη₁α.trans ((hατ'.trans_lt (hτ'σ'.trans (Order.succ_eq_add_one σ' ▸
              Order.lt_succ σ'))).trans_le (le_omega0_mul (σ' + 1))))
        | 7 => hωσ'1
        | 8 => natZF_mem_jensen (pos_add_one σ') 0
        | 9 => natZF_mem_jensen (pos_add_one σ') 1
        | 10 => natZF_mem_jensen (pos_add_one σ') 2
        | 11 => natZF_mem_jensen (pos_add_one σ') 3
        | 12 => natZF_mem_jensen (pos_add_one σ') 4
        | 13 => natZF_mem_jensen (pos_add_one σ') 5)
    have hSeqEq : seq₀ = (Ordinal.omega0.toZFSet.prod α.toZFSet).sep (fun p ↦
        ∃ m ∈ Ordinal.omega0.toZFSet, ∃ δ ∈ α.toZFSet, p = pair m δ ∧
          ∃ f ∈ jensen σ', pair (natZF.{u} 0) η₁.toZFSet ∈ f ∧ pair m δ ∈ f ∧
            (∀ j ∈ Ordinal.omega0.toZFSet, ∀ x₁ ∈ α.toZFSet, ∀ x₂ ∈ α.toZFSet,
              pair j x₁ ∈ f → pair j x₂ ∈ f → x₁ = x₂) ∧
            (∀ j ∈ m, ∃ g₁ ∈ α.toZFSet, ∃ g₂ ∈ α.toZFSet,
              pair j g₁ ∈ f ∧
              (∃ j1 ∈ Ordinal.omega0.toZFSet, j1 = insert j j ∧ pair j1 g₂ ∈ f) ∧
              IsAlphaStepRel u₀ a₀ (jensen σ') α.toZFSet (ordListToTuple q) g₁ g₂)) := by
      ext p; simp only [seq₀, mem_sep]
      refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
      · rintro ⟨m, rfl⟩
        refine ⟨natZF.{u} m, natZF_mem_omega0 m,
          (alphaIter α τ' ALam q η₁ m).toZFSet,
          Ordinal.toZFSet_mem_toZFSet_iff.mpr (hIterLt m), rfl,
          finSeq m, hFinSeqJ m, hFinSeqMem m 0 (Nat.zero_le m), hFinSeqMem m m le_rfl,
          fun j hj x₁ _ x₂ _ h1 h2 ↦ ?_, fun j hj ↦ ?_⟩
        · obtain ⟨jo, hjo, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hj
          obtain ⟨jn, rfl⟩ := Ordinal.lt_omega0.mp hjo
          rw [← natZF_def] at h1 h2
          exact (hFinSeqFunc m jn x₁ h1).trans (hFinSeqFunc m jn x₂ h2).symm
        · rw [natZF_def] at hj
          obtain ⟨jo, hjo, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hj
          obtain ⟨jn, rfl⟩ := Ordinal.lt_omega0.mp (hjo.trans (Ordinal.natCast_lt_omega0 m))
          have hjm : jn < m := Nat.cast_lt.mp hjo
          refine ⟨(alphaIter α τ' ALam q η₁ jn).toZFSet,
            Ordinal.toZFSet_mem_toZFSet_iff.mpr (hIterLt jn),
            (alphaIter α τ' ALam q η₁ (jn + 1)).toZFSet,
            Ordinal.toZFSet_mem_toZFSet_iff.mpr (hIterLt (jn + 1)),
            natZF_def jn ▸ hFinSeqMem m jn hjm.le,
            ⟨natZF.{u} (jn + 1), natZF_mem_omega0 (jn + 1),
              by rw [← natZF_def jn, natZF_succ], hFinSeqMem m (jn + 1) hjm⟩,
            (isAlphaStepRel_iff hM hτ'Pos hτ'σ' ha₀σ' hατ' (hIterLt jn) hq).mpr rfl⟩
      · rintro ⟨mz, hmz, δz, hδz, rfl, f, _, hf0, hfm, hFunc, hStep⟩
        obtain ⟨mo, hmo, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hmz
        obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp hmo
        have hInd : ∀ j ≤ m, pair (natZF.{u} j) (alphaIter α τ' ALam q η₁ j).toZFSet ∈ f := by
          intro j; induction j with
          | zero => intro _; exact hf0
          | succ j ih =>
            intro hj1
            have hjm : j < m := Nat.lt_of_succ_le hj1
            have hjIn : (j : Ordinal.{u}).toZFSet ∈ (m : Ordinal.{u}).toZFSet :=
              Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr hjm)
            obtain ⟨g₁, hg₁, g₂, hg₂, hf₁, ⟨j1, _, hj1Eq, hf₂⟩, hRel⟩ := hStep _ hjIn
            have hEq1 : g₁ = (alphaIter α τ' ALam q η₁ j).toZFSet :=
              hFunc (natZF.{u} j) (natZF_mem_omega0 j)
                g₁ hg₁ _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hIterLt j))
                (natZF_def j ▸ hf₁) (ih hjm.le)
            subst hEq1
            obtain ⟨g₂o, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hg₂
            have hEq2 : g₂o = alphaIter α τ' ALam q η₁ (j + 1) :=
              (isAlphaStepRel_iff hM hτ'Pos hτ'σ' ha₀σ' hατ' (hIterLt j) hq).mp hRel
            subst hEq2
            have hj1' : j1 = natZF.{u} (j + 1) := by
              rw [hj1Eq, ← natZF_def j, natZF_succ]
            rwa [hj1'] at hf₂
        have hδEq : δz = (alphaIter α τ' ALam q η₁ m).toZFSet :=
          hFunc (natZF.{u} m) (natZF_mem_omega0 m)
            δz hδz _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hIterLt m))
            (natZF_def m ▸ hfm) (hInd m le_rfl)
        exact ⟨m, by rw [natZF_def m, hδEq]⟩
    rw [hSeqEq]
    convert hSep using 1
    ext p; simp only [mem_sep]
    refine and_congr_right fun _ ↦
      exists_congr fun m ↦ and_congr_right fun _ ↦
      exists_congr fun δ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦
      exists_congr fun f ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      forall_congr' fun j ↦ imp_congr_right fun _ ↦
      exists_congr fun g₁ ↦ and_congr_right fun _ ↦
      exists_congr fun g₂ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦
      isAlphaStepRel_iff_raw u₀ a₀ (jensen σ') α.toZFSet (ordListToTuple q) g₁ g₂
  -- Reflect `pair y z` into `H` via `hH.2` and project `y` with `fst_mem_of_pair_mem_subA`.
  -- Vars of `φBody` (22 vars):
  -- 0..10=params, 11=z, 12=y, 13=Fu, 14=u, 15=Ru, 16=a, 17=μ, 18=FM, 19=M, 20=RM, 21=seq.
  have hD0Body : IsD0 22 (fun xs : Fin 22 → ZFSet.{u} ↦
      IsStagePair (xs 1) (xs 13) (xs 14) (xs 15) ∧
      IsLimitOrd (xs 17) ∧ xs 1 ∈ xs 17 ∧
      IsStagePair (xs 17) (xs 18) (xs 19) (xs 20) ∧
      xs 16 ∈ xs 19 ∧
      (pair (xs 5) (xs 2) ∈ xs 21 ∧
        (∀ m ∈ xs 4, ∀ x₁ ∈ xs 0, ∀ x₂ ∈ xs 0,
          pair m x₁ ∈ xs 21 → pair m x₂ ∈ xs 21 → x₁ = x₂) ∧
        (∀ m ∈ xs 4, ∃ g₁ ∈ xs 0, ∃ g₂ ∈ xs 0,
          pair m g₁ ∈ xs 21 ∧ (∃ m1 ∈ xs 4, m1 = insert m m ∧ pair m1 g₂ ∈ xs 21) ∧
          AlphaStepRelRaw (xs 14) (xs 16) (xs 19) (xs 0) (xs 3) g₁ g₂
            (xs 5) (xs 6) (xs 7) (xs 8) (xs 9) (xs 10)) ∧
        xs 12 ∈ xs 0 ∧ (xs 12).IsOrdinal ∧
        (∀ m ∈ xs 4, ∀ g ∈ xs 0, pair m g ∈ xs 21 → g = xs 12 ∨ g ∈ xs 12) ∧
        (∀ ζ ∈ xs 12, ∃ m ∈ xs 4, ∃ g ∈ xs 0, pair m g ∈ xs 21 ∧ ζ ∈ g))) :=
    (isD0_isStagePair.relabel ![1, 13, 14, 15]).and <|
    (isD0_isLimitOrd.relabel ![17]).and <|
    (IsD0.of_mem 1 17).and <|
    (isD0_isStagePair.relabel ![17, 18, 19, 20]).and <|
    (IsD0.of_mem 16 19).and <|
    hD0Seq.relabel ![21, 14, 16, 19, 0, 3, 2, 4, 5, 6, 7, 8, 9, 10, 12]
  obtain ⟨φBody, hφBody⟩ := Delta0A.exists_delta0A_of_isD0 hD0Body
  let inner25 : Delta0A 25 :=
    (d0AEqPair.mapVars ![(11 : Fin 25), 13, 15]).and <|
    (d0AEqSepA.mapVars ![(17 : Fin 25), 19]).and <|
    (φBody.mapVars ![(0 : Fin 25), 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15,
      13, 16, 17, 18, 19, 20, 21, 22, 23, 24])
  let bZ (k : ℕ) : Fin (k + 16) := ⟨15, by omega⟩
  let φRef : Delta0A 12 :=
    Delta0A.bdEx ⟨11, by omega⟩ <| Delta0A.bdEx ⟨12, by omega⟩ <|
    Delta0A.bdEx ⟨11, by omega⟩ <| Delta0A.bdEx ⟨14, by omega⟩ <|
    Delta0A.bdEx (bZ 0) <| Delta0A.bdEx (bZ 1) <| Delta0A.bdEx (bZ 2) <|
    Delta0A.bdEx (bZ 3) <| Delta0A.bdEx (bZ 4) <| Delta0A.bdEx (bZ 5) <|
    Delta0A.bdEx (bZ 6) <| Delta0A.bdEx (bZ 7) <| Delta0A.bdEx (bZ 8) inner25
  let ps : Fin 11 → ZFSet.{u} :=
    ![α.toZFSet, (Ordinal.omega0 * τ').toZFSet, η₁.toZFSet, ordListToTuple q,
      Ordinal.omega0.toZFSet, natZF.{u} 0, natZF.{u} 1, natZF.{u} 2,
      natZF.{u} 3, natZF.{u} 4, natZF.{u} 5]
  have hpsH : ∀ i : Fin 11, ps i ∈ H := fun i ↦ by
    match i with
    | 0 => exact hαH | 1 => exact hνH | 2 => exact hη₁H | 3 => exact hqH | 4 => exact hωH
    | 5 => exact hJ1 _ (natZF_mem_jensen zero_lt_one 0)
    | 6 => exact hJ1 _ (natZF_mem_jensen zero_lt_one 1)
    | 7 => exact hJ1 _ (natZF_mem_jensen zero_lt_one 2)
    | 8 => exact hJ1 _ (natZF_mem_jensen zero_lt_one 3)
    | 9 => exact hJ1 _ (natZF_mem_jensen zero_lt_one 4)
    | 10 => exact hJ1 _ (natZF_mem_jensen zero_lt_one 5)
  have hφRefEval : ∀ w : ZFSet.{u}, φRef.Eval ALam (Fin.snoc ps w) ↔
      ∃ y z : ZFSet.{u}, w = pair y z ∧
        ∃ Fu ∈ z, ∃ u ∈ z, ∃ Ru ∈ z, ∃ a ∈ z, ∃ μ ∈ z,
        ∃ FM ∈ z, ∃ M ∈ z, ∃ RM ∈ z, ∃ seq ∈ z,
          a = u.sep (· ∈ ALam) ∧
          IsStagePair (Ordinal.omega0 * τ').toZFSet Fu u Ru ∧
          IsLimitOrd μ ∧ (Ordinal.omega0 * τ').toZFSet ∈ μ ∧
          IsStagePair μ FM M RM ∧ a ∈ M ∧
          pair (natZF.{u} 0) η₁.toZFSet ∈ seq ∧
          (∀ m ∈ Ordinal.omega0.toZFSet, ∀ x₁ ∈ α.toZFSet, ∀ x₂ ∈ α.toZFSet,
            pair m x₁ ∈ seq → pair m x₂ ∈ seq → x₁ = x₂) ∧
          (∀ m ∈ Ordinal.omega0.toZFSet, ∃ g₁ ∈ α.toZFSet, ∃ g₂ ∈ α.toZFSet,
            pair m g₁ ∈ seq ∧
            (∃ m1 ∈ Ordinal.omega0.toZFSet, m1 = insert m m ∧ pair m1 g₂ ∈ seq) ∧
            IsAlphaStepRel u a M α.toZFSet (ordListToTuple q) g₁ g₂) ∧
          y ∈ α.toZFSet ∧ y.IsOrdinal ∧
          (∀ m ∈ Ordinal.omega0.toZFSet, ∀ g ∈ α.toZFSet, pair m g ∈ seq → g = y ∨ g ∈ y) ∧
          (∀ ζ ∈ y, ∃ m ∈ Ordinal.omega0.toZFSet, ∃ g ∈ α.toZFSet, pair m g ∈ seq ∧ ζ ∈ g) := by
    intro w
    simp only [φRef, inner25, bZ, Delta0A.eval_bdEx, Delta0A.eval_and, Delta0A.mapVars_eval]
    have hEnvEq : ∀ w₁ y w₂ z Fu u Ru a μ FM M RM seq : ZFSet.{u},
        let env : Fin 25 → ZFSet.{u} :=
          Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
            (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps w)
              w₁) y) w₂) z) Fu) u) Ru) a) μ) FM) M) RM) seq
        (d0AEqPair.Eval ALam (env ∘ ![(11 : Fin 25), 13, 15]) ∧
          d0AEqSepA.Eval ALam (env ∘ ![(17 : Fin 25), 19]) ∧
          φBody.Eval ALam (env ∘ ![(0 : Fin 25), 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15,
            13, 16, 17, 18, 19, 20, 21, 22, 23, 24])) ↔
        (w = pair y z ∧ a = u.sep (· ∈ ALam) ∧
          IsStagePair (Ordinal.omega0 * τ').toZFSet Fu u Ru ∧
          IsLimitOrd μ ∧ (Ordinal.omega0 * τ').toZFSet ∈ μ ∧
          IsStagePair μ FM M RM ∧ a ∈ M ∧
          pair (natZF.{u} 0) η₁.toZFSet ∈ seq ∧
          (∀ m ∈ Ordinal.omega0.toZFSet, ∀ x₁ ∈ α.toZFSet, ∀ x₂ ∈ α.toZFSet,
            pair m x₁ ∈ seq → pair m x₂ ∈ seq → x₁ = x₂) ∧
          (∀ m ∈ Ordinal.omega0.toZFSet, ∃ g₁ ∈ α.toZFSet, ∃ g₂ ∈ α.toZFSet,
            pair m g₁ ∈ seq ∧
            (∃ m1 ∈ Ordinal.omega0.toZFSet, m1 = insert m m ∧ pair m1 g₂ ∈ seq) ∧
            IsAlphaStepRel u a M α.toZFSet (ordListToTuple q) g₁ g₂) ∧
          y ∈ α.toZFSet ∧ y.IsOrdinal ∧
          (∀ m ∈ Ordinal.omega0.toZFSet, ∀ g ∈ α.toZFSet, pair m g ∈ seq → g = y ∨ g ∈ y) ∧
          (∀ ζ ∈ y, ∃ m ∈ Ordinal.omega0.toZFSet, ∃ g ∈ α.toZFSet, pair m g ∈ seq ∧ ζ ∈ g)) := by
      intro w₁ y w₂ z Fu u Ru a μ FM M RM seq
      let env : Fin 25 → ZFSet.{u} :=
        Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps w)
            w₁) y) w₂) z) Fu) u) Ru) a) μ) FM) M) RM) seq
      have h1 : env ∘ ![(11 : Fin 25), 13, 15] = ![w, y, z] :=
        funext fun r ↦ by match r with | 0 | 1 | 2 => rfl
      have h2 : env ∘ ![(17 : Fin 25), 19] = ![u, a] :=
        funext fun r ↦ by match r with | 0 | 1 => rfl
      have h3 : env ∘ ![(0 : Fin 25), 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15,
            13, 16, 17, 18, 19, 20, 21, 22, 23, 24] =
          ![α.toZFSet, (Ordinal.omega0 * τ').toZFSet, η₁.toZFSet, ordListToTuple q,
            Ordinal.omega0.toZFSet, natZF.{u} 0, natZF.{u} 1, natZF.{u} 2, natZF.{u} 3,
            natZF.{u} 4, natZF.{u} 5, z, y, Fu, u, Ru, a, μ, FM, M, RM, seq] :=
        funext fun r ↦ by
          match r with
          | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩
          | ⟨8, _⟩ | ⟨9, _⟩ | ⟨10, _⟩ | ⟨11, _⟩ | ⟨12, _⟩ | ⟨13, _⟩ | ⟨14, _⟩ | ⟨15, _⟩
          | ⟨16, _⟩ | ⟨17, _⟩ | ⟨18, _⟩ | ⟨19, _⟩ | ⟨20, _⟩ | ⟨21, _⟩ => rfl
          | ⟨_ + 22, h⟩ => omega
      dsimp only
      rw [h1, eval_d0A_eq_pair, h2, eval_d0A_eq_sepA, h3, hφBody]
      refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
        and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
        and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
        and_congr_right fun _ ↦ and_congr_left fun _ ↦
        forall_congr' fun m ↦ imp_congr_right fun _ ↦
        exists_congr fun g₁ ↦ and_congr_right fun _ ↦
        exists_congr fun g₂ ↦ and_congr_right fun _ ↦
        and_congr_right fun _ ↦ and_congr_right fun _ ↦
        (isAlphaStepRel_iff_raw u a M α.toZFSet (ordListToTuple q) g₁ g₂).symm
    constructor
    · rintro ⟨w₁, _, y, _, w₂, _, z, _, Fu, hFu, u, hu, Ru, hRu, a, ha, μ, hμ,
        FM, hFM, M, hM', RM, hRM, seq, hseq, hEv⟩
      obtain ⟨hPair, hRest⟩ := (hEnvEq w₁ y w₂ z Fu u Ru a μ FM M RM seq).mp hEv
      exact ⟨y, z, hPair, Fu, hFu, u, hu, Ru, hRu, a, ha, μ, hμ, FM, hFM, M, hM', RM, hRM,
        seq, hseq, hRest⟩
    · rintro ⟨y, z, rfl, Fu, hFu, u, hu, Ru, hRu, a, ha, μ, hμ,
        FM, hFM, M, hM', RM, hRM, seq, hseq, hRest⟩
      refine ⟨{y}, by change {y} ∈ pair y z; simp [pair], y,
        by change y ∈ ({y} : ZFSet.{u}); simp, {y, z},
        by change {y, z} ∈ pair y z; simp [pair], z,
        by change z ∈ ({y, z} : ZFSet.{u}); simp,
        Fu, hFu, u, hu, Ru, hRu, a, ha, μ, hμ, FM, hFM, M, hM', RM, hRM, seq, hseq,
        (hEnvEq {y} y {y, z} z Fu u Ru a μ FM M RM seq).mpr ⟨rfl, hRest⟩⟩
  have hExJ : ∃ w ∈ jensen τLam, φRef.Eval ALam (Fin.snoc ps w) := by
    have hωτ'Lt : Ordinal.omega0 * τ' < Ordinal.omega0 * τLam :=
      mul_lt_mul_of_pos_left hτ'Lt Ordinal.omega0_pos
    have hωσ'Lt : Ordinal.omega0 * σ' < Ordinal.omega0 * τLam :=
      mul_lt_mul_of_pos_left hσ'Lam Ordinal.omega0_pos
    let z₀ : ZFSet.{u} :=
      insert (sOrdSeq (Ordinal.omega0 * τ')) (insert u₀ (insert (sOrder (Ordinal.omega0 * τ'))
        (insert a₀ (insert (Ordinal.omega0 * σ').toZFSet (insert (sOrdSeq (Ordinal.omega0 * σ'))
          (insert (jensen σ') (insert (sOrder (Ordinal.omega0 * σ')) {seq₀})))))))
    have hz₀J : z₀ ∈ jensen τLam :=
      hrcLam.insert_mem (sOrdSeq_mem_jensen hωτ'Lt)
        (hrcLam.insert_mem hu₀Lam (hrcLam.insert_mem (sStage_sOrder_mem_jensen hωτ'Lt).2
          (hrcLam.insert_mem (jensen_subset_of_le hσ'Lam.le ha₀σ')
            (hrcLam.insert_mem (toZFSet_mem_jensen_iff.mpr hωσ'Lt)
              (hrcLam.insert_mem (sOrdSeq_mem_jensen hωσ'Lt)
                (hrcLam.insert_mem (sStage_omega0_mul σ' ▸ (sStage_sOrder_mem_jensen hωσ'Lt).1)
                  (hrcLam.insert_mem (sStage_sOrder_mem_jensen hωσ'Lt).2
                    (hrcLam.singleton_mem (jensen_subset_of_le hσ'1Lam.le hSeq₀Mem)))))))))
    have hy₀J : (alphaClosure α τ' ALam q η₁).toZFSet ∈ jensen τLam :=
      toZFSet_mem_jensen_iff.mpr
        ((hClosLt.trans (hατ'.trans_lt hτ'Lt)).trans_le (le_omega0_mul τLam))
    refine ⟨pair (alphaClosure α τ' ALam q η₁).toZFSet z₀, hrcLam.pair_mem hy₀J hz₀J,
      (hφRefEval _).mpr ⟨_, z₀, rfl,
        sOrdSeq (Ordinal.omega0 * τ'), by simp [z₀],
        u₀, by simp [z₀],
        sOrder (Ordinal.omega0 * τ'), by simp [z₀],
        a₀, by simp [z₀],
        (Ordinal.omega0 * σ').toZFSet, by simp [z₀],
        sOrdSeq (Ordinal.omega0 * σ'), by simp [z₀],
        jensen σ', by simp [z₀],
        sOrder (Ordinal.omega0 * σ'), by simp [z₀],
        seq₀, by simp [z₀],
        rfl,
        isStagePair_iff.mpr ⟨Ordinal.omega0 * τ', rfl, rfl, (sStage_omega0_mul τ').symm, rfl⟩,
        (isLimitOrd_iff_isSuccLimit _).mpr
          (Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 hσ'Pos),
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (mul_lt_mul_of_pos_left hτ'σ' Ordinal.omega0_pos),
        isStagePair_iff.mpr ⟨Ordinal.omega0 * σ', rfl, rfl, (sStage_omega0_mul σ').symm, rfl⟩,
        ha₀σ',
        mem_sep.mpr ⟨pair_mem_prod.mpr ⟨natZF_mem_omega0 0,
          Ordinal.toZFSet_mem_toZFSet_iff.mpr hη₁α⟩, 0, rfl⟩,
        ?_, ?_,
        Ordinal.toZFSet_mem_toZFSet_iff.mpr hClosLt, isOrdinal_toZFSet _, ?_, ?_⟩⟩
    · intro mz _ x₁ _ x₂ _ h1 h2
      obtain ⟨_, m₁, hEq₁⟩ := mem_sep.mp h1
      obtain ⟨_, m₂, hEq₂⟩ := mem_sep.mp h2
      obtain ⟨hm₁, rfl⟩ := pair_inj.mp hEq₁
      obtain ⟨hm₂, rfl⟩ := pair_inj.mp hEq₂
      rw [natZF_injective (hm₁.symm.trans hm₂)]
    · intro mz hmz
      obtain ⟨mo, hmo, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hmz
      obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp hmo
      refine ⟨(alphaIter α τ' ALam q η₁ m).toZFSet,
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (hIterLt m),
        (alphaIter α τ' ALam q η₁ (m + 1)).toZFSet,
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (hIterLt (m + 1)),
        mem_sep.mpr ⟨pair_mem_prod.mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr
            (Ordinal.natCast_lt_omega0 m), Ordinal.toZFSet_mem_toZFSet_iff.mpr (hIterLt m)⟩,
          m, by rw [natZF_def m]⟩,
        ⟨natZF.{u} (m + 1), natZF_mem_omega0 (m + 1),
          by rw [← natZF_def m, natZF_succ],
          mem_sep.mpr ⟨pair_mem_prod.mpr ⟨natZF_mem_omega0 (m + 1),
            Ordinal.toZFSet_mem_toZFSet_iff.mpr (hIterLt (m + 1))⟩, m + 1, rfl⟩⟩,
        (isAlphaStepRel_iff hM hτ'Pos hτ'σ' ha₀σ' hατ' (hIterLt m) hq).mpr rfl⟩
    · intro mz _ gz _ hmem
      obtain ⟨_, m, hEq⟩ := mem_sep.mp hmem
      obtain ⟨_, rfl⟩ := pair_inj.mp hEq
      exact (le_ciSup Ordinal.bddAbove_of_small m).eq_or_lt.imp
        (congrArg Ordinal.toZFSet) Ordinal.toZFSet_mem_toZFSet_iff.mpr
    · intro ζz hζz
      obtain ⟨ζ, hζlt, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hζz
      have hExM : ∃ m : ℕ, ζ < alphaIter α τ' ALam q η₁ m := by
        by_contra hNo; push Not at hNo
        exact hζlt.not_ge (ciSup_le' hNo)
      obtain ⟨m, hm⟩ := hExM
      exact ⟨natZF.{u} m, natZF_mem_omega0 m,
        (alphaIter α τ' ALam q η₁ m).toZFSet,
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (hIterLt m),
        mem_sep.mpr ⟨pair_mem_prod.mpr ⟨natZF_mem_omega0 m,
          Ordinal.toZFSet_mem_toZFSet_iff.mpr (hIterLt m)⟩, m, rfl⟩,
        Ordinal.toZFSet_mem_toZFSet_iff.mpr hm⟩
  obtain ⟨w, hwH, hwEv⟩ := hH.2 11 φRef ps hpsH hExJ
  obtain ⟨y, z, hwEq, Fu, _, u, _, Ru, _, a, _, μ, _, FM, _, M, _, RM, _, seq, _,
    haEq, hStU, hLimμ, hνμ, hStM, haM, hSeq0, hFunc, hStep, hyα, hyOrd, hUp, hSup⟩ :=
    (hφRefEval w).mp hwEv
  obtain ⟨ν₁, hν₁, _, huEq, _⟩ := isStagePair_iff.mp hStU
  have hν₁Eq : ν₁ = Ordinal.omega0 * τ' := (Ordinal.toZFSet_injective hν₁).symm
  subst hν₁Eq
  have huEq' : u = jensen τ' := huEq.trans (sStage_omega0_mul τ')
  subst huEq'
  subst haEq
  obtain ⟨μo, rfl⟩ : ∃ μo : Ordinal.{u}, μo.toZFSet = μ := ⟨μ.rank, hLimμ.1.toZFSet_rank_eq⟩
  obtain ⟨μ₁, hμ₁, _, hMEq, _⟩ := isStagePair_iff.mp hStM
  have hμ₁Eq : μ₁ = μo := (Ordinal.toZFSet_injective hμ₁).symm
  subst μ₁
  have hμLim : IsSuccLimit μo := (isLimitOrd_iff_isSuccLimit μo).mp hLimμ
  set σ'' := μo / Ordinal.omega0
  have hμEq : Ordinal.omega0 * σ'' = μo := omega0_mul_div_of_isSuccLimit hμLim
  have hMEq' : M = jensen σ'' := hMEq.trans (hμEq ▸ sStage_omega0_mul σ'')
  subst hMEq'
  have hτ'σ'' : τ' < σ'' := by
    have hlt := Ordinal.toZFSet_mem_toZFSet_iff.mp hνμ
    rw [← hμEq] at hlt
    by_contra hge
    exact hlt.not_ge (mul_le_mul_right (not_lt.mp hge) Ordinal.omega0)
  have hSeqEqIter : ∀ m : ℕ, pair (natZF.{u} m) (alphaIter α τ' ALam q η₁ m).toZFSet ∈ seq := by
    intro m; induction m with
    | zero => exact hSeq0
    | succ m ih =>
      obtain ⟨g₁, hg₁, g₂, hg₂, h1, ⟨m1, _, hm1Eq, h2⟩, hRel⟩ :=
        hStep (natZF.{u} m) (natZF_mem_omega0 m)
      have hg₁Eq : g₁ = (alphaIter α τ' ALam q η₁ m).toZFSet :=
        hFunc (natZF.{u} m) (natZF_mem_omega0 m) g₁ hg₁ _
          (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hIterLt m)) h1 ih
      subst hg₁Eq
      obtain ⟨g₂o, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hg₂
      have hg₂Eq : g₂o = alphaIter α τ' ALam q η₁ (m + 1) :=
        (isAlphaStepRel_iff hM hτ'Pos hτ'σ'' haM hατ' (hIterLt m) hq).mp hRel
      subst hg₂Eq
      rw [hm1Eq, ← natZF_succ] at h2
      exact h2
  obtain ⟨yo, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hyα
  have hyoEq : yo = alphaClosure α τ' ALam q η₁ := by
    refine le_antisymm ?_ ?_
    · by_contra hgt
      obtain ⟨mz, hmz, gz, hgz, hmem, hlt⟩ :=
        hSup _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_of_not_ge hgt))
      obtain ⟨mo, hmo, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hmz
      obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp hmo
      have hgzEq : gz = (alphaIter α τ' ALam q η₁ m).toZFSet :=
        hFunc (natZF.{u} m) (natZF_mem_omega0 m) gz hgz _
          (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hIterLt m))
          (natZF_def m ▸ hmem) (hSeqEqIter m)
      rw [hgzEq] at hlt
      exact (Ordinal.toZFSet_mem_toZFSet_iff.mp hlt).not_ge
        (le_ciSup Ordinal.bddAbove_of_small m)
    · refine ciSup_le' fun m ↦ ?_
      rcases hUp (natZF.{u} m) (natZF_mem_omega0 m) _
          (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hIterLt m)) (hSeqEqIter m) with hEq | hMem
      · exact (Ordinal.toZFSet_injective hEq).le
      · exact (Ordinal.toZFSet_mem_toZFSet_iff.mp hMem).le
  subst hyoEq
  exact fst_mem_of_pair_mem_subA hH (hwEq ▸ hwH)

end ZFSet
