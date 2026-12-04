module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Multiset.Count
public import Mathlib.Data.Multiset.Replicate
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Nilpotent.Defs

/-!
# Filtered `(φ, N)`-Modules, Weak Admissibility, and Regular Hodge-Tate Weights

Fontaine's filtered `(φ, N)`-modules, Colmez-Fontaine weak admissibility, crystalline
specialization, and the `ρ`-shifted bijection between regular algebraic cohomological weights and
strictly separated Hodge-Tate jump multisets.

## Main declarations

* `GaloisRepresentations.CrystallineHodgeTate.HodgeFiltration`: decreasing exhaustive separated
  `ℤ`-filtration with `jumpDim`, `tH`, `induce`, `hodgeTateMultiset`, and `shift`.
* `GaloisRepresentations.CrystallineHodgeTate.FontainePhiNModule`: filtered `(φ, N)`-module with
  `IsPhiNInvariant`, `IsWeaklyAdmissible`, `IsCrystallineModule`, and `twistBy`.
* `GaloisRepresentations.CrystallineHodgeTate.CohomologicalWeight`, `rhoShiftedHT`, and
  `cohomologicalWeightEquivStrictAnti`: dominant algebraic weights and regular Hodge-Tate jumps.
* `GaloisRepresentations.CrystallineHodgeTate.canonicalOrdinaryCrystalline`,
  `crystallineTateModule`, `ordinaryRankTwo`, `genericRankTwo`,
  `newton_below_hodge_not_weakly_admissible`, and `no_cohomologicalWeight_of_repeated_ht_two`.

Fontaine (1994, Asterisque 223), Colmez-Fontaine (2000, Invent. Math. 140), Chenevier-Harris
(2013, Cambridge J. Math. 1, Section 1.8), and Caraiani (2012, Duke Math. J. 161, Sections 1-2, 7),
-/

@[expose] public section

namespace GaloisRepresentations.CrystallineHodgeTate

/-! ### Section 1: Decreasing Exhaustive Separated Hodge Filtrations -/

/-- Decreasing, exhaustive, and separated `ℤ`-indexed subspace filtration on a finite-dimensional
`K`-vector space `V`, bounded below by `fil low = ⊤` and above by `fil high = ⊥`. -/
structure HodgeFiltration (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] where
  /-- The `ℤ`-indexed family of filtration subspaces `Fil^i V`. -/
  fil : ℤ → Submodule K V
  /-- Decreasing monotonicity: `i ≤ j` implies `fil j ≤ fil i`. -/
  antitone : Antitone fil
  /-- Lower bound index at or below which the filtration equals `⊤`. -/
  low : ℤ
  /-- Upper bound index at or above which the filtration equals `⊥`. -/
  high : ℤ
  /-- Ordering of the filtration support bounds `low ≤ high`. -/
  low_le_high : low ≤ high
  /-- Exhaustiveness at the lower bound: `fil low = ⊤`. -/
  fil_low_eq_top : fil low = ⊤
  /-- Separatedness at the upper bound: `fil high = ⊥`. -/
  fil_high_eq_bot : fil high = ⊥

private lemma finrank_submodule_congr {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {S₁ S₂ : Submodule K V} (h : S₁ = S₂) :
    Module.finrank K ↥S₁ = Module.finrank K ↥S₂ :=
  congrArg (fun S : Submodule K V ↦ Module.finrank K ↥S) h

namespace HodgeFiltration

section FiltrationAPI

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Extensionality for `HodgeFiltration` when the filtration map and bounds agree. -/
theorem ext {F₁ F₂ : HodgeFiltration K V} (hfil : F₁.fil = F₂.fil) (hlow : F₁.low = F₂.low)
    (hhigh : F₁.high = F₂.high) : F₁ = F₂ := by
  rcases F₁ with ⟨_, _, _, _, _, _, _⟩
  rcases F₂ with ⟨_, _, _, _, _, _, _⟩
  congr

/-- Below or at `F.low`, the filtration subspace is the full space `⊤`. -/
theorem fil_eq_top_of_le_low (F : HodgeFiltration K V) {i : ℤ} (hi : i ≤ F.low) :
    F.fil i = ⊤ :=
  eq_top_iff.mpr (F.fil_low_eq_top ▸ F.antitone hi)

/-- At or above `F.high`, the filtration subspace is the zero space `⊥`. -/
theorem fil_eq_bot_of_ge_high (F : HodgeFiltration K V) {i : ℤ} (hi : F.high ≤ i) :
    F.fil i = ⊥ :=
  eq_bot_iff.mpr (F.fil_high_eq_bot ▸ F.antitone hi)

/-- Graded jump dimension at integer weight `i`, equal to `dim_K Fil^i V - dim_K Fil^{i+1} V`. -/
noncomputable def jumpDim (F : HodgeFiltration K V) (i : ℤ) : ℕ :=
  Module.finrank K (F.fil i) - Module.finrank K (F.fil (i + 1))

/-- Exact dimension decomposition `dim Fil^i = dim Fil^{i+1} + jumpDim i` without truncation. -/
theorem finrank_fil_eq_add_jumpDim (F : HodgeFiltration K V) (i : ℤ) :
    Module.finrank K (F.fil i) = Module.finrank K (F.fil (i + 1)) + F.jumpDim i := by
  have hle := Submodule.finrank_mono (F.antitone (by omega : i ≤ i + 1))
  dsimp only [jumpDim]
  omega

/-- Strictly below `F.low`, all Hodge jumps vanish. -/
theorem jumpDim_eq_zero_of_lt_low (F : HodgeFiltration K V) {i : ℤ} (hi : i < F.low) :
    F.jumpDim i = 0 := by
  dsimp only [jumpDim]
  rw [finrank_submodule_congr ((F.fil_eq_top_of_le_low (i := i) (by omega)).trans
    (F.fil_eq_top_of_le_low (i := i + 1) (by omega)).symm), Nat.sub_self]

/-- At or above `F.high`, all Hodge jumps vanish. -/
theorem jumpDim_eq_zero_of_ge_high (F : HodgeFiltration K V) {i : ℤ} (hi : F.high ≤ i) :
    F.jumpDim i = 0 := by
  dsimp only [jumpDim]
  rw [finrank_submodule_congr ((F.fil_eq_bot_of_ge_high (i := i) hi).trans
    (F.fil_eq_bot_of_ge_high (i := i + 1) (by omega)).symm), Nat.sub_self]

private lemma mem_Ico_of_jumpDim_ne_zero (F : HodgeFiltration K V) {i : ℤ}
    (hi : F.jumpDim i ≠ 0) : i ∈ Finset.Ico F.low F.high :=
  Finset.mem_Ico.mpr ⟨by by_contra hlt
                         exact hi (F.jumpDim_eq_zero_of_lt_low (by omega)),
    by by_contra hge
       exact hi (F.jumpDim_eq_zero_of_ge_high (by omega))⟩

private lemma sum_jumpDim_Ico (F : HodgeFiltration K V) {a b : ℤ} (hab : a ≤ b) :
    (∑ i ∈ Finset.Ico a b, F.jumpDim i) + Module.finrank K (F.fil b) =
      Module.finrank K (F.fil a) := by
  obtain ⟨k, rfl⟩ := Int.le.dest hab
  induction k with
  | zero =>
    rw [show a + (0 : ℕ) = a by omega, Finset.Ico_self, Finset.sum_empty, zero_add]
  | succ m ih =>
    have heq : Finset.Ico a (a + ↑(m + 1)) = insert (a + (m : ℤ)) (Finset.Ico a (a + (m : ℤ))) :=
      Finset.ext fun x ↦ by
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
    have hnot : a + (m : ℤ) ∉ Finset.Ico a (a + (m : ℤ)) :=
      fun h ↦ lt_irrefl _ (Finset.mem_Ico.mp h).2
    have hstep := F.finrank_fil_eq_add_jumpDim (a + (m : ℤ))
    have hih := ih (by omega)
    rw [heq, Finset.sum_insert hnot, show a + ↑(m + 1) = a + (m : ℤ) + 1 by omega]
    omega

/-- Total rank conservation: summing `jumpDim` across `[F.low, F.high)` recovers `finrank K V`. -/
theorem sum_jumpDim_eq_finrank (F : HodgeFiltration K V) :
    ∑ i ∈ Finset.Ico F.low F.high, F.jumpDim i = Module.finrank K V := by
  have htel := F.sum_jumpDim_Ico F.low_le_high
  rw [finrank_submodule_congr F.fil_high_eq_bot, finrank_submodule_congr F.fil_low_eq_top,
    finrank_bot, add_zero, finrank_top] at htel
  exact htel

/-- The Hodge number (total Hodge polygon endpoint) `t_H(F) = ∑_{i ∈ [low, high)} i * jumpDim i`. -/
noncomputable def tH (F : HodgeFiltration K V) : ℤ :=
  ∑ i ∈ Finset.Ico F.low F.high, i * (F.jumpDim i : ℤ)

/-- Induced decreasing exhaustive separated Hodge filtration on a `K`-subspace `W ≤ V`, defined by
`Fil^i W = W.subtype ⁻¹' (Fil^i V)`. -/
def induce (F : HodgeFiltration K V) (W : Submodule K V) : HodgeFiltration K W where
  fil i := (F.fil i).comap W.subtype
  antitone _ _ hij := Submodule.comap_mono (F.antitone hij)
  low := F.low
  high := F.high
  low_le_high := F.low_le_high
  fil_low_eq_top := by simp only [F.fil_low_eq_top, Submodule.comap_top]
  fil_high_eq_bot := by rw [F.fil_high_eq_bot, Submodule.comap_bot, Submodule.ker_subtype]

@[scoped simp]
theorem induce_low (F : HodgeFiltration K V) (W : Submodule K V) :
    (F.induce W).low = F.low := rfl

@[scoped simp]
theorem induce_high (F : HodgeFiltration K V) (W : Submodule K V) :
    (F.induce W).high = F.high := rfl

@[scoped simp]
theorem mem_induce_fil (F : HodgeFiltration K V) (W : Submodule K V) (i : ℤ) (x : W) :
    x ∈ (F.induce W).fil i ↔ (x : V) ∈ F.fil i := Iff.rfl

private lemma induce_tH_congr (F : HodgeFiltration K V) {W₁ W₂ : Submodule K V} (h : W₁ = W₂) :
    (F.induce W₁).tH = (F.induce W₂).tH :=
  h ▸ rfl

private lemma finrank_induce_fil_eq_inf (F : HodgeFiltration K V) (W : Submodule K V) (i : ℤ) :
    Module.finrank K ↥((F.induce W).fil i) = Module.finrank K ↥(W ⊓ F.fil i) :=
  LinearEquiv.finrank_eq
    { toFun := fun x ↦ ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
      invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The Hodge number of the induced filtration on `⊥` is zero. -/
theorem tH_induce_zero (F : HodgeFiltration K V) :
    (F.induce (⊥ : Submodule K V)).tH = 0 := by
  have hjump (i : ℤ) : (F.induce (⊥ : Submodule K V)).jumpDim i = 0 := by
    dsimp only [jumpDim]
    rw [F.finrank_induce_fil_eq_inf, F.finrank_induce_fil_eq_inf,
      finrank_submodule_congr (bot_inf_eq (F.fil i)),
      finrank_submodule_congr (bot_inf_eq (F.fil (i + 1))), Nat.sub_self]
  simp only [tH, induce_low, induce_high, hjump, Nat.cast_zero, mul_zero, Finset.sum_const_zero]

private lemma jumpDim_induce_top (F : HodgeFiltration K V) (i : ℤ) :
    (F.induce (⊤ : Submodule K V)).jumpDim i = F.jumpDim i := by
  dsimp only [jumpDim]
  rw [F.finrank_induce_fil_eq_inf, F.finrank_induce_fil_eq_inf,
    finrank_submodule_congr (top_inf_eq (F.fil i)),
    finrank_submodule_congr (top_inf_eq (F.fil (i + 1)))]

/-- Inducing on the full subspace `⊤` preserves the Hodge number `tH`. -/
theorem tH_induce_top (F : HodgeFiltration K V) :
    (F.induce (⊤ : Submodule K V)).tH = F.tH := by
  simp only [tH, induce_low, induce_high, jumpDim_induce_top]

private lemma tH_induce_eq_low_mul_finrank (F : HodgeFiltration K V) {W : Submodule K V}
    (hlt : F.low < F.high) (hinf : W ⊓ F.fil (F.low + 1) = ⊥) :
    (F.induce W).tH = F.low * (Module.finrank K W : ℤ) := by
  dsimp only [tH]
  rw [induce_low, induce_high]
  have hcongr : ∑ i ∈ Finset.Ico F.low F.high, i * ((F.induce W).jumpDim i : ℤ) =
      ∑ i ∈ Finset.Ico F.low F.high,
        if i = F.low then F.low * (Module.finrank K W : ℤ) else 0 :=
    Finset.sum_congr rfl fun i hi ↦ by
      dsimp only [jumpDim]
      rw [F.finrank_induce_fil_eq_inf, F.finrank_induce_fil_eq_inf]
      split_ifs with heq
      · subst heq
        rw [F.fil_low_eq_top, finrank_submodule_congr (inf_top_eq W),
          finrank_submodule_congr hinf, finrank_bot, Nat.sub_zero]
      · have hge : F.low + 1 ≤ i := by
          have hmem := (Finset.mem_Ico.mp hi).1
          omega
        have hb1 : W ⊓ F.fil i = ⊥ :=
          eq_bot_iff.mpr (hinf ▸ inf_le_inf_left W (F.antitone (a := F.low + 1) (b := i) hge))
        have hb2 : W ⊓ F.fil (i + 1) = ⊥ :=
          eq_bot_iff.mpr (hinf ▸ inf_le_inf_left W
            (F.antitone (a := F.low + 1) (b := i + 1) (by omega)))
        rw [finrank_submodule_congr hb1, finrank_submodule_congr hb2, Nat.sub_self,
          Nat.cast_zero, mul_zero]
  rw [hcongr, Finset.sum_ite_eq' (Finset.Ico F.low F.high) F.low]
  simp only [Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩, ↓reduceIte]

/-- The Hodge-Tate weight multiset of `F`, containing each integer `i ∈ [F.low, F.high)` with
multiplicity `F.jumpDim i`. -/
noncomputable def hodgeTateMultiset (F : HodgeFiltration K V) : Multiset ℤ :=
  ∑ i ∈ Finset.Ico F.low F.high, Multiset.replicate (F.jumpDim i) i

/-- Every integer `m : ℤ` occurs in `F.hodgeTateMultiset` with multiplicity `F.jumpDim m`. -/
theorem count_hodgeTateMultiset (F : HodgeFiltration K V) (m : ℤ) :
    F.hodgeTateMultiset.count m = F.jumpDim m := by
  dsimp only [hodgeTateMultiset]
  rw [Multiset.count_sum']
  by_cases hm : m ∈ Finset.Ico F.low F.high
  · simp only [Multiset.count_replicate, Finset.sum_ite_eq' (Finset.Ico F.low F.high) m, hm,
      ↓reduceIte]
  · rw [show F.jumpDim m = 0 by
      by_contra hne
      exact hm (F.mem_Ico_of_jumpDim_ne_zero hne)]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Multiset.count_replicate]
    split_ifs with him
    · exact False.elim (hm (him ▸ hi))
    · rfl

/-- The cardinality of `F.hodgeTateMultiset` equals `Module.finrank K V`. -/
theorem card_hodgeTateMultiset (F : HodgeFiltration K V) :
    F.hodgeTateMultiset.card = Module.finrank K V := by
  dsimp only [hodgeTateMultiset]
  have hcard (s : Finset ℤ) :
      (∑ i ∈ s, Multiset.replicate (F.jumpDim i) i).card = ∑ i ∈ s, F.jumpDim i := by
    classical
    refine Finset.induction_on s (by simp only [Finset.sum_empty, Multiset.card_zero])
      fun a t hat ih ↦ ?_
    rw [Finset.sum_insert hat, Finset.sum_insert hat, Multiset.card_add, Multiset.card_replicate,
      ih]
  rw [hcard, F.sum_jumpDim_eq_finrank]

/-- The sum of all elements in `F.hodgeTateMultiset` equals the Hodge number `F.tH`. -/
theorem sum_hodgeTateMultiset (F : HodgeFiltration K V) :
    F.hodgeTateMultiset.sum = F.tH := by
  dsimp only [hodgeTateMultiset, tH]
  have hsum (s : Finset ℤ) :
      (∑ i ∈ s, Multiset.replicate (F.jumpDim i) i).sum = ∑ i ∈ s, i * (F.jumpDim i : ℤ) := by
    classical
    refine Finset.induction_on s (by simp only [Finset.sum_empty, Multiset.sum_zero])
      fun a t hat ih ↦ ?_
    rw [Finset.sum_insert hat, Finset.sum_insert hat, Multiset.sum_add, Multiset.sum_replicate,
      nsmul_eq_mul, ih]
    ring
  exact hsum (Finset.Ico F.low F.high)

/-- Tate shift of a `HodgeFiltration` by `m : ℤ`, setting `(F.shift m).fil i = F.fil (i - m)`. -/
def shift (F : HodgeFiltration K V) (m : ℤ) : HodgeFiltration K V where
  fil i := F.fil (i - m)
  antitone _ _ hij := F.antitone (by omega)
  low := F.low + m
  high := F.high + m
  low_le_high := add_le_add_left F.low_le_high m
  fil_low_eq_top := by rw [add_sub_cancel_right, F.fil_low_eq_top]
  fil_high_eq_bot := by rw [add_sub_cancel_right, F.fil_high_eq_bot]

@[scoped simp]
theorem shift_fil (F : HodgeFiltration K V) (m i : ℤ) :
    (F.shift m).fil i = F.fil (i - m) := rfl

@[scoped simp]
theorem shift_low (F : HodgeFiltration K V) (m : ℤ) :
    (F.shift m).low = F.low + m := rfl

@[scoped simp]
theorem shift_high (F : HodgeFiltration K V) (m : ℤ) :
    (F.shift m).high = F.high + m := rfl

private lemma jumpDim_shift (F : HodgeFiltration K V) (m i : ℤ) :
    (F.shift m).jumpDim i = F.jumpDim (i - m) := by
  dsimp only [jumpDim]
  rw [shift_fil, shift_fil, show i + 1 - m = i - m + 1 by omega]

/-- Shifting a filtration by `m` translates every element of `hodgeTateMultiset` by `+ m`. -/
theorem hodgeTateMultiset_shift (F : HodgeFiltration K V) (m : ℤ) :
    (F.shift m).hodgeTateMultiset = F.hodgeTateMultiset.map (· + m) := by
  ext k
  rw [(F.shift m).count_hodgeTateMultiset k, F.jumpDim_shift m k]
  conv_rhs => rw [show k = k - m + m by omega]
  rw [Multiset.count_map_eq_count' (· + m) F.hodgeTateMultiset (add_left_injective m) (k - m)]
  exact (F.count_hodgeTateMultiset (k - m)).symm

/-- Shifting a filtration by `m` shifts its Hodge number `tH` by `m * finrank K V`. -/
theorem tH_shift (F : HodgeFiltration K V) (m : ℤ) :
    (F.shift m).tH = F.tH + m * (Module.finrank K V : ℤ) := by
  rw [← (F.shift m).sum_hodgeTateMultiset, F.hodgeTateMultiset_shift m]
  have hsum : ∀ M : Multiset ℤ, (M.map (· + m)).sum = M.sum + m * (M.card : ℤ) := fun M ↦ by
    induction M using Multiset.induction_on with
    | empty => simp only [Multiset.map_zero, Multiset.sum_zero, Multiset.card_zero, Nat.cast_zero,
        mul_zero, add_zero]
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
        Nat.cast_one, ih]
      ring
  rw [hsum F.hodgeTateMultiset, F.sum_hodgeTateMultiset, F.card_hodgeTateMultiset]

private lemma tH_induce_shift (F : HodgeFiltration K V) (W : Submodule K V) (m : ℤ) :
    ((F.shift m).induce W).tH = (F.induce W).tH + m * (Module.finrank K W : ℤ) := by
  rw [show (F.shift m).induce W = (F.induce W).shift m from ext rfl rfl rfl,
    (F.induce W).tH_shift m]

end FiltrationAPI

end HodgeFiltration

/-- Ground producer for `HodgeFiltration`: the pure single-jump filtration on `V` concentrated at
weight `h : ℤ`, with `fil i = ⊤` for `i ≤ h` and `fil i = ⊥` for `h < i`. -/
def singleJumpFiltration (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (h : ℤ) : HodgeFiltration K V where
  fil i := if i ≤ h then ⊤ else ⊥
  antitone i j hij := by
    dsimp only
    by_cases hj : j ≤ h
    · simp only [le_trans hij hj, hj, ↓reduceIte, le_rfl]
    · simp only [hj, ↓reduceIte, bot_le]
  low := h
  high := h + 1
  low_le_high := by omega
  fil_low_eq_top := by simp only [le_refl, ↓reduceIte]
  fil_high_eq_bot := by simp only [show ¬ h + 1 ≤ h by omega, ↓reduceIte]

@[scoped simp]
theorem singleJumpFiltration_fil (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (h i : ℤ) :
    (singleJumpFiltration K V h).fil i = if i ≤ h then ⊤ else ⊥ := rfl

/-- The Hodge number of `singleJumpFiltration K V h` equals `h * finrank K V`. -/
theorem singleJumpFiltration_tH (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (h : ℤ) :
    (singleJumpFiltration K V h).tH = h * (Module.finrank K V : ℤ) := by
  have htH := (singleJumpFiltration K V h).tH_induce_eq_low_mul_finrank (W := ⊤)
    (show h < h + 1 by omega)
    ((top_inf_eq _).trans (singleJumpFiltration K V h).fil_high_eq_bot)
  rwa [(singleJumpFiltration K V h).tH_induce_top, finrank_top] at htH

/-! ### Section 2: Filtered `(φ, N)`-Modules, Weak Admissibility, and Tate Twists -/

/-- A Fontaine filtered `(φ, N)`-module over a field `K` on a finite-dimensional `K`-vector space
`V`, equipped with a Hodge filtration, a bijective Frobenius `phi`, a nilpotent monodromy operator
`monodromy` obeying `N ∘ φ = pScalar • (φ ∘ N)`, and an integer-valued Newton slope functional
`newtonSlope` additive across disjoint `(φ, N)`-stable subspaces. -/
structure FontainePhiNModule (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] where
  /-- Decreasing exhaustive separated Hodge filtration on `V`. -/
  hodge : HodgeFiltration K V
  /-- Bijective linear Frobenius automorphism `φ : V ≃ₗ[K] V`. -/
  phi : V ≃ₗ[K] V
  /-- Monodromy linear endomorphism `N : V →ₗ[K] V`. -/
  monodromy : V →ₗ[K] V
  /-- Nilpotency of the monodromy endomorphism `N`. -/
  monodromy_nilpotent : IsNilpotent monodromy
  /-- Nonzero scalar unit `p ∈ Kˣ` entering `N ∘ φ = p • (φ ∘ N)`. -/
  pScalar : Kˣ
  /-- Fontaine's commutation identity `N ∘ₗ φ = pScalar • (φ ∘ₗ N)`. -/
  monodromy_comp_phi :
    monodromy.comp phi.toLinearMap = (pScalar : K) • phi.toLinearMap.comp monodromy
  /-- Normalized integer-valued Newton slope functional `t_N` on `K`-subspaces of `V`. -/
  newtonSlope : Submodule K V → ℤ
  /-- Vanishing of the Newton slope on the zero subspace `⊥`. -/
  newtonSlope_bot : newtonSlope ⊥ = 0
  /-- Exact additivity of `newtonSlope` across disjoint `(φ, N)`-stable subspaces. -/
  newtonSlope_sup_of_disjoint :
    ∀ ⦃W₁ W₂ : Submodule K V⦄, Submodule.map phi.toLinearMap W₁ ≤ W₁ →
      Submodule.map monodromy W₁ ≤ W₁ → Submodule.map phi.toLinearMap W₂ ≤ W₂ →
      Submodule.map monodromy W₂ ≤ W₂ → Disjoint W₁ W₂ →
      newtonSlope (W₁ ⊔ W₂) = newtonSlope W₁ + newtonSlope W₂

private lemma finrank_sup_disjoint_int {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {W₁ W₂ : Submodule K V} (hdisj : Disjoint W₁ W₂) :
    (Module.finrank K ↥(W₁ ⊔ W₂) : ℤ) =
      (Module.finrank K W₁ : ℤ) + (Module.finrank K W₂ : ℤ) := by
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
  rw [finrank_submodule_congr (disjoint_iff.mp hdisj), finrank_bot, add_zero] at hdim
  exact_mod_cast hdim

namespace FontainePhiNModule

/-- Rescaling of a `K`-linear automorphism `e : V ≃ₗ[K] V` by a nonzero scalar unit `u : Kˣ`. -/
def scaleEquiv {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (u : Kˣ) (e : V ≃ₗ[K] V) : V ≃ₗ[K] V where
  toFun v := (u : K) • e v
  invFun v := ((u⁻¹ : Kˣ) : K) • e.symm v
  map_add' _ _ := by rw [map_add, smul_add]
  map_smul' _ _ := by rw [map_smul, RingHom.id_apply, smul_comm]
  left_inv _ := by simp only [map_smul, LinearEquiv.symm_apply_apply, smul_smul, Units.inv_mul,
      one_smul]
  right_inv _ := by simp only [map_smul, LinearEquiv.apply_symm_apply, smul_smul, Units.mul_inv,
      one_smul]

private lemma map_scaleEquiv_le_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (u : Kˣ) (e : V ≃ₗ[K] V) (W : Submodule K V) :
    Submodule.map (scaleEquiv u e).toLinearMap W ≤ W ↔
      Submodule.map e.toLinearMap W ≤ W :=
  ⟨fun h _ ⟨w, hw, hw'⟩ ↦ by
    have hs := W.smul_mem ((u⁻¹ : Kˣ) : K) (h (Submodule.mem_map_of_mem hw))
    change ((u⁻¹ : Kˣ) : K) • ((u : K) • e w) ∈ W at hs
    rw [smul_smul, Units.inv_mul, one_smul] at hs
    exact hw' ▸ hs,
    fun h _ ⟨_, hw, hw'⟩ ↦ hw' ▸ W.smul_mem (u : K) (h (Submodule.mem_map_of_mem hw))⟩

section ModuleAPI

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Subspace `W ≤ V` is `(φ, N)`-invariant if it is stable under `D.phi` and `D.monodromy`. -/
def IsPhiNInvariant (D : FontainePhiNModule K V) (W : Submodule K V) : Prop :=
  Submodule.map D.phi.toLinearMap W ≤ W ∧ Submodule.map D.monodromy W ≤ W

/-- Colmez-Fontaine weak admissibility: `t_H(V) = t_N(V)` and `t_H(W) ≤ t_N(W)` on every
`(φ, N)`-invariant subspace `W ≤ V`. -/
def IsWeaklyAdmissible (D : FontainePhiNModule K V) : Prop :=
  D.hodge.tH = D.newtonSlope ⊤ ∧
    ∀ W : Submodule K V, D.IsPhiNInvariant W → (D.hodge.induce W).tH ≤ D.newtonSlope W

/-- A filtered `(φ, N)`-module is crystalline if `D.monodromy = 0` and it is weakly admissible. -/
def IsCrystallineModule (D : FontainePhiNModule K V) : Prop :=
  D.monodromy = 0 ∧ D.IsWeaklyAdmissible

/-- Additivity of `newtonSlope` on complementary `(φ, N)`-invariant subspaces (`IsCompl W₁ W₂`). -/
theorem newtonSlope_top_eq_add_of_isCompl (D : FontainePhiNModule K V)
    {W₁ W₂ : Submodule K V} (h₁ : D.IsPhiNInvariant W₁) (h₂ : D.IsPhiNInvariant W₂)
    (hc : IsCompl W₁ W₂) :
    D.newtonSlope ⊤ = D.newtonSlope W₁ + D.newtonSlope W₂ :=
  hc.sup_eq_top ▸ D.newtonSlope_sup_of_disjoint h₁.1 h₁.2 h₂.1 h₂.2 hc.disjoint

/-- Tate twist `D.twistBy m` of a filtered `(φ, N)`-module by `m : ℤ`, shifting the Hodge
filtration via `fil i := D.hodge.fil (i - m)`, scaling `phi` by `pScalar ^ m`, and shifting
`newtonSlope W` by `m * finrank K W`. -/
noncomputable def twistBy (D : FontainePhiNModule K V) (m : ℤ) : FontainePhiNModule K V where
  hodge := D.hodge.shift m
  phi := scaleEquiv (D.pScalar ^ m) D.phi
  monodromy := D.monodromy
  monodromy_nilpotent := D.monodromy_nilpotent
  pScalar := D.pScalar
  monodromy_comp_phi := LinearMap.ext fun v ↦ by
    have hcomm : D.monodromy (D.phi v) = (D.pScalar : K) • D.phi (D.monodromy v) := by
      simpa only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe] using
        LinearMap.congr_fun D.monodromy_comp_phi v
    change D.monodromy (((D.pScalar ^ m : Kˣ) : K) • D.phi v) =
      (D.pScalar : K) • (((D.pScalar ^ m : Kˣ) : K) • D.phi (D.monodromy v))
    rw [map_smul, hcomm, smul_comm]
  newtonSlope W := D.newtonSlope W + m * (Module.finrank K W : ℤ)
  newtonSlope_bot := by rw [D.newtonSlope_bot, finrank_bot, Nat.cast_zero, mul_zero, add_zero]
  newtonSlope_sup_of_disjoint := by
    intro W₁ W₂ hφ₁ hN₁ hφ₂ hN₂ hdisj
    rw [D.newtonSlope_sup_of_disjoint ((map_scaleEquiv_le_iff _ _ W₁).mp hφ₁) hN₁
      ((map_scaleEquiv_le_iff _ _ W₂).mp hφ₂) hN₂ hdisj, finrank_sup_disjoint_int hdisj]
    ring

@[scoped simp]
theorem twistBy_hodge (D : FontainePhiNModule K V) (m : ℤ) :
    (D.twistBy m).hodge = D.hodge.shift m := by rw [twistBy]

@[scoped simp]
theorem twistBy_monodromy (D : FontainePhiNModule K V) (m : ℤ) :
    (D.twistBy m).monodromy = D.monodromy := by rw [twistBy]

@[scoped simp]
theorem twistBy_pScalar (D : FontainePhiNModule K V) (m : ℤ) :
    (D.twistBy m).pScalar = D.pScalar := by rw [twistBy]

/-- Tate twisting by `m` shifts every element of the Hodge-Tate multiset by `+ m`. -/
theorem twistBy_hodgeTateMultiset (D : FontainePhiNModule K V) (m : ℤ) :
    (D.twistBy m).hodge.hodgeTateMultiset = D.hodge.hodgeTateMultiset.map (· + m) := by
  rw [twistBy_hodge, D.hodge.hodgeTateMultiset_shift m]

/-- Tate twisting by `m` shifts the total Hodge number `tH` by `m * finrank K V`. -/
theorem twistBy_tH (D : FontainePhiNModule K V) (m : ℤ) :
    (D.twistBy m).hodge.tH = D.hodge.tH + m * (Module.finrank K V : ℤ) := by
  rw [twistBy_hodge, D.hodge.tH_shift m]

/-- Colmez-Fontaine weak admissibility is invariant under arbitrary Tate twists `twistBy m`. -/
theorem twistBy_isWeaklyAdmissible_iff (D : FontainePhiNModule K V) (m : ℤ) :
    (D.twistBy m).IsWeaklyAdmissible ↔ D.IsWeaklyAdmissible := by
  have hinv (W : Submodule K V) : (D.twistBy m).IsPhiNInvariant W ↔ D.IsPhiNInvariant W := by
    dsimp only [IsPhiNInvariant]
    rw [twistBy]
    exact and_congr_left' (map_scaleEquiv_le_iff _ _ W)
  have hslope (W : Submodule K V) :
      (D.twistBy m).newtonSlope W = D.newtonSlope W + m * (Module.finrank K W : ℤ) := by
    rw [twistBy]
  dsimp only [IsWeaklyAdmissible]
  rw [twistBy_hodge, D.hodge.tH_shift m, hslope, finrank_top]
  refine and_congr (add_left_inj _) (forall_congr' fun W ↦ imp_congr (hinv W) ?_)
  rw [D.hodge.tH_induce_shift W m, hslope]
  exact add_le_add_iff_right _

/-- Crystallinity (`monodromy = 0` and weak admissibility) is invariant under Tate twists. -/
theorem twistBy_isCrystallineModule_iff (D : FontainePhiNModule K V) (m : ℤ) :
    (D.twistBy m).IsCrystallineModule ↔ D.IsCrystallineModule := by
  dsimp only [IsCrystallineModule]
  rw [twistBy_monodromy, D.twistBy_isWeaklyAdmissible_iff m]

end ModuleAPI

end FontainePhiNModule

/-- Diagonal `K`-linear automorphism of `Fin n → K` scaling coordinate `i` by `u i : Kˣ`. -/
def diagUnitsEquiv (K : Type*) [Field K] {n : ℕ} (u : Fin n → Kˣ) :
    (Fin n → K) ≃ₗ[K] (Fin n → K) where
  toFun v i := ((u i : Kˣ) : K) * v i
  invFun v i := (((u i)⁻¹ : Kˣ) : K) * v i
  map_add' _ _ := funext fun _ ↦ by simp only [Pi.add_apply, mul_add]
  map_smul' _ _ := funext fun _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  left_inv _ := funext fun _ ↦ by simp only [← mul_assoc, Units.inv_mul, one_mul]
  right_inv _ := funext fun _ ↦ by simp only [← mul_assoc, Units.mul_inv, one_mul]

/-- Ground producer (a): the rank-one crystalline Tate module `K(h)` on `Fin 1 → K` with jump at
`h : ℤ`, Frobenius scaling by `pScalar ^ h`, and zero monodromy. -/
noncomputable def crystallineTateModule (K : Type*) [Field K] (pScalar : Kˣ) (h : ℤ) :
    FontainePhiNModule K (Fin 1 → K) where
  hodge := singleJumpFiltration K (Fin 1 → K) h
  phi := diagUnitsEquiv K (fun _ ↦ pScalar ^ h)
  monodromy := 0
  monodromy_nilpotent := IsNilpotent.zero
  pScalar := pScalar
  monodromy_comp_phi := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.zero_comp, LinearMap.comp_zero, LinearMap.zero_apply, smul_zero]
  newtonSlope W := h * (Module.finrank K W : ℤ)
  newtonSlope_bot := by rw [finrank_bot, Nat.cast_zero, mul_zero]
  newtonSlope_sup_of_disjoint := fun _ _ _ _ _ _ hdisj ↦ by
    rw [finrank_sup_disjoint_int hdisj, mul_add]

@[scoped simp]
theorem crystallineTateModule_monodromy (K : Type*) [Field K] (pScalar : Kˣ) (h : ℤ) :
    (crystallineTateModule K pScalar h).monodromy = 0 := by rw [crystallineTateModule]

/-- Every rank-one Tate module `crystallineTateModule K pScalar h` is crystalline with `tH = h`. -/
theorem crystallineTateModule_isCrystallineModule (K : Type*) [Field K] (pScalar : Kˣ) (h : ℤ) :
    (crystallineTateModule K pScalar h).hodge.tH = h ∧
      (crystallineTateModule K pScalar h).IsCrystallineModule := by
  let D := crystallineTateModule K pScalar h
  have htH : D.hodge.tH = h := by
    have hh : D.hodge = singleJumpFiltration K (Fin 1 → K) h := by
      dsimp only [D]
      rw [crystallineTateModule]
    rw [hh, singleJumpFiltration_tH, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      Nat.cast_one, mul_one]
  have htop_slope : D.newtonSlope ⊤ = h := by
    dsimp only [D]
    rw [crystallineTateModule]
    simp only [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Nat.cast_one,
      mul_one]
  refine ⟨htH, crystallineTateModule_monodromy K pScalar h, htH.trans htop_slope.symm, fun W _ ↦ ?_⟩
  by_cases hW : W = ⊥
  · rw [hW, D.hodge.tH_induce_zero, D.newtonSlope_bot]
  · have hWtop : W = ⊤ := Submodule.eq_top_of_finrank_eq (by
      have hne0 : Module.finrank K W ≠ 0 := fun h0 ↦ hW (Submodule.finrank_eq_zero.mp h0)
      have hle := Submodule.finrank_le W
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle ⊢
      omega)
    rw [hWtop, D.hodge.tH_induce_top, htH, htop_slope]

/-! ### Section 3: Regular Algebraic Cohomological Weights and the `ρ`-Shift Bijection -/

/-- Dominant algebraic highest weight tuple `λ_0 ≥ λ_1 ≥ … ≥ λ_{n-1}` in rank `n`, parameterizing
regular algebraic cohomological representations of `GL_n`. -/
structure CohomologicalWeight (n : ℕ) where
  /-- Decreasing integer tuple of highest weights `λ_0 ≥ λ_1 ≥ … ≥ λ_{n-1}`. -/
  highest : Fin n → ℤ
  /-- Dominance condition: `highest` is antitone on `Fin n`. -/
  antitone : Antitone highest

/-- Extensionality for `CohomologicalWeight n`. -/
theorem CohomologicalWeight.ext {n : ℕ} {w₁ w₂ : CohomologicalWeight n}
    (h : w₁.highest = w₂.highest) : w₁ = w₂ := by
  cases w₁
  cases w₂
  cases h
  rfl

/-- Ground producer for `CohomologicalWeight n`: the trivial weight `λ = (0, …, 0)`. -/
def trivialCohomologicalWeight (n : ℕ) : CohomologicalWeight n where
  highest _ := 0
  antitone _ _ _ := le_rfl

/-- Standard Chenevier-Harris and Caraiani `ρ`-shifted Hodge-Tate jump map
`h_i = λ_i + (n - 1 - i)` sending a dominant cohomological weight to a strictly decreasing tuple of
Hodge-Tate weights. -/
def rhoShiftedHT {n : ℕ} (w : CohomologicalWeight n) (i : Fin n) : ℤ :=
  w.highest i + ((n : ℤ) - 1 - (i : ℤ))

/-- Regularity forward direction: for every `w : CohomologicalWeight n`, `rhoShiftedHT w` is
strictly decreasing (`StrictAnti`). -/
theorem rhoShiftedHT_strictAnti {n : ℕ} (w : CohomologicalWeight n) :
    StrictAnti (rhoShiftedHT w) := fun i j hij ↦ by
  have hdom : w.highest j ≤ w.highest i := w.antitone (le_of_lt hij)
  have hij_int : ((i : ℕ) : ℤ) < ((j : ℕ) : ℤ) := by exact_mod_cast hij
  dsimp only [rhoShiftedHT]
  omega

/-- Injectivity of `rhoShiftedHT w`: all `n` Hodge-Tate weights are pairwise distinct. -/
theorem rhoShiftedHT_injective {n : ℕ} (w : CohomologicalWeight n) :
    Function.Injective (rhoShiftedHT w) :=
  (rhoShiftedHT_strictAnti w).injective

/-- Regularity cardinality theorem: `(Finset.univ.image (rhoShiftedHT w)).card = n`. -/
theorem card_image_rhoShiftedHT {n : ℕ} (w : CohomologicalWeight n) :
    (Finset.univ.image (rhoShiftedHT w)).card = n := by
  rw [Finset.card_image_of_injective _ (rhoShiftedHT_injective w), Finset.card_fin]

private lemma strictAnti_sub_ge {n : ℕ} {h : Fin n → ℤ} (hh : StrictAnti h) {i j : Fin n}
    (hij : i ≤ j) : ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) ≤ h i - h j := by
  have hgen (d : ℕ) : ∀ j' : Fin n, (j' : ℕ) = (i : ℕ) + d → (d : ℤ) ≤ h i - h j' :=
    Nat.rec (fun j' hj' ↦ by
      obtain rfl : j' = i := Fin.ext (by omega)
      omega)
      (fun k ih j' hj' ↦ by
        have hih := ih ⟨(i : ℕ) + k, by omega⟩ rfl
        have hstep : h j' < h ⟨(i : ℕ) + k, by omega⟩ :=
          hh (Fin.lt_def.mpr (show (i : ℕ) + k < j' by omega))
        omega) d
  have hij_nat : (i : ℕ) ≤ (j : ℕ) := hij
  have hres := hgen ((j : ℕ) - (i : ℕ)) j (by omega)
  omega

/-- Exact discrete-order characterization: an integer tuple `h : Fin n → ℤ` is strictly decreasing
if and only if subtracting the `ρ`-shift `(n - 1 - i)` produces an antitone (dominant) tuple. -/
theorem strictAnti_iff_antitone_unshifted {n : ℕ} (h : Fin n → ℤ) :
    StrictAnti h ↔ Antitone (fun i : Fin n ↦ h i - ((n : ℤ) - 1 - (i : ℤ))) :=
  ⟨fun hh _ _ hij ↦ by
    have hgap := strictAnti_sub_ge hh hij
    dsimp only
    omega,
    fun hant i j hij ↦ by
      have hle := hant (le_of_lt hij)
      have hij_int : ((i : ℕ) : ℤ) < ((j : ℕ) : ℤ) := by exact_mod_cast hij
      dsimp only at hle
      omega⟩

/-- Explicit equivalence between dominant algebraic cohomological weights `CohomologicalWeight n`
and strictly decreasing integer Hodge-Tate jump tuples `{h : Fin n → ℤ // StrictAnti h}` via
`rhoShiftedHT`. -/
def cohomologicalWeightEquivStrictAnti (n : ℕ) :
    CohomologicalWeight n ≃ {h : Fin n → ℤ // StrictAnti h} where
  toFun w := ⟨rhoShiftedHT w, rhoShiftedHT_strictAnti w⟩
  invFun h :=
    { highest := fun i ↦ h.1 i - ((n : ℤ) - 1 - (i : ℤ))
      antitone := (strictAnti_iff_antitone_unshifted h.1).mp h.2 }
  left_inv w :=
    CohomologicalWeight.ext (funext fun i ↦ add_sub_cancel_right (w.highest i) _)
  right_inv h := Subtype.ext (funext fun i ↦ sub_add_cancel (h.1 i) _)

private lemma sum_rho_shift_int (n : ℕ) :
    ∑ i : Fin n, ((n : ℤ) - 1 - (i : ℤ)) = ((n * (n - 1) / 2 : ℕ) : ℤ) := by
  induction n with
  | zero => simp only [Nat.zero_mul, Nat.zero_div, Nat.cast_zero, Finset.univ_eq_empty,
      Finset.sum_empty]
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    have hsucc : ∑ x : Fin m, (((m + 1 : ℕ) : ℤ) - 1 - ((x.succ : ℕ) : ℤ)) =
        ∑ x : Fin m, ((m : ℤ) - 1 - (x : ℤ)) :=
      Finset.sum_congr rfl fun x _ ↦ by
        rw [Fin.val_succ]
        omega
    rw [hsucc, ih]
    cases m with
    | zero =>
      simp only [Nat.zero_add, Nat.cast_zero, Fin.val_zero]
      omega
    | succ r =>
      obtain ⟨q, hq⟩ := Nat.even_mul_pred_self (r + 1)
      simp only [Nat.add_sub_cancel, Fin.val_zero, Nat.cast_zero] at hq ⊢
      have hmul : (r + 1 + 1) * (r + 1) = 2 * (r + 1) + (r + 1) * r := by ring
      omega

/-- Total infinitesimal slope formula: summing `rhoShiftedHT w` adds the Weyl shift
`n * (n - 1) / 2` to the sum of highest weights. -/
theorem sum_rhoShiftedHT {n : ℕ} (w : CohomologicalWeight n) :
    ∑ i : Fin n, rhoShiftedHT w i =
      (∑ i : Fin n, w.highest i) + ((n * (n - 1) / 2 : ℕ) : ℤ) := by
  dsimp only [rhoShiftedHT]
  rw [Finset.sum_add_distrib, sum_rho_shift_int]

/-- Conjugate self-dual Hodge-Tate symmetry: `w.highest i + w.highest (Fin.rev i) = c` holds for
all `i : Fin n` if and only if `rhoShiftedHT w i + rhoShiftedHT w (Fin.rev i) = c + (n - 1)` holds
for all `i : Fin n`. -/
theorem conjugateSelfDual_iff_rhoShiftedHT {n : ℕ} (w : CohomologicalWeight n) (c : ℤ) :
    (∀ i : Fin n, w.highest i + w.highest (Fin.rev i) = c) ↔
      (∀ i : Fin n, rhoShiftedHT w i + rhoShiftedHT w (Fin.rev i) = c + ((n : ℤ) - 1)) :=
  forall_congr' fun i ↦ by
    have hi := i.2
    dsimp only [rhoShiftedHT]
    rw [show ((Fin.rev i : ℕ) : ℤ) = (n : ℤ) - 1 - (i : ℕ) by
      rw [Fin.val_rev]
      omega]
    omega

/-! ### Section 4: Coordinate Filtrations, Canonical Ordinary Crystalline Modules, and Sharpness -/

/-- Coordinate `K`-subspace of `Fin n → K` supported inside `A : Finset (Fin n)`. -/
def coordSupportSubspace (K : Type*) [Field K] {n : ℕ} (A : Finset (Fin n)) :
    Submodule K (Fin n → K) where
  carrier := {v | ∀ i : Fin n, i ∉ A → v i = 0}
  add_mem' ha hb i hi := by rw [Pi.add_apply, ha i hi, hb i hi, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c _ hx i hi := by rw [Pi.smul_apply, hx i hi, smul_zero]

private lemma finrank_coordSupportSubspace (K : Type*) [Field K] {n : ℕ} (A : Finset (Fin n)) :
    Module.finrank K ↥(coordSupportSubspace K A) = A.card := by
  let e : ↥(coordSupportSubspace K A) ≃ₗ[K] (↥A → K) :=
    { toFun := fun x j ↦ x.1 j.1
      invFun := fun f ↦ ⟨fun i ↦ if hi : i ∈ A then f ⟨i, hi⟩ else 0, fun i hni ↦ by
        simp only [hni, ↓reduceDIte]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun x ↦ Subtype.ext (funext fun i ↦ by
        dsimp only
        split_ifs with hi
        · rfl
        · exact (x.2 i hi).symm)
      right_inv := fun f ↦ funext fun ⟨j, hj⟩ ↦ by simp only [hj, ↓reduceDIte] }
  rw [LinearEquiv.finrank_eq e, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

private lemma coordSupportSubspace_inf (K : Type*) [Field K] {n : ℕ} (A B : Finset (Fin n)) :
    coordSupportSubspace K A ⊓ coordSupportSubspace K B = coordSupportSubspace K (A ∩ B) :=
  Submodule.ext fun _ ↦ by
    simp only [Submodule.mem_inf, coordSupportSubspace, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Finset.mem_inter]
    exact ⟨fun ⟨hA, hB⟩ i hn ↦ if hiA : i ∈ A then hB i fun hiB ↦ hn ⟨hiA, hiB⟩ else hA i hiA,
      fun h ↦ ⟨fun i hiA ↦ h i fun hab ↦ hiA hab.1, fun i hiB ↦ h i fun hab ↦ hiB hab.2⟩⟩

private lemma natAbs_le_sum_natAbs {n : ℕ} (h : Fin n → ℤ) (i : Fin n) :
    ((h i).natAbs : ℤ) ≤ ∑ j : Fin n, ((h j).natAbs : ℤ) :=
  Finset.single_le_sum (f := fun j : Fin n ↦ ((h j).natAbs : ℤ))
    (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i)

/-- Coordinate Hodge filtration on `Fin n → K` attached to an integer weight tuple `h : Fin n → ℤ`,
where `Fil^m` consists of vectors supported on coordinates `i` with `m ≤ h i`. -/
def coordHodgeFiltration (K : Type*) [Field K] {n : ℕ} (h : Fin n → ℤ) :
    HodgeFiltration K (Fin n → K) where
  fil m := coordSupportSubspace K (Finset.univ.filter fun i : Fin n ↦ m ≤ h i)
  antitone _ _ _ _ hv i hi := hv i (by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    omega)
  low := -∑ i : Fin n, ((h i).natAbs : ℤ)
  high := (∑ i : Fin n, ((h i).natAbs : ℤ)) + 1
  low_le_high := by
    have hnn : (0 : ℤ) ≤ ∑ i : Fin n, ((h i).natAbs : ℤ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    omega
  fil_low_eq_top := eq_top_iff.mpr fun _ _ i hi ↦ by
    have hle := natAbs_le_sum_natAbs h i
    exact False.elim (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩))
  fil_high_eq_bot := eq_bot_iff.mpr fun v hv ↦
    (Submodule.mem_bot K).mpr (funext fun i ↦ hv i fun hmem ↦ by
      have hle := natAbs_le_sum_natAbs h i
      have hmem' := (Finset.mem_filter.mp hmem).2
      omega)

private lemma coordHodgeFiltration_induce_jumpDim (K : Type*) [Field K] {n : ℕ} (h : Fin n → ℤ)
    (A : Finset (Fin n)) (m : ℤ) :
    ((coordHodgeFiltration K h).induce (coordSupportSubspace K A)).jumpDim m =
      (A.filter fun i ↦ h i = m).card := by
  dsimp only [HodgeFiltration.jumpDim]
  rw [(coordHodgeFiltration K h).finrank_induce_fil_eq_inf,
    (coordHodgeFiltration K h).finrank_induce_fil_eq_inf]
  change Module.finrank K ↥(coordSupportSubspace K A ⊓
      coordSupportSubspace K (Finset.univ.filter fun i : Fin n ↦ m ≤ h i)) -
    Module.finrank K ↥(coordSupportSubspace K A ⊓
      coordSupportSubspace K (Finset.univ.filter fun i : Fin n ↦ m + 1 ≤ h i)) = _
  rw [coordSupportSubspace_inf, coordSupportSubspace_inf, finrank_coordSupportSubspace,
    finrank_coordSupportSubspace]
  have hinter (k : ℤ) : A ∩ (Finset.univ.filter fun i : Fin n ↦ k ≤ h i) =
      A.filter fun i ↦ k ≤ h i := Finset.ext fun i ↦ by
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
  have hcard := Finset.card_union_of_disjoint
    (show Disjoint (A.filter fun i ↦ m + 1 ≤ h i) (A.filter fun i ↦ h i = m) from
      Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega)
  have hunion : (A.filter fun i ↦ m + 1 ≤ h i) ∪ (A.filter fun i ↦ h i = m) =
      A.filter fun i ↦ m ≤ h i := Finset.ext fun i ↦ by
    simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h12 ↦ h12.elim (fun ⟨hi, _⟩ ↦ ⟨hi, by omega⟩) (fun ⟨hi, _⟩ ↦ ⟨hi, by omega⟩),
      fun ⟨hi, _⟩ ↦ if heq : h i = m then Or.inr ⟨hi, heq⟩ else Or.inl ⟨hi, by omega⟩⟩
  rw [hinter m, hinter (m + 1), ← hunion, hcard]
  omega

private lemma coordSupportSubspace_univ (K : Type*) [Field K] {n : ℕ} :
    coordSupportSubspace K (Finset.univ : Finset (Fin n)) = ⊤ :=
  eq_top_iff.mpr fun _ _ i hi ↦ False.elim (hi (Finset.mem_univ i))

/-- Jump dimension of `coordHodgeFiltration K h` at `m` counts coordinates `i` with `h i = m`. -/
theorem coordHodgeFiltration_jumpDim (K : Type*) [Field K] {n : ℕ} (h : Fin n → ℤ) (m : ℤ) :
    (coordHodgeFiltration K h).jumpDim m = (Finset.univ.filter fun i : Fin n ↦ h i = m).card := by
  have hind := coordHodgeFiltration_induce_jumpDim K h Finset.univ m
  rwa [coordSupportSubspace_univ, (coordHodgeFiltration K h).jumpDim_induce_top] at hind

private lemma coordHodgeFiltration_tH_induce_coordSupportSubspace (K : Type*) [Field K] {n : ℕ}
    (h : Fin n → ℤ) (A : Finset (Fin n)) :
    ((coordHodgeFiltration K h).induce (coordSupportSubspace K A)).tH = ∑ i ∈ A, h i := by
  dsimp only [HodgeFiltration.tH]
  rw [HodgeFiltration.induce_low, HodgeFiltration.induce_high]
  let S := Finset.Ico ((coordHodgeFiltration K h).low) ((coordHodgeFiltration K h).high)
  have hmem_S (i : Fin n) : h i ∈ S := by
    have hle := natAbs_le_sum_natAbs h i
    dsimp only [S, coordHodgeFiltration]
    rw [Finset.mem_Ico]
    omega
  have hstep :
      ∑ m ∈ S, m * (((coordHodgeFiltration K h).induce (coordSupportSubspace K A)).jumpDim m : ℤ) =
        ∑ m ∈ S, ∑ i ∈ A, if m = h i then h i else 0 :=
    Finset.sum_congr rfl fun m _ ↦ by
      rw [coordHodgeFiltration_induce_jumpDim, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hm : m = h i
      · subst hm
        simp only [↓reduceIte, Nat.cast_one, mul_one]
      · simp only [hm, Ne.symm hm, ↓reduceIte, Nat.cast_zero, mul_zero]
  rw [hstep, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [Finset.sum_ite_eq' S (h i), hmem_S i, ↓reduceIte]

/-- Total Hodge number of `coordHodgeFiltration K h` equals `∑ i : Fin n, h i`. -/
theorem coordHodgeFiltration_tH (K : Type*) [Field K] {n : ℕ} (h : Fin n → ℤ) :
    (coordHodgeFiltration K h).tH = ∑ i : Fin n, h i := by
  have hind := coordHodgeFiltration_tH_induce_coordSupportSubspace K h Finset.univ
  rwa [coordSupportSubspace_univ, (coordHodgeFiltration K h).tH_induce_top] at hind

private lemma sum_pi_single {K : Type*} [Field K] {n : ℕ} (S : Finset (Fin n)) (v : Fin n → K)
    (k : Fin n) :
    (∑ j ∈ S, (Pi.single j (v j) : Fin n → K)) k = if k ∈ S then v k else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Pi.zero_apply, Finset.notMem_empty, ↓reduceIte]
  | insert a T haT ih =>
    rw [Finset.sum_insert haT, Pi.add_apply, ih]
    by_cases hka : k = a
    · subst hka
      simp only [Pi.single_eq_same, haT, ↓reduceIte, Finset.mem_insert_self, add_zero]
    · simp only [Pi.single_eq_of_ne hka, Finset.mem_insert, hka, false_or, zero_add]

private lemma smul_pi_single {K : Type*} [Field K] {n : ℕ} (c : K) (i : Fin n) (x : K) :
    c • (Pi.single i x : Fin n → K) = Pi.single i (c * x) :=
  funext fun k ↦ by
    by_cases hki : k = i
    · subst hki
      simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
    · simp only [Pi.smul_apply, Pi.single_eq_of_ne hki, smul_zero]

private lemma inv_smul_single {K : Type*} [Field K] {n : ℕ} {c : K} (hc : c ≠ 0) (i : Fin n) :
    c⁻¹ • (Pi.single i c : Fin n → K) = Pi.single i 1 := by
  rw [smul_pi_single, inv_mul_cancel₀ hc]

private lemma mem_single_of_diag_invariant {K : Type*} [Field K] {n : ℕ} {u : Fin n → Kˣ}
    (hu : Function.Injective u) {W : Submodule K (Fin n → K)}
    (hinv : Submodule.map (diagUnitsEquiv K u).toLinearMap W ≤ W) :
    ∀ {v : Fin n → K}, v ∈ W → ∀ i : Fin n, Pi.single i (v i) ∈ W := by
  have hsupp (S : Finset (Fin n)) : ∀ v : Fin n → K,
      v ∈ W → (∀ j : Fin n, j ∉ S → v j = 0) → ∀ i : Fin n, Pi.single i (v i) ∈ W := by
    classical
    induction S using Finset.induction_on with
    | empty =>
      intro v _ hv0 i
      rw [hv0 i (Finset.notMem_empty i), Pi.single_zero]
      exact W.zero_mem
    | insert a T haT ih =>
      intro v hv hv0 i
      let w : Fin n → K := (diagUnitsEquiv K u) v - ((u a : Kˣ) : K) • v
      have hw_mem : w ∈ W :=
        W.sub_mem (hinv (Submodule.mem_map_of_mem hv)) (W.smul_mem ((u a : Kˣ) : K) hv)
      have hw_supp (j : Fin n) (hjT : j ∉ T) : w j = 0 := by
        change ((u j : Kˣ) : K) * v j - ((u a : Kˣ) : K) * v j = 0
        by_cases hja : j = a
        · subst hja
          ring
        · rw [hv0 j fun hm ↦ (Finset.mem_insert.mp hm).elim hja hjT]
          ring
      have hT_mem (j : Fin n) (hjT : j ∈ T) : Pi.single j (v j) ∈ W := by
        have hdiff_ne : ((u j : Kˣ) : K) - ((u a : Kˣ) : K) ≠ 0 :=
          fun hsub ↦ haT (hu (Units.ext (sub_eq_zero.mp hsub)) ▸ hjT)
        have hsmul := W.smul_mem (((u j : Kˣ) : K) - ((u a : Kˣ) : K))⁻¹ (ih w hw_mem hw_supp j)
        have hmul : (((u j : Kˣ) : K) - ((u a : Kˣ) : K))⁻¹ * w j = v j := by
          change (((u j : Kˣ) : K) - ((u a : Kˣ) : K))⁻¹ *
            (((u j : Kˣ) : K) * v j - ((u a : Kˣ) : K) * v j) = v j
          rw [← sub_mul, inv_mul_cancel_left₀ hdiff_ne]
        rwa [smul_pi_single, hmul] at hsmul
      by_cases hiT : i ∈ T
      · exact hT_mem i hiT
      · by_cases hia : i = a
        · subst hia
          have hsub_mem := W.sub_mem hv (Submodule.sum_mem W fun j hj ↦ hT_mem j hj)
          have hv_eq : v - ∑ j ∈ T, Pi.single j (v j) = Pi.single i (v i) := funext fun k ↦ by
            rw [Pi.sub_apply, sum_pi_single]
            by_cases hki : k = i
            · subst hki
              simp only [haT, ↓reduceIte, sub_zero, Pi.single_eq_same]
            · simp only [Pi.single_eq_of_ne hki]
              split_ifs with hkT
              · exact sub_self (v k)
              · rw [hv0 k fun hm ↦ (Finset.mem_insert.mp hm).elim hki hkT, sub_zero]
          rwa [hv_eq] at hsub_mem
        · rw [hv0 i (fun hm ↦ (Finset.mem_insert.mp hm).elim hia hiT), Pi.single_zero]
          exact W.zero_mem
  intro v hv i
  exact hsupp Finset.univ v hv (fun j hj ↦ False.elim (hj (Finset.mem_univ j))) i

/-- Coordinate index set of basis vectors `Pi.single i 1` contained in `W ≤ (Fin n → K)`. -/
noncomputable def coordSet {K : Type*} [Field K] {n : ℕ} (W : Submodule K (Fin n → K)) :
    Finset (Fin n) :=
  @Finset.filter (Fin n) (fun i ↦ Pi.single i (1 : K) ∈ W) (Classical.decPred _) Finset.univ

private lemma mem_coordSet_iff {K : Type*} [Field K] {n : ℕ} {W : Submodule K (Fin n → K)}
    {i : Fin n} :
    i ∈ coordSet W ↔ Pi.single i (1 : K) ∈ W := by
  classical
  dsimp only [coordSet]
  convert Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))

private lemma eq_coordSupportSubspace_coordSet {K : Type*} [Field K] {n : ℕ} {u : Fin n → Kˣ}
    (hu : Function.Injective u) {W : Submodule K (Fin n → K)}
    (hinv : Submodule.map (diagUnitsEquiv K u).toLinearMap W ≤ W) :
    W = coordSupportSubspace K (coordSet W) := by
  ext v
  refine ⟨fun hv i hnot ↦ ?_, fun hv ↦ ?_⟩
  · by_contra hvi
    exact hnot (mem_coordSet_iff.mpr (inv_smul_single hvi i ▸
      W.smul_mem (v i)⁻¹ (mem_single_of_diag_invariant hu hinv hv i)))
  · have hdecomp : v = ∑ i : Fin n, v i • (Pi.single i (1 : K) : Fin n → K) := funext fun k ↦ by
      have hs := sum_pi_single (Finset.univ : Finset (Fin n)) v k
      simp only [Finset.mem_univ, ↓reduceIte] at hs
      simp only [← hs, Finset.sum_apply, smul_pi_single, mul_one]
    rw [hdecomp]
    refine Submodule.sum_mem W fun i _ ↦ ?_
    by_cases hi : i ∈ coordSet W
    · exact W.smul_mem (v i) (mem_coordSet_iff.mp hi)
    · rw [hv i hi, zero_smul]
      exact W.zero_mem

/-- Coordinate Newton slope functional summing `slope i` over basis indices `i ∈ coordSet W`. -/
noncomputable def coordNewtonSlope {K : Type*} [Field K] {n : ℕ} (slope : Fin n → ℤ)
    (W : Submodule K (Fin n → K)) : ℤ :=
  ∑ i ∈ coordSet W, slope i

private lemma coordSet_bot {K : Type*} [Field K] {n : ℕ} :
    coordSet (⊥ : Submodule K (Fin n → K)) = ∅ :=
  Finset.ext fun i ↦ by
    simp only [mem_coordSet_iff, Submodule.mem_bot, Finset.notMem_empty, iff_false]
    exact fun h ↦ one_ne_zero (by simpa only [Pi.single_eq_same, Pi.zero_apply] using congrFun h i)

private lemma coordSet_top {K : Type*} [Field K] {n : ℕ} :
    coordSet (⊤ : Submodule K (Fin n → K)) = Finset.univ :=
  Finset.ext fun _ ↦ by simp only [mem_coordSet_iff, Submodule.mem_top, Finset.mem_univ]

private lemma coordNewtonSlope_sup_of_disjoint {K : Type*} [Field K] {n : ℕ} {u : Fin n → Kˣ}
    (hu : Function.Injective u) (slope : Fin n → ℤ) {W₁ W₂ : Submodule K (Fin n → K)}
    (h₁ : Submodule.map (diagUnitsEquiv K u).toLinearMap W₁ ≤ W₁)
    (h₂ : Submodule.map (diagUnitsEquiv K u).toLinearMap W₂ ≤ W₂)
    (hdisj : Disjoint W₁ W₂) :
    coordNewtonSlope slope (W₁ ⊔ W₂) =
      coordNewtonSlope slope W₁ + coordNewtonSlope slope W₂ := by
  have hdisj_set : Disjoint (coordSet W₁) (coordSet W₂) :=
    Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ by
      have hmem : (Pi.single i (1 : K) : Fin n → K) ∈ W₁ ⊓ W₂ :=
        ⟨mem_coordSet_iff.mp hi₁, mem_coordSet_iff.mp hi₂⟩
      rw [disjoint_iff.mp hdisj, Submodule.mem_bot] at hmem
      exact one_ne_zero (by simpa only [Pi.single_eq_same, Pi.zero_apply] using congrFun hmem i)
  have hunion : coordSet (W₁ ⊔ W₂) = coordSet W₁ ∪ coordSet W₂ := Finset.ext fun i ↦ by
    simp only [Finset.mem_union, mem_coordSet_iff]
    refine ⟨fun hsup ↦ ?_, fun h ↦ h.elim Submodule.mem_sup_left Submodule.mem_sup_right⟩
    rcases Submodule.mem_sup.mp hsup with ⟨x, hx, y, hy, hxy⟩
    have hcoord : x i + y i = 1 := by
      simpa only [Pi.add_apply, Pi.single_eq_same] using congrFun hxy i
    by_cases hxi : x i = 0
    · rw [hxi, zero_add] at hcoord
      exact Or.inr (hcoord ▸ mem_single_of_diag_invariant hu h₂ hy i)
    · exact Or.inl (inv_smul_single hxi i ▸
        W₁.smul_mem (x i)⁻¹ (mem_single_of_diag_invariant hu h₁ hx i))
  dsimp only [coordNewtonSlope]
  rw [hunion]
  classical
  exact Finset.sum_union hdisj_set

/-- Filtered `(φ, N)`-module on `Fin n → K` with zero monodromy, diagonal Frobenius eigenvalues
`pScalar ^ slope i` (with pairwise distinct `pScalar ^ slope i`), and filtration `F`. -/
noncomputable def diagPhiModule (K : Type*) [Field K] (pScalar : Kˣ) {n : ℕ}
    (F : HodgeFiltration K (Fin n → K)) (slope : Fin n → ℤ)
    (hu : Function.Injective fun i : Fin n ↦ pScalar ^ slope i) :
    FontainePhiNModule K (Fin n → K) where
  hodge := F
  phi := diagUnitsEquiv K (fun i ↦ pScalar ^ slope i)
  monodromy := 0
  monodromy_nilpotent := IsNilpotent.zero
  pScalar := pScalar
  monodromy_comp_phi := LinearMap.ext fun _ ↦ by
    simp only [LinearMap.zero_comp, LinearMap.comp_zero, LinearMap.zero_apply, smul_zero]
  newtonSlope := coordNewtonSlope slope
  newtonSlope_bot := by simp only [coordNewtonSlope, coordSet_bot, Finset.sum_empty]
  newtonSlope_sup_of_disjoint := by
    intro W₁ W₂ hφ₁ _ hφ₂ _ hdisj
    exact coordNewtonSlope_sup_of_disjoint hu slope hφ₁ hφ₂ hdisj

private lemma diagPhiModule_hodge (K : Type*) [Field K] (pScalar : Kˣ) {n : ℕ}
    (F : HodgeFiltration K (Fin n → K)) (slope : Fin n → ℤ)
    (hu : Function.Injective fun i : Fin n ↦ pScalar ^ slope i) :
    (diagPhiModule K pScalar F slope hu).hodge = F := by rw [diagPhiModule]

private lemma diagPhiModule_monodromy (K : Type*) [Field K] (pScalar : Kˣ) {n : ℕ}
    (F : HodgeFiltration K (Fin n → K)) (slope : Fin n → ℤ)
    (hu : Function.Injective fun i : Fin n ↦ pScalar ^ slope i) :
    (diagPhiModule K pScalar F slope hu).monodromy = 0 := by rw [diagPhiModule]

private lemma diagPhiModule_newtonSlope (K : Type*) [Field K] (pScalar : Kˣ) {n : ℕ}
    (F : HodgeFiltration K (Fin n → K)) (slope : Fin n → ℤ)
    (hu : Function.Injective fun i : Fin n ↦ pScalar ^ slope i) (W : Submodule K (Fin n → K)) :
    (diagPhiModule K pScalar F slope hu).newtonSlope W = coordNewtonSlope slope W := by
  rw [diagPhiModule]

/-- Ground producer (b): canonical rank-`n` ordinary crystalline module on `Fin n → K` associated
to any dominant `CohomologicalWeight n` and torsion-free scalar `pScalar : Kˣ`, with coordinate
filtration jumps at `rhoShiftedHT w i`, diagonal Frobenius `pScalar ^ rhoShiftedHT w i`, and zero
monodromy. -/
noncomputable def canonicalOrdinaryCrystalline (K : Type*) [Field K] (pScalar : Kˣ)
    (hp : Function.Injective fun m : ℤ ↦ pScalar ^ m) {n : ℕ} (w : CohomologicalWeight n) :
    FontainePhiNModule K (Fin n → K) :=
  diagPhiModule K pScalar (coordHodgeFiltration K (rhoShiftedHT w)) (rhoShiftedHT w)
    (by exact hp.comp (rhoShiftedHT_injective w))

/-- Every `ρ`-shifted weight `rhoShiftedHT w i` occurs as a jump of multiplicity `1` in
`canonicalOrdinaryCrystalline K pScalar hp w`. -/
theorem canonicalOrdinaryCrystalline_jumpDim_at_weight (K : Type*) [Field K] (pScalar : Kˣ)
    (hp : Function.Injective fun m : ℤ ↦ pScalar ^ m) {n : ℕ} (w : CohomologicalWeight n)
    (i : Fin n) :
    (canonicalOrdinaryCrystalline K pScalar hp w).hodge.jumpDim (rhoShiftedHT w i) = 1 := by
  rw [canonicalOrdinaryCrystalline, diagPhiModule_hodge, coordHodgeFiltration_jumpDim,
    show (Finset.univ.filter fun j : Fin n ↦ rhoShiftedHT w j = rhoShiftedHT w i) = {i} from
      Finset.ext fun j ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hj ↦ rhoShiftedHT_injective w hj, fun hj ↦ hj ▸ rfl⟩,
    Finset.card_singleton]

/-- Total Hodge number of `canonicalOrdinaryCrystalline K pScalar hp w` equals the Weyl-shifted sum
`(∑ i, w.highest i) + n * (n - 1) / 2`. -/
theorem canonicalOrdinaryCrystalline_tH (K : Type*) [Field K] (pScalar : Kˣ)
    (hp : Function.Injective fun m : ℤ ↦ pScalar ^ m) {n : ℕ} (w : CohomologicalWeight n) :
    (canonicalOrdinaryCrystalline K pScalar hp w).hodge.tH =
      (∑ i : Fin n, w.highest i) + ((n * (n - 1) / 2 : ℕ) : ℤ) := by
  rw [canonicalOrdinaryCrystalline, diagPhiModule_hodge, coordHodgeFiltration_tH, sum_rhoShiftedHT]

private lemma canonicalOrdinaryCrystalline_ordinary_slope_eq (K : Type*) [Field K] (pScalar : Kˣ)
    (hp : Function.Injective fun m : ℤ ↦ pScalar ^ m) {n : ℕ} (w : CohomologicalWeight n)
    {W : Submodule K (Fin n → K)}
    (hW : (canonicalOrdinaryCrystalline K pScalar hp w).IsPhiNInvariant W) :
    ((canonicalOrdinaryCrystalline K pScalar hp w).hodge.induce W).tH =
      (canonicalOrdinaryCrystalline K pScalar hp w).newtonSlope W := by
  have hφ : Submodule.map
      (diagUnitsEquiv K (fun i ↦ pScalar ^ rhoShiftedHT w i)).toLinearMap W ≤ W := by
    have h := hW.1
    rwa [canonicalOrdinaryCrystalline, diagPhiModule] at h
  have hW_eq := eq_coordSupportSubspace_coordSet (hp.comp (rhoShiftedHT_injective w)) hφ
  rw [canonicalOrdinaryCrystalline, diagPhiModule_hodge, diagPhiModule_newtonSlope,
    (coordHodgeFiltration K (rhoShiftedHT w)).induce_tH_congr hW_eq]
  exact coordHodgeFiltration_tH_induce_coordSupportSubspace K (rhoShiftedHT w) (coordSet W)

/-- Main crystalline realization theorem: for every `CohomologicalWeight n` and torsion-free scalar
`pScalar : Kˣ`, `canonicalOrdinaryCrystalline K pScalar hp w` is a crystalline filtered
`(φ, N)`-module. -/
theorem canonicalOrdinaryCrystalline_isCrystallineModule (K : Type*) [Field K] (pScalar : Kˣ)
    (hp : Function.Injective fun m : ℤ ↦ pScalar ^ m) {n : ℕ} (w : CohomologicalWeight n) :
    (canonicalOrdinaryCrystalline K pScalar hp w).IsCrystallineModule := by
  refine ⟨by rw [canonicalOrdinaryCrystalline, diagPhiModule_monodromy], ?_,
    fun W hW ↦ le_of_eq (canonicalOrdinaryCrystalline_ordinary_slope_eq K pScalar hp w hW)⟩
  have htop := canonicalOrdinaryCrystalline_ordinary_slope_eq K pScalar hp w ⟨le_top, le_top⟩
  rwa [(canonicalOrdinaryCrystalline K pScalar hp w).hodge.tH_induce_top] at htop

private lemma pair_zpow_injective {K : Type*} [Field K] {pScalar : Kˣ}
    (hp : Function.Injective fun m : ℤ ↦ pScalar ^ m) {a b : ℤ} (hne : a ≠ b) :
    Function.Injective (fun i : Fin 2 ↦ pScalar ^ (![a, b] i)) :=
  Fin.cases
    (Fin.cases (fun _ ↦ rfl) (fun j ↦ Fin.cases (fun h ↦ False.elim (hne (hp h)))
      (fun k ↦ k.elim0) j))
    (fun i ↦ Fin.cases
      (Fin.cases (fun h ↦ False.elim (hne (hp h).symm))
        (fun j ↦ Fin.cases (fun _ ↦ rfl) (fun k ↦ k.elim0) j))
      (fun k ↦ k.elim0) i)

private lemma coordSet_span_single {K : Type*} [Field K] (r : Fin 2) :
    coordSet (Submodule.span K ({Pi.single r (1 : K)} : Set (Fin 2 → K))) = {r} :=
  Finset.ext fun i ↦ by
    simp only [mem_coordSet_iff, Finset.mem_singleton, Submodule.mem_span_singleton]
    refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h ↦ h ▸ ⟨1, one_smul K _⟩⟩
    by_contra hir
    have hi := congrFun hc i
    simp only [Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hir, smul_zero] at hi
    exact one_ne_zero hi.symm

private lemma coordSupportSubspace_singleton {K : Type*} [Field K] (r : Fin 2) :
    coordSupportSubspace K ({r} : Finset (Fin 2)) = Submodule.span K {Pi.single r (1 : K)} := by
  ext v
  simp only [coordSupportSubspace, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq, Finset.mem_singleton, Submodule.mem_span_singleton]
  refine ⟨fun hv ↦ ⟨v r, funext fun i ↦ ?_⟩, fun ⟨c, hc⟩ i hi ↦ ?_⟩
  · by_cases hir : i = r
    · subst hir
      simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · simp only [Pi.smul_apply, Pi.single_eq_of_ne hir, smul_zero, hv i hir]
  · subst hc
    simp only [Pi.smul_apply, Pi.single_eq_of_ne hi, smul_zero]

/-- Dominant rank-two cohomological weight `(b - 1, a)` associated to any strictly ordered pair of
Hodge-Tate jumps `a < b`. -/
def rankTwoWeightOfJumps (a b : ℤ) (hab : a < b) : CohomologicalWeight 2 :=
  (cohomologicalWeightEquivStrictAnti 2).symm ⟨![b, a],
    Fin.cases (Fin.cases (fun h ↦ False.elim (lt_irrefl 0 h))
      (fun j ↦ Fin.cases (fun _ ↦ hab) (fun k ↦ k.elim0) j))
      (fun i ↦ Fin.cases (Fin.cases (fun h ↦ by omega)
        (fun j ↦ Fin.cases (fun h ↦ False.elim (lt_irrefl 1 h)) (fun k ↦ k.elim0) j))
        (fun k ↦ k.elim0) i)⟩

/-- Ordinary rank-two crystalline module on `Fin 2 → K` with distinct jumps `a < b`, obtained as
the direct sum of two rank-one eigenlines via `rankTwoWeightOfJumps a b hab`. -/
noncomputable def ordinaryRankTwo (K : Type*) [Field K] (pScalar : Kˣ)
    (hp : Function.Injective fun m : ℤ ↦ pScalar ^ m) (a b : ℤ) (hab : a < b) :
    FontainePhiNModule K (Fin 2 → K) :=
  canonicalOrdinaryCrystalline K pScalar hp (rankTwoWeightOfJumps a b hab)

/-- `ordinaryRankTwo K pScalar hp a b hab` is crystalline with unit jumps at `a` and `b`. -/
theorem ordinaryRankTwo_isCrystallineModule (K : Type*) [Field K] (pScalar : Kˣ)
    (hp : Function.Injective fun m : ℤ ↦ pScalar ^ m) (a b : ℤ) (hab : a < b) :
    (ordinaryRankTwo K pScalar hp a b hab).IsCrystallineModule ∧
      (ordinaryRankTwo K pScalar hp a b hab).hodge.jumpDim a = 1 ∧
      (ordinaryRankTwo K pScalar hp a b hab).hodge.jumpDim b = 1 := by
  have hrho : rhoShiftedHT (rankTwoWeightOfJumps a b hab) = ![b, a] :=
    congrArg Subtype.val ((cohomologicalWeightEquivStrictAnti 2).apply_symm_apply _)
  rw [ordinaryRankTwo]
  refine ⟨canonicalOrdinaryCrystalline_isCrystallineModule K pScalar hp _, ?_, ?_⟩
  · simpa only [congrFun hrho 1, Matrix.cons_val_one, Matrix.cons_val_zero] using
      canonicalOrdinaryCrystalline_jumpDim_at_weight K pScalar hp (rankTwoWeightOfJumps a b hab) 1
  · simpa only [congrFun hrho 0, Matrix.cons_val_zero] using
      canonicalOrdinaryCrystalline_jumpDim_at_weight K pScalar hp (rankTwoWeightOfJumps a b hab) 0

/-- Two-step filtration on `Fin 2 → K` with jumps at `a < b` and middle line `Submodule.span K {v}`
for a nonzero vector `v`. -/
def twoStepLineFiltration (K : Type*) [Field K] (a b : ℤ) (hab : a < b) (v : Fin 2 → K) :
    HodgeFiltration K (Fin 2 → K) where
  fil i := if i ≤ a then ⊤ else if i ≤ b then Submodule.span K {v} else ⊥
  antitone i j hij := by
    dsimp only
    by_cases hia : i ≤ a
    · simp only [hia, ↓reduceIte, le_top]
    · by_cases hjb : j ≤ b
      · simp only [hia, show i ≤ b by omega, show ¬ j ≤ a by omega, hjb, ↓reduceIte, le_rfl]
      · simp only [show ¬ j ≤ a by omega, hjb, ↓reduceIte, bot_le]
  low := a
  high := b + 1
  low_le_high := by omega
  fil_low_eq_top := by simp only [le_refl, ↓reduceIte]
  fil_high_eq_bot := by simp only [show ¬ b + 1 ≤ a by omega, show ¬ b + 1 ≤ b by omega, ↓reduceIte]

private lemma twoStepLineFiltration_fil_succ_low (K : Type*) [Field K] (a b : ℤ) (hab : a < b)
    (v : Fin 2 → K) :
    (twoStepLineFiltration K a b hab v).fil (a + 1) = Submodule.span K {v} := by
  change (if a + 1 ≤ a then _ else if a + 1 ≤ b then _ else _) = _
  simp only [show ¬ a + 1 ≤ a by omega, show a + 1 ≤ b by omega, ↓reduceIte]

private lemma twoStepLineFiltration_tH (K : Type*) [Field K] (a b : ℤ) (hab : a < b)
    {v : Fin 2 → K} (hv : v ≠ 0) :
    (twoStepLineFiltration K a b hab v).tH = a + b := by
  let F := twoStepLineFiltration K a b hab v
  have hja : F.jumpDim a = 1 := by
    dsimp only [HodgeFiltration.jumpDim]
    rw [finrank_submodule_congr (F.fil_eq_top_of_le_low (i := a) le_rfl),
      finrank_submodule_congr (twoStepLineFiltration_fil_succ_low K a b hab v), finrank_top,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, finrank_span_singleton hv]
  have hjb : F.jumpDim b = 1 := by
    have hfb : F.fil b = Submodule.span K {v} := by
      change (if b ≤ a then _ else if b ≤ b then _ else _) = _
      simp only [show ¬ b ≤ a by omega, le_refl, ↓reduceIte]
    dsimp only [HodgeFiltration.jumpDim]
    rw [finrank_submodule_congr hfb,
      finrank_submodule_congr (F.fil_eq_bot_of_ge_high (i := b + 1) le_rfl),
      finrank_span_singleton hv, finrank_bot]
  have hsub : ({a, b} : Finset ℤ) ⊆ Finset.Ico F.low F.high :=
    Finset.insert_subset_iff.mpr ⟨F.mem_Ico_of_jumpDim_ne_zero (by omega),
      Finset.singleton_subset_iff.mpr (F.mem_Ico_of_jumpDim_ne_zero (by omega))⟩
  have htot := F.sum_jumpDim_eq_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, ← Finset.sum_sdiff hsub,
    Finset.sum_pair (ne_of_lt hab), hja, hjb] at htot
  have hsdiff : ∑ i ∈ Finset.Ico F.low F.high \ {a, b}, F.jumpDim i = 0 := by omega
  dsimp only [HodgeFiltration.tH]
  rw [← Finset.sum_subset hsub (fun i hi hni ↦ by
    rw [(Finset.sum_eq_zero_iff.mp hsdiff) i (Finset.mem_sdiff.mpr ⟨hi, hni⟩), Nat.cast_zero,
      mul_zero]),
    Finset.sum_pair (ne_of_lt hab), hja, hjb, Nat.cast_one, mul_one, mul_one]

/-- Ground producer (c): non-ordinary generic-line rank-two crystalline module on `Fin 2 → K` with
distinct jumps `a < b`, diagonal Frobenius slopes `(a, b)`, and middle filtration line
`Fil^b = span{(1, 1)}` transverse to both `φ`-coordinate eigenlines. -/
noncomputable def genericRankTwo (K : Type*) [Field K] (pScalar : Kˣ)
    (hp : Function.Injective fun m : ℤ ↦ pScalar ^ m) (a b : ℤ) (hab : a < b) :
    FontainePhiNModule K (Fin 2 → K) :=
  diagPhiModule K pScalar (twoStepLineFiltration K a b hab ![1, 1]) ![a, b]
    (by exact pair_zpow_injective hp (ne_of_lt hab))

private lemma span_ones_inf_single_eq_bot {K : Type*} [Field K] (r s : Fin 2) (hrs : s ≠ r)
    (hs1 : (![1, 1] : Fin 2 → K) s = 1) :
    Submodule.span K ({![1, 1]} : Set (Fin 2 → K)) ⊓
      Submodule.span K {Pi.single r (1 : K)} = ⊥ :=
  eq_bot_iff.mpr fun _ hv ↦ by
    rcases Submodule.mem_inf.mp hv with ⟨h1, h2⟩
    rcases Submodule.mem_span_singleton.mp h1 with ⟨c, rfl⟩
    rcases Submodule.mem_span_singleton.mp h2 with ⟨d, hd⟩
    have hc0 : c = 0 := by
      have hs := (congrFun hd s).symm
      rwa [Pi.smul_apply, Pi.smul_apply, Pi.single_eq_of_ne hrs, hs1, smul_eq_mul, smul_eq_mul,
        mul_zero, mul_one] at hs
    rw [hc0, zero_smul]
    exact Submodule.zero_mem ⊥

/-- Transversality of the generic line `span{(1, 1)}` to both coordinate `φ`-eigenlines in
`Fin 2 → K`. -/
theorem genericLine_transverse_coord_eigenlines (K : Type*) [Field K] :
    Submodule.span K ({![1, 1]} : Set (Fin 2 → K)) ⊓
        Submodule.span K {Pi.single 0 (1 : K)} = ⊥ ∧
      Submodule.span K ({![1, 1]} : Set (Fin 2 → K)) ⊓
        Submodule.span K {Pi.single 1 (1 : K)} = ⊥ :=
  ⟨span_ones_inf_single_eq_bot 0 1 (by decide) rfl,
    span_ones_inf_single_eq_bot 1 0 (by decide) rfl⟩

private lemma fin2_coordSet_cases (S : Finset (Fin 2)) :
    S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = Finset.univ := by
  by_cases h0 : (0 : Fin 2) ∈ S
  · by_cases h1 : (1 : Fin 2) ∈ S
    · exact Or.inr (Or.inr (Or.inr (Finset.ext fun i ↦
        Fin.cases (iff_of_true h0 (Finset.mem_univ _))
          (fun j ↦ Fin.cases (iff_of_true h1 (Finset.mem_univ _)) (fun k ↦ k.elim0) j) i)))
    · exact Or.inr (Or.inl (Finset.ext fun i ↦
        Fin.cases (iff_of_true h0 (Finset.mem_singleton_self 0))
          (fun j ↦ Fin.cases (iff_of_false h1 (by decide)) (fun k ↦ k.elim0) j) i))
  · by_cases h1 : (1 : Fin 2) ∈ S
    · exact Or.inr (Or.inr (Or.inl (Finset.ext fun i ↦
        Fin.cases (iff_of_false h0 (by decide))
          (fun j ↦ Fin.cases (iff_of_true h1 (Finset.mem_singleton_self 1))
            (fun k ↦ k.elim0) j) i)))
    · exact Or.inl (Finset.ext fun i ↦
        Fin.cases (iff_of_false h0 (Finset.notMem_empty 0))
          (fun j ↦ Fin.cases (iff_of_false h1 (Finset.notMem_empty 1)) (fun k ↦ k.elim0) j) i)

/-- `genericRankTwo` is crystalline and exhibits a strict interior Newton-above-Hodge polygon gap
`t_H(W) < t_N(W)` on the coordinate eigenline `W = span{e_1}`. -/
theorem genericRankTwo_isCrystallineModule (K : Type*) [Field K] (pScalar : Kˣ)
    (hp : Function.Injective fun m : ℤ ↦ pScalar ^ m) (a b : ℤ) (hab : a < b) :
    (genericRankTwo K pScalar hp a b hab).IsCrystallineModule ∧
      ((genericRankTwo K pScalar hp a b hab).hodge.induce
          (Submodule.span K {Pi.single 1 (1 : K)})).tH <
        (genericRankTwo K pScalar hp a b hab).newtonSlope
          (Submodule.span K {Pi.single 1 (1 : K)}) := by
  let G := genericRankTwo K pScalar hp a b hab
  have htH_coord (r : Fin 2) :
      (G.hodge.induce (Submodule.span K {Pi.single r (1 : K)})).tH = a := by
    change ((genericRankTwo K pScalar hp a b hab).hodge.induce _).tH = a
    rw [genericRankTwo, diagPhiModule_hodge]
    have hinf : Submodule.span K ({Pi.single r (1 : K)} : Set (Fin 2 → K)) ⊓
        (twoStepLineFiltration K a b hab ![1, 1]).fil
          ((twoStepLineFiltration K a b hab ![1, 1]).low + 1) = ⊥ := by
      change _ ⊓ (twoStepLineFiltration K a b hab ![1, 1]).fil (a + 1) = ⊥
      rw [twoStepLineFiltration_fil_succ_low, inf_comm]
      exact Fin.cases (genericLine_transverse_coord_eigenlines K).1
        (fun j ↦ Fin.cases (genericLine_transverse_coord_eigenlines K).2 (fun k ↦ k.elim0) j) r
    have hr_ne : (Pi.single r (1 : K) : Fin 2 → K) ≠ 0 := fun h0 ↦
      one_ne_zero (by simpa only [Pi.single_eq_same, Pi.zero_apply] using congrFun h0 r)
    rw [(twoStepLineFiltration K a b hab ![1, 1]).tH_induce_eq_low_mul_finrank
      (show a < b + 1 by omega) hinf, finrank_span_singleton hr_ne, Nat.cast_one, mul_one]
    rfl
  have hr_slope (r : Fin 2) :
      G.newtonSlope (Submodule.span K {Pi.single r (1 : K)}) = (![a, b] : Fin 2 → ℤ) r := by
    dsimp only [G]
    rw [genericRankTwo, diagPhiModule_newtonSlope]
    simp only [coordNewtonSlope, coordSet_span_single r, Finset.sum_singleton]
  have htop_eq : G.hodge.tH = G.newtonSlope ⊤ := by
    dsimp only [G]
    rw [genericRankTwo, diagPhiModule_hodge, diagPhiModule_newtonSlope,
      twoStepLineFiltration_tH K a b hab (fun h ↦ one_ne_zero (congrFun h 0))]
    simp only [coordNewtonSlope, coordSet_top, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  refine ⟨⟨by rw [genericRankTwo, diagPhiModule_monodromy], htop_eq, fun W hW ↦ ?_⟩, ?_⟩
  · have hφ : Submodule.map
        (diagUnitsEquiv K (fun i ↦ pScalar ^ (![a, b] i))).toLinearMap W ≤ W := by
      have h := hW.1
      rwa [genericRankTwo, diagPhiModule] at h
    have hWeq := eq_coordSupportSubspace_coordSet (pair_zpow_injective hp (ne_of_lt hab)) hφ
    rcases fin2_coordSet_cases (coordSet W) with hS | hS | hS | hS
    · obtain rfl : W = ⊥ := hWeq.trans (hS ▸ eq_bot_iff.mpr fun v hv ↦
        (Submodule.mem_bot K).mpr (funext fun i ↦ hv i (Finset.notMem_empty i)))
      rw [G.hodge.tH_induce_zero, G.newtonSlope_bot]
    · obtain rfl : W = Submodule.span K {Pi.single 0 (1 : K)} :=
        hWeq.trans (hS.symm ▸ coordSupportSubspace_singleton 0)
      rw [htH_coord 0, hr_slope 0]
      exact le_rfl
    · obtain rfl : W = Submodule.span K {Pi.single 1 (1 : K)} :=
        hWeq.trans (hS.symm ▸ coordSupportSubspace_singleton 1)
      rw [htH_coord 1, hr_slope 1]
      exact le_of_lt hab
    · obtain rfl : W = ⊤ := hWeq.trans (hS ▸ coordSupportSubspace_univ K)
      rw [G.hodge.tH_induce_top, htop_eq]
  · rw [htH_coord 1, hr_slope 1]
    exact hab

/-- Opposite-order rank-two filtered `(φ, N)`-module on `Fin 2 → K` with jumps `a < b`, Frobenius
slopes `(a, b)`, and `Fil^b = span{e_0}` aligned with the smaller Frobenius slope `a`. -/
noncomputable def oppositeOrderRankTwo (K : Type*) [Field K] (pScalar : Kˣ)
    (hp : Function.Injective fun m : ℤ ↦ pScalar ^ m) (a b : ℤ) (hab : a < b) :
    FontainePhiNModule K (Fin 2 → K) :=
  diagPhiModule K pScalar (coordHodgeFiltration K ![b, a]) ![a, b]
    (by exact pair_zpow_injective hp (ne_of_lt hab))

/-- Sharpness counterexample (a): `oppositeOrderRankTwo K pScalar hp a b hab` satisfies the total
polygon endpoint identity `t_H(V) = a + b = t_N(V)`, yet fails Colmez-Fontaine weak admissibility
because on `W_0 = span{e_0}` its Newton slope `a` lies strictly below its Hodge number `b`. -/
theorem newton_below_hodge_not_weakly_admissible (K : Type*) [Field K] (pScalar : Kˣ)
    (hp : Function.Injective fun m : ℤ ↦ pScalar ^ m) (a b : ℤ) (hab : a < b) :
    (oppositeOrderRankTwo K pScalar hp a b hab).hodge.tH =
        (oppositeOrderRankTwo K pScalar hp a b hab).newtonSlope ⊤ ∧
      (oppositeOrderRankTwo K pScalar hp a b hab).newtonSlope
          (Submodule.span K {Pi.single (0 : Fin 2) (1 : K)}) <
        ((oppositeOrderRankTwo K pScalar hp a b hab).hodge.induce
          (Submodule.span K {Pi.single (0 : Fin 2) (1 : K)})).tH ∧
      ¬ (oppositeOrderRankTwo K pScalar hp a b hab).IsWeaklyAdmissible := by
  let D := oppositeOrderRankTwo K pScalar hp a b hab
  have hend : D.hodge.tH = D.newtonSlope ⊤ := by
    dsimp only [D]
    rw [oppositeOrderRankTwo, diagPhiModule_hodge, diagPhiModule_newtonSlope,
      coordHodgeFiltration_tH]
    simp only [coordNewtonSlope, coordSet_top, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_comm b a]
  let W₀ : Submodule K (Fin 2 → K) := Submodule.span K {Pi.single (0 : Fin 2) (1 : K)}
  have hW₀_inv : D.IsPhiNInvariant W₀ := by
    dsimp only [D, W₀]
    rw [← coordSupportSubspace_singleton 0]
    refine ⟨?_, by rw [oppositeOrderRankTwo, diagPhiModule_monodromy, Submodule.map_zero]
                   exact bot_le⟩
    rw [oppositeOrderRankTwo, diagPhiModule]
    rintro _ ⟨v, hv, rfl⟩ i hi
    exact mul_eq_zero_of_right _ (hv i hi)
  have hW₀_tH : (D.hodge.induce W₀).tH = b := by
    dsimp only [D]
    rw [oppositeOrderRankTwo, diagPhiModule_hodge,
      (coordHodgeFiltration K ![b, a]).induce_tH_congr (coordSupportSubspace_singleton 0).symm,
      coordHodgeFiltration_tH_induce_coordSupportSubspace, Finset.sum_singleton]
    rfl
  have hW₀_slope : D.newtonSlope W₀ = a := by
    dsimp only [D]
    rw [oppositeOrderRankTwo, diagPhiModule_newtonSlope]
    simp only [coordNewtonSlope, W₀, coordSet_span_single 0, Finset.sum_singleton,
      Matrix.cons_val_zero]
  refine ⟨hend, hW₀_slope.symm ▸ hW₀_tH.symm ▸ hab, fun ⟨_, hsub⟩ ↦ ?_⟩
  have hineq := hsub W₀ hW₀_inv
  rw [hW₀_tH, hW₀_slope] at hineq
  omega

/-- Sharpness counterexample (b): an irregular repeated Hodge-Tate weight `h_0 = h_1` in rank `2`
cannot arise as `rhoShiftedHT w` for any dominant `w : CohomologicalWeight 2`. -/
theorem no_cohomologicalWeight_of_repeated_ht_two :
    ¬ ∃ w : CohomologicalWeight 2, rhoShiftedHT w 0 = rhoShiftedHT w 1 := by
  rintro ⟨w, hw⟩
  have hlt : rhoShiftedHT w 1 < rhoShiftedHT w 0 :=
    rhoShiftedHT_strictAnti w (show (0 : Fin 2) < 1 by decide)
  omega

private lemma twoRatUnit_zpow_eq_one {k : ℕ}
    (h : (Units.mk0 (2 : ℚ) (by decide)) ^ (k : ℤ) = 1) : k = 0 := by
  have hv : ((2 ^ k : ℕ) : ℚ) = ((1 : ℕ) : ℚ) := by
    simpa [zpow_natCast] using congrArg Units.val h
  rcases k with _ | n
  · rfl
  · have hn : 2 ^ (n + 1) = 1 := Nat.cast_injective hv
    have hp : 2 ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 (Nat.one_le_pow n 2 (by decide))
    rw [Nat.pow_succ'] at hn
    omega
/-- Powers `2 ^ m` (`m : ℤ`) of `2 ∈ ℚˣ` are injective. -/
theorem rat_two_zpow_inj :
    Function.Injective (fun m : ℤ ↦ (Units.mk0 (2 : ℚ) (by decide)) ^ m) := by
  have step : ∀ {x y : ℤ}, x ≤ y →
      (Units.mk0 (2 : ℚ) (by decide)) ^ x = (Units.mk0 (2 : ℚ) (by decide)) ^ y → x = y := by
    intro x y hle hab
    obtain ⟨k, rfl⟩ := Int.le.dest hle
    have hk : (Units.mk0 (2 : ℚ) (by decide)) ^ (k : ℤ) = 1 :=
      mul_left_cancel (a := (Units.mk0 (2 : ℚ) (by decide)) ^ x)
        (by rw [← zpow_add, mul_one, hab])
    rw [twoRatUnit_zpow_eq_one hk, Nat.cast_zero, add_zero]
  exact fun a b hab ↦ (le_total a b).elim (fun h ↦ step h hab) (fun h ↦ (step h hab.symm).symm)

/-- Concrete two-step Hodge filtration on `Fin 2 → ℚ` with jumps `0 < 1` along `span{(1, 1)}`. -/
def ratTwoStepZeroOneFiltration : HodgeFiltration ℚ (Fin 2 → ℚ) :=
  twoStepLineFiltration ℚ 0 1 (by decide) ![1, 1]
/-- Concrete rank-three coordinate Hodge filtration on `Fin 3 → ℚ` with jumps `![2, 1, 0]`. -/
def ratCoordThreeFiltration : HodgeFiltration ℚ (Fin 3 → ℚ) := coordHodgeFiltration ℚ ![2, 1, 0]
/-- Concrete rank-two elliptic cohomological weight `(0, 0)` with jumps `![1, 0]`. -/
def ellipticCohomologicalTwo : CohomologicalWeight 2 := rankTwoWeightOfJumps 0 1 (by decide)
/-- Concrete rank-three trivial cohomological weight `(0, 0, 0)` with jumps `![2, 1, 0]`. -/
def trivialCohomologicalThree : CohomologicalWeight 3 := trivialCohomologicalWeight 3
/-- Concrete non-ordinary generic-line rank-two crystalline module on `Fin 2 → ℚ` at `p = 2`. -/
noncomputable def ratGenericZeroOneModule : FontainePhiNModule ℚ (Fin 2 → ℚ) :=
  genericRankTwo ℚ (Units.mk0 2 (by decide)) rat_two_zpow_inj 0 1 (by decide)
/-- Concrete rank-three ordinary crystalline module on `Fin 3 → ℚ` at `p = 2`. -/
noncomputable def ratOrdinaryThreeModule : FontainePhiNModule ℚ (Fin 3 → ℚ) :=
  canonicalOrdinaryCrystalline ℚ (Units.mk0 2 (by decide)) rat_two_zpow_inj
    trivialCohomologicalThree

end GaloisRepresentations.CrystallineHodgeTate
