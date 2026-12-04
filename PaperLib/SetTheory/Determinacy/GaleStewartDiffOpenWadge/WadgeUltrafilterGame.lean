module

public import PaperLib.SetTheory.Determinacy.WadgeLipschitzHierarchy.WadgeHierarchy
public import Mathlib.Order.Filter.Ultrafilter.Basic

import PaperLib.SetTheory.FineStructureDeterminacy.GaleStewart.Basic
import PaperLib.SetTheory.FineStructureDeterminacy.GaleStewart.OpenDeterminacy
import PaperLib.SetTheory.FineStructureDeterminacy.Wadge
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.List.GetD
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.WellFoundedSet
import TauCeti.Topology.Instances.CantorSpace

/-!
# Wadge Semi-Linearity, Martin–Monk Well-Foundedness, and Free Ultrafilter Block Games

Develops under standard Lean axioms:
- the free ultrafilter block game `ultrafilterBlockGame` on `ℕ → ℕ` with cumulative block endpoints
  `ultrafilterBlockBound` and Player I even-block union `ultrafilterPlayerOneSet`,
- Choice non-determinacy via parity-shifted play pairs for every free ultrafilter
  (`not_isDetermined_ultrafilterBlockGame`, `not_isDetermined_ultrafilterBlockGame_of_nonprincipal`,
  `exists_not_isDetermined_ultrafilterBlockGame`),
- bridges to `SetTheory.WadgeMeasurablePcfGen.{lipschitzGame,wadgeGame,wadgeJoin}` establishing
  Wadge semi-linearity (`wadgeSemiLinear_of_game_determined`,
  `wadgeSemiLinear_borel_baire_cantor`),
- Martin–Monk well-foundedness of `<_L` and `<_W` on Borel subsets
  (`martinMonk_wellFoundedOn_borel`),
- concrete self-dual and non-self-dual join witnesses (`wadgeJoin_nat_selfDual_witness`), and
- the combined principle witness (`wadgeGame_semilinearOrdering_principle_witness`).
-/

universe u v w

public section

open Filter Function Set TopologicalSpace

namespace SetTheory.ErdosRadoBorelDeterm

/-- Cumulative block endpoint `b_n(x) = ∑_{i < n} (x i + 1)` partitioning `ℕ` into intervals. -/
def ultrafilterBlockBound (x : ℕ → ℕ) (n : ℕ) : ℕ :=
  (Descriptive.seqPrefix x n).sum + n

lemma ultrafilterBlockBound_def (x : ℕ → ℕ) (n : ℕ) :
    ultrafilterBlockBound x n = (Descriptive.seqPrefix x n).sum + n := by
  rfl

@[simp, grind =]
lemma ultrafilterBlockBound_zero (x : ℕ → ℕ) : ultrafilterBlockBound x 0 = 0 := by
  simp [ultrafilterBlockBound]

@[simp, grind =]
lemma ultrafilterBlockBound_succ (x : ℕ → ℕ) (n : ℕ) :
    ultrafilterBlockBound x (n + 1) = ultrafilterBlockBound x n + x n + 1 := by
  simp [ultrafilterBlockBound, Descriptive.seqPrefix_succ]; omega

lemma strictMono_ultrafilterBlockBound (x : ℕ → ℕ) : StrictMono (ultrafilterBlockBound x) :=
  strictMono_nat_of_lt_succ fun n ↦ by rw [ultrafilterBlockBound_succ]; omega

/-- Union of Player I's even-indexed blocks `⋃ k, [b_{2k}(x), b_{2k+1}(x))` in `ℕ`. -/
def ultrafilterPlayerOneSet (x : ℕ → ℕ) : Set ℕ :=
  ⋃ k : ℕ, Set.Ico (ultrafilterBlockBound x (2 * k)) (ultrafilterBlockBound x (2 * k + 1))

lemma ultrafilterPlayerOneSet_def (x : ℕ → ℕ) :
    ultrafilterPlayerOneSet x =
      ⋃ k : ℕ, Set.Ico (ultrafilterBlockBound x (2 * k)) (ultrafilterBlockBound x (2 * k + 1)) := by
  rfl

@[simp, grind =]
lemma mem_ultrafilterPlayerOneSet_iff {x : ℕ → ℕ} {m : ℕ} :
    m ∈ ultrafilterPlayerOneSet x ↔
      ∃ k : ℕ, ultrafilterBlockBound x (2 * k) ≤ m ∧ m < ultrafilterBlockBound x (2 * k + 1) := by
  simp [ultrafilterPlayerOneSet]

/-- **Non-principal ultrafilter block game** `G(U)` on `ℕ → ℕ`: Player I wins `x` iff
`ultrafilterPlayerOneSet x ∈ U`. -/
def ultrafilterBlockGame (U : Ultrafilter ℕ) : Set (ℕ → ℕ) :=
  { x : ℕ → ℕ | ultrafilterPlayerOneSet x ∈ U }

lemma ultrafilterBlockGame_def (U : Ultrafilter ℕ) :
    ultrafilterBlockGame U = { x : ℕ → ℕ | ultrafilterPlayerOneSet x ∈ U } := by
  rfl

@[simp, grind =]
lemma mem_ultrafilterBlockGame_iff {U : Ultrafilter ℕ} {x : ℕ → ℕ} :
    x ∈ ultrafilterBlockGame U ↔ ultrafilterPlayerOneSet x ∈ U := by
  rfl

private lemma block_index_unique {x : ℕ → ℕ} {r s m : ℕ}
    (hr : ultrafilterBlockBound x r ≤ m ∧ m < ultrafilterBlockBound x (r + 1))
    (hs : ultrafilterBlockBound x s ≤ m ∧ m < ultrafilterBlockBound x (s + 1)) : r = s := by
  have hmono := strictMono_ultrafilterBlockBound x
  rcases lt_trichotomy r s with hlt | rfl | hgt
  · have hle : r + 1 ≤ s := hlt
    have := hmono.monotone hle; omega
  · rfl
  · have hle : s + 1 ≤ r := hgt
    have := hmono.monotone hle; omega

private lemma exists_block_index_ge {x : ℕ → ℕ} {n₀ m : ℕ} (hm : ultrafilterBlockBound x n₀ ≤ m) :
    ∃ r ≥ n₀, ultrafilterBlockBound x r ≤ m ∧ m < ultrafilterBlockBound x (r + 1) := by
  classical
  have hmono := strictMono_ultrafilterBlockBound x
  have hex : ∃ r : ℕ, m < ultrafilterBlockBound x (r + 1) :=
    ⟨m, lt_of_lt_of_le (Nat.lt_succ_self m) (hmono.id_le (m + 1))⟩
  let r := Nat.find hex
  have hr_lt : m < ultrafilterBlockBound x (r + 1) := Nat.find_spec hex
  have hr_le : ultrafilterBlockBound x r ≤ m := by
    cases h : r with
    | zero => simp
    | succ r' => have : ¬ m < ultrafilterBlockBound x (r' + 1) := Nat.find_min hex (by omega); omega
  have hn₀ : n₀ < r + 1 := hmono.lt_iff_lt.mp (lt_of_le_of_lt hm hr_lt)
  exact ⟨r, by omega, hr_le, hr_lt⟩

private lemma blockBound_shift_eq {x y : ℕ → ℕ} {dx dy : ℕ}
    (hbase : ultrafilterBlockBound x dx = ultrafilterBlockBound y dy)
    (hstep : ∀ n : ℕ, x (dx + n) = y (dy + n)) (n : ℕ) :
    ultrafilterBlockBound x (dx + n) = ultrafilterBlockBound y (dy + n) := by
  induction n with
  | zero => simpa using hbase
  | succ n ih =>
    rw [← add_assoc, ← add_assoc, ultrafilterBlockBound_succ, ultrafilterBlockBound_succ,
      ih, hstep n]

private lemma prefix_of_step {α : Type*} (f : ℕ → List α)
    (hstep : ∀ k, f k <+: f (k + 1)) {k m : ℕ} (hkm : k ≤ m) : f k <+: f m := by
  induction m, hkm using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ m _ ih => exact ih.trans (hstep m)

private def seqOfChain (f : ℕ → List ℕ) (i : ℕ) : ℕ := (f i).getD i 0

private lemma seqPrefix_seqOfChain (f : ℕ → List ℕ) (hlen : ∀ k, k < (f k).length)
    (hstep : ∀ k, f k <+: f (k + 1)) (k : ℕ) :
    Descriptive.seqPrefix (seqOfChain f) (f k).length = f k := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  rw [Descriptive.getElem_seqPrefix]; have hi_fk : i < (f k).length := by simpa using hi
  rcases le_total i k with hik | hki
  · simpa [seqOfChain, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen i)] using
      (prefix_of_step f hstep hik).getElem (hlen i)
  · simpa [seqOfChain, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen i)] using
      ((prefix_of_step f hstep hki).getElem hi_fk).symm

private lemma seqOfChain_apply_eq {f : ℕ → List ℕ} (hlen : ∀ k, k < (f k).length)
    (hstep : ∀ k, f k <+: f (k + 1)) {k i : ℕ} (hi : i < (f k).length) :
    seqOfChain f i = (f k)[i] := by
  have h := congrArg (fun l ↦ l[i]?) (seqPrefix_seqOfChain f hlen hstep k)
  rw [List.getElem?_eq_getElem (by simpa using hi), Descriptive.getElem_seqPrefix,
    List.getElem?_eq_getElem hi] at h
  exact Option.some.inj h

private lemma seqOfChain_append_two {f : ℕ → List ℕ} (hlen : ∀ k, k < (f k).length)
    {k : ℕ} {a b : ℕ} (heq : f (k + 1) = f k ++ [a, b])
    (hstep : ∀ j, f j <+: f (j + 1)) :
    Descriptive.seqPrefix (seqOfChain f) ((f k).length + 1) = f k ++ [a] ∧
      seqOfChain f (f k).length = a ∧ seqOfChain f ((f k).length + 1) = b := by
  have hfull : Descriptive.seqPrefix (seqOfChain f) ((f k).length + 2) = f k ++ [a, b] := by
    have hp := seqPrefix_seqOfChain f hlen hstep (k + 1)
    rwa [heq, List.length_append, List.length_cons, List.length_singleton] at hp
  have htake := congrArg (List.take ((f k).length + 1)) hfull
  rw [Descriptive.take_seqPrefix, Nat.min_eq_left (by omega)] at htake
  have htake_rhs : List.take ((f k).length + 1) (f k ++ [a, b]) = f k ++ [a] := by
    rw [show f k ++ [a, b] = (f k ++ [a]) ++ [b] by simp,
      List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  rw [htake_rhs] at htake
  have h1 := seqOfChain_apply_eq hlen hstep (k := k + 1) (i := (f k).length) (by rw [heq]; simp)
  have h2 := seqOfChain_apply_eq hlen hstep (k := k + 1) (i := (f k).length + 1) (by rw [heq]; simp)
  refine ⟨htake, ?_, ?_⟩
  · rw [h1]; simp [heq]
  · rw [h2]; simp [heq]

private lemma even_of_eq_two_mul {n k : ℕ} (h : n = 2 * k) : Even n := ⟨k, by omega⟩

private lemma odd_of_eq_two_mul_add_one {n k : ℕ} (h : n = 2 * k + 1) : Odd n := ⟨k, h⟩

private structure OnePairState (k : ℕ) where
  u : List ℕ
  v : List ℕ
  hu : u.length = 2 * k + 2
  hv : v.length = 2 * k + 3

private noncomputable def buildOnePair (σ : Descriptive.PlayerOneStrategy ℕ) :
    ∀ k : ℕ, OnePairState k
  | 0 =>
    let a₀ := σ ⟨[], even_of_eq_two_mul (k := 0) rfl⟩
    let c₀ := σ ⟨[a₀, 0], even_of_eq_two_mul (k := 1) rfl⟩
    ⟨[a₀, c₀ + 1], [a₀, 0, c₀], rfl, rfl⟩
  | k + 1 =>
    let st := buildOnePair σ k
    let a := σ ⟨st.u, even_of_eq_two_mul (k := k + 1) (by rw [st.hu]; omega)⟩
    let c := σ ⟨st.v ++ [a], even_of_eq_two_mul (k := k + 2) (by simp [st.hv]; omega)⟩
    ⟨st.u ++ [a, c], st.v ++ [a, c], by simp [st.hu]; omega, by simp [st.hv]; omega⟩

private lemma buildOnePair_shift_eq (σ : Descriptive.PlayerOneStrategy ℕ) (k : ℕ) :
    ∀ (i : ℕ) (hi : i < 2 * k),
      (buildOnePair σ k).u[i + 2]'(by rw [(buildOnePair σ k).hu]; omega) =
        (buildOnePair σ k).v[i + 3]'(by rw [(buildOnePair σ k).hv]; omega) := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    let st := buildOnePair σ k
    let a := σ ⟨st.u, even_of_eq_two_mul (k := k + 1) (by rw [st.hu]; omega)⟩
    let c := σ ⟨st.v ++ [a], even_of_eq_two_mul (k := k + 2) (by simp [st.hv]; omega)⟩
    have hu_len : i + 2 < (st.u ++ [a, c]).length := by simp [st.hu]; omega
    have hv_len : i + 3 < (st.v ++ [a, c]).length := by simp [st.hv]; omega
    suffices h : (st.u ++ [a, c])[i + 2]'hu_len = (st.v ++ [a, c])[i + 3]'hv_len from h
    rcases lt_or_ge i (2 * k) with hlt | hge
    · rw [List.getElem_append_left (by rw [st.hu]; omega),
        List.getElem_append_left (by rw [st.hv]; omega)]
      exact ih i hlt
    · rcases (by omega : i = 2 * k ∨ i = 2 * k + 1) with rfl | rfl
      · rw [List.getElem_append_right (by rw [st.hu]),
          List.getElem_append_right (by rw [st.hv])]
        simp [st.hu, st.hv]
      · rw [List.getElem_append_right (by rw [st.hu]; omega),
          List.getElem_append_right (by rw [st.hv]; omega)]
        simp [st.hu, st.hv]

private lemma not_isWinningOne_ultrafilterBlockGame {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ Filter.cofinite) (σ : Descriptive.PlayerOneStrategy ℕ) :
    ¬ Descriptive.IsWinningOne (ultrafilterBlockGame U) σ := by
  intro hσ
  let x := seqOfChain fun k ↦ (buildOnePair σ k).u
  let y := seqOfChain fun k ↦ (buildOnePair σ k).v
  have hux (j : ℕ) : j < (buildOnePair σ j).u.length := by rw [(buildOnePair σ j).hu]; omega
  have hvy (j : ℕ) : j < (buildOnePair σ j).v.length := by rw [(buildOnePair σ j).hv]; omega
  have hstU (j : ℕ) : (buildOnePair σ j).u <+: (buildOnePair σ (j + 1)).u := List.prefix_append _ _
  have hstV (j : ℕ) : (buildOnePair σ j).v <+: (buildOnePair σ (j + 1)).v := List.prefix_append _ _
  have hx_pref (k : ℕ) : Descriptive.seqPrefix x (2 * k + 2) = (buildOnePair σ k).u := by
    simpa [(buildOnePair σ k).hu] using seqPrefix_seqOfChain _ hux hstU k
  have hy_pref (k : ℕ) : Descriptive.seqPrefix y (2 * k + 3) = (buildOnePair σ k).v := by
    simpa [(buildOnePair σ k).hv] using seqPrefix_seqOfChain _ hvy hstV k
  have hx_fol : Descriptive.FollowsOne σ x := fun k ↦ by
    cases k with
    | zero => simpa [x, buildOnePair, Descriptive.seqPrefix_zero] using
        seqOfChain_apply_eq hux hstU (k := 0) (i := 0) (by simp [buildOnePair])
    | succ k =>
      obtain ⟨_, h1, _⟩ := seqOfChain_append_two hux (k := k) (by rfl) hstU
      rw [(buildOnePair σ k).hu, show 2 * k + 2 = 2 * (k + 1) by omega] at h1
      change seqOfChain (fun k ↦ (buildOnePair σ k).u) (2 * (k + 1)) = _
      rw [h1]; exact congrArg σ (Subtype.ext (hx_pref k).symm)
  have hy_fol : Descriptive.FollowsOne σ y := fun k ↦ by
    rcases k with _ | _ | k
    · simpa [y, buildOnePair, Descriptive.seqPrefix_zero] using
        seqOfChain_apply_eq hvy hstV (k := 0) (i := 0) (by simp [buildOnePair])
    · have hp2 : Descriptive.seqPrefix y 2 = [σ ⟨[], even_of_eq_two_mul (k := 0) rfl⟩, 0] := by
        have ht := congrArg (List.take 2) (hy_pref 0)
        rw [Descriptive.take_seqPrefix,
          Nat.min_eq_left (by omega)] at ht; simpa [buildOnePair] using ht
      have h2 : y (2 * 1) =
          σ ⟨[σ ⟨[], even_of_eq_two_mul (k := 0) rfl⟩, 0], even_of_eq_two_mul (k := 1) rfl⟩ := by
        have ha := seqOfChain_apply_eq hvy hstV (k := 0) (i := 2) (by simp [buildOnePair])
        simpa [y, buildOnePair] using ha
      exact h2.trans (congrArg σ (Subtype.ext hp2.symm))
    · obtain ⟨hp, _, h2⟩ := seqOfChain_append_two hvy (k := k) (by rfl) hstV
      rw [(buildOnePair σ k).hv, show 2 * k + 3 + 1 = 2 * (k + 2) by omega] at hp h2
      change seqOfChain (fun k ↦ (buildOnePair σ k).v) (2 * (k + 2)) = _
      rw [h2]; exact congrArg σ (Subtype.ext hp.symm)
  have hshift (n : ℕ) : x (n + 2) = y (n + 3) := by
    dsimp only [x, y]
    rw [seqOfChain_apply_eq hux hstU (k := n + 1) (i := n + 2)
        (by rw [(buildOnePair σ (n + 1)).hu]; omega),
      seqOfChain_apply_eq hvy hstV (k := n + 1) (i := n + 3)
        (by rw [(buildOnePair σ (n + 1)).hv]; omega)]
    exact buildOnePair_shift_eq σ (n + 1) n (by omega)
  have hbound := blockBound_shift_eq (x := x) (y := y) (dx := 2) (dy := 3)
    (by simp [ultrafilterBlockBound, hx_pref 0, hy_pref 0, buildOnePair]; omega)
    (fun n ↦ by simpa [add_comm] using hshift n)
  have hici : Set.Ici (ultrafilterBlockBound x 2) ∈ U := hU (Filter.mem_cofinite.mpr (by
    rw [show (Set.Ici (ultrafilterBlockBound x 2))ᶜ =
      Set.Iio (ultrafilterBlockBound x 2) by ext; simp]
    exact Set.finite_Iio _))
  have hinter := U.inter_sets (U.inter_sets (mem_ultrafilterBlockGame_iff.mp (hσ hx_fol))
    (mem_ultrafilterBlockGame_iff.mp (hσ hy_fol))) hici
  have hempty : ultrafilterPlayerOneSet x ∩ ultrafilterPlayerOneSet y ∩
      Set.Ici (ultrafilterBlockBound x 2) = ∅ := by
    rw [eq_empty_iff_forall_notMem]; rintro m ⟨⟨hmx, hmy⟩, hm_ge⟩
    obtain ⟨r, _, hmr_le, hmr_lt⟩ := exists_block_index_ge hm_ge
    obtain ⟨k, hkx_le, hkx_lt⟩ := mem_ultrafilterPlayerOneSet_iff.mp hmx
    obtain rfl : r = 2 * k := block_index_unique ⟨hmr_le, hmr_lt⟩ ⟨hkx_le, hkx_lt⟩
    obtain ⟨k', hk'⟩ : ∃ k', 2 * k = 2 + k' := ⟨2 * k - 2, by omega⟩
    rw [hk', hbound k'] at hkx_le
    rw [hk', show 2 + k' + 1 = 2 + (k' + 1) by omega, hbound (k' + 1)] at hkx_lt
    obtain ⟨j, hjy_le, hjy_lt⟩ := mem_ultrafilterPlayerOneSet_iff.mp hmy
    have := block_index_unique ⟨hkx_le, hkx_lt⟩ ⟨hjy_le, hjy_lt⟩; omega
  rw [hempty] at hinter; exact U.empty_notMem hinter

private structure TwoPairState (k : ℕ) where
  u : List ℕ
  v : List ℕ
  hu : u.length = 2 * k + 2
  hv : v.length = 2 * k + 1

private noncomputable def buildTwoPair (τ : Descriptive.PlayerTwoStrategy ℕ) :
    ∀ k : ℕ, TwoPairState k
  | 0 =>
    let b₀ := τ ⟨[0], odd_of_eq_two_mul_add_one (k := 0) rfl⟩
    ⟨[0, b₀], [b₀ + 1], rfl, rfl⟩
  | k + 1 =>
    let st := buildTwoPair τ k
    let b := τ ⟨st.v, odd_of_eq_two_mul_add_one (k := k) st.hv⟩
    let a := τ ⟨st.u ++ [b], odd_of_eq_two_mul_add_one (k := k + 1) (by simp [st.hu]; omega)⟩
    ⟨st.u ++ [b, a], st.v ++ [b, a], by simp [st.hu]; omega, by simp [st.hv]; omega⟩

private lemma buildTwoPair_shift_eq (τ : Descriptive.PlayerTwoStrategy ℕ) (k : ℕ) :
    ∀ (i : ℕ) (hi : i < 2 * k),
      (buildTwoPair τ k).u[i + 2]'(by rw [(buildTwoPair τ k).hu]; omega) =
        (buildTwoPair τ k).v[i + 1]'(by rw [(buildTwoPair τ k).hv]; omega) := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    let st := buildTwoPair τ k
    let b := τ ⟨st.v, odd_of_eq_two_mul_add_one (k := k) st.hv⟩
    let a := τ ⟨st.u ++ [b], odd_of_eq_two_mul_add_one (k := k + 1) (by simp [st.hu]; omega)⟩
    have hu_len : i + 2 < (st.u ++ [b, a]).length := by simp [st.hu]; omega
    have hv_len : i + 1 < (st.v ++ [b, a]).length := by simp [st.hv]; omega
    suffices h : (st.u ++ [b, a])[i + 2]'hu_len = (st.v ++ [b, a])[i + 1]'hv_len from h
    rcases lt_or_ge i (2 * k) with hlt | hge
    · rw [List.getElem_append_left (by rw [st.hu]; omega),
        List.getElem_append_left (by rw [st.hv]; omega)]
      exact ih i hlt
    · rcases (by omega : i = 2 * k ∨ i = 2 * k + 1) with rfl | rfl
      · rw [List.getElem_append_right (by rw [st.hu]),
          List.getElem_append_right (by rw [st.hv])]
        simp [st.hu, st.hv]
      · rw [List.getElem_append_right (by rw [st.hu]; omega),
          List.getElem_append_right (by rw [st.hv]; omega)]
        simp [st.hu, st.hv]

private lemma not_isWinningTwo_ultrafilterBlockGame {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ Filter.cofinite) (τ : Descriptive.PlayerTwoStrategy ℕ) :
    ¬ Descriptive.IsWinningTwo (ultrafilterBlockGame U) τ := by
  intro hτ
  let x := seqOfChain fun k ↦ (buildTwoPair τ k).u
  let y := seqOfChain fun k ↦ (buildTwoPair τ k).v
  have hux (j : ℕ) : j < (buildTwoPair τ j).u.length := by rw [(buildTwoPair τ j).hu]; omega
  have hvy (j : ℕ) : j < (buildTwoPair τ j).v.length := by rw [(buildTwoPair τ j).hv]; omega
  have hstU (j : ℕ) : (buildTwoPair τ j).u <+: (buildTwoPair τ (j + 1)).u := List.prefix_append _ _
  have hstV (j : ℕ) : (buildTwoPair τ j).v <+: (buildTwoPair τ (j + 1)).v := List.prefix_append _ _
  have hx_pref (k : ℕ) : Descriptive.seqPrefix x (2 * k + 2) = (buildTwoPair τ k).u := by
    simpa [(buildTwoPair τ k).hu] using seqPrefix_seqOfChain _ hux hstU k
  have hy_pref (k : ℕ) : Descriptive.seqPrefix y (2 * k + 1) = (buildTwoPair τ k).v := by
    simpa [(buildTwoPair τ k).hv] using seqPrefix_seqOfChain _ hvy hstV k
  have hx_fol : Descriptive.FollowsTwo τ x := fun k ↦ by
    cases k with
    | zero =>
      have hp1 : Descriptive.seqPrefix x 1 = [0] := by
        have ht := congrArg (List.take 1) (hx_pref 0)
        rw [Descriptive.take_seqPrefix,
          Nat.min_eq_left (by omega)] at ht; simpa [buildTwoPair] using ht
      have h1 : x (2 * 0 + 1) = τ ⟨[0], odd_of_eq_two_mul_add_one (k := 0) rfl⟩ := by
        have ha := seqOfChain_apply_eq hux hstU (k := 0) (i := 1) (by simp [buildTwoPair])
        simpa [x, buildTwoPair] using ha
      exact h1.trans (congrArg τ (Subtype.ext hp1.symm))
    | succ k =>
      obtain ⟨hp, _, h2⟩ := seqOfChain_append_two hux (k := k) (by rfl) hstU
      rw [(buildTwoPair τ k).hu, show 2 * k + 2 + 1 = 2 * (k + 1) + 1 by omega] at hp h2
      change seqOfChain (fun k ↦ (buildTwoPair τ k).u) (2 * (k + 1) + 1) = _
      rw [h2]; exact congrArg τ (Subtype.ext hp.symm)
  have hy_fol : Descriptive.FollowsTwo τ y := fun k ↦ by
    obtain ⟨_, h1, _⟩ := seqOfChain_append_two hvy (k := k) (by rfl) hstV
    rw [(buildTwoPair τ k).hv] at h1
    change seqOfChain (fun k ↦ (buildTwoPair τ k).v) (2 * k + 1) = _
    rw [h1]; exact congrArg τ (Subtype.ext (hy_pref k).symm)
  have hshift (n : ℕ) : x (n + 2) = y (n + 1) := by
    dsimp only [x, y]
    rw [seqOfChain_apply_eq hux hstU (k := n + 1) (i := n + 2)
        (by rw [(buildTwoPair τ (n + 1)).hu]; omega),
      seqOfChain_apply_eq hvy hstV (k := n + 1) (i := n + 1)
        (by rw [(buildTwoPair τ (n + 1)).hv]; omega)]
    exact buildTwoPair_shift_eq τ (n + 1) n (by omega)
  have hbound := blockBound_shift_eq (x := x) (y := y) (dx := 2) (dy := 1)
    (by simp [ultrafilterBlockBound, hx_pref 0, hy_pref 0, buildTwoPair])
    (fun n ↦ by simpa [add_comm] using hshift n)
  have hici : Set.Ici (ultrafilterBlockBound x 2) ∈ U := hU (Filter.mem_cofinite.mpr (by
    rw [show (Set.Ici (ultrafilterBlockBound x 2))ᶜ =
      Set.Iio (ultrafilterBlockBound x 2) by ext; simp]
    exact Set.finite_Iio _))
  have hinter := U.inter_sets (U.inter_sets
    (Ultrafilter.compl_mem_iff_notMem.mpr (fun h ↦ hτ hx_fol (mem_ultrafilterBlockGame_iff.mpr h)))
    (Ultrafilter.compl_mem_iff_notMem.mpr (fun h ↦ hτ hy_fol (mem_ultrafilterBlockGame_iff.mpr h))))
    hici
  have hempty : (ultrafilterPlayerOneSet x)ᶜ ∩ (ultrafilterPlayerOneSet y)ᶜ ∩
      Set.Ici (ultrafilterBlockBound x 2) = ∅ := by
    rw [eq_empty_iff_forall_notMem]; rintro m ⟨⟨hmx, hmy⟩, hm_ge⟩
    obtain ⟨r, _, hmr_le, hmr_lt⟩ := exists_block_index_ge hm_ge
    rcases Nat.even_or_odd' r with ⟨k, rfl | rfl⟩
    · exact hmx (mem_ultrafilterPlayerOneSet_iff.mpr ⟨k, hmr_le, hmr_lt⟩)
    · obtain ⟨k', hk'⟩ : ∃ k', 2 * k + 1 = 2 + k' := ⟨2 * k - 1, by omega⟩
      obtain ⟨j, hj⟩ : ∃ j : ℕ, 1 + k' = 2 * j := ⟨k, by omega⟩
      rw [hk', hbound k', hj] at hmr_le
      rw [hk', show 2 + k' + 1 = 2 + (k' + 1) by omega, hbound (k' + 1),
        show 1 + (k' + 1) = (1 + k') + 1 by omega, hj] at hmr_lt
      exact hmy (mem_ultrafilterPlayerOneSet_iff.mpr ⟨j, hmr_le, hmr_lt⟩)
  rw [hempty] at hinter; exact U.empty_notMem hinter

/-- **Choice Non-Determinacy via Free Ultrafilter Block Games**: for every free ultrafilter
`U : Ultrafilter ℕ` (`(U : Filter ℕ) ≤ Filter.cofinite`), `ultrafilterBlockGame U` is not
determined. -/
theorem not_isDetermined_ultrafilterBlockGame {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ Filter.cofinite) :
    ¬ Descriptive.IsDetermined (ultrafilterBlockGame U) := by
  rintro (⟨σ, hσ⟩ | ⟨τ, hτ⟩)
  · exact not_isWinningOne_ultrafilterBlockGame hU σ hσ
  · exact not_isWinningTwo_ultrafilterBlockGame hU τ hτ

/-- Non-principal formulation of `not_isDetermined_ultrafilterBlockGame`. -/
theorem not_isDetermined_ultrafilterBlockGame_of_nonprincipal {U : Ultrafilter ℕ}
    (hU : ∀ n : ℕ, U ≠ pure n) : ¬ Descriptive.IsDetermined (ultrafilterBlockGame U) :=
  not_isDetermined_ultrafilterBlockGame
    ((Ultrafilter.le_cofinite_or_eq_pure U).resolve_right (by push Not; exact hU))

/-- Concrete witness of an undetermined game on `ℕ → ℕ` using `Filter.hyperfilter ℕ`. -/
theorem exists_not_isDetermined_ultrafilterBlockGame :
    ¬ Descriptive.IsDetermined (ultrafilterBlockGame (Filter.hyperfilter ℕ)) :=
  not_isDetermined_ultrafilterBlockGame Filter.hyperfilter_le_cofinite

/-- Bridge from determinacy of `lipschitzGame` or `wadgeGame` to Wadge semi-linearity. -/
theorem wadgeSemiLinear_of_game_determined {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {X Y : Set (ℕ → A)}
    (h : Descriptive.IsDetermined (SetTheory.WadgeMeasurablePcfGen.lipschitzGame X Y) ∨
      Descriptive.IsDetermined (SetTheory.WadgeMeasurablePcfGen.wadgeGame X Y)) :
    Descriptive.WadgeReducible X Y ∨ Descriptive.WadgeReducible Y Xᶜ :=
  SetTheory.WadgeMeasurablePcfGen.wadgeSemiLinear_of_determined h

/-- Unconditional Borel Wadge semi-linear ordering on `ℕ → ℕ` and `ℕ → Bool`. -/
theorem wadgeSemiLinear_borel_baire_cantor :
    (∀ {X Y : Set (ℕ → ℕ)}, MeasurableSet X → MeasurableSet Y →
      Descriptive.WadgeReducible X Y ∨ Descriptive.WadgeReducible Y Xᶜ) ∧
    (∀ {X Y : Set (ℕ → Bool)}, MeasurableSet X → MeasurableSet Y →
      Descriptive.WadgeReducible X Y ∨ Descriptive.WadgeReducible Y Xᶜ) :=
  ⟨fun hX hY ↦ (SetTheory.WadgeMeasurablePcfGen.borel_wadgeSemiLinearOrder_baire hX hY).imp id
      Descriptive.LipschitzReducible.wadgeReducible,
   fun hX hY ↦ (SetTheory.WadgeMeasurablePcfGen.borel_wadgeSemiLinearOrder_cantor hX hY).imp id
      Descriptive.LipschitzReducible.wadgeReducible⟩

/-- Unconditional Martin–Monk well-foundedness of `<_L` and `<_W` on Borel subsets of `ℕ → A`. -/
theorem martinMonk_wellFoundedOn_borel (A : Type*) [TopologicalSpace A] [DiscreteTopology A]
    [Countable A] [MeasurableSpace (ℕ → A)] [BorelSpace (ℕ → A)] :
    { U : Set (ℕ → A) | MeasurableSet U }.WellFoundedOn Descriptive.LipschitzStrictLT ∧
      { U : Set (ℕ → A) | MeasurableSet U }.WellFoundedOn Descriptive.WadgeStrictLT :=
  ⟨SetTheory.WadgeMeasurablePcfGen.wellFoundedOn_lipschitzStrictLT_borel,
   SetTheory.WadgeMeasurablePcfGen.wellFoundedOn_wadgeStrictLT_borel⟩

/-- Concrete self-dual and non-self-dual Wadge join witness on Baire space `ℕ → ℕ`. -/
theorem wadgeJoin_nat_selfDual_witness :
    let U : Set (ℕ → ℕ) := { x | ∃ n, x n ≠ 0 }
    let J : Set (ℕ → ℕ) := SetTheory.WadgeMeasurablePcfGen.wadgeJoin (· = 0) U Uᶜ
    ¬ Descriptive.IsWadgeSelfDual U ∧ ¬ Descriptive.IsWadgeSelfDual Uᶜ ∧
      Descriptive.IsWadgeSelfDual J ∧
      Descriptive.WadgeStrictLT U J ∧ Descriptive.WadgeStrictLT Uᶜ J ∧
      (∀ Z : Set (ℕ → ℕ), Descriptive.WadgeReducible J Z ↔
        Descriptive.WadgeReducible U Z ∧ Descriptive.WadgeReducible Uᶜ Z) := by
  intro U J
  dsimp only [U, J]
  have hU := SetTheory.WadgeMeasurablePcfGen.open_nonSelfDual_witness_nat
  have hJ := SetTheory.WadgeMeasurablePcfGen.wadgeStrictLT_wadgeJoin_nat hU.2.2
  refine ⟨hU.2.2, ?_, hJ.1, hJ.2.1, hJ.2.2, fun Z ↦ ?_⟩
  · rw [SetTheory.WadgeMeasurablePcfGen.isWadgeSelfDual_compl_iff]; exact hU.2.2
  · exact SetTheory.WadgeMeasurablePcfGen.wadgeReducible_wadgeJoin_iff
      (p := (· = 0)) (a₀ := 0) (a₁ := 1) rfl (by decide)

/-- **Wadge Game, Semi-Linear Ordering, Martin–Monk Well-Foundedness, Self-Dual Join, and Choice
Non-Determinacy Principle Witness**: packages the game-theoretic Wadge/Lipschitz semi-linear
ordering on general `ℕ → A` and unconditionally on Borel sets of `ℕ → ℕ` and `ℕ → Bool`,
Martin–Monk well-foundedness for `<_L` and `<_W`, self-dual/non-self-dual join witnesses on
`ℕ → ℕ`, and Choice non-determinacy via both free ultrafilter block games and Bernstein
diagonalization. -/
theorem wadgeGame_semilinearOrdering_principle_witness :
    (∀ {A : Type*} [TopologicalSpace A] [DiscreteTopology A] (X Y : Set (ℕ → A)),
      (Descriptive.WadgeReducible X Y ↔
        ∃ τ : Descriptive.PlayerTwoStrategy (Option A),
          Descriptive.IsWinningTwo (SetTheory.WadgeMeasurablePcfGen.wadgeGame X Y) τ) ∧
      ((Descriptive.IsDetermined (SetTheory.WadgeMeasurablePcfGen.lipschitzGame X Y) ∨
          Descriptive.IsDetermined (SetTheory.WadgeMeasurablePcfGen.wadgeGame X Y)) →
        Descriptive.WadgeReducible X Y ∨ Descriptive.WadgeReducible Y Xᶜ)) ∧
    (∀ {X Y : Set (ℕ → ℕ)}, MeasurableSet X → MeasurableSet Y →
      Descriptive.WadgeReducible X Y ∨ Descriptive.WadgeReducible Y Xᶜ) ∧
    (∀ {X Y : Set (ℕ → Bool)}, MeasurableSet X → MeasurableSet Y →
      Descriptive.WadgeReducible X Y ∨ Descriptive.WadgeReducible Y Xᶜ) ∧
    ({ U : Set (ℕ → ℕ) | MeasurableSet U }.WellFoundedOn Descriptive.LipschitzStrictLT ∧
      { U : Set (ℕ → ℕ) | MeasurableSet U }.WellFoundedOn Descriptive.WadgeStrictLT ∧
      { U : Set (ℕ → Bool) | MeasurableSet U }.WellFoundedOn Descriptive.LipschitzStrictLT ∧
      { U : Set (ℕ → Bool) | MeasurableSet U }.WellFoundedOn Descriptive.WadgeStrictLT) ∧
    (∃ U J : Set (ℕ → ℕ),
      ¬ Descriptive.IsWadgeSelfDual U ∧ Descriptive.IsWadgeSelfDual J ∧
      Descriptive.WadgeStrictLT U J ∧ Descriptive.WadgeStrictLT Uᶜ J) ∧
    (∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ Filter.cofinite →
      ¬ Descriptive.IsDetermined (ultrafilterBlockGame U)) ∧
    (¬ Descriptive.IsDetermined (ultrafilterBlockGame (Filter.hyperfilter ℕ))) ∧
    (∀ {A : Type*} [Nontrivial A], ∃ X : Set (ℕ → A), ¬ Descriptive.IsDetermined X) :=
  ⟨fun _ _ ↦ ⟨SetTheory.WadgeMeasurablePcfGen.wadgeReduction_iff_playerTwoWins,
      wadgeSemiLinear_of_game_determined⟩,
    wadgeSemiLinear_borel_baire_cantor.1, wadgeSemiLinear_borel_baire_cantor.2,
    ⟨(martinMonk_wellFoundedOn_borel ℕ).1, (martinMonk_wellFoundedOn_borel ℕ).2,
     (martinMonk_wellFoundedOn_borel Bool).1, (martinMonk_wellFoundedOn_borel Bool).2⟩,
    ⟨{ x : ℕ → ℕ | ∃ n, x n ≠ 0 },
     SetTheory.WadgeMeasurablePcfGen.wadgeJoin (· = 0)
       { x : ℕ → ℕ | ∃ n, x n ≠ 0 } { x : ℕ → ℕ | ∃ n, x n ≠ 0 }ᶜ,
     wadgeJoin_nat_selfDual_witness.1, wadgeJoin_nat_selfDual_witness.2.2.1,
     wadgeJoin_nat_selfDual_witness.2.2.2.1, wadgeJoin_nat_selfDual_witness.2.2.2.2.1⟩,
    fun _ hU ↦ not_isDetermined_ultrafilterBlockGame hU,
    exists_not_isDetermined_ultrafilterBlockGame,
    fun {_} _ ↦ Descriptive.exists_not_isDetermined_of_nontrivial⟩

end SetTheory.ErdosRadoBorelDeterm
