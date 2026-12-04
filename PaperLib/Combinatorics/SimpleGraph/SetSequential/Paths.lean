module

public import PaperLib.Combinatorics.SimpleGraph.SetSequential.Basic

import PaperLib.Combinatorics.SimpleGraph.SetSequential.Obstructions
import Mathlib.Tactic.Ring

/-!
# Set-Sequential Power-of-Two Paths and Sequentially Ternary Dimensions

Complete classification (under standard Lean axioms) of set-sequential power-of-two path graphs
`pathGraph (2 ^ (n - 1))` and sequentially ternary dimensions
`PaperLib.ZMod.IsSequentiallyTernary n` over `ZMod 2`:

1. **Explicit base labelings (`namespace PaperLib.SimpleGraph`)**: `5`-dimensional and
   `6`-dimensional set-sequential labelings of `pathGraph 16`
   (`PaperLib.SimpleGraph.isSetSequentialDim_pathGraph_sixteen`,
   `PaperLib.SimpleGraph.isSetSequential_pathGraph_sixteen`) and `pathGraph 32`
   (`PaperLib.SimpleGraph.isSetSequentialDim_pathGraph_thirtyTwo`,
   `PaperLib.SimpleGraph.isSetSequential_pathGraph_thirtyTwo`) from binary code tables.
2. **Four-fold doubling step (`namespace PaperLib.SimpleGraph`)**: for every even `N ≥ 4`, an
   `m`-dimensional set-sequential labeling of `pathGraph N` lifts to an `(m + 2)`-dimensional
   set-sequential labeling of `pathGraph (4 * N)`
   (`PaperLib.SimpleGraph.isSetSequentialDim_pathGraph_four_mul`).
3. **Power-of-two path and sequentially ternary classifications (`namespace PaperLib.SimpleGraph`,
   `namespace PaperLib.ZMod`)**: `pathGraph (2 ^ (n - 1))` is `n`-dimensionally set-sequential for
   all `5 ≤ n` (`PaperLib.SimpleGraph.isSetSequentialDim_pathGraph_two_pow`,
   `PaperLib.SimpleGraph.isSetSequential_pathGraph_two_pow`), `pathGraph (2 ^ (n - 1))` (`1 ≤ n`) is
   set-sequential if and only if `n ≠ 3 ∧ n ≠ 4`
   (`PaperLib.SimpleGraph.isSetSequential_pathGraph_two_pow_iff`), and
   `PaperLib.ZMod.IsSequentiallyTernary n` holds for all `5 ≤ n`
   (`PaperLib.ZMod.isSequentiallyTernary_of_five_le`) and, among `2 ≤ n`, if and only if
   `n ≠ 3 ∧ n ≠ 4` (`PaperLib.ZMod.isSequentiallyTernary_iff_ne_three_ne_four`).

## Main declarations

- `PaperLib.SimpleGraph.isSetSequentialDim_pathGraph_sixteen`,
  `PaperLib.SimpleGraph.isSetSequential_pathGraph_sixteen`,
  `PaperLib.SimpleGraph.isSetSequentialDim_pathGraph_thirtyTwo`,
  `PaperLib.SimpleGraph.isSetSequential_pathGraph_thirtyTwo`.
- `PaperLib.SimpleGraph.isSetSequentialDim_pathGraph_four_mul`.
- `PaperLib.SimpleGraph.isSetSequentialDim_pathGraph_two_pow`,
  `PaperLib.SimpleGraph.isSetSequential_pathGraph_two_pow`,
  `PaperLib.SimpleGraph.isSetSequential_pathGraph_two_pow_iff`.
- `PaperLib.ZMod.isSequentiallyTernary_of_five_le`,
  `PaperLib.ZMod.isSequentiallyTernary_iff_ne_three_ne_four`.

## References

- B. D. Acharya and S. M. Hegde, *Set sequential graphs*, Natl. Acad. Sci. Lett. **8** (1985),
  no. 12, 387–390.
- A. R. Mehta and G. R. Vijayakumar, *A note on ternary sequences of strings of 0 and 1*, AKCE
  Int. J. Graphs Comb. **5** (2008), no. 2, 175–179.
- S. M. Hegde, *Set colorings of graphs*, European J. Combin. **30** (2009), no. 4, 986–995.
- P. N. Balister, E. Győri, and R. H. Schelp, *Coloring vertices and edges of a graph by nonempty
  subsets of a set*, European J. Combin. **32** (2011), no. 4, 533–537.
-/

public section

open _root_.Finset

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Explicit Base Labelings of `P₁₆` and `P₃₂` -/

section BasePaths

private def vecOfNat (m : ℕ) (c : Fin (2 ^ m)) : Fin m → _root_.ZMod 2 :=
  fun i ↦ if c.1.testBit i.1 then 1 else 0

private lemma vecOfNat_ne_zero {m : ℕ} {c : Fin (2 ^ m)} (hc : c.1 ≠ 0) :
    vecOfNat m c ≠ 0 := by
  intro h0
  apply hc
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.zero_testBit]
  by_cases hk : k < m
  · have hbit := congrFun h0 ⟨k, hk⟩
    dsimp [vecOfNat] at hbit
    cases hcbit : c.1.testBit k
    · rfl
    · rw [hcbit] at hbit
      exact absurd hbit (by decide)
  · have hle : 2 ^ m ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le c.2 hle)

private lemma vecOfNat_injective (m : ℕ) : Function.Injective (vecOfNat m) := by
  intro c₁ c₂ h
  ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < m
  · have hbit := congrFun h ⟨k, hk⟩
    dsimp [vecOfNat] at hbit
    cases h1 : c₁.1.testBit k <;> cases h2 : c₂.1.testBit k
    · rfl
    · rw [h1, h2] at hbit; exact absurd hbit (by decide)
    · rw [h1, h2] at hbit; exact absurd hbit (by decide)
    · rfl
  · have hle : 2 ^ m ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le c₁.2 hle),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le c₂.2 hle)]

private lemma vecOfNat_xor {m : ℕ} (a b : Fin (2 ^ m)) :
    vecOfNat m ⟨a.1 ^^^ b.1, Nat.xor_lt_two_pow a.2 b.2⟩ = vecOfNat m a + vecOfNat m b := by
  funext i
  dsimp [vecOfNat]
  rw [Nat.testBit_xor]
  cases a.1.testBit i.1 <;> cases b.1.testBit i.1 <;> decide

private def pathAllCode {N m : ℕ} (vCode : Fin N → Fin (2 ^ m))
    (k : Fin (2 * N - 1)) : Fin (2 ^ m) :=
  if hk : k.1 < N then
    vCode ⟨k.1, hk⟩
  else
    ⟨(vCode ⟨k.1 - N, by omega⟩).1 ^^^ (vCode ⟨k.1 - N + 1, by omega⟩).1,
      Nat.xor_lt_two_pow (vCode ⟨k.1 - N, by omega⟩).2 (vCode ⟨k.1 - N + 1, by omega⟩).2⟩

private def pathItemIdx {N : ℕ} : Fin N ⊕ (pathGraph N).edgeSet → Fin (2 * N - 1)
  | Sum.inl i => ⟨i.1, by omega⟩
  | Sum.inr e =>
    ⟨N + Sym2.lift ⟨fun u v : Fin N ↦ min u.1 v.1, fun _ _ ↦ min_comm _ _⟩ e.1, by
      rcases e with ⟨ed, hed⟩
      induction ed using Sym2.inductionOn with
      | _ u v =>
        have hu := u.2
        have hv := v.2
        rw [mem_edgeSet, pathGraph_adj] at hed
        dsimp
        omega⟩

private lemma pathItemIdx_injective {N : ℕ} : Function.Injective (@pathItemIdx N) := by
  rintro (i₁ | ⟨ed₁, hed₁⟩) (i₂ | ⟨ed₂, hed₂⟩) h
  · have hval := congrArg Fin.val h
    dsimp [pathItemIdx] at hval
    exact congrArg Sum.inl (Fin.ext hval)
  · have hval := congrArg Fin.val h
    dsimp [pathItemIdx] at hval
    omega
  · have hval := congrArg Fin.val h
    dsimp [pathItemIdx] at hval
    omega
  · congr 1
    ext1
    induction ed₁ using Sym2.inductionOn with
    | _ u₁ v₁ =>
      induction ed₂ using Sym2.inductionOn with
      | _ u₂ v₂ =>
        dsimp only
        have hval := congrArg Fin.val h
        dsimp [pathItemIdx] at hval
        have hmin : min u₁.1 v₁.1 = min u₂.1 v₂.1 := by omega
        rw [mem_edgeSet, pathGraph_adj] at hed₁ hed₂
        have hpair : ∀ {a b : Fin N} (hab : a.1 + 1 = b.1 ∨ b.1 + 1 = a.1),
            (s(a, b) : Sym2 (Fin N)) =
              s(⟨min a.1 b.1, by have := a.2; omega⟩,
                ⟨min a.1 b.1 + 1, by have := a.2; have := b.2; omega⟩) := by
          intro a b hab
          rcases hab with hab | hba
          · have hm : min a.1 b.1 = a.1 := Nat.min_eq_left (by omega)
            have ha : (⟨min a.1 b.1, by have := a.2; omega⟩ : Fin N) = a := Fin.ext hm
            have hb : (⟨min a.1 b.1 + 1, by have := a.2; have := b.2; omega⟩ : Fin N) = b :=
              Fin.ext (by dsimp; rw [hm]; exact hab)
            rw [ha, hb]
          · have hm : min a.1 b.1 = b.1 := Nat.min_eq_right (by omega)
            have hb : (⟨min a.1 b.1, by have := a.2; omega⟩ : Fin N) = b := Fin.ext hm
            have ha : (⟨min a.1 b.1 + 1, by have := a.2; have := b.2; omega⟩ : Fin N) = a :=
              Fin.ext (by dsimp; rw [hm]; exact hba)
            rw [hb, ha, Sym2.eq_swap]
        rw [hpair hed₁, hpair hed₂]
        have heq0 :
            (⟨min u₁.1 v₁.1, by have := u₁.2; omega⟩ : Fin N) =
              ⟨min u₂.1 v₂.1, by have := u₂.2; omega⟩ := Fin.ext hmin
        have heq1 :
            (⟨min u₁.1 v₁.1 + 1, by have := u₁.2; have := v₁.2; omega⟩ : Fin N) =
              ⟨min u₂.1 v₂.1 + 1, by have := u₂.2; have := v₂.2; omega⟩ :=
          Fin.ext (by dsimp; rw [hmin])
        rw [heq0, heq1]

private lemma combinedLabel_vecOfNat_eq {N m : ℕ} (vCode : Fin N → Fin (2 ^ m))
    (x : Fin N ⊕ (pathGraph N).edgeSet) :
    combinedLabel (pathGraph N) (fun i ↦ vecOfNat m (vCode i)) x =
      vecOfNat m (pathAllCode vCode (pathItemIdx x)) := by
  rcases x with i | ⟨ed, hed⟩
  · simp [pathItemIdx, pathAllCode]
  · induction ed using Sym2.inductionOn with
    | _ u v =>
      have hadj : (pathGraph N).Adj u v := hed
      have huv := hadj
      rw [pathGraph_adj] at huv
      rw [combinedLabel_inr, edgeSumLabel_mk (h := hadj)]
      have hnotlt : ¬ (N + min u.1 v.1 < N) := by omega
      simp only [pathItemIdx, Sym2.lift_mk, pathAllCode, hnotlt, ↓reduceDIte]
      rw [vecOfNat_xor]
      rcases huv with huv | hvu
      · have hm : min u.1 v.1 = u.1 := Nat.min_eq_left (by omega)
        have hu : (⟨N + min u.1 v.1 - N, by omega⟩ : Fin N) = u := Fin.ext (by dsimp; omega)
        have hv : (⟨N + min u.1 v.1 - N + 1, by omega⟩ : Fin N) = v := Fin.ext (by dsimp; omega)
        rw [hu, hv]
      · have hm : min u.1 v.1 = v.1 := Nat.min_eq_right (by omega)
        have hv : (⟨N + min u.1 v.1 - N, by omega⟩ : Fin N) = v := Fin.ext (by dsimp; omega)
        have hu : (⟨N + min u.1 v.1 - N + 1, by omega⟩ : Fin N) = u := Fin.ext (by dsimp; omega)
        rw [hv, hu, add_comm]

private lemma isSetSequentialDim_pathGraph_of_codes {N m : ℕ} (hN : 1 ≤ N)
    (hpow : 2 * N = 2 ^ m) (vCode : Fin N → Fin (2 ^ m))
    (invCode : Fin (2 ^ m) → Fin (2 * N - 1))
    (hne_code : ∀ k : Fin (2 * N - 1), (pathAllCode vCode k).1 ≠ 0)
    (hinv : ∀ k : Fin (2 * N - 1), invCode (pathAllCode vCode k) = k) :
    IsSetSequentialDim (pathGraph N) m := by
  have hall_inj : Function.Injective (pathAllCode vCode) :=
    Function.LeftInverse.injective hinv
  have hcard : Fintype.card (Fin N) + #(pathGraph N).edgeFinset = 2 ^ m - 1 := by
    have htree : (pathGraph N).IsTree := isTree_pathGraph.mpr (by omega)
    have hE := htree.card_edgeFinset
    rw [Fintype.card_fin] at hE ⊢
    omega
  rw [isSetSequentialDim_def]
  refine ⟨SetSequentialLabeling.ofInjective (fun i ↦ vecOfNat m (vCode i)) ?_ ?_ hcard⟩
  · intro x
    rw [combinedLabel_vecOfNat_eq]
    exact vecOfNat_ne_zero (hne_code (pathItemIdx x))
  · intro x₁ x₂ hx
    rw [combinedLabel_vecOfNat_eq, combinedLabel_vecOfNat_eq] at hx
    exact pathItemIdx_injective (hall_inj (vecOfNat_injective m hx))

private def p16Code : Fin 16 → Fin 32 :=
  ![1, 2, 4, 8, 5, 16, 7, 24, 9, 18, 14, 20, 10, 25, 22, 11]

private def p16Inv : Fin 32 → Fin 31 :=
  ![0, 0, 1, 16, 2, 4, 17, 6, 3, 8, 12, 15, 18, 19, 10, 29,
    5, 23, 9, 28, 11, 20, 14, 21, 7, 13, 26, 24, 25, 30, 27, 22]

/-- The path graph `pathGraph 16` (`P₁₆`) is `5`-dimensionally set-sequential. -/
theorem isSetSequentialDim_pathGraph_sixteen : IsSetSequentialDim (pathGraph 16) 5 :=
  isSetSequentialDim_pathGraph_of_codes (N := 16) (m := 5) (by decide) (by decide)
    p16Code p16Inv (by decide) (by decide)

/-- The path graph `pathGraph 16` (`P₁₆`) is set-sequential. -/
theorem isSetSequential_pathGraph_sixteen : IsSetSequential (pathGraph 16) :=
  (isSetSequential_iff (pathGraph 16)).mpr ⟨5, isSetSequentialDim_pathGraph_sixteen⟩

private def p32Code : Fin 32 → Fin 64 :=
  ![1, 2, 4, 8, 5, 10, 16, 7, 9, 17, 32, 11, 18, 33, 19, 35,
    20, 40, 21, 45, 27, 53, 28, 34, 29, 58, 22, 57, 31, 59, 30, 42]

private def p32Inv : Fin 64 → Fin 63 :=
  ![0, 0, 1, 32, 2, 4, 33, 7, 3, 8, 5, 11, 34, 35, 39, 36,
    6, 9, 12, 14, 16, 18, 26, 38, 40, 43, 37, 20, 22, 24, 30, 28,
    10, 13, 23, 15, 60, 61, 59, 56, 17, 53, 31, 42, 57, 19, 52, 58,
    46, 41, 45, 44, 62, 21, 51, 47, 50, 27, 25, 29, 48, 49, 54, 55]

/-- The path graph `pathGraph 32` (`P₃₂`) is `6`-dimensionally set-sequential. -/
theorem isSetSequentialDim_pathGraph_thirtyTwo : IsSetSequentialDim (pathGraph 32) 6 :=
  isSetSequentialDim_pathGraph_of_codes (N := 32) (m := 6) (by decide) (by decide)
    p32Code p32Inv (by decide) (by decide)

/-- The path graph `pathGraph 32` (`P₃₂`) is set-sequential. -/
theorem isSetSequential_pathGraph_thirtyTwo : IsSetSequential (pathGraph 32) :=
  (isSetSequential_iff (pathGraph 32)).mpr ⟨6, isSetSequentialDim_pathGraph_thirtyTwo⟩

end BasePaths

/-! ### 2. Four-Fold Doubling Step `N ↦ 4 * N` -/

section FourMul

private def ofSurjectiveLabeling {V : Type*} [Fintype V] {G : _root_.SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} (f : V → Fin m → _root_.ZMod 2)
    (hne : ∀ x, combinedLabel G f x ≠ 0)
    (hsurj : ∀ y : Fin m → _root_.ZMod 2, y ≠ 0 → ∃ x, combinedLabel G f x = y)
    (hcard : Fintype.card V + #G.edgeFinset = 2 ^ m - 1) :
    SetSequentialLabeling G m where
  toFun := f
  ne_zero := hne
  injective := by
    classical
    let g : V ⊕ G.edgeSet → {y : Fin m → _root_.ZMod 2 // y ≠ 0} :=
      fun x ↦ ⟨combinedLabel G f x, hne x⟩
    have hg_surj : Function.Surjective g := fun ⟨y, hy⟩ ↦
      let ⟨x, hx⟩ := hsurj y hy
      ⟨x, Subtype.ext hx⟩
    have hg_card : Fintype.card (V ⊕ G.edgeSet) =
        Fintype.card {y : Fin m → _root_.ZMod 2 // y ≠ 0} := by
      rw [Fintype.card_sum, _root_.SimpleGraph.card_edgeSet, hcard, Fintype.card_subtype_compl,
        Fintype.card_subtype_eq, Fintype.card_fun, _root_.ZMod.card, Fintype.card_fin]
    have hg_bij := (Fintype.bijective_iff_surjective_and_card g).mpr ⟨hg_surj, hg_card⟩
    exact fun _ _ hx ↦ hg_bij.1 (Subtype.ext hx)
  surjective := hsurj

private def suffix2 : Fin 4 → Fin 2 → _root_.ZMod 2
  | 0 => ![0, 0]
  | 1 => ![0, 1]
  | 2 => ![1, 0]
  | 3 => ![1, 1]

private lemma suffix2_eq_zero_iff (s : Fin 4) : suffix2 s = 0 ↔ s = 0 := by
  fin_cases s
  · refine ⟨fun _ ↦ rfl, fun _ ↦ funext fun j ↦ ?_⟩; fin_cases j <;> rfl
  · exact ⟨fun h ↦ absurd (congrFun h 1) (by decide), fun h ↦ absurd h (by decide)⟩
  · exact ⟨fun h ↦ absurd (congrFun h 0) (by decide), fun h ↦ absurd h (by decide)⟩
  · exact ⟨fun h ↦ absurd (congrFun h 0) (by decide), fun h ↦ absurd h (by decide)⟩

private lemma suffix2_surjective (v : Fin 2 → _root_.ZMod 2) : ∃ s : Fin 4, suffix2 s = v := by
  rcases PaperLib.ZMod.two_cases (v 0) with h0 | h0 <;>
    rcases PaperLib.ZMod.two_cases (v 1) with h1 | h1
  · refine ⟨0, funext fun j ↦ ?_⟩; fin_cases j <;> simp [suffix2, h0, h1]
  · refine ⟨1, funext fun j ↦ ?_⟩; fin_cases j <;> simp [suffix2, h0, h1]
  · refine ⟨2, funext fun j ↦ ?_⟩; fin_cases j <;> simp [suffix2, h0, h1]
  · refine ⟨3, funext fun j ↦ ?_⟩; fin_cases j <;> simp [suffix2, h0, h1]

private def bsel {α : Type*} : Bool → α → α → α
  | true, a, _ => a
  | false, _, b => b

private def xor4 (a b : Fin 4) : Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] a b

private lemma suffix2_add (a b : Fin 4) :
    suffix2 a + suffix2 b = suffix2 (xor4 a b) := by
  fin_cases a <;> fin_cases b <;> funext j <;> fin_cases j <;> decide

private def copyOf (N : ℕ) (hN : 4 ≤ N) (k : Fin (4 * N)) : Fin 4 :=
  ⟨k.1 / N, (Nat.div_lt_iff_lt_mul (by omega)).mpr k.2⟩

private lemma bsel_sub_lt {N x : ℕ} (b : Bool) (hx : x < N) :
    bsel b (N - 1 - x) x < N := by
  cases b
  · exact hx
  · dsimp [bsel]; omega

private lemma bsel_sub_sub {N x : ℕ} (b : Bool) (hx : x < N) :
    bsel b (N - 1 - bsel b (N - 1 - x) x) (bsel b (N - 1 - x) x) = x := by
  cases b
  · rfl
  · dsimp [bsel]; omega

private def locOf (N : ℕ) (hN : 4 ≤ N) (k : Fin (4 * N)) : Fin N :=
  ⟨bsel ((k.1 / N) % 2 == 0) (N - 1 - k.1 % N) (k.1 % N),
    bsel_sub_lt _ (Nat.mod_lt k.1 (by omega))⟩

private def vertAt {N : ℕ} (q : Fin 4) (x : Fin N) : Fin (4 * N) :=
  ⟨q.1 * N + bsel (q.1 % 2 == 0) (N - 1 - x.1) x.1, by
    have hq := q.2
    have hle := bsel_sub_lt (q.1 % 2 == 0) x.2
    have hmul : q.1 * N + N ≤ 4 * N := by
      have hq1 : q.1 + 1 ≤ 4 := by omega
      calc
        q.1 * N + N = (q.1 + 1) * N := by ring
        _ ≤ 4 * N := Nat.mul_le_mul_right N hq1
    omega⟩

private lemma copyOf_vertAt {N : ℕ} (hN : 4 ≤ N) (q : Fin 4) (x : Fin N) :
    copyOf N hN (vertAt q x) = q := by
  ext
  dsimp [copyOf, vertAt]
  have hr := bsel_sub_lt (q.1 % 2 == 0) x.2
  rw [add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < N), Nat.div_eq_of_lt hr, zero_add]

private lemma locOf_vertAt {N : ℕ} (hN : 4 ≤ N) (q : Fin 4) (x : Fin N) :
    locOf N hN (vertAt q x) = x := by
  ext
  have hr := bsel_sub_lt (q.1 % 2 == 0) x.2
  have hdiv : (vertAt q x).1 / N = q.1 := by
    dsimp [vertAt]
    rw [add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < N), Nat.div_eq_of_lt hr, zero_add]
  have hmod : (vertAt q x).1 % N = bsel (q.1 % 2 == 0) (N - 1 - x.1) x.1 := by
    dsimp [vertAt]
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  dsimp [locOf]
  rw [hdiv, hmod, bsel_sub_sub _ x.2]

private lemma vertAt_copyOf_locOf {N : ℕ} (hN : 4 ≤ N) (k : Fin (4 * N)) :
    vertAt (copyOf N hN k) (locOf N hN k) = k := by
  ext
  dsimp [vertAt, copyOf, locOf]
  rw [bsel_sub_sub _ (Nat.mod_lt k.1 (by omega)), Nat.mul_comm, Nat.div_add_mod]

private lemma adj_vertAt_of_adj {N : ℕ} (q : Fin 4) {x y : Fin N}
    (hxy : (pathGraph N).Adj x y) :
    (pathGraph (4 * N)).Adj (vertAt q x) (vertAt q y) := by
  rw [pathGraph_adj] at hxy ⊢
  dsimp [vertAt]
  have hx := x.2
  have hy := y.2
  cases q.1 % 2 == 0
  · dsimp [bsel]; omega
  · dsimp [bsel]; omega

private lemma adj_boundary_zero_one {N : ℕ} (hN : 4 ≤ N) :
    (pathGraph (4 * N)).Adj (vertAt 0 ⟨0, by omega⟩) (vertAt 1 ⟨0, by omega⟩) := by
  rw [pathGraph_adj]; left; change 0 * N + (N - 1 - 0) + 1 = 1 * N + 0; omega

private lemma adj_boundary_one_two {N : ℕ} (hN : 4 ≤ N) :
    (pathGraph (4 * N)).Adj (vertAt 1 ⟨N - 1, by omega⟩) (vertAt 2 ⟨N - 1, by omega⟩) := by
  rw [pathGraph_adj]; left; change 1 * N + (N - 1) + 1 = 2 * N + (N - 1 - (N - 1)); omega

private lemma adj_boundary_two_three {N : ℕ} (hN : 4 ≤ N) :
    (pathGraph (4 * N)).Adj (vertAt 2 ⟨0, by omega⟩) (vertAt 3 ⟨0, by omega⟩) := by
  rw [pathGraph_adj]; left; change 2 * N + (N - 1 - 0) + 1 = 3 * N + 0; omega

private lemma edge_cases_four_mul_succ {N : ℕ} (hN : 4 ≤ N) {a b : Fin (4 * N)}
    (hab : a.1 + 1 = b.1) :
    (∃ (q : Fin 4) (x y : Fin N), (pathGraph N).Adj x y ∧
      (s(a, b) : Sym2 (Fin (4 * N))) = s(vertAt q x, vertAt q y)) ∨
    (s(a, b) : Sym2 (Fin (4 * N))) = s(vertAt 0 ⟨0, by omega⟩, vertAt 1 ⟨0, by omega⟩) ∨
    (s(a, b) : Sym2 (Fin (4 * N))) = s(vertAt 1 ⟨N - 1, by omega⟩, vertAt 2 ⟨N - 1, by omega⟩) ∨
    (s(a, b) : Sym2 (Fin (4 * N))) = s(vertAt 2 ⟨0, by omega⟩, vertAt 3 ⟨0, by omega⟩) := by
  let q : Fin 4 := copyOf N hN a
  have hr : a.1 % N < N := Nat.mod_lt a.1 (by omega)
  have ha_eq : a.1 = q.1 * N + a.1 % N := by
    change a.1 = a.1 / N * N + a.1 % N
    rw [Nat.mul_comm (a.1 / N) N, Nat.div_add_mod]
  by_cases hr1 : a.1 % N + 1 < N
  · left
    let x : Fin N := ⟨bsel (q.1 % 2 == 0) (N - 1 - a.1 % N) (a.1 % N), bsel_sub_lt _ hr⟩
    let y : Fin N := ⟨bsel (q.1 % 2 == 0) (N - 1 - (a.1 % N + 1)) (a.1 % N + 1),
      bsel_sub_lt _ hr1⟩
    have hxy : (pathGraph N).Adj x y := by
      rw [pathGraph_adj]; dsimp [x, y]
      cases q.1 % 2 == 0
      · dsimp [bsel]; omega
      · dsimp [bsel]; omega
    have hva : vertAt q x = a := by
      ext; dsimp [vertAt, x]; rw [bsel_sub_sub _ hr, ← ha_eq]
    have hvb : vertAt q y = b := by
      ext; dsimp [vertAt, y]; rw [bsel_sub_sub _ hr1]; omega
    exact ⟨q, x, y, hxy, by rw [hva, hvb]⟩
  · right
    have hrN : a.1 % N = N - 1 := by omega
    have hq4 : ∀ t : Fin 4, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by decide
    rcases hq4 q with hq | hq | hq | hq
    · left
      have hqv : q.1 = 0 := congrArg Fin.val hq
      rw [hqv, hrN] at ha_eq
      have ha0 : a = vertAt 0 ⟨0, by omega⟩ :=
        Fin.ext (by change a.1 = 0 * N + (N - 1 - 0); omega)
      have hb0 : b = vertAt 1 ⟨0, by omega⟩ :=
        Fin.ext (by change b.1 = 1 * N + 0; omega)
      exact congrArg₂ (fun x y ↦ s(x, y)) ha0 hb0
    · right; left
      have hqv : q.1 = 1 := congrArg Fin.val hq
      rw [hqv, hrN] at ha_eq
      have ha1 : a = vertAt 1 ⟨N - 1, by omega⟩ :=
        Fin.ext (by change a.1 = 1 * N + (N - 1); omega)
      have hb1 : b = vertAt 2 ⟨N - 1, by omega⟩ :=
        Fin.ext (by change b.1 = 2 * N + (N - 1 - (N - 1)); omega)
      exact congrArg₂ (fun x y ↦ s(x, y)) ha1 hb1
    · right; right
      have hqv : q.1 = 2 := congrArg Fin.val hq
      rw [hqv, hrN] at ha_eq
      have ha2 : a = vertAt 2 ⟨0, by omega⟩ :=
        Fin.ext (by change a.1 = 2 * N + (N - 1 - 0); omega)
      have hb2 : b = vertAt 3 ⟨0, by omega⟩ :=
        Fin.ext (by change b.1 = 3 * N + 0; omega)
      exact congrArg₂ (fun x y ↦ s(x, y)) ha2 hb2
    · exfalso
      have hqv : q.1 = 3 := congrArg Fin.val hq
      rw [hqv, hrN] at ha_eq
      omega

private lemma edge_cases_four_mul {N : ℕ} (hN : 4 ≤ N) (ed : (pathGraph (4 * N)).edgeSet) :
    (∃ (q : Fin 4) (x y : Fin N), (pathGraph N).Adj x y ∧
      ed.1 = s(vertAt q x, vertAt q y)) ∨
    ed.1 = s(vertAt 0 ⟨0, by omega⟩, vertAt 1 ⟨0, by omega⟩) ∨
    ed.1 = s(vertAt 1 ⟨N - 1, by omega⟩, vertAt 2 ⟨N - 1, by omega⟩) ∨
    ed.1 = s(vertAt 2 ⟨0, by omega⟩, vertAt 3 ⟨0, by omega⟩) := by
  rcases ed with ⟨s, hs⟩
  induction s using Sym2.inductionOn with
  | _ a b =>
    dsimp only
    rw [mem_edgeSet, pathGraph_adj] at hs
    rcases hs with hab | hba
    · exact edge_cases_four_mul_succ hN hab
    · rw [Sym2.eq_swap]
      exact edge_cases_four_mul_succ hN hba

private def fourMulPref {N m : ℕ} (hN : 4 ≤ N) (L : SetSequentialLabeling (pathGraph N) m)
    (q : Fin 4) (x : Fin N) : Fin m → _root_.ZMod 2 :=
  bsel (x.1 == 0 && (q == 2 || q == 3)) (L ⟨0, by omega⟩ + L ⟨1, by omega⟩) (L x)

private lemma fourMulPref_of_ne_zero {N m : ℕ} (hN : 4 ≤ N)
    (L : SetSequentialLabeling (pathGraph N) m) (q : Fin 4) {x : Fin N} (hx0 : x.1 ≠ 0) :
    fourMulPref hN L q x = L x := by
  dsimp [fourMulPref]
  rw [beq_false_of_ne hx0]
  rfl

private def fourMulSuff {N : ℕ} (q : Fin 4) (x : Fin N) : Fin 4 :=
  bsel (x.1 == 0) (![0, 2, 0, 3] q)
    (bsel (x.1 == N - 1) (![0, 2, 3, 1] q)
      (bsel (x.1 % 2 == 0) (![0, 3, 1, 2] q) (![1, 0, 3, 2] q)))

private lemma fourMulSuff_v0 {N : ℕ} (hN : 4 ≤ N) (q : Fin 4) :
    fourMulSuff q (⟨N - 1, by omega⟩ : Fin N) = ![0, 2, 3, 1] q := by
  dsimp [fourMulSuff]
  rw [beq_false_of_ne (by omega : N - 1 ≠ 0), beq_self_eq_true]
  rfl

private lemma fourMulSuff_of_last {N : ℕ} (q : Fin 4) {x : Fin N}
    (hx0 : x.1 ≠ 0) (hxN : x.1 = N - 1) :
    fourMulSuff q x = ![0, 2, 3, 1] q := by
  dsimp [fourMulSuff]
  rw [beq_false_of_ne hx0, hxN, beq_self_eq_true]
  rfl

private lemma fourMulSuff_even {N : ℕ} (q : Fin 4) {x : Fin N}
    (hx0 : x.1 ≠ 0) (hxN : x.1 ≠ N - 1) (he : x.1 % 2 = 0) :
    fourMulSuff q x = ![0, 3, 1, 2] q := by
  dsimp [fourMulSuff]
  rw [beq_false_of_ne hx0, beq_false_of_ne hxN, he]
  rfl

private lemma fourMulSuff_odd {N : ℕ} (q : Fin 4) {x : Fin N}
    (hx0 : x.1 ≠ 0) (hxN : x.1 ≠ N - 1) (ho : x.1 % 2 ≠ 0) :
    fourMulSuff q x = ![1, 0, 3, 2] q := by
  dsimp [fourMulSuff]
  rw [beq_false_of_ne hx0, beq_false_of_ne hxN, beq_false_of_ne ho]
  rfl

private def fourMulVec {N m : ℕ} (hN : 4 ≤ N) (L : SetSequentialLabeling (pathGraph N) m)
    (q : Fin 4) (x : Fin N) : Fin (m + 2) → _root_.ZMod 2 :=
  PaperLib.ZMod.vecAppend (fourMulPref hN L q x) (suffix2 (fourMulSuff q x))

private lemma fourMulVec_add {N m : ℕ} (hN : 4 ≤ N)
    (L : SetSequentialLabeling (pathGraph N) m) (q₁ q₂ : Fin 4) (x₁ x₂ : Fin N) :
    fourMulVec hN L q₁ x₁ + fourMulVec hN L q₂ x₂ =
      PaperLib.ZMod.vecAppend (fourMulPref hN L q₁ x₁ + fourMulPref hN L q₂ x₂)
        (suffix2 (xor4 (fourMulSuff q₁ x₁) (fourMulSuff q₂ x₂))) := by
  dsimp [fourMulVec]
  rw [PaperLib.ZMod.vecAppend_add, suffix2_add]

private lemma vec_add_self_local {m : ℕ} (u : Fin m → _root_.ZMod 2) : u + u = 0 :=
  funext fun i ↦ PaperLib.ZMod.two_add_self (u i)

private lemma pathGraph_adj_mod_two {N : ℕ} {a b : Fin N} (hab : (pathGraph N).Adj a b) :
    ∃ x y : Fin N, x.1 % 2 = 0 ∧ y.1 % 2 ≠ 0 ∧ (pathGraph N).Adj x y ∧
      (s(a, b) : Sym2 (Fin N)) = s(x, y) := by
  by_cases ha : a.1 % 2 = 0
  · refine ⟨a, b, ha, ?_, hab, rfl⟩
    rw [pathGraph_adj] at hab
    omega
  · refine ⟨b, a, ?_, ha, hab.symm, Sym2.eq_swap⟩
    rw [pathGraph_adj] at hab
    omega

private lemma edgeSumLabel_of_sym2_eq {V : Type*} {G : _root_.SimpleGraph V} {m : ℕ}
    (f : V → Fin m → _root_.ZMod 2) (ed : G.edgeSet) {u v : V} (hs : ed.1 = s(u, v)) :
    edgeSumLabel G f ed = f u + f v := by
  have hadj : G.Adj u v := by
    rw [← mem_edgeSet, ← hs]
    exact ed.2
  rw [show ed = ⟨s(u, v), hadj⟩ from Subtype.ext hs, edgeSumLabel_mk]

private lemma fourMul_combinedLabel_ne_zero {N m : ℕ} (hN : 4 ≤ N)
    (L : SetSequentialLabeling (pathGraph N) m) :
    ∀ z, combinedLabel (pathGraph (4 * N))
      (fun k ↦ fourMulVec hN L (copyOf N hN k) (locOf N hN k)) z ≠ 0 := by
  let u₀ : Fin N := ⟨0, by omega⟩
  let wᵤ : Fin N := ⟨1, by omega⟩
  have hadj_uw : (pathGraph N).Adj u₀ wᵤ := by rw [pathGraph_adj]; exact Or.inl rfl
  have heu_ne : L u₀ + L wᵤ ≠ 0 := by
    simpa [edgeSumLabel_mk] using L.edgeSumLabel_ne_zero ⟨s(u₀, wᵤ), hadj_uw⟩
  let f : Fin (4 * N) → Fin (m + 2) → _root_.ZMod 2 :=
    fun k ↦ fourMulVec hN L (copyOf N hN k) (locOf N hN k)
  have hf_vert : ∀ (q : Fin 4) (x : Fin N), f (vertAt q x) = fourMulVec hN L q x := by
    intro q x; dsimp [f]; rw [copyOf_vertAt, locOf_vertAt]
  rintro (k | ed)
  · rw [combinedLabel_inl, ← vertAt_copyOf_locOf hN k]
    change f _ ≠ 0
    rw [hf_vert]
    intro h0
    have hpref := ((PaperLib.ZMod.vecAppend_eq_zero_iff _ _).mp h0).1
    dsimp [fourMulPref] at hpref
    cases hb : ((locOf N hN k).1 == 0 && (copyOf N hN k == 2 || copyOf N hN k == 3))
    · rw [hb] at hpref
      exact L.vertex_ne_zero _ hpref
    · rw [hb] at hpref
      exact heu_ne hpref
  · rw [combinedLabel_inr]
    change edgeSumLabel (pathGraph (4 * N)) f ed ≠ 0
    have hbnd_ne : ∀ {q₁ q₂ : Fin 4} {z : Fin N},
        ed.1 = s(vertAt q₁ z, vertAt q₂ z) →
        xor4 (fourMulSuff q₁ z) (fourMulSuff q₂ z) ≠ 0 →
        edgeSumLabel (pathGraph (4 * N)) f ed ≠ 0 := by
      intro q₁ q₂ z hsz hxor0 h0
      rw [edgeSumLabel_of_sym2_eq f ed hsz, hf_vert, hf_vert, fourMulVec_add] at h0
      exact hxor0
        ((suffix2_eq_zero_iff _).mp ((PaperLib.ZMod.vecAppend_eq_zero_iff _ _).mp h0).2)
    rcases edge_cases_four_mul hN ed with ⟨q, x, y, hxy, hs⟩ | hs | hs | hs
    · rw [edgeSumLabel_of_sym2_eq f ed hs, hf_vert, hf_vert, fourMulVec_add]
      intro h0
      have hpref := ((PaperLib.ZMod.vecAppend_eq_zero_iff _ _).mp h0).1
      dsimp [fourMulPref] at hpref
      cases hbx : (x.1 == 0 && (q == 2 || q == 3)) <;>
        cases hby : (y.1 == 0 && (q == 2 || q == 3))
      · rw [hbx, hby] at hpref
        exact L.edgeSumLabel_ne_zero ⟨s(x, y), hxy⟩ (by simpa [bsel, edgeSumLabel_mk] using hpref)
      · rw [hbx, hby] at hpref
        have hy0 : y.1 = 0 := of_decide_eq_true (Bool.and_eq_true_iff.mp hby).1
        have hx_eq : x = wᵤ := by
          ext; dsimp [wᵤ]; rw [pathGraph_adj] at hxy; omega
        rw [hx_eq] at hpref
        have hcancel : L wᵤ + (L u₀ + L wᵤ) = L u₀ := by
          rw [add_comm (L wᵤ), add_assoc, vec_add_self_local, add_zero]
        exact L.vertex_ne_zero u₀ (hcancel ▸ hpref)
      · rw [hbx, hby] at hpref
        have hx0 : x.1 = 0 := of_decide_eq_true (Bool.and_eq_true_iff.mp hbx).1
        have hy_eq : y = wᵤ := by
          ext; dsimp [wᵤ]; rw [pathGraph_adj] at hxy; omega
        rw [hy_eq] at hpref
        have hcancel : (L u₀ + L wᵤ) + L wᵤ = L u₀ := by
          rw [add_assoc, vec_add_self_local, add_zero]
        exact L.vertex_ne_zero u₀ (hcancel ▸ hpref)
      · exfalso
        have hx0 : x.1 = 0 := of_decide_eq_true (Bool.and_eq_true_iff.mp hbx).1
        have hy0 : y.1 = 0 := of_decide_eq_true (Bool.and_eq_true_iff.mp hby).1
        rw [pathGraph_adj] at hxy
        omega
    · exact hbnd_ne hs (by decide : xor4 0 2 ≠ 0)
    · exact hbnd_ne hs (by rw [fourMulSuff_v0 hN 1, fourMulSuff_v0 hN 2]; decide)
    · exact hbnd_ne hs (by decide : xor4 0 3 ≠ 0)

private lemma fourMul_combinedLabel_surjective {N m : ℕ} (hN : 4 ≤ N) (heven : Even N)
    (L : SetSequentialLabeling (pathGraph N) m) :
    ∀ z : Fin (m + 2) → _root_.ZMod 2, z ≠ 0 →
      ∃ item, combinedLabel (pathGraph (4 * N))
        (fun k ↦ fourMulVec hN L (copyOf N hN k) (locOf N hN k)) item = z := by
  let u₀ : Fin N := ⟨0, by omega⟩
  let wᵤ : Fin N := ⟨1, by omega⟩
  let v₀ : Fin N := ⟨N - 1, by omega⟩
  have hadj_uw : (pathGraph N).Adj u₀ wᵤ := by rw [pathGraph_adj]; exact Or.inl rfl
  have hv₀_odd : v₀.1 % 2 ≠ 0 := by
    obtain ⟨k, hk⟩ := heven; dsimp [v₀]; omega
  have hw0 : wᵤ.1 ≠ 0 := by dsimp [wᵤ]; omega
  have hwN : wᵤ.1 ≠ N - 1 := by dsimp [wᵤ]; omega
  have hw_odd : wᵤ.1 % 2 ≠ 0 := by dsimp [wᵤ]; omega
  have hv0 : v₀.1 ≠ 0 := by dsimp [v₀]; omega
  let f : Fin (4 * N) → Fin (m + 2) → _root_.ZMod 2 :=
    fun k ↦ fourMulVec hN L (copyOf N hN k) (locOf N hN k)
  have hf_vert : ∀ (q : Fin 4) (x : Fin N), f (vertAt q x) = fourMulVec hN L q x := by
    intro q x; dsimp [f]; rw [copyOf_vertAt, locOf_vertAt]
  intro z hz
  change ∃ item, combinedLabel (pathGraph (4 * N)) f item = z
  let P : Fin m → _root_.ZMod 2 := fun i ↦ z (Fin.castAdd 2 i)
  let S : Fin 2 → _root_.ZMod 2 := fun j ↦ z (Fin.natAdd m j)
  obtain ⟨s, hs_eq⟩ := suffix2_surjective S
  have hz_eq : z = PaperLib.ZMod.vecAppend P (suffix2 s) := by
    rw [hs_eq]
    funext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp [P, S]
  rw [hz_eq] at hz ⊢
  by_cases hP : P = 0
  · rw [hP] at hz ⊢
    have hs0 : s ≠ 0 := fun h0 ↦
      hz ((PaperLib.ZMod.vecAppend_eq_zero_iff _ _).mpr
        ⟨rfl, h0 ▸ (suffix2_eq_zero_iff 0).mpr rfl⟩)
    fin_cases s
    · exact absurd rfl hs0
    · refine ⟨Sum.inr ⟨s(vertAt 1 v₀, vertAt 2 v₀), adj_boundary_one_two hN⟩, ?_⟩
      rw [combinedLabel_inr, edgeSumLabel_mk, hf_vert, hf_vert, fourMulVec_add,
        fourMulPref_of_ne_zero hN L 1 hv0, fourMulPref_of_ne_zero hN L 2 hv0,
        vec_add_self_local, fourMulSuff_v0 hN 1, fourMulSuff_v0 hN 2]
      rfl
    · refine ⟨Sum.inr ⟨s(vertAt 0 u₀, vertAt 1 u₀), adj_boundary_zero_one hN⟩, ?_⟩
      rw [combinedLabel_inr, edgeSumLabel_mk, hf_vert, hf_vert, fourMulVec_add]
      change PaperLib.ZMod.vecAppend (L u₀ + L u₀) (suffix2 (xor4 0 2)) = _
      rw [vec_add_self_local]
      rfl
    · refine ⟨Sum.inr ⟨s(vertAt 2 u₀, vertAt 3 u₀), adj_boundary_two_three hN⟩, ?_⟩
      rw [combinedLabel_inr, edgeSumLabel_mk, hf_vert, hf_vert, fourMulVec_add]
      change PaperLib.ZMod.vecAppend ((L u₀ + L wᵤ) + (L u₀ + L wᵤ)) (suffix2 (xor4 0 3)) = _
      rw [vec_add_self_local]
      rfl
  · obtain ⟨itemN, hitemN⟩ := L.surjective P hP
    rw [SetSequentialLabeling.coe_toFun] at hitemN
    rw [← hitemN]
    rcases itemN with x | ⟨edN, hedN⟩
    · rw [combinedLabel_inl]
      by_cases hx0 : x.1 = 0
      · rw [show x = u₀ from Fin.ext hx0]
        fin_cases s
        · exact ⟨Sum.inl (vertAt 0 u₀), by rw [combinedLabel_inl, hf_vert]; rfl⟩
        · refine ⟨Sum.inr ⟨s(vertAt 3 u₀, vertAt 3 wᵤ), adj_vertAt_of_adj 3 hadj_uw⟩, ?_⟩
          rw [combinedLabel_inr, edgeSumLabel_mk, hf_vert, hf_vert, fourMulVec_add,
            fourMulPref_of_ne_zero hN L 3 hw0, fourMulSuff_odd 3 hw0 hwN hw_odd]
          change PaperLib.ZMod.vecAppend ((L u₀ + L wᵤ) + L wᵤ) (suffix2 (xor4 3 2)) = _
          rw [add_assoc, vec_add_self_local, add_zero]
          rfl
        · exact ⟨Sum.inl (vertAt 1 u₀), by rw [combinedLabel_inl, hf_vert]; rfl⟩
        · refine ⟨Sum.inr ⟨s(vertAt 2 u₀, vertAt 2 wᵤ), adj_vertAt_of_adj 2 hadj_uw⟩, ?_⟩
          rw [combinedLabel_inr, edgeSumLabel_mk, hf_vert, hf_vert, fourMulVec_add,
            fourMulPref_of_ne_zero hN L 2 hw0, fourMulSuff_odd 2 hw0 hwN hw_odd]
          change PaperLib.ZMod.vecAppend ((L u₀ + L wᵤ) + L wᵤ) (suffix2 (xor4 0 3)) = _
          rw [add_assoc, vec_add_self_local, add_zero]
          rfl
      · by_cases hxN : x.1 = N - 1
        · let q : Fin 4 := ![0, 3, 1, 2] s
          refine ⟨Sum.inl (vertAt q x), ?_⟩
          rw [combinedLabel_inl, hf_vert, fourMulVec, fourMulPref_of_ne_zero hN L q hx0,
            fourMulSuff_of_last q hx0 hxN]
          have hsq : (![0, 2, 3, 1] q : Fin 4) = s := by fin_cases s <;> decide
          rw [hsq]
        · by_cases hxeven : x.1 % 2 = 0
          · let q : Fin 4 := ![0, 2, 3, 1] s
            refine ⟨Sum.inl (vertAt q x), ?_⟩
            rw [combinedLabel_inl, hf_vert, fourMulVec, fourMulPref_of_ne_zero hN L q hx0,
              fourMulSuff_even q hx0 hxN hxeven]
            have hsq : (![0, 3, 1, 2] q : Fin 4) = s := by fin_cases s <;> decide
            rw [hsq]
          · let q : Fin 4 := ![1, 0, 3, 2] s
            refine ⟨Sum.inl (vertAt q x), ?_⟩
            rw [combinedLabel_inl, hf_vert, fourMulVec, fourMulPref_of_ne_zero hN L q hx0,
              fourMulSuff_odd q hx0 hxN hxeven]
            have hsq : (![1, 0, 3, 2] q : Fin 4) = s := by fin_cases s <;> decide
            rw [hsq]
    · induction edN using Sym2.inductionOn with
      | _ a b =>
        obtain ⟨x, y, hxeven, hyodd, hxy, hs_ab⟩ := pathGraph_adj_mod_two hedN
        rw [combinedLabel_inr, edgeSumLabel_of_sym2_eq L ⟨s(a, b), hedN⟩ hs_ab]
        have hy0 : y.1 ≠ 0 := by omega
        have hxN : x.1 ≠ N - 1 := fun hN1 ↦ hv₀_odd (by simpa [v₀, hN1] using hxeven)
        by_cases hx0 : x.1 = 0
        · have hxu : x = u₀ := Fin.ext hx0
          have hyw : y = wᵤ := by
            ext; dsimp [wᵤ]; rw [pathGraph_adj] at hxy; omega
          rw [hxu, hyw]
          fin_cases s
          · exact ⟨Sum.inl (vertAt 2 u₀), by rw [combinedLabel_inl, hf_vert]; rfl⟩
          · refine ⟨Sum.inr ⟨s(vertAt 0 u₀, vertAt 0 wᵤ), adj_vertAt_of_adj 0 hadj_uw⟩, ?_⟩
            rw [combinedLabel_inr, edgeSumLabel_mk, hf_vert, hf_vert, fourMulVec_add,
              fourMulPref_of_ne_zero hN L 0 hw0, fourMulSuff_odd 0 hw0 hwN hw_odd]
            rfl
          · refine ⟨Sum.inr ⟨s(vertAt 1 u₀, vertAt 1 wᵤ), adj_vertAt_of_adj 1 hadj_uw⟩, ?_⟩
            rw [combinedLabel_inr, edgeSumLabel_mk, hf_vert, hf_vert, fourMulVec_add,
              fourMulPref_of_ne_zero hN L 1 hw0, fourMulSuff_odd 1 hw0 hwN hw_odd]
            rfl
          · exact ⟨Sum.inl (vertAt 3 u₀), by rw [combinedLabel_inl, hf_vert]; rfl⟩
        · by_cases hyN : y.1 = N - 1
          · refine ⟨Sum.inr ⟨s(vertAt s x, vertAt s y), adj_vertAt_of_adj s hxy⟩, ?_⟩
            rw [combinedLabel_inr, edgeSumLabel_mk, hf_vert, hf_vert, fourMulVec_add,
              fourMulPref_of_ne_zero hN L s hx0, fourMulPref_of_ne_zero hN L s hy0,
              fourMulSuff_even s hx0 hxN hxeven, fourMulSuff_of_last s hy0 hyN]
            have hxor : ∀ t : Fin 4, xor4 (![0, 3, 1, 2] t) (![0, 2, 3, 1] t) = t := by decide
            rw [hxor s]
          · let q : Fin 4 := ![3, 0, 2, 1] s
            refine ⟨Sum.inr ⟨s(vertAt q x, vertAt q y), adj_vertAt_of_adj q hxy⟩, ?_⟩
            rw [combinedLabel_inr, edgeSumLabel_mk, hf_vert, hf_vert, fourMulVec_add,
              fourMulPref_of_ne_zero hN L q hx0, fourMulPref_of_ne_zero hN L q hy0,
              fourMulSuff_even q hx0 hxN hxeven, fourMulSuff_odd q hy0 hyN hyodd]
            have hxor : ∀ t : Fin 4,
                xor4 (![0, 3, 1, 2] (![3, 0, 2, 1] t))
                  (![1, 0, 3, 2] (![3, 0, 2, 1] t)) = t := by decide
            rw [hxor s]

/-- **Four-fold doubling step for set-sequential even paths**: for every even `N ≥ 4`, if
`pathGraph N` is `m`-dimensionally set-sequential, then `pathGraph (4 * N)` is
`(m + 2)`-dimensionally set-sequential. -/
theorem isSetSequentialDim_pathGraph_four_mul {N m : ℕ} (hN : 4 ≤ N) (heven : Even N)
    (hG : IsSetSequentialDim (pathGraph N) m) :
    IsSetSequentialDim (pathGraph (4 * N)) (m + 2) := by
  obtain ⟨L⟩ := (isSetSequentialDim_def (pathGraph N) m).mp hG
  have hcard : Fintype.card (Fin (4 * N)) + #(pathGraph (4 * N)).edgeFinset =
      2 ^ (m + 2) - 1 := by
    have hcardN := hG.card_eq
    have hEN := (isTree_pathGraph.mpr (by omega : N ≠ 0)).card_edgeFinset
    have hE4 := (isTree_pathGraph.mpr (by omega : 4 * N ≠ 0)).card_edgeFinset
    have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [Fintype.card_fin] at hcardN hEN hE4 ⊢
    have hpow2 : 2 ^ (m + 2) = 4 * 2 ^ m := by ring
    omega
  exact (isSetSequentialDim_def (pathGraph (4 * N)) (m + 2)).mpr
    ⟨ofSurjectiveLabeling (fun k ↦ fourMulVec hN L (copyOf N hN k) (locOf N hN k))
      (fourMul_combinedLabel_ne_zero hN L) (fourMul_combinedLabel_surjective hN heven L) hcard⟩

end FourMul

/-! ### 3. Classification of Power-of-Two Paths -/

section Classification

private lemma isSetSequentialDim_pathGraph_two_pow_add_five :
    ∀ k : ℕ, IsSetSequentialDim (pathGraph (2 ^ (k + 4))) (k + 5)
  | 0 => isSetSequentialDim_pathGraph_sixteen
  | 1 => isSetSequentialDim_pathGraph_thirtyTwo
  | k + 2 => by
    have ih := isSetSequentialDim_pathGraph_two_pow_add_five k
    have hN : 4 ≤ 2 ^ (k + 4) := by
      have h16 : (2 : ℕ) ^ 4 ≤ 2 ^ (k + 4) :=
        Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
      omega
    have heven : Even (2 ^ (k + 4)) := ⟨2 ^ (k + 3), by ring⟩
    have hstep := isSetSequentialDim_pathGraph_four_mul hN heven ih
    have hpow : 4 * 2 ^ (k + 4) = 2 ^ (k + 2 + 4) := by ring
    rwa [hpow] at hstep

/-- For every `n ≥ 5`, the power-of-two path graph `pathGraph (2 ^ (n - 1))` is `n`-dimensionally
set-sequential. -/
theorem isSetSequentialDim_pathGraph_two_pow {n : ℕ} (hn : 5 ≤ n) :
    IsSetSequentialDim (pathGraph (2 ^ (n - 1))) n := by
  have h1 : n - 1 = (n - 5) + 4 := by omega
  have h2 : n = (n - 5) + 5 := by omega
  rw [h1, h2]
  exact isSetSequentialDim_pathGraph_two_pow_add_five (n - 5)

/-- For every `n ≥ 5`, the power-of-two path graph `pathGraph (2 ^ (n - 1))` is set-sequential. -/
theorem isSetSequential_pathGraph_two_pow {n : ℕ} (hn : 5 ≤ n) :
    IsSetSequential (pathGraph (2 ^ (n - 1))) :=
  (isSetSequential_iff (pathGraph (2 ^ (n - 1)))).mpr ⟨n, isSetSequentialDim_pathGraph_two_pow hn⟩

/-- **Classification of set-sequential power-of-two path graphs**: for every `n ≥ 1`,
`pathGraph (2 ^ (n - 1))` is set-sequential if and only if `n ≠ 3` and `n ≠ 4`. -/
theorem isSetSequential_pathGraph_two_pow_iff {n : ℕ} (hn : 1 ≤ n) :
    IsSetSequential (pathGraph (2 ^ (n - 1))) ↔ n ≠ 3 ∧ n ≠ 4 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro rfl
      exact not_isSetSequential_pathGraph_four h
    · rintro rfl
      exact not_isSetSequential_pathGraph_eight h
  · rintro ⟨hne3, hne4⟩
    by_cases hn5 : 5 ≤ n
    · exact isSetSequential_pathGraph_two_pow hn5
    · have h12 : n = 1 ∨ n = 2 := by omega
      rcases h12 with rfl | rfl
      · exact isSetSequential_pathGraph_one
      · exact isSetSequential_pathGraph_two

end Classification

end PaperLib.SimpleGraph

/-! ### 4. Classification of Sequentially Ternary Dimensions -/

namespace PaperLib.ZMod

open _root_.SimpleGraph

/-- Every integer `n ≥ 5` is sequentially ternary over `ZMod 2`. -/
theorem isSequentiallyTernary_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    IsSequentiallyTernary n :=
  (PaperLib.SimpleGraph.isSequentiallyTernary_iff_isSetSequentialDim_pathGraph n (by omega)).mpr
    (PaperLib.SimpleGraph.isSetSequentialDim_pathGraph_two_pow hn)

/-- **Classification of sequentially ternary dimensions**: for every `n ≥ 2`,
`PaperLib.ZMod.IsSequentiallyTernary n` holds if and only if `n ≠ 3` and `n ≠ 4`. -/
theorem isSequentiallyTernary_iff_ne_three_ne_four {n : ℕ} (hn : 2 ≤ n) :
    IsSequentiallyTernary n ↔ n ≠ 3 ∧ n ≠ 4 := by
  constructor
  · intro h
    have hdim :=
      (PaperLib.SimpleGraph.isSequentiallyTernary_iff_isSetSequentialDim_pathGraph n (by omega)).mp
        h
    have hss : PaperLib.SimpleGraph.IsSetSequential (pathGraph (2 ^ (n - 1))) :=
      (PaperLib.SimpleGraph.isSetSequential_iff (pathGraph (2 ^ (n - 1)))).mpr ⟨n, hdim⟩
    exact (PaperLib.SimpleGraph.isSetSequential_pathGraph_two_pow_iff (by omega)).mp hss
  · rintro ⟨hne3, hne4⟩
    by_cases hn5 : 5 ≤ n
    · exact isSequentiallyTernary_of_five_le hn5
    · have hn2 : n = 2 := by omega
      subst hn2
      rw [PaperLib.SimpleGraph.isSequentiallyTernary_iff_isSetSequentialDim_pathGraph 2 (by decide)]
      obtain ⟨m, hm⟩ :=
        (PaperLib.SimpleGraph.isSetSequential_iff (pathGraph 2)).mp
          PaperLib.SimpleGraph.isSetSequential_pathGraph_two
      have htree : (pathGraph 2).IsTree := isTree_pathGraph.mpr (by decide : 2 ≠ 0)
      have hm2 : m = 2 := hm.tree_dim_eq htree (by simp : Fintype.card (Fin 2) = 2 ^ 1)
      subst hm2
      exact hm

end PaperLib.ZMod
