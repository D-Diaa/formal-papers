module

public import PaperLib.Combinatorics.SignedPermutation.Coxeter
public import PaperLib.Combinatorics.SignedPermutation.EulerianPolynomial
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.PowerSeries.WellKnown

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `r`-Colored Permutations, Colored Eulerian Polynomials, and the Type-B Descent Bridge

This module develops the combinatorial theory of `r`-colored permutations
(`Combinatorics.ColoredPerm`), Steingrímsson's linear order and descent statistic, the `r`-colored
Eulerian numbers and polynomials (`Combinatorics.coloredEulerianNumber` and
`Combinatorics.coloredEulerianPoly`), and the Type-B descent bridge for `SignedPerm`.

All results are proved under standard Lean axioms. We establish:

* the bundled type `Combinatorics.ColoredPerm r n` with cardinality `r ^ n * n!`, Steingrímsson's
  strict linear order `Combinatorics.steingrimssonLt`, and the descent statistic
  `ColoredPerm.IsDescentAt`, `ColoredPerm.descentSet`, and `ColoredPerm.descentCount`;
* the Stanley–Worpitzky bars-and-stars identity
  `∑ j ∈ Finset.range (n + 1), coloredEulerianNumber r n j * (k + n - j).choose n = (r * k + 1)^n`,
  the formal power series identity
  `(1 - X) ^ (n + 1) * ∑ k, (r * k + 1) ^ n X ^ k = coloredEulerianPoly R r n`, and the
  differential recurrence for `coloredEulerianPoly R r (n + 1)` over any commutative ring `R`;
* the Type-B Coxeter right-descent statistic on `SignedPerm n` (`SignedPerm.IsDescentAt`,
  `SignedPerm.descentSet`, `SignedPerm.descentCount`) and the Type-B bridge identifying
  `coloredEulerianNumber 2 n k`, `Nat.eulerianNumberB n k`, and the number of signed permutations
  in `SignedPerm n` with `k` Type-B descents, together with concrete witnesses.

## Main declarations

* `Combinatorics.ColoredPerm`, `Combinatorics.ColoredPerm.equivProd`,
  `Combinatorics.card_coloredPerm`:
  `r`-colored permutations and their enumeration `r ^ n * n!`.
* `Combinatorics.steingrimssonLt`, `Combinatorics.steingrimssonLt_def`,
  `Combinatorics.steingrimssonLt_iff`, `Combinatorics.instDecidableRelSteingrimssonLt`,
  `Combinatorics.steingrimssonLt_irrefl`, `Combinatorics.steingrimssonLt_trans`,
  `Combinatorics.steingrimssonLt_trichotomy`:
  Steingrímsson's strict linear order on `Fin n × Fin r`.
* `Combinatorics.ColoredPerm.letter`, `Combinatorics.ColoredPerm.IsDescentAt`,
  `Combinatorics.ColoredPerm.descentSet`, `Combinatorics.ColoredPerm.descentCount`,
  `Combinatorics.ColoredPerm.descentCount_le`:
  Steingrímsson descents on `ColoredPerm r n`.
* `Combinatorics.coloredEulerianNumber`, `Combinatorics.coloredEulerianNumber_zero_zero`,
  `Combinatorics.coloredEulerianNumber_eq_zero_of_lt`,
  `Combinatorics.sum_coloredEulerianNumber`,
  `Combinatorics.sum_coloredEulerianNumber_mul_choose`:
  `r`-colored Eulerian numbers and Stanley–Worpitzky identity.
* `Combinatorics.coloredEulerianPoly`, `Combinatorics.coeff_coloredEulerianPoly`,
  `Combinatorics.coloredEulerianPoly_zero`,
  `Combinatorics.one_sub_X_pow_mul_sum_mul_add_one_pow`,
  `Combinatorics.coloredEulerianPoly_succ`,
  `Combinatorics.coloredEulerianNumber_two`, `Combinatorics.coloredEulerianPoly_two`:
  `r`-colored Eulerian polynomials, generating series, differential recurrence, and `r = 2` bridge.
* `SignedPerm.IsDescentAt`, `SignedPerm.isDescentAt_iff_isRightDescent`,
  `SignedPerm.descentSet`, `SignedPerm.descentCount`, `SignedPerm.descentCount_le`,
  `SignedPerm.card_filter_descentCount_eq_eulerianNumberB`,
  `SignedPerm.card_filter_descentCount_eq_coloredEulerianNumber`:
  Type-B Coxeter descent statistic on `SignedPerm n` and its Eulerian enumeration.
-/

public section

/-! ### Private combinatorial and power-series helpers -/

section PrivateHelpers

private theorem eq_of_strictMono_of_range_eq {α : Type*} [LinearOrder α] {n : ℕ}
    {u v : Fin n → α} (hu : StrictMono u) (hv : StrictMono v)
    (hrange : ∀ x, (∃ i, u i = x) ↔ (∃ j, v j = x)) : u = v := by
  funext i
  suffices ∀ (m : ℕ) (hm : m < n), u ⟨m, hm⟩ = v ⟨m, hm⟩ from this i.1 i.isLt
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    have hle₁ : v ⟨m, hm⟩ ≤ u ⟨m, hm⟩ := by
      rcases (hrange (u ⟨m, hm⟩)).mp ⟨⟨m, hm⟩, rfl⟩ with ⟨k, hk⟩
      by_cases hkm : k.1 < m
      · exfalso
        have hlt : u k < u ⟨m, hm⟩ := hu hkm
        rw [← hk, ← ih k.1 hkm k.isLt] at hlt
        exact lt_irrefl _ hlt
      · exact hk ▸ hv.monotone (by change m ≤ k.1; omega)
    have hle₂ : u ⟨m, hm⟩ ≤ v ⟨m, hm⟩ := by
      rcases (hrange (v ⟨m, hm⟩)).mpr ⟨⟨m, hm⟩, rfl⟩ with ⟨k, hk⟩
      by_cases hkm : k.1 < m
      · exfalso
        have hlt : v k < v ⟨m, hm⟩ := hv hkm
        rw [← hk, ih k.1 hkm k.isLt] at hlt
        exact lt_irrefl _ hlt
      · exact hk ▸ hu.monotone (by change m ≤ k.1; omega)
    exact le_antisymm hle₂ hle₁

private theorem strictMono_of_step {α : Type*} [Preorder α] {n : ℕ} {f : Fin n → α}
    (h : ∀ (i : Fin n) (hi : i.1 + 1 < n), f i < f ⟨i.1 + 1, hi⟩) : StrictMono f := by
  intro i j hij
  have hchain : ∀ (d : ℕ) (hd : i.1 + d < n), 0 < d → f i < f ⟨i.1 + d, hd⟩ := by
    intro d
    induction d with
    | zero => intro _ h0; omega
    | succ d ih =>
      intro hd _
      cases d with
      | zero => exact h i hd
      | succ d => exact (ih (by omega) (Nat.succ_pos d)).trans (h ⟨i.1 + d + 1, by omega⟩ hd)
  have hlt : i.1 < j.1 := hij
  have hres := hchain (j.1 - i.1) (by omega) (by omega)
  have heq : (⟨i.1 + (j.1 - i.1), by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
  rwa [heq] at hres

private theorem tuple_sort_eq_of_strictMono {α : Type*} [LinearOrder α] {n : ℕ}
    {key : Fin n → α} (hkey : Function.Injective key) {π : Equiv.Perm (Fin n)}
    (hπ : StrictMono (key ∘ π)) : Tuple.sort key = π := by
  have hsort : StrictMono (key ∘ Tuple.sort key) :=
    (Tuple.monotone_sort key).strictMono_of_injective (hkey.comp (Tuple.sort key).injective)
  have hfun : key ∘ Tuple.sort key = key ∘ π :=
    eq_of_strictMono_of_range_eq hsort hπ fun x ↦
      ⟨fun ⟨i, hi⟩ ↦ ⟨π.symm (Tuple.sort key i), by simpa using hi⟩,
       fun ⟨i, hi⟩ ↦ ⟨(Tuple.sort key).symm (π i), by simpa using hi⟩⟩
  ext i; exact congrArg Fin.val (hkey (congrFun hfun i))

private theorem strictMono_fin_add_le {n N : ℕ} {e : Fin n → Fin N} (he : StrictMono e) :
    ∀ (d : ℕ) (i j : Fin n), i.1 + d = j.1 → (e i).1 + d ≤ (e j).1 := by
  intro d; induction d with
  | zero => intro i j hij; have : i = j := Fin.ext (by omega); subst this; omega
  | succ d ih =>
    intro i j hij
    have h1 := ih i ⟨i.1 + d, by omega⟩ rfl
    have h2 : (e ⟨i.1 + d, by omega⟩).1 < (e j).1 := he (by change i.1 + d < j.1; omega)
    omega

private theorem card_monotone_fin (n m : ℕ) :
    Nat.card { g : Fin n → Fin (m + 1) // Monotone g } = (m + n).choose n := by
  have h1 : Nat.card { g : Fin n → Fin (m + 1) // Monotone g } =
      Nat.card { e : Fin n → Fin (m + n) // StrictMono e } := by
    refine Nat.card_congr
      { toFun := fun g ↦ ⟨fun i ↦ ⟨(g.1 i).1 + i.1, by omega⟩, fun i j hij ↦ by
          have hle : (g.1 i).1 ≤ (g.1 j).1 := g.2 hij.le
          have : i.1 < j.1 := hij
          change (g.1 i).1 + i.1 < (g.1 j).1 + j.1; omega⟩
        invFun := fun e ↦ ⟨fun i ↦ ⟨(e.1 i).1 - i.1, by
            have hi := i.isLt
            have hlast := strictMono_fin_add_le e.2 (n - 1 - i.1) i ⟨n - 1, by omega⟩
              (by dsimp only; omega)
            have hlt := (e.1 ⟨n - 1, by omega⟩).isLt
            omega⟩, fun i j hij ↦ by
            have hi := i.isLt; have hj := j.isLt; have hij' : i.1 ≤ j.1 := hij
            have hstep := strictMono_fin_add_le e.2 (j.1 - i.1) i j (by omega)
            have hge := strictMono_fin_add_le e.2 i.1 ⟨0, by omega⟩ i (by dsimp only; omega)
            change (e.1 i).1 - i.1 ≤ (e.1 j).1 - j.1; omega⟩
        left_inv := fun g ↦ by ext i; dsimp only; omega
        right_inv := fun e ↦ by
          ext i; dsimp only; have hi := i.isLt
          have hge := strictMono_fin_add_le e.2 i.1 ⟨0, by omega⟩ i (by dsimp only; omega)
          omega }
  rw [h1]
  have h2 : Nat.card { e : Fin n → Fin (m + n) // StrictMono e } =
      ((Finset.univ : Finset (Fin (m + n))).powersetCard n).card := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun e ↦ ⟨Finset.univ.image e.1, Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ e.2.injective]; simp⟩⟩
        invFun := fun s ↦ ⟨s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2,
          (s.1.orderEmbOfFin _).strictMono⟩
        left_inv := fun e ↦ by
          ext : 1
          have hcard : (Finset.univ.image e.1).card = n := by
            rw [Finset.card_image_of_injective _ e.2.injective]; simp
          refine eq_of_strictMono_of_range_eq
            ((Finset.univ.image e.1).orderEmbOfFin hcard).strictMono e.2 fun x ↦ ?_
          constructor
          · rintro ⟨i, rfl⟩
            rcases Finset.mem_image.mp (Finset.orderEmbOfFin_mem _ hcard i) with ⟨j, _, hj⟩
            exact ⟨j, hj⟩
          · rintro ⟨j, rfl⟩
            have hmem : e.1 j ∈ Set.range ((Finset.univ.image e.1).orderEmbOfFin hcard) := by
              rw [Finset.range_orderEmbOfFin]
              exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
            exact hmem
        right_inv := fun s ↦ by
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          change x ∈ Set.range (s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2) ↔ x ∈ s.1
          rw [Finset.range_orderEmbOfFin]; rfl }
  rw [h2, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private def IsRightJump {n : ℕ} (D : Fin n → Prop) (k : ℕ) (q : Fin n → ℕ) : Prop :=
  Monotone q ∧ (∀ i : Fin n, q i ≤ k) ∧
    (∀ (i : Fin n) (h : i.1 + 1 < n), D i → q i < q ⟨i.1 + 1, h⟩) ∧
    (∀ i : Fin n, i.1 + 1 = n → D i → q i < k)

private def prefixCount {n : ℕ} (D : Fin n → Prop) [DecidablePred D] (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ j < i ∧ D j).card

private theorem prefixCount_zero {n : ℕ} (D : Fin n → Prop) [DecidablePred D] (h : 0 < n) :
    prefixCount D ⟨0, h⟩ = 0 := by
  rw [prefixCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _ ⟨hlt, _⟩; have : j.1 < 0 := hlt; omega

private theorem prefixCount_succ {n : ℕ} (D : Fin n → Prop) [DecidablePred D]
    (i : Fin n) (h : i.1 + 1 < n) :
    prefixCount D ⟨i.1 + 1, h⟩ = prefixCount D i + if D i then 1 else 0 := by
  rw [prefixCount, prefixCount]
  by_cases hD : D i
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hD hn)]
    have heq :
        (Finset.univ.filter fun j : Fin n ↦ j < ⟨i.1 + 1, h⟩ ∧ D j) =
          insert i (Finset.univ.filter fun j : Fin n ↦ j < i ∧ D j) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
        Fin.ext_iff]
      constructor
      · rintro ⟨hj, hDj⟩
        by_cases hji : j.1 = i.1
        · exact Or.inl hji
        · exact Or.inr ⟨by omega, hDj⟩
      · rintro (hji | ⟨hj, hDj⟩)
        · exact ⟨by omega, (Fin.ext hji) ▸ hD⟩
        · exact ⟨by omega, hDj⟩
    rw [heq, Finset.card_insert_of_notMem]; simp
  · rw [ite_eq_right_iff.mpr (fun hd ↦ absurd hd hD), add_zero]
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    exact ⟨fun ⟨hj, hDj⟩ ↦ ⟨by by_contra hge; exact hD ((Fin.ext (by omega) : j = i) ▸ hDj), hDj⟩,
      fun ⟨hj, hDj⟩ ↦ ⟨by omega, hDj⟩⟩

private theorem prefixCount_le_of_rightJump {n k : ℕ} {D : Fin n → Prop} [DecidablePred D]
    {q : Fin n → ℕ} (hq : IsRightJump D k q) : ∀ i : Fin n, prefixCount D i ≤ q i := by
  intro i
  suffices ∀ (m : ℕ) (hm : m < n), prefixCount D ⟨m, hm⟩ ≤ q ⟨m, hm⟩ from this i.1 i.isLt
  intro m; induction m with
  | zero => intro hm; rw [prefixCount_zero D hm]; exact Nat.zero_le _
  | succ m ih =>
    intro hm; have hm' : m < n := by omega
    have hprev := ih hm'
    rw [prefixCount_succ D ⟨m, hm'⟩ hm]
    split_ifs with hD
    · have hlt := hq.2.2.1 ⟨m, hm'⟩ hm hD; dsimp only at hlt; omega
    · have hle : q ⟨m, hm'⟩ ≤ q ⟨m + 1, hm⟩ := hq.1 (by change m ≤ m + 1; omega); omega

private theorem sub_prefixCount_mono {n k : ℕ} {D : Fin n → Prop} [DecidablePred D]
    {q : Fin n → ℕ} (hq : IsRightJump D k q) :
    Monotone (fun i : Fin n ↦ q i - prefixCount D i) := by
  intro i j hij
  have hstep :
      ∀ (r : ℕ) (hr : i.1 + r < n),
        q i - prefixCount D i ≤ q ⟨i.1 + r, hr⟩ - prefixCount D ⟨i.1 + r, hr⟩ := by
    intro r; induction r with
    | zero => intro _; exact le_rfl
    | succ r ih =>
      intro hr; have hr' : i.1 + r < n := by omega
      let a : Fin n := ⟨i.1 + r, hr'⟩
      let b : Fin n := ⟨i.1 + (r + 1), hr⟩
      have hb : (⟨a.1 + 1, by dsimp [a]; omega⟩ : Fin n) = b := Fin.ext (by dsimp [a, b]; omega)
      have h1 : q i - prefixCount D i ≤ q a - prefixCount D a := ih hr'
      have hpc := prefixCount_succ D a (by dsimp [a]; omega)
      rw [hb] at hpc
      have hge1 := prefixCount_le_of_rightJump hq a
      have hge2 := prefixCount_le_of_rightJump hq b
      change q i - prefixCount D i ≤ q b - prefixCount D b
      split_ifs at hpc with hD
      · have hlt := hq.2.2.1 a (by dsimp [a]; omega) hD; rw [hb] at hlt; omega
      · have hmon : q a ≤ q b := hq.1 (by change i.1 + r ≤ i.1 + (r + 1); omega); omega
  have hij' : i.1 ≤ j.1 := hij
  have hres := hstep (j.1 - i.1) (by omega)
  have heq : (⟨i.1 + (j.1 - i.1), by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
  rwa [heq] at hres

private theorem prefixCount_last_add {n : ℕ} (D : Fin n → Prop) [DecidablePred D] (hn : 0 < n) :
    prefixCount D ⟨n - 1, by omega⟩ + (if D ⟨n - 1, by omega⟩ then 1 else 0) =
      (Finset.univ.filter D).card := by
  let last : Fin n := ⟨n - 1, by omega⟩
  rw [prefixCount]
  by_cases hD : D last
  · rw [ite_eq_left_iff.mpr (fun hn' ↦ absurd hD hn')]
    have heq :
        Finset.univ.filter D =
          insert last (Finset.univ.filter fun j : Fin n ↦ j < last ∧ D j) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
        Fin.ext_iff, last]
      constructor
      · intro hDj
        by_cases hjl : j.1 = n - 1
        · exact Or.inl hjl
        · exact Or.inr ⟨by omega, hDj⟩
      · rintro (hjl | ⟨_, hDj⟩)
        · exact (Fin.ext (by dsimp [last]; exact hjl) : j = last) ▸ hD
        · exact hDj
    have hnotmem : last ∉ Finset.univ.filter (fun j : Fin n ↦ j < last ∧ D j) := by simp
    rw [heq, Finset.card_insert_of_notMem hnotmem]
  · rw [ite_eq_right_iff.mpr (fun hd ↦ absurd hd hD), add_zero]
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    refine ⟨fun h ↦ h.2, fun hDj ↦ ⟨?_, hDj⟩⟩
    by_contra hge
    exact hD ((Fin.ext (by dsimp [last]; omega) : j = last) ▸ hDj)

private theorem card_rightJump {n k : ℕ} (D : Fin n → Prop) [DecidablePred D] :
    Nat.card { q : Fin n → Fin (k + 1) // IsRightJump D k (fun i ↦ (q i).1) } =
      (k + n - (Finset.univ.filter D).card).choose n := by
  set d := (Finset.univ.filter D).card with hd_def
  by_cases hkd : d ≤ k
  · have hsub : k + n - d = (k - d) + n := by omega
    rw [hsub, ← card_monotone_fin n (k - d)]
    refine Nat.card_congr
      { toFun := fun q ↦ ⟨fun i ↦ ⟨(q.1 i).1 - prefixCount D i, by
            have hi := i.isLt
            have hlast := sub_prefixCount_mono q.2
              (by change i.1 ≤ n - 1; omega : i ≤ ⟨n - 1, by omega⟩)
            have hpc_last := prefixCount_last_add D (by omega : 0 < n)
            rw [← hd_def] at hpc_last
            by_cases hD : D ⟨n - 1, by omega⟩
            · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hD h)] at hpc_last
              have hlt := q.2.2.2.2 ⟨n - 1, by omega⟩ (by dsimp only; omega) hD
              dsimp only at hlast hlt; omega
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hD), add_zero] at hpc_last
              have hle := q.2.2.1 ⟨n - 1, by omega⟩
              dsimp only at hlast hle; omega⟩, fun i j hij ↦ sub_prefixCount_mono q.2 hij⟩
        invFun := fun g ↦ ⟨fun i ↦ ⟨(g.1 i).1 + prefixCount D i, by
            have hpc_le : prefixCount D i ≤ d := by
              rw [hd_def, prefixCount]
              exact Finset.card_le_card fun j hj ↦
                Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.2⟩
            have hgi : (g.1 i).1 ≤ k - d := Nat.lt_succ_iff.mp (g.1 i).isLt
            omega⟩, by
            refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, fun i h hD ↦ ?_, fun i h hD ↦ ?_⟩
            · dsimp only
              have hg : (g.1 i).1 ≤ (g.1 j).1 := g.2 hij
              have hpc : prefixCount D i ≤ prefixCount D j :=
                Finset.card_le_card fun l hl ↦
                  Finset.mem_filter.mpr ⟨Finset.mem_univ l,
                    lt_of_lt_of_le (Finset.mem_filter.mp hl).2.1 hij,
                    (Finset.mem_filter.mp hl).2.2⟩
              omega
            · dsimp only
              have hpc_le : prefixCount D i ≤ d := by
                rw [hd_def, prefixCount]
                exact Finset.card_le_card fun j hj ↦
                  Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.2⟩
              have hgi : (g.1 i).1 ≤ k - d := Nat.lt_succ_iff.mp (g.1 i).isLt
              omega
            · dsimp only
              have hg : (g.1 i).1 ≤ (g.1 ⟨i.1 + 1, h⟩).1 := g.2 (by change i.1 ≤ i.1 + 1; omega)
              rw [prefixCount_succ D i h, ite_eq_left_iff.mpr (fun hn ↦ absurd hD hn)]; omega
            · dsimp only
              have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              have hpc := prefixCount_last_add D (by omega : 0 < n)
              rw [← hd_def, ← hi_eq, ite_eq_left_iff.mpr (fun hn ↦ absurd hD hn)] at hpc
              have hgi : (g.1 i).1 ≤ k - d := Nat.lt_succ_iff.mp (g.1 i).isLt
              omega⟩
        left_inv := fun q ↦ by
          ext i; dsimp only; have hge := prefixCount_le_of_rightJump q.2 i; omega
        right_inv := fun g ↦ by ext i; dsimp only; omega }
  · have hlt : k + n - d < n := by
      have hd_le : d ≤ n := (Finset.card_filter_le _ _).trans (by simp)
      omega
    rw [Nat.choose_eq_zero_of_lt hlt]
    have hemp : IsEmpty { q : Fin n → Fin (k + 1) // IsRightJump D k (fun i ↦ (q i).1) } := by
      refine ⟨fun q ↦ ?_⟩
      have hn : 0 < n := by
        by_contra h0
        have hd_le : d ≤ n := (Finset.card_filter_le _ _).trans (by simp)
        omega
      have hpc := prefixCount_last_add D hn; rw [← hd_def] at hpc
      have hge := prefixCount_le_of_rightJump q.2 ⟨n - 1, by omega⟩
      by_cases hD : D ⟨n - 1, by omega⟩
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hD h)] at hpc
        have hq := q.2.2.2.2 ⟨n - 1, by omega⟩ (by dsimp only; omega) hD
        dsimp only at hge hq; omega
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hD), add_zero] at hpc
        have hq := q.2.2.1 ⟨n - 1, by omega⟩
        dsimp only at hge hq; omega
    exact Nat.card_eq_zero.mpr (Or.inl hemp)

private def IsLeftJump {n : ℕ} (D : Fin n → Prop) (k : ℕ) (q : Fin n → ℕ) : Prop :=
  Monotone q ∧ (∀ i : Fin n, q i ≤ k) ∧
    (∀ i : Fin n, i.1 = 0 → D i → 0 < q i) ∧
    (∀ (i : Fin n) (h : 0 < i.1), D i → q ⟨i.1 - 1, by omega⟩ < q i)

private theorem card_leftJump {n k : ℕ} (D : Fin n → Prop) [DecidablePred D] :
    Nat.card { q : Fin n → Fin (k + 1) // IsLeftJump D k (fun i ↦ (q i).1) } =
      (k + n - (Finset.univ.filter D).card).choose n := by
  let D' : Fin n → Prop := fun i ↦ D i.rev
  have : DecidablePred D' := fun i ↦ inferInstanceAs (Decidable (D i.rev))
  have hcardD : (Finset.univ.filter D').card = (Finset.univ.filter D).card := by
    refine Finset.card_bij (fun i _ ↦ i.rev)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ Fin.rev_injective h)
      (fun j hj ↦ ⟨j.rev, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa [D'] using (Finset.mem_filter.mp hj).2⟩, Fin.rev_rev j⟩)
  rw [← hcardD, ← card_rightJump D']
  refine Nat.card_congr
    { toFun := fun q ↦ ⟨fun i ↦ ⟨k - (q.1 i.rev).1, by omega⟩, by
        refine ⟨fun i j hij ↦ ?_, fun i ↦ by dsimp only; omega, fun i h hD ↦ ?_, fun i h hD ↦ ?_⟩
        · have hq := q.2.1 (Fin.rev_le_rev.mpr hij); have hle := q.2.2.1 i.rev
          dsimp only at hq hle ⊢; omega
        · have hpos : 0 < i.rev.1 := by simp [Fin.val_rev]; omega
          have hlt := q.2.2.2.2 i.rev hpos hD
          have hrev_eq : (⟨i.1 + 1, h⟩ : Fin n).rev = ⟨i.rev.1 - 1, by omega⟩ :=
            Fin.ext (by simp [Fin.val_rev]; omega)
          have hle := q.2.2.1 i.rev
          dsimp only at hlt hle ⊢; rw [hrev_eq]; omega
        · have hzero : i.rev.1 = 0 := by simp [Fin.val_rev]; omega
          have hpos := q.2.2.1 i.rev; have hgt := q.2.2.2.1 i.rev hzero hD
          dsimp only at hpos hgt ⊢; omega⟩
      invFun := fun q ↦ ⟨fun i ↦ ⟨k - (q.1 i.rev).1, by omega⟩, by
        refine ⟨fun i j hij ↦ ?_, fun i ↦ by dsimp only; omega, fun i h hD ↦ ?_, fun i h hD ↦ ?_⟩
        · have hq := q.2.1 (Fin.rev_le_rev.mpr hij); have hle := q.2.2.1 i.rev
          dsimp only at hq hle ⊢; omega
        · have hlast : i.rev.1 + 1 = n := by simp [Fin.val_rev]; omega
          have hlt := q.2.2.2.2 i.rev hlast (by simpa [D'] using hD)
          dsimp only at hlt ⊢; omega
        · have hlt_n : i.rev.1 + 1 < n := by simp [Fin.val_rev]; omega
          have hlt := q.2.2.1 i.rev; have hgt := q.2.2.2.1 i.rev hlt_n (by simpa [D'] using hD)
          have hrev_eq : (⟨i.1 - 1, by omega⟩ : Fin n).rev = ⟨i.rev.1 + 1, hlt_n⟩ :=
            Fin.ext (by simp [Fin.val_rev]; omega)
          have hle := q.2.2.1 ⟨i.rev.1 + 1, hlt_n⟩
          dsimp only at hlt hgt hle ⊢; rw [hrev_eq]; omega⟩
      left_inv := fun q ↦ by
        ext i; dsimp only; rw [Fin.rev_rev]; have h := q.2.2.1 i; dsimp only at h; omega
      right_inv := fun q ↦ by
        ext i; dsimp only; rw [Fin.rev_rev]; have h := q.2.2.1 i; dsimp only at h; omega }

private theorem one_sub_X_pow_mul_mk_choose {R : Type*} [CommRing R] (n : ℕ) :
    (1 - PowerSeries.X : PowerSeries R) ^ (n + 1) *
      PowerSeries.mk (fun k : ℕ ↦ ((k + n).choose n : R)) = 1 := by
  induction n with
  | zero =>
    ext k; cases k with
    | zero => simp [sub_mul]
    | succ k => simp [sub_mul, PowerSeries.coeff_succ_X_mul]
  | succ n ih =>
    have hstep :
        (1 - PowerSeries.X : PowerSeries R) *
            PowerSeries.mk (fun k : ℕ ↦ ((k + (n + 1)).choose (n + 1) : R)) =
          PowerSeries.mk (fun k : ℕ ↦ ((k + n).choose n : R)) := by
      ext k; cases k with
      | zero => simp [sub_mul]
      | succ k =>
        simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul]
        have hpas : (k + 1 + (n + 1)).choose (n + 1) =
            (k + (n + 1)).choose n + (k + (n + 1)).choose (n + 1) := by
          have : k + 1 + (n + 1) = (k + (n + 1)) + 1 := by omega
          rw [this, Nat.choose_succ_succ]
        have hpas' : ((k + 1 + (n + 1)).choose (n + 1) : R) =
            ((k + (n + 1)).choose n : R) + ((k + (n + 1)).choose (n + 1) : R) := by
          simpa only [Nat.cast_add] using congrArg (Nat.cast (R := R)) hpas
        have hidx : k + 1 + n = k + (n + 1) := by omega
        rw [hidx, hpas']; ring
    calc
      (1 - PowerSeries.X : PowerSeries R) ^ (n + 2) *
          PowerSeries.mk (fun k : ℕ ↦ ((k + (n + 1)).choose (n + 1) : R))
          = (1 - PowerSeries.X : PowerSeries R) ^ (n + 1) *
              ((1 - PowerSeries.X : PowerSeries R) *
                PowerSeries.mk (fun k : ℕ ↦ ((k + (n + 1)).choose (n + 1) : R))) := by
            rw [pow_succ, mul_assoc]
      _ = (1 - PowerSeries.X : PowerSeries R) ^ (n + 1) *
            PowerSeries.mk (fun k : ℕ ↦ ((k + n).choose n : R)) := by rw [hstep]
      _ = 1 := ih

private theorem one_sub_X_pow_mul_sum_of_worpitzky {R : Type*} [CommRing R] {n : ℕ}
    (a b : ℕ → ℕ) (ha : ∀ j, n < j → a j = 0)
    (hworp : ∀ k, ∑ j ∈ Finset.range (n + 1), a j * (k + n - j).choose n = b k) :
    (1 - PowerSeries.X : PowerSeries R) ^ (n + 1) * PowerSeries.mk (fun k : ℕ ↦ (b k : R)) =
      ((∑ j ∈ Finset.range (n + 1), Polynomial.C (a j : R) * Polynomial.X ^ j : Polynomial R) :
        PowerSeries R) := by
  let P : Polynomial R := ∑ j ∈ Finset.range (n + 1), Polynomial.C (a j : R) * Polynomial.X ^ j
  have hPcoeff : ∀ j, P.coeff j = (a j : R) := fun j ↦ by
    change Polynomial.lcoeff R j
      (∑ i ∈ Finset.range (n + 1), Polynomial.C (a i : R) * Polynomial.X ^ i) = (a j : R)
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]; split_ifs with hj
    · rfl
    · rw [Finset.mem_range, not_lt] at hj; rw [ha j (by omega), Nat.cast_zero]
  have hmul :
      PowerSeries.mk (fun k : ℕ ↦ (b k : R)) =
        (P : PowerSeries R) * PowerSeries.mk (fun m : ℕ ↦ ((m + n).choose n : R)) := by
    ext k
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
        (PowerSeries.coeff i) (P : PowerSeries R) *
          (PowerSeries.coeff j) (PowerSeries.mk (fun m : ℕ ↦ ((m + n).choose n : R))))]
    simp only [Polynomial.coeff_coe, hPcoeff, PowerSeries.coeff_mk]
    have hsum_eq :
        ∑ j ∈ Finset.range (k + 1), (a j : R) * ((k - j + n).choose n : R) =
          ∑ j ∈ Finset.range (n + 1), (a j : R) * ((k + n - j).choose n : R) := by
      have hterm : ∀ j, j ≤ k → k - j + n = k + n - j := fun j hj ↦ by omega
      by_cases hkn : k ≤ n
      · rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hkn))]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [hterm j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
        · intro j hj1 hj2; rw [Finset.mem_range] at hj1 hj2
          rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
      · rw [Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ k + 1))]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [hterm j (by have := Finset.mem_range.mp hj; omega)]
        · intro j hj1 hj2; rw [Finset.mem_range] at hj1 hj2
          rw [ha j (by omega), Nat.cast_zero, zero_mul]
    rw [hsum_eq, ← hworp k]; push_cast; rfl
  rw [hmul, mul_left_comm, one_sub_X_pow_mul_mk_choose, mul_one]

private noncomputable def thetaOp {R : Type*} [CommRing R] (F : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun k : ℕ ↦ (k : R) * PowerSeries.coeff k F

private theorem thetaOp_mul {R : Type*} [CommRing R] (F G : PowerSeries R) :
    thetaOp (F * G) = thetaOp F * G + F * thetaOp G := by
  ext k
  simp only [thetaOp, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hk : k = p.1 + p.2 := (Finset.mem_antidiagonal.mp hp).symm
  have hkc : (k : R) = (p.1 : R) + (p.2 : R) := by
    simpa only [Nat.cast_add] using congrArg (Nat.cast (R := R)) hk
  rw [hkc]; ring

private theorem thetaOp_one_sub_X_pow {R : Type*} [CommRing R] (n : ℕ) :
    thetaOp ((1 - PowerSeries.X : PowerSeries R) ^ (n + 1)) =
      -PowerSeries.C ((n + 1 : ℕ) : R) * PowerSeries.X * (1 - PowerSeries.X) ^ n := by
  have h1 : thetaOp (1 - PowerSeries.X : PowerSeries R) = -PowerSeries.X := by
    ext k; cases k with
    | zero => simp [thetaOp]
    | succ k => cases k with
      | zero => simp [thetaOp]
      | succ k => simp [thetaOp, PowerSeries.coeff_X]
  induction n with
  | zero => simpa [pow_one, pow_zero] using h1
  | succ n ih =>
    rw [pow_succ, thetaOp_mul, ih, h1]
    have hc : PowerSeries.C (((n + 1 + 1 : ℕ) : R)) = PowerSeries.C ((n + 1 : ℕ) : R) + 1 := by
      push_cast; rw [map_add, map_one]
    rw [hc]; ring

private theorem thetaOp_coe_poly {R : Type*} [CommRing R] (P : Polynomial R) :
    thetaOp (P : PowerSeries R) =
      ((Polynomial.X * P.derivative : Polynomial R) : PowerSeries R) := by
  ext k; cases k with
  | zero => simp [thetaOp]
  | succ k =>
    simp only [thetaOp, PowerSeries.coeff_mk, Polynomial.coeff_coe, Polynomial.coeff_X_mul,
      Polynomial.coeff_derivative]
    push_cast; ring

end PrivateHelpers

/-! ### Part 1: `r`-colored permutations and Steingrímsson descents -/

namespace Combinatorics

section ColoredPermDef

/-- An *`r`-colored permutation* of order `n`: an element of the wreath product
`ℤ/rℤ ≀ S_n`, represented by an underlying permutation `perm : Equiv.Perm (Fin n)` and a color
assignment `color : Fin n → Fin r`. -/
@[ext]
structure ColoredPerm (r n : ℕ) where
  /-- The underlying permutation on `Fin n`. -/
  perm : Equiv.Perm (Fin n)
  /-- The color in `Fin r` assigned to each position `i : Fin n`. -/
  color : Fin n → Fin r

namespace ColoredPerm

/-- Equivalence between `ColoredPerm r n` and `Equiv.Perm (Fin n) × (Fin n → Fin r)`. -/
def equivProd (r n : ℕ) : ColoredPerm r n ≃ Equiv.Perm (Fin n) × (Fin n → Fin r) where
  toFun w := (w.perm, w.color)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Pointwise evaluation of `Combinatorics.ColoredPerm.equivProd`. -/
@[simp, grind =]
theorem equivProd_apply {r n : ℕ} (w : ColoredPerm r n) :
    equivProd r n w = (w.perm, w.color) := by rfl

/-- Pointwise evaluation of `(Combinatorics.ColoredPerm.equivProd r n).symm`. -/
@[simp, grind =]
theorem equivProd_symm_apply {r n : ℕ} (p : Equiv.Perm (Fin n) × (Fin n → Fin r)) :
    (equivProd r n).symm p = ⟨p.1, p.2⟩ := by rfl

/-- Decidable equality on `Combinatorics.ColoredPerm r n`. -/
instance instDecidableEq (r n : ℕ) : DecidableEq (ColoredPerm r n) :=
  fun w₁ w₂ ↦ decidable_of_iff (w₁.perm = w₂.perm ∧ w₁.color = w₂.color)
    ⟨fun ⟨hp, hc⟩ ↦ ColoredPerm.ext hp hc, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

/-- Finite type instance on `Combinatorics.ColoredPerm r n`. -/
instance instFintype (r n : ℕ) : Fintype (ColoredPerm r n) :=
  Fintype.ofEquiv _ (equivProd r n).symm

end ColoredPerm

/-- The cardinality of `Combinatorics.ColoredPerm r n` is `r ^ n * n!`. -/
@[simp]
theorem card_coloredPerm (r n : ℕ) :
    Fintype.card (ColoredPerm r n) = r ^ n * n.factorial := by
  rw [Fintype.card_congr (ColoredPerm.equivProd r n), Fintype.card_prod, Fintype.card_perm,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, mul_comm]

/-- Steingrímsson's strict linear order on colored letters `Fin n × Fin r`: compare color first,
breaking ties by value. -/
def steingrimssonLt {r n : ℕ} (a b : Fin n × Fin r) : Prop :=
  a.2 < b.2 ∨ (a.2 = b.2 ∧ a.1 < b.1)

/-- Definitional unfolding of `Combinatorics.steingrimssonLt`. -/
theorem steingrimssonLt_def {r n : ℕ} (a b : Fin n × Fin r) :
    steingrimssonLt a b ↔ a.2 < b.2 ∨ (a.2 = b.2 ∧ a.1 < b.1) := by rfl

/-- Characterization of `Combinatorics.steingrimssonLt`. -/
@[simp]
theorem steingrimssonLt_iff {r n : ℕ} (a b : Fin n × Fin r) :
    steingrimssonLt a b ↔ a.2 < b.2 ∨ (a.2 = b.2 ∧ a.1 < b.1) := by rfl

/-- Decidability instance for `Combinatorics.steingrimssonLt`. -/
instance instDecidableRelSteingrimssonLt {r n : ℕ} :
    DecidableRel (steingrimssonLt (r := r) (n := n)) := fun a b ↦
  decidable_of_iff (a.2 < b.2 ∨ (a.2 = b.2 ∧ a.1 < b.1)) (steingrimssonLt_iff a b).symm

/-- `Combinatorics.steingrimssonLt` is irreflexive. -/
theorem steingrimssonLt_irrefl {r n : ℕ} (a : Fin n × Fin r) : ¬ steingrimssonLt a a := by
  rw [steingrimssonLt_iff]; rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

/-- `Combinatorics.steingrimssonLt` is transitive. -/
theorem steingrimssonLt_trans {r n : ℕ} {a b c : Fin n × Fin r}
    (hab : steingrimssonLt a b) (hbc : steingrimssonLt b c) : steingrimssonLt a c := by
  rw [steingrimssonLt_iff] at hab hbc ⊢
  rcases hab with h1 | ⟨h1a, h1b⟩ <;> rcases hbc with h2 | ⟨h2a, h2b⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (h2a ▸ h1)
  · exact Or.inl (h1a.symm ▸ h2)
  · exact Or.inr ⟨h1a.trans h2a, h1b.trans h2b⟩

/-- `Combinatorics.steingrimssonLt` satisfies trichotomy. -/
theorem steingrimssonLt_trichotomy {r n : ℕ} (a b : Fin n × Fin r) :
    steingrimssonLt a b ∨ a = b ∨ steingrimssonLt b a := by
  rw [steingrimssonLt_iff, steingrimssonLt_iff]
  rcases lt_trichotomy a.2 b.2 with h2 | h2 | h2
  · exact Or.inl (Or.inl h2)
  · rcases lt_trichotomy a.1 b.1 with h1 | h1 | h1
    · exact Or.inl (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl (Prod.ext h1 h2))
    · exact Or.inr (Or.inr (Or.inr ⟨h2.symm, h1⟩))
  · exact Or.inr (Or.inr (Or.inl h2))

namespace ColoredPerm

/-- The colored letter `(w.perm i, w.color i)` at position `i : Fin n` of `w`. -/
def letter {r n : ℕ} (w : ColoredPerm r n) (i : Fin n) : Fin n × Fin r := (w.perm i, w.color i)

/-- Definitional unfolding of `Combinatorics.ColoredPerm.letter`. -/
theorem letter_def {r n : ℕ} (w : ColoredPerm r n) (i : Fin n) :
    w.letter i = (w.perm i, w.color i) := by rfl

/-- First projection of `Combinatorics.ColoredPerm.letter`. -/
@[simp, grind =]
theorem letter_fst {r n : ℕ} (w : ColoredPerm r n) (i : Fin n) : (w.letter i).1 = w.perm i := by rfl

/-- Second projection of `Combinatorics.ColoredPerm.letter`. -/
@[simp, grind =]
theorem letter_snd {r n : ℕ} (w : ColoredPerm r n) (i : Fin n) :
    (w.letter i).2 = w.color i := by rfl

/-- Position `i : Fin n` is a *Steingrímsson descent* of `w : ColoredPerm r n` if either
`i + 1 < n` and `w.letter (i + 1) < w.letter i` in Steingrímsson's order, or `i + 1 = n` and
`w.color i` is nonzero. -/
def IsDescentAt {r n : ℕ} (w : ColoredPerm r n) (i : Fin n) : Prop :=
  (∃ h : i.1 + 1 < n, steingrimssonLt (w.letter ⟨i.1 + 1, h⟩) (w.letter i)) ∨
    (i.1 + 1 = n ∧ 0 < (w.color i).1)

/-- Definitional unfolding of `Combinatorics.ColoredPerm.IsDescentAt`. -/
theorem isDescentAt_def {r n : ℕ} (w : ColoredPerm r n) (i : Fin n) :
    w.IsDescentAt i ↔
      (∃ h : i.1 + 1 < n, steingrimssonLt (w.letter ⟨i.1 + 1, h⟩) (w.letter i)) ∨
        (i.1 + 1 = n ∧ 0 < (w.color i).1) := by rfl

/-- Characterization of `Combinatorics.ColoredPerm.IsDescentAt`. -/
@[simp]
theorem isDescentAt_iff {r n : ℕ} (w : ColoredPerm r n) (i : Fin n) :
    w.IsDescentAt i ↔
      (∃ h : i.1 + 1 < n, steingrimssonLt (w.letter ⟨i.1 + 1, h⟩) (w.letter i)) ∨
        (i.1 + 1 = n ∧ 0 < (w.color i).1) := by rfl

/-- Decidability instance for `Combinatorics.ColoredPerm.IsDescentAt`. -/
instance instDecidablePredIsDescentAt {r n : ℕ} (w : ColoredPerm r n) :
    DecidablePred w.IsDescentAt := fun i ↦
  if hlt : i.1 + 1 < n then
    if hdesc : steingrimssonLt (w.letter ⟨i.1 + 1, hlt⟩) (w.letter i) then
      isTrue ((w.isDescentAt_iff i).mpr (Or.inl ⟨hlt, hdesc⟩))
    else
      isFalse (fun h ↦ ((w.isDescentAt_iff i).mp h).elim
        (fun ⟨_, hd⟩ ↦ hdesc hd) (fun ⟨heq, _⟩ ↦ by omega))
  else if hcol : i.1 + 1 = n ∧ 0 < (w.color i).1 then
    isTrue ((w.isDescentAt_iff i).mpr (Or.inr hcol))
  else
    isFalse (fun h ↦ ((w.isDescentAt_iff i).mp h).elim
      (fun ⟨h', _⟩ ↦ hlt h') (fun hc ↦ hcol hc))

/-- The set of Steingrímsson descent positions of `w : ColoredPerm r n`. -/
def descentSet {r n : ℕ} (w : ColoredPerm r n) : Finset (Fin n) := Finset.univ.filter w.IsDescentAt

/-- Definitional unfolding of `Combinatorics.ColoredPerm.descentSet`. -/
theorem descentSet_def {r n : ℕ} (w : ColoredPerm r n) :
    w.descentSet = Finset.univ.filter w.IsDescentAt := by rfl

/-- Membership characterization of `Combinatorics.ColoredPerm.descentSet`. -/
@[simp, grind =]
theorem mem_descentSet {r n : ℕ} (w : ColoredPerm r n) (i : Fin n) :
    i ∈ w.descentSet ↔ w.IsDescentAt i := by rw [descentSet_def, Finset.mem_filter]; simp

/-- The number of Steingrímsson descents of `w : ColoredPerm r n`. -/
def descentCount {r n : ℕ} (w : ColoredPerm r n) : ℕ := w.descentSet.card

/-- Definitional unfolding of `Combinatorics.ColoredPerm.descentCount`. -/
theorem descentCount_def {r n : ℕ} (w : ColoredPerm r n) :
    w.descentCount = w.descentSet.card := by rfl

/-- Every `w : ColoredPerm r n` has at most `n` descents. -/
theorem descentCount_le {r n : ℕ} (w : ColoredPerm r n) : w.descentCount ≤ n := by
  rw [descentCount_def, descentSet_def]; exact (Finset.card_filter_le _ _).trans (by simp)

end ColoredPerm

end ColoredPermDef

/-! ### Part 2: `r`-colored Eulerian numbers, Worpitzky identity, and polynomials -/

section ColoredEulerian

/-- The *`r`-colored Eulerian number* `coloredEulerianNumber r n k` counts the number of
`r`-colored permutations of order `n` having exactly `k` Steingrímsson descents. -/
def coloredEulerianNumber (r n k : ℕ) : ℕ :=
  (Finset.univ.filter fun w : ColoredPerm r n ↦ w.descentCount = k).card

/-- Definitional unfolding of `Combinatorics.coloredEulerianNumber`. -/
theorem coloredEulerianNumber_def (r n k : ℕ) :
    coloredEulerianNumber r n k =
      (Finset.univ.filter fun w : ColoredPerm r n ↦ w.descentCount = k).card := by rfl

/-- For every `r : ℕ`, `coloredEulerianNumber r 0 0 = 1`. -/
theorem coloredEulerianNumber_zero_zero (r : ℕ) : coloredEulerianNumber r 0 0 = 1 := by
  rw [coloredEulerianNumber_def]
  have huniv : (Finset.univ.filter fun w : ColoredPerm r 0 ↦ w.descentCount = 0) = Finset.univ := by
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Nat.eq_zero_of_le_zero w.descentCount_le
  rw [huniv, Finset.card_univ, card_coloredPerm]; simp

/-- `coloredEulerianNumber r n k = 0` whenever `n < k`. -/
theorem coloredEulerianNumber_eq_zero_of_lt {r n k : ℕ} (hk : n < k) :
    coloredEulerianNumber r n k = 0 := by
  rw [coloredEulerianNumber_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w _ hcnt; have hle := w.descentCount_le; omega

/-- The row sum of `r`-colored Eulerian numbers equals `r ^ n * n!`. -/
theorem sum_coloredEulerianNumber (r n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), coloredEulerianNumber r n k = r ^ n * n.factorial := by
  rw [← card_coloredPerm r n, ← Finset.card_univ]
  have hmaps :
      ∀ w ∈ (Finset.univ : Finset (ColoredPerm r n)),
        w.descentCount ∈ Finset.range (n + 1) := fun w _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le w.descentCount_le)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]; rfl

private def coloredKey {r n : ℕ} (q0 : Fin n → ℕ) (c0 : Fin n → Fin r) (a : Fin n) :
    ℕ ×ₗ (Fin r ×ₗ Fin n) :=
  toLex (q0 a, toLex (c0 a, a))

private theorem coloredKey_injective {r n : ℕ} (q0 : Fin n → ℕ) (c0 : Fin n → Fin r) :
    Function.Injective (coloredKey q0 c0) := fun _ _ h ↦
  congrArg (fun x : ℕ ×ₗ (Fin r ×ₗ Fin n) ↦ (ofLex (ofLex x).2).2) h

private theorem coloredKey_lt_iff {r n : ℕ} {q₁ q₂ : ℕ} {c₁ c₂ : Fin r} {a₁ a₂ : Fin n} :
    toLex (q₁, toLex (c₁, a₁)) < toLex (q₂, toLex (c₂, a₂)) ↔
      q₁ < q₂ ∨ (q₁ = q₂ ∧ steingrimssonLt (a₁, c₁) (a₂, c₂)) := by
  simp only [Prod.Lex.lt_iff, ofLex_toLex, steingrimssonLt_iff]

/-- **Stanley–Worpitzky identity for `r`-colored Eulerian numbers**: for `1 ≤ r` and all
`n k : ℕ`,
`∑ j ∈ Finset.range (n + 1), coloredEulerianNumber r n j * (k + n - j).choose n =
(r * k + 1) ^ n`. -/
theorem sum_coloredEulerianNumber_mul_choose {r : ℕ} (hr : 1 ≤ r) (n k : ℕ) :
    ∑ j ∈ Finset.range (n + 1), coloredEulerianNumber r n j * (k + n - j).choose n =
      (r * k + 1) ^ n := by
  have hbij :
      Nat.card (Fin n → Fin (r * k + 1)) =
        Nat.card (Σ w : ColoredPerm r n,
          { q : Fin n → Fin (k + 1) // IsRightJump w.IsDescentAt k (fun i ↦ (q i).1) }) := by
    refine Nat.card_congr
      { toFun := fun f ↦
          let q0 : Fin n → ℕ := fun a ↦ (f a).1 / r
          let c0 : Fin n → Fin r := fun a ↦ ⟨(f a).1 % r, Nat.mod_lt _ hr⟩
          let π : Equiv.Perm (Fin n) := Tuple.sort (coloredKey q0 c0)
          let w : ColoredPerm r n := ⟨π, fun i ↦ c0 (π i)⟩
          have hstrict : StrictMono (coloredKey q0 c0 ∘ π) :=
            (Tuple.monotone_sort (coloredKey q0 c0)).strictMono_of_injective
              ((coloredKey_injective q0 c0).comp π.injective)
          have hq0_le : ∀ a : Fin n, q0 a ≤ k := fun a ↦
            Nat.div_le_of_le_mul (by have := (f a).isLt; linarith)
          ⟨w, ⟨fun i ↦ ⟨q0 (π i), Nat.lt_succ_of_le (hq0_le (π i))⟩, by
            refine ⟨fun i j hij ↦ ?_, fun i ↦ hq0_le (π i), fun i h hD ↦ ?_, fun i h hD ↦ ?_⟩
            · rcases eq_or_lt_of_le hij with rfl | hlt
              · exact le_rfl
              · dsimp only
                rcases coloredKey_lt_iff.mp (hstrict hlt) with hq | ⟨hq, _⟩ <;> omega
            · rcases (w.isDescentAt_iff i).mp hD with ⟨_, hste⟩ | ⟨heq, _⟩
              · dsimp only
                rcases coloredKey_lt_iff.mp
                    (hstrict (by change i.1 < i.1 + 1; omega : i < ⟨i.1 + 1, h⟩)) with
                  hq | ⟨_, hste'⟩
                · exact hq
                · exact absurd (steingrimssonLt_trans hste hste') (steingrimssonLt_irrefl _)
              · omega
            · rcases (w.isDescentAt_iff i).mp hD with ⟨hlt, _⟩ | ⟨_, hcol⟩
              · omega
              · have hdiv : r * q0 (π i) + (f (π i)).1 % r = (f (π i)).1 :=
                  Nat.div_add_mod (f (π i)).1 r
                have hle : (f (π i)).1 ≤ r * k := Nat.lt_succ_iff.mp (f (π i)).isLt
                have hmod : 0 < (f (π i)).1 % r := hcol
                have : r * q0 (π i) < r * k := by omega
                exact Nat.lt_of_mul_lt_mul_left this⟩⟩
        invFun := fun p ↦
          let w := p.1
          let q := p.2
          fun a ↦ ⟨r * (q.1 (w.perm.symm a)).1 + (w.color (w.perm.symm a)).1, by
            let i := w.perm.symm a
            have hle : (q.1 i).1 ≤ k := q.2.2.1 i
            by_cases hlt : (q.1 i).1 < k
            · have hc : (w.color i).1 < r := (w.color i).isLt
              have hmul : r * (q.1 i).1 + r ≤ r * k := by have : (q.1 i).1 + 1 ≤ k := hlt; nlinarith
              dsimp only [i] at hmul hc; omega
            · have hqeq : (q.1 i).1 = k := by omega
              have hcol0 : (w.color i).1 = 0 := by
                by_contra hne
                have hpos : 0 < (w.color i).1 := Nat.pos_of_ne_zero hne
                have hstep :
                    ∀ (d : ℕ) (hd : i.1 + d < n),
                      0 < (w.color ⟨i.1 + d, hd⟩).1 ∧ (q.1 ⟨i.1 + d, hd⟩).1 = k := by
                  intro d; induction d with
                  | zero => intro _; exact ⟨hpos, hqeq⟩
                  | succ d ih =>
                    intro hd; rcases ih (by omega) with ⟨hcol_prev, hq_prev⟩
                    have hfin_eq : (⟨i.1 + d + 1, by omega⟩ : Fin n) = ⟨i.1 + (d + 1), hd⟩ :=
                      Fin.ext (by dsimp only; omega)
                    have hq_cur : (q.1 ⟨i.1 + (d + 1), hd⟩).1 = k := by
                      have h1 := q.2.1 (by change i.1 + d ≤ i.1 + (d + 1); omega :
                        (⟨i.1 + d, by omega⟩ : Fin n) ≤ ⟨i.1 + (d + 1), hd⟩)
                      have h2 := q.2.2.1 ⟨i.1 + (d + 1), hd⟩; dsimp only at h1 h2; omega
                    refine ⟨?_, hq_cur⟩; by_contra hcol_zero
                    have hste :
                        steingrimssonLt (w.letter ⟨i.1 + d + 1, by omega⟩)
                          (w.letter ⟨i.1 + d, by omega⟩) := by
                      rw [hfin_eq, steingrimssonLt_iff]; left
                      change (w.color ⟨i.1 + (d + 1), hd⟩).1 < (w.color ⟨i.1 + d, by omega⟩).1
                      omega
                    have hstrict_q := q.2.2.2.1 ⟨i.1 + d, by omega⟩ (by omega)
                      ((w.isDescentAt_iff _).mpr (Or.inl ⟨by omega, hste⟩))
                    dsimp only at hstrict_q; rw [hfin_eq] at hstrict_q; omega
                have hlast := hstep (n - 1 - i.1) (by omega)
                have hlt_k := q.2.2.2.2 ⟨i.1 + (n - 1 - i.1), by omega⟩
                  (by dsimp only; omega)
                  ((w.isDescentAt_iff _).mpr (Or.inr ⟨by dsimp only; omega, hlast.1⟩))
                dsimp only at hlt_k; omega
              dsimp only [i] at hqeq hcol0; rw [hqeq, hcol0, add_zero]; omega⟩
        left_inv := fun f ↦ by
          funext a; apply Fin.ext; dsimp only
          have hsymm : (Tuple.sort (coloredKey (fun x ↦ (f x).1 / r)
              (fun x ↦ ⟨(f x).1 % r, Nat.mod_lt _ hr⟩)))
              ((Tuple.sort (coloredKey (fun x ↦ (f x).1 / r)
                (fun x ↦ ⟨(f x).1 % r, Nat.mod_lt _ hr⟩))).symm a) = a :=
            Equiv.apply_symm_apply _ a
          rw [hsymm]; exact Nat.div_add_mod (f a).1 r
        right_inv := fun ⟨w, q⟩ ↦ by
          have hdiv_mod : ∀ a : Fin n,
              (r * (q.1 (w.perm.symm a)).1 + (w.color (w.perm.symm a)).1) / r =
                (q.1 (w.perm.symm a)).1 ∧
              (r * (q.1 (w.perm.symm a)).1 + (w.color (w.perm.symm a)).1) % r =
                (w.color (w.perm.symm a)).1 := fun a ↦ by
            have hlt : (w.color (w.perm.symm a)).1 < r := (w.color _).isLt
            exact ⟨by rw [Nat.mul_add_div hr, Nat.div_eq_of_lt hlt, add_zero],
              by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]⟩
          let q0 : Fin n → ℕ := fun a ↦
            (r * (q.1 (w.perm.symm a)).1 + (w.color (w.perm.symm a)).1) / r
          let c0 : Fin n → Fin r := fun a ↦
            ⟨(r * (q.1 (w.perm.symm a)).1 + (w.color (w.perm.symm a)).1) % r, Nat.mod_lt _ hr⟩
          have hq0_eq : ∀ i : Fin n, q0 (w.perm i) = (q.1 i).1 := fun i ↦ by
            dsimp [q0]; rw [(hdiv_mod (w.perm i)).1, Equiv.symm_apply_apply]
          have hc0_eq : ∀ i : Fin n, c0 (w.perm i) = w.color i := fun i ↦
            Fin.ext (by dsimp [c0]; rw [(hdiv_mod (w.perm i)).2, Equiv.symm_apply_apply])
          have hstrict_w : StrictMono (coloredKey q0 c0 ∘ w.perm) :=
            strictMono_of_step fun u hu ↦ by
            let v : Fin n := ⟨u.1 + 1, hu⟩
            change toLex (q0 (w.perm u), toLex (c0 (w.perm u), w.perm u)) <
              toLex (q0 (w.perm v), toLex (c0 (w.perm v), w.perm v))
            rw [hq0_eq u, hq0_eq v, hc0_eq u, hc0_eq v, coloredKey_lt_iff]
            have hle : (q.1 u).1 ≤ (q.1 v).1 := q.2.1 (by change u.1 ≤ u.1 + 1; omega)
            rcases eq_or_lt_of_le hle with heq | hlt
            · right; refine ⟨heq, ?_⟩
              rcases steingrimssonLt_trichotomy (w.letter u) (w.letter v) with hlt' | heq' | hgt'
              · exact hlt'
              · exfalso
                have : u.1 = v.1 := congrArg Fin.val (w.perm.injective (congrArg Prod.fst heq'))
                dsimp [v] at this; omega
              · exfalso
                have hltq := q.2.2.2.1 u hu ((w.isDescentAt_iff u).mpr (Or.inl ⟨hu, hgt'⟩))
                dsimp only [v] at heq hltq; omega
            · exact Or.inl hlt
          have hperm_eq : Tuple.sort (coloredKey q0 c0) = w.perm :=
            tuple_sort_eq_of_strictMono (coloredKey_injective q0 c0) hstrict_w
          have hw_eq : (⟨Tuple.sort (coloredKey q0 c0),
              fun i ↦ c0 (Tuple.sort (coloredKey q0 c0) i)⟩ : ColoredPerm r n) = w :=
            ColoredPerm.ext hperm_eq (funext fun i ↦ by dsimp only; rw [hperm_eq, hc0_eq])
          refine Sigma.ext hw_eq ?_
          refine (Subtype.heq_iff_coe_eq (fun _ ↦ by
            let w' : ColoredPerm r n :=
              ⟨Tuple.sort (coloredKey q0 c0), fun i ↦ c0 (Tuple.sort (coloredKey q0 c0) i)⟩
            change IsRightJump w'.IsDescentAt _ _ ↔ _
            rw [show w' = w from hw_eq])).mpr ?_
          ext i
          change q0 (Tuple.sort (coloredKey q0 c0) i) = (q.1 i).1
          rw [hperm_eq, hq0_eq] }
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Nat.card_sigma] at hbij
  rw [hbij]; simp_rw [card_rightJump]
  have hmaps :
      ∀ w ∈ (Finset.univ : Finset (ColoredPerm r n)),
        w.descentCount ∈ Finset.range (n + 1) := fun w _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le w.descentCount_le)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcongr :
      ∑ w ∈ Finset.univ.filter (fun w : ColoredPerm r n ↦ w.descentCount = j),
          (k + n - (Finset.univ.filter w.IsDescentAt).card).choose n =
        ∑ _w ∈ Finset.univ.filter (fun w : ColoredPerm r n ↦ w.descentCount = j),
          (k + n - j).choose n :=
    Finset.sum_congr rfl fun w hw ↦ by
      rw [← ColoredPerm.descentSet_def, ← ColoredPerm.descentCount_def, (Finset.mem_filter.mp hw).2]
  rw [hcongr, Finset.sum_const, smul_eq_mul, coloredEulerianNumber_def]

/-- The *`r`-colored Eulerian polynomial* over a semiring `R`:
`∑ k ∈ Finset.range (n + 1), C (coloredEulerianNumber r n k : R) * X ^ k`. -/
noncomputable def coloredEulerianPoly (R : Type*) [Semiring R] (r n : ℕ) : Polynomial R :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (coloredEulerianNumber r n k : R) * Polynomial.X ^ k

/-- Definitional unfolding of `Combinatorics.coloredEulerianPoly`. -/
theorem coloredEulerianPoly_def (R : Type*) [Semiring R] (r n : ℕ) :
    coloredEulerianPoly R r n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (coloredEulerianNumber r n k : R) * Polynomial.X ^ k := by rfl

/-- Every coefficient of `Combinatorics.coloredEulerianPoly R r n` equals the corresponding
`r`-colored Eulerian number cast to `R`. -/
@[simp, grind =]
theorem coeff_coloredEulerianPoly (R : Type*) [Semiring R] (r n k : ℕ) :
    (coloredEulerianPoly R r n).coeff k = (coloredEulerianNumber r n k : R) := by
  rw [coloredEulerianPoly_def]
  change Polynomial.lcoeff R k
      (∑ j ∈ Finset.range (n + 1),
        Polynomial.C (coloredEulerianNumber r n j : R) * Polynomial.X ^ j) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]; split_ifs with hk
  · rfl
  · rw [Finset.mem_range, not_lt] at hk
    rw [coloredEulerianNumber_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- For every `r : ℕ`, `coloredEulerianPoly R r 0 = 1`. -/
theorem coloredEulerianPoly_zero (R : Type*) [Semiring R] (r : ℕ) :
    coloredEulerianPoly R r 0 = 1 := by
  rw [coloredEulerianPoly_def, Finset.sum_range_one, coloredEulerianNumber_zero_zero]; simp

/-- **Generating function identity for `r`-colored Eulerian polynomials**: over any commutative
ring `R` and `1 ≤ r`,
`(1 - X) ^ (n + 1) * ∑ k, (r * k + 1) ^ n X ^ k = coloredEulerianPoly R r n`. -/
theorem one_sub_X_pow_mul_sum_mul_add_one_pow {R : Type*} [CommRing R] {r : ℕ} (hr : 1 ≤ r)
    (n : ℕ) :
    (1 - PowerSeries.X : PowerSeries R) ^ (n + 1) *
        PowerSeries.mk (fun k : ℕ ↦ ((r * k + 1 : ℕ) : R) ^ n) =
      (coloredEulerianPoly R r n : PowerSeries R) := by
  have h := one_sub_X_pow_mul_sum_of_worpitzky (R := R) (n := n)
    (fun j ↦ coloredEulerianNumber r n j) (fun k ↦ (r * k + 1) ^ n)
    (fun _ hj ↦ coloredEulerianNumber_eq_zero_of_lt hj)
    (fun k ↦ sum_coloredEulerianNumber_mul_choose hr n k)
  rw [coloredEulerianPoly_def]; convert h using 2; ext k; simp

/-- **Differential recurrence for `r`-colored Eulerian polynomials**: over any commutative ring `R`
and `1 ≤ r`,
`coloredEulerianPoly R r (n + 1) = (1 + C (r * n + r - 1) * X) * coloredEulerianPoly R r n +
C r * X * (1 - X) * (coloredEulerianPoly R r n).derivative`. -/
theorem coloredEulerianPoly_succ {R : Type*} [CommRing R] {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    coloredEulerianPoly R r (n + 1) =
      (1 + Polynomial.C (((r * n + r - 1 : ℕ) : R)) * Polynomial.X) * coloredEulerianPoly R r n +
        Polynomial.C (r : R) * Polynomial.X * (1 - Polynomial.X) *
          (coloredEulerianPoly R r n).derivative := by
  let S : ℕ → PowerSeries R := fun m ↦ PowerSeries.mk (fun k : ℕ ↦ ((r * k + 1 : ℕ) : R) ^ m)
  have hS : ∀ m, (1 - PowerSeries.X : PowerSeries R) ^ (m + 1) * S m =
      (coloredEulerianPoly R r m : PowerSeries R) := fun m ↦
    one_sub_X_pow_mul_sum_mul_add_one_pow hr m
  have hS_step : S (n + 1) = S n + PowerSeries.C (r : R) * thetaOp (S n) := by
    ext k; simp only [S, thetaOp, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    push_cast; ring
  have htheta :
      thetaOp (coloredEulerianPoly R r n : PowerSeries R) =
        -PowerSeries.C ((n + 1 : ℕ) : R) * PowerSeries.X * (1 - PowerSeries.X) ^ n * S n +
          (1 - PowerSeries.X) ^ (n + 1) * thetaOp (S n) := by
    rw [← hS n, thetaOp_mul, thetaOp_one_sub_X_pow]
  have hps :
      (coloredEulerianPoly R r (n + 1) : PowerSeries R) =
        (((1 + Polynomial.C (((r * n + r - 1 : ℕ) : R)) * Polynomial.X) *
            coloredEulerianPoly R r n +
          Polynomial.C (r : R) * Polynomial.X * (1 - Polynomial.X) *
            (coloredEulerianPoly R r n).derivative : Polynomial R) : PowerSeries R) := by
    have hcoeff_eq :
        PowerSeries.C (((r * n + r - 1 : ℕ) : R)) =
          PowerSeries.C (r : R) * PowerSeries.C ((n + 1 : ℕ) : R) - 1 := by
      have hmul : r * (n + 1) = r * n + r := by ring
      have hnat : r * n + r - 1 + 1 = r * (n + 1) := by omega
      have hcast : (((r * n + r - 1 : ℕ) : R)) + 1 = (r : R) * ((n + 1 : ℕ) : R) := by
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using
          congrArg (Nat.cast (R := R)) hnat
      rw [eq_sub_of_add_eq hcast, map_sub, map_mul, map_one]
    have hstep1 :
        PowerSeries.C (r : R) * (1 - PowerSeries.X) *
            thetaOp (coloredEulerianPoly R r n : PowerSeries R) =
          -PowerSeries.C (r : R) * PowerSeries.C ((n + 1 : ℕ) : R) * PowerSeries.X *
              (coloredEulerianPoly R r n : PowerSeries R) +
            (coloredEulerianPoly R r (n + 1) : PowerSeries R) -
            (1 - PowerSeries.X) * (coloredEulerianPoly R r n : PowerSeries R) := by
      rw [htheta, mul_add]
      have ha :
          PowerSeries.C (r : R) * (1 - PowerSeries.X) *
              (-PowerSeries.C ((n + 1 : ℕ) : R) * PowerSeries.X *
                (1 - PowerSeries.X) ^ n * S n) =
            -PowerSeries.C (r : R) * PowerSeries.C ((n + 1 : ℕ) : R) * PowerSeries.X *
              ((1 - PowerSeries.X) ^ (n + 1) * S n) := by rw [pow_succ]; ring
      have hb :
          PowerSeries.C (r : R) * (1 - PowerSeries.X) *
              ((1 - PowerSeries.X) ^ (n + 1) * thetaOp (S n)) =
            (1 - PowerSeries.X) ^ (n + 2) * (S (n + 1) - S n) := by
        have hdiff : PowerSeries.C (r : R) * thetaOp (S n) = S (n + 1) - S n :=
          eq_sub_of_add_eq' hS_step.symm
        calc
          PowerSeries.C (r : R) * (1 - PowerSeries.X) *
              ((1 - PowerSeries.X) ^ (n + 1) * thetaOp (S n))
              = (1 - PowerSeries.X) ^ (n + 2) * (PowerSeries.C (r : R) * thetaOp (S n)) := by
                rw [pow_succ]; ring
          _ = (1 - PowerSeries.X) ^ (n + 2) * (S (n + 1) - S n) := by rw [hdiff]
      rw [ha, hb, hS n, mul_sub, hS (n + 1)]
      have hc :
          (1 - PowerSeries.X : PowerSeries R) ^ (n + 2) * S n =
            (1 - PowerSeries.X) * (coloredEulerianPoly R r n : PowerSeries R) := by
        rw [← hS n, pow_succ]; ring
      rw [hc]; ring
    have hps' :
        (coloredEulerianPoly R r (n + 1) : PowerSeries R) =
          (1 + PowerSeries.C (((r * n + r - 1 : ℕ) : R)) * PowerSeries.X) *
              (coloredEulerianPoly R r n : PowerSeries R) +
            PowerSeries.C (r : R) * (1 - PowerSeries.X) *
              thetaOp (coloredEulerianPoly R r n : PowerSeries R) := by
      rw [hstep1, hcoeff_eq]; ring
    rw [hps', thetaOp_coe_poly]
    simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_C, Polynomial.coe_X]
    ring
  ext k
  simpa only [Polynomial.coeff_coe] using congrArg (PowerSeries.coeff k) hps

/-- At `r = 2`, `coloredEulerianNumber 2 n k` equals the Type-B Eulerian number
`Nat.eulerianNumberB n k`. -/
theorem coloredEulerianNumber_two (n k : ℕ) :
    coloredEulerianNumber 2 n k = Nat.eulerianNumberB n k := by
  have h1 := one_sub_X_pow_mul_sum_mul_add_one_pow (R := ℤ) (r := 2) (by decide) n
  have h2 := PowerSeries.one_sub_X_pow_mul_sum_two_mul_add_one_pow (R := ℤ) n
  have hk := congrArg (PowerSeries.coeff k) (h1.symm.trans h2)
  simp only [Polynomial.coeff_coe, coeff_coloredEulerianPoly, Polynomial.coeff_eulerianPolyB] at hk
  exact Int.ofNat.inj hk

/-- At `r = 2`, `coloredEulerianPoly R 2 n` equals `Polynomial.eulerianPolyB R n` over any
semiring `R`. -/
theorem coloredEulerianPoly_two (R : Type*) [Semiring R] (n : ℕ) :
    coloredEulerianPoly R 2 n = Polynomial.eulerianPolyB R n := by
  ext k; rw [coeff_coloredEulerianPoly, Polynomial.coeff_eulerianPolyB, coloredEulerianNumber_two]

end ColoredEulerian

end Combinatorics

/-! ### Part 3: Type-B Coxeter descent bridge on `SignedPerm` -/

namespace SignedPerm

section TypeBDescents

/-- Position `i : Fin n` is a *Type-B descent* of `w : SignedPerm n` if `i = 0` and coordinate `0`
is negative, or `i > 0` and `w.signedVal i < w.signedVal (i - 1)`. -/
def IsDescentAt {n : ℕ} (w : SignedPerm n) (i : Fin n) : Prop :=
  (i.1 = 0 ∧ w.IsNegative i) ∨
    ∃ h : 0 < i.1, w.signedVal i < w.signedVal ⟨i.1 - 1, by omega⟩

/-- Definitional unfolding of `SignedPerm.IsDescentAt`. -/
theorem isDescentAt_def {n : ℕ} (w : SignedPerm n) (i : Fin n) :
    w.IsDescentAt i ↔
      (i.1 = 0 ∧ w.IsNegative i) ∨
        ∃ h : 0 < i.1, w.signedVal i < w.signedVal ⟨i.1 - 1, by omega⟩ := by rfl

/-- Characterization of `SignedPerm.IsDescentAt`. -/
@[simp]
theorem isDescentAt_iff {n : ℕ} (w : SignedPerm n) (i : Fin n) :
    w.IsDescentAt i ↔
      (i.1 = 0 ∧ w.IsNegative i) ∨
        ∃ h : 0 < i.1, w.signedVal i < w.signedVal ⟨i.1 - 1, by omega⟩ := by rfl

/-- Decidability instance for `SignedPerm.IsDescentAt`. -/
instance instDecidablePredIsDescentAt {n : ℕ} (w : SignedPerm n) :
    DecidablePred w.IsDescentAt := fun i ↦
  if h0 : i.1 = 0 then
    if hneg : w.IsNegative i then
      isTrue ((w.isDescentAt_iff i).mpr (Or.inl ⟨h0, hneg⟩))
    else
      isFalse (fun h ↦ ((w.isDescentAt_iff i).mp h).elim
        (fun ⟨_, hn⟩ ↦ hneg hn) (fun ⟨hp, _⟩ ↦ by omega))
  else
    have hpos : 0 < i.1 := Nat.pos_of_ne_zero h0
    if hlt : w.signedVal i < w.signedVal ⟨i.1 - 1, by omega⟩ then
      isTrue ((w.isDescentAt_iff i).mpr (Or.inr ⟨hpos, hlt⟩))
    else
      isFalse (fun h ↦ ((w.isDescentAt_iff i).mp h).elim
        (fun ⟨hz, _⟩ ↦ h0 hz) (fun ⟨_, hd⟩ ↦ hlt hd))

/-- `SignedPerm.IsDescentAt` coincides with Coxeter right descents in
`SignedPerm.coxeterSystemRev n`. -/
theorem isDescentAt_iff_isRightDescent {n : ℕ} (w : SignedPerm n) (i : Fin n) :
    w.IsDescentAt i ↔ (SignedPerm.coxeterSystemRev n).IsRightDescent w i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    refine Fin.cases ?_ ?_ i
    · rw [isDescentAt_iff, isRightDescent_coxeterSystemRev_zero_iff]; simp
    · intro j
      rw [isDescentAt_iff, isRightDescent_coxeterSystemRev_succ_iff]
      simp only [Fin.val_succ, Nat.succ_ne_zero, false_and, false_or, Nat.succ_pos,
        exists_true_left]
      rfl

/-- The set of Type-B descent positions of `w : SignedPerm n`. -/
def descentSet {n : ℕ} (w : SignedPerm n) : Finset (Fin n) := Finset.univ.filter w.IsDescentAt

/-- Definitional unfolding of `SignedPerm.descentSet`. -/
theorem descentSet_def {n : ℕ} (w : SignedPerm n) :
    w.descentSet = Finset.univ.filter w.IsDescentAt := by rfl

/-- Membership characterization of `SignedPerm.descentSet`. -/
@[simp, grind =]
theorem mem_descentSet {n : ℕ} (w : SignedPerm n) (i : Fin n) :
    i ∈ w.descentSet ↔ w.IsDescentAt i := by rw [descentSet_def, Finset.mem_filter]; simp

/-- The number of Type-B descents of `w : SignedPerm n`. -/
def descentCount {n : ℕ} (w : SignedPerm n) : ℕ := w.descentSet.card

/-- Definitional unfolding of `SignedPerm.descentCount`. -/
theorem descentCount_def {n : ℕ} (w : SignedPerm n) : w.descentCount = w.descentSet.card := by rfl

/-- Every `w : SignedPerm n` has at most `n` Type-B descents. -/
theorem descentCount_le {n : ℕ} (w : SignedPerm n) : w.descentCount ≤ n := by
  rw [descentCount_def, descentSet_def]; exact (Finset.card_filter_le _ _).trans (by simp)

private def signedLetterVal {n : ℕ} (s0 : Fin n → Bool) (a : Fin n) : ℤ :=
  (if s0 a then (-1 : ℤ) else 1) * ((a.1 : ℤ) + 1)

private def signedKey {n : ℕ} (q0 : Fin n → ℕ) (s0 : Fin n → Bool) (a : Fin n) : ℕ ×ₗ ℤ :=
  toLex (q0 a, signedLetterVal s0 a)

private theorem signedKey_injective {n : ℕ} (q0 : Fin n → ℕ) (s0 : Fin n → Bool) :
    Function.Injective (signedKey q0 s0) := by
  intro a b h
  have habs := congrArg (fun x : ℕ ×ₗ ℤ ↦ (ofLex x).2.natAbs) h
  dsimp [signedKey, signedLetterVal] at habs
  have ha : ((if s0 a then (-1 : ℤ) else 1) * ((a.1 : ℤ) + 1)).natAbs = a.1 + 1 := by
    cases s0 a <;> simp <;> omega
  have hb : ((if s0 b then (-1 : ℤ) else 1) * ((b.1 : ℤ) + 1)).natAbs = b.1 + 1 := by
    cases s0 b <;> simp <;> omega
  rw [ha, hb] at habs; exact Fin.ext (Nat.succ.inj habs)

private theorem sum_signedPerm_descentCount_mul_choose (n k : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
        (Finset.univ.filter fun w : SignedPerm n ↦ w.descentCount = j).card *
          (k + n - j).choose n =
      (2 * k + 1) ^ n := by
  have hbij :
      Nat.card (Fin n → Fin (2 * k + 1)) =
        Nat.card (Σ w : SignedPerm n,
          { q : Fin n → Fin (k + 1) // IsLeftJump w.IsDescentAt k (fun i ↦ (q i).1) }) := by
    refine Nat.card_congr
      { toFun := fun f ↦
          let y : Fin n → ℤ := fun a ↦ (f a).1 - (k : ℤ)
          let q0 : Fin n → ℕ := fun a ↦ (y a).natAbs
          let s0 : Fin n → Bool := fun a ↦ decide (y a < 0)
          let π : Equiv.Perm (Fin n) := Tuple.sort (signedKey q0 s0)
          let w : SignedPerm n := ⟨π, fun i ↦ s0 (π i)⟩
          have hstrict : StrictMono (signedKey q0 s0 ∘ π) :=
            (Tuple.monotone_sort (signedKey q0 s0)).strictMono_of_injective
              ((signedKey_injective q0 s0).comp π.injective)
          have hq0_le : ∀ a : Fin n, q0 a ≤ k := fun a ↦ by
            have := (f a).isLt; dsimp [q0, y]; omega
          have hval : ∀ i : Fin n, w.signedVal i = signedLetterVal s0 (π i) := fun i ↦ by
            rw [signedVal_def, signedLetterVal]
          ⟨w, ⟨fun i ↦ ⟨q0 (π i), Nat.lt_succ_of_le (hq0_le (π i))⟩, by
            refine ⟨fun i j hij ↦ ?_, fun i ↦ hq0_le (π i), fun i h0 hD ↦ ?_, fun i hpos hD ↦ ?_⟩
            · rcases eq_or_lt_of_le hij with rfl | hlt
              · exact le_rfl
              · have hkey := Prod.Lex.lt_iff.mp (hstrict hlt)
                dsimp only [Function.comp_apply, signedKey, ofLex_toLex] at hkey ⊢
                rcases hkey with hq | ⟨hq, _⟩ <;> omega
            · rcases (w.isDescentAt_iff i).mp hD with ⟨_, hneg⟩ | ⟨hp, _⟩
              · have hneg' : y (π i) < 0 := of_decide_eq_true hneg
                dsimp only [q0]; omega
              · omega
            · rcases (w.isDescentAt_iff i).mp hD with ⟨hz, _⟩ | ⟨_, hlt⟩
              · omega
              · have hkey := Prod.Lex.lt_iff.mp
                  (hstrict (by change i.1 - 1 < i.1; omega : ⟨i.1 - 1, by omega⟩ < i))
                dsimp only [Function.comp_apply, signedKey, ofLex_toLex] at hkey ⊢
                rcases hkey with hq | ⟨_, hval_lt⟩
                · exact hq
                · rw [← hval, ← hval] at hval_lt; omega⟩⟩
        invFun := fun p ↦
          let w := p.1; let q := p.2
          fun a ↦ ⟨((if w.sign (w.perm.symm a) then -((q.1 (w.perm.symm a)).1 : ℤ)
              else ((q.1 (w.perm.symm a)).1 : ℤ)) + (k : ℤ)).toNat, by
            have hle := q.2.2.1 (w.perm.symm a); dsimp only at hle; split_ifs <;> omega⟩
        left_inv := fun f ↦ by
          funext a; apply Fin.ext; dsimp only
          have hsymm :
              (Tuple.sort (signedKey (fun x ↦ ((f x).1 - (k : ℤ)).natAbs)
                (fun x ↦ decide ((f x).1 - (k : ℤ) < 0))))
                ((Tuple.sort (signedKey (fun x ↦ ((f x).1 - (k : ℤ)).natAbs)
                  (fun x ↦ decide ((f x).1 - (k : ℤ) < 0)))).symm a) = a :=
            Equiv.apply_symm_apply _ a
          simp only [hsymm]
          have hlt : (f a).1 ≤ 2 * k := Nat.lt_succ_iff.mp (f a).isLt
          split_ifs with hneg
          · have : ((f a).1 : ℤ) - (k : ℤ) < 0 := of_decide_eq_true hneg; omega
          · have : ¬ ((f a).1 : ℤ) - (k : ℤ) < 0 := fun h ↦ hneg (decide_eq_true h); omega
        right_inv := fun ⟨w, q⟩ ↦ by
          have hsign_pos : ∀ i : Fin n, w.sign i = true → 0 < (q.1 i).1 := fun i hsi ↦ by
            by_contra h0; have hqi0 : (q.1 i).1 = 0 := by omega
            have hprefix :
                ∀ (m : ℕ) (hm : m ≤ i.1),
                  (q.1 ⟨m, by omega⟩).1 = 0 ∧ 0 < w.signedVal ⟨m, by omega⟩ := by
              intro m; induction m with
              | zero =>
                intro hm
                have hle := q.2.1 (by change 0 ≤ i.1; omega : (⟨0, by omega⟩ : Fin n) ≤ i)
                dsimp only at hle
                refine ⟨by omega, ?_⟩
                by_contra hle0
                have hneg : w.IsNegative ⟨0, by omega⟩ :=
                  (isNegative_iff_signedVal_lt_zero w _).mpr
                    (lt_of_le_of_ne (not_lt.mp hle0) (w.signedVal_ne_zero _))
                have hpos := q.2.2.2.1 ⟨0, by omega⟩ rfl
                  ((w.isDescentAt_iff _).mpr (Or.inl ⟨rfl, hneg⟩))
                dsimp only at hpos; omega
              | succ m ih =>
                intro hm; rcases ih (by omega) with ⟨hqm, hvalm⟩
                have hle := q.2.1 (by change m + 1 ≤ i.1; omega : (⟨m + 1, by omega⟩ : Fin n) ≤ i)
                dsimp only at hle
                refine ⟨by omega, ?_⟩
                by_contra hle0
                have hlt : w.signedVal ⟨m + 1, by omega⟩ < w.signedVal ⟨m, by omega⟩ := by omega
                have hltq := q.2.2.2.2 ⟨m + 1, by omega⟩ (Nat.succ_pos m)
                  ((w.isDescentAt_iff _).mpr (Or.inr ⟨Nat.succ_pos m, hlt⟩))
                have hpred : (⟨(⟨m + 1, by omega⟩ : Fin n).1 - 1, by omega⟩ : Fin n) =
                    ⟨m, by omega⟩ := Fin.ext (by dsimp only; omega)
                dsimp only at hltq; rw [hpred] at hltq; omega
            have hi_res := hprefix i.1 le_rfl
            have hi_eq : (⟨i.1, i.isLt⟩ : Fin n) = i := rfl
            have hneg : w.signedVal i < 0 := (isNegative_iff_signedVal_lt_zero w i).mp hsi
            rw [hi_eq] at hi_res; omega
          let f : Fin n → Fin (2 * k + 1) := fun a ↦
            ⟨((if w.sign (w.perm.symm a) then -((q.1 (w.perm.symm a)).1 : ℤ)
              else ((q.1 (w.perm.symm a)).1 : ℤ)) + (k : ℤ)).toNat, by
              have hle := q.2.2.1 (w.perm.symm a); dsimp only at hle; split_ifs <;> omega⟩
          let q0 : Fin n → ℕ := fun a ↦ ((f a).1 - (k : ℤ)).natAbs
          let s0 : Fin n → Bool := fun a ↦ decide (((f a).1 : ℤ) - (k : ℤ) < 0)
          have hq0_eq : ∀ i : Fin n, q0 (w.perm i) = (q.1 i).1 := fun i ↦ by
            dsimp [q0, f]; simp only [Equiv.symm_apply_apply]
            have hle := q.2.2.1 i; dsimp only at hle
            cases hsi : w.sign i <;> simp <;> omega
          have hs0_eq : ∀ i : Fin n, s0 (w.perm i) = w.sign i := fun i ↦ by
            dsimp [s0, f]; simp only [Equiv.symm_apply_apply]
            have hle := q.2.2.1 i; dsimp only at hle
            cases hsi : w.sign i
            · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, not_lt]; omega
            · have hpos := hsign_pos i hsi
              simp only [↓reduceIte, decide_eq_true_eq]; omega
          have hstrict_w : StrictMono (signedKey q0 s0 ∘ w.perm) := strictMono_of_step fun u hu ↦ by
            let v : Fin n := ⟨u.1 + 1, hu⟩
            change toLex (q0 (w.perm u), signedLetterVal s0 (w.perm u)) <
              toLex (q0 (w.perm v), signedLetterVal s0 (w.perm v))
            have hvu : signedLetterVal s0 (w.perm u) = w.signedVal u := by
              rw [signedLetterVal, hs0_eq, signedVal_def]
            have hvv : signedLetterVal s0 (w.perm v) = w.signedVal v := by
              rw [signedLetterVal, hs0_eq, signedVal_def]
            rw [hq0_eq u, hq0_eq v, hvu, hvv, Prod.Lex.lt_iff]
            have hle : (q.1 u).1 ≤ (q.1 v).1 := q.2.1 (by change u.1 ≤ u.1 + 1; omega)
            rcases eq_or_lt_of_le hle with heq | hlt
            · right; refine ⟨heq, ?_⟩
              rcases lt_trichotomy (w.signedVal u) (w.signedVal v) with hlt' | heq' | hgt'
              · exact hlt'
              · exfalso
                have habs := congrArg Int.natAbs heq'; simp only [natAbs_signedVal] at habs
                have : u.1 = v.1 :=
                  congrArg Fin.val (w.perm.injective (Fin.ext (Nat.succ.inj habs)))
                dsimp [v] at this; omega
              · exfalso
                have hltq := q.2.2.2.2 v (Nat.succ_pos _)
                  ((w.isDescentAt_iff v).mpr (Or.inr ⟨Nat.succ_pos _, hgt'⟩))
                have huv_eq : (⟨v.1 - 1, by omega⟩ : Fin n) = u := Fin.ext (by dsimp [v])
                dsimp only at hltq; rw [huv_eq] at hltq; omega
            · exact Or.inl hlt
          have hperm_eq : Tuple.sort (signedKey q0 s0) = w.perm :=
            tuple_sort_eq_of_strictMono (signedKey_injective q0 s0) hstrict_w
          have hw_eq : (⟨Tuple.sort (signedKey q0 s0),
              fun i ↦ s0 (Tuple.sort (signedKey q0 s0) i)⟩ : SignedPerm n) = w :=
            SignedPerm.ext hperm_eq (funext fun i ↦ by dsimp only; rw [hperm_eq, hs0_eq])
          refine Sigma.ext hw_eq ?_
          refine (Subtype.heq_iff_coe_eq (fun _ ↦ by
            change IsLeftJump (⟨Tuple.sort (signedKey q0 s0),
              fun i ↦ s0 (Tuple.sort (signedKey q0 s0) i)⟩ : SignedPerm n).IsDescentAt _ _ ↔ _
            rw [hw_eq])).mpr ?_
          ext i
          change q0 (Tuple.sort (signedKey q0 s0) i) = (q.1 i).1
          rw [hperm_eq, hq0_eq] }
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Nat.card_sigma] at hbij
  rw [hbij]; simp_rw [card_leftJump]
  have hmaps :
      ∀ w ∈ (Finset.univ : Finset (SignedPerm n)),
        w.descentCount ∈ Finset.range (n + 1) := fun w _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le w.descentCount_le)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcongr :
      ∑ w ∈ Finset.univ.filter (fun w : SignedPerm n ↦ w.descentCount = j),
          (k + n - (Finset.univ.filter w.IsDescentAt).card).choose n =
        ∑ _w ∈ Finset.univ.filter (fun w : SignedPerm n ↦ w.descentCount = j),
          (k + n - j).choose n :=
    Finset.sum_congr rfl fun w hw ↦ by
      rw [← SignedPerm.descentSet_def, ← SignedPerm.descentCount_def, (Finset.mem_filter.mp hw).2]
  rw [hcongr, Finset.sum_const, smul_eq_mul]

/-- **Type-B Eulerian enumeration of signed permutations**: the number of signed permutations in
`SignedPerm n` having exactly `k` Type-B Coxeter descents equals `Nat.eulerianNumberB n k`. -/
theorem card_filter_descentCount_eq_eulerianNumberB (n k : ℕ) :
    (Finset.univ.filter fun w : SignedPerm n ↦ w.descentCount = k).card =
      Nat.eulerianNumberB n k := by
  let a : ℕ → ℕ := fun j ↦ (Finset.univ.filter fun w : SignedPerm n ↦ w.descentCount = j).card
  have ha : ∀ j, n < j → a j = 0 := fun j hj ↦ by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _ hcnt; have := w.descentCount_le; omega
  have h1 := one_sub_X_pow_mul_sum_of_worpitzky (R := ℤ) (n := n) a
    (fun m ↦ (2 * m + 1) ^ n) ha (fun m ↦ sum_signedPerm_descentCount_mul_choose n m)
  have h2 := PowerSeries.one_sub_X_pow_mul_sum_two_mul_add_one_pow (R := ℤ) n
  have heq :
      ((∑ j ∈ Finset.range (n + 1), Polynomial.C (a j : ℤ) * Polynomial.X ^ j : Polynomial ℤ) :
        PowerSeries ℤ) = (Polynomial.eulerianPolyB ℤ n : PowerSeries ℤ) := by
    have hmk :
        PowerSeries.mk (fun m : ℕ ↦ (((2 * m + 1) ^ n : ℕ) : ℤ)) =
          PowerSeries.mk (fun m : ℕ ↦ ((2 * m + 1 : ℕ) : ℤ) ^ n) := by ext m; simp
    rw [hmk] at h1; exact h1.symm.trans h2
  have hk := congrArg (PowerSeries.coeff k) heq
  simp only [Polynomial.coeff_coe, Polynomial.coeff_eulerianPolyB] at hk
  have hlhs :
      (∑ j ∈ Finset.range (n + 1), Polynomial.C (a j : ℤ) * Polynomial.X ^ j).coeff k =
        (a k : ℤ) := by
    change Polynomial.lcoeff ℤ k
      (∑ j ∈ Finset.range (n + 1), Polynomial.C (a j : ℤ) * Polynomial.X ^ j) = _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]; split_ifs with hk'
    · rfl
    · rw [Finset.mem_range, not_lt] at hk'; rw [ha k (by omega), Nat.cast_zero]
  rw [hlhs] at hk; exact Int.ofNat.inj hk

/-- The number of signed permutations in `SignedPerm n` with `k` Type-B descents equals
`Combinatorics.coloredEulerianNumber 2 n k`. -/
theorem card_filter_descentCount_eq_coloredEulerianNumber (n k : ℕ) :
    (Finset.univ.filter fun w : SignedPerm n ↦ w.descentCount = k).card =
      Combinatorics.coloredEulerianNumber 2 n k := by
  rw [card_filter_descentCount_eq_eulerianNumberB, Combinatorics.coloredEulerianNumber_two]

end TypeBDescents

end SignedPerm

/-! ### Concrete witnesses -/

namespace Combinatorics

section Witnesses

/-- Concrete `3`-colored Eulerian polynomial at `n = 1`: `1 + 2 X`. -/
theorem coloredEulerianPoly_three_one (R : Type*) [CommRing R] :
    coloredEulerianPoly R 3 1 = 1 + 2 * Polynomial.X := by
  rw [coloredEulerianPoly_succ (by decide : 1 ≤ 3) 0, coloredEulerianPoly_zero]
  simp only [Polynomial.derivative_one, mul_zero, add_zero, mul_one]
  norm_num; simp only [map_ofNat]

/-- Concrete `3`-colored Eulerian polynomial at `n = 2`: `1 + 13 X + 4 X ^ 2`. -/
theorem coloredEulerianPoly_three_two (R : Type*) [CommRing R] :
    coloredEulerianPoly R 3 2 = 1 + 13 * Polynomial.X + 4 * Polynomial.X ^ 2 := by
  rw [coloredEulerianPoly_succ (by decide : 1 ≤ 3) 1, coloredEulerianPoly_three_one]
  have hd : Polynomial.derivative (1 + 2 * Polynomial.X : Polynomial R) = 2 := by simp
  have h5 : Polynomial.C (((3 * 1 + 3 - 1 : ℕ) : R)) = (5 : Polynomial R) := by
    norm_num; simp only [map_ofNat]
  have h3 : Polynomial.C ((3 : ℕ) : R) = (3 : Polynomial R) := by
    norm_num; simp only [map_ofNat]
  rw [hd, h5, h3]; ring

/-- Concrete `3`-colored Eulerian number `coloredEulerianNumber 3 2 0 = 1`. -/
theorem coloredEulerianNumber_three_two_zero : coloredEulerianNumber 3 2 0 = 1 := by
  have h := congrArg (fun p : Polynomial ℤ ↦ p.coeff 0) (coloredEulerianPoly_three_two ℤ)
  simp only [coeff_coloredEulerianPoly, Polynomial.coeff_add, AddMonoidAlgebra.coeff_one_zero,
    Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_zero, Polynomial.coeff_X_pow,
    mul_zero, add_zero] at h
  norm_num at h; exact h

/-- Concrete `3`-colored Eulerian number `coloredEulerianNumber 3 2 1 = 13`. -/
theorem coloredEulerianNumber_three_two_one : coloredEulerianNumber 3 2 1 = 13 := by
  have h := congrArg (fun p : Polynomial ℤ ↦ p.coeff 1) (coloredEulerianPoly_three_two ℤ)
  simp only [coeff_coloredEulerianPoly, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_one, Polynomial.coeff_X_pow] at h
  norm_num at h; exact Int.ofNat.inj h

/-- Concrete `3`-colored Eulerian number `coloredEulerianNumber 3 2 2 = 4`. -/
theorem coloredEulerianNumber_three_two_two : coloredEulerianNumber 3 2 2 = 4 := by
  have h := congrArg (fun p : Polynomial ℤ ↦ p.coeff 2) (coloredEulerianPoly_three_two ℤ)
  simp only [coeff_coloredEulerianPoly, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_ofNat_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow] at h
  norm_num at h; exact Int.ofNat.inj h

/-- Concrete Type-B descent counts on `SignedPerm 2`: `1, 6, 1`. -/
theorem card_signedPerm_two_descentCount :
    (Finset.univ.filter fun w : SignedPerm 2 ↦ w.descentCount = 0).card = 1 ∧
      (Finset.univ.filter fun w : SignedPerm 2 ↦ w.descentCount = 1).card = 6 ∧
      (Finset.univ.filter fun w : SignedPerm 2 ↦ w.descentCount = 2).card = 1 := by
  simp only [SignedPerm.card_filter_descentCount_eq_eulerianNumberB]; decide

end Witnesses

end Combinatorics
