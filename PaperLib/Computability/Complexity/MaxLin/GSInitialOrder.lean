module

public import PaperLib.FieldTheory.FunctionField.GarciaStichtenoth.SplittingPlaces
public import PaperLib.RingTheory.PowerSeries.TruncatedList

/-!
# Computable Splitting-Point Enumeration and Initial-Order Builders

This module provides computable list-based algorithms for the level-`m` initial order and
splitting-point enumeration of the second Garcia–Stichtenoth tower of parameter `Q`:

1. computable list enumeration `gsOmegaListOf`, `gsFiberListOf`, and `gsPointsListOf` over an
   explicit enumeration `enumE : List E` (requiring only a field `E` with `[DecidableEq E]`),
   together with their `noncomputable` `Finset.univ.toList` specializations `gsOmegaList`,
   `gsFiberList`, and `gsPointsList`, and the exact length formula
   `(gsPointsList E Q m).length = (Q - 1) * Q ^ (m + 1)` over a finite field `E` with `1 < Q`
   and `Fintype.card E = Q ^ 2`;
2. computable fixed-length polynomial, tensor-algebra, and shifted power-series builders
   (`gsDenomList`, `gsInitOrderStep`, `gsBuildInitState`, `gsBuildInitTensor`, `gsBuildInitEval`,
   `gsDenomSerStep`, `gsBuildInitSer`) computing the denominator recurrence `(p_k, e_k)`, the
   initial multiplication tensor `T_m`, the splitting-point evaluation matrix, and the uniformly
   shifted truncated power series at `P_∞`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Computability.gsOmegaListOf`, `PaperLib.Computability.gsFiberListOf`,
  `PaperLib.Computability.gsPointsListOf`: computable splitting-locus, fiber, and splitting-tuple
  enumeration over an explicit list `enumE : List E`.
* `PaperLib.Computability.gsOmegaList`, `PaperLib.Computability.gsFiberList`,
  `PaperLib.Computability.gsPointsList`: `noncomputable` `Finset.univ.toList` specializations of
  `gsOmegaListOf`, `gsFiberListOf`, and `gsPointsListOf`.
* `PaperLib.Computability.gsDenomList`: computable fixed-length denominator recurrence list.
* `PaperLib.Computability.gsBuildInitTensor`, `PaperLib.Computability.gsBuildInitEval`,
  `PaperLib.Computability.gsBuildInitSer`: computable fixed-length initial multiplication tensor,
  splitting-point evaluation matrix, and shifted truncated power series at `P_∞`.

## Main results

* `PaperLib.Computability.nodup_gsPointsListOf`, `PaperLib.Computability.mem_gsPointsListOf_iff`,
  `PaperLib.Computability.length_mem_gsPointsListOf`: exactness of computable splitting-tuple
  enumeration over `enumE : List E`.
* `PaperLib.Computability.nodup_gsPointsList`, `PaperLib.Computability.mem_gsPointsList_iff`,
  `PaperLib.Computability.length_gsPointsList`: exactness and cardinality `(Q - 1) * Q ^ (m + 1)`
  of `gsPointsList E Q m` when `1 < Q` and `Fintype.card E = Q ^ 2`.

## References

* Arnaldo Garcia and Henning Stichtenoth, *On the asymptotic behaviour of some towers of function
  fields over finite fields*, J. Number Theory 61 (1996), no. 2, 248–273,
  `doi:10.1006/jnth.1996.0147`.
* Kenneth W. Shum, Ilia Aleshnikov, P. Vijay Kumar, Henning Stichtenoth, and Vinay Deolalikar,
  *A low-complexity algorithm for the construction of algebraic-geometric codes better than the
  Gilbert–Varshamov bound*, IEEE Trans. Inform. Theory 47 (2001), no. 6, 2225–2241,
  `doi:10.1109/18.945244`.
-/

public section

open Polynomial PaperLib.FieldTheory PaperLib.PowerSeries

namespace PaperLib.Computability

/-! ### 1. Splitting-Point List Enumeration -/

section PointsEnumeration

/-- Computable list of elements of `enumE` lying in the splitting locus `α ^ Q + α ≠ 0`. -/
@[expose]
def gsOmegaListOf {E : Type*} [Field E] [DecidableEq E] (enumE : List E) (Q : ℕ) : List E :=
  enumE.filter fun α => decide (α ^ Q + α ≠ 0)

/-- Computable list of elements `b ∈ enumE` in the Artin–Schreier fiber
`b ^ Q + b = gsStepRHS Q a`. -/
@[expose]
def gsFiberListOf {E : Type*} [Field E] [DecidableEq E] (enumE : List E) (Q : ℕ) (a : E) :
    List E :=
  enumE.filter fun b => decide (b ^ Q + b = gsStepRHS Q a)

theorem nodup_gsOmegaListOf {E : Type*} [Field E] [DecidableEq E]
    {enumE : List E} (hnd : enumE.Nodup) (Q : ℕ) :
    (gsOmegaListOf enumE Q).Nodup :=
  hnd.filter _

theorem mem_gsOmegaListOf_iff {E : Type*} [Field E] [DecidableEq E]
    {enumE : List E} (hmem : ∀ a, a ∈ enumE) {Q : ℕ} {a : E} :
    a ∈ gsOmegaListOf enumE Q ↔ a ^ Q + a ≠ 0 := by
  simp [gsOmegaListOf, hmem a]

theorem nodup_gsFiberListOf {E : Type*} [Field E] [DecidableEq E]
    {enumE : List E} (hnd : enumE.Nodup) (Q : ℕ) (a : E) :
    (gsFiberListOf enumE Q a).Nodup :=
  hnd.filter _

theorem mem_gsFiberListOf_iff {E : Type*} [Field E] [DecidableEq E]
    {enumE : List E} (hmem : ∀ b, b ∈ enumE) {Q : ℕ} {a b : E} :
    b ∈ gsFiberListOf enumE Q a ↔ b ^ Q + b = gsStepRHS Q a := by
  simp [gsFiberListOf, hmem b]

/-- Computable list of all splitting tuples over `enumE`, each of length `m + 1`. -/
@[expose]
def gsPointsListOf {E : Type*} [Field E] [DecidableEq E] (enumE : List E) (Q : ℕ) :
    ℕ → List (List E)
  | 0 => (gsOmegaListOf enumE Q).map fun a => [a]
  | k + 1 =>
    (gsPointsListOf enumE Q k).flatMap fun t =>
      (gsFiberListOf enumE Q (t.getD k 0)).map fun b => t ++ [b]

theorem length_mem_gsPointsListOf {E : Type*} [Field E] [DecidableEq E]
    (enumE : List E) (Q : ℕ) :
    ∀ (m : ℕ) (t : List E), t ∈ gsPointsListOf enumE Q m → t.length = m + 1
  | 0, t, ht => by
    simp only [gsPointsListOf, List.mem_map] at ht
    obtain ⟨a, _, rfl⟩ := ht
    rfl
  | k + 1, t, ht => by
    simp only [gsPointsListOf, List.mem_flatMap, List.mem_map] at ht
    obtain ⟨u, hu, b, _, rfl⟩ := ht
    simp [length_mem_gsPointsListOf enumE Q k u hu]

theorem nodup_gsPointsListOf {E : Type*} [Field E] [DecidableEq E]
    {enumE : List E} (hnd : enumE.Nodup) (Q : ℕ) :
    ∀ m : ℕ, (gsPointsListOf enumE Q m).Nodup
  | 0 => (nodup_gsOmegaListOf hnd Q).map fun _ _ h => List.cons.inj h |>.1
  | k + 1 => by
    rw [gsPointsListOf, List.nodup_flatMap]
    refine ⟨fun u _ => (nodup_gsFiberListOf hnd Q _).map fun b₁ b₂ h => ?_, ?_⟩
    · have := List.append_cancel_left h
      exact (List.cons.inj this).1
    · refine (nodup_gsPointsListOf hnd Q k).imp_of_mem fun {u₁ u₂} hu₁ hu₂ hne t ht₁ ht₂ => ?_
      simp only [List.mem_map] at ht₁ ht₂
      obtain ⟨b₁, _, rfl⟩ := ht₁
      obtain ⟨b₂, _, hEq⟩ := ht₂
      have hlen1 := length_mem_gsPointsListOf enumE Q k u₁ hu₁
      have hlen2 := length_mem_gsPointsListOf enumE Q k u₂ hu₂
      have hu_eq : u₁ = u₂ := by
        have htake := congrArg (List.take (k + 1)) hEq.symm
        simpa [List.take_append_of_le_length, hlen1, hlen2] using htake
      exact hne hu_eq

theorem mem_gsPointsListOf_iff {E : Type*} [Field E] [DecidableEq E]
    {enumE : List E} (hmem : ∀ x, x ∈ enumE) (Q : ℕ) :
    ∀ (m : ℕ) (α : Fin (m + 1) → E),
      List.ofFn α ∈ gsPointsListOf enumE Q m ↔
        α 0 ^ Q + α 0 ≠ 0 ∧
          ∀ i : Fin m, α i.succ ^ Q + α i.succ = gsStepRHS Q (α i.castSucc)
  | 0, α => by
    simp only [gsPointsListOf, List.mem_map]
    constructor
    · rintro ⟨a, ha, hEq⟩
      have h0 : a = α 0 := by simpa [List.ofFn_succ] using hEq
      exact ⟨h0 ▸ (mem_gsOmegaListOf_iff hmem).mp ha, fun i => Fin.elim0 i⟩
    · rintro ⟨h0, _⟩
      exact ⟨α 0, (mem_gsOmegaListOf_iff hmem).mpr h0, by simp [List.ofFn_succ]⟩
  | k + 1, α => by
    simp only [gsPointsListOf, List.mem_flatMap, List.mem_map]
    let α' : Fin (k + 1) → E := fun i => α i.castSucc
    have hsplit : List.ofFn α = List.ofFn α' ++ [α (Fin.last (k + 1))] := by
      simpa [α'] using List.ofFn_succ' α
    constructor
    · rintro ⟨u, hu, b, hb, hEq⟩
      have hlen_u := length_mem_gsPointsListOf enumE Q k u hu
      have hlen_α' : (List.ofFn α').length = k + 1 := List.length_ofFn
      have hEq' : u ++ [b] = List.ofFn α' ++ [α (Fin.last (k + 1))] := hEq.trans hsplit
      have hu_eq : u = List.ofFn α' := by
        have htake := congrArg (List.take (k + 1)) hEq'
        simpa [List.take_append_of_le_length, hlen_u, hlen_α'] using htake
      have hb_eq : b = α (Fin.last (k + 1)) := by
        rw [hu_eq] at hEq'
        exact (List.cons.inj (List.append_cancel_left hEq')).1
      rw [hu_eq] at hu hb
      rw [hb_eq] at hb
      have hα' := (mem_gsPointsListOf_iff hmem Q k α').mp hu
      refine ⟨hα'.1, fun i => ?_⟩
      by_cases hi : i.val < k
      · exact hα'.2 ⟨i.val, hi⟩
      · have hil : i = Fin.last k := Fin.ext (by simp; omega)
        subst hil
        have hget : (List.ofFn α').getD k 0 = α (Fin.last k).castSucc := by
          simp only [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simp : k < (List.ofFn α').length), Option.getD_some,
            List.getElem_ofFn, α']
          rfl
        rw [hget, mem_gsFiberListOf_iff hmem] at hb
        simpa [Fin.last] using hb
    · rintro ⟨h0, hstep⟩
      have hα'_mem :
          α' 0 ^ Q + α' 0 ≠ 0 ∧
            ∀ i : Fin k, α' i.succ ^ Q + α' i.succ = gsStepRHS Q (α' i.castSucc) :=
        ⟨h0, fun i => hstep i.castSucc⟩
      refine ⟨List.ofFn α', (mem_gsPointsListOf_iff hmem Q k α').mpr hα'_mem,
        α (Fin.last (k + 1)), ?_, hsplit.symm⟩
      have hget : (List.ofFn α').getD k 0 = α (Fin.last k).castSucc := by
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp : k < (List.ofFn α').length), Option.getD_some,
          List.getElem_ofFn, α']
        rfl
      rw [hget, mem_gsFiberListOf_iff hmem]
      simpa [Fin.last] using hstep (Fin.last k)

/-- Noncomputable duplicate-free list of elements in `gsOmega E Q`, obtained by specializing
`gsOmegaListOf` to `(Finset.univ : Finset E).toList`. -/
@[expose]
noncomputable def gsOmegaList (E : Type*) [Field E] [Fintype E] [DecidableEq E] (Q : ℕ) : List E :=
  gsOmegaListOf (Finset.univ : Finset E).toList Q

/-- Noncomputable duplicate-free list of elements in `gsFiber E Q a`, obtained by specializing
`gsFiberListOf` to `(Finset.univ : Finset E).toList`. -/
@[expose]
noncomputable def gsFiberList (E : Type*) [Field E] [Fintype E] [DecidableEq E] (Q : ℕ) (a : E) :
    List E :=
  gsFiberListOf (Finset.univ : Finset E).toList Q a

theorem nodup_gsOmegaList {E : Type*} [Field E] [Fintype E] [DecidableEq E] (Q : ℕ) :
    (gsOmegaList E Q).Nodup :=
  nodup_gsOmegaListOf (Finset.nodup_toList _) Q

theorem mem_gsOmegaList_iff {E : Type*} [Field E] [Fintype E] [DecidableEq E] {Q : ℕ} {a : E} :
    a ∈ gsOmegaList E Q ↔ a ∈ gsOmega E Q := by
  rw [gsOmegaList, mem_gsOmegaListOf_iff (fun x => Finset.mem_toList.mpr (Finset.mem_univ x)),
    mem_gsOmega_iff]

theorem nodup_gsFiberList {E : Type*} [Field E] [Fintype E] [DecidableEq E] (Q : ℕ) (a : E) :
    (gsFiberList E Q a).Nodup :=
  nodup_gsFiberListOf (Finset.nodup_toList _) Q a

theorem mem_gsFiberList_iff {E : Type*} [Field E] [Fintype E] [DecidableEq E] {Q : ℕ} {a b : E} :
    b ∈ gsFiberList E Q a ↔ b ∈ gsFiber E Q a := by
  rw [gsFiberList, mem_gsFiberListOf_iff (fun x => Finset.mem_toList.mpr (Finset.mem_univ x)),
    mem_gsFiber_iff]

/-- Noncomputable list of all rational tuples in `gsPoints E Q m`, each of length `m + 1`,
obtained by specializing `gsPointsListOf` to `(Finset.univ : Finset E).toList`. -/
@[expose]
noncomputable def gsPointsList (E : Type*) [Field E] [Fintype E] [DecidableEq E] (Q : ℕ) :
    ℕ → List (List E) :=
  gsPointsListOf (Finset.univ : Finset E).toList Q

theorem length_mem_gsPointsList {E : Type*} [Field E] [Fintype E] [DecidableEq E] (Q : ℕ) :
    ∀ (m : ℕ) (t : List E), t ∈ gsPointsList E Q m → t.length = m + 1 :=
  length_mem_gsPointsListOf (Finset.univ : Finset E).toList Q

theorem nodup_gsPointsList {E : Type*} [Field E] [Fintype E] [DecidableEq E] (Q : ℕ) :
    ∀ m : ℕ, (gsPointsList E Q m).Nodup :=
  nodup_gsPointsListOf (Finset.nodup_toList _) Q

theorem mem_gsPointsList_iff {E : Type*} [Field E] [Fintype E] [DecidableEq E] (Q : ℕ) :
    ∀ (m : ℕ) (α : Fin (m + 1) → E),
      List.ofFn α ∈ gsPointsList E Q m ↔ α ∈ gsPoints E Q m := fun m α => by
  rw [gsPointsList,
    mem_gsPointsListOf_iff (fun x => Finset.mem_toList.mpr (Finset.mem_univ x)) Q m α,
    mem_gsPoints_iff, mem_gsOmega_iff]

theorem length_gsPointsList {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {Q : ℕ} (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2) (m : ℕ) :
    (gsPointsList E Q m).length = (Q - 1) * Q ^ (m + 1) := by
  have hbij : (gsPointsList E Q m).toFinset = (gsPoints E Q m).image List.ofFn := by
    ext l
    simp only [List.mem_toFinset, Finset.mem_image]
    constructor
    · intro hl
      have hlen := length_mem_gsPointsList Q m l hl
      let α : Fin (m + 1) → E := fun i => l.get (i.cast hlen.symm)
      have hof : List.ofFn α = l := by
        refine List.ext_getElem (by simp [hlen]) fun i hi _ => ?_
        simp only [List.getElem_ofFn, α, List.get_eq_getElem, Fin.val_cast]
      exact ⟨α, (mem_gsPointsList_iff Q m α).mp (hof.symm ▸ hl), hof⟩
    · rintro ⟨α, hα, rfl⟩
      exact (mem_gsPointsList_iff Q m α).mpr hα
  rw [← List.toFinset_card_of_nodup (nodup_gsPointsList Q m), hbij,
    Finset.card_image_of_injective _ List.ofFn_injective, card_gsPoints hQ hcard m]

end PointsEnumeration

/-! ### 2. Computable Fixed-Length Initial-Order Builders -/

section ConstructiveInitialOrder

/-- Fixed-length polynomial power `p ^ n mod X ^ L`. -/
@[expose]
def polyPowTrunc {E : Type*} [Semiring E] (L : ℕ) (p : List E) : ℕ → List E
  | 0 => psOne L
  | n + 1 => polyMulTrunc L p (polyPowTrunc L p n)

theorem polyPowTrunc_zero {E : Type*} [Semiring E] (L : ℕ) (p : List E) :
    polyPowTrunc L p 0 = psOne L := rfl

theorem polyPowTrunc_succ {E : Type*} [Semiring E] (L : ℕ) (p : List E) (n : ℕ) :
    polyPowTrunc L p (n + 1) = polyMulTrunc L p (polyPowTrunc L p n) := rfl

@[simp]
theorem length_polyPowTrunc {E : Type*} [Semiring E] (L : ℕ) (p : List E) (n : ℕ) :
    (polyPowTrunc L p n).length = L := by
  cases n with
  | zero => exact length_psOne L
  | succ n => exact length_polyMulTrunc L p _

/-- Fixed-length monomial `X ^ d` of length `L`. -/
@[expose]
def polyMonomial (E : Type*) [Zero E] [One E] (L d : ℕ) : List E :=
  (List.range L).map fun k => if k = d then 1 else 0

@[simp]
theorem length_polyMonomial (E : Type*) [Zero E] [One E] (L d : ℕ) :
    (polyMonomial E L d).length = L := by simp [polyMonomial]

theorem getD_polyMonomial (E : Type*) [Zero E] [One E] (L d k : ℕ) :
    (polyMonomial E L d).getD k 0 = if k < L then (if k = d then 1 else 0) else 0 := by
  by_cases hk : k < L
  · simp [polyMonomial, List.getD_eq_getElem?_getD, hk]
  · simp [polyMonomial, List.getD_eq_getElem?_getD, Nat.le_of_not_lt hk]

theorem listToPoly_polyMonomial {E : Type*} [Semiring E] {L d : ℕ} (hd : d < L) :
    listToPoly (polyMonomial E L d) = (X : E[X]) ^ d := by
  ext k
  rw [coeff_listToPoly, Polynomial.coeff_X_pow]
  by_cases hk : k < L
  · simp [polyMonomial, List.getD_eq_getElem?_getD, hk, eq_comm]
  · have hne : k ≠ d := by omega
    simp [polyMonomial, List.getD_eq_getElem?_getD, Nat.le_of_not_lt hk, hne]

/-- Multiply two vectors `a, b ∈ E[X]^D` using multiplication tensor `T` modulo `X ^ L`. -/
@[expose]
def algMul {E : Type*} [Semiring E] (L : ℕ) (T : List (List (List (List E))))
    (a b : List (List E)) : List (List E) :=
  let D := T.length
  (List.range D).map fun c =>
    polySum L ((List.range D).flatMap fun i =>
      (List.range D).map fun j =>
        polyMulTrunc L (polyMulTrunc L (a.getD i []) (b.getD j []))
          (((T.getD i []).getD j []).getD c []))

@[simp]
theorem length_algMul {E : Type*} [Semiring E] (L : ℕ) (T : List (List (List (List E))))
    (a b : List (List E)) : (algMul L T a b).length = T.length := by
  simp [algMul]

theorem length_mem_algMul {E : Type*} [Semiring E] {L : ℕ} {T : List (List (List (List E)))}
    {a b : List (List E)} {r : List E} (hr : r ∈ algMul L T a b) : r.length = L := by
  simp only [algMul, List.mem_map] at hr
  obtain ⟨_, _, rfl⟩ := hr
  exact length_polySum L _

theorem getD_algMul {E : Type*} [Semiring E] (L : ℕ) (T : List (List (List (List E))))
    (a b : List (List E)) {k : ℕ} (hk : k < T.length) :
    (algMul L T a b).getD k [] =
      polySum L ((List.range T.length).flatMap fun i =>
        (List.range T.length).map fun j =>
          polyMulTrunc L (polyMulTrunc L (a.getD i []) (b.getD j []))
            (((T.getD i []).getD j []).getD k [])) := by
  simp [algMul, List.getD_eq_getElem?_getD, hk]

/-- Positive-exponent power `w ^ n` (`n ≥ 1`) in an algebra with tensor `T` modulo `X ^ L`. -/
@[expose]
def algPowPos {E : Type*} [Semiring E] (L : ℕ) (T : List (List (List (List E))))
    (w : List (List E)) : ℕ → List (List E)
  | 0 => w
  | 1 => w
  | n + 1 => algMul L T w (algPowPos L T w n)

/-- Right-shift a length-`N` truncated power series by `s` positions (`T ^ s * f mod T ^ N`). -/
@[expose]
def psShiftRight {E : Type*} [Zero E] (N s : ℕ) (f : List E) : List E :=
  (List.range N).map fun k => if s ≤ k then f.getD (k - s) 0 else 0

@[simp]
theorem length_psShiftRight {E : Type*} [Zero E] (N s : ℕ) (f : List E) :
    (psShiftRight N s f).length = N := by simp [psShiftRight]

theorem getD_psShiftRight {E : Type*} [Zero E] (N s : ℕ) (f : List E) (k : ℕ) :
    (psShiftRight N s f).getD k 0 =
      if k < N then (if s ≤ k then f.getD (k - s) 0 else 0) else 0 := by
  by_cases hk : k < N
  · rw [ite_eq_left hk]
    simp [psShiftRight, List.getD_eq_getElem?_getD, hk]
  · rw [ite_eq_right hk]
    simp [psShiftRight, List.getD_eq_getElem?_getD, Nat.le_of_not_lt hk]

/-- One step of the computable polynomial denominator recurrence `(p_k, e_k)`. -/
@[expose]
def gsDenomListStep {E : Type*} [Semiring E] (L Q : ℕ) (pe : List E × List E) :
    List E × List E :=
  let p := pe.1
  let e := pe.2
  let pNext := polyMulTrunc L (polyMulTrunc L p p) e
  let eBase := polyMulTrunc L (polyPowTrunc L p (Q - 1)) e
  let eNext := polyPowTrunc L eBase Q
  (pNext, eNext)

theorem gsDenomListStep_fst {E : Type*} [Semiring E] (L Q : ℕ) (pe : List E × List E) :
    (gsDenomListStep L Q pe).1 = polyMulTrunc L (polyMulTrunc L pe.1 pe.1) pe.2 := rfl

theorem gsDenomListStep_snd {E : Type*} [Semiring E] (L Q : ℕ) (pe : List E × List E) :
    (gsDenomListStep L Q pe).2 =
      polyPowTrunc L (polyMulTrunc L (polyPowTrunc L pe.1 (Q - 1)) pe.2) Q := rfl

/-- Computable list `[(p_0, e_0), ..., (p_m, e_m)]` of length-`L` polynomial denominators. -/
@[expose]
def gsDenomList (E : Type*) [Semiring E] (L Q : ℕ) : ℕ → List (List E × List E)
  | 0 => [(polyAdd L (polyMonomial E L (Q - 1)) (psOne L), polyMonomial E L Q)]
  | k + 1 =>
    let prev := gsDenomList E L Q k
    let last := prev.getD k ([], [])
    prev ++ [gsDenomListStep L Q last]

theorem gsDenomList_zero (E : Type*) [Semiring E] (L Q : ℕ) :
    gsDenomList E L Q 0 =
      [(polyAdd L (polyMonomial E L (Q - 1)) (psOne L), polyMonomial E L Q)] := rfl

theorem gsDenomList_succ (E : Type*) [Semiring E] (L Q k : ℕ) :
    gsDenomList E L Q (k + 1) =
      gsDenomList E L Q k ++ [gsDenomListStep L Q ((gsDenomList E L Q k).getD k ([], []))] := rfl

@[simp]
theorem length_gsDenomList (E : Type*) [Semiring E] (L Q : ℕ) :
    ∀ k : ℕ, (gsDenomList E L Q k).length = k + 1
  | 0 => rfl
  | k + 1 => by simp [gsDenomList, length_gsDenomList E L Q k]

theorem getD_gsDenomList_of_le {E : Type*} [Semiring E] (L Q : ℕ) :
    ∀ {k m : ℕ}, k ≤ m →
      (gsDenomList E L Q m).getD k ([], []) = (gsDenomList E L Q k).getD k ([], []) := by
  intro k m hkm; induction m with
  | zero => cases Nat.le_zero.mp hkm; rfl
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
    · rfl
    · rw [gsDenomList_succ, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [length_gsDenomList]; omega), ← List.getD_eq_getElem?_getD]
      exact ih (by omega)

/-- Computable one-step tensor & `(g, h)` update from level `k` to level `k + 1`. -/
@[expose]
def gsInitOrderStep {E : Type*} [Ring E] (L Q : ℕ)
    (p e : List E) (T : List (List (List (List E)))) (g h : List (List E)) :
    List (List (List (List E))) × List (List E) × List (List E) :=
  let D := T.length
  let D' := Q * D
  let a := polyPowTrunc L p (Q - 1)
  let negA := polySub L (List.replicate L 0) a
  -- Precompute `g * T_{α, β}` for every `(α, β)`!
  let gMulT : List (List (List (List E))) :=
    (List.range D).map fun α =>
      (List.range D).map fun β =>
        algMul L T g ((T.getD α []).getD β [])
  let T' : List (List (List (List E))) :=
    (List.range D').map fun i =>
      let qi := i / D; let α := i % D
      (List.range D').map fun j =>
        let qj := j / D; let β := j % D
        (List.range D').map fun k =>
          let qk := k / D; let γ := k % D
          if qi + qj < Q then
            if qk = qi + qj then ((T.getD α []).getD β []).getD γ [] else List.replicate L 0
          else
            let r := qi + qj - Q
            if qk = r + 1 then
              polyMulTrunc L negA (((T.getD α []).getD β []).getD γ [])
            else if qk = r then
              polyMulTrunc L a (((gMulT.getD α []).getD β []).getD γ [])
            else List.replicate L 0
  let pe := polyMulTrunc L p e
  -- `g' = p * e * u_{k+1} - u_{k+1}^2 * h`: block 1 coord 0 gets `pe`, block 2 gets `-h`.
  let g' : List (List E) :=
    (List.range D').map fun k =>
      let qk := k / D; let γ := k % D
      if qk = 1 ∧ γ = 0 then pe
      else if qk = 2 then polySub L (List.replicate L 0) (h.getD γ [])
      else List.replicate L 0
  -- `w = (u_{k+1}^{Q-1} + p^{Q-1}) * h`: block `Q - 1` gets `h`, block `0` gets `a * h`.
  let w : List (List E) :=
    (List.range D').map fun k =>
      let qk := k / D; let γ := k % D
      if qk = Q - 1 then h.getD γ []
      else if qk = 0 then polyMulTrunc L a (h.getD γ [])
      else List.replicate L 0
  let coeffW := polyPowTrunc L (polyMulTrunc L a e) (Q - 1)
  let wPowQ := algPowPos L T' w Q
  let h' : List (List E) :=
    (List.range D').map fun k =>
      polyAdd L (polyMulTrunc L coeffW (w.getD k [])) (wPowQ.getD k [])
  (T', g', h')

theorem gsInitOrderStep_fst {E : Type*} [Ring E] (L Q : ℕ) (p e : List E)
    (T : List (List (List (List E)))) (g h : List (List E)) :
    (gsInitOrderStep L Q p e T g h).1 =
      let D := T.length; let a := polyPowTrunc L p (Q - 1)
      let gMulT := (List.range D).map fun α =>
        (List.range D).map fun β => algMul L T g ((T.getD α []).getD β [])
      (List.range (Q * D)).map fun i => (List.range (Q * D)).map fun j =>
        (List.range (Q * D)).map fun k =>
          if i / D + j / D < Q then
            if k / D = i / D + j / D then ((T.getD (i % D) []).getD (j % D) []).getD (k % D) []
            else List.replicate L 0
          else if k / D = i / D + j / D - Q + 1 then
            polyMulTrunc L (polySub L (List.replicate L 0) a)
              (((T.getD (i % D) []).getD (j % D) []).getD (k % D) [])
          else if k / D = i / D + j / D - Q then
            polyMulTrunc L a (((gMulT.getD (i % D) []).getD (j % D) []).getD (k % D) [])
          else List.replicate L 0 := rfl

theorem gsInitOrderStep_snd_fst {E : Type*} [Ring E] (L Q : ℕ) (p e : List E)
    (T : List (List (List (List E)))) (g h : List (List E)) :
    (gsInitOrderStep L Q p e T g h).2.1 = (List.range (Q * T.length)).map fun k =>
      if k / T.length = 1 ∧ k % T.length = 0 then polyMulTrunc L p e
      else if k / T.length = 2 then polySub L (List.replicate L 0) (h.getD (k % T.length) [])
      else List.replicate L 0 := rfl

theorem gsInitOrderStep_snd_snd {E : Type*} [Ring E] (L Q : ℕ) (p e : List E)
    (T : List (List (List (List E)))) (g h : List (List E)) :
    (gsInitOrderStep L Q p e T g h).2.2 =
      let a := polyPowTrunc L p (Q - 1)
      let w := (List.range (Q * T.length)).map fun k =>
        if k / T.length = Q - 1 then h.getD (k % T.length) []
        else if k / T.length = 0 then polyMulTrunc L a (h.getD (k % T.length) [])
        else List.replicate L 0
      (List.range (Q * T.length)).map fun k => polyAdd L
        (polyMulTrunc L (polyPowTrunc L (polyMulTrunc L a e) (Q - 1)) (w.getD k []))
        ((algPowPos L (gsInitOrderStep L Q p e T g h).1 w Q).getD k []) := rfl

@[simp] theorem length_gsInitOrderStep_fst {E : Type*} [Ring E] (L Q : ℕ) (p e : List E)
    (T : List (List (List (List E)))) (g h : List (List E)) :
    (gsInitOrderStep L Q p e T g h).1.length = Q * T.length := by simp [gsInitOrderStep]

@[simp] theorem length_gsInitOrderStep_snd_fst {E : Type*} [Ring E] (L Q : ℕ) (p e : List E)
    (T : List (List (List (List E)))) (g h : List (List E)) :
    (gsInitOrderStep L Q p e T g h).2.1.length = Q * T.length := by simp [gsInitOrderStep]

@[simp] theorem length_gsInitOrderStep_snd_snd {E : Type*} [Ring E] (L Q : ℕ) (p e : List E)
    (T : List (List (List (List E)))) (g h : List (List E)) :
    (gsInitOrderStep L Q p e T g h).2.2.length = Q * T.length := by simp [gsInitOrderStep]

/-- Computable initial tensor `T_m` (together with `g_m, h_m`) for level `m` of the GS tower. -/
@[expose]
def gsBuildInitState (E : Type*) [Ring E] (L Q : ℕ) :
    ℕ → List (List (List (List E))) × List (List E) × List (List E)
  | 0 => ([[[psOne L]]], [polyMonomial E L Q], [polyAdd L (polyMonomial E L (Q - 1)) (psOne L)])
  | k + 1 =>
    let prev := gsBuildInitState E L Q k
    let pe := (gsDenomList E L Q k).getD k ([], [])
    gsInitOrderStep L Q pe.1 pe.2 prev.1 prev.2.1 prev.2.2

theorem gsBuildInitState_succ (E : Type*) [Ring E] (L Q k : ℕ) :
    gsBuildInitState E L Q (k + 1) =
      let prev := gsBuildInitState E L Q k; let pe := (gsDenomList E L Q k).getD k ([], [])
      gsInitOrderStep L Q pe.1 pe.2 prev.1 prev.2.1 prev.2.2 := rfl

@[simp] theorem length_gsBuildInitState_fst (E : Type*) [Ring E] (L Q : ℕ) :
    ∀ k : ℕ, (gsBuildInitState E L Q k).1.length = Q ^ k
  | 0 => rfl
  | k + 1 => by
    rw [gsBuildInitState_succ, length_gsInitOrderStep_fst, length_gsBuildInitState_fst E L Q k,
      pow_succ']

theorem gsBuildInitState_zero_fst (E : Type*) [Ring E] (L Q : ℕ) :
    (gsBuildInitState E L Q 0).1 = [[[psOne L]]] := rfl

/-- Computable initial multiplication tensor `T_m` of shape `Q ^ m × Q ^ m × Q ^ m × L`. -/
@[expose]
def gsBuildInitTensor (E : Type*) [Ring E] (L Q m : ℕ) : List (List (List (List E))) :=
  (gsBuildInitState E L Q m).1

/-- Computable initial evaluation matrix (`Q ^ m × |pts|`): entry `(t, idx)` evaluates the
`t`-th initial basis element `v_t` at the `idx`-th splitting point `pts[idx]`. -/
@[expose]
def gsBuildInitEval {E : Type*} [Semiring E] (L Q m : ℕ) (pts : List (List E)) : List (List E) :=
  let denoms := gsDenomList E L Q m
  let step : ℕ × List (List E) → ℕ × List (List E) := fun st =>
    let k := st.1
    let curEval := st.2
    let pk := (denoms.getD k ([], [])).1
    let uVals : List E := pts.map fun tup => polyEval (tup.getD 0 0) pk * tup.getD (k + 1) 0
    let nextEval := (List.range Q).flatMap fun q =>
      curEval.map fun row =>
        (List.range pts.length).map fun idx => (uVals.getD idx 0) ^ q * row.getD idx 0
    (k + 1, nextEval)
  (step^[m] (0, [List.replicate pts.length 1])).2

/-- Computable shifted Laurent series of `(p_k(x_0), e_k(x_0))` at `P_∞` (tracked alongside
their exact pole shifts `(s_p, s_e)`). -/
@[expose]
def gsDenomSerStep {E : Type*} [Semiring E] (N Q : ℕ) (st : (List E × ℕ) × (List E × ℕ)) :
    (List E × ℕ) × (List E × ℕ) :=
  let pS := st.1.1; let sp := st.1.2
  let eS := st.2.1; let se := st.2.2
  let pNext := polyMulTrunc N (polyMulTrunc N pS pS) eS
  let spNext := 2 * sp + se
  let eBase := polyMulTrunc N (polyPowTrunc N pS (Q - 1)) eS
  let seBase := (Q - 1) * sp + se
  ((pNext, spNext), (polyPowTrunc N eBase Q, Q * seBase))

theorem gsDenomSerStep_eq {E : Type*} [Semiring E] (N Q : ℕ) (st : (List E × ℕ) × (List E × ℕ)) :
    gsDenomSerStep N Q st =
      ((polyMulTrunc N (polyMulTrunc N st.1.1 st.1.1) st.2.1, 2 * st.1.2 + st.2.2),
       (polyPowTrunc N (polyMulTrunc N (polyPowTrunc N st.1.1 (Q - 1)) st.2.1) Q,
         Q * ((Q - 1) * st.1.2 + st.2.2))) := rfl

/-- Computable initial shifted Laurent series matrix (`Q ^ m × N`) representing
`t ^ L_pole * v_t mod t ^ N` for every initial basis element `v_t` (`L_pole = 2 * D ^ 3`). -/
@[expose]
def gsBuildInitSer {E : Type*} [Semiring E] (N Q m D L_pole : ℕ)
    (coordSeries : List (List E)) (shifts : List ℕ) : List (List E) :=
  let s0 := coordSeries.getD 0 []
  let p0Ser := polyAdd N (polyPowTrunc N s0 (Q - 1)) (polyMonomial E N ((Q - 1) * D))
  let e0Ser := polyPowTrunc N s0 Q
  let initDen : (List E × ℕ) × (List E × ℕ) := ((p0Ser, (Q - 1) * D), (e0Ser, Q * D))
  let step : (ℕ × ((List E × ℕ) × (List E × ℕ))) × List (List E × ℕ) →
      (ℕ × ((List E × ℕ) × (List E × ℕ))) × List (List E × ℕ) := fun st =>
    let k := st.1.1
    let den := st.1.2
    let cur := st.2
    let pS := den.1.1; let sp := den.1.2
    let xNextS := coordSeries.getD (k + 1) []
    let sxNext := shifts.getD (k + 1) 0
    let uS := polyMulTrunc N pS xNextS
    let su := sp + sxNext
    let next := (List.range Q).flatMap fun q =>
      let uPow := polyPowTrunc N uS q
      cur.map fun pair => (polyMulTrunc N uPow pair.1, q * su + pair.2)
    ((k + 1, gsDenomSerStep N Q den), next)
  let raw := (step^[m] ((0, initDen), [(psOne N, 0)])).2
  raw.map fun pair => psShiftRight N (L_pole - pair.2) pair.1

theorem length_mem_gsBuildInitSer {E : Type*} [Semiring E] {N Q m D L_pole : ℕ}
    {coordSeries : List (List E)} {shifts : List ℕ} {row : List E}
    (hrow : row ∈ gsBuildInitSer N Q m D L_pole coordSeries shifts) : row.length = N := by
  simp only [gsBuildInitSer, List.mem_map] at hrow; rcases hrow with ⟨_, _, rfl⟩
  exact length_psShiftRight N _ _

end ConstructiveInitialOrder

end PaperLib.Computability
