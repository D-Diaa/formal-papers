module

public import PaperLib.Logic.Denumerable.CantorFueterPolya.DenumerableBijections
public import PaperLib.NumberTheory.ContinuedFractions.SternDiatomic.CalkinWilf

import PaperLib.Computability.TuringMachine.Fractran
import PaperLib.Data.Nat.Zeckendorf
import PaperLib.Logic.ProofTheory.BitListCodec
import PaperLib.NumberTheory.ContinuedFractions.CalkinWilf.Basic
import PaperLib.NumberTheory.ContinuedFractions.SpecialLinearNat.CalkinWilf
import PaperLib.NumberTheory.ContinuedFractions.SternBrocot.CalkinWilf
import PaperLib.NumberTheory.ContinuedFractions.SternDiatomic.CoprimePairs
import PaperLib.NumberTheory.ContinuedFractions.SternDiatomic.Tree
import Mathlib.Basic.Denumerable
import Mathlib.Data.PNat.Prime
import Mathlib.Data.Rat.Denumerable

/-!
# Calkin–Wilf Tree, Newman's Recurrence, Hyperbinary Representations, and Euclidean Run-Lengths

This module formalizes the classical connections between the Calkin–Wilf enumeration of the
positive rationals $\mathbb{Q}_{>0}$, hyperbinary representations counting `Nat.fusc (n + 1)`,
Moshe Newman's floor recurrence `q ↦ (2 * ⌊q⌋ + 1 - q)⁻¹`, the `Denumerable` bijection between
$\mathbb{N}^+$ and $\{q : \mathbb{Q} \mid 0 < q\}$, and Euclidean additive run-length decoding
of adjacent coprime values of Stern's diatomic sequence, proved under standard Lean axioms.

## Main definitions

* `PaperLib.CalkinWilf.evalHyperbinary`, `PaperLib.CalkinWilf.IsHyperbinaryRep`,
  `PaperLib.CalkinWilf.hyperbinaryList`, `PaperLib.CalkinWilf.hyperbinaryCount`: little-endian
  hyperbinary evaluation, canonical hyperbinary representations without trailing zeros,
  constructive enumeration list, and exact representation count.
* `PaperLib.CalkinWilf.newmanNext`, `PaperLib.CalkinWilf.newmanSeq`,
  `PaperLib.CalkinWilf.posRatEquivPNat`: Moshe Newman's successor map, its iterate sequence
  starting from `1`, and the explicit equivalence `ℕ+ ≃ {q : ℚ // 0 < q}`.
* `PaperLib.CalkinWilf.euclidRunLengths`, `PaperLib.CalkinWilf.evalBinaryRuns`,
  `PaperLib.CalkinWilf.evalEuclidRuns`: Euclidean additive subtraction run-lengths and inverse
  binary-index and consecutive-pair decoders.

## Main results

* `PaperLib.CalkinWilf.hyperbinaryCount_eq_fusc_succ`,
  `PaperLib.CalkinWilf.card_hyperbinaryRep_eq_fusc_succ`,
  `PaperLib.CalkinWilf.calkinWilf_hyperbinaryStern_exactRatio_simp`: exact identification of
  `hyperbinaryCount n`, `Nat.card {d : List ℕ // IsHyperbinaryRep n d}`, and `Nat.fusc (n + 1)`,
  together with reduced rational ratio formulas for `Nat.calkinWilf`.
* `PaperLib.CalkinWilf.coe_denumerablePosRat_ofNat`, `PaperLib.CalkinWilf.denumerablePosRat_ofNat`,
  `PaperLib.CalkinWilf.newmanSuccessor_floorFormula_enumPosRat_bij`: agreement of Newman's
  iterates with `Nat.calkinWilf`, bijectivity onto `{q : ℚ // 0 < q}`, and compatibility with
  `PaperLib.Logic.ArithmeticCodingDenumerable.denumerablePosRat`.
* `PaperLib.Nat.fusc_two_pow_mul_add_one`, `PaperLib.Nat.fusc_two_pow_mul_succ_sub_one`,
  `PaperLib.CalkinWilf.sternDiatomic_coprimeAdjacent_euclidRunLength`: adjacent coprimality,
  dyadic run-length shift identities, and invertible Euclidean run-length coding.
* Cross-carrier bridges: power-of-two evaluations, Stern–Brocot branch bounds, unique `ℕ+`
  hyperbinary-ratio preimages, Fibonacci worst-case Euclidean run-length coprimality and Cassini
  determinant identity, and `Denumerable` equivalences with `ℚ` and `List ℕ`.

## References

* N. Calkin and H. S. Wilf, *Recounting the Rationals*, American Mathematical Monthly 107 (2000),
  360–363, DOI: `10.1080/00029890.2000.12005205`.
* D. E. Knuth, C. P. Rupert, A. Smith, and R. Stong, *Recounting the Rationals, Continued: 10906*,
  American Mathematical Monthly 110 (2003), 642–643, DOI: `10.2307/3647762`.
* B. Bates, M. W. Bunder, and K. P. Tognetti, *Linking the Calkin–Wilf and Stern–Brocot trees*,
  European Journal of Combinatorics 31 (2010), 1637–1661, DOI: `10.1016/j.ejc.2010.04.002`.
* B. Reznick, *Some Binary Partition Functions*, in *Analytic Number Theory* (Progress in
  Mathematics, vol. 85), Birkhäuser, 1990, 451–477, DOI: `10.1007/978-1-4612-3464-7_29`.
* H. B. Enderton, *Elements of Set Theory*, Academic Press, 1977, ISBN: `978-0-12-238440-0`.
-/

public section

namespace PaperLib.CalkinWilf

section HyperbinarySection

/-- Little-endian evaluation of a hyperbinary digit list `d : List ℕ`:
`evalHyperbinary [] = 0` and `evalHyperbinary (a :: rest) = a + 2 * evalHyperbinary rest`. -/
def evalHyperbinary : List ℕ → ℕ
  | [] => 0
  | a :: rest => a + 2 * evalHyperbinary rest

/-- Unapplied definitional identity for `evalHyperbinary`. -/
theorem evalHyperbinary_def :
    evalHyperbinary = List.rec 0 (fun a _ r ↦ a + 2 * r) := by
  funext d
  induction d with
  | nil => rfl
  | cons a rest ih => simp [evalHyperbinary, ih]

@[simp, grind =]
theorem evalHyperbinary_nil : evalHyperbinary [] = 0 := by
  simp only [evalHyperbinary]

@[simp, grind =]
theorem evalHyperbinary_cons (a : ℕ) (rest : List ℕ) :
    evalHyperbinary (a :: rest) = a + 2 * evalHyperbinary rest := by
  simp only [evalHyperbinary]

theorem evalHyperbinary_singleton (a : ℕ) : evalHyperbinary [a] = a := by
  simp

private lemma getLast?_eq_some_zero_of_evalHyperbinary_eq_zero :
    ∀ {d : List ℕ}, d ≠ [] → evalHyperbinary d = 0 → d.getLast? = some 0
  | [], hd, _ => (hd rfl).elim
  | [a], _, he => by
      have ha : a = 0 := by simpa using he
      simp [ha]
  | a :: b :: rest, _, he => by
      have htail : evalHyperbinary (b :: rest) = 0 := by
        rw [evalHyperbinary_cons] at he
        omega
      have ih := getLast?_eq_some_zero_of_evalHyperbinary_eq_zero (List.cons_ne_nil b rest) htail
      simpa [List.getLast?_cons_cons] using ih

/-- Predicate characterizing canonical hyperbinary representations of `n : ℕ`:
every digit lies in `{0, 1, 2}`, there is no trailing zero (`d.getLast? ≠ some 0`), and
`evalHyperbinary d = n`. -/
def IsHyperbinaryRep (n : ℕ) (d : List ℕ) : Prop :=
  (∀ a ∈ d, a ≤ 2) ∧ d.getLast? ≠ some 0 ∧ evalHyperbinary d = n

/-- Unapplied definitional identity for `IsHyperbinaryRep`. -/
theorem isHyperbinaryRep_def (n : ℕ) (d : List ℕ) :
    IsHyperbinaryRep n d =
      ((∀ a ∈ d, a ≤ 2) ∧ d.getLast? ≠ some 0 ∧ evalHyperbinary d = n) := by
  simp only [IsHyperbinaryRep]

@[grind =]
theorem isHyperbinaryRep_iff (n : ℕ) (d : List ℕ) :
    IsHyperbinaryRep n d ↔
      (∀ a ∈ d, a ≤ 2) ∧ d.getLast? ≠ some 0 ∧ evalHyperbinary d = n := by
  simp only [IsHyperbinaryRep]

theorem isHyperbinaryRep_zero_iff (d : List ℕ) :
    IsHyperbinaryRep 0 d ↔ d = [] := by
  constructor
  · rintro ⟨_, hlast, heval⟩
    by_contra hd
    exact hlast (getLast?_eq_some_zero_of_evalHyperbinary_eq_zero hd heval)
  · rintro rfl
    simp [IsHyperbinaryRep]

private lemma getLast?_cons_ne_some_zero_iff {a : ℕ} {rest : List ℕ}
    (ha : a = 0 → rest ≠ []) :
    (a :: rest).getLast? ≠ some 0 ↔ rest.getLast? ≠ some 0 := by
  cases rest with
  | nil =>
      have ha0 : a ≠ 0 := fun h ↦ ha h rfl
      simp [ha0]
  | cons b t =>
      simp [List.getLast?_cons_cons]

/-- Odd characterization of `IsHyperbinaryRep`: every hyperbinary representation of `2 * m + 1`
has least significant digit `1` followed by a hyperbinary representation of `m`. -/
theorem isHyperbinaryRep_two_mul_add_one_iff (m : ℕ) (d : List ℕ) :
    IsHyperbinaryRep (2 * m + 1) d ↔ ∃ rest, d = 1 :: rest ∧ IsHyperbinaryRep m rest := by
  constructor
  · rintro ⟨hd, hlast, heval⟩
    cases d with
    | nil => simp at heval
    | cons a rest =>
        have ha2 : a ≤ 2 := hd a (by simp)
        have ha1 : a = 1 := by
          simp only [evalHyperbinary_cons] at heval
          omega
        subst ha1
        refine ⟨rest, rfl, ?_, ?_, ?_⟩
        · intro x hx
          exact hd x (by simp [hx])
        · exact (getLast?_cons_ne_some_zero_iff (by simp)).mp hlast
        · simp only [evalHyperbinary_cons] at heval
          omega
  · rintro ⟨rest, rfl, hrest, hlast, heval⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · omega
      · exact hrest x hx
    · exact (getLast?_cons_ne_some_zero_iff (by simp)).mpr hlast
    · simp only [evalHyperbinary_cons, heval]
      omega

/-- Even positive characterization of `IsHyperbinaryRep`: every hyperbinary representation of
`2 * m + 2` begins either with `0` followed by a representation of `m + 1`, or with `2` followed
by a representation of `m`. -/
theorem isHyperbinaryRep_two_mul_add_two_iff (m : ℕ) (d : List ℕ) :
    IsHyperbinaryRep (2 * m + 2) d ↔
      (∃ rest, d = 0 :: rest ∧ IsHyperbinaryRep (m + 1) rest) ∨
        (∃ rest, d = 2 :: rest ∧ IsHyperbinaryRep m rest) := by
  constructor
  · rintro ⟨hd, hlast, heval⟩
    cases d with
    | nil => simp at heval
    | cons a rest =>
        have ha2 : a ≤ 2 := hd a (by simp)
        have ha02 : a = 0 ∨ a = 2 := by
          simp only [evalHyperbinary_cons] at heval
          omega
        rcases ha02 with rfl | rfl
        · refine Or.inl ⟨rest, rfl, ?_, ?_, ?_⟩
          · intro x hx
            exact hd x (by simp [hx])
          · have hne : rest ≠ [] := by
              rintro rfl
              simp at heval
            exact (getLast?_cons_ne_some_zero_iff fun _ ↦ hne).mp hlast
          · simp only [evalHyperbinary_cons] at heval
            omega
        · refine Or.inr ⟨rest, rfl, ?_, ?_, ?_⟩
          · intro x hx
            exact hd x (by simp [hx])
          · exact (getLast?_cons_ne_some_zero_iff (by simp)).mp hlast
          · simp only [evalHyperbinary_cons] at heval
            omega
  · rintro (⟨rest, rfl, hrest, hlast, heval⟩ | ⟨rest, rfl, hrest, hlast, heval⟩)
    · have hne : rest ≠ [] := by
        rintro rfl
        simp at heval
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · omega
        · exact hrest x hx
      · exact (getLast?_cons_ne_some_zero_iff fun _ ↦ hne).mpr hlast
      · simp only [evalHyperbinary_cons, heval]
        omega
    · refine ⟨?_, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · omega
        · exact hrest x hx
      · exact (getLast?_cons_ne_some_zero_iff (by simp)).mpr hlast
      · simp only [evalHyperbinary_cons, heval]
        omega

/-- Constructive enumeration of all canonical hyperbinary representations of `n : ℕ`. -/
def hyperbinaryList : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 =>
    if (n + 1) % 2 = 1 then
      (hyperbinaryList ((n + 1) / 2)).map (1 :: ·)
    else
      (hyperbinaryList ((n + 1) / 2)).map (0 :: ·) ++
        (hyperbinaryList ((n + 1) / 2 - 1)).map (2 :: ·)
termination_by n => n
decreasing_by all_goals omega

@[simp, grind =]
theorem hyperbinaryList_zero : hyperbinaryList 0 = [[]] := by
  rw [hyperbinaryList]

theorem hyperbinaryList_two_mul_add_one (m : ℕ) :
    hyperbinaryList (2 * m + 1) = (hyperbinaryList m).map (1 :: ·) := by
  have h1 : 2 * m + 1 = (2 * m) + 1 := rfl
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  conv_lhs => rw [h1, hyperbinaryList]
  simp [hmod, hdiv]

theorem hyperbinaryList_two_mul_add_two (m : ℕ) :
    hyperbinaryList (2 * m + 2) =
      (hyperbinaryList (m + 1)).map (0 :: ·) ++ (hyperbinaryList m).map (2 :: ·) := by
  have h1 : 2 * m + 2 = (2 * m + 1) + 1 := rfl
  have hmod : (2 * m + 2) % 2 ≠ 1 := by omega
  have hdiv : (2 * m + 2) / 2 = m + 1 := by omega
  conv_lhs => rw [h1, hyperbinaryList]
  simp [hmod, hdiv]

/-- Every list `hyperbinaryList n` is duplicate-free (`Nodup`). -/
theorem hyperbinaryList_nodup (n : ℕ) : (hyperbinaryList n).Nodup := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      rcases n with _ | k
      · simp
      · rcases Nat.even_or_odd' (k + 1) with ⟨m, hm | hm⟩
        · rcases m with _ | m
          · omega
          · have hm_eq : k + 1 = 2 * m + 2 := by omega
            rw [hm_eq, hyperbinaryList_two_mul_add_two]
            have hnd1 : ((hyperbinaryList (m + 1)).map (0 :: ·)).Nodup :=
              (ih (m + 1) (by omega)).map (fun _ _ h ↦ (List.cons.inj h).2)
            have hnd2 : ((hyperbinaryList m).map (2 :: ·)).Nodup :=
              (ih m (by omega)).map (fun _ _ h ↦ (List.cons.inj h).2)
            refine List.nodup_append.mpr ⟨hnd1, hnd2, ?_⟩
            intro d1 hd1 d2 hd2 heq
            simp only [List.mem_map] at hd1 hd2
            rcases hd1 with ⟨r1, _, rfl⟩
            rcases hd2 with ⟨r2, _, rfl⟩
            exact absurd (List.cons.inj heq).1 (by decide)
        · have hm_eq : k + 1 = 2 * m + 1 := hm
          rw [hm_eq, hyperbinaryList_two_mul_add_one]
          exact (ih m (by omega)).map (fun _ _ h ↦ (List.cons.inj h).2)

/-- Membership in `hyperbinaryList n` is equivalent to `IsHyperbinaryRep n`. -/
@[simp, grind =]
theorem mem_hyperbinaryList_iff (n : ℕ) (d : List ℕ) :
    d ∈ hyperbinaryList n ↔ IsHyperbinaryRep n d := by
  induction n using Nat.strong_induction_on generalizing d with
  | ind n ih =>
      rcases n with _ | k
      · rw [hyperbinaryList_zero, isHyperbinaryRep_zero_iff]
        simp
      · rcases Nat.even_or_odd' (k + 1) with ⟨m, hm | hm⟩
        · rcases m with _ | m
          · omega
          · have hm_eq : k + 1 = 2 * m + 2 := by omega
            rw [hm_eq, hyperbinaryList_two_mul_add_two, isHyperbinaryRep_two_mul_add_two_iff]
            simp only [List.mem_append, List.mem_map]
            constructor
            · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
              · exact Or.inl ⟨r, rfl, (ih (m + 1) (by omega) r).mp hr⟩
              · exact Or.inr ⟨r, rfl, (ih m (by omega) r).mp hr⟩
            · rintro (⟨r, rfl, hr⟩ | ⟨r, rfl, hr⟩)
              · exact Or.inl ⟨r, (ih (m + 1) (by omega) r).mpr hr, rfl⟩
              · exact Or.inr ⟨r, (ih m (by omega) r).mpr hr, rfl⟩
        · have hm_eq : k + 1 = 2 * m + 1 := hm
          rw [hm_eq, hyperbinaryList_two_mul_add_one, isHyperbinaryRep_two_mul_add_one_iff]
          simp only [List.mem_map]
          constructor
          · rintro ⟨r, hr, rfl⟩
            exact ⟨r, rfl, (ih m (by omega) r).mp hr⟩
          · rintro ⟨r, rfl, hr⟩
            exact ⟨r, (ih m (by omega) r).mpr hr, rfl⟩

/-- The number of canonical hyperbinary representations of `n : ℕ`. -/
def hyperbinaryCount (n : ℕ) : ℕ :=
  (hyperbinaryList n).length

/-- Unapplied definitional identity for `hyperbinaryCount`. -/
theorem hyperbinaryCount_def :
    hyperbinaryCount = fun n : ℕ ↦ (hyperbinaryList n).length := by
  funext n
  simp only [hyperbinaryCount]

theorem hyperbinaryCount_apply (n : ℕ) :
    hyperbinaryCount n = (hyperbinaryList n).length := by
  simp only [hyperbinaryCount]

@[simp, grind =]
theorem hyperbinaryCount_zero : hyperbinaryCount 0 = 1 := by
  simp [hyperbinaryCount]

theorem hyperbinaryCount_two_mul_add_one (m : ℕ) :
    hyperbinaryCount (2 * m + 1) = hyperbinaryCount m := by
  simp [hyperbinaryCount, hyperbinaryList_two_mul_add_one]

theorem hyperbinaryCount_two_mul_add_two (m : ℕ) :
    hyperbinaryCount (2 * m + 2) = hyperbinaryCount (m + 1) + hyperbinaryCount m := by
  simp [hyperbinaryCount, hyperbinaryList_two_mul_add_two]

/-- Stern's diatomic shift theorem: `hyperbinaryCount n = Nat.fusc (n + 1)` for all `n : ℕ`. -/
theorem hyperbinaryCount_eq_fusc_succ (n : ℕ) : hyperbinaryCount n = Nat.fusc (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      rcases n with _ | k
      · simp
      · rcases Nat.even_or_odd' (k + 1) with ⟨m, hm | hm⟩
        · rcases m with _ | m
          · omega
          · have hm_eq : k + 1 = 2 * m + 2 := by omega
            have h1 : 2 * m + 2 + 1 = 2 * (m + 1) + 1 := by omega
            rw [hm_eq, hyperbinaryCount_two_mul_add_two, h1, Nat.fusc_two_mul_add_one,
              ih (m + 1) (by omega), ih m (by omega)]
            omega
        · have hm_eq : k + 1 = 2 * m + 1 := hm
          have h1 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
          rw [hm_eq, hyperbinaryCount_two_mul_add_one, h1, Nat.fusc_two_mul, ih m (by omega)]

theorem hyperbinaryCount_pos (n : ℕ) : 0 < hyperbinaryCount n := by
  rw [hyperbinaryCount_eq_fusc_succ]
  exact Nat.fusc_pos (Nat.succ_pos n)

/-- Cardinality of the subtype of hyperbinary representations equals `hyperbinaryCount n`. -/
theorem card_hyperbinaryRep_eq_hyperbinaryCount (n : ℕ) :
    Nat.card {d : List ℕ // IsHyperbinaryRep n d} = hyperbinaryCount n := by
  let f : Fin (hyperbinaryList n).length → {d : List ℕ // IsHyperbinaryRep n d} :=
    fun i ↦ ⟨(hyperbinaryList n)[i], (mem_hyperbinaryList_iff n _).mp (List.getElem_mem _)⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro i j hij
      have hval : (hyperbinaryList n)[i.1] = (hyperbinaryList n)[j.1] := congrArg Subtype.val hij
      exact Fin.ext (((hyperbinaryList_nodup n).getElem_inj_iff).mp hval)
    · rintro ⟨d, hd⟩
      obtain ⟨i, hi, hid⟩ := List.mem_iff_getElem.mp ((mem_hyperbinaryList_iff n d).mpr hd)
      exact ⟨⟨i, hi⟩, Subtype.ext hid⟩
  rw [hyperbinaryCount_apply, ← Nat.card_fin (hyperbinaryList n).length]
  exact (Nat.card_congr (Equiv.ofBijective f hbij)).symm

/-- `Nat.card {d : List ℕ // IsHyperbinaryRep n d} = Nat.fusc (n + 1)`. -/
theorem card_hyperbinaryRep_eq_fusc_succ (n : ℕ) :
    Nat.card {d : List ℕ // IsHyperbinaryRep n d} = Nat.fusc (n + 1) := by
  rw [card_hyperbinaryRep_eq_hyperbinaryCount, hyperbinaryCount_eq_fusc_succ]

/-- Exact ratio representation of `Nat.calkinWilf n` using `hyperbinaryCount`. -/
theorem calkinWilf_eq_hyperbinaryCount_div (n : ℕ) :
    Nat.calkinWilf n = (hyperbinaryCount n : ℚ) / (hyperbinaryCount (n + 1) : ℚ) := by
  rw [Nat.calkinWilf_def, hyperbinaryCount_eq_fusc_succ n, hyperbinaryCount_eq_fusc_succ (n + 1)]

/-- Shifted `ℕ+` ratio representation of `Nat.calkinWilf (k.1 - 1)`. -/
theorem calkinWilf_pnat_sub_one_eq_hyperbinary (k : ℕ+) :
    Nat.calkinWilf (k.1 - 1) = (hyperbinaryCount (k.1 - 1) : ℚ) / (hyperbinaryCount k.1 : ℚ) := by
  have hk : k.1 - 1 + 1 = k.1 := Nat.sub_add_cancel k.2
  rw [calkinWilf_eq_hyperbinaryCount_div (k.1 - 1), hk]

/-- Exact Calkin–Wilf, hyperbinary, and Stern diatomic ratio theorem: identifies
`hyperbinaryCount n`, `Nat.card {d : List ℕ // IsHyperbinaryRep n d}`, `Nat.fusc (n + 1)`,
and the reduced numerator/denominator and `ℕ+`-shifted rational ratios of `Nat.calkinWilf`. -/
theorem calkinWilf_hyperbinaryStern_exactRatio_simp (n : ℕ) :
    hyperbinaryCount n = Nat.fusc (n + 1) ∧
      Nat.card {d : List ℕ // IsHyperbinaryRep n d} = Nat.fusc (n + 1) ∧
      Nat.calkinWilf n = (hyperbinaryCount n : ℚ) / (hyperbinaryCount (n + 1) : ℚ) ∧
      (Nat.calkinWilf n).num = (hyperbinaryCount n : ℤ) ∧
      (Nat.calkinWilf n).den = hyperbinaryCount (n + 1) ∧
      ∀ k : ℕ+,
        Nat.calkinWilf (k.1 - 1) =
          (hyperbinaryCount (k.1 - 1) : ℚ) / (hyperbinaryCount k.1 : ℚ) := by
  refine ⟨hyperbinaryCount_eq_fusc_succ n, card_hyperbinaryRep_eq_fusc_succ n,
    calkinWilf_eq_hyperbinaryCount_div n, ?_, ?_, calkinWilf_pnat_sub_one_eq_hyperbinary⟩
  · rw [Nat.calkinWilf_num, hyperbinaryCount_eq_fusc_succ]
  · rw [Nat.calkinWilf_den, hyperbinaryCount_eq_fusc_succ]

end HyperbinarySection

section NewmanBijectionSection

/-- Moshe Newman's successor map on rationals: `q ↦ (2 * ⌊q⌋ + 1 - q)⁻¹`. -/
def newmanNext (q : ℚ) : ℚ :=
  (2 * (⌊q⌋ : ℚ) + 1 - q)⁻¹

/-- Unapplied definitional identity for `newmanNext`. -/
theorem newmanNext_def :
    newmanNext = fun q : ℚ ↦ (2 * (⌊q⌋ : ℚ) + 1 - q)⁻¹ := by
  funext q
  simp only [newmanNext]

@[simp, grind =]
theorem newmanNext_apply (q : ℚ) :
    newmanNext q = (2 * (⌊q⌋ : ℚ) + 1 - q)⁻¹ := by
  simp only [newmanNext]

/-- Positivity preservation for `newmanNext`: if `0 < q`, then `0 < newmanNext q`. -/
theorem newmanNext_pos {q : ℚ} (hq : 0 < q) : 0 < newmanNext q := by
  rw [newmanNext_apply, inv_pos]
  have hfl_nn : (0 : ℚ) ≤ (⌊q⌋ : ℚ) := by
    exact_mod_cast Int.floor_nonneg.mpr hq.le
  have hlt : q < (⌊q⌋ : ℚ) + 1 := Int.lt_floor_add_one q
  linarith

/-- One-step match between Moshe Newman's map and `Nat.calkinWilf`. -/
theorem newmanNext_calkinWilf (n : ℕ) :
    newmanNext (Nat.calkinWilf n) = Nat.calkinWilf (n + 1) := by
  rw [newmanNext_apply]
  exact (Nat.calkinWilf_succ_eq_inv_floor_sub n).symm

/-- Iterated Moshe Newman sequence starting from `1`: `newmanSeq n = newmanNext^[n] 1`. -/
def newmanSeq (n : ℕ) : ℚ :=
  newmanNext^[n] 1

/-- Unapplied definitional identity for `newmanSeq`. -/
theorem newmanSeq_def :
    newmanSeq = fun n : ℕ ↦ newmanNext^[n] 1 := by
  funext n
  simp only [newmanSeq]

@[simp, grind =]
theorem newmanSeq_zero : newmanSeq 0 = 1 := by
  simp [newmanSeq]

@[simp, grind =]
theorem newmanSeq_succ (n : ℕ) : newmanSeq (n + 1) = newmanNext (newmanSeq n) := by
  simp [newmanSeq, Function.iterate_succ_apply']

/-- Every term of `newmanSeq` is strictly positive. -/
theorem newmanSeq_pos (n : ℕ) : 0 < newmanSeq n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [newmanSeq_succ]
      exact newmanNext_pos ih

/-- Exact equality between `newmanSeq` and `Nat.calkinWilf`. -/
theorem newmanSeq_eq_calkinWilf (n : ℕ) : newmanSeq n = Nat.calkinWilf n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [newmanSeq_succ, ih, newmanNext_calkinWilf]

/-- Bijectivity of `n ↦ ⟨newmanSeq n, newmanSeq_pos n⟩ : ℕ → {q : ℚ // 0 < q}`. -/
theorem newmanSeq_bijective :
    Function.Bijective (fun n : ℕ ↦ (⟨newmanSeq n, newmanSeq_pos n⟩ : {q : ℚ // 0 < q})) := by
  have hfun :
      (fun n : ℕ ↦ (⟨newmanSeq n, newmanSeq_pos n⟩ : {q : ℚ // 0 < q})) =
        fun n : ℕ ↦ (⟨Nat.calkinWilf n, Nat.calkinWilf_pos n⟩ : {q : ℚ // 0 < q}) := by
    funext n
    exact Subtype.ext (newmanSeq_eq_calkinWilf n)
  rw [hfun]
  exact Nat.calkinWilf_bijective

/-- Explicit equivalence `ℕ+ ≃ {q : ℚ // 0 < q}` mapping `k : ℕ+` to
`hyperbinaryCount (k.1 - 1) / hyperbinaryCount k.1`. -/
noncomputable def posRatEquivPNat : ℕ+ ≃ {q : ℚ // 0 < q} where
  toFun k :=
    ⟨(hyperbinaryCount (k.1 - 1) : ℚ) / (hyperbinaryCount k.1 : ℚ),
      div_pos (Nat.cast_pos.mpr (hyperbinaryCount_pos _))
        (Nat.cast_pos.mpr (hyperbinaryCount_pos _))⟩
  invFun q := ⟨Rat.calkinWilfSeqEquiv.symm q + 1, Nat.succ_pos _⟩
  left_inv k := by
    apply PNat.coe_inj.mp
    have hsub :
        (⟨(hyperbinaryCount (k.1 - 1) : ℚ) / (hyperbinaryCount k.1 : ℚ),
            div_pos (Nat.cast_pos.mpr (hyperbinaryCount_pos _))
              (Nat.cast_pos.mpr (hyperbinaryCount_pos _))⟩ : {q : ℚ // 0 < q}) =
          Rat.calkinWilfSeqEquiv (k.1 - 1) :=
      Subtype.ext (calkinWilf_pnat_sub_one_eq_hyperbinary k).symm
    change Rat.calkinWilfSeqEquiv.symm
        ⟨(hyperbinaryCount (k.1 - 1) : ℚ) / (hyperbinaryCount k.1 : ℚ), _⟩ + 1 = k.1
    rw [hsub, Equiv.symm_apply_apply]
    exact Nat.sub_add_cancel k.2
  right_inv q := by
    apply Subtype.ext
    change (hyperbinaryCount ((Rat.calkinWilfSeqEquiv.symm q + 1) - 1) : ℚ) /
        (hyperbinaryCount (Rat.calkinWilfSeqEquiv.symm q + 1) : ℚ) = q.1
    have hsub : (Rat.calkinWilfSeqEquiv.symm q + 1) - 1 = Rat.calkinWilfSeqEquiv.symm q :=
      Nat.add_sub_cancel _ 1
    rw [hsub, ← calkinWilf_eq_hyperbinaryCount_div, Rat.calkinWilfSeqEquiv_symm_apply]

@[simp, grind =]
theorem coe_posRatEquivPNat (k : ℕ+) :
    (posRatEquivPNat k : ℚ) =
      (hyperbinaryCount (k.1 - 1) : ℚ) / (hyperbinaryCount k.1 : ℚ) := by
  simp only [posRatEquivPNat]
  rfl

theorem posRatEquivPNat_eq_calkinWilf (k : ℕ+) :
    (posRatEquivPNat k : ℚ) = Nat.calkinWilf (k.1 - 1) := by
  rw [coe_posRatEquivPNat, calkinWilf_pnat_sub_one_eq_hyperbinary]

theorem posRatEquivPNat_eq_newmanSeq (k : ℕ+) :
    (posRatEquivPNat k : ℚ) = newmanSeq (k.1 - 1) := by
  rw [posRatEquivPNat_eq_calkinWilf, newmanSeq_eq_calkinWilf]

theorem posRatEquivPNat_bijective : Function.Bijective posRatEquivPNat :=
  posRatEquivPNat.bijective

/-- `Denumerable.ofNat` under `PaperLib.Logic.ArithmeticCodingDenumerable.denumerablePosRat`
agrees with `newmanSeq`. -/
theorem coe_denumerablePosRat_ofNat (n : ℕ) :
    (@Denumerable.ofNat {q : ℚ // 0 < q}
      PaperLib.Logic.ArithmeticCodingDenumerable.denumerablePosRat n : ℚ) = newmanSeq n := by
  rw [PaperLib.Logic.ArithmeticCodingDenumerable.denumerablePosRat_ofNat]
  induction n with
  | zero =>
      rw [PaperLib.Logic.ArithmeticCodingDenumerable.calkinWilfSternBrocotPosRatEquiv_zero,
        newmanSeq_zero]
  | succ n ih =>
      rw [PaperLib.Logic.ArithmeticCodingDenumerable.calkinWilf_newman_recurrence, one_div, ih,
        newmanSeq_succ, newmanNext_apply]

/-- Subtype equality identifying `Denumerable.ofNat` under
`PaperLib.Logic.ArithmeticCodingDenumerable.denumerablePosRat` with
`⟨newmanSeq n, newmanSeq_pos n⟩`. -/
theorem denumerablePosRat_ofNat (n : ℕ) :
    @Denumerable.ofNat {q : ℚ // 0 < q}
      PaperLib.Logic.ArithmeticCodingDenumerable.denumerablePosRat n =
        ⟨newmanSeq n, newmanSeq_pos n⟩ :=
  Subtype.ext (coe_denumerablePosRat_ofNat n)

/-- Main theorem bundling Moshe Newman's floor recurrence, exact equality with `Nat.calkinWilf`,
bijectivity of `newmanSeq`, bijectivity of `posRatEquivPNat`, and `Denumerable.ofNat`
compatibility with `PaperLib.Logic.ArithmeticCodingDenumerable.denumerablePosRat`. -/
theorem newmanSuccessor_floorFormula_enumPosRat_bij :
    (∀ n : ℕ, newmanSeq (n + 1) = (2 * (⌊newmanSeq n⌋ : ℚ) + 1 - newmanSeq n)⁻¹) ∧
      (∀ n : ℕ, newmanSeq n = Nat.calkinWilf n) ∧
      Function.Bijective
        (fun n : ℕ ↦ (⟨newmanSeq n, newmanSeq_pos n⟩ : {q : ℚ // 0 < q})) ∧
      Function.Bijective posRatEquivPNat ∧
      (∀ n : ℕ,
        (@Denumerable.ofNat {q : ℚ // 0 < q}
          PaperLib.Logic.ArithmeticCodingDenumerable.denumerablePosRat n : ℚ) = newmanSeq n) :=
  ⟨fun n ↦ newmanSeq_succ n ▸ newmanNext_apply (newmanSeq n), newmanSeq_eq_calkinWilf,
    newmanSeq_bijective, posRatEquivPNat_bijective, coe_denumerablePosRat_ofNat⟩

end NewmanBijectionSection

end PaperLib.CalkinWilf

namespace PaperLib.Nat

/-- Dyadic run-length shift for trailing `0`-runs:
`Nat.fusc (2 ^ r * m + 1) = r * Nat.fusc m + Nat.fusc (m + 1)`. -/
theorem fusc_two_pow_mul_add_one (r m : ℕ) :
    Nat.fusc (2 ^ r * m + 1) = r * Nat.fusc m + Nat.fusc (m + 1) := by
  have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  rw [Nat.fusc_two_pow_mul_add m h1, Nat.fusc_two_pow_sub_one, Nat.fusc_one, one_mul]

/-- Dyadic run-length shift for trailing `1`-runs:
`Nat.fusc (2 ^ r * (m + 1) - 1) = Nat.fusc m + r * Nat.fusc (m + 1)`. -/
theorem fusc_two_pow_mul_succ_sub_one (r m : ℕ) :
    Nat.fusc (2 ^ r * (m + 1) - 1) = Nat.fusc m + r * Nat.fusc (m + 1) := by
  have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have hle : 2 ^ r - 1 ≤ 2 ^ r := Nat.sub_le _ _
  have heq : 2 ^ r * (m + 1) - 1 = 2 ^ r * m + (2 ^ r - 1) := by
    rw [mul_add, mul_one]
    omega
  have hsub : 2 ^ r - (2 ^ r - 1) = 1 := by omega
  rw [heq, Nat.fusc_two_pow_mul_add m hle, hsub, Nat.fusc_one, one_mul, Nat.fusc_two_pow_sub_one]

end PaperLib.Nat

namespace PaperLib.CalkinWilf

section EuclidRunLengthSection

/-- Adjacent coprimality of `hyperbinaryCount`. -/
theorem hyperbinaryCount_coprime_succ (n : ℕ) :
    Nat.Coprime (hyperbinaryCount n) (hyperbinaryCount (n + 1)) := by
  rw [hyperbinaryCount_eq_fusc_succ n, hyperbinaryCount_eq_fusc_succ (n + 1)]
  exact Nat.fusc_coprime_succ (n + 1)

/-- Euclidean additive subtraction run-length list for positive pairs `(a, b)`:
* if `a = 0 ∨ b = 0`, returns `[]`;
* if `a < b`, emits `r = (b - 1) / a` (number of subtractions `b - r * a` keeping remainder `≥ 1`)
  and recurses on `(a, b - r * a)`;
* if `b ≤ a`, emits `r = a / b`, terminating with `[r]` if `b ∣ a`, or recursing on `(a % b, b)`. -/
def euclidRunLengths (a b : ℕ) : List ℕ :=
  if a = 0 ∨ b = 0 then []
  else if a < b then
    let r := (b - 1) / a
    r :: euclidRunLengths a (b - r * a)
  else
    let r := a / b
    if a % b = 0 then [r]
    else r :: euclidRunLengths (a % b) b
termination_by a + b
decreasing_by
  · have ha0 : a ≠ 0 := fun h ↦ ‹¬ (a = 0 ∨ b = 0)› (Or.inl h)
    have hdiv_pos : 0 < (b - 1) / a := Nat.div_pos (by omega) (Nat.pos_of_ne_zero ha0)
    have hprod_pos : 0 < (b - 1) / a * a := Nat.mul_pos hdiv_pos (Nat.pos_of_ne_zero ha0)
    omega
  · have hb0 : b ≠ 0 := fun h ↦ ‹¬ (a = 0 ∨ b = 0)› (Or.inr h)
    have hmod : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb0)
    omega

theorem euclidRunLengths_of_lt {a b : ℕ} (ha : 0 < a) (hlt : a < b) :
    euclidRunLengths a b = ((b - 1) / a) :: euclidRunLengths a (b - ((b - 1) / a) * a) := by
  have hnz : ¬ (a = 0 ∨ b = 0) := by omega
  conv_lhs => rw [euclidRunLengths]
  simp [hnz, hlt]

theorem euclidRunLengths_of_ge_dvd {a b : ℕ} (hb : 0 < b) (hle : b ≤ a) (hdvd : a % b = 0) :
    euclidRunLengths a b = [a / b] := by
  have hnz : ¬ (a = 0 ∨ b = 0) := by omega
  have hnlt : ¬ a < b := by omega
  conv_lhs => rw [euclidRunLengths]
  simp [hnz, hnlt, hdvd]

theorem euclidRunLengths_of_ge_not_dvd {a b : ℕ} (hb : 0 < b) (hle : b ≤ a)
    (hndvd : a % b ≠ 0) :
    euclidRunLengths a b = (a / b) :: euclidRunLengths (a % b) b := by
  have hnz : ¬ (a = 0 ∨ b = 0) := by omega
  have hnlt : ¬ a < b := by omega
  conv_lhs => rw [euclidRunLengths]
  simp [hnz, hnlt, hndvd]

@[simp, grind =]
theorem euclidRunLengths_self {a : ℕ} (ha : 0 < a) : euclidRunLengths a a = [1] := by
  rw [euclidRunLengths_of_ge_dvd ha le_rfl (Nat.mod_self a), Nat.div_self ha]

private lemma euclidRunLengths_nonempty_pos_aux (s : ℕ) :
    ∀ a b : ℕ, a + b = s → 0 < a → 0 < b →
      euclidRunLengths a b ≠ [] ∧ ∀ r ∈ euclidRunLengths a b, 0 < r := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
      intro a b hs ha hb
      rcases lt_or_ge a b with hlt | hle
      · have hmul : (b - 1) / a * a ≤ b - 1 := Nat.div_mul_le_self (b - 1) a
        have hr_pos : 0 < (b - 1) / a := Nat.div_pos (by omega) ha
        have hb' : 0 < b - ((b - 1) / a) * a := by omega
        have hlt_s : a + (b - ((b - 1) / a) * a) < s := by
          have hprod : 0 < ((b - 1) / a) * a := Nat.mul_pos hr_pos ha
          omega
        obtain ⟨_, htail⟩ := ih _ hlt_s a (b - ((b - 1) / a) * a) rfl ha hb'
        rw [euclidRunLengths_of_lt ha hlt]
        refine ⟨List.cons_ne_nil _ _, ?_⟩
        intro r hr
        simp only [List.mem_cons] at hr
        rcases hr with rfl | hr
        · exact hr_pos
        · exact htail r hr
      · have hr_pos : 0 < a / b := Nat.div_pos hle hb
        by_cases hmod : a % b = 0
        · rw [euclidRunLengths_of_ge_dvd hb hle hmod]
          refine ⟨List.cons_ne_nil _ _, ?_⟩
          intro r hr
          simp only [List.mem_singleton] at hr
          rwa [hr]
        · have ha' : 0 < a % b := Nat.pos_of_ne_zero hmod
          have hmod_lt : a % b < b := Nat.mod_lt a hb
          have hlt_s : a % b + b < s := by omega
          obtain ⟨_, htail⟩ := ih _ hlt_s (a % b) b rfl ha' hb
          rw [euclidRunLengths_of_ge_not_dvd hb hle hmod]
          refine ⟨List.cons_ne_nil _ _, ?_⟩
          intro r hr
          simp only [List.mem_cons] at hr
          rcases hr with rfl | hr
          · exact hr_pos
          · exact htail r hr

theorem euclidRunLengths_nonempty {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    euclidRunLengths a b ≠ [] :=
  (euclidRunLengths_nonempty_pos_aux (a + b) a b rfl ha hb).1

theorem euclidRunLengths_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∀ r ∈ euclidRunLengths a b, 0 < r :=
  (euclidRunLengths_nonempty_pos_aux (a + b) a b rfl ha hb).2

private lemma euclidRunLengths_length_parity_aux (s : ℕ) :
    ∀ a b : ℕ, a + b = s → 0 < a → 0 < b →
      (a < b → (euclidRunLengths a b).length % 2 = 0) ∧
        (b ≤ a → (euclidRunLengths a b).length % 2 = 1) := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
      intro a b hs ha hb
      constructor
      · intro hlt
        have hr_pos : 0 < (b - 1) / a := Nat.div_pos (by omega) ha
        have _hprod : 0 < ((b - 1) / a) * a := Nat.mul_pos hr_pos ha
        have hdiv : ((b - 1) / a) * a + (b - 1) % a = b - 1 := by
          rw [Nat.mul_comm]
          exact Nat.div_add_mod (b - 1) a
        have hmod_lt : (b - 1) % a < a := Nat.mod_lt (b - 1) ha
        have hb' : 0 < b - ((b - 1) / a) * a := by omega
        have hle' : b - ((b - 1) / a) * a ≤ a := by omega
        have ih' := (ih _ (by omega) a (b - ((b - 1) / a) * a) rfl ha hb').2 hle'
        rw [euclidRunLengths_of_lt ha hlt, List.length_cons]
        omega
      · intro hle
        by_cases hmod : a % b = 0
        · rw [euclidRunLengths_of_ge_dvd hb hle hmod]
          simp
        · have ha' : 0 < a % b := Nat.pos_of_ne_zero hmod
          have hlt' : a % b < b := Nat.mod_lt a hb
          have ih' := (ih _ (by omega) (a % b) b rfl ha' hb).1 hlt'
          rw [euclidRunLengths_of_ge_not_dvd hb hle hmod, List.length_cons]
          omega

theorem euclidRunLengths_length_mod_two_of_lt {a b : ℕ} (ha : 0 < a) (hlt : a < b) :
    (euclidRunLengths a b).length % 2 = 0 :=
  (euclidRunLengths_length_parity_aux (a + b) a b rfl ha (by omega)).1 hlt

theorem euclidRunLengths_length_mod_two_of_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hle : b ≤ a) :
    (euclidRunLengths a b).length % 2 = 1 :=
  (euclidRunLengths_length_parity_aux (a + b) a b rfl ha hb).2 hle

/-- Reconstruction of the positive integer `k` (Calkin–Wilf tree index) from its LSB-to-MSB
binary run-length list `rs`. -/
def evalBinaryRuns : List ℕ → ℕ
  | [] => 0
  | [r] => 2 ^ r - 1
  | r :: rest =>
      let m := evalBinaryRuns rest
      if rest.length % 2 = 1 then 2 ^ r * m
      else 2 ^ r * (m + 1) - 1

@[simp, grind =]
theorem evalBinaryRuns_nil : evalBinaryRuns [] = 0 := by
  simp only [evalBinaryRuns]

@[simp, grind =]
theorem evalBinaryRuns_singleton (r : ℕ) : evalBinaryRuns [r] = 2 ^ r - 1 := by
  simp only [evalBinaryRuns]

theorem evalBinaryRuns_cons_cons (r s : ℕ) (rest : List ℕ) :
    evalBinaryRuns (r :: s :: rest) =
      if (s :: rest).length % 2 = 1 then 2 ^ r * evalBinaryRuns (s :: rest)
      else 2 ^ r * (evalBinaryRuns (s :: rest) + 1) - 1 := by
  simp only [evalBinaryRuns]

/-- Reconstruction of the adjacent `Nat.fusc` pair `(a, b)` directly from Euclidean
run-lengths `rs`. -/
def evalEuclidRuns : List ℕ → ℕ × ℕ
  | [] => (1, 1)
  | [r] => (r, 1)
  | r :: rest =>
      let p := evalEuclidRuns rest
      if rest.length % 2 = 1 then (p.1, r * p.1 + p.2)
      else (p.1 + r * p.2, p.2)

@[simp, grind =]
theorem evalEuclidRuns_nil : evalEuclidRuns [] = (1, 1) := by
  simp only [evalEuclidRuns]

@[simp, grind =]
theorem evalEuclidRuns_singleton (r : ℕ) : evalEuclidRuns [r] = (r, 1) := by
  simp only [evalEuclidRuns]

theorem evalEuclidRuns_cons_cons (r s : ℕ) (rest : List ℕ) :
    evalEuclidRuns (r :: s :: rest) =
      if (s :: rest).length % 2 = 1 then
        ((evalEuclidRuns (s :: rest)).1,
          r * (evalEuclidRuns (s :: rest)).1 + (evalEuclidRuns (s :: rest)).2)
      else
        ((evalEuclidRuns (s :: rest)).1 + r * (evalEuclidRuns (s :: rest)).2,
          (evalEuclidRuns (s :: rest)).2) := by
  simp only [evalEuclidRuns]

theorem evalBinaryRuns_pos : ∀ {rs : List ℕ}, rs ≠ [] → (∀ r ∈ rs, 0 < r) → 0 < evalBinaryRuns rs
  | [], hne, _ => (hne rfl).elim
  | [r], _, hpos => by
      have hr : 1 ≤ r := hpos r (by simp)
      have _hpow : 2 ≤ 2 ^ r := by
        calc
          2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
      simp [evalBinaryRuns_singleton]
      omega
  | r :: s :: rest, _, hpos => by
      have htail : 0 < evalBinaryRuns (s :: rest) :=
        evalBinaryRuns_pos (List.cons_ne_nil s rest) (fun x hx ↦ hpos x (by simp [hx]))
      have hpow : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      rw [evalBinaryRuns_cons_cons]
      split_ifs
      · exact Nat.mul_pos hpow htail
      · have hmul : 2 ≤ 2 ^ r * (evalBinaryRuns (s :: rest) + 1) := by
          calc
            2 = 1 * 2 := by norm_num
            _ ≤ 2 ^ r * (evalBinaryRuns (s :: rest) + 1) := Nat.mul_le_mul hpow (by omega)
        omega

/-- Every nonempty positive run-length list reconstructs the consecutive `Nat.fusc` pair at
`evalBinaryRuns rs`. -/
theorem evalEuclidRuns_eq_fusc :
    ∀ {rs : List ℕ}, rs ≠ [] → (∀ r ∈ rs, 0 < r) →
      evalEuclidRuns rs = (Nat.fusc (evalBinaryRuns rs), Nat.fusc (evalBinaryRuns rs + 1))
  | [], hne, _ => (hne rfl).elim
  | [r], _, _ => by
      have hpow : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      have hadd : 2 ^ r - 1 + 1 = 2 ^ r := Nat.sub_add_cancel hpow
      rw [evalEuclidRuns_singleton, evalBinaryRuns_singleton, Nat.fusc_two_pow_sub_one,
        hadd, Nat.fusc_two_pow]
  | r :: s :: rest, _, hpos => by
      have ih :=
        evalEuclidRuns_eq_fusc (List.cons_ne_nil s rest) (fun x hx ↦ hpos x (by simp [hx]))
      rw [evalEuclidRuns_cons_cons, evalBinaryRuns_cons_cons, ih]
      split_ifs
      · dsimp only
        rw [Nat.fusc_two_pow_mul, PaperLib.Nat.fusc_two_pow_mul_add_one]
      · dsimp only
        have hpow : 1 ≤ 2 ^ r * (evalBinaryRuns (s :: rest) + 1) := by
          exact Nat.mul_pos Nat.one_le_two_pow (Nat.succ_pos _)
        have hadd : 2 ^ r * (evalBinaryRuns (s :: rest) + 1) - 1 + 1 =
            2 ^ r * (evalBinaryRuns (s :: rest) + 1) := Nat.sub_add_cancel hpow
        rw [PaperLib.Nat.fusc_two_pow_mul_succ_sub_one, hadd, Nat.fusc_two_pow_mul]

private lemma evalEuclidRuns_euclidRunLengths_aux (s : ℕ) :
    ∀ a b : ℕ, a + b = s → 0 < a → 0 < b → Nat.Coprime a b →
      evalEuclidRuns (euclidRunLengths a b) = (a, b) := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
      intro a b hs ha hb hcop
      rcases lt_or_ge a b with hlt | hle
      · set r := (b - 1) / a
        have hr_pos : 0 < r := Nat.div_pos (by omega) ha
        have _hprod_pos : 0 < r * a := Nat.mul_pos hr_pos ha
        have hdiv : r * a + (b - 1) % a = b - 1 := by
          change ((b - 1) / a) * a + (b - 1) % a = b - 1
          rw [Nat.mul_comm]
          exact Nat.div_add_mod (b - 1) a
        have hmod_lt : (b - 1) % a < a := Nat.mod_lt (b - 1) ha
        set b' := b - r * a
        have hb' : 0 < b' := by
          change 0 < b - r * a
          omega
        have hle' : b' ≤ a := by
          change b - r * a ≤ a
          omega
        have hsum_b : b' + r * a = b := by
          change b - r * a + r * a = b
          omega
        have hcop' : Nat.Coprime a b' := by
          have hc := hcop
          rw [← hsum_b] at hc
          exact (Nat.coprime_add_mul_right_right a b' r).mp hc
        have hlt_s : a + b' < s := by
          change a + (b - r * a) < s
          omega
        have ih' := ih (a + b') hlt_s a b' rfl ha hb' hcop'
        have hpar : (euclidRunLengths a b').length % 2 = 1 :=
          euclidRunLengths_length_mod_two_of_le ha hb' hle'
        have hne : euclidRunLengths a b' ≠ [] := euclidRunLengths_nonempty ha hb'
        rw [euclidRunLengths_of_lt ha hlt]
        rcases List.exists_cons_of_ne_nil hne with ⟨s', rest', hlist⟩
        rw [hlist, evalEuclidRuns_cons_cons]
        rw [hlist] at ih' hpar
        simp only [hpar, ↓reduceIte, ih']
        refine Prod.ext rfl ?_
        dsimp only
        rw [Nat.add_comm]
        exact hsum_b
      · by_cases hmod : a % b = 0
        · have hdvd : b ∣ a := Nat.dvd_of_mod_eq_zero hmod
          have hb1 : b = 1 := Nat.eq_one_of_dvd_coprimes hcop.symm (dvd_refl b) hdvd
          subst hb1
          rw [euclidRunLengths_of_ge_dvd Nat.one_pos hle hmod, Nat.div_one,
            evalEuclidRuns_singleton]
        · set r := a / b
          set a' := a % b
          have ha' : 0 < a' := Nat.pos_of_ne_zero hmod
          have hlt' : a' < b := Nat.mod_lt a hb
          have hdiv_eq : a' + r * b = a := by
            rw [Nat.mul_comm, Nat.add_comm]
            exact Nat.div_add_mod a b
          have hcop' : Nat.Coprime a' b := by
            have hc := hcop
            rw [← hdiv_eq] at hc
            exact (Nat.coprime_add_mul_right_left a' b r).mp hc
          have ih' := ih (a' + b) (by omega) a' b rfl ha' hb hcop'
          have hpar : (euclidRunLengths a' b).length % 2 = 0 :=
            euclidRunLengths_length_mod_two_of_lt ha' hlt'
          have hne : euclidRunLengths a' b ≠ [] := euclidRunLengths_nonempty ha' hb
          rw [euclidRunLengths_of_ge_not_dvd hb hle hmod]
          rcases List.exists_cons_of_ne_nil hne with ⟨s', rest', hlist⟩
          rw [hlist, evalEuclidRuns_cons_cons]
          rw [hlist] at ih' hpar
          have hnot1 : (s' :: rest').length % 2 ≠ 1 := by omega
          simp only [hnot1, ↓reduceIte, ih']
          exact Prod.ext hdiv_eq rfl

/-- Right-inverse theorem: for any positive coprime pair `(a, b)`, `evalEuclidRuns`
reconstructs `(a, b)` from `euclidRunLengths a b`. -/
theorem evalEuclidRuns_euclidRunLengths {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) :
    evalEuclidRuns (euclidRunLengths a b) = (a, b) :=
  evalEuclidRuns_euclidRunLengths_aux (a + b) a b rfl ha hb hcop

/-- Left-inverse theorem: for every `k ≥ 1`, `evalBinaryRuns` recovers `k` from
`euclidRunLengths (Nat.fusc k) (Nat.fusc (k + 1))`. -/
theorem evalBinaryRuns_euclidRunLengths_fusc (k : ℕ) (hk : 1 ≤ k) :
    evalBinaryRuns (euclidRunLengths (Nat.fusc k) (Nat.fusc (k + 1))) = k := by
  set rs := euclidRunLengths (Nat.fusc k) (Nat.fusc (k + 1))
  have ha : 0 < Nat.fusc k := Nat.fusc_pos (by omega)
  have hb : 0 < Nat.fusc (k + 1) := Nat.fusc_pos (Nat.succ_pos k)
  have hcop : Nat.Coprime (Nat.fusc k) (Nat.fusc (k + 1)) := Nat.fusc_coprime_succ k
  have hne : rs ≠ [] := euclidRunLengths_nonempty ha hb
  have hpos : ∀ r ∈ rs, 0 < r := euclidRunLengths_pos ha hb
  have hm_pos : 0 < evalBinaryRuns rs := evalBinaryRuns_pos hne hpos
  have heq_pair :
      (Nat.fusc (evalBinaryRuns rs), Nat.fusc (evalBinaryRuns rs + 1)) =
        (Nat.fusc k, Nat.fusc (k + 1)) := by
    rw [← evalEuclidRuns_eq_fusc hne hpos]
    exact evalEuclidRuns_euclidRunLengths ha hb hcop
  have h1 : Nat.fusc (evalBinaryRuns rs) = Nat.fusc k := congrArg Prod.fst heq_pair
  have h2 : Nat.fusc (evalBinaryRuns rs + 1) = Nat.fusc (k + 1) := congrArg Prod.snd heq_pair
  have hcw : Nat.calkinWilf (evalBinaryRuns rs - 1) = Nat.calkinWilf (k - 1) := by
    rw [Nat.calkinWilf_def, Nat.calkinWilf_def, Nat.sub_add_cancel hm_pos,
      Nat.sub_add_cancel hk]
    have hadd1 : evalBinaryRuns rs - 1 + 2 = evalBinaryRuns rs + 1 := by omega
    have hadd2 : k - 1 + 2 = k + 1 := by omega
    rw [hadd1, hadd2, h1, h2]
  have hinj := Nat.calkinWilf_injective hcw
  omega

/-- Rational Calkin–Wilf identification for Euclidean run-lengths:
`(a : ℚ) / (b : ℚ) = Nat.calkinWilf (evalBinaryRuns (euclidRunLengths a b) - 1)`. -/
theorem rat_eq_calkinWilf_evalBinaryRuns {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) :
    (a : ℚ) / (b : ℚ) = Nat.calkinWilf (evalBinaryRuns (euclidRunLengths a b) - 1) := by
  set rs := euclidRunLengths a b
  have hne : rs ≠ [] := euclidRunLengths_nonempty ha hb
  have hpos : ∀ r ∈ rs, 0 < r := euclidRunLengths_pos ha hb
  have hm_pos : 0 < evalBinaryRuns rs := evalBinaryRuns_pos hne hpos
  have heq :
      (Nat.fusc (evalBinaryRuns rs), Nat.fusc (evalBinaryRuns rs + 1)) = (a, b) := by
    rw [← evalEuclidRuns_eq_fusc hne hpos]
    exact evalEuclidRuns_euclidRunLengths ha hb hcop
  have h1 : Nat.fusc (evalBinaryRuns rs) = a := congrArg Prod.fst heq
  have h2 : Nat.fusc (evalBinaryRuns rs + 1) = b := congrArg Prod.snd heq
  rw [Nat.calkinWilf_def, Nat.sub_add_cancel hm_pos]
  have hadd : evalBinaryRuns rs - 1 + 2 = evalBinaryRuns rs + 1 := by omega
  rw [hadd, h1, h2]

/-- Main theorem bundling adjacent Stern coprimality, dyadic run-length shift identities,
and the invertible Euclidean run-length bijection with `Nat.fusc` pairs and `Nat.calkinWilf`. -/
theorem sternDiatomic_coprimeAdjacent_euclidRunLength :
    (∀ n : ℕ,
        Nat.Coprime (Nat.fusc n) (Nat.fusc (n + 1)) ∧
          Nat.Coprime (hyperbinaryCount n) (hyperbinaryCount (n + 1))) ∧
      (∀ r m : ℕ, Nat.fusc (2 ^ r * m + 1) = r * Nat.fusc m + Nat.fusc (m + 1)) ∧
      (∀ r m : ℕ, Nat.fusc (2 ^ r * (m + 1) - 1) = Nat.fusc m + r * Nat.fusc (m + 1)) ∧
      (∀ {a b : ℕ}, 0 < a → 0 < b → Nat.Coprime a b →
        euclidRunLengths a b ≠ [] ∧
          (∀ r ∈ euclidRunLengths a b, 0 < r) ∧
          evalEuclidRuns (euclidRunLengths a b) = (a, b) ∧
          (a : ℚ) / (b : ℚ) = Nat.calkinWilf (evalBinaryRuns (euclidRunLengths a b) - 1)) ∧
      (∀ k : ℕ, 1 ≤ k →
        evalBinaryRuns (euclidRunLengths (Nat.fusc k) (Nat.fusc (k + 1))) = k) ∧
      (∀ {rs : List ℕ}, rs ≠ [] → (∀ r ∈ rs, 0 < r) →
        evalEuclidRuns rs = (Nat.fusc (evalBinaryRuns rs), Nat.fusc (evalBinaryRuns rs + 1))) :=
  ⟨fun n ↦ ⟨Nat.fusc_coprime_succ n, hyperbinaryCount_coprime_succ n⟩,
    PaperLib.Nat.fusc_two_pow_mul_add_one, PaperLib.Nat.fusc_two_pow_mul_succ_sub_one,
    fun ha hb hcop ↦
      ⟨euclidRunLengths_nonempty ha hb, euclidRunLengths_pos ha hb,
        evalEuclidRuns_euclidRunLengths ha hb hcop,
        rat_eq_calkinWilf_evalBinaryRuns ha hb hcop⟩,
    evalBinaryRuns_euclidRunLengths_fusc, evalEuclidRuns_eq_fusc⟩

end EuclidRunLengthSection

section CanonicalBridgesSection

/-- Power-of-two evaluation of `hyperbinaryCount`: `hyperbinaryCount (2 ^ k) = k + 1`. -/
theorem hyperbinaryCount_two_pow (k : ℕ) : hyperbinaryCount (2 ^ k) = k + 1 := by
  rw [hyperbinaryCount_eq_fusc_succ, Nat.fusc_two_pow_add_one]

/-- Unit-fraction evaluations of `newmanSeq`: `newmanSeq (2 ^ (d - 1) - 1) = 1 / d`. -/
theorem newmanSeq_two_pow_sub_one {d : ℕ} (hd : 1 ≤ d) :
    newmanSeq (2 ^ (d - 1) - 1) = 1 / (d : ℚ) := by
  rw [newmanSeq_eq_calkinWilf, Nat.calkinWilf_def, ← Rat.coe_calkinWilfEnum,
    Rat.calkinWilfEnum_two_pow_sub_one hd]

/-- Left/right branch bounds for `newmanSeq`: odd positive indices lie strictly below `1`, while
even positive indices lie strictly above `1`. -/
theorem newmanSeq_branch_bounds (n : ℕ) :
    newmanSeq (2 * n + 1) < 1 ∧ 1 < newmanSeq (2 * n + 2) := by
  rw [newmanSeq_eq_calkinWilf, newmanSeq_eq_calkinWilf, Nat.calkinWilf_two_mul_add_one,
    Nat.calkinWilf_two_mul_add_two]
  let q : {q : ℚ // 0 < q} := ⟨Nat.calkinWilf n, Nat.calkinWilf_pos n⟩
  have hL : (Rat.sternBrocotLeft q).1 = Nat.calkinWilf n / (Nat.calkinWilf n + 1) :=
    Rat.coe_sternBrocotLeft q
  have hR : (Rat.sternBrocotRight q).1 = Nat.calkinWilf n + 1 :=
    Rat.coe_sternBrocotRight q
  exact ⟨hL ▸ Rat.sternBrocotLeft_lt_one q, hR ▸ Rat.one_lt_sternBrocotRight q⟩

/-- Injectivity of the `ℕ+`-indexed hyperbinary ratio map via `PaperLib.Nat.cwPairDecode_fusc`. -/
theorem hyperbinaryRatio_injective_pnat :
    Function.Injective
      (fun k : ℕ+ ↦ (hyperbinaryCount (k.1 - 1) : ℚ) / (hyperbinaryCount k.1 : ℚ)) := by
  intro k₁ k₂ h
  dsimp only at h
  have hk1_pos : 0 < k₁.1 := k₁.2
  have hk2_pos : 0 < k₂.1 := k₂.2
  have hcw : Nat.calkinWilf (k₁.1 - 1) = Nat.calkinWilf (k₂.1 - 1) := by
    rw [calkinWilf_pnat_sub_one_eq_hyperbinary k₁, calkinWilf_pnat_sub_one_eq_hyperbinary k₂, h]
  have hnum : Nat.fusc k₁.1 = Nat.fusc k₂.1 := by
    have hn := congrArg Rat.num hcw
    rw [Nat.calkinWilf_num, Nat.calkinWilf_num, Nat.sub_add_cancel hk1_pos,
      Nat.sub_add_cancel hk2_pos] at hn
    exact Int.ofNat_inj.mp hn
  have hden : Nat.fusc (k₁.1 + 1) = Nat.fusc (k₂.1 + 1) := by
    have hd := congrArg Rat.den hcw
    have hk1 : k₁.1 - 1 + 2 = k₁.1 + 1 := by omega
    have hk2 : k₂.1 - 1 + 2 = k₂.1 + 1 := by omega
    rw [Nat.calkinWilf_den, Nat.calkinWilf_den, hk1, hk2] at hd
    exact hd
  have hd1 := congrArg Subtype.val (PaperLib.Nat.cwPairDecode_fusc ⟨k₁.1, hk1_pos⟩)
  have hd2 := congrArg Subtype.val (PaperLib.Nat.cwPairDecode_fusc ⟨k₂.1, hk2_pos⟩)
  dsimp only at hd1 hd2
  apply PNat.coe_inj.mp
  change k₁.1 = k₂.1
  rw [← hd1, ← hd2, hnum, hden]

/-- Unique `ℕ+` hyperbinary-ratio preimage for every positive rational `q`. -/
theorem existsUnique_pnat_hyperbinaryRatio (q : {q : ℚ // 0 < q}) :
    ∃! k : ℕ+, (hyperbinaryCount (k.1 - 1) : ℚ) / (hyperbinaryCount k.1 : ℚ) = q.1 := by
  let m := PaperLib.CalkinWilf.natEquiv.symm q
  have hm_pos : 0 < m.1 := m.2
  have hmq : (hyperbinaryCount (m.1 - 1) : ℚ) / (hyperbinaryCount m.1 : ℚ) = q.1 := by
    have hm : (PaperLib.CalkinWilf.natEquiv m).1 = q.1 :=
      congrArg Subtype.val (PaperLib.CalkinWilf.natEquiv.apply_symm_apply q)
    rw [PaperLib.CalkinWilf.natEquiv_apply] at hm
    rwa [hyperbinaryCount_eq_fusc_succ, hyperbinaryCount_eq_fusc_succ, Nat.sub_add_cancel hm_pos]
  refine ⟨⟨m.1, hm_pos⟩, hmq, ?_⟩
  intro k hk
  exact hyperbinaryRatio_injective_pnat (hk.trans hmq.symm)

/-- Coprime positive numerator/denominator decomposition of any positive rational via
`PaperLib.Computability.posRatEquivCoprime`. -/
theorem exists_coprime_num_den_of_posRat (q : {q : ℚ // 0 < q}) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ q.1 = (a : ℚ) / (b : ℚ) := by
  let r : PaperLib.Computability.PosRat := ⟨q.1, q.2⟩
  let p := PaperLib.Computability.posRatEquivCoprime r
  refine ⟨p.1.1 + 1, p.1.2 + 1, Nat.succ_pos _, Nat.succ_pos _, p.2, ?_⟩
  have hsym :=
    congrArg PaperLib.Computability.PosRat.val
      (PaperLib.Computability.posRatEquivCoprime.symm_apply_apply r)
  have hval := PaperLib.Computability.posRatEquivCoprime_symm_apply p
  exact hsym.symm.trans hval

/-- Existence of a bijection between `{q : ℚ // 0 < q}` and `ℚ` combining
`PaperLib.Logic.ArithmeticCodingDenumerable.denumerablePosRat` with `Denumerable ℚ`. -/
theorem nonempty_posRat_equiv_rat : Nonempty ({q : ℚ // 0 < q} ≃ ℚ) := by
  let _ := PaperLib.Logic.ArithmeticCodingDenumerable.denumerablePosRat
  exact ⟨Denumerable.equiv₂ {q : ℚ // 0 < q} ℚ⟩

/-- Existence of a bijection between `List ℕ` (candidate digit lists) and `{q : ℚ // 0 < q}`. -/
theorem nonempty_listNat_equiv_posRat : Nonempty (List ℕ ≃ {q : ℚ // 0 < q}) := by
  let _ := PaperLib.Logic.ArithmeticCodingDenumerable.denumerablePosRat
  exact ⟨Denumerable.equiv₂ (List ℕ) {q : ℚ // 0 < q}⟩

/-- Canonical injective LSB bit-list encoding of `{q : ℚ // 0 < q}` without trailing zeros. -/
theorem exists_canonical_bitList_inj_posRat :
    ∃ f : {q : ℚ // 0 < q} → List Bool,
      Function.Injective f ∧ ∀ q, f q = [] ∨ (f q).getLast? = some true := by
  refine ⟨fun q ↦ Computability.natToBitsLSB (posRatEquivPNat.symm q).1, ?_, ?_⟩
  · intro q₁ q₂ h
    have hnat : (posRatEquivPNat.symm q₁).1 = (posRatEquivPNat.symm q₂).1 := by
      have hb := congrArg Computability.bitsToNat h
      rwa [Computability.bitsToNat_natToBitsLSB, Computability.bitsToNat_natToBitsLSB] at hb
    exact posRatEquivPNat.symm.injective (PNat.coe_inj.mp hnat)
  · intro q
    exact Computability.natToBitsLSB_canonical _

/-- Non-unit hyperbinary counts admit a prime `ℕ+` divisor strictly greater than `1`. -/
theorem exists_pnat_gt_one_dvd_hyperbinaryCount {n : ℕ} (hn : hyperbinaryCount n ≠ 1) :
    ∃ p : ℕ+, Nat.Prime (p : ℕ) ∧ 1 < p ∧ (p : ℕ) ∣ hyperbinaryCount n := by
  let k : ℕ+ := ⟨hyperbinaryCount n, hyperbinaryCount_pos n⟩
  have hk1 : k ≠ 1 := fun h ↦ hn (congrArg PNat.val h)
  obtain ⟨p, hp_prime, hp_dvd⟩ := PNat.exists_prime_and_dvd hk1
  exact ⟨p, hp_prime, hp_prime.one_lt, PNat.dvd_iff.mp hp_dvd⟩

private lemma evalEuclidRuns_replicate_one_eq_fib (n : ℕ) (hn : 1 ≤ n) :
    (n % 2 = 0 → evalEuclidRuns (List.replicate n 1) = (Nat.fib n, Nat.fib (n + 1))) ∧
      (n % 2 = 1 → evalEuclidRuns (List.replicate n 1) = (Nat.fib (n + 1), Nat.fib n)) := by
  induction n with
  | zero => omega
  | succ n ih =>
      rcases n with _ | n
      · constructor
        · intro h; simp at h
        · intro _
          simp [List.replicate_one, evalEuclidRuns_singleton, Nat.fib_one, Nat.fib_two]
      · obtain ⟨ih_even, ih_odd⟩ := ih (by omega)
        have hlen : (List.replicate (n + 1) 1).length = n + 1 := List.length_replicate
        have hrep : List.replicate (n + 2) 1 = 1 :: 1 :: List.replicate n 1 := rfl
        have hrep1 : List.replicate (n + 1) 1 = 1 :: List.replicate n 1 := rfl
        rw [hrep]
        constructor
        · intro hev
          have hodd : (n + 1) % 2 = 1 := by omega
          have hih := ih_odd hodd
          rw [evalEuclidRuns_cons_cons, ← hrep1, hlen, hodd]
          simp only [↓reduceIte, hih, one_mul]
          refine Prod.ext rfl ?_
          dsimp only
          rw [add_comm, ← Nat.fib_add_two]
        · intro hodd
          have hev : (n + 1) % 2 = 0 := by omega
          have hih := ih_even hev
          have hne : (n + 1) % 2 ≠ 1 := by omega
          rw [evalEuclidRuns_cons_cons, ← hrep1, hlen]
          simp only [hne, ↓reduceIte, hih, one_mul]
          refine Prod.ext ?_ rfl
          dsimp only
          rw [← Nat.fib_add_two]

/-- Worst-case all-`1` Euclidean run-lengths produce coprime consecutive Fibonacci pairs. -/
theorem evalEuclidRuns_replicate_one_coprime (n : ℕ) (hn : 1 ≤ n) :
    Nat.Coprime (evalEuclidRuns (List.replicate n 1)).1
      (evalEuclidRuns (List.replicate n 1)).2 := by
  obtain ⟨heven, hodd⟩ := evalEuclidRuns_replicate_one_eq_fib n hn
  by_cases h : n % 2 = 0
  · rw [heven h]
    exact Nat.fib_coprime_fib_succ n
  · have ho : n % 2 = 1 := by omega
    rw [hodd ho]
    exact (Nat.fib_coprime_fib_succ n).symm

/-- Cassini determinant identity for the component sums of worst-case all-`1` Euclidean
run-length pairs. -/
theorem evalEuclidRuns_replicate_one_cassini (n : ℕ) (hn : 1 ≤ n) :
    (((evalEuclidRuns (List.replicate (n + 2) 1)).1 +
        (evalEuclidRuns (List.replicate (n + 2) 1)).2 : ℕ) : ℤ) *
      (((evalEuclidRuns (List.replicate n 1)).1 +
        (evalEuclidRuns (List.replicate n 1)).2 : ℕ) : ℤ) -
      (((evalEuclidRuns (List.replicate (n + 1) 1)).1 +
        (evalEuclidRuns (List.replicate (n + 1) 1)).2 : ℕ) : ℤ) ^ 2 =
      (-1 : ℤ) ^ (n + 3) := by
  have hsum : ∀ m : ℕ, 1 ≤ m →
      (evalEuclidRuns (List.replicate m 1)).1 + (evalEuclidRuns (List.replicate m 1)).2 =
        Nat.fib (m + 2) := by
    intro m hm
    obtain ⟨heven, hodd⟩ := evalEuclidRuns_replicate_one_eq_fib m hm
    by_cases h : m % 2 = 0
    · rw [heven h, ← Nat.fib_add_two]
    · have ho : m % 2 = 1 := by omega
      rw [hodd ho, add_comm, ← Nat.fib_add_two]
  rw [hsum (n + 2) (by omega), hsum n hn, hsum (n + 1) (by omega)]
  simpa using Nat.fib_add_two_mul_fib_sub_sq (n + 2)

end CanonicalBridgesSection

section WitnessesSection

/-- Positive witnesses for `hyperbinaryCount n` (`n = 0..6`): `1, 1, 2, 1, 3, 2, 3`. -/
theorem hyperbinaryCount_values_zero_to_six :
    hyperbinaryCount 0 = 1 ∧
      hyperbinaryCount 1 = 1 ∧
      hyperbinaryCount 2 = 2 ∧
      hyperbinaryCount 3 = 1 ∧
      hyperbinaryCount 4 = 3 ∧
      hyperbinaryCount 5 = 2 ∧
      hyperbinaryCount 6 = 3 := by
  have h0 : hyperbinaryCount 0 = 1 := hyperbinaryCount_zero
  have h1 : hyperbinaryCount 1 = 1 := by
    simpa [h0] using hyperbinaryCount_two_mul_add_one 0
  have h2 : hyperbinaryCount 2 = 2 := by
    simpa [h1, h0] using hyperbinaryCount_two_mul_add_two 0
  have h3 : hyperbinaryCount 3 = 1 := by
    simpa [h1] using hyperbinaryCount_two_mul_add_one 1
  have h4 : hyperbinaryCount 4 = 3 := by
    simpa [h2, h1] using hyperbinaryCount_two_mul_add_two 1
  have h5 : hyperbinaryCount 5 = 2 := by
    simpa [h2] using hyperbinaryCount_two_mul_add_one 2
  have h6 : hyperbinaryCount 6 = 3 := by
    simpa [h3, h2] using hyperbinaryCount_two_mul_add_two 2
  exact ⟨h0, h1, h2, h3, h4, h5, h6⟩

/-- Positive witnesses for `newmanSeq n` (`n = 0..6`), matching the first seven Calkin–Wilf
rationals `1, 1/2, 2, 1/3, 3/2, 2/3, 3`. -/
theorem newmanSeq_values_zero_to_six :
    newmanSeq 0 = 1 ∧
      newmanSeq 1 = 1 / 2 ∧
      newmanSeq 2 = 2 ∧
      newmanSeq 3 = 1 / 3 ∧
      newmanSeq 4 = 3 / 2 ∧
      newmanSeq 5 = 2 / 3 ∧
      newmanSeq 6 = 3 := by
  simp only [newmanSeq_eq_calkinWilf, calkinWilf_eq_hyperbinaryCount_div]
  have h7 : hyperbinaryCount 7 = 1 := by
    have h3 : hyperbinaryCount 3 = 1 := hyperbinaryCount_values_zero_to_six.2.2.2.1
    simpa [h3] using hyperbinaryCount_two_mul_add_one 3
  have hval := hyperbinaryCount_values_zero_to_six
  norm_num [hval, h7]

/-- Distinct hyperbinary witnesses for `4`: `[2, 1]`, `[0, 2]`, and `[0, 0, 1]`. -/
private theorem hyperbinary_four_distinct_witnesses :
    IsHyperbinaryRep 4 [2, 1] ∧
      IsHyperbinaryRep 4 [0, 2] ∧
      IsHyperbinaryRep 4 [0, 0, 1] ∧
      ([2, 1] : List ℕ) ≠ [0, 2] ∧
      hyperbinaryList 4 = [[0, 0, 1], [0, 2], [2, 1]] := by
  have hl0 : hyperbinaryList 0 = [[]] := hyperbinaryList_zero
  have hl1 : hyperbinaryList 1 = [[1]] := by
    simpa [hl0] using hyperbinaryList_two_mul_add_one 0
  have hl2 : hyperbinaryList 2 = [[0, 1], [2]] := by
    simpa [hl1, hl0] using hyperbinaryList_two_mul_add_two 0
  have hl4 : hyperbinaryList 4 = [[0, 0, 1], [0, 2], [2, 1]] := by
    simpa [hl2, hl1] using hyperbinaryList_two_mul_add_two 1
  simp only [isHyperbinaryRep_iff, evalHyperbinary_cons, evalHyperbinary_nil]
  refine ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide⟩, by decide, hl4⟩

/-- Negative witnesses for `IsHyperbinaryRep`: trailing zeros (`[1, 0]`, `[0]`) and digit `3`
(`[3]`, `[1, 3]`) are rejected. -/
private theorem hyperbinary_negative_witnesses :
    ¬ IsHyperbinaryRep 1 [1, 0] ∧
      ¬ IsHyperbinaryRep 3 [3] ∧
      ¬ IsHyperbinaryRep 0 [0] ∧
      ¬ IsHyperbinaryRep 7 [1, 3] := by
  simp only [isHyperbinaryRep_iff, evalHyperbinary_cons, evalHyperbinary_nil]
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Positive and negative witnesses for `euclidRunLengths`, `evalBinaryRuns`, and positivity
sharpness of `newmanNext`. -/
private theorem newman_and_euclid_witnesses :
    (euclidRunLengths 1 1 = [1] ∧
        euclidRunLengths 1 3 = [2, 1] ∧
        euclidRunLengths 3 2 = [1, 1, 1] ∧
        euclidRunLengths 5 3 = [1, 1, 2] ∧
        evalBinaryRuns [1, 1, 2] = 13) ∧
      (newmanNext (-3 / 2) = -2 / 3 ∧
        ¬ 0 < newmanNext (-3 / 2) ∧
        newmanNext (-1 / 2) = -2 ∧
        ¬ 0 < newmanNext (-1 / 2) ∧
        evalEuclidRuns (euclidRunLengths 4 2) = (2, 1) ∧
        evalEuclidRuns (euclidRunLengths 4 2) ≠ (4, 2)) := by
  have he11 : euclidRunLengths 1 1 = [1] := euclidRunLengths_self (by decide)
  have he12 : euclidRunLengths 1 2 = [1, 1] := by
    rw [euclidRunLengths_of_lt (by decide) (by decide)]
    norm_num [he11]
  have he13 : euclidRunLengths 1 3 = [2, 1] := by
    rw [euclidRunLengths_of_lt (by decide) (by decide)]
    norm_num [he11]
  have he32 : euclidRunLengths 3 2 = [1, 1, 1] := by
    rw [euclidRunLengths_of_ge_not_dvd (by decide) (by decide) (by decide)]
    norm_num [he12]
  have he21 : euclidRunLengths 2 1 = [2] := by
    rw [euclidRunLengths_of_ge_dvd (by decide) (by decide) (by decide)]
  have he23 : euclidRunLengths 2 3 = [1, 2] := by
    rw [euclidRunLengths_of_lt (by decide) (by decide)]
    norm_num [he21]
  have he53 : euclidRunLengths 5 3 = [1, 1, 2] := by
    rw [euclidRunLengths_of_ge_not_dvd (by decide) (by decide) (by decide)]
    norm_num [he23]
  have he42 : euclidRunLengths 4 2 = [2] := by
    rw [euclidRunLengths_of_ge_dvd (by decide) (by decide) (by decide)]
  have hbin : evalBinaryRuns [1, 1, 2] = 13 := by
    simp only [evalBinaryRuns_cons_cons, evalBinaryRuns_singleton, List.length_cons,
      List.length_nil]
    norm_num
  have hneg32 : newmanNext (-3 / 2) = -2 / 3 := by
    rw [newmanNext_apply]
    have hfl : ⌊(-3 / 2 : ℚ)⌋ = -2 := Int.floor_eq_iff.mpr (by norm_num)
    rw [hfl]
    norm_num
  have hneg32_not_pos : ¬ 0 < newmanNext (-3 / 2) := by
    rw [hneg32]
    norm_num
  have hneg_half : newmanNext (-1 / 2) = -2 := by
    rw [newmanNext_apply]
    have hfl : ⌊(-1 / 2 : ℚ)⌋ = -1 := Int.floor_eq_iff.mpr (by norm_num)
    rw [hfl]
    norm_num
  have hneg_half_not_pos : ¬ 0 < newmanNext (-1 / 2) := by
    rw [hneg_half]
    norm_num
  have hred : evalEuclidRuns (euclidRunLengths 4 2) = (2, 1) := by
    rw [he42, evalEuclidRuns_singleton]
  have hred_ne : evalEuclidRuns (euclidRunLengths 4 2) ≠ (4, 2) := by
    rw [hred]
    decide
  exact ⟨⟨he11, he13, he32, he53, hbin⟩,
    ⟨hneg32, hneg32_not_pos, hneg_half, hneg_half_not_pos, hred, hred_ne⟩⟩

end WitnessesSection

end PaperLib.CalkinWilf
